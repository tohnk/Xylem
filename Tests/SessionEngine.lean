import Tests.ProofBenchmark

namespace Xylem.Tests.SessionEngine
open Xylem.Tests.ProofBenchmark

def src := "examples/session_engine/src/"
def xy := src ++ "Core/Session.xy"

def scenarios := "core module Main exposing (main)\nimport Core.Session\n\nmain : Bool\nmain = " ++
  "Session.test_session_order () && Session.test_session_cancel () && Session.test_session_boundaries () && Session.test_resume ()\n"

def attempt := src ++ "Core/Attempt.xy"
def dispatch := src ++ "Core/Dispatch.xy"

def workers := r#"core module Main exposing (main)
import Core.Attempt
import Core.Dispatch

main : Bool
main = Attempt.test_attempt () && Attempt.test_recovery () && Attempt.test_stop () && Dispatch.test_dispatch ()
"#

private def mutations : List (String × String × String × String) :=
  let order := "Session.test_session_order ()"
  let cancel := "Session.test_session_cancel ()"
  let resume := "Session.test_resume ()"
  [ ("since_invalid", "pos > cursor model", "pos < 0", resume)
  , ("since_suffix", "Array.drop (copy &model.history) pos", "Array.drop (copy &model.history) 0", resume)
  , ("fresh_batch", "next.history == Array.append", "next.history != Array.append", resume)
  , ("batch_retry", "-> Duplicate", "-> Conflict", resume)
  , ("accepted_entry", "phase = acceptedPhase &msg.event", "phase = Idle", order)
  , ("session_isolation", "s != model.session || ", "", order)
  , ("stale_generation", "g < model.generation", "g < 0 && g < model.generation", cancel)
  , ("reject_finish", "model.phase == Streaming && n == last", "model.phase == Streaming && n <= last", order)
  , ("request_tool", "RunTool s g n", "RunTool s n g", order)
  , ("reject_result", "model.phase == Waiting && n == last", "model.phase == Waiting && n <= last", order)
  , ("cancel_active", " || model.phase == Waiting", "", cancel)
  , ("reject_cancel", " || model.phase == Waiting", " || model.phase == Waiting || model.phase == Cancelling", cancel)
  , ("replay_single", "  in next\n", "  in init next.session\n", order) ]

private def runCli (bin : String) (args : Array String) (code : UInt32 := 0) : IO IO.Process.Output := do
  let out <- IO.Process.output { cmd := bin, args, env := #[("XYLEM_CHECK_LEAKS", some "1")] }
  unless out.exitCode == code do
    throw <| IO.userError s!"session_engine {args} exited {out.exitCode}: {out.stdout}{out.stderr}"
  return out

private def journal := r#"[1,7,[[1,"submit",0,"Time?"],[1,"delta",1,"Checking…"],[1,"tool",2,"clock"],[1,"returned",2,"12:00"],[1,"delta",3,"Noon"],[1,"finish",3,""],[2,"submit",0,"Again?"],[2,"cancel",0,""],[2,"cancelled",0,""]]]"#

private def pending := r#"[1,9,[[2,"submit",0,"x"],[2,"tool",1,"clock"]]]"#

-- One untrusted string in each payload position, including an entity,
-- a JSON-escaped NUL and a literal quote. IDs must not pass through Float.
private def quoted := r#"[1,-9223372036854775808,[[9223372036854775807,"submit",0,"</p><img src=x> & \"'😀\nline two"],[9223372036854775807,"delta",1,"&lt;\u0000"],[9223372036854775807,"tool",2,"</code>"],[9223372036854775807,"returned",2,"<script>"],[9223372036854775807,"finish",2,""]]]"#

private def views (bin : String) (path : System.FilePath) : IO Unit := do
  let render := fun (input : String) (count : Nat) (expected : List String) => do
    IO.FS.writeFile path input
    let args := #["view", path.toString]
    let out <- runCli bin args
    let page := out.stdout
    unless out.stderr.isEmpty && page.startsWith "<!doctype html>" && page.endsWith "</body></html>\n" &&
        page.contains "default-src 'none'" && !page.contains "<script" && !page.contains "<img" &&
        (page.splitOn "<li>").length == count + 1 && (page.splitOn "</li>").length == count + 1 &&
        (<- runCli bin args).stdout == page && (<- IO.FS.readFile path) == input do
      throw <| IO.userError "session_engine: unsafe, incomplete or non-repeatable journal view"
    let mut rest := page
    for text in expected do
      let _ :: tail@(_ :: _) := rest.splitOn text
        | throw <| IO.userError s!"session_engine: missing or out-of-order content: {text}"
      rest := String.intercalate text tail
    return page
  discard <| render journal 9 ["<h1>Session 7</h1>", ">Idle<", "9 accepted events", "Generation 1", "Time?", "Checking…",
    "Frame 1", "<code>clock</code>", "Frame 2", "<code>12:00</code>", "Frame 2", "Noon", "Frame 3", "Response finished",
    "Generation 2", "Again?", "Cancellation requested", "Cancellation confirmed"]
  let waiting <- render pending 2 ["Waiting for tool result", "Generation 2", "Tool call", "<code>clock</code>"]
  if waiting.contains "12:00" || waiting.contains "Tool result" then throw <| IO.userError "view answered a pending tool"
  discard <| render quoted 5 ["Session -9223372036854775808", "Generation 9223372036854775807",
    "&lt;/p&gt;&lt;img src=x&gt; &amp; &quot;&#39;😀\nline two", "&amp;lt;�", "&lt;/code&gt;", "&lt;script&gt;"]
  discard <| render "[1,0,[]]" 0 ["0 accepted events", "No messages yet."]

private def opaqueHtml (x : String) (dir : System.FilePath) : IO Unit := do
  IO.FS.createDirAll (dir / "src/Format")
  IO.FS.writeFile (dir / "xylem.toml") "[package]\nname=\"client\"\nversion=\"0.1.0\"\nentry=\"src/Bad.xy\"\n"
  for file in ["Format/Html.xy", "Format/Style.xy", "Format/DeskStyle.xy", "Format/Follow.xy"] do
    IO.FS.writeFile (dir / "src" / file) (<- IO.FS.readFile (src ++ file))
  let bad := dir / "src/Bad.xy"
  IO.FS.writeFile bad "format module Bad exposing (raw)\nimport Format.Html\nraw : Html.Html\nraw = Html.Fragment \"<script>\"\n"
  let out <- runCli x #["check", bad.toString] 1
  unless (out.stderr ++ out.stdout).contains "cannot construct `Html.Fragment`" do
    throw <| IO.userError s!"wrong failure for raw fragment: {out.stderr}{out.stdout}"

private def shell : IO Unit := do
  let x := ".lake/build/bin/xylem"
  let tests <- runCli x #["test", xy, src ++ "Format/Journal.xy", src ++ "Format/Provider.xy",
                           src ++ "Format/Html.xy", src ++ "Format/View.xy", src ++ "Format/Desk.xy", src ++ "Core/Delivery.xy",
                           src ++ "Format/Request.xy", src ++ "Format/Response.xy", attempt, dispatch]
  for name in ["test_session_order", "test_session_cancel", "test_session_boundaries", "test_resume", "test_provider", "test_journal", "test_invalid_journal",
               "test_html", "test_view", "test_permit", "test_window", "test_target", "test_desk_page", "test_desk", "test_request", "test_response",
               "test_attempt", "test_recovery", "test_stop", "test_dispatch"] do
    unless tests.stdout.contains name do throw <| IO.userError s!"missing {name}"
  IO.FS.withTempDir fun dir => do
    let bin := (dir / "session").toString
    let path := dir / "events.json"
    discard <| runCli x #["build", src ++ "Main.xy", "-o", bin]
    IO.print (<- runCli "python3" #["Tests/SessionStore.py", bin]).stdout
    IO.print (<- runCli "python3" #["-B", "Tests/SessionAttempts.py", bin]).stdout
    IO.print (<- runCli "python3" #["Tests/SessionPreview.py", bin]).stdout
    IO.print (<- runCli "python3" #["-B", "Tests/SessionDesk.py", bin]).stdout
    let live <- runCli bin #[]
    unless live.stdout == journal ++ "\n" do throw <| IO.userError s!"unexpected live journal: {live.stdout}"
    let replay := #["replay", path.toString]
    let check := fun (input expected : String) => do
      IO.FS.writeFile path input
      let r <- runCli bin replay
      unless r.stdout == expected ++ "\n" && r.stderr.isEmpty && (<- IO.FS.readFile path) == input do
        throw <| IO.userError s!"not a read-only restore: {r.stdout}{r.stderr}"
    check live.stdout "session=7 generation=2 phase=Idle accepted=9"
    -- This is precisely the tool the live simulator would automatically answer.
    check pending "session=9 generation=2 phase=Waiting accepted=2"
    views bin path
    opaqueHtml x dir
    for bad in [journal.dropEnd 1 |>.toString, journal.replace "\"returned\",2" "\"returned\",1",
                journal.replace "\"delta\",3" "\"delta\",1", journal.replace "\"cancelled\"" "\"cancel\""] do
      IO.FS.writeFile path bad
      for args in [replay, #["view", path.toString]] do
        let r <- runCli bin args 1
        unless r.stdout.isEmpty && r.stderr == "invalid session journal\n" do
          throw <| IO.userError s!"unexpected journal failure: {r.stdout}{r.stderr}"
    for cmd in ["replay", "view"] do discard <| runCli bin #[cmd] 2
    IO.println "session_engine: live SSE, pending tool, replay, escaped views and invalid journals passed"

private def testWorkers (session : Corpus) : IO Unit := do
  let state <- loadSourceCorpus "Core.Attempt" attempt (src ++ "Core/Attempt.hol")
  for name in ["first_ticket", "invalid_ticket", "fence_old_worker", "publish_receipt", "refuse_publication",
               "no_wrap", "stop_queued", "final_state"] do
    discard <| state.requireLaw name
  rediscover state
  let work := "Attempt.test_attempt ()"
  let retry := "Attempt.test_recovery ()"
  let stop := "Attempt.test_stop ()"
  testMutants state
    [ ("wrong_ticket", "ticket == &job.ticket", "ticket == ticket", retry)
    , ("claim_once", "job.stage == Queued ->", "job.stage != Queued ->", work)
    , ("tick_once", "job.stage == Uncertain -> Advance (Job { ticket = copy ticket, stage = Recorded",
        "job.stage == Queued -> Advance (Job { ticket = copy ticket, stage = Recorded", work)
    , ("duplicate_publication", "-> AlreadyPublished", "-> Deny", work)
    , ("fresh_attempt", "job.ticket.attempt + 1", "job.ticket.attempt + 0", retry)
    , ("no_retry", "job.stage != Uncertain || ", "", retry)
    , ("stop_claimed", " || job.stage == Uncertain", "", stop)
    , ("keep_receipt", "stage = StoppedAfterTick", "stage = Stopped", stop) ]
  let deps := { session.deps with
    sources := session.deps.sources ++ [(xy, session.source), (attempt, state.source)]
    proofs := session.deps.proofs ++ [(xy, session.hol, session.script), (attempt, state.hol, state.script)] }
  let link <- loadSourceCorpus "Core.Dispatch" dispatch (src ++ "Core/Dispatch.hol") deps
  for name in ["no_command", "other_tool", "at_head", "confirm_clock", "reject_conflict", "identified_result",
               "invalid_position", "request_clock", "clock_resumes", "cannot_claim_completion", "no_stale_clock", "no_live_duplicate"] do
    discard <| link.requireLaw name
  rediscover link
  let live := "Dispatch.test_dispatch ()"
  testMutants link
    [ ("clock_command", "name == \"clock\"", "name == \"other\"", live)
    , ("singleton_only", "Array.length batch != 1", "Array.length batch < 1", live)
    , ("replay_only", "Session.Duplicate -> confirm (Array.get batch 0)", "Session.Duplicate -> Reject", live) ]

def run : IO Unit := do
  let corpus <- loadSourceCorpus "Core.Session" xy (src ++ "Core/Session.hol") (<- dependencies ["Array"])
  for name in ["fresh", "frame_number", "accepted_entry", "begin_generation", "duplicate_submit", "busy", "receive_delta", "reject_delta",
                "finish", "reject_tool", "resume", "acknowledge_cancel", "reject_ack", "replay_empty", "replay_append",
                "cursor_position", "since_end", "empty_batch", "invalid_base", "batch_conflict"] do
    discard <| corpus.requireLaw name
  rediscover corpus
  testMutants corpus mutations
  let policy <- loadSourceCorpus "Core.Delivery" (src ++ "Core/Delivery.xy") (src ++ "Core/Delivery.hol")
  for law in ["site_mismatch", "same_origin", "open_link", "bounds_invalid", "complete_tail", "first_request", "no_future_id",
              "reject_slot", "open_slot", "resume_slot", "reject_foreign", "reject_negative", "selected"] do
    discard <| policy.requireLaw law
  rediscover policy
  let permit := "Delivery.test_permit ()"
  let window := "Delivery.test_window ()"
  let target := "Delivery.test_target ()"
  testMutants policy
    [ ("host_required", "host == supplied", "host != supplied", permit)
    , ("origin_mismatch", "origin == value", "origin != value", permit)
    , ("bounded_page", "pos + 64", "pos + 63", window)
    , ("no_rewind", " || pos < after", "", window)
    , ("resume_from_last", "otherwise -> bounds head pos", "otherwise -> bounds head after", window)
    , ("reject_slot", "Array.length sessions > 8", "Array.length sessions > 9", target)
    , ("open_slot", "-> Just (session, Nothing)", "-> Nothing", target)
    , ("resume_slot", "Just (session, Just pos)", "Just (session, Just 0)", target)
    , ("reject_foreign", "claimed == session", "claimed <= session", target)
    , ("reject_negative", " && pos >= 0", "", target) ]
  testWorkers corpus
  shell

end Xylem.Tests.SessionEngine
