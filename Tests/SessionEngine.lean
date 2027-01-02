import Tests.ProofBenchmark

namespace Xylem.Tests.SessionEngine
open Xylem.Tests.ProofBenchmark

def src := "examples/session_engine/src/"
def xy := src ++ "Core/Session.xy"

def scenarios := "core module Main exposing (main)\nimport Core.Session\n\nmain : Bool\nmain = " ++
  "Session.test_session_order () && Session.test_session_cancel () && Session.test_session_boundaries ()\n"

private def mutations : List (String × String × String × String) :=
  let order := "Session.test_session_order ()"
  let cancel := "Session.test_session_cancel ()"
  [ ("session_isolation", "s != model.session || ", "", order)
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

private def shell : IO Unit := do
  let x := ".lake/build/bin/xylem"
  let tests <- runCli x #["test", xy, src ++ "Format/Journal.xy", src ++ "Format/Provider.xy"]
  for name in ["test_session_order", "test_session_cancel", "test_session_boundaries", "test_provider", "test_journal", "test_invalid_journal"] do
    unless tests.stdout.contains name do throw <| IO.userError s!"missing {name}"
  IO.FS.withTempDir fun dir => do
    let bin := (dir / "session").toString
    let path := dir / "events.json"
    discard <| runCli x #["build", src ++ "Main.xy", "-o", bin]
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
    check r#"[1,9,[[2,"submit",0,"x"],[2,"tool",1,"clock"]]]"# "session=9 generation=2 phase=Waiting accepted=2"
    for bad in [journal.dropEnd 1 |>.toString, journal.replace "\"returned\",2" "\"returned\",1",
                journal.replace "\"delta\",3" "\"delta\",1", journal.replace "\"cancelled\"" "\"cancel\""] do
      IO.FS.writeFile path bad
      let r <- runCli bin replay 1
      unless r.stdout.isEmpty && r.stderr == "invalid session journal\n" do
        throw <| IO.userError s!"unexpected journal failure: {r.stdout}{r.stderr}"
    discard <| runCli bin #["replay"] 2
    IO.println "session_engine: live SSE, pending tool, replay and invalid journals passed"

def run : IO Unit := do
  let corpus <- loadSourceCorpus "Core.Session" xy (src ++ "Core/Session.hol") (<- dependencies ["Array"])
  for name in ["fresh", "frame_number", "begin_generation", "duplicate_submit", "busy", "receive_delta", "reject_delta",
                "finish", "reject_tool", "resume", "acknowledge_cancel", "reject_ack", "replay_empty", "replay_append"] do
    discard <| corpus.requireLaw name
  rediscover corpus
  testMutants corpus mutations
  shell

end Xylem.Tests.SessionEngine
