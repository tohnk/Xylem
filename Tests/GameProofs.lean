import Tests.ProofBenchmark

namespace Xylem.Tests.GameProofs
open Xylem.Core Xylem.Pure Xylem.Tests.ProofBenchmark

def src := "examples/snake/src/Core/"
def rules := src ++ "Rules.xy"
def xy := src ++ "Game.xy"
def play := src ++ "Play.xy"
def history := src ++ "History.xy"

-- Leave the top left square for the last apple. Food placement must stop
-- even though the final board has no empty tile. Also exercise seeded replay
-- with a complete restart and with a collision at the last representable tick.
def scenarios := r#"core module Main exposing (main)
import Core.Rules
import Core.Game

lastApple : Unit -> Bool
lastApple () =
  let full = loop
        i = 1
        cells = []
        decreases 320 - i
      in case
        | i >= 320 -> cells
        | otherwise -> recur { i = i + 1, cells = Array.push cells (Game.Cell { x = i % 20, y = i / 20 }) }
      start = Game.newGame 17 0
      st = { start | body = full, dir = Rules.DirLeft, queuedDir = Rules.DirLeft, food = Game.Cell { x = 0, y = 0 } }
      (end, cmd) = Game.update &Game.Tick st
  in cmd == Game.PlayEat && end.status == Rules.GameOver && end.score == 10 && Array.length &end.body == 320

main : Bool
main = Game.test_snake_gameplay () && Game.test_snake_tail () && Game.test_snake_replay () && Game.test_snake_food () && lastApple ()
"#

private def mutations : List (String × String × String × String) :=
  let play := "Game.test_snake_gameplay ()"
  let tail := "Game.test_snake_tail ()"
  let replay := "Game.test_snake_replay ()"
  let food := "Game.test_snake_food ()"
  [ ("scan_clear", "Array.get body i == target -> True", "Array.get body i == target -> False", tail)
  , ("keep_tail", "| grow -> n", "| grow -> 0", play)
  , ("drop_tail", "| otherwise -> n - 1", "| otherwise -> n", tail)
  , ("advance_length", "(Array.push acc seg)", "(Array.push (Array.push acc (copy &seg)) seg)", play)
  , ("tick_saturates", "n == Int.maxValue -> n", "n == Int.maxValue -> 0", tail)
  , ("restart", "newGame seed st.bestScore", "newGame seed 0", replay)
  , ("replay_single", "  in next\n", "  in newGame 0 next.bestScore\n", replay)
  , ("wall", "GameOver }, PlayCrash)", "GameOver }, Silent)", tail)
  , ("grow_score", "rng = rng, status = status }, PlayEat)", "rng = rng, status = status }, Silent)", play)
  , ("playing_tick", "tickCount = nextTick st.tickCount", "tickCount = st.tickCount", replay)
  , ("occupied_scan", "not (bodyContains body &cell (Array.length body))", "bodyContains body &cell (Array.length body)", food)
  , ("cell_period", "onBoard (idx - total)", "onBoard idx", food)
  , ("spawn_search", "(startIdx % total) total", "(startIdx % total) 0", food)
  , ("cell_position", "Cell { x = i % w, y = i / w }", "Cell { x = i / w, y = i % w }", food) ]

-- Many sub-millisecond samples at one end, catch-up steps at the other.
-- Each schedule changes speed on its first successful tick.
def timing := r#"core module Main exposing (main)
import Core.Play exposing (Frame(..))
import Core.Game

samples : Int -> Int -> Frame -> Frame
samples n dt frame decreases n =
  case
    | n <= 0 -> frame
    | otherwise -> samples (n - 1) dt (Play.advance frame dt)

main : Bool
main =
  let f = Frame { live = Play.start 339 True, carryNs = 0 }
      a = samples 500 500000 (copy &f)
      b = Play.advance (copy &f) 250000000
      c = samples 10 25000000 (copy &f)
      collision = samples 6 250000000 (copy &f)
      slower = samples 90 16666666 (copy &f)
      over = Play.advance (copy &f) 250000001
      split = Play.advance (Play.advance f 250000000) 1
  in Play.test_play_record () && Play.test_play_clock () && a == b && b == c
    && b.live.commands == [Game.PlayEat] && b.carryNs == 110000000
    && collision == Play.advance slower 60 && collision.live.game.tickCount == 10
    && Array.get &collision.live.commands 9 == &Game.PlayCrash
    && over != split && over == b
"#

private def withGame (game : Corpus) : Dependencies :=
  { game.deps with sources := game.deps.sources ++ [(xy, game.source)],
                   proofs := game.deps.proofs ++ [(xy, game.hol, game.script)] }

private def testPlay (game : Corpus) : IO Unit := do
  let deps := withGame game
  let clock <- loadSourceCorpus "Core.Play" play (src ++ "Play.hol") deps
  for name in ["recording_limit", "send_recorded", "frame_split", "drain_remainder", "frame_remainder"] do
    discard <| clock.requireLaw name
  rediscover clock fun t proof => do
    if t.name == "send_recorded" then
      let (vars, .imp fits (.imp update eq)) := peelForalls 8 t.goal
        | throw <| IO.userError "missing recording premises"
      -- Without space the tape becomes Full. Without the observation
      -- the theorem would allow an arbitrary command on the live queue.
      for keep in [fits, update] do
        let goal := HolTerm.mkForalls vars (.imp keep eq)
        if (replayHammerProof { t with goal } proof).toOption.isSome then
          throw <| IO.userError "accepted send_recorded without both premises"
  -- One more nanosecond already violates the claim. The differential
  -- fixture above witnesses the 250 ms suspension cap, not clock drift.
  let unbounded := clock.script.replace "a + b <= 250000000" "a + b <= 250000001"
  match Xylem.Core.checkProject (deps.sources ++ [(play, clock.source)])
      (deps.proofs ++ [(play, clock.hol, unbounded)]) false [play] with
  | .error msg => unless msg.contains "theorem `frame_split`:" do throw <| IO.userError msg
  | .ok _ => throw <| IO.userError "accepted an interval over the per-frame limit"
  let recTest := "Play.test_play_record ()"
  let timeTest := "Play.test_play_clock ()"
  testMutants clock
    [ ("recording_off", "| Off -> Off", "| Off -> Full", recTest)
    , ("recording_full", "| Full -> Full", "| Full -> Off", recTest)
    , ("recording_push", "Recording (Array.push xs (copy msg))", "Recording (Array.push (Array.push xs Tick) (copy msg))", recTest)
    , ("send_update", "Array.push commands cmd", "Array.push (Array.push commands Silent) cmd", recTest)
    , ("budget_bounds", "carry >= 140000000", "carry > 140000000", timeTest)
    , ("budget_exact", "elapsed > 250000000 -> 250000000", "elapsed > 249999999 -> 249999999", timeTest)
    , ("period_range", "score * 1000000", "score * 999999", timeTest)
    , ("drain_split", "drain (ns - cost)", "drain 0", timeTest) ]

-- A whole block of ticks after a restart, including ticks after a crash.
-- Compare both directions of travel with the ordinary sequential fold.
def seeking := r#"core module Main exposing (main)
import Core.Game exposing (Msg(..))
import Core.History

main : Bool
main =
  let xs = Array.append (Array.replicate 63 Tick) (Array.push [Restart 339] Tick)
      xs = Array.append xs (Array.replicate 63 Tick)
      h = History.build 42 (copy &xs)
      at = \n -> Just (Game.replay (Game.newGame 42 0) &(Array.take (copy &xs) n))
  in History.test_history () && History.tickCount &h == 127 && History.inputCount &h == 128
     && History.tickInput &h 64 == Just 65 && History.tickInput &h 127 == Just 128
     && History.atInput &h 128 == at 128 && History.atInput &h 0 == at 0
     && History.atInput &h 64 == at 64 && History.atInput &h 127 == at 127
     && History.atInput &h 65 == at 65 && History.atInput &h 128 == at 128
"#

private def testHistory (game : Corpus) : IO Unit := do
  let h <- loadSourceCorpus "Core.History" history (src ++ "History.hol") (withGame game)
  for name in ["walk_prefix", "blocks_get", "checkpoint", "seek", "outside", "finish", "tick_initial",
               "tick_outside", "tick_empty", "tick_count_push", "tick_push", "tick_stable"] do
    discard <| h.requireLaw name
  rediscover h fun t proof => do
    if t.name == "seek" then
      let (vars, .imp (.and lo hi) eq) := peelForalls 8 t.goal | throw <| IO.userError "missing cursor bounds"
      for keep in [lo, hi] do
        if (replayHammerProof { t with goal := HolTerm.mkForalls vars (.imp keep eq) } proof).toOption.isSome then
          throw <| IO.userError s!"{t.name}: accepted a cursor without both bounds"
    if t.name == "tick_stable" then
      let (vars, .imp _ eq) := peelForalls 8 t.goal | throw <| IO.userError "missing old tick bound"
      if (replayHammerProof { t with goal := HolTerm.mkForalls vars eq } proof).toOption.isSome then
        throw <| IO.userError "accepted tick stability for newly appended ticks"
  -- A caller can check the full-state contract without inspecting the
  -- representation, intermediate positions or any of the three loops.
  testImported h r#"core module Client exposing (sample)
import Core.Game
import Core.History

sample : Int -> Array Game.Msg -> Int -> Maybe Game.SnakeState
sample seed xs i = History.atInput &(History.build seed xs) i
"# r#"proof Client

theorem sample_ok :
  forall (seed : Int) (xs : Array Core.Game.Msg) (i : Int).
    0 <= i /\ i <= Array.length xs ->
    sample seed xs i = Just (Core.Game.replay (Core.Game.newGame seed 0) (Std.Array.take xs i))
  by grind [sample, Core.History.seek]
"# ["sample_ok"] ["Core.History.build", "Core.History.atInput", "Core.History.tickInput"]
    ["Core.History.walk", "Core.History.blocks", "Core.History.positions", "Core.History.checkpoint", "Core.History.ticks_extend"]
  let probe := "History.test_history ()"
  testMutants h
    [ ("walk_prefix", "Game.restore st (Array.get xs i)", "Game.restore st &Tick", probe)
    , ("blocks_length", "n <= 0 -> Array.push acc st", "n <= 0 -> acc", probe)
    , ("blocks_get", "(b * stride ()) (stride ())", "(b * stride ()) 0", probe)
    , ("seek", "Game.newGame seed 0", "Game.newGame seed 1", probe)
    , ("seek", "(cursor % stride ())", "0", probe)
    , ("outside", "&h.states -> Nothing", "&h.states -> Just (Game.newGame 0 0)", probe)
    , ("positions_last", "Array.push acc (i + 1)", "Array.push acc i", probe)
    , ("tick_initial", "k == 0 -> Just 0", "k == 0 -> Just 1", probe)
    , ("tick_outside", "k > tickCount h -> Nothing", "k > tickCount h -> Just 0", probe)
    , ("tick_push", "Array.get &h.ticks (k - 1)", "Array.get &h.ticks 0", probe) ]

def run : IO Unit := do
  let std <- dependencies ["Array", "Rand", "Int"]
  let hol := src ++ "Rules.hol"
  let deps := { std with sources := std.sources ++ [(rules, <- IO.FS.readFile rules)],
                          proofs := std.proofs ++ [(rules, hol, <- IO.FS.readFile hol)] }
  let corpus <- loadSourceCorpus "Core.Game" xy (src ++ "Game.hol") deps
  for name in ["collision_free", "advance_get", "tick_progress", "paused", "game_over", "replay_append",
               "replay_empty", "replay_restore", "replay_push", "turn", "pause", "resume", "collision", "normal_move",
               "eat", "head_nonempty", "head_empty", "search_free", "dispatch_tick"] do
    discard <| corpus.requireLaw name
  rediscover corpus
  -- A witness outside the inspected interval is no proof. With i = 0,
  -- j = 1 and only (0,0) occupied, a zero-step search returns (0,0).
  let tooShort := corpus.script.replace "(findFreeCellLoop xs i 320)" "(findFreeCellLoop xs i 0)"
  match Xylem.Core.checkProject (deps.sources ++ [(xy, corpus.source)])
      (deps.proofs ++ [(xy, corpus.hol, tooShort)]) false [xy] with
  | .error msg => unless msg.contains "theorem `search_free`:" do throw <| IO.userError msg
  | .ok _ => throw <| IO.userError "accepted a free witness outside the scan"
  testMutants corpus mutations
  testPlay corpus
  testHistory corpus

end Xylem.Tests.GameProofs
