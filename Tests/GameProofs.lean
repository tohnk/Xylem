import Tests.ProofBenchmark

namespace Xylem.Tests.GameProofs
open Xylem.Tests.ProofBenchmark

def src := "examples/snake/src/Core/"
def rules := src ++ "Rules.xy"
def xy := src ++ "Game.xy"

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

def run : IO Unit := do
  let std <- dependencies ["Array", "Rand", "Int"]
  let hol := src ++ "Rules.hol"
  let deps := { std with sources := std.sources ++ [(rules, <- IO.FS.readFile rules)],
                          proofs := std.proofs ++ [(rules, hol, <- IO.FS.readFile hol)] }
  let corpus <- loadSourceCorpus "Core.Game" xy (src ++ "Game.hol") deps
  for name in ["collision_free", "advance_get", "tick_progress", "paused", "game_over", "replay_append",
               "replay_empty", "turn", "pause", "resume", "collision", "normal_move", "eat", "head_nonempty", "head_empty",
               "search_free", "dispatch_tick"] do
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

end Xylem.Tests.GameProofs
