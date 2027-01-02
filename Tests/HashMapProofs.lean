import Tests.ProofBenchmark

namespace Xylem.Tests.HashMapProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

-- Keep the hash fixed at the last slot to force wraparound and collisions.
private def collide := " (\\_ -> UInt64.maxValue) (\\a b -> a == b)"
private def pair := "\n  let m = HashMap.insertBy (HashMap.new ()) 1 10" ++ collide ++
  "\n      m = HashMap.insertBy m 2 20" ++ collide
private def removed := pair ++ "\n      (m, _) = HashMap.removeBy m &1" ++ collide
private def second := "\n  in HashMap.getBy &m &2" ++ collide ++ " == Just &20"
private def ops := "HashMap.test_hashmap_ops ()"
private def mutations : List (String × String × String × String) :=
  [("nextSlot_wrap", "n >= cap -> 0", "n >= cap -> cap", pair ++ second),
   ("probes_deleted", "Tombstone -> probeGet slots key eqFn (nextSlot idx cap) (rem - 1)",
    "Tombstone -> Nothing", removed ++ second),
   ("probes_filled", "eqFn fk key -> Just fv", "not (eqFn fk key) -> Just fv", ops),
   ("probes_filled", "eqFn fk key -> idx", "eqFn fk key -> -1", ops),
   ("getBy_start", "probeGet &m.slots key eqFn idx cap", "probeGet &m.slots key eqFn idx 1", pair ++ second),
   ("removeBy_hit", "Int.saturatingSub count 1, used = used }, Just v)", "count, used = used }, Just v)", ops),
   ("removeBy_miss", "foundIdx >= cap -> (HashMap { slots = slots, count = count",
    "foundIdx >= cap -> (HashMap { slots = slots, count = 0",
    pair ++ "\n      (m, _) = HashMap.removeBy m &3" ++ collide ++ "\n  in HashMap.len &m == 2"),
   ("updateBy_change", "(Filled fk nv)", "(Filled (case | True -> key | otherwise -> fk) nv)",
    "\n  let h = \\_ -> UInt64.maxValue\n      eq = \\_ _ -> True\n      m = HashMap.insertBy (HashMap.new ()) 2 20 (copy h) (copy eq)\n      m = HashMap.updateBy m 3 (\\_ -> Just 30) h eq\n  in HashMap.intoEntries m == [(2, 30)]"),
   ("updateBy_delete", "Int.saturatingSub count 1, used = used }\n", "count, used = used }\n", ops),
   ("updateBy_skip", "Nothing -> HashMap { slots = slots, count = count",
    "Nothing -> HashMap { slots = slots, count = 0", ops),
   ("lookup_hit", "Just _ -> True", "Just _ -> False", "HashMap.contains &(HashMap.insert (HashMap.new ()) 1 2) &1"),
   ("lookup_miss", "Nothing -> False\n\ncontains :", "Nothing -> True\n\ncontains :", ops),
   ("probeInsert_deleted", "(nextSlot idx cap) ft", "(nextSlot idx cap) (case | True -> firstTomb | otherwise -> ft)", ops),
   ("probeInsert_filled", "eqFn fk &key -> 2", "eqFn fk &key -> 3", ops),
   ("probeInsert_empty", "firstTomb >= 0 -> used", "firstTomb >= 0 -> Int.saturatingAdd used 1", ops)]

def boundaries : String := r#"core module Main exposing (main)
import Std.HashMap

main : Bool
main =
  let h = \_ -> UInt64.maxValue
      eq = \a b -> a == b
      m = HashMap.insertBy (HashMap.new ()) 1 "one" (copy h) (copy eq)
      m = HashMap.insertBy m 2 "two" (copy h) (copy eq)
      m = HashMap.insertBy m 3 "three" (copy h) (copy eq)
      (m, old) = HashMap.removeBy m &2 (copy h) (copy eq)
      m = HashMap.updateBy m 3 (\s -> case s
        | Just x -> Just (String.append x "!")
        | Nothing -> Nothing) (copy h) (copy eq)
      m = HashMap.updateBy m 4 (\_ -> Just "four") (copy h) (copy eq)
      m = HashMap.updateBy m 1 (\_ -> Nothing) (copy h) (copy eq)
      (m, missing) = HashMap.removeBy m &9 (copy h) (copy eq)
  in HashMap.test_hashmap_ops () && old == Just "two" && missing == Nothing
    && HashMap.len &m == 2 && HashMap.getBy &m &3 (copy h) (copy eq) == Just &"three!"
    && HashMap.getBy &m &4 (copy h) (copy eq) == Just &"four"
    && not (HashMap.containsBy &m &1 h eq)
"#

def run : IO Unit := do
  let c <- loadCorpus "HashMap" (<- dependencies ["Int"])
  for name in ["probes_done", "probes_empty", "overwrite_twice", "updateBy_insert", "new_empty",
      "probeInsert_done", "insertNoGrow_start", "insertBy_start"] do discard <| c.requireLaw name
  testMutants c mutations
  rediscover c
  testStrictBatch c

end Xylem.Tests.HashMapProofs
