import Tests.ProofBenchmark

namespace Xylem.Tests.DateProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

private def sample := "Date.test_date_iso8601 ()"
private def mutations : List (String × String × String × String) :=
  [("civilFromDays_exact", "doe / 146096", "doe / 146097",
    "Date.formatDate (-62162121600000) == \"0000-02-29\""),
   ("civilFromDays_exact", "doe / 36524", "doe / 36525",
    "Date.formatDate (-2203891200000) == \"1900-03-01\""),
   ("civilFromDays_exact", "mp < 10", "mp < 11", sample),
   ("civilFromDays_exact", "z0 + 719468", "z0 + 719469", sample),
   ("toUnixMs_afterFebruary", "dt.millis - 1000", "dt.millis - 999", sample),
   ("toUnixMs_beforeMarch", "| totalSecs < 0", "| dt.month <= 2 -> 0\n    | totalSecs < 0", sample),
   ("fromUnixMs_fields", "millis = unixMs % 1000", "millis = unixMs % 999", sample),
   ("fromUnixMs_fields", "second = secOfDay % 60", "second = secOfDay % 59", sample),
   ("pad2_exact", "n < 10 -> String.append \"0\" s", "n < 9 -> String.append \"0\" s",
    "Date.formatDate 691200000 == \"1970-01-09\""),
   ("pad3_exact", "n < 10 -> String.append \"00\"", "n < 10 -> String.append \"0\"", sample),
   ("pad4Year_exact", "String.append \"-0\"", "String.append \"-\"",
    "Date.formatDate (-62198755200000) == \"-0001-01-01\""),
   ("datePart_exact", "pad2 dt.month", "pad2 dt.day", sample),
   ("dateTimePart_exact", "pad2 dt.second", "pad2 dt.hour",
    "Date.formatIso8601 1000 == \"1970-01-01T00:00:01Z\""),
   ("formatDate_exact", "unixMs = datePart &", "unixMs = dateTimePart &", sample),
   ("formatIso8601_exact", "unixMs)) \"Z\"", "unixMs)) \"z\"", sample),
   ("formatIso8601Ms_exact", "pad3 dt.millis", "pad2 dt.millis", sample)]

-- These fixtures don't merely check that the two conversions agree. The
-- expected dates can also be obtained by shifting a positive epoch by
-- whole 400-year (146097-day) cycles on an ordinary Gregorian calendar.
def boundaries : String := r#"core module Main exposing (main)
import Std.Date

check : Int -> String -> Bool
check n s = Date.formatIso8601Ms n == s && Date.toUnixMs &(Date.fromUnixMs n) == n

main : Bool
main =
  Date.test_date_iso8601 ()
    && check Int.minValue "-292275055-05-16T16:47:04.192Z"
    && check Int.maxValue "292278994-08-17T07:12:55.807Z"
    && check (-93724128000000) "-1000-01-01T00:00:00.000Z"
    && check (-74784902400000) "-0400-02-29T00:00:00.000Z"
    && check (-65317795200001) "-0100-02-28T23:59:59.999Z"
    && check (-62198755200000) "-0001-01-01T00:00:00.000Z"
    && check (-62162208000000) "0000-02-28T00:00:00.000Z"
    && check (-62162121600000) "0000-02-29T00:00:00.000Z"
    && check (-62162035200000) "0000-03-01T00:00:00.000Z"
    && check (-62135596800000) "0001-01-01T00:00:00.000Z"
    && check (-11670998400000) "1600-02-29T00:00:00.000Z"
    && check (-86400001) "1969-12-30T23:59:59.999Z"
    && check (-1001) "1969-12-31T23:59:58.999Z"
    && check 1009 "1970-01-01T00:00:01.009Z"
    && check 4107542399999 "2100-02-28T23:59:59.999Z"
    && check 13574563200000 "2400-02-29T00:00:00.000Z"
"#

private def testContracts (c : Corpus) : IO Unit := do
  let naive := c.source.replace "(totalSecs + 1) * 1000 + (dt.millis - 1000)" "totalSecs * 1000 + dt.millis"
  -- The naive product gives exactly the same mathematical answer, but
  -- overflows on the very first representable second. Safety must catch it.
  discard <| IO.ofExcept (verifyProjectModules [(c.xy, naive)] [(c.xy, c.hol, c.script)] false [c.xy])
  let [bounds, _] := c.contracts.splitOn "/\\\n  inI64" | throw <| IO.userError "lost date contract"
  for (src, pf) in [(naive, c.script), (c.source, bounds ++ "\n")] do
    match verifyProjectModules [(c.xy, src)] [(c.xy, c.hol, pf)] true [c.xy] with
    | .error msg => unless msg.contains "toUnixMs_int_overflow" do throw <| IO.userError msg
    | .ok _ => throw <| IO.userError "accepted unsafe millisecond product or weakened guard"
  let first := "year = -292275055, month = 5, day = 16, hour = 16, minute = 47, second = 4, millis = "
  let last := "year = 292278994, month = 8, day = 17, hour = 7, minute = 12, second = 55, millis = "
  for (fields, allowed) in [(first ++ "192", true), (first ++ "191", false),
      (last ++ "807", true), (last ++ "808", false)] do
    let client := "core module Client exposing (stamp)\nimport Std.Date\n\nstamp : Int\nstamp =\n" ++
      "  let dt = Date.UtcDateTime { " ++ fields ++ " }\n  in Date.toUnixMs &dt\n"
    match verifyProjectModules [(c.xy, c.source), ("Client.xy", client)] [(c.xy, c.hol, c.script)] true ["Client.xy"] with
    | .ok _ => unless allowed do throw <| IO.userError s!"accepted out-of-range date: {fields}"
    | .error msg => unless !allowed && msg.contains "precondition_Std.Date.toUnixMs" do throw <| IO.userError msg

-- A lower bound on a divisor is not a constant multiplier for its
-- quotient. At k = d = 3, 2 * (k / d) + k % d is only 2.
private def testRemainder : IO Unit := do
  let k := HolTerm.var "k" .int
  let d := HolTerm.var "d" .int
  let two := HolTerm.intLit 2
  let join := fun den => HolTerm.add (.mul two (.ediv k den)) (.emod k den)
  let fixed := [HolTerm.le two d, .le d two]
  unless (Thm.arithDecide fixed (.le k (join d))).toOption.isSome &&
      (Thm.arithDecide fixed (.le (join d) k)).toOption.isSome &&
      (Thm.arithDecide [.le two d] (.le k (join d))).toOption.isNone &&
      (Thm.arithDecide [] (.le k (.emod k (.intLit 0)))).toOption.isNone do
    throw <| IO.userError "quotient/remainder guard on a symbolic divisor"

def run : IO Unit := do
  testRemainder
  let c <- loadCorpus "Date"
  for name in ["subday_recompose", "subday_bounds"] do discard <| c.requireLaw name
  testContracts c
  testMutants c mutations
  rediscover c
  testStrictBatch c

end Xylem.Tests.DateProofs
