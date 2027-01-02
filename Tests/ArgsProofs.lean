import Tests.ProofBenchmark

namespace Xylem.Tests.ArgsProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

private def sample := "Args.test_args_parser ()"
private def mutations : List (String × String × String × String) :=
  [("splitOption_some", "String.asSlice &\"=\"", "String.asSlice &\":\"", sample),
   ("splitOption_some", "StrSlice.sub sv (i + 1)", "StrSlice.sub sv i", sample),
   ("splitOption_none", "Nothing -> Nothing\n    | Just i", "Nothing -> Just (\"\", \"\")\n    | Just i", sample),
   ("parseLoop_done", "rem <= 0 -> (flags, opts, pos)", "rem <= 0 -> (pos, opts, flags)", sample),
   ("parseLoop_literal", "True flags opts (Array.push pos (copy raw))", "True flags opts pos", sample),
   ("parseLoop_delimiter", "raw == &\"--\"", "raw == &\"---\"", sample),
   ("parseLoop_positional", "StrSlice.len sv > 1", "StrSlice.len sv > 0",
    "Args.positionalCount &(Args.parse &[\"p\", \"-\"]) == 1"),
   ("parseLoop_inline", "HashMap.insert opts k v", "HashMap.insert opts v k", sample),
   ("parseLoop_pair", "(i + 2) (rem - 2)", "(i + 1) (rem - 1)", sample),
   ("parseLoop_flag", "Array.contains &flags raw -> flags", "Array.contains &flags raw -> Array.push flags (copy raw)",
    "\n  let p = Args.parse &[\"p\", \"-a\", \"-a\"]\n  in p.flags == [\"-a\"]"),
   ("parseWithValueOptions_empty", "program = \"\"", "program = \"p\"",
    "\n  let p = Args.parse &[]\n  in p.program == \"\""),
   ("parseWithValueOptions_start", "(n - 1) False []", "(n - 1) True []", sample),
   ("parse_default", "parseWithValueOptions argv &empty", "parseWithValueOptions &empty argv",
    "Args.hasFlag &(Args.parse &[\"p\", \"-x\"]) &\"-x\""),
   ("hasFlag_exact", "Array.contains &args.flags", "Array.contains &args.positionals", sample),
   ("getOption_exact", "getOption args name = HashMap.get &args.options name",
    "getOption args _name = HashMap.get &args.options &args.program",
    "Args.getOption &(Args.parse &[\"p\", \"-n=x\"]) &\"-n\" == Just &\"x\""),
   ("getOptionOr_hit", "Just v -> copy v", "Just _ -> copy fallback", sample),
   ("getOptionOr_miss", "Nothing -> copy fallback", "Nothing -> case | True -> copy name | otherwise -> copy fallback",
    "Args.getOptionOr &(Args.parse &[]) &\"-x\" &\"fallback\" == \"fallback\""),
   ("positionalCount_exact", "positionalCount args = Array.length &args.positionals", "positionalCount args = Array.length &args.flags", sample),
   ("positionalAt_get", "idx >= 0 &&", "idx > 0 &&", sample)]

def boundaries : String := r#"core module Main exposing (main)
import Std.Args

main : Bool
main =
  let p = Args.parseWithValueOptions &["--prog", "-", "-f", "-f", "--k=", "--雪=花=木", "-o", "--", "-v", "-n=old", "-n=new", "--", "--", "--k=after", "-f", ""] &["-o", "--雪"]
      q = Args.parseWithValueOptions &["p", "-o"] &["-o"]
      e = Args.parse &[]
  in Args.test_args_parser () && p.program == "--prog" && p.flags == ["-f", "-v"]
    && Args.getOption &p &"--雪" == Just &"花=木" && Args.getOption &p &"-n" == Just &"new"
    && Args.getOptionOr &p &"--k" &"absent" == "" && Args.getOption &p &"-o" == Just &"--"
    && p.positionals == ["-", "--", "--k=after", "-f", ""] && Args.positionalCount &p == 5
    && Args.positionalAt &p (-1) == Nothing && Args.positionalAt &p 5 == Nothing
    && Args.hasFlag &q &"-o" && Args.getOption &q &"-o" == Nothing
    && e.program == "" && Args.positionalCount &e == 0 && not (Args.hasFlag &e &"")
"#

private def testClient (c : Corpus) : IO Unit := do
  let client := r#"core module Client exposing (output, first)
import Std.Args

output : &Args.ParsedArgs -> String
output args = Args.getOptionOr args &"--output" &"stdout"

first : &Args.ParsedArgs -> Maybe &String
first args = Args.positionalAt args 0
"#
  let proof := r#"proof Client

theorem output_default :
  forall (a : ParsedArgs). Std.Args.getOption a "--output" = (Nothing : Maybe String) ->
    output a = "stdout"
  by grind [output, Std.Args.getOptionOr_miss]

theorem output_present :
  forall (a : ParsedArgs) (v : String). Std.Args.getOption a "--output" = Just v ->
    output a = v
  by grind [output, Std.Args.getOptionOr_hit]

theorem first_missing :
  forall (a : ParsedArgs). (first a = (Nothing : Maybe String)) = (Std.Args.positionalCount a <= 0)
  by grind [first, Std.Args.positionalAt_bounds]
"#
  testImported c client proof ["output_default", "output_present", "first_missing"]
    ["Std.Args.parseWithValueOptions", "Std.Args.parseLoop", "Std.Args.splitOption"]
    ["Std.Args.parseLoop", "Std.Args.splitOption", "Std.Args.parseWithValueOptions_start"]

def run : IO Unit := do
  let c <- loadCorpus "Args" (<- dependencies ["Array", "Int", "Char", "HashMap", "StrSlice", "String"])
  for name in ["firstEquals_rejoin", "positionalAt_bounds", "hasFlag_none"] do discard <| c.requireLaw name
  -- A skipped byte is not an adjacent slice. Keep both endpoints and
  -- establish that equality of the inner ones really matters.
  let law <- c.requireLaw "firstEquals_rejoin"
  let broken := law.statement.replace "i + 1" "i + 2"
  match checkProject (c.deps.sources ++ [(c.xy, c.source)])
      (c.deps.proofs ++ [(c.xy, c.hol, c.contracts ++ broken ++ law.proof)]) false [c.xy] with
  | .error e => unless e.contains "theorem `firstEquals_rejoin`:" do throw <| IO.userError e
  | .ok _ => throw <| IO.userError "merged non-neighboring ranges"
  testClient c
  rediscover c
  testStrictBatch c
  testMutants c mutations

end Xylem.Tests.ArgsProofs
