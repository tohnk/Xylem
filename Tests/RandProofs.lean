import Tests.ProofBenchmark

namespace Xylem.Tests.RandProofs
open Xylem.Core Xylem.Tests.ProofBenchmark

-- SplitMix64 seed zero. Compare floating-point bit patterns, not a
-- tolerance or a second copy of the generator.
private def first := "(Rand.seed 0x9E3779B97F4A7C15u64, "
private def raw := "Rand.nextUInt64 (Rand.seed 0u64) == " ++ first ++ "0xE220A8397B1DCDAFu64)"
private def upper := "Rand.nextUInt32 (Rand.seed 0u64) == " ++ first ++ "0xE220A839u32)"
private def flag := "Rand.nextBool (Rand.seed 0u64) == " ++ first ++ "True)"
private def range (bounds result : String) := "Rand.nextIntRange (Rand.seed 0u64) " ++ bounds ++ " == " ++ first ++ result ++ ")"
private def f32 := "(let (r, x) = Rand.nextFloat32 (Rand.seed 0u64) in (r, Float32.toBits x) == " ++ first ++ "0x3F6220A8u32))"
private def f64 := "(let (r, x) = Rand.nextFloat (Rand.seed 0u64) in (r, Float.toBits x) == " ++ first ++ "0x3FEC4415072F63B9u64))"
private def idle := "Rand.nextIntRange (Rand.seed 0u64) 5 (-5) == (Rand.seed 0u64, 5)"
private def wrapped := "Rand.seedInt (-1) == Rand.seed 0xFFFFFFFFFFFFFFFFu64"
private def signed := "(-2152535657050944081)"

def boundaries : String :=
  let tests := [wrapped, raw, upper, flag, f32, f64, idle, range "(-10) 25" "(-7)",
    range "Int.minValue Int.maxValue" signed, range "Int.minValue (-1)" signed,
    range "0 Int.maxValue" "4611686018427387903", range "Int.minValue (Int.minValue + 1)" "(Int.minValue + 1)",
    range "(Int.maxValue - 1) Int.maxValue" "Int.maxValue",
    "Rand.nextIntRange (Rand.seedInt 1) Int.maxValue Int.maxValue == (Rand.seedInt 1, Int.maxValue)",
    "Rand.nextUInt64 (Rand.seed 0x9E3779B97F4A7C15u64) == (Rand.seed 0x3C6EF372FE94F82Au64, 0x6E789E6AA1B965F4u64)"]
  "core module Main exposing (main)\nimport Std.Rand\n\nmain : Bool\nmain =\n  " ++
    String.intercalate "\n    && " tests ++ "\n"

private def mutations : List (String × String × String × String) :=
  [("seed_state", "seed s = Rng { state = s }", "seed s = Rng { state = UInt64.wrappingAdd s 1u64 }", raw),
   ("seedInt_state", "UInt64.wrappingFromInt n", "UInt64.wrappingAdd (UInt64.wrappingFromInt n) 1u64", wrapped),
   ("nextUInt64_step", "0x9E3779B97F4A7C15u64", "0x9E3779B97F4A7C14u64", raw),
   ("nextUInt64_step", "UInt64.lshr z 27", "UInt64.lshr z 28", raw),
   ("nextUInt32_upper", "UInt64.lshr v64 32", "UInt64.lshr v64 33", upper),
   ("nextBool_msb", "bit != 0u64", "bit == 0u64", flag),
   ("nextFloat32_grid", "UInt64.lshr v64 40", "UInt64.lshr v64 39", f32),
   ("nextFloat_grid", "9007199254740992.0", "4503599627370496.0", f64),
   ("nextIntRange_idle", "hi <= lo -> (rng, lo)", "hi <= lo -> (rng, hi)", idle),
   ("nextIntRange_modulo", "UInt64.lshr v64 1)", "UInt64.lshr v64 2)", range "(-10) 25" "(-7)"),
   ("nextIntRange_wide", "hi -> (rng, raw)", "hi -> (rng, lo)", range "Int.minValue Int.maxValue" signed),
   ("nextIntRange_fallback", "(rng, halfLo + halfHi)", "(rng, halfLo)", range "0 Int.maxValue" "4611686018427387903")]

-- A weak inequality cannot justify a strictly positive divisor. A wrapped
-- signed word is not necessarily positive. Compare at the *target* precision.
private def testBounds : IO Unit := do
  let lo := HolTerm.var "lo" .int
  let hi := HolTerm.var "hi" .int
  let x := HolTerm.var "x" .int
  let ok := fun hs g => (Thm.arithDecide hs g).toOption.isSome
  let g := HolTerm.lt (.emod x (.sub hi lo)) (.sub hi lo)
  let w := HolTy.adt "UInt64" []
  let raw := HolTerm.app (.const "UInt64.wrappingToInt" (.arrow w .int)) (.var "v" w)
  unless ok [.lt lo hi] g && !ok [.le lo hi] g && !ok [.lt hi lo] g &&
      ok [] (.inI64 raw) && !ok [] (.le (.intLit 0) raw) do throw <| IO.userError "incorrect range reasoning"
  let a := HolTerm.var "a" .float
  let b := HolTerm.var "b" holFloat32
  let div := fun v => HolTerm.isFinite (.floatDiv a (.floatLit (toString v) v))
  let mul := fun v => HolTerm.isFinite32 (.float32Bin "mul" b (.float32Lit (toString v) v))
  unless ok [.isFinite a] (div (-1.0)) && !ok [] (div 2.0) && !ok [.isFinite a] (div 0.5) &&
      !ok [.isFinite a] (div (-0.0)) && ok [.isFinite32 b] (mul 0.5) && !ok [.isFinite32 b] (mul 1.001) &&
      !ok [] (.not (.eq (.float32Lit "1e-50" 1.0e-50) (.float32Lit "0" 0.0))) &&
      !ok [] (.not (.eq (.floatLit "-0" (-0.0)) (.floatLit "0" 0.0))) do
    throw <| IO.userError "float scaling accepted unsafe inputs or lost target precision"

def run : IO Unit := do
  testBounds
  let c <- loadCorpus "Rand"
  discard <| c.requireLaw "nextIntRange_inclusive"
  testMutants c mutations
  rediscover c
  testStrictBatch c

end Xylem.Tests.RandProofs
