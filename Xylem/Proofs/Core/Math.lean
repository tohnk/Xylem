import Std.Tactic.BVDecide
import Xylem.Core.Eval
import Xylem.Core.HolNumbers

/-! The four `Float[32].min` / `.max` definitions and their safety
conditions. No hypothesis about the rounding of arithmetic operations or
ordering of NaNs is needed: a comparison selects one of two finite inputs. -/
namespace Xylem.Core

/-- Check the actual HOL bodies, including argument order and tie choice. -/
theorem floatSelectDef_body (f32 max : Bool) :
    let ty := if f32 then holFloat32 else HolTy.float
    let a := HolTerm.var "a" ty
    let b := HolTerm.var "b" ty
    let le := if f32 then HolTerm.float32Le else HolTerm.floatLe
    (floatSelectDef f32 max).params = [("a", ty), ("b", ty)] ∧
    (floatSelectDef f32 max).body = .ite (if max then le b a else le a b) a b := by
  exact ⟨rfl, rfl⟩

theorem eval_select64 (a b : Float) (ha : (a.isNaN || a.isInf) = false) (hb : (b.isNaN || b.isInf) = false) :
    evalBinary (.floatMathBin false .min) (.float a) (.float b) = .ok (.float (if a ≤ b then a else b)) ∧
    evalBinary (.floatMathBin false .max) (.float a) (.float b) = .ok (.float (if b ≤ a then a else b)) := by
  change checkFiniteFloat (if a ≤ b then a else b) = _ ∧ checkFiniteFloat (if b ≤ a then a else b) = _
  constructor <;> split <;> simp [checkFiniteFloat, ha, hb]

theorem eval_select32 (a b : Float32) (ha : (a.isNaN || a.isInf) = false) (hb : (b.isNaN || b.isInf) = false) :
    evalBinary (.floatMathBin true .min) (.float32 a) (.float32 b) = .ok (.float32 (if a ≤ b then a else b)) ∧
    evalBinary (.floatMathBin true .max) (.float32 a) (.float32 b) = .ok (.float32 (if b ≤ a then a else b)) := by
  change checkFiniteFloat32 (if a ≤ b then a else b) = _ ∧ checkFiniteFloat32 (if b ≤ a then a else b) = _
  constructor <;> split <;> simp [checkFiniteFloat32, ha, hb]

end Xylem.Core

namespace Xylem.Core.Color

/-- Interpret the `colorPackRgba8_order` bit equation. Its four inputs
    are the outputs of the channel converter, not arbitrary 32-bit words. -/
def pack (r g b a : UInt32) := (r ||| (g <<< 8)) ||| ((b <<< 16) ||| (a <<< 24))

theorem lanes (r g b a : UInt32) (hr : r ≤ 255) (hg : g ≤ 255) (hb : b ≤ 255) (ha : a ≤ 255) :
    let p := pack r g b a
    p &&& 255 = r ∧ (p >>> 8) &&& 255 = g ∧ (p >>> 16) &&& 255 = b ∧ p >>> 24 = a := by
  unfold pack
  dsimp only
  bv_decide

end Xylem.Core.Color
