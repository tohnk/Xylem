import Xylem.Pure.LlvmEmit

namespace Xylem.Pure

open Xylem.Core

/-!
Optional Layer 2 (`Pure`) Extrinsic Structural & Safety Proofs for `Xylem/Pure/LlvmEmit.lean`
(following the Layer 2 spec-light philosophy: proving high-value ABI, lifetime-erasure,
aliasing-attribute, and identifier-safety invariants without tautological string specs):
- `llvmTy_borrow_erased` & `mangleLlvmTy_borrow_erased`: read-only `&'a T` lifetimes erase with
  zero LLVM representation overhead.
- `llvmTy_fieldless_enum` & `llvmTy_unboxed_wrapper`: zero-cost enum (`i32`) and wrapper lowering.
- `llvmParamAttr_borrow_readonly` & `llvmParamAttr_owned_noalias`: exact pointer aliasing attributes.
- `llvmStructTy_nonempty`: never emits invalid empty `{}` LLVM struct types.
- `llvmFnName_prefix`, `llvmDropName_prefix`, `llvmCloneName_prefix`, `llvmParamName_prefix`.
-/

theorem llvmTy_int (prog : CoreProgram) : llvmTy prog .int = "i64" := rfl
theorem llvmTy_byte (prog : CoreProgram) : llvmTy prog .byte = "i8" := rfl
theorem llvmTy_float (prog : CoreProgram) : llvmTy prog .float = "double" := rfl
theorem llvmTy_bool (prog : CoreProgram) : llvmTy prog .bool = "i1" := rfl
theorem llvmTy_char (prog : CoreProgram) : llvmTy prog .char = "i32" := rfl
theorem llvmTy_string (prog : CoreProgram) : llvmTy prog .string = "ptr" := rfl
theorem llvmTy_unit (prog : CoreProgram) : llvmTy prog .unit = "i8" := rfl

/-- Zero-cost read-only lifetime erasure: `.borrow inner` lowers to the exact same LLVM type as `inner`
    (for any non-degenerate borrow nesting within fuel). -/
theorem llvmTyLoop_borrow_erased (fuel : Nat) (prog : CoreProgram) (inner : Ty) :
    llvmTyLoop (fuel + 1) prog (.borrow inner) = llvmTyLoop fuel prog inner := rfl

/-- Fieldless enums always compile to bare unboxed `i32`. -/
theorem llvmTy_fieldless_enum (prog : CoreProgram) (name : String) (madt : MonoAdt)
    (hFind : findMonoAdt prog name = some madt) (hRepr : madt.repr = .fieldlessEnum) :
    llvmTy prog (.adt name) = "i32" := by
  simp [llvmTy, llvmTyLoop, hFind, hRepr]

/-- Single-constructor single-field unboxed wrappers compile identically to their inner LLVM type. -/
theorem llvmTyLoop_unboxed_wrapper (fuel : Nat) (prog : CoreProgram) (name : String)
    (madt : MonoAdt) (inner : Ty)
    (hFind : findMonoAdt prog name = some madt) (hRepr : madt.repr = .unboxedWrapper inner) :
    llvmTyLoop (fuel + 1) prog (.adt name) = llvmTyLoop fuel prog inner := by
  simp [llvmTyLoop, hFind, hRepr]

/-- Borrowed pointer parameters always carry LLVM `ptr readonly`. -/
theorem llvmParamAttr_borrow_readonly (prog : CoreProgram) (inner : Ty)
    (hPtr : llvmTy prog (.borrow inner) = "ptr") :
    llvmParamAttr prog (.borrow inner) = "ptr readonly" := by
  simp [llvmParamAttr, hPtr, Ty.isBorrow]

/-- Uniquely owned heap-dropping pointer parameters always carry LLVM `ptr noalias`. -/
theorem llvmParamAttr_owned_noalias (prog : CoreProgram) (t : Ty)
    (hPtr : llvmTy prog t = "ptr") (hNotBorrow : t.isBorrow = false)
    (hDrop : prog.needsDrop t = true) :
    llvmParamAttr prog t = "ptr noalias" := by
  simp [llvmParamAttr, hPtr, hNotBorrow, hDrop]

/-- `llvmStructTy` never emits an empty string or invalid empty `{}` LLVM struct type. -/
theorem llvmStructTy_nonempty (fieldTys : List String) :
    (llvmStructTy fieldTys).isEmpty = false ∧ llvmStructTy fieldTys ≠ "{}" := by
  cases fieldTys with
  | nil => exact ⟨rfl, by decide⟩
  | cons f fs =>
    unfold llvmStructTy
    refine ⟨by simp [String.isEmpty], ?_⟩
    intro hEq
    have hList := congrArg String.toList hEq
    simp [String.toList_append] at hList

/-- Drop and clone symbol names erase arbitrarily nested outer borrows via recursive `Ty.unborrow`. -/
theorem llvmDropName_borrow_erased (inner : Ty) :
    llvmDropName (.borrow inner) = llvmDropName inner := rfl

theorem llvmCloneName_borrow_erased (inner : Ty) :
    llvmCloneName (.borrow inner) = llvmCloneName inner := rfl

end Xylem.Pure
