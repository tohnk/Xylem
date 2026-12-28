import Xylem.Pure.LlvmEmit

namespace Xylem.Pure

open Xylem.Core

/-!
Optional Layer 2 (`Pure`) Extrinsic Structural & Safety Proofs for `Xylem/Pure/LlvmEmit.lean`
(following the Layer 2 spec-light philosophy: proving high-value ABI, lifetime-erasure,
aliasing-attribute, and identifier-injectivity invariants without tautological string specs):
- `llvmTyLoop_borrow_erased`, `llvmDropName_borrow_erased`, `llvmCloneName_borrow_erased`,
  and `mangleLlvmTy_preserves_inner_borrow_distinct`: outer read-only `&'a T` lifetimes erase
  with zero LLVM representation overhead, while inner `.borrow` fields remain strictly distinct
  in `@xy_drop_*`/`@xy_clone_*` helper names (`C4-S1-1`).
- `llvmTy_fieldless_enum` & `llvmTyLoop_unboxed_wrapper`: zero-cost enum (`i32`) and wrapper lowering.
- `llvmParamAttr_borrow_readonly` & `llvmParamAttr_owned_noalias`: exact emitted pointer
  aliasing attributes (semantic non-aliasing is discharged upstream by `Ownership`/`DropReuse`).
- `llvmStructTy_nonempty`: never emits empty string or invalid empty `{}` LLVM struct types.
- `encodeLlvmIdent_injective` & `llvmFnName_injective`: module-qualified LLVM function names
  never collide (e.g., `A_M_B$f` vs `A$B_M_f`).
- `llvmFnName_prefix`, `llvmDropName_prefix`, `llvmCloneName_prefix`, `llvmParamName_prefix`.
-/

theorem llvmTy_int (prog : CoreProgram) : llvmTy prog .int = "i64" := rfl
theorem llvmTy_byte (prog : CoreProgram) : llvmTy prog .byte = "i8" := rfl
theorem llvmTy_float (prog : CoreProgram) : llvmTy prog .float = "double" := rfl
theorem llvmTy_bool (prog : CoreProgram) : llvmTy prog .bool = "i1" := rfl
theorem llvmTy_char (prog : CoreProgram) : llvmTy prog .char = "i32" := rfl
theorem llvmTy_string (prog : CoreProgram) : llvmTy prog .string = "ptr" := rfl
theorem llvmTy_unit (prog : CoreProgram) : llvmTy prog .unit = "i8" := rfl
theorem llvmTy_box (prog : CoreProgram) (e : Ty) : llvmTy prog (.box e) = "ptr" := rfl
theorem llvmTy_arenaId_packed_i64 (prog : CoreProgram) (e : Ty) : llvmTy prog (.arenaId e) = "i64" := rfl
theorem llvmTy_gcId_packed_i64 (prog : CoreProgram) (e : Ty) : llvmTy prog (.gcId e) = "i64" := rfl
theorem llvmTy_compactSlotId_packed_i64 (prog : CoreProgram) (e : Ty) : llvmTy prog (.compactSlotId e) = "i64" := rfl
theorem llvmTy_slotId_16b (prog : CoreProgram) (e : Ty) : llvmTy prog (.slotId e) = "{ i64, i32, i32 }" := rfl
theorem llvmTy_tuple_inline (prog : CoreProgram) : llvmTy prog (.tuple [.int, .float32]) = "{ i64, float }" := rfl

/-- Flat records compile directly to inline C-layout-compatible LLVM struct values (zero heap indirection). -/
theorem llvmTy_record_unboxed (prog : CoreProgram) (name : String) (mrec : MonoRecord)
    (hFind : findMonoRecord prog name = some mrec) :
    llvmTy prog (.record name) = llvmStructTy (mrec.fields.map (fun (_, ft) => llvmTyLoop 31 prog ft)) := by
  simp [llvmTy, llvmTyLoop, hFind]

/-- Zero-cost read-only lifetime erasure: `.borrow inner` lowers to the exact same LLVM type as `inner`
    (for any borrow nesting depth within `fuel`). -/
theorem llvmTyLoop_borrow_erased (fuel : Nat) (prog : CoreProgram) (inner : Ty) :
    llvmTyLoop (fuel + 1) prog (.borrow inner) = llvmTyLoop fuel prog inner := rfl

/-- Discriminating proof (`C4-S1-1`): `mangleLlvmTy` preserves inner `.borrow` tags (`Ref_`)
    so owned vs. borrow-storing containers (`(Int, String)` vs `(Int, &String)`, `Array String`
    vs `Array (&String)`, `Arena String` vs `Arena (&String)`) NEVER collide on `@xy_drop_*`
    or `@xy_clone_*` helper symbols (preventing UAF/double-free/leaks). -/
theorem mangleLlvmTy_preserves_inner_borrow_distinct :
    mangleLlvmTy (.tuple [.int, .string]) ≠ mangleLlvmTy (.tuple [.int, .borrow .string]) ∧
    llvmDropName (.tuple [.int, .string]) ≠ llvmDropName (.tuple [.int, .borrow .string]) ∧
    llvmCloneName (.tuple [.int, .string]) ≠ llvmCloneName (.tuple [.int, .borrow .string]) ∧
    llvmDropName (.array .string) ≠ llvmDropName (.array (.borrow .string)) ∧
    llvmCloneName (.array .string) ≠ llvmCloneName (.array (.borrow .string)) ∧
    llvmDropName (.arena .string) ≠ llvmDropName (.arena (.borrow .string)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- Fieldless enums always compile to bare unboxed `i32`. -/
theorem llvmTy_fieldless_enum (prog : CoreProgram) (name : String) (madt : MonoAdt)
    (hFind : findMonoAdt prog name = some madt) (hRepr : madt.repr = .fieldlessEnum) :
    llvmTy prog (.adt name) = "i32" := by
  simp [llvmTy, llvmTyLoop, hFind, hRepr]

/-- Single-constructor single-field unboxed wrappers compile identically to their inner LLVM type
    (within `fuel`). -/
theorem llvmTyLoop_unboxed_wrapper (fuel : Nat) (prog : CoreProgram) (name : String)
    (madt : MonoAdt) (inner : Ty)
    (hFind : findMonoAdt prog name = some madt) (hRepr : madt.repr = .unboxedWrapper inner) :
    llvmTyLoop (fuel + 1) prog (.adt name) = llvmTyLoop fuel prog inner := by
  simp [llvmTyLoop, hFind, hRepr]

/-- Borrowed pointer parameters always emit LLVM `ptr readonly`. -/
theorem llvmParamAttr_borrow_readonly (prog : CoreProgram) (inner : Ty)
    (hPtr : llvmTy prog (.borrow inner) = "ptr") :
    llvmParamAttr prog (.borrow inner) = "ptr readonly" := by
  simp [llvmParamAttr, hPtr, Ty.isBorrow]

/-- Uniquely owned heap-dropping pointer parameters always emit LLVM `ptr noalias`
    (the non-aliasing precondition is enforced upstream by `Ownership` and `DropReuse`). -/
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

/-- Symbol prefix invariants guaranteeing disjoint namespaces for functions, drops, clones, and params. -/
theorem llvmFnName_prefix (name : String) :
    (llvmFnName name).toList.take 7 = "@xy_fn_".toList := by
  have h : llvmFnName name = "@xy_fn_" ++ encodeLlvmIdent name := rfl
  rw [h, String.toList_append]; rfl

theorem llvmDropName_prefix (t : Ty) :
    (llvmDropName t).toList.take 9 = "@xy_drop_".toList := by
  have h : llvmDropName t = "@xy_drop_" ++ mangleLlvmTy t.unborrow := rfl
  rw [h, String.toList_append]; rfl

theorem llvmCloneName_prefix (t : Ty) :
    (llvmCloneName t).toList.take 10 = "@xy_clone_".toList := by
  have h : llvmCloneName t = "@xy_clone_" ++ mangleLlvmTy t.unborrow := rfl
  rw [h, String.toList_append]; rfl

theorem llvmParamName_prefix (name : String) :
    (llvmParamName name).toList.take 3 = "%p_".toList := by
  have h : llvmParamName name = "%p_" ++ encodeLlvmIdent name := rfl
  rw [h, String.toList_append]; rfl

/-! ### Prefix-Free Injectivity of `encodeLlvmIdent` & `llvmFnName` (`C4-1-10`, `SEAM-1-2c`) -/

private def decodeHexVal : Char -> Option Nat
  | '0' => some 0 | '1' => some 1 | '2' => some 2 | '3' => some 3
  | '4' => some 4 | '5' => some 5 | '6' => some 6 | '7' => some 7
  | '8' => some 8 | '9' => some 9 | 'A' => some 10 | 'B' => some 11
  | 'C' => some 12 | 'D' => some 13 | 'E' => some 14 | 'F' => some 15
  | _ => none

private theorem decodeHexVal_encode (n : Nat) (h : n < 16) :
    decodeHexVal (hexDigit n) = some n := by
  unfold hexDigit
  have hMod : n % 16 = n := Nat.mod_eq_of_lt h
  rw [hMod]
  match n, h with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => exact absurd h (by omega)

private def decodeLlvmChars : List Char -> Option (List Char)
  | [] => some []
  | c :: rest =>
    if c == '_' then
      match rest with
      | '_' :: rest' => (decodeLlvmChars rest').map ('_' :: ·)
      | 'M' :: '_' :: rest' => (decodeLlvmChars rest').map ('$' :: ·)
      | 'x' :: h5 :: h4 :: h3 :: h2 :: h1 :: h0 :: '_' :: rest' =>
        match decodeHexVal h5, decodeHexVal h4, decodeHexVal h3,
              decodeHexVal h2, decodeHexVal h1, decodeHexVal h0 with
        | some d5, some d4, some d3, some d2, some d1, some d0 =>
          let code := (((((d5 * 16 + d4) * 16 + d3) * 16 + d2) * 16 + d1) * 16 + d0)
          (decodeLlvmChars rest').map (Char.ofNat code :: ·)
        | _, _, _, _, _, _ => none
      | _ => none
    else if isLlvmPlainIdentChar c then
      (decodeLlvmChars rest).map (c :: ·)
    else none

private theorem decodeLlvmChars_encodeChar (c : Char) (rest : List Char) :
    decodeLlvmChars (encodeLlvmChar c ++ rest) = (decodeLlvmChars rest).map (c :: ·) := by
  unfold encodeLlvmChar
  by_cases hUs : c = '_'
  · subst hUs; simp [decodeLlvmChars]
  · simp only [beq_iff_eq, hUs, ↓reduceIte]
    by_cases hDol : c = '$'
    · subst hDol; simp [decodeLlvmChars]
    · simp only [hDol, ↓reduceIte]
      by_cases hPlain : isLlvmPlainIdentChar c = true
      · simp only [hPlain, ↓reduceIte, List.cons_append, List.nil_append]
        conv => lhs; unfold decodeLlvmChars
        simp [hUs, hPlain]
      · simp only [hPlain, Bool.false_eq_true, ↓reduceIte, encodeLlvmChar.hexChars, List.cons_append]
        conv => lhs; unfold decodeLlvmChars
        simp only [beq_self_eq_true, ↓reduceIte, List.nil_append]
        have hLt : c.toNat < 16777216 := by
          have hVal := c.valid
          rcases hVal with h1 | h2 <;> simp only [Char.toNat] <;> omega
        have hd0 := decodeHexVal_encode (c.toNat % 16) (Nat.mod_lt _ (by decide))
        have hd1 := decodeHexVal_encode (c.toNat / 16 % 16) (Nat.mod_lt _ (by decide))
        have hd2 := decodeHexVal_encode (c.toNat / 16 / 16 % 16) (Nat.mod_lt _ (by decide))
        have hd3 := decodeHexVal_encode (c.toNat / 16 / 16 / 16 % 16) (Nat.mod_lt _ (by decide))
        have hd4 := decodeHexVal_encode (c.toNat / 16 / 16 / 16 / 16 % 16) (Nat.mod_lt _ (by decide))
        have hd5 := decodeHexVal_encode (c.toNat / 16 / 16 / 16 / 16 / 16 % 16) (Nat.mod_lt _ (by decide))
        rw [hd5, hd4, hd3, hd2, hd1, hd0]
        dsimp only
        have hReconstruct :
            ((((((c.toNat / 16 / 16 / 16 / 16 / 16 % 16) * 16 +
                 (c.toNat / 16 / 16 / 16 / 16 % 16)) * 16 +
                 (c.toNat / 16 / 16 / 16 % 16)) * 16 +
                 (c.toNat / 16 / 16 % 16)) * 16 +
                 (c.toNat / 16 % 16)) * 16 +
                 (c.toNat % 16)) = c.toNat := by omega
        rw [hReconstruct, Char.ofNat_toNat]

private theorem decodeLlvmChars_flatMap :
    ∀ cs : List Char, decodeLlvmChars (cs.flatMap encodeLlvmChar) = some cs
  | [] => rfl
  | c :: rest => by
    simp only [List.flatMap_cons]
    rw [decodeLlvmChars_encodeChar, decodeLlvmChars_flatMap rest]
    rfl

/-- `encodeLlvmIdent` is strictly injective over ALL Lean `String`s (zero collisions possible). -/
theorem encodeLlvmIdent_injective (s1 s2 : String)
    (hEq : encodeLlvmIdent s1 = encodeLlvmIdent s2) : s1 = s2 := by
  unfold encodeLlvmIdent at hEq
  have hList : s1.toList.flatMap encodeLlvmChar = s2.toList.flatMap encodeLlvmChar := by
    have := congrArg String.toList hEq
    simpa [String.toList_ofList] using this
  have hDec : decodeLlvmChars (s1.toList.flatMap encodeLlvmChar) =
              decodeLlvmChars (s2.toList.flatMap encodeLlvmChar) := congrArg decodeLlvmChars hList
  rw [decodeLlvmChars_flatMap, decodeLlvmChars_flatMap] at hDec
  injection hDec with hCs
  exact String.ext_iff.mpr hCs

/-- `llvmFnName` is strictly injective over ALL canonical function names (e.g., `A_M_B$f` ≠ `A$B_M_f`). -/
theorem llvmFnName_injective (n1 n2 : String)
    (hEq : llvmFnName n1 = llvmFnName n2) : n1 = n2 := by
  have h1 : llvmFnName n1 = "@xy_fn_" ++ encodeLlvmIdent n1 := rfl
  have h2 : llvmFnName n2 = "@xy_fn_" ++ encodeLlvmIdent n2 := rfl
  rw [h1, h2] at hEq
  have hList : ("@xy_fn_" ++ encodeLlvmIdent n1).toList = ("@xy_fn_" ++ encodeLlvmIdent n2).toList :=
    congrArg String.toList hEq
  simp only [String.toList_append, List.append_cancel_left_eq] at hList
  exact encodeLlvmIdent_injective n1 n2 (String.ext_iff.mpr hList)

private theorem takeWhile_ne_dot_append {a b : List Char}
    (hNoDot : ∀ c ∈ a, c ≠ '.') :
    List.takeWhile (fun c => c != '.') (a ++ '.' :: b) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    have hx : (x != '.') = true := by
      have hne := hNoDot x (List.mem_cons_self ..)
      simp [hne]
    have hxs : ∀ c ∈ xs, c ≠ '.' := fun c hc => hNoDot c (List.mem_cons_of_mem x hc)
    simp only [List.cons_append, List.takeWhile, hx, ih hxs]

private theorem digitChar_ne_dot : ∀ n : Nat, Nat.digitChar n ≠ '.'
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => by decide
  | _ + 16 => by simp [Nat.digitChar]

private theorem toDigitsCore_ne_dot (fuel n : Nat) (acc : List Char)
    (hAcc : ∀ c ∈ acc, c ≠ '.') :
    ∀ c ∈ Nat.toDigitsCore 10 fuel n acc, c ≠ '.' := by
  induction fuel generalizing n acc with
  | zero => exact hAcc
  | succ f ih =>
    simp only [Nat.toDigitsCore]
    split
    · intro c hc
      rcases List.mem_cons.mp hc with rfl | hmem
      · exact digitChar_ne_dot _
      · exact hAcc c hmem
    · exact ih _ _ (fun c hc => by
        rcases List.mem_cons.mp hc with rfl | hmem
        · exact digitChar_ne_dot _
        · exact hAcc c hmem)

private theorem nat_toString_no_dot (n : Nat) : ∀ c ∈ (toString n).toList, c ≠ '.' := by
  have h : toString n = String.ofList (Nat.toDigitsCore 10 (n + 1) n []) := rfl
  rw [h, String.toList_ofList]
  exact toDigitsCore_ne_dot (n + 1) n [] (fun _ hc => nomatch hc)

/-- Delimited SSA register names (`%<pfx>.<id>`) preserve the trailing decimal ID suffix across
    arbitrary prefixes (ruling out digit-suffix collisions like `%tag32`+`101` vs `%tag`+`32101`
    or `%ord1`+`6` vs `%ord`+`16`). -/
theorem formatFreshReg_eq_implies_id_str_eq (p1 p2 : String) (n1 n2 : Nat)
    (hEq : formatFreshReg p1 n1 = formatFreshReg p2 n2) :
    toString n1 = toString n2 := by
  unfold formatFreshReg at hEq
  have hRev : ((("%" ++ p1 ++ "." ++ toString n1).toList).reverse) =
              ((("%" ++ p2 ++ "." ++ toString n2).toList).reverse) :=
    congrArg (fun s => s.toList.reverse) hEq
  simp only [String.toList_append, List.reverse_append] at hRev
  have hDot : ".".toList.reverse = ['.'] := rfl
  rw [hDot] at hRev
  have h1 : ∀ c ∈ (toString n1).toList.reverse, c ≠ '.' := fun c hc =>
    nat_toString_no_dot n1 c (List.mem_reverse.mp hc)
  have h2 : ∀ c ∈ (toString n2).toList.reverse, c ≠ '.' := fun c hc =>
    nat_toString_no_dot n2 c (List.mem_reverse.mp hc)
  have hTake := congrArg (List.takeWhile (fun c => c != '.')) hRev
  simp only [List.cons_append, List.nil_append] at hTake
  rw [takeWhile_ne_dot_append h1, takeWhile_ne_dot_append h2] at hTake
  exact String.ext_iff.mpr (List.reverse_inj.mp hTake)

/-- Same collision-freedom guarantee for basic block labels (`<pfx>.<id>`). -/
theorem formatFreshLbl_eq_implies_id_str_eq (p1 p2 : String) (n1 n2 : Nat)
    (hEq : formatFreshLbl p1 n1 = formatFreshLbl p2 n2) :
    toString n1 = toString n2 := by
  unfold formatFreshLbl at hEq
  have hRev : (((p1 ++ "." ++ toString n1).toList).reverse) =
              (((p2 ++ "." ++ toString n2).toList).reverse) :=
    congrArg (fun s => s.toList.reverse) hEq
  simp only [String.toList_append, List.reverse_append] at hRev
  have hDot : ".".toList.reverse = ['.'] := rfl
  rw [hDot] at hRev
  have h1 : ∀ c ∈ (toString n1).toList.reverse, c ≠ '.' := fun c hc =>
    nat_toString_no_dot n1 c (List.mem_reverse.mp hc)
  have h2 : ∀ c ∈ (toString n2).toList.reverse, c ≠ '.' := fun c hc =>
    nat_toString_no_dot n2 c (List.mem_reverse.mp hc)
  have hTake := congrArg (List.takeWhile (fun c => c != '.')) hRev
  simp only [List.cons_append, List.nil_append] at hTake
  rw [takeWhile_ne_dot_append h1, takeWhile_ne_dot_append h2] at hTake
  exact String.ext_iff.mpr (List.reverse_inj.mp hTake)

theorem formatFreshReg_concrete_no_collision :
    formatFreshReg "tag32" 101 ≠ formatFreshReg "tag" 32101 ∧
    formatFreshReg "ord1" 6 ≠ formatFreshReg "ord" 16 := by
  exact ⟨by decide, by decide⟩

end Xylem.Pure
