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
- `encodeLlvmIdent_injective`, `llvmFnName_injective`, `mangleLlvmTy_injective`,
  `llvmDropName_injective_unborrow`, `llvmCloneName_injective_unborrow`, and
  `llvmSymbol_namespaces_disjoint`: global collision-freedom across ALL 41 `Ty` constructors,
  all module-qualified function names, and all `@xy_fn_`/`@xy_clo_`/`@xy_vtab_`/`@xy_drop_`/`@xy_clone_`
  symbol namespaces.
- `alignUp_*`, `structAbiLayout_pos`, `tyAbiLayout_pos`, `tyOwnsHeap_*`, and
  `checkTyRepresentable_*`: LP64 ABI alignment/non-zero-size invariants, Stage 2–7 heap-ownership
  classification, and fail-closed unboxed-cycle/depth rejection.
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

/-! ### Global Structural Injectivity of `mangleLlvmTy`, `llvmDropName`, and `llvmCloneName` -/

private def isLlvmDigit (c : Char) : Bool :=
  '0' <= c && c <= '9'

private def parseLlvmNatGo (acc : Nat) : List Char -> Nat × List Char
  | c :: rest =>
    if isLlvmDigit c then
      parseLlvmNatGo (acc * 10 + (c.toNat - '0'.toNat)) rest
    else (acc, c :: rest)
  | [] => (acc, [])

private theorem llvmDigitChar_parse (d : Nat) (hd : d < 10) :
    isLlvmDigit (Nat.digitChar d) = true ∧ (Nat.digitChar d).toNat - '0'.toNat = d := by
  match d with
  | 0 => decide | 1 => decide | 2 => decide | 3 => decide | 4 => decide
  | 5 => decide | 6 => decide | 7 => decide | 8 => decide | 9 => decide
  | _ + 10 => omega

private theorem parseLlvmNatGo_toDigitsCore (fuel n : Nat) (ds : List Char) (hLt : n < fuel) :
    parseLlvmNatGo 0 (Nat.toDigitsCore 10 fuel n ds) = parseLlvmNatGo n ds := by
  induction fuel generalizing n ds with
  | zero => omega
  | succ fuel' ih =>
    unfold Nat.toDigitsCore; dsimp only
    have ⟨hDig, hVal⟩ := llvmDigitChar_parse (n % 10) (Nat.mod_lt n (by decide))
    split
    · rename_i hDiv0
      simp only [parseLlvmNatGo, hDig, ↓reduceIte, hVal, Nat.zero_mul, Nat.zero_add]
      have hEq : n % 10 = n := by omega
      rw [hEq]
    · rename_i hDivNe
      rw [ih (n / 10) (Nat.digitChar (n % 10) :: ds) (by omega)]
      simp only [parseLlvmNatGo, hDig, ↓reduceIte, hVal]
      have hEq : n / 10 * 10 + n % 10 = n := by omega
      rw [hEq]

private theorem parseLlvmNat_toString (n : Nat) (sep : Char) (rest : List Char)
    (hSep : isLlvmDigit sep = false) :
    parseLlvmNatGo 0 ((toString n).toList ++ sep :: rest) = (n, sep :: rest) := by
  have hStr : (toString n).toList = Nat.toDigitsCore 10 (n + 1) n [] := by
    change (Nat.repr n).toList = _; unfold Nat.repr Nat.toDigits; simp [String.toList_ofList]
  have hApp : Nat.toDigitsCore 10 (n + 1) n [] ++ sep :: rest =
              Nat.toDigitsCore 10 (n + 1) n (sep :: rest) := by
    have hGen : ∀ (f m : Nat) (acc tail : List Char),
        Nat.toDigitsCore 10 f m acc ++ tail = Nat.toDigitsCore 10 f m (acc ++ tail) := by
      intro f; induction f with
      | zero => intro _ _ _; rfl
      | succ f' ih =>
        intro m acc tail; unfold Nat.toDigitsCore; dsimp only
        split
        · rfl
        · exact ih (m / 10) (Nat.digitChar (m % 10) :: acc) tail
    simpa using hGen (n + 1) n [] (sep :: rest)
  rw [hStr, hApp, parseLlvmNatGo_toDigitsCore (n + 1) n (sep :: rest) (Nat.lt_succ_self n)]
  simp [parseLlvmNatGo, hSep]

private def parseLlvmLenStr (cs : List Char) : Option (String × List Char) :=
  let (len, rem) := parseLlvmNatGo 0 cs
  match rem with
  | '_' :: tail =>
    if tail.length >= len then
      some (String.ofList (tail.take len), tail.drop len)
    else none
  | _ => none

private theorem parseLlvmLenStr_roundtrip (s : String) (rest : List Char) :
    parseLlvmLenStr ((toString s.length).toList ++ '_' :: (s.toList ++ rest)) = some (s, rest) := by
  unfold parseLlvmLenStr
  rw [parseLlvmNat_toString s.length '_' (s.toList ++ rest) (by decide)]
  dsimp only
  have hLen : s.length = s.toList.length := by rw [String.length_toList]
  have hTake : (s.toList ++ rest).take s.length = s.toList := by rw [hLen]; exact List.take_left
  have hDrop : (s.toList ++ rest).drop s.length = rest := by rw [hLen]; exact List.drop_left
  simp only
  rw [hTake, hDrop]
  simp [hLen]

private def parseLlvmSep {α : Type} (parseOne : List Char -> Option (α × List Char)) :
    Nat -> List Char -> Option (List α × List Char)
  | 0, rem => some ([], rem)
  | 1, rem =>
    match parseOne rem with
    | some (x, r1) => some ([x], r1)
    | none => none
  | cnt' + 2, rem =>
    match parseOne rem with
    | some (x, '_' :: r1) =>
      match parseLlvmSep parseOne (cnt' + 1) r1 with
      | some (xs, r2) => some (x :: xs, r2)
      | none => none
    | _ => none

private def parseLlvmUnary (parseOne : List Char -> Option (Ty × List Char))
    (mk : Ty -> Ty) (r : List Char) : Option (Ty × List Char) :=
  match parseOne r with
  | some (e, '_' :: 'E' :: r2) => some (mk e, r2)
  | _ => none

private def parseLlvmToBinary (parseOne : List Char -> Option (Ty × List Char))
    (mk : Ty -> Ty -> Ty) (r : List Char) : Option (Ty × List Char) :=
  match parseOne r with
  | some (a, '_' :: 'T' :: 'o' :: '_' :: r1) =>
    match parseOne r1 with
    | some (b, '_' :: 'E' :: r2) => some (mk a b, r2)
    | _ => none
  | _ => none

private def parseMangleLlvmTy (fuel : Nat) (cs : List Char) : Option (Ty × List Char) :=
  match fuel with
  | 0 => none
  | fuel' + 1 =>
    match cs with
    | 'I' :: 'n' :: 't' :: '3' :: '2' :: r => some (.int32, r)
    | 'I' :: 'n' :: 't' :: r => some (.int, r)
    | 'U' :: r =>
      match r with
      | 'I' :: 'n' :: 't' :: '3' :: '2' :: r1 => some (.uint32, r1)
      | 'I' :: 'n' :: 't' :: '6' :: '4' :: r1 => some (.uint64, r1)
      | 'n' :: 'i' :: 't' :: r1 => some (.unit, r1)
      | _ => none
    | 'B' :: r =>
      match r with
      | 'y' :: 't' :: 'e' :: r1 => some (.byte, r1)
      | 'o' :: 'o' :: 'l' :: r1 => some (.bool, r1)
      | 'o' :: 'x' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .box r1
      | _ => none
    | 'F' :: r =>
      match r with
      | 'l' :: 'o' :: 'a' :: 't' :: '3' :: '2' :: r1 => some (.float32, r1)
      | 'l' :: 'o' :: 'a' :: 't' :: r1 => some (.float, r1)
      | 'i' :: 'l' :: 'e' :: r1 => some (.file, r1)
      | 'n' :: r1 =>
        let (cnt, r2) := parseLlvmNatGo 0 r1
        match r2 with
        | '_' :: r3 =>
          match parseLlvmSep (parseMangleLlvmTy fuel') cnt r3 with
          | some (ps, '_' :: 'R' :: 'e' :: 't' :: '_' :: r4) =>
            match parseMangleLlvmTy fuel' r4 with
            | some (ret, '_' :: 'E' :: r5) => some (.fn ps ret, r5)
            | _ => none
          | _ => none
        | _ => none
      | _ => none
    | 'V' :: r =>
      match r with
      | 'e' :: 'c' :: '2' :: r1 => some (.vec2, r1)
      | 'e' :: 'c' :: '3' :: r1 => some (.vec3, r1)
      | 'e' :: 'c' :: '4' :: r1 => some (.vec4, r1)
      | _ => none
    | 'C' :: r =>
      match r with
      | 'h' :: 'a' :: 'r' :: r1 => some (.char, r1)
      | 'o' :: 'n' :: 's' :: 'o' :: 'l' :: 'e' :: r1 => some (.console, r1)
      | 'S' :: 'M' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .compactSlotMap r1
      | 'S' :: 'M' :: 'I' :: 'd' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .compactSlotId r1
      | _ => none
    | 'S' :: r =>
      match r with
      | 't' :: 'r' :: 'i' :: 'n' :: 'g' :: r1 => some (.string, r1)
      | 't' :: 'r' :: 'S' :: 'l' :: 'c' :: r1 => some (.strSlice, r1)
      | 'l' :: 'c' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .slice r1
      | 'M' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .slotMap r1
      | 'M' :: 'I' :: 'd' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .slotId r1
      | 'e' :: 'c' :: 'M' :: '_' :: r1 => parseLlvmToBinary (parseMangleLlvmTy fuel') .secondaryMap r1
      | 'c' :: 'o' :: 'p' :: 'e' :: r1 => some (.scope, r1)
      | 'n' :: 'd' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .sender r1
      | _ => none
    | 'G' :: r =>
      match r with
      | 'c' :: 'A' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .gcArena r1
      | 'c' :: 'I' :: 'd' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .gcId r1
      | _ => none
    | 'T' :: 'u' :: 'p' :: r =>
      let (cnt, r1) := parseLlvmNatGo 0 r
      match r1 with
      | '_' :: r2 =>
        match parseLlvmSep (parseMangleLlvmTy fuel') cnt r2 with
        | some (es, '_' :: 'E' :: r3) => some (.tuple es, r3)
        | _ => none
      | _ => none
    | 'A' :: r =>
      match r with
      | 'r' :: 'r' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .array r1
      | 'r' :: 'n' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .arena r1
      | 'r' :: 'n' :: 'I' :: 'd' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .arenaId r1
      | 'w' :: 't' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .awaiter r1
      | 'd' :: 't' :: r1 =>
        match parseLlvmLenStr r1 with
        | some (enc, r2) =>
          match decodeLlvmChars enc.toList with
          | some cs => some (.adt (String.ofList cs), r2)
          | none => none
        | none => none
      | _ => none
    | 'R' :: r =>
      match r with
      | 'c' :: 'v' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .receiver r1
      | 'e' :: 'p' :: '_' :: r1 => parseLlvmUnary (parseMangleLlvmTy fuel') .reply r1
      | 'e' :: 'q' :: 'S' :: '_' :: r1 => parseLlvmToBinary (parseMangleLlvmTy fuel') .reqSender r1
      | 'e' :: 'q' :: 'R' :: '_' :: r1 => parseLlvmToBinary (parseMangleLlvmTy fuel') .reqReceiver r1
      | 'e' :: 'f' :: '_' :: r1 =>
        match parseMangleLlvmTy fuel' r1 with
        | some (inner, r2) => some (.borrow inner, r2)
        | none => none
      | 'e' :: 'c' :: r1 =>
        match parseLlvmLenStr r1 with
        | some (enc, r2) =>
          match decodeLlvmChars enc.toList with
          | some cs => some (.record (String.ofList cs), r2)
          | none => none
        | none => none
      | _ => none
    | _ => none

private def ValidLlvmTail (rest : List Char) : Prop :=
  rest = [] ∨ rest.head? = some '_'

mutual
  private def llvmTyListDepth : List Ty -> Nat
    | [] => 0
    | t :: ts => Nat.max (llvmTyDepth t) (llvmTyListDepth ts)

  private def llvmTyDepth : Ty -> Nat
    | .array e | .slice e | .box e | .arena e | .arenaId e
    | .slotMap e | .slotId e | .compactSlotMap e | .compactSlotId e
    | .gcArena e | .gcId e | .sender e | .receiver e | .reply e
    | .awaiter e | .borrow e => llvmTyDepth e + 1
    | .secondaryMap k v | .reqSender k v | .reqReceiver k v =>
      Nat.max (llvmTyDepth k) (llvmTyDepth v) + 1
    | .tuple es => llvmTyListDepth es + 1
    | .fn ps r => Nat.max (llvmTyListDepth ps) (llvmTyDepth r) + 1
    | _ => 1
end

mutual
  private theorem parseMangleLlvmTyList_roundtrip :
      ∀ (ts : List Ty) (tail : List Char) (F : Nat),
      ValidLlvmTail tail ->
      llvmTyListDepth ts ≤ F ->
      parseLlvmSep (parseMangleLlvmTy F) ts.length ((mangleLlvmTyList ts).toList ++ tail) = some (ts, tail)
    | [], tail, _, _, _ => rfl
    | [t0], tail, F, hTail, hLe => by
      simp only [mangleLlvmTyList, List.length_singleton, parseLlvmSep]
      have h0 : llvmTyDepth t0 ≤ F := by simpa [llvmTyListDepth] using hLe
      rw [parseMangleLlvmTy_roundtrip t0 tail F hTail h0]
    | t0 :: t1 :: trest, tail, F, hTail, hLe => by
      simp only [mangleLlvmTyList]
      have hStr : (mangleLlvmTy t0 ++ "_" ++ mangleLlvmTyList (t1 :: trest)).toList ++ tail =
          (mangleLlvmTy t0).toList ++ '_' :: ((mangleLlvmTyList (t1 :: trest)).toList ++ tail) := by
        simp [String.toList_append, List.append_assoc]
      rw [hStr]
      simp only [List.length_cons, parseLlvmSep]
      have hMax : Nat.max (llvmTyDepth t0) (llvmTyListDepth (t1 :: trest)) ≤ F := by
        simpa [llvmTyListDepth] using hLe
      have h0 : llvmTyDepth t0 ≤ F := Nat.le_trans (Nat.le_max_left _ _) hMax
      have hR : llvmTyListDepth (t1 :: trest) ≤ F := Nat.le_trans (Nat.le_max_right _ _) hMax
      rw [parseMangleLlvmTy_roundtrip t0 ('_' :: ((mangleLlvmTyList (t1 :: trest)).toList ++ tail))
          F (Or.inr rfl) h0]
      simp only
      have hSub := parseMangleLlvmTyList_roundtrip (t1 :: trest) tail F hTail hR
      simp only [List.length_cons] at hSub
      rw [hSub]

  private theorem parseMangleLlvmTy_roundtrip :
      ∀ (t : Ty) (rest : List Char) (F : Nat),
      ValidLlvmTail rest ->
      llvmTyDepth t ≤ F ->
      parseMangleLlvmTy F ((mangleLlvmTy t).toList ++ rest) = some (t, rest)
    | .int, rest, F, hRest, hLe => by
      cases F with
      | zero => simp [llvmTyDepth] at hLe
      | succ F' =>
        rcases hRest with rfl | hHead
        · rfl
        · cases rest with
          | nil => simp at hHead
          | cons c cs => simp only [List.head?_cons, Option.some.injEq] at hHead; subst hHead; rfl
    | .int32, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .uint32, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .uint64, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .byte, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .float, rest, F, hRest, hLe => by
      cases F with
      | zero => simp [llvmTyDepth] at hLe
      | succ F' =>
        rcases hRest with rfl | hHead
        · rfl
        · cases rest with
          | nil => simp at hHead
          | cons c cs => simp only [List.head?_cons, Option.some.injEq] at hHead; subst hHead; rfl
    | .float32, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .vec2, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .vec3, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .vec4, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .bool, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .char, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .string, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .unit, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .console, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .file, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .strSlice, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .scope, rest, F, _, hLe => by cases F with | zero => simp [llvmTyDepth] at hLe | succ _ => rfl
    | .array e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.array e)).toList ++ rest =
            'A' :: 'r' :: 'r' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .slice e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.slice e)).toList ++ rest =
            'S' :: 'l' :: 'c' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .box e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.box e)).toList ++ rest =
            'B' :: 'o' :: 'x' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .arena e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.arena e)).toList ++ rest =
            'A' :: 'r' :: 'n' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .arenaId e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.arenaId e)).toList ++ rest =
            'A' :: 'r' :: 'n' :: 'I' :: 'd' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .slotMap e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.slotMap e)).toList ++ rest =
            'S' :: 'M' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .slotId e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.slotId e)).toList ++ rest =
            'S' :: 'M' :: 'I' :: 'd' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .compactSlotMap e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.compactSlotMap e)).toList ++ rest =
            'C' :: 'S' :: 'M' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .compactSlotId e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.compactSlotId e)).toList ++ rest =
            'C' :: 'S' :: 'M' :: 'I' :: 'd' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .secondaryMap k v, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hMax : Nat.max (llvmTyDepth k) (llvmTyDepth v) ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hk : llvmTyDepth k ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hv : llvmTyDepth v ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleLlvmTy (.secondaryMap k v)).toList ++ rest =
            'S' :: 'e' :: 'c' :: 'M' :: '_' :: ((mangleLlvmTy k).toList ++
              '_' :: 'T' :: 'o' :: '_' :: ((mangleLlvmTy v).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmToBinary]
        rw [parseMangleLlvmTy_roundtrip k ('_' :: 'T' :: 'o' :: '_' :: ((mangleLlvmTy v).toList ++ '_' :: 'E' :: rest))
            F' (Or.inr rfl) hk]
        simp only
        rw [parseMangleLlvmTy_roundtrip v ('_' :: 'E' :: rest) F' (Or.inr rfl) hv]; rfl
    | .gcArena e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.gcArena e)).toList ++ rest =
            'G' :: 'c' :: 'A' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .gcId e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.gcId e)).toList ++ rest =
            'G' :: 'c' :: 'I' :: 'd' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .sender e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.sender e)).toList ++ rest =
            'S' :: 'n' :: 'd' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .receiver e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.receiver e)).toList ++ rest =
            'R' :: 'c' :: 'v' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .reply e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.reply e)).toList ++ rest =
            'R' :: 'e' :: 'p' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .awaiter e, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth e ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.awaiter e)).toList ++ rest =
            'A' :: 'w' :: 't' :: '_' :: ((mangleLlvmTy e).toList ++ '_' :: 'E' :: rest) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmUnary]
        rw [parseMangleLlvmTy_roundtrip e ('_' :: 'E' :: rest) F' (Or.inr rfl) hSub]; rfl
    | .reqSender q r, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hMax : Nat.max (llvmTyDepth q) (llvmTyDepth r) ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hq : llvmTyDepth q ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hr : llvmTyDepth r ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleLlvmTy (.reqSender q r)).toList ++ rest =
            'R' :: 'e' :: 'q' :: 'S' :: '_' :: ((mangleLlvmTy q).toList ++
              '_' :: 'T' :: 'o' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmToBinary]
        rw [parseMangleLlvmTy_roundtrip q ('_' :: 'T' :: 'o' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest))
            F' (Or.inr rfl) hq]
        simp only
        rw [parseMangleLlvmTy_roundtrip r ('_' :: 'E' :: rest) F' (Or.inr rfl) hr]; rfl
    | .reqReceiver q r, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hMax : Nat.max (llvmTyDepth q) (llvmTyDepth r) ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hq : llvmTyDepth q ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hr : llvmTyDepth r ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleLlvmTy (.reqReceiver q r)).toList ++ rest =
            'R' :: 'e' :: 'q' :: 'R' :: '_' :: ((mangleLlvmTy q).toList ++
              '_' :: 'T' :: 'o' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy, parseLlvmToBinary]
        rw [parseMangleLlvmTy_roundtrip q ('_' :: 'T' :: 'o' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest))
            F' (Or.inr rfl) hq]
        simp only
        rw [parseMangleLlvmTy_roundtrip r ('_' :: 'E' :: rest) F' (Or.inr rfl) hr]; rfl
    | .borrow inner, rest, F, hRest, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hSub : llvmTyDepth inner ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.borrow inner)).toList ++ rest =
            'R' :: 'e' :: 'f' :: '_' :: ((mangleLlvmTy inner).toList ++ rest) := by
          simp [mangleLlvmTy, String.toList_append]
        rw [hStr]; simp only [parseMangleLlvmTy]
        rw [parseMangleLlvmTy_roundtrip inner rest F' hRest hSub]
    | .tuple es, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hEs : llvmTyListDepth es ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hStr : (mangleLlvmTy (.tuple es)).toList ++ rest =
            'T' :: 'u' :: 'p' :: ((toString es.length).toList ++ '_' ::
              ((mangleLlvmTyList es).toList ++ '_' :: 'E' :: rest)) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy]
        rw [parseLlvmNat_toString es.length '_' ((mangleLlvmTyList es).toList ++ '_' :: 'E' :: rest) (by decide)]
        simp only
        rw [parseMangleLlvmTyList_roundtrip es ('_' :: 'E' :: rest) F' (Or.inr rfl) hEs]; rfl
    | .adt n, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        let enc := encodeLlvmIdent n
        have hStr : (mangleLlvmTy (.adt n)).toList ++ rest =
            'A' :: 'd' :: 't' :: ((toString enc.length).toList ++ '_' :: (enc.toList ++ rest)) := by
          simp [mangleLlvmTy, enc, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy]
        rw [parseLlvmLenStr_roundtrip enc rest]
        simp only
        have hDec : decodeLlvmChars enc.toList = some n.toList := by
          simp only [enc, encodeLlvmIdent, String.toList_ofList]
          exact decodeLlvmChars_flatMap n.toList
        rw [hDec]; simp
    | .record n, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        let enc := encodeLlvmIdent n
        have hStr : (mangleLlvmTy (.record n)).toList ++ rest =
            'R' :: 'e' :: 'c' :: ((toString enc.length).toList ++ '_' :: (enc.toList ++ rest)) := by
          simp [mangleLlvmTy, enc, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy]
        rw [parseLlvmLenStr_roundtrip enc rest]
        simp only
        have hDec : decodeLlvmChars enc.toList = some n.toList := by
          simp only [enc, encodeLlvmIdent, String.toList_ofList]
          exact decodeLlvmChars_flatMap n.toList
        rw [hDec]; simp
    | .fn ps r, rest, F, _, hLe => by
      cases F with | zero => simp [llvmTyDepth] at hLe | succ F' =>
        have hMax : Nat.max (llvmTyListDepth ps) (llvmTyDepth r) ≤ F' := by simp only [llvmTyDepth] at hLe; omega
        have hPs : llvmTyListDepth ps ≤ F' := Nat.le_trans (Nat.le_max_left _ _) hMax
        have hR : llvmTyDepth r ≤ F' := Nat.le_trans (Nat.le_max_right _ _) hMax
        have hStr : (mangleLlvmTy (.fn ps r)).toList ++ rest =
            'F' :: 'n' :: ((toString ps.length).toList ++ '_' ::
              ((mangleLlvmTyList ps).toList ++
                '_' :: 'R' :: 'e' :: 't' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest))) := by
          simp [mangleLlvmTy, String.toList_append, List.append_assoc]
        rw [hStr]; simp only [parseMangleLlvmTy]
        rw [parseLlvmNat_toString ps.length '_'
          ((mangleLlvmTyList ps).toList ++
            '_' :: 'R' :: 'e' :: 't' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest)) (by decide)]
        simp only
        rw [parseMangleLlvmTyList_roundtrip ps
          ('_' :: 'R' :: 'e' :: 't' :: '_' :: ((mangleLlvmTy r).toList ++ '_' :: 'E' :: rest))
          F' (Or.inr rfl) hPs]
        simp only
        rw [parseMangleLlvmTy_roundtrip r ('_' :: 'E' :: rest) F' (Or.inr rfl) hR]; rfl
end

/-- **Global Structural Injectivity of `mangleLlvmTy`:**
    Two `Ty` values of arbitrary nesting depth that mangle to the same LLVM helper suffix are
    strictly identical (`t1 = t2`), covering all 41 `Ty` constructors (including inner `.borrow`). -/
theorem mangleLlvmTy_injective (t1 t2 : Ty) (h : mangleLlvmTy t1 = mangleLlvmTy t2) : t1 = t2 := by
  let F := Nat.max (llvmTyDepth t1) (llvmTyDepth t2)
  have p1 := parseMangleLlvmTy_roundtrip t1 [] F (Or.inl rfl) (Nat.le_max_left _ _)
  have p2 := parseMangleLlvmTy_roundtrip t2 [] F (Or.inl rfl) (Nat.le_max_right _ _)
  simp only [List.append_nil] at p1 p2
  rw [h] at p1
  rw [p1] at p2
  injection p2 with hPair
  exact (Prod.mk.inj hPair).1

theorem llvmDropName_injective_unborrow (t1 t2 : Ty) (h : llvmDropName t1 = llvmDropName t2) :
    t1.unborrow = t2.unborrow := by
  have h1 : llvmDropName t1 = "@xy_drop_" ++ mangleLlvmTy t1.unborrow := rfl
  have h2 : llvmDropName t2 = "@xy_drop_" ++ mangleLlvmTy t2.unborrow := rfl
  rw [h1, h2] at h
  have hList := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at hList
  exact mangleLlvmTy_injective t1.unborrow t2.unborrow (String.toList_injective hList)

theorem llvmCloneName_injective_unborrow (t1 t2 : Ty) (h : llvmCloneName t1 = llvmCloneName t2) :
    t1.unborrow = t2.unborrow := by
  have h1 : llvmCloneName t1 = "@xy_clone_" ++ mangleLlvmTy t1.unborrow := rfl
  have h2 : llvmCloneName t2 = "@xy_clone_" ++ mangleLlvmTy t2.unborrow := rfl
  rw [h1, h2] at h
  have hList := congrArg String.toList h
  simp only [String.toList_append, List.append_cancel_left_eq] at hList
  exact mangleLlvmTy_injective t1.unborrow t2.unborrow (String.toList_injective hList)

/-- **Global Symbol Namespace Disjointness:**
    `@xy_fn_*`, `@xy_clo_*`, `@xy_vtab_*`, `@xy_drop_*`, and `@xy_clone_*` are pairwise disjoint. -/
theorem llvmSymbol_namespaces_disjoint (n1 n2 : String) (t1 t2 : Ty) :
    llvmFnName n1 ≠ llvmDropName t1 ∧
    llvmFnName n1 ≠ llvmCloneName t1 ∧
    llvmDropName t1 ≠ llvmCloneName t2 ∧
    llvmFnName n1 ≠ llvmCloFnName n2 ∧
    llvmFnName n1 ≠ llvmVtabName n2 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro h; have hTake := congrArg (fun s => s.toList.take 6) h
    have hL : (llvmFnName n1).toList.take 6 = "@xy_fn".toList := by
      have : llvmFnName n1 = "@xy_fn_" ++ encodeLlvmIdent n1 := rfl; rw [this, String.toList_append]; rfl
    have hR : (llvmDropName t1).toList.take 6 = "@xy_dr".toList := by
      have : llvmDropName t1 = "@xy_drop_" ++ mangleLlvmTy t1.unborrow := rfl; rw [this, String.toList_append]; rfl
    rw [hL, hR] at hTake; cases hTake
  · intro h; have hTake := congrArg (fun s => s.toList.take 6) h
    have hL : (llvmFnName n1).toList.take 6 = "@xy_fn".toList := by
      have : llvmFnName n1 = "@xy_fn_" ++ encodeLlvmIdent n1 := rfl; rw [this, String.toList_append]; rfl
    have hR : (llvmCloneName t1).toList.take 6 = "@xy_cl".toList := by
      have : llvmCloneName t1 = "@xy_clone_" ++ mangleLlvmTy t1.unborrow := rfl; rw [this, String.toList_append]; rfl
    rw [hL, hR] at hTake; cases hTake
  · intro h; have hTake := congrArg (fun s => s.toList.take 6) h
    have hL : (llvmDropName t1).toList.take 6 = "@xy_dr".toList := by
      have : llvmDropName t1 = "@xy_drop_" ++ mangleLlvmTy t1.unborrow := rfl; rw [this, String.toList_append]; rfl
    have hR : (llvmCloneName t2).toList.take 6 = "@xy_cl".toList := by
      have : llvmCloneName t2 = "@xy_clone_" ++ mangleLlvmTy t2.unborrow := rfl; rw [this, String.toList_append]; rfl
    rw [hL, hR] at hTake; cases hTake
  · intro h; have hTake := congrArg (fun s => s.toList.take 6) h
    have hL : (llvmFnName n1).toList.take 6 = "@xy_fn".toList := by
      have : llvmFnName n1 = "@xy_fn_" ++ encodeLlvmIdent n1 := rfl; rw [this, String.toList_append]; rfl
    have hR : (llvmCloFnName n2).toList.take 6 = "@xy_cl".toList := by
      have : llvmCloFnName n2 = "@xy_clo_" ++ encodeLlvmIdent n2 := rfl; rw [this, String.toList_append]; rfl
    rw [hL, hR] at hTake; cases hTake
  · intro h; have hTake := congrArg (fun s => s.toList.take 6) h
    have hL : (llvmFnName n1).toList.take 6 = "@xy_fn".toList := by
      have : llvmFnName n1 = "@xy_fn_" ++ encodeLlvmIdent n1 := rfl; rw [this, String.toList_append]; rfl
    have hR : (llvmVtabName n2).toList.take 6 = "@xy_vt".toList := by
      have : llvmVtabName n2 = "@xy_vtab_" ++ encodeLlvmIdent n2 := rfl; rw [this, String.toList_append]; rfl
    rw [hL, hR] at hTake; cases hTake

/-! ### Stage 2–7 LLVM ABI Layout, Alignment, Heap Ownership & Representability Invariants -/

theorem llvmTy_stage2_7_primitives (prog : CoreProgram) (e : Ty) :
    llvmTy prog .int32 = "i32" ∧
    llvmTy prog .uint32 = "i32" ∧
    llvmTy prog .uint64 = "i64" ∧
    llvmTy prog .float32 = "float" ∧
    llvmTy prog .vec2 = "<2 x float>" ∧
    llvmTy prog .vec3 = "<3 x float>" ∧
    llvmTy prog .vec4 = "<4 x float>" ∧
    llvmTy prog (.slice e) = "{ ptr, i64 }" ∧
    llvmTy prog .strSlice = "{ ptr, i64 }" ∧
    llvmTy prog .scope = "ptr" :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tyOwnsHeap_go_fuel_zero_true (prog : CoreProgram) (visited : List String) (t : Ty) :
    tyOwnsHeap.go prog 0 visited t = true := rfl

theorem tyOwnsHeap_non_heap_primitives_false (prog : CoreProgram) (e : Ty) :
    tyOwnsHeap prog .int = false ∧
    tyOwnsHeap prog .int32 = false ∧
    tyOwnsHeap prog .uint64 = false ∧
    tyOwnsHeap prog .float32 = false ∧
    tyOwnsHeap prog .vec4 = false ∧
    tyOwnsHeap prog (.slice e) = false ∧
    tyOwnsHeap prog .strSlice = false ∧
    tyOwnsHeap prog (.slotId e) = false ∧
    tyOwnsHeap prog (.borrow e) = false :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem tyOwnsHeap_heap_owners_true (prog : CoreProgram) (e k v : Ty) (ps : List Ty) :
    tyOwnsHeap prog .string = true ∧
    tyOwnsHeap prog (.array e) = true ∧
    tyOwnsHeap prog (.box e) = true ∧
    tyOwnsHeap prog (.arena e) = true ∧
    tyOwnsHeap prog (.slotMap e) = true ∧
    tyOwnsHeap prog (.compactSlotMap e) = true ∧
    tyOwnsHeap prog (.secondaryMap k v) = true ∧
    tyOwnsHeap prog (.gcArena e) = true ∧
    tyOwnsHeap prog (.fn ps v) = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `alignUp` never decreases the offset and always produces a multiple of `align` (when `align > 0`). -/
theorem alignUp_ge_and_dvd (offset align : Nat) (hPos : 0 < align) :
    offset ≤ alignUp offset align ∧ align ∣ alignUp offset align := by
  unfold alignUp
  by_cases h1 : align ≤ 1
  · have hEq : align = 1 := by omega
    subst hEq
    simp only [Nat.le_refl, ↓reduceIte]
    exact ⟨trivial, Nat.one_dvd _⟩
  · simp only [h1, ↓reduceIte]
    constructor
    · have hDiv := Nat.div_add_mod (offset + align - 1) align
      have hMod : (offset + align - 1) % align < align := Nat.mod_lt _ hPos
      have hMul : ((offset + align - 1) / align) * align = align * ((offset + align - 1) / align) :=
        Nat.mul_comm _ _
      omega
    · exact ⟨(offset + align - 1) / align, Nat.mul_comm _ _⟩

/-- Every inline LLVM struct layout computed by `structAbiLayout` has strictly positive size and alignment. -/
theorem structAbiLayout_pos (layouts : List (Nat × Nat)) :
    1 ≤ (structAbiLayout layouts).1 ∧ 1 ≤ (structAbiLayout layouts).2 := by
  unfold structAbiLayout
  cases layouts with
  | nil => exact ⟨by decide, by decide⟩
  | cons p rest =>
    simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte]
    have hFold : ∀ (xs : List (Nat × Nat)) (cur ma : Nat),
        1 ≤ ma ->
        1 ≤ (xs.foldl (fun (c, m) (sz, al) => (alignUp c (max 1 al) + sz, max m (max 1 al))) (cur, ma)).2 := by
      intro xs
      induction xs with
      | nil => intro _ _ h; exact h
      | cons q qs ih =>
        intro cur ma h
        simp only [List.foldl_cons]
        apply ih
        omega
    refine ⟨Nat.le_max_left 1 _, hFold (p :: rest) 0 1 (Nat.le_refl 1)⟩

/-- Every LP64 ABI layout computed by `tyAbiLayout` has strictly positive size and alignment. -/
theorem tyAbiLayout_pos (fuel : Nat) (prog : CoreProgram) (t : Ty) :
    1 ≤ (tyAbiLayout fuel prog t).1 ∧ 1 ≤ (tyAbiLayout fuel prog t).2 := by
  induction fuel generalizing t with
  | zero => simp only [tyAbiLayout]; exact ⟨by decide, by decide⟩
  | succ fuel' ih =>
    cases t with
    | borrow inner => exact ih inner
    | tuple es => exact structAbiLayout_pos _
    | record mn =>
      simp only [tyAbiLayout]
      split
      · exact structAbiLayout_pos _
      · exact ⟨by decide, by decide⟩
    | adt mn =>
      simp only [tyAbiLayout]
      split
      · split
        · exact ⟨by decide, by decide⟩
        · exact ih _
        · split <;> exact structAbiLayout_pos _
      · exact ⟨by decide, by decide⟩
    | _ => simp only [tyAbiLayout]; exact ⟨by decide, by decide⟩

theorem tyAbiLayout_borrow_erased (fuel : Nat) (prog : CoreProgram) (inner : Ty) :
    tyAbiLayout (fuel + 1) prog (.borrow inner) = tyAbiLayout fuel prog inner := rfl

/-- `checkTyRepresentable` fails closed on both depth-bound exhaustion and cyclic unboxed ADTs. -/
theorem checkTyRepresentable_fuel_zero_fails (uFuel : Nat) (uv bv : List String)
    (prog : CoreProgram) (t : Ty) :
    ∃ err, checkTyRepresentable 0 uFuel uv bv prog t = .error err :=
  ⟨_, rfl⟩

theorem checkTyRepresentable_unbox_fuel_zero_fails (fuel : Nat) (uv bv : List String)
    (prog : CoreProgram) (t : Ty) :
    ∃ err, checkTyRepresentable (fuel + 1) 0 uv bv prog t = .error err :=
  ⟨_, rfl⟩

theorem checkTyRepresentable_rejects_cyclic_unboxed_adt (fuel uFuel : Nat)
    (uv bv : List String) (prog : CoreProgram) (monoName : String) (madt : MonoAdt)
    (hFind : findMonoAdt prog monoName = some madt)
    (hRepr : madt.repr = .unboxedTagged)
    (hSeen : uv.contains ("adt:" ++ monoName) = true) :
    ∃ err, checkTyRepresentable (fuel + 1) (uFuel + 1) uv bv prog (.adt monoName) = .error err := by
  unfold checkTyRepresentable
  simp [hFind, hRepr, List.contains_iff_mem.mp hSeen]

end Xylem.Pure
