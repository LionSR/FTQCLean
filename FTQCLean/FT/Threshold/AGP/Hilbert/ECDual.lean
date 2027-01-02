/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECPath

/-!
# The effect of a Pauli fault on later outcomes, read backwards

A Pauli operator `v` inserted before a list of CSS locations moves forward through them
(Section 6.4 and the Pauli frames of Section 10.1.3): it flips some of their outcome bits and
ends as the Pauli operator `pathPush B v`. Every weighted sum of these flips plus a pairing with
the final operator is linear in `v`, so it is the pairing of `v` with one pair of bit vectors,
computed by running the locations backwards: the transpose of the push through a shape with the
basis `β` is the push with the basis `!β`, an exchange is its own transpose, and a flip is the
pairing with the observable of its preparation or measurement.

Many such sums are computed at once on packed bit vectors: the pair of bit vectors of the sum
`φ` is read off bit `φ` of the slots of width `64` of two natural numbers, one slot per qubit.

## Main results

* `CSSTower.dotSP_dualRow`: the weighted sum of the flips and the final pairing is the pairing
  with `dualRow`.
* `CSSTower.colSP_dualRowN`: the packed computation computes `dualRow` for every sum.
* `CSSTower.exists_mem_spanVals`: the packed values of the Pauli operators supported on a list
  of qubits are among the sums of sublists of the slots.
-/

namespace CSSTower

open Matrix Finset

/-! ### The qubits of a location -/

/-- The qubits of a location, as a list: those of its shape, then those of its exchange. -/
def RLoc.qubitList {Q : Type} (i : RLoc Q) : List Q :=
  i.op.supp ++ swList i.sw

theorem RLoc.mem_qubits_iff {Q : Type} [DecidableEq Q] (i : RLoc Q) (q : Q) :
    q ∈ i.qubits ↔ q ∈ i.qubitList := by
  obtain ⟨β, op, sw⟩ := i
  cases sw <;> simp only [RLoc.qubits, RLoc.qubitList, swBlk, swList, Finset.mem_union,
    List.mem_toFinset, List.mem_append, Finset.notMem_empty, or_false, List.not_mem_nil,
    Finset.mem_insert, Finset.mem_singleton, List.mem_cons]

/-! ### The backward pairing -/

section Dual

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The pairing of a pair of bit vectors with a Pauli operator without phase**: the sum of the
products of their `X` parts and of their `Z` parts. -/
def dotSP (r v : SP Q) : F2 :=
  r.1 ⬝ᵥ v.1 + r.2 ⬝ᵥ v.2

omit [DecidableEq Q] in
theorem dotSP_add_left (r r' v : SP Q) : dotSP (r + r') v = dotSP r v + dotSP r' v := by
  simp only [dotSP, Prod.fst_add, Prod.snd_add, add_dotProduct]
  ring

omit [DecidableEq Q] in
theorem dotSP_smul_left (c : F2) (r v : SP Q) : dotSP (c • r) v = c * dotSP r v := by
  simp only [dotSP, Prod.smul_fst, Prod.smul_snd, smul_dotProduct, smul_eq_mul]
  ring

omit [Fintype Q] in
theorem update_zero_eq_add_single (x : Q → F2) (q : Q) :
    Function.update x q 0 = x + Pi.single q (x q) := by
  funext p
  by_cases h : p = q
  · subst h
    simp [F2.add_self]
  · simp [h]

omit [Fintype Q] in
theorem update_add_eq_add_single (x : Q → F2) (a c : Q) :
    Function.update x c (x c + x a) = x + Pi.single c (x a) := by
  funext p
  by_cases h : p = c
  · subst h
    simp
  · simp [h]

/-- **The transpose of the `X` part of a push** is the `X` part of the push with the other
basis. -/
theorem dotProduct_opX (β : Bool) (op : Op Q) (r x : Q → F2) :
    r ⬝ᵥ opX β op x = opX (!β) op r ⬝ᵥ x := by
  cases op with
  | prep q =>
    simp only [opX, update_zero_eq_add_single, dotProduct_add, add_dotProduct,
      dotProduct_single, single_dotProduct]
  | cnot a c _ =>
    cases β <;>
      simp only [opX, Bool.not_false, Bool.not_true, update_add_eq_add_single, dotProduct_add,
        add_dotProduct, dotProduct_single, single_dotProduct]
  | meas _ => rfl
  | wait _ => rfl

/-- **The transpose of a push through a shape with the basis `β`** is the push with the basis
`!β`. -/
theorem dotSP_opPush (β : Bool) (op : Op Q) (r v : SP Q) :
    dotSP r (opPush β op v) = dotSP (opPush (!β) op r) v := by
  simp only [dotSP, opPush, dotProduct_opX, Bool.not_not]

/-- An exchange is its own transpose. -/
theorem dotSP_swSP (sw : Option (Q × Q)) (r v : SP Q) :
    dotSP r (swSP sw v) = dotSP (swSP sw r) v := by
  cases sw with
  | none => rfl
  | some p =>
    simp only [dotSP, swSP, swVec]
    have e : ∀ x y : Q → F2, x ⬝ᵥ (y ∘ Equiv.swap p.1 p.2) = (x ∘ Equiv.swap p.1 p.2) ⬝ᵥ y :=
      fun x y => by
        rw [← Equiv.symm_swap, dotProduct_comp_equiv_symm, Equiv.symm_swap]
    rw [e, e]

/-- **The observable of a preparation or a measurement with the basis `β`**, as a pair of bit
vectors: `Z` for `|0⟩` and `Z`, `X` for `|+⟩` and `X`; zero for the other shapes. -/
def obsSP (β : Bool) : Op Q → SP Q
  | .prep q => if β then (0, Pi.single q 1) else (Pi.single q 1, 0)
  | .meas q => if β then (0, Pi.single q 1) else (Pi.single q 1, 0)
  | .cnot .. => 0
  | .wait _ => 0

/-- **A flip is the pairing with the observable.** -/
theorem ofBool_opFlip (β : Bool) (op : Op Q) (v : SP Q) :
    F2.ofBool (opFlip β op v) = dotSP (obsSP β op) v := by
  cases op with
  | prep q =>
    cases β <;> simp [opFlip, obsSP, obsBit, dotSP, F2.ofBool_decide]
  | meas q =>
    cases β <;> simp [opFlip, obsSP, obsBit, dotSP, F2.ofBool_decide]
  | cnot a c _ => simp [opFlip, obsSP, dotSP, F2.ofBool_false]
  | wait _ => simp [opFlip, obsSP, dotSP, F2.ofBool_false]

/-- **One step of the backward pairing**: the pair `r` after the location `i`, the flip of `i`
weighted by `c`. -/
def RLoc.dualStep (i : RLoc Q) (c : F2) (r : SP Q) : SP Q :=
  swSP i.sw (opPush (!i.β) i.op r + c • obsSP i.β i.op)

theorem RLoc.dotSP_dualStep (i : RLoc Q) (c : F2) (r v : SP Q) :
    c * F2.ofBool (i.flip v) + dotSP r (i.push v) = dotSP (i.dualStep c r) v := by
  rw [RLoc.dualStep, ← dotSP_swSP, dotSP_add_left, dotSP_smul_left, ← dotSP_opPush,
    ← ofBool_opFlip, RLoc.flip, RLoc.push]
  ring

/-- **The backward pairing of a list of locations**: the pair whose pairing with a Pauli operator
`v` before the list is the sum of the flips of the list weighted by `w` plus the pairing of the
final operator with `D`. -/
def dualRow : List (RLoc Q) → (ℕ → F2) → SP Q → SP Q
  | [], _, D => D
  | i :: B, w, D => i.dualStep (w 0) (dualRow B (fun k => w (k + 1)) D)

/-- **The backward pairing computes the weighted flips and the final pairing.** -/
theorem dotSP_dualRow : ∀ (B : List (RLoc Q)) (w : ℕ → F2) (D v : SP Q),
    ∑ k ∈ range B.length, w k * F2.ofBool ((flips B v).getD k false) +
      dotSP D (pathPush B v) = dotSP (dualRow B w D) v
  | [], _, _, _ => by simp [pathPush, dualRow]
  | i :: B, w, D, v => by
    rw [dualRow, ← RLoc.dotSP_dualStep, ← dotSP_dualRow B _ D (i.push v), List.length_cons,
      sum_range_succ', pathPush, flips]
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring

end Dual

/-! ### Packed computation -/

section Packed

/-- **The slot of the qubit `q`** of a packed vector: its bits `64 q` to `64 q + 63`. -/
def getSlot (P q : ℕ) : ℕ :=
  (P >>> (64 * q)) % 2 ^ 64

/-- The packed vector with `s` added to the slot of `q`. -/
def xorSlot (P q s : ℕ) : ℕ :=
  P ^^^ (s <<< (64 * q))

/-- The packed vector with the slot of `q` cleared. -/
def clearSlot (P q : ℕ) : ℕ :=
  xorSlot P q (getSlot P q)

/-- The packed vector with the slot of `a` added to the slot of `c`. -/
def copySlot (P a c : ℕ) : ℕ :=
  xorSlot P c (getSlot P a)

/-- The packed vector with the slots of `a` and `b` exchanged. -/
def swapSlots (P a b : ℕ) : ℕ :=
  xorSlot (xorSlot P a (getSlot P a ^^^ getSlot P b)) b (getSlot P a ^^^ getSlot P b)

theorem testBit_getSlot (P q φ : ℕ) :
    (getSlot P q).testBit φ = (decide (φ < 64) && P.testBit (64 * q + φ)) := by
  rw [getSlot, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

theorem getSlot_lt (P q : ℕ) : getSlot P q < 2 ^ 64 :=
  Nat.mod_lt _ (by positivity)

theorem testBit_shiftLeft_slot {s : ℕ} (hs : s < 2 ^ 64) (q q' : ℕ) {φ : ℕ} (hφ : φ < 64) :
    (s <<< (64 * q)).testBit (64 * q' + φ) = (decide (q' = q) && s.testBit φ) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy q' q with h | rfl | h
  · have : ¬(64 * q' + φ ≥ 64 * q) := by omega
    simp [this, Nat.ne_of_lt h]
  · simp
  · have h1 : 64 * q' + φ ≥ 64 * q := by omega
    have h2 : s.testBit (64 * q' + φ - 64 * q) = false :=
      Nat.testBit_eq_false_of_lt (hs.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
    simp [h1, h2, Nat.ne_of_gt h]

variable {m : ℕ}

/-- **The bit vector of the sum `φ`** in a packed vector: bit `φ` of every slot. -/
def colV (P φ : ℕ) : Fin m → F2 :=
  fun q => F2.ofBool (P.testBit (64 * q + φ))

theorem colV_xorSlot {s : ℕ} (hs : s < 2 ^ 64) (P : ℕ) (q : Fin m) {φ : ℕ} (hφ : φ < 64) :
    (colV (xorSlot P q s) φ : Fin m → F2) = colV P φ + Pi.single q (F2.ofBool (s.testBit φ)) := by
  funext q'
  simp only [colV, xorSlot, Nat.testBit_xor, testBit_shiftLeft_slot hs _ _ hφ, F2.ofBool_xor,
    Pi.add_apply]
  by_cases h : q' = q
  · subst h
    simp
  · have : (q' : ℕ) ≠ q := fun e => h (Fin.ext e)
    simp [h, this, F2.ofBool_false]

theorem colV_getSlot (P : ℕ) (q : Fin m) {φ : ℕ} (hφ : φ < 64) :
    F2.ofBool ((getSlot P q).testBit φ) = colV P φ q := by
  rw [testBit_getSlot, colV, decide_eq_true hφ, Bool.true_and]

theorem colV_clearSlot (P : ℕ) (q : Fin m) {φ : ℕ} (hφ : φ < 64) :
    (colV (clearSlot P q) φ : Fin m → F2) = Function.update (colV P φ) q 0 := by
  rw [clearSlot, colV_xorSlot (getSlot_lt P q) P q hφ, colV_getSlot P q hφ,
    update_zero_eq_add_single]

theorem colV_copySlot (P : ℕ) (a c : Fin m) {φ : ℕ} (hφ : φ < 64) :
    (colV (copySlot P a c) φ : Fin m → F2) =
      Function.update (colV P φ) c (colV P φ c + colV P φ a) := by
  rw [copySlot, colV_xorSlot (getSlot_lt P a) P c hφ, colV_getSlot P a hφ,
    update_add_eq_add_single]

theorem colV_swapSlots (P : ℕ) (a b : Fin m) {φ : ℕ} (hφ : φ < 64) :
    (colV (swapSlots P a b) φ : Fin m → F2) = colV P φ ∘ Equiv.swap a b := by
  have hd : getSlot P a ^^^ getSlot P b < 2 ^ 64 := Nat.xor_lt_two_pow (getSlot_lt P a)
    (getSlot_lt P b)
  rw [swapSlots, colV_xorSlot hd _ b hφ, colV_xorSlot hd _ a hφ, Nat.testBit_xor,
    F2.ofBool_xor, colV_getSlot P a hφ, colV_getSlot P b hφ]
  funext q
  simp only [Pi.add_apply, Function.comp_apply, Equiv.swap_apply_def]
  by_cases ha : q = a
  · subst ha
    by_cases hb : q = b
    · subst hb
      simp [F2.add_self]
    · simp only [Pi.single_eq_same, Pi.single_eq_of_ne hb, ite_true]
      generalize colV P φ q = x
      generalize colV P φ b = y
      revert x y
      decide
  · by_cases hb : q = b
    · subst hb
      simp only [Pi.single_eq_same, Pi.single_eq_of_ne ha, ite_true, ha, ite_false]
      generalize colV P φ q = x
      generalize colV P φ a = y
      revert x y
      decide
    · simp [ha, hb]

theorem single_eq_smul_single (q : Fin m) (c : F2) : Pi.single q c = c • Pi.single q (1 : F2) := by
  funext j
  by_cases h : j = q
  · subst h
    simp
  · simp [h]

/-- The `X` part of the push through a shape, on the slots of a packed vector. -/
def opXS : Bool → Op (Fin m) → ℕ → ℕ
  | _, .prep q, P => clearSlot P q
  | false, .cnot a c _, P => copySlot P a c
  | true, .cnot a c _, P => copySlot P c a
  | _, .meas _, P => P
  | _, .wait _, P => P

theorem colV_opXS (β : Bool) (op : Op (Fin m)) (P : ℕ) {φ : ℕ} (hφ : φ < 64) :
    (colV (opXS β op P) φ : Fin m → F2) = opX β op (colV P φ) := by
  cases op <;> cases β <;>
    simp only [opXS, opX, colV_clearSlot P _ hφ, colV_copySlot P _ _ hφ]

/-- The observable of a preparation or a measurement weighted by `pat`, on packed vectors. -/
def obsS (β : Bool) (op : Op (Fin m)) (pat : ℕ) (P : ℕ × ℕ) : ℕ × ℕ :=
  match op with
  | .prep q => if β then (P.1, xorSlot P.2 q pat) else (xorSlot P.1 q pat, P.2)
  | .meas q => if β then (P.1, xorSlot P.2 q pat) else (xorSlot P.1 q pat, P.2)
  | .cnot .. => P
  | .wait _ => P

/-- The exchange of a switch, on the slots of packed vectors. -/
def swS : Option (Fin m × Fin m) → ℕ × ℕ → ℕ × ℕ
  | some p, P => (swapSlots P.1 p.1 p.2, swapSlots P.2 p.1 p.2)
  | none, P => P

/-- **The pairs of bit vectors of the sum `φ`** of two packed vectors. -/
def colSP (P : ℕ × ℕ) (φ : ℕ) : SP (Fin m) :=
  (colV P.1 φ, colV P.2 φ)

theorem colSP_obsS (β : Bool) (op : Op (Fin m)) {pat : ℕ} (hpat : pat < 2 ^ 64) (P : ℕ × ℕ)
    {φ : ℕ} (hφ : φ < 64) :
    (colSP (obsS β op pat P) φ : SP (Fin m)) =
      colSP P φ + F2.ofBool (pat.testBit φ) • obsSP β op := by
  cases op with
  | prep q =>
    cases β <;>
      simp only [obsS, obsSP, colSP, Bool.false_eq_true, ↓reduceIte, colV_xorSlot hpat _ _ hφ,
        Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, ← single_eq_smul_single]
  | meas q =>
    cases β <;>
      simp only [obsS, obsSP, colSP, Bool.false_eq_true, ↓reduceIte, colV_xorSlot hpat _ _ hφ,
        Prod.mk_add_mk, Prod.smul_mk, smul_zero, add_zero, ← single_eq_smul_single]
  | cnot a c _ => simp [obsS, obsSP]
  | wait _ => simp [obsS, obsSP]

theorem colSP_swS (sw : Option (Fin m × Fin m)) (P : ℕ × ℕ) {φ : ℕ} (hφ : φ < 64) :
    (colSP (swS sw P) φ : SP (Fin m)) = swSP sw (colSP P φ) := by
  cases sw with
  | none => rfl
  | some p => exact Prod.ext (colV_swapSlots _ _ _ hφ) (colV_swapSlots _ _ _ hφ)

/-- **One step of the backward pairing on packed vectors**, the flip weighted by the bits of
`pat`. -/
def RLoc.dualStepN (i : RLoc (Fin m)) (pat : ℕ) (P : ℕ × ℕ) : ℕ × ℕ :=
  swS i.sw (obsS i.β i.op pat (opXS (!i.β) i.op P.1, opXS i.β i.op P.2))

theorem RLoc.colSP_dualStepN (i : RLoc (Fin m)) {pat : ℕ} (hpat : pat < 2 ^ 64) (P : ℕ × ℕ)
    {φ : ℕ} (hφ : φ < 64) :
    (colSP (i.dualStepN pat P) φ : SP (Fin m)) =
      i.dualStep (F2.ofBool (pat.testBit φ)) (colSP P φ) := by
  rw [RLoc.dualStepN, colSP_swS _ _ hφ, colSP_obsS _ _ hpat _ hφ, RLoc.dualStep]
  congr 2
  refine Prod.ext ?_ ?_
  · exact colV_opXS _ _ _ hφ
  · change colV (opXS i.β i.op P.2) φ = opX (!!i.β) i.op (colV P.2 φ)
    rw [Bool.not_not]
    exact colV_opXS _ _ _ hφ

/-- **The backward pairing on packed vectors** of a list of locations starting at the position
`k`, the flip at the position `j` weighted by the bits of `pat j`. -/
def dualRowN : List (RLoc (Fin m)) → ℕ → (ℕ → ℕ) → ℕ × ℕ → ℕ × ℕ
  | [], _, _, D => D
  | i :: B, k, pat, D => i.dualStepN (pat k) (dualRowN B (k + 1) pat D)

/-- **The packed backward pairing computes the backward pairing of every sum.** -/
theorem colSP_dualRowN {pat : ℕ → ℕ} (hpat : ∀ k, pat k < 2 ^ 64) {φ : ℕ} (hφ : φ < 64)
    (D : ℕ × ℕ) : ∀ (B : List (RLoc (Fin m))) (k : ℕ),
    (colSP (dualRowN B k pat D) φ : SP (Fin m)) =
      dualRow B (fun j => F2.ofBool ((pat (k + j)).testBit φ)) (colSP D φ)
  | [], _ => rfl
  | i :: B, k => by
    rw [dualRowN, i.colSP_dualStepN (hpat k) _ hφ, colSP_dualRowN hpat hφ D B (k + 1), dualRow,
      Nat.add_zero]
    congr 2
    funext j
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- **The sums of the sublists of the slots `rows q`, `q ∈ ql`.** -/
def spanVals (rows : ℕ → ℕ) : List ℕ → List ℕ
  | [] => [0]
  | q :: ql => spanVals rows ql ++ (spanVals rows ql).map (· ^^^ rows q)

/-- **The packed value of a bit vector supported on `ql` is among the sums of sublists.** -/
theorem exists_mem_spanVals (rows : ℕ → ℕ) : ∀ (ql : List ℕ) (x : Fin m → F2),
    (∀ q : Fin m, (q : ℕ) ∉ ql → x q = 0) →
    ∃ F ∈ spanVals rows ql, ∀ φ, F2.ofBool (F.testBit φ) =
      ∑ q : Fin m, F2.ofBool ((rows q).testBit φ) * x q
  | [], x, hx => ⟨0, List.mem_singleton_self 0, fun φ => by
      simp [hx _ (List.not_mem_nil), F2.ofBool_false]⟩
  | q :: ql, x, hx => by
    by_cases hq : q < m
    · set qf : Fin m := ⟨q, hq⟩
      have hx' : ∀ q' : Fin m, (q' : ℕ) ∉ ql → Function.update x qf 0 q' = 0 := fun q' hq' => by
        by_cases h : q' = qf
        · rw [h, Function.update_self]
        · rw [Function.update_of_ne h]
          exact hx q' fun hm => (List.mem_cons.1 hm).elim
            (fun e => h (Fin.ext e)) hq'
      obtain ⟨F, hF, hFφ⟩ := exists_mem_spanVals rows ql _ hx'
      have hsplit : ∀ φ, ∑ q' : Fin m, F2.ofBool ((rows q').testBit φ) * x q' =
          ∑ q' : Fin m, F2.ofBool ((rows q').testBit φ) * Function.update x qf 0 q' +
            F2.ofBool ((rows q).testBit φ) * x qf := fun φ => by
        rw [update_zero_eq_add_single]
        simp only [Pi.add_apply, mul_add, sum_add_distrib, Pi.single_apply, mul_ite, mul_zero,
          sum_ite_eq', mem_univ, ite_true]
        rw [add_assoc, ← two_mul, show (2 : F2) = 0 from rfl, zero_mul, add_zero]
      rcases F2.eq_zero_or_eq_one (x qf) with h0 | h1
      · refine ⟨F, List.mem_append_left _ hF, fun φ => ?_⟩
        rw [hsplit, hFφ, h0, mul_zero, add_zero]
      · refine ⟨F ^^^ rows q, List.mem_append_right _ (List.mem_map_of_mem hF), fun φ => ?_⟩
        rw [hsplit, Nat.testBit_xor, F2.ofBool_xor, hFφ, h1, mul_one]
    · have hx' : ∀ q' : Fin m, (q' : ℕ) ∉ ql → x q' = 0 := fun q' hq' =>
        hx q' fun hm => (List.mem_cons.1 hm).elim (fun e => hq (e ▸ q'.isLt)) hq'
      obtain ⟨F, hF, hFφ⟩ := exists_mem_spanVals rows ql x hx'
      exact ⟨F, List.mem_append_left _ hF, hFφ⟩

end Packed

end CSSTower
