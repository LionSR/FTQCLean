/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECCheck
import FTQCLean.FT.Threshold.AGP.Hilbert.ECLight
import FTQCLean.FT.Threshold.AGP.Attempts.CSSAttempts

/-!
# One fault in the EC gadget with attempts

A fault of the EC gadget `AGP.Compile.ecLoc` at its location `p` is a Pauli operator `v` on the
qubits of the location, and at a switch also on the attempt qubits it may move
(`AGP.Compile.faultQ`), left after it, and any outcome of the location: its outcome is flipped by
`δ`. The operator `v` flips the later outcomes and leaves a Pauli operator `e` at the end of the
gadget (Section 6.4; the Pauli frames of Section 10.1.3). When the chosen attempts are those
whose verifier words, flipped by the fault, are the first accepted ones (Section 14.5.2), the
syndrome the gadget reads off the flipped slot words and the one of the data part of `e` give a
light syndrome, and the data part of `e`, corrected by the leaders of the two syndromes, is in
the dual of the Hamming code. These are the conditions of `IsSyndromeOp.isECb_one` for one
fault (Definitions 10.17 and 10.18).

The conditions are read off the decided check `AGP.Compile.ecGood_eq_true`: the packed forms of
the backward sweep at the location `p` pair with `v` to the values of the forms on the flips and
on `e` (`CSSTower.dotSP_dualRow`), and the check enumerates these values.

## Main definitions

* `AGP.Compile.faultFlips`: the outcome flips of one fault.

## Main statements

* `AGP.Compile.ecLoc_one_fault`: the conditions of ECRP and ECCP for one fault.
* `AGP.Compile.accW_flips_ecLoc`: a Pauli operator present before the gadget flips every verifier
  word by an accepted word.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 5.1, 6.4, 10.1.3 and 14.5.2; Definitions 10.17 and 10.18.
-/

open Finset Matrix

namespace AGP

namespace Compile

open CSSTower HilbertMB.MemTower HilbertMB.Stab Hamming743

/-! ### The sweep -/

/-- The forms of the sweep are the packed backward pairing. -/
theorem sweepF_fst (a₀ aP : ℕ) : ∀ (B : List (RLoc (Fin 105))) (k : ℕ),
    (sweepF a₀ aP B k).1 = dualRowN B k patAt D0
  | [], _ => rfl
  | i :: B, k => by
    simp only [sweepF, dualRowN]
    rw [sweepF_fst a₀ aP B (k + 1)]

/-- **The check of the sweep holds at every position.** -/
theorem chkLoc_of_sweepF (a₀ aP : ℕ) : ∀ (B : List (RLoc (Fin 105))) (k : ℕ),
    (sweepF a₀ aP B k).2 = true → ∀ (p : ℕ) (hp : p < B.length),
    chkLoc a₀ aP (k + p) B[p] (dualRowN (B.drop (p + 1)) (k + p + 1) patAt D0) = true
  | [], _, _, _, hp => absurd hp (Nat.not_lt_zero _)
  | i :: B, k, h, 0, _ => by
    simp only [sweepF, Bool.and_eq_true] at h
    simpa [sweepF_fst] using h.1
  | i :: B, k, h, p + 1, hp => by
    simp only [sweepF, Bool.and_eq_true] at h
    have := chkLoc_of_sweepF a₀ aP B (k + 1) h.2 p (by simpa using hp)
    rw [show k + (p + 1) = k + 1 + p by omega]
    exact this

/-! ### The values of the forms -/

/-- **The outcome flips of one fault** at the position `p` of `L`: the flip `δ` of its own
outcome, and the flips of the later outcomes by the Pauli operator `v` left after it. -/
def faultFlips {Q : Type} [DecidableEq Q] (L : List (RLoc Q)) (p : ℕ) (v : SP Q) (δ : Bool)
    (k : ℕ) : Bool :=
  if k = p then δ
  else if p < k then (flips (L.drop (p + 1)) v).getD (k - (p + 1)) false else false

/-- **The value of the form `φ`** on the outcome flips `M` and the final Pauli operator `e`. -/
def formVal (M : ℕ → Bool) (e : SP (Fin 105)) (φ : ℕ) : F2 :=
  ∑ k ∈ range 342, F2.ofBool (wt φ k && M k) + dotSP (colSP D0 φ) e

/-- **The packed form at the position `p` pairs with the fault to the value of the form.** -/
theorem dotSP_colSP_dualRowN {L : List (RLoc (Fin 105))} (hL : L.length = 342) {p : ℕ}
    (hp : p < 342) (v : SP (Fin 105)) (δ : Bool) {φ : ℕ} (hφ : φ < 64) :
    F2.ofBool (δ && wt φ p) + dotSP (colSP (dualRowN (L.drop (p + 1)) (p + 1) patAt D0) φ) v =
      formVal (faultFlips L p v δ) (pathPush (L.drop (p + 1)) v) φ := by
  set M := faultFlips L p v δ
  have hsplit : ∑ k ∈ range 342, F2.ofBool (wt φ k && M k) = F2.ofBool (wt φ p && δ) +
      ∑ x ∈ range (342 - (p + 1)), F2.ofBool (wt φ (p + 1 + x) && M (p + 1 + x)) := by
    rw [show range 342 = range (p + 1 + (342 - (p + 1))) by congr 1; omega, sum_range_add,
      sum_range_succ, sum_eq_zero fun k hk => ?_, zero_add]
    · simp only [M, faultFlips, ↓reduceIte]
    · rw [mem_range] at hk
      simp only [M, faultFlips, show k ≠ p by omega, show ¬p < k by omega, ↓reduceIte,
        Bool.and_false, F2.ofBool_false]
  have hw : ∀ x ∈ range (342 - (p + 1)), F2.ofBool ((patAt (p + 1 + x)).testBit φ) *
      F2.ofBool ((flips (L.drop (p + 1)) v).getD x false) =
      F2.ofBool (wt φ (p + 1 + x) && M (p + 1 + x)) := fun x hx => by
    rw [mem_range] at hx
    rw [testBit_patAt _ (by omega) _ hφ, F2.ofBool_and]
    simp only [M, faultFlips, show p + 1 + x ≠ p by omega, show p < p + 1 + x by omega,
      ↓reduceIte, Nat.add_sub_cancel_left]
  rw [colSP_dualRowN patAt_lt hφ, ← dotSP_dualRow, formVal, List.length_drop, hL, hsplit,
    sum_congr rfl hw, Bool.and_comm]
  ring

/-! ### The soundness of the check at one location -/

theorem testBit_eq_false_of_mod {n φ : ℕ} (h : n % 2 ^ 32 = 0) (hφ : φ < 32) :
    n.testBit φ = false := by
  have := Nat.testBit_mod_two_pow n 32 φ
  rw [h, Nat.zero_testBit] at this
  simpa [hφ] using this.symm

theorem testBit_eq_false_of_shiftRight {n φ : ℕ} (h : n >>> 32 = 0) (hφ : 32 ≤ φ) :
    n.testBit φ = false := by
  have := Nat.testBit_shiftRight n (i := 32) (j := φ - 32)
  rw [h, Nat.zero_testBit, show 32 + (φ - 32) = φ by omega] at this
  exact this.symm

/-- A form of the `X` side pairs with the `X` part of an operator on the qubits of a location
whose rows are separated. -/
theorem dotSP_colSP_of_lt {S : Finset (Fin 105)} {P : ℕ × ℕ}
    (hsep : ∀ q ∈ S, getSlot P.2 q % 2 ^ 32 = 0) {v : SP (Fin 105)}
    (hv : ∀ q, q ∉ S → v.1 q = 0 ∧ v.2 q = 0) {φ : ℕ} (hφ : φ < 32) :
    dotSP (colSP P φ) v = ∑ q : Fin 105, F2.ofBool ((getSlot P.1 q).testBit φ) * v.1 q := by
  have h2 : ∑ q, colV P.2 φ q * v.2 q = 0 := sum_eq_zero fun q _ => by
    by_cases hq : q ∈ S
    · rw [← colV_getSlot P.2 q (by omega), testBit_eq_false_of_mod (hsep q hq) hφ,
        F2.ofBool_false, zero_mul]
    · rw [(hv q hq).2, mul_zero]
  change ∑ q, colV P.1 φ q * v.1 q + ∑ q, colV P.2 φ q * v.2 q = _
  rw [h2, add_zero]
  exact sum_congr rfl fun q _ => by rw [colV_getSlot P.1 q (by omega)]

/-- A form of the `Z` side pairs with the `Z` part of an operator on the qubits of a location
whose rows are separated. -/
theorem dotSP_colSP_of_le {S : Finset (Fin 105)} {P : ℕ × ℕ}
    (hsep : ∀ q ∈ S, getSlot P.1 q >>> 32 = 0) {v : SP (Fin 105)}
    (hv : ∀ q, q ∉ S → v.1 q = 0 ∧ v.2 q = 0) {φ : ℕ} (hφ : 32 ≤ φ) (hφ' : φ < 64) :
    dotSP (colSP P φ) v = ∑ q : Fin 105, F2.ofBool ((getSlot P.2 q).testBit φ) * v.2 q := by
  have h1 : ∑ q, colV P.1 φ q * v.1 q = 0 := sum_eq_zero fun q _ => by
    by_cases hq : q ∈ S
    · rw [← colV_getSlot P.1 q hφ', testBit_eq_false_of_shiftRight (hsep q hq) hφ,
        F2.ofBool_false, zero_mul]
    · rw [(hv q hq).1, mul_zero]
  change ∑ q, colV P.1 φ q * v.1 q + ∑ q, colV P.2 φ q * v.2 q = _
  rw [h1, zero_add]
  exact sum_congr rfl fun q _ => by rw [colV_getSlot P.2 q hφ']

theorem ofBool_testBit_bif (δ : Bool) (F pat φ : ℕ) :
    F2.ofBool ((bif δ then F ^^^ pat else F).testBit φ) =
      F2.ofBool (F.testBit φ) + F2.ofBool (δ && pat.testBit φ) := by
  cases δ <;> simp [Nat.testBit_xor]

theorem bif_mem_append (δ : Bool) {F pat : ℕ} {l : List ℕ} (hF : F ∈ l) :
    (bif δ then F ^^^ pat else F) ∈ l ++ l.map (· ^^^ pat) := by
  cases δ
  · exact List.mem_append_left _ hF
  · exact List.mem_append_right _ (List.mem_map.2 ⟨F, hF, rfl⟩)

/-- **The check at one location is sound**: for an operator `v` on the qubits of a fault there
and a flip `δ` of its outcome, the values of the forms on the `X` and on the `Z` side are packed
values that the check enumerates. -/
theorem chkLoc_sound {a₀ aP p : ℕ} {i : RLoc (Fin 105)} {P : ℕ × ℕ}
    (hchk : chkLoc a₀ aP p i P = true) {v : SP (Fin 105)}
    (hv : ∀ q : Fin 105, (q : ℕ) ∉ faultQ p i → v.1 q = 0 ∧ v.2 q = 0) (δ : Bool) :
    ∃ Gx Gz : ℕ,
      (∀ φ < 32, F2.ofBool (Gx.testBit φ) =
        dotSP (colSP P φ) v + F2.ofBool (δ && (patAt p).testBit φ)) ∧
      (∀ φ, 32 ≤ φ → φ < 64 → F2.ofBool (Gz.testBit φ) =
        dotSP (colSP P φ) v + F2.ofBool (δ && (patAt p).testBit φ)) ∧
      (selO 0 Gx = a₀ → selO 32 Gz = aP → l2O 0 Gx = true ∧ l2O 32 Gz = true ∧
        (sigO 0 Gx = 0 ∨ sigO 32 Gz = 0 ∨ sigO 0 Gx = sigO 32 Gz)) := by
  simp only [chkLoc, Bool.and_eq_true, List.all_eq_true, beq_iff_eq, Bool.or_eq_true] at hchk
  obtain ⟨⟨⟨hsep, hlx⟩, hlz⟩, hlight⟩ := hchk
  set S : Finset (Fin 105) := univ.filter fun q => (q : ℕ) ∈ faultQ p i
  have hS : ∀ q, q ∉ S → v.1 q = 0 ∧ v.2 q = 0 := fun q hq =>
    hv q fun h => hq (mem_filter.2 ⟨mem_univ q, h⟩)
  have hmem : ∀ q ∈ S, (q : ℕ) ∈ faultQ p i := fun q hq => (mem_filter.1 hq).2
  obtain ⟨Fx, hFx, hFxφ⟩ := exists_mem_spanVals (getSlot P.1) _ v.1 fun q hq => (hv q hq).1
  obtain ⟨Fz, hFz, hFzφ⟩ := exists_mem_spanVals (getSlot P.2) _ v.2 fun q hq => (hv q hq).2
  refine ⟨bif δ then Fx ^^^ patAt p else Fx, bif δ then Fz ^^^ patAt p else Fz,
    fun φ hφ => ?_, fun φ hφ hφ' => ?_, fun hx hz => ?_⟩
  · rw [dotSP_colSP_of_lt (fun q hq => (hsep q (hmem q hq)).2) hS hφ, ← hFxφ,
      ofBool_testBit_bif]
  · rw [dotSP_colSP_of_le (fun q hq => (hsep q (hmem q hq)).1) hS hφ hφ', ← hFzφ,
      ofBool_testBit_bif]
  · have hGx : (bif δ then Fx ^^^ patAt p else Fx) ∈
        (spanVals (getSlot P.1) (faultQ p i) ++
          (spanVals (getSlot P.1) (faultQ p i)).map (· ^^^ patAt p)).filter
          fun F => selO 0 F == a₀ :=
      List.mem_filter.2 ⟨bif_mem_append δ hFx, by simpa using hx⟩
    have hGz : (bif δ then Fz ^^^ patAt p else Fz) ∈
        (spanVals (getSlot P.2) (faultQ p i) ++
          (spanVals (getSlot P.2) (faultQ p i)).map (· ^^^ patAt p)).filter
          fun F => selO 32 F == aP :=
      List.mem_filter.2 ⟨bif_mem_append δ hFz, by simpa using hz⟩
    refine ⟨hlx _ hGx, hlz _ hGz, ?_⟩
    have := hlight _ (List.mem_dedup.2 (List.mem_map.2 ⟨_, hGx, rfl⟩)) _
      (List.mem_dedup.2 (List.mem_map.2 ⟨_, hGz, rfl⟩))
    tauto

/-! ### Reading the forms

The side `zs = false` is the `X` side, `zs = true` the `Z` side. -/

/-- The first form of a side. -/
def off (zs : Bool) : ℕ := bif zs then 32 else 0

/-- The first verifier outcome of the attempt `0` of a side. -/
def vBase (zs : Bool) : ℕ := bif zs then 279 else 258

/-- The first outcome of the slot measurement read on a side. -/
def sBase (zs : Bool) : ℕ := bif zs then 328 else 335

/-- The part of a pair of bit vectors on a side. -/
def sideOf {Q : Type} (zs : Bool) (e : SP Q) : Q → F2 := bif zs then e.2 else e.1

/-- The local qubit of the data position `j` of the block. -/
def dataQ (j : Fin 7) : Fin 105 := Fin.castLE (by norm_num) (Fin.rev j)

/-- **The data part of a side** of a pair of bit vectors, in the data positions of the block. -/
def dataS (zs : Bool) (e : SP (Fin 105)) : Fin 7 → F2 := fun j => sideOf zs e (dataQ j)

/-- **The syndrome read off the flipped slot outcomes of a side.** -/
def synM (zs : Bool) (M : ℕ → Bool) : Fin 3 → F2 :=
  checkMatrix *ᵥ fun j : Fin 7 => F2.ofBool (M (sBase zs + 6 - j))

theorem wt_side : ∀ zs : Bool, ∀ k < 342,
    (∀ a < 3, ∀ r < 4,
      wt (off zs + (4 * a + r)) k = flagAt (vBase zs + a) 3 (rowsL.getD r 0) k) ∧
    (∀ i < 3, wt (off zs + (12 + i)) k = flagAt (sBase zs) 1 (rowsL.getD i 0) k) ∧
    ∀ i < 4, wt (off zs + (15 + i)) k = false := by
  decide +kernel

theorem dX_eq : ∀ q < 105, (∀ φ < 15, dX φ q = false) ∧
    ∀ i < 4, dX (15 + i) q = (decide (q < 7) && (rowsL.getD i 0).testBit q) := by
  decide +kernel

theorem dX_of_le (q : ℕ) {φ : ℕ} (h : 19 ≤ φ) : dX φ q = false := by
  simp only [dX, show ¬φ < 18 by omega, show φ ≠ 18 by omega, and_false, decide_false,
    Bool.false_and, Bool.or_false, Bool.and_false]

/-- The final Pauli operator pairs with the forms of a side through its part on that side. -/
theorem dotSP_colSP_D0 (zs : Bool) {φ : ℕ} (hφ : φ < 19) (e : SP (Fin 105)) :
    dotSP (colSP D0 (off zs + φ)) e = ∑ q : Fin 105, F2.ofBool (dX φ q) * sideOf zs e q := by
  have h := fun q : Fin 105 =>
    testBit_D0 q q.isLt (off zs + φ) (by cases zs <;> simp [off] <;> omega)
  change ∑ q, colV D0.1 _ q * e.1 q + ∑ q, colV D0.2 _ q * e.2 q = _
  simp only [colV, (h _).1, (h _).2]
  cases zs
  · simp only [off, Bool.cond_false, zero_add, show ¬32 ≤ φ by omega, decide_false,
      Bool.false_and, F2.ofBool_false, zero_mul, sum_const_zero, add_zero, sideOf]
  · simp only [off, Bool.cond_true, dX_of_le _ (show 19 ≤ 32 + φ by omega), F2.ofBool_false,
      zero_mul, sum_const_zero, zero_add, show 32 ≤ 32 + φ by omega, decide_true, Bool.true_and,
      Nat.add_sub_cancel_left, sideOf]

theorem sum_fin105 (f : Fin 105 → F2) (hf : ∀ q : Fin 105, 7 ≤ q.val → f q = 0) :
    ∑ q, f q = ∑ t : Fin 7, f (Fin.castLE (by norm_num) t) := by
  have h : ∑ t : Fin 7, f (Fin.castLE (by norm_num) t) =
      ∑ q ∈ univ.map (Fin.castLEEmb (by norm_num : 7 ≤ 105)), f q :=
    (sum_map univ (Fin.castLEEmb (by norm_num : 7 ≤ 105)) f).symm
  rw [h]
  refine (sum_subset (subset_univ _) fun q _ hq => hf q ?_).symm
  by_contra h
  exact hq (mem_map.2 ⟨⟨q, by omega⟩, mem_univ _, Fin.ext rfl⟩)

/-- The forms of the verifier words. -/
theorem formVal_ver (M : ℕ → Bool) (e : SP (Fin 105)) (zs : Bool) {a r : ℕ} (ha : a < 3)
    (hr : r < 4) : formVal M e (off zs + (4 * a + r)) =
      ∑ t : Fin 7, F2.ofBool ((rowsL.getD r 0).testBit t) *
        F2.ofBool (M (vBase zs + a + 3 * t)) := by
  have h0 : ∑ q : Fin 105, F2.ofBool (dX (4 * a + r) q) * sideOf zs e q = 0 :=
    sum_eq_zero fun q _ => by rw [(dX_eq q q.isLt).1 _ (by omega), F2.ofBool_false, zero_mul]
  rw [formVal, dotSP_colSP_D0 zs (by omega), h0, add_zero,
    sum_congr rfl fun k hk => by rw [(wt_side zs k (mem_range.1 hk)).1 a ha r hr]]
  exact sum_range_flagAt 342 _ 3 _ (by norm_num) (by cases zs <;> simp [vBase] <;> omega) M

/-- The forms of the flipped slot syndrome. -/
theorem formVal_syn (M : ℕ → Bool) (e : SP (Fin 105)) (zs : Bool) {i : ℕ} (hi : i < 3) :
    formVal M e (off zs + (12 + i)) =
      ∑ t : Fin 7, F2.ofBool ((rowsL.getD i 0).testBit t) * F2.ofBool (M (sBase zs + t)) := by
  have h0 : ∑ q : Fin 105, F2.ofBool (dX (12 + i) q) * sideOf zs e q = 0 :=
    sum_eq_zero fun q _ => by rw [(dX_eq q q.isLt).1 _ (by omega), F2.ofBool_false, zero_mul]
  rw [formVal, dotSP_colSP_D0 zs (by omega), h0, add_zero,
    sum_congr rfl fun k hk => by rw [(wt_side zs k (mem_range.1 hk)).2.1 i hi],
    sum_range_flagAt 342 _ 1 _ (by norm_num) (by cases zs <;> simp [sBase]) M]
  simp only [one_mul]

/-- The forms of the data part of the final operator. -/
theorem formVal_data (M : ℕ → Bool) (e : SP (Fin 105)) (zs : Bool) {i : ℕ} (hi : i < 4) :
    formVal M e (off zs + (15 + i)) =
      ∑ t : Fin 7, F2.ofBool ((rowsL.getD i 0).testBit t) *
        sideOf zs e (Fin.castLE (by norm_num) t) := by
  rw [formVal, sum_eq_zero fun k hk => by
    rw [(wt_side zs k (mem_range.1 hk)).2.2 i hi, Bool.false_and, F2.ofBool_false], zero_add,
    dotSP_colSP_D0 zs (by omega), sum_fin105 _ fun q hq => by
      rw [(dX_eq q q.isLt).2 i hi, decide_eq_false (by omega), Bool.false_and,
        F2.ofBool_false, zero_mul]]
  refine sum_congr rfl fun t _ => ?_
  rw [(dX_eq _ (by simp; omega)).2 i hi]
  simp [t.isLt]

theorem rowN_eq_getD (i : Fin 3) : rowN i = rowsL.getD i 0 := by
  fin_cases i <;> rfl

/-- The check matrix on a reversed word. -/
theorem checkMatrix_mulVec_rev (g : Fin 7 → F2) (i : Fin 3) :
    (checkMatrix *ᵥ fun j => g (Fin.rev j)) i =
      ∑ t : Fin 7, F2.ofBool ((rowsL.getD i 0).testBit t) * g t := by
  rw [mulVec, dotProduct,
    ← Equiv.sum_comp Fin.revPerm (fun t : Fin 7 => F2.ofBool ((rowsL.getD i 0).testBit t) * g t)]
  refine sum_congr rfl fun j _ => ?_
  rw [checkMatrix_eq_rowN, rowN_eq_getD, Fin.revPerm_apply, Fin.val_rev]
  congr 3
  omega

theorem synM_eq (M : ℕ → Bool) (e : SP (Fin 105)) (zs : Bool) (i : Fin 3) :
    synM zs M i = formVal M e (off zs + (12 + i)) := by
  rw [formVal_syn M e zs i.isLt, synM,
    ← checkMatrix_mulVec_rev (fun t : Fin 7 => F2.ofBool (M (sBase zs + t)))]
  congr 2
  funext j
  rw [Fin.val_rev]
  congr 2
  omega

theorem checkMatrix_mulVec_dataS (M : ℕ → Bool) (e : SP (Fin 105)) (zs : Bool) (i : Fin 3) :
    (checkMatrix *ᵥ dataS zs e) i = formVal M e (off zs + (15 + i)) := by
  rw [formVal_data M e zs (by omega), ← checkMatrix_mulVec_rev]
  rfl

theorem sum_dataS (M : ℕ → Bool) (e : SP (Fin 105)) (zs : Bool) :
    ∑ j, dataS zs e j = formVal M e (off zs + 18) := by
  rw [formVal_data M e zs (i := 3) (by norm_num), ← Equiv.sum_comp Fin.revPerm]
  refine sum_congr rfl fun j _ => ?_
  simp only [dataS, dataQ, Fin.revPerm_apply, Fin.rev_rev]
  rw [show (rowsL.getD 3 0).testBit j = true by revert j; decide, F2.ofBool_true, one_mul]

/-! ### The values read by the check -/

/-- **The chosen attempt** for the acceptances `acc` of the three attempts: the first accepted,
the last if none is (Section 14.5.2). -/
def selW (acc : ℕ → Bool) : ℕ :=
  if acc 0 then 0 else if acc 1 then 1 else 2

/-- The words of `rowsL` test the acceptance of a verifier word: the checks and the parity. -/
theorem accW_eq_rows : ∀ w : W7, accW w = !(
    decide (∑ t : Fin 7, F2.ofBool ((rowsL.getD 0 0).testBit t) * F2.ofBool (w t) = 1) ||
    decide (∑ t : Fin 7, F2.ofBool ((rowsL.getD 1 0).testBit t) * F2.ofBool (w t) = 1) ||
    decide (∑ t : Fin 7, F2.ofBool ((rowsL.getD 2 0).testBit t) * F2.ofBool (w t) = 1) ||
    decide (∑ t : Fin 7, F2.ofBool ((rowsL.getD 3 0).testBit t) * F2.ofBool (w t) = 1)) := by
  decide +kernel

theorem decide_ofBool_eq_one (b : Bool) : decide (F2.ofBool b = 1) = b := by
  cases b <;> decide

section Side

variable {G : ℕ} {M : ℕ → Bool} {e : SP (Fin 105)} {zs : Bool}
  (hb : ∀ φ < 19, F2.ofBool (G.testBit (off zs + φ)) = formVal M e (off zs + φ))
include hb

theorem accO_eq {a : ℕ} (ha : a < 3) :
    accO (off zs) G a = accW fun t => M (vBase zs + a + 3 * t) := by
  have key : ∀ r < 4, G.testBit (off zs + 4 * a + r) = decide (∑ t : Fin 7,
      F2.ofBool ((rowsL.getD r 0).testBit t) * F2.ofBool (M (vBase zs + a + 3 * t)) = 1) :=
    fun r hr => by
      rw [Nat.add_assoc, ← formVal_ver M e zs ha hr, ← hb _ (by omega), decide_ofBool_eq_one]
  have key0 := key 0 (by norm_num)
  rw [Nat.add_zero] at key0
  rw [accO, key0, key 1 (by norm_num), key 2 (by norm_num), key 3 (by norm_num), accW_eq_rows]

theorem selO_eq : selO (off zs) G = selW fun a => accW fun t => M (vBase zs + a + 3 * t) := by
  simp only [selO, selW, accO_eq hb (by norm_num : 0 < 3), accO_eq hb (by norm_num : 1 < 3)]

theorem ofBool_sigB (i : Fin 3) :
    F2.ofBool (sigB (off zs) G i) = (synM zs M + checkMatrix *ᵥ dataS zs e) i := by
  rw [sigB, F2.ofBool_xor, Nat.add_assoc, Nat.add_assoc, hb _ (by omega), hb _ (by omega),
    Pi.add_apply, synM_eq M e, checkMatrix_mulVec_dataS M e]

end Side

/-- **Membership in the dual of the Hamming code**: the checks and the parity vanish. -/
theorem mem_dual_iff (w : Fin 7 → F2) :
    w ∈ Hamming743.code.dual ↔ checkMatrix *ᵥ w = 0 ∧ ∑ j, w j = 0 := by
  rw [← ofGenerator_generatorMatrix, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  revert w
  decide +kernel

/-- The leader of a syndrome has odd parity exactly when the syndrome is not trivial. -/
theorem sum_hamLeader (s : Fin 3 → F2) : ∑ j, hamLeader s j = if s = 0 then 0 else 1 := by
  have h1 := checkMatrix_mulVec_hamLeader s
  have h2 := hammingNorm_hamLeader_le s
  generalize hamLeader s = w at h1 h2
  subst h1
  revert w
  decide +kernel

theorem ite_ofBool_eq : ∀ b : Fin 3 → Bool,
    (if (fun i => F2.ofBool (b i)) = 0 then (0 : F2) else 1) = F2.ofBool (b 0 || b 1 || b 2) := by
  decide

theorem ofBool_add_eq_zero : ∀ A B C : Bool, (!(xor (xor A B) C)) = true →
    F2.ofBool A + F2.ofBool B + F2.ofBool C = 0 := by
  decide

/-- The number of a syndrome, as `sigO` computes it. -/
def synNum (b : Fin 3 → Bool) : ℕ :=
  (if b 0 then 1 else 0) + (if b 1 then 2 else 0) + (if b 2 then 4 else 0)

theorem isLight_of_synNum : ∀ b c : Fin 3 → Bool,
    (synNum b = 0 ∨ synNum c = 0 ∨ synNum b = synNum c) →
      IsLight (fun i => F2.ofBool (b i)) (fun i => F2.ofBool (c i)) := by
  decide

/-- **The data operator corrected by the two leaders is in the dual of the Hamming code**, when
the check accepts the packed values of a side. -/
theorem l2_of {G : ℕ} {M : ℕ → Bool} {e : SP (Fin 105)} {zs : Bool}
    (hb : ∀ φ < 19, F2.ofBool (G.testBit (off zs + φ)) = formVal M e (off zs + φ))
    (hl : l2O (off zs) G = true) :
    hamLeader (synM zs M + checkMatrix *ᵥ dataS zs e) + hamLeader (synM zs M) + dataS zs e ∈
      Hamming743.code.dual := by
  have hσ : synM zs M + checkMatrix *ᵥ dataS zs e =
      fun i : Fin 3 => F2.ofBool (sigB (off zs) G i) :=
    funext fun i => (ofBool_sigB hb i).symm
  have hσM : synM zs M = fun i : Fin 3 => F2.ofBool (G.testBit (off zs + (12 + i))) :=
    funext fun i => by rw [synM_eq M e, hb _ (by omega)]
  have hpar : ∑ j, dataS zs e j = F2.ofBool (G.testBit (off zs + 18)) := by
    rw [sum_dataS M e, hb _ (by norm_num)]
  rw [mem_dual_iff]
  refine ⟨?_, ?_⟩
  · rw [mulVec_add, mulVec_add, checkMatrix_mulVec_hamLeader, checkMatrix_mulVec_hamLeader]
    funext i
    simp only [Pi.add_apply, Pi.zero_apply]
    generalize synM zs M i = x
    generalize (checkMatrix *ᵥ dataS zs e) i = y
    revert x y
    decide
  · simp only [Pi.add_apply]
    rw [sum_add_distrib, sum_add_distrib, sum_hamLeader, sum_hamLeader, hpar, hσ, hσM,
      ite_ofBool_eq, ite_ofBool_eq]
    simp only [l2O] at hl
    simpa using ofBool_add_eq_zero _ _ _ hl

/-! ### One fault -/

/-- **One fault in the EC gadget with attempts** (Definitions 10.17 and 10.18 at `t = 1`,
Section 14.5.2). Let the fault be the Pauli operator `v` on the qubits of a fault at the
location `p` (`AGP.Compile.faultQ`), left after it, with the outcome of `p` flipped by `δ`, and
let the chosen attempts `a₀` and `aP` be those whose verifier words, flipped by the fault, are
the first accepted (the verifiers of the `|0̄⟩` ancillas on the `X` side, those of the `|+̄⟩`
ancillas on the `Z` side). Then the syndromes of the two sides, read off the flipped slot
outcomes plus those of the data part of the final operator `e`, are light, and on each side the
data part of `e`, corrected by the leaders of the flipped syndrome read and of the total
syndrome, is in the dual of the Hamming code. -/
theorem ecLoc_one_fault (z : Bool) {a₀ aP p : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3)
    (hp : p < (ecLoc z a₀ aP).length) (v : SP (Fin 105))
    (hv : ∀ q : Fin 105, (q : ℕ) ∉ faultQ p ((ecLoc z a₀ aP)[p]) → v.1 q = 0 ∧ v.2 q = 0)
    (δ : Bool)
    (hsel : ∀ zs : Bool, (bif zs then aP else a₀) = selW fun a => accW fun t =>
      faultFlips (ecLoc z a₀ aP) p v δ (vBase zs + a + 3 * t)) :
    IsLight (synM false (faultFlips (ecLoc z a₀ aP) p v δ) +
        checkMatrix *ᵥ dataS false (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v))
      (synM true (faultFlips (ecLoc z a₀ aP) p v δ) +
        checkMatrix *ᵥ dataS true (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v)) ∧
    ∀ zs : Bool,
      hamLeader (synM zs (faultFlips (ecLoc z a₀ aP) p v δ) +
          checkMatrix *ᵥ dataS zs (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v)) +
        hamLeader (synM zs (faultFlips (ecLoc z a₀ aP) p v δ)) +
        dataS zs (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v) ∈ Hamming743.code.dual := by
  have hL : (ecLoc z a₀ aP).length = 342 := length_ecLoc z a₀ aP
  have hp' : p < 342 := hL ▸ hp
  have hgood := ecGood_eq_true z ha₀ haP
  simp only [ecGood, Bool.and_eq_true] at hgood
  have hchk := chkLoc_of_sweepF a₀ aP _ 0 hgood.1 p hp
  rw [zero_add] at hchk
  obtain ⟨Gx, Gz, hx, hz, hfin⟩ := chkLoc_sound hchk hv δ
  have hval : ∀ φ < 64, dotSP (colSP (dualRowN ((ecLoc z a₀ aP).drop (p + 1)) (p + 1) patAt D0)
      φ) v + F2.ofBool (δ && (patAt p).testBit φ) = formVal (faultFlips (ecLoc z a₀ aP) p v δ)
        (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v) φ := fun φ hφ => by
    rw [testBit_patAt p hp' φ hφ, add_comm]
    exact dotSP_colSP_dualRowN hL hp' v δ hφ
  have hbx : ∀ φ < 19, F2.ofBool (Gx.testBit (off false + φ)) =
      formVal (faultFlips (ecLoc z a₀ aP) p v δ) (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v)
        (off false + φ) := fun φ hφ => by
    simp only [off, Bool.cond_false, zero_add]
    rw [hx φ (by omega), hval φ (by omega)]
  have hbz : ∀ φ < 19, F2.ofBool (Gz.testBit (off true + φ)) =
      formVal (faultFlips (ecLoc z a₀ aP) p v δ) (pathPush ((ecLoc z a₀ aP).drop (p + 1)) v)
        (off true + φ) := fun φ hφ => by
    simp only [off, Bool.cond_true]
    rw [hz _ (by omega) (by omega), hval _ (by omega)]
  obtain ⟨hlx, hlz, hlight⟩ :=
    hfin ((selO_eq hbx).trans (hsel false).symm) ((selO_eq hbz).trans (hsel true).symm)
  refine ⟨?_, fun zs => ?_⟩
  · rw [← funext (ofBool_sigB hbx), ← funext (ofBool_sigB hbz)]
    exact isLight_of_synNum _ _ hlight
  · cases zs
    · exact l2_of hbx hlx
    · exact l2_of hbz hlz

/-! ### A Pauli operator before the gadget -/

/-- A slot clear of the verifier forms has no bit in them. -/
theorem testBit_eq_false_of_verClear {n φ : ℕ} (h : verClear n = true)
    (hφ : φ < 12 ∨ (32 ≤ φ ∧ φ < 44)) : n.testBit φ = false := by
  simp only [verClear, Bool.and_eq_true, beq_iff_eq] at h
  rcases hφ with hφ | ⟨hφ1, hφ2⟩
  · have := Nat.testBit_mod_two_pow n 12 φ
    rw [h.1, Nat.zero_testBit] at this
    simpa [hφ] using this.symm
  · have := Nat.testBit_mod_two_pow (n >>> 32) 12 (φ - 32)
    rw [h.2, Nat.zero_testBit, Nat.testBit_shiftRight, show 32 + (φ - 32) = φ by omega] at this
    simpa [show φ - 32 < 12 by omega] using this.symm

/-- **The flips of a Pauli operator present before the gadget leave every verifier word
accepted**: they flip the verifier words by accepted words (the verifiers and their ancillas are
prepared inside the gadget), so that a raw verifier word and the same word with the flips of
the frames removed are accepted together (`AGP.Compile.accW_xor`). -/
theorem accW_flips_ecLoc (z : Bool) {a₀ aP : ℕ} (ha₀ : a₀ < 3) (haP : aP < 3)
    (f : SP (Fin 105)) (zs : Bool) {a : ℕ} (ha : a < 3) :
    accW (fun t => (flips (ecLoc z a₀ aP) f).getD (vBase zs + a + 3 * t) false) = true := by
  have hL := length_ecLoc z a₀ aP
  have hgood := ecGood_eq_true z ha₀ haP
  simp only [ecGood, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hgood
  have hstart := hgood.2
  rw [sweepF_fst] at hstart
  have hzero : ∀ r < 4, formVal (fun k => (flips (ecLoc z a₀ aP) f).getD k false)
      (pathPush (ecLoc z a₀ aP) f) (off zs + (4 * a + r)) = 0 := fun r hr => by
    have hφ : off zs + (4 * a + r) < 64 := by cases zs <;> simp [off] <;> omega
    have hφ' : off zs + (4 * a + r) < 12 ∨
        (32 ≤ off zs + (4 * a + r) ∧ off zs + (4 * a + r) < 44) := by
      cases zs <;> simp [off] <;> omega
    have h1 := dotSP_dualRow (ecLoc z a₀ aP)
      (fun j => F2.ofBool ((patAt (0 + j)).testBit (off zs + (4 * a + r))))
      (colSP D0 (off zs + (4 * a + r))) f
    rw [← colSP_dualRowN patAt_lt hφ, hL] at h1
    have h2 : dotSP (colSP (dualRowN (ecLoc z a₀ aP) 0 patAt D0) (off zs + (4 * a + r))) f =
        0 := by
      change ∑ q, colV _ _ q * f.1 q + ∑ q, colV _ _ q * f.2 q = 0
      rw [sum_eq_zero fun q _ => ?_, sum_eq_zero fun q _ => ?_, add_zero]
      · rw [← colV_getSlot _ q hφ, testBit_eq_false_of_verClear (hstart q q.isLt).2 hφ',
          F2.ofBool_false, zero_mul]
      · rw [← colV_getSlot _ q hφ, testBit_eq_false_of_verClear (hstart q q.isLt).1 hφ',
          F2.ofBool_false, zero_mul]
    have hsum : ∑ k ∈ range 342, F2.ofBool (wt (off zs + (4 * a + r)) k &&
        (flips (ecLoc z a₀ aP) f).getD k false) = ∑ k ∈ range 342,
          F2.ofBool ((patAt (0 + k)).testBit (off zs + (4 * a + r))) *
            F2.ofBool ((flips (ecLoc z a₀ aP) f).getD k false) := sum_congr rfl fun k hk => by
      rw [zero_add, testBit_patAt k (mem_range.1 hk) _ hφ, F2.ofBool_and]
    rw [formVal, hsum]
    exact h1.trans h2
  have hrow : ∀ r < 4, ∑ t : Fin 7, F2.ofBool ((rowsL.getD r 0).testBit t) *
      F2.ofBool ((flips (ecLoc z a₀ aP) f).getD (vBase zs + a + 3 * t) false) = 0 :=
    fun r hr => (formVal_ver _ _ zs ha hr).symm.trans (hzero r hr)
  simp only [accW_eq_rows, hrow 0 (by norm_num), hrow 1 (by norm_num), hrow 2 (by norm_num),
    hrow 3 (by norm_num)]
  decide

/-- **Flipping a word by an accepted word does not change its acceptance**: the checks and the
parity are linear. -/
theorem accW_xor : ∀ c : W7, accW c = true → ∀ w : W7,
    accW (fun t => xor (w t) (c t)) = accW w := by
  decide +kernel

end Compile

end AGP
