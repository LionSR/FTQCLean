/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Toric.MLThreshold
import FTQCLean.FT.Counting.Percolation.ToricCutPercolation
import FTQCLean.FT.Counting.Percolation.ErasureRisk

/-!
# Logical erasure rank and transverse cuts on the torus

A new finite bound. Charge each independent invisible Pauli coordinate
to a winding direction in either the primal or the dual erased graph.
Counting directions instead of declaring total loss at the first loop
retains the partial information about the two logical qubits.

For independent erasures of rate `r < 1/3` the mean logical rank is
at most four times `cutWrapBound L r`. Together with the complementary
rank identity this controls both small and large erasure rates.
-/

open Finset Module

namespace Toric.Percolation

variable {L : ℕ}

/-- The first bit selects the dual (X) or primal (Z) graph.
The second selects the winding direction. -/
def winds (E : Finset (Edge L)) (d : Bool × Bool) : Prop :=
  Wraps d.2 (if d.1 then dualEdges E else E)

open Classical in
/-- Available winding directions. A diagonal cycle can contribute
two directions, so their count is only an upper bound on rank. -/
noncomputable def directions (E : Finset (Edge L)) : Finset (Bool × Bool) :=
  univ.filter (winds E)

private def sector (b : Bool) : Symp (Edge L) F2 →ₗ[F2] (Edge L → F2) where
  toFun v := if b then dualChain (Symp.x v) else Symp.z v
  map_add' _ _ := by cases b <;> rfl
  map_smul' _ _ := by cases b <;> rfl

private def parities (cut : Site L) :
    Symp (Edge L) F2 →ₗ[F2] (Bool × Bool → F2) :=
  LinearMap.pi fun d => (windingAlong d.2 cut).comp (sector d.1)

private theorem closed (hL : 2 ≤ L) {v : Symp (Edge L) F2}
    (hv : v ∈ Symp.dual (toricCode L hL).toStabCode.hat) (b : Bool) :
    boundary (sector b v) = 0 := by
  obtain ⟨hx, hz⟩ := CSSCode.mem_dual_hat_toStabCode.mp hv
  apply (mem_dual_xStabilizers_iff hL _).mp
  cases b
  · exact hz
  · exact dualChain_mem_dual_xStabilizers hL hx

private theorem parities_mem (hL : 2 ≤ L) (cut : Site L) (E : Finset (Edge L))
    {v : Symp (Edge L) F2}
    (hv : v ∈ Symp.dual (toricCode L hL).toStabCode.hat ⊓ Symp.supported (E : Set _)) :
    parities cut v ∈ LinearCode.supp (directions E : Set (Bool × Bool)) := by
  classical
  intro d hd
  by_contra hn
  apply hd
  apply mem_filter.mpr
  refine ⟨mem_univ _, wraps_of_closed hL ?_ (closed hL hv.1 d.1)
    (cut := cut) (o := d.2) hn⟩
  intro e he
  cases d with
  | mk b o =>
    cases b
    · change e ∈ E
      exact Classical.byContradiction fun h => he (hv.2 e h).2
    · change e ∈ dualEdges E
      rw [mem_dualEdges]
      exact Classical.byContradiction fun h => he (hv.2 _ h).1

private theorem hat_of_parities_eq_zero (hL : 2 ≤ L) (cut : Site L)
    {v : Symp (Edge L) F2} (hv : v ∈ Symp.dual (toricCode L hL).toStabCode.hat)
    (hz : parities cut v = 0) : v ∈ (toricCode L hL).toStabCode.hat := by
  have h (b : Bool) : sector b v ∈ (toricCode L hL).C_Z := by
    rw [mem_zStabilizers_iff, bounds_iff_winding_eq_zero hL cut (closed hL hv b)]
    exact Prod.ext (congrFun hz (b, true)) (congrFun hz (b, false))
  rw [CSSCode.mem_hat_toStabCode, mem_xStabilizers_iff_dual]
  exact ⟨h true, h false⟩

/-- **Charge logical rank to winding directions.** A parity coordinate
that can be nonzero must have a winding witness on the erased sites. -/
theorem logicalCount_le_directions (hL : 2 ≤ L) (E : Finset (Edge L)) :
    (toricCode L hL).toStabCode.logicalCount E ≤ (directions E).card := by
  have : NeZero L := ⟨by omega⟩
  let cut : Site L := (0, 0)
  let S := (toricCode L hL).toStabCode
  let V := Symp.dual S.hat ⊓ Symp.supported (E : Set _)
  let U := S.hat ⊓ Symp.supported (E : Set _)
  let f := (parities cut).comp V.subtype
  have hi : LinearMap.range f ≤ LinearCode.supp (directions E : Set (Bool × Bool)) := by
    rintro _ ⟨v, rfl⟩
    exact parities_mem hL cut E v.property
  have hk : LinearMap.ker f ≤ U.comap V.subtype := by
    intro v hv
    exact ⟨hat_of_parities_eq_zero hL cut v.property.1 (LinearMap.mem_ker.mp hv), v.property.2⟩
  have hb := Submodule.finrank_mono hi
  rw [LinearCode.finrank_supp] at hb
  have ha := Submodule.finrank_mono hk
  have eq : finrank F2 (U.comap V.subtype) = finrank F2 U :=
    (Submodule.comapSubtypeEquivOfLe (S.hat_inf_le_dual_inf E)).finrank_eq
  rw [eq] at ha
  have hdim := f.finrank_range_add_finrank_ker
  change finrank F2 V - finrank F2 U ≤ _
  omega

private theorem direction_le (hL : 2 ≤ L) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3)
    (d : Bool × Bool) :
    ∑ E : Finset (Edge L) with d ∈ directions E, faultWeight (fun _ => r) E ≤
      cutWrapBound L r := by
  classical
  have hw := isLocalStochastic_faultWeight (p := fun _ : Edge L => r)
    (fun _ => hr0) (fun _ => by linarith)
  have ht := prob_wraps_le_cut hL hw hr d.2
  rw [← sum_filter_eq_eventProb, sum_filter] at ht
  rw [sum_filter]
  by_cases h : d.1
  · let e : Finset (Edge L) ≃ Finset (Edge L) :=
      ⟨dualEdges, dualEdges, dualEdges_dualEdges, dualEdges_dualEdges⟩
    rw [← Equiv.sum_comp e]
    have card (E : Finset (Edge L)) : (dualEdges E).card = E.card := card_map _
    simpa only [e, Equiv.coe_fn_mk, directions, mem_filter, mem_univ, true_and, winds, h,
      ite_true, dualEdges_dualEdges, faultWeight_eq_pow, card] using ht
  · simpa only [directions, mem_filter, mem_univ, true_and, winds, h,
      Bool.false_eq_true, ite_false] using ht

/-- Expected number of ambiguous logical bits, with a linear prefactor
in the torus circumference. -/
theorem mean_logicalCount_le (hL : 2 ≤ L) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    ∑ E, ((toricCode L hL).toStabCode.logicalCount E : ℝ) * faultWeight (fun _ => r) E ≤
      4 * cutWrapBound L r := by
  classical
  calc
    _ ≤ ∑ E, ((directions (L := L) E).card : ℝ) * faultWeight (fun _ => r) E := by
      refine sum_le_sum fun E _ => mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (logicalCount_le_directions hL E)) ?_
      exact faultWeight_nonneg (fun _ => hr0) (fun _ => by linarith) _
    _ = ∑ d, ∑ E : Finset (Edge L) with d ∈ directions E, faultWeight (fun _ => r) E := by
      simp_rw [sum_filter]
      rw [sum_comm (s := (univ : Finset (Bool × Bool)))]
      refine sum_congr rfl fun E _ => ?_
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
    _ ≤ ∑ _ : Bool × Bool, cutWrapBound L r :=
      sum_le_sum fun d _ => direction_le hL hr0 hr d
    _ = _ := by simp

private theorem pointwise (hL : 2 ≤ L) (E : Finset (Edge L)) :
    let S := (toricCode L hL).toStabCode
    S.erasureRisk E ≤ 1 / 2 * S.logicalCount E ∧
    S.erasureRisk E ≤ 15 / 16 ∧
    15 / 16 - 15 / 64 * S.logicalCount Eᶜ ≤ S.erasureRisk E := by
  let S := (toricCode L hL).toStabCode
  have h := S.logicalCount_add_logicalCount_compl E
  rw [show S.numLogical = 2 from numLogical_toricCode L hL] at h
  have h' : S.logicalCount E ≤ 4 := by omega
  have eq : S.logicalCount Eᶜ = 4 - S.logicalCount E := by omega
  dsimp only [StabCode.erasureRisk]
  unfold S at eq h'
  rw [eq]
  interval_cases (toricCode L hL).toStabCode.logicalCount E <;> norm_num

/-- At low erasure rates partial loss costs at most half per
unresolved logical bit. -/
theorem toric_erasure_low (hL : 2 ≤ L) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    (toricCode L hL).toStabCode.meanErasureRisk (fun _ => r) ≤ 2 * cutWrapBound L r := by
  have h := sum_le_sum (s := univ) fun E _ => mul_le_mul_of_nonneg_right
    (pointwise hL E).1 (faultWeight_nonneg (p := fun _ => r) (fun _ => hr0)
      (fun _ => by linarith) E)
  simp_rw [mul_assoc, ← mul_sum] at h
  exact h.trans (by linarith [mean_logicalCount_le hL hr0 hr])

/-- At high erasure rates the decoder approaches a random guess at
the four logical Pauli bits. The error from `15 / 16` is at most
`(15 / 16) (L / 3) (3r)^L / (1 - 3r)`, where `r` is the survival rate. -/
theorem toric_erasure_high (hL : 2 ≤ L) {r : ℝ} (hr0 : 0 ≤ r) (hr : r < 1 / 3) :
    let a := (toricCode L hL).toStabCode.meanErasureRisk (fun _ => 1 - r)
    15 / 16 * (1 - cutWrapBound L r) ≤ a ∧ a ≤ 15 / 16 := by
  have hw := faultWeight_nonneg (p := fun _ : Edge L => 1 - r)
    (fun _ => by linarith) (fun _ => by linarith)
  constructor
  · have h := sum_le_sum (s := univ) fun E _ =>
      mul_le_mul_of_nonneg_right (pointwise hL E).2.2 (hw E)
    simp_rw [sub_mul, mul_assoc, sum_sub_distrib, ← mul_sum, sum_faultWeight, mul_one] at h
    refine le_trans ?_ h
    let e : Finset (Edge L) ≃ Finset (Edge L) :=
      Function.Involutive.toPerm compl compl_involutive
    have eq (E : Finset (Edge L)) :
        faultWeight (fun _ => 1 - r) (e E) = faultWeight (fun _ => r) E := by
      change faultWeight _ Eᶜ = _
      simp only [faultWeight, compl_compl, sub_sub_cancel, mul_comm]
    rw [← Equiv.sum_comp e (fun E =>
      ((toricCode L hL).toStabCode.logicalCount Eᶜ : ℝ) * faultWeight (fun _ => 1 - r) E)]
    simp_rw [eq, show ∀ E, (e E)ᶜ = E from fun E => compl_compl E]
    linarith [mean_logicalCount_le hL hr0 hr]
  · have h := sum_le_sum (s := univ) fun E _ =>
      mul_le_mul_of_nonneg_right (pointwise hL E).2.1 (hw E)
    rwa [← mul_sum, sum_faultWeight, mul_one] at h

end Toric.Percolation
