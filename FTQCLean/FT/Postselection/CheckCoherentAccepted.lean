/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCoherentUnitary

/-!
# The accepted magic component under arbitrary coherent unitaries

For the check of `CheckCoherentUnitary.coherent_unitary` (arbitrary unitaries on the locations
of the `Z`-flagged `d = 3` check of Chan, Strikis, Sun, Cai, arXiv:2609.17706 v3, Fig. 8, every
non-identity Pauli coefficient at most `q`, `954 q ≤ 1`):
* `parseval`: `|a|² + ∑ |b_k|² = 1` for each location (unitarity and the orthogonality of the
  Pauli matrices), so `|a| ≥ 1 - #terms · q²`;
* `accepted_ge`: the accepted output's component along `m̄` is at least
  `(1 - 954 q² - e · 954 q) ‖m̄‖²`;
* `unitary_relative`: `|⟨φ, out⟩| (1 - 954 q² - e · 954 q) ‖m̄‖² ≤ e (954 q)³ ‖φ‖ ‖m̄‖ |⟨m̄, out⟩|`
  for code vectors `φ ⊥ m̄`, so the wrong part relative to the accepted magic component is
  `O(q³)`.

The noise is unitary and memoryless on the system only; mixtures of such unitaries follow by
convexity, which is not stated as a theorem. Limits as in `CheckCoherentUnitary`.
-/

open Matrix hiding vec
open Finset Pauli Cultivation ColorCode2D CheckCircuit FlaggedCertificate CheckFlagged
  CheckFlaggedBound CheckCoherent CheckOverRotation CheckCoherentPhys CheckCoherentUnitary

namespace CheckCoherentAccepted

attribute [local irreducible] physLocs

/-- **Parseval for a unitary on the qubits of a location.** -/
theorem parseval (ℓ : Fin Lp) {U : CheckFlagged.Op} (hU : U ∈ unitaryGroup _ ℂ)
    (hS : U.IsSupportedOn (X := fun _ => F2) (Sq ℓ)) :
    ‖coef U 0‖ ^ 2 + ∑ k ∈ tmQ ℓ, ‖coef U (fault k).2.toSymp‖ ^ 2 = 1 := by
  have he := eq_sum_trace_smul_toMatrix_herm U
  rw [Fintype.card_fin] at he
  have htr : (Uᴴ * U).trace = 2 ^ 15 := by
    rw [← star_eq_conjTranspose, (mem_unitaryGroup_iff').1 hU, trace_one]; norm_num
  have hH : Uᴴ = ∑ v, star (coef U v) • toMatrix (herm v) := by
    conv_lhs => rw [he]
    simp only [conjTranspose_sum, conjTranspose_smul, (isHermitian_toMatrix_herm _).eq, coef]
  rw [hH, Finset.sum_mul, trace_sum] at htr
  simp only [smul_mul_assoc, trace_smul, smul_eq_mul] at htr
  have hsum : ∑ v, ‖coef U v‖ ^ 2 = 1 := by
    have : ∑ v, star (coef U v) * (toMatrix (herm v) * U).trace =
        ((∑ v, ‖coef U v‖ ^ 2 : ℝ) : ℂ) * 2 ^ 15 := by
      push_cast; rw [sum_mul]
      refine sum_congr rfl fun v _ => ?_
      rw [← Complex.conj_mul', RCLike.star_def, coef]; field_simp
    rw [this] at htr
    exact_mod_cast mul_right_cancel₀ (by norm_num) (htr.trans (one_mul _).symm)
  have h0 : (0 : Symp (Fin 15) F2) ∉ (tmQ ℓ).image fun k => (fault k).2.toSymp := fun h => by
    obtain ⟨k, -, e⟩ := mem_image.1 h; exact symp_ne k e
  rw [← hsum, ← sum_subset (subset_univ (insert 0 ((tmQ ℓ).image fun k => (fault k).2.toSymp)))
    fun v _ hv => by
      simp only [mem_insert, mem_image, not_or, not_exists, not_and] at hv
      rw [coef, coef_zero hS fun hs => by
        obtain ⟨k, hk, e⟩ := exists_fault ℓ hv.1 hs; exact hv.2 k hk e]; simp,
    sum_insert h0, sum_image (symp_inj ℓ)]

theorem norm_a_ge (ℓ : Fin Lp) {U : CheckFlagged.Op} (hU : U ∈ unitaryGroup _ ℂ)
    (hS : U.IsSupportedOn (X := fun _ => F2) (Sq ℓ)) {q : ℝ} (hc : ∀ v, v ≠ 0 → ‖coef U v‖ ≤ q) :
    1 - (tmQ ℓ).card * q ^ 2 ≤ ‖coef U 0‖ := by
  have hs : ∑ k ∈ tmQ ℓ, ‖coef U (fault k).2.toSymp‖ ^ 2 ≤ (tmQ ℓ).card * q ^ 2 := by
    rw [← nsmul_eq_mul, ← sum_const]
    exact sum_le_sum fun k _ => pow_le_pow_left₀ (norm_nonneg _) (hc _ (symp_ne k)) 2
  nlinarith [parseval ℓ hU hS, norm_coef0_le hU, norm_nonneg (coef U 0)]

theorem prod_ge {ι : Type*} (s : Finset ι) (y x : ι → ℝ) (hy0 : ∀ i, 0 ≤ y i)
    (hy1 : ∀ i, y i ≤ 1) (hx : ∀ i, 1 - x i ≤ y i) : 1 - ∑ i ∈ s, x i ≤ ∏ i ∈ s, y i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, prod_insert ha]
    have hP0 := prod_nonneg fun i (_ : i ∈ s) => hy0 i
    have hP1 := prod_le_one₀ (fun i (_ : i ∈ s) => hy0 i) fun i _ => hy1 i
    nlinarith [mul_nonneg (sub_nonneg.2 (hy1 a)) (sub_nonneg.2 hP1), hx a]

theorem out_one : outL (circ posP fun _ => (1 : CheckFlagged.Op)) = mag := by
  have hat : ∀ bb, atPos posP (fun _ => (1 : CheckFlagged.Op)) bb = fun _ => 1 := fun bb => by
    funext n; simp [atPos]
  have h1 := ideal_lift 1
  norm_num at h1
  change (1 / 64 : ℂ) • (tN *ᵥ readout ((CheckGSJBound.run gB _ * p6 1 *
    CheckGSJBound.run gA _) *ᵥ lift (tNᴴ *ᵥ mag))) = mag
  rw [hat, hat, CheckGSJBound.run_one, CheckGSJBound.run_one, h1, readout_lift, mulVec_smul,
    smul_smul, mulVec_mulVec, CheckGSJBound.tN_mul_conjTranspose, one_mulVec]
  norm_num

/-- **The accepted magic component** is at least `(1 - 954 q² - e · 954 q) ‖m̄‖²`. -/
theorem accepted_ge (U : Fin Lp → CheckFlagged.Op) (hU : ∀ ℓ, U ℓ ∈ unitaryGroup _ ℂ)
    (hS : ∀ ℓ, (U ℓ).IsSupportedOn (X := fun _ => F2) (Sq ℓ)) {q : ℝ}
    (hc : ∀ ℓ v, v ≠ 0 → ‖coef (U ℓ) v‖ ≤ q) (hq0 : 0 ≤ q) (hq : 954 * q ≤ 1) :
    (1 - 954 * q ^ 2 - Real.exp 1 * (954 * q)) * CheckGSJBound.sq mag ≤
      ‖star mag ⬝ᵥ outL (circ posP U)‖ := by
  set a : Fin Lp → ℂ := fun ℓ => coef (U ℓ) 0
  set b : Fin Lp → Fin N → ℂ := fun ℓ k => coef (U ℓ) (fault k).2.toSymp *
    phaseChar (numY (fault k).2.toSymp : ZMod 4)
  have hUe : U = Uop tmQ a b := funext fun ℓ => expand ℓ (U ℓ) (hS ℓ)
  have hm : 0 ≤ CheckGSJBound.sq mag := sum_nonneg fun _ _ => by positivity
  have hmm : star mag ⬝ᵥ mag = ((CheckGSJBound.sq mag : ℝ) : ℂ) := by
    simp [dotProduct, CheckGSJBound.sq, Complex.conj_mul']
  have hv : ∀ r : Fin Lp → Option (Fin N), ‖∏ ℓ, w tmQ a b ℓ (r ℓ)‖ ≤ ∏ ℓ, v tmQ q ℓ (r ℓ) :=
    fun r => by
      rw [norm_prod]
      refine prod_le_prod₀ (fun _ _ => norm_nonneg _) fun ℓ _ => ?_
      rcases r ℓ with _ | k
      · exact norm_coef0_le (hU ℓ)
      · simp only [w, v, Option.elim]; split_ifs
        · rw [norm_mul, phaseChar_apply, norm_pow, Complex.norm_I, one_pow, mul_one]
          exact hc ℓ _ (symp_ne k)
        · simp
  set f : (Fin Lp → Option (Fin N)) → ℂ := fun r => (∏ ℓ, w tmQ a b ℓ (r ℓ)) *
    (star mag ⬝ᵥ outL (circ posP fun ℓ => toMatrix (Qm (r ℓ))))
  set P : (Fin Lp → Option (Fin N)) → Prop := fun r => 1 ≤ (univ.filter fun ℓ => r ℓ ≠ none).card
  have hrest : ‖∑ r ∈ univ.filter P, f r‖ ≤ Real.exp 1 * (954 * q) * CheckGSJBound.sq mag := by
    refine (norm_sum_le _ _).trans ?_
    calc _ ≤ ∑ r ∈ univ.filter P, (if 1 ≤ (univ.filter fun ℓ => r ℓ ≠ none).card
          then ∏ ℓ, v tmQ q ℓ (r ℓ) else 0) * CheckGSJBound.sq mag :=
          sum_le_sum fun (r : Fin Lp → Option (Fin N)) hr => by
            rw [ite_eq_left_iff.2 fun h => absurd (mem_filter.1 hr).2 h, norm_mul]
            exact mul_le_mul (hv r) ((CheckGSJBound.norm_dot_le _ _).trans ((Real.sqrt_le_sqrt
              (mul_le_mul_of_nonneg_left (sq_outM_le _ (circ_sq posP r)) hm)).trans
              (Real.sqrt_mul_self hm).le)) (norm_nonneg _)
              (prod_nonneg fun ℓ _ => v_nonneg tmQ hq0 ℓ _)
      _ ≤ _ := by
        rw [← sum_mul]
        refine mul_le_mul_of_nonneg_right ((sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun r _ _ => by
            split_ifs; exacts [prod_nonneg fun ℓ _ => v_nonneg tmQ hq0 ℓ _, le_rfl]).trans ?_) hm
        have := tail_choice tmQ 1 hq0 (by rw [M_Q]; norm_num) (by rw [M_Q]; exact_mod_cast hq)
        rwa [M_Q, Nat.cast_ofNat, pow_one] at this
  have hzero : ∑ r ∈ univ.filter (fun r => ¬ P r), f r =
      (∏ ℓ, a ℓ) * ((CheckGSJBound.sq mag : ℝ) : ℂ) := by
    rw [sum_eq_single_of_mem (fun _ => none) (by simp [P])]
    · simp only [f, w, Qm, map_one, out_one, hmm]
    · intro r hr hne
      refine absurd (funext fun ℓ => ?_) hne
      by_contra hℓ
      exact (mem_filter.1 hr).2 (card_pos.2 ⟨ℓ, by simpa using hℓ⟩)
  have hprod : 1 - 954 * q ^ 2 ≤ ∏ ℓ, ‖a ℓ‖ := by
    have := prod_ge univ (fun ℓ => ‖a ℓ‖) (fun ℓ => (tmQ ℓ).card * q ^ 2) (fun _ => norm_nonneg _)
      (fun ℓ => norm_coef0_le (hU ℓ)) fun ℓ => norm_a_ge ℓ (hU ℓ) (hS ℓ) (hc ℓ)
    rwa [← sum_mul, show (∑ ℓ, ((tmQ ℓ).card : ℝ)) = 954 by exact_mod_cast M_Q] at this
  rw [hUe, outL_expand posP tmQ a b hpos, dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  rw [← sum_filter_add_sum_filter_not univ P, hzero]
  have h2 := norm_sub_norm_le ((∏ ℓ, a ℓ) * ((CheckGSJBound.sq mag : ℝ) : ℂ))
    (-∑ r ∈ univ.filter P, f r)
  rw [sub_neg_eq_add, norm_neg, norm_mul, norm_prod, Complex.norm_of_nonneg hm, add_comm] at h2
  generalize ‖∑ r ∈ univ.filter P, f r‖ = B at hrest h2
  generalize ‖(∑ r ∈ univ.filter P, f r) + (∏ ℓ, a ℓ) * ((CheckGSJBound.sq mag : ℝ) : ℂ)‖ = T
    at h2 ⊢
  generalize ∏ ℓ, ‖a ℓ‖ = Pa at hprod h2
  generalize CheckGSJBound.sq mag = m at hm hrest h2 ⊢
  nlinarith

/-- **Arbitrary coherent unitaries: the wrong part relative to the accepted magic component is
`O(q³)`**: `|⟨φ, out⟩| (1 - 954 q² - e · 954 q) ‖m̄‖² ≤ e (954 q)³ ‖φ‖ ‖m̄‖ |⟨m̄, out⟩|` for every
code vector `φ ⊥ m̄`, under the hypotheses of `CheckCoherentUnitary.coherent_unitary`. -/
theorem unitary_relative (U : Fin Lp → CheckFlagged.Op) (hU : ∀ ℓ, U ℓ ∈ unitaryGroup _ ℂ)
    (hS : ∀ ℓ, (U ℓ).IsSupportedOn (X := fun _ => F2) (Sq ℓ)) {q : ℝ}
    (hc : ∀ ℓ v, v ≠ 0 → ‖coef (U ℓ) v‖ ≤ q) (hq0 : 0 ≤ q) (hq : 954 * q ≤ 1)
    {φ : (Fin 7 → F2) → ℂ} (hφ : φ ∈ tri7.toStabCode.codeSpace) (hφm : star φ ⬝ᵥ mag = 0) :
    ‖star φ ⬝ᵥ outL (circ posP U)‖ *
      ((1 - 954 * q ^ 2 - Real.exp 1 * (954 * q)) * CheckGSJBound.sq mag) ≤
      Real.exp 1 * (954 * q) ^ 3 * Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) *
        ‖star mag ⬝ᵥ outL (circ posP U)‖ := by
  have hw := coherent_unitary U hU hS hc hq0 hq hφ hφm
  have hA := accepted_ge U hU hS hc hq0 hq
  have h3 := norm_nonneg (star φ ⬝ᵥ outL (circ posP U))
  have h2 := norm_nonneg (star mag ⬝ᵥ outL (circ posP U))
  have h4 : 0 ≤ Real.exp 1 * (954 * q) ^ 3 *
      Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) := by positivity
  generalize ‖star mag ⬝ᵥ outL (circ posP U)‖ = A at hA h2 ⊢
  generalize ‖star φ ⬝ᵥ outL (circ posP U)‖ = x at hw h3 ⊢
  generalize Real.exp 1 * (954 * q) ^ 3 *
    Real.sqrt (CheckGSJBound.sq φ * CheckGSJBound.sq mag) = W at hw h4 ⊢
  generalize (1 - 954 * q ^ 2 - Real.exp 1 * (954 * q)) * CheckGSJBound.sq mag = t at hA ⊢
  by_cases ht : 0 ≤ t
  · exact mul_le_mul hw hA ht h4
  · nlinarith

end CheckCoherentAccepted
