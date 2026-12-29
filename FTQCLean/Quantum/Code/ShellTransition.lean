/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.WeightOverlap
import Mathlib.RingTheory.Polynomial.Pochhammer

/-!
# Logical transitions at a Hamming shell

Take a logical vector vanishing at an input word. Detectability prevents
resetting one error pattern and then projecting back into the code from
creating amplitude at that word. Summing this obstruction over a shell
costs a binomial moment. Polynomial weighting tests the binomial moment
itself against the input rejection, giving a second factor of rejection.
-/

open Finset Matrix
open scoped Polynomial

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq X]

private def changed (x y : ι → X) := univ.filter fun i => x i ≠ y i

private def replaceOn (x y z : ι → X) (i : ι) : X :=
  if i ∈ changed x y then y i else z i

/-- Map the pattern of `y` to the pattern of `x` exactly on their
disagreement set. -/
private def resetPattern (x y : ι → X) : Matrix (ι → X) (ι → X) ℂ :=
  Matrix.of fun u v =>
    if (∀ i ∈ changed x y, u i = x i) ∧ v = replaceOn x y u then 1 else 0

private theorem resetPattern_supported (x y : ι → X) :
    (resetPattern x y).IsSupportedOn (changed x y) := by
  constructor
  · rintro u v ⟨i, hi, hne⟩
    refine ite_eq_right fun h => hne ?_
    rw [h.2, replaceOn, ite_eq_right hi]
  · intro u v u' v' hu hv h h'
    have ha : (∀ i ∈ changed x y, u i = x i) ↔ (∀ i ∈ changed x y, u' i = x i) :=
      ⟨fun h i hi => (hu i hi).symm.trans (h i hi), fun h i hi => (hu i hi).trans (h i hi)⟩
    have hb : v = replaceOn x y u ↔ v' = replaceOn x y u' := by
      rw [funext_iff, funext_iff]
      refine forall_congr' fun i => ?_
      by_cases hi : i ∈ changed x y
      · rw [replaceOn, replaceOn, ite_eq_left hi, ite_eq_left hi, hv i hi]
      · rw [replaceOn, replaceOn, ite_eq_right hi, ite_eq_right hi,
          h i hi, h' i hi, eq_self, eq_self]
    simp only [resetPattern, Matrix.of_apply, ha, hb]

variable [Fintype X] {Q : QCode (ι → X)} {d r : ℕ}

private theorem resetPattern_apply (x y : ι → X) (w : (ι → X) → ℂ) (u : ι → X) :
    (resetPattern x y *ᵥ w) u =
      if ∀ i ∈ changed x y, u i = x i then w (replaceOn x y u) else 0 := by
  rw [mulVec, dotProduct, sum_eq_single (replaceOn x y u)]
  · simp [resetPattern]
  · intro z _ hz
    simp [resetPattern, hz]
  · simp

private theorem resetPattern_sum_le (x y : ι → X) (w : (ι → X) → ℂ) :
    ∑ u, Complex.normSq ((resetPattern x y *ᵥ w) u) ≤
      ∑ z, if ∀ i ∈ changed x y, z i = y i then Complex.normSq (w z) else 0 := by
  simp only [resetPattern_apply, apply_ite Complex.normSq, map_zero, ← sum_filter]
  refine sum_le_sum_of_injOn (replaceOn x y) ?_ ?_ (fun _ _ => le_rfl)
    (fun _ _ _ => Complex.normSq_nonneg _)
  · intro u hu z hz he
    apply funext
    intro i
    by_cases hi : i ∈ changed x y
    · rw [(mem_filter.mp hu).2 i hi, (mem_filter.mp hz).2 i hi]
    · simpa [replaceOn, hi] using congrFun he i
  · intro z hz
    obtain ⟨u, _, rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => ite_eq_left hi⟩

private theorem mask_count_le (x z : ι → X) (r : ℕ) :
    #{y ∈ univ.filter (fun y => hammingDist x y = r) |
      ∀ i ∈ changed x y, z i = y i} ≤ (hammingDist x z).choose r := by
  change _ ≤ (changed x z).card.choose r
  rw [← card_powersetCard]
  refine card_le_card_of_injOn (changed x) ?_ ?_
  · intro y hy
    obtain ⟨hy', he⟩ := mem_filter.mp hy
    refine mem_powersetCard.mpr ⟨fun i hi => ?_, (mem_filter.mp hy').2⟩
    exact mem_filter.mpr ⟨mem_univ _, (he i hi).symm ▸ (mem_filter.mp hi).2⟩
  · intro y hy w hw h
    apply funext
    intro i
    by_cases hi : i ∈ changed x y
    · rw [← (mem_filter.mp hy).2 i hi, ← (mem_filter.mp hw).2 i (h ▸ hi)]
    · have hi' : i ∉ changed x w := h ▸ hi
      simp only [changed, mem_filter, mem_univ, true_and, not_not] at hi hi'
      exact hi.symm.trans hi'

private theorem pattern_le (hd : Q.DistGE d) {x y : ι → X} {p : ℝ[X]}
    (hdeg : hammingDist x y + p.natDegree < d)
    {v : (ι → X) → ℂ} (hv : v ∈ Q) (hvx : v x = 0) :
    Complex.normSq (v y) * p.eval (hammingDist x y : ℝ) ^ 2 ≤
      (1 - Q.basisOverlap x) * ∑ z, if ∀ i ∈ changed x y, z i = y i then
        Complex.normSq (v z) * p.eval (hammingDist x z : ℝ) ^ 2 else 0 := by
  let D := diagonal fun z => ((p.eval (hammingDist x z : ℝ) : ℝ) : ℂ)
  have hdg : D ∈ siteErrors (fun _ => X) p.natDegree := by
    simpa only [hammingOn_univ] using diagonal_hammingOn_eval_mem univ x p
  have he : resetPattern x y * D ∈ Q.detectable :=
    distGE_succ_iff_siteErrors_le.mp (hd.mono hdeg)
      (mul_mem_siteErrors ((resetPattern_supported x y).mem_siteErrors le_rfl) hdg)
  obtain ⟨c, hc⟩ := mem_detectable_iff_forall_projMatrix_mulVec.mp he _ hv
  have hz : (Q.projMatrix *ᵥ (resetPattern x y *ᵥ (D *ᵥ v))) x = 0 := by
    rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc, hc, Pi.smul_apply, hvx, smul_zero]
  have hx : replaceOn x y x = y := by
    ext i
    by_cases hi : x i = y i <;> simp [replaceOn, changed, hi]
  have hh := (normSq_le_rejection_mul hz).trans
    (mul_le_mul_of_nonneg_left (resetPattern_sum_le x y (D *ᵥ v))
      (sub_nonneg.mpr (Q.basisOverlap_mem x).2))
  rw [resetPattern_apply, ite_eq_left (fun _ _ => rfl), hx] at hh
  simpa only [D, mulVec_diagonal, map_mul, Complex.normSq_ofReal, sq, mul_comm] using hh

/-- A shell transition estimate for every polynomial weight. No
assumption on the one-site alphabet size enters the binomial cost. -/
theorem DistGE.shell_transition_le (hd : Q.DistGE d) {x : ι → X} {p : ℝ[X]}
    (hdeg : r + p.natDegree < d)
    {v : (ι → X) → ℂ} (hv : v ∈ Q) (hvx : v x = 0) :
    (∑ y ∈ univ.filter (fun y => hammingDist x y = r), Complex.normSq (v y)) *
        p.eval (r : ℝ) ^ 2 ≤
      (1 - Q.basisOverlap x) * ∑ z, Complex.normSq (v z) *
        ((hammingDist x z).choose r * p.eval (hammingDist x z : ℝ) ^ 2) := by
  let B := univ.filter (fun y => hammingDist x y = r)
  let f (z : ι → X) := Complex.normSq (v z) * p.eval (hammingDist x z : ℝ) ^ 2
  have he (y : ι → X) (hy : y ∈ B) :
      Complex.normSq (v y) * p.eval (r : ℝ) ^ 2 ≤
        (1 - Q.basisOverlap x) * ∑ z, if ∀ i ∈ changed x y, z i = y i then f z else 0 := by
    rw [← (mem_filter.mp hy).2] at hdeg ⊢
    exact pattern_le hd hdeg hv hvx
  rw [sum_mul]
  refine (sum_le_sum he).trans ?_
  rw [← Finset.mul_sum, sum_comm]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => ?_)
    (sub_nonneg.mpr (Q.basisOverlap_mem x).2)
  rw [← sum_filter, sum_const, nsmul_eq_mul]
  have h : 0 ≤ f z := mul_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mask_count_le x z r)) h).trans_eq ?_
  unfold f
  ring

/-- If the weighted binomial moment is itself detectable and bounded by
`K`, two applications of detectability give the **square** of the rejection
probability. This need not assume that the logical vector is normalized. -/
theorem DistGE.shell_transition_sq_le (hd : Q.DistGE d)
    {x : ι → X} {p : ℝ[X]} {K : ℝ} (hr : 0 < r) (hdeg : r + 2 * p.natDegree < d)
    (hb : ∀ j : ℕ, j ≤ Fintype.card ι → (j.choose r : ℝ) * p.eval (j : ℝ) ^ 2 ≤ K)
    {v : (ι → X) → ℂ} (hv : v ∈ Q) (hvx : v x = 0) (hp : 0 < Q.basisOverlap x) :
    (∑ y ∈ univ.filter (fun y => hammingDist x y = r), Complex.normSq (v y)) *
        p.eval (r : ℝ) ^ 2 ≤
      (1 - Q.basisOverlap x) ^ 2 * K * ∑ z, Complex.normSq (v z) := by
  let q := Polynomial.C K -
    (Polynomial.C (r.factorial : ℝ)⁻¹ * descPochhammer ℝ r) * p ^ 2
  have he (j : ℕ) : q.eval (j : ℝ) = K - (j.choose r : ℝ) * p.eval (j : ℝ) ^ 2 := by
    simp only [q, Polynomial.eval_sub, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_pow, Nat.cast_choose_eq_descPochhammer_div, inv_mul_eq_div]
  have hq : q.natDegree < d := by
    refine (Polynomial.natDegree_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · rw [Polynomial.natDegree_C]
      omega
    refine Polynomial.natDegree_mul_le.trans_lt ?_
    rw [Polynomial.natDegree_pow]
    have := Polynomial.natDegree_C_mul_le (r.factorial : ℝ)⁻¹ (descPochhammer ℝ r)
    rw [descPochhammer_natDegree] at this
    omega
  have h₀ : q.eval 0 = K := by
    simpa only [Nat.cast_zero, Nat.choose_eq_zero_of_lt hr, zero_mul, sub_zero] using he 0
  have hq' (y : ι → X) (_ : Q.projMatrix y x ≠ 0) :
      0 ≤ q.eval (hammingDist x y : ℝ) := by
    rw [he]
    exact sub_nonneg.mpr (hb _ hammingDist_le_card_fintype)
  have hh := hd.basisOverlap_mul_le x q hq hq' v hv hp
  rw [h₀] at hh
  simp only [he, mul_sub, sum_sub_distrib, ← sum_mul] at hh
  refine (hd.shell_transition_le (p := p) (r := r) (by omega) hv hvx).trans ?_
  rw [pow_two, mul_assoc (1 - Q.basisOverlap x), mul_assoc (1 - Q.basisOverlap x)]
  refine mul_le_mul_of_nonneg_left ?_ (sub_nonneg.mpr (Q.basisOverlap_mem x).2)
  linarith

end QCode
