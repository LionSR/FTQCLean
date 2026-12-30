/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Channel.Capacity

/-!
# Predicting Pauli letters in a shallow circuit

We prove a variance estimate and two local projection estimates. We work
with finite outcome spaces and a matrix taking the product input basis to the
basis measured at the output. Locality is imposed on the entries of
the pulled back tests. Each input letter is used at most G times.
-/

open Matrix Finset
open scoped ComplexConjugate

namespace Reliability.ConePrediction

noncomputable section

variable {X Y J : Type*} [Fintype X] [Fintype Y]

/-- Squared norm in orthonormal coordinates. -/
def mass (v : X → ℂ) : ℝ := ∑ x, Complex.normSq (v x)

private theorem inner_mass (v : X → ℂ) :
    (mass v : ℂ) = star v ⬝ᵥ v := by
  simp only [mass, dotProduct, Complex.ofReal_sum,
    Complex.normSq_eq_conj_mul_self, Pi.star_apply, Complex.star_def]

theorem parseval [DecidableEq X] (U : Matrix Y X ℂ) (h : Uᴴ * U = 1) (v : X → ℂ) :
    mass (U *ᵥ v) = mass v := by
  apply Complex.ofReal_injective
  rw [inner_mass, inner_mass, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, h, one_mulVec]

/-- The expected value of a real function of the measurement result. -/
def mean (ψ : Y → ℂ) (f : Y → ℝ) : ℝ :=
  ∑ y, f y * Complex.normSq (ψ y)

/-- Apply a diagonal observable to one column and return to the input basis. -/
def response (U : Matrix Y X ℂ) (x : X) (f : Y → ℝ) : X → ℂ :=
  Uᴴ *ᵥ (fun y ↦ (f y : ℂ) * U y x)

omit [Fintype X] in
theorem diagonal (U : Matrix Y X ℂ) (x : X) (f : Y → ℝ) :
    response U x f x = (mean (U.col x) f : ℂ) := by
  simp only [response, Matrix.mulVec, dotProduct, conjTranspose_apply, mean,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.normSq_eq_conj_mul_self,
    col_apply, Complex.star_def]
  apply sum_congr rfl
  intros
  ring

theorem variance_eq [DecidableEq X] [DecidableEq Y] (U : Matrix Y X ℂ) (h : U * Uᴴ = 1)
    (x : X) (f : Y → ℝ) :
    mean (U.col x) (fun y ↦ f y ^ 2) - mean (U.col x) f ^ 2 =
      ∑ z ∈ univ.erase x, Complex.normSq (response U x f z) := by
  have hm : mass (response U x f) = mean (U.col x) (fun y ↦ f y ^ 2) := by
    rw [response, parseval Uᴴ (by rw [conjTranspose_conjTranspose, h])]
    simp only [mass, mean, col_apply, map_mul, Complex.normSq_ofReal, sq]
  rw [← hm, mass, ← add_sum_erase _ _ (mem_univ x), diagonal, Complex.normSq_ofReal]
  ring

omit [Fintype X] in
theorem response_sum [Fintype J] (U : Matrix Y X ℂ) (x : X) (f : J → Y → ℝ) :
    response U x (∑ j, f j) = ∑ j, response U x (f j) := by
  simp only [response, ← Matrix.mulVec_sum]
  congr 1
  ext1 y
  simp only [Finset.sum_apply, Complex.ofReal_sum, sum_mul]

private theorem sparse [Fintype J] (v : J → ℂ) (s : Finset J) (G : ℕ)
    (hs : s.card ≤ G) (hv : ∀ j, j ∉ s → v j = 0) :
    Complex.normSq (∑ j, v j) ≤ (G : ℝ) * ∑ j, Complex.normSq (v j) := by
  rw [← sum_subset (subset_univ s) (f := v) (fun j _ hj ↦ hv j hj),
      Complex.normSq_eq_norm_sq]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s
    (r := fun j ↦ ‖v j‖) (f := fun _ ↦ (1 : ℝ)) (g := fun j ↦ Complex.normSq (v j))
    (fun _ _ ↦ zero_le_one) (fun _ _ ↦ Complex.normSq_nonneg _)
    (fun _ _ ↦ by rw [one_mul, Complex.normSq_eq_norm_sq])
  simp only [sum_const, nsmul_eq_mul, mul_one] at h
  apply h.trans
  rw [← sum_subset (subset_univ s) (f := fun j ↦ Complex.normSq (v j))
    (by intro j _ hj; simp [hv j hj])]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hs)
    (sum_nonneg fun _ _ ↦ Complex.normSq_nonneg _)


section Counts

variable [Fintype J] [DecidableEq Y]

/-- Locality in the input basis. If the two words differ at letter i, a
diagonal test outside the forward set of i has zero matrix element between
them when pulled back through U. Only one input word x is required. -/
def Local {ι α : Type*} (letters : X → ι → α) (forward : ι → Finset J)
    (U : Matrix Y X ℂ) (x : X) (f : J → Y → ℝ) : Prop :=
  ∀ (z : X) (i : ι), letters z i ≠ letters x i →
    ∀ j, j ∉ forward i → response U x (f j) z = 0

/-- The factor is the largest forward set, with no dependence on the number
of tests meeting a backward set. -/
theorem variance {ι α : Type*} {letters : X → ι → α} (hl : Function.Injective letters)
    {forward : ι → Finset J} {G : ℕ} (hg : ∀ i, (forward i).card ≤ G)
    {U : Matrix Y X ℂ} (hu : U * Uᴴ = 1) {x : X} {f : J → Y → ℝ}
    (h : Local letters forward U x f) :
    mean (U.col x) (fun y ↦ ((∑ j, f j) y) ^ 2) - mean (U.col x) (∑ j, f j) ^ 2 ≤
      (G : ℝ) * ∑ j, (mean (U.col x) (fun y ↦ f j y ^ 2) - mean (U.col x) (f j) ^ 2) := by
  classical
  simp only [variance_eq U hu]
  simp only [response_sum, Finset.sum_apply]
  rw [sum_comm (s := (univ : Finset J)), mul_sum]
  apply sum_le_sum
  intro z hz
  have hn := hl.ne (mem_erase.mp hz).1
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hn
  exact sparse (fun j ↦ response U x (f j) z) (forward i) G (hg i) (h z i hi)

omit [DecidableEq Y] in
theorem mean_sum (ψ : Y → ℂ) (f : J → Y → ℝ) :
    mean ψ (∑ j, f j) = ∑ j, mean ψ (f j) := by
  simp only [mean, Finset.sum_apply, sum_mul]
  rw [sum_comm]

/-- For failure indicators the mean bounds the sum of variances. -/
theorem indicator_variance {ι α : Type*} {letters : X → ι → α}
    (hl : Function.Injective letters)
    {forward : ι → Finset J} {G : ℕ} (hg : ∀ i, (forward i).card ≤ G)
    {U : Matrix Y X ℂ} (hu : U * Uᴴ = 1) {x : X} {f : J → Y → ℝ}
    (h : Local letters forward U x f) (hf : ∀ j y, f j y = 0 ∨ f j y = 1) :
    mean (U.col x) (fun y ↦ ((∑ j, f j) y) ^ 2) - mean (U.col x) (∑ j, f j) ^ 2 ≤
      (G : ℝ) * mean (U.col x) (∑ j, f j) := by
  apply (variance hl hg hu h).trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg G)
  rw [mean_sum]
  refine sum_le_sum fun j _ ↦ ?_
  have he : (fun y ↦ f j y ^ 2) = f j := by
    funext y
    rcases hf j y with hz | hz <;> simp [hz]
  rw [he]
  exact sub_le_self _ (sq_nonneg _)

end Counts



/-- Mass of a nonzero result, with the input vector carrying its weight. -/
def risk (ψ : Y → ℂ) (f : Y → ℝ) : ℝ := by
  classical
  exact ∑ y, if f y = 0 then 0 else Complex.normSq (ψ y)

/-- No independence is needed in this implication. For unit mass the
left factor is the probability of passing all the tests. -/
theorem zero_bound {ψ : Y → ℂ} {f : Y → ℝ} (hf : ∀ y, 0 ≤ f y) {G : ℝ} (hg : 0 ≤ G)
    (hv : mean ψ (fun y ↦ f y ^ 2) - mean ψ f ^ 2 ≤ G * mean ψ f) :
    (1 - risk ψ f) * mean ψ f ≤ G * risk ψ f := by
  classical
  have hp : 0 ≤ risk ψ f := by
    refine sum_nonneg fun y _ ↦ ?_
    split <;> first | exact le_rfl | exact Complex.normSq_nonneg _
  have hm : 0 ≤ mean ψ f := sum_nonneg fun y _ ↦ mul_nonneg (hf y) (Complex.normSq_nonneg _)
  rcases hm.eq_or_lt with hz | hpos
  · rw [← hz, mul_zero]
    exact mul_nonneg hg hp
  have hc : mean ψ f ^ 2 ≤ risk ψ f * mean ψ (fun y ↦ f y ^ 2) := by
    unfold mean risk
    apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    · intro y _
      split <;> first | exact le_rfl | exact Complex.normSq_nonneg _
    · exact fun y _ ↦ mul_nonneg (sq_nonneg _) (Complex.normSq_nonneg _)
    · intro y _
      split
      · rename_i h
        simp [h]
      · exact le_of_eq (by ring)
  apply le_of_mul_le_mul_right _ hpos
  linarith only [hc, mul_le_mul_of_nonneg_left hv hp]



section Prediction

variable {E : Type*} [Fintype E]

/-- Joint probability that the measured word falls in S, allowing a
spectator register E entangled with the tested input. -/
def prob (S : Finset Y) (ψ : E → Y → ℂ) : ℝ :=
  ∑ e, ∑ y ∈ S, Complex.normSq (ψ e y)

private theorem add_sq (a b : ℂ) :
    Complex.normSq (a + b) ≤ 2 * Complex.normSq a + 2 * Complex.normSq b := by
  simp only [Complex.normSq_eq_norm_sq]
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le a b) 2).trans
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

private theorem compare [DecidableEq X] (U : Matrix Y X ℂ) (hu : Uᴴ * U = 1)
    (S : Finset Y) (ψ φ : E → X → ℂ) :
    prob S (fun e ↦ U *ᵥ ψ e) ≤ 2 * prob S (fun e ↦ U *ᵥ φ e) +
      2 * ∑ e, mass (ψ e - φ e) := by
  unfold prob
  rw [mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun e _ ↦ ?_
  rw [← parseval U hu, Matrix.mulVec_sub]
  refine le_trans (b := 2 * (∑ y ∈ S, Complex.normSq ((U *ᵥ φ e) y)) +
      2 * (∑ y ∈ S, Complex.normSq (((U *ᵥ ψ e) - U *ᵥ φ e) y))) ?_ ?_
  · rw [mul_sum, mul_sum, ← sum_add_distrib]
    apply sum_le_sum
    intro y _
    have hi := add_sq ((U *ᵥ φ e) y) (((U *ᵥ ψ e) - U *ᵥ φ e) y)
    rwa [Pi.sub_apply, add_sub_cancel] at hi
  · gcongr
    exact sum_le_sum_of_subset_of_nonneg (subset_univ S)
      (fun _ _ _ ↦ Complex.normSq_nonneg _)

variable [DecidableEq X]

/-- Retain just the predicted input letter. -/
def keep (ψ : E → X → ℂ) (x : X) (e : E) : X → ℂ :=
  ψ e x • Pi.single x 1

omit [Fintype Y] in
theorem test_kept (U : Matrix Y X ℂ) (S : Finset Y) (ψ : E → X → ℂ) (x : X) :
    prob S (fun e ↦ U *ᵥ keep ψ x e) =
      prob {x} ψ * ∑ y ∈ S, Complex.normSq (U y x) := by
  simp only [prob, keep, Matrix.mulVec_smul, Matrix.mulVec_single_one, Pi.smul_apply,
    smul_eq_mul, map_mul, col_apply, sum_singleton, sum_mul, mul_sum]
  rw [sum_comm]

theorem kept_error (ψ : E → X → ℂ) (x : X) :
    (∑ e, mass (ψ e - keep ψ x e)) = prob (univ.erase x) ψ := by
  unfold prob mass
  refine sum_congr rfl fun e _ ↦ ?_
  rw [← add_sum_erase _ _ (mem_univ x)]
  simp only [keep, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same,
    mul_one, sub_self, map_zero, zero_add]
  exact sum_congr rfl fun y hy ↦ by simp [Pi.single_eq_of_ne (mem_erase.mp hy).1]

/-- Both directions of the local prediction estimate. The two sides
compare a measured output probability with that of a basis input, times
the probability of guessing that input correctly. -/
theorem prediction (U : Matrix Y X ℂ) (hu : Uᴴ * U = 1) (S : Finset Y)
    (ψ : E → X → ℂ) (x : X) :
    let a := prob S (fun e ↦ U *ᵥ ψ e)
    let b := prob {x} ψ * ∑ y ∈ S, Complex.normSq (U y x)
    let c := prob (univ.erase x) ψ
    b ≤ 2 * a + 2 * c ∧ a ≤ 2 * b + 2 * c := by
  dsimp only
  rw [← test_kept, ← kept_error]
  refine ⟨?_, compare U hu S ψ (keep ψ x)⟩
  apply (compare U hu S (keep ψ x) ψ).trans
  apply le_of_eq
  congr 2
  exact sum_congr rfl fun e _ ↦ by
    rw [← neg_sub (ψ e), mass, mass]
    simp only [Pi.neg_apply, Complex.normSq_neg]

end Prediction


end

end Reliability.ConePrediction
