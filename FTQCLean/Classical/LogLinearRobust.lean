/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.SparseBallScale

/-!
# Robust binary local codes near rates zero and one

Strengthening of `exists_linear_robust_of_le`, using the same finite
range of lengths and dimensions. For every `n ≥ 64 E`, and dimensions
between `n/E` and `n−n/E`, the four component codes have relative
distance at least `1/D`, and both product expansions are at least
`3/(8D²)`, where `D = 24 E ⌈log₂(48E)⌉`. Thus the dependence on the
inverse rate margin improves from `E²` to `E log E` for the distance,
and from `E⁴` to `E² log² E` for robustness.

The counting and sparse-genericity method is that of
`RandomLinearRobust` and Kalachev–Panteleev, arXiv:2206.09973,
Theorem 1. These are new parameter estimates for that argument.
-/

open Finset Module

namespace LinearCode.SparseScale

universe u

noncomputable section

variable {E n k l : ℕ} {A B : Type u} [Fintype A] [Fintype B]

/-- Certified relative distance of each component and its dual. -/
def distance (E : ℕ) := 1 / (divisor E : ℝ)

/-- Certified product expansion, also valid for the dual pair. -/
def expansion (E : ℕ) := 3 / (8 * (divisor E : ℝ) ^ 2)

theorem distance_pos (hE : 1 ≤ E) : 0 < distance E := by
  have := divisor_pos hE
  unfold distance
  positivity

theorem expansion_pos (hE : 1 ≤ E) : 0 < expansion E := by
  have := divisor_pos hE
  unfold expansion
  positivity

theorem length_le (hE : 1 ≤ E) (n : ℕ) :
    (n : ℝ) ≤ divisor E * (radius E n + 1 : ℝ) := by
  exact_mod_cast (Nat.lt_mul_div_succ n (divisor_pos hE)).le

theorem product (hE : 1 ≤ E) (ht : 1 ≤ linT E n)
    {C₁ : LinearCode F2 A} {C₂ : LinearCode F2 B} (hA : Fintype.card A = n)
    (hB : Fintype.card B = n)
    (h₁ : IsSparseGeneric C₁ (2 * radius E n) (linT E n))
    (h₂ : IsSparseGeneric C₂ (2 * radius E n) (linT E n))
    (hrank : ∀ x ∈ dualTensor C₁ C₂, hammingNorm x ≤ radius E n * (radius E n + 1) →
      finrank F2 (colSpace x) ≤ linT E n) :
    IsProductExpanding C₁ C₂ (expansion E) := by
  let b := radius E n
  let D := (divisor E : ℝ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (show 1 ≤ divisor E from divisor_pos hE)
  have hD0 : 0 < D := zero_lt_one.trans_le hD
  have hn : (n : ℝ) ≤ D * (b + 1) := length_le hE n
  have he : expansion E = 3 / (8 * D ^ 2) := rfl
  refine isProductExpanding_of_sparseGeneric (b := b) (w := b * (b + 1)) h₁ h₂ ht le_rfl le_rfl
    (fun x hx hw => ⟨hrank x hx hw, by rw [finrank_rowSpace]; exact hrank x hx hw⟩)
    (expansion_pos hE).le ?_ ?_
  · rw [hA,hB,he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    have hnn := hn.trans (mul_le_mul_of_nonneg_right
      (show D ≤ D ^ 2 by nlinarith) (by positivity))
    linarith [show (0 : ℝ) ≤ n by positivity]
  · rw [hA,hB,he,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    push_cast
    have hsq : (n : ℝ)^2 ≤ (D * (b+1)) ^ 2 := by gcongr
    linarith only [hsq,sq_nonneg (D * ((b : ℝ) - 1))]

open scoped Classical in
/-- At least three quarters of pairs meet the strengthened requirements. -/
theorem count [DecidableEq A] [DecidableEq B] (hk : RateRegime E n k) (hl : RateRegime E n l)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    #{p : Matrix (Fin k) A F2 × Matrix (Fin l) B F2 |
      ¬ LinearRobustPair E n p.1 p.2 (radius E n)} * 4 ≤
      Fintype.card (Matrix (Fin k) A F2) * Fintype.card (Matrix (Fin l) B F2) :=
  card_not_linearRobustPair_le_of_ball (sparse hk.pos n) (weight hk) hk hl hA hB

theorem robust {G : Matrix (Fin k) A F2} {H : Matrix (Fin l) B F2}
    (h : LinearRobustPair E n G H (radius E n)) (hE : 1 ≤ E) (ht : 1 ≤ linT E n)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    LinearlyRobust (distance E) (expansion E) (ofGenerator G) (ofCheck H) := by
  classical
  have key : ∀ m : ℕ, 2 * radius E n < m → distance E * n ≤ m := by
    intro m hm
    have := divisor_pos hE
    have h2 : (radius E n + 1 : ℝ) ≤ m := by exact_mod_cast (by omega : radius E n + 1 ≤ m)
    rw [distance,div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),mul_comm]
    exact (length_le hE n).trans (by gcongr)
  refine ⟨?_,?_,?_,?_,product hE ht hA hB h.genG h.chkH h.rank,?_⟩
  · intro v hv h0
    rw [hA]
    exact key _ (h.genG.dist ht v hv h0)
  · intro v hv h0
    rw [hB]
    exact key _ (h.chkH.dist ht v hv h0)
  · intro v hv h0
    rw [dual_ofGenerator] at hv
    rw [hA]
    exact key _ (h.chkG.dist ht v hv h0)
  · intro v hv h0
    rw [dual_ofCheck] at hv
    rw [hB]
    exact key _ (h.genH.dist ht v hv h0)
  · rw [dual_ofGenerator,dual_ofCheck]
    exact (product hE ht hB hA h.genH h.chkG h.rank').symm

/-- **Improved scaling with the inverse rate margin.** Exact dimensions
and simultaneous robustness on both sides, including both dual codes. -/
theorem exists_robust (hk : RateRegime E n k) (hl : RateRegime E n l)
    (hA : Fintype.card A = n) (hB : Fintype.card B = n) :
    ∃ (CA : LinearCode F2 A) (CB : LinearCode F2 B), finrank F2 CA = k ∧ finrank F2 CB = l ∧
      LinearlyRobust (distance E) (expansion E) CA CB := by
  classical
  have hbad := count hk hl.compl hA hB
  obtain ⟨⟨G,H⟩,hGH⟩ : ∃ p : Matrix (Fin k) A F2 × Matrix (Fin (n-l)) B F2,
      LinearRobustPair E n p.1 p.2 (radius E n) := by
    by_contra hall
    simp only [not_exists] at hall
    rw [filter_true_of_mem fun p _ => hall p,card_univ,Fintype.card_prod] at hbad
    have : 0 < Fintype.card (Matrix (Fin k) A F2) * Fintype.card (Matrix (Fin (n-l)) B F2) :=
      Nat.mul_pos Fintype.card_pos Fintype.card_pos
    omega
  dsimp only at hGH
  refine ⟨_,_,hGH.rankG,?_,robust hGH hk.pos hk.one_le_linT hA hB⟩
  have h := finrank_dual_add_finrank (ofGenerator H)
  rw [dual_ofGenerator,show finrank F2 (ofGenerator H) = n - l from hGH.rankH,hB] at h
  have := hl.le_n
  omega

end

end LinearCode.SparseScale
