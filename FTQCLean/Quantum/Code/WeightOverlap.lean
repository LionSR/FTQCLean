/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.DickeInterpolation
import FTQCLean.Quantum.Code.DiagonalConverse
import FTQCLean.Quantum.Code.HammingOperator
import FTQCLean.ForMathlib.Coding.ChebyshevFilter

/-!
# Optimal vacuum overlap on prescribed spheres

A code with a large projection of a basis word forces every logical
state to concentrate near that word, as tested by any sufficiently
low-degree polynomial. A single logical state vanishing on a larger
ball therefore yields an improved distance converse.

On any prescribed set of `d` positive weights, interpolation gives
a sharp upper bound for codes of distance at least `d`. The bound
is attained by `Dicke.code` when those weights are spaced by `d`
from one another and the vacuum. The upper bound does not assume
permutation symmetry or even a binary alphabet.
-/

open Finset Lagrange Matrix Module Polynomial

namespace QCode

variable {n : Type*} [Fintype n] [DecidableEq n]

private theorem sum_diagonal_of_detectable {Q : QCode n} (f : n → ℝ)
    (hd : diagonal (fun y => (f y : ℂ)) ∈ Q.detectable) :
    ∃ a : ℝ, ∀ v ∈ Q, ∑ y, Complex.normSq (v y) * f y = a * ∑ y, Complex.normSq (v y) := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨c.re, fun v hv => ?_⟩
  have he := congrArg Complex.re (hc v hv v hv)
  have ht : star v ⬝ᵥ v = ((∑ y, Complex.normSq (v y) : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.ofReal_sum,
      Complex.normSq_eq_conj_mul_self]
  have he' := re_dotProduct_diagonal 1 f v
  simp only [Matrix.one_mul, conjTranspose_one, Matrix.mul_one, Matrix.one_mulVec,
    ← Complex.normSq_eq_norm_sq] at he'
  rw [he', ht, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at he
  exact he

/-- Any detectable diagonal observable, nonnegative on the support
of the projected input, tests all codewords against its input value
times the basis overlap. -/
theorem basisOverlap_mul_le_of_diagonal {Q : QCode n} (x : n) (f : n → ℝ)
    (hd : diagonal (fun y => (f y : ℂ)) ∈ Q.detectable)
    (hf : ∀ y, Q.projMatrix y x ≠ 0 → 0 ≤ f y)
    (v : n → ℂ) (hv : v ∈ Q) (hp : 0 < Q.basisOverlap x) :
    Q.basisOverlap x * f x * (∑ y, Complex.normSq (v y)) ≤
      ∑ y, Complex.normSq (v y) * f y := by
  obtain ⟨a, ha⟩ := sum_diagonal_of_detectable f hd
  rw [ha v hv]
  refine mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => Complex.normSq_nonneg _)
  have hq : Q.projMatrix.col x ∈ Q := by
    simpa using Q.projMatrix_mulVec_mem (Pi.single x 1)
  have hl : Complex.normSq (Q.projMatrix x x) * f x ≤
      ∑ y, Complex.normSq (Q.projMatrix.col x y) * f y := by
    refine single_le_sum (f := fun y => Complex.normSq (Q.projMatrix.col x y) * f y)
      (fun y _ => ?_) (mem_univ x)
    by_cases h : Q.projMatrix y x = 0
    · simp [Matrix.col, h]
    · exact mul_nonneg (Complex.normSq_nonneg _) (hf _ h)
  rw [ha _ hq, projMatrix_apply_self, Complex.normSq_ofReal] at hl
  simp only [Matrix.col_apply, ← basisOverlap_eq_sum] at hl
  exact (mul_le_mul_iff_left₀ hp).mp (by linarith)

variable {ι X α : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {d b : ℕ}

/-- Polynomial lower bound on concentration in any logical state
given the probability of passing a code test at `x`. -/
theorem DistGE.basisOverlap_mul_le (hd : Q.DistGE d) (x : ι → X)
    (p : Polynomial ℝ) (hdeg : p.natDegree < d)
    (hf : ∀ y, Q.projMatrix y x ≠ 0 → 0 ≤ p.eval (hammingDist x y : ℝ))
    (v : (ι → X) → ℂ) (hv : v ∈ Q) (hp : 0 < Q.basisOverlap x) :
    Q.basisOverlap x * p.eval 0 * (∑ y, Complex.normSq (v y)) ≤
      ∑ y, Complex.normSq (v y) * p.eval (hammingDist x y : ℝ) := by
  have hh (y : ι → X) : hammingOn univ x y = hammingDist x y := by
    unfold hammingOn hammingDist
    exact Finset.card_equiv (Equiv.subtypeUnivEquiv (fun i : ι => mem_univ i)) fun i => by simp
  have hm := distGE_succ_iff_siteErrors_le.mp (hd.mono hdeg)
    (diagonal_hammingOn_eval_mem univ x p)
  simp only [hh] at hm
  simpa using basisOverlap_mul_le_of_diagonal x
    (fun y => p.eval (hammingDist x y : ℝ)) hm hf v hv hp

private theorem overlap_point {x : ι → X} (hd : Q.DistGE d)
    (p : Polynomial ℝ) (hdeg : p.natDegree < d)
    (hf : ∀ y, Q.projMatrix y x ≠ 0 → 0 ≤ p.eval (hammingDist x y : ℝ))
    {v : (ι → X) → ℂ} (hv : v ∈ Q) (hv' : v ≠ 0)
    (hc : ∀ y, v y ≠ 0 → p.eval (hammingDist x y : ℝ) ≤ 1) :
    Q.basisOverlap x * p.eval 0 ≤ 1 := by
  have hn : 0 ≤ Q.basisOverlap x := by
    rw [basisOverlap_eq_sum]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rcases hn.eq_or_lt with he | hp
  · simp [← he]
  have ht : 0 < ∑ y, Complex.normSq (v y) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, mem_univ _, Complex.normSq_pos.mpr hi⟩
  refine (mul_le_mul_iff_left₀ ht).mp ((hd.basisOverlap_mul_le x p hdeg hf v hv hp).trans ?_)
  rw [one_mul]
  refine sum_le_sum fun y _ => ?_
  by_cases hy : v y = 0
  · simp [hy]
  · exact mul_le_of_le_one_right (Complex.normSq_nonneg _) (hc y hy)

/-- A single nonzero codeword vanishing throughout the ball of radius
`b` suffices for the full Chebyshev gain at radius `b`. -/
theorem DistGE.gain_mul_basisOverlap_le (hd : Q.DistGE (d + 1)) (x : ι → X)
    (hb : b + 1 < Fintype.card ι) {v : (ι → X) → ℂ} (hv : v ∈ Q) (hv' : v ≠ 0)
    (hx : ∀ y, v y ≠ 0 → b < hammingDist x y) :
    HammingFilter.gain (Fintype.card ι) b 0 d * Q.basisOverlap x ≤ 1 := by
  let F := HammingFilter.chebyshev (Nat.zero_le b) hb d
  have hn : 0 ≤ Q.basisOverlap x := by
    rw [basisOverlap_eq_sum]
    exact sum_nonneg fun _ _ => Complex.normSq_nonneg _
  rw [mul_comm]
  refine (mul_le_mul_of_nonneg_left (show _ ≤ F.poly.eval 0 by simpa using F.near 0 le_rfl)
    hn).trans (overlap_point hd F.poly (Nat.lt_succ_of_le F.degree) ?_ hv hv' ?_)
  · exact fun _ _ => F.nonneg _ hammingDist_le_card_fintype
  · exact fun y hy => F.far _ (hx y hy) hammingDist_le_card_fintype

variable [Fintype α] [Nonempty α] [DecidableEq α]

/-- Exact support-sensitive upper bound for any code, using only
`d` distinct nonzero Hamming weights around the input. -/
theorem DistGE.endpointMass_mul_basisOverlap_le (hd : Q.DistGE (Fintype.card α))
    (hk : 2 ≤ finrank ℂ Q) (x : ι → X) {w : α → ℕ} (hw : Function.Injective w)
    (hs : ∀ v ∈ Q, ∀ y, v y ≠ 0 → y = x ∨ ∃ i, hammingDist x y = w i) :
    endpointMass (fun i => (w i : ℝ)) * Q.basisOverlap x ≤ 1 := by
  have hin : Function.Injective (fun i => (w i : ℝ)) := Nat.cast_injective.comp hw
  obtain ⟨p, hp, h₀, he⟩ := exists_eval_zero_eq_endpointMass hin
  obtain ⟨v, hv, hvx, hv'⟩ := exists_avoiding (fun _ : Unit => x)
    (by rw [Fintype.card_unit]; exact hk : Fintype.card Unit < finrank ℂ Q)
  have hq : Q.projMatrix.col x ∈ Q := by
    simpa using Q.projMatrix_mulVec_mem (Pi.single x 1)
  rw [mul_comm, ← h₀]
  refine overlap_point hd p hp ?_ hv hv' ?_
  · intro y hy
    rcases hs _ hq y hy with rfl | ⟨i, hi⟩
    · simpa [h₀] using zero_le_one.trans (one_le_endpointMass hin)
    · rw [hi]
      rcases he i with h | h <;> simp [h]
  · intro y hy
    rcases hs _ hv y hy with rfl | ⟨i, hi⟩
    · exact (hy (hvx ())).elim
    · rw [hi]
      rcases he i with h | h <;> simp [h]

omit [Nonempty α] [DecidableEq α] in
/-- The number of distinct positive weights around a basis input
with nonzero overlap upper-bounds the distance. -/
theorem distance_le_of_weight_support (hk : 2 ≤ finrank ℂ Q)
    (x : ι → X) (hp : 0 < Q.basisOverlap x) {w : α → ℕ} (hw : ∀ i, 0 < w i)
    (hs : ∀ v ∈ Q, ∀ y, v y ≠ 0 → y = x ∨ ∃ i, hammingDist x y = w i) :
    Q.distance ≤ Fintype.card α := by
  by_contra! hd
  have hd' : Q.DistGE (Fintype.card α + 1) := by
    rwa [← le_distance_iff, Nat.cast_add, Nat.cast_one, ENat.add_one_le_iff (by simp)]
  obtain ⟨v, hv, hvx, hv'⟩ := exists_avoiding (fun _ : Unit => x)
    (by rw [Fintype.card_unit]; exact hk : Fintype.card Unit < finrank ℂ Q)
  let g := nodal univ (fun i => (w i : ℝ))
  let p := C (g.eval 0) * g
  have he (i : α) : p.eval (w i : ℝ) = 0 := by
    rw [show p = C (g.eval 0) * g from rfl, eval_mul, show g.eval (w i : ℝ) = 0 from
      eval_nodal_at_node (v := fun i => (w i : ℝ)) (mem_univ i), mul_zero]
  have hz : g.eval 0 ≠ 0 := by
    unfold g
    rw [eval_nodal]
    exact prod_ne_zero_iff.mpr fun i _ =>
      sub_ne_zero.mpr (ne_of_lt (by exact_mod_cast hw i))
  have hp' : 0 < p.eval 0 := by
    unfold p
    rw [eval_mul, eval_C, ← pow_two]
    exact sq_pos_of_ne_zero hz
  have hdeg : p.natDegree < Fintype.card α + 1 := Nat.lt_succ_of_le
    ((natDegree_C_mul_le _ _).trans (by rw [show g = nodal _ _ from rfl,
      natDegree_nodal, card_univ]))
  have hq : Q.projMatrix.col x ∈ Q := by
    simpa using Q.projMatrix_mulVec_mem (Pi.single x 1)
  have hf (y : ι → X) (hy : Q.projMatrix y x ≠ 0) :
      0 ≤ p.eval (hammingDist x y : ℝ) := by
    rcases hs _ hq y hy with rfl | ⟨i, hi⟩
    · simpa using hp'.le
    · rw [hi, he]
  have hle := hd'.basisOverlap_mul_le x p hdeg hf v hv hp
  have ht : 0 < ∑ y, Complex.normSq (v y) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv'
    exact sum_pos' (fun _ _ => Complex.normSq_nonneg _)
      ⟨i, mem_univ _, Complex.normSq_pos.mpr hi⟩
  refine (mul_pos (mul_pos hp hp') ht).not_ge (hle.trans (le_of_eq (sum_eq_zero ?_)))
  intro y _
  by_cases hy : v y = 0
  · simp [hy]
  rcases hs _ hv y hy with rfl | ⟨i, hi⟩
  · exact (hy (hvx ())).elim
  · rw [hi, he, mul_zero]

end QCode

namespace Dicke.Separated

variable {ι α : Type*} [Fintype ι] [DecidableEq ι] [Fintype α]
  [DecidableEq α] [Nonempty α] {w : α → ℕ}

/-- Spacing guarantees the lower bound, while the number of positive
spheres supplies the matching upper bound. -/
theorem distance (hw : Separated w (Fintype.card ι)) :
    (code ι w).distance = Fintype.card α := by
  refine le_antisymm ?_ (QCode.le_distance_iff.mpr hw.distGE)
  have hin : Function.Injective (fun i => (w i : ℝ)) := Nat.cast_injective.comp hw.injective
  refine QCode.distance_le_of_weight_support hw.finrank_code.ge 0
    (by rw [hw.basisOverlap_zero]; exact inv_pos.mpr (zero_lt_one.trans_le
      (one_le_endpointMass hin))) (fun i => Fintype.card_pos.trans_le (hw.lower i)) ?_
  intro v hv y hy
  simpa only [hammingDist_zero_left] using weight_mem hv hy

/-- Optimality among all quantum codes on the same spheres. -/
theorem optimal (hw : Separated w (Fintype.card ι)) {Q : QCode (ι → F2)}
    (hd : Q.DistGE (Fintype.card α)) (hk : 2 ≤ finrank ℂ Q)
    (hs : ∀ v ∈ Q, ∀ y, v y ≠ 0 → y = 0 ∨ ∃ i, hammingNorm y = w i) :
    Q.basisOverlap 0 ≤ (code ι w).basisOverlap 0 := by
  have hin : Function.Injective (fun i => (w i : ℝ)) := Nat.cast_injective.comp hw.injective
  rw [hw.basisOverlap_zero, ← one_div, le_div_iff₀ (zero_lt_one.trans_le
    (one_le_endpointMass hin)), mul_comm]
  exact hd.endpointMass_mul_basisOverlap_le hk 0 hw.injective (by
    simpa only [hammingDist_zero_left] using hs)

end Dicke.Separated
