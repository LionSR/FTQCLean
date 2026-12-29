/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.CharacterSum
import FTQCLean.ForMathlib.Matrix.LinePacking
import FTQCLean.ForMathlib.Matrix.LineRank
import FTQCLean.Quantum.Channel.KrausLine

/-!
# The cost of an unobserved phase gap

Resolve each path operator at a cut into pieces indexed by the basis word at
that cut. Inserting a phase word signs those pieces by binary characters.
Parseval turns averaging over all phase words into the completely dephased
cut. The remaining quantum dimension then bounds the sum of the success
probabilities, even with arbitrary classical side information from the path.
-/

open Finset Matrix
open scoped Matrix.Norms.Frobenius

variable {A ι : Type} [Fintype A] [DecidableEq A] [Fintype ι]
local notation "M" => Matrix ι ι ℂ
local notation "H" => A → F2

namespace Matrix

/-- Unnormalized character transform of basis-resolved path operators. -/
noncomputable def phaseSum (X : H → M) (x : H) : M :=
  ∑ y, (-1 : ℂ) ^ (x ⬝ᵥ y).val • X y

omit [Fintype ι] in
theorem phaseSum_twice (X : H → M) (z : H) :
    phaseSum (phaseSum X) z = (2 : ℂ) ^ Fintype.card A • X z := by
  simp only [phaseSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [dotProduct_comm z, ← F2.neg_one_pow_val_add, ← dotProduct_add,
    ← Finset.sum_smul, F2.sum_neg_one_pow_dotProduct, F2.vec_add_eq_zero_iff]
  simp

theorem phaseSum_adjoint (X Y : H → M) :
    ∑ x, hsPair (phaseSum X x) (Y x) = ∑ y, hsPair (X y) (phaseSum Y y) := by
  simp only [phaseSum, hsPair_sum_left, hsPair_sum_right]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
  simp [hsPair, conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, trace_smul,
    dotProduct_comm x y]

theorem sum_sq_norm_phaseSum (X : H → M) :
    ∑ x, ‖phaseSum X x‖ ^ 2 = (2 : ℝ) ^ Fintype.card A * ∑ y, ‖X y‖ ^ 2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_ofNat,
    Complex.ofReal_sum]
  simp only [← hsPair_self, phaseSum_adjoint, phaseSum_twice, Finset.mul_sum]
  exact sum_congr rfl fun y _ => by rw [hsPair, hsPair, Matrix.mul_smul, trace_smul, smul_eq_mul]

theorem sum_lineWeight_phaseSum (Z : M) (X : H → M) :
    ∑ x, lineWeight Z (phaseSum X x) = (2 : ℝ) ^ Fintype.card A * ∑ y, lineWeight Z (X y) := by
  have h (x : H) : linePart Z (phaseSum X x) = phaseSum (fun y => linePart Z (X y)) x := by
    simp only [phaseSum, linePart, hsPair, Matrix.mul_sum, trace_sum, Matrix.mul_smul,
      trace_smul,
      smul_eq_mul, Finset.sum_div, Finset.sum_smul, mul_div_assoc, smul_smul]
  simp only [← linePart_sq, h, sum_sq_norm_phaseSum]

end Matrix

namespace KrausFamily

variable {I : Type} [Fintype I]

/-- A binary test with a bound on its total acceptance. For the phase gap
this gives acceptance at most `b / d` under uniform, with `d` the transmitted
dimension and `b` the remaining dimension after complete dephasing. -/
structure HasTestBudget {S : Type} [Fintype S] (d budgetMass : ℝ) (g : S → ℝ) : Prop where
  nonneg (x : S) : 0 ≤ g x
  le_one (x : S) : g x ≤ 1
  budget : d * ∑ x, g x ≤ budgetMass

/-- Branch operators may encode any classical transcript, including forgotten
outcomes. The target can use this transcript but cannot directly use the
unobserved phase word `x`. Summing over `x` resolves the cut into classical
words `y`, with quantum dimension at most `b` on each word and transcript. -/
theorem phase_test [DecidableEq ι] [Nonempty ι] {d b : ℝ}
    (K : H → I → M) (Z : I → M)
    (htp : ∀ x, (⟨I, K x⟩ : KrausFamily ι ι).IsTP)
    (ht : ∀ i (X : M), d * lineWeight (Z i) X ≤ X.rank * ‖X‖ ^ 2)
    (hcut : ∀ i, ∃ X : H → M, (∀ y, (X y).rank ≤ b) ∧ (∀ x, K x i = phaseSum X x)) :
    HasTestBudget d (b * 2 ^ Fintype.card A)
      (fun x => (⟨I, K x⟩ : KrausFamily ι ι).instrumentScore Z) where
  nonneg _ := instrumentScore_nonneg _ _
  le_one x := (htp x).instrumentScore_le_one _
  budget := by
    have h (i : I) : d * (∑ x, lineWeight (Z i) (K x i)) ≤ b * (∑ x, ‖K x i‖ ^ 2) := by
      obtain ⟨X, hr, he⟩ := hcut i
      simp only [he, sum_lineWeight_phaseSum, sum_sq_norm_phaseSum]
      rw [mul_left_comm, mul_left_comm b, Finset.mul_sum _ _ d, Finset.mul_sum _ _ b]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun y _ => ?_) (by positivity)
      exact (ht i _).trans (mul_le_mul_of_nonneg_right (hr y) (sq_nonneg _))
    change d * (∑ x, (∑ i, lineWeight (Z i) (K x i)) / (Fintype.card ι : ℝ)) ≤ _
    rw [← Finset.sum_div, ← mul_div_assoc, div_le_iff₀ (by positivity), Finset.sum_comm,
      Finset.mul_sum _ _ d]
    refine (sum_le_sum fun i _ => h i).trans_eq ?_
    have ht' (x : H) : (∑ i, ‖K x i‖ ^ 2) = (Fintype.card ι : ℝ) := (htp x).sum_sq_norm
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [ht', Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

namespace HasTestBudget

variable {S : Type} [Fintype S] {d B : ℝ} {g : S → ℝ}

/-- The collision bound applies also to correlated phase words. -/
theorem collision (h : HasTestBudget d B g) (hd : 0 ≤ d) (p : S → ℝ) :
    d * (∑ x, p x * g x) ^ 2 ≤ (∑ x, p x ^ 2) * B := by
  have h2 : (∑ x, g x ^ 2) ≤ ∑ x, g x := sum_le_sum fun x _ => by
    rw [sq]
    exact mul_le_of_le_one_right (h.nonneg x) (h.le_one x)
  refine (mul_le_mul_of_nonneg_left (sum_mul_sq_le_sq_mul_sq univ p g) hd).trans ?_
  rw [mul_left_comm d]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h2 hd).trans h.budget)
    (sum_nonneg fun _ _ => sq_nonneg _)

/-- Hypothesis-testing bound at any likelihood threshold. It can be substantially
sharper than the collision bound on product distributions. -/
theorem threshold (h : HasTestBudget d B g) (hd : 0 ≤ d) (p : S → ℝ) {q : ℝ} (hq : 0 ≤ q) :
    d * (∑ x, p x * g x) ≤ q * B + d * ∑ x, max (p x - q) 0 := by
  have h1 (x : S) : p x * g x ≤ q * g x + max (p x - q) 0 := by
    rw [← sub_le_iff_le_add', ← sub_mul]
    exact (mul_le_mul_of_nonneg_right (le_max_left _ (0 : ℝ)) (h.nonneg x)).trans
      (mul_le_of_le_one_right (le_max_right _ _) (h.le_one x))
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => h1 x) hd).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, mul_add, mul_left_comm]
  exact add_le_add_left (mul_le_mul_of_nonneg_left h.budget hq) _

/-- Recover the sum of the largest probabilities without sorting. Supply a
set passing the threshold `q`, breaking ties arbitrarily, of sufficient size. -/
theorem top_mass (h : HasTestBudget d B g) (hd : 0 < d) (p : S → ℝ) (s : Finset S)
    (hs : B ≤ d * s.card) {q : ℝ} (hq : 0 ≤ q)
    (hin : ∀ x ∈ s, q ≤ p x) (hout : ∀ x ∉ s, p x ≤ q) :
    ∑ x, p x * g x ≤ ∑ x ∈ s, p x := by
  have he : (∑ x, max (p x - q) 0) = ∑ x ∈ s, (p x - q) := by
    refine (sum_subset (subset_univ s) (fun x _ hx =>
      max_eq_right (sub_nonpos.mpr (hout x hx)))).symm.trans ?_
    exact sum_congr rfl fun x hx => max_eq_left (sub_nonneg.mpr (hin x hx))
  apply le_of_mul_le_mul_left _ hd
  refine (h.threshold hd.le p hq).trans ((add_le_add_left (mul_le_mul_of_nonneg_left hs hq)
    _).trans_eq ?_)
  rw [he, sum_sub_distrib, sum_const, nsmul_eq_mul]
  ring

/-- A common budget is preserved by independent random choices outside the gap. -/
theorem mix {Ω : Type} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ i, 0 ≤ w i) (hw' : ∑ i, w i = 1)
    (f : Ω → S → ℝ) (h : ∀ i, HasTestBudget d B (f i)) :
    HasTestBudget d B (fun x => ∑ i, w i * f i x) where
  nonneg x := sum_nonneg fun i _ => mul_nonneg (hw i) ((h i).nonneg x)
  le_one x := (sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) ((h i).le_one x)).trans_eq hw'
  budget := by
    rw [Finset.sum_comm, Finset.mul_sum]
    have hi (i : Ω) : d * (∑ x, w i * f i x) ≤ w i * B := by
      rw [← Finset.mul_sum, mul_left_comm]
      exact mul_le_mul_of_nonneg_left (h i).budget (hw i)
    exact (sum_le_sum fun i _ => hi i).trans_eq (by rw [← Finset.sum_mul, hw', one_mul])

end HasTestBudget

end KrausFamily
