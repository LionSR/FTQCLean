/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Certifying an identity logical wire with one mixed syndrome probe

The coefficients below are taken in the intended logical output frame:
for a target unitary, first act by its adjoint on that output alone.
The input syndrome basis is the eigenbasis of the admitted test state.
The output record indexes amplitudes of each selected physical Kraus
operator, not probabilities of individual raw histories.

The test is the squared logical-reference Choi amplitude perpendicular
to the identity Choi vector, omitting a common positive normalization.
Its zero forces a product even for coherent input syndromes and
unnormalized individual outcomes.
-/

open scoped BigOperators
open Finset

namespace FTQCLean.LogicalChoiCertificate

noncomputable section

variable {A S T K : Type} [Fintype A] [DecidableEq A]

/-- A coefficient of a physical outcome from logical/syndrome input
to logical/syndrome output. All other retained physical coordinates may
be included in the output syndrome type. -/
abbrev Coeff (A S T K : Type) := K → (A × T) → (A × S) → ℂ

/-- Coefficient along the identity Choi vector, expressed without the
normalization of individual diagonal components. -/
def meanDiag (F : Coeff A S T K) (k : K) (t : T) (s : S) : ℂ :=
  (∑ a : A, F k (a, t) (a, s)) / (Fintype.card A : ℂ)

def productCoeff (B : K → T → S → ℂ) : Coeff A S T K :=
  fun k y x => if y.1 = x.1 then B k y.2 x.2 else 0

def residual (F : Coeff A S T K) (k : K) (t : T) (s : S) (b a : A) : ℂ :=
  F k (b, t) (a, s) - productCoeff (meanDiag F) k (b, t) (a, s)

omit [DecidableEq A] in
/-- Reinsert the logical dimension after taking the diagonal mean. -/
theorem meanDiag_sum [Nonempty A] (F : Coeff A S T K) (k : K) (t : T) (s : S) :
    (Fintype.card A : ℂ) * meanDiag F k t s = ∑ a : A, F k (a, t) (a, s) := by
  have hn : (Fintype.card A : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [meanDiag, mul_div_cancel₀ _ hn]

/-- At fixed syndrome coordinates and outcome the residual is
orthogonal to the identity Choi vector (the diagonal sum vanishes). -/
theorem residual_sum_diag [Nonempty A] (F : Coeff A S T K) (k : K) (t : T) (s : S) :
    (∑ a : A, residual F k t s a a) = 0 := by
  simp only [residual, productCoeff, ite_true, sum_sub_distrib, sum_const, card_univ,
    nsmul_eq_mul, meanDiag_sum, sub_self]

theorem meanDiag_product [Nonempty A] (B : K → T → S → ℂ) (k : K)
    (t : T) (s : S) :
    meanDiag (productCoeff (A := A) B) k t s = B k t s := by
  have hn : (Fintype.card A : ℂ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  rw [meanDiag]
  simp only [productCoeff, ite_true, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hn

section Probe

variable [Fintype S] [Fintype T] [Fintype K]

/-- The nonnegative witness of Choi test failure. A normalized
maximally entangled logical-reference input divides this quantity by
the logical dimension. -/
def probeLeak (τ : S → ℝ) (F : Coeff A S T K) : ℝ :=
  ∑ s, τ s * ∑ k, ∑ t, ∑ b : A, ∑ a : A, ‖residual F k t s b a‖ ^ 2

theorem probeLeak_nonneg (τ : S → ℝ) (hτ : ∀ s, 0 ≤ τ s) (F : Coeff A S T K) :
    0 ≤ probeLeak τ F :=
  sum_nonneg fun s _ => mul_nonneg (hτ s)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)

/-- Square of the joint residual Frobenius norm without syndrome
weights. The sum retains every outcome, including rare ones. -/
def residualEnergy (F : Coeff A S T K) : ℝ :=
  ∑ s : S, ∑ k : K, ∑ t : T, ∑ b : A, ∑ a : A, ‖residual F k t s b a‖ ^ 2

/-- Uniformly positive test weights control unweighted error on the
entire tested syndrome space. If the measured failure probability is
normalized by logical dimension, the dimension factor must be restored
before using this bound. -/
theorem mul_residualEnergy_le_probeLeak (τ : S → ℝ) (F : Coeff A S T K)
    (μ : ℝ) (hμ : ∀ s, μ ≤ τ s) :
    μ * residualEnergy F ≤ probeLeak τ F := by
  rw [residualEnergy, mul_sum, probeLeak]
  exact sum_le_sum fun s _ => mul_le_mul_of_nonneg_right (hμ s)
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)

theorem residualEnergy_le_div_probeLeak (τ : S → ℝ) (F : Coeff A S T K)
    {μ : ℝ} (hμ₀ : 0 < μ) (hμ : ∀ s, μ ≤ τ s) :
    residualEnergy F ≤ probeLeak τ F / μ := by
  apply (le_div_iff₀ hμ₀).2
  rw [mul_comm]
  exact mul_residualEnergy_le_probeLeak τ F μ hμ

/-- Every branch and matrix coefficient contributes to the same probe.
In particular an outcome that reveals a logical phase cannot cancel
against a different recorded outcome. -/
theorem weighted_residual_le_probeLeak (τ : S → ℝ) (hτ : ∀ s, 0 ≤ τ s)
    (F : Coeff A S T K) (s : S) (k : K) (t : T) (b a : A) :
    τ s * ‖residual F k t s b a‖ ^ 2 ≤ probeLeak τ F := by
  let row (k' : K) (t' : T) (b' : A) (a' : A) := ‖residual F k' t' s b' a'‖ ^ 2
  let col (k' : K) (t' : T) (b' : A) := ∑ a' : A, row k' t' b' a'
  let out (k' : K) (t' : T) := ∑ b' : A, col k' t' b'
  let branch (k' : K) := ∑ t' : T, out k' t'
  have hrow (k' : K) (t' : T) (b' : A) (a' : A) : 0 ≤ row k' t' b' a' := sq_nonneg _
  have hcol (k' : K) (t' : T) (b' : A) : 0 ≤ col k' t' b' :=
    sum_nonneg fun a' _ => hrow k' t' b' a'
  have hout (k' : K) (t' : T) : 0 ≤ out k' t' :=
    sum_nonneg fun b' _ => hcol k' t' b'
  have hbranch (k' : K) : 0 ≤ branch k' :=
    sum_nonneg fun t' _ => hout k' t'
  have h₁ : row k t b a ≤ col k t b :=
    single_le_sum (f := row k t b) (fun a' _ => hrow k t b a') (mem_univ a)
  have h₂ : col k t b ≤ out k t :=
    single_le_sum (f := col k t) (fun b' _ => hcol k t b') (mem_univ b)
  have h₃ : out k t ≤ branch k :=
    single_le_sum (f := out k) (fun t' _ => hout k t') (mem_univ t)
  have h₄ : branch k ≤ ∑ k' : K, branch k' :=
    single_le_sum (f := branch) (fun k' _ => hbranch k') (mem_univ k)
  change τ s * row k t b a ≤ probeLeak τ F
  refine (mul_le_mul_of_nonneg_left (h₁.trans (h₂.trans (h₃.trans h₄))) (hτ s)).trans ?_
  let weighted (s' : S) := τ s' * ∑ k' : K, ∑ t' : T, ∑ b' : A, ∑ a' : A,
    ‖residual F k' t' s' b' a'‖ ^ 2
  change weighted s ≤ ∑ s', weighted s'
  exact single_le_sum (f := weighted) (fun s' _ => mul_nonneg (hτ s')
    (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sum_nonneg fun _ _ =>
      sum_nonneg fun _ _ => sq_nonneg _)) (mem_univ s)

/-- A positive test weight certifies that syndrome, even when other
syndromes have weight zero. No trace-preservation assumption is needed
for the exact zero test. -/
theorem coeff_eq_product_of_zero_on (τ : S → ℝ) (hτ : ∀ s, 0 ≤ τ s)
    (F : Coeff A S T K) (hz : probeLeak τ F = 0) {s : S} (hs : 0 < τ s)
    (k : K) (t : T) (b a : A) :
    F k (b, t) (a, s) = productCoeff (meanDiag F) k (b, t) (a, s) := by
  have h := weighted_residual_le_probeLeak τ hτ F s k t b a
  rw [hz] at h
  have hp : τ s * ‖residual F k t s b a‖ ^ 2 = 0 :=
    le_antisymm h (mul_nonneg (hτ s) (sq_nonneg _))
  have hq := (mul_eq_zero.mp hp).resolve_left hs.ne'
  have hn : ‖residual F k t s b a‖ = 0 := by
    rw [pow_two, mul_eq_zero] at hq
    exact hq.elim id id
  exact sub_eq_zero.mp (norm_eq_zero.mp hn)

/-- One faithful mixed probe tests all columns of every Kraus matrix. -/
theorem eq_product_of_zero (τ : S → ℝ) (hτ : ∀ s, 0 < τ s)
    (F : Coeff A S T K) (hz : probeLeak τ F = 0) :
    F = productCoeff (meanDiag F) := by
  funext k y x
  exact coeff_eq_product_of_zero_on τ (fun s => (hτ s).le) F hz (hτ x.2) k y.2 y.1 x.1

theorem probeLeak_product [Nonempty A] (τ : S → ℝ) (B : K → T → S → ℂ) :
    probeLeak τ (productCoeff (A := A) B) = 0 := by
  simp only [probeLeak, residual, meanDiag_product, productCoeff, sub_self, norm_zero,
    zero_pow (by decide : (2 : ℕ) ≠ 0), sum_const_zero, mul_zero]

end Probe

section Referenced

variable [Fintype S]

/-- Apply the selected branch to logical/syndrome amplitudes, leaving
arbitrary reference coordinates untouched. -/
def applyCoeff {R : Type} (F : Coeff A S T K) (k : K) (v : R → A → S → ℂ)
    (r : R) (b : A) (t : T) : ℂ :=
  ∑ a : A, ∑ s : S, F k (b, t) (a, s) * v r a s

def applySyndrome {R : Type} (B : K → T → S → ℂ) (k : K) (v : R → A → S → ℂ)
    (r : R) (b : A) (t : T) : ℂ :=
  ∑ s : S, B k t s * v r b s

theorem applyCoeff_product {R : Type} (B : K → T → S → ℂ) (k : K)
    (v : R → A → S → ℂ) : applyCoeff (productCoeff B) k v = applySyndrome B k v := by
  funext r b t
  classical
  rw [applyCoeff, applySyndrome, sum_comm]
  apply sum_congr rfl
  intro s _
  simp only [productCoeff, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

/-- For partial support, only the untested input columns must be
excluded. The ket need not factor across reference, logical and
syndrome dimensions. -/
theorem applyCoeff_of_zero_supported [Fintype T] [Fintype K] {R : Type}
    (τ : S → ℝ) (hτ : ∀ s, 0 ≤ τ s) (F : Coeff A S T K) (hz : probeLeak τ F = 0)
    (k : K) (v : R → A → S → ℂ) (hv : ∀ r a s, τ s = 0 → v r a s = 0) :
    applyCoeff F k v = applySyndrome (meanDiag F) k v := by
  rw [← applyCoeff_product]
  funext r b t
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro s _
  rcases (hτ s).eq_or_lt with he | hp
  · simp [hv r a s he.symm]
  · rw [coeff_eq_product_of_zero_on τ hτ F hz hp]

/-- A faithful probe factors each branch as an actual amplitude map.
It is consequently valid before tracing any old/new registers. -/
theorem applyCoeff_of_zero [Fintype T] [Fintype K] {R : Type}
    (τ : S → ℝ) (hτ : ∀ s, 0 < τ s) (F : Coeff A S T K) (hz : probeLeak τ F = 0)
    (k : K) (v : R → A → S → ℂ) :
    applyCoeff F k v = applySyndrome (meanDiag F) k v := by
  conv_lhs => rw [eq_product_of_zero τ hτ F hz]
  exact applyCoeff_product _ _ _

end Referenced

section OutputFrame

/-- Left composition by a unitary adjoint on the logical output, keeping
the same physical outcome and output syndrome. The formula can also be
used for a supplied adjoint without an ambient matrix type. -/
def inOutputFrame (U : A → A → ℂ) (F : Coeff A S T K) : Coeff A S T K :=
  fun k (b, t) x => ∑ c : A, star (U c b) * F k (c, t) x

omit [DecidableEq A] in
theorem applyCoeff_inOutputFrame [Fintype S] {R : Type}
    (U : A → A → ℂ) (F : Coeff A S T K) (k : K) (v : R → A → S → ℂ)
    (r : R) (b : A) (t : T) :
    applyCoeff (inOutputFrame U F) k v r b t =
      ∑ c : A, star (U c b) * applyCoeff F k v r c t := by
  let f (c a : A) (s : S) := star (U c b) * (F k (c, t) (a, s) * v r a s)
  simp only [applyCoeff, inOutputFrame, mul_sum, sum_mul, mul_assoc]
  change (∑ a : A, ∑ s : S, ∑ c : A, f c a s) = ∑ c : A, ∑ a : A, ∑ s : S, f c a s
  calc
    _ = ∑ a : A, ∑ c : A, ∑ s : S, f c a s := sum_congr rfl fun _ _ => sum_comm
    _ = _ := sum_comm

/-- Recover the asserted logical operation in the physical output
frame. Only right unitarity is required for this calculation. -/
theorem applyCoeff_of_zero_unitary [Fintype S] [Fintype T] [Fintype K] {R : Type}
    (U : A → A → ℂ) (hU : ∀ b c, (∑ e : A, U b e * star (U c e)) =
      if b = c then 1 else 0)
    (τ : S → ℝ) (hτ : ∀ s, 0 < τ s) (F : Coeff A S T K)
    (hz : probeLeak τ (inOutputFrame U F) = 0)
    (k : K) (v : R → A → S → ℂ) (r : R) (b : A) (t : T) :
    applyCoeff F k v r b t =
      ∑ e : A, U b e * applySyndrome (meanDiag (inOutputFrame U F)) k v r e t := by
  have he (e : A) : applySyndrome (meanDiag (inOutputFrame U F)) k v r e t =
      ∑ c : A, star (U c e) * applyCoeff F k v r c t := by
    rw [← applyCoeff_inOutputFrame]
    exact (congrFun (congrFun (congrFun
      (applyCoeff_of_zero τ hτ (inOutputFrame U F) hz k v) r) e) t).symm
  simp only [he, mul_sum, ← mul_assoc]
  rw [sum_comm]
  simp only [← sum_mul, hU, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]

end OutputFrame

section Complete

variable [Fintype T] [Fintype K] [DecidableEq S]

/-- Entrywise completeness of the actual instrument. The positions
(left and right input) need not be the same. -/
def Complete (F : Coeff A S T K) : Prop :=
  ∀ a b s u, (∑ k : K, ∑ t : T, ∑ c : A,
    star (F k (c, t) (a, s)) * F k (c, t) (b, u)) =
    if a = b ∧ s = u then 1 else 0

/-- Completeness of the induced instrument on the syndrome alone. -/
def SyndromeComplete (B : K → T → S → ℂ) : Prop :=
  ∀ s u, (∑ k : K, ∑ t : T, star (B k t s) * B k t u) =
    if s = u then 1 else 0

theorem syndromeComplete_of_complete_product [Nonempty A] (B : K → T → S → ℂ)
    (h : Complete (productCoeff (A := A) B)) : SyndromeComplete B := by
  classical
  let a : A := Classical.choice inferInstance
  intro s u
  have hx := h a a s u
  have hsum (k : K) (t : T) : (∑ c : A,
      star (productCoeff (A := A) B k (c, t) (a, s)) *
        productCoeff (A := A) B k (c, t) (a, u)) = star (B k t s) * B k t u := by
    rw [sum_eq_single a]
    · simp [productCoeff]
    · intro c _ hc
      simp [productCoeff, hc]
    · intro ha
      exact (ha (mem_univ a)).elim
  simpa only [hsum, eq_self, true_and] using hx

theorem syndromeComplete_of_zero [Nonempty A] [Fintype S]
    (τ : S → ℝ) (hτ : ∀ s, 0 < τ s) (F : Coeff A S T K) (hz : probeLeak τ F = 0)
    (hF : Complete F) :
    SyndromeComplete (meanDiag F) := by
  rw [eq_product_of_zero τ hτ F hz] at hF
  exact syndromeComplete_of_complete_product (A := A) _ hF

end Complete

end

end FTQCLean.LogicalChoiCertificate
