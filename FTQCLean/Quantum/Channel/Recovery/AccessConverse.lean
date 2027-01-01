/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessFidelity
import FTQCLean.ForMathlib.Analysis.CouplingDecay

/-!
# An exponential converse from the cost of overlapping access

An arbitrary encoder writes one register. A random string selects the
set of sites that a decoder can access. A different arbitrary quantum
decoder is allowed for every string. Suppose an additive cost upper
bounds the log dimension of the sites common to two such selections.
For any coupling of the symbol law with itself, a logical log dimension
per symbol strictly above the mean cost forces exponentially small
entanglement fidelity.
-/

open Finset Real ProductCoupling
open scoped ComplexConjugate

namespace Capacity.Access

noncomputable section

variable {A : Type} [Fintype A] {μ : A → ℝ} {n : ℕ} {R : ℝ} {c : A → A → ℝ}

section Fixed

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  (enc : KrausFamily K (∀ i, X i)) (L : (Fin n → A) → Finset ι)
  (D : ∀ x, KrausFamily (Part X (fun i => i ∉ L x)) K)

/-- The recovery test vectors live on a common space, even though the
accessible registers and the Kraus index types may vary. -/
def vectors (x : Fin n → A) :=
  response (Register.cut X (L x)) (D x) (input enc)

theorem weighted_score [Nonempty K] (w : (Fin n → A) → ℝ) :
    bracket (input enc) (fun i => ∑ x, (w x : ℂ) * vectors enc L D x i) =
      (↑((Fintype.card K : ℝ) ^ 2 * ∑ x, w x * score enc (L x) (D x)) : ℂ) := by
  have h (x : Fin n → A) :
      bracket (input enc) (vectors enc L D x) =
        ↑((Fintype.card K : ℝ) ^ 2 * score enc (L x) (D x)) := by
    rw [vectors,response_score,score_eq,mul_div_cancel₀ _ (by positivity)]
  unfold bracket at *
  simp_rw [map_sum,map_mul,Complex.conj_ofReal,mul_sum]
  rw [sum_comm,Complex.ofReal_sum]
  refine sum_congr rfl fun x _ => ?_
  simp_rw [mul_left_comm _ (w x : ℂ), ← mul_sum,h]
  push_cast
  ring

variable {enc D}

theorem weighted_score_sq [Nonempty K] (he : enc.IsTP) (w : (Fin n → A) → ℝ) :
    (Fintype.card K : ℝ) ^ 3 * (∑ x, w x * score enc (L x) (D x)) ^ 2 ≤
      ∑ i, ‖∑ x, (w x : ℂ) * vectors enc L D x i‖ ^ 2 := by
  have hh := cauchy (input enc) (fun i => ∑ x, (w x : ℂ) * vectors enc L D x i)
  rw [← vecNormSq_eq_sum_norm_sq]
  rw [weighted_score enc L D w,Complex.norm_real,Real.norm_eq_abs,sq_abs,input_energy he] at hh
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card K)
  exact le_trans (le_of_eq (by ring)) hh

variable (enc D)

theorem mean_score [Nonempty K] (μ : A → ℝ) :
    bracket (input enc) (fun i => ∑ x, (DiscreteEntropy.iid μ x : ℂ) * vectors enc L D x i) =
      (↑((Fintype.card K : ℝ) ^ 2 * ∑ x, DiscreteEntropy.iid μ x * score enc (L x) (D x)) : ℂ) :=
  weighted_score enc L D (DiscreteEntropy.iid μ)

variable {enc D}

theorem mean_score_sq [Nonempty K] (he : enc.IsTP) (μ : A → ℝ) :
    (Fintype.card K : ℝ) ^ 3 * (∑ x, DiscreteEntropy.iid μ x * score enc (L x) (D x)) ^ 2 ≤
      ∑ i, ‖∑ x, (DiscreteEntropy.iid μ x : ℂ) * vectors enc L D x i‖ ^ 2 :=
  weighted_score_sq L he (DiscreteEntropy.iid μ)

omit [Fintype A] in
/-- Pairwise bounds in the normalization of the product-coupling theorem. -/
theorem controlled [Nonempty K] (he : enc.IsTP) (hd : ∀ x, (D x).IsTP)
    (hr : n * R ≤ log (Fintype.card K))
    (hc : ∀ x y, (Fintype.card (Part X (fun i => i ∉ L x ∧ i ∉ L y)) : ℝ) ≤
      exp (∑ i, c (x i) (y i))) :
    Controlled c R ((Fintype.card K : ℝ) ^ 3) (vectors enc L D) := by
  constructor
  · intro x
    rw [← vecNormSq_eq_sum_norm_sq]
    refine (response_energy (Register.cut X (L x)) (hd x) (input enc)).trans_eq ?_
    rw [input_energy he]
    ring
  intro x y
  have h := response_overlap (cutRegions X (L x) (L y)) (hd x) (hd y) (input enc)
  rw [input_energy he] at h
  refine h.trans ?_
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ exp (∑ i, c (x i) (y i)) * (Fintype.card K * (Fintype.card K : ℝ)) :=
      mul_le_mul_of_nonneg_right (hc x y) (by positivity)
    _ = (Fintype.card K : ℝ) ^ 3 * exp (∑ i, c (x i) (y i) - log (Fintype.card K)) := by
      rw [Real.exp_sub,exp_log (by positivity)]
      field_simp
    _ ≤ _ := by gcongr

end Fixed

/-- **Strong converse for a product selection of accessible registers.**
The prefactor and decay rate are uniform over physical registers, logical
dimensions, encoders, access rules and decoders satisfying the inequalities. -/
theorem exponential (J : Joint μ) (hcost : ∑ a, ∑ b, J.mass a b * c a b < R) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
    ∀ (n : ℕ) (ι K : Type) [Fintype ι] [DecidableEq ι] [Fintype K] [DecidableEq K] [Nonempty K]
      (X : ι → Type) [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
      (enc : KrausFamily K (∀ i, X i)) (L : (Fin n → A) → Finset ι)
      (D : ∀ x, KrausFamily (Part X (fun i => i ∉ L x)) K),
      enc.IsTP → (∀ x, (D x).IsTP) → n * R ≤ log (Fintype.card K) →
      (∀ x y, (Fintype.card (Part X (fun i => i ∉ L x ∧ i ∉ L y)) : ℝ) ≤
        exp (∑ i, c (x i) (y i))) →
      ∑ x, DiscreteEntropy.iid μ x * score enc (L x) (D x) ≤ C * exp (-(b * n)) := by
  obtain ⟨b,C,hb,hC,h⟩ := ProductCoupling.exponential.{0,0} J hcost
  refine ⟨b/2,√C,by positivity,by positivity,?_⟩
  intro n ι K _ _ _ _ _ X _ _ enc L D he hd hr hc
  have hq := (mean_score_sq L (D := D) he μ).trans (h _ _ _ _ (by positivity)
    (controlled L he hd hr hc))
  have hs := le_of_mul_le_mul_left hq (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hC.le,← Real.exp_natCast_mul]
  push_cast
  rw [show (2 : ℝ) * -(b/2*n) = -(b*n) by ring]
  exact hs

end

end Capacity.Access
