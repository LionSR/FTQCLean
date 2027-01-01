/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.AccessSelection
import FTQCLean.Quantum.Channel.Erasure.StrongConverse

/-!
# Strong converse when many choices have identical outputs

On a prescribed set of sites `S`, always keep the first system. Off
`S`, suppose either of the two systems at that site gives the same
channel. Couple two strings of fair independent choices by taking
complementary bits. Their only shared systems are then in `S`.
The product-coupling bound makes high rates impossible even when the
encoder correlates all the sites and the decoder is unrestricted.
-/

open Finset Real ProductCoupling
open scoped ComplexConjugate

namespace Capacity.Access

noncomputable section

variable {n : ℕ} {β K : Type} [Fintype β] [Fintype K] {R g : ℝ}

def choices (S : Finset (Fin n)) (x : Fin n → Bool) (i : Fin n) :=
  if i ∈ S then false else x i

/-- The allowance `g` pays for the whole fixed set, spread evenly over
the sites. Accidental agreements pay at most one more log dimension. -/
def choiceCost (d : ℕ) (g : ℝ) (a b : Bool) := g + if a = b then log d else 0

theorem choiceCost_bound [Nonempty β] {S : Finset (Fin n)}
    (hS : #S * log (Fintype.card β) ≤ n * g) (x y : Fin n → Bool) :
    (Fintype.card (Same (choices S x) (choices S y) → β) : ℝ) ≤
      exp (∑ i, choiceCost (Fintype.card β) g (x i) (y i)) := by
  have h : Fintype.card (Same (choices S x) (choices S y)) ≤
      #S + (univ.filter fun i => x i = y i).card := by
    unfold Same
    rw [Fintype.card_subtype]
    refine (card_le_card ?_).trans (card_union_le _ _)
    intro i hi
    simp only [mem_union,mem_filter,mem_univ,true_and]
    by_cases hi' : i ∈ S
    · exact Or.inl hi'
    · exact Or.inr (by simpa [choices,hi'] using hi)
  have hn : 1 ≤ (Fintype.card β : ℝ) := by exact_mod_cast Fintype.card_pos (α := β)
  rw [Fintype.card_fun,Nat.cast_pow,← Real.exp_log (by positivity :
    (0 : ℝ) < (Fintype.card β) ^ Fintype.card (Same (choices S x) (choices S y))),
    Real.log_pow,exp_le_exp]
  simp only [choiceCost,sum_add_distrib,← sum_filter,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr h) (log_nonneg hn)
  rw [Nat.cast_add,add_mul] at ht
  exact ht.trans (add_le_add_left hS _)

variable [DecidableEq β] [DecidableEq K] [Nonempty K]
  {Ω : KrausFamily K (Fin n → β × β)} {D : KrausFamily (Fin n → β) K}
  {S : Finset (Fin n)}

/-- All string-dependent responses act on one common input. -/
def responses (Ω : KrausFamily K (Fin n → β × β)) (D : KrausFamily (Fin n → β) K)
    (S : Finset (Fin n)) (x : Fin n → Bool) :=
  response (select β (choices S x)) D (input Ω)

omit [DecidableEq β] in
theorem responses_sq (hΩ : Ω.IsTP) {F : ℝ}
    (hf : ∀ x, entFidelity (D.comp (readout (select β (choices S x)) Ω)).map = F)
    {μ : Bool → ℝ} (ht : ∑ a, μ a = 1) :
    (Fintype.card K : ℝ) ^ 3 * F ^ 2 ≤
      ∑ i, ‖∑ x, (DiscreteEntropy.iid μ x : ℂ) * responses Ω D S x i‖ ^ 2 := by
  have h (x : Fin n → Bool) : bracket (input Ω) (responses Ω D S x) =
      ↑((Fintype.card K : ℝ) ^ 2 * F) := by
    rw [responses,response_score,← hf x,energy_readout,mul_div_cancel₀ _ (by positivity)]
  have hm : bracket (input Ω) (fun i => ∑ x, (DiscreteEntropy.iid μ x : ℂ) * responses Ω D S x i) =
      ↑((Fintype.card K : ℝ) ^ 2 * F) := by
    unfold bracket at *
    simp_rw [map_sum,map_mul,Complex.conj_ofReal,mul_sum]
    rw [sum_comm]
    simp_rw [mul_left_comm _ (DiscreteEntropy.iid μ _ : ℂ),← mul_sum,h]
    rw [← sum_mul,← Complex.ofReal_sum,DiscreteEntropy.sum_iid ht,Complex.ofReal_one,one_mul]
  have hh := cauchy (input Ω) (fun i => ∑ x, (DiscreteEntropy.iid μ x : ℂ) * responses Ω D S x i)
  rw [← vecNormSq_eq_sum_norm_sq]
  rw [hm,Complex.norm_real,Real.norm_eq_abs,sq_abs,input_energy hΩ] at hh
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < Fintype.card K)
  exact le_trans (le_of_eq (by ring)) hh

theorem responses_controlled [Nonempty β] (hΩ : Ω.IsTP) (hd : D.IsTP)
    (hr : n * R ≤ log (Fintype.card K)) (hS : #S * log (Fintype.card β) ≤ n * g) :
    Controlled (choiceCost (Fintype.card β) g) R ((Fintype.card K : ℝ) ^ 3)
      (responses Ω D S) := by
  constructor
  · intro x
    rw [← vecNormSq_eq_sum_norm_sq]
    refine (response_energy (select β (choices S x)) hd (input Ω)).trans_eq ?_
    rw [input_energy hΩ]
    ring
  intro x y
  have h := response_overlap (selectionRegions β (choices S x) (choices S y)) hd hd (input Ω)
  rw [input_energy hΩ] at h
  refine h.trans ?_
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  calc
    _ ≤ exp (∑ i, choiceCost (Fintype.card β) g (x i) (y i)) *
        (Fintype.card K * (Fintype.card K : ℝ)) :=
      mul_le_mul_of_nonneg_right (choiceCost_bound hS x y) (by positivity)
    _ = (Fintype.card K : ℝ) ^ 3 *
        exp (∑ i, choiceCost (Fintype.card β) g (x i) (y i) - log (Fintype.card K)) := by
      rw [Real.exp_sub,exp_log (by positivity)]
      field_simp
    _ ≤ _ := by gcongr

open ErasurePair

/-- With fixed common sites of total log dimension at most `n g`,
any fidelity achievable for *all* selections decays exponentially
at a strictly higher logical rate. Rates in this lemma are in nats. -/
theorem choices_exponential (β : Type) [Fintype β] [DecidableEq β] [Nonempty β] (hr : g < R) :
    ∃ b C : ℝ, 0 < b ∧ 0 < C ∧
    ∀ (n : ℕ) (K : Type) [Fintype K] [DecidableEq K] [Nonempty K]
      (Ω : KrausFamily K (Fin n → β × β)) (D : KrausFamily (Fin n → β) K)
      (S : Finset (Fin n)) (F : ℝ),
      Ω.IsTP → D.IsTP → n * R ≤ log (Fintype.card K) →
      #S * log (Fintype.card β) ≤ n * g →
      (∀ x, entFidelity (D.comp (readout (select β (choices S x)) Ω)).map = F) →
      F ≤ C * exp (-(b * n)) := by
  let J := opposite (by norm_num : (0 : ℝ) ≤ 1/2) (by norm_num)
  have hc : ∑ a, ∑ b, J.mass a b * choiceCost (Fintype.card β) g a b < R := by
    norm_num [J,opposite,choiceCost]
    linarith
  obtain ⟨b,C,hb,hC,h⟩ := ProductCoupling.exponential.{0,0} J hc
  refine ⟨b/2,√C,by positivity,by positivity,?_⟩
  intro n K _ _ _ Ω D S F hΩ hd hR hS hf
  have hq := (responses_sq hΩ hf J.total).trans (h _ _ _ _ (by positivity)
    (responses_controlled hΩ hd hR hS))
  have hs := le_of_mul_le_mul_left hq (by positivity)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_sqrt hC.le,← Real.exp_natCast_mul]
  push_cast
  rw [show (2 : ℝ) * -(b/2*n) = -(b*n) by ring]
  exact hs

end

end Capacity.Access
