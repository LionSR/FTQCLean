/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.GriffithsInequality

/-!
# High-temperature expansion of Ising models

For the (hypergraph) Ising model `H(σ) = ∑_{B ∈ 𝓑} J_B σ^B` of `Griffiths`, expanding
`e^{J σ^B} = cosh J (1 + tanh J · σ^B)` and summing over spins gives

`∑_σ σ^A e^{H(σ)} = 2^{|V|} ∏_{B} cosh J_B · ∑_{S ⊆ 𝓑, ∂S = A} ∏_{B ∈ S} tanh J_B`,

where `∂S = A` means every vertex lies in an even number of the sets `A, B ∈ S`
(for a graph with `A = ∅`: `S` is an even subgraph).

* `sum_mono` : `∑_σ ∏ᵢ σᵢ^{mᵢ}` is `2^{|V|}` if every `mᵢ` is even and `0` otherwise.
* `sum_mono_mul_exp_H` : the expansion with sinh/cosh weights.
* `N_eq_tanh` / `Z_eq_tanh` : the tanh form for correlations and the partition function.
* `Z_ge` : `Z ≥ 2^{|V|} ∏ cosh J_B` for ferromagnetic couplings.
-/

open Finset Real

namespace Griffiths

variable {V : Type*} [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
lemma prod_mono (S : Finset (Finset V)) (m : Finset V → V → ℕ) (σ : V → Bool) :
    ∏ B ∈ S, mono (m B) σ = mono (∑ B ∈ S, m B) σ := by
  simp only [mono, Finset.sum_apply]
  rw [prod_comm]
  exact prod_congr rfl fun i _ => prod_pow_eq_pow_sum _ _ _

/-- The degree of `i` in the set system `S`. -/
def deg (S : Finset (Finset V)) (i : V) : ℕ := #{B ∈ S | i ∈ B}

/-- The indicator multiplicity of a finset. -/
def ind (A : Finset V) : V → ℕ := fun i => if i ∈ A then 1 else 0

omit [Fintype V] in
lemma sum_ind_apply (S : Finset (Finset V)) (i : V) : (∑ B ∈ S, ind B) i = deg S i := by
  rw [Finset.sum_apply, deg, card_filter]
  rfl

/-- Spin sums of monomials: `∑_σ ∏ᵢ σᵢ^{mᵢ} = 2^{|V|}·[all mᵢ even]`. -/
theorem sum_mono (m : V → ℕ) :
    ∑ σ : V → Bool, mono m σ = if ∀ i, Even (m i) then 2 ^ Fintype.card V else 0 := by
  unfold mono
  rw [← Fintype.prod_sum (fun i b => sgn b ^ m i)]
  have hterm : ∀ i, ∑ b : Bool, sgn b ^ m i = if Even (m i) then 2 else 0 := by
    intro i
    rw [Fintype.sum_bool]
    split_ifs with h
    · simp [sgn, h.neg_one_pow]; norm_num
    · simp [sgn, (Nat.not_even_iff_odd.mp h).neg_one_pow]
  simp only [hterm]
  split_ifs with h
  · simp [h]
  · push Not at h
    obtain ⟨i, hi⟩ := h
    exact prod_eq_zero (mem_univ i) (by simp [hi])

lemma prod_spin (S : Finset (Finset V)) (σ : V → Bool) :
    ∏ B ∈ S, spin B σ = mono (∑ B ∈ S, ind B) σ := by
  rw [← prod_mono]
  exact prod_congr rfl fun B _ => spin_eq_mono B σ

/-- The expansion of `e^{H}`: `e^{H(σ)} = ∑_{S ⊆ 𝓑} ∏_S sinh J · ∏_{𝓑∖S} cosh J · σ^{∂S}`. -/
lemma exp_H_expand (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) (σ : V → Bool) :
    exp (H 𝓑 J σ) = ∑ S ∈ 𝓑.powerset,
      (∏ B ∈ S, sinh (J B)) * (∏ B ∈ 𝓑 \ S, cosh (J B)) * mono (∑ B ∈ S, ind B) σ := by
  simp only [H, exp_sum, exp_mul_spin, add_comm (cosh _)]
  rw [prod_add]
  refine sum_congr rfl fun S _ => ?_
  rw [prod_mul_distrib, prod_spin]
  ring

/-- **High-temperature expansion** with sinh/cosh weights. -/
theorem sum_mono_mul_exp_H (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) (m₀ : V → ℕ) :
    ∑ σ, mono m₀ σ * exp (H 𝓑 J σ) = 2 ^ Fintype.card V *
      ∑ S ∈ 𝓑.powerset with ∀ i, Even (m₀ i + deg S i),
        (∏ B ∈ S, sinh (J B)) * ∏ B ∈ 𝓑 \ S, cosh (J B) := by
  simp only [exp_H_expand, mul_sum]
  rw [sum_comm, sum_filter]
  refine sum_congr rfl fun S _ => ?_
  have : ∀ σ, mono m₀ σ * ((∏ B ∈ S, sinh (J B)) * (∏ B ∈ 𝓑 \ S, cosh (J B)) *
      mono (∑ B ∈ S, ind B) σ) = ((∏ B ∈ S, sinh (J B)) * (∏ B ∈ 𝓑 \ S, cosh (J B))) *
      mono (m₀ + ∑ B ∈ S, ind B) σ := fun σ => by rw [mono_add]; ring
  simp only [this]
  rw [← mul_sum, sum_mono]
  have hdeg : (∀ i, Even ((m₀ + ∑ B ∈ S, ind B) i)) ↔ ∀ i, Even (m₀ i + deg S i) := by
    simp only [Pi.add_apply, sum_ind_apply]
  simp only [hdeg]
  split_ifs <;> ring

omit [Fintype V] in
lemma sinh_prod_cosh (𝓑 S : Finset (Finset V)) (hS : S ⊆ 𝓑) (J : Finset V → ℝ) :
    (∏ B ∈ S, sinh (J B)) * ∏ B ∈ 𝓑 \ S, cosh (J B) =
      (∏ B ∈ 𝓑, cosh (J B)) * ∏ B ∈ S, tanh (J B) := by
  have h : ∀ B, sinh (J B) = cosh (J B) * tanh (J B) := fun B => by
    rw [tanh_eq_sinh_div_cosh, mul_div_cancel₀ _ (cosh_pos _).ne']
  simp only [h, prod_mul_distrib]
  rw [← prod_sdiff hS]
  ring

/-- **High-temperature expansion of correlations.** -/
theorem N_eq_tanh (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) (A : Finset V) :
    N 𝓑 J A = 2 ^ Fintype.card V * (∏ B ∈ 𝓑, cosh (J B)) *
      ∑ S ∈ 𝓑.powerset with ∀ i, Even (ind A i + deg S i), ∏ B ∈ S, tanh (J B) := by
  have hN : N 𝓑 J A = ∑ σ, mono (ind A) σ * exp (H 𝓑 J σ) := by
    simp only [N, spin_eq_mono]; rfl
  rw [hN, sum_mono_mul_exp_H, mul_assoc]
  congr 1
  rw [mul_sum]
  exact sum_congr rfl fun S hS => sinh_prod_cosh 𝓑 S (mem_powerset.mp (mem_filter.mp hS).1) J

/-- **High-temperature expansion of the partition function**: a sum over `S ⊆ 𝓑` with every
vertex of even degree (even subgraphs, for a graph). -/
theorem Z_eq_tanh (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) :
    Z 𝓑 J = 2 ^ Fintype.card V * (∏ B ∈ 𝓑, cosh (J B)) *
      ∑ S ∈ 𝓑.powerset with ∀ i, Even (deg S i), ∏ B ∈ S, tanh (J B) := by
  have hZ : Z 𝓑 J = N 𝓑 J ∅ := by simp [Z, N, spin]
  rw [hZ, N_eq_tanh]
  simp [ind]

/-- For ferromagnetic couplings the empty configuration already gives
`Z ≥ 2^{|V|} ∏ cosh J_B`. -/
theorem Z_ge {𝓑 : Finset (Finset V)} {J : Finset V → ℝ} (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) :
    2 ^ Fintype.card V * ∏ B ∈ 𝓑, cosh (J B) ≤ Z 𝓑 J := by
  rw [Z_eq_tanh]
  have hpos : 0 ≤ 2 ^ Fintype.card V * ∏ B ∈ 𝓑, cosh (J B) :=
    mul_nonneg (by positivity) (prod_nonneg fun B _ => (cosh_pos _).le)
  have hsum : 1 ≤ ∑ S ∈ 𝓑.powerset with ∀ i, Even (deg S i), ∏ B ∈ S, tanh (J B) := by
    have h0 : (∅ : Finset (Finset V)) ∈ 𝓑.powerset.filter fun S => ∀ i, Even (deg S i) := by
      simp only [mem_filter, empty_mem_powerset, true_and]
      intro i
      simp [deg]
    rw [← add_sum_erase _ _ h0, prod_empty]
    refine le_add_of_nonneg_right (sum_nonneg fun S hS => prod_nonneg fun B hB => ?_)
    have hSB : S ⊆ 𝓑 := mem_powerset.mp (mem_filter.mp (mem_of_mem_erase hS)).1
    rw [tanh_eq_sinh_div_cosh]
    exact div_nonneg (sinh_nonneg_iff.mpr (hJ B (hSB hB))) (cosh_pos _).le
  nlinarith

end Griffiths
