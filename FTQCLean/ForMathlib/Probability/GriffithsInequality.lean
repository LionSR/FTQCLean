/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Griffiths (GKS) inequalities for ferromagnetic Ising models

Spins are `σ : V → Bool` with value `sgn (σ i) ∈ {±1}`.  For a finset `B ⊆ V` write
`σ^B = ∏_{i ∈ B} σ_i`.  A (generalized) ferromagnetic Hamiltonian is
`H(σ) = ∑_{B ∈ 𝓑} J_B σ^B` with all `J_B ≥ 0`, and the unnormalized correlation is
`N_A = ∑_σ σ^A e^{H(σ)}`, `Z = N_∅`.

* `griffiths_first` : `0 ≤ N_A` (first GKS inequality), hence `0 ≤ ⟨σ^A⟩`.
* `griffiths_second` : `N_A · N_B ≤ Z · ∑_σ σ^A σ^B e^{H}`,
  so `⟨σ^A⟩⟨σ^B⟩ ≤ ⟨σ^A σ^B⟩` (second GKS inequality).

The proof of the first inequality expands `e^{J σ^B} = cosh J + sinh J · σ^B`, so `e^{H}` is
a nonnegative combination of monomials (`SpinPos`), and each monomial has nonnegative spin sum.
The second follows from the first on a duplicated system after the change of variables
`τ = σ ⊕ t` (Ginibre's trick).
-/

open Finset Real

namespace Griffiths

variable {V : Type*} [Fintype V]

/-- The `±1` value of a Boolean spin. -/
def sgn (b : Bool) : ℝ := if b then -1 else 1

lemma sgn_xor (a b : Bool) : sgn (xor a b) = sgn a * sgn b := by
  cases a <;> cases b <;> simp [sgn]

/-- The monomial `∏ᵢ σᵢ^{mᵢ}` with multiplicities `m`. -/
def mono (m : V → ℕ) (σ : V → Bool) : ℝ := ∏ i, sgn (σ i) ^ m i

lemma mono_add (m m' : V → ℕ) (σ : V → Bool) :
    mono (m + m') σ = mono m σ * mono m' σ := by
  simp [mono, pow_add, prod_mul_distrib]

lemma mono_zero (σ : V → Bool) : mono 0 σ = 1 := by simp [mono]

/-- Every monomial has nonnegative spin sum: `∑_σ ∏ σᵢ^{mᵢ} = ∏ᵢ (1 + (-1)^{mᵢ})`. -/
lemma sum_mono_nonneg [DecidableEq V] (m : V → ℕ) : 0 ≤ ∑ σ : V → Bool, mono m σ := by
  unfold mono
  rw [← Fintype.prod_sum (fun i b => sgn b ^ m i)]
  refine prod_nonneg fun i _ => ?_
  rw [Fintype.sum_bool]
  rcases neg_one_pow_eq_or ℝ (m i) with h | h <;> simp [sgn, h]

/-- The spin product `σ^B = ∏_{i ∈ B} σᵢ`. -/
def spin (B : Finset V) (σ : V → Bool) : ℝ := ∏ i ∈ B, sgn (σ i)

lemma spin_eq_mono [DecidableEq V] (B : Finset V) (σ : V → Bool) :
    spin B σ = mono (fun i => if i ∈ B then 1 else 0) σ := by
  simp [spin, mono, pow_ite, prod_ite_mem]

omit [Fintype V] in
lemma spin_xor (B : Finset V) (σ t : V → Bool) :
    spin B (fun i => xor (σ i) (t i)) = spin B σ * spin B t := by
  simp [spin, sgn_xor, prod_mul_distrib]

omit [Fintype V] in
lemma spin_mul_self (B : Finset V) (σ : V → Bool) : spin B σ * spin B σ = 1 := by
  rw [spin, ← prod_mul_distrib]
  exact prod_eq_one fun i _ => by cases σ i <;> simp [sgn]

omit [Fintype V] in
lemma spin_eq_or (B : Finset V) (σ : V → Bool) : spin B σ = 1 ∨ spin B σ = -1 :=
  mul_self_eq_one_iff.mp (spin_mul_self B σ)

omit [Fintype V] in
lemma neg_one_le_spin (B : Finset V) (σ : V → Bool) : -1 ≤ spin B σ := by
  rcases spin_eq_or B σ with h | h <;> norm_num [h]

omit [Fintype V] in
lemma spin_le_one (B : Finset V) (σ : V → Bool) : spin B σ ≤ 1 := by
  rcases spin_eq_or B σ with h | h <;> norm_num [h]

/-- `f` is a nonnegative linear combination of spin monomials. -/
def SpinPos (f : (V → Bool) → ℝ) : Prop :=
  ∃ (ι : Type) (s : Finset ι) (c : ι → ℝ) (m : ι → V → ℕ),
    (∀ i ∈ s, 0 ≤ c i) ∧ ∀ σ, f σ = ∑ i ∈ s, c i * mono (m i) σ

lemma spinPos_mono (m : V → ℕ) : SpinPos (mono m) :=
  ⟨Unit, univ, fun _ => 1, fun _ => m, by simp, by simp⟩

lemma spinPos_one : SpinPos (fun _ : V → Bool => (1 : ℝ)) := by
  have h : (fun _ : V → Bool => (1 : ℝ)) = mono 0 := funext fun σ => (mono_zero σ).symm
  rw [h]; exact spinPos_mono 0

lemma spinPos_spin (B : Finset V) : SpinPos (spin B) := by
  classical
  have h : spin B = mono (fun i => if i ∈ B then 1 else 0) := funext (spin_eq_mono B)
  rw [h]; exact spinPos_mono _

lemma SpinPos.smul {f : (V → Bool) → ℝ} (hf : SpinPos f) {a : ℝ} (ha : 0 ≤ a) :
    SpinPos (fun σ => a * f σ) := by
  obtain ⟨ι, s, c, m, hc, hf⟩ := hf
  refine ⟨ι, s, fun i => a * c i, m, fun i hi => mul_nonneg ha (hc i hi), fun σ => ?_⟩
  simp only [hf, mul_sum, mul_assoc]

lemma SpinPos.add {f g : (V → Bool) → ℝ} (hf : SpinPos f) (hg : SpinPos g) :
    SpinPos (fun σ => f σ + g σ) := by
  obtain ⟨ι, s, c, m, hc, hf⟩ := hf
  obtain ⟨κ, t, d, n, hd, hg⟩ := hg
  refine ⟨ι ⊕ κ, s.disjSum t, Sum.elim c d, Sum.elim m n, ?_, fun σ => ?_⟩
  · rintro (i | j) h
    · exact hc i (by simpa using h)
    · exact hd j (by simpa using h)
  · simp [hf, hg, sum_disjSum]

lemma SpinPos.mul {f g : (V → Bool) → ℝ} (hf : SpinPos f) (hg : SpinPos g) :
    SpinPos (fun σ => f σ * g σ) := by
  obtain ⟨ι, s, c, m, hc, hf⟩ := hf
  obtain ⟨κ, t, d, n, hd, hg⟩ := hg
  refine ⟨ι × κ, s ×ˢ t, fun p => c p.1 * d p.2, fun p => m p.1 + n p.2, ?_, fun σ => ?_⟩
  · rintro ⟨i, j⟩ h
    rw [mem_product] at h
    exact mul_nonneg (hc i h.1) (hd j h.2)
  · beta_reduce
    rw [hf, hg, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    rw [mono_add]; ring

lemma SpinPos.prod {α : Type*} (u : Finset α) {f : α → (V → Bool) → ℝ}
    (hf : ∀ a ∈ u, SpinPos (f a)) : SpinPos (fun σ => ∏ a ∈ u, f a σ) := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using spinPos_one
  | insert a u ha ih =>
    simp only [prod_insert ha]
    exact (hf a (mem_insert_self a u)).mul (ih fun b hb => hf b (mem_insert_of_mem hb))

variable [DecidableEq V]

lemma SpinPos.sum_nonneg {f : (V → Bool) → ℝ} (hf : SpinPos f) : 0 ≤ ∑ σ, f σ := by
  obtain ⟨ι, s, c, m, hc, hf⟩ := hf
  simp only [hf]
  rw [sum_comm]
  refine Finset.sum_nonneg fun i hi => ?_
  rw [← mul_sum]
  exact mul_nonneg (hc i hi) (sum_mono_nonneg _)

omit [Fintype V] [DecidableEq V] in
/-- `e^{J σ^B} = cosh J + sinh J · σ^B` since `σ^B = ±1`. -/
lemma exp_mul_spin (J : ℝ) (B : Finset V) (σ : V → Bool) :
    exp (J * spin B σ) = cosh J + sinh J * spin B σ := by
  rcases spin_eq_or B σ with h | h <;> rw [h]
  · simp [cosh_add_sinh]
  · simp [← cosh_sub_sinh, sub_eq_add_neg]

omit [DecidableEq V] in
lemma spinPos_exp {J : ℝ} (hJ : 0 ≤ J) (B : Finset V) :
    SpinPos (fun σ => exp (J * spin B σ)) := by
  simp only [exp_mul_spin]
  have h1 : SpinPos (fun _ : V → Bool => cosh J) := by
    simpa using spinPos_one.smul (cosh_pos J).le
  exact h1.add
    (by simpa using (spinPos_spin B).smul (sinh_nonneg_iff.mpr hJ))

/-- The Hamiltonian `H(σ) = ∑_{B ∈ 𝓑} J_B σ^B`. -/
def H (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) (σ : V → Bool) : ℝ :=
  ∑ B ∈ 𝓑, J B * spin B σ

omit [DecidableEq V] in
/-- The Boltzmann weight `e^{H}` of a ferromagnetic model is spin-positive. -/
lemma spinPos_exp_H {𝓑 : Finset (Finset V)} {J : Finset V → ℝ} (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) :
    SpinPos (fun σ => exp (H 𝓑 J σ)) := by
  simp only [H, exp_sum]
  exact SpinPos.prod 𝓑 fun B hB => spinPos_exp (hJ B hB) B

/-- Any spin-positive observable has nonnegative unnormalized expectation. -/
theorem sum_mul_exp_nonneg {𝓑 : Finset (Finset V)} {J : Finset V → ℝ}
    (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) {f : (V → Bool) → ℝ} (hf : SpinPos f) :
    0 ≤ ∑ σ, f σ * exp (H 𝓑 J σ) :=
  (hf.mul (spinPos_exp_H hJ)).sum_nonneg

/-- Unnormalized correlation `N_A = ∑_σ σ^A e^{H(σ)}`. -/
noncomputable def N (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) (A : Finset V) : ℝ :=
  ∑ σ, spin A σ * exp (H 𝓑 J σ)

/-- Partition function. -/
noncomputable def Z (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) : ℝ := ∑ σ, exp (H 𝓑 J σ)

lemma Z_pos (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) : 0 < Z 𝓑 J :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

/-- **First Griffiths inequality.** -/
theorem griffiths_first {𝓑 : Finset (Finset V)} {J : Finset V → ℝ}
    (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) (A : Finset V) : 0 ≤ N 𝓑 J A :=
  sum_mul_exp_nonneg hJ (spinPos_spin A)

/-- The thermal expectation `⟨σ^A⟩ = N_A / Z` is nonnegative. -/
theorem correlation_nonneg {𝓑 : Finset (Finset V)} {J : Finset V → ℝ}
    (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) (A : Finset V) : 0 ≤ N 𝓑 J A / Z 𝓑 J :=
  div_nonneg (griffiths_first hJ A) (Z_pos 𝓑 J).le

omit [Fintype V] [DecidableEq V] in
/-- `H(σ) + H(σ ⊕ t) = H'(σ)` with couplings `J_B (1 + t^B) ≥ 0`. -/
lemma H_add_H_xor (𝓑 : Finset (Finset V)) (J : Finset V → ℝ) (σ t : V → Bool) :
    H 𝓑 J σ + H 𝓑 J (fun i => xor (σ i) (t i)) =
      H 𝓑 (fun B => J B * (1 + spin B t)) σ := by
  simp only [H, spin_xor, ← sum_add_distrib]
  exact sum_congr rfl fun B _ => by ring

/-- The duplicated-system sum `∑_{σ,τ} (σ^A - τ^A)(σ^B - τ^B) e^{H(σ)+H(τ)}` is nonnegative. -/
lemma duplicate_nonneg {𝓑 : Finset (Finset V)} {J : Finset V → ℝ}
    (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) (A C : Finset V) :
    0 ≤ ∑ σ, ∑ τ, (spin A σ - spin A τ) * (spin C σ - spin C τ) *
      (exp (H 𝓑 J σ) * exp (H 𝓑 J τ)) := by
  have key : ∀ σ : V → Bool, ∑ τ, (spin A σ - spin A τ) * (spin C σ - spin C τ) *
      (exp (H 𝓑 J σ) * exp (H 𝓑 J τ)) =
      ∑ t : V → Bool, (spin A σ - spin A (fun i => xor (σ i) (t i))) *
        (spin C σ - spin C (fun i => xor (σ i) (t i))) *
        (exp (H 𝓑 J σ) * exp (H 𝓑 J (fun i => xor (σ i) (t i)))) := by
    intro σ
    let e : (V → Bool) ≃ (V → Bool) :=
      { toFun := fun (t : V → Bool) i => xor (σ i) (t i)
        invFun := fun (t : V → Bool) i => xor (σ i) (t i)
        left_inv := fun t => by funext i; simp
        right_inv := fun t => by funext i; simp }
    exact (Fintype.sum_equiv e _ _ fun t => rfl).symm
  simp only [key]
  rw [sum_comm]
  refine Finset.sum_nonneg fun t _ => ?_
  have hJ' : ∀ B ∈ 𝓑, 0 ≤ J B * (1 + spin B t) := fun B hB =>
    mul_nonneg (hJ B hB) (by linarith [neg_one_le_spin B t])
  have hc : 0 ≤ (1 - spin A t) * (1 - spin C t) :=
    mul_nonneg (by linarith [spin_le_one A t]) (by linarith [spin_le_one C t])
  have hf : SpinPos (fun σ => (1 - spin A t) * (1 - spin C t) * (spin A σ * spin C σ)) :=
    ((spinPos_spin A).mul (spinPos_spin C)).smul hc
  have := sum_mul_exp_nonneg hJ' hf
  refine this.trans_eq (sum_congr rfl fun σ _ => ?_)
  rw [← exp_add, H_add_H_xor, spin_xor, spin_xor]
  ring

/-- **Second Griffiths inequality**: `N_A N_C ≤ Z · ∑_σ σ^A σ^C e^{H}`. -/
theorem griffiths_second {𝓑 : Finset (Finset V)} {J : Finset V → ℝ}
    (hJ : ∀ B ∈ 𝓑, 0 ≤ J B) (A C : Finset V) :
    N 𝓑 J A * N 𝓑 J C ≤ Z 𝓑 J * ∑ σ, spin A σ * spin C σ * exp (H 𝓑 J σ) := by
  have h := duplicate_nonneg hJ A C
  have expand : ∑ σ, ∑ τ, (spin A σ - spin A τ) * (spin C σ - spin C τ) *
      (exp (H 𝓑 J σ) * exp (H 𝓑 J τ)) =
      2 * (Z 𝓑 J * ∑ σ, spin A σ * spin C σ * exp (H 𝓑 J σ) - N 𝓑 J A * N 𝓑 J C) := by
    have h4 : ∀ σ τ : V → Bool, (spin A σ - spin A τ) * (spin C σ - spin C τ) *
        (exp (H 𝓑 J σ) * exp (H 𝓑 J τ)) =
        spin A σ * spin C σ * exp (H 𝓑 J σ) * exp (H 𝓑 J τ) +
          exp (H 𝓑 J σ) * (spin A τ * spin C τ * exp (H 𝓑 J τ)) -
          spin A σ * exp (H 𝓑 J σ) * (spin C τ * exp (H 𝓑 J τ)) -
          spin C σ * exp (H 𝓑 J σ) * (spin A τ * exp (H 𝓑 J τ)) := fun σ τ => by ring
    simp only [h4, sum_add_distrib, sum_sub_distrib, ← mul_sum, ← sum_mul]
    unfold N Z
    ring
  linarith

end Griffiths
