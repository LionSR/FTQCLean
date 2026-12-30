/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenUniversalBound

/-!
# Operational calculus of Harrow–Nielsen gate robustnesses: composition, convexity,
# noise thresholds, and universal CPTP channel bounds

This file completes the operational calculus of Harrow–Nielsen gate robustnesses
(`FTQCLean.Quantum.HarrowNielsenOps`, `arXiv:quant-ph/0301108`, §V.B) for **arbitrary** (not
necessarily unitary) bipartite CPTP quantum operations `E : OpMap A B` in every finite dimension:

1. **Unconditional universal feasibility and sharp upper bound for every CPTP quantum operation**
   (`HarrowNielsen.exists_sepCPTP_cptp_card_sq_sub_one_left`,
   `HarrowNielsen.exists_sepCPTP_cptp_card_sq_sub_one_right`,
   `HarrowNielsen.cptp_robustness_chain_and_universal_bound`):
   for **every** finite nonempty `A, B` and **every** `IsCPTP E` (unitary or non-unitary, of
   arbitrary Kraus rank), the separable- and global-robustness feasible sets are always nonempty,
   `0 ≤ R(ρ(E)) ≤ R_s(E) ≤ min(|A|², |B|²) - 1`, and
   `0 ≤ R_g(ρ(E)) ≤ R_g(E) ≤ R_s(E) ≤ min(|A|², |B|²) - 1`.

2. **Separable channels, convexity, and separable-CPTP data-processing monotonicity**
   (`HarrowNielsen.opGlobalRob_eq_zero_of_isSepCPTP`,
   `HarrowNielsen.opSepRob_eq_zero_of_isSepCPTP`,
   `HarrowNielsen.opGlobalRob_convex`, `HarrowNielsen.opSepRob_convex`,
   `HarrowNielsen.opGlobalRob_comp_sep_le`, `HarrowNielsen.opSepRob_comp_sep_le`):
   * Every `IsSepCPTP` operation has `R_g(E) = R_s(E) = 0`.
   * Both `R_g` and `R_s` are convex on CPTP operations.
   * Both `R_g` and `R_s` are non-increasing under arbitrary separable CPTP pre- and
     post-processing `S₂ ∘ E ∘ S₁` (generalizing local-unitary invariance).

3. **Serial composition submultiplicativity and multi-gate circuit bounds**
   (`HarrowNielsen.one_add_opGlobalRob_comp_le`,
   `HarrowNielsen.one_add_two_mul_opSepRob_comp_le`,
   `HarrowNielsen.one_add_opGlobalRob_compList_le`,
   `HarrowNielsen.one_add_two_mul_opSepRob_compList_le`):
   for every pair of CPTP operations `E₁, E₂ : OpMap A B`,
   * `1 + R_g(E₂ ∘ E₁) ≤ (1 + R_g(E₁)) * (1 + R_g(E₂))`,
   * `1 + 2 * R_s(E₂ ∘ E₁) ≤ (1 + 2 * R_s(E₁)) * (1 + 2 * R_s(E₂))`,
   lifting immediately by induction to arbitrary sequential lists of bipartite CPTP channels or
   unitary gates.

4. **Exact adversarial noise thresholds for separability**
   (`HarrowNielsen.not_isSepCP_convex_of_lt_opGlobalRob`,
   `HarrowNielsen.not_isSepCP_convex_of_lt_opSepRob`,
   `HarrowNielsen.exists_cptp_isSepCPTP_convex_of_gt_opGlobalRob`,
   `HarrowNielsen.exists_sepCPTP_isSepCPTP_convex_of_gt_opSepRob`):
   for every `IsCPTP E`, the threshold noise probability `p_g = R_g(E) / (1 + R_g(E))` (resp.
   `p_s = R_s(E) / (1 + R_s(E))`) is exact: for every `0 ≤ p < p_g` and every CPTP noise channel
   `F`, `(1 - p) E + p F` cannot be separable, whereas for every `p_g < p ≤ 1` there exists a CPTP
   noise channel `F` rendering `(1 - p) E + p F` separable CPTP (and analogously for `p_s` over
   separable CPTP noise channels `F`).
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

/-! ### Closure properties of `IsCP`, `IsSepCP`, `IsTP`, `IsCPTP`, and `IsSepCPTP` -/

section OpMapClosure

variable {A B : Type*} [Fintype A] [Fintype B]

private theorem isCP_of_fintype {ι : Type*} [Fintype ι]
    (K : ι → Matrix (A × B) (A × B) ℂ) {E : OpMap A B}
    (hE : ∀ X, E X = ∑ r : ι, K r * X * (K r)ᴴ) : IsCP E := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => K (e i), fun X => ?_⟩
  rw [hE X]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private theorem isSepCP_of_fintype' {ι : Type*} [Fintype ι]
    (KA : ι → Matrix A A ℂ) (KB : ι → Matrix B B ℂ) {E : OpMap A B}
    (hE : ∀ X, E X = ∑ r : ι, (KA r ⊗ₖ KB r) * X * (KA r ⊗ₖ KB r)ᴴ) :
    IsSepCP E := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => KA (e i), fun i => KB (e i), fun X => ?_⟩
  rw [hE X]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

theorem isCP_add {E₁ E₂ : OpMap A B} (h₁ : IsCP E₁) (h₂ : IsCP E₂) : IsCP (E₁ + E₂) := by
  obtain ⟨m₁, K₁, hK₁⟩ := h₁
  obtain ⟨m₂, K₂, hK₂⟩ := h₂
  refine isCP_of_fintype (ι := Fin m₁ ⊕ Fin m₂) (Sum.elim K₁ K₂) fun X => ?_
  rw [LinearMap.add_apply, hK₁ X, hK₂ X, Fintype.sum_sum_type]
  rfl

theorem isCP_smul_nonneg {E : OpMap A B} {c : ℝ} (hc : 0 ≤ c) (hE : IsCP E) :
    IsCP ((c : ℂ) • E) := by
  obtain ⟨m, K, hK⟩ := hE
  refine ⟨m, fun r => ((Real.sqrt c : ℝ) : ℂ) • K r, fun X => ?_⟩
  rw [LinearMap.smul_apply, hK X, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
  congr 1
  have hst : star ((Real.sqrt c : ℝ) : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by simp
  rw [hst, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

theorem isCP_comp {E₁ E₂ : OpMap A B} (h₁ : IsCP E₁) (h₂ : IsCP E₂) : IsCP (E₂.comp E₁) := by
  obtain ⟨m₁, K₁, hK₁⟩ := h₁
  obtain ⟨m₂, K₂, hK₂⟩ := h₂
  refine isCP_of_fintype (ι := Fin m₁ × Fin m₂) (fun p => K₂ p.2 * K₁ p.1) fun X => ?_
  rw [LinearMap.comp_apply, hK₁ X, hK₂, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem isSepCP_add {E₁ E₂ : OpMap A B} (h₁ : IsSepCP E₁) (h₂ : IsSepCP E₂) :
    IsSepCP (E₁ + E₂) := by
  obtain ⟨m₁, KA₁, KB₁, hK₁⟩ := h₁
  obtain ⟨m₂, KA₂, KB₂, hK₂⟩ := h₂
  refine isSepCP_of_fintype' (ι := Fin m₁ ⊕ Fin m₂) (Sum.elim KA₁ KA₂) (Sum.elim KB₁ KB₂)
    fun X => ?_
  rw [LinearMap.add_apply, hK₁ X, hK₂ X, Fintype.sum_sum_type]
  rfl

theorem isSepCP_smul_nonneg {E : OpMap A B} {c : ℝ} (hc : 0 ≤ c) (hE : IsSepCP E) :
    IsSepCP ((c : ℂ) • E) := by
  obtain ⟨m, KA, KB, hK⟩ := hE
  refine ⟨m, fun r => ((Real.sqrt c : ℝ) : ℂ) • KA r, KB, fun X => ?_⟩
  rw [LinearMap.smul_apply, hK X, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, smul_smul]
  congr 1
  have hst : star ((Real.sqrt c : ℝ) : ℂ) = ((Real.sqrt c : ℝ) : ℂ) := by simp
  rw [hst, ← Complex.ofReal_mul, Real.mul_self_sqrt hc]

theorem isSepCP_comp {E₁ E₂ : OpMap A B} (h₁ : IsSepCP E₁) (h₂ : IsSepCP E₂) :
    IsSepCP (E₂.comp E₁) := by
  obtain ⟨m₁, KA₁, KB₁, hK₁⟩ := h₁
  obtain ⟨m₂, KA₂, KB₂, hK₂⟩ := h₂
  refine isSepCP_of_fintype' (ι := Fin m₁ × Fin m₂)
    (fun p => KA₂ p.2 * KA₁ p.1) (fun p => KB₂ p.2 * KB₁ p.1) fun X => ?_
  rw [LinearMap.comp_apply, hK₁ X, hK₂, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r₂ _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun r₁ _ => ?_
  rw [Matrix.mul_kronecker_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]

theorem isTP_comp {E₁ E₂ : OpMap A B} (h₁ : IsTP E₁) (h₂ : IsTP E₂) : IsTP (E₂.comp E₁) :=
  fun X => (h₂ (E₁ X)).trans (h₁ X)

theorem isTP_convex {E₁ E₂ : OpMap A B} {p q : ℝ} (hpq : p + q = 1) (h₁ : IsTP E₁) (h₂ : IsTP E₂) :
    IsTP ((p : ℂ) • E₁ + (q : ℂ) • E₂) := by
  intro X
  simp only [LinearMap.add_apply, LinearMap.smul_apply, trace_add, trace_smul, h₁ X, h₂ X,
    smul_eq_mul]
  have hpqc : (p : ℂ) + (q : ℂ) = 1 := by exact_mod_cast hpq
  linear_combination X.trace * hpqc

theorem isCPTP_comp {E₁ E₂ : OpMap A B} (h₁ : IsCPTP E₁) (h₂ : IsCPTP E₂) :
    IsCPTP (E₂.comp E₁) :=
  ⟨isCP_comp h₁.1 h₂.1, isTP_comp h₁.2 h₂.2⟩

theorem isSepCPTP_comp {E₁ E₂ : OpMap A B} (h₁ : IsSepCPTP E₁) (h₂ : IsSepCPTP E₂) :
    IsSepCPTP (E₂.comp E₁) :=
  ⟨isSepCP_comp h₁.1 h₂.1, isTP_comp h₁.2 h₂.2⟩

theorem isCPTP_convex {E₁ E₂ : OpMap A B} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (h₁ : IsCPTP E₁) (h₂ : IsCPTP E₂) : IsCPTP ((p : ℂ) • E₁ + (q : ℂ) • E₂) :=
  ⟨isCP_add (isCP_smul_nonneg hp h₁.1) (isCP_smul_nonneg hq h₂.1), isTP_convex hpq h₁.2 h₂.2⟩

theorem isSepCPTP_convex {E₁ E₂ : OpMap A B} {p q : ℝ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hpq : p + q = 1)
    (h₁ : IsSepCPTP E₁) (h₂ : IsSepCPTP E₂) : IsSepCPTP ((p : ℂ) • E₁ + (q : ℂ) • E₂) :=
  ⟨isSepCP_add (isSepCP_smul_nonneg hp h₁.1) (isSepCP_smul_nonneg hq h₂.1),
    isTP_convex hpq h₁.2 h₂.2⟩

theorem isSepCPTP_id : IsSepCPTP (LinearMap.id : OpMap A B) := by
  classical
  refine ⟨⟨1, fun _ => 1, fun _ => 1, fun X => ?_⟩, fun _ => rfl⟩
  simp

end OpMapClosure

/-! ### Unconditional universal bound `R_s(E) ≤ min(|A|², |B|²) - 1` for every CPTP channel -/

section UniversalCPTPBound

private theorem sum_kronecker_eq' {ι A B : Type*} (s : Finset ι)
    (f : ι → Matrix A A ℂ) (M : Matrix B B ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ M = ∑ i ∈ s, (f i ⊗ₖ M) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Finset.sum_mul]

private theorem kronecker_sum_eq' {ι A B : Type*} (s : Finset ι)
    (M : Matrix A A ℂ) (f : ι → Matrix B B ℂ) :
    M ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (M ⊗ₖ f i) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Finset.mul_sum]

private theorem sum_kraus_conjTranspose_mul_eq_one_of_isTP {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    {E : OpMap A B} {m : ℕ} {K : Fin m → Matrix (A × B) (A × B) ℂ}
    (hK : ∀ X, E X = ∑ r : Fin m, K r * X * (K r)ᴴ) (hTP : IsTP E) :
    ∑ r : Fin m, (K r)ᴴ * K r = 1 := by
  let H : Matrix (A × B) (A × B) ℂ := ∑ r : Fin m, (K r)ᴴ * K r
  have htr : ∀ X : Matrix (A × B) (A × B) ℂ, (H * X).trace = X.trace := by
    intro X
    have h1 := hTP X
    rw [hK X, trace_sum] at h1
    have hcyc : ∀ r : Fin m, (K r * X * (K r)ᴴ).trace = (((K r)ᴴ * K r) * X).trace :=
      fun r => Matrix.trace_mul_cycle _ _ _
    simp_rw [hcyc, ← trace_sum, ← Finset.sum_mul] at h1
    exact h1
  ext p q
  have hX := htr (Matrix.single q p (1 : ℂ))
  have hlhs : (H * Matrix.single q p (1 : ℂ)).trace = H p q := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single p]
    · rw [Finset.sum_eq_single q]
      · simp
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro i _ hi
      refine Finset.sum_eq_zero fun k _ => ?_
      simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hrhs : (Matrix.single q p (1 : ℂ)).trace = (1 : Matrix (A × B) (A × B) ℂ) p q := by
    simp only [Matrix.trace, Matrix.diag, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single q]
    · by_cases hpq : p = q <;> simp [hpq]
    · intro i _ hi; simp [Ne.symm hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  change H p q = _
  rw [← hlhs, hX, hrhs]

private theorem hoff_sum_cptp {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {m : ℕ}
    {K : Fin m → Matrix (A × B) (A × B) ℂ} (hKK : ∑ r : Fin m, (K r)ᴴ * K r = 1) :
    let Emat : A × A → Matrix A A ℂ := fun u => Matrix.single u.1 u.2 (1 : ℂ)
    let M : Fin m → A × A → Matrix B B ℂ :=
      fun r u => Matrix.of fun b₁ b₂ => K r (u.1, b₁) (u.2, b₂)
    let S : Finset ((A × A) × (A × A)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    ∑ r : Fin m, ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) =
      (((Fintype.card A : ℝ) ^ 2 - 1 : ℝ) : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
  intro Emat M S
  have hEE : ∀ u : A × A, (Emat u)ᴴ * Emat u = Matrix.single u.2 u.2 (1 : ℂ) := by
    intro ⟨a₁, a₂⟩; ext i j
    simp only [Emat, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single a₁]
    · by_cases hi : a₂ = i <;> by_cases hj : a₂ = j <;> simp [hi, hj]
    · intro k _ hk; simp [Ne.symm hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hMM_col : ∀ a' : A, ∑ r : Fin m, ∑ a : A, (M r (a, a'))ᴴ * M r (a, a') = 1 := by
    intro a'; ext b₁ b₂
    have h_entry := congrFun (congrFun hKK (a', b₁)) (a', b₂)
    simp only [Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
      Fintype.sum_prod_type] at h_entry
    simpa only [M, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply, Prod.mk.injEq, true_and] using h_entry
  have hsum1A : ∑ a' : A, Matrix.single a' a' (1 : ℂ) = 1 := by
    ext i j
    simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single i]
    · by_cases hij : i = j <;> simp [hij]
    · intro k _ hk; simp [hk]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : ∀ r : Fin m,
      ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) +
        ∑ u : A × A, (Emat u ⊗ₖ M r u)ᴴ * (Emat u ⊗ₖ M r u) =
      ∑ p : (A × A) × (A × A), (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) := by
    intro r
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun p : (A × A) × (A × A) => p.1 ≠ p.2)]
    congr 1
    refine Finset.sum_bij (fun u _ => (u, u)) (fun u _ => by simp)
      (fun _ _ _ _ h => (Prod.mk.inj h).1)
      (fun p hp => ⟨p.1, Finset.mem_univ _, by
        have heq : p.1 = p.2 := by simpa using (Finset.mem_filter.1 hp).2
        exact Prod.ext rfl heq⟩)
      (fun _ _ => rfl)
  have hsplit_tot :
      ∑ r : Fin m, ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) +
        ∑ r : Fin m, ∑ u : A × A, (Emat u ⊗ₖ M r u)ᴴ * (Emat u ⊗ₖ M r u) =
      ∑ r : Fin m, ∑ p : (A × A) × (A × A),
        (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun r _ => hsplit r
  have hdiag_sum :
      ∑ r : Fin m, ∑ u : A × A, (Emat u ⊗ₖ M r u)ᴴ * (Emat u ⊗ₖ M r u) = 1 := by
    simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hEE,
      Fintype.sum_prod_type_right]
    rw [Finset.sum_comm]
    have hrow : ∀ a' : A,
        ∑ r : Fin m, ∑ a : A, Matrix.single a' a' (1 : ℂ) ⊗ₖ ((M r (a, a'))ᴴ * M r (a, a')) =
        Matrix.single a' a' (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ) := by
      intro a'
      simp_rw [← kronecker_sum_eq']
      rw [hMM_col a']
    simp_rw [hrow]
    rw [← sum_kronecker_eq', hsum1A, Matrix.one_kronecker_one]
  have htot_sum :
      ∑ r : Fin m, ∑ p : (A × A) × (A × A),
        (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) =
      ((Fintype.card A : ℂ) ^ 2) • (1 : Matrix (A × B) (A × B) ℂ) := by
    simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hEE]
    have hsplit_p : ∀ r : Fin m,
        ∑ p : (A × A) × (A × A), Matrix.single p.1.2 p.1.2 (1 : ℂ) ⊗ₖ ((M r p.2)ᴴ * M r p.2) =
        ∑ u : A × A, ∑ v : A × A, Matrix.single u.2 u.2 (1 : ℂ) ⊗ₖ ((M r v)ᴴ * M r v) :=
      fun _ => Fintype.sum_prod_type _
    simp_rw [hsplit_p]
    rw [Finset.sum_comm]
    have hM_tot : ∑ r : Fin m, ∑ v : A × A, (M r v)ᴴ * M r v =
        (Fintype.card A : ℂ) • (1 : Matrix B B ℂ) := by
      simp_rw [Fintype.sum_prod_type_right]
      rw [Finset.sum_comm]
      simp_rw [hMM_col]
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
    have hE_tot : ∑ u : A × A, Matrix.single u.2 u.2 (1 : ℂ) =
        (Fintype.card A : ℂ) • (1 : Matrix A A ℂ) := by
      rw [Fintype.sum_prod_type_right]
      have h1 : ∑ a' : A, ∑ _a : A, Matrix.single a' a' (1 : ℂ) =
          (Fintype.card A : ℂ) • ∑ a' : A, Matrix.single a' a' (1 : ℂ) := by
        simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
          Finset.smul_sum]
      rw [h1, hsum1A]
    have hrow : ∀ u : A × A,
        ∑ r : Fin m, ∑ v : A × A, Matrix.single u.2 u.2 (1 : ℂ) ⊗ₖ ((M r v)ᴴ * M r v) =
        Matrix.single u.2 u.2 (1 : ℂ) ⊗ₖ (∑ r : Fin m, ∑ v : A × A, (M r v)ᴴ * M r v) := by
      intro u
      simp_rw [← kronecker_sum_eq']
    simp_rw [hrow]
    rw [← sum_kronecker_eq', hE_tot, hM_tot, Matrix.smul_kronecker, Matrix.kronecker_smul,
      smul_smul, Matrix.one_kronecker_one, sq]
  have hdiff :
      ∑ r : Fin m, ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) =
      ((Fintype.card A : ℂ) ^ 2) • (1 : Matrix (A × B) (A × B) ℂ) - 1 := by
    rw [← htot_sum, ← hdiag_sum, ← hsplit_tot]; abel
  rw [hdiff]
  ext i j; simp [sub_mul]

/-- Left-dimension separable feasibility and upper bound for **every** bipartite CPTP quantum
operation `E : OpMap A B` (unitary or non-unitary, arbitrary Kraus rank):
there exists `F` with `IsSepCPTP F` and `IsSepCP (E + ((|A|² - 1 : ℝ) : ℂ) • F)`. -/
theorem exists_sepCPTP_cptp_card_sq_sub_one_left {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsCPTP E) :
    ∃ F : OpMap A B, IsSepCPTP F ∧
      IsSepCP (E + (((Fintype.card A : ℝ) ^ 2 - 1 : ℝ) : ℂ) • F) := by
  classical
  obtain ⟨⟨m, K, hK⟩, hTP⟩ := hE
  have hKK : ∑ r : Fin m, (K r)ᴴ * K r = 1 :=
    sum_kraus_conjTranspose_mul_eq_one_of_isTP hK hTP
  by_cases hA1 : Fintype.card A = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 hA1.le
    let a₀ : A := Classical.arbitrary A
    let M : Fin m → Matrix B B ℂ := fun r => Matrix.of fun b₁ b₂ => K r (a₀, b₁) (a₀, b₂)
    have hK_eq : ∀ r : Fin m, K r = (1 : Matrix A A ℂ) ⊗ₖ M r := by
      intro r; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have ha1 : a₁ = a₀ := Subsingleton.elim a₁ a₀
      have ha2 : a₂ = a₀ := Subsingleton.elim a₂ a₀
      subst ha1; subst ha2; simp [M]
    have hE_sep : IsSepCP E :=
      ⟨m, fun _ => 1, M, fun X => by rw [hK X]; simp_rw [hK_eq]⟩
    refine ⟨E, ⟨hE_sep, hTP⟩, m, fun _ => 1, M, fun X => ?_⟩
    simp only [hA1, Nat.cast_one, one_pow, sub_self, Complex.ofReal_zero, zero_smul, add_zero]
    rw [hK X]; simp_rw [hK_eq]
  · have hA2 : 2 ≤ Fintype.card A := by
      have hpos : 0 < Fintype.card A := Fintype.card_pos
      omega
    set t : ℝ := (Fintype.card A : ℝ) ^ 2 - 1
    have ht_pos : 0 < t := by
      have h2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA2
      dsimp [t]; nlinarith
    have hsqt : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht_pos.le]
    let Emat : A × A → Matrix A A ℂ := fun u => Matrix.single u.1 u.2 (1 : ℂ)
    let M : Fin m → A × A → Matrix B B ℂ :=
      fun r u => Matrix.of fun b₁ b₂ => K r (u.1, b₁) (u.2, b₂)
    have hK_sum : ∀ r : Fin m, K r = ∑ u : A × A, Emat u ⊗ₖ M r u := by
      intro r; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Emat, M, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply,
        Matrix.of_apply]
      rw [Finset.sum_eq_single (a₁, a₂)]
      · simp
      · intro u _ hu
        have hnot : ¬ (u.1 = a₁ ∧ u.2 = a₂) := fun ⟨h1, h2⟩ => hu (Prod.ext h1 h2)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    let S : Finset ((A × A) × (A × A)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hoff_sum :
        ∑ r : Fin m, ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2) =
          (t : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := hoff_sum_cptp hKK
    let F : OpMap A B :=
      { toFun := fun X => (t : ℂ)⁻¹ •
          ∑ r : Fin m, ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ
        map_add' := fun X Y => by
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
        map_smul' := fun s X => by
          simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
    have hF_sep : IsSepCP F :=
      isSepCP_of_fintype' (ι := Fin m × {p // p ∈ S})
        (fun q => ((Real.sqrt t : ℝ) : ℂ)⁻¹ • Emat q.2.val.1) (fun q => M q.1 q.2.val.2)
        fun X => by
        change (t : ℂ)⁻¹ • ∑ r : Fin m, ∑ p ∈ S,
            (Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ = _
        rw [Fintype.sum_prod_type, Finset.smul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.sum_coe_sort S (fun p => (Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul]
        congr 1
        have hst : star (((Real.sqrt t : ℝ) : ℂ)⁻¹) = ((Real.sqrt t : ℝ) : ℂ)⁻¹ := by simp
        rw [hst, ← mul_inv, hsqt]
    have hF_tp : IsTP F := by
      intro X
      change ((t : ℂ)⁻¹ • ∑ r : Fin m, ∑ p ∈ S,
        (Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ).trace = X.trace
      rw [trace_smul, trace_sum]
      have hrow : ∀ r : Fin m,
          (∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ).trace =
          ((∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2)) * X).trace := by
        intro r
        rw [trace_sum]
        have hcyc : ∀ p ∈ S,
            ((Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ).trace =
            (((Emat p.1 ⊗ₖ M r p.2)ᴴ * (Emat p.1 ⊗ₖ M r p.2)) * X).trace :=
          fun p _ => Matrix.trace_mul_cycle _ _ _
        rw [Finset.sum_congr rfl hcyc, ← trace_sum, ← Finset.sum_mul]
      simp_rw [hrow, ← trace_sum, ← Finset.sum_mul]
      rw [hoff_sum, Matrix.smul_mul, Matrix.one_mul, trace_smul, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne'), one_smul]
    let ω4 : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]
    have hsep_add : IsSepCP (E + (t : ℂ) • F) :=
      isSepCP_of_fintype' (ι := Fin m × (A × A → Fin 4))
        (fun q => ((2 : ℂ) ^ Fintype.card (A × A))⁻¹ • ∑ u : A × A, ω4 (q.2 u) • Emat u)
        (fun q => ∑ v : A × A, star (ω4 (q.2 v)) • M q.1 v) fun X => by
        rw [Fintype.sum_prod_type]
        have hpol : ∀ r : Fin m,
            ∑ χ : A × A → Fin 4,
              ((((2 : ℂ) ^ Fintype.card (A × A))⁻¹ • ∑ u : A × A, ω4 (χ u) • Emat u) ⊗ₖ
                (∑ v : A × A, star (ω4 (χ v)) • M r v)) * X *
              ((((2 : ℂ) ^ Fintype.card (A × A))⁻¹ • ∑ u : A × A, ω4 (χ u) • Emat u) ⊗ₖ
                (∑ v : A × A, star (ω4 (χ v)) • M r v))ᴴ =
              K r * X * (K r)ᴴ +
                ∑ p ∈ S, (Emat p.1 ⊗ₖ M r p.2) * X * (Emat p.1 ⊗ₖ M r p.2)ᴴ := by
          intro r
          have hp := multi_four_phase_polarization Emat (M r) X
          rw [← hK_sum r] at hp
          exact hp
        simp_rw [hpol, Finset.sum_add_distrib]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, hK X, F, LinearMap.coe_mk,
          AddHom.coe_mk, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne'),
          one_smul]
    exact ⟨F, ⟨hF_sep, hF_tp⟩, hsep_add⟩

private def swapMat' {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun p q => X (p.2, p.1) (q.2, q.1)

private theorem swapMat'_kronecker_conj {A B : Type*} [Fintype A] [Fintype B]
    (MA : Matrix A A ℂ) (MB : Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (MA ⊗ₖ MB) * X * (MA ⊗ₖ MB)ᴴ = swapMat' ((MB ⊗ₖ MA) * swapMat' X * (MB ⊗ₖ MA)ᴴ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [swapMat', Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun r => ?_
  have hinner : ∑ s : A × B, (MA a₁ s.1 * MB b₁ s.2) * X s r =
      ∑ s : B × A, (MB b₁ s.1 * MA a₁ s.2) * X (s.2, s.1) (r.1, r.2) :=
    Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun s => by
      simp only [Equiv.prodComm_apply, Prod.swap]; ring
  simp only [Equiv.prodComm_apply, Prod.swap, star_mul']
  rw [hinner]; ring

private theorem swapMat'_conj {A B : Type*} [Fintype A] [Fintype B]
    (K X : Matrix (A × B) (A × B) ℂ) :
    K * X * Kᴴ = swapMat' (swapMat' K * swapMat' X * (swapMat' K)ᴴ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [swapMat', Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun r => ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun _ => rfl

private theorem trace_swapMat' {A B : Type*} [Fintype A] [Fintype B]
    (X : Matrix (A × B) (A × B) ℂ) : (swapMat' X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, swapMat', Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.prodComm B A) _ _ (fun _ => rfl)

/-- Right-dimension separable feasibility and upper bound for **every** bipartite CPTP quantum
operation `E : OpMap A B`: there exists `F` with `IsSepCPTP F` and
`IsSepCP (E + ((|B|² - 1 : ℝ) : ℂ) • F)`. -/
theorem exists_sepCPTP_cptp_card_sq_sub_one_right {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsCPTP E) :
    ∃ F : OpMap A B, IsSepCPTP F ∧
      IsSepCP (E + (((Fintype.card B : ℝ) ^ 2 - 1 : ℝ) : ℂ) • F) := by
  let E' : OpMap B A :=
    { toFun := fun Y => swapMat' (E (swapMat' Y))
      map_add' := fun Y₁ Y₂ => by
        have h1 : swapMat' (Y₁ + Y₂) = swapMat' Y₁ + swapMat' Y₂ := by ext p q; simp [swapMat']
        rw [h1, map_add]; ext p q; simp [swapMat']
      map_smul' := fun s Y => by
        have h1 : swapMat' (s • Y) = s • swapMat' Y := by ext p q; simp [swapMat']
        rw [h1, map_smul]; ext p q; simp [swapMat'] }
  have hE'_cptp : IsCPTP E' := by
    obtain ⟨⟨m, K, hK⟩, hTP⟩ := hE
    refine ⟨⟨m, fun r => swapMat' (K r), fun Y => ?_⟩, fun Y => ?_⟩
    · change swapMat' (E (swapMat' Y)) = _
      rw [hK (swapMat' Y)]
      have hterm : ∀ r : Fin m,
          K r * swapMat' Y * (K r)ᴴ = swapMat' (swapMat' (K r) * Y * (swapMat' (K r))ᴴ) := by
        intro r
        have hinv : swapMat' (swapMat' Y) = Y := by ext p q; rfl
        have h := swapMat'_conj (K r) (swapMat' Y)
        rwa [hinv] at h
      rw [Finset.sum_congr rfl fun r _ => hterm r]
      ext p q; simp [swapMat']
    · change (swapMat' (E (swapMat' Y))).trace = Y.trace
      rw [trace_swapMat', hTP (swapMat' Y), trace_swapMat']
  obtain ⟨F', ⟨⟨mF, KA_F, KB_F, hF_eq⟩, hF_tp⟩, ⟨mS, KA_S, KB_S, hS_eq⟩⟩ :=
    exists_sepCPTP_cptp_card_sq_sub_one_left hE'_cptp
  let F : OpMap A B :=
    { toFun := fun X => ∑ r : Fin mF, (KB_F r ⊗ₖ KA_F r) * X * (KB_F r ⊗ₖ KA_F r)ᴴ
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun s X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
  have hF_unswap : ∀ X, F X = swapMat' (F' (swapMat' X)) := by
    intro X
    change ∑ r : Fin mF, (KB_F r ⊗ₖ KA_F r) * X * (KB_F r ⊗ₖ KA_F r)ᴴ = _
    rw [Finset.sum_congr rfl fun r _ => swapMat'_kronecker_conj (KB_F r) (KA_F r) X,
      hF_eq (swapMat' X)]
    ext p q; simp [swapMat']
  have hF_tp' : IsTP F := fun X => by
    rw [hF_unswap X, trace_swapMat', hF_tp (swapMat' X), trace_swapMat']
  refine ⟨F, ⟨⟨mF, KB_F, KA_F, fun _ => rfl⟩, hF_tp'⟩, mS, KB_S, KA_S, fun X => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply]
  have hE_unswap : E X = swapMat' (E' (swapMat' X)) := by
    have hinv : swapMat' (swapMat' X) = X := by ext p q; rfl
    change E X = swapMat' (swapMat' (E (swapMat' (swapMat' X))))
    rw [hinv]; ext p q; rfl
  rw [hE_unswap, hF_unswap X,
    Finset.sum_congr rfl fun r _ => swapMat'_kronecker_conj (KB_S r) (KA_S r) X]
  have hS := hS_eq (swapMat' X)
  simp only [LinearMap.add_apply, LinearMap.smul_apply] at hS
  ext p q
  have hSq := congrFun (congrFun hS (p.2, p.1)) (q.2, q.1)
  simpa [swapMat'] using hSq

/-- **Unconditional universal Harrow–Nielsen robustness chain and sharp upper bound for every
bipartite CPTP quantum operation**: for **every** finite nonempty `A, B` and **every** `IsCPTP E`
(unitary or non-unitary),
`0 ≤ R(ρ(E)) ≤ R_s(E) ≤ min(|A|², |B|²) - 1` and
`0 ≤ R_g(ρ(E)) ≤ R_g(E) ≤ R_s(E) ≤ min(|A|², |B|²) - 1`. -/
theorem cptp_robustness_chain_and_universal_bound {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsCPTP E) :
    0 ≤ stateRob (choiState E) ∧
      stateRob (choiState E) ≤ opSepRob E ∧
      0 ≤ globalStateRob (choiState E) ∧
      globalStateRob (choiState E) ≤ opGlobalRob E ∧
      opGlobalRob E ≤ opSepRob E ∧
      opSepRob E ≤ min ((Fintype.card A : ℝ) ^ 2) ((Fintype.card B : ℝ) ^ 2) - 1 := by
  have htA : 0 ≤ (Fintype.card A : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    nlinarith
  have htB : 0 ≤ (Fintype.card B : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
    nlinarith
  obtain ⟨FL, hFL, hSL⟩ := exists_sepCPTP_cptp_card_sq_sub_one_left hE
  obtain ⟨FR, hFR, hSR⟩ := exists_sepCPTP_cptp_card_sq_sub_one_right hE
  have hne_sep : {t : ℝ | 0 ≤ t ∧ ∃ G : OpMap A B,
      IsSepCPTP G ∧ IsSepCP (E + (t : ℂ) • G)}.Nonempty :=
    ⟨(Fintype.card A : ℝ) ^ 2 - 1, htA, FL, hFL, hSL⟩
  have hne_glob : {t : ℝ | 0 ≤ t ∧ ∃ G : OpMap A B,
      IsCPTP G ∧ IsSepCP (E + (t : ℂ) • G)}.Nonempty :=
    ⟨(Fintype.card A : ℝ) ^ 2 - 1, htA, FL, hFL.isCPTP, hSL⟩
  have hL : opSepRob E ≤ (Fintype.card A : ℝ) ^ 2 - 1 :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨htA, FL, hFL, hSL⟩
  have hR : opSepRob E ≤ (Fintype.card B : ℝ) ^ 2 - 1 :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨htB, FR, hFR, hSR⟩
  have hsep_le : opSepRob E ≤ min ((Fintype.card A : ℝ) ^ 2) ((Fintype.card B : ℝ) ^ 2) - 1 :=
    le_sub_iff_add_le.2 (le_min (le_sub_iff_add_le.1 hL) (le_sub_iff_add_le.1 hR))
  exact ⟨Real.sInf_nonneg (fun _ h => h.1), stateRob_le_opSepRob hE.2 hne_sep,
    Real.sInf_nonneg (fun _ h => h.1), globalStateRob_le_opGlobalRob hE.2 hne_glob,
    opGlobalRob_le_opSepRob hne_sep, hsep_le⟩

private theorem opGlobalRob_nonempty {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsCPTP E) :
    {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty := by
  have htA : 0 ≤ (Fintype.card A : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    nlinarith
  obtain ⟨F, hF, hS⟩ := exists_sepCPTP_cptp_card_sq_sub_one_left hE
  exact ⟨_, htA, F, hF.isCPTP, hS⟩

private theorem opSepRob_nonempty {A B : Type*}
    [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]
    {E : OpMap A B} (hE : IsCPTP E) :
    {t : ℝ | 0 ≤ t ∧ ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (E + (t : ℂ) • F)}.Nonempty := by
  have htA : 0 ≤ (Fintype.card A : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    nlinarith
  obtain ⟨F, hF, hS⟩ := exists_sepCPTP_cptp_card_sq_sub_one_left hE
  exact ⟨_, htA, F, hF, hS⟩

end UniversalCPTPBound

/-! ### Zero robustness, convexity, monotonicity, composition, and noise thresholds -/

section StructuralProperties

variable {A B : Type*} [Fintype A] [Fintype B]

/-- Every separable CPTP operation has `R_g(E) = 0`. -/
theorem opGlobalRob_eq_zero_of_isSepCPTP {E : OpMap A B} (hE : IsSepCPTP E) :
    opGlobalRob E = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_refl 0, E, hE.isCPTP, ?_⟩
    simpa using hE.1
  · exact Real.sInf_nonneg (fun _ h => h.1)

/-- Every separable CPTP operation has `R_s(E) = 0`. -/
theorem opSepRob_eq_zero_of_isSepCPTP {E : OpMap A B} (hE : IsSepCPTP E) :
    opSepRob E = 0 := by
  apply le_antisymm
  · refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨le_refl 0, E, hE, ?_⟩
    simpa using hE.1
  · exact Real.sInf_nonneg (fun _ h => h.1)

/-- Sequential composition of a list of bipartite quantum operations (applied right-to-left,
`compList (E :: L) = E ∘ compList L`, `compList [] = id`). -/
def compList : List (OpMap A B) → OpMap A B
  | [] => LinearMap.id
  | E :: L => E.comp (compList L)

theorem isCPTP_compList : ∀ L : List (OpMap A B), (∀ E ∈ L, IsCPTP E) → IsCPTP (compList L)
  | [], _ => isSepCPTP_id.isCPTP
  | E :: L, h =>
    isCPTP_comp (isCPTP_compList L (fun F hF => h F (List.mem_cons_of_mem E hF)))
      (h E List.mem_cons_self)

variable [Nonempty A] [Nonempty B]

/-- **Convexity of operational global robustness `R_g`** on CPTP operations:
for `0 ≤ p ≤ 1` and `IsCPTP E₁, E₂`,
`R_g(p E₁ + (1 - p) E₂) ≤ p R_g(E₁) + (1 - p) R_g(E₂)`. -/
theorem opGlobalRob_convex {E₁ E₂ : OpMap A B} (h₁ : IsCPTP E₁) (h₂ : IsCPTP E₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    opGlobalRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) ≤
      p * opGlobalRob E₁ + (1 - p) * opGlobalRob E₂ := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hstep : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      ∀ t₂ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsCPTP F ∧ IsSepCP (E₂ + (t : ℂ) • F)},
        opGlobalRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) ≤ p * t₁ + (1 - p) * t₂ := by
    rintro t₁ ⟨ht₁, F₁, hF₁, hS₁⟩ t₂ ⟨ht₂, F₂, hF₂, hS₂⟩
    set t : ℝ := p * t₁ + (1 - p) * t₂
    have ht0 : 0 ≤ t := by positivity
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have hpt1 : p * t₁ = 0 := by nlinarith [mul_nonneg hp0 ht₁, mul_nonneg hq0 ht₂]
      have hqt2 : (1 - p) * t₂ = 0 := by nlinarith [mul_nonneg hp0 ht₁, mul_nonneg hq0 ht₂]
      have hsep1 : IsSepCP ((p : ℂ) • E₁) := by
        rcases mul_eq_zero.1 hpt1 with rfl | rfl
        · refine ⟨0, Fin.elim0, Fin.elim0, fun X => by simp⟩
        · simpa using isSepCP_smul_nonneg hp0 hS₁
      have hsep2 : IsSepCP (((1 - p : ℝ) : ℂ) • E₂) := by
        rcases mul_eq_zero.1 hqt2 with h1p | rfl
        · rw [h1p]; refine ⟨0, Fin.elim0, Fin.elim0, fun X => by simp⟩
        · simpa using isSepCP_smul_nonneg hq0 hS₂
      have hE_sep : IsSepCPTP ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) :=
        ⟨isSepCP_add hsep1 hsep2, isTP_convex (by ring) h₁.2 h₂.2⟩
      rw [opGlobalRob_eq_zero_of_isSepCPTP hE_sep]; exact ht0
    · let a₁ : ℝ := p * t₁ / t
      let a₂ : ℝ := (1 - p) * t₂ / t
      have ha₁ : 0 ≤ a₁ := by positivity
      have ha₂ : 0 ≤ a₂ := by positivity
      have ha_sum : a₁ + a₂ = 1 := by
        dsimp [a₁, a₂]; rw [← add_div, div_self ht_pos.ne']
      let F : OpMap A B := (a₁ : ℂ) • F₁ + (a₂ : ℂ) • F₂
      have hF : IsCPTP F := isCPTP_convex ha₁ ha₂ ha_sum hF₁ hF₂
      have heq : (p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂ + (t : ℂ) • F =
          (p : ℂ) • (E₁ + (t₁ : ℂ) • F₁) + ((1 - p : ℝ) : ℂ) • (E₂ + (t₂ : ℂ) • F₂) := by
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht_pos.ne'
        have hta1 : (t : ℂ) * (a₁ : ℂ) = (p : ℂ) * (t₁ : ℂ) := by
          have : t * a₁ = p * t₁ := by dsimp [a₁]; field_simp
          exact_mod_cast this
        have hta2 : (t : ℂ) * (a₂ : ℂ) = ((1 - p : ℝ) : ℂ) * (t₂ : ℂ) := by
          have : t * a₂ = (1 - p) * t₂ := by dsimp [a₂]; field_simp
          exact_mod_cast this
        ext X i j
        simp only [F, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination (F₁ X i j) * hta1 + (F₂ X i j) * hta2
      have hS : IsSepCP ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂ + (t : ℂ) • F) := by
        rw [heq]
        exact isSepCP_add (isSepCP_smul_nonneg hp0 hS₁) (isSepCP_smul_nonneg hq0 hS₂)
      exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, F, hF, hS⟩
  have h1_fixed : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      opGlobalRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) ≤ p * t₁ + (1 - p) * opGlobalRob E₂ := by
    intro t₁ ht₁
    rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
    · obtain ⟨t₂, ht₂⟩ := opGlobalRob_nonempty h₂
      have h := hstep t₁ ht₁ t₂ ht₂
      rw [← hq_zero] at h ⊢; linarith
    · have hle : (opGlobalRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) - p * t₁) / (1 - p) ≤
          opGlobalRob E₂ := by
        refine le_csInf (opGlobalRob_nonempty h₂) fun t₂ ht₂ => ?_
        rw [div_le_iff₀ hq_pos]
        linarith [hstep t₁ ht₁ t₂ ht₂]
      rwa [div_le_iff₀ hq_pos, sub_le_iff_le_add', mul_comm (opGlobalRob E₂)] at hle
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · obtain ⟨t₁, ht₁⟩ := opGlobalRob_nonempty h₁
    have h := h1_fixed t₁ ht₁
    rw [← hp_zero] at h ⊢; linarith
  · have hle : (opGlobalRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) -
        (1 - p) * opGlobalRob E₂) / p ≤ opGlobalRob E₁ := by
      refine le_csInf (opGlobalRob_nonempty h₁) fun t₁ ht₁ => ?_
      rw [div_le_iff₀ hp_pos]
      linarith [h1_fixed t₁ ht₁]
    rw [div_le_iff₀ hp_pos] at hle
    linarith

/-- **Convexity of operational separable robustness `R_s`** on CPTP operations:
for `0 ≤ p ≤ 1` and `IsCPTP E₁, E₂`,
`R_s(p E₁ + (1 - p) E₂) ≤ p R_s(E₁) + (1 - p) R_s(E₂)`. -/
theorem opSepRob_convex {E₁ E₂ : OpMap A B} (h₁ : IsCPTP E₁) (h₂ : IsCPTP E₂)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    opSepRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) ≤
      p * opSepRob E₁ + (1 - p) * opSepRob E₂ := by
  have hq0 : 0 ≤ 1 - p := sub_nonneg.2 hp1
  have hstep : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsSepCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      ∀ t₂ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsSepCPTP F ∧ IsSepCP (E₂ + (t : ℂ) • F)},
        opSepRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) ≤ p * t₁ + (1 - p) * t₂ := by
    rintro t₁ ⟨ht₁, F₁, hF₁, hS₁⟩ t₂ ⟨ht₂, F₂, hF₂, hS₂⟩
    set t : ℝ := p * t₁ + (1 - p) * t₂
    have ht0 : 0 ≤ t := by positivity
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have hpt1 : p * t₁ = 0 := by nlinarith [mul_nonneg hp0 ht₁, mul_nonneg hq0 ht₂]
      have hqt2 : (1 - p) * t₂ = 0 := by nlinarith [mul_nonneg hp0 ht₁, mul_nonneg hq0 ht₂]
      have hsep1 : IsSepCP ((p : ℂ) • E₁) := by
        rcases mul_eq_zero.1 hpt1 with rfl | rfl
        · refine ⟨0, Fin.elim0, Fin.elim0, fun X => by simp⟩
        · simpa using isSepCP_smul_nonneg hp0 hS₁
      have hsep2 : IsSepCP (((1 - p : ℝ) : ℂ) • E₂) := by
        rcases mul_eq_zero.1 hqt2 with h1p | rfl
        · rw [h1p]; refine ⟨0, Fin.elim0, Fin.elim0, fun X => by simp⟩
        · simpa using isSepCP_smul_nonneg hq0 hS₂
      have hE_sep : IsSepCPTP ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) :=
        ⟨isSepCP_add hsep1 hsep2, isTP_convex (by ring) h₁.2 h₂.2⟩
      rw [opSepRob_eq_zero_of_isSepCPTP hE_sep]; exact ht0
    · let a₁ : ℝ := p * t₁ / t
      let a₂ : ℝ := (1 - p) * t₂ / t
      have ha₁ : 0 ≤ a₁ := by positivity
      have ha₂ : 0 ≤ a₂ := by positivity
      have ha_sum : a₁ + a₂ = 1 := by
        dsimp [a₁, a₂]; rw [← add_div, div_self ht_pos.ne']
      let F : OpMap A B := (a₁ : ℂ) • F₁ + (a₂ : ℂ) • F₂
      have hF : IsSepCPTP F := isSepCPTP_convex ha₁ ha₂ ha_sum hF₁ hF₂
      have heq : (p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂ + (t : ℂ) • F =
          (p : ℂ) • (E₁ + (t₁ : ℂ) • F₁) + ((1 - p : ℝ) : ℂ) • (E₂ + (t₂ : ℂ) • F₂) := by
        have hta1 : (t : ℂ) * (a₁ : ℂ) = (p : ℂ) * (t₁ : ℂ) := by
          have : t * a₁ = p * t₁ := by dsimp [a₁]; field_simp
          exact_mod_cast this
        have hta2 : (t : ℂ) * (a₂ : ℂ) = ((1 - p : ℝ) : ℂ) * (t₂ : ℂ) := by
          have : t * a₂ = (1 - p) * t₂ := by dsimp [a₂]; field_simp
          exact_mod_cast this
        ext X i j
        simp only [F, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul]
        linear_combination (F₁ X i j) * hta1 + (F₂ X i j) * hta2
      have hS : IsSepCP ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂ + (t : ℂ) • F) := by
        rw [heq]
        exact isSepCP_add (isSepCP_smul_nonneg hp0 hS₁) (isSepCP_smul_nonneg hq0 hS₂)
      exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, F, hF, hS⟩
  have h1_fixed : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsSepCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      opSepRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) ≤ p * t₁ + (1 - p) * opSepRob E₂ := by
    intro t₁ ht₁
    rcases eq_or_lt_of_le hq0 with hq_zero | hq_pos
    · obtain ⟨t₂, ht₂⟩ := opSepRob_nonempty h₂
      have h := hstep t₁ ht₁ t₂ ht₂
      rw [← hq_zero] at h ⊢; linarith
    · have hle : (opSepRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) - p * t₁) / (1 - p) ≤
          opSepRob E₂ := by
        refine le_csInf (opSepRob_nonempty h₂) fun t₂ ht₂ => ?_
        rw [div_le_iff₀ hq_pos]
        linarith [hstep t₁ ht₁ t₂ ht₂]
      rwa [div_le_iff₀ hq_pos, sub_le_iff_le_add', mul_comm (opSepRob E₂)] at hle
  rcases eq_or_lt_of_le hp0 with hp_zero | hp_pos
  · obtain ⟨t₁, ht₁⟩ := opSepRob_nonempty h₁
    have h := h1_fixed t₁ ht₁
    rw [← hp_zero] at h ⊢; linarith
  · have hle : (opSepRob ((p : ℂ) • E₁ + ((1 - p : ℝ) : ℂ) • E₂) -
        (1 - p) * opSepRob E₂) / p ≤ opSepRob E₁ := by
      refine le_csInf (opSepRob_nonempty h₁) fun t₁ ht₁ => ?_
      rw [div_le_iff₀ hp_pos]
      linarith [h1_fixed t₁ ht₁]
    rw [div_le_iff₀ hp_pos] at hle
    linarith

/-- **Separable-CPTP data-processing monotonicity of `R_g`**:
for any `IsCPTP E` and any separable CPTP pre- and post-processing `S₁, S₂`,
`R_g(S₂ ∘ E ∘ S₁) ≤ R_g(E)`. -/
theorem opGlobalRob_comp_sep_le {E S₁ S₂ : OpMap A B} (hE : IsCPTP E)
    (hS₁ : IsSepCPTP S₁) (hS₂ : IsSepCPTP S₂) :
    opGlobalRob (S₂.comp (E.comp S₁)) ≤ opGlobalRob E := by
  refine le_csInf (opGlobalRob_nonempty hE) ?_
  rintro t ⟨ht0, F, hF, hSep⟩
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, S₂.comp (F.comp S₁),
    isCPTP_comp (isCPTP_comp hS₁.isCPTP hF) hS₂.isCPTP, ?_⟩
  have heq : S₂.comp (E.comp S₁) + (t : ℂ) • S₂.comp (F.comp S₁) =
      S₂.comp ((E + (t : ℂ) • F).comp S₁) := by
    ext X i j; simp [map_add]
  rw [heq]
  exact isSepCP_comp (isSepCP_comp hS₁.1 hSep) hS₂.1

/-- **Separable-CPTP data-processing monotonicity of `R_s`**:
for any `IsCPTP E` and any separable CPTP pre- and post-processing `S₁, S₂`,
`R_s(S₂ ∘ E ∘ S₁) ≤ R_s(E)`. -/
theorem opSepRob_comp_sep_le {E S₁ S₂ : OpMap A B} (hE : IsCPTP E)
    (hS₁ : IsSepCPTP S₁) (hS₂ : IsSepCPTP S₂) :
    opSepRob (S₂.comp (E.comp S₁)) ≤ opSepRob E := by
  refine le_csInf (opSepRob_nonempty hE) ?_
  rintro t ⟨ht0, F, hF, hSep⟩
  refine csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, S₂.comp (F.comp S₁),
    isSepCPTP_comp (isSepCPTP_comp hS₁ hF) hS₂, ?_⟩
  have heq : S₂.comp (E.comp S₁) + (t : ℂ) • S₂.comp (F.comp S₁) =
      S₂.comp ((E + (t : ℂ) • F).comp S₁) := by
    ext X i j; simp [map_add]
  rw [heq]
  exact isSepCP_comp (isSepCP_comp hS₁.1 hSep) hS₂.1

/-- **Serial composition submultiplicativity of operational global robustness `R_g`**:
for every pair of CPTP operations `E₁, E₂ : OpMap A B`,
`1 + R_g(E₂ ∘ E₁) ≤ (1 + R_g(E₁)) * (1 + R_g(E₂))`. -/
theorem one_add_opGlobalRob_comp_le {E₁ E₂ : OpMap A B} (h₁ : IsCPTP E₁) (h₂ : IsCPTP E₂) :
    1 + opGlobalRob (E₂.comp E₁) ≤ (1 + opGlobalRob E₁) * (1 + opGlobalRob E₂) := by
  have hstep : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      ∀ t₂ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsCPTP F ∧ IsSepCP (E₂ + (t : ℂ) • F)},
        1 + opGlobalRob (E₂.comp E₁) ≤ (1 + t₁) * (1 + t₂) := by
    rintro t₁ ⟨ht₁, F₁, hF₁, hS₁⟩ t₂ ⟨ht₂, F₂, hF₂, hS₂⟩
    set t : ℝ := t₁ + t₂ + t₁ * t₂
    have ht0 : 0 ≤ t := by positivity
    suffices hle : opGlobalRob (E₂.comp E₁) ≤ t by dsimp [t] at hle; linarith
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have ht10 : t₁ = 0 := by nlinarith
      have ht20 : t₂ = 0 := by nlinarith
      subst ht10; subst ht20
      have hS1' : IsSepCP E₁ := by simpa using hS₁
      have hS2' : IsSepCP E₂ := by simpa using hS₂
      rw [opGlobalRob_eq_zero_of_isSepCPTP ⟨isSepCP_comp hS1' hS2', isTP_comp h₁.2 h₂.2⟩]
      exact ht0
    · let G : OpMap A B :=
        (t : ℂ)⁻¹ • ((t₁ : ℂ) • (E₂.comp F₁) + (t₂ : ℂ) • (F₂.comp E₁) +
          ((t₁ * t₂ : ℝ) : ℂ) • (F₂.comp F₁))
      have hG_cp : IsCP G := by
        have h12 : IsCP ((t₁ : ℂ) • (E₂.comp F₁) + (t₂ : ℂ) • (F₂.comp E₁)) :=
          isCP_add (isCP_smul_nonneg ht₁ (isCP_comp hF₁.1 h₂.1))
            (isCP_smul_nonneg ht₂ (isCP_comp h₁.1 hF₂.1))
        have h3 : IsCP (((t₁ * t₂ : ℝ) : ℂ) • (F₂.comp F₁)) :=
          isCP_smul_nonneg (mul_nonneg ht₁ ht₂) (isCP_comp hF₁.1 hF₂.1)
        have hsum : IsCP ((t₁ : ℂ) • (E₂.comp F₁) + (t₂ : ℂ) • (F₂.comp E₁) +
            ((t₁ * t₂ : ℝ) : ℂ) • (F₂.comp F₁)) := isCP_add h12 h3
        have hinv : ((t⁻¹ : ℝ) : ℂ) = (t : ℂ)⁻¹ := by simp
        change IsCP ((t : ℂ)⁻¹ • _)
        rw [← hinv]
        exact isCP_smul_nonneg (inv_nonneg.2 ht0) hsum
      have hG_tp : IsTP G := by
        intro X
        simp only [G, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.comp_apply,
          trace_smul, trace_add, smul_eq_mul]
        rw [h₂.2 (F₁ X), hF₁.2 X, hF₂.2 (E₁ X), h₁.2 X, hF₂.2 (F₁ X), hF₁.2 X]
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht_pos.ne'
        have ht_eq : (t₁ : ℂ) + (t₂ : ℂ) + ((t₁ * t₂ : ℝ) : ℂ) = (t : ℂ) := by
          simp [t, Complex.ofReal_mul]
        calc (t : ℂ)⁻¹ * ((t₁ : ℂ) * X.trace + (t₂ : ℂ) * X.trace +
                ((t₁ * t₂ : ℝ) : ℂ) * X.trace)
            = ((t : ℂ)⁻¹ * ((t₁ : ℂ) + (t₂ : ℂ) + ((t₁ * t₂ : ℝ) : ℂ))) * X.trace := by ring
          _ = X.trace := by rw [ht_eq, inv_mul_cancel₀ ht_ne, one_mul]
      have heq : E₂.comp E₁ + (t : ℂ) • G = (E₂ + (t₂ : ℂ) • F₂).comp (E₁ + (t₁ : ℂ) • F₁) := by
        have ht_ne : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 ht_pos.ne'
        ext X i j
        simp only [G, LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_add,
          map_smul, smul_smul, mul_inv_cancel₀ ht_ne, one_smul, Matrix.add_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        ring
      have hSep : IsSepCP (E₂.comp E₁ + (t : ℂ) • G) := by
        rw [heq]; exact isSepCP_comp hS₁ hS₂
      exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, G, ⟨hG_cp, hG_tp⟩, hSep⟩
  have h1_fixed : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      1 + opGlobalRob (E₂.comp E₁) ≤ (1 + t₁) * (1 + opGlobalRob E₂) := by
    intro t₁ ht₁
    have h1t1 : 0 < 1 + t₁ := by linarith [ht₁.1]
    have hle : (1 + opGlobalRob (E₂.comp E₁)) / (1 + t₁) - 1 ≤ opGlobalRob E₂ := by
      refine le_csInf (opGlobalRob_nonempty h₂) fun t₂ ht₂ => ?_
      rw [sub_le_iff_le_add', div_le_iff₀ h1t1]
      linarith [hstep t₁ ht₁ t₂ ht₂]
    have h2 : (1 + opGlobalRob (E₂.comp E₁)) / (1 + t₁) ≤ 1 + opGlobalRob E₂ := by linarith
    rwa [div_le_iff₀ h1t1, mul_comm] at h2
  have h1g2 : 0 < 1 + opGlobalRob E₂ := by
    have : 0 ≤ opGlobalRob E₂ := Real.sInf_nonneg (fun _ h => h.1)
    linarith
  have hle : (1 + opGlobalRob (E₂.comp E₁)) / (1 + opGlobalRob E₂) - 1 ≤ opGlobalRob E₁ := by
    refine le_csInf (opGlobalRob_nonempty h₁) fun t₁ ht₁ => ?_
    rw [sub_le_iff_le_add', div_le_iff₀ h1g2]
    linarith [h1_fixed t₁ ht₁]
  have h2 : (1 + opGlobalRob (E₂.comp E₁)) / (1 + opGlobalRob E₂) ≤ 1 + opGlobalRob E₁ := by
    linarith
  rwa [div_le_iff₀ h1g2] at h2

/-- **Serial composition submultiplicativity of operational separable robustness `R_s`**
(arXiv:quant-ph/0301108, §V.B): for every pair of CPTP operations `E₁, E₂ : OpMap A B`,
`1 + 2 * R_s(E₂ ∘ E₁) ≤ (1 + 2 * R_s(E₁)) * (1 + 2 * R_s(E₂))`. -/
theorem one_add_two_mul_opSepRob_comp_le {E₁ E₂ : OpMap A B} (h₁ : IsCPTP E₁) (h₂ : IsCPTP E₂) :
    1 + 2 * opSepRob (E₂.comp E₁) ≤ (1 + 2 * opSepRob E₁) * (1 + 2 * opSepRob E₂) := by
  have hstep : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsSepCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      ∀ t₂ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsSepCPTP F ∧ IsSepCP (E₂ + (t : ℂ) • F)},
        1 + 2 * opSepRob (E₂.comp E₁) ≤ (1 + 2 * t₁) * (1 + 2 * t₂) := by
    rintro t₁ ⟨ht₁, F₁, hF₁, hS₁⟩ t₂ ⟨ht₂, F₂, hF₂, hS₂⟩
    set t : ℝ := t₁ + t₂ + 2 * t₁ * t₂
    have ht0 : 0 ≤ t := by positivity
    suffices hle : opSepRob (E₂.comp E₁) ≤ t by dsimp [t] at hle; linarith
    rcases eq_or_lt_of_le ht0 with ht_zero | ht_pos
    · have ht10 : t₁ = 0 := by nlinarith
      have ht20 : t₂ = 0 := by nlinarith
      subst ht10; subst ht20
      have hS1' : IsSepCP E₁ := by simpa using hS₁
      have hS2' : IsSepCP E₂ := by simpa using hS₂
      rw [opSepRob_eq_zero_of_isSepCPTP ⟨isSepCP_comp hS1' hS2', isTP_comp h₁.2 h₂.2⟩]
      exact ht0
    · have h1t1_pos : 0 < 1 + t₁ := by linarith
      have h1t2_pos : 0 < 1 + t₂ := by linarith
      let S₁ : OpMap A B := ((1 + t₁ : ℝ) : ℂ)⁻¹ • (E₁ + (t₁ : ℂ) • F₁)
      let S₂ : OpMap A B := ((1 + t₂ : ℝ) : ℂ)⁻¹ • (E₂ + (t₂ : ℂ) • F₂)
      have hS1_sep : IsSepCP S₁ := by
        have hinv : (((1 + t₁)⁻¹ : ℝ) : ℂ) = ((1 + t₁ : ℝ) : ℂ)⁻¹ := by simp
        change IsSepCP (((1 + t₁ : ℝ) : ℂ)⁻¹ • _)
        rw [← hinv]; exact isSepCP_smul_nonneg (inv_nonneg.2 h1t1_pos.le) hS₁
      have hS2_sep : IsSepCP S₂ := by
        have hinv : (((1 + t₂)⁻¹ : ℝ) : ℂ) = ((1 + t₂ : ℝ) : ℂ)⁻¹ := by simp
        change IsSepCP (((1 + t₂ : ℝ) : ℂ)⁻¹ • _)
        rw [← hinv]; exact isSepCP_smul_nonneg (inv_nonneg.2 h1t2_pos.le) hS₂
      have hS1_tp : IsTP S₁ := by
        intro X
        simp only [S₁, LinearMap.smul_apply, LinearMap.add_apply, trace_smul, trace_add,
          smul_eq_mul]
        rw [h₁.2 X, hF₁.2 X]
        have hne : ((1 + t₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1t1_pos.ne'
        calc ((1 + t₁ : ℝ) : ℂ)⁻¹ * (X.trace + (t₁ : ℂ) * X.trace)
            = (((1 + t₁ : ℝ) : ℂ)⁻¹ * ((1 + t₁ : ℝ) : ℂ)) * X.trace := by push_cast; ring
          _ = X.trace := by rw [inv_mul_cancel₀ hne, one_mul]
      have hS2_tp : IsTP S₂ := by
        intro X
        simp only [S₂, LinearMap.smul_apply, LinearMap.add_apply, trace_smul, trace_add,
          smul_eq_mul]
        rw [h₂.2 X, hF₂.2 X]
        have hne : ((1 + t₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1t2_pos.ne'
        calc ((1 + t₂ : ℝ) : ℂ)⁻¹ * (X.trace + (t₂ : ℂ) * X.trace)
            = (((1 + t₂ : ℝ) : ℂ)⁻¹ * ((1 + t₂ : ℝ) : ℂ)) * X.trace := by push_cast; ring
          _ = X.trace := by rw [inv_mul_cancel₀ hne, one_mul]
      let a₁ : ℝ := t₁ * (1 + t₂) / t
      let a₂ : ℝ := (1 + t₁) * t₂ / t
      have ha₁ : 0 ≤ a₁ := by positivity
      have ha₂ : 0 ≤ a₂ := by positivity
      have ha_sum : a₁ + a₂ = 1 := by
        have hnum : t₁ * (1 + t₂) + (1 + t₁) * t₂ = t := by dsimp [t]; ring
        dsimp [a₁, a₂]; rw [← add_div, hnum, div_self ht_pos.ne']
      let G : OpMap A B := (a₁ : ℂ) • (S₂.comp F₁) + (a₂ : ℂ) • (F₂.comp S₁)
      have hG : IsSepCPTP G :=
        isSepCPTP_convex ha₁ ha₂ ha_sum (isSepCPTP_comp hF₁ ⟨hS2_sep, hS2_tp⟩)
          (isSepCPTP_comp ⟨hS1_sep, hS1_tp⟩ hF₂)
      have heq : E₂.comp E₁ + (t : ℂ) • G =
          (((1 + t₁) * (1 + t₂) : ℝ) : ℂ) • (S₂.comp S₁) +
            ((t₁ * t₂ : ℝ) : ℂ) • (F₂.comp F₁) := by
        have h1ne : ((1 + t₁ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1t1_pos.ne'
        have h2ne : ((1 + t₂ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1t2_pos.ne'
        have hE1_eq : E₁ = ((1 + t₁ : ℝ) : ℂ) • S₁ - (t₁ : ℂ) • F₁ := by
          ext X i j
          simp only [S₁, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
            smul_smul, mul_inv_cancel₀ h1ne, one_smul, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        have hE2_eq : E₂ = ((1 + t₂ : ℝ) : ℂ) • S₂ - (t₂ : ℂ) • F₂ := by
          ext X i j
          simp only [S₂, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.add_apply,
            smul_smul, mul_inv_cancel₀ h2ne, one_smul, Matrix.sub_apply, Matrix.add_apply,
            Matrix.smul_apply, smul_eq_mul]
          ring
        have hta1 : (t : ℂ) * (a₁ : ℂ) = (t₁ : ℂ) * ((1 + t₂ : ℝ) : ℂ) := by
          have : t * a₁ = t₁ * (1 + t₂) := by dsimp [a₁]; field_simp
          exact_mod_cast this
        have hta2 : (t : ℂ) * (a₂ : ℂ) = ((1 + t₁ : ℝ) : ℂ) * (t₂ : ℂ) := by
          have : t * a₂ = (1 + t₁) * t₂ := by dsimp [a₂]; field_simp
          exact_mod_cast this
        rw [hE1_eq, hE2_eq]
        ext X i j
        simp only [G, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply,
          LinearMap.comp_apply, map_sub, map_smul, Matrix.add_apply, Matrix.sub_apply,
          Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul]
        linear_combination (S₂ (F₁ X) i j) * hta1 + (F₂ (S₁ X) i j) * hta2
      have hSep : IsSepCP (E₂.comp E₁ + (t : ℂ) • G) := by
        rw [heq]
        exact isSepCP_add
          (isSepCP_smul_nonneg (mul_nonneg h1t1_pos.le h1t2_pos.le) (isSepCP_comp hS1_sep hS2_sep))
          (isSepCP_smul_nonneg (mul_nonneg ht₁ ht₂) (isSepCP_comp hF₁.1 hF₂.1))
      exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, G, hG, hSep⟩
  have h1_fixed : ∀ t₁ ∈ {t : ℝ | 0 ≤ t ∧ ∃ F, IsSepCPTP F ∧ IsSepCP (E₁ + (t : ℂ) • F)},
      1 + 2 * opSepRob (E₂.comp E₁) ≤ (1 + 2 * t₁) * (1 + 2 * opSepRob E₂) := by
    intro t₁ ht₁
    have h1t1 : 0 < 1 + 2 * t₁ := by linarith [ht₁.1]
    have hle : ((1 + 2 * opSepRob (E₂.comp E₁)) / (1 + 2 * t₁) - 1) / 2 ≤ opSepRob E₂ := by
      refine le_csInf (opSepRob_nonempty h₂) fun t₂ ht₂ => ?_
      have h2 : (1 + 2 * opSepRob (E₂.comp E₁)) / (1 + 2 * t₁) ≤ 1 + 2 * t₂ := by
        rw [div_le_iff₀ h1t1]; linarith [hstep t₁ ht₁ t₂ ht₂]
      linarith
    have h2 : (1 + 2 * opSepRob (E₂.comp E₁)) / (1 + 2 * t₁) ≤ 1 + 2 * opSepRob E₂ := by linarith
    rw [div_le_iff₀ h1t1] at h2; linarith
  have h1s2 : 0 < 1 + 2 * opSepRob E₂ := by
    have : 0 ≤ opSepRob E₂ := Real.sInf_nonneg (fun _ h => h.1)
    linarith
  have hle : ((1 + 2 * opSepRob (E₂.comp E₁)) / (1 + 2 * opSepRob E₂) - 1) / 2 ≤ opSepRob E₁ := by
    refine le_csInf (opSepRob_nonempty h₁) fun t₁ ht₁ => ?_
    have h2 : (1 + 2 * opSepRob (E₂.comp E₁)) / (1 + 2 * opSepRob E₂) ≤ 1 + 2 * t₁ := by
      rw [div_le_iff₀ h1s2]; linarith [h1_fixed t₁ ht₁]
    linarith
  have h2 : (1 + 2 * opSepRob (E₂.comp E₁)) / (1 + 2 * opSepRob E₂) ≤ 1 + 2 * opSepRob E₁ := by
    linarith
  rwa [div_le_iff₀ h1s2] at h2

/-- **Multi-gate circuit simulation bound for `R_g`**:
for any sequence `L` of bipartite CPTP quantum operations (in particular any circuit of nonlocal
unitary gates), `1 + R_g(compList L) ≤ ∏_{E ∈ L} (1 + R_g(E))`. -/
theorem one_add_opGlobalRob_compList_le :
    ∀ L : List (OpMap A B), (∀ E ∈ L, IsCPTP E) →
      1 + opGlobalRob (compList L) ≤ (L.map (fun E => 1 + opGlobalRob E)).prod
  | [], _ => by
    simp only [compList, List.map_nil, List.prod_nil, opGlobalRob_eq_zero_of_isSepCPTP isSepCPTP_id,
      add_zero, le_refl]
  | E :: L, h => by
    have hE : IsCPTP E := h E List.mem_cons_self
    have hL : ∀ F ∈ L, IsCPTP F := fun F hF => h F (List.mem_cons_of_mem E hF)
    have hIH := one_add_opGlobalRob_compList_le L hL
    have hcomp := one_add_opGlobalRob_comp_le (isCPTP_compList L hL) hE
    have h1E : 0 ≤ 1 + opGlobalRob E := by
      have : 0 ≤ opGlobalRob E := Real.sInf_nonneg (fun _ h => h.1)
      linarith
    simp only [compList, List.map_cons, List.prod_cons]
    calc 1 + opGlobalRob (E.comp (compList L))
        ≤ (1 + opGlobalRob (compList L)) * (1 + opGlobalRob E) := hcomp
      _ = (1 + opGlobalRob E) * (1 + opGlobalRob (compList L)) := mul_comm _ _
      _ ≤ (1 + opGlobalRob E) * (L.map (fun F => 1 + opGlobalRob F)).prod :=
          mul_le_mul_of_nonneg_left hIH h1E

/-- **Multi-gate circuit simulation bound for `R_s`**:
for any sequence `L` of bipartite CPTP quantum operations,
`1 + 2 * R_s(compList L) ≤ ∏_{E ∈ L} (1 + 2 * R_s(E))`. -/
theorem one_add_two_mul_opSepRob_compList_le :
    ∀ L : List (OpMap A B), (∀ E ∈ L, IsCPTP E) →
      1 + 2 * opSepRob (compList L) ≤ (L.map (fun E => 1 + 2 * opSepRob E)).prod
  | [], _ => by
    simp only [compList, List.map_nil, List.prod_nil, opSepRob_eq_zero_of_isSepCPTP isSepCPTP_id,
      mul_zero, add_zero, le_refl]
  | E :: L, h => by
    have hE : IsCPTP E := h E List.mem_cons_self
    have hL : ∀ F ∈ L, IsCPTP F := fun F hF => h F (List.mem_cons_of_mem E hF)
    have hIH := one_add_two_mul_opSepRob_compList_le L hL
    have hcomp := one_add_two_mul_opSepRob_comp_le (isCPTP_compList L hL) hE
    have h1E : 0 ≤ 1 + 2 * opSepRob E := by
      have : 0 ≤ opSepRob E := Real.sInf_nonneg (fun _ h => h.1)
      linarith
    simp only [compList, List.map_cons, List.prod_cons]
    calc 1 + 2 * opSepRob (E.comp (compList L))
        ≤ (1 + 2 * opSepRob (compList L)) * (1 + 2 * opSepRob E) := hcomp
      _ = (1 + 2 * opSepRob E) * (1 + 2 * opSepRob (compList L)) := mul_comm _ _
      _ ≤ (1 + 2 * opSepRob E) * (L.map (fun F => 1 + 2 * opSepRob F)).prod :=
          mul_le_mul_of_nonneg_left hIH h1E

omit [Nonempty A] [Nonempty B] in
/-- **Adversarial noise threshold converse for `R_g`**: for every `IsCPTP E`, every CPTP noise
channel `F`, and every noise rate `0 ≤ p < R_g(E) / (1 + R_g(E))`, the noisy mixture
`(1 - p) • E + p • F` is **not** separable. -/
theorem not_isSepCP_convex_of_lt_opGlobalRob {E F : OpMap A B} (hF : IsCPTP F)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < opGlobalRob E / (1 + opGlobalRob E)) :
    ¬ IsSepCP (((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F) := by
  intro hSep
  have hrg0 : 0 ≤ opGlobalRob E := Real.sInf_nonneg (fun _ h => h.1)
  have h1rg : 0 < 1 + opGlobalRob E := by linarith
  have hlt1 : opGlobalRob E / (1 + opGlobalRob E) < 1 := (div_lt_one h1rg).2 (by linarith)
  have hp1 : p < 1 := hp.trans hlt1
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  let t : ℝ := p / (1 - p)
  have ht0 : 0 ≤ t := div_nonneg hp0 h1mp.le
  have heq : E + (t : ℂ) • F =
      (((1 - p)⁻¹ : ℝ) : ℂ) • (((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F) := by
    have h1ne : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1mp.ne'
    have hpt : ((1 - p)⁻¹ : ℝ) * p = t := by dsimp [t]; ring
    have hptc : (((1 - p)⁻¹ : ℝ) : ℂ) * (p : ℂ) = (t : ℂ) := by exact_mod_cast hpt
    ext X i j
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_inv]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h1ne, one_mul, ← mul_assoc, ← Complex.ofReal_inv,
      hptc]
  have hSep' : IsSepCP (E + (t : ℂ) • F) := by
    rw [heq]; exact isSepCP_smul_nonneg (inv_nonneg.2 h1mp.le) hSep
  have hle : opGlobalRob E ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, F, hF, hSep'⟩
  have hmul : opGlobalRob E * (1 - p) ≤ p := (le_div_iff₀ h1mp).1 hle
  have hp_gt : p * (1 + opGlobalRob E) < opGlobalRob E := (lt_div_iff₀ h1rg).1 hp
  linarith

omit [Nonempty A] [Nonempty B] in
/-- **Adversarial noise threshold converse for `R_s`**: for every `IsCPTP E`, every separable CPTP
noise channel `F`, and every noise rate `0 ≤ p < R_s(E) / (1 + R_s(E))`, the noisy mixture
`(1 - p) • E + p • F` is **not** separable. -/
theorem not_isSepCP_convex_of_lt_opSepRob {E F : OpMap A B} (hF : IsSepCPTP F)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < opSepRob E / (1 + opSepRob E)) :
    ¬ IsSepCP (((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F) := by
  intro hSep
  have hrs0 : 0 ≤ opSepRob E := Real.sInf_nonneg (fun _ h => h.1)
  have h1rs : 0 < 1 + opSepRob E := by linarith
  have hlt1 : opSepRob E / (1 + opSepRob E) < 1 := (div_lt_one h1rs).2 (by linarith)
  have hp1 : p < 1 := hp.trans hlt1
  have h1mp : 0 < 1 - p := sub_pos.2 hp1
  let t : ℝ := p / (1 - p)
  have ht0 : 0 ≤ t := div_nonneg hp0 h1mp.le
  have heq : E + (t : ℂ) • F =
      (((1 - p)⁻¹ : ℝ) : ℂ) • (((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F) := by
    have h1ne : ((1 - p : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 h1mp.ne'
    have hpt : ((1 - p)⁻¹ : ℝ) * p = t := by dsimp [t]; ring
    have hptc : (((1 - p)⁻¹ : ℝ) : ℂ) * (p : ℂ) = (t : ℂ) := by exact_mod_cast hpt
    ext X i j
    simp only [LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_inv]
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h1ne, one_mul, ← mul_assoc, ← Complex.ofReal_inv,
      hptc]
  have hSep' : IsSepCP (E + (t : ℂ) • F) := by
    rw [heq]; exact isSepCP_smul_nonneg (inv_nonneg.2 h1mp.le) hSep
  have hle : opSepRob E ≤ t := csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, F, hF, hSep'⟩
  have hmul : opSepRob E * (1 - p) ≤ p := (le_div_iff₀ h1mp).1 hle
  have hp_gt : p * (1 + opSepRob E) < opSepRob E := (lt_div_iff₀ h1rs).1 hp
  linarith

/-- **Adversarial noise threshold achievability for `R_g`**: for every `IsCPTP E` and every noise
rate `p` with `R_g(E) / (1 + R_g(E)) < p ≤ 1`, there exists a CPTP noise channel `F` such that
`(1 - p) • E + p • F` is separable CPTP. -/
theorem exists_cptp_isSepCPTP_convex_of_gt_opGlobalRob {E : OpMap A B} (hE : IsCPTP E)
    {p : ℝ} (hp : opGlobalRob E / (1 + opGlobalRob E) < p) (hp1 : p ≤ 1) :
    ∃ F : OpMap A B, IsCPTP F ∧ IsSepCPTP (((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F) := by
  have hrg0 : 0 ≤ opGlobalRob E := Real.sInf_nonneg (fun _ h => h.1)
  have h1rg : 0 < 1 + opGlobalRob E := by linarith
  have hp_pos : 0 < p := lt_of_le_of_lt (div_nonneg hrg0 h1rg.le) hp
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · refine ⟨LinearMap.id, isSepCPTP_id.isCPTP, ?_⟩
    simpa using (isSepCPTP_id (A := A) (B := B))
  · have h1mp : 0 < 1 - p := sub_pos.2 hp_lt1
    have hlt_t : opGlobalRob E < p / (1 - p) := by
      rw [lt_div_iff₀ h1mp]
      have h1 : opGlobalRob E < p * (1 + opGlobalRob E) := (div_lt_iff₀ h1rg).1 hp
      linarith
    obtain ⟨t, ⟨ht0, F₀, hF₀, hSep₀⟩, ht_lt⟩ :=
      exists_lt_of_csInf_lt (opGlobalRob_nonempty hE) hlt_t
    have hpt : (1 - p) * t < p := by rw [mul_comm]; exact (lt_div_iff₀ h1mp).1 ht_lt
    let a : ℝ := (1 - p) * t / p
    let b : ℝ := (p - (1 - p) * t) / p
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hp_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, add_sub_cancel, div_self hp_pos.ne']
    let F : OpMap A B := (a : ℂ) • F₀ + (b : ℂ) • (LinearMap.id : OpMap A B)
    have hF : IsCPTP F := isCPTP_convex ha0 hb0 hab hF₀ isSepCPTP_id.isCPTP
    have heq : ((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F =
        ((1 - p : ℝ) : ℂ) • (E + (t : ℂ) • F₀) +
          ((p - (1 - p) * t : ℝ) : ℂ) • (LinearMap.id : OpMap A B) := by
      have hpa : (p : ℂ) * (a : ℂ) = ((1 - p : ℝ) : ℂ) * (t : ℂ) := by
        have : p * a = (1 - p) * t := by dsimp [a]; field_simp
        exact_mod_cast this
      have hpb : (p : ℂ) * (b : ℂ) = ((p - (1 - p) * t : ℝ) : ℂ) := by
        have : p * b = p - (1 - p) * t := by dsimp [b]; field_simp
        exact_mod_cast this
      ext X i j
      simp only [F, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination (F₀ X i j) * hpa + (X i j) * hpb
    refine ⟨F, hF, ?_, isTP_convex (by ring) hE.2 hF.2⟩
    rw [heq]
    exact isSepCP_add (isSepCP_smul_nonneg h1mp.le hSep₀)
      (isSepCP_smul_nonneg (by linarith) isSepCPTP_id.1)

/-- **Adversarial noise threshold achievability for `R_s`**: for every `IsCPTP E` and every noise
rate `p` with `R_s(E) / (1 + R_s(E)) < p ≤ 1`, there exists a separable CPTP noise channel `F`
such that `(1 - p) • E + p • F` is separable CPTP. -/
theorem exists_sepCPTP_isSepCPTP_convex_of_gt_opSepRob {E : OpMap A B} (hE : IsCPTP E)
    {p : ℝ} (hp : opSepRob E / (1 + opSepRob E) < p) (hp1 : p ≤ 1) :
    ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCPTP (((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F) := by
  have hrs0 : 0 ≤ opSepRob E := Real.sInf_nonneg (fun _ h => h.1)
  have h1rs : 0 < 1 + opSepRob E := by linarith
  have hp_pos : 0 < p := lt_of_le_of_lt (div_nonneg hrs0 h1rs.le) hp
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · refine ⟨LinearMap.id, isSepCPTP_id, ?_⟩
    simpa using (isSepCPTP_id (A := A) (B := B))
  · have h1mp : 0 < 1 - p := sub_pos.2 hp_lt1
    have hlt_t : opSepRob E < p / (1 - p) := by
      rw [lt_div_iff₀ h1mp]
      have h1 : opSepRob E < p * (1 + opSepRob E) := (div_lt_iff₀ h1rs).1 hp
      linarith
    obtain ⟨t, ⟨ht0, F₀, hF₀, hSep₀⟩, ht_lt⟩ := exists_lt_of_csInf_lt (opSepRob_nonempty hE) hlt_t
    have hpt : (1 - p) * t < p := by rw [mul_comm]; exact (lt_div_iff₀ h1mp).1 ht_lt
    let a : ℝ := (1 - p) * t / p
    let b : ℝ := (p - (1 - p) * t) / p
    have ha0 : 0 ≤ a := by positivity
    have hb0 : 0 ≤ b := div_nonneg (by linarith) hp_pos.le
    have hab : a + b = 1 := by
      dsimp [a, b]; rw [← add_div, add_sub_cancel, div_self hp_pos.ne']
    let F : OpMap A B := (a : ℂ) • F₀ + (b : ℂ) • (LinearMap.id : OpMap A B)
    have hF : IsSepCPTP F := isSepCPTP_convex ha0 hb0 hab hF₀ isSepCPTP_id
    have heq : ((1 - p : ℝ) : ℂ) • E + (p : ℂ) • F =
        ((1 - p : ℝ) : ℂ) • (E + (t : ℂ) • F₀) +
          ((p - (1 - p) * t : ℝ) : ℂ) • (LinearMap.id : OpMap A B) := by
      have hpa : (p : ℂ) * (a : ℂ) = ((1 - p : ℝ) : ℂ) * (t : ℂ) := by
        have : p * a = (1 - p) * t := by dsimp [a]; field_simp
        exact_mod_cast this
      have hpb : (p : ℂ) * (b : ℂ) = ((p - (1 - p) * t : ℝ) : ℂ) := by
        have : p * b = p - (1 - p) * t := by dsimp [b]; field_simp
        exact_mod_cast this
      ext X i j
      simp only [F, LinearMap.add_apply, LinearMap.smul_apply, Matrix.add_apply,
        Matrix.smul_apply, smul_eq_mul]
      linear_combination (F₀ X i j) * hpa + (X i j) * hpb
    refine ⟨F, hF, ?_, isTP_convex (by ring) hE.2 hF.2⟩
    rw [heq]
    exact isSepCP_add (isSepCP_smul_nonneg h1mp.le hSep₀)
      (isSepCP_smul_nonneg (by linarith) isSepCPTP_id.1)

end StructuralProperties

end HarrowNielsen
