/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.HarrowNielsenThm5

/-!
# Universal sharp robustness upper bound for all bipartite unitaries and quantum multiplexors

This file proves unconditional universal upper bounds and feasibility theorems for Harrow–Nielsen
gate robustnesses (`FTQCLean.Quantum.HarrowNielsenOps`) in **arbitrary finite dimensions**
`ℂ^A ⊗ ℂ^B`, using a general `4^{|ι|}`-phase polarization identity:

1. **General `4^{|ι|}`-phase polarization identity**
   (`HarrowNielsen.multi_four_phase_polarization`):
   for any finite index type `ι` and any operator families `E : ι → Matrix A A ℂ`,
   `F : ι → Matrix B B ℂ`, averaging product Kraus operators
   `((2 ^ |ι|)⁻¹ ∑_u ω(χ u) E_u) ⊗ (∑_v star(ω(χ v)) F_v)` over all `χ : ι → Fin 4`
   (`ω ∈ {1, -1, i, -i}`) yields exactly
   `(∑_u E_u ⊗ F_u) X (∑_u E_u ⊗ F_u)ᴴ + ∑_{u ≠ v} (E_u ⊗ F_v) X (E_u ⊗ F_v)ᴴ`.

2. **Unconditional universal sharp upper bound for every bipartite unitary**
   (`HarrowNielsen.opSepRob_unitary_le_card_sq_sub_one_left`,
   `HarrowNielsen.opSepRob_unitary_le_card_sq_sub_one_right`,
   `HarrowNielsen.unitary_robustness_chain_and_universal_bound`):
   for **every** finite nonempty `A, B` and **every** bipartite unitary `U ∈ U(A × B)`,
   the separable- and global-robustness feasible sets are always nonempty and
   `0 ≤ R(ρ(U)) ≤ R_g(U) ≤ R_s(U) ≤ min(|A|², |B|²) - 1`.
   By `HarrowNielsen.quditSwap_robustness_eq` (`R = R_g = R_s = d² - 1` for `SWAP_d`), this bound
   is tight in every square dimension `|A| = |B| = d ≥ 1`.

3. **Quantum multiplexors (block-diagonal controlled unitaries) and bipartite diagonal unitaries**
   (`HarrowNielsen.blockDiagGate`, `HarrowNielsen.opSepRob_blockDiagGate_le`,
   `HarrowNielsen.blockDiagGate_orth_robustness_eq`, `HarrowNielsen.opSepRob_diagGate_le`):
   * Every quantum multiplexor `blockDiagGate V = ∑_a |a⟩⟨a| ⊗ V_a` (`V : A → U(B)`) satisfies
     `R_s(blockDiagGate V) ≤ |A| - 1`.
   * Whenever the branches `V_a` are mutually trace-orthogonal (`tr(V_aᴴ V_{a'}) = |B| δ_{a,a'}`),
     all three robustnesses coincide and achieve the maximum:
     `R(ρ(blockDiagGate V)) = R_g(blockDiagGate V) = R_s(blockDiagGate V) = |A| - 1`.
   * Every bipartite diagonal unitary `Matrix.diagonal φ` (`‖φ p‖ = 1` for all `p : A × B`)
     satisfies `R_s(diagonal φ) ≤ min(|A|, |B|) - 1`.
-/

open Matrix Finset VidalTarrach
open scoped Kronecker ComplexOrder

namespace HarrowNielsen

/-! ### Small algebraic helpers for Kronecker sums, `IsSepCP`, and bipartition swap -/

section Helpers

private theorem sum_kronecker_eq {ι A B : Type*} (s : Finset ι)
    (f : ι → Matrix A A ℂ) (M : Matrix B B ℂ) :
    (∑ i ∈ s, f i) ⊗ₖ M = ∑ i ∈ s, (f i ⊗ₖ M) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Finset.sum_mul]

private theorem kronecker_sum_eq {ι A B : Type*} (s : Finset ι)
    (M : Matrix A A ℂ) (f : ι → Matrix B B ℂ) :
    M ⊗ₖ (∑ i ∈ s, f i) = ∑ i ∈ s, (M ⊗ₖ f i) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Finset.mul_sum]

private theorem isSepCP_of_fintype {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι]
    (KA : ι → Matrix A A ℂ) (KB : ι → Matrix B B ℂ) {E : OpMap A B}
    (hE : ∀ X, E X = ∑ r : ι, (KA r ⊗ₖ KB r) * X * (KA r ⊗ₖ KB r)ᴴ) :
    IsSepCP E := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  refine ⟨Fintype.card ι, fun i => KA (e i), fun i => KB (e i), fun X => ?_⟩
  rw [hE X]
  exact (Fintype.sum_equiv e _ _ (fun _ => rfl)).symm

private def swapMat {A B : Type*} (X : Matrix (A × B) (A × B) ℂ) : Matrix (B × A) (B × A) ℂ :=
  Matrix.of fun p q => X (p.2, p.1) (q.2, q.1)

private theorem swapMat_kronecker_conj {A B : Type*} [Fintype A] [Fintype B]
    (MA : Matrix A A ℂ) (MB : Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    (MA ⊗ₖ MB) * X * (MA ⊗ₖ MB)ᴴ = swapMat ((MB ⊗ₖ MA) * swapMat X * (MB ⊗ₖ MA)ᴴ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [swapMat, Matrix.mul_apply, kroneckerMap_apply, conjTranspose_apply, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun r => ?_
  have hinner : ∑ s : A × B, (MA a₁ s.1 * MB b₁ s.2) * X s r =
      ∑ s : B × A, (MB b₁ s.1 * MA a₁ s.2) * X (s.2, s.1) (r.1, r.2) :=
    Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun s => by
      simp only [Equiv.prodComm_apply, Prod.swap]; ring
  simp only [Equiv.prodComm_apply, Prod.swap, star_mul']
  rw [hinner]; ring

private theorem swapMat_conj {A B : Type*} [Fintype A] [Fintype B]
    (U : Matrix (A × B) (A × B) ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    U * X * Uᴴ = swapMat (swapMat U * swapMat X * (swapMat U)ᴴ) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [swapMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply]
  refine Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun r => ?_
  congr 1
  exact Fintype.sum_equiv (Equiv.prodComm A B) _ _ fun _ => rfl

private theorem trace_swapMat {A B : Type*} [Fintype A] [Fintype B]
    (X : Matrix (A × B) (A × B) ℂ) : (swapMat X).trace = X.trace := by
  simp only [Matrix.trace, Matrix.diag, swapMat, Matrix.of_apply]
  exact Fintype.sum_equiv (Equiv.prodComm B A) _ _ (fun _ => rfl)

private theorem exists_sepCPTP_of_swap {A B : Type*} [Fintype A] [Fintype B]
    {U : Matrix (A × B) (A × B) ℂ} {t : ℝ}
    (h : ∃ F' : OpMap B A, IsSepCPTP F' ∧
      IsSepCP (krausOp (swapMat U) + (t : ℂ) • F')) :
    ∃ F : OpMap A B, IsSepCPTP F ∧ IsSepCP (krausOp U + (t : ℂ) • F) := by
  obtain ⟨F', ⟨⟨mF, KA_F, KB_F, hF_eq⟩, hF_tp⟩, ⟨mS, KA_S, KB_S, hS_eq⟩⟩ := h
  let F : OpMap A B :=
    { toFun := fun X => ∑ r : Fin mF, (KB_F r ⊗ₖ KA_F r) * X * (KB_F r ⊗ₖ KA_F r)ᴴ
      map_add' := fun X Y => by simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
      map_smul' := fun s X => by
        simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum] }
  have hF_unswap : ∀ X, F X = swapMat (F' (swapMat X)) := by
    intro X
    change ∑ r : Fin mF, (KB_F r ⊗ₖ KA_F r) * X * (KB_F r ⊗ₖ KA_F r)ᴴ = _
    rw [Finset.sum_congr rfl fun r _ => swapMat_kronecker_conj (KB_F r) (KA_F r) X,
      hF_eq (swapMat X)]
    ext p q; simp [swapMat]
  have hF_tp' : IsTP F := by
    intro X
    rw [hF_unswap X, trace_swapMat, hF_tp (swapMat X), trace_swapMat]
  refine ⟨F, ⟨⟨mF, KB_F, KA_F, fun _ => rfl⟩, hF_tp'⟩, mS, KB_S, KA_S, fun X => ?_⟩
  simp only [LinearMap.add_apply, LinearMap.smul_apply, krausOp_apply]
  rw [swapMat_conj U X, hF_unswap X,
    Finset.sum_congr rfl fun r _ => swapMat_kronecker_conj (KB_S r) (KA_S r) X]
  have hS := hS_eq (swapMat X)
  simp only [LinearMap.add_apply, LinearMap.smul_apply, krausOp_apply] at hS
  ext p q
  have hSq := congrFun (congrFun hS (p.2, p.1)) (q.2, q.1)
  simpa [swapMat] using hSq

private theorem swapMat_mem_unitary {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {U : Matrix (A × B) (A × B) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    swapMat U ∈ Matrix.unitaryGroup (B × A) ℂ := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
  have he := congrFun (congrFun hUU (a₁, b₁)) (a₂, b₂)
  simp only [swapMat, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
    Matrix.one_apply] at he ⊢
  have hsum : ∑ j : B × A, star (U (j.2, j.1) (a₁, b₁)) * U (j.2, j.1) (a₂, b₂) =
      ∑ j : A × B, star (U j (a₁, b₁)) * U j (a₂, b₂) :=
    Fintype.sum_equiv (Equiv.prodComm B A) _ _ fun _ => rfl
  rw [hsum, he]
  by_cases h : (a₁, b₁) = (a₂, b₂)
  · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
  · have h' : (b₁, a₁) ≠ (b₂, a₂) := fun hb => h (by
      rcases Prod.mk.inj hb with ⟨rfl, rfl⟩; rfl)
    simp [h, h']

end Helpers

/-! ### General `4^{|ι|}`-phase polarization identity -/

section MultiFourPhase

private def ω4 : Fin 4 → ℂ := ![1, -1, Complex.I, -Complex.I]

private def netExp {ι : Type*} [DecidableEq ι] (u v u' v' x : ι) : ℤ :=
  (if x = u then 1 else 0) - (if x = v then 1 else 0) -
    (if x = u' then 1 else 0) + (if x = v' then 1 else 0)

private theorem sum_ω4_bool (b1 b2 b3 b4 : Bool) :
    ∑ r : Fin 4,
      (if b1 then ω4 r else 1) * (if b2 then star (ω4 r) else 1) *
        (if b3 then star (ω4 r) else 1) * (if b4 then ω4 r else 1) =
    if ((if b1 then (1 : ℤ) else 0) - (if b2 then 1 else 0) -
        (if b3 then 1 else 0) + (if b4 then 1 else 0)) = 0 then (4 : ℂ) else 0 := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;>
    simp [Fin.sum_univ_four, ω4] <;> norm_num

private theorem sum_ω4_factor {ι : Type*} [DecidableEq ι] (u v u' v' x : ι) :
    ∑ r : Fin 4,
      (if x = u then ω4 r else 1) * (if x = v then star (ω4 r) else 1) *
        (if x = u' then star (ω4 r) else 1) * (if x = v' then ω4 r else 1) =
    if netExp u v u' v' x = 0 then (4 : ℂ) else 0 := by
  have h := sum_ω4_bool (decide (x = u)) (decide (x = v)) (decide (x = u')) (decide (x = v'))
  simp only [decide_eq_true_eq] at h
  unfold netExp
  convert h using 2

private theorem forall_netExp_eq_zero_iff {ι : Type*} [DecidableEq ι] (u v u' v' : ι) :
    (∀ x : ι, netExp u v u' v' x = 0) ↔ (u = v ∧ u' = v') ∨ (u = u' ∧ v = v') := by
  constructor
  · intro h
    by_cases huv : u = v
    · subst huv
      have hu' := h u'
      simp only [netExp, ↓reduceIte] at hu'
      have heq : u' = v' := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hu'
        omega
      exact Or.inl ⟨rfl, heq⟩
    · have hu := h u
      simp only [netExp, huv, ↓reduceIte] at hu
      have huu' : u = u' := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hu
        by_cases huv' : u = v' <;> simp [huv'] at hu
      subst huu'
      have hv := h v
      have hvu : v ≠ u := Ne.symm huv
      simp only [netExp, hvu, ↓reduceIte] at hv
      have hvv' : v = v' := by
        by_contra hne
        simp only [hne, ↓reduceIte] at hv
        omega
      exact Or.inr ⟨rfl, hvv'⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) x <;> simp [netExp]

private theorem sum_four_phase_char {ι : Type*} [Fintype ι] [DecidableEq ι] (u v u' v' : ι) :
    ∑ χ : ι → Fin 4,
      ω4 (χ u) * star (ω4 (χ v)) * star (ω4 (χ u')) * ω4 (χ v') =
    if (u = v ∧ u' = v') ∨ (u = u' ∧ v = v') then (4 : ℂ) ^ Fintype.card ι else 0 := by
  let f : ι → Fin 4 → ℂ := fun x r =>
    (if x = u then ω4 r else 1) * (if x = v then star (ω4 r) else 1) *
      (if x = u' then star (ω4 r) else 1) * (if x = v' then ω4 r else 1)
  have hterm : ∀ χ : ι → Fin 4,
      ω4 (χ u) * star (ω4 (χ v)) * star (ω4 (χ u')) * ω4 (χ v') = ∏ x : ι, f x (χ x) := by
    intro χ
    simp only [f, Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
  simp_rw [hterm, ← Fintype.prod_sum]
  simp only [f, sum_ω4_factor]
  by_cases hcond : (u = v ∧ u' = v') ∨ (u = u' ∧ v = v')
  · have hall : ∀ x : ι, netExp u v u' v' x = 0 := (forall_netExp_eq_zero_iff u v u' v').2 hcond
    simp_rw [hall]
    simp [hcond]
  · have hex : ∃ x : ι, netExp u v u' v' x ≠ 0 := by
      by_contra hno
      push Not at hno
      exact hcond ((forall_netExp_eq_zero_iff u v u' v').1 hno)
    obtain ⟨x₀, hx₀⟩ := hex
    simp only [hcond, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ x₀) (by simp [hx₀])

/-- **General `4^{|ι|}`-phase polarization identity**: for any finite `ι`, any operator families
`E : ι → Matrix A A ℂ`, `F : ι → Matrix B B ℂ`, and any `X : Matrix (A × B) (A × B) ℂ`,
averaging product Kraus operators over `χ : ι → Fin 4` splits `krausOp (∑_u E_u ⊗ F_u)` plus the
off-diagonal separable sum `∑_{u ≠ v} (E_u ⊗ F_v) X (E_u ⊗ F_v)ᴴ`. -/
theorem multi_four_phase_polarization {ι A B : Type*}
    [Fintype ι] [DecidableEq ι] [Fintype A] [Fintype B]
    (E : ι → Matrix A A ℂ) (F : ι → Matrix B B ℂ) (X : Matrix (A × B) (A × B) ℂ) :
    ∑ χ : ι → Fin 4,
      ((((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ u : ι, ω4 (χ u) • E u) ⊗ₖ
        (∑ v : ι, star (ω4 (χ v)) • F v)) * X *
      ((((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ u : ι, ω4 (χ u) • E u) ⊗ₖ
        (∑ v : ι, star (ω4 (χ v)) • F v))ᴴ =
      (∑ u : ι, E u ⊗ₖ F u) * X * (∑ u : ι, E u ⊗ₖ F u)ᴴ +
        ∑ p ∈ Finset.univ.filter (fun p : ι × ι => p.1 ≠ p.2),
          (E p.1 ⊗ₖ F p.2) * X * (E p.1 ⊗ₖ F p.2)ᴴ := by
  have hscale : ((2 : ℂ) ^ Fintype.card ι)⁻¹ * star (((2 : ℂ) ^ Fintype.card ι)⁻¹) =
      ((4 : ℂ) ^ Fintype.card ι)⁻¹ := by
    have hst : star (((2 : ℂ) ^ Fintype.card ι)⁻¹) = ((2 : ℂ) ^ Fintype.card ι)⁻¹ := by simp
    rw [hst, ← mul_inv, ← mul_pow]; norm_num
  have h4ne : (4 : ℂ) ^ Fintype.card ι ≠ 0 := pow_ne_zero _ (by norm_num)
  have hlhs_exp : ∀ χ : ι → Fin 4,
      ((((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ u : ι, ω4 (χ u) • E u) ⊗ₖ
        (∑ v : ι, star (ω4 (χ v)) • F v)) * X *
      ((((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ u : ι, ω4 (χ u) • E u) ⊗ₖ
        (∑ v : ι, star (ω4 (χ v)) • F v))ᴴ =
      ((4 : ℂ) ^ Fintype.card ι)⁻¹ •
        ∑ p : (ι × ι) × (ι × ι),
          (ω4 (χ p.1.1) * star (ω4 (χ p.1.2)) * star (ω4 (χ p.2.1)) * ω4 (χ p.2.2)) •
            ((E p.1.1 ⊗ₖ F p.1.2) * X * (E p.2.1 ⊗ₖ F p.2.2)ᴴ) := by
    intro χ
    have hK : (((2 : ℂ) ^ Fintype.card ι)⁻¹ • ∑ u : ι, ω4 (χ u) • E u) ⊗ₖ
        (∑ v : ι, star (ω4 (χ v)) • F v) =
        ((2 : ℂ) ^ Fintype.card ι)⁻¹ •
          ∑ q : ι × ι, (ω4 (χ q.1) * star (ω4 (χ q.2))) • (E q.1 ⊗ₖ F q.2) := by
      rw [Matrix.smul_kronecker]
      congr 1
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [kroneckerMap_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Fintype.sum_prod_type]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by ring
    rw [hK, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, mul_comm (star _), hscale]
    congr 1
    rw [Matrix.conjTranspose_sum, Finset.sum_mul, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    conv_rhs => rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q₁ _ => ?_
    refine Finset.sum_congr rfl fun q₂ _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      star_mul', star_star]
    congr 1; ring
  simp_rw [hlhs_exp]
  rw [← Finset.smul_sum]
  have hcomm :
      ∑ χ : ι → Fin 4, ∑ p : (ι × ι) × (ι × ι),
        (ω4 (χ p.1.1) * star (ω4 (χ p.1.2)) * star (ω4 (χ p.2.1)) * ω4 (χ p.2.2)) •
          ((E p.1.1 ⊗ₖ F p.1.2) * X * (E p.2.1 ⊗ₖ F p.2.2)ᴴ) =
      ∑ p : (ι × ι) × (ι × ι), ∑ χ : ι → Fin 4,
        (ω4 (χ p.1.1) * star (ω4 (χ p.1.2)) * star (ω4 (χ p.2.1)) * ω4 (χ p.2.2)) •
          ((E p.1.1 ⊗ₖ F p.1.2) * X * (E p.2.1 ⊗ₖ F p.2.2)ᴴ) :=
    Finset.sum_comm
  rw [hcomm]
  have hswap : ∀ p : (ι × ι) × (ι × ι),
      ∑ χ : ι → Fin 4,
        (ω4 (χ p.1.1) * star (ω4 (χ p.1.2)) * star (ω4 (χ p.2.1)) * ω4 (χ p.2.2)) •
          ((E p.1.1 ⊗ₖ F p.1.2) * X * (E p.2.1 ⊗ₖ F p.2.2)ᴴ) =
      (if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∨ (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) then
        (4 : ℂ) ^ Fintype.card ι else 0) •
          ((E p.1.1 ⊗ₖ F p.1.2) * X * (E p.2.1 ⊗ₖ F p.2.2)ᴴ) := by
    intro p
    rw [← Finset.sum_smul, sum_four_phase_char]
  simp_rw [hswap, Finset.smul_sum, smul_smul]
  have hcoeff : ∀ p : (ι × ι) × (ι × ι),
      ((4 : ℂ) ^ Fintype.card ι)⁻¹ *
        (if (p.1.1 = p.1.2 ∧ p.2.1 = p.2.2) ∨ (p.1.1 = p.2.1 ∧ p.1.2 = p.2.2) then
          (4 : ℂ) ^ Fintype.card ι else 0) =
      (if p.1.1 = p.1.2 ∧ p.2.1 = p.2.2 then 1 else 0) +
        (if p.1.1 = p.2.1 ∧ p.1.2 = p.2.2 ∧ p.1.1 ≠ p.1.2 then 1 else 0) := by
    intro ⟨⟨u, v⟩, ⟨u', v'⟩⟩
    by_cases h1 : u = v ∧ u' = v'
    · rcases h1 with ⟨rfl, rfl⟩
      simp
    · by_cases h2 : u = u' ∧ v = v'
      · rcases h2 with ⟨rfl, rfl⟩
        have hne : u ≠ v := fun huv => h1 ⟨huv, huv⟩
        simp [hne]
      · have h2' : ¬ (u = u' ∧ v = v' ∧ u ≠ v) := fun ⟨a, b, _⟩ => h2 ⟨a, b⟩
        simp [h1, h2, h2']
  simp_rw [hcoeff, add_smul, Finset.sum_add_distrib]
  congr 1
  · rw [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.sum_mul]
    simp_rw [Matrix.mul_sum]
    rw [Fintype.sum_prod_type]
    conv_lhs =>
      arg 2; ext p1; rw [Fintype.sum_prod_type]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.sum_eq_single u]
    · refine Finset.sum_congr rfl fun u' _ => ?_
      rw [Finset.sum_eq_single u']
      · simp
      · intro v' _ hv'; simp [Ne.symm hv']
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro v _ hv; refine Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => ?_
      simp [Ne.symm hv]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [Fintype.sum_prod_type]
    have hinner : ∀ p : ι × ι,
        ∑ q : ι × ι,
          (if p.1 = q.1 ∧ p.2 = q.2 ∧ p.1 ≠ p.2 then (1 : ℂ) else 0) •
            ((E p.1 ⊗ₖ F p.2) * X * (E q.1 ⊗ₖ F q.2)ᴴ) =
        if p.1 ≠ p.2 then (E p.1 ⊗ₖ F p.2) * X * (E p.1 ⊗ₖ F p.2)ᴴ else 0 := by
      intro p
      rw [Finset.sum_eq_single p]
      · by_cases hne : p.1 ≠ p.2 <;> simp [hne]
      · intro q _ hq
        have hnot : ¬ (p.1 = q.1 ∧ p.2 = q.2 ∧ p.1 ≠ p.2) :=
          fun ⟨h1, h2, _⟩ => hq (Prod.ext h1.symm h2.symm)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner, Finset.sum_filter]

end MultiFourPhase

/-! ### Unconditional universal bound `R_s(U) ≤ min(|A|², |B|²) - 1` for every bipartite unitary -/

section UniversalUnitaryBound

/-- Left-dimension separable feasibility and upper bound for **every** bipartite unitary
`U ∈ U(A × B)`: there exists `F` with `IsSepCPTP F` and
`IsSepCP (krausOp U + ((|A|² - 1 : ℝ) : ℂ) • F)`. -/
theorem exists_sepCPTP_unitary_card_sq_sub_one_left {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    ∃ F : OpMap A B, IsSepCPTP F ∧
      IsSepCP (krausOp U + (((Fintype.card A : ℝ) ^ 2 - 1 : ℝ) : ℂ) • F) := by
  have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  by_cases hA1 : Fintype.card A = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 hA1.le
    let a₀ : A := Classical.arbitrary A
    let M : Matrix B B ℂ := Matrix.of fun b₁ b₂ => U (a₀, b₁) (a₀, b₂)
    have hU_eq : U = (1 : Matrix A A ℂ) ⊗ₖ M := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have ha1 : a₁ = a₀ := Subsingleton.elim a₁ a₀
      have ha2 : a₂ = a₀ := Subsingleton.elim a₂ a₀
      subst ha1; subst ha2
      simp [M]
    have hFsep : IsSepCPTP (krausOp U) :=
      ⟨⟨1, fun _ => 1, fun _ => M, fun X => by simp [hU_eq]⟩, isTP_krausOp_of_unitary hU⟩
    refine ⟨krausOp U, hFsep, 1, fun _ => 1, fun _ => M, fun X => ?_⟩
    simp [hA1, hU_eq]
  · have hA2 : 2 ≤ Fintype.card A := by
      have hpos : 0 < Fintype.card A := Fintype.card_pos
      omega
    set t : ℝ := (Fintype.card A : ℝ) ^ 2 - 1
    have ht_pos : 0 < t := by
      have h2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA2
      dsimp [t]; nlinarith
    have hsqt : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht_pos.le]
    let E : A × A → Matrix A A ℂ := fun u => Matrix.single u.1 u.2 (1 : ℂ)
    let M : A × A → Matrix B B ℂ := fun u => Matrix.of fun b₁ b₂ => U (u.1, b₁) (u.2, b₂)
    have hU_sum : U = ∑ u : A × A, E u ⊗ₖ M u := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [E, M, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply, Matrix.of_apply]
      rw [Finset.sum_eq_single (a₁, a₂)]
      · simp
      · intro u _ hu
        have hnot : ¬ (u.1 = a₁ ∧ u.2 = a₂) := fun ⟨h1, h2⟩ => hu (Prod.ext h1 h2)
        simp [hnot]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hEE : ∀ u : A × A, (E u)ᴴ * E u = Matrix.single u.2 u.2 (1 : ℂ) := by
      intro ⟨a₁, a₂⟩
      ext i j
      simp only [E, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a₁]
      · by_cases hi : a₂ = i <;> by_cases hj : a₂ = j <;> simp [hi, hj]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hMM_col : ∀ a' : A, ∑ a : A, (M (a, a'))ᴴ * M (a, a') = 1 := by
      intro a'
      ext b₁ b₂
      have hU_entry := congrFun (congrFun hUU (a', b₁)) (a', b₂)
      simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_prod_type] at hU_entry
      simpa only [M, Matrix.sum_apply, Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply,
        Matrix.one_apply, Prod.mk.injEq, true_and] using hU_entry
    have hsum1A : ∑ a' : A, Matrix.single a' a' (1 : ℂ) = 1 := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single i]
      · by_cases hij : i = j <;> simp [hij]
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hoff_sum :
        ∑ p ∈ Finset.univ.filter (fun p : (A × A) × (A × A) => p.1 ≠ p.2),
          (E p.1 ⊗ₖ M p.2)ᴴ * (E p.1 ⊗ₖ M p.2) = (t : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
      have hsplit :
          ∑ p ∈ Finset.univ.filter (fun p : (A × A) × (A × A) => p.1 ≠ p.2),
            (E p.1 ⊗ₖ M p.2)ᴴ * (E p.1 ⊗ₖ M p.2) +
          ∑ u : A × A, (E u ⊗ₖ M u)ᴴ * (E u ⊗ₖ M u) =
          ∑ p : (A × A) × (A × A), (E p.1 ⊗ₖ M p.2)ᴴ * (E p.1 ⊗ₖ M p.2) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun p : (A × A) × (A × A) => p.1 ≠ p.2)]
        congr 1
        refine Finset.sum_bij (fun u _ => (u, u)) (fun u _ => by simp)
          (fun _ _ _ _ h => (Prod.mk.inj h).1)
          (fun p hp => ⟨p.1, Finset.mem_univ _, by
            have heq : p.1 = p.2 := by simpa using (Finset.mem_filter.1 hp).2
            exact Prod.ext rfl heq⟩)
          (fun _ _ => rfl)
      have hdiag_sum : ∑ u : A × A, (E u ⊗ₖ M u)ᴴ * (E u ⊗ₖ M u) = 1 := by
        simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hEE]
        rw [Fintype.sum_prod_type_right]
        have hrow : ∀ a' : A,
            ∑ a : A, Matrix.single a' a' (1 : ℂ) ⊗ₖ ((M (a, a'))ᴴ * M (a, a')) =
            Matrix.single a' a' (1 : ℂ) ⊗ₖ (1 : Matrix B B ℂ) := by
          intro a'
          rw [← kronecker_sum_eq, hMM_col a']
        simp_rw [hrow]
        rw [← sum_kronecker_eq, hsum1A, Matrix.one_kronecker_one]
      have htot_sum : ∑ p : (A × A) × (A × A), (E p.1 ⊗ₖ M p.2)ᴴ * (E p.1 ⊗ₖ M p.2) =
          ((Fintype.card A : ℂ) ^ 2) • (1 : Matrix (A × B) (A × B) ℂ) := by
        simp_rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hEE]
        rw [Fintype.sum_prod_type]
        have hE_tot : ∑ u : A × A, Matrix.single u.2 u.2 (1 : ℂ) =
            (Fintype.card A : ℂ) • (1 : Matrix A A ℂ) := by
          rw [Fintype.sum_prod_type_right]
          have h1 : ∑ a' : A, ∑ _a : A, Matrix.single a' a' (1 : ℂ) =
              (Fintype.card A : ℂ) • ∑ a' : A, Matrix.single a' a' (1 : ℂ) := by
            simp only [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ,
              Finset.smul_sum]
          rw [h1, hsum1A]
        have hM_tot : ∑ v : A × A, (M v)ᴴ * M v = (Fintype.card A : ℂ) • (1 : Matrix B B ℂ) := by
          rw [Fintype.sum_prod_type_right]
          simp_rw [hMM_col]
          rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
        have hfactor :
            ∑ u : A × A, ∑ v : A × A, Matrix.single u.2 u.2 (1 : ℂ) ⊗ₖ ((M v)ᴴ * M v) =
            (∑ u : A × A, Matrix.single u.2 u.2 (1 : ℂ)) ⊗ₖ (∑ v : A × A, (M v)ᴴ * M v) := by
          rw [sum_kronecker_eq]
          refine Finset.sum_congr rfl fun u _ => (kronecker_sum_eq _ _ _).symm
        rw [hfactor, hE_tot, hM_tot, Matrix.smul_kronecker, Matrix.kronecker_smul, smul_smul,
          Matrix.one_kronecker_one, sq]
      have hdiff : ∑ p ∈ Finset.univ.filter (fun p : (A × A) × (A × A) => p.1 ≠ p.2),
            (E p.1 ⊗ₖ M p.2)ᴴ * (E p.1 ⊗ₖ M p.2) =
          ((Fintype.card A : ℂ) ^ 2) • (1 : Matrix (A × B) (A × B) ℂ) - 1 := by
        rw [← htot_sum, ← hdiag_sum, ← hsplit]; abel
      rw [hdiff]
      ext i j
      simp [t, sub_mul]
    let S : Finset ((A × A) × (A × A)) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    let F : OpMap A B :=
      { toFun := fun X => (t : ℂ)⁻¹ • ∑ p ∈ S, (E p.1 ⊗ₖ M p.2) * X * (E p.1 ⊗ₖ M p.2)ᴴ
        map_add' := fun X Y => by
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
        map_smul' := fun s X => by
          simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
    have hF_sep : IsSepCP F :=
      isSepCP_of_fintype (ι := {p // p ∈ S})
        (fun p => ((Real.sqrt t : ℝ) : ℂ)⁻¹ • E p.val.1) (fun p => M p.val.2) fun X => by
        change (t : ℂ)⁻¹ • ∑ p ∈ S, (E p.1 ⊗ₖ M p.2) * X * (E p.1 ⊗ₖ M p.2)ᴴ = _
        rw [← Finset.sum_coe_sort S (fun p => (E p.1 ⊗ₖ M p.2) * X * (E p.1 ⊗ₖ M p.2)ᴴ),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul]
        congr 1
        have hst : star (((Real.sqrt t : ℝ) : ℂ)⁻¹) = ((Real.sqrt t : ℝ) : ℂ)⁻¹ := by simp
        rw [hst, ← mul_inv, hsqt]
    have hF_tp : IsTP F := by
      intro X
      change ((t : ℂ)⁻¹ • ∑ p ∈ S, (E p.1 ⊗ₖ M p.2) * X * (E p.1 ⊗ₖ M p.2)ᴴ).trace = X.trace
      rw [trace_smul, trace_sum]
      have hcyc : ∀ p ∈ S,
          ((E p.1 ⊗ₖ M p.2) * X * (E p.1 ⊗ₖ M p.2)ᴴ).trace =
          (((E p.1 ⊗ₖ M p.2)ᴴ * (E p.1 ⊗ₖ M p.2)) * X).trace :=
        fun p _ => Matrix.trace_mul_cycle _ _ _
      rw [Finset.sum_congr rfl hcyc, ← trace_sum, ← Matrix.sum_mul, hoff_sum, Matrix.smul_mul,
        Matrix.one_mul, trace_smul, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne'), one_smul]
    have hsep_add : IsSepCP (krausOp U + (t : ℂ) • F) :=
      isSepCP_of_fintype (ι := A × A → Fin 4)
        (fun χ => ((2 : ℂ) ^ Fintype.card (A × A))⁻¹ • ∑ u : A × A, ω4 (χ u) • E u)
        (fun χ => ∑ v : A × A, star (ω4 (χ v)) • M v) fun X => by
        rw [multi_four_phase_polarization E M X, ← hU_sum]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, krausOp_apply, F, LinearMap.coe_mk,
          AddHom.coe_mk, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne'),
          one_smul]
        rfl
    exact ⟨F, ⟨hF_sep, hF_tp⟩, hsep_add⟩

/-- Universal left-dimension upper bound `R_s(U) ≤ |A|² - 1` for every bipartite unitary
`U ∈ U(A × B)`. -/
theorem opSepRob_unitary_le_card_sq_sub_one_left {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    opSepRob (krausOp U) ≤ (Fintype.card A : ℝ) ^ 2 - 1 := by
  have ht0 : 0 ≤ (Fintype.card A : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    nlinarith
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, exists_sepCPTP_unitary_card_sq_sub_one_left hU⟩

/-- Right-dimension separable feasibility and upper bound for **every** bipartite unitary
`U ∈ U(A × B)`: there exists `F` with `IsSepCPTP F` and
`IsSepCP (krausOp U + ((|B|² - 1 : ℝ) : ℂ) • F)`. -/
theorem exists_sepCPTP_unitary_card_sq_sub_one_right {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    ∃ F : OpMap A B, IsSepCPTP F ∧
      IsSepCP (krausOp U + (((Fintype.card B : ℝ) ^ 2 - 1 : ℝ) : ℂ) • F) :=
  exists_sepCPTP_of_swap (exists_sepCPTP_unitary_card_sq_sub_one_left (swapMat_mem_unitary hU))

/-- Universal right-dimension upper bound `R_s(U) ≤ |B|² - 1` for every bipartite unitary
`U ∈ U(A × B)`. -/
theorem opSepRob_unitary_le_card_sq_sub_one_right {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    opSepRob (krausOp U) ≤ (Fintype.card B : ℝ) ^ 2 - 1 := by
  have ht0 : 0 ≤ (Fintype.card B : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
    nlinarith
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, exists_sepCPTP_unitary_card_sq_sub_one_right hU⟩

/-- **Unconditional universal Harrow–Nielsen robustness chain and sharp upper bound**:
for **every** finite nonempty `A, B` and **every** bipartite unitary `U ∈ U(A × B)` (with no
feasibility hypothesis needed),
`0 ≤ R(ρ(U)) ≤ R_g(U) ≤ R_s(U) ≤ min(|A|², |B|²) - 1`. -/
theorem unitary_robustness_chain_and_universal_bound {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {U : Matrix (A × B) (A × B) ℂ} (hU : U ∈ Matrix.unitaryGroup (A × B) ℂ) :
    0 ≤ stateRob (choiState (krausOp U)) ∧
      stateRob (choiState (krausOp U)) ≤ opGlobalRob (krausOp U) ∧
      opGlobalRob (krausOp U) ≤ opSepRob (krausOp U) ∧
      opSepRob (krausOp U) ≤ min ((Fintype.card A : ℝ) ^ 2) ((Fintype.card B : ℝ) ^ 2) - 1 := by
  have ht0 : 0 ≤ (Fintype.card A : ℝ) ^ 2 - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    nlinarith
  obtain ⟨F, hF, hS⟩ := exists_sepCPTP_unitary_card_sq_sub_one_left hU
  have hne_sep : {t : ℝ | 0 ≤ t ∧ ∃ G : OpMap A B,
      IsSepCPTP G ∧ IsSepCP (krausOp U + (t : ℂ) • G)}.Nonempty :=
    ⟨(Fintype.card A : ℝ) ^ 2 - 1, ht0, F, hF, hS⟩
  have hne_glob : {t : ℝ | 0 ≤ t ∧ ∃ G : OpMap A B,
      IsCPTP G ∧ IsSepCP (krausOp U + (t : ℂ) • G)}.Nonempty :=
    ⟨(Fintype.card A : ℝ) ^ 2 - 1, ht0, F, hF.isCPTP, hS⟩
  have hst_nn : 0 ≤ stateRob (choiState (krausOp U)) :=
    Real.sInf_nonneg (fun _ h => h.1)
  have hchoi_pure : ∃ ψ : (A × A) × (B × B) → ℂ,
      star ψ ⬝ᵥ ψ = 1 ∧ choiState (krausOp U) = pureMat ψ := by
    set dA : ℝ := (Fintype.card A : ℝ)
    set dB : ℝ := (Fintype.card B : ℝ)
    have hD_pos : 0 < dA * dB := by
      have hA : 0 < dA := Nat.cast_pos.2 Fintype.card_pos
      have hB : 0 < dB := Nat.cast_pos.2 Fintype.card_pos
      positivity
    let ψ : (A × A) × (B × B) → ℂ := ((Real.sqrt (dA * dB) : ℝ) : ℂ)⁻¹ • opVec U
    have hsq : ((Real.sqrt (dA * dB) : ℝ) : ℂ) * ((Real.sqrt (dA * dB) : ℝ) : ℂ) =
        (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hD_pos.le]; simp [dA, dB]
    have hD_ne : (Fintype.card A : ℂ) * (Fintype.card B : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    refine ⟨ψ, ?_, ?_⟩
    · have hst : star ψ = ((Real.sqrt (dA * dB) : ℝ) : ℂ)⁻¹ • star (opVec U) := by
        ext p; simp [ψ]
      have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
      have hdot : star (opVec U) ⬝ᵥ opVec U = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
        have htr : (Uᴴ * U).trace = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
          rw [hUU, Matrix.trace_one, Fintype.card_prod, Nat.cast_mul]
        rw [← htr]
        simp only [dotProduct, opVec, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
          conjTranspose_apply, Fintype.sum_prod_type]
        let e : (A × A) × (B × B) ≃ (A × B) × (A × B) :=
          { toFun := fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
            invFun := fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2))
            left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl
            right_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ => rfl }
        have h1 : ∑ r : (A × A) × (B × B),
            star (U (r.1.2, r.2.2) (r.1.1, r.2.1)) * U (r.1.2, r.2.2) (r.1.1, r.2.1) =
            ∑ q : (A × B) × (A × B), star (U q.2 q.1) * U q.2 q.1 :=
          Fintype.sum_equiv e _ _ (fun _ => rfl)
        simpa [Fintype.sum_prod_type] using h1
      rw [hst, smul_dotProduct, dotProduct_smul, hdot, smul_eq_mul, smul_eq_mul, ← mul_assoc,
        ← mul_inv, hsq, inv_mul_cancel₀ hD_ne]
    · rw [choiState_krausOp]
      ext p q
      simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, ψ, Pi.smul_apply, Pi.star_apply,
        smul_eq_mul, Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal]
      have hinv : ((Real.sqrt (dA * dB) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (dA * dB) : ℝ) : ℂ)⁻¹ =
          ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ := by
        rw [← mul_inv, hsq]
      rw [← hinv]; ring
  obtain ⟨ψ, hψ_u, hchoi_eq⟩ := hchoi_pure
  have hst_le_gl : stateRob (choiState (krausOp U)) ≤ opGlobalRob (krausOp U) := by
    have hgl := globalStateRob_le_opGlobalRob (isTP_krausOp_of_unitary hU) hne_glob
    rwa [hchoi_eq, globalStateRob_pure_eq_stateRob hψ_u, ← hchoi_eq] at hgl
  have hgl_le_sep : opGlobalRob (krausOp U) ≤ opSepRob (krausOp U) :=
    opGlobalRob_le_opSepRob hne_sep
  have hsep_le : opSepRob (krausOp U) ≤
      min ((Fintype.card A : ℝ) ^ 2) ((Fintype.card B : ℝ) ^ 2) - 1 := by
    have hL := opSepRob_unitary_le_card_sq_sub_one_left hU
    have hR := opSepRob_unitary_le_card_sq_sub_one_right hU
    exact le_sub_iff_add_le.2 (le_min (le_sub_iff_add_le.1 hL) (le_sub_iff_add_le.1 hR))
  exact ⟨hst_nn, hst_le_gl, hgl_le_sep, hsep_le⟩

end UniversalUnitaryBound

/-! ### Quantum multiplexors `blockDiagGate V` and bipartite diagonal unitaries -/

section MultiplexorsAndDiagonal

/-- A **quantum multiplexor** (general block-diagonal controlled unitary)
`blockDiagGate V = ∑_{a : A} |a⟩⟨a| ⊗ V_a` on `A × B`, applying `V a` on `B` conditioned on the
control register `A` being in basis state `a`. -/
def blockDiagGate {A B : Type*} [Fintype A] [DecidableEq A]
    (V : A → Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  ∑ a : A, Matrix.single a a (1 : ℂ) ⊗ₖ V a

theorem blockDiagGate_mem_unitary {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {V : A → Matrix B B ℂ}
    (hV : ∀ a, V a ∈ Matrix.unitaryGroup B ℂ) :
    blockDiagGate V ∈ Matrix.unitaryGroup (A × B) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  have hblk : ∀ (a₁ a₂ : A) (b₁ b₂ : B),
      blockDiagGate V (a₁, b₁) (a₂, b₂) = if a₁ = a₂ then V a₁ b₁ b₂ else 0 := by
    intro x₁ x₂ y₁ y₂
    simp only [blockDiagGate, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂ <;> simp [hx]
    · intro a _ ha; simp [ha]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, hblk, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a₁]
  · by_cases ha : a₁ = a₂
    · subst ha
      have hVV : (V a₁)ᴴ * V a₁ = 1 := Matrix.mem_unitaryGroup_iff'.mp (hV a₁)
      have he := congrFun (congrFun hVV b₁) b₂
      simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, ↓reduceIte,
        Prod.mk.injEq, true_and] using he
    · simp [ha]
  · intro a _ ha; simp [ha]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Separable CPTP certificate at weight `|A| - 1` for every quantum multiplexor
`blockDiagGate V`. -/
theorem exists_sepCPTP_blockDiagGate {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {V : A → Matrix B B ℂ} (hV : ∀ a, V a ∈ Matrix.unitaryGroup B ℂ) :
    ∃ F : OpMap A B, IsSepCPTP F ∧
      IsSepCP (krausOp (blockDiagGate V) + (((Fintype.card A : ℝ) - 1 : ℝ) : ℂ) • F) := by
  by_cases hA1 : Fintype.card A = 1
  · have : Subsingleton A := Fintype.card_le_one_iff_subsingleton.1 hA1.le
    let a₀ : A := Classical.arbitrary A
    have hEq : blockDiagGate V = (1 : Matrix A A ℂ) ⊗ₖ V a₀ := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      have ha1 : a₁ = a₀ := Subsingleton.elim a₁ a₀
      have ha2 : a₂ = a₀ := Subsingleton.elim a₂ a₀
      subst ha1; subst ha2
      simp only [blockDiagGate, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single a₀]
      · simp
      · intro a _ ha; exact absurd (Subsingleton.elim a a₀) ha
      · intro h; exact absurd (Finset.mem_univ _) h
    have hU := blockDiagGate_mem_unitary hV
    have hFsep : IsSepCPTP (krausOp (blockDiagGate V)) :=
      ⟨⟨1, fun _ => 1, fun _ => V a₀, fun X => by simp [hEq]⟩, isTP_krausOp_of_unitary hU⟩
    refine ⟨krausOp (blockDiagGate V), hFsep, 1, fun _ => 1, fun _ => V a₀, fun X => ?_⟩
    simp [hA1, hEq]
  · have hA2 : 2 ≤ Fintype.card A := by
      have hpos : 0 < Fintype.card A := Fintype.card_pos
      omega
    set t : ℝ := (Fintype.card A : ℝ) - 1
    have ht_pos : 0 < t := by
      have h2 : (2 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast hA2
      dsimp [t]; linarith
    have hsqt : ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt ht_pos.le]
    let E : A → Matrix A A ℂ := fun a => Matrix.single a a (1 : ℂ)
    have hEE : ∀ a : A, (E a)ᴴ * E a = E a := by
      intro a; ext i j
      simp only [E, Matrix.mul_apply, conjTranspose_apply, Matrix.single_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hi : a = i <;> by_cases hj : a = j <;> simp [hi, hj]
      · intro k _ hk; simp [Ne.symm hk]
      · intro h; exact absurd (Finset.mem_univ _) h
    have hVV : ∀ a : A, (V a)ᴴ * V a = 1 := fun a => Matrix.mem_unitaryGroup_iff'.mp (hV a)
    let S : Finset (A × A) := Finset.univ.filter (fun p => p.1 ≠ p.2)
    have hoff_sum : ∑ p ∈ S, (E p.1 ⊗ₖ V p.2)ᴴ * (E p.1 ⊗ₖ V p.2) =
        (t : ℂ) • (1 : Matrix (A × B) (A × B) ℂ) := by
      have hterm : ∀ p ∈ S, (E p.1 ⊗ₖ V p.2)ᴴ * (E p.1 ⊗ₖ V p.2) = E p.1 ⊗ₖ (1 : Matrix B B ℂ) :=
        fun p _ => by
          rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, hEE, hVV]
      rw [Finset.sum_congr rfl hterm, Finset.sum_filter, Fintype.sum_prod_type]
      have hrow : ∀ a : A,
          ∑ b : A, (if a ≠ b then E a ⊗ₖ (1 : Matrix B B ℂ) else 0) =
          (t : ℂ) • (E a ⊗ₖ (1 : Matrix B B ℂ)) := by
        intro a
        rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero]
        have hfilt : Finset.univ.filter (fun b : A => a ≠ b) = Finset.univ.erase a := by
          ext b; simp [Finset.mem_erase, ne_comm]
        rw [hfilt, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
          ← Nat.cast_smul_eq_nsmul ℂ]
        congr 1
        have h1 : ((Fintype.card A - 1 : ℕ) : ℝ) = t := by
          rw [Nat.cast_sub (by omega : 1 ≤ Fintype.card A)]; simp [t]
        exact_mod_cast h1
      simp_rw [hrow]
      rw [← Finset.smul_sum, ← sum_kronecker_eq]
      have hsumE : ∑ a : A, E a = 1 := by
        ext i j
        simp only [E, Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
        rw [Finset.sum_eq_single i]
        · by_cases hij : i = j <;> simp [hij]
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hsumE, Matrix.one_kronecker_one]
    let F : OpMap A B :=
      { toFun := fun X => (t : ℂ)⁻¹ • ∑ p ∈ S, (E p.1 ⊗ₖ V p.2) * X * (E p.1 ⊗ₖ V p.2)ᴴ
        map_add' := fun X Y => by
          simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]
        map_smul' := fun s X => by
          simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply, Finset.smul_sum]
          exact Finset.sum_congr rfl fun _ _ => smul_comm _ _ _ }
    have hF_sep : IsSepCP F :=
      isSepCP_of_fintype (ι := {p // p ∈ S})
        (fun p => ((Real.sqrt t : ℝ) : ℂ)⁻¹ • E p.val.1) (fun p => V p.val.2) fun X => by
        change (t : ℂ)⁻¹ • ∑ p ∈ S, (E p.1 ⊗ₖ V p.2) * X * (E p.1 ⊗ₖ V p.2)ᴴ = _
        rw [← Finset.sum_coe_sort S (fun p => (E p.1 ⊗ₖ V p.2) * X * (E p.1 ⊗ₖ V p.2)ᴴ),
          Finset.smul_sum]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Matrix.smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, smul_smul]
        congr 1
        have hst : star (((Real.sqrt t : ℝ) : ℂ)⁻¹) = ((Real.sqrt t : ℝ) : ℂ)⁻¹ := by simp
        rw [hst, ← mul_inv, hsqt]
    have hF_tp : IsTP F := by
      intro X
      change ((t : ℂ)⁻¹ • ∑ p ∈ S, (E p.1 ⊗ₖ V p.2) * X * (E p.1 ⊗ₖ V p.2)ᴴ).trace = X.trace
      rw [trace_smul, trace_sum]
      have hcyc : ∀ p ∈ S,
          ((E p.1 ⊗ₖ V p.2) * X * (E p.1 ⊗ₖ V p.2)ᴴ).trace =
          (((E p.1 ⊗ₖ V p.2)ᴴ * (E p.1 ⊗ₖ V p.2)) * X).trace :=
        fun p _ => Matrix.trace_mul_cycle _ _ _
      rw [Finset.sum_congr rfl hcyc, ← trace_sum, ← Matrix.sum_mul, hoff_sum, Matrix.smul_mul,
        Matrix.one_mul, trace_smul, smul_smul,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne'), one_smul]
    have hsep_add : IsSepCP (krausOp (blockDiagGate V) + (t : ℂ) • F) :=
      isSepCP_of_fintype (ι := A → Fin 4)
        (fun χ => ((2 : ℂ) ^ Fintype.card A)⁻¹ • ∑ a : A, ω4 (χ a) • E a)
        (fun χ => ∑ b : A, star (ω4 (χ b)) • V b) fun X => by
        rw [multi_four_phase_polarization E V X]
        simp only [LinearMap.add_apply, LinearMap.smul_apply, krausOp_apply, F, LinearMap.coe_mk,
          AddHom.coe_mk, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.2 ht_pos.ne'),
          one_smul]
        rfl
    exact ⟨F, ⟨hF_sep, hF_tp⟩, hsep_add⟩

/-- **Universal upper bound for every quantum multiplexor**:
for every `V : A → U(B)` (`A, B` finite nonempty), `R_s(blockDiagGate V) ≤ |A| - 1`. -/
theorem opSepRob_blockDiagGate_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {V : A → Matrix B B ℂ} (hV : ∀ a, V a ∈ Matrix.unitaryGroup B ℂ) :
    opSepRob (krausOp (blockDiagGate V)) ≤ (Fintype.card A : ℝ) - 1 := by
  have ht0 : 0 ≤ (Fintype.card A : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    linarith
  exact csInf_le ⟨0, fun _ h => h.1⟩ ⟨ht0, exists_sepCPTP_blockDiagGate hV⟩

/-- **Exact robustness of every trace-orthogonal quantum multiplexor**:
if `V : A → U(B)` has mutually trace-orthogonal branches
`tr((V a)ᴴ * V a') = |B| δ_{a,a'}` (e.g. `CNOT`, `SUM_d`, controlled-Pauli, or
controlled-Weyl-Heisenberg multiplexors), then all three robustnesses coincide and achieve the
maximum `|A| - 1`:
`R(ρ(blockDiagGate V)) = R_g(blockDiagGate V) = R_s(blockDiagGate V) = |A| - 1`. -/
theorem blockDiagGate_orth_robustness_eq {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {V : A → Matrix B B ℂ} (hV : ∀ a, V a ∈ Matrix.unitaryGroup B ℂ)
    (horth : ∀ a₁ a₂ : A, ((V a₁)ᴴ * V a₂).trace = if a₁ = a₂ then (Fintype.card B : ℂ) else 0) :
    stateRob (choiState (krausOp (blockDiagGate V))) = (Fintype.card A : ℝ) - 1 ∧
      opGlobalRob (krausOp (blockDiagGate V)) = (Fintype.card A : ℝ) - 1 ∧
      opSepRob (krausOp (blockDiagGate V)) = (Fintype.card A : ℝ) - 1 := by
  have hU := blockDiagGate_mem_unitary hV
  have hchain := unitary_robustness_chain_and_universal_bound hU
  have hub := opSepRob_blockDiagGate_le hV
  set dA : ℝ := (Fintype.card A : ℝ)
  set dB : ℝ := (Fintype.card B : ℝ)
  have hdA_pos : 0 < dA := Nat.cast_pos.2 Fintype.card_pos
  have hdB_pos : 0 < dB := Nat.cast_pos.2 Fintype.card_pos
  have hsqB : ((Real.sqrt dB : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) = (dB : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdB_pos.le]
  let e : A → A × A → ℂ := fun a p => if p = (a, a) then 1 else 0
  let f : A → B × B → ℂ := fun a => ((Real.sqrt dB : ℝ) : ℂ)⁻¹ • opVec1 (V a)
  let s : A → ℝ := fun _ => (Real.sqrt dA)⁻¹
  have he : ∀ j k : A, star (e j) ⬝ᵥ e k = if j = k then 1 else 0 := by
    intro j k
    simp only [dotProduct, Pi.star_apply, e]
    rw [Finset.sum_eq_single (j, j)]
    · by_cases hjk : j = k <;> simp [hjk]
    · intro p _ hp; simp [hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hf : ∀ j k : A, star (f j) ⬝ᵥ f k = if j = k then 1 else 0 := by
    intro j k
    have hst : star (f j) = ((Real.sqrt dB : ℝ) : ℂ)⁻¹ • star (opVec1 (V j)) := by
      ext p; simp [f]
    rw [hst, smul_dotProduct, dotProduct_smul, star_opVec1_dot_opVec1, horth j k, smul_eq_mul,
      smul_eq_mul]
    by_cases hjk : j = k
    · subst hjk
      have hne : ((Real.sqrt dB : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hdB_pos).ne'
      have hcard : (Fintype.card B : ℂ) = (dB : ℂ) := rfl
      simp only [↓reduceIte, hcard, ← hsqB]; field_simp
    · simp [hjk]
  have hs_nn : ∀ a : A, 0 ≤ s a := fun _ => inv_nonneg.2 (Real.sqrt_nonneg _)
  have hs_sq : ∑ a : A, s a ^ 2 = 1 := by
    simp only [s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, inv_pow,
      Real.sq_sqrt hdA_pos.le]
    exact mul_inv_cancel₀ hdA_pos.ne'
  let ψ : (A × A) × (B × B) → ℂ := ∑ a : A, (s a : ℂ) • tvec (e a) (f a)
  have hchoi : choiState (krausOp (blockDiagGate V)) = pureMat ψ := by
    rw [choiState_krausOp]
    have hop : opVec (blockDiagGate V) =
        (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ)) • ψ := by
      have hneA : ((Real.sqrt dA : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hdA_pos).ne'
      have hneB : ((Real.sqrt dB : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.sqrt_pos.2 hdB_pos).ne'
      ext ⟨⟨rA, a⟩, ⟨rB, b⟩⟩
      simp only [opVec, blockDiagGate, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply,
        ψ, Pi.smul_apply, Finset.sum_apply, tvec, e, f, opVec1, s, smul_eq_mul,
        Complex.ofReal_inv, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      by_cases h1 : k = a ∧ k = rA
      · rcases h1 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, and_self, one_mul]
        field_simp
      · have hne_p : (rA, a) ≠ (k, k) := fun hp => h1 (by
          rcases Prod.mk.inj hp with ⟨h1', h2'⟩; exact ⟨h2'.symm, h1'.symm⟩)
        simp [h1, hne_p]
    rw [hop]
    ext p q
    simp only [Matrix.smul_apply, pureMat, vecMulVec_apply, Pi.smul_apply, Pi.star_apply,
      smul_eq_mul, Complex.star_def, map_mul, Complex.conj_ofReal]
    have hsqA : ((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dA : ℝ) : ℂ) = (dA : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hdA_pos.le]
    have hD_ne : (Fintype.card A : ℂ) * (Fintype.card B : ℂ) ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
        (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    generalize ψ p = zp
    generalize (starRingEnd ℂ) (ψ q) = zq
    have hprod : ((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) *
        (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ)) =
        (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := by
      calc ((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) *
            (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ))
          = (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dA : ℝ) : ℂ)) *
            (((Real.sqrt dB : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ)) := by ring
        _ = (dA : ℂ) * (dB : ℂ) := by rw [hsqA, hsqB]
        _ = (Fintype.card A : ℂ) * (Fintype.card B : ℂ) := rfl
    calc ((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
          (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) * zp *
            (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) * zq))
        = (((Fintype.card A : ℂ) * (Fintype.card B : ℂ))⁻¹ *
            (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ) *
              (((Real.sqrt dA : ℝ) : ℂ) * ((Real.sqrt dB : ℝ) : ℂ)))) * (zp * zq) := by ring
      _ = zp * zq := by rw [hprod, inv_mul_cancel₀ hD_ne, one_mul]
  have hst : stateRob (choiState (krausOp (blockDiagGate V))) = (Fintype.card A : ℝ) - 1 := by
    rw [hchoi, stateRob_pure_eq hs_nn hs_sq he hf]
    simp only [s, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_pow, inv_pow,
      Real.sq_sqrt hdA_pos.le]
    have h1 : (Fintype.card A : ℝ) ^ 2 * dA⁻¹ = (Fintype.card A : ℝ) := by
      change dA ^ 2 * dA⁻¹ = dA
      rw [sq, mul_assoc, mul_inv_cancel₀ hdA_pos.ne', mul_one]
    rw [h1]
  refine ⟨hst, le_antisymm (hchain.2.2.1.trans hub) (hst ▸ hchain.2.1),
    le_antisymm hub ((hst ▸ hchain.2.1).trans hchain.2.2.1)⟩

private theorem exists_sepCPTP_diagGate_left {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] [Nonempty X] [Nonempty Y]
    {ψ : X × Y → ℂ} (hψ : ∀ p, ‖ψ p‖ = 1) :
    ∃ F : OpMap X Y, IsSepCPTP F ∧
      IsSepCP (krausOp (Matrix.diagonal ψ) + (((Fintype.card X : ℝ) - 1 : ℝ) : ℂ) • F) := by
  let V : X → Matrix Y Y ℂ := fun x => Matrix.diagonal fun y => ψ (x, y)
  have hV : ∀ x, V x ∈ Matrix.unitaryGroup Y ℂ := by
    intro x
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext y
    rw [Pi.star_apply, Complex.star_def, Complex.conj_mul', hψ (x, y), Complex.ofReal_one,
      one_pow]
  have hEq : Matrix.diagonal ψ = blockDiagGate V := by
    ext ⟨x₁, y₁⟩ ⟨x₂, y₂⟩
    simp only [blockDiagGate, V, Matrix.sum_apply, kroneckerMap_apply, Matrix.single_apply,
      Matrix.diagonal_apply]
    rw [Finset.sum_eq_single x₁]
    · by_cases hx : x₁ = x₂ <;> by_cases hy : y₁ = y₂ <;> simp [hx, hy]
    · intro x _ hx; simp [hx]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hEq]
  exact exists_sepCPTP_blockDiagGate hV

/-- **Universal upper bound for every bipartite diagonal unitary**:
for every `φ : A × B → ℂ` with `∀ p, ‖φ p‖ = 1` (e.g. phase oracles, diagonal Clifford+T, or
QAOA cost unitaries), `R_s(diagonal φ) ≤ min(|A|, |B|) - 1`. -/
theorem opSepRob_diagGate_le {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A] [Nonempty B]
    {φ : A × B → ℂ} (hφ : ∀ p, ‖φ p‖ = 1) :
    opSepRob (krausOp (Matrix.diagonal φ)) ≤
      min (Fintype.card A : ℝ) (Fintype.card B : ℝ) - 1 := by
  have htA : 0 ≤ (Fintype.card A : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos (α := A)
    linarith
  have htB : 0 ≤ (Fintype.card B : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ (Fintype.card B : ℝ) := by exact_mod_cast Fintype.card_pos (α := B)
    linarith
  have hL : opSepRob (krausOp (Matrix.diagonal φ)) ≤ (Fintype.card A : ℝ) - 1 :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨htA, exists_sepCPTP_diagGate_left hφ⟩
  have hswap_diag :
      swapMat (Matrix.diagonal φ) = Matrix.diagonal (fun p : B × A => φ (p.2, p.1)) := by
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp only [swapMat, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : (a₁, b₁) = (a₂, b₂)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp
    · have h' : (b₁, a₁) ≠ (b₂, a₂) := fun hb => h (by
        rcases Prod.mk.inj hb with ⟨rfl, rfl⟩; rfl)
      simp [h, h']
  have hR_cert : ∃ F : OpMap A B, IsSepCPTP F ∧
      IsSepCP (krausOp (Matrix.diagonal φ) + (((Fintype.card B : ℝ) - 1 : ℝ) : ℂ) • F) := by
    refine exists_sepCPTP_of_swap ?_
    rw [hswap_diag]
    exact exists_sepCPTP_diagGate_left (fun p => hφ (p.2, p.1))
  have hR : opSepRob (krausOp (Matrix.diagonal φ)) ≤ (Fintype.card B : ℝ) - 1 :=
    csInf_le ⟨0, fun _ h => h.1⟩ ⟨htB, hR_cert⟩
  exact le_sub_iff_add_le.2 (le_min (le_sub_iff_add_le.1 hL) (le_sub_iff_add_le.1 hR))

end MultiplexorsAndDiagonal

end HarrowNielsen
