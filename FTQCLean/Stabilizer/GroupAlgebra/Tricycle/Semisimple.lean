/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Tricycle.Code
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# Distributivity of tricycle kernels over semisimple group algebras `K[N]`

Menon et al., *Magic tricycles*, arXiv:2508.10714v2, proof of Thm. `thm::dzdx`, states the
distributivity lemma

  `ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`

over `R = 𝔽₂[N]` for `T_A = A₁ ⊗_R I ⊗_R I`, `T_B = I ⊗_R B₁ ⊗_R I`, `T_C = I ⊗_R I ⊗_R C₁`.
While the lemma fails over `𝔽₂[ℤ₂ × ℤ₂]` (`Tricycle.Counterexample.not_ker_inf_sup_eq` in
`Stabilizer/GroupAlgebra/Tricycle/Distributivity.lean`), the proof via an `R`-linear projection onto
`ker A₁` goes through whenever `R = K[N]` is semisimple, i.e., `(Fintype.card N : K) ≠ 0` (Maschke's
theorem). In particular, over `𝔽₂[N]` (or any characteristic-`2` field `K` such as `𝔽_{2^k}`),
the distributivity lemma holds for **every** finite abelian group `N` of odd order.

## Main statements

* `Tricycle.ker_inf_sup_eq_of_exists_proj`: over any commutative ring `R`, if `ker A₁` admits an
  `R`-linear projection, then
  `ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`.
* `Tricycle.exists_proj_addMonoidAlgebra`: Maschke averaging constructs an `R`-linear projection
  onto every `R`-submodule of `α → K[N]` whenever `(Fintype.card N : K) ≠ 0`.
* `Tricycle.ker_inf_sup_eq_addMonoidAlgebra`: the distributivity lemma over `K[N]` whenever
  `(Fintype.card N : K) ≠ 0`.
* `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_of_odd`: the distributivity lemma over `𝔽₂[N]` for
  every finite abelian group `N` of odd order (`Odd (Fintype.card N)`).
* `Tricycle.ker_inf_sup_eq_addMonoidAlgebra_charTwo`: the distributivity lemma over `K[N]` for
  every characteristic-`2` field `K` (e.g. `𝔽_{2^k}`) and every finite abelian group `N` of odd
  order.
-/

open Matrix
open scoped Kronecker

namespace Tricycle

section GeneralRing

private theorem kronecker_one_one_mulVec {R α β γ : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq β] [DecidableEq γ]
    (M : Matrix α α R) (v : (α × β) × γ → R) (a : α) (b : β) (c : γ) :
    (((M ⊗ₖ (1 : Matrix β β R)) ⊗ₖ (1 : Matrix γ γ R)) *ᵥ v) ((a, b), c) =
      (M *ᵥ fun a' => v ((a', b), c)) a := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply]
  refine Finset.sum_congr rfl fun a' _ => ?_
  rw [Finset.sum_eq_single b]
  · rw [Finset.sum_eq_single c]
    · simp
    · intro c' _ hc'; simp [Ne.symm hc']
    · simp
  · intro b' _ hb'
    exact Finset.sum_eq_zero fun c' _ => by simp [Ne.symm hb']
  · simp

/-- **Distributivity from an `R`-linear projection onto `ker A₁`** (arXiv:2508.10714, Lemma in
the proof of Thm. `thm::dzdx`, over any commutative ring `R`): if `ker A₁` admits an `R`-linear
projection `π : (α → R) →ₗ[R] (α → R)`, then
`ker T_A ∩ (ker T_B + ker T_C) = (ker T_A ∩ ker T_B) + (ker T_A ∩ ker T_C)`. -/
theorem ker_inf_sup_eq_of_exists_proj {R α β γ : Type*} [CommRing R]
    [Fintype α] [Fintype β] [Fintype γ] [DecidableEq α] [DecidableEq β] [DecidableEq γ]
    (A₁ : Matrix α α R) (B₁ : Matrix β β R) (C₁ : Matrix γ γ R)
    (hproj : ∃ π : (α → R) →ₗ[R] (α → R),
      (∀ u, π u ∈ LinearMap.ker A₁.mulVecLin) ∧
      (∀ u ∈ LinearMap.ker A₁.mulVecLin, π u = u)) :
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  intro TA TB TC
  obtain ⟨π, hmem, hfix⟩ := hproj
  set P : Matrix α α R := LinearMap.toMatrix' π with hP
  have hP_mulVec : ∀ u : α → R, P *ᵥ u = π u := fun u => by
    rw [hP, ← Matrix.mulVecLin_apply, LinearMap.mulVecLin_toMatrix']
  have hAP : A₁ * P = 0 := by
    apply Matrix.mulVecLin_injective
    refine LinearMap.ext fun u => ?_
    rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, Matrix.zero_mulVec, ← Matrix.mulVec_mulVec,
      hP_mulVec]
    exact hmem u
  set Pr : Matrix ((α × β) × γ) ((α × β) × γ) R := (P ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1 with hPr
  have hTAPr : TA * Pr = 0 := by
    simp only [TA, hPr, ← Matrix.mul_kronecker_mul, hAP, mul_one, Matrix.zero_kronecker]
  have hTB : TB * Pr = Pr * TB := by
    simp only [TB, hPr, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  have hTC : TC * Pr = Pr * TC := by
    simp only [TC, hPr, ← Matrix.mul_kronecker_mul, mul_one, one_mul]
  refine inf_sup_eq_of_proj _ _ _ Pr.mulVecLin ?_ ?_ ?_ ?_
  · intro v
    simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTAPr,
      Matrix.zero_mulVec]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv
    funext ⟨⟨a, b⟩, c⟩
    rw [Matrix.mulVecLin_apply, hPr, kronecker_one_one_mulVec, hP_mulVec]
    have hu : (fun a' => v ((a', b), c)) ∈ LinearMap.ker A₁.mulVecLin := by
      rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
      funext a'
      have h0 := congrFun hv ((a', b), c)
      dsimp only [TA] at h0
      rw [kronecker_one_one_mulVec] at h0
      exact h0
    exact congrFun (hfix _ hu) a
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTB, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]
  · intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hv ⊢
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, hTC, ← Matrix.mulVec_mulVec, hv,
      Matrix.mulVec_zero]

end GeneralRing

section SemisimpleGroupAlgebra

/-- **Maschke averaging for `AddMonoidAlgebra K N`**: if `K` is a field and `N` is a finite
abelian group with `(Fintype.card N : K) ≠ 0`, then every `K[N]`-submodule `S` of `α → K[N]`
admits a `K[N]`-linear projection onto `S`. -/
theorem exists_proj_addMonoidAlgebra {K N α : Type*} [Field K] [AddCommGroup N] [Fintype N]
    (hN : (Fintype.card N : K) ≠ 0)
    (S : Submodule (AddMonoidAlgebra K N) (α → AddMonoidAlgebra K N)) :
    ∃ π : (α → AddMonoidAlgebra K N) →ₗ[AddMonoidAlgebra K N] (α → AddMonoidAlgebra K N),
      (∀ u, π u ∈ S) ∧ (∀ u ∈ S, π u = u) := by
  classical
  let R := AddMonoidAlgebra K N
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl (S.restrictScalars K)
  let p₀ : (α → R) →ₗ[K] (α → R) :=
    (S.restrictScalars K).subtype.comp (Submodule.projectionOnto _ _ hq)
  have hp₀_mem : ∀ u, p₀ u ∈ S := fun u => (Submodule.projectionOnto _ _ hq u).property
  have hp₀_fix : ∀ u ∈ S, p₀ u = u := fun u hu =>
    congrArg Subtype.val (Submodule.projectionOnto_apply_left hq ⟨u, hu⟩)
  let e : N → R := fun g => AddMonoidAlgebra.single g (1 : K)
  have he_mul : ∀ g h : N, e g * e h = e (g + h) := fun g h => by
    dsimp only [e]
    rw [AddMonoidAlgebra.single_mul_single, one_mul]
  have he_zero : e 0 = 1 := (AddMonoidAlgebra.one_def).symm
  let c : K := (Fintype.card N : K)⁻¹
  let f : (α → R) → (α → R) := fun u => c • ∑ g : N, e g • p₀ (e (-g) • u)
  have hf_add : ∀ u v, f (u + v) = f u + f v := fun u v => by
    simp only [f, smul_add, map_add, Finset.sum_add_distrib]
  have hf_smul_K : ∀ (k : K) (u : α → R), f (k • u) = k • f u := fun k u => by
    have hcomm : ∀ (r : R) (w : α → R), r • (k • w) = k • (r • w) := fun r w => by
      funext a; simp only [Pi.smul_apply, smul_eq_mul, Algebra.mul_smul_comm]
    simp only [f]
    have hsum : ∑ g : N, e g • p₀ (e (-g) • (k • u)) = k • ∑ g : N, e g • p₀ (e (-g) • u) := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun g _ => ?_
      rw [hcomm, map_smul, hcomm]
    rw [hsum, smul_comm c k]
  have hf_smul_e : ∀ (h : N) (u : α → R), f (e h • u) = e h • f u := fun h u => by
    have hcomm : ∀ (w : α → R), c • (e h • w) = e h • (c • w) := fun w => by
      funext a; simp only [Pi.smul_apply, smul_eq_mul, Algebra.mul_smul_comm]
    simp only [f]
    rw [← hcomm]
    congr 1
    rw [Finset.smul_sum, ← Equiv.sum_comp (Equiv.addRight h)]
    refine Finset.sum_congr rfl fun g _ => ?_
    simp only [Equiv.coe_addRight, smul_smul, he_mul]
    rw [show -(g + h) + h = -g by abel, show g + h = h + g by rw [add_comm]]
  have hr_decomp : ∀ r : R, r = ∑ h : N, (r.coeff h) • e h := fun r => by
    have h1 := AddMonoidAlgebra.sum_coeff_single r
    rw [Finsupp.sum_fintype _ _ (fun _ => by simp)] at h1
    conv_lhs => rw [← h1]
    refine Finset.sum_congr rfl fun h _ => ?_
    dsimp only [e]
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
  have hf_smul : ∀ (r : R) (u : α → R), f (r • u) = r • f u := fun r u => by
    conv_lhs => rw [hr_decomp r]
    conv_rhs => rw [hr_decomp r]
    rw [Finset.sum_smul, Finset.sum_smul]
    have hsum : ∀ s : Finset N,
        f (∑ h ∈ s, (r.coeff h • e h) • u) = ∑ h ∈ s, (r.coeff h • e h) • f u := by
      intro s
      induction s using Finset.induction with
      | empty =>
        simp only [Finset.sum_empty]
        have := hf_smul_K 0 0
        simpa using this
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, hf_add, ih]
        congr 1
        rw [smul_assoc, hf_smul_K, hf_smul_e, ← smul_assoc]
    exact hsum Finset.univ
  refine ⟨{ toFun := f, map_add' := hf_add, map_smul' := hf_smul }, ?_, ?_⟩
  · intro u
    change c • ∑ g : N, e g • p₀ (e (-g) • u) ∈ S
    have hS : ∑ g : N, e g • p₀ (e (-g) • u) ∈ S :=
      Submodule.sum_mem _ fun g _ => S.smul_mem (e g) (hp₀_mem _)
    have hK : c • (∑ g : N, e g • p₀ (e (-g) • u)) =
        (algebraMap K R c) • (∑ g : N, e g • p₀ (e (-g) • u)) := by
      funext a; simp [Algebra.smul_def]
    rw [hK]
    exact S.smul_mem _ hS
  · intro u hu
    change c • ∑ g : N, e g • p₀ (e (-g) • u) = u
    have hterm : ∀ g : N, e g • p₀ (e (-g) • u) = u := fun g => by
      rw [hp₀_fix _ (S.smul_mem _ hu), smul_smul, he_mul, add_neg_cancel, he_zero, one_smul]
    simp only [hterm, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul K, smul_smul,
      c, inv_mul_cancel₀ hN, one_smul]

/-- **The distributivity lemma over `K[N]` whenever `(Fintype.card N : K) ≠ 0`** (arXiv:2508.10714,
Lemma in the proof of Thm. `thm::dzdx`, corrected to semisimple group algebras via Maschke's
theorem). -/
theorem ker_inf_sup_eq_addMonoidAlgebra {K N α β γ : Type*} [Field K] [AddCommGroup N]
    [Fintype N] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (hN : (Fintype.card N : K) ≠ 0)
    (A₁ : Matrix α α (AddMonoidAlgebra K N)) (B₁ : Matrix β β (AddMonoidAlgebra K N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra K N)) :
    let R := AddMonoidAlgebra K N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin :=
  ker_inf_sup_eq_of_exists_proj A₁ B₁ C₁
    (exists_proj_addMonoidAlgebra hN (LinearMap.ker A₁.mulVecLin))

/-- **The distributivity lemma over `𝔽₂[N]` for every finite abelian group `N` of odd order**
(arXiv:2508.10714, Lemma in the proof of Thm. `thm::dzdx`; complements the counterexample over
`𝔽₂[ℤ₂ × ℤ₂]` in `Tricycle.Counterexample.not_ker_inf_sup_eq`). -/
theorem ker_inf_sup_eq_addMonoidAlgebra_of_odd {N α β γ : Type*} [AddCommGroup N]
    [Fintype N] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (hN : Odd (Fintype.card N))
    (A₁ : Matrix α α (AddMonoidAlgebra F2 N)) (B₁ : Matrix β β (AddMonoidAlgebra F2 N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra F2 N)) :
    let R := AddMonoidAlgebra F2 N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  have hne : (Fintype.card N : F2) ≠ 0 := by
    obtain ⟨k, hk⟩ := hN
    rw [hk]
    push_cast
    have h2 : (2 : F2) = 0 := rfl
    rw [h2, zero_mul, zero_add]
    exact one_ne_zero
  exact ker_inf_sup_eq_addMonoidAlgebra hne A₁ B₁ C₁

/-- **The distributivity lemma over `K[N]` for every characteristic-`2` field `K` (such as
`𝔽_{2^k}`) and every finite abelian group `N` of odd order** (arXiv:2508.10714). -/
theorem ker_inf_sup_eq_addMonoidAlgebra_charTwo {K N α β γ : Type*} [Field K] [CharP K 2]
    [AddCommGroup N] [Fintype N] [Fintype α] [Fintype β] [Fintype γ]
    [DecidableEq α] [DecidableEq β] [DecidableEq γ] (hN : Odd (Fintype.card N))
    (A₁ : Matrix α α (AddMonoidAlgebra K N)) (B₁ : Matrix β β (AddMonoidAlgebra K N))
    (C₁ : Matrix γ γ (AddMonoidAlgebra K N)) :
    let R := AddMonoidAlgebra K N
    let TA : Matrix ((α × β) × γ) ((α × β) × γ) R := (A₁ ⊗ₖ (1 : Matrix β β R)) ⊗ₖ 1
    let TB : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ B₁) ⊗ₖ 1
    let TC : Matrix ((α × β) × γ) ((α × β) × γ) R := ((1 : Matrix α α R) ⊗ₖ 1) ⊗ₖ C₁
    LinearMap.ker TA.mulVecLin ⊓ (LinearMap.ker TB.mulVecLin ⊔ LinearMap.ker TC.mulVecLin) =
      LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TB.mulVecLin ⊔
        LinearMap.ker TA.mulVecLin ⊓ LinearMap.ker TC.mulVecLin := by
  have hne : (Fintype.card N : K) ≠ 0 := by
    obtain ⟨k, hk⟩ := hN
    rw [hk]
    push_cast
    rw [CharTwo.two_eq_zero, zero_mul, zero_add]
    exact one_ne_zero
  exact ker_inf_sup_eq_addMonoidAlgebra hne A₁ B₁ C₁

end SemisimpleGroupAlgebra

end Tricycle
