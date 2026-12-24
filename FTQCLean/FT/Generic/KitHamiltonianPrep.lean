/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianCut
import FTQCLean.FT.Generic.Lemma157CutClose

/-!
# Hamiltonian noise with an operator between two locations

Gottesman, Theorem 15.5 with Section 15.8.3. The fault-path operators of a Hamiltonian model with an
operator inserted before the location `k` are a coherent family (`Kit.ACircuit.IsCutFamily`), if the
locations before `k` come at earlier time steps than the others. So a bound for all coherent
families holds for the Hamiltonian models.

## Main statements

* `HamNoise.HamModel.IsStepwise.isCutFamily`: the fault-path operators of a Hamiltonian model.
* `Kit.ACircuit.CutClose.statDist_of_hamModel`: **the bound for a Hamiltonian model**, from every
  initial state of the physical systems and the bath.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2, Theorem 15.5, Lemmas 15.6 and 15.7, Section 15.8.3, eqs. (15.97)-(15.104).
-/

open Finset Matrix Kronecker

namespace HamNoise.HamModel

open HilbertMB HilbertMB.Kit QHam QCoh CoherentTower NonMarkovianModel

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B Mm Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ} {b : C.Rec}

/-- **The fault-path operator with an operator inserted** before the time step `c`, on the states
with blank cells, as a linear map of the operator. -/
noncomputable def cutL (M : HamModel (kitData C b) H r) (c : ℕ) (Φ : Finset (Fin (n + 2))) :
    Matrix (B → Lb) (B → Lb) ℂ →ₗ[ℂ]
      StateSp (B → Lb) H →L[ℂ] StateSp (C.Rec × (B → Lb)) H where
  toFun U := M.cutW c Φ (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) ∘L
    (blankI b H).toContinuousLinearMap
  map_add' U U' := by
    rw [kronecker_add, matB_add_left, map_add, ContinuousLinearMap.add_comp]
  map_smul' z U := by
    rw [kronecker_smul, matB_smul_left, map_smul, ContinuousLinearMap.smul_comp]
    rfl

variable {M : HamModel (kitData C b) H r} {c k : ℕ}

theorem sum_cutL (hcs : c ≤ M.steps) (U : Matrix (B → Lb) (B → Lb) ℂ) :
    ∑ Φ, M.cutL c Φ U = M.cutEv c (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1) ∘L
      (blankI b H).toContinuousLinearMap := by
  rw [← M.sum_cutW hcs, LinearMap.sum_apply, ContinuousLinearMap.finsetSum_comp]
  rfl

/-- **The fault paths of a Hamiltonian model** (Gottesman, Lemma 15.6): with coupling terms of norm
at most `η`, at most `m` of them at each location, and a time step `c` that separates the first `k`
locations from the others, the fault-path operators with an operator before the location `k` are a
coherent family with the rate `m η`. -/
theorem IsStepwise.isCutFamily (hM : M.IsStepwise)
    (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) (hcs : c ≤ M.steps) (hk : k ≤ n + 2)
    {η : ℝ} {m : ℕ} (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) : C.IsCutFamily k (M.cutL c) (m * η) := by
  have hV : ∀ {U : Matrix (B → Lb) (B → Lb) ℂ}, Uᴴ * U = 1 →
      (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) (1 : H →L[ℂ] H)) ∈
        unitary (CoherentTower.Op _ H) := fun hU => matB_one_mem_unitary (by
    rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, one_mul, hU,
      one_kronecker_one])
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  refine ⟨fun U Φ h => hM.cutW_mem_tensSp_cutSpan hc hcs hk U Φ h, fun U hU T => ?_,
    fun U hU h => ?_⟩
  · have h3 : ∑ Φ with T ⊆ Φ, M.cutL c Φ U = (∑ Φ with T ⊆ Φ, M.cutW c Φ
        (matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) 1)) ∘L (blankI b H).toContinuousLinearMap := by
      rw [ContinuousLinearMap.finsetSum_comp]
      rfl
    rw [h3]
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _)
        (LinearIsometry.norm_toContinuousLinearMap_le _)).trans
          ((hM.isLocallyBounded_cutW hcs hη (hV hU) T).trans
            (prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_)))
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.2 (hm i)) hη0
  · rw [sum_cutL hcs]
    exact (ContinuousLinearMap.norm_map_of_mem_unitary (hM.cutEv_mem_unitary hcs (hV hU)) _).trans
      ((blankI b H).norm_map h)

end HamNoise.HamModel

namespace HilbertMB.Kit.ACircuit

open QHam QCoh CoherentTower NonMarkovianModel HamNoise

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] [Fintype Out] [DecidableEq Out] {C : ACircuit A n B Mm Out}

/-- **Hamiltonian noise from every initial state** (Gottesman, Definition 15.2 and Theorem 15.5): if
every coherent family of the rate `m η` that allows an operator before the location `k` is within
`ε` of `τ`, then for every Hamiltonian model of the circuit with coupling terms of norm at most `η`
and at most `m` of them at each location, in which a time step `c` separates the first `k` locations
from the others, the outcome distribution is within `ε` of `τ`, from every state of the systems and
the bath. -/
theorem CutClose.statDist_of_hamModel {k : ℕ} {η ε : ℝ} {m : ℕ} {τ : Out → ℝ}
    (h : CutClose.{w} C k (m * η) τ ε) {H : Type w} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {r : ℕ} {b : C.Rec} {M : HamNoise.HamModel (kitData C b) H r}
    (hM : M.IsStepwise) {c : ℕ} (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k)
    (hcs : c ≤ M.steps) (hk : k ≤ n + 2) (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m) {h₀ : StateSp (B → Lb) H} (h1 : ‖h₀‖ = 1) :
    statDist (outDistQ C.readR (M.evolution (blankI b H h₀))) τ ≤ ε := by
  have h2 := h _ _ _ (hM.isCutFamily hc hcs hk hη hm) h₀ h1
  rw [HamNoise.HamModel.sum_cutL hcs, one_kronecker_one, matB_one, hM.cutEv_one hcs] at h2
  exact h2

end HilbertMB.Kit.ACircuit
