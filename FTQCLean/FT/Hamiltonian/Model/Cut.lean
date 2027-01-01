/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.NonMarkovian.Cut
import FTQCLean.FT.Hamiltonian.Model.Form

/-!
# The Hamiltonian noise model with an operator inserted between two time steps

Gottesman, Section 15.8.3. In a computation with Hamiltonian noise the first time steps prepare the
encoded state `|0…0⟩`. To follow the computation from another encoded state, an operator `V` is
inserted before the time step `c` of a model of Definition 15.2. The fault-path operators with `V`
inserted are linear in `V` and sum to the evolution with `V` inserted; without an operator this is
the evolution of the model. For a unitary `V` they have the rates of Lemma 15.6. The operator of
`Φ` performs the ideal circuit outside `Φ`, before and after `V`.

## Main definitions

* `HamNoise.HamModel.cutEv`: the evolution with an operator inserted.
* `HamNoise.HamModel.cutW`: **its fault-path operators.**

## Main statements

* `HamNoise.HamModel.sum_cutW`: they sum to the evolution with the operator inserted.
* `HamNoise.HamModel.IsStepwise.cutEv_one`: without an operator it is the evolution of the model.
* `HamNoise.HamModel.IsStepwise.isLocallyBounded_cutW`: **the bound of Lemma 15.6.**
* `HamNoise.HamModel.IsStepwise.cutW_mem_tensSp`: **the form of the fault paths** (eq. (15.59));
  `HamNoise.HamModel.IsStepwise.cutW_mem_tensSp_of_mem`: the same for coupling terms that may act
  at several locations.

The statements are for terms that are continuous on each time step.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2, Lemma 15.6 and Theorem 15.5, eqs. (15.33)-(15.42), (15.59).
-/

open Matrix Finset

namespace QHam

open CoherentTower NonMarkovianModel

variable {X : Type} [Fintype X] [DecidableEq X] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The adjoint of an operator on the computer. -/
theorem star_matB_one (M : Matrix X X ℂ) :
    star (matB M (1 : H →L[ℂ] H)) = matB Mᴴ 1 := by
  rw [ContinuousLinearMap.star_eq_adjoint, eq_comm, ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ Φ
  simp only [PiLp.inner_apply, matB_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, one_apply_eq_self, conjTranspose_apply]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  simp

/-- A unitary matrix is a unitary operator of computer and bath. -/
theorem matB_one_mem_unitary {M : Matrix X X ℂ} (hM : Mᴴ * M = 1) :
    matB M (1 : H →L[ℂ] H) ∈ unitary (CoherentTower.Op X H) := by
  rw [Unitary.mem_iff, star_matB_one, matB_mul, matB_mul, hM, mul_eq_one_comm.1 hM, one_mul,
    matB_one]
  exact ⟨rfl, rfl⟩

end QHam

namespace HamNoise

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit FaultPathExpansion

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r) (c : ℕ)

/-- **The evolution of the model with an operator inserted before the time step `c`**, as a linear
map of the operator. -/
noncomputable def cutEv : CoherentTower.Op I.X H →ₗ[ℂ] CoherentTower.Op I.X H :=
  cutEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps c univ

/-- **The fault-path operators of the model with an operator inserted before the time step `c`**, as
linear maps of the operator. -/
noncomputable def cutW (Φ : Finset I.Loc) : CoherentTower.Op I.X H →ₗ[ℂ] CoherentTower.Op I.X H :=
  NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps c
    (Φ.map Function.Embedding.some)

variable {c}

/-- The coupling terms without a location do not change the evolution over a time step. -/
theorem stepEvolution_insert_none (Ξ : Finset (Option I.Loc)) {j : ℕ} (hj : j < M.steps) :
    stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc (insert none Ξ) j =
      stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ j := by
  refine timeOrderedExp_congr_Ico fun s hs => ?_
  simp only [sum_blockTerms]
  refine congrArg _ (sum_congr rfl fun a _ => ?_)
  by_cases ha : M.cloc j a = none
  · simp [M.cloc_none j hj a ha s hs]
  · simp [mem_insert, ha]

/-- The coupling terms without a location do not change the evolution. -/
theorem cutEvolution_insert_none (hc : c ≤ M.steps) (Ξ : Finset (Option I.Loc)) :
    cutEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps c (insert none Ξ) =
      cutEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps c Ξ := by
  unfold cutEvolution
  rw [tprod_congr fun j (hj : j < M.steps - c) =>
      M.stepEvolution_insert_none Ξ (show c + j < M.steps by omega),
    tprod_congr fun j hj => M.stepEvolution_insert_none Ξ (hj.trans_le hc)]

/-- A fault path through the coupling terms without a location vanishes. -/
theorem cutW_eq_zero_of_none_mem (hc : c ≤ M.steps) {Ω : Finset (Option I.Loc)} (h : none ∈ Ω) :
    NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps c Ω = 0 :=
  sum_powerset_smul_eq_zero (M.cutEvolution_insert_none hc) h

/-- **The fault-path operators sum to the evolution with the operator inserted** (eq. (15.33)). -/
theorem sum_cutW (hc : c ≤ M.steps) : ∑ Φ, M.cutW c Φ = M.cutEv c := by
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc M.steps c)
    fun _ => M.cutW_eq_zero_of_none_mem hc
  simp only [filter_true] at h
  rw [cutEv, ← NonMarkovianLimit.sum_cutW, h]
  rfl

variable {M}

namespace IsStepwise

/-- **Without an operator the evolution is the one of the model.** -/
theorem cutEv_one (hM : M.IsStepwise) (hc : c ≤ M.steps) : M.cutEv c 1 = M.evolution := by
  rw [← M.sum_cutW hc, ← M.sum_W, LinearMap.sum_apply]
  refine sum_congr rfl fun Φ _ => ?_
  rw [cutW, cutW_apply, hM.W_eq_limitW, limitW]
  exact sum_congr rfl fun Ξ _ => by rw [cutEvolution_one _ _ _ _ hc]

/-- **The evolution with a unitary operator inserted is unitary.** -/
theorem cutEv_mem_unitary (hM : M.IsStepwise) (hc : c ≤ M.steps) {V : CoherentTower.Op I.X H}
    (hV : V ∈ unitary (CoherentTower.Op I.X H)) :
    M.cutEv c V ∈ unitary (CoherentTower.Op I.X H) :=
  cutEvolution_mem_unitary hc M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) M.hSB_isSelfAdjoint
    hM.HS_stepwise hM.matB_HB_stepwise hM.hSB_stepwise univ hV

/-- **The fault-path operators with a unitary operator inserted are locally bounded** (Lemma 15.6,
eq. (15.42)): with coupling terms of norm at most `η`, the rate of a location is `η` times the
number of its coupling terms. -/
theorem isLocallyBounded_cutW (hM : M.IsStepwise) (hc : c ≤ M.steps) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) {V : CoherentTower.Op I.X H}
    (hV : V ∈ unitary (CoherentTower.Op I.X H)) :
    IsLocallyBounded (fun Φ => M.cutW c Φ V) fun l => locCount M.cloc M.steps (some l) * η := by
  intro S
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    rw [Subsingleton.elim (∑ Φ with S ⊆ Φ, M.cutW c Φ V) 0, norm_zero]
    exact prod_nonneg fun l _ => by positivity
  have h := NonMarkovianLimit.isLocallyBounded_cutW (cloc := M.cloc) M.one_le_steps hc
    M.HS_isSelfAdjoint (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s))
    M.hSB_isSelfAdjoint hM.HS_stepwise hM.matB_HB_stepwise hM.hSB_stepwise hη hV
    (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ h0 => by
    rw [M.cutW_eq_zero_of_none_mem hc h0, LinearMap.zero_apply], prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The form of the fault paths with an operator inserted**, for coupling terms `h` with labels
`cl` that may act at several locations. Let the terms with a label in `Ω` act at locations of `Φ`,
let `S₁ l` and `S₂ l` be amplitudes before the last locations `l`, such that the ideal evolution of
a location outside `Φ`, and every operator at a location of `Φ`, map the amplitudes before a
location to those after it, and let `V` map the amplitudes `S₁` before the time step `c` to the
amplitudes `S₂`. Then the fault-path operator of `Ω` with `V` inserted maps the states with
amplitudes `S₁` before all locations to states with amplitudes `S₂` after them. -/
theorem cutW_mem_tensSp_of_mem (hM : M.IsStepwise) (hI : I.IsLocal) (hc : c ≤ M.steps) {r' : ℕ}
    {h : Fin (r' + 1) → ℝ → CoherentTower.Op I.X H}
    (hh : ∀ a, IsStepwiseContinuous (h a) M.steps) {E : Type*} [DecidableEq E]
    {cl : ℕ → Fin (r' + 1) → E} {Ω : Finset E} {Φ : Finset I.Loc}
    (hΩ : ∀ j < M.steps, ∀ a, cl j a ∈ Ω → ∀ s ∈ Set.Ico (0 : ℝ) 1,
      h a (j + s) ∈ tensAlg H (M.badAlg Φ (M.layer j)))
    {S₁ S₂ : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood₁ : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S₁ (i :: l),
      M.idealOp i *ᵥ ξ ∈ S₁ l)
    (hbad₁ : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S₁ (i :: l), A *ᵥ ξ ∈ S₁ l)
    (hgood₂ : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S₂ (i :: l),
      M.idealOp i *ᵥ ξ ∈ S₂ l)
    (hbad₂ : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S₂ (i :: l), A *ᵥ ξ ∈ S₂ l) {V : Matrix I.X I.X ℂ}
    (hV : ∀ ξ ∈ S₁ (M.rest c), V *ᵥ ξ ∈ S₂ (M.rest c)) {Ψ : StateSp I.X H}
    (hΨ : Ψ ∈ tensSp H (S₁ I.prog)) :
    NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) h cl M.steps c Ω (matB V 1) Ψ ∈
      tensSp H (S₂ []) := by
  rw [cutW_apply, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hsub := fun j (hj : j < M.steps) a (ha : cl j a ∈ Ξ) => hΩ j hj a (mem_powerset.1 hΞ ha)
  have h1 := hM.stepEvolution_tprod_mem_tensSp_of_mem hI hh hsub hgood₁ hbad₁ (a := 0) (n := c)
    (by omega) (M.rest_zero ▸ hΨ)
  rw [Nat.zero_add] at h1
  have h2 := matB_mul_mem_tensSp (𝒴 := ⊥) (G := V) (F' := S₂ (M.rest c)) (fun B hB ξ hξ => by
    obtain ⟨z, rfl⟩ := Algebra.mem_bot.1 hB
    rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_mulVec]
    exact Submodule.smul_mem _ z (hV ξ hξ)) (one_mem _) h1
  have h3 := hM.stepEvolution_tprod_mem_tensSp_of_mem hI hh hsub hgood₂ hbad₂ (a := c)
    (n := M.steps - c) (by omega) h2
  rw [Nat.add_sub_cancel' hc, M.rest_steps] at h3
  refine zsmul_mem ?_ _
  rw [cutEvolution_apply]
  simp only [Nat.zero_add, mul_one] at h3
  exact h3

/-- **The form of the fault paths with an operator inserted** (eq. (15.59)). Let `S₁ l` and `S₂ l`
be amplitudes before the last locations `l`, such that the ideal evolution of a location outside
`Φ`, and every operator at a location of `Φ`, map the amplitudes before a location to those after
it, and let `V` map the amplitudes `S₁` before the time step `c` to the amplitudes `S₂`. Then the
fault-path operator of `Φ` with `V` inserted maps the states with amplitudes `S₁` before all
locations to states with amplitudes `S₂` after them. -/
theorem cutW_mem_tensSp (hM : M.IsStepwise) (hI : I.IsLocal) (hc : c ≤ M.steps)
    {Φ : Finset I.Loc} {S₁ S₂ : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood₁ : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S₁ (i :: l),
      M.idealOp i *ᵥ ξ ∈ S₁ l)
    (hbad₁ : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S₁ (i :: l), A *ᵥ ξ ∈ S₁ l)
    (hgood₂ : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S₂ (i :: l),
      M.idealOp i *ᵥ ξ ∈ S₂ l)
    (hbad₂ : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S₂ (i :: l), A *ᵥ ξ ∈ S₂ l) {V : Matrix I.X I.X ℂ}
    (hV : ∀ ξ ∈ S₁ (M.rest c), V *ᵥ ξ ∈ S₂ (M.rest c)) {Ψ : StateSp I.X H}
    (hΨ : Ψ ∈ tensSp H (S₁ I.prog)) :
    M.cutW c Φ (matB V 1) Ψ ∈ tensSp H (S₂ []) :=
  hM.cutW_mem_tensSp_of_mem hI hc hM.hSB_stepwise (fun _ hj _ ha _ hs => M.hSB_mem_badAlg hI
    (Ξ := Φ.map Function.Embedding.some) (fun i hi => by simpa using hi) hj ha hs)
    hgood₁ hbad₁ hgood₂ hbad₂ hV hΨ

end IsStepwise

end HamModel

end HamNoise
