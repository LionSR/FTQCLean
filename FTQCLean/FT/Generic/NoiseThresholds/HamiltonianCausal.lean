/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.HamiltonianCut
import FTQCLean.FT.Hamiltonian.Model.RegularityTimeOrdered

/-!
# Causality of the Hamiltonian model of a circuit over an alphabet

Gottesman, Definition 15.2 and Theorem 15.5. In a Hamiltonian model of a circuit the outcomes are
written coherently into noiseless cells. A location acts on its own cell and on its systems,
controlled by the cells of the earlier time steps; its coupling to the bath acts there too. So the
time steps from `c` on do not change the cells of the locations of the earlier time steps: they
commute with every operator that is diagonal in these cells. The evolution with an operator `V`
inserted before the time step `c` is `S V P`, with `S` the unitary evolution from `c` on and `P` the
evolution before `c`. The weight of a set of records of the earlier locations is therefore the same
after the whole evolution as at the cut.

The evolution before `c` is itself a sum of fault-path operators with the rates of Lemma 15.6, whose
values on the states with blank cells have the amplitudes of the fault runs of the first locations.

## Main definitions

* `HamNoise.recDiag`: the operator diagonal in the cells, multiplying by a function of the record.
* `HamNoise.HamModel.preEv`: the evolution before the time step `c`.
* `HamNoise.HamModel.preW`: its fault-path operators.

## Main statements

* `HamNoise.HamModel.IsStepwise.commute_stepEvolution`: **a time step from `c` on commutes with the
  operators diagonal in the cells of the earlier locations.**
* `HamNoise.HamModel.IsStepwise.cutW_recDiag_mul`: the fault-path operators with an operator
  inserted at `c` commute with them.
* `HamNoise.HamModel.IsStepwise.norm_recDiag_cutEv`: **the weight of a set of records of the
  earlier locations is the same after the evolution as at the cut.**
* `HamNoise.HamModel.sum_preW`, `HamNoise.HamModel.IsStepwise.isLocallyBounded_preW`,
  `HamNoise.HamModel.IsStepwise.preW_mem_tensSp`: the fault-path operators of the evolution before
  the cut, their rates and their form.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2, Lemma 15.6 and Theorem 15.5.
-/

open Matrix Finset
open scoped Kronecker

namespace QHam.Cell

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- **An operator at a cell commutes with a diagonal operator that does not see the cell.** -/
theorem op_mul_diagonal (c : Cell X Y R) (N : R → Matrix Y Y ℂ) {χ : X → ℂ}
    (h : ∀ x y, χ (c.set x y) = χ x) : c.op N * diagonal χ = diagonal χ * c.op N := by
  ext x x'
  rw [mul_diagonal, diagonal_mul, op_apply]
  split_ifs with hx
  · have h1 : χ x' = χ x := by rw [← hx, h]
    rw [h1, mul_comm]
  · rw [zero_mul, mul_zero]

end QHam.Cell

namespace HamNoise

open HilbertMB HilbertMB.Kit HilbertMB.Kit.ACircuit QHam QCoh CoherentTower NonMarkovianModel
  NonMarkovianLimit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] {C : ACircuit A n B Mm Out}

/-- **The operator diagonal in the cells** that multiplies by a function of the record. -/
noncomputable def recDiag (χ : C.Rec → ℂ) : Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ :=
  diagonal fun p => χ p.1

/-- An operator diagonal in the cells commutes with an operator on the systems. -/
theorem recDiag_mul_one_kronecker (χ : C.Rec → ℂ) (U : Matrix (B → Lb) (B → Lb) ℂ) :
    recDiag χ * ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) =
      ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ U) * recDiag χ := by
  ext ⟨o, x⟩ ⟨o', x'⟩
  rw [recDiag, mul_diagonal, diagonal_mul, kroneckerMap_apply]
  by_cases ho : o = o'
  · subst ho
    rw [one_apply_eq, one_mul, mul_comm]
  · rw [one_apply_ne ho, zero_mul, zero_mul, mul_zero]

theorem recDiag_mul (χ χ' : C.Rec → ℂ) : recDiag χ * recDiag χ' = recDiag (χ * χ') := by
  rw [recDiag, recDiag, recDiag, diagonal_mul_diagonal]
  rfl

theorem recDiag_one : recDiag (1 : C.Rec → ℂ) = 1 := diagonal_one

theorem recDiag_add (χ χ' : C.Rec → ℂ) : recDiag (χ + χ') = recDiag χ + recDiag χ' := by
  rw [recDiag, recDiag, recDiag, diagonal_add]
  rfl

/-- An operator diagonal in the cells, applied to a state of computer and bath. -/
theorem matB_recDiag_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (χ : C.Rec → ℂ) (Ψ : StateSp (C.Rec × (B → Lb)) H) (p : C.Rec × (B → Lb)) :
    matB (recDiag χ) (1 : H →L[ℂ] H) Ψ p = χ p.1 • Ψ p := by
  rw [matB_apply, sum_eq_single p (fun q _ hq => by
    rw [recDiag, diagonal_apply_ne _ (Ne.symm hq), zero_smul]) (by simp)]
  simp [recDiag]

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  {b : C.Rec} {M : HamModel (kitData C b) H r} {c k : ℕ}

/-- **A function of the cells of the locations before the time step `c`**: changing the cell of a
later location does not change it. -/
def SeesBefore (M : HamModel (kitData C b) H r) (c : ℕ) (χ : C.Rec → ℂ) : Prop :=
  ∀ (o : C.Rec) (l : Fin (n + 2)) (y : A.O (C.prog.sh l)), c ≤ M.time l →
    χ (Function.update o l y) = χ o

theorem SeesBefore.of_eq (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k) {χ : C.Rec → ℂ}
    (h : ∀ o o' : C.Rec, (∀ j : Fin (n + 2), j.val < k → o j = o' j) → χ o = χ o') :
    M.SeesBefore c χ := fun o l y hl => h _ _ fun j hj =>
  Function.update_of_ne (fun e => absurd ((hc j).2 hj) (by rw [e]; exact not_lt.2 hl)) _ _

/-- The operators of a later location commute with the operators diagonal in the earlier cells. -/
theorem commute_of_mem_locAlg {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ) {l : Fin (n + 2)}
    (hl : c ≤ M.time l) {N : Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ}
    (hN : N ∈ C.locAlg M.time b l) : Commute N (recDiag χ) := by
  obtain ⟨F, rfl⟩ := hN
  exact Cell.op_mul_diagonal _ F fun p y => hχ p.1 l y.1 hl

/-- The operators at a later location and on the bath commute with the operators diagonal in the
earlier cells. -/
theorem commute_of_mem_tensAlg {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ) {l : Fin (n + 2)}
    (hl : c ≤ M.time l) {T : CoherentTower.Op (C.Rec × (B → Lb)) H}
    (hT : T ∈ tensAlg H (C.locAlg M.time b l)) : Commute (matB (recDiag χ) 1) T := by
  change T ∈ Submodule.span ℂ _ at hT
  induction hT using Submodule.span_induction with
  | mem T hT =>
    obtain ⟨N, hN, E, rfl⟩ := hT
    rw [Commute, SemiconjBy, matB_mul, matB_mul, (commute_of_mem_locAlg hχ hl hN).eq, one_mul,
      mul_one]
  | zero => exact Commute.zero_right _
  | add T T' _ _ h h' => exact h.add_right h'
  | smul a T _ h => exact h.smul_right a

namespace IsStepwise

/-- **A time step from `c` on commutes with the operators diagonal in the cells of the earlier
locations**, whatever the coupling terms that are switched on. -/
theorem commute_stepEvolution (hM : M.IsStepwise) {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ) {j : ℕ}
    (hcj : c ≤ j) (hj : j < M.steps) (Ξ : Finset (Option (Fin (n + 2)))) :
    Commute (matB (recDiag χ) (1 : H →L[ℂ] H))
      (stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ j) := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op (C.Rec × (B → Lb)) H) with hA | hA
  · exact Subsingleton.elim (α := CoherentTower.Op (C.Rec × (B → Lb)) H) _ _
  obtain ⟨G, hG, hFG⟩ := exists_blockTerms_eqOn (cloc := M.cloc) hM.HS_stepwise
    hM.matB_HB_stepwise hM.hSB_stepwise Ξ hj
  refine commute_timeOrderedExp_of_eqOn (g := fun s => ∑ i, G i s)
    (continuousOn_finsetSum univ fun i _ => hG i) (fun s hs => sum_congr rfl fun i _ => hFG i hs)
    fun s hs => ?_
  rw [sum_blockTerms]
  refine Commute.add_right (Commute.add_right ?_ ?_) (Commute.sum_right _ _ _ fun a _ => ?_)
  · rw [M.HS_add j hs]
    refine Commute.sum_right _ _ _ fun l hl => ?_
    have hl' : M.time l = j := (mem_filter.1 hl).2
    have hmem : M.term l s ∈ C.locAlg M.time b l :=
      ⟨_, ((C.locCell M.time b l).op_mapCtl (C.selAt l) fun p => M.k l p s).symm⟩
    rw [Commute, SemiconjBy, matB_mul, matB_mul,
      (commute_of_mem_locAlg hχ (hl' ▸ hcj) hmem).eq]
  · rw [Commute, SemiconjBy, matB_mul, matB_mul]
    simp only [mul_one, one_mul]
  · split_ifs
    · rcases hca : M.cloc j a with _ | l
      · rw [M.cloc_none j hj a hca s hs]
        exact Commute.zero_right _
      · obtain ⟨hl, hmem⟩ := M.cloc_some j hj a l hca
        exact commute_of_mem_tensAlg hχ (hl ▸ hcj) (hmem s hs)
    · exact Commute.zero_right _

/-- **The evolution from the time step `c` on commutes with the operators diagonal in the cells of
the earlier locations.** -/
theorem commute_tprod (hM : M.IsStepwise) {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ)
    (Ξ : Finset (Option (Fin (n + 2)))) {N : ℕ} (hN : c + N ≤ M.steps) :
    Commute (matB (recDiag χ) (1 : H →L[ℂ] H))
      (tprod (fun j => stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ (c + j))
        N) := by
  induction N with
  | zero => exact Commute.one_right _
  | succ N ih =>
    exact (hM.commute_stepEvolution hχ (Nat.le_add_right c N) (by omega) Ξ).mul_right
      (ih (by omega))

/-- **The fault-path operators with an operator inserted at the time step `c` commute with the
operators diagonal in the cells of the earlier locations.** -/
theorem cutW_recDiag_mul (hM : M.IsStepwise) {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ)
    (hcs : c ≤ M.steps) (Φ : Finset (Fin (n + 2))) (V : CoherentTower.Op (C.Rec × (B → Lb)) H) :
    M.cutW c Φ (matB (recDiag χ) 1 * V) = matB (recDiag χ) 1 * M.cutW c Φ V := by
  rw [cutW, cutW_apply, cutW_apply, mul_sum]
  refine sum_congr rfl fun Ξ _ => ?_
  rw [cutEvolution_apply, cutEvolution_apply, mul_smul_comm, ← mul_assoc, ← mul_assoc,
    ← mul_assoc, (hM.commute_tprod hχ Ξ (by omega : c + (M.steps - c) ≤ M.steps)).eq]

/-- The evolution with an operator inserted at the time step `c` commutes with the operators
diagonal in the cells of the earlier locations. -/
theorem cutEv_recDiag_mul (hM : M.IsStepwise) {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ)
    (hcs : c ≤ M.steps) (V : CoherentTower.Op (C.Rec × (B → Lb)) H) :
    M.cutEv c (matB (recDiag χ) 1 * V) = matB (recDiag χ) 1 * M.cutEv c V := by
  rw [← M.sum_cutW hcs, LinearMap.sum_apply, LinearMap.sum_apply, mul_sum]
  exact sum_congr rfl fun Φ _ => hM.cutW_recDiag_mul hχ hcs Φ V

end IsStepwise

end HamModel

/-! ### The evolution before the cut -/

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r) (c : ℕ)

/-- **The evolution from the time step `c` on.** -/
noncomputable def sufEv : CoherentTower.Op I.X H :=
  tprod (fun j => stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc univ (c + j))
    (M.steps - c)

/-- **The evolution before the time step `c`.** -/
noncomputable def preEv : CoherentTower.Op I.X H :=
  tprod (stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc univ) c

/-- The evolution with an operator inserted at the time step `c` is the evolution before it, the
operator, and the evolution after it. -/
theorem cutEv_apply (V : CoherentTower.Op I.X H) : M.cutEv c V = M.sufEv c * V * M.preEv c :=
  cutEvolution_apply _ _ _ _ _ _ _ _

/-- **The fault-path operators of the evolution before the time step `c`** (eq. (15.33) for the
time steps before `c`). -/
noncomputable def preW (Φ : Finset I.Loc) : CoherentTower.Op I.X H :=
  NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc c c
    (Φ.map Function.Embedding.some) 1

variable {c}

theorem preW_eq_sum (Φ : Finset I.Loc) :
    M.preW c Φ = ∑ Ξ ∈ (Φ.map Function.Embedding.some).powerset,
      (-1 : ℤ) ^ (#(Φ.map Function.Embedding.some) - #Ξ) •
        tprod (stepEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc Ξ) c := by
  rw [preW, cutW_apply]
  refine sum_congr rfl fun Ξ _ => ?_
  rw [cutEvolution_apply, Nat.sub_self, NonMarkovianModel.tprod_zero, one_mul, one_mul]

/-- **The fault-path operators of the evolution before the time step `c` sum to it.** -/
theorem sum_preW (hcs : c ≤ M.steps) : ∑ Φ, M.preW c Φ = M.preEv c := by
  have h0 : ∀ Ω : Finset (Option I.Loc), none ∈ Ω →
      NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc c c Ω = 0 :=
    fun Ω h => sum_powerset_smul_eq_zero (fun Ξ => by
      unfold cutEvolution
      rw [tprod_congr fun j (hj : j < c - c) =>
          M.stepEvolution_insert_none Ξ (show c + j < M.steps by omega),
        tprod_congr fun j hj => M.stepEvolution_insert_none Ξ (hj.trans_le hcs)]) h
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (fun Ω => NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc c c Ω 1)
    fun Ω hΩ => by rw [h0 Ω hΩ, LinearMap.zero_apply]
  simp only [filter_true] at h
  calc ∑ Φ, M.preW c Φ = ∑ Ω, NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB
        M.cloc c c Ω 1 := h.symm
    _ = cutEvolution M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc c c univ 1 := by
      rw [← NonMarkovianLimit.sum_cutW, LinearMap.sum_apply]
    _ = M.preEv c := by
      rw [cutEvolution_apply, Nat.sub_self, NonMarkovianModel.tprod_zero, one_mul, one_mul]
      rfl

variable {M}

namespace IsStepwise

/-- **The evolution from the time step `c` on is unitary.** -/
theorem sufEv_mem_unitary (hM : M.IsStepwise) : M.sufEv c ∈ unitary (CoherentTower.Op I.X H) :=
  tprod_mem_unitary fun j hj => stepEvolution_mem_unitary M.HS_isSelfAdjoint
    (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)) M.hSB_isSelfAdjoint
    hM.HS_stepwise hM.matB_HB_stepwise hM.hSB_stepwise univ (show c + j < M.steps by omega)

/-- **The fault-path operators of the evolution before the time step `c` are locally bounded**
(Lemma 15.6, eq. (15.42)), with the coupling terms before `c`. -/
theorem isLocallyBounded_preW (hM : M.IsStepwise) (hc1 : 1 ≤ c) (hcs : c ≤ M.steps) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded (fun Φ => M.preW c Φ) fun l => locCount M.cloc c (some l) * η := by
  intro S
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with hA | hA
  · have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    rw [Subsingleton.elim (∑ Φ with S ⊆ Φ, M.preW c Φ) 0, norm_zero]
    exact prod_nonneg fun l _ => by positivity
  have hcs' : (c : ℝ) ≤ M.steps := Nat.cast_le.2 hcs
  have h := NonMarkovianLimit.isLocallyBounded_cutW (cloc := M.cloc) hc1 le_rfl
    M.HS_isSelfAdjoint (fun s => isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s))
    M.hSB_isSelfAdjoint (fun j hj => hM.HS_stepwise j (by omega))
    (fun j hj => hM.matB_HB_stepwise j (by omega)) (fun a j hj => hM.hSB_stepwise a j (by omega))
    (fun a s hs => hη a s ⟨hs.1, hs.2.trans hcs'⟩) (one_mem _) (S.map Function.Embedding.some)
  have h0 : ∀ Ω : Finset (Option I.Loc), none ∈ Ω →
      NonMarkovianLimit.cutW M.HS (fun s => matB 1 (M.HB s)) M.hSB M.cloc c c Ω 1 = 0 :=
    fun Ω hΩ => by
      rw [cutW_apply]
      exact sum_powerset_smul_eq_zero (fun Ξ => by
        rw [cutEvolution_apply, cutEvolution_apply, Nat.sub_self, NonMarkovianModel.tprod_zero,
          NonMarkovianModel.tprod_zero,
          tprod_congr fun j hj => M.stepEvolution_insert_none Ξ (hj.trans_le hcs)]) hΩ
  rw [sum_filter_eq_sum_map_some _ _ h0, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The form of the fault paths before the time step `c`** (eq. (15.59) for the time steps before
`c`): the fault-path operator of `Φ` maps the states with amplitudes before all locations to states
with amplitudes before the locations from the time step `c` on. -/
theorem preW_mem_tensSp (hM : M.IsStepwise) (hI : I.IsLocal) (hcs : c ≤ M.steps)
    {Φ : Finset I.Loc} {S : List I.Loc → Submodule ℂ (I.X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = I.prog → i ∉ Φ → ∀ ξ ∈ S (i :: l),
      M.idealOp i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = I.prog → i ∈ Φ → ∀ A ∈ I.coup M.time i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {Ψ : StateSp I.X H} (hΨ : Ψ ∈ tensSp H (S I.prog)) :
    M.preW c Φ Ψ ∈ tensSp H (S (M.rest c)) := by
  rw [preW_eq_sum, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => zsmul_mem ?_ _
  have hsub : ∀ i, some i ∈ Ξ → i ∈ Φ := fun i hi => by simpa using mem_powerset.1 hΞ hi
  have h1 := hM.stepEvolution_tprod_mem_tensSp hI hsub hgood hbad (a := 0) (n := c) (by omega)
    (M.rest_zero ▸ hΨ)
  simp only [Nat.zero_add] at h1
  exact h1

end IsStepwise

end HamModel

/-! ### The weights of the records of the earlier locations, and the state at the cut -/

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  {b : C.Rec} {M : HamModel (kitData C b) H r} {c k : ℕ}

namespace IsStepwise

/-- **The weight of a set of records of the earlier locations is the same after the evolution as at
the cut**: the evolution from the time step `c` on is unitary and does not change the cells of the
locations before `c`. -/
theorem norm_recDiag_cutEv (hM : M.IsStepwise) {χ : C.Rec → ℂ} (hχ : M.SeesBefore c χ)
    (hcs : c ≤ M.steps) (V : CoherentTower.Op (C.Rec × (B → Lb)) H)
    (Ψ : StateSp (C.Rec × (B → Lb)) H) :
    ‖matB (recDiag χ) 1 (M.cutEv c V Ψ)‖ = ‖matB (recDiag χ) 1 (V (M.preEv c Ψ))‖ := by
  have hcomm : matB (recDiag χ) 1 * M.sufEv c = M.sufEv c * matB (recDiag χ) 1 :=
    (hM.commute_tprod hχ univ (N := M.steps - c) (by omega)).eq
  rw [M.cutEv_apply, mul_apply_eq_comp, mul_apply_eq_comp,
    ← mul_apply_eq_comp (matB (recDiag χ) 1) (M.sufEv c), hcomm,
    mul_apply_eq_comp]
  exact ContinuousLinearMap.norm_map_of_mem_unitary hM.sufEv_mem_unitary _

/-- **The form of the state at the cut**: the fault-path operator of `Φ` before the time step `c`,
which separates the first `k` locations from the others, maps every state with blank cells to
states with the amplitudes of the fault runs on `Φ` of the first `k` locations, with the cells of
the others blank. -/
theorem preW_mem_tensSp_ampR (hM : M.IsStepwise) (hc : ∀ i : Fin (n + 2), M.time i < c ↔ i.val < k)
    (hcs : c ≤ M.steps) (Φ : Finset (Fin (n + 2))) (Ψ : StateSp (B → Lb) H) :
    M.preW c Φ (blankI b H Ψ) ∈
      tensSp H (C.ampR b (C.reachV Φ) ((List.finRange (n + 2)).drop k)) := by
  let Mh : C.HamModel H r := ⟨b, M, hM⟩
  have : Nonempty (kitData C b).X := Kit.ACircuit.HamModel.nonempty_conf C
  rw [← rest_eq_drop hc]
  exact hM.preW_mem_tensSp (isLocal_kitData C b) hcs (S := C.ampR b (C.reachV Φ))
    (fun pre i l hl hi ξ hξ => Mh.idealOp_mulVec_mem_ampR Φ hl (fun _ _ h => reachV_congr h)
      lift_mulVec_mem_reachV hξ)
    (fun pre i l hl hi N hN ξ hξ => Mh.mulVec_mem_ampR hl (fun _ _ h => reachV_congr h)
      lift_mulVec_mem_reachV hi hN hξ)
    (blankI_mem_tensSp b Ψ Φ)

end IsStepwise

end HamModel

end HamNoise
