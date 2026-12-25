/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentPrefixRuns
import FTQCLean.FT.Hamiltonian.DistFactor
import FTQCLean.FT.Hamiltonian.MagicCausal
import FTQCLean.FT.Noise.HamiltonianRuns

/-!
# The Hamiltonian noise model with classical feed-forward

A model of a level of a tower with feed-forward (`HamNoise.HamModel` on `HamNoise.levelData`)
contains one model for every logical record (`HamNoise.HamModel.slice`). This file proves that it
acts by the decoded record: at a configuration, its evolution and its fault-path operators are
those of the model of the record decoded from the configuration. There are two forms:

* for integrable terms, the condition under which the evolution exists as a Dyson series
  (`HamNoise.HamModel.IsRegular.W_apply`);
* for any dynamics of the bath and a coupling integrable in its interaction picture
  (`HamNoise.HamModel.bathW_apply`), so that nothing is assumed on the Hamiltonian of the bath.

For terms continuous during each time step this is `QHam.FFHamModel.evolution_apply`. The averages
of a model over short windows converge to it, and their models of a record to its model of this
record, so the statement passes to the limit.

## Main statements

* `HamNoise.HamModel.IsRegular.evolution_apply`, `HamNoise.HamModel.IsRegular.W_apply`,
  `HamNoise.HamModel.bathW_apply`: the evolution and the fault-path operators act by the decoded
  record.
* `HamNoise.HamModel.IsRegular.W_mem_runSpanF`, `HamNoise.HamModel.bathW_mem_runSpanF`: from any
  state of the qubits the fault-path operators give fault runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6 (p. 309), eqs. (15.59)-(15.61); Section 13.2
for corrections that depend on measurement outcomes.
-/

open Matrix Finset MeasureTheory Filter Topology

namespace QHam

open QCoh CSSTower HTower STower CoherentTower

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- An operator of the bath acts on the state of the bath at every configuration. -/
theorem matB_one_left_apply {X : Type} [Fintype X] [DecidableEq X] (E : H →L[ℂ] H)
    (Ψ : StateSp X H) (p : X) : matB 1 E Ψ p = E (Ψ p) := by
  simp [matB_apply, Matrix.one_apply]

variable {Out : Type} (D : STower.Circuit Out) (Φ : Finset D.L) (ξ₀ : Cfg D.L D.Q → ℂ)

/-- The fault runs from a state of the qubits with a bath are the states with amplitudes in the span
of the fault runs. -/
theorem runSpanF_eq_tensSp : QRead.runSpanF (H := H) D Φ ξ₀ D.prog =
    tensSp H (Submodule.span ℂ ((fun M => QCoh.runF ξ₀ D.prog M) '' Frames D Φ)) :=
  (tensSp_span _).symm

/-- **The fault runs from a state of the qubits, with a bath, are a closed set.** -/
theorem isClosed_runSpanF :
    IsClosed (QRead.runSpanF (H := H) D Φ ξ₀ D.prog : Set (StateSp (Cfg D.L D.Q) H)) := by
  rw [runSpanF_eq_tensSp]
  exact isClosed_tensSp _

variable {D Φ ξ₀}

/-- An operator of the bath keeps the fault runs with a bath. -/
theorem matB_one_mem_runSpanF (E : H →L[ℂ] H) {Ψ : StateSp (Cfg D.L D.Q) H}
    (hΨ : Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ D.prog) :
    matB 1 E Ψ ∈ QRead.runSpanF (H := H) D Φ ξ₀ D.prog := by
  rw [runSpanF_eq_tensSp] at hΨ ⊢
  exact matB_one_mem_tensSp E hΨ

end QHam

namespace HamNoise.HamModel

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  FaultPathExpansion MTower QFF

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  {Out : Type}

/-! ### The fault runs -/

section Runs

variable {D : STower.Circuit Out} {M : HamModel (cliffordData D) H r}

/-- **The fault-path operator of `Φ`** sends the register `φ` with any state of the bath to a
combination of fault runs of the circuit on `Φ` tensored with bath vectors, for integrable terms. -/
theorem IsRegular.W_mem_runSpanF (hM : M.IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) (Φ : Finset D.L)
    (φ : (D.Q → F2) → ℂ) (h₀ : H) :
    M.W Φ (vec 0 φ h₀) ∈ QRead.runSpanF D Φ (QCoh.cfgOf φ) D.prog :=
  hM.W_apply_mem hη (F := fun Φ => QRead.runSpanF D Φ (QCoh.cfgOf φ) D.prog)
    (fun _ _ h => runSpanF_mono D h _ _) (fun _ => isClosed_runSpanF D _ _)
    (fun M' Ξ => M'.switchedEvolution_mem_runSpanF Ξ φ h₀) Φ

/-- **The same for any dynamics of the bath**, for unitary operators `U s` as its evolution by
itself, whatever its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem bathW_mem_runSpanF {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) (Φ : Finset D.L)
    (φ : (D.Q → F2) → ℂ) (h₀ : H) :
    M.bathW U Φ (vec 0 φ h₀) ∈ QRead.runSpanF D Φ (QCoh.cfgOf φ) D.prog :=
  matB_one_mem_runSpanF (U M.steps) (hM.W_mem_runSpanF
    (fun a s hs => (norm_interactionPicture_hSB hU a s).trans_le (hη a s hs)) Φ φ h₀)

end Runs

/-! ### The models of the logical records -/

variable {A : FCircuit Out} {lv : ILevel A} {M : HamModel (levelData lv) H r}

/-- The models of the logical records of a model with integrable terms have integrable terms. -/
theorem IsRegular.slice (hM : M.IsRegular) (κ : A.C.L → Bool) : (M.slice κ).IsRegular where
  k_integrable l _ := hM.k_integrable l _
  HB_integrable := hM.HB_integrable
  hSB_integrable := hM.hSB_integrable

/-- **The evolution with feed-forward acts by the decoded record**, for integrable terms: at a
configuration `p` it is the evolution of the model of the record decoded from the register
of `p`. -/
theorem IsRegular.evolution_apply (hM : M.IsRegular) (hg : IGood A lv)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    M.evolution Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).evolution Ψ p := by
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = lv.dec (regRec lv.B.prog p.1) := ⟨_, rfl⟩
  choose kn h1 h2 h3 h4 h5 using fun (l : lv.B.L) (q : Past lv l) =>
    exists_continuous_generator_entries l (opSupp (opOf lv.B l)) (M.k_isHermitian l q)
      (hM.k_integrable l q) (M.k_isTerm l q)
  let N : ℕ → HamModel (levelData lv) H r := fun n => M.average (fun l q => kn l q n)
    (fun l q => h1 l q n) (fun l q => h3 l q n) (fun l q => h4 l q n) n
  have hN : ∀ n, (N n).IsStepwise := fun n => hM.isStepwise_average (fun l q => h2 l q n) n
  have hlim : Tendsto (fun n => (N n).evolution) atTop (𝓝 M.evolution) :=
    hM.tendsto_evolution_average (fun n l q => h2 l q n) h5
  have hlim' : Tendsto (fun n => ((N n).slice κ).evolution) atTop (𝓝 (M.slice κ).evolution) :=
    (hM.slice κ).tendsto_evolution (fun n => ((hN n).slice κ).isRegular) (fun _ => rfl)
      (fun _ => rfl) (fun l _ => h5 l _) (tendsto_integral_norm_stepAverage_sub hM.HB_integrable)
      fun a => tendsto_integral_norm_stepAverage_sub (hM.hSB_integrable a)
  have hc : Continuous fun T : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H => T Ψ p := by fun_prop
  rw [← hκ]
  refine tendsto_nhds_unique ((hc.tendsto _).comp hlim)
    (((hc.tendsto _).comp hlim').congr fun n => ?_)
  subst hκ
  exact (FFHamModel.evolution_apply (⟨N n, hN n⟩ : FFHamModel lv H r) hg Ψ p).symm

/-- **The fault-path operators with feed-forward act by the decoded record**, for integrable terms:
at a configuration `p`, the fault-path operator of `Φ` is that of the model of the record decoded
from the register of `p`. -/
theorem IsRegular.W_apply (hM : M.IsRegular) (hg : IGood A lv) (Φ : Finset lv.B.L)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (p : Cfg lv.B.L lv.B.Q) :
    M.W Φ Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).W Φ Ψ p := by
  simp only [W, regW, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, FunLike.coe_smul,
    Pi.smul_apply, WithLp.ofLp_smul]
  exact sum_congr rfl fun Ξ _ => congrArg _ ((hM.switched Ξ).evolution_apply hg Ψ p)

/-- **The same for any dynamics of the bath**, for operators `U s` as its evolution by itself,
whatever its Hamiltonian, and a coupling integrable in its interaction picture. -/
theorem bathW_apply {U : ℝ → H →L[ℂ] H} (hM : (M.interactionPicture U).IsRegular)
    (hg : IGood A lv) (Φ : Finset lv.B.L) (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H)
    (p : Cfg lv.B.L lv.B.Q) :
    M.bathW U Φ Ψ p = (M.slice (lv.dec (regRec lv.B.prog p.1))).bathW U Φ Ψ p := by
  refine (matB_one_left_apply _ _ p).trans (Eq.trans ?_ (matB_one_left_apply _ _ p).symm)
  exact congrArg (U M.steps) (hM.W_apply hg Φ Ψ p)

end HamNoise.HamModel
