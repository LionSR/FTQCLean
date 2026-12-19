/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCSkel.FT.Hamiltonian.RegularityChain

/-!
# Theorem 15.5 for words with a bath and a coupling with no regularity in time

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308) for words of Clifford
gates and `T`, with the statistical distance, for every Hamiltonian of the bath that is
integrable in time and every strongly measurable coupling of each qubit to the bath of norm at
most `η`: no continuity in time is assumed. The Hamiltonian model with feed-forward of the level
(its schedule, its system Hamiltonian, the locations of its coupling terms) is chosen before the
bath Hamiltonian and the coupling, and the evolution is the Dyson series
(`QHam.FFHamModel.Noise.evolution`). The bound is obtained from the models with a bath and a
coupling continuous during each time step, of which the evolution is a limit
(`QHam.FFHamModel.Noise.exists_tendsto_evolution`).

## Main definitions

* `QHam.FFHamModel.Noise`: an integrable bath Hamiltonian and coupling on the schedule of a model
  with feed-forward; `QHam.FFHamModel.Noise.evolution`.
* `QHam.FFSimulatesReg`, `QHam.Thm155WordDistanceReg`: the statements.

## Main statements

* `QHam.FFHamModel.evolution_eq_dysonExp`, `QHam.FFHamModel.Noise.exists_tendsto_evolution`,
  `QHam.FFHamModel.Noise.evolution_mem_unitary`.
* `QHam.exists_ffHamModelW_noise`: the model of the scheduled tower, with every integrable bath
  Hamiltonian and measurable bounded coupling of the qubits.
* `QHam.thm155WordDistance_reg`: Theorem 15.5 for words.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309).
-/

open Matrix Finset MeasureTheory

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

section Noise

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

namespace FFHamModel

variable {A : FCircuit Out} {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **The evolution of a Hamiltonian model with feed-forward is the Dyson series** of
`H_S + H_B + H_SB` over the `steps` time steps. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · ext Ψ p
    exact Subsingleton.elim _ _
  rw [dysonExp_eq_tprod_timeOrderedExp fun j hj => ?_]
  · rfl
  obtain ⟨gS, hgS, hS⟩ := M.HS_stepwise j hj
  obtain ⟨gB, hgB, hB⟩ := M.HB_stepwise j hj
  choose g hg hh using fun a => M.hSB_stepwise a j hj
  exact ⟨fun s => gS s + gB s + ∑ a, g a s,
    (hgS.add hgB).add (continuousOn_finsetSum _ fun a _ => hg a), fun s hs => by
      simp only [hS hs, hB hs, fun a => hh a hs]⟩

/-- **The system Hamiltonian with feed-forward is integrable over the computation**: on each
time step it agrees with a function continuous on the closed step. -/
theorem intervalIntegrable_HS : IntervalIntegrable M.HS volume 0 M.steps := by
  have h := IntervalIntegrable.trans_iterate (a := fun k : ℕ => (k : ℝ)) (n := M.steps)
    (f := M.HS) (μ := volume) fun k hk => ?_
  · simpa using h
  obtain ⟨g, hg, hgS⟩ := M.HS_stepwise k hk
  have hk0 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  rw [intervalIntegrable_iff_integrableOn_Ico_of_le hk0]
  have hc : ContinuousOn (fun t => g (t - k)) (Set.Icc (k : ℝ) ((k + 1 : ℕ) : ℝ)) :=
    hg.comp (continuous_id.sub continuous_const).continuousOn fun t ht => by
      push_cast at ht
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine (hc.integrableOn_Icc.mono_set Set.Ico_subset_Icc_self).congr_fun (fun t ht => ?_)
    measurableSet_Ico
  push_cast at ht
  have h := hgS (show t - k ∈ Set.Ico (0 : ℝ) 1 from ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  simp only [add_sub_cancel] at h
  exact h.symm

/-- **An integrable bath Hamiltonian and coupling on the schedule of a model with feed-forward**
(Definition 15.2 with no regularity in time): the Hamiltonian of the bath and the coupling terms
of `M` are replaced by Bochner integrable ones, with the same locations of the coupling terms. -/
structure Noise (M : FFHamModel lv H r) where
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)
  /-- It is integrable over the computation. -/
  HB_integrable : IntegrableOn HB (Set.Icc 0 (M.steps : ℝ))
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (hSB a) (Set.Icc 0 (M.steps : ℝ))
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < M.steps, ∀ a l, M.cloc j a = some l →
    ∃ x ∈ lv.B.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc lv.B.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < M.steps, ∀ a, M.cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace Noise

variable {M} (N : M.Noise)

/-- **The evolution of computer and bath** with the bath Hamiltonian and the coupling `N`: the
Dyson series of `H_S + H_B + H_SB` over the `steps` time steps. -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  dysonExp (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) M.steps

/-- The generator `H_S + H_B + H_SB` of the evolution with an integrable bath Hamiltonian and
coupling is integrable over the computation. -/
theorem intervalIntegrable_generator :
    IntervalIntegrable (fun s => M.HS s + N.HB s + ∑ a, N.hSB a s) volume 0 M.steps := by
  have hII : ∀ {f : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Ioc_of_le (Nat.cast_nonneg _)).mpr
      (hf.mono_set Set.Ioc_subset_Icc_self)
  have hsum := IntervalIntegrable.sum univ fun a _ => hII (N.hSB_integrable a)
  rw [Finset.sum_fn] at hsum
  exact (M.intervalIntegrable_HS.add (hII N.HB_integrable)).add hsum

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary (hg : IGood A lv) :
    N.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) :=
  dysonExp_mem_unitary M.steps N.intervalIntegrable_generator fun s _ =>
    ((M.HS_isSelfAdjoint hg s).add (N.HB_isSelfAdjoint s)).add
      (isSelfAdjoint_sum _ fun a _ => N.hSB_isSelfAdjoint a s)

/-- **The evolution with an integrable bath Hamiltonian and coupling is a limit of evolutions of
models with feed-forward** with the same schedule, the same terms of the system Hamiltonian, the
same locations of the coupling terms and the same bound `η` on the coupling terms. -/
theorem exists_tendsto_evolution {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η) :
    ∃ M' : ℕ → FFHamModel lv H r,
      (∀ n, (M' n).steps = M.steps ∧ (M' n).time = M.time ∧ (M' n).k = M.k ∧
        (M' n).cloc = M.cloc ∧ ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) (M' n).steps, ‖(M' n).hSB a s‖ ≤ η) ∧
      Filter.Tendsto (fun n => (M' n).evolution) Filter.atTop (nhds N.evolution) := by
  have hD0 : (0 : ℝ) ≤ M.steps := Nat.cast_nonneg _
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, hD0⟩)
  have hK : ∀ S : Finset lv.B.Q,
      IsClosed (((qloc lv.B.L H S).toSubmodule.restrictScalars ℝ :
        Submodule ℝ (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) :
          Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) := fun S => isClosed_qloc S
  have h0 : IsClosed ((⊥ : Submodule ℝ (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) :
      Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) := by
    rw [Submodule.bot_coe]
    exact isClosed_singleton
  let M' : ℕ → FFHamModel lv H r := fun n => { M with
    HB := stepAverage N.HB M.steps n
    HB_isSelfAdjoint := isSelfAdjoint_stepAverage n fun s _ => N.HB_isSelfAdjoint s
    HB_mem := stepAverage_mem (hK ∅) n fun s _ => N.HB_mem s
    HB_stepwise := isStepwiseContinuous_stepAverage N.HB_integrable n
    hSB := fun a => stepAverage (N.hSB a) M.steps n
    hSB_isSelfAdjoint := fun a => isSelfAdjoint_stepAverage n fun s _ => N.hSB_isSelfAdjoint a s
    hSB_stepwise := fun a => isStepwiseContinuous_stepAverage (N.hSB_integrable a) n
    cloc_some := fun j hj a l h => by
      obtain ⟨x, hx, hxl, ht, hloc⟩ := N.cloc_some j hj a l h
      exact ⟨x, hx, hxl, ht, fun s hs => stepAverage_mem_step (hK _) n hloc hs⟩
    cloc_none := fun j hj a h s hs => by
      have h1 := stepAverage_mem_step (f := N.hSB a) (D := M.steps) h0 n (j := j) (fun s hs => by
        rw [N.cloc_none j hj a h s hs]
        exact zero_mem _) hs
      rwa [Submodule.mem_bot] at h1 }
  refine ⟨M', fun n => ⟨rfl, rfl, rfl, rfl, fun a s _ =>
    norm_stepAverage_le n hη0 (fun s hs => hη a s (Set.Ico_subset_Icc_self hs)) s⟩, ?_⟩
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine tendsto_nhds_of_eventually_eq (Filter.Eventually.of_forall fun n => ?_)
    ext Ψ p
    exact Subsingleton.elim _ _
  have hII : ∀ {f : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Ioc_of_le hD0).mpr
      (hf.mono_set Set.Ioc_subset_Icc_self)
  have hie : ∀ {f : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → ∀ n, IntervalIntegrable
        (fun s => ‖stepAverage f M.steps n s - f s‖) volume 0 M.steps := fun hf n =>
    ((intervalIntegrable_stepAverage hf n).sub (hII hf)).norm
  have hGn : ∀ n, IntervalIntegrable (fun s => M.HS s + stepAverage N.HB M.steps n s +
      ∑ a, stepAverage (N.hSB a) M.steps n s) volume 0 M.steps := fun n => by
    have hsum := IntervalIntegrable.sum univ fun a _ =>
      intervalIntegrable_stepAverage (N.hSB_integrable a) n
    rw [Finset.sum_fn] at hsum
    exact (M.intervalIntegrable_HS.add (intervalIntegrable_stepAverage N.HB_integrable n)).add
      hsum
  have hev : ∀ n, (M' n).evolution = dysonExp (fun s => M.HS s + stepAverage N.HB M.steps n s +
      ∑ a, stepAverage (N.hSB a) M.steps n s) M.steps := fun n =>
    (M' n).evolution_eq_dysonExp
  simp only [hev]
  refine tendsto_dysonExp_of_tendsto_integral hD0 hGn N.intervalIntegrable_generator
    (squeeze_zero (fun n => intervalIntegral.integral_nonneg hD0 fun s _ => norm_nonneg _)
      (fun n => ?_) (g := fun n => (∫ s in (0 : ℝ)..M.steps, ‖stepAverage N.HB M.steps n s -
        N.HB s‖) + ∑ a, ∫ s in (0 : ℝ)..M.steps, ‖stepAverage (N.hSB a) M.steps n s -
          N.hSB a s‖) ?_)
  · have hsum : IntervalIntegrable
        (fun s => ∑ a, ‖stepAverage (N.hSB a) M.steps n s - N.hSB a s‖) volume 0 M.steps := by
      have h1 := IntervalIntegrable.sum univ fun a _ => hie (N.hSB_integrable a) n
      rwa [Finset.sum_fn] at h1
    rw [← intervalIntegral.integral_finsetSum fun a _ => hie (N.hSB_integrable a) n,
      ← intervalIntegral.integral_add (hie N.HB_integrable n) hsum]
    refine intervalIntegral.integral_mono_on hD0 ((hGn n).sub N.intervalIntegrable_generator).norm
      ((hie N.HB_integrable n).add hsum) fun s _ => ?_
    have heq : M.HS s + stepAverage N.HB M.steps n s + ∑ a, stepAverage (N.hSB a) M.steps n s -
        (M.HS s + N.HB s + ∑ a, N.hSB a s) = (stepAverage N.HB M.steps n s - N.HB s) +
          ∑ a, (stepAverage (N.hSB a) M.steps n s - N.hSB a s) := by
      rw [sum_sub_distrib]
      abel
    rw [heq]
    exact (norm_add_le _ _).trans (add_le_add le_rfl (norm_sum_le _ _))
  · have h1 := (tendsto_integral_norm_stepAverage_sub N.HB_integrable).add
      (tendsto_finsetSum univ fun a _ => tendsto_integral_norm_stepAverage_sub (N.hSB_integrable a))
    simp only [add_zero, sum_const_zero] at h1
    exact h1

/-- **A closed condition on the evolution that holds for all models with feed-forward with the
schedule, the system Hamiltonian and the locations of the coupling terms of `M` and coupling
terms of norm at most `η` holds for every integrable bath Hamiltonian and coupling of norm at
most `η`.** -/
theorem evolution_mem_of_isClosed {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖N.hSB a s‖ ≤ η)
    {S : Set (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)} (hS : IsClosed S)
    (h : ∀ M' : FFHamModel lv H r, M'.steps = M.steps → M'.time = M.time → M'.k = M.k →
      M'.cloc = M.cloc → (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB a s‖ ≤ η) →
      M'.evolution ∈ S) : N.evolution ∈ S := by
  obtain ⟨M', h1, h2⟩ := N.exists_tendsto_evolution hη
  exact hS.mem_of_tendsto h2 (Filter.Eventually.of_forall fun n =>
    h (M' n) (h1 n).1 (h1 n).2.1 (h1 n).2.2.1 (h1 n).2.2.2.1 (h1 n).2.2.2.2)

end Noise

end FFHamModel

variable {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

open scoped Classical in
-- SKEL unit=g15.rg_univ size=L route=the record of exists_hamModel_wfill with explicit cloc
/-- **The Hamiltonian model of Definition 15.2 on the scheduled tower with magic states, with no
regularity in time of the bath and of the coupling.** There is a Hamiltonian model with
feed-forward of the level `n` with its constructed schedule, with at most two coupling terms at
every location, such that for every self-adjoint Hamiltonian `HB` of the bath, integrable over
the computation, and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to
the bath of norm at most `η`, there are coupling terms on the locations of the model, of norm at
most `η`, whose sum at every time is the sum of the `g q` over the qubits that are alive during
the step. -/
theorem exists_ffHamModelW_noise (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ) :
    ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ (HB : ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H),
        (∀ s, IsSelfAdjoint (HB s)) →
        (∀ s, HB s ∈ qloc (jlevelW M n).B.L H (∅ : Finset (jlevelW M n).B.Q)) →
        IntegrableOn HB (Set.Icc 0 (Mh.steps : ℝ)) →
        ∀ (g : (jlevelW M n).B.Q → ℝ →
            CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H),
          (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (jlevelW M n).B.L H {q}) →
          (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (Mh.steps : ℝ)))) →
          ∀ {η : ℝ}, 0 ≤ η → (∀ q s, ‖g q s‖ ≤ η) →
          ∃ N : Mh.Noise, N.HB = HB ∧
            (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖N.hSB a s‖ ≤ η) ∧
            ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
              ∑ q with Alive (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
  sorry

end Noise

section Simulates

variable {Out : Type} [DecidableEq Out] [Fintype Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
variable (H) in
/-- **A scheduled level simulates `ideal` within statistical distance `ε` in the Hamiltonian
model with coupling strength `η`, with no regularity in time** (Definition 15.2 with one coupling
term per qubit). There is a Hamiltonian model with feed-forward of the level with the schedule
`σt` such that, for every self-adjoint Hamiltonian `HB` of the bath, integrable over the
computation, and every strongly measurable self-adjoint coupling `g q` of each qubit `q` to the
bath with `‖g q s‖ ≤ η`, the coupling at every time being the sum of the `g q` over the qubits
alive during the time step: from the register state `φ₀` and every normalized state of the bath,
the distribution of the outcomes is within statistical distance `ε` of `ideal`. The system
Hamiltonian does not depend on the bath and on the coupling. -/
def FFSimulatesReg {A : FCircuit Out} (lv : ILevel A) (σt : lv.B.L → ℕ)
    (φ₀ : (lv.B.Q → F2) → ℂ) (ideal : Out → ℝ) (η ε : ℝ) : Prop :=
  ∃ M : FFHamModel lv H (Fintype.card lv.B.Q - 1), M.time = σt ∧
    ∀ (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H), (∀ s, IsSelfAdjoint (HB s)) →
      (∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) →
      IntegrableOn HB (Set.Icc 0 (M.steps : ℝ)) →
      ∀ (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H),
        (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc lv.B.L H {q}) →
        (∀ q, AEStronglyMeasurable (g q) (volume.restrict (Set.Icc 0 (M.steps : ℝ)))) →
        (∀ q s, ‖g q s‖ ≤ η) →
        ∃ N : M.Noise, N.HB = HB ∧
          (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, N.hSB a (j + s) =
            ∑ q with Alive lv.B.prog σt j q, g q (j + s)) ∧
          ∀ h₀ : H, ‖h₀‖ = 1 →
            statDist (outDistQ (fun p => A.C.readout (lv.dec (regRec lv.B.prog p.1)))
              (N.evolution (vec 0 φ₀ h₀))) ideal ≤ ε

end Simulates

universe u

/-- **Theorem 15.5 for words of Clifford and `T` gates with the statistical distance and no
regularity in time of the bath and of the coupling** (the statement). There is a threshold
`pT > 0` such that for every bath, every word `gl` on the register `|0…0⟩`, every coupling
strength `η < pT` and every `ε > 0`, some level of the scheduled tower of the word, of the size
stated, simulates the output distribution of the word within statistical distance `ε` in the
Hamiltonian model, for every integrable Hamiltonian of the bath and every measurable coupling of
norm at most `η`. -/
def Thm155WordDistanceReg : Prop :=
  ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        Fintype.card (wlev gl r n).B.L ≤
          (468 * fillJ) ^ n * (3 * locB r gl.length (Fintype.card ι) ^ 2) ∧
        FFSimulatesReg H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for words of Clifford and `T`
gates, with the statistical distance, with no regularity in time of the bath and of the
coupling** (Gottesman, Theorem 15.5, p. 309). As `QHam.thm155WordDistance_rw`; the Hamiltonian of
the bath is any self-adjoint operator-valued function integrable over the computation and the
coupling of each qubit is strongly measurable of norm at most `η`. The restrictions of
`QHam.thm155WordDistance_rw` other than continuity in time remain; the Hamiltonian of the bath
is bounded at each time. -/
theorem thm155WordDistance_reg : Thm155WordDistanceReg.{u} := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le_rw.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  set ε : ℝ := min 1 δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith [min_le_left 1 δ]
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith [min_le_right 1 δ]
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) (Fintype.card (TIdx gl.get)) hε0
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hx0 : 0 ≤ a * (2 * η) := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => N₀ * (a * (2 * η)) ^ 2 ^ n) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (a * (2 * η)) ^ 2 ^ n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa using h1.const_mul N₀
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ N)
      Filter.atTop (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  refine ⟨r, n, ?_, ?_⟩
  · refine (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      omega
    exact Nat.pow_le_pow_left h 2
  obtain ⟨Mh, h1, h4, hN⟩ := exists_ffHamModelW_noise (H := H) F isDensity_sigmaT n
  refine ⟨Mh, h1, fun HB hB hBm hBi g hgs hgm hgi hgη => ?_⟩
  obtain ⟨Nz, hNB, hNη, hNsum⟩ := hN HB hB hBm hBi g hgs hgm hgi hη0 hgη
  refine ⟨Nz, hNB, hNsum, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  have key : ∀ Φ : CoherentTower.Op (Cfg (jlevelW F n).B.L (jlevelW F n).B.Q) H → ℝ,
      Continuous Φ → (∀ M' : FFHamModel ((jlevelW F n).toI sigmaT) H
        (Fintype.card (jlevelW F n).B.Q - 1), M'.steps = Mh.steps → M'.cloc = Mh.cloc →
          (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) M'.steps, ‖M'.hSB i s‖ ≤ η) → Φ M'.evolution ≤ δ) →
      Φ Nz.evolution ≤ δ := fun Φ hΦ h =>
    Nz.evolution_mem_of_isClosed hNη (isClosed_le hΦ continuous_const)
      fun M' hst _ _ hcl hη' => h M' hst hcl hη'
  refine key (fun U => statDist (outDistQ _ (U (vec 0 _ h₀))) _)
    (by unfold statDist outDistQ; fun_prop) fun M' hst hcl hη' => ?_
  refine (hab (ccirc gl.get) (cmag gl.get) r n M' hη' (fun l => by rw [hcl, hst]; exact h4 l)
    (by nlinarith) (by linarith) hn3 h₀ hh₀).trans ?_
  set c := N₀ * (a * (2 * η)) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (4 * η + c) := by positivity
  have hω : 210 * (b * (4 * η + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (4 * η + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  nlinarith

end QHam
