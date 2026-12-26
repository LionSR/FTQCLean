/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitHamiltonianPrep
import FTQCLean.FT.Generic.KitHamiltonianShared
import FTQCLean.FT.Noise.HamiltonianBathDynamics

/-!
# Hamiltonian noise on a circuit that begins with the preparation of its qubits

Gottesman, Definition 15.2 and Theorem 15.5. Let the first `k` locations of a circuit be those of
the preparation of its qubits. `Kit.KSpec.HamClose` says that for every Hamiltonian model of the
noise, and for every mixed initial state of the physical qubits and the bath, the outcome
distribution of the circuit is close to a given distribution. It follows from the corresponding
statement for all coherent families of fault-path operators (`Kit.ACircuit.CutClose`).

**The schedule** is that of the book: Theorem 10.4 is for circuits that start with preparation
locations, and in Section 15.8.3 the computation starts with the state after the preparations. The
physical locations of the preparation come at earlier time steps than the others.

## Main definitions

* `Kit.KSpec.HamClose`: the outcome distributions of all Hamiltonian models of a circuit, from all
  initial states, are close to a distribution.

## Main statements

* `Kit.ACircuit.CutClose.hamClose`: **from the coherent families to Hamiltonian noise.**
* `Kit.KSpec.HamClose.statDist_bathEvolution_le`: the same bound for any dynamics of the bath,
  whose Hamiltonian may be unbounded.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 15.2, Theorem 15.5, Sections 15.5.2 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

/-- Consecutive groups of locations are separated by a time. -/
theorem exists_time_cut {n : ℕ} {time : Fin n → ℕ} {k T : ℕ}
    (h : ∀ i j : Fin n, i.val < k → k ≤ j.val → time i < time j) (hT : ∀ i, time i < T) :
    ∃ c ≤ T, ∀ i, time i < c ↔ i.val < k := by
  refine ⟨(univ.filter fun i : Fin n => i.val < k).sup fun i => time i + 1,
    Finset.sup_le fun i _ => hT i, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · by_contra h'
    refine absurd hi (not_lt.2 (Finset.sup_le fun j hj => ?_))
    exact h j i (mem_filter.1 hj).2 (not_lt.1 h')
  · exact Finset.le_sup (f := fun i => time i + 1) (mem_filter.2 ⟨mem_univ i, hi⟩)

namespace Kit

open HilbertStrip QHam QCoh CoherentTower NonMarkovianModel Compile HamNoise

universe w

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The outcome distributions of a circuit from all initial states are within `ε` of `τ`**: for
every Hamiltonian model of Definition 15.2 on the data of the circuit, with terms integrable in
time, a bath on any Hilbert space, coupling terms of norm at most `η` and at most `m` of them at
each location, in which the first `k` locations, those of the preparation, come at earlier time
steps than the others (Section 15.5.2), and for every mixed state of the physical qubits and the
bath. The Hamiltonian of the bath of such a model is a bounded operator at each time;
`Kit.KSpec.HamClose.statDist_bathEvolution_le` gives the bound for any dynamics of the bath, as in
Definition 15.2. -/
def KSpec.HamClose (s : KSpec A Out) (k : ℕ) (η : ℝ) (m : ℕ) (τ : Out → ℝ) (ε : ℝ) : Prop :=
  ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {n : ℕ}
    (b : s.circ.Rec) (Mh : HamModel (kitData s.circ b) H n),
    Mh.IsRegular → (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
    (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) →
    (∀ i j, i.val < k → k ≤ j.val → Mh.time i < Mh.time j) →
    ∀ {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β),
      statDist (ρ.law fun h => outDistQ s.circ.readR (Mh.evolution (blankI b H h))) τ ≤ ε

/-- **From the coherent families to Hamiltonian noise.** -/
theorem ACircuit.CutClose.hamClose {s : KSpec A Out} {k m : ℕ} {η ε : ℝ} {τ : Out → ℝ}
    (h : s.circ.CutClose.{w} k (m * η) τ ε) (hk : k ≤ s.n + 2) : s.HamClose.{w} k η m τ ε := by
  intro H _ _ _ n b Mh hM hη hm hT β ρ
  refine statDist_law_le_of_isRegular_of_time (blankI b H).toContinuousLinearMap
    (fun M hM ht' hη hm => ρ.statDist_law_le fun h₀ h2 => ?_) hM hη hm
  obtain ⟨c, hc, hcT⟩ := exists_time_cut (time := M.time) (k := k)
    (T := M.steps) (fun i j hi hj => by
      rw [ht']
      exact hT i j hi hj) M.time_lt
  exact h.statDist_of_hamModel hM hcT hc hk hη hm h2

/-- **Any dynamics of the bath** (Definition 15.2): the bound of `Kit.KSpec.HamClose` holds for
every bath whose own evolution is given by unitary operators `U s`, whatever its Hamiltonian, when
the coupling terms have norm at most `η`, at most `m` of them act at each location, they are
integrable in the interaction picture of the bath, and the locations of the preparation come at
earlier time steps than the others; the evolution is `HamNoise.HamModel.bathEvolution`. -/
theorem KSpec.HamClose.statDist_bathEvolution_le {s : KSpec A Out} {k m : ℕ} {η ε : ℝ} {τ : Out → ℝ}
    (h : s.HamClose.{w} k η m τ ε) (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {n : ℕ} (b : s.circ.Rec) (M : HamModel (kitData s.circ b) H n)
    {U : ℝ → H →L[ℂ] H} (hU : ∀ s, U s ∈ unitary (H →L[ℂ] H))
    (hM : (M.interactionPicture U).IsRegular)
    (hη : ∀ a, ∀ x ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a x‖ ≤ η)
    (hm : ∀ i, locCount M.cloc M.steps (some i) ≤ m)
    (hT : ∀ i j, i.val < k → k ≤ j.val → M.time i < M.time j)
    {β : Type} (ρ : BathMixture (StateSp (s.B → Lb) H) β) :
    statDist (ρ.law fun h₀ => outDistQ s.circ.readR (M.bathEvolution U (blankI b H h₀))) τ ≤ ε := by
  have h' := h H b (M.interactionPicture U) hM
    (fun a x hx => (HamNoise.HamModel.norm_interactionPicture_hSB hU a x).trans_le (hη a x hx))
    hm hT ρ
  have hE : ∀ v, ‖U M.steps v‖ = ‖v‖ :=
    ContinuousLinearMap.norm_map_of_mem_unitary (hU _)
  refine le_of_eq_of_le (congrArg (statDist · τ) (congrArg ρ.law (funext fun h₀ => ?_))) h'
  rw [HamNoise.HamModel.bathEvolution, mul_apply_eq_comp]
  funext o
  unfold outDistQ
  refine sum_congr rfl fun p _ => ?_
  rw [matB_apply, sum_eq_single p (fun y _ hy => by rw [Matrix.one_apply_ne' hy, zero_smul])
    (by simp), Matrix.one_apply_eq, one_smul, hE]

end Kit

end HilbertMB
