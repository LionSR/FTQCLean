/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStab
import FTQCLean.FT.Generic.KitTerminalThreshold

/-!
# The threshold theorem for non-Markovian noise for every stabilizer code (Theorem 15.5)

Gottesman, Section 15.8.3, Theorem 15.5, for the gadgets of Chapters 12 and 13 of any stabilizer
code with one logical qubit and distance at least `2 t + 1`, `t ≥ 1`: a circuit of Clifford gates
with a terminal measurement of any of its qubits, in the basis of `Z` or `X`, is simulated by the
concatenated code with an outcome distribution as close to the ideal one as desired, if the
strength of the coupling of computer and bath is below the threshold. All locations of the
simulation are subject to the noise, those of the gadgets of the terminal measurement included.

## Main statements

* `KitMeas.isTerminal_of_shapes`: which circuits over the qubit alphabet consist of unitary gates
  and a terminal measurement.
* `StabKit.exists_level_statDist_stabCode`: **Theorem 15.5 for every stabilizer code**.

**Scope restriction (Clifford circuits, noiseless encoding of the input):** the gates of the circuit
are `H`, `CNOT`, the phase gates and the Pauli operators, which may be controlled by earlier
outcomes; the magic state is not in the alphabet. The input state is arbitrary, entangled or not
stabilizer states included, and is encoded without noise. The code has one logical qubit in each
block; `StabKit.exists_level_statDist_top_stabCode` is the theorem for several. The bound of the
theorem on the overhead is not proved.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 12.2.3, 12.4, 13.3, 15.8.3, Theorem 15.5 (p. 309),
Lemmas 15.6 and 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip QHam QCoh CoherentTower NonMarkovianModel Kit

namespace KitMeas

open SteaneKit

/-- A unitary gate has one outcome. -/
theorem subsingleton_O {u : Prop} {σ : SSh u}
    (h : σ = SSh.had ∨ σ = SSh.cx ∨ σ = SSh.pauli ∨ σ = SSh.phase) : Subsingleton σ.O := by
  rcases h with rfl | rfl | rfl | rfl
  all_goals exact inferInstanceAs (Subsingleton Unit)

/-- The outcome of a measurement is visible. -/
theorem vis_injective {u : Prop} {σ : SSh u} (h : σ = SSh.measZ ∨ σ = SSh.measX) :
    Function.Injective σ.vis := by
  rcases h with rfl | rfl
  all_goals exact fun _ _ e => e

/-- **Circuits over the qubit alphabet with a terminal measurement**: every location is a Hadamard
gate, a `CNOT`, a Pauli operator or a phase gate, or it is a measurement in the basis of `Z` or `X`
of a qubit on which no later location acts. -/
theorem isTerminal_of_shapes {u : Prop} {Rd : Type} {rdL : F2 → Rd} {n : ℕ} {B M Out : Type}
    [Fintype B] [DecidableEq B] (C : ACircuit (alph u rdL) n B M Out)
    (h : ∀ i, (C.prog.sh i = SSh.had ∨ C.prog.sh i = SSh.cx ∨ C.prog.sh i = SSh.pauli ∨
      C.prog.sh i = SSh.phase) ∨ (C.prog.sh i = SSh.measZ ∨ C.prog.sh i = SSh.measX) ∧
        ∀ j, i < j → Disjoint (C.blk i) (C.blk j)) : C.IsTerminal := by
  intro i
  rcases h i with hi | ⟨hi, hd⟩
  · exact ⟨fun _ _ _ => (subsingleton_O hi).elim _ _, Or.inl (subsingleton_O hi)⟩
  · exact ⟨vis_injective hi, Or.inr hd⟩

end KitMeas

namespace StabKit

open KitMeas

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-- **Theorem 15.5 for every stabilizer code** with one logical qubit and distance at least
`2 t + 1`, `t ≥ 1` (Gottesman, Section 15.8.3). Let `s` be a circuit of Clifford gates with a
terminal measurement (`KitMeas.isTerminal_of_shapes`), with any input state, and let `m η` be below
the positive threshold `Kit.cohThreshold` of the gadget table of the code
(`Kit.cohThreshold_pos`). For every `ε > 0`, from some level of concatenation on, for every
Hamiltonian model of the simulation (Definition 15.2) with a bath on any Hilbert space, coupling
terms of norm at most `η` and at most `m` of them at each location, and for every mixed state of
the bath, the distribution of the measured outcomes is within statistical distance `ε` of the ideal
one. -/
theorem exists_level_statDist_stabCode (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) {u : Prop} (hu : ¬u) {Out : Type} [Fintype Out] [DecidableEq Out]
    (s : KSpec (alph u fun _ => ()) Out) (hs : s.circ.IsTerminal) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hlt : m * η < (stabTable hk hd u).cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ} (Mh : ((stabTable hk hd u).lev s L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {κ : Type} (ρ : BathMixture H κ),
        statDist (ρ.law fun h => outDistQ ((stabTable hk hd u).lev s L).circ.readR
          (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_of_isTerminal (stabTable_isFT hk hd hu) ht s hs hη0 hlt hε

/-- **A threshold for non-Markovian noise exists for every stabilizer code** (Gottesman,
Theorem 15.5, first statement): one positive rate `p_T`, for all circuits of Clifford gates with a
terminal measurement and all accuracies `ε`. -/
theorem exists_threshold_stabCode (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) :
    ∃ pT : ℝ, 0 < pT ∧ ∀ {Out : Type} [Fintype Out] [DecidableEq Out]
      (s : KSpec (alph False fun _ => ()) Out), s.circ.IsTerminal → ∀ {η : ℝ}, 0 ≤ η →
        ∀ {m : ℕ}, m * η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*)
          [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
          (Mh : ((stabTable hk hd False).lev s L).circ.HamModel H r),
          (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
          (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {κ : Type} (ρ : BathMixture H κ),
            statDist (ρ.law fun h => outDistQ ((stabTable hk hd False).lev s L).circ.readR
              (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε :=
  ⟨(stabTable hk hd False).cohThreshold t, (stabTable hk hd False).cohThreshold_pos t,
    fun s hs _ hη0 _ hlt _ hε => exists_level_statDist_stabCode hk ht hd id s hs hη0 hlt hε⟩

end StabKit

end HilbertMB
