/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitStabReg
import FTQCLean.FT.Generic.KitStabThreshold

/-!
# The threshold theorem for non-Markovian noise for all logical qubits of a code (Theorem 15.5)

Gottesman, Section 15.8.3, Theorem 15.5, for a stabilizer code with any number `k ≥ 1` of logical
qubits and distance at least `2 t + 1`: a circuit of Clifford gates on registers of `k` qubits, with
a terminal measurement of any of the qubits in the basis of `Z` or `X`, is simulated with an outcome
distribution as close to the ideal one as desired, if the strength of the coupling of computer and
bath is below the threshold. Every register is encoded in one block, whose qubits are encoded in
the concatenation of a code with one logical qubit, for example a subcode of the given code. All
locations of the simulation are subject to the noise.

## Main statements

* `KitMeas.isTerminal_reg_of_shapes`: which circuits over the alphabet of registers consist of
  unitary gates and a terminal measurement.
* `StabKit.exists_level_statDist_top_stabCode`: **Theorem 15.5** for all logical qubits of a code.
* `StabKit.exists_threshold_regs_stabCode`: one positive threshold for all circuits and accuracies.

**Scope restriction (Clifford circuits, noiseless encoding of the input):** as in
`StabKit.exists_level_statDist_stabCode`, the magic state is not in the alphabet, the input state is
arbitrary and encoded without noise, and the bound of the theorem on the overhead is not proved.
In this file the blocks of the levels below the highest encode one qubit each;
`StabKit.exists_level_statDist_tower_regs` has all logical qubits at every level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 12.4, 13.4, 15.8.3, Theorem 15.5 (p. 309), Lemmas 15.6
and 15.7.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip QHam QCoh CoherentTower NonMarkovianModel Kit

namespace KitMeas

open SteaneKit

/-- **Circuits over the alphabet of registers with a terminal measurement**: every location is a
Hadamard gate, a `CNOT`, a Pauli operator or a phase gate on qubits of the registers, or it is a
measurement in the basis of `Z` or `X` of a qubit of a register on which no later location acts. -/
theorem isTerminal_reg_of_shapes {u : Prop} {Rd lam : Type} [Fintype lam] [DecidableEq lam]
    {rdL : F2 → Rd} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
    (C : ACircuit ((alph u rdL).reg lam) n B M Out)
    (h : ∀ i, ((C.prog.sh i).1 = SSh.had ∨ (C.prog.sh i).1 = SSh.cx ∨
      (C.prog.sh i).1 = SSh.pauli ∨ (C.prog.sh i).1 = SSh.phase) ∨
      ((C.prog.sh i).1 = SSh.measZ ∨ (C.prog.sh i).1 = SSh.measX) ∧
        ∀ j, i < j → Disjoint (C.blk i) (C.blk j)) : C.IsTerminal := by
  intro i
  rcases h i with hi | ⟨hi, hd⟩
  · exact ⟨fun _ _ _ => (subsingleton_O hi).elim _ _, Or.inl (subsingleton_O hi)⟩
  · exact ⟨vis_injective hi, Or.inr hd⟩

end KitMeas

namespace StabKit

open KitMeas

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : StabCode ι}
  {S' : StabCode ι'} {t t' : ℕ}

/-- **Theorem 15.5 for all logical qubits of a stabilizer code** (Gottesman, Section 15.8.3). Let
`S` have a logical qubit and distance at least `2 t + 1`, and let `S'` have one logical qubit and
distance at least `2 t' + 1`, `t' ≥ 1`. Let `s` be a circuit of Clifford gates on registers of as
many qubits as `S` has logical ones, with a terminal measurement
(`KitMeas.isTerminal_reg_of_shapes`) and any input state, and let `m η` be below the positive
threshold of the gadget table of `S'`. The simulation encodes every register in a block of `S` and
every qubit of the block in the concatenation of `S'`. For every `ε > 0`, from some level of the
concatenation on, for every Hamiltonian model of the simulation (Definition 15.2) with a bath on any
Hilbert space, coupling terms of norm at most `η` and at most `m` of them at each location, and for
every mixed state of the bath, the distribution of the measured outcomes is within statistical
distance `ε` of the ideal one. -/
theorem exists_level_statDist_top_stabCode (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {u : Prop} (hu : ¬u)
    {Out : Type} [Fintype Out] [DecidableEq Out]
    (s : KSpec ((alph u fun _ => ()).reg (Fin S.numLogical)) Out) (hs : s.circ.IsTerminal) {η : ℝ}
    (hη0 : 0 ≤ η) {m : ℕ} (hlt : m * η < (stabTable hk' hd' u).cohThreshold t') {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      [CompleteSpace H] {r : ℕ}
      (Mh : ((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) L).circ.HamModel H r),
      (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
      (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {κ : Type} (ρ : BathMixture H κ),
        statDist (ρ.law fun h => outDistQ
          ((stabTable hk' hd' u).lev ((stabRegTable hk t u).ftSpec s) L).circ.readR
            (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε :=
  Kit.exists_level_statDist_top (stabRegTable_isFT hk hd hu) (stabTable_isFT hk' hd' hu) ht s hs hη0
    hlt hε

/-- **A threshold for non-Markovian noise exists for all logical qubits of every stabilizer code**
(Gottesman, Theorem 15.5, first statement) with a logical qubit and distance at least `2 t + 1`,
`t ≥ 1`: there are a code `S'` with one logical qubit on the same qubits, of distance at least
`2 t + 1`, and one positive rate `p_T`, for all circuits of Clifford gates on registers with a
terminal measurement and all accuracies `ε`. -/
theorem exists_threshold_regs_stabCode (hk : 0 < S.numLogical) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) :
    ∃ (S' : StabCode ι) (hk' : S'.numLogical = 1) (hd' : S'.DistGE (2 * t + 1)) (pT : ℝ), 0 < pT ∧
      ∀ {Out : Type} [Fintype Out] [DecidableEq Out]
        (s : KSpec ((alph False fun _ => ()).reg (Fin S.numLogical)) Out), s.circ.IsTerminal →
        ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ L₀, ∀ L ≥ L₀,
          ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
            (Mh : ((stabTable hk' hd' False).lev
              ((stabRegTable hk t False).ftSpec s) L).circ.HamModel H r),
            (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
            (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {κ : Type} (ρ : BathMixture H κ),
              statDist (ρ.law fun h => outDistQ
                ((stabTable hk' hd' False).lev ((stabRegTable hk t False).ftSpec s) L).circ.readR
                  (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε := by
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  exact ⟨S', hk', hd', (stabTable hk' hd' False).cohThreshold t,
    (stabTable hk' hd' False).cohThreshold_pos t, fun s hs _ hη0 _ hlt _ hε =>
      exists_level_statDist_top_stabCode hk hd hk' ht hd' id s hs hη0 hlt hε⟩

end StabKit

end HilbertMB
