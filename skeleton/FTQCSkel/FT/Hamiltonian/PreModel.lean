/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitModel
import FTQCSkel.FT.Hamiltonian.PreFill

/-!
# The Hamiltonian model of a circuit with its prewaits

`QHam.exists_hamModel_wfill` builds the Hamiltonian model of Definition 15.2 on a circuit with
its waiting steps, for every bath and every coupling of one term per qubit; its proof uses only
that the schedule is a schedule of the program, that the program is ordered by it and that its
steps are below the number of steps. `QHam.exists_hamModel_sched` is that construction for every
such circuit (a generalized copy of `QHam.exists_hamModel_wfill`, whose statement is the case of
`QHam.wfill`).

On the circuit `QHam.pfill D σ ∅` of a circuit `D` in which a location acts on every alive qubit
at every step, a location acts on the qubit `q` at the step `j` exactly when `q` is not done at
`j` (`QHam.busy_pfill_iff_not_done`): from time `0` to its last location. The model of
`QHam.exists_hamModel_pfill` couples every qubit to the bath during these steps, and every
location still carries at most two coupling terms.

The coupling of a qubit after its last location is not included; see the docstring of
`QHam.HamSimulatesPre`.

## Main statements

* `QHam.exists_hamModel_sched`: the model of a scheduled circuit ordered by its schedule.
* `QHam.busy_pprog_iff`, `QHam.busy_or_fresh_iff_not_done`: the steps of a qubit with a location.
* `QHam.exists_hamModel_pfill`: the model of a circuit with its prewaits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
-- SKEL unit=g15.ap_model size=M route=copy exists_hamModel_wfill with wtime/wsteps := σ/N
/-- **The Hamiltonian model of Definition 15.2 for a scheduled circuit ordered by its
schedule** (generalized copy of `QHam.exists_hamModel_wfill`). For a circuit `D` with a schedule
`σ` of its program, the program ordered by `σ` and every step below `N ≥ 1`, any continuous
self-adjoint Hamiltonian `HB` of the bath and any continuous self-adjoint coupling `g q` of each
qubit `q` to the bath of norm at most `η`, there is a Hamiltonian model of `D` with `N` steps,
the schedule `σ`, the bath `HB`, coupling terms of norm at most `η` whose sum at every time is
the sum of the `g q` over the qubits on which a location acts during the step, and at most two
coupling terms at every location. -/
theorem exists_hamModel_sched (D : STower.Circuit Out) (σ : D.L → ℕ) (N : ℕ)
    (hσ : IsSched D.prog σ) (hs : D.prog.Pairwise fun x y => σ x.1 ≤ σ y.1)
    (hN : ∀ l, σ l < N) (hN1 : 1 ≤ N)
    (HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc D.L H (∅ : Finset D.Q)) (hBc : Continuous HB)
    (g : D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H) (hg : ∀ q s, IsSelfAdjoint (g q s))
    (hgm : ∀ q s, g q s ∈ qloc D.L H {q}) (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η)
    (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel D H (Fintype.card D.Q - 1),
      M.steps = N ∧ M.time = σ ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
        ∑ q with Busy D.prog σ j q, g q (j + s) := by
  sorry

-- SKEL unit=g15.ap_model size=S route=copy busy_wprog_iff; mem_pprog, a prewait is on its own qubit
/-- In the program with its prewaits a location acts on the qubit `q` at the step `j` exactly
when `j` is a step of the schedule and a location of the program acts on `q` at `j`, or `q` is
not excluded and fresh at `j`. -/
theorem busy_pprog_iff {L Q : Type} [DecidableEq Q] [Fintype L] [Fintype Q]
    (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) (j : ℕ) (q : Q) :
    Busy (pprog P τ T) (ptime P τ T) j q ↔
      j < wsteps τ ∧ (Busy P τ j q ∨ (q ∉ T ∧ Fresh P τ j q)) := by
  sorry

-- SKEL unit=g15.ap_model size=S route=cases on a location on q at or before j (Alive, hfull) or not
/-- **A qubit that is not done is busy or fresh**, in a program in which a location acts on
every alive qubit at every step: from time `0` to its last location, a qubit is fresh or acted
on. -/
theorem busy_or_fresh_iff_not_done {L Q : Type} [DecidableEq Q] {P : List (L × CSSTower.Op Q)}
    {τ : L → ℕ} (hfull : IsFull P τ) (j : ℕ) (q : Q) :
    Busy P τ j q ∨ Fresh P τ j q ↔ ¬ Done P τ j q := by
  sorry

open scoped Classical in
/-- **The coupled qubits of the circuit with its prewaits**: below the number of steps, in a
program in which a location acts on every alive qubit at every step, a location of the program
with its prewaits acts on `q` at `j` exactly when `q` is not done at `j`. -/
theorem busy_pfill_iff_not_done {L Q : Type} [DecidableEq Q] [Fintype L] [Fintype Q]
    {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hfull : IsFull P τ) {j : ℕ} (hj : j < wsteps τ)
    (q : Q) : Busy (pprog P τ ∅) (ptime P τ ∅) j q ↔ ¬ Done P τ j q := by
  rw [busy_pprog_iff, ← busy_or_fresh_iff_not_done hfull]
  simp [hj]

open scoped Classical in
-- SKEL unit=g15.ap_model size=S route=exists_hamModel_sched (N = wsteps σ), busy_pfill_iff_not_done
/-- **The Hamiltonian model of Definition 15.2 with every qubit coupled before its first
location.** For a circuit `D` with a schedule `σ` in which a location acts on every alive qubit
at every step, any continuous self-adjoint Hamiltonian `HB` of the bath and any continuous
self-adjoint coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a
Hamiltonian model of the circuit with its prewaits `QHam.pfill D σ ∅`, with its schedule, the
bath `HB` and coupling terms of norm at most `η`, at most two at every location, whose sum at
every time `j + s` is the sum of the `g q` over the qubits `q` that are not done at `j`: every
qubit is coupled from time `0` to the step of its last location.

Restricted relative to Definition 15.2: a qubit is not coupled after its last location. -/
theorem exists_hamModel_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (hσ : IsSched D.prog σ)
    (hfull : IsFull D.prog σ)
    (HB : ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (pfill D σ ∅).L H (∅ : Finset (pfill D σ ∅).Q))
    (hBc : Continuous HB)
    (g : (pfill D σ ∅).Q → ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H)
    (hg : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (pfill D σ ∅).L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel (pfill D σ ∅) H (Fintype.card (pfill D σ ∅).Q - 1),
      M.steps = wsteps σ ∧ M.time = ptime D.prog σ ∅ ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
        ∑ q with ¬ Done D.prog σ j q, g q (j + s) := by
  sorry

end QHam
