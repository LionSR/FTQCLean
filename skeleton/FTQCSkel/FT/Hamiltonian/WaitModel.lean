/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Instance
import FTQCSkel.FT.Hamiltonian.WaitFill

/-!
# The Hamiltonian model of a circuit with its waiting steps

For a scheduled circuit with its waiting steps as locations (`QHam.wfill`) the Hamiltonian model
of Definition 15.2 is constructed for every bath and every coupling of one term per qubit: the
schedule of the model is the schedule of the circuit, all the gates of a time step being
performed during the step; the system Hamiltonian performs the locations; the coupling term of
a qubit acts at every time step at which a location (a gate or a wait) acts on the qubit, and
belongs to that location. Every location then carries at most two coupling terms, one for each
of its qubits, so the count of coupling terms per location, a hypothesis in the model with a
given schedule, is a theorem.

The coupling term of a qubit is switched off at the steps before the first and after the last
location of the qubit: a qubit that is not yet prepared, or already measured, is not coupled to
the bath. This restricts Definition 15.2, where the sum runs over all qubits at all times.

## Main statements

* `QHam.isSched_seqTime`: one location per time step is a schedule.
* `QHam.busy_wprog_iff`: in the filled circuit a location acts on a qubit at a step exactly when
  the qubit is alive.
* `QHam.exists_hamModel_wfill`: the Hamiltonian model.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- One location per time step, in the order of the program, is a schedule. -/
theorem isSched_seqTime (D : STower.Circuit Out) : IsSched D.prog (seqTime D) :=
  List.pairwise_iff_getElem.2 fun i j hi hj hij _ => by
    rw [seqTime_getElem, seqTime_getElem]
    exact hij

/-- In the filled program a location acts on the qubit `q` at the step `j` exactly when `q` is
alive at `j`. -/
theorem busy_wprog_iff {L Q : Type} [DecidableEq Q] [Fintype L] [Fintype Q]
    (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) :
    Busy (wprog P τ) (wtime P τ) j q ↔ Alive P τ j q := by
  constructor
  · rintro ⟨x, hx, hxj, hq⟩
    simp only [wprog, wlayer, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
      List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and] at hx
    obtain ⟨i, -, ⟨y, ⟨hy, -⟩, rfl⟩ | ⟨c, -, rfl⟩⟩ := hx
    · exact ⟨⟨y, hy, hq, hxj.le⟩, ⟨y, hy, hq, hxj.ge⟩⟩
    · have hqc : q = c.val.2 := Finset.mem_singleton.1 hq
      have hcj : (c.val.1 : ℕ) = j := hxj
      have h := c.property.1
      rw [hcj, ← hqc] at h
      exact h
  · intro h
    have hj : j < wsteps τ := by
      obtain ⟨y, -, -, hy⟩ := h.2
      exact lt_of_le_of_lt hy (lt_wsteps τ y.1)
    by_cases hb : Busy P τ j q
    · obtain ⟨x, hx, hxj, hq⟩ := hb
      refine ⟨(Sum.inl x.1, x.2), ?_, hxj, hq⟩
      simp only [wprog, wlayer, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
        List.mem_filter]
      exact ⟨j, hj, Or.inl ⟨x, ⟨hx, by simpa using hxj⟩, rfl⟩⟩
    · let c : WCell P τ := ⟨(⟨j, hj⟩, q), h, hb⟩
      refine ⟨(Sum.inr c, CSSTower.Op.wait q), ?_, rfl, Finset.mem_singleton_self q⟩
      simp only [wprog, wlayer, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map,
        List.mem_filter, Finset.mem_toList, Finset.mem_univ, true_and]
      exact ⟨j, hj, Or.inr ⟨c, by simp [c], rfl⟩⟩

open scoped Classical in
-- SKEL unit=g15.wait_thm155 size=L route=as exists_hamModel; one term per qubit, cloc its location
/-- **The Hamiltonian model of Definition 15.2 for a circuit with its waiting steps.** For a
scheduled circuit `F`, any continuous self-adjoint Hamiltonian `HB` of the bath and any continuous
self-adjoint coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a
Hamiltonian model of the filled circuit with the schedule of the circuit, the bath `HB`, coupling
terms of norm at most `η` whose sum at every time is the sum of the `g q` over the qubits on
which a location acts during the step, and at most two coupling terms at every location. -/
theorem exists_hamModel_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (HB : ℝ → CoherentTower.Op (Cfg (wfill F τ).L (wfill F τ).Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (wfill F τ).L H (∅ : Finset (wfill F τ).Q)) (hBc : Continuous HB)
    (g : (wfill F τ).Q → ℝ → CoherentTower.Op (Cfg (wfill F τ).L (wfill F τ).Q) H)
    (hg : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (wfill F τ).L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : HamModel (wfill F τ) H (Fintype.card (wfill F τ).Q - 1),
      M.steps = wsteps τ ∧ M.time = wtime F.prog τ ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      (∀ l, locCount M.cloc M.steps (some l) ≤ 2) ∧
      ∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
        ∑ q with Busy (wfill F τ).prog (wtime F.prog τ) j q, g q (j + s) := by
  sorry

end QHam
