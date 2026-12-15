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
  choose k hkH hkloc hkid using fun l =>
    exists_ideal_generator (H := H) D (D.prog[seqTime D l]'(seqTime_lt D l))
  /- The coupling term of the slot `a`: the coupling of its qubit during the steps at which a
  location acts on it. -/
  let c : ℕ → D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun j q t => if Busy D.prog σ j q then g q t else 0
  let hSB : Fin (Fintype.card D.Q - 1 + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun a t => (slotQubit a).elim 0 fun q => c ⌊t⌋₊ q t
  let cloc : ℕ → Fin (Fintype.card D.Q - 1 + 1) → Option D.L := fun j a =>
    (slotQubit a).bind fun q =>
      if h : Busy D.prog σ j q then some (Classical.choose h).1 else none
  have hSBeq : ∀ (j : ℕ) a, ∀ s ∈ Set.Ico (0 : ℝ) 1,
      hSB a (j + s) = (slotQubit a).elim 0 fun q => c j q (j + s) := by
    intro j a s hs
    simp only [hSB, floor_natCast_add hs]
  have hcSA : ∀ j q t, IsSelfAdjoint (c j q t) := fun j q t => by
    simp only [c]
    split_ifs
    · exact hg q t
    · exact isSelfAdjoint_zero_op (L := D.L) (Q := D.Q)
  have hcl : ∀ j a l, cloc j a = some l → ∃ q, slotQubit a = some q ∧
      ∃ x ∈ D.prog, x.1 = l ∧ σ x.1 = j ∧ q ∈ opSupp x.2 ∧ c j q = g q := by
    intro j a l h
    cases hq : slotQubit a with
    | none => simp [cloc, hq] at h
    | some q =>
      simp only [cloc, hq, Option.bind_some] at h
      split_ifs at h with hb
      obtain ⟨hx, hj, hqx⟩ := Classical.choose_spec hb
      exact ⟨q, rfl, _, hx, Option.some_injective _ h, hj, hqx, by simp [c, hb]⟩
  refine ⟨{
    steps := N
    one_le_steps := hN1
    time := σ
    time_lt := hN
    time_sorted := hs
    disjoint := hσ.imp fun h he => by
      by_contra hd
      exact (h hd).ne he
    k := fun l _ => k l
    k_isHermitian := fun l _ => hkH l
    k_continuousOn := fun _ => continuousOn_const
    k_local := fun x hx _ => by
      have h := hkloc x.1
      rwa [getElem_seqTime D hx] at h
    k_ideal := fun x hx Ψ hΨ => by
      rcases subsingleton_or_nontrivial H with hH | hH
      · ext p
        exact Subsingleton.elim _ _
      rw [timeOrderedExp_const _ zero_le_one]
      have h := hkid x.1
      rw [getElem_seqTime D hx] at h
      exact h Ψ hΨ
    HB := HB
    HB_isSelfAdjoint := hB
    HB_mem := hBm
    HB_stepwise := IsStepwiseContinuous.of_continuousOn hBc.continuousOn
    hSB := hSB
    hSB_isSelfAdjoint := fun a t => by
      simp only [hSB]
      cases slotQubit a with
      | none => exact isSelfAdjoint_zero_op (L := D.L) (Q := D.Q)
      | some q => exact hcSA _ q t
    hSB_stepwise := fun a j _ => by
      refine ⟨fun s => (slotQubit a).elim 0 fun q => c j q (j + s), ?_,
        fun s hs => hSBeq j a s hs⟩
      cases slotQubit a with
      | none => exact continuousOn_const
      | some q =>
        simp only [Option.elim_some, c]
        split_ifs
        · exact ((hgc q).comp (continuous_const.add continuous_id)).continuousOn
        · exact continuousOn_const
    cloc := cloc
    cloc_some := fun j _ a l h => by
      obtain ⟨q, hq, x, hx, rfl, hj, hqx, hc⟩ := hcl j a l h
      refine ⟨x, hx, rfl, hj, fun s hs => ?_⟩
      rw [hSBeq j a s hs, hq, Option.elim_some, hc]
      exact qloc_mono (singleton_subset_iff.2 hqx) (hgm q _)
    cloc_none := fun j _ a h s hs => by
      rw [hSBeq j a s hs]
      cases hq : slotQubit a with
      | none => rfl
      | some q =>
        simp only [cloc, hq, Option.bind_some, dite_eq_right_iff, reduceCtorEq, imp_false] at h
        simp [c, h] }, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · intro a s _
    simp only [hSB]
    cases slotQubit a with
    | none => simpa using hη
    | some q =>
      simp only [Option.elim_some, c]
      split_ifs
      · exact hgη q _
      · simpa using hη
  · intro l
    set x₀ := D.prog[seqTime D l]'(seqTime_lt D l)
    refine (card_le_card (t := {σ l} ×ˢ (opSupp x₀.2).image qubitSlot)
      fun p hp => ?_).trans ?_
    · simp only [mem_filter, mem_product, mem_range, mem_univ, and_true] at hp
      obtain ⟨q, hq, x, hx, hxl, hj, hqx, -⟩ := hcl p.1 p.2 l hp.2
      have hx₀ : x₀ = x := by
        simp only [x₀, ← hxl]
        exact getElem_seqTime D hx
      rw [mem_product, mem_singleton, mem_image, ← hxl, hj]
      exact ⟨rfl, q, hx₀ ▸ hqx, (eq_qubitSlot_of_slotQubit hq).symm⟩
    · rw [card_product, card_singleton, one_mul]
      exact card_image_le.trans (card_opSupp_le_two _)
  · intro j _ s hs
    simp only
    rw [Finset.sum_congr rfl fun a _ => hSBeq j a s hs, sum_slotQubit_elim, sum_filter]

/-- In the program with its prewaits a location acts on the qubit `q` at the step `j` exactly
when `j` is a step of the schedule and a location of the program acts on `q` at `j`, or `q` is
not excluded and fresh at `j`. -/
theorem busy_pprog_iff {L Q : Type} [DecidableEq Q] [Fintype L] [Fintype Q]
    (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (T : Set Q) (j : ℕ) (q : Q) :
    Busy (pprog P τ T) (ptime P τ T) j q ↔
      j < wsteps τ ∧ (Busy P τ j q ∨ (q ∉ T ∧ Fresh P τ j q)) := by
  constructor
  · rintro ⟨x, hx, hxj, hq⟩
    rcases mem_pprog.mp hx with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
    · exact ⟨hxj ▸ lt_wsteps τ y.1, Or.inl ⟨y, hy, hxj, hq⟩⟩
    · have hqc : q = c.val.2 := Finset.mem_singleton.1 hq
      have hcj : (c.val.1 : ℕ) = j := hxj
      subst hqc hcj
      exact ⟨c.val.1.isLt, Or.inr c.property⟩
  · rintro ⟨hj, ⟨x, hx, hxj, hq⟩ | ⟨hT, hf⟩⟩
    · exact ⟨(Sum.inl x.1, x.2), mem_pprog.mpr (Or.inl ⟨x, hx, rfl⟩), hxj, hq⟩
    · exact ⟨(Sum.inr ⟨(⟨j, hj⟩, q), hT, hf⟩, CSSTower.Op.wait q),
        mem_pprog.mpr (Or.inr ⟨_, rfl⟩), rfl, Finset.mem_singleton_self q⟩

/-- **A qubit that is not done is busy or fresh**, in a program in which a location acts on
every alive qubit at every step: from time `0` to its last location, a qubit is fresh or acted
on. -/
theorem busy_or_fresh_iff_not_done {L Q : Type} [DecidableEq Q] {P : List (L × CSSTower.Op Q)}
    {τ : L → ℕ} (hfull : IsFull P τ) (j : ℕ) (q : Q) :
    Busy P τ j q ∨ Fresh P τ j q ↔ ¬ Done P τ j q := by
  constructor
  · rintro (⟨x, hx, hxj, hq⟩ | hf) ⟨⟨y, hy, hqy⟩, hd⟩
    · exact (hd x hx hq).ne hxj
    · exact (hd y hy hqy).not_gt (hf y hy hqy)
  · intro hd
    by_cases h : ∃ x ∈ P, q ∈ opSupp x.2 ∧ τ x.1 ≤ j
    · refine Or.inl (hfull j q ⟨h, ?_⟩)
      obtain ⟨x, hx, hq, -⟩ := h
      by_contra hy
      push Not at hy
      exact hd ⟨⟨x, hx, hq⟩, hy⟩
    · push Not at h
      exact Or.inr h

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
  obtain ⟨M, hsteps, htime, hHB, hη', hloc, hsum⟩ := exists_hamModel_sched (pfill D σ ∅)
    (ptime D.prog σ ∅) (wsteps σ) (isSched_pprog hσ ∅) (sorted_pprog D.prog σ ∅)
    (ptime_lt D.prog σ ∅) (Nat.succ_pos _) HB hB hBm hBc g hg hgm hgc hη hgη
  refine ⟨M, hsteps, htime, hHB, hη', hloc, fun j hj s hs => ?_⟩
  rw [hsum j hj s hs, sum_filter, sum_filter]
  exact Finset.sum_congr rfl fun q _ =>
    if_congr (busy_pfill_iff_not_done hfull (hsteps ▸ hj) q) rfl rfl

end QHam
