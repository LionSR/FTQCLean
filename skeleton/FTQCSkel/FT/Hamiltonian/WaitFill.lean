/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLocal
import FTQCLean.FT.Tower.PhaseThreshold

/-!
# Circuits whose waiting steps are locations

In the Hamiltonian model of Definition 15.2 the coupling to the bath acts on a qubit at every
time step, whether a gate acts on it or not, so the fault-path expansion of Theorem 15.5 needs a
location at every step of every qubit: a qubit on which no gate acts carries a wait location
(Gottesman, Section 10.1.2, and the count of locations in the proof of Theorem 15.5, p. 309).

This file adds these wait locations to a Clifford circuit with a schedule. A schedule gives a time
step to every location (`QHam.IsSched`: two locations on a common qubit are performed in the
order of the program). A qubit is alive from the step of its first location to the step of its
last (`QHam.Alive`); the filled circuit `QHam.wfill` has, besides the locations of the circuit, a
plain wait at every step of every alive qubit on which no location acts, its program is ordered
by the time steps, and every wait is attributed to the last location before it on its qubit
(`QHam.wattr`). A fault at such a wait is a fault after that location: the record distribution of
the filled circuit with Pauli faults is that of the circuit with the faults of the waits moved
to these locations (`QHam.recDist_wfill`).

## Main definitions

* `QHam.IsSched`, `QHam.Alive`, `QHam.Busy`, `QHam.IsFull`: schedules, and circuits in which every
  alive qubit carries a location at every step.
* `QHam.wfill`: the circuit with its waiting steps as locations; `QHam.wtime` its schedule and
  `QHam.wattr` the attribution of its locations to those of the circuit.

## Main statements

* `QHam.isSched_wprog`, `QHam.sorted_wprog`, `QHam.isFull_wprog`: the filled circuit is scheduled
  by `QHam.wtime`, in the order of its program, and every alive qubit carries a location at
  every step.
* `QHam.prepFirstH_wfill`: its locations act on prepared qubits if those of the circuit do.
* `QHam.recDist_wfill`, `QHam.bornLaw_wfill_zero`: Pauli faults at the waits are Pauli faults at
  the attributed locations; the ideal outcome distribution is unchanged.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308) and the proof of Theorem 15.5 (p. 309); wait locations, Section 10.1.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

section Prog

variable {L Q : Type} [DecidableEq Q]

/-- **A schedule of a program**: a time step for every location such that two locations with a
common qubit are performed in the order of the program, at different steps. -/
def IsSched (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) : Prop :=
  P.Pairwise fun x y => ¬ Disjoint (opSupp x.2) (opSupp y.2) → τ x.1 < τ y.1

/-- A location acts on the qubit `q` at the step `j`. -/
def Busy (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) : Prop :=
  ∃ x ∈ P, τ x.1 = j ∧ q ∈ opSupp x.2

/-- **The qubit `q` is alive at the step `j`**: a location acts on it at `j` or before, and one
at `j` or after. -/
def Alive (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) : Prop :=
  (∃ x ∈ P, q ∈ opSupp x.2 ∧ τ x.1 ≤ j) ∧ ∃ y ∈ P, q ∈ opSupp y.2 ∧ j ≤ τ y.1

/-- **A program with its waiting steps as locations**: a location acts on every alive qubit at
every step. -/
def IsFull (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) : Prop :=
  ∀ j q, Alive P τ j q → Busy P τ j q

/-- The location `l` is the last location acting on `q` before the step `j`. -/
def IsPrev (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) (q : Q) (l : L) : Prop :=
  ∃ x ∈ P, x.1 = l ∧ q ∈ opSupp x.2 ∧ τ l < j ∧
    ∀ y ∈ P, q ∈ opSupp y.2 → τ y.1 < j → τ y.1 ≤ τ l

/-- Two entries of a list on which a relation holds pairwise are equal or related in one of the
two orders. -/
theorem eq_or_rel_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (h : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) : a = b ∨ R a b ∨ R b a := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact Or.inl rfl
    · exact Or.inr (Or.inl (h.1 b hb'))
    · exact Or.inr (Or.inr (h.1 a ha'))
    · exact ih h.2 ha' hb'

/-- For a schedule, two entries of the program with a common qubit and the same time step are
equal. -/
theorem IsSched.eq_of_time_eq {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    {x y : L × CSSTower.Op Q} (hx : x ∈ P) (hy : y ∈ P) (hxy : ¬ Disjoint (opSupp x.2) (opSupp y.2))
    (ht : τ x.1 = τ y.1) : x = y := by
  rcases eq_or_rel_of_pairwise hτ hx hy with h | h | h
  · exact h
  · exact absurd (h hxy) (by omega)
  · exact absurd (h (fun h' => hxy h'.symm)) (by omega)

/-- For a schedule, the last location before a step on a qubit is unique. -/
theorem IsPrev.eq {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) {j : ℕ} {q : Q}
    {l l' : L} (h : IsPrev P τ j q l) (h' : IsPrev P τ j q l') : l = l' := by
  obtain ⟨x, hx, rfl, hq, hj, hmax⟩ := h
  obtain ⟨y, hy, rfl, hq', hj', hmax'⟩ := h'
  have e := hτ.eq_of_time_eq hx hy
    (Finset.not_disjoint_iff.mpr ⟨q, hq, hq'⟩) (le_antisymm (hmax' x hx hq hj) (hmax y hy hq' hj'))
  rw [e]

variable [Fintype L]

/-- The number of time steps of a schedule. -/
def wsteps (τ : L → ℕ) : ℕ :=
  univ.sup τ + 1

omit [DecidableEq Q] in
theorem lt_wsteps (τ : L → ℕ) (l : L) : τ l < wsteps τ :=
  Nat.lt_succ_of_le (le_sup (f := τ) (mem_univ l))

/-- **The waiting cells of a scheduled program**: the steps of the alive qubits on which no
location acts. -/
abbrev WCell (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) : Type :=
  {c : Fin (wsteps τ) × Q // Alive P τ c.1 c.2 ∧ ¬ Busy P τ c.1 c.2}

/-- The time step of a location of the filled program. -/
def wtime (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) : L ⊕ WCell P τ → ℕ :=
  Sum.elim τ fun c => (c.val.1 : ℕ)

theorem wtime_lt (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (x : L ⊕ WCell P τ) :
    wtime P τ x < wsteps τ := by
  rcases x with l | c
  · exact lt_wsteps τ l
  · exact c.val.1.isLt

/-- The last location before a waiting cell on its qubit. -/
noncomputable def wprev (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (c : WCell P τ) : L :=
  haveI : Nonempty L := c.property.1.1.elim fun x _ => ⟨x.1⟩
  Classical.epsilon fun l => IsPrev P τ c.val.1 c.val.2 l

/-- **The attribution of the locations of the filled program**: a location of the program to
itself, a wait to the last location before it on its qubit. -/
noncomputable def wattr (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) : L ⊕ WCell P τ → L :=
  Sum.elim id (wprev P τ)

@[simp]
theorem wattr_inl (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (l : L) :
    wattr P τ (Sum.inl l) = l := rfl

/-- A waiting cell has a last location before it on its qubit. -/
theorem exists_isPrev (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (c : WCell P τ) :
    ∃ l, IsPrev P τ c.val.1 c.val.2 l := by
  classical
  obtain ⟨⟨x, hx, hq, hle⟩, -⟩ := c.property.1
  have hlt : τ x.1 < c.val.1 := lt_of_le_of_ne hle fun h => c.property.2 ⟨x, hx, h, hq⟩
  set s := (P.filter fun y => decide (c.val.2 ∈ opSupp y.2 ∧ τ y.1 < c.val.1)).toFinset
  have hs : x ∈ s := by simp [s, hx, hq, hlt]
  obtain ⟨y, hy, hmax⟩ := s.exists_max_image (fun y => τ y.1) ⟨x, hs⟩
  simp only [s, List.mem_toFinset, List.mem_filter, decide_eq_true_eq] at hy hmax
  exact ⟨y.1, y, hy.1, rfl, hy.2.1, hy.2.2, fun z hz hzq hzt => hmax z ⟨hz, hzq, hzt⟩⟩

/-- A wait is attributed to the last location before it on its qubit. -/
theorem isPrev_wattr (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (c : WCell P τ) :
    IsPrev P τ c.val.1 c.val.2 (wattr P τ (Sum.inr c)) := by
  have : Nonempty L := c.property.1.1.elim fun x _ => ⟨x.1⟩
  exact Classical.epsilon_spec (exists_isPrev P τ c)

variable [Fintype Q]

open scoped Classical in
noncomputable instance WCell.instFintype (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    Fintype (WCell P τ) :=
  Subtype.fintype _

/-- The locations of the step `j` of the filled program: those of the program, then a wait on
every waiting cell of the step. -/
noncomputable def wlayer (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) :
    List ((L ⊕ WCell P τ) × CSSTower.Op Q) :=
  ((P.filter fun x => τ x.1 = j).map fun x => (Sum.inl x.1, x.2)) ++
    ((univ : Finset (WCell P τ)).toList.filter fun c => (c.val.1 : ℕ) = j).map
      fun c => (Sum.inr c, CSSTower.Op.wait c.val.2)

/-- **The filled program**: step after step, the locations of the step and the waits of its
waiting cells. -/
noncomputable def wprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    List ((L ⊕ WCell P τ) × CSSTower.Op Q) :=
  (List.range (wsteps τ)).flatMap (wlayer P τ)

/-- The locations of the step `j` of the filled program: the locations of the program at the
step `j` and the waits on the waiting cells of the step. -/
theorem mem_wlayer {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {j : ℕ}
    {e : (L ⊕ WCell P τ) × CSSTower.Op Q} :
    e ∈ wlayer P τ j ↔ (∃ y ∈ P, τ y.1 = j ∧ e = (Sum.inl y.1, y.2)) ∨
      ∃ c : WCell P τ, (c.val.1 : ℕ) = j ∧ e = (Sum.inr c, CSSTower.Op.wait c.val.2) := by
  simp only [wlayer, List.mem_append, List.mem_map, List.mem_filter, decide_eq_true_eq,
    Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro (⟨y, ⟨hy, hj⟩, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨y, hy, hj, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩
  · rintro (⟨y, hy, hj, rfl⟩ | ⟨c, hc, rfl⟩)
    · exact Or.inl ⟨y, ⟨hy, hj⟩, rfl⟩
    · exact Or.inr ⟨c, hc, rfl⟩

/-- The locations of the step `j` of the filled program have the time step `j`. -/
theorem wtime_of_mem_wlayer {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} {j : ℕ}
    {e : (L ⊕ WCell P τ) × CSSTower.Op Q} (he : e ∈ wlayer P τ j) : wtime P τ e.1 = j := by
  rcases mem_wlayer.mp he with ⟨y, -, hj, rfl⟩ | ⟨c, hc, rfl⟩
  · exact hj
  · exact hc

/-- The locations of the filled program: those of the program and a wait on every waiting
cell. -/
theorem mem_wprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ}
    {e : (L ⊕ WCell P τ) × CSSTower.Op Q} :
    e ∈ wprog P τ ↔ (∃ y ∈ P, e = (Sum.inl y.1, y.2)) ∨
      ∃ c : WCell P τ, e = (Sum.inr c, CSSTower.Op.wait c.val.2) := by
  simp only [wprog, List.mem_flatMap, List.mem_range, mem_wlayer]
  constructor
  · rintro ⟨j, -, ⟨y, hy, -, rfl⟩ | ⟨c, -, rfl⟩⟩
    · exact Or.inl ⟨y, hy, rfl⟩
    · exact Or.inr ⟨c, rfl⟩
  · rintro (⟨y, hy, rfl⟩ | ⟨c, rfl⟩)
    · exact ⟨τ y.1, lt_wsteps τ y.1, Or.inl ⟨y, hy, rfl, rfl⟩⟩
    · exact ⟨c.val.1, c.val.1.isLt, Or.inr ⟨c, rfl, rfl⟩⟩

/-- The locations of the filled program have distinct labels. -/
theorem wprog_nodup (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (hP : (P.map Prod.fst).Nodup) :
    ((wprog P τ).map Prod.fst).Nodup := by
  rw [wprog, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun j _ => ?_, ?_⟩
  · simp only [wlayer, List.map_append, List.map_map]
    refine List.Nodup.append ?_ ?_ ?_
    · have h : ((P.filter fun x => decide (τ x.1 = j)).map Prod.fst).Nodup :=
        hP.sublist (List.filter_sublist.map _)
      simpa [List.map_map, Function.comp_def] using h.map Sum.inl_injective
    · exact ((Finset.nodup_toList _).filter _).map (fun _ _ h => Sum.inr_injective h)
    · simp [List.disjoint_left]
  · refine List.pairwise_lt_range.imp fun {i j} hij => ?_
    rw [Function.onFun, List.disjoint_left]
    intro x hx hx'
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hx
    obtain ⟨e', he', hee⟩ := List.mem_map.mp hx'
    have h1 := wtime_of_mem_wlayer he
    have h2 := wtime_of_mem_wlayer he'
    rw [hee] at h2
    omega

/-- Every label of the filled program is the label of a location. -/
theorem wprog_complete (P : List (L × CSSTower.Op Q)) (τ : L → ℕ)
    (hP : ∀ l : L, l ∈ P.map Prod.fst) (x : L ⊕ WCell P τ) : x ∈ (wprog P τ).map Prod.fst := by
  rcases x with l | c
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (hP l)
    exact List.mem_map.mpr ⟨_, mem_wprog.mpr (Or.inl ⟨y, hy, rfl⟩), rfl⟩
  · exact List.mem_map.mpr ⟨_, mem_wprog.mpr (Or.inr ⟨c, rfl⟩), rfl⟩

/-- The filled program is ordered by the time steps. -/
theorem sorted_wprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    (wprog P τ).Pairwise fun x y => wtime P τ x.1 ≤ wtime P τ y.1 := by
  rw [wprog, List.pairwise_flatMap]
  refine ⟨fun j _ => List.pairwise_of_forall_mem_list fun x hx y hy => ?_, ?_⟩
  · rw [wtime_of_mem_wlayer hx, wtime_of_mem_wlayer hy]
  · refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy => ?_
    rw [wtime_of_mem_wlayer hx, wtime_of_mem_wlayer hy]
    exact hij.le

/-- The locations of one step of the filled program act on disjoint sets of qubits. -/
theorem pairwise_disjoint_wlayer {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    (j : ℕ) : (wlayer P τ j).Pairwise fun x y => Disjoint (opSupp x.2) (opSupp y.2) := by
  rw [wlayer, List.pairwise_append, List.pairwise_map, List.pairwise_map]
  refine ⟨?_, ?_, ?_⟩
  · refine (hτ.sublist List.filter_sublist).imp_of_mem fun {x y} hx hy h => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hx hy
    by_contra hd
    have := h hd
    omega
  · refine (((Finset.nodup_toList _).filter _)).imp_of_mem fun {c c'} hc hc' hne => ?_
    simp only [List.mem_filter, decide_eq_true_eq] at hc hc'
    simp only [opSupp, Finset.disjoint_singleton]
    intro hq
    refine hne (Subtype.ext (Prod.ext (Fin.ext (hc.2.trans hc'.2.symm)) hq))
  · intro x hx y hy
    obtain ⟨y', hy', rfl⟩ := List.mem_map.mp hy
    obtain ⟨x', hx', rfl⟩ := List.mem_map.mp hx
    simp only [List.mem_filter, decide_eq_true_eq] at hx' hy'
    simp only [opSupp, Finset.disjoint_singleton_right]
    intro hq
    exact y'.property.2 ⟨x', hx'.1, hx'.2.trans hy'.2.symm, hq⟩

/-- The time steps of the filled program are a schedule. -/
theorem isSched_wprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ) :
    IsSched (wprog P τ) (wtime P τ) := by
  rw [IsSched, wprog, List.pairwise_flatMap]
  refine ⟨fun j _ => (pairwise_disjoint_wlayer hτ j).imp fun h h' => absurd h h', ?_⟩
  refine List.pairwise_lt_range.imp fun {i j} hij x hx y hy _ => ?_
  rw [wtime_of_mem_wlayer hx, wtime_of_mem_wlayer hy]
  exact hij

/-- In the filled program a location acts on every alive qubit at every step. -/
theorem isFull_wprog (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    IsFull (wprog P τ) (wtime P τ) := by
  rintro j q ⟨⟨x, hx, hqx, hxj⟩, ⟨y, hy, hqy, hyj⟩⟩
  have hA : Alive P τ j q := by
    refine ⟨?_, ?_⟩
    · rcases mem_wprog.mp hx with ⟨x', hx', rfl⟩ | ⟨c, rfl⟩
      · exact ⟨x', hx', hqx, hxj⟩
      · obtain ⟨⟨z, hz, hqz, hzc⟩, -⟩ := c.property.1
        simp only [opSupp, Finset.mem_singleton] at hqx
        subst hqx
        exact ⟨z, hz, hqz, hzc.trans hxj⟩
    · rcases mem_wprog.mp hy with ⟨y', hy', rfl⟩ | ⟨c, rfl⟩
      · exact ⟨y', hy', hqy, hyj⟩
      · obtain ⟨-, ⟨z, hz, hqz, hzc⟩⟩ := c.property.1
        simp only [opSupp, Finset.mem_singleton] at hqy
        subst hqy
        exact ⟨z, hz, hqz, hyj.trans hzc⟩
  by_cases hB : Busy P τ j q
  · obtain ⟨z, hz, hzj, hqz⟩ := hB
    exact ⟨_, mem_wprog.mpr (Or.inl ⟨z, hz, rfl⟩), hzj, hqz⟩
  · have hj : j < wsteps τ := by
      obtain ⟨-, ⟨z, -, -, hz⟩⟩ := hA
      exact lt_of_le_of_lt hz (lt_wsteps τ z.1)
    exact ⟨_, mem_wprog.mpr (Or.inr ⟨⟨(⟨j, hj⟩, q), hA, hB⟩, rfl⟩), rfl,
      Finset.mem_singleton_self q⟩

end Prog

section Circuit

variable {Out : Type}

/-- **The circuit with its waiting steps as locations**: the qubits of `F`, the locations of `F`
and a plain wait on every waiting cell of the schedule `τ`, in the order of the time steps; the
readout ignores the cells of the waits. -/
noncomputable def wfill (F : STower.Circuit Out) (τ : F.L → ℕ) : STower.Circuit Out where
  Q := F.Q
  L := F.L ⊕ WCell F.prog τ
  prog := wprog F.prog τ
  nodup := wprog_nodup F.prog τ F.nodup
  complete := wprog_complete F.prog τ F.complete
  basis := Sum.elim F.basis fun _ => false
  readout := fun r => F.readout fun l => r (Sum.inl l)
  had := Sum.elim F.had fun _ => false
  ph := Sum.elim F.ph fun _ => false
  dg := Sum.elim F.dg fun _ => false

theorem wfill_prog (F : STower.Circuit Out) (τ : F.L → ℕ) :
    (wfill F τ).prog = wprog F.prog τ := rfl

-- SKEL unit=g15.wait_fill size=M route=induction on the steps; hτ keeps the order on each qubit
/-- **The locations of the filled circuit act on prepared qubits** if those of the circuit do. -/
theorem prepFirstH_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (hF : PrepFirstH F.gates ∅ F.prog) : PrepFirstH (wfill F τ).gates ∅ (wfill F τ).prog := by
  sorry

-- SKEL unit=g15.wait_fill size=L route=commute disjoint locations, merge wait faults into wattr
/-- **Pauli faults at the waits are Pauli faults at the attributed locations**: for every Pauli
fault pattern `G` of the filled circuit there is a pattern `G₀` of the circuit, trivial at the
locations to which no fault of `G` is attributed, with the same distribution of the records of
the locations of the circuit. -/
theorem recDist_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (G : (wfill F τ).L → Fault) :
    ∃ G₀ : F.L → Fault, (∀ l, (∀ x, wattr F.prog τ x = l → G x = 0) → G₀ l = 0) ∧
      ∀ r : F.L → Bool, ∑ ρ : (wfill F τ).L → Bool,
        (if (fun l => ρ (Sum.inl l)) = r then (wfill F τ).recDist G ρ else 0) =
          F.recDist G₀ r := by
  sorry

-- SKEL unit=g15.wait_fill size=S route=recDist_wfill at G = 0, then sum over the restricted records
/-- **The waits do not change the ideal outcome distribution.** -/
theorem bornLaw_wfill_zero [DecidableEq Out] (F : STower.Circuit Out) (τ : F.L → ℕ)
    (hτ : IsSched F.prog τ) : (wfill F τ).bornLaw 0 = F.bornLaw 0 := by
  sorry

end Circuit

end QHam
