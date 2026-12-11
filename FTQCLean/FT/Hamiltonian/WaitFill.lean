/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLocal
import FTQCLean.FT.Tower.PhaseThreshold
import FTQCLean.FT.Tower.QubitBathOps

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

/-- The location `x` requires the qubit `q` to be prepared: a `CNOT` or a measurement acting on
`q`, or a Hadamard or phase gate (a wait flagged by `g`) on `q`. -/
def Needs (g : L → Bool) (x : L × CSSTower.Op Q) (q : Q) : Prop :=
  match x.2 with
  | .prep _ => False
  | .cnot a b _ => q = a ∨ q = b
  | .meas q' => q = q'
  | .wait q' => g x.1 = true ∧ q = q'

/-- The qubits prepared after a location, from the qubits `S` prepared before it. -/
def prepSet (S : Set Q) (x : L × CSSTower.Op Q) : Set Q :=
  match x.2 with
  | .prep q => insert q S
  | _ => S

omit [DecidableEq Q] in
/-- One location acts on prepared qubits, then the others with its preparation added. -/
theorem prepFirstH_cons_iff (g : L → Bool) (S : Set Q) (x : L × CSSTower.Op Q)
    (P : List (L × CSSTower.Op Q)) :
    PrepFirstH g S (x :: P) ↔ (∀ q, Needs g x q → q ∈ S) ∧ PrepFirstH g (prepSet S x) P := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => simp [PrepFirstH, Needs, prepSet]
  | cnot a b h =>
    simp only [PrepFirstH, Needs, prepSet]
    constructor
    · rintro ⟨ha, hb, hP⟩
      exact ⟨fun q hq => hq.elim (· ▸ ha) (· ▸ hb), hP⟩
    · rintro ⟨h, hP⟩
      exact ⟨h a (Or.inl rfl), h b (Or.inr rfl), hP⟩
  | meas q => simp [PrepFirstH, Needs, prepSet]
  | wait q =>
    simp only [PrepFirstH, Needs, prepSet]
    constructor
    · rintro ⟨h, hP⟩
      exact ⟨fun q' hq => hq.2 ▸ h hq.1, hP⟩
    · rintro ⟨h, hP⟩
      exact ⟨fun hg => h q ⟨hg, rfl⟩, hP⟩

omit [DecidableEq Q] in
/-- A location keeps the qubits prepared before it. -/
theorem subset_prepSet (S : Set Q) (x : L × CSSTower.Op Q) : S ⊆ prepSet S x := by
  obtain ⟨l, op⟩ := x
  cases op <;> simp [prepSet, Set.subset_insert]

omit [DecidableEq Q] in
/-- **The locations act on prepared qubits** if and only if every qubit required by a location is
prepared initially or by an earlier location. -/
theorem prepFirstH_iff (g : L → Bool) (S : Set Q) (P : List (L × CSSTower.Op Q)) :
    PrepFirstH g S P ↔ ∀ (A : List (L × CSSTower.Op Q)) (x : L × CSSTower.Op Q) B,
      P = A ++ x :: B → ∀ q, Needs g x q →
      q ∈ S ∨ ∃ z ∈ A, z.2 = .prep q := by
  induction P generalizing S with
  | nil => simp [PrepFirstH]
  | cons y P ih =>
    rw [prepFirstH_cons_iff, ih]
    constructor
    · rintro ⟨h0, h⟩ A x B hP q hq
      rcases A with _ | ⟨a, A⟩
      · simp only [List.nil_append, List.cons.injEq] at hP
        obtain ⟨rfl, -⟩ := hP
        exact Or.inl (h0 q hq)
      · simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨hya, hP⟩ := hP
        subst hya
        rcases h A x B hP q hq with hS | ⟨z, hz, hzq⟩
        · obtain ⟨l, op⟩ := y
          cases op with
          | prep q' =>
            rcases hS with rfl | hS
            · exact Or.inr ⟨_, List.mem_cons_self, rfl⟩
            · exact Or.inl hS
          | _ => exact Or.inl hS
        · exact Or.inr ⟨z, List.mem_cons_of_mem _ hz, hzq⟩
    · intro h
      refine ⟨fun q hq => ?_, fun A x B hP q hq => ?_⟩
      · rcases h [] y P rfl q hq with hS | ⟨z, hz, -⟩
        · exact hS
        · simp at hz
      · rcases h (y :: A) x B (by rw [hP]; rfl) q hq with hS | ⟨z, hz, hzq⟩
        · exact Or.inl (subset_prepSet S y hS)
        · rcases List.mem_cons.mp hz with rfl | hz
          · left
            obtain ⟨l, op⟩ := z
            simp only at hzq
            subst hzq
            exact Set.mem_insert q S
          · exact Or.inr ⟨z, hz, hzq⟩

/-- A qubit required by a location is one of its qubits. -/
theorem mem_opSupp_of_needs {g : L → Bool} {x : L × CSSTower.Op Q} {q : Q} (h : Needs g x q) :
    q ∈ opSupp x.2 := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q' => exact h.elim
  | cnot a b hab =>
    simp only [Needs] at h
    rcases h with rfl | rfl <;> simp [opSupp]
  | meas q' =>
    simp only [Needs] at h
    simp [opSupp, h]
  | wait q' =>
    simp only [Needs] at h
    simp [opSupp, h.2]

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

/-- **The filled program acts on prepared qubits** if the program does and is scheduled: the
waits are plain, and a location keeps its preparations before it. -/
theorem prepFirstH_wprog {P : List (L × CSSTower.Op Q)} {τ : L → ℕ} (hτ : IsSched P τ)
    {g : L → Bool} (hP : PrepFirstH g ∅ P) :
    PrepFirstH (Sum.elim g fun _ => false) ∅ (wprog P τ) := by
  rw [prepFirstH_iff] at hP ⊢
  intro A x B hW q hq
  right
  have hx : x ∈ wprog P τ := hW ▸ List.mem_append_right _ List.mem_cons_self
  rcases mem_wprog.mp hx with ⟨y, hy, rfl⟩ | ⟨c, rfl⟩
  · obtain ⟨A', B', hP'⟩ := List.append_of_mem hy
    have hq' : Needs g y q := hq
    rcases hP A' y B' hP' q hq' with h | ⟨z, hz, hzq⟩
    · exact h.elim
    · have hzP : z ∈ P := hP' ▸ List.mem_append_left _ hz
      have hlt : τ z.1 < τ y.1 := by
        have h := (List.pairwise_append.mp (hP' ▸ hτ)).2.2 z hz y List.mem_cons_self
        refine h (Finset.not_disjoint_iff.mpr ⟨q, ?_, mem_opSupp_of_needs hq'⟩)
        rw [hzq]
        exact Finset.mem_singleton_self q
      refine ⟨(Sum.inl z.1, z.2), ?_, hzq⟩
      have hzW : (Sum.inl z.1, z.2) ∈ wprog P τ := mem_wprog.mpr (Or.inl ⟨z, hzP, rfl⟩)
      rw [hW] at hzW
      rcases List.mem_append.mp hzW with h | h
      · exact h
      · have hs := sorted_wprog P τ
        rw [hW] at hs
        have h2 := (List.pairwise_append.mp hs).2.1
        rw [List.pairwise_cons] at h2
        rcases List.mem_cons.mp h with h | h
        · exact absurd (congrArg (fun e => wtime P τ e.1) h) (by
            simp only [wtime, Sum.elim_inl]; omega)
        · have := h2.1 _ h
          simp only [wtime, Sum.elim_inl] at this
          omega
  · exact absurd hq.1 (by simp)

end Prog

/-! ### Reordering locations on disjoint qubits -/

section Reorder

variable {Q L : Type} [Fintype Q] [DecidableEq Q]

/-- The `X` part of the fault of a location acts on its qubits. -/
theorem toF_faultX_mem_supF (op : CSSTower.Op Q) (f : Fault) :
    toF (faultX op f) ∈ supF (opSupp op) := by
  refine mem_supF.mpr fun q hq => ?_
  cases op <;> simp_all [faultX, opSupp, bf]

/-- The `Z` part of the fault of a location acts on its qubits. -/
theorem toF_faultZ_mem_supF (op : CSSTower.Op Q) (f : Fault) :
    toF (faultZ op f) ∈ supF (opSupp op) := by
  refine mem_supF.mpr fun q hq => ?_
  cases op <;> simp_all [faultZ, opSupp, bf]

/-- **The Kraus operators of a location with a Pauli fault act only on its qubits.** -/
theorem isLocalMat_skraus_fault (β h p d : Bool) (op : CSSTower.Op Q) (f : Fault) (m : Bool) :
    IsLocalMat (opSupp op) (skraus β h p d op f m) := by
  rw [skraus_eq_pmat_mul]
  exact (isLocalMat_pmat (toF_faultX_mem_supF op f) (toF_faultZ_mem_supF op f)).mul
    (isLocalMat_skraus β h p d op m)

/-- The Kraus operator of a branch of a program is the product of the Kraus operators of its
locations, the last one first. -/
theorem skprod_eq_prod (β had ph dg : L → Bool) (F : L → Fault) (P : List (L × CSSTower.Op Q))
    (m : L → Bool) : skprod β had ph dg F P m = (P.map fun x =>
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1)).reverse.prod := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih => simp [skprod_snoc, ih]

/-- **A location commutes with earlier locations on other qubits** in the Kraus operator of a
branch. -/
theorem skprod_move (β had ph dg : L → Bool) (F : L → Fault) (x : L × CSSTower.Op Q)
    (A B : List (L × CSSTower.Op Q)) (hA : ∀ y ∈ A, Disjoint (opSupp x.2) (opSupp y.2))
    (m : L → Bool) :
    skprod β had ph dg F (A ++ x :: B) m = skprod β had ph dg F (x :: (A ++ B)) m := by
  set K := fun x : L × CSSTower.Op Q =>
    skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) with hK
  have hc : Commute (K x) (A.map K).reverse.prod := by
    refine Commute.list_prod_right _ _ fun y hy => ?_
    obtain ⟨y, hy', rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hy)
    exact (isLocalMat_skraus_fault _ _ _ _ _ _ _).commute
      (isLocalMat_skraus_fault _ _ _ _ _ _ _) (hA y hy')
  simp only [skprod_eq_prod, ← hK, List.map_append, List.map_cons, List.reverse_append,
    List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil, mul_one, mul_assoc, hc.eq]

omit [Fintype Q] [DecidableEq Q] in
/-- The record of a branch, read off at one label: the outcome with its flip at a measurement,
nothing elsewhere. -/
theorem qrec_apply [DecidableEq L] (β : L → Bool) (F : L → Fault) {P : List (L × CSSTower.Op Q)}
    (hP : (P.map Prod.fst).Nodup) (m : L → Bool) (l : L) :
    qrec β F P m l =
      (decide (∃ x ∈ P, x.1 = l ∧ isMeas x.2 = true) && (m l + flipOf (β l) (F l))) := by
  induction P using List.reverseRecOn with
  | nil => simp [qrec]; rfl
  | append_singleton P x ih =>
    rw [List.map_append, List.nodup_append] at hP
    have hl : x.1 ∉ P.map Prod.fst := fun h => hP.2.2 x.1 h x.1 List.mem_cons_self rfl
    rw [qrec_snoc]
    obtain ⟨l', op⟩ := x
    by_cases hll : l = l'
    · subst hll
      have hex : (∃ y ∈ P ++ [(l, op)], y.1 = l ∧ isMeas y.2 = true) ↔ isMeas op = true := by
        constructor
        · rintro ⟨y, hy, hyl, hym⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact absurd (List.mem_map.mpr ⟨y, hy, hyl⟩) hl
          · rw [List.mem_singleton] at hy
            subst hy
            exact hym
        · exact fun h => ⟨(l, op), by simp, rfl, h⟩
      simp only [hex]
      cases op with
      | meas q => simp [qupd, isMeas]
      | _ => simp only [qupd, isMeas]; rw [qrec_notMem β F hl]; simp
    · have hex : (∃ y ∈ P ++ [(l', op)], y.1 = l ∧ isMeas y.2 = true) ↔
          (∃ y ∈ P, y.1 = l ∧ isMeas y.2 = true) := by
        constructor
        · rintro ⟨y, hy, hyl, hym⟩
          rcases List.mem_append.mp hy with hy | hy
          · exact ⟨y, hy, hyl, hym⟩
          · rw [List.mem_singleton] at hy
            subst hy
            exact absurd hyl.symm hll
        · rintro ⟨y, hy, hyl, hym⟩
          exact ⟨y, List.mem_append_left _ hy, hyl, hym⟩
      simp only [hex]
      rw [← ih hP.1]
      cases op with
      | meas q => simp only [qupd]; rw [Function.update_of_ne hll]
      | _ => rfl

omit [Fintype Q] [DecidableEq Q] in
/-- The record of a branch does not depend on the order of the locations. -/
theorem qrec_perm [DecidableEq L] (β : L → Bool) (F : L → Fault) {P P' : List (L × CSSTower.Op Q)}
    (h : P.Perm P') (hP : (P.map Prod.fst).Nodup) (m : L → Bool) :
    qrec β F P m = qrec β F P' m := by
  funext l
  rw [qrec_apply β F hP, qrec_apply β F ((h.map _).nodup_iff.mp hP)]
  simp only [h.mem_iff]

/-- **A program sorted by the time steps `τ`** (below `N`): the locations of every step, in
their order in `P`. -/
def sortP (τ : L → ℕ) (N : ℕ) (P : List (L × CSSTower.Op Q)) : List (L × CSSTower.Op Q) :=
  (List.range N).flatMap fun j => P.filter fun y => τ y.1 = j

omit [Fintype Q] [DecidableEq Q] in
/-- Sorting a program with a first location `x` inserts `x` after the locations of earlier
steps. -/
theorem sortP_cons (τ : L → ℕ) {N : ℕ} (x : L × CSSTower.Op Q) (P : List (L × CSSTower.Op Q))
    (hx : τ x.1 < N) : ∃ A B, sortP τ N (x :: P) = A ++ x :: B ∧ sortP τ N P = A ++ B ∧
      ∀ y ∈ A, y ∈ P ∧ τ y.1 < τ x.1 := by
  obtain ⟨R1, R2, hR⟩ := List.append_of_mem (List.mem_range.mpr hx)
  have hlt := List.pairwise_lt_range (n := N)
  rw [hR, List.pairwise_append, List.pairwise_cons] at hlt
  have h1 : R1.flatMap (fun j => (x :: P).filter fun y => τ y.1 = j) =
      R1.flatMap (fun j => P.filter fun y => τ y.1 = j) := by
    refine List.flatMap_congr fun j hj => List.filter_cons_of_neg ?_
    have := hlt.2.2 j hj _ List.mem_cons_self
    simp only [decide_eq_true_eq]
    omega
  have h2 : R2.flatMap (fun j => (x :: P).filter fun y => τ y.1 = j) =
      R2.flatMap (fun j => P.filter fun y => τ y.1 = j) := by
    refine List.flatMap_congr fun j hj => List.filter_cons_of_neg ?_
    have := hlt.2.1.1 j hj
    simp only [decide_eq_true_eq]
    omega
  refine ⟨R1.flatMap (fun j => P.filter fun y => τ y.1 = j),
    (P.filter fun y => τ y.1 = τ x.1) ++ R2.flatMap (fun j => P.filter fun y => τ y.1 = j),
    ?_, ?_, ?_⟩
  · rw [sortP, hR, List.flatMap_append, List.flatMap_cons, h1, h2,
      List.filter_cons_of_pos (by simp)]
    simp
  · rw [sortP, hR, List.flatMap_append, List.flatMap_cons]
  · intro y hy
    obtain ⟨j, hj, hy⟩ := List.mem_flatMap.mp hy
    simp only [List.mem_filter, decide_eq_true_eq] at hy
    exact ⟨hy.1, hy.2 ▸ hlt.2.2 j hj _ List.mem_cons_self⟩

omit [Fintype Q] [DecidableEq Q] in
/-- The sorted program is a reordering of the program. -/
theorem sortP_perm (τ : L → ℕ) {N : ℕ} {P : List (L × CSSTower.Op Q)}
    (hN : ∀ y ∈ P, τ y.1 < N) : (sortP τ N P).Perm P := by
  induction P with
  | nil => simp [sortP]
  | cons x P ih =>
    obtain ⟨A, B, h1, h2, -⟩ := sortP_cons τ x P (hN x List.mem_cons_self)
    rw [h1]
    refine List.perm_middle.trans (List.Perm.cons x ?_)
    rw [← h2]
    exact ih fun y hy => hN y (List.mem_cons_of_mem _ hy)

/-- **Sorting a scheduled program does not change the Kraus operators of its branches.** -/
theorem skprod_sortP (β had ph dg : L → Bool) (F : L → Fault) (τ : L → ℕ) {N : ℕ} :
    ∀ {P : List (L × CSSTower.Op Q)}, IsSched P τ → (∀ y ∈ P, τ y.1 < N) → ∀ m : L → Bool,
      skprod β had ph dg F (sortP τ N P) m = skprod β had ph dg F P m
  | [], _, _, _ => by
    rw [sortP, List.flatMap_eq_nil_iff.mpr fun _ _ => List.filter_nil]
  | x :: P, hτ, hN, m => by
    rw [IsSched, List.pairwise_cons] at hτ
    obtain ⟨A, B, h1, h2, hA⟩ := sortP_cons τ x P (hN x List.mem_cons_self)
    have ih := skprod_sortP β had ph dg F τ hτ.2 (fun y hy => hN y (List.mem_cons_of_mem _ hy)) m
    rw [h1, skprod_move]
    · rw [← h2]
      simp only [skprod_eq_prod] at ih ⊢
      simp only [List.map_cons, List.reverse_cons, List.prod_append, ih]
    · intro y hy
      by_contra hd
      have := hτ.1 y (hA y hy).1 hd
      have := (hA y hy).2
      omega

/-- **Sorting a scheduled program does not change its Heisenberg evolution** (as a matrix). -/
theorem pmatO_sback_sortP [Finite L] (β had ph dg a : L → Bool) (F : L → Fault) (τ : L → ℕ)
    {N : ℕ} {P : List (L × CSSTower.Op Q)} (hτ : IsSched P τ) (hN : ∀ y ∈ P, τ y.1 < N)
    (hP : (P.map Prod.fst).Nodup) (W : PW Q) :
    pmatO (sback β had ph dg a F (sortP τ N P) W) = pmatO (sback β had ph dg a F P W) := by
  classical
  have := Fintype.ofFinite L
  have hperm := sortP_perm τ hN
  have h1 := heis_progS β had ph dg a F (sortP τ N P) ((hperm.map _).nodup_iff.mpr hP) W
  have h2 := heis_progS β had ph dg a F P hP W
  simp only [hperm.length_eq, skprod_sortP β had ph dg F τ hτ hN,
    qrec_perm β F hperm ((hperm.map _).nodup_iff.mpr hP)] at h1
  exact smul_right_injective _ (pow_ne_zero _ (two_ne_zero : (2 : ℂ) ≠ 0)) (h1.symm.trans h2)

end Reorder

/-! ### Moving the faults of the waits -/

section Move

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The sign of the Pauli fault `g` of a wait on `q` on an operator with phase. -/
def wsgn (q : Q) (g : Fault) (w : PV Q) : Bool :=
  fsgn false false (.wait q) g (false, w.2.1, w.2.2)

/-- The sign of a wait on `q` depends only on the bits of the operator at `q`. -/
theorem wsgn_congr {q : Q} (g : Fault) {w w' : PV Q} (h1 : w.2.1 q = w'.2.1 q)
    (h2 : w.2.2 q = w'.2.2 q) : wsgn q g w = wsgn q g w' := by
  simp only [wsgn, fsgn, faultX, faultZ, measFlip, single_dotProduct, dotProduct_single, h1, h2]

/-- **A plain wait with a Pauli fault** multiplies the operator by the sign of the fault. -/
theorem sstep_wait_false (d : Bool) (q : Q) (g : Fault) (w : PV Q) :
    sstep false false false d false (.wait q) g w = addPh (sgn4 (wsgn q g w)) (some w) := by
  obtain ⟨k, u, v⟩ := w
  simp [sstep, liftW, hstep, hbase, addPh, wsgn]

/-- **The fault of a location acting as the Pauli fault `g` of a wait on its qubit `q`**: `g` on
the slot of `q`, no flip of the record. -/
def emb (op : CSSTower.Op Q) (q : Q) (g : Fault) : Fault :=
  match op with
  | .cnot _ b _ => if q = b then (((false, g.1.1.1), false), ((false, g.2.1.1), false))
      else (((g.1.1.1, false), false), ((g.2.1.1, false), false))
  | _ => (((g.1.1.1, false), false), ((g.2.1.1, false), false))

omit [Fintype Q] in
/-- The trivial fault of a wait is the trivial fault of the location. -/
theorem emb_zero (op : CSSTower.Op Q) (q : Q) : emb op q 0 = 0 := by
  cases op <;> simp only [emb] <;> (try split_ifs) <;> rfl

/-- The fault `emb op q g` of a location on `q` has the sign of the fault `g` of a wait on `q`. -/
theorem fsgn_emb (β c : Bool) {op : CSSTower.Op Q} {q : Q} (hq : q ∈ opSupp op) (g : Fault)
    (w : HV Q) : fsgn β c op (emb op q g) w = fsgn false false (.wait q) g w := by
  cases op with
  | cnot a b hab =>
    simp only [opSupp, Finset.mem_insert, Finset.mem_singleton] at hq
    by_cases hqb : q = b
    · subst hqb
      simp [fsgn, emb, faultX, faultZ, measFlip, bool_false_eq_zero]
    · obtain rfl : q = a := hq.resolve_right hqb
      simp [fsgn, emb, hqb, faultX, faultZ, measFlip, bool_false_eq_zero]
  | _ =>
    simp only [opSupp, Finset.mem_singleton] at hq
    subst hq
    cases β <;> simp [fsgn, emb, faultX, faultZ, measFlip, flipOf]

/-- The sign of a fault is additive over finite sums of faults. -/
theorem fsgn_sum {ι : Type*} (β c : Bool) (op : CSSTower.Op Q) (s : Finset ι) (f : ι → Fault)
    (w : HV Q) : fsgn β c op (∑ i ∈ s, f i) w = ∑ i ∈ s, fsgn β c op (f i) w := by
  induction s using Finset.cons_induction with
  | empty => simp [fsgn_zero]; rfl
  | cons i s hi ih => rw [Finset.sum_cons, Finset.sum_cons, fsgn_add, ih]

/-- **Adding a fault `e` to a location adds its sign.** -/
theorem sstep_add_fault (β h p d c : Bool) (op : CSSTower.Op Q) (f e : Fault) (w : PV Q) :
    sstep β h p d c op (f + e) w =
      addPh (sgn4 (fsgn β c op e (false, w.2.1, w.2.2))) (sstep β h p d c op f w) := by
  rw [sstep_fault β h p d c op (f + e), sstep_fault β h p d c op f, addPh_addPh, fsgn_add,
    sgn4_add, add_comm (sgn4 _)]

omit [Fintype Q] in
/-- A qubit outside the qubits of a location is not in its list of qubits. -/
theorem notMem_supp_of_notMem_opSupp {op : CSSTower.Op Q} {q : Q} (h : q ∉ opSupp op) :
    q ∉ op.supp := by
  cases op <;> simp_all [opSupp, Op.supp]

end Move

section Sim

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L]
  {P : List (L × CSSTower.Op Q)} {τ : L → ℕ}

/-- The signs of the faults `G` of the waits on the cells of `T`. -/
noncomputable def pend (G : L ⊕ WCell P τ → Fault) (T : Finset (WCell P τ)) (w : PV Q) : Bool :=
  ∑ c ∈ T, wsgn c.val.2 (G (Sum.inr c)) w

/-- An operator with the signs of the faults of the waits on the cells of `T` added. -/
noncomputable def lift (G : L ⊕ WCell P τ → Fault) (T : Finset (WCell P τ)) (W : PW Q) : PW Q :=
  W.bind fun w => addPh (sgn4 (pend G T w)) (some w)

/-- The signs of the waits are added to the phase of an operator. -/
theorem lift_some (G : L ⊕ WCell P τ → Fault) (T : Finset (WCell P τ)) (w : PV Q) :
    lift G T (some w) = some (w.1 + sgn4 (pend G T w), w.2.1, w.2.2) := rfl

/-- Without waits, nothing is added. -/
theorem lift_empty (G : L ⊕ WCell P τ → Fault) (W : PW Q) : lift G ∅ W = W := by
  rcases W with _ | ⟨k, u, v⟩
  · rfl
  · rw [lift_some, pend, Finset.sum_empty, show sgn4 0 = 0 from rfl, add_zero]

/-- The signs of the waits depend only on the bits of the operator at their qubits. -/
theorem pend_congr (G : L ⊕ WCell P τ → Fault) {T : Finset (WCell P τ)} {w w' : PV Q}
    (h : ∀ c ∈ T, w.2.1 c.val.2 = w'.2.1 c.val.2 ∧ w.2.2 c.val.2 = w'.2.2 c.val.2) :
    pend G T w = pend G T w' :=
  Finset.sum_congr rfl fun c hc => wsgn_congr _ (h c hc).1 (h c hc).2

/-- **The faults of the program**: at a location, its own fault and the faults of the waits
attributed to it, moved to its qubit (`op` gives the location of every label). -/
noncomputable def wfault [DecidableEq L] (G : L ⊕ WCell P τ → Fault) (op : L → CSSTower.Op Q)
    (l : L) : Fault :=
  G (Sum.inl l) +
    ∑ c ∈ univ.filter (fun c : WCell P τ => wprev P τ c = l), emb (op l) c.val.2 (G (Sum.inr c))

/-- **Plain waits add the signs of their faults.** -/
theorem sback_waits (βW hadW phW dgW aW : L ⊕ WCell P τ → Bool)
    (hβ : ∀ c, βW (.inr c) = false) (hh : ∀ c, hadW (.inr c) = false)
    (hp : ∀ c, phW (.inr c) = false) (ha : ∀ c, aW (.inr c) = false)
    (G : L ⊕ WCell P τ → Fault) (T : Finset (WCell P τ)) :
    ∀ (Cs : List (WCell P τ)), Cs.Nodup → (∀ c ∈ Cs, c ∉ T) → ∀ W : PW Q,
      sback βW hadW phW dgW aW G (Cs.map fun c => (Sum.inr c, CSSTower.Op.wait c.val.2))
        (lift G T W) = lift G (T ∪ Cs.toFinset) W
  | [], _, _, W => by simp [sback_nil]
  | c :: Cs, hnd, hT, W => by
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, sback_cons, sback_waits βW hadW phW dgW aW hβ hh hp ha G T Cs hnd.2
      (fun c' h => hT c' (List.mem_cons_of_mem _ h)) W]
    rcases W with _ | w
    · rfl
    · have hc : c ∉ T ∪ Cs.toFinset := by
        simp [hT c List.mem_cons_self, hnd.1]
      have e : pend G (insert c (T ∪ Cs.toFinset)) w =
          wsgn c.val.2 (G (.inr c)) w + pend G (T ∪ Cs.toFinset) w := Finset.sum_insert hc
      rw [lift_some, Option.bind_some, lift_some, List.toFinset_cons, Finset.union_insert, e]
      simp only [hβ, hh, hp, ha]
      rw [sstep_wait_false]
      simp only [addPh, Option.map_some, sgn4_add]
      congr 1
      rw [add_comm (sgn4 _) (sgn4 _), ← add_assoc]
      rfl

/-- **The locations of a program with the faults of the waits moved to them.** Along locations
of the program, the pending signs of the waits on the cells of `S` are carried to the location to
which the wait is attributed, where they are the sign of the moved fault (`wfault`); the waits
attributed to the other locations stay pending. -/
theorem sback_locs [DecidableEq L] (βW hadW phW dgW aW : L ⊕ WCell P τ → Bool)
    (G : L ⊕ WCell P τ → Fault) (op : L → CSSTower.Op Q) :
    ∀ (Y : List (L × CSSTower.Op Q)) (S : Finset (WCell P τ)), (Y.map Prod.fst).Nodup →
      (∀ y ∈ Y, op y.1 = y.2) →
      (∀ c ∈ S, ∀ y ∈ Y, y.1 ≠ wprev P τ c → c.val.2 ∉ opSupp y.2) →
      (∀ y ∈ Y, ∀ c, wprev P τ c = y.1 → c ∈ S ∧ c.val.2 ∈ opSupp y.2) → ∀ W : PW Q,
      sback βW hadW phW dgW aW G (Y.map fun y => (Sum.inl y.1, y.2)) (lift G S W) =
        lift G (S.filter fun c => wprev P τ c ∉ Y.map Prod.fst)
          (sback (fun l => βW (.inl l)) (fun l => hadW (.inl l)) (fun l => phW (.inl l))
            (fun l => dgW (.inl l)) (fun l => aW (.inl l)) (wfault G op) Y W)
  | [], S, _, _, _, _, W => by
    simp only [List.map_nil, sback_nil]
    rw [Finset.filter_true_of_mem fun c _ => List.not_mem_nil]
  | y :: Y, S, hnd, hop, hS1, hS2, W => by
    rw [List.map_cons, List.nodup_cons] at hnd
    rw [List.map_cons, sback_cons, sback_locs βW hadW phW dgW aW G op Y S hnd.2
      (fun y' hy' => hop y' (List.mem_cons_of_mem _ hy'))
      (fun c hc y' hy' => hS1 c hc y' (List.mem_cons_of_mem _ hy'))
      (fun y' hy' => hS2 y' (List.mem_cons_of_mem _ hy')), sback_cons]
    generalize sback (fun l => βW (.inl l)) (fun l => hadW (.inl l)) (fun l => phW (.inl l))
      (fun l => dgW (.inl l)) (fun l => aW (.inl l)) (wfault G op) Y W = X
    rcases X with _ | w₁
    · rfl
    · rw [lift_some, Option.bind_some, Option.bind_some, sstep_addPh, wfault, sstep_add_fault,
        hop y List.mem_cons_self, fsgn_sum]
      simp only
      generalize hZ : sstep (βW (.inl y.1)) (hadW (.inl y.1)) (phW (.inl y.1)) (dgW (.inl y.1))
        (aW (.inl y.1)) y.2 (G (.inl y.1)) w₁ = Z
      rcases Z with _ | w₂
      · rfl
      · have hfilt1 : ((S.filter fun c => wprev P τ c ∉ Y.map Prod.fst).filter
            fun c => wprev P τ c = y.1) = univ.filter fun c => wprev P τ c = y.1 := by
          ext c
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          constructor
          · exact fun h => h.2
          · intro h
            exact ⟨⟨(hS2 y List.mem_cons_self c h).1, h ▸ hnd.1⟩, h⟩
        have hfilt2 : ((S.filter fun c => wprev P τ c ∉ Y.map Prod.fst).filter
            fun c => ¬ wprev P τ c = y.1) =
            S.filter fun c => wprev P τ c ∉ y.1 :: Y.map Prod.fst := by
          ext c
          simp only [Finset.mem_filter, List.mem_cons, not_or]
          tauto
        have hsum : pend G (S.filter fun c => wprev P τ c ∉ Y.map Prod.fst) w₁ =
            (∑ c ∈ univ.filter (fun c : WCell P τ => wprev P τ c = y.1),
              fsgn (βW (.inl y.1)) (aW (.inl y.1)) y.2 (emb y.2 c.val.2 (G (.inr c)))
                (false, w₁.2.1, w₁.2.2)) +
            pend G (S.filter fun c => wprev P τ c ∉ y.1 :: Y.map Prod.fst) w₂ := by
          rw [pend, ← Finset.sum_filter_add_sum_filter_not _ (fun c => wprev P τ c = y.1),
            hfilt1, hfilt2]
          congr 1
          · refine Finset.sum_congr rfl fun c hc => ?_
            rw [Finset.mem_filter] at hc
            rw [fsgn_emb _ _ (hS2 y List.mem_cons_self c hc.2).2]
            rfl
          · refine pend_congr G fun c hc => ?_
            rw [Finset.mem_filter, List.mem_cons, not_or] at hc
            have h := sstep_local hZ (notMem_supp_of_notMem_opSupp
              (hS1 c hc.1 y List.mem_cons_self (Ne.symm hc.2.1)))
            exact ⟨h.1.symm, h.2.symm⟩
        simp only [addPh, Option.map_some, lift_some, hsum, sgn4_add, add_assoc, List.map_cons]
        rfl

/-- The waiting cells at the step `j` or later whose attributed location comes before the step
`j`: the waits whose signs are pending when the steps from `j` on have been run backwards. -/
noncomputable def pendAt (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) (j : ℕ) :
    Finset (WCell P τ) :=
  univ.filter fun c => j ≤ (c.val.1 : ℕ) ∧ τ (wprev P τ c) < j

/-- **The Heisenberg evolution of the filled program** is that of the sorted program with the
faults of the waits moved to the attributed locations. -/
theorem sback_wprog [DecidableEq L] (hτ : IsSched P τ) (hP : (P.map Prod.fst).Nodup)
    (βW hadW phW dgW aW : L ⊕ WCell P τ → Bool)
    (hβ : ∀ c, βW (.inr c) = false) (hh : ∀ c, hadW (.inr c) = false)
    (hp : ∀ c, phW (.inr c) = false) (ha : ∀ c, aW (.inr c) = false)
    (G : L ⊕ WCell P τ → Fault) (op : L → CSSTower.Op Q) (hop : ∀ y ∈ P, op y.1 = y.2)
    (W : PW Q) :
    sback βW hadW phW dgW aW G (wprog P τ) W =
      sback (fun l => βW (.inl l)) (fun l => hadW (.inl l)) (fun l => phW (.inl l))
        (fun l => dgW (.inl l)) (fun l => aW (.inl l)) (wfault G op) (sortP τ (wsteps τ) P) W := by
  have spec : ∀ c : WCell P τ, IsPrev P τ c.val.1 c.val.2 (wprev P τ c) := isPrev_wattr P τ
  have key : ∀ k j, j + k = wsteps τ →
      sback βW hadW phW dgW aW G ((List.range' j k).flatMap (wlayer P τ)) W =
        lift G (pendAt P τ j) (sback (fun l => βW (.inl l)) (fun l => hadW (.inl l))
          (fun l => phW (.inl l)) (fun l => dgW (.inl l)) (fun l => aW (.inl l)) (wfault G op)
          ((List.range' j k).flatMap fun i => P.filter fun y => τ y.1 = i) W) := by
    intro k
    induction k with
    | zero =>
      intro j hj
      have h0 : pendAt P τ j = ∅ := by
        ext c
        simp only [pendAt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false, not_and, not_lt]
        intro h
        have := c.val.1.isLt
        omega
      simp only [List.range'_zero, List.flatMap_nil, sback_nil, h0, lift_empty]
    | succ k ih =>
      intro j hj
      rw [List.range'_succ, List.flatMap_cons, List.flatMap_cons, sback_append, sback_append,
        ih (j + 1) (by omega), wlayer, sback_append]
      set Y := P.filter fun y => τ y.1 = j with hY
      set Cs := (univ : Finset (WCell P τ)).toList.filter fun c => (c.val.1 : ℕ) = j with hCs
      have hYm : ∀ y, y ∈ Y ↔ y ∈ P ∧ τ y.1 = j := by simp [hY]
      have hCm : ∀ c, c ∈ Cs.toFinset ↔ (c.val.1 : ℕ) = j := by simp [hCs]
      rw [sback_waits βW hadW phW dgW aW hβ hh hp ha G _ Cs ((Finset.nodup_toList _).filter _)
        (fun c hc hc' => by
          rw [← List.mem_toFinset, hCm] at hc
          simp only [pendAt, Finset.mem_filter] at hc'
          omega)]
      rw [sback_locs βW hadW phW dgW aW G op Y _ (hP.sublist (List.filter_sublist.map _))
        (fun y hy => hop y ((hYm y).mp hy).1) ?h1 ?h2]
      · congr 1
        ext c
        obtain ⟨x, hx, hxc, -, hlt, -⟩ := spec c
        have hmem : wprev P τ c ∈ Y.map Prod.fst ↔ τ (wprev P τ c) = j := by
          constructor
          · intro h
            obtain ⟨y, hy, hyc⟩ := List.mem_map.mp h
            rw [← hyc]
            exact ((hYm y).mp hy).2
          · intro h
            exact List.mem_map.mpr ⟨x, (hYm x).mpr ⟨hx, hxc ▸ h⟩, hxc⟩
        simp only [Finset.mem_filter, Finset.mem_union, hCm, hmem, pendAt, Finset.mem_univ,
          true_and]
        omega
      case h1 =>
        intro c hc y hy hne hq
        obtain ⟨hyP, hyj⟩ := (hYm y).mp hy
        obtain ⟨x, hx, hxc, hqx, hlt, hmax⟩ := spec c
        rcases Finset.mem_union.mp hc with hc | hc
        · simp only [pendAt, Finset.mem_filter, Finset.mem_univ, true_and] at hc
          have h1 := hmax y hyP hq (by omega)
          have e := hτ.eq_of_time_eq hx hyP (Finset.not_disjoint_iff.mpr ⟨_, hqx, hq⟩)
            (by rw [hxc]; omega)
          exact hne (by rw [← e, hxc])
        · exact c.property.2 ⟨y, hyP, hyj.trans ((hCm c).mp hc).symm, hq⟩
      case h2 =>
        intro y hy c hc
        obtain ⟨hyP, hyj⟩ := (hYm y).mp hy
        obtain ⟨x, hx, hxc, hqx, hlt, -⟩ := spec c
        have e : x = y := List.inj_on_of_nodup_map hP hx hyP (hxc.trans hc)
        subst e
        refine ⟨Finset.mem_union_left _ ?_, hqx⟩
        simp only [pendAt, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [← hxc] at hlt ⊢
        omega
  have h := key (wsteps τ) 0 (zero_add _)
  have h0 : pendAt P τ 0 = ∅ := by
    ext c
    simp [pendAt]
  rw [h0, lift_empty, ← List.range_eq_range'] at h
  exact h

end Sim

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

/-- **The locations of the filled circuit act on prepared qubits** if those of the circuit do. -/
theorem prepFirstH_wfill (F : STower.Circuit Out) (τ : F.L → ℕ) (hτ : IsSched F.prog τ)
    (hF : PrepFirstH F.gates ∅ F.prog) : PrepFirstH (wfill F τ).gates ∅ (wfill F τ).prog := by
  have hg : (wfill F τ).gates = Sum.elim F.gates fun _ => false := by
    funext x
    rcases x with l | c <;> rfl
  rw [hg]
  exact prepFirstH_wprog hτ hF

/-- The Fourier transform of the distribution of the records of the labels `Sum.inl` is the
Fourier transform of the distribution of all records at the character vanishing elsewhere. -/
theorem fhat_marg {L C : Type} [Fintype L] [DecidableEq L] [Fintype C] [DecidableEq C]
    (μ : (L ⊕ C → Bool) → ℝ) (a : L → Bool) :
    fhat (fun r => ∑ ρ : L ⊕ C → Bool, if (fun l => ρ (Sum.inl l)) = r then μ ρ else 0) a =
      fhat μ (Sum.elim a fun _ => false) := by
  simp only [fhat, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte, chiR, Fintype.prod_sum_type, Sum.elim_inl,
    Sum.elim_inr, Bool.false_and, Bool.false_eq_true, Finset.prod_const_one, mul_one]
  rfl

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
  have hex : ∀ l : F.L, ∃ op, (l, op) ∈ F.prog := fun l => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp (F.complete l)
    exact ⟨y.2, hy⟩
  choose op hop' using hex
  have hop : ∀ y ∈ F.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map F.nodup (hop' y.1) hy rfl)
  refine ⟨wfault G op, fun l hl => ?_, fun r => ?_⟩
  · simp only [wfault]
    rw [hl (Sum.inl l) rfl, Finset.sum_eq_zero fun c hc => ?_, add_zero]
    rw [hl (Sum.inr c) (Finset.mem_filter.mp hc).2, emb_zero]
  · suffices h : (fun r : F.L → Bool => ∑ ρ : (wfill F τ).L → Bool,
        if (fun l => ρ (Sum.inl l)) = r then (wfill F τ).recDist G ρ else 0) =
          F.recDist (wfault G op) from congrFun h r
    refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
    have hm : fhat (fun r : F.L → Bool => ∑ ρ : (wfill F τ).L → Bool,
        if (fun l => ρ (Sum.inl l)) = r then (wfill F τ).recDist G ρ else 0) a =
          fhat ((wfill F τ).recDist G) (Sum.elim a fun _ => false) := fhat_marg _ a
    rw [hm]
    refine ((wfill F τ).fourier_recDist G (Sum.elim a fun _ => false)).trans
      (Eq.trans ?_ (F.fourier_recDist _ a).symm)
    have e1 := sback_wprog (P := F.prog) (τ := τ) hτ F.nodup (Sum.elim F.basis fun _ => false)
      (Sum.elim F.had fun _ => false) (Sum.elim F.ph fun _ => false)
      (Sum.elim F.dg fun _ => false) (Sum.elim a fun _ => false) (fun _ => rfl) (fun _ => rfl)
      (fun _ => rfl) (fun _ => rfl) G op hop (some (0, 0, 0))
    have e2 := pmatO_sback_sortP F.basis F.had F.ph F.dg a (wfault G op) τ hτ
      (fun y _ => lt_wsteps τ y.1) F.nodup (some (0, 0, 0))
    exact (congrArg (fun W => pmatO W 0 0) e1).trans (congrArg (fun M => M 0 0) e2)

/-- **The waits do not change the ideal outcome distribution.** -/
theorem bornLaw_wfill_zero [DecidableEq Out] (F : STower.Circuit Out) (τ : F.L → ℕ)
    (hτ : IsSched F.prog τ) : (wfill F τ).bornLaw 0 = F.bornLaw 0 := by
  obtain ⟨G₀, hG₀, hrec⟩ := recDist_wfill F τ hτ 0
  obtain rfl : G₀ = 0 := funext fun l => hG₀ l fun _ _ => rfl
  funext x
  simp only [STower.Circuit.bornLaw, ← hrec]
  have h : ∀ r : F.L → Bool, (if F.readout r = x then ∑ ρ : (wfill F τ).L → Bool,
      (if (fun l => ρ (Sum.inl l)) = r then (wfill F τ).recDist 0 ρ else 0) else 0) =
        ∑ ρ : (wfill F τ).L → Bool, if (fun l => ρ (Sum.inl l)) = r then
          (if F.readout (fun l => ρ (Sum.inl l)) = x then (wfill F τ).recDist 0 ρ else 0)
          else 0 := by
    intro r
    split_ifs with hr
    · refine Finset.sum_congr rfl fun ρ _ => ?_
      split_ifs with h1 h2 <;> simp_all
    · refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
      split_ifs with h1 h2 <;> simp_all
  simp only [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ↓reduceIte]
  rfl

end Circuit

end QHam
