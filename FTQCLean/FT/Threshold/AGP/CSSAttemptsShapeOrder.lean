/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SelectShape

/-!
# The shape of a circuit with selected attempts in terms of time steps

The conditions of `CSSTower.SelectCircuit.IsShaped` speak about splits of the program and about
first and next uses of qubits. This file states them by the time steps of the locations
(`CSSTower.Circuit.time`, the position in the program): the next use of a qubit after a location is
the earliest later location that acts on it, and so on. For the simulation with several attempts
per verified ancilla (`AGP.Compile.ftN`), which is assembled from blocks of blocks of locations,
only the order of the locations is needed. It is derived from splits of the program
(`BitTower.Precedes`).

## Main definitions

* `BitTower.Precedes`: a label comes before another one in a list of labelled locations.
* `CSSTower.Circuit.time`: the time step of a location.

## Main statements

* `CSSTower.Circuit.nextUse_eq_some_iff`, `CSSTower.Circuit.nextUse_eq_none_iff`,
  `CSSTower.Circuit.firstUse_eq_some_iff`: the uses of a qubit by time steps.
* `CSSTower.SelectCircuit.choiceGap_iff`, `CSSTower.SelectCircuit.attemptsUsed_iff`,
  `CSSTower.SelectCircuit.prepInitOrSlot_iff`,
  `CSSTower.SelectCircuit.measFinalOrPlaceholder_iff`, `CSSTower.SelectCircuit.measLast_iff`,
  `CSSTower.SelectCircuit.checksBefore_iff`: the conditions by time steps.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§2, 8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definitions 14.2, 14.3.
-/

namespace BitTower

section Order

variable {I L : Type}

/-- **The label `a` comes before the label `b`** in a list of labelled locations: the list splits
into a part with `a` and a later part with `b`. -/
def Precedes (P : List (L × I)) (a b : L) : Prop :=
  ∃ A B, P = A ++ B ∧ a ∈ A.map Prod.fst ∧ b ∈ B.map Prod.fst

theorem precedes_append {A B : List (L × I)} {a b : L} (ha : a ∈ A.map Prod.fst)
    (hb : b ∈ B.map Prod.fst) : Precedes (A ++ B) a b :=
  ⟨A, B, rfl, ha, hb⟩

theorem Precedes.append_right {P : List (L × I)} {a b : L} (h : Precedes P a b)
    (R : List (L × I)) : Precedes (P ++ R) a b := by
  obtain ⟨A, B, rfl, ha, hb⟩ := h
  exact ⟨A, B ++ R, by simp, ha, by rw [List.map_append]; exact List.mem_append_left _ hb⟩

theorem Precedes.append_left {P : List (L × I)} {a b : L} (h : Precedes P a b)
    (R : List (L × I)) : Precedes (R ++ P) a b := by
  obtain ⟨A, B, rfl, ha, hb⟩ := h
  exact ⟨R ++ A, B, by simp, by rw [List.map_append]; exact List.mem_append_right _ ha, hb⟩

/-- The order inside one part of a list assembled from parts. -/
theorem Precedes.flatMap {ι : Type} {f : ι → List (L × I)} {xs : List ι} {x : ι} (hx : x ∈ xs)
    {a b : L} (h : Precedes (f x) a b) : Precedes (xs.flatMap f) a b := by
  obtain ⟨A, B, rfl⟩ := List.append_of_mem hx
  rw [List.flatMap_append, List.flatMap_cons]
  exact (h.append_right _).append_left _

/-- The labels of an earlier part come before those of a later one. -/
theorem precedes_flatMap {K J : Type} {f : K × J → List (L × I)} {xs : List (K × J)}
    (hxs : (xs.map Prod.fst).Nodup) {x y : K × J} (hx : x ∈ xs) (hy : y ∈ xs)
    (h : Precedes xs x.1 y.1) {a b : L} (ha : a ∈ (f x).map Prod.fst)
    (hb : b ∈ (f y).map Prod.fst) : Precedes (xs.flatMap f) a b := by
  obtain ⟨A, B, rfl, hA, hB⟩ := h
  have hdis := hxs
  rw [List.map_append, List.nodup_append] at hdis
  have hxA : x ∈ A := by
    rcases List.mem_append.mp hx with h | h
    · exact h
    · exact absurd rfl (hdis.2.2 _ hA _ (List.mem_map_of_mem h))
  have hyB : y ∈ B := by
    rcases List.mem_append.mp hy with h | h
    · exact absurd rfl (hdis.2.2 _ (List.mem_map_of_mem h) _ hB)
    · exact h
  rw [List.flatMap_append]
  refine precedes_append ?_ ?_
  · rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨x, hxA, ha⟩
  · rw [List.map_flatMap]
    exact List.mem_flatMap.mpr ⟨y, hyB, hb⟩

/-- The order of a list of locations labelled by the numbers below `n` in turn. -/
theorem precedes_finRange {n : ℕ} (lab : Fin n → L) (g : Fin n → I) {i j : Fin n} (h : i < j) :
    Precedes ((List.finRange n).map fun a => (lab a, g a)) (lab i) (lab j) := by
  refine ⟨((List.finRange n).take j.val).map fun a => (lab a, g a),
    ((List.finRange n).drop j.val).map fun a => (lab a, g a), ?_, ?_, ?_⟩
  · rw [← List.map_append, List.take_append_drop]
  · rw [List.map_map]
    refine List.mem_map.mpr ⟨i, List.mem_iff_getElem.mpr ⟨i.val, ?_, ?_⟩, rfl⟩
    · simpa using h
    · simp
  · rw [List.map_map]
    refine List.mem_map.mpr ⟨j, List.mem_iff_getElem.mpr ⟨0, ?_, ?_⟩, rfl⟩
    · simp
    · simp

variable [DecidableEq L]

theorem lpos_append_of_mem {A B : List (L × I)} {a : L} (ha : a ∈ A.map Prod.fst) :
    lpos (A ++ B) a = lpos A a ∧ lpos A a < A.length := by
  induction A with
  | nil => simp at ha
  | cons x A ih =>
    obtain ⟨l, ins⟩ := x
    simp only [List.map_cons, List.mem_cons] at ha
    simp only [List.cons_append, lpos, List.length_cons]
    by_cases h : l = a
    · simp [h]
    · have := ih (ha.resolve_left (Ne.symm h))
      simp only [h, ↓reduceIte]
      omega

theorem lpos_append_of_notMem {A B : List (L × I)} {a : L} (ha : a ∉ A.map Prod.fst) :
    lpos (A ++ B) a = A.length + lpos B a := by
  induction A with
  | nil => simp
  | cons x A ih =>
    obtain ⟨l, ins⟩ := x
    simp only [List.map_cons, List.mem_cons, not_or] at ha
    simp only [List.cons_append, lpos, List.length_cons, Ne.symm ha.1, ↓reduceIte, ih ha.2]
    omega

/-- A label that comes before another one has an earlier time step. -/
theorem Precedes.lpos_lt {P : List (L × I)} (hP : (P.map Prod.fst).Nodup) {a b : L}
    (h : Precedes P a b) : lpos P a < lpos P b := by
  obtain ⟨A, B, rfl, ha, hb⟩ := h
  rw [List.map_append, List.nodup_append] at hP
  have hbA : b ∉ A.map Prod.fst := fun h => hP.2.2 b h b hb rfl
  rw [lpos_append_of_notMem hbA]
  have := lpos_append_of_mem (B := B) ha
  omega

/-- Labels with increasing time steps come one before the other. -/
theorem precedes_of_lpos_lt {P : List (L × I)} {a b : L} (ha : a ∈ P.map Prod.fst)
    (hb : b ∈ P.map Prod.fst) (h : lpos P a < lpos P b) : Precedes P a b := by
  induction P with
  | nil => simp at ha
  | cons x P ih =>
    obtain ⟨l, ins⟩ := x
    simp only [List.map_cons, List.mem_cons] at ha hb
    simp only [lpos] at h
    have hlb : l ≠ b := fun e => by simp [e] at h
    have hb' := hb.resolve_left (Ne.symm hlb)
    by_cases hla : l = a
    · exact ⟨[(l, ins)], P, rfl, by simp [hla], hb'⟩
    · simp only [hla, hlb, ↓reduceIte, Nat.add_lt_add_iff_right] at h
      exact (ih (ha.resolve_left (Ne.symm hla)) hb' h).append_left [(l, ins)]

omit [DecidableEq L] in
/-- A bit has no first use exactly when no location acts on it. -/
theorem firstUse_eq_none_iff {Q : Type} [HasSupp I Q] [DecidableEq Q] {P : List (L × I)} {q : Q} :
    firstUse P q = none ↔ ∀ x ∈ P, q ∉ HasSupp.supp x.2 := by
  induction P with
  | nil => simp [firstUse]
  | cons x P ih =>
    obtain ⟨l, ins⟩ := x
    by_cases h : q ∈ HasSupp.supp ins <;> simp [firstUse, h, ih]

end Order

end BitTower

namespace CSSTower

open BitTower

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The time step of a location**: its position in the program (the rank of
`CSSTower.Circuit.wiring`). -/
abbrev time (l : C.L) : ℕ :=
  lpos (skel C.prog) l

variable {C}

theorem time_lt_of_precedes {a b : C.L} (h : Precedes C.prog a b) : C.time a < C.time b := by
  have h' := h.lpos_lt C.nodup
  rwa [← lpos_map C.prog (fun x => x.2.toBit) a, ← lpos_map C.prog (fun x => x.2.toBit) b] at h'

theorem precedes_of_time_lt {a b : C.L} (h : C.time a < C.time b) : Precedes C.prog a b := by
  refine precedes_of_lpos_lt (C.complete a) (C.complete b) ?_
  rwa [← lpos_map C.prog (fun x => x.2.toBit) a, ← lpos_map C.prog (fun x => x.2.toBit) b]

/-- Locations at the same time step are equal. -/
theorem eq_of_time_eq {a b : C.L} (h : C.time a = C.time b) : a = b :=
  lpos_injOn (by rw [map_fst_skel]; exact C.complete a) (by rw [map_fst_skel]; exact C.complete b)
    h

/-- A label is the label of one location. -/
theorem op_eq_of_mem {j : C.L} {op op' : Op C.Q} (h : (j, op) ∈ C.prog) (h' : (j, op') ∈ C.prog) :
    op = op' := by
  obtain ⟨pre, rest, hs⟩ := List.append_of_mem h
  have h1 : (j, op') ∈ C.locProg j := mem_locProg h'
  rw [locProg_eq hs, List.mem_singleton] at h1
  exact (Prod.mk.inj h1).2.symm

theorem mem_outs_iff {j : C.L} {q : C.Q} :
    q ∈ outs (skel C.prog) j ↔ ∃ op, (j, op) ∈ C.prog ∧ q ∈ op.supp := by
  constructor
  · intro h
    obtain ⟨op, hop⟩ : ∃ op, (j, op) ∈ C.prog := by
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete j)
      exact ⟨x.2, hx⟩
    rw [outs_eq_of_mem C.nodup_skel (mem_skel hop), Op.hasSupp_toBit] at h
    exact ⟨op, hop, h⟩
  · rintro ⟨op, hop, h⟩
    rwa [outs_eq_of_mem C.nodup_skel (mem_skel hop), Op.hasSupp_toBit]

/-! ### Splits of the program -/

/-- The locations after a location. -/
theorem mem_rest_iff {pre rest : List (C.L × Op C.Q)} {x z : C.L × Op C.Q}
    (h : C.prog = pre ++ x :: rest) (hz : z ∈ C.prog) : z ∈ rest ↔ C.time x.1 < C.time z.1 := by
  constructor
  · intro hz'
    refine time_lt_of_precedes ⟨pre ++ [x], rest, by simp [h], by simp, ?_⟩
    exact List.mem_map_of_mem hz'
  · intro hlt
    by_contra hz'
    have hz'' : z ∈ pre ++ [x] := by
      rw [h] at hz
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      rcases hz with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact absurd h hz'
    rcases List.mem_append.mp hz'' with h1 | h1
    · have := time_lt_of_precedes (C := C) (a := z.1) (b := x.1)
        ⟨pre, x :: rest, h, List.mem_map_of_mem h1, by simp⟩
      omega
    · rw [List.mem_singleton.mp h1] at hlt
      exact lt_irrefl _ hlt

/-- The locations up to a location. -/
theorem mem_upto_iff {pre rest : List (C.L × Op C.Q)} {x z : C.L × Op C.Q}
    (h : C.prog = pre ++ x :: rest) (hz : z ∈ C.prog) :
    z ∈ pre ++ [x] ↔ C.time z.1 ≤ C.time x.1 := by
  have h1 := mem_rest_iff h hz
  constructor
  · intro hz'
    by_contra hlt
    have h2 := h1.mpr (by omega)
    have hnd := C.nodup
    rw [h, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp, List.map_append,
      List.nodup_append] at hnd
    exact hnd.2.2 z.1 (List.mem_map_of_mem hz') z.1 (List.mem_map_of_mem h2) rfl
  · intro hle
    have h2 : z ∉ rest := fun h' => by
      have := h1.mp h'
      omega
    rw [h, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp] at hz
    exact (List.mem_append.mp hz).resolve_right h2

theorem exists_split_of_mem {x : C.L × Op C.Q} (hx : x ∈ C.prog) :
    ∃ pre rest, C.prog = pre ++ x :: rest :=
  List.append_of_mem hx

/-! ### First and next uses -/

/-- **There is no next use** exactly when no later location acts on the qubit. -/
theorem nextUse_eq_none_iff {l : C.L} {q : C.Q} :
    nextUse (skel C.prog) l q = none ↔
      ∀ z ∈ C.prog, q ∈ z.2.supp → C.time z.1 ≤ C.time l := by
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
  obtain ⟨pre, rest, h⟩ := List.append_of_mem hx
  have hn : nextUse (skel C.prog) x.1 q = firstUse (skel rest) q := by
    have hpre := (notMem_of_split (show C.prog = pre ++ (x.1, x.2) :: rest from h)).1
    rw [h, skel_append, skel_cons]
    exact nextUse_append _ (by rwa [map_fst_skel]) q
  rw [hn, firstUse_eq_none_iff]
  constructor
  · intro h0 z hz hq
    by_contra hlt
    have hr := (mem_rest_iff h hz).mpr (by omega)
    exact h0 (z.1, z.2.toBit) (List.mem_map.mpr ⟨z, hr, rfl⟩) (by rwa [Op.hasSupp_toBit])
  · intro h0 y hy hq
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hy
    have hzP : z ∈ C.prog := by rw [h]; simp [hz]
    rw [Op.hasSupp_toBit] at hq
    have h1 := (mem_rest_iff h hzP).mp hz
    have h2 := h0 z hzP hq
    omega

/-- **The next use of a qubit after `l`** is the earliest location after `l` acting on it. -/
theorem nextUse_eq_some_iff {l j : C.L} {q : C.Q} :
    nextUse (skel C.prog) l q = some j ↔ C.time l < C.time j ∧
      (∃ op, (j, op) ∈ C.prog ∧ q ∈ op.supp) ∧
      ∀ z ∈ C.prog, q ∈ z.2.supp → C.time l < C.time z.1 → C.time j ≤ C.time z.1 := by
  have key : ∀ j', nextUse (skel C.prog) l q = some j' → C.time l < C.time j' ∧
      (∃ op, (j', op) ∈ C.prog ∧ q ∈ op.supp) ∧
      ∀ z ∈ C.prog, q ∈ z.2.supp → C.time l < C.time z.1 → C.time j' ≤ C.time z.1 := by
    intro j' h
    exact ⟨lpos_lt_of_nextUse C.nodup_skel h,
      mem_outs_iff.mp (mem_outs_of_nextUse C.nodup_skel h),
      fun z hz hq hlt => lpos_nextUse_le C.nodup_skel h (mem_outs_iff.mpr ⟨z.2, hz, hq⟩) hlt⟩
  refine ⟨key j, ?_⟩
  rintro ⟨h1, ⟨op, hop, hq⟩, h3⟩
  cases h : nextUse (skel C.prog) l q with
  | none =>
    have := nextUse_eq_none_iff.mp h (j, op) hop hq
    simp only at this
    omega
  | some j' =>
    obtain ⟨h1', ⟨op', hop', hq'⟩, h3'⟩ := key j' h
    have h4 := h3 (j', op') hop' hq' h1'
    have h5 := h3' (j, op) hop hq h1
    rw [eq_of_time_eq (le_antisymm h5 h4)]

/-- **The first use of a qubit** is the earliest location acting on it. -/
theorem firstUse_eq_some_iff {j : C.L} {q : C.Q} :
    firstUse (skel C.prog) q = some j ↔ (∃ op, (j, op) ∈ C.prog ∧ q ∈ op.supp) ∧
      ∀ z ∈ C.prog, q ∈ z.2.supp → C.time j ≤ C.time z.1 := by
  have key : ∀ j', firstUse (skel C.prog) q = some j' →
      (∃ op, (j', op) ∈ C.prog ∧ q ∈ op.supp) ∧
      ∀ z ∈ C.prog, q ∈ z.2.supp → C.time j' ≤ C.time z.1 := fun j' h =>
    ⟨mem_outs_iff.mp (mem_outs_of_firstUse C.nodup_skel h),
      fun z hz hq => lpos_firstUse_le C.nodup_skel h (mem_outs_iff.mpr ⟨z.2, hz, hq⟩)⟩
  refine ⟨key j, ?_⟩
  rintro ⟨⟨op, hop, hq⟩, h3⟩
  cases h : firstUse (skel C.prog) q with
  | none =>
    exact absurd (by rwa [Op.hasSupp_toBit])
      (firstUse_eq_none_iff.mp h (j, op.toBit) (mem_skel hop))
  | some j' =>
    obtain ⟨⟨op', hop', hq'⟩, h3'⟩ := key j' h
    have h4 := h3 (j', op') hop' hq'
    have h5 := h3' (j, op) hop hq
    rw [eq_of_time_eq (le_antisymm h5 h4)]

/-- Whether a location measures. -/
theorem isMeasAt_iff_of_mem {j : C.L} {op : Op C.Q} (h : (j, op) ∈ C.prog) :
    C.isMeasAt j = true ↔ op.isMeas = true := by
  obtain ⟨pre, rest, hs⟩ := List.append_of_mem h
  rw [isMeasAt_eq hs]

/-- Whether a location prepares. -/
theorem isPrepAt_iff_of_mem {j : C.L} {op : Op C.Q} (h : (j, op) ∈ C.prog) :
    C.isPrepAt j = true ↔ op.isPrep = true := by
  obtain ⟨pre, rest, hs⟩ := List.append_of_mem h
  simp [isPrepAt, locProg_eq hs]

end Circuit

namespace SelectCircuit

variable {Out : Type} {C : SelectCircuit Out}

/-! ### The conditions by time steps -/

/-- A placeholder is the next use, after a choice, of a qubit of one of its attempts. -/
theorem isPlaceholder_iff {j : C.L} : C.isPlaceholder j = true ↔
    ∃ x ∈ C.prog, ∃ g ∈ C.sel x.1, ∃ a ∈ g.blocks, nextUse (skel C.prog) x.1 a = some j := by
  simp only [isPlaceholder, List.any_eq_true, decide_eq_true_eq, Select.blocks, List.mem_flatMap]
  constructor
  · rintro ⟨x, hx, g, hg, i, hi, a, ha, h⟩
    exact ⟨x, hx, g, hg, a, ⟨i, hi, ha⟩, h⟩
  · rintro ⟨x, hx, g, hg, a, ⟨i, hi, ha⟩, h⟩
    exact ⟨x, hx, g, hg, i, hi, a, ha, h⟩

/-- **A location that is the last one on a qubit of an attempt is its placeholder.** -/
theorem isPlaceholder_of_last (hS : C.IsSwitched) {x : C.L × Op C.Q} (hx : x ∈ C.prog)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) {a : C.Q} (ha : a ∈ g.blocks) {y : C.L × Op C.Q}
    (hy : y ∈ C.prog) (hay : a ∈ y.2.supp)
    (hmax : ∀ z ∈ C.prog, a ∈ z.2.supp → C.time z.1 ≤ C.time y.1) :
    C.isPlaceholder y.1 = true := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.mp ha
  obtain ⟨j, hj, hjw, hn⟩ := (hS x hx g hg).2.2.1 i a hi
  have h1 := Circuit.nextUse_eq_none_iff.mp hn y hy hay
  have h2 := hmax _ hjw (by simp [Op.supp])
  obtain rfl : j = y.1 := Circuit.eq_of_time_eq (le_antisymm h2 h1)
  exact isPlaceholder_iff.mpr ⟨x, hx, g, hg, a, ha, hj⟩

/-- The records of a choice are of locations at or before its time step. -/
theorem checksBefore_iff : C.ChecksBefore ↔
    ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, ∀ l ∈ g.checks, C.time l ≤ C.time x.1 := by
  constructor
  · intro h x hx g hg l hl
    obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (h pre x rest hs g hg l hl)
    refine (Circuit.mem_upto_iff hs ?_).mp hz
    rw [hs, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp]
    exact List.mem_append_left _ hz
  · intro h pre x rest hs g hg l hl
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp (C.complete l)
    exact List.mem_map_of_mem ((Circuit.mem_upto_iff hs hz).mpr
      (h x (by rw [hs]; simp) g hg _ hl))

/-- A qubit of two choices at different time steps is used in between. -/
theorem choiceGap_iff : C.ChoiceGap ↔
    (∀ x ∈ C.prog, (C.sel x.1).Pairwise fun g g' => List.Disjoint g.qubits g'.qubits) ∧
    ∀ x ∈ C.prog, ∀ y ∈ C.prog, C.time x.1 < C.time y.1 → ∀ g ∈ C.sel x.1, ∀ g' ∈ C.sel y.1,
      ∀ t ∈ g.qubits, t ∈ g'.qubits →
        ∃ z ∈ C.prog, t ∈ z.2.supp ∧ C.time x.1 < C.time z.1 ∧ C.time z.1 ≤ C.time y.1 := by
  constructor
  · refine fun h => ⟨fun x hx => ?_, fun x hx y hy hxy g hg g' hg' t ht ht' => ?_⟩
    · obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx
      exact (h pre x rest hs).1
    · obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx
      obtain ⟨mid, post, hr⟩ := List.append_of_mem ((Circuit.mem_rest_iff hs hy).mpr hxy)
      by_contra hno
      refine (h pre x rest hs).2 g hg t ht mid y post hr (fun z hz hq => hno ?_) g' hg' ht'
      have hzr : z ∈ rest := by
        rw [hr, show mid ++ y :: post = (mid ++ [y]) ++ post by simp]
        exact List.mem_append_left _ hz
      have hzP : z ∈ C.prog := by rw [hs]; simp [hzr]
      have hs' : C.prog = (pre ++ x :: mid) ++ y :: post := by rw [hs, hr]; simp
      refine ⟨z, hzP, hq, (Circuit.mem_rest_iff hs hzP).mp hzr,
        (Circuit.mem_upto_iff hs' hzP).mp ?_⟩
      simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto
  · rintro ⟨h1, h2⟩ pre x rest hs
    have hx : x ∈ C.prog := by rw [hs]; simp
    refine ⟨h1 x hx, fun g hg t ht mid y post hr hno g' hg' ht' => ?_⟩
    have hy : y ∈ rest := by rw [hr]; simp
    have hyP : y ∈ C.prog := by rw [hs]; simp [hy]
    obtain ⟨z, hz, hq, hxz, hzy⟩ :=
      h2 x hx y hyP ((Circuit.mem_rest_iff hs hyP).mp hy) g hg g' hg' t ht ht'
    have hs' : C.prog = (pre ++ [x] ++ mid) ++ y :: post := by rw [hs, hr]; simp
    have hz1 := (Circuit.mem_upto_iff hs' hz).mpr hzy
    have hz2 : z ∉ pre ++ [x] := fun h => by
      have := (Circuit.mem_upto_iff hs hz).mp h
      omega
    rw [List.append_assoc] at hz1
    exact hno z ((List.mem_append.mp hz1).resolve_left hz2) hq

/-- The qubits of the attempts are used at or before the time step of their choice. -/
theorem attemptsUsed_iff : C.AttemptsUsed ↔
    ∀ x ∈ C.prog, ∀ g ∈ C.sel x.1, ∀ a ∈ g.blocks,
      ∃ y ∈ C.prog, a ∈ y.2.supp ∧ C.time y.1 ≤ C.time x.1 := by
  constructor
  · intro h x hx g hg a ha
    obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx
    obtain ⟨y, hy, hq⟩ := h pre x rest hs g hg a ha
    have hyP : y ∈ C.prog := by
      rw [hs, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp]
      exact List.mem_append_left _ hy
    exact ⟨y, hyP, hq, (Circuit.mem_upto_iff hs hyP).mp hy⟩
  · intro h pre x rest hs g hg a ha
    obtain ⟨y, hy, hq, hle⟩ := h x (by rw [hs]; simp) g hg a ha
    exact ⟨y, (Circuit.mem_upto_iff hs hy).mpr hle, hq⟩

/-- The earliest location on a qubit prepares it, unless the qubit is in the slot of an earlier
choice. -/
theorem prepInitOrSlot_iff : C.PrepInitOrSlot ↔
    ∀ y ∈ C.prog, ∀ q ∈ y.2.supp, (∀ z ∈ C.prog, q ∈ z.2.supp → C.time y.1 ≤ C.time z.1) →
      y.2.isPrep = true ∨ ∃ x ∈ C.prog, (∃ g ∈ C.sel x.1, q ∈ g.slot) ∧
        ∀ z ∈ C.prog, q ∈ z.2.supp → C.time x.1 < C.time z.1 := by
  constructor
  · intro h y hy q hq hmin
    refine (h q y.1 (Circuit.firstUse_eq_some_iff.mpr ⟨⟨y.2, hy, hq⟩, hmin⟩)).imp
      (Circuit.isPrepAt_iff_of_mem hy).mp ?_
    rintro ⟨pre, x, rest, hs, hg, hno⟩
    refine ⟨x, by rw [hs]; simp, hg, fun z hz hqz => ?_⟩
    by_contra hle
    exact hno z ((Circuit.mem_upto_iff hs hz).mpr (by omega)) hqz
  · intro h q j hj
    obtain ⟨⟨op, hop, hq⟩, hmin⟩ := Circuit.firstUse_eq_some_iff.mp hj
    refine (h (j, op) hop q hq hmin).imp (Circuit.isPrepAt_iff_of_mem hop).mpr ?_
    rintro ⟨x, hx, hg, hno⟩
    obtain ⟨pre, rest, hs⟩ := Circuit.exists_split_of_mem hx
    refine ⟨pre, x, rest, hs, hg, fun z hz hqz => ?_⟩
    have hzP : z ∈ C.prog := by
      rw [hs, show pre ++ x :: rest = (pre ++ [x]) ++ rest by simp]
      exact List.mem_append_left _ hz
    have h1 := hno z hzP hqz
    have h2 := (Circuit.mem_upto_iff hs hzP).mp hz
    omega

/-- The last location on a qubit is a measurement or a placeholder. -/
theorem measFinalOrPlaceholder_iff : C.MeasFinalOrPlaceholder ↔
    ∀ y ∈ C.prog, ∀ q ∈ y.2.supp, (∀ z ∈ C.prog, q ∈ z.2.supp → C.time z.1 ≤ C.time y.1) →
      y.2.isMeas = true ∨ C.isPlaceholder y.1 = true := by
  constructor
  · intro h y hy q hq hmax
    exact (h y.1 q (Circuit.mem_outs_iff.mpr ⟨y.2, hy, hq⟩)
      (Circuit.nextUse_eq_none_iff.mpr hmax)).imp (Circuit.isMeasAt_iff_of_mem hy).mp id
  · intro h j q hq hn
    obtain ⟨op, hop, hq⟩ := Circuit.mem_outs_iff.mp hq
    exact (h (j, op) hop q hq (Circuit.nextUse_eq_none_iff.mp hn)).imp
      (Circuit.isMeasAt_iff_of_mem hop).mpr id

/-- No location acts on a qubit after its measurement. -/
theorem measLast_iff : C.MeasLast ↔
    ∀ y ∈ C.prog, y.2.isMeas = true → ∀ q ∈ y.2.supp, ∀ z ∈ C.prog, q ∈ z.2.supp →
      C.time z.1 ≤ C.time y.1 := by
  constructor
  · intro h y hy hm q hq
    exact Circuit.nextUse_eq_none_iff.mp (h y.1 q ((Circuit.isMeasAt_iff_of_mem hy).mpr hm)
      (Circuit.mem_outs_iff.mpr ⟨y.2, hy, hq⟩))
  · intro h j q hm hq
    obtain ⟨op, hop, hq⟩ := Circuit.mem_outs_iff.mp hq
    exact Circuit.nextUse_eq_none_iff.mpr
      (h (j, op) hop ((Circuit.isMeasAt_iff_of_mem hop).mp hm) q hq)

end SelectCircuit

end CSSTower
