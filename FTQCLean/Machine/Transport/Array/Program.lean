/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Timing.Time

/-!
# Composing timed array programs

An implementation witnesses a successful run of the unmodified machine. It records the
initial and final layouts, exact emitted instruction list, allowed sites at every snapshot,
a motion law, and upper bounds on both the number of physical steps and the elapsed time.
-/

namespace Schedule

variable {M : Machine} {c : M.Conf} {σ τ : Schedule M} {tr tr' : Trace M}

/-- Two successive successful runs concatenate their emitted moments and add their times. -/
theorem run_append (h : run M c σ = some tr) (h' : run M tr.finalConf τ = some tr') :
    run M c (σ ++ τ) =
      some ⟨tr.moments ++ tr'.moments, tr.totalDur + tr'.totalDur, tr'.finalConf⟩ := by
  induction σ generalizing c tr with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst tr
    simpa using h'
  | cons op ops ih =>
    obtain ⟨hv, r, hr, rfl⟩ := run_cons_eq_some h
    rw [List.cons_append, run, ite_eq_left hv, ih hr h']
    cases hme : (M.emit c op).isEmpty <;> simp [add_assoc, hme]

/-- Concatenating schedules preserves any condition on the configuration and operation
at each step. -/
theorem steps_append (h : run M c σ = some tr) {P : M.Conf → M.Op → Prop}
    (hs : ∀ i : Fin σ.length, P (confAt M c σ i.val) σ[i.val])
    (ht : ∀ i : Fin τ.length, P (confAt M tr.finalConf τ i.val) τ[i.val]) :
    ∀ i : Fin (σ ++ τ).length, P (confAt M c (σ ++ τ) i.val) (σ ++ τ)[i.val] := by
  induction σ generalizing c tr with
  | nil =>
    simp only [run, Option.some.injEq] at h
    subst tr
    exact ht
  | cons op ops ih =>
    obtain ⟨-, r, hr, rfl⟩ := run_cons_eq_some h
    exact Fin.cases (hs ⟨0, by simp⟩) (ih hr (fun i ↦ hs i.succ) ht)

end Schedule

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {p q r : A → Point} {u D T D' T' : ℕ} {F : ℕ → ℕ} {W : Finset Point}
  {m n : FlatCircuit A}

/-- A configuration with its zone labels read off from the hardware. -/
def layout (params : Params) (p : A → Point) : Conf A := ⟨p, params.zoneOf ∘ p⟩

/-- All snapshot positions, including the final one, are in the prescribed region. -/
def Confined (params : Params) (c : Conf A) (σ : List (Op A)) (W : Finset Point) : Prop :=
  ∀ i : ℕ, ∀ a, Conf.pos (Schedule.confAt (Machine params A) c σ i) a ∈ W

private theorem confined_append {c : Conf A} {σ τ : List (Op A)}
    {tr : Trace (Machine params A)} (h : Schedule.run (Machine params A) c σ = some tr)
    (hs : Confined params c σ W) (ht : Confined params tr.finalConf τ W) :
    Confined params c (σ ++ τ) W := by
  induction σ generalizing c tr with
  | nil =>
    simp only [Schedule.run, Option.some.injEq] at h
    subst tr
    exact ht
  | cons op ops ih =>
    obtain ⟨-, r, hr, rfl⟩ := Schedule.run_cons_eq_some h
    intro i
    cases i with
    | zero => exact hs 0
    | succ i => exact ih hr (fun i ↦ hs (i + 1)) ht i

/-- An operation that, if it moves atoms, translates one arbitrary selected subset by
one common axial displacement. The other atoms stay fixed. This is a restriction on the
constructed schedules, in addition to the machine's pairwise noncrossing check. -/
def Selective (c : Conf A) : Op A → Prop
  | .move q _ => ∃ z : Point, (z.1 = 0 ∨ z.2 = 0) ∧
      ∀ i, q i = c.pos i ∨ q i = c.pos i + z
  | _ => True

/-- All moves are selective translations. -/
def Translations (params : Params) (c : Conf A) (σ : List (Op A)) : Prop :=
  ∀ i : Fin σ.length, Selective (Schedule.confAt (Machine params A) c σ i.val) σ[i.val]

/-- An implementation in `W` with the indicated displacement law, step count and duration.
An empty emitted list may still involve physical work. -/
def Implements (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p q : A → Point) (m : FlatCircuit A) (D T : ℕ) : Prop :=
  ∃ (σ : List (Op A)) (tr : Trace (Machine params A)),
    Schedule.run (Machine params A) (layout params p) σ = some tr ∧
    tr.finalConf = layout params q ∧ tr.moments.flatten = m ∧
    MovesWithin params (layout params p) σ u F ∧ Confined params (layout params p) σ W ∧
    Translations params (layout params p) σ ∧ σ.length ≤ D ∧ tr.totalDur ≤ T

theorem Implements.nil (hp : ∀ a, p a ∈ W) : Implements params u F W p p [] 0 0 := by
  exact ⟨[], ⟨[], 0, layout params p⟩, rfl, rfl, rfl, fun i ↦ Fin.elim0 i,
    fun _ ↦ hp, fun i ↦ Fin.elim0 i, le_rfl, le_rfl⟩

theorem Implements.mono (h : Implements params u F W p q m D T) (hD : D ≤ D') (hT : T ≤ T') :
    Implements params u F W p q m D' T' := by
  obtain ⟨σ, tr, hr, hq, he, hm, hw, hx, hd, ht⟩ := h
  exact ⟨σ, tr, hr, hq, he, hm, hw, hx, hd.trans hD, ht.trans hT⟩

/-- An implementation retaining the actual machine operations and trace.
The trace matters for noise models that also charge empty moments. -/
structure Implementation (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p q : A → Point) (m : FlatCircuit A) where
  ops : List (Op A)
  trace : Trace (Machine params A)
  run : Schedule.run (Machine params A) (layout params p) ops = some trace
  final : trace.finalConf = layout params q
  emits : trace.moments.flatten = m
  moves : MovesWithin params (layout params p) ops u F
  confined : Confined params (layout params p) ops W
  translations : Translations params (layout params p) ops

theorem Implements.exists_implementation (h : Implements params u F W p q m D T) :
    ∃ x : Implementation params u F W p q m, x.ops.length ≤ D ∧ x.trace.totalDur ≤ T := by
  obtain ⟨σ, tr, hr, hq, he, hm, hw, hx, hd, ht⟩ := h
  exact ⟨⟨σ, tr, hr, hq, he, hm, hw, hx⟩, hd, ht⟩

theorem Implementation.implements (x : Implementation params u F W p q m)
    (hd : x.ops.length ≤ D) (ht : x.trace.totalDur ≤ T) :
    Implements params u F W p q m D T :=
  ⟨x.ops, x.trace, x.run, x.final, x.emits, x.moves, x.confined, x.translations, hd, ht⟩

/-- Sequential composition preserves the selected operations, including all moves. -/
def Implementation.append (x : Implementation params u F W p q m)
    (y : Implementation params u F W q r n) : Implementation params u F W p r (m ++ n) where
  ops := x.ops ++ y.ops
  trace := ⟨x.trace.moments ++ y.trace.moments,
    x.trace.totalDur + y.trace.totalDur, y.trace.finalConf⟩
  run := Schedule.run_append x.run (x.final.symm ▸ y.run)
  final := y.final
  emits := List.flatten_append.trans (congrArg₂ List.append x.emits y.emits)
  moves := Schedule.steps_append x.run (P := MoveLimit u F) x.moves (x.final.symm ▸ y.moves)
  confined := confined_append x.run x.confined (x.final.symm ▸ y.confined)
  translations := Schedule.steps_append x.run (P := Selective) x.translations
    (x.final.symm ▸ y.translations)

theorem Implements.append (h : Implements params u F W p q m D T)
    (h' : Implements params u F W q r n D' T') :
    Implements params u F W p r (m ++ n) (D + D') (T + T') := by
  obtain ⟨x, hd, ht⟩ := h.exists_implementation
  obtain ⟨y, hd', ht'⟩ := h'.exists_implementation
  exact (x.append y).implements (List.length_append.trans_le (Nat.add_le_add hd hd'))
    (Nat.add_le_add ht ht')

/-- The empty schedule at a fixed placement. -/
def Implementation.nil (hp : ∀ a, p a ∈ W) : Implementation params u F W p p [] :=
  ⟨[], ⟨[], 0, layout params p⟩, rfl, rfl, rfl, fun i => Fin.elim0 i, fun _ => hp,
    fun i => Fin.elim0 i⟩

/-- A single operation with its exact trace, including silent operations. -/
def Implementation.single {op : Op A} (hp : ∀ a, p a ∈ W) (hq : ∀ a, q a ∈ W)
    (hv : (Machine params A).valid (layout params p) op = true)
    (hn : (Machine params A).next (layout params p) op = layout params q)
    (hm : MoveLimit u F (layout params p) op) (hx : Selective (layout params p) op) :
    Implementation params u F W p q ((Machine params A).emit (layout params p) op) where
  ops := [op]
  trace := ⟨let x := (Machine params A).emit (layout params p) op
            if x.isEmpty then [] else [x],
            (Machine params A).dur (layout params p) op, layout params q⟩
  run := by simp [Schedule.run, hv, hn]
  final := rfl
  emits := by
    generalize (Machine params A).emit (layout params p) op = x
    cases x <;> simp
  moves := by
    intro i
    fin_cases i
    exact hm
  confined := by
    intro i
    cases i with
    | zero => exact hp
    | succ i =>
      change ∀ a, Conf.pos ((Machine params A).next (layout params p) op) a ∈ W
      rw [hn]
      exact hq
  translations := by
    intro i
    fin_cases i
    exact hx

/-- A valid primitive operation, including an explicit displacement check for a move. -/
theorem Implements.single {op : Op A} (hp : ∀ a, p a ∈ W) (hq : ∀ a, q a ∈ W)
    (hv : (Machine params A).valid (layout params p) op = true)
    (hn : (Machine params A).next (layout params p) op = layout params q)
    (hm : MoveLimit u F (layout params p) op) (hx : Selective (layout params p) op) :
    Implements params u F W p q ((Machine params A).emit (layout params p) op)
      1 ((Machine params A).dur (layout params p) op) :=
  (Implementation.single hp hq hv hn hm hx).implements le_rfl le_rfl

/-- One selective translation, retaining the two placements and the
exact duration. All constraints are symmetric under time reversal. -/
structure Leg (params : Params) (u : ℕ) (F : ℕ → ℕ) (W : Finset Point)
    (p q : A → Point) where
  ns : ℕ
  start : ∀ a, p a ∈ W
  finish : ∀ a, q a ∈ W
  duration : params.tMove ≤ ns
  clear : ∀ a b, a ≠ b → nonCrossingPairB params.minSep (p a) (q a) (p b) (q b) = true
  limit : ∀ a, 2 * u * span (p a, q a) ≤ F ns
  shift : ∃ z : Point, (z.1 = 0 ∨ z.2 = 0) ∧ ∀ i, q i = p i ∨ q i = p i + z

namespace Leg

variable (x : Leg params u F W p q)

def reverse : Leg params u F W q p where
  ns := x.ns
  start := x.finish
  finish := x.start
  duration := x.duration
  clear := by
    intro a b hab
    simpa only [nonCrossingPairB, Bool.and_comm] using x.clear a b hab
  limit := by
    intro a
    have he : span (q a, p a) = span (p a, q a) := by simp only [span]; omega
    rw [he]
    exact x.limit a
  shift := by
    obtain ⟨z, hz, hx⟩ := x.shift
    refine ⟨-z, by simpa using hz, fun i ↦ ?_⟩
    rcases hx i with he | he
    · exact Or.inl he.symm
    · right
      rw [he, add_neg_cancel_right]

def drive : Implementation params u F W p q [] :=
  Implementation.single (op := .move q x.ns) x.start x.finish (by
    simpa only [Machine, layout, Bool.and_eq_true, decide_eq_true_eq]
      using And.intro x.duration x.clear) rfl x.limit x.shift

theorem implements : Implements params u F W p q [] 1 x.ns :=
  x.drive.implements le_rfl le_rfl

end Leg

/-- A single legal selective translation. -/
theorem Implements.move (hp : ∀ a, p a ∈ W) (hq : ∀ a, q a ∈ W)
    (ht : params.tMove ≤ T)
    (hc : ∀ a b, a ≠ b → nonCrossingPairB params.minSep (p a) (q a) (p b) (q b) = true)
    (hm : ∀ a, 2 * u * span (p a, q a) ≤ F T)
    (hx : ∃ z : Point, (z.1 = 0 ∨ z.2 = 0) ∧ ∀ i, q i = p i ∨ q i = p i + z) :
    Implements params u F W p q [] 1 T :=
  (⟨T,hp,hq,ht,hc,hm,hx⟩ : Leg params u F W p q).implements

/-- Both directions of a selective move are available at the same cost. -/
theorem Implements.move_pair (hp : ∀ a, p a ∈ W) (hq : ∀ a, q a ∈ W)
    (ht : params.tMove ≤ T)
    (hc : ∀ a b, a ≠ b → nonCrossingPairB params.minSep (p a) (q a) (p b) (q b) = true)
    (hm : ∀ a, 2 * u * span (p a, q a) ≤ F T)
    (hx : ∃ z : Point, (z.1 = 0 ∨ z.2 = 0) ∧ ∀ i, q i = p i ∨ q i = p i + z) :
    Implements params u F W p q [] 1 T ∧ Implements params u F W q p [] 1 T :=
  let x : Leg params u F W p q := ⟨T,hp,hq,ht,hc,hm,hx⟩
  ⟨x.implements, x.reverse.implements⟩

end AtomArray.Transport
