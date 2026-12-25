/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PadWaits
import FTQCLean.FT.Tower.CompileWellFormed

/-!
# Schedules of fragments and their wait completion

In Gottesman's basic model a circuit consists of locations, every location takes one time step,
and a time step in which a qubit experiences nothing but noise is a location of its own, a wait
(`arXiv:1310.2984v3`, l.95). A fragment (`Frag`) is a list of locations; this file adds time
steps to it and fills every idle time step of a qubit with a wait location.

A schedule of a fragment (`Frag.Sched`) gives every location a time step, compatibly with the
order of the fragment on every qubit: of two locations acting on a common qubit, the earlier one
in the order has the earlier time step. Two locations on a common qubit therefore have different
time steps. The compatibility is required on every qubit only, not along the whole order: the
padded fragments below put a wait directly after its owner in the order while other qubits act
at earlier time steps. The depth of a schedule is one more than its last time step.

The idle slots of a schedule (`Frag.Sched.idle`) for a set `out` of output qubits are the pairs
`(q, t)` of a qubit and a time step before the depth such that

* some location acts on `q` before `t`,
* some location acts on `q` after `t`, or `q` is an output qubit,
* no location acts on `q` at `t`.

The wait completion (`Frag.Sched.wc`) inserts a wait at every idle slot `(q, t)`, owned by the
last location on `q` before `t` (`Frag.Sched.own`), with `Frag.padAfter` and the time step as
key; its schedule (`Frag.Sched.wcSched`) puts the waits at their time steps. The completed
schedule has the same depth and is wait complete (`Frag.Sched.IsWaitComplete`): every qubit
has a location at every time step between its first and its last location, and an output
qubit at every time step from its first location until the depth.

Conventions, stated here once:

* The semantics of a fragment (its flips, final error and record law) is sequential, along its
  order. A schedule is extra data with the compatibility on every qubit. The fragment read in
  the order of its schedule has the same semantics (`FTQCLean/FT/Tower/SchedOrder.lean`:
  `Frag.Sched.reorders_layered`, `Frag.recLaw_withOrder`, `Frag.flip_withOrder`,
  `Frag.outFrame_withOrder`); the flips and the final error only for faults acting on the
  qubits of their locations.
* A qubit before its first location is not yet prepared and has no wait. A qubit that is not an
  output is discarded at its last location and has no wait after it. An output qubit waits until
  the depth, so that all outputs are delivered at the same time step.

## Main definitions

* `FTQCLean.Tower.Frag.Sched`: a schedule of a fragment.
* `FTQCLean.Tower.Frag.Sched.depth`, `FTQCLean.Tower.Frag.Sched.seq`: the depth of a schedule
  and the sequential schedule.
* `FTQCLean.Tower.Frag.Sched.IsWaitComplete`: every idle time step of a live qubit has a
  location.
* `FTQCLean.Tower.Frag.Sched.idle`, `FTQCLean.Tower.Frag.Sched.Wait`,
  `FTQCLean.Tower.Frag.Sched.own`: the idle slots and their owners.
* `FTQCLean.Tower.Frag.Sched.wc`, `FTQCLean.Tower.Frag.Sched.wcSched`: the wait completion and
  its schedule.

## Main statements

* `List.pair_sublist_or_of_ne`: two distinct members of a list occur in it in one of the two
  orders.
* `FTQCLean.Tower.Frag.Sched.depth_seq_le`: the sequential schedule has depth at most the number
  of locations.
* `FTQCLean.Tower.Frag.Sched.disjoint_of_time_eq`: two distinct locations at one time step act on
  disjoint qubits.
* `FTQCLean.Tower.Frag.WellFormed.padAfter`: padding preserves well-formedness when no owner is
  a measurement.
* `FTQCLean.Tower.Frag.Sched.own_not_isMeas`: in a well-formed fragment whose output qubits are
  never measured, the owner of an idle slot is not a measurement.
* `FTQCLean.Tower.Frag.Sched.isWaitComplete_wc`: the wait completion is wait complete.
* `FTQCLean.Tower.Frag.Sched.card_own_eq_le`: the number of waits of one owner, bounded by the
  gaps after it on its qubits.
-/

namespace List

/-- Two distinct members of a list occur in it in one of the two orders. -/
theorem pair_sublist_or_of_ne {α : Type*} {l : List α} {a b : α} (ha : a ∈ l) (hb : b ∈ l)
    (hab : a ≠ b) : [a, b] <+ l ∨ [b, a] <+ l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rcases mem_cons.1 ha with rfl | ha' <;> rcases mem_cons.1 hb with rfl | hb'
    · exact absurd rfl hab
    · exact .inl ((singleton_sublist.2 hb').cons_cons a)
    · exact .inr ((singleton_sublist.2 ha').cons_cons b)
    · exact (ih ha' hb').imp (·.cons c) (·.cons c)

end List

open Finset

namespace FTQCLean.Tower

namespace Frag

section PadAfter

variable {Q : Type} [DecidableEq Q] (P : Frag Q) {W : Type} [Fintype W] [DecidableEq W]
  (own : W → P.Loc) (wq : W → Q) (key : W → ℕ)

/-- The wait `w` acts on the qubit `wq w` only. -/
theorem mem_support_padAfter_inr {w : W} {q : Q} :
    q ∈ ((P.padAfter W own wq key).op (.inr w)).support ↔ q = wq w := by
  simp only [Op.support, mem_map, mem_univ, true_and]
  exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨⟨0, by decide⟩, h.symm⟩⟩

omit [DecidableEq Q] in
/-- **Relations along the order of a padded fragment**, from the order of the fragment: a
relation holds pairwise along the padded order if it holds between the locations and waits of
two locations in the order of the fragment, between a location and each of its waits, and
pairwise along the waits of one location. -/
theorem pairwise_order_padAfter {R : P.Loc ⊕ W → P.Loc ⊕ W → Prop}
    (hll : P.order.Pairwise fun l l' => R (.inl l) (.inl l') ∧
      (∀ w', own w' = l' → R (.inl l) (.inr w')) ∧ (∀ w, own w = l → R (.inr w) (.inl l')) ∧
      ∀ w w', own w = l → own w' = l' → R (.inr w) (.inr w'))
    (hlw : ∀ w, R (.inl (own w)) (.inr w))
    (hww : ∀ l, (P.waitsOf W own key l).Pairwise fun w w' => R (.inr w) (.inr w')) :
    (P.padAfter W own wq key).order.Pairwise R := by
  refine List.pairwise_flatMap.2 ⟨fun l _ => List.pairwise_cons.2 ⟨fun x hx => ?_,
    List.pairwise_map.2 (hww l)⟩, hll.imp fun {l l'} h x hx y hy => ?_⟩
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    obtain rfl := mem_waitsOf.1 hw
    exact hlw w
  · rcases List.mem_cons.1 hx with rfl | hx <;> rcases List.mem_cons.1 hy with rfl | hy
    · exact h.1
    · obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hy
      exact h.2.1 w' (mem_waitsOf.1 hw')
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      exact h.2.2.1 w (mem_waitsOf.1 hw)
    · obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
      obtain ⟨w', hw', rfl⟩ := List.mem_map.1 hy
      exact h.2.2.2 w w' (mem_waitsOf.1 hw) (mem_waitsOf.1 hw')

/-- The first location of the padded fragment on a qubit is the first location of the fragment
on it, when every wait acts on a qubit of its owner. -/
private theorem find?_order_padAfter (hq : ∀ w, wq w ∈ (P.op (own w)).support) (q : Q) :
    (P.padAfter W own wq key).order.find?
        (fun x => q ∈ ((P.padAfter W own wq key).op x).support) =
      (P.order.find? fun l => q ∈ (P.op l).support).map Sum.inl := by
  suffices h : ∀ L : List P.Loc,
      (L.flatMap fun l => .inl l :: (P.waitsOf W own key l).map .inr).find?
        (fun x => q ∈ ((P.padAfter W own wq key).op x).support) =
      (L.find? fun l => q ∈ (P.op l).support).map Sum.inl from h P.order
  intro L
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [List.flatMap_cons, List.find?_append, ih]
    by_cases h : q ∈ (P.op l).support
    · simp [h]
    · have hw : ((P.waitsOf W own key l).map Sum.inr).find?
          (fun x => q ∈ ((P.padAfter W own wq key).op x).support) = none := by
        rw [List.find?_eq_none]
        intro x hx hqx
        obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
        rw [decide_eq_true_eq, mem_support_padAfter_inr] at hqx
        exact h (hqx ▸ mem_waitsOf.1 hw ▸ hq w)
      simp [h, hw]

/-- **Padding preserves well-formedness** (Gottesman, Definition 10.1): if every wait acts on a
qubit of its owner and no owner is a measurement, the padded fragment of a well-formed fragment
is well formed. A wait is neither a preparation nor a measurement, the first location on a qubit
is unchanged, and a wait follows its owner, which is not a measurement. -/
theorem WellFormed.padAfter {P : Frag Q} (hW : P.WellFormed) {own : W → P.Loc} {wq : W → Q}
    (key : W → ℕ) (hq : ∀ w, wq w ∈ (P.op (own w)).support)
    (hm : ∀ w, ¬ (P.op (own w)).kind.IsMeas) : (P.padAfter W own wq key).WellFormed := by
  rw [wellFormed_iff] at hW ⊢
  intro q
  have hon : ∀ {w l}, own w = l → q ∈ ((P.padAfter W own wq key).op (.inr w)).support →
      q ∈ (P.op l).support := fun hw h => by
    rw [mem_support_padAfter_inr] at h
    exact h ▸ hw ▸ hq _
  refine ⟨fun x hx => ?_, P.pairwise_order_padAfter own wq key ?_ ?_ ?_⟩
  · rw [find?_order_padAfter P own wq key hq, Option.map_eq_some_iff] at hx
    obtain ⟨l, hl, rfl⟩ := hx
    exact (hW q).1 l hl
  · refine (hW q).2.imp fun {l l'} h => ⟨h, fun w' hw' hl hw => ⟨fun h => h,
      (h hl (hon hw' hw)).2⟩, fun w hw hl hl' => ⟨(h (hon hw hl) hl').1, fun h => h⟩,
      fun _ _ _ _ _ _ => ⟨fun h => h, fun h => h⟩⟩
  · exact fun w _ _ => ⟨fun h => h, hm w⟩
  · exact fun _ => List.pairwise_of_forall fun _ _ _ _ => ⟨fun h => h, fun h => h⟩

end PadAfter

variable {Q : Type} [DecidableEq Q]

/-- **A schedule of a fragment** (Gottesman, `arXiv:1310.2984v3`, l.95: every location takes
one time step): a time step for every location such that, of two locations acting on a common
qubit, the earlier one in the order of the fragment has the earlier time step. -/
structure Sched (P : Frag Q) where
  /-- The time step of a location. -/
  time : P.Loc → ℕ
  /-- On every qubit the time steps increase along the order of the fragment. -/
  compat : P.order.Pairwise fun l l' =>
    ∀ q, q ∈ (P.op l).support → q ∈ (P.op l').support → time l < time l'

namespace Sched

variable {P : Frag Q} (σ : P.Sched)

/-- The depth of a schedule: one more than its last time step. -/
def depth : ℕ := univ.sup fun l => σ.time l + 1

/-- Every location acts before the depth. -/
theorem time_lt_depth (l : P.Loc) : σ.time l < σ.depth :=
  Nat.lt_of_succ_le (le_sup (f := fun l => σ.time l + 1) (mem_univ l))

/-- **The sequential schedule** (Gottesman, `arXiv:1310.2984v3`, l.95): every location at its
own time step, its position in the order of the fragment. -/
def seq (P : Frag Q) : P.Sched where
  time l := P.step l
  compat := by
    have e : ∀ l, (P.step l : ℕ) = P.order.idxOf l := fun _ => rfl
    refine (List.pairwise_iff_getElem.2 fun i j hi hj hij => ?_).imp fun h _ _ _ => h
    rw [e, e, P.nodup.idxOf_getElem, P.nodup.idxOf_getElem]
    exact hij

/-- The sequential schedule has depth at most the number of locations. -/
theorem depth_seq_le (P : Frag Q) : (seq P).depth ≤ Fintype.card P.Loc := by
  refine Finset.sup_le fun l _ => Nat.succ_le_of_lt ((P.step l).isLt.trans_le ?_)
  exact P.length_flat ▸ P.nodup.length_le_card

variable {σ} in
/-- **Two distinct locations at one time step act on disjoint qubits**: of two locations on a
common qubit, the earlier one in the order has the earlier time step. -/
theorem disjoint_of_time_eq {l l' : P.Loc} (hne : l ≠ l') (ht : σ.time l = σ.time l') :
    Disjoint (P.op l).support (P.op l').support := by
  rw [Finset.disjoint_left]
  intro q hq hq'
  rcases List.pair_sublist_or_of_ne (P.mem_order l) (P.mem_order l') hne with h | h
  · exact (List.pairwise_iff_forall_sublist.1 σ.compat h q hq hq').ne ht
  · exact (List.pairwise_iff_forall_sublist.1 σ.compat h q hq' hq).ne ht.symm

/-- **Wait completeness** (Gottesman, `arXiv:1310.2984v3`, l.95: a time step in which a qubit
experiences nothing is a wait location): a qubit acted on before the time step `t` has a
location at `t` if it is acted on after `t`, or if it is an output qubit and `t` is before the
depth. -/
def IsWaitComplete (out : Finset Q) : Prop :=
  ∀ q t, (∃ l, q ∈ (P.op l).support ∧ σ.time l < t) →
    ((∃ l, q ∈ (P.op l).support ∧ t < σ.time l) ∨ (q ∈ out ∧ t < σ.depth)) →
    ∃ l, q ∈ (P.op l).support ∧ σ.time l = t

variable {σ} in
/-- **An output qubit has a location at every time step after its first one** until the depth,
in a wait-complete schedule (`IsWaitComplete`, Gottesman `arXiv:1310.2984v3`, l.95). -/
theorem IsWaitComplete.exists_time_eq_of_mem_out {out : Finset Q} (h : σ.IsWaitComplete out)
    {q : Q} (hq : q ∈ out) {l₀ : P.Loc} (hl₀ : q ∈ (P.op l₀).support) {t : ℕ}
    (h₁ : σ.time l₀ < t) (h₂ : t < σ.depth) : ∃ l, q ∈ (P.op l).support ∧ σ.time l = t :=
  h q t ⟨l₀, hl₀, h₁⟩ (Or.inr ⟨hq, h₂⟩)

variable {σ} in
/-- In a well-formed fragment, a location on a qubit followed by a later location on it may
precede it: the later one is not a preparation and the earlier one is not a measurement. -/
theorem mayPrecede_of_time_lt (hW : P.WellFormed) {q : Q} {l l' : P.Loc}
    (hl : q ∈ (P.op l).support) (hl' : q ∈ (P.op l').support) (h : σ.time l < σ.time l') :
    Kind.MayPrecede (P.op l).kind (P.op l').kind := by
  have hne : l ≠ l' := by
    rintro rfl
    exact lt_irrefl _ h
  rcases List.pair_sublist_or_of_ne (P.mem_order l) (P.mem_order l') hne with h' | h'
  · exact (List.pairwise_iff_forall_sublist.1 (σ.compat.and ((P.wellFormed_iff.1 hW q).2)) h').2
      hl hl'
  · exact absurd ((List.pairwise_iff_forall_sublist.1 σ.compat h') q hl' hl) (lt_asymm h)

section Idle

variable [Fintype Q] (out : Finset Q)

/-- **The idle slots** of a schedule for the output qubits `out` (Gottesman,
`arXiv:1310.2984v3`, l.95: a time step in which a qubit experiences nothing is a wait location):
the pairs of a qubit `q` and a time step `t` before the depth such that a location acts on `q`
before `t`, a location acts on `q` after `t` or `q` is an output qubit, and no location acts on
`q` at `t`. -/
noncomputable def idle : Finset (Q × Fin σ.depth) := by
  classical
  exact univ.filter fun x => (∃ l, x.1 ∈ (P.op l).support ∧ σ.time l < x.2) ∧
    ((∃ l, x.1 ∈ (P.op l).support ∧ (x.2 : ℕ) < σ.time l) ∨ x.1 ∈ out) ∧
    ∀ l, x.1 ∈ (P.op l).support → σ.time l ≠ x.2

/-- Membership in the idle slots. -/
theorem mem_idle {x : Q × Fin σ.depth} : x ∈ σ.idle out ↔
    (∃ l, x.1 ∈ (P.op l).support ∧ σ.time l < x.2) ∧
    ((∃ l, x.1 ∈ (P.op l).support ∧ (x.2 : ℕ) < σ.time l) ∨ x.1 ∈ out) ∧
    ∀ l, x.1 ∈ (P.op l).support → σ.time l ≠ x.2 := by
  simp only [idle, mem_filter, mem_univ, true_and]

/-- The waits of the wait completion: one for every idle slot. -/
abbrev Wait : Type := σ.idle out

variable {σ out}

/-- The qubit of a wait. -/
def wq (w : σ.Wait out) : Q := w.val.1

/-- The time step of a wait. -/
def wt (w : σ.Wait out) : ℕ := w.val.2

/-- A wait is before the depth. -/
theorem wt_lt_depth (w : σ.Wait out) : σ.wt w < σ.depth := w.val.2.isLt

/-- The qubit of a wait is acted on after the wait, or is an output qubit. -/
theorem alive (w : σ.Wait out) :
    (∃ l, σ.wq w ∈ (P.op l).support ∧ σ.wt w < σ.time l) ∨ σ.wq w ∈ out :=
  ((σ.mem_idle out).1 w.property).2.1

/-- No location acts on the qubit of a wait at its time step. -/
theorem time_ne_wt (w : σ.Wait out) {l : P.Loc} (hl : σ.wq w ∈ (P.op l).support) :
    σ.time l ≠ σ.wt w :=
  ((σ.mem_idle out).1 w.property).2.2 l hl

/-- A wait has a last location on its qubit before it. -/
theorem exists_own (w : σ.Wait out) : ∃ l, (σ.wq w ∈ (P.op l).support ∧ σ.time l < σ.wt w) ∧
    ∀ l', σ.wq w ∈ (P.op l').support → σ.time l' < σ.wt w → σ.time l' ≤ σ.time l := by
  classical
  obtain ⟨⟨l, hl⟩, -, -⟩ := (σ.mem_idle out).1 w.property
  obtain ⟨m, hm, hmax⟩ := exists_max_image
    (univ.filter fun l => σ.wq w ∈ (P.op l).support ∧ σ.time l < σ.wt w) σ.time
    ⟨l, mem_filter.2 ⟨mem_univ _, hl⟩⟩
  exact ⟨m, (mem_filter.1 hm).2, fun l' h1 h2 => hmax l' (mem_filter.2 ⟨mem_univ _, h1, h2⟩)⟩

/-- **The owner of a wait**: the last location on its qubit before its time step. -/
noncomputable def own (w : σ.Wait out) : P.Loc := Classical.choose (σ.exists_own w)

/-- The owner of a wait acts on its qubit. -/
theorem wq_mem_support_own (w : σ.Wait out) : σ.wq w ∈ (P.op (σ.own w)).support :=
  (Classical.choose_spec (σ.exists_own w)).1.1

/-- The owner of a wait acts before it. -/
theorem time_own_lt (w : σ.Wait out) : σ.time (σ.own w) < σ.wt w :=
  (Classical.choose_spec (σ.exists_own w)).1.2

/-- Every location on the qubit of a wait before it acts no later than its owner. -/
theorem time_le_time_own (w : σ.Wait out) {l : P.Loc} (hl : σ.wq w ∈ (P.op l).support)
    (h : σ.time l < σ.wt w) : σ.time l ≤ σ.time (σ.own w) :=
  (Classical.choose_spec (σ.exists_own w)).2 l hl h

/-- **Nothing acts in between**: a location on the qubit of a wait after its owner acts after
the wait. -/
theorem wt_lt_time (w : σ.Wait out) {l : P.Loc} (hl : σ.wq w ∈ (P.op l).support)
    (h : σ.time (σ.own w) < σ.time l) : σ.wt w < σ.time l := by
  refine lt_of_not_ge fun h' => ?_
  have := σ.time_le_time_own w hl (lt_of_le_of_ne h' (σ.time_ne_wt w hl))
  omega

/-- **The owner of a wait is not a measurement**, in a well-formed fragment whose output qubits
are never measured: either a location acts on the qubit of the wait later, and then its owner is
not a measurement, or the qubit is an output qubit. -/
theorem own_not_isMeas (hW : P.WellFormed)
    (hout : ∀ q ∈ out, ∀ l, q ∈ (P.op l).support → ¬ (P.op l).kind.IsMeas) (w : σ.Wait out) :
    ¬ (P.op (σ.own w)).kind.IsMeas := by
  rcases σ.alive w with ⟨l, hl, ht⟩ | hq
  · exact (mayPrecede_of_time_lt hW (σ.wq_mem_support_own w) hl
      ((σ.time_own_lt w).trans ht)).2
  · exact hout _ hq _ (σ.wq_mem_support_own w)

variable (σ out)

/-- **The wait completion** of a schedule (Gottesman, `arXiv:1310.2984v3`, l.95: a wait is a
location): the fragment with a wait at every idle slot, inserted after its owner, the waits of
one owner in the order of their time steps. -/
noncomputable abbrev wc : Frag Q := P.padAfter (σ.Wait out) σ.own σ.wq σ.wt

/-- **The schedule of the wait completion**: every location at its time step, every wait at the
time step of its idle slot. -/
def wcSched : (σ.wc out).Sched where
  time := Sum.elim σ.time σ.wt
  compat := by
    have hinr : ∀ {w : σ.Wait out} {q : Q}, q ∈ ((σ.wc out).op (.inr w)).support → q = σ.wq w :=
      fun h => (mem_support_padAfter_inr _ _ _ _).1 h
    refine P.pairwise_order_padAfter σ.own σ.wq σ.wt (List.Pairwise.imp ?_ σ.compat)
      (fun w _ _ _ => σ.time_own_lt w) fun l => List.Pairwise.imp ?_
        ((P.pairwise_waitsOf _ σ.own σ.wt l).and (P.nodup_waitsOf _ σ.own σ.wt l))
    · intro l l' h
      refine ⟨h, fun w' hw' q hl hq => ?_, fun w hw q hq hl' => ?_,
        fun w w' hw hw' q hq hq' => ?_⟩
      · obtain rfl := hinr hq
        subst hw'
        exact (h _ hl (σ.wq_mem_support_own w')).trans (σ.time_own_lt w')
      · obtain rfl := hinr hq
        subst hw
        exact σ.wt_lt_time w hl' (h _ (σ.wq_mem_support_own w) hl')
      · obtain rfl := hinr hq
        subst hw hw'
        have hl' := (hinr hq').symm ▸ σ.wq_mem_support_own w'
        exact (σ.wt_lt_time w hl' (h _ (σ.wq_mem_support_own w) hl')).trans
          (σ.time_own_lt w')
    · intro w w' h q hq hq'
      refine lt_of_le_of_ne h.1 fun he => h.2 (Subtype.ext (Prod.ext ?_ (Fin.ext he)))
      exact (hinr hq).symm.trans (hinr hq')

/-- The wait completion has the same depth. -/
theorem depth_wcSched : (σ.wcSched out).depth = σ.depth := by
  refine le_antisymm (Finset.sup_le fun x _ => ?_) (Finset.sup_le fun l _ => ?_)
  · rcases x with l | w
    · exact σ.time_lt_depth l
    · exact σ.wt_lt_depth w
  · exact (σ.wcSched out).time_lt_depth (.inl l)

/-- **The wait completion is wait complete** (Gottesman, `arXiv:1310.2984v3`, l.95): a time step
between two locations on a qubit, or after a location on an output qubit and before the depth,
is a location of the completed fragment on that qubit. -/
theorem isWaitComplete_wc : (σ.wcSched out).IsWaitComplete out := by
  intro q t hbefore hafter
  by_cases hex : ∃ l, q ∈ (P.op l).support ∧ σ.time l = t
  · obtain ⟨l, hl, rfl⟩ := hex
    exact ⟨.inl l, hl, rfl⟩
  push Not at hex
  have hb : ∃ l, q ∈ (P.op l).support ∧ σ.time l < t := by
    obtain ⟨x, hx, hxt⟩ := hbefore
    rcases x with l | w
    · exact ⟨l, hx, hxt⟩
    · rw [mem_support_padAfter_inr] at hx
      subst hx
      exact ⟨σ.own w, σ.wq_mem_support_own w, (σ.time_own_lt w).trans hxt⟩
  have ha : (∃ l, q ∈ (P.op l).support ∧ t < σ.time l) ∨ q ∈ out := by
    rcases hafter with ⟨x, hx, hxt⟩ | ⟨hq, -⟩
    · rcases x with l | w
      · exact .inl ⟨l, hx, hxt⟩
      · rw [mem_support_padAfter_inr] at hx
        subst hx
        exact (σ.alive w).imp (fun ⟨l, hl, h⟩ => ⟨l, hl, hxt.trans h⟩) id
    · exact .inr hq
  have ht : t < σ.depth := by
    rw [← σ.depth_wcSched out]
    rcases hafter with ⟨x, -, hxt⟩ | ⟨-, h⟩
    · exact hxt.trans ((σ.wcSched out).time_lt_depth x)
    · exact h
  exact ⟨.inr ⟨(q, ⟨t, ht⟩), (σ.mem_idle out).2 ⟨hb, ha, hex⟩⟩,
    (mem_support_padAfter_inr _ _ _ _).2 rfl, rfl⟩

/-- **The wait completion is well formed**, for a well-formed fragment whose output qubits are
never measured (Gottesman, Definition 10.1). -/
theorem wellFormed_wc (hW : P.WellFormed)
    (hout : ∀ q ∈ out, ∀ l, q ∈ (P.op l).support → ¬ (P.op l).kind.IsMeas) :
    (σ.wc out).WellFormed :=
  hW.padAfter σ.wt σ.wq_mem_support_own (σ.own_not_isMeas hW hout)

/-- **The waits of one owner**: if every wait owned by `l` on a qubit `q` is before the time
step of `l` plus `g q`, then `l` owns at most `∑ q, (g q - 1)` waits, the sum over the qubits of
`l`. With `Frag.card_fibre_absorb`, this bounds the fibres of `Sum.elim id σ.own`. -/
theorem card_own_eq_le (l : P.Loc) (g : Q → ℕ)
    (h : ∀ w : σ.Wait out, σ.own w = l → σ.wt w < σ.time l + g (σ.wq w)) :
    #{w : σ.Wait out | σ.own w = l} ≤ ∑ q ∈ (P.op l).support, (g q - 1) := by
  calc #{w : σ.Wait out | σ.own w = l}
      ≤ #((P.op l).support.sigma fun q => Ioo (σ.time l) (σ.time l + g q)) := by
        refine card_le_card_of_injOn (fun w => ⟨σ.wq w, σ.wt w⟩) (fun w hw => ?_)
          fun w _ w' _ he => ?_
        · rw [mem_coe, mem_filter] at hw
          rw [mem_coe, mem_sigma, mem_Ioo]
          exact ⟨hw.2 ▸ σ.wq_mem_support_own w, hw.2 ▸ σ.time_own_lt w, h w hw.2⟩
        · rw [Sigma.mk.inj_iff] at he
          exact Subtype.ext (Prod.ext he.1 (Fin.ext (eq_of_heq he.2)))
    _ = ∑ q ∈ (P.op l).support, (g q - 1) := by
        rw [card_sigma]
        refine sum_congr rfl fun q _ => ?_
        rw [Nat.card_Ioo]
        omega

end Idle

end Sched

end Frag

end FTQCLean.Tower
