/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Native
import FTQCLean.FT.Surface.Live.Bell.Spread

/-!
# From terminal locations to data fault histories

Each adjusted history has a fixed choice of the origins of its two
incoming frames. Include all possible ways for the corresponding
locations to affect a memory, merge or destructive readout.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## Local support of a residual packet

Only the eleven occurrences at a single coordinate can cause a
nonzero terminal displacement there. Following a rotated patch back
to its source uses a fixed injection into the original coordinates.
-/

section Packet

open Memory.Extraction (Stamp)
open SurfaceDual

variable {R X : Type} {m : ℕ}

abbrev Endpoint (R : Type) (m : ℕ) := (R × Patches m) × Pulse

def whereFrom (fallback : R) (o : Origin R) : SurfaceQubit m ↪ R × Patches m :=
  match o with
  | none => ⟨fun q => (fallback, .inl q), fun _ _ h => Sum.inl.inj (Prod.mk.inj h).2⟩
  | some (i, right, b) =>
    let turnQ : SurfaceQubit m ↪ SurfaceQubit m := if b then
      ⟨trq, trq_involutive.injective⟩ else .refl _
    let toSide : SurfaceQubit m ↪ Patches m := if right then
      ⟨Sum.inr, Sum.inr_injective⟩ else ⟨Sum.inl, Sum.inl_injective⟩
    (turnQ.trans toSide).trans ⟨fun p => (i, p), fun _ _ h => (Prod.mk.inj h).2⟩

variable [DecidableEq R] [DecidableEq X]

def stampAt (s : Finset (X ⊕ Endpoint R m)) (f : Endpoint R m → Stamp)
    (i : R) (q : Patches m) (t : Pulse) :=
  if Sum.inr ((i, q), t) ∈ s then f ((i, q), t) else 0

def packets (s : Finset (X ⊕ Endpoint R m)) (f : Endpoint R m → Stamp) (i : R) :=
  packet (stampAt s f i)

variable (s : Finset (X ⊕ Endpoint R m)) (f : Endpoint R m → Stamp)

theorem present (i : R) {q : Patches m} (h : q ∈ active (packets s f i).arrive ∨
    q ∈ active (packets s f i).release) : ∃ t, Sum.inr ((i, q), t) ∈ s := by
  by_contra e
  push Not at e
  obtain ⟨a, b, c, d⟩ := packet_clear (stampAt s f i) q (fun t => ite_eq_right (e t))
  simp [packets, active, F2.mem_support, a, b, c, d] at h

def singleActive (a : Single m) := F2.support a.1 ∪ F2.support a.2

theorem previous (i : R) (o : Origin R) {q : SurfaceQubit m}
    (h : q ∈ singleActive (residualAt (packets s f) o)) :
    ∃ t, Sum.inr (whereFrom i o q, t) ∈ s := by
  rcases o with _|⟨j, right, b⟩
  · simp [singleActive, residualAt, F2.mem_support] at h
  · simp only [singleActive, mem_union, F2.mem_support] at h
    cases b <;> cases right
    · apply present s f j (q := .inl q)
      right
      simp only [active, mem_union, F2.mem_support]
      exact h
    · apply present s f j (q := .inr q)
      right
      simp only [active, mem_union, F2.mem_support]
      exact h
    · apply present s f j (q := .inl (trq q))
      right
      simp only [active, mem_union, F2.mem_support]
      exact h.symm
    · apply present s f j (q := .inr (trq q))
      right
      simp only [active, mem_union, F2.mem_support]
      exact h.symm

end Packet

/-!
## Where the live residuals can enter a decoder

For one target row and fixed origin indices, there are two routes
from each input (memory and surgery), one from the first input to
readout, and two from the current terminal. The two memory components
share one address, as do the two terminal surgery Paulis.
-/

section Routes

open LatticeSurgery.Seam.Parallel.Register.Factory Layout

variable {m : ℕ}

def memAt (i : Fin (m + 2)) : Patches m ↪ Layout.Instruction m where
  toFun q := memoryX (.inl (i, q))
  inj' _ _ h := (Prod.mk.inj (Sum.inl.inj (memoryX.injective h))).2

def seamStart : Patches m ↪ Operation m m where
  toFun q := .inl (0, entry q)
  inj' _ _ h := Sum.inl.inj (Sum.inr.inj (Sum.inl.inj ((Prod.mk.inj (Sum.inl.inj h)).2)))

def seamEnd : Patches m ↪ Operation m m where
  toFun q := .inr (Faults.terminalSlot q)
  inj' _ _ h := Sum.inl.inj (Prod.mk.inj (Sum.inl.inj (Sum.inr.inj h))).2

variable {R V : Type} (e : Layout.Instruction m ↪ V)

def mergeAt (u : Patches m ↪ Operation m m) := u.trans ((left _ _).trans e)

def startRoutes (src : SurfaceQubit m ↪ R × Patches m) (t : SurfaceQubit m ↪ Patches m) :=
  (Contact.wire src (t.trans ((memAt 0).trans e))).union
    (Contact.wire src (t.trans (mergeAt e seamStart)))

def endRoutes (i : R) :=
  (Contact.wire (fix i) ((memAt (Fin.last (m + 1))).trans e)).union
    (Contact.wire (fix i) (mergeAt e seamEnd))

structure Covers (S : Finset V) (u v : Single m) (b : Sheet m) : Prop where
  firstMem : ∀ q ∈ active (packMask u v), e (memAt 0 q) ∈ S
  firstSeam : ∀ q ∈ active (packMask u v), e (.inl (seamStart q)) ∈ S
  lastMem : ∀ q ∈ active b, e (memAt (Fin.last (m + 1)) q) ∈ S
  lastSeam : ∀ q ∈ active b, e (.inl (seamEnd q)) ∈ S
  read : ∀ q ∈ singleActive u, e (readSlot q) ∈ S

end Routes

/-!
## A fixed relation for a target and two origins

The same relation covers both types of memory failure, both
orientations of surgery and the readout test. It is constructed
without the seed, tape or Pauli labels.
-/

section Connection

open LatticeSurgery.Seam.Parallel.Register.Factory Layout

variable {m : ℕ} {R V : Type} (e : Layout.Instruction m ↪ V) (i : R) (x y : Origin R)

def routes : Contact (R × Patches m) V 7 7 :=
  (((endRoutes e i).union (startRoutes e (whereFrom i x) (left _ _))).union
    (startRoutes e (whereFrom i y) (right _ _))).union
      (Contact.wire (whereFrom i x) (readSlot.trans e))

def connections : Contact (Endpoint R m) V (7 * Fintype.card Pulse) 7 :=
  (routes e i x y).repeatSource Pulse

theorem end_route (q : Patches m) (t : Pulse) :
    (connections e i x y).toRel ((i, q), t) (e (memAt (Fin.last (m + 1)) q)) ∧
      (connections e i x y).toRel ((i, q), t) (e (.inl (seamEnd q))) :=
  ⟨.inl (.inl (.inl (.inl ⟨q, rfl, rfl⟩))), .inl (.inl (.inl (.inr ⟨q, rfl, rfl⟩)))⟩

theorem first_route (q : SurfaceQubit m) (t : Pulse) :
    (connections e i x y).toRel (whereFrom i x q, t) (e (memAt 0 (.inl q))) ∧
      (connections e i x y).toRel (whereFrom i x q, t) (e (.inl (seamStart (.inl q)))) ∧
      (connections e i x y).toRel (whereFrom i x q, t) (e (readSlot q)) :=
  ⟨.inl (.inl (.inr (.inl ⟨q, rfl, rfl⟩))), .inl (.inl (.inr (.inr ⟨q, rfl, rfl⟩))),
    .inr ⟨q, rfl, rfl⟩⟩

theorem second_route (q : SurfaceQubit m) (t : Pulse) :
    (connections e i x y).toRel (whereFrom i y q, t) (e (memAt 0 (.inr q))) ∧
      (connections e i x y).toRel (whereFrom i y q, t) (e (.inl (seamStart (.inr q)))) :=
  ⟨.inl (.inr (.inl ⟨q, rfl, rfl⟩)), .inl (.inr (.inr ⟨q, rfl, rfl⟩))⟩

end Connection

/-!
## From marked terminal sites to effective decoder slots

The accounting cover also works when the two origins coincide with
each other or the target. Distinctness of these indices plays no role.
-/

section Cover

open LatticeSurgery.Seam.Parallel.Register.Factory
open Memory.Extraction (Stamp)

variable {m : ℕ} {X R V : Type} [DecidableEq X] [DecidableEq R]
    (e : Layout.Instruction m ↪ V) (i : R) (x y : Origin R)
    (s : Finset (X ⊕ Endpoint R m)) (f : Endpoint R m → Stamp)

theorem covered {S : Finset V}
    (h : ∀ l : Endpoint R m, Sum.inr l ∈ s → ∀ v, (connections e i x y).toRel l v → v ∈ S) :
    Covers e S (residualAt (packets s f) x) (residualAt (packets s f) y)
      (packets s f i).arrive := by
  let D := packets s f
  have first (q : Patches m) (hq : q ∈ active (packMask (residualAt D x) (residualAt D y))) :
      e (memAt 0 q) ∈ S ∧ e (.inl (seamStart q)) ∈ S := by
    simp only [active, mem_union, F2.mem_support] at hq
    cases q with
    | inl q =>
      obtain ⟨t, ht⟩ := previous s f i x (q := q) (by
        simp only [singleActive, mem_union, F2.mem_support]
        exact hq)
      have eq := first_route e i x y q t
      exact ⟨h _ ht _ eq.1, h _ ht _ eq.2.1⟩
    | inr q =>
      obtain ⟨t, ht⟩ := previous s f i y (q := q) (by
        simp only [singleActive, mem_union, F2.mem_support]
        exact hq)
      have eq := second_route e i x y q t
      exact ⟨h _ ht _ eq.1, h _ ht _ eq.2⟩
  have last (q : Patches m) (hq : q ∈ active (D i).arrive) :
      e (memAt (Fin.last (m + 1)) q) ∈ S ∧ e (.inl (seamEnd q)) ∈ S := by
    obtain ⟨t, ht⟩ := present s f i (.inl hq)
    have eq := end_route e i x y q t
    exact ⟨h _ ht _ eq.1, h _ ht _ eq.2⟩
  refine ⟨fun q hq => (first q hq).1, fun q hq => (first q hq).2,
    fun q hq => (last q hq).1, fun q hq => (last q hq).2, ?_⟩
  intro q hq
  obtain ⟨t, ht⟩ := previous s f i x hq
  exact h _ ht _ (first_route e i x y q t).2.2

end Cover

/-!
## Support of the augmented surgery fault

The label on a mark can depend on the whole draw. Membership still
requires the corresponding physical data location, accounted for by
the fixed cover.
-/

section SeamBound

variable {m : ℕ} {a b : Sheet m}

theorem active_x {q : Patches m} (h : a.1 q ≠ 0) : q ∈ active a :=
  mem_union.mpr (.inl (F2.mem_support.mpr h))

theorem active_z {q : Patches m} (h : a.2 q ≠ 0) : q ∈ active a :=
  mem_union.mpr (.inr (F2.mem_support.mpr h))

theorem seam_on {S : Finset (Operation m m)} {f : Faults m m}
    (h : f.On S)
    (first : ∀ q ∈ active a, seamStart q ∈ S)
    (last : ∀ q ∈ active b, seamEnd q ∈ S) : (augmented f a b).On S := by
  refine ⟨?_, ?_, ?_⟩
  · intro i l hl
    by_cases hi : i = 0
    · subst i
      simp only [augmented, ↓reduceIte, List.mem_append] at hl
      rcases hl with k|k
      · obtain ⟨q, hq, rfl⟩ := mem_marks k
        exact first q hq
      · exact h.1 0 l k
    · exact h.1 i l (by simpa [augmented, hi] using hl)
  · intro u hu
    rcases edges_support f.extra 0 (pad b.2) u hu with k|⟨q, _, k⟩|⟨q, rfl, k⟩
    · exact h.2.1 _ k
    · exact (k rfl).elim
    · cases q with
      | inl q => exact last q (active_z k)
      | inr _ => exact (k rfl).elim
  · intro q hq
    by_cases e : f.terminal q = 0
    · have hn : b.1 q ≠ 0 := by simpa [augmented, e] using hq
      exact last q (active_x hn)
    · exact h.2.2 _ e

end SeamBound

/-!
## A decoder port for the adjusted row

Merge, memory and readout all use the same injected instruction
coordinates. The adjusted labels are still supported within the
augmented path.
-/

section Fit

open LatticeSurgery.Seam.Parallel.Register Register.Factory
open Memory.Extraction (DeviceDraw)
open Memory.Extraction.DeviceDraw (device)

variable {m : ℕ} {V Ω : Type} [DecidableEq V]

noncomputable def scanSet (e : Layout.Instruction m ↪ V) (s : Finset V) :=
  univ.filter fun l : Operation m m => e (.inl l) ∈ s

structure Fits (e : Layout.Instruction m ↪ V) (s : Finset V) (d : Device m) : Prop where
  merge : d.merge.On (scanSet e s)
  x : ∀ u ∈ d.memory.x, e (Layout.memoryX u) ∈ s
  z : ∀ u ∈ d.memory.z, e (Layout.memoryZ u) ∈ s
  read : ∀ q ∈ d.flips, e (Layout.readSlot q) ∈ s

theorem Fits.adjust {e : Layout.Instruction m ↪ V} {s : Finset V} {f : DeviceDraw m}
    {u v : Single m} {d : EndDraw m} (h : Fits e s (device f)) (k : Covers e s u v d.arrive) :
    Fits e s (adjusted f d u v) where
  merge := seam_on h.merge
    (fun q hq => mem_filter.mpr ⟨mem_univ _, k.firstSeam q hq⟩)
    (fun q hq => mem_filter.mpr ⟨mem_univ _, k.lastSeam q hq⟩)
  x l hl := by
    simp only [adjusted, account, F2.mem_support] at hl
    rcases edges_support _ _ _ l hl with t|⟨q, rfl, t⟩|⟨q, rfl, t⟩
    · exact h.x _ (F2.mem_support.mpr t)
    · exact k.firstMem q (active_x t)
    · exact k.lastMem q (active_x t)
  z l hl := by
    simp only [adjusted, account, F2.mem_support] at hl
    rcases edges_support _ _ _ l hl with t|⟨q, rfl, t⟩|⟨q, rfl, t⟩
    · exact h.z _ (F2.mem_support.mpr t)
    · exact k.firstMem q (active_z t)
    · exact k.lastMem q (active_z t)
  read q hq := by
    by_cases hq' : q ∈ (device f).flips
    · exact h.read _ hq'
    · apply k.read
      apply mem_union.mpr
      left
      apply F2.mem_support.mpr
      simpa [adjusted, observed, readMask, F2.mem_support, F2.indicator, hq'] using hq

omit [DecidableEq V] in
theorem fits_map {A : Type} {s : Finset A} {t : Finset V} {e : A ↪ V}
    (h : ∀ i ∈ s, e i ∈ t) : s.map e ⊆ t := by
  intro j hj
  obtain ⟨i, hi, rfl⟩ := mem_map.mp hj
  exact h i hi

noncomputable def fitted (e : Layout.Instruction m ↪ V) (path : Ω → Finset V)
    (d : Ω → Device m) (h : ∀ ω, Fits e (path ω) (d ω)) : Port path m where
  scan := (Layout.left _ _).trans e
  loc ω := scanSet e (path ω)
  fits _ := fits_map fun _ hl => (mem_filter.mp hl).2
  merge ω := (d ω).merge
  onPath ω := (h ω).merge
  x := Layout.memoryX.trans e
  z := Layout.memoryZ.trans e
  mem ω := (d ω).memory
  fitsX ω := fits_map (h ω).x
  fitsZ ω := fits_map (h ω).z
  read := Layout.readSlot.trans e
  flips ω := (d ω).flips
  fitsRead ω := fits_map (h ω).read

end Fit

/-!
## The physical row supplies the base of the cover

The data come from the original instruction port, with no additional
freedom to choose effective fault values. The extra coordinates are
used only for the incoming and terminal masks.
-/

section Port

open LatticeSurgery.Seam.Parallel.Register Register.Factory

variable {m : ℕ} {Ω V : Type}

theorem on_enlarge {f : Faults m m} {s t : Finset (Operation m m)}
    (h : f.On s) (e : s ⊆ t) : f.On t :=
  ⟨fun i a ha => e (h.1 i a ha), fun u hu => e (h.2.1 u hu),
    fun q hq => e (h.2.2 q hq)⟩

variable [DecidableEq V]

theorem port_fits {path : Ω → Finset V} (c : Port path m)
    (e : Layout.Instruction m ↪ V)
    (sc : c.scan = (Layout.left _ _).trans e) (xx : c.x = Layout.memoryX.trans e)
    (zz : c.z = Layout.memoryZ.trans e) (rr : c.read = Layout.readSlot.trans e)
    {ω : Ω} {s : Finset V} (sub : path ω ⊆ s) : Fits e s (hardware c ω) where
  merge := on_enlarge (c.onPath ω) (by
    intro l hl
    refine mem_filter.mpr ⟨mem_univ _, sub (c.fits ω ?_)⟩
    rw [sc]
    exact mem_map.mpr ⟨l, hl, rfl⟩)
  x u hu := sub (c.fitsX ω (mem_map.mpr ⟨u, hu, by rw [xx]; rfl⟩))
  z u hu := sub (c.fitsZ ω (mem_map.mpr ⟨u, hu, by rw [zz]; rfl⟩))
  read q hq := sub (c.fitsRead ω (mem_map.mpr ⟨q, hq, by rw [rr]; rfl⟩))

end Port

end LatticeSurgery.Seam.Parallel.Bell
