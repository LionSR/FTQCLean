/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.PolynomialMachine.Preparation.Verification

/-!
# Scripts for recovery, Fourier gates and trace

Synchronized scripts for the operations on one block, their errors on physical columns, and common
names for their occurrences.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

/-!
## Errors in physical columns at the grouped boundary

An arbitrary matrix on multiple outgoing qudits in one column may
be entangling. The expansion into products at the cut uses no
assumption that replacement channels factor by site.
-/

section

open PolynomialMachine

variable [Fintype I] [DecidableEq I] {L : Layout Q X} {M : Layout Q Y}

local notation "Γi" => Ports.of I
local notation "Ωb" => words Γi Q

variable [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

namespace Layout

theorem read_insert (E : Mat Ωb Q) (R : L.ports → Γi → Mat Q Q)
    {s : Finset I} (hr : ∀ a i, i ∉ s → R a i = 1) :
    (insertErrors E R).submatrix (L.byColumn I).symm L.unpack.symm ∈ Window s (L.encoded E) := by
  rw [weave_before R E, ← readStage_mul (L := L) (M := L), read_weave]
  refine Submodule.subset_span ⟨_, ?_, rfl⟩
  intro i hi
  rw [show (fun a => R a i) = fun _ => 1 from funext (fun a => hr a i hi)]
  rw [bank, Matrix.piKron_one, read_one]

omit [Fintype X] [DecidableEq X] in
theorem leave_window {c : Coding Q Γi} {ℓ : ℕ} (hc : SiteCode c ℓ)
    {U : Space Q M.ports L.ports} {V : Act Q M.ports L.ports} (hv : V ∈ U)
    {s : Finset I} (hs : s.card ≤ ℓ)
    {T : Matrix (I → Y) X ℂ} (h : T ∈ Window s (M.encoded c.encode * readGate M L V)) :
    T.submatrix (M.byColumn I) L.unpack ∈ c.cut.sent U := by
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun N _ =>
    N.submatrix (M.byColumn I) L.unpack ∈ W) ?_ ?_ ?_ ?_ h
  · rintro _ ⟨D, hd, rfl⟩
    let F : Γi → Act Q M.ports M.ports := fun i => (D i).submatrix M.unpack M.unpack
    have he : Matrix.piKron D = readStage I M M (weave F) := by
      rw [read_weave F]
      apply congrArg Matrix.piKron
      funext i
      ext a b
      change D i a b = D i (M.unpack (M.unpack.symm a)) (M.unpack (M.unpack.symm b))
      rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    rw [he, encoded_mul, readStage_eq, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_submatrix,
      Equiv.symm_comp_self, Equiv.symm_comp_self, Matrix.submatrix_id_id,
      ← Matrix.mul_assoc]
    apply hc.sent hv
    refine weave_after _ hs F (fun i hi => ?_)
    rw [show F i = _ from congrArg (fun A : Matrix Y Y ℂ => A.submatrix M.unpack M.unpack)
      (hd i hi), Matrix.submatrix_one_equiv]
  · exact W.zero_mem
  · intro a b _ _ ha hb
    exact W.add_mem ha hb
  · intro a b _ hb
    exact W.smul_mem a hb

end Layout

end

/-!
## From a charged column budget to the recursive boundary

Every marked operation belongs to exactly one of the two repair
passes or the gate body. The second repair and the body share a
single bound on the number of new faulty columns.
-/

section

variable {S : Ports} {m : ℕ} {c : Coding Q S}
    {u : Stage G m S A B} {U : Space Q B A}

theorem Net.fired_zero_of_clear {u : Net G J A B} {h : J → Bool} (hc : u.Clear h) :
    u.fired h = 0 := by
  unfold fired
  rw [List.filter_eq_nil_iff.mpr (fun j hj => by simp [hc j hj])]
  rfl

def Carries (c : Coding Q S) (u : Stage G m S A B) (U : Space Q B A) : Prop :=
  ∀ (h : Fin m → Bool) (d : Hardware G (Fin m)) i (n : ℕ), n + u.fired h ≤ 1 →
    ∀ T ∈ columnErrors c.encode A n, blocks ((u.run h d).op i) * T ∈ c.cut.sent U

namespace Carries

theorem spread (hu : Carries c u U) (hd : u.events.Nodup)
    (h : Fin m → Bool) (ht : tally h ≤ 1) : Stage.spread c u h U := by
  intro d i
  exact hu h d i 0 (by simpa using (u.fired_le h hd).trans ht) _ (cleanBank_mem _ _ _)

theorem quiet (hu : Carries c u U) : Stage.spread c u (fun _ => false) U :=
  fun d i => hu _ d i 0 (by rw [Net.fired_false]; decide) _ (cleanBank_mem _ _ _)

theorem rectangle (hu : Carries c u U) (hc : SiteCode c 1) {y : Stage G m S A A}
    (hy : Banked c y) (hd : (y.events ++ u.events).Nodup)
    (a : Fin m → Bool) (ht : tally a ≤ 1) :
    Stage.spread c (y.thenDo u) a U := by
  intro d i
  change blocks ((u.run a d).op i.1 * (y.run a d).op i.2) * cleanBank c.encode A ∈ _
  rw [blocks_mul, Matrix.mul_assoc]
  have hh := List.nodup_append.mp hd
  rcases Net.one_window_clear y u hd a ht with he | he
  · exact hu a d i.1 0 (by simpa using (u.fired_le a hh.2.1).trans ht) _
      (hy.repair.zero he d i.2)
  exact hu a d i.1 1 (by rw [Net.fired_zero_of_clear he]) _
    (hy.columns hc hh.1 a ht d i.2)

theorem procedure (hu : Carries c u U) (hc : SiteCode c 1) {x y : Stage G m S A A}
    (hx : Repair c x) (hy : Banked c y) (hd : (y.events ++ u.events).Nodup) :
    Procedure c U (x.thenDo (y.thenDo u)) :=
  .of_repaired hx hy.repair hd hu.quiet (hu.rectangle hc hy hd)

end Carries

end

/-!
## Occurrence naming commutes with assembly of a rectangle

The two copies of a recovery circuit have disjoint event sets.
Paired banks are simultaneous. Erasure is used only to reason about
possible matrices, while the execution keeps all event names.
-/

section

variable {m : ℕ}

theorem Net.index_twice (u : Net G J A B) (f : J → H) (g : H → K) :
    (u.index f).index g = u.index (g ∘ f) := by
  induction u <;> simp_all only [Net.index, Function.comp_apply]

namespace Script

def name (u : Script G A B) (e : (tag u).keys → Fin m) :=
  (tag u).net.index e

theorem name_forget (u : Script G A B) (e : (tag u).keys → Fin m) :
    (name u e).forget = u :=
  (Net.forget_index _ _).trans (tag u).erases

theorem name_seq (u : Script G A B) (v : Script G B C)
    (e : (tag (u.thenDo v)).keys → Fin m) :
    name (u.thenDo v) e =
      (name u (fun i => e (Sum.inl i))).thenDo (name v (fun i => e (Sum.inr i))) := by
  exact congrArg₂ Net.thenDo
    (Net.index_twice (tag u).net (Sum.inl (β := (tag v).keys)) e)
    (Net.index_twice (tag v).net (Sum.inr (α := (tag u).keys)) e)

theorem name_pair (u : Script G A B) (v : Script G C D)
    (e : (tag (u.both v)).keys → Fin m) :
    name (u.both v) e =
      (name u (fun i => e (Sum.inl i))).both (name v (fun i => e (Sum.inr i))) := by
  exact congrArg₂ Net.both
    (Net.index_twice (tag u).net (Sum.inl (β := (tag v).keys)) e)
    (Net.index_twice (tag v).net (Sum.inr (α := (tag u).keys)) e)

theorem name_wire (u : Script G A B) (i : C ≃ A) (o : D ≃ B)
    (e : (tag (u.wires i o)).keys → Fin m) :
    name (u.wires i o) e = (name u e).wires i o := rfl

end Script

end

/-!
## Parallel banks and sequential installation

The statement quantifies over every numbering using distinct
physical occurrences. Those exist by tagging, with exactly one
address per occurrence and no padding operations.
-/

section

abbrev Draft (G : Alphabet Q) (S A B : Ports) := Script G (grid A S) (grid B S)

def Checks (c : Coding Q S) (U : Space Q B A) (v : Draft G S A B) : Prop :=
  ∀ {m : ℕ} (e : (Script.tag v).keys → Fin m), (Script.name v e).events.Nodup →
    Procedure c U (Script.name v e)

def RepairBank (c : Coding Q S) (u : Draft G S A A) : Prop :=
  ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m), (Script.name u e).events.Nodup →
    Banked c (Script.name u e)

def LaneBody (c : Coding Q S) (U : Space Q B A) (v : Draft G S A B) : Prop :=
  ∀ {m : ℕ} {w : Stage G m S A B}, w.forget = v → Carries c w U

def joinBank (u : Draft G S A A) (v : Draft G S B B) :
    Draft G S (side A B) (side A B) :=
  (u.both v).wires (splitGrid A B S) (splitGrid A B S)

def routeBank (i : B ≃ A) (u : Draft G S A A) : Draft G S B B :=
  u.wires (gridMove S i) (gridMove S i)

variable {c : Coding Q S} {U : Space Q B A} {u : Draft G S A A} {v : Draft G S A B}

theorem RepairBank.join {w : Draft G S B B} (hu : RepairBank c u) (hw : RepairBank c w) :
    RepairBank c (joinBank u w) := by
  intro m e hd
  change (Script.name (u.both w) e).events.Nodup at hd
  change Banked c ((Script.name (u.both w) e).wires (splitGrid A B S) (splitGrid A B S))
  rw [Script.name_pair u w e] at hd ⊢
  rw [Net.events] at hd
  have h := List.nodup_append.mp hd
  exact .pair (hu _ h.1) (hw _ h.2.1)

theorem RepairBank.route (i : B ≃ A) (hu : RepairBank c u) :
    RepairBank c (routeBank i u) := by
  intro m e hd
  exact .move i (hu e hd)

theorem LaneBody.protect (hv : LaneBody c U v) (hc : SiteCode c 1) (hu : RepairBank c u) :
    Checks c U (u.thenDo (u.thenDo v)) := by
  intro m e hd
  rw [Script.name_seq, Script.name_seq] at hd ⊢
  rw [Net.events, Net.events] at hd
  have h := List.nodup_append.mp hd
  refine Carries.procedure ?_ hc (hu _ h.1).repair
    (hu _ (List.nodup_append.mp h.2.1).1) h.2.1
  exact hv (Script.name_forget _ _)

theorem LaneBody.fresh (hv : LaneBody c U v) (ha : IsEmpty A) : Checks c U v := by
  intro m e hd
  exact Procedure.of_fresh hd ha ((hv (Script.name_forget v e)).spread hd)

theorem Checks.place (hv : Checks c U v) {m : ℕ} (h : v.events.length ≤ m) :
    Procedure c U (Script.place v h) :=
  hv _ (Script.place_once _ _)

end

/-!
## From synchronized scripts to a numbered book

Both the number of child slots and the workspace constant are taken
from the constructed circuits. Unused slots do not add occurrences
or artificially change the duration.
-/

structure ScriptBook (G : Alphabet Q) (S : Ports) (w : ℕ) where
  code : ∀ g, Draft G S (G.input g) (G.output g)
  timed : ∀ g, (code g).Timed
  ticks : ∀ g, (code g).ticks = w

namespace ScriptBook

variable {w : ℕ} (D : ScriptBook G S w) [Fintype G.Symbol]

def slots : ℕ := max 1 (univ.sup fun g => (D.code g).events.length)

def capacity : ℕ := max 1 (univ.sup fun g => (D.code g).space)

theorem slots_pos : 1 ≤ D.slots := le_max_left _ _

theorem capacity_pos : 1 ≤ D.capacity := le_max_left _ _

theorem fits (g : G.Symbol) : (D.code g).events.length ≤ D.slots :=
  (Finset.le_sup (f := fun x => (D.code x).events.length) (mem_univ g)).trans
    (le_max_right _ _)

def book : Book G S D.slots where
  recipe g := Script.place (D.code g) (D.fits g)

theorem schedule (used : ∀ g, 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g))) :
    D.book.Schedule w D.capacity where
  once g := Script.place_once _ _
  timed g := (Script.place_timed _ _).mpr (D.timed g)
  ticks g := (Script.place_ticks _ _).trans (D.ticks g)
  space g := by
    have he : (D.code g).space ≤ D.capacity :=
      (Finset.le_sup (f := fun x => (D.code x).space) (mem_univ g)).trans (le_max_right _ _)
    exact (Script.place_space (D.code g) (D.fits g)).le.trans
      (he.trans (Nat.le_mul_of_pos_left _ (used g)))

variable {D}

theorem procedures {c : Coding Q S}
    (h : ∀ g, Checks c (alphabetSpace G g) (D.code g)) :
    Procedures D.book c := fun g => Checks.place (h g) (D.fits g)

end ScriptBook

/-!
## Joining equal-duration banks and protected bodies

The common duration is paid in primitive ticks. A body receives
the same budget as the second pass, so a single bad column is
never treated as two independent boundary failures.
-/

section

structure BankPlan (G : Alphabet Q) (c : Coding Q S) (A : Ports) (t : ℕ) where
  net : Draft G S A A
  timed : net.Timed
  ticks : net.ticks = t
  repairs : RepairBank c net

structure TimedPart (G : Alphabet Q) (c : Coding Q S) (U : Space Q B A) (w : ℕ) where
  net : Draft G S A B
  timed : net.Timed
  ticks : net.ticks = w
  checks : Checks c U net

variable {c : Coding Q S} {t w : ℕ}

namespace BankPlan

def join (x : BankPlan G c A t) (y : BankPlan G c B t) : BankPlan G c (side A B) t where
  net := joinBank x.net y.net
  timed := ⟨x.timed, y.timed, x.ticks.trans y.ticks.symm⟩
  ticks := by
    change max x.net.ticks y.net.ticks = t
    rw [x.ticks, y.ticks, max_self]
  repairs := RepairBank.join x.repairs y.repairs

def route (i : B ≃ A) (x : BankPlan G c A t) : BankPlan G c B t where
  net := routeBank i x.net
  timed := x.timed
  ticks := x.ticks
  repairs := RepairBank.route i x.repairs

def guard (x : BankPlan G c A t) (hc : SiteCode c 1)
    (U : Space Q B A) (v : Draft G S A B) (ht : v.Timed) (hw : v.ticks = w)
    (h : LaneBody c U v) : TimedPart G c U (t + (t + w)) where
  net := x.net.thenDo (x.net.thenDo v)
  timed := ⟨x.timed, x.timed, ht⟩
  ticks := by rw [Net.ticks, Net.ticks, x.ticks, hw]
  checks := LaneBody.protect h hc x.repairs

end BankPlan

namespace TimedPart

def fresh (ha : IsEmpty A) (U : Space Q B A) (v : Draft G S A B)
    (ht : v.Timed) (hw : v.ticks = w) (h : LaneBody c U v) :
    TimedPart G c U w := ⟨v, ht, hw, LaneBody.fresh h ha⟩

def collect (r : ∀ g, TimedPart G c (alphabetSpace G g) w) : ScriptBook G S w where
  code g := (r g).net
  timed g := (r g).timed
  ticks g := (r g).ticks

theorem procedures [Fintype G.Symbol] (r : ∀ g, TimedPart G c (alphabetSpace G g) w) :
    Procedures (collect r).book c :=
  ScriptBook.procedures (D := collect r) fun g => (r g).checks

end TimedPart

end

/-!
## Transversal encodings on packed columns

The layout may group two or three qudits at a time. Off the marked
columns one uses the clean isometry, and all letters within each
marked column can be replaced together.
-/

section

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]
  {L : Layout Q X} {E : Mat (words (Ports.of I) Q) Q}

theorem Layout.read_gram {D : Act Q L.ports L.ports} (h : Dᴴ * D = 1) :
    (L.readGate L D)ᴴ * L.readGate L D = 1 := by
  rw [Layout.readGate, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    h, Matrix.submatrix_one_equiv]

omit [DecidableEq X] in
theorem Encodes.packed {D : Ports.of I → Act Q L.ports L.ports} {V : Act Q L.ports L.ports}
    (h : Encodes E D V) :
    Matrix.piKron (fun i : I => L.readGate L (D i)) * L.encoded E =
      L.encoded E * L.readGate L V := by
  have he : Matrix.piKron (fun i : I => L.readGate L (D i)) =
      Layout.readStage I L L (weave D) := (Layout.read_weave (L := L) (I := I) D).symm
  rw [Layout.encoded_mul, he, Layout.encoded,
    Layout.readStage_mul, h.clean]

section

open PolynomialMachine TwoBlockSumBoundary.PolynomialFrame

variable {p : ℕ} [Fact p.Prime] {n : ℕ} {H : Layout (fieldPorts p) X}
  {E : Mat (words (Ports.of I) (fieldPorts p)) (fieldPorts p)}

theorem Encodes.moves {D : Ports.of I → Act (fieldPorts p) H.ports H.ports}
    {V : Act (fieldPorts p) H.ports H.ports}
    (h : Encodes E D V) {G : Alphabet (fieldPorts p)} {P : I → Program G H H}
    (b : Program.Batch P n) (hp : ∀ i, (P i).Line (H.readGate H (D i))) :
    Moves b.program 1 (H.encoded E) (H.encoded E * H.readGate H V) := by
  rw [← Encodes.packed (L := H) h]
  exact batch_moves b (fun i => Layout.read_gram (L := H) (h.gram i)) hp _

end

end

end

/-!
## A common assignment of physical names at a trace boundary

The two circuits share all input names and every event name in
order. The first circuit has no outputs. The second retains the
same information for a proof-only comparison.
-/

section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

structure PairedScript (R : Companion G) (u : Script G A B) (v : Script G A D) : Prop where
  empty : IsEmpty B
  matchNames : ∀ {m : ℕ} (e : (Script.tag u).keys → Fin m),
    ∃ d : (Script.tag v).keys → Fin m, (Script.name u e).events = (Script.name v d).events ∧
      ∀ o : B → D, Shadow R id o (Script.name u e) (Script.name v d)

namespace PairedScript

variable {R : Companion G} {u : Script G A B} {v : Script G A D}

theorem before (h : PairedScript R u v) (w : Script G C A) :
    PairedScript R (w.thenDo u) (w.thenDo v) := by
  refine ⟨h.empty, ?_⟩
  intro m e
  obtain ⟨d, hd, hs⟩ := h.matchNames (fun i => e (Sum.inr i))
  let f : (Script.tag (w.thenDo v)).keys → Fin m := Sum.elim (fun i => e (Sum.inl i)) d
  refine ⟨f, ?_⟩
  rw [Script.name_seq w u e, Script.name_seq w v f]
  exact ⟨congrArg (fun t => (Script.name w (fun i => e (Sum.inl i))).events ++ t) hd,
    fun o => (Shadow.same _).thenDo (hs o)⟩

theorem par {w : Script G C E} {z : Script G C F} (h : PairedScript R u v)
    (k : PairedScript R w z) : PairedScript R (u.both w) (v.both z) := by
  let he : IsEmpty (side B E) := ⟨Sum.elim h.empty.false k.empty.false⟩
  refine ⟨he, ?_⟩
  intro m e
  obtain ⟨d, hd, hs⟩ := h.matchNames (fun i => e (Sum.inl i))
  obtain ⟨f, hf, ht⟩ := k.matchNames (fun i => e (Sum.inr i))
  let g : (Script.tag (v.both z)).keys → Fin m := Sum.elim d f
  refine ⟨g, ?_⟩
  rw [Script.name_pair u w e, Script.name_pair v z g]
  refine ⟨congrArg₂ List.append hd hf, ?_⟩
  intro o
  have a := (hs (fun x => (h.empty.false x).elim)).both (ht (fun x => (k.empty.false x).elim))
  have i : onBoth (id : A → A) (id : C → C) = id := by funext x; cases x <;> rfl
  rw [i, show onBoth (fun x : B => (h.empty.false x).elim : B → D)
    (fun x : E => (k.empty.false x).elim : E → F) = o from
      funext fun x => (he.false x).elim] at a
  exact a

theorem ports (h : PairedScript R u v) (i : C ≃ A) (o : E ≃ B) (p : F ≃ D) :
    PairedScript R (u.wires i o) (v.wires i p) := by
  refine ⟨⟨fun x => h.empty.false (o x)⟩, ?_⟩
  intro m e
  obtain ⟨d, hd, hs⟩ := h.matchNames e
  exact ⟨d, hd, fun _ => (hs (fun x => (h.empty.false x).elim)).wires i o i p
    (fun _ => rfl) (fun x => (h.empty.false (o x)).elim)⟩

end PairedScript

end

section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

/-!
## A paired batch at each position of a block

The assembly order is transported through the same bijection of
physical columns. No ordering of the abstract positions is required.
-/

namespace PairedScript

open Program

variable {M : Layout Q X} {N : Layout Q Y} {L : Layout Q Z} {R : Companion G}
  {u : Program G M N} {v : Program G M L} {t : ℕ}

theorem stripes (h : PairedScript R u.net v.net) (hu : u.time = t) (hv : v.time = t)
    (n : ℕ) :
    PairedScript R
      (Batch.stripes n (fun _ => u) (fun _ => hu)).program.net
      (Batch.stripes n (fun _ => v) (fun _ => hv)).program.net := by
  have base : PairedScript R
      (Batch.single (fun _ => u) (fun _ => hu)).program.net
      (Batch.single (fun _ => v) (fun _ => hv)).program.net :=
    h.ports (Wiring.only M).ports.symm (Wiring.only N).ports.symm (Wiring.only L).ports.symm
  induction n with
  | zero => exact base
  | succ n ih =>
    exact (ih.par base).ports (Wiring.append (stripe n) Unit M).ports.symm
      (Wiring.append (stripe n) Unit N).ports.symm (Wiring.append (stripe n) Unit L).ports.symm

theorem batch (h : PairedScript R u.net v.net) (hu : u.time = t) (hv : v.time = t)
    (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    PairedScript R
      (Batch.assemble (fun _ : I => u) (fun _ => hu)).program.net
      (Batch.assemble (fun _ : I => v) (fun _ => hv)).program.net := by
  let : Nonempty (Ports.of I).Carrier := inferInstanceAs (Nonempty I)
  let e := stripeOrder (Ports.of I)
  exact (stripes h hu hv _).ports (Wiring.reindex e M).ports.symm
    (Wiring.reindex e N).ports.symm (Wiring.reindex e L).ports.symm

end PairedScript

/-!
## Choosing compatible names without changing the recipes

Names are injections on actual events. A renaming preserves the
physical schedule, workspace bound and one-level procedure proofs.
-/

namespace ScriptBook

variable {w : ℕ} (D : ScriptBook G S w) [Fintype G.Symbol]

structure Naming (g : G.Symbol) where
  loc : (Script.tag (D.code g)).keys → Fin D.slots
  once : (Script.name (D.code g) loc).events.Nodup

def first (g : G.Symbol) : D.Naming g :=
  ⟨Script.slot _ (D.fits g), Script.place_once _ _⟩

def named (n : ∀ g, D.Naming g) : Book G S D.slots where
  recipe g := Script.name (D.code g) (n g).loc

theorem erases (n : ∀ g, D.Naming g) (g : G.Symbol) :
    ((D.named n).recipe g).forget = D.code g := Script.name_forget _ _

theorem named_schedule (n : ∀ g, D.Naming g)
    (used : ∀ g, 1 ≤ max (Fintype.card (G.input g)) (Fintype.card (G.output g))) :
    (D.named n).Schedule w D.capacity where
  once g := (n g).once
  timed g := by rw [← Net.forget_timed, erases]; exact D.timed g
  ticks g := by rw [← Net.forget_ticks, erases]; exact D.ticks g
  space g := by
    have he : (D.code g).space ≤ D.capacity :=
      (Finset.le_sup (f := fun x => (D.code x).space) (mem_univ g)).trans (le_max_right _ _)
    rw [← Net.forget_space, erases]
    exact he.trans (Nat.le_mul_of_pos_left _ (used g))

theorem named_procedures (n : ∀ g, D.Naming g) {c : Coding Q S}
    (h : ∀ g, Checks c (alphabetSpace G g) (D.code g)) :
    Procedures (D.named n) c := fun g => h g _ (n g).once

end ScriptBook

end

end

end FTQCLean.AharonovBenOr.LevelReduction

/-!
## Installed hardware for a charged program

A branch law on layouts descends to arbitrary Kraus histories of
the same circuit with any injective event numbering. The marked
budget includes previously damaged columns.
-/

namespace FTQCLean.AharonovBenOr.PolynomialMachine

open LevelReduction ReversibleArithmetic TwoBlockSumBoundary.PolynomialFrame

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

open LevelReduction.Layout

variable [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  {L : Layout (fieldPorts p) X} {M : Layout (fieldPorts p) Y} {m ℓ : ℕ}

local notation "Γi" => Ports.of I

variable {G : Alphabet (fieldPorts p)} {c : Coding (fieldPorts p) (Ports.of I)}
  {P : Program G (L.many I) (M.many I)}
  {V : Act (fieldPorts p) M.ports L.ports} {U : Space (fieldPorts p) M.ports L.ports}

/-- A program which carries encoded states to encoded states and keeps errors in their columns
does so for every numbering of its gates. -/
theorem Moves.carries (hc : SiteCode c ℓ) (hk : 1 ≤ ℓ) (hv : V ∈ U)
    (hp : Moves P 1 (L.encoded c.encode) (M.encoded c.encode * readGate M L V))
    {u : Stage G m Γi L.ports M.ports} (he : u.forget = P.net) :
    Carries c u U := by
  intro h d i n hn T ht
  let F := (u.run h d).op i
  have ha : P.act (u.fired h) (readStage I M L F) := by
    refine ⟨_, ?_, rfl⟩
    rw [← he]
    exact Net.run_branch h d u i
  obtain ⟨s, hs, hm⟩ := hp (by omega) ha
  let W := c.cut.sent U
  refine Submodule.span_induction (p := fun N _ => blocks F * N ∈ W) ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨t, R, ht, hr, rfl⟩
    have hm' := hm (t := t) _ ((Nat.add_le_add_right ht _).trans hn)
      (read_insert (L := L) c.encode R hr)
    rw [readStage_mul] at hm'
    have he' : (s ∪ (t : Finset I)).card ≤ ℓ :=
      (card_union_le _ _).trans ((Nat.add_le_add hs ht).trans (by omega))
    have hr' := leave_window hc hv he' hm'
    rw [Matrix.submatrix_submatrix, Equiv.symm_comp_self, Equiv.symm_comp_self,
      Matrix.submatrix_id_id] at hr'
    exact hr'
  · simp
  · intro a b _ _ ha hb
    rw [Matrix.mul_add]
    exact W.add_mem ha hb
  · intro a b _ hb
    rw [Matrix.mul_smul]
    exact W.smul_mem a hb

/-- The operators of a program on one block are those of every numbering of its gates. -/
theorem Program.act_of_run {R : Program G ((cell p).many I) ((cell p).many I)}
    {u : Stage G m Γi one one} (he : u.forget = R.net) (h : Fin m → Bool)
    (d : LevelReduction.Hardware G (Fin m)) (i : (u.run h d).Index) :
    R.act (u.fired h) (stripOne (LevelReduction.blocks ((u.run h d).op i))) := by
  have hb := Net.run_branch h d u i
  rw [he] at hb
  exact ⟨_, hb, rfl⟩

/-- An error correction on one block, for every numbering of its gates. Without faults it sends
every state to an encoded state and corrects the errors of the coding. With one fault its output on
an encoded state has errors the coding admits. -/
theorem repair_of_program {R : Program G ((cell p).many I) ((cell p).many I)}
    (clean : ∀ A, R.act 0 A → Reset c.cut c.encode A)
    (noisy : ∀ n ≤ 1, ∀ A, R.act n A → ContainsErrors c.cut A)
    {u : Stage G m Γi one one} (he : u.forget = R.net) (hd : u.events.Nodup) : Repair c u := by
  refine .of_channels hd (fun d i => ?_) fun a ha d i => ?_
  · have := Program.act_of_run he (fun _ => false) d i
    rw [Net.fired_false] at this
    exact clean _ this
  exact noisy _ ((u.fired_le a hd).trans ha) _ (Program.act_of_run he a d i)

end

end FTQCLean.AharonovBenOr.PolynomialMachine

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open LevelReduction ReversibleArithmetic PolynomialMachine RecoveryFaultSets

noncomputable section

variable {p : ℕ} [Fact p.Prime] {I J X Y Z : Type}

local notation "κ" => ZMod p
local notation "Σp" => fieldPorts p
local notation "G₁" => polynomialAlphabet p
local notation "C₁" => cell p
local notation "∅ₚ" => vacuum p
local notation "Wₚ" => registers p

variable [Fintype I] [DecidableEq I] (f : PolynomialFrame I p)

local notation "Wd" => (I → ZMod p)
local notation "Letters" => Layout.many I (cell p)
local notation "Low" => reedSolomon f.points (f.degree + 1)
local notation "High" => reedSolomon f.points (2 * f.degree + 1)

/-!
## The Fourier operation at a timed one-word boundary

This includes charged memory during auxiliary generation and during
private arithmetic, joint input damage, and arbitrary local replacements.
The same script can be installed behind two recovery passes.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {m : ℕ}

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

omit [Nonempty I] in
theorem cell_encoded {E : Mat Ωb Σp} : (cell p).encoded (I := I) E = E := by
  exact congrArg (fun R : Matrix (LevelReduction.Wire one Ωb) (LevelReduction.Wire one Σp) ℂ =>
    R.submatrix ((cell p).byColumn I).symm (cell p).unpack.symm)
    (one_bank E)

theorem cell_carries {P : LevelReduction.Program G₁ Letters Letters}
    {V : Act Σp one one} {U : Space Σp one one} (hv : V ∈ U)
    (h : Moves P 1 f.encodeWord (f.encodeWord * Layout.readGate (cell p) (cell p) V))
    {u : Stage G₁ m Γi one one} (he : u.forget = P.net) :
    Carries (f.polynomialCoding hp hk) u U := by
  refine Moves.carries (L := cell p) (M := cell p) (f.polynomial_site_code hp hk)
    hk hv (P := P) ?_ he
  change Moves P 1 ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord))
    ((cell p).encoded (I := I) (show Mat Ωb Σp from f.encodeWord) * _)
  rw [cell_encoded]
  exact h

theorem fourier_carries (c : κˣ) {u : Stage G₁ m Γi one one}
    (he : u.forget = (f.physicalFourier c).net) :
    Carries (f.polynomialCoding hp hk) u (alphabetSpace G₁ (Sum.inr (Extra.fourier c))) := by
  have hv : rotation c ∈ alphabetSpace G₁ (Sum.inr (Extra.fourier c)) :=
    Submodule.subset_span (s := Set.range (KrausFamily.single (rotation c)).op) ⟨(), rfl⟩
  refine f.cell_carries hp hk hv ?_ he
  exact f.physical_fourier_moves (f.degree_two hk) c

def fourierStage (c : κˣ) : Stage G₁ (f.physicalFourier c).size Γi one one :=
  Script.place (f.physicalFourier c).net le_rfl

theorem fourier_stage (c : κˣ) :
    let u := f.fourierStage c
    u.events.Nodup ∧ u.Timed ∧ u.ticks = (f.physicalFourier c).time ∧
      u.space = (f.physicalFourier c).space ∧
      ∀ h, tally h ≤ 1 → Stage.spread (f.polynomialCoding hp hk) u h
        (alphabetSpace G₁ (Sum.inr (Extra.fourier c))) := by
  let P := f.physicalFourier c
  have hd := Script.place_once P.net le_rfl
  exact ⟨hd, (Script.place_timed P.net le_rfl).mpr P.timed, Script.place_ticks _ _,
    Script.place_space _ _,
    (f.fourier_carries hp hk c (Script.place_forget P.net le_rfl)).spread hd⟩

end

/-!
## Physical clean reset and noisy confinement

These are different requirements. The range proof handles an
arbitrary incoming block on each clean branch. A marked branch
is only required to confine errors on a correctable input.
-/

section

open NativeReset

theorem window_sector {s : Finset I} {n : ℕ} (hs : s.card ≤ n)
    {R : Matrix Wd κ ℂ} (h : R ∈ Window s f.encodeWord) : R ∈ f.sector n := by
  refine (show Window s f.encodeWord ≤ f.sector n from ?_) h
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨D, hd, rfl⟩
  have hu := product_support (Q := fieldPorts p) (S := positionsOf I) (s := s) (R := D) hd
  exact f.site_sector (hu.mem_siteErrors hs)

variable [Nonempty I]

theorem physical_repair_reset {A} (ha : f.physicalRepair.act 0 A) : f.Resets A := by
  obtain ⟨B, D, hb, hd, rfl⟩ := LevelReduction.Program.seq_clean ha
  obtain ⟨T, R, ht, hr, rfl⟩ := LevelReduction.Program.seq_clean hb
  obtain ⟨P, F, hp, hf, rfl⟩ := LevelReduction.Program.seq_clean ht
  rw [spin_exact _ _ hf, spin_exact _ _ hd, negative_weight]
  apply f.resets_of_columns
  intro v
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    ← QuantumCircuit.UnitaryCircuit.op_adjoint]
  have hv := f.forward_invariant _ (PolynomialMachine.dit_inside Low hp v)
  exact f.inverse_encoded _ (PolynomialMachine.dit_inside High hr _)
    (dit_preserves High hr (zeroLabelCode_le f.points f.nz _) hv)

theorem repair_sector {a n A} (h : 2 * (a + n) ≤ f.degree)
    (hn : n ≤ 1) (ha : f.physicalRepair.act n A) {R}
    (hr : R ∈ f.sector a) : A * R ∈ f.sector n := by
  refine Submodule.span_induction (p := fun T _ => A * T ∈ f.sector n) ?_ ?_ ?_ ?_ hr
  · rintro _ ⟨s, e, z, hs, he, hz, rfl⟩
    obtain ⟨t, ht, hm⟩ := f.repair_moves h hn (e := e) (z := z)
      ((card_le_card he).trans hs) ((card_le_card hz).trans hs) le_rfl ha
    apply f.window_sector ht
    simpa only [union_empty] using hm _ (t := ∅) (by simp) (window_unit _ _)
  · simp
  · intro U V _ _ hu hv
    rw [Matrix.mul_add]
    exact Submodule.add_mem _ hu hv
  · intro c U _ hu
    rw [Matrix.mul_smul]
    exact Submodule.smul_mem _ _ hu

theorem physical_repair_sector (hk : 0 < f.budget) {n A}
    (hn : n ≤ 1) (ha : f.physicalRepair.act n A) {R}
    (hr : R ∈ f.sector f.budget) : A * R ∈ f.sector n := by
  have := f.room
  exact f.repair_sector (by omega) hn ha hr

theorem physical_repair_restores (hk : 0 < f.budget) {A} (ha : f.physicalRepair.act 0 A) :
    Reset f.nativeBoundary f.encodeWord A :=
  ⟨f.physical_repair_reset ha, fun _ hr =>
    f.sector_zero (f.physical_repair_sector hk (by decide) ha hr)⟩

theorem physical_repair_confines (hk : 0 < f.budget) {n A}
    (hn : n ≤ 1) (ha : f.physicalRepair.act n A) :
    ContainsErrors f.nativeBoundary A :=
  fun _ hr => f.sector_mono (hn.trans hk) (f.physical_repair_sector hk hn ha hr)

end

/-!
## A verified zero block, transversal SUM and paid discard

This is the encoder of Section 7.2. The original repeated word is
present only on the control wires of the SUM. The transfer program
has no parameter for the external value.
-/

section

local notation "ZeroC" => zeroLabelCode f.points f.nz f.degree

theorem transfer_repetition (a : κ) :
    Matrix.piKron (fun _ : I => forwardMatrix (writeSum p)) *
      besideFresh (freshState (fun _ : I => a)) (uniformColumn ZeroC) =
    besideFresh (f.encodeWord * freshState a) (freshState (fun _ : I => a)) := by
  ext x j
  rw [perm_pull]
  let u : Wd := fun i => (x i).1
  let v : Wd := fun i => (x i).2
  let g : Wd := fun _ => a
  change freshState g v j * uniformColumn ZeroC (u - v) () =
    (f.encodeWord * freshState a) u j * freshState g v ()
  rw [fresh_column]
  by_cases hv : v = g
  · rw [hv]
    simp only [freshState, Matrix.of_apply, ↓reduceIte, one_mul, mul_one]
    rfl
  simp [freshState, hv]

variable [Nonempty I]

def writeWord : LevelReduction.Program G₁ Letters Letters :=
  ((attachFresh C₁ (verified ZeroC)).seq (writeBatch I p).program).seq
    (eraseRight C₁ C₁ I)

theorem write_moves (a : κ) :
    Moves f.writeWord 1 (freshState (fun _ : I => a)) (f.encodeWord * freshState a) := by
  have h : Moves (writeBatch I p).program 1
      (besideFresh (freshState (fun _ : I => a)) (uniformColumn ZeroC))
      (besideFresh (f.encodeWord * freshState a) (freshState (fun _ : I => a))) := by
    rw [← f.transfer_repetition]
    exact writeBatch_moves _
  intro n A hn ha
  exact Moves.seq (Moves.seq (Source.live C₁ (verified_source ZeroC) _) h) erase_moves hn ha

def physicalLoader : LevelReduction.Program G₁ (Wₚ I) (Wₚ I) :=
  f.writeWord.route (Wiring.flatten Σp I) (Wiring.flatten Σp I)

theorem physicalLoader_window {T : Matrix Wd Wd ℂ} {n : ℕ} {s : Finset I}
    (h : f.physicalLoader.act n T) (hn : s.card + n ≤ 1) {x : Wd} {a : κ}
    (hx : ∀ i ∉ s, x i = a) :
    ∃ t : Finset I, t.card ≤ s.card + n ∧
      T * freshState x ∈ Window t (f.encodeWord * freshState a) := by
  obtain ⟨U, hu, rfl⟩ := LevelReduction.Program.route_act h
  obtain ⟨d, hd, he⟩ := f.write_moves a (by omega) hu
  exact ⟨d ∪ s, (card_union_le _ _).trans (by omega), he _ hn (fresh_agrees _ hx)⟩

end

/-!
## Recovery on the actual child occurrences

A numbered net and its erasure have identical histories after
forgetting occurrence names. Two such nets sharing one marked
budget give a handoff on all input states. The location law can
be arbitrarily correlated.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) {m : ℕ}

local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

variable {u : Stage (polynomialAlphabet p) m (positionsOf I) one one}

theorem installed_repair (he : u.forget = f.physicalRepair.net) (hd : u.events.Nodup) :
    Repair (f.polynomialCoding hp hk) u :=
  repair_of_program (fun _ => f.physical_repair_restores hk)
    (fun _ hn _ => f.physical_repair_confines hk hn) he hd

def repairStage : Stage G₁ f.physicalRepair.size Γi one one :=
  Script.place f.physicalRepair.net le_rfl

theorem repair_stage : f.repairStage.events.Nodup ∧ f.repairStage.Timed ∧
    f.repairStage.ticks = f.physicalRepair.time ∧
    f.repairStage.space = f.physicalRepair.space ∧
    Repair (f.polynomialCoding hp hk) f.repairStage := by
  let P := f.physicalRepair
  have hd := Script.place_once P.net le_rfl
  exact ⟨hd, (Script.place_timed P.net le_rfl).mpr P.timed, Script.place_ticks _ _,
    Script.place_space _ _, f.installed_repair hp hk (Script.place_forget P.net le_rfl) hd⟩

theorem two_repair_handoff (hk : 0 < f.budget) {a b A B}
    (ha : f.physicalRepair.act a A) (hb : f.physicalRepair.act b B) (hn : a + b ≤ 1) :
    f.Handoff b (B * A) := by
  refine f.handoff_both (a := a) (by omega)
    (fun _ h => f.physical_repair_sector hk (by omega) ha h)
    (fun _ h => f.physical_repair_sector hk (by omega) hb h) ?_
  by_cases h : a = 0
  · subst a
    exact Or.inl ⟨rfl, f.physical_repair_reset ha⟩
  have hz : b = 0 := by omega
  subst b
  exact Or.inr ⟨rfl, f.physical_repair_reset hb⟩

private theorem strip_product {X : Ports} (A B : Act X one one) :
    stripOne (A * B) = stripOne A * stripOne B := by
  unfold stripOne
  rw [Matrix.submatrix_mul_equiv]

theorem installed_handoff (hk : 0 < f.budget) {v : Stage G₁ m Γi one one}
    (hu : u.forget = f.physicalRepair.net) (hv : v.forget = f.physicalRepair.net)
    (hd : (u.thenDo v).events.Nodup)
    (h : Fin m → Bool) (hh : tally h ≤ 1) (d : LevelReduction.Hardware G₁ (Fin m))
    (i : ((u.thenDo v).run h d).Index) :
    f.Handoff (v.fired h) (stripOne
      (LevelReduction.blocks (((u.thenDo v).run h d).op i))) := by
  have ht := ((u.thenDo v).fired_le h hd).trans hh
  rw [Net.fired, Net.events, List.filter_append, List.length_append] at ht
  have hor := f.two_repair_handoff hk (Program.act_of_run hu h d i.2)
    (Program.act_of_run hv h d i.1) ht
  change f.Handoff _ (stripOne (LevelReduction.blocks ((v.run h d).op i.1 * (u.run h d).op i.2)))
  rw [blocks_mul, strip_product]
  exact hor

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
