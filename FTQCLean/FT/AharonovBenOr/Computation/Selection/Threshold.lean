/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selection.Tests

/-!
# Thresholds for a bank followed by selection

The protected preparation bank and the physical selector, their layout and resource bounds, and the
threshold for a computation chosen by a raw word.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

open PhysicalClock SupportedChannel

section

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

/-!
## Calibrate the physical gate implementation below the projected strength
-/

section

open Selector SignedClock RecordChronology

theorem small_limit {δ : ℝ} (h : 0 < δ) : ∃ n, limit n ≤ δ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one h (show (1 / 4 : ℝ) < 1 by norm_num)
  rw [div_pow, one_pow] at hn
  refine ⟨n, le_trans ?_ hn.le⟩
  exact one_div_le_one_div_of_le (by positivity) (by linarith [show 0 < (4 : ℝ) ^ n by positivity])

theorem below_limit (Y : JointBackend G H n) :
    Y.slots * Y.threshold + jointLimit n / 4 ≤ limit n := by
  have he : Y.threshold * (Y.slots + 1) = jointLimit n - 2 * (jointLimit n / 4) :=
    div_mul_cancel₀ _ (by positivity)
  have hc : jointLimit n ≤ limit n := min_le_right _ _
  linarith [Y.positive, jointLimit_pos n]

variable [DecidableEq J] [DecidableEq O] {a : Net G J B B} {D : Device Q B F}
    {y : Wire C Q} {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}
    {first last : Finset J → Prop}
    [Fintype O] [Fintype J] {u : Net G J C B}
    [Fintype I] [DecidableEq I] [DecidableEq L] [Fintype L]
    {φ : Finset J → Finset I} {U V : Finset L} {δ μ : ℝ}

theorem Trial.deploy (t : Chain m w r U) (s : Chain m w r V)
    (wire : L × Address m r → Option I) (hw : ReuseLE wire 1)
    (h : Trial u a D y f g ideal (fun E => t.coarse wire (φ E) = ∅)
      (fun E => s.coarse wire (φ E) = ∅))
    (hc : Converts φ δ (strength m w)) (hu : (u.thenDo a).Numbered)
    (hd : D.IsTP) (hi : IsProbDist ideal) (hn : limit n ≤ δ)
    (Y : JointBackend G H n) (p : Y.compiler.Schedule (u.thenDo a) true) :
    p.rows.Accurate y g ideal Y.threshold (2 * amount m w r (Fintype.card L)) ∧
    p.rows.net.LocalOutput y g ideal Y.threshold (2 * amount m w r (Fintype.card L)) := by
  have hp := jointLimit_pos n
  exact ⟨h.replay t s wire hw hc Y.calibration p hu hi (by positivity)
      (by linarith [jointLimit_le n]) Y.positive.le ((below_limit Y).trans hn),
    Y.coherent p (h.distance t s wire hw hc ((limit_pos n).le.trans hn) hu.once hd hi hn)⟩

end

section

open Selector

/-!
## Physical columns of a recursively encoded bank
-/

def raised (S : Ports) : (r : ℕ) → {A B : Ports} → (A ≃ B) →
    region S r A ≃ region S r B
  | 0, _, _, e => e
  | r + 1, _, _, e => raised S r (gridMove S e)

theorem raised_refl (S A : Ports) (r : ℕ) :
    raised S r (Equiv.refl A) = Equiv.refl _ := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (grid A S)

theorem raised_square (S : Ports) (r : ℕ) (e : A ≃ A) (f : B ≃ B) (j : A ≃ B)
    (h : ∀ i, j (e i) = f (j i)) (i : region S r A) :
    raised S r j (raised S r e i) = raised S r f (raised S r j i) := by
  induction r generalizing A B with
  | zero => exact h i
  | succ r ih =>
    exact ih (gridMove S e) (gridMove S f) (gridMove S j)
      (fun i => Prod.ext (h i.1) rfl) i

def columns (Q S : Ports) : (r : ℕ) → (A : Ports) →
    grid Q (region S r A) ≃ region S r (grid Q A)
  | 0, _ => Equiv.refl _
  | r + 1, A => (columns Q S r (grid A S)).trans
      (raised S r (A := grid Q (grid A S)) (B := grid (grid Q A) S)
        (Equiv.prodAssoc Q A S).symm)

theorem columns_select (S : Ports) (r : ℕ) (x : Q) (b : Wire A Q)
    (i : grid Q (region S r A)) :
    columns Q S r A (choice x (Entrance.repetition S r b) i) =
      raised S r (choice x b) (columns Q S r A i) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih =>
    let j : grid Q (grid A S) ≃ grid (grid Q A) S := (Equiv.prodAssoc Q A S).symm
    let y := Entrance.duplicate (S := S) b
    change raised S r j (columns Q S r (grid A S) (choice x (Entrance.repetition S r y) i)) =
      raised S r (gridMove S (choice x b)) (raised S r j (columns Q S r (grid A S) i))
    refine (congrArg (raised S r j) (ih y i)).trans ?_
    exact raised_square S r (choice x y) (gridMove S (choice x b)) j (fun _ => rfl) _

/-!
## Moving the choice across the two physical wire maps
-/

theorem compile_wires (P : Book G S m) (r : ℕ) (u : Net G J A B) (i : C ≃ A) (o : F ≃ B) :
    P.compile r (u.wires i o) = (P.compile r u).wires (raised S r i) (raised S r o) := by
  induction r generalizing J A B C F with
  | zero => rfl
  | succ r ih => exact ih (P.grow u) (gridMove S i) (gridMove S o)

theorem realign_twice (i : B ≃ B) (j : F ≃ F) (e : F ≃ B)
    (he : ∀ a, e (j a) = i (e a)) (M : Pull Q C B) :
    realign (.refl _) j (realign (.refl _) e M) =
      realign (.refl _) e (realign (.refl _) i M) := by
  have hh : j.trans e = e.trans i := Equiv.ext he
  change realign (.refl _) (j.trans e) M = realign (.refl _) (e.trans i) M
  rw [hh]

theorem realign_cancel (e : F ≃ B) (M : Pull Q C B) (N : Pull Q B A) :
    (realign (.refl _) e M).comp (realign e (.refl _) N) = M.comp N := by
  rw [← realign_comp]
  rfl

theorem route_full (u : Net G J C B) (v : Net G J B A) (i : B ≃ B) (j : F ≃ F)
    (e : F ≃ B) (he : ∀ a, e (j a) = i (e a)) (h : J → Bool) :
    (((u.wires (.refl _) e).wires (.refl _) j).thenDo (v.wires e (.refl _))).full
      (G.intact J) h ≤ ((u.wires (.refl _) i).thenDo v).full (G.intact J) h := by
  refine paired_le ?_
  rintro _ ⟨_, ⟨M, hm, rfl⟩, rfl⟩ _ ⟨N, hn, rfl⟩
  rw [realign_twice i j e he]
  change (realign (.refl _) e (realign (.refl _) i M)).comp (realign e (.refl _) N) ∈ _
  rw [realign_cancel]
  exact Net.full_seq (Net.full_wires _ _ hm) hn

end

section

open Selector Release

/-!
## The protected preparation bank and its matching continuation
-/

section

variable (P : Book G S m) (r : ℕ) (u : Net G J start (grid Q A))
    (p : Net G J (grid Q A) B)

def bankOut (B : Ports) :=
  (P.compile r (u.index (Sum.inl : J → J ⊕ B))).wires (Equiv.refl _) (columns Q S r A)

def receiving := (P.compile r (front p)).wires (columns Q S r A) (Equiv.refl _)

theorem chosen_full (x : Q) (b : Wire A Q) (h : sites m r (J ⊕ B) → Bool) :
    (chosenRun (bankOut P r u B) x (Entrance.repetition S r b) (receiving P r p)).full
      (G.intact _) h ≤ (P.compile r (front (chosenRun u x b p))).full (G.intact _) h := by
  change _ ≤ (P.compile r (((u.index (Sum.inl : J → J ⊕ B)).wires
    (.refl _) (choice x b)).thenDo (front p))).full _ _
  rw [Entrance.compile_then, compile_wires, raised_refl]
  exact route_full _ _ _ _ _ (columns_select S r x b) h

theorem prepared_pair :
    P.compile r (front (u.thenDo p)) =
      (P.compile r (u.index (Sum.inl : J → J ⊕ B))).thenDo (P.compile r (front p)) :=
  Entrance.compile_then P r _ _

theorem chosen_once (x : Q) (b : Wire A Q) :
    (chosenRun u x b p).events = (u.thenDo p).events := rfl

theorem chosen_time (x : Q) (b : Wire A Q) :
    (chosenRun u x b p).Timed ↔ (u.thenDo p).Timed := Iff.rfl

end

/-!
## The two tests of the selected word on a shared protected bank
-/

section

variable [DecidableEq J] [Fintype J] [DecidableEq (sites m r (J ⊕ B))]
    [Finite O] [DecidableEq O] [Nonempty S] [Nonempty B]
    {u : Net G J start (grid Q A)} {p : Net G J (grid Q A) B}
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    {x : Q} {b : Wire A Q}

theorem StrongTests.bank
    (h : StrongTests c v P R (front (chosenRun u x b p)) (Release.leaf J B) w r)
    (ha : (tail P R r (u.thenDo p)).body = some a)
    (y : Wire (region S r start) Q) (f : Wire B Q → O) :
    ∃ (t : Chain m w r (univ : Finset (J ⊕ B))) (U : Finset (J ⊕ B)) (s : Chain m w r U),
      Trial (chosenRun (bankOut P r u B) x (Entrance.repetition S r b) (receiving P r p))
        a (repeatedRead c v r B) y f (f ∘ R.ballot r B) ((chosenRun u x b p).expected f)
        (fun E => t.coarse (slotsWire m r (J ⊕ B)) E = ∅)
        (fun E => s.coarse (slotsWire m r (J ⊕ B)) E = ∅) := by
  obtain ⟨t, U, s, ht⟩ := h.trial ha y f
  rw [Release.expected] at ht
  refine ⟨t, U, s, ?_, ?_⟩
  · intro E he X hx
    exact ht.compare _ he X ⟨hx.tp, chosen_full P r u p x b _ hx.mem⟩
  intro E he X Y hx hy
  exact ht.read _ he X Y ⟨hx.tp, chosen_full P r u p x b _ hx.mem⟩ hy

end

end

/-!
## A single hardware implementation accepts every selected word
-/

section

open Selector SignedClock RecordChronology

variable [DecidableEq J] [Finite J] [Fintype O] [DecidableEq O] [Nonempty S]
    [DecidableEq I] [Fintype I] {U V : Finset I}
    {x : Q} {u : Net G J C (grid Q S)} {p : Net G J (grid Q S) B} {a : Net G J B B}
    {D : Device Q B F} {b : Wire S Q} {y : Wire C Q}
    {f : Wire F Q → O} {g : Wire B Q → O} {ideal : O → ℝ}

theorem Trial.connected (t : Chain m w r U) (s : Chain m w r V)
    (wire : I × Address m r → Option J) (hw : ReuseLE wire 1)
    (h : Trial (chosenRun u x b p) a D y f g ideal
      (fun E => t.coarse wire E = ∅) (fun E => s.coarse wire E = ∅))
    (hg : G.Bounded k) (hm : (original u p a).events.Nodup) (ht : (original u p a).Timed)
    (hd : D.IsTP) (hi : IsProbDist ideal)
    (hn : limit n ≤ tolerance Q k (strength m w)) (Y : JointBackend (menu G x) H n) :
    let z := memory x u.ticks u.ticks_pos
    let j := Sum.elim (z.coding S b) y
    ∀ q : Y.compiler.Schedule (finished z u p a).packed true,
      q.rows.Accurate j g ideal Y.threshold (2 * amount m w r (Fintype.card I)) ∧
      q.rows.net.LocalOutput j g ideal Y.threshold (2 * amount m w r (Fintype.card I)) := by
  let _ := Fintype.ofFinite J
  intro z j q
  obtain ⟨hu, _, _, _, _, _, hc, _⟩ := connected_input x hg u p a hm ht
  have hh := (h.selected z hg (prefix_once u p a hm)).packed
  have hφ := (hc _ (strength_pos m w) (strength_le m w)).2
  exact Trial.deploy t s wire hw hh hφ hu hd hi hn Y q

end

/-!
## Repeated input pins have a fixed originating wire
-/

section

open Selector

def origin (S : Ports) : (r : ℕ) → {A : Ports} → region S r A → A
  | 0, _, i => i
  | r + 1, A, i => (origin S r (A := grid A S) i).1

theorem repeated_origin (S : Ports) (r : ℕ) (b : Wire A Q) (i : region S r A) :
    Entrance.repetition S r b i = b (origin S r i) := by
  induction r generalizing A with
  | zero => rfl
  | succ r ih => exact ih (Entrance.duplicate b) i

def fromPin (S A : Ports) (r : ℕ) {x : Q} (z : Stored.Relay x t) :
    side (grid z.pins (region S r A)) (region S r start) → A :=
  Sum.elim (fun i => origin S r i.2)
    (fun i => ((region_empty S start r ⟨fun i => Empty.elim i⟩).false i).elim)

theorem atPins (S : Ports) (r : ℕ) {x : Q} (z : Stored.Relay x t)
    (b : Wire A Q) (y : Wire (region S r start) Q) :
    Sum.elim (z.coding _ (Entrance.repetition S r b)) y = b ∘ fromPin S A r z := by
  funext i
  rcases i with i | i
  · exact repeated_origin S r b i.2
  exact ((region_empty S start r ⟨fun i => Empty.elim i⟩).false i).elim

end

/-!
## An executed panel with real raw input and output pins
-/

/-- A fixed physical circuit. Every input pin receives an unencoded
copy from a named source port. -/
structure Panel (H : Alphabet Q) (A B : Ports) where
  pins : Ports
  outputs : Ports
  names : Ports
  rows : Rows H names pins outputs
  source : pins → A
  read : Wire outputs Q → Wire B Q

namespace Panel

variable (z : Panel H A B) [Fintype O] [DecidableEq O] (b : Wire A Q)
    (f : Wire B Q → O) (ideal : O → ℝ) (μ ε : ℝ)

def Gives : Prop :=
  z.rows.Accurate (b ∘ z.source) (f ∘ z.read) ideal μ ε ∧
  z.rows.net.LocalOutput (b ∘ z.source) (f ∘ z.read) ideal μ ε

structure Fits (inPins outPins space time size : ℕ) : Prop where
  once : z.rows.net.events.Nodup
  timed : z.rows.net.Timed
  input : Fintype.card z.pins ≤ inPins
  output : Fintype.card z.outputs ≤ outPins
  width : z.rows.net.space ≤ space
  ticks : z.rows.net.ticks ≤ time
  volume : z.rows.net.events.length ≤ size

end Panel

theorem occupied [Nonempty S] [Nonempty A] (r : ℕ) : Nonempty (region S r A).Carrier := by
  apply Fintype.card_pos_iff.mp
  rw [Entrance.region_count]
  exact Nat.mul_pos Fintype.card_pos (pow_pos Fintype.card_pos _)

theorem no_pins (S : Ports) (r : ℕ) : Fintype.card (region S r start) = 0 := by
  let _ := region_empty S start r ⟨fun i => Empty.elim i⟩
  exact Fintype.card_eq_zero

section

open Selector Release

/-!
## Count native preparation slots separately from the whole protected circuit
-/

section

variable [Nonempty S] [Nonempty B] [Fintype J] (P : Book G S m) (R : Reader G S m)
    (r : ℕ) (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}

omit [Nonempty S] [Nonempty B] [Fintype J] in
theorem bank_ticks (hs : P.Schedule d k) : (bankOut P r u B).ticks = u.ticks * d ^ r := by
  rw [bankOut, Net.ticks, hs.ticks_compile, Net.ticks_index]

theorem prepare_cost (hs : P.Schedule d k)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some a) :
    let b := original (bankOut P r u B) (receiving P r p) a
    b.events.Nodup ∧ b.Timed ∧
    b.space ≤ (u.thenDo p).space * (max k R.body.space) ^ r ∧
    b.ticks ≤ (u.thenDo p).ticks * (d + R.body.ticks) ^ r ∧
    b.events.length ≤ Fintype.card (J ⊕ B) * m ^ r := by
  let w := u.thenDo p
  let e := Terminal.root G (Release.leaf J B)
  have he := Release.paid w hn ht
  have hc := (he.compile hs R r).once
  have hτ := (he.compile hs R r).timed
  have hV := he.compile_count hs R r
  have hS := Terminal.compile_space e (front w) hs R r
  have hT := Terminal.compile_time e (front w) hs R r
  change (e.compile P R r).body = some a at ha
  have hh : (e.compile P R r).finish (P.compile r (front w)) =
      ((P.compile r (u.index (Sum.inl : J → J ⊕ B))).thenDo
        (P.compile r (front p))).thenDo a := by
    rw [Terminal.finish, ha, prepared_pair]
  rw [hh] at hc hτ hV hS hT
  have hs' : (e.finish (front w)).space = w.space := Net.space_index _ _
  have ht' : (e.finish (front w)).ticks = w.ticks := Net.ticks_index _ _
  rw [hs'] at hS
  rw [ht'] at hT
  exact ⟨hc, hτ, hS, hT, hV⟩

end

/-!
## One layout for all inputs and tests
-/

section

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r (J ⊕ B))] (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (x : Q)

def cold (P : Book G S m) (r : ℕ) (u : Net G J start (grid Q A)) (B : Ports) (x : Q) :=
  memory x (bankOut P r u B).ticks (bankOut P r u B).ticks_pos

def beforeGates (r : ℕ) [DecidableEq (sites m r (J ⊕ B))]
    (a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)) :=
  let _ := occupied (A := A) (S := S) r
  (finished (cold P r u B x) (bankOut P r u B) (receiving P r p) a).packed

def layout (Y : JointBackend (menu G x) H n)
    (q : Y.compiler.Schedule (beforeGates P u p x r a) true) : Panel H A B :=
  ⟨_, _, Ports.of _, q.rows, fromPin S A r (cold P r u B x), R.ballot r B⟩

omit [DecidableEq J] [Nonempty B] [Fintype J] in
theorem before_timed
    (hm : (original (bankOut P r u B) (receiving P r p) a).events.Nodup)
    (ht : (original (bankOut P r u B) (receiving P r p) a).Timed) :
    (beforeGates P u p x r a).Numbered ∧ (beforeGates P u p x r a).Timed := by
  let _ := occupied (S := S) (A := A) r
  have hh := finished_time (cold P r u B x) (bankOut P r u B) (receiving P r p) a ht rfl
  exact ⟨Net.packed_numbered (finished_once _ _ _ _ hm), (Net.packed_timed _).mpr hh.1⟩

end

end

end

/-!
## The output law on the actual pins of the layout
-/

section

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script K S S}
    {P : Book G S m} {R : Reader G S m}

open Selector Release

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r (J ⊕ B))] (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (x : Q)

variable [Fintype O] [DecidableEq O]

theorem layout_report (hr : RecoveryRange c v)
    (hg : G.Bounded k) (hn : SignedClock.limit n ≤ tolerance Q k (strength m w))
    (hm : (original (bankOut P r u B) (receiving P r p) a).events.Nodup)
    (ht : (original (bankOut P r u B) (receiving P r p) a).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some a)
    (Y : JointBackend (menu G x) H n)
    (q : Y.compiler.Schedule (beforeGates P u p x r a) true)
    (b : Wire A Q) (f : Wire B Q → O)
    (h : StrongTests c v P R (front (chosenRun u x b p)) (Release.leaf J B) w r) :
    (layout P R u p x Y q).Gives b f ((chosenRun u x b p).expected f) Y.threshold
      (2 * amount m w r (Fintype.card (J ⊕ B))) := by
  let _ : Nonempty Q := ⟨x⟩
  let _ := occupied (A := A) (S := S) r
  let _ := Fintype.ofEquiv ((J ⊕ B) × Address m r) (address m r (J ⊕ B)).symm
  let y : Wire (region S r start) Q := fun _ => x
  obtain ⟨t, U, s, ht'⟩ := h.bank ha y f
  have hh := ht'.connected t s _ (slots_once m r (J ⊕ B)) hg hm ht
    (hr.repeatedRead_tp r B) (Net.expected_dist _ _) hn Y q
  rw [atPins] at hh
  exact hh

end

section

variable {W : Target.SetUp Q} {c : Code Q S} {v : Script H S S}
    {P : Book G S m} {R : Reader G S m}

/-!
## Resource bounds for the layout after physical gate compilation
-/

section

open Selector Release

variable [Nonempty S] [Nonempty A] [Nonempty B] [DecidableEq J] [Fintype J]
    [DecidableEq (sites m r (J ⊕ B))] (P : Book G S m) (R : Reader G S m)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B)
    {a : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (x : Q)

def selectionCost (S : Ports) (r m d K T s W D : ℕ)
    (u : Net G J start (grid Q A)) (p : Net G J (grid Q A) B) (z : Panel H A B) :=
  let c := Fintype.card A * Fintype.card S ^ r
  let l := Stored.allowance (u.ticks * d ^ r)
  z.Fits (c * l) (Fintype.card B * Fintype.card S ^ r)
    (((u.thenDo p).space * K ^ r + c * (l + (1 + Fintype.card Q))) * W)
    (((u.thenDo p).ticks * T ^ r + 1) * D)
    ((Fintype.card (J ⊕ B) * m ^ r + c * (l + 1)) * s)

omit [DecidableEq J] in
theorem layout_cost (hs : P.Schedule d b)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed)
    (ha : (tail P R r (u.thenDo p)).body = some a)
    (Y : JointBackend (menu G x) H n)
    (q : Y.compiler.Schedule (beforeGates P u p x r a) true) :
    selectionCost S r m d (max b R.body.space) (d + R.body.ticks)
      Y.slots Y.width Y.ticks u p (layout P R u p x Y q) := by
  let _ := occupied (A := A) (S := S) r
  obtain ⟨ho, hz, hS, hT, hV⟩ := prepare_cost P R r u p hs hn ht ha
  obtain ⟨h₁, h₂⟩ := before_timed P u p x ho hz
  obtain ⟨h₃, h₄, h₅, h₆, h₇⟩ := Y.costs q h₁.once h₂
  let z := cold P r u B x
  let j := bankOut P r u B
  let l := receiving P r p
  let N := finished z j l a
  have he : j.ticks = u.ticks * d ^ r := bank_ticks P r u hs
  refine ⟨h₃, h₄, ?_, (Entrance.region_count S B r).le, ?_, ?_, ?_⟩
  · have hh : Fintype.card (side (grid z.pins (region S r A)) (region S r start)) ≤
        Fintype.card (region S r start) + Fintype.card (region S r A) *
          Stored.allowance j.ticks := board_pins z _
    refine hh.trans ?_
    rw [no_pins, zero_add, Entrance.region_count, he]
  · refine h₆.trans (Nat.mul_le_mul_right _ ((Net.packed_space N).trans_le ?_))
    have hh := finished_space (memory x j.ticks j.ticks_pos) j l a
    refine hh.trans (Nat.add_le_add hS ?_)
    rw [Entrance.region_count, he]
  · refine h₅.le.trans (Nat.mul_le_mul_right _ ((Net.packed_ticks N).trans_le ?_))
    exact (finished_time z j l a hz rfl).2.trans_le (Nat.add_le_add_right hT _)
  refine h₇.trans (Nat.mul_le_mul_right _ ((Net.packed_length N).trans_le ?_))
  have hh := finished_size (memory x j.ticks j.ticks_pos) j l a
  refine hh.trans (Nat.add_le_add hV ?_)
  rw [Entrance.region_count, he]

end

section

open Selector Target

/-!
## One calibration for all programs, words and requested precisions
-/

structure Installation (W : SetUp Q) (S : Ports) (H : Alphabet Q) where
  code : NativeCompiler W S 1
  width : ℕ
  accuracy : ℕ
  device : JointBackend (menu (alphabet W).clocked W.blank) H accuracy

def Installation.Ready [Nonempty S] (Z : Installation W S H)
    (h : Definition20 (alphabet W) W S q ℓ) :=
  StrongCompiler Z.code h Z.width ∧
  SignedClock.limit Z.accuracy ≤ tolerance Q (maxPorts W) (strength Z.code.slots Z.width)

theorem installation (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {T : SetUp Q} (hw : T.Valid) :
    let _ := h.sites
    ∃ Z : Installation W S (alphabet T), Z.Ready h := by
  let _ := h.sites
  obtain ⟨Y, w, hy⟩ := strong_compiler h hf hq
  obtain ⟨n, hn⟩ := small_limit
    (tolerance_pos Q (maxPorts W) (strength_pos Y.slots w))
  obtain ⟨B⟩ := JointBackend.exists_of_valid hw (menu_bound W.blank
    (clocked_arity h.universal)) n
  exact ⟨⟨Y, w, n, B⟩, hy, hn⟩

section

variable [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J]
    {h : Definition20 (alphabet W) W S q ℓ} {Z : Installation W S H}
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B)

/-!
## Deploy the supplied code on both sides of the physical selector
-/

def Installation.Cost (Z : Installation W S H) (r : ℕ)
    (u : Net (alphabet W).clocked J start (grid Q A))
    (p : Net (alphabet W).clocked J (grid Q A) B) (z : Panel H A B) :=
  selectionCost S r Z.code.slots Z.code.period (max Z.code.width Z.code.reader.body.space)
    (Z.code.period + Z.code.reader.body.ticks) Z.device.slots Z.device.width Z.device.ticks u p z

theorem Installation.Ready.protect (hz : Z.Ready h) (hr : 0 < r)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) :
    ∃ z : Panel H A B, Z.Cost r u p z ∧
      ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold
          (2 * amount Z.code.slots Z.width r (Fintype.card (J ⊕ B))) := by
  classical
  let P := Z.code.book
  let R := Z.code.reader
  obtain ⟨a, ha⟩ := terminal_body P R
    (Terminal.root (alphabet W).clocked (Release.leaf J B)) hr
  obtain ⟨ho, hz', _⟩ := prepare_cost P R r u p Z.code.schedule hn ht ha
  obtain ⟨h₁, h₂⟩ := before_timed P u p W.blank ho hz'
  let q := Z.device.clock _ h₂ h₁.once
  refine ⟨layout P R u p W.blank Z.device q,
    layout_cost P R u p W.blank Z.code.schedule hn ht ha Z.device q, ?_⟩
  intro b O _ _ f
  have hc := hz.1 _ _ _ (chosenRun u W.blank b p) hn ht r
  exact layout_report P R u p W.blank h.range (clocked_arity h.universal) hz.2 ho hz'
    ha Z.device q b f hc

/-!
## Select the depth from program volume and requested accuracy
-/

omit [Nonempty S] [Nonempty A] [Nonempty B] [Fintype J] in
theorem Panel.Gives.transfer {z : Panel H A B} [Fintype O] [DecidableEq O]
    {y : Wire A Q} {f : Wire B Q → O} {p p' : O → ℝ} {μ ε δ η : ℝ}
    (hh : z.Gives y f p μ ε) (hp : statDist p p' ≤ δ) (he : ε + δ ≤ η) :
    z.Gives y f p' μ η := by
  refine ⟨?_, hh.2.transfer hp he⟩
  intro Ω _ l hl d
  obtain ⟨ho, hs⟩ := hh.1 Ω l hl d
  exact ⟨ho, (statDist_triangle _ p _).trans ((add_le_add hs hp).trans he)⟩

theorem Installation.Ready.at_depth (hz : Z.Ready h)
    (hn : (u.thenDo p).events.Nodup) (ht : (u.thenDo p).Timed) {ε : ℝ} (he : 0 < ε) :
    let r := PhysicalClock.depth 1 (Fintype.card (J ⊕ B)) (precision ε)
    ∃ z : Panel H A B, Z.Cost r u p z ∧
      ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
        z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold (ε / 2) := by
  intro r
  have hr : 0 < r := Nat.succ_pos _
  obtain ⟨z, hc, hh⟩ := hz.protect u p hr hn ht
  refine ⟨z, hc, fun y O _ _ f => ?_⟩
  have hb := amount_at_depth Z.code.slots Z.width (Fintype.card (J ⊕ B)) he
  refine (hh y O f).transfer (δ := 0) ?_ (by rwa [add_zero])
  simp [statDist]

end

/-!
## A threshold for a bank followed by arbitrary native processing
-/

/-- The comparison has an input-dependent permutation between
two fixed programs. The physical circuit contains no such
input-dependent wiring. Its raw input is a list of repetitions.
No equation for a transversal control is required. -/
theorem selected_threshold (h : Definition20 (alphabet W) W S q ℓ) (hf : W.letters.Finite)
    (hq : 2 * ℓ ≤ q) {T : SetUp Q} (hw : T.Valid) :
    ∃ Z : Installation W S (alphabet T), 0 < Z.device.threshold ∧
      ∀ (A B : Ports) [Nonempty A] [Nonempty B] (J : Type) [Fintype J]
        (u : Net (alphabet W).clocked J start (grid Q A))
        (p : Net (alphabet W).clocked J (grid Q A) B),
        (u.thenDo p).events.Nodup → (u.thenDo p).Timed → ∀ ε : ℝ, 0 < ε →
          let r := PhysicalClock.depth 1 (Fintype.card (J ⊕ B)) (precision ε)
          ∃ z : Panel (alphabet T) A B, Z.Cost r u p z ∧
            ∀ (b : Wire A Q) (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O),
              z.Gives b f ((chosenRun u W.blank b p).expected f) Z.device.threshold (ε / 2) := by
  let _ := h.sites
  obtain ⟨Z, hz⟩ := installation h hf hq hw
  exact ⟨Z, Z.device.positive, fun _ _ _ _ _ _ u p hn ht _ he => hz.at_depth u p hn ht he⟩

end

end

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
