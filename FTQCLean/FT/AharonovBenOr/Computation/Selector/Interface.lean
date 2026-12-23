/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Producers

/-!
# The clock and the gate menu of the selector

Raw control bits and ordinary faults as disjoint tests, the width, time and size of the interface,
and one gate menu for bank, controls and selector.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

/-!
## A single bounded menu containing the bank, stored controls and selectors
-/

def menu (G : Alphabet Q) (x : Q) : Alphabet Q where
  Symbol := G.Symbol ⊕ Option Op
  input
    | .inl g => G.input g
    | .inr (some g) => g.take
    | .inr none => side one Q
  output
    | .inl g => G.output g
    | .inr (some g) => g.give
    | .inr none => Q
  gate
    | .inl g => G.gate g
    | .inr (some g) => (alphabet x).gate g
    | .inr none => router x
  complete
    | .inl g => G.complete g
    | .inr (some g) => (alphabet x).complete g
    | .inr none => router_tp x

theorem menu_finite (G : Alphabet Q) [Finite G.Symbol] (x : Q) :
    Finite (menu G x).Symbol :=
  inferInstanceAs (Finite (G.Symbol ⊕ Option Op))

def arityBound (Q : Ports) (w : ℕ) := max w (max 5 (1 + Fintype.card Q))

theorem menu_bound (x : Q) (hg : G.Bounded w) : (menu G x).Bounded (arityBound Q w) := by
  rintro (g | (_ | g))
  · exact ⟨(hg g).1, (hg g).2.trans (le_max_left _ _)⟩
  · change 0 < arity (side one Q) Q ∧ arity (side one Q) Q ≤ _
    have hs : Fintype.card (side one Q) = 1 + Fintype.card Q := by
      change Fintype.card (Unit ⊕ Q) = _
      rw [Fintype.card_sum, Fintype.card_unit]
    unfold arity arityBound
    rw [hs]
    omega
  exact ⟨(Op.bounded g).1, (Op.bounded g).2.trans
    ((le_max_left _ _).trans (le_max_right _ _))⟩

def embed (x : Q) : {A B : Ports} → Net G J A B → Net (menu G x) J A B
  | _, _, .gate j g => Net.gate (G := menu G x) j (Sum.inl g)
  | _, _, .thenDo u v => .thenDo (embed x u) (embed x v)
  | _, _, .both u v => .both (embed x u) (embed x v)
  | _, _, .wires u i o => .wires (embed x u) i o

def storeOn (G : Alphabet Q) : {A B : Ports} → Circuit x J A B → Net (menu G x) J A B
  | _, _, .gate j g => Net.gate (G := menu G x) j (Sum.inr (some g))
  | _, _, .thenDo u v => .thenDo (storeOn G u) (storeOn G v)
  | _, _, .both u v => .both (storeOn G u) (storeOn G v)
  | _, _, .wires u i o => .wires (storeOn G u) i o

def picker (G : Alphabet Q) (x : Q) : Net (menu G x) Unit (side one Q) Q :=
  Net.gate (G := menu G x) () (Sum.inr none)

/-!
## Changing a menu preserves paths and occurrences
-/

theorem embed_full (x : Q) (u : Net G J A B) (h : J → Bool) :
    (embed x u).full ((menu G x).intact J) h = u.full (G.intact J) h := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv => rw [embed, Net.full, Net.full, hu, hv]
  | wires _ _ _ hu => rw [embed, Net.full, Net.full, hu]

theorem stored_path (G : Alphabet Q) (u : Circuit x J A B) (h : J → Bool) :
    (storeOn G u).path h = u.path h := by
  induction u with
  | gate => rfl
  | thenDo _ _ hu hv | both _ _ hu hv => rw [storeOn, Net.path, Net.path, hu, hv]
  | wires _ _ _ hu => rw [storeOn, Net.path, Net.path, hu]

structure SameClock (u : Net G J A B) (v : Net H J A B) : Prop where
  events : v.events = u.events
  ticks : v.ticks = u.ticks
  space : v.space = u.space
  timed : u.Timed → v.Timed

theorem embed_clock (x : Q) (u : Net G J A B) : SameClock u (embed x u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [embed, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

theorem stored_clock (G : Alphabet Q) (u : Circuit x J A B) : SameClock u (storeOn G u) := by
  induction u with
  | gate => exact ⟨rfl, rfl, rfl, id⟩
  | thenDo _ _ hu hv | both _ _ hu hv =>
    constructor <;> simp only [storeOn, Net.events, Net.ticks, Net.space, Net.Timed,
      hu.events, hv.events, hu.ticks, hv.ticks, hu.space, hv.space]
    have := hu.timed
    have := hv.timed
    tauto
  | wires _ _ _ hu => exact ⟨hu.events, hu.ticks, hu.space, hu.timed⟩

/-!
## One occurrence type for the supplied net and all physical controls
-/

section

variable (z : Relay x t) (S : Ports) (J : Type)

abbrev Names := J ⊕ (S × (z.names ⊕ Unit))

def left : J ↪ Names z S J := ⟨Sum.inl, Sum.inl_injective⟩

def row (i : S) : (z.names ⊕ Unit) ↪ Names z S J :=
  ⟨fun j => Sum.inr (i, j), fun _ _ he => (Prod.mk.inj (Sum.inr.inj he)).2⟩

def cell : S × z.names ↪ Names z S J :=
  ⟨fun i => Sum.inr (i.1, Sum.inl i.2), by
    rintro ⟨s, j⟩ ⟨t, k⟩ h
    obtain ⟨hs, hj⟩ := Prod.mk.inj (Sum.inr.inj h)
    exact Prod.ext hs (Sum.inl.inj hj)⟩

def tip : S × Unit ↪ Names z S J :=
  ⟨fun i => Sum.inr (i.1, Sum.inr i.2), by
    rintro ⟨s, j⟩ ⟨t, k⟩ h
    exact Prod.ext (Prod.mk.inj (Sum.inr.inj h)).1 rfl⟩

theorem row_left (F : Finset (Names z S J)) (i : S) [DecidableEq J] :
    (Stored.cut (row z S J i) F).toLeft =
      Stored.cut (label S z.names i) (Stored.cut (cell z S J) F) := by
  ext
  simp only [Stored.cut, mem_toLeft, mem_filter, mem_univ, true_and]
  rfl

theorem row_right (F : Finset (Names z S J)) (i : S) [DecidableEq J] :
    Sum.inr () ∈ Stored.cut (row z S J i) F ↔ tip z S J (i, ()) ∈ F := by
  simp only [Stored.cut, mem_filter, mem_univ, true_and]
  rfl

variable [Nonempty S]

def wireIn (G : Alphabet Q) :=
  (storeOn G (z.net S)).index (cell z S J)

def wireOut (G : Alphabet Q) :=
  (spread (picker G x) S).net.index (tip z S J)

def board (u : Net G J C (grid Q S)) :=
  junction (wireIn z S J G) ((embed x u).index (left z S J)) (wireOut z S J G)

end

/-!
## Incident flags certify both the stored control and its final use
-/

section

variable (z : Relay x t) (S : Ports) (J : Type) [DecidableEq J]
    {F : Finset (Names z S J)} {h : Names z S J → Bool}

open _root_.Classical in
def alarm (F : Finset (Names z S J)) (i : S) :=
  decide (z.alarm (Stored.cut (row z S J i) F))

theorem memory_clear (i : S) (hi : alarm z S J F i = false) :
    i ∉ z.flags S (Stored.cut (cell z S J) F) := by
  classical
  have he := (z.clear (of_decide_eq_false hi)).1
  rw [row_left] at he
  exact mt (z.flag _ _ _).mp he

theorem tip_clear (hd : Hits F h) (i : S) (hi : alarm z S J F i = false) :
    h (tip z S J (i, ())) = false := by
  classical
  exact Bool.eq_false_iff.mpr fun hj =>
    (z.clear (of_decide_eq_false hi)).2 ((row_right z S J F i).mpr (hd _ hj))

variable [Nonempty S]

theorem stored (hd : Hits F h) (G : Alphabet Q) (b : Wire S Q) :
    Signal (z.coding S b) b (alarm z S J F) ((wireIn z S J G).path h) := by
  rw [wireIn, Net.path_index, stored_path]
  have hc : Hits (Stored.cut (cell z S J) F) (h ∘ cell z S J) :=
    fun j hj => mem_filter.mpr ⟨mem_univ _, hd _ hj⟩
  intro M hm c he i hi
  exact z.delivers S b hc hm he i (memory_clear z S J i hi)

theorem switch (hd : Hits F h) (G : Alphabet Q) (b : Wire S Q) :
    Acts x b (alarm z S J F) ((wireOut z S J G).path h) := by
  rw [wireOut, Net.path_index]
  refine acts_of_bunch ?_ ((spread (picker G x) S).paths (h ∘ tip z S J))
  intro i hi
  change (picker G x).path (fun j => h (tip z S J (i, j))) ≤ _
  erw [picker, Net.path, ite_eq_right (Bool.eq_false_iff.mp (tip_clear z S J hd i hi))]
  exact le_rfl

theorem board_full (hd : Hits F h) (b : Wire S Q) (u : Net G J C (grid Q S))
    (k : J → Bool) (hc : ∀ i, k i = false → Sum.inl i ∉ F)
    (hp : ∀ i, u.struck k i = false → alarm z S J F i.2 = false) :
    (board z S J u).full ((menu G x).intact _) h ≤
      ((selected x b u).full (G.intact J) k).comap (cascade (atWords C (z.coding S b)
        (z.coding S b))) := by
  refine junction_full (stored z S J hd G b) (switch z S J hd G b) hp ?_
  rw [Net.full_index (embed x u) (left z S J) h (h ∘ left z S J) (fun _ _ => rfl),
    embed_full]
  exact Net.full_widen (fun i hi => Bool.eq_false_iff.mpr fun hj => hc i hi (hd _ hj))
    (fun _ _ _ => rfl) _

end

/-!
## One disjoint family of raw-control and ordinary alarm tests
-/

section

variable (z : Relay x t) (S : Ports) (J : Type)

def sensor (z : Relay x t) (S : Ports) (J : Type) : J ⊕ S → Ports
  | .inl _ => one
  | .inr _ => .of (z.names ⊕ Unit)

def single (j : J) : Unit ↪ Names z S J :=
  ⟨fun _ => Sum.inl j, fun _ _ _ => rfl⟩

def partition : Family (Names z S J) (J ⊕ S) where
  dom := sensor z S J
  event
    | .inl _ => Finset.Nonempty
    | .inr _ => z.alarm
  embed
    | .inl j => single z S J j
    | .inr i => row z S J i
  apart := by
    rintro (a | b) (c | d) h i j he
    · exact h (congrArg Sum.inl (Sum.inl.inj he))
    · exact Sum.inl_ne_inr he
    · exact Sum.inr_ne_inl he
    exact h (congrArg Sum.inr (Prod.mk.inj (Sum.inr.inj he)).1)

variable [DecidableEq J] [Fintype J] (F : Finset (Names z S J))

theorem ordinary_flag (j : J) :
    Sum.inl j ∈ (partition z S J).flags F ↔ Sum.inl j ∈ F := by
  classical
  rw [Family.flags, mem_filter, and_iff_right (mem_univ _)]
  change (Stored.cut (single z S J j) F).Nonempty ↔ _
  constructor
  · rintro ⟨i, hi⟩
    exact (mem_filter.mp hi).2
  exact fun h => ⟨(), mem_filter.mpr ⟨mem_univ _, h⟩⟩

theorem control_flag (i : S) :
    Sum.inr i ∈ (partition z S J).flags F ↔ alarm z S J F i = true := by
  classical
  rw [Family.flags, mem_filter, and_iff_right (mem_univ _), alarm, decide_eq_true_eq]
  rfl

omit [DecidableEq J] [Fintype J] in
theorem sensor_charge {δ : ℝ} (hz : Charge z.alarm δ (256 * δ))
    (hδ : 0 ≤ δ) (i : J ⊕ S) : Charge ((partition z S J).event i) δ (256 * δ) := by
  rcases i with _ | _
  · exact (one_charge δ).raise (by linarith)
  exact hz

end

section

variable (z : Relay x t) (S : Ports) (J : Type) [Nonempty S]

/-!
## Occupied widths and exact times across the selection interface
-/

theorem board_once (u : Net G J C (grid Q S)) (hn : u.events.Nodup) :
    (board z S J u).events.Nodup := by
  have hw := spread_once (picker G x) S (List.nodup_singleton _)
  rw [board, junction, Net.events, Net.events, Net.events, wireIn, wireOut,
    Net.events_index, Net.events_index, Net.events_index, (stored_clock _ _).events,
    (embed_clock _ _).events]
  refine List.nodup_append.mpr ⟨List.nodup_append.mpr
    ⟨(z.once_net S).map (cell z S J).injective, hn.map (left z S J).injective, ?_⟩,
    hw.map (tip z S J).injective, ?_⟩
  · intro a ha b hb he
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
    exact Sum.inr_ne_inl he
  intro a ha b hb he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  rcases List.mem_append.mp ha with ha | ha
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
    exact Sum.inl_ne_inr (Prod.mk.inj (Sum.inr.inj he)).2
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  exact Sum.inl_ne_inr he

theorem board_timed (u : Net G J C (grid Q S)) (ht : u.Timed) (he : u.ticks = t) :
    (board z S J u).Timed ∧ (board z S J u).ticks = t + 1 := by
  let r := spread (picker G x) S
  have h₁ := stored_clock G (z.net S)
  have h₂ := embed_clock x u
  constructor
  · refine ⟨⟨(Net.timed_index _ _).mpr (h₁.timed (z.timed_net S)),
      (Net.timed_index _ _).mpr (h₂.timed ht), ?_⟩,
      (Net.timed_index _ _).mpr (r.timed trivial)⟩
    rw [wireIn, Net.ticks_index, Net.ticks_index, h₁.ticks, h₂.ticks, z.clock_net, he]
  rw [board, junction, Net.ticks, Net.ticks, Net.ticks, wireIn, wireOut,
    Net.ticks_index, Net.ticks_index, Net.ticks_index, h₁.ticks, h₂.ticks,
    z.clock_net, he, max_self]
  exact congrArg (t + ·) r.time

/-!
## Bounding the full interface in terms of its physical duration
-/

theorem board_size (u : Net G J C (grid Q S)) :
    (board z S J u).events.length ≤
      u.events.length + Fintype.card S * (Stored.allowance t + 1) := by
  have hw := spread_once (picker G x) S (List.nodup_singleton _)
  have he := List.Nodup.length_le_card hw
  rw [Fintype.card_prod, Fintype.card_unit, mul_one] at he
  rw [board, junction, Net.events, Net.events, Net.events, wireIn, wireOut,
    Net.events_index, Net.events_index, Net.events_index, (stored_clock _ _).events,
    (embed_clock _ _).events, List.length_append, List.length_append, List.length_map,
    List.length_map, List.length_map, mul_add, mul_one]
  have := z.volume_net S
  omega

theorem board_space (u : Net G J C (grid Q S)) :
    (board z S J u).space ≤
      u.space + Fintype.card S * (Stored.allowance t + (1 + Fintype.card Q)) := by
  have he : (picker G x).space = 1 + Fintype.card Q := by
    change max (Fintype.card (Unit ⊕ Q)) (Fintype.card Q) = _
    rw [Fintype.card_sum, Fintype.card_unit]
    omega
  rw [board, junction, Net.space, Net.space, Net.space, wireIn, wireOut,
    Net.space_index, Net.space_index, Net.space_index, (stored_clock _ _).space,
    (embed_clock _ _).space, (spread _ _).width, he,
    mul_add (Fintype.card S) (Stored.allowance t)]
  have := z.width_net S
  omega

omit [Nonempty S] in
theorem board_pins :
    Fintype.card (side (grid z.pins S) C) ≤
      Fintype.card C + Fintype.card S * Stored.allowance t := by
  change Fintype.card ((z.pins × S) ⊕ C) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod, add_comm, mul_comm]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ z.copies) _

end

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
