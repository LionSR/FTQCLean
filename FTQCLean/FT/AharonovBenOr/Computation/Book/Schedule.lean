/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.Procedures

/-!
# Scheduled substitution books with waits and discards

Substitution of timed procedures over a common alphabet, disjoint slots for the replacements, and
the pair of books that retain or discard a symbol on the same clock.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

/-!
## Extending each legal operation to any longer duration
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

structure Tile (G : Alphabet Q) (c : Code Q S) (k : ℕ) (Y : Space Q B A)
    (radius : ℕ := k) where
  duration : ℕ
  make : ℕ → Script G (grid A S) (grid B S)
  timed : ∀ t, (make t).Timed
  ticks : ∀ t, (make t).ticks = duration + t
  protects : ∀ t, Protects c k Y (make t) radius

def Tile.after [Nonempty S] [Nonempty B] {c : Code Q S}
    {u : Script G.clocked (grid A S) (grid B S)} {Y : Space Q B A}
    (ht : u.Timed)
    (h : ∀ {n}, n ≤ k → ∀ {M}, Branch u n M → blocks M ∈ rectangleSpace c k n Y) :
    Tile G.clocked c k Y :=
  ⟨u.ticks, padOutput u, pad_output_timed ht, trailing_ticks u, protects_trailing h⟩

variable {W : Target.SetUp Q}

open Target

namespace Definition20

variable (h : Definition20 (alphabet W) W S q ℓ)

include h in
theorem sites : Nonempty S := Fintype.card_pos_iff.mp
  (lt_of_le_of_lt (Nat.zero_le _) h.margin)

local instance tileOne : Nonempty one.Carrier := ⟨()⟩

def discardTile (hk : k ≤ q) :
    Tile (alphabet W).clocked h.code k (Submodule.span ℂ (Set.range (traceWord Q one).op)) := by
  let _ := h.sites
  let _ := h.universal.alphabet_size
  let u := discardLine W S
  refine ⟨u.ticks, padInput u, leading_timed (discard_timed W S), leading_ticks u, ?_⟩
  intro t n _ M _
  exact through_discard h.corrects h.range hk (blocks M)

end Definition20

end

/-!
## A common time and disjoint physical slots for all replacements
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

def Recipes (G : Alphabet Q) (c : Code Q S) (k : ℕ) (radius : ℕ := k) :=
  ∀ g, Tile G c k (alphabetSpace G g) radius

structure Layout (G : Alphabet Q) (c : Code Q S) (k : ℕ) (radius : ℕ := k) where
  script : ∀ g, Script G (grid (G.input g) S) (grid (G.output g) S)
  time : ℕ
  count : ℕ
  width : ℕ
  timed : ∀ g, (script g).Timed
  ticks : ∀ g, (script g).ticks = time
  size : ∀ g, (script g).events.length ≤ count
  space : ∀ g, (script g).space ≤ width
  protects : ∀ g, Protects c k (alphabetSpace G g) (script g) radius

variable {c : Code Q S}

def Recipes.layout [Finite G.Symbol] (v : Recipes G c k ρ) : Layout G c k ρ := by
  let _ := Fintype.ofFinite G.Symbol
  let w := univ.sup (fun g => (v g).duration)
  let t := fun g => w - (v g).duration
  let u := fun g => (v g).make (t g)
  refine ⟨u, w, univ.sup (fun g => (u g).events.length), univ.sup (fun g => (u g).space),
    fun g => (v g).timed (t g), ?_, ?_, ?_, fun g => (v g).protects (t g)⟩
  · intro g
    have h : (v g).duration ≤ w := le_sup (f := fun j => (v j).duration) (mem_univ g)
    exact ((v g).ticks (t g)).trans (Nat.add_sub_of_le h)
  · exact fun g => le_sup (f := fun i => (u i).events.length) (mem_univ g)
  exact fun g => le_sup (f := fun i => (u i).space) (mem_univ g)

theorem Protects.place {Y : Space Q B A} {u : Script G (grid A S) (grid B S)}
    (h : Protects c k Y u ρ) (he : u.events.length ≤ m)
    (a : Fin m → Bool) (ha : tally a ≤ k) :
    grouping ((Script.place u he).path a) ≤ (cut c ρ).through (Clean A) (Clean B) Y := by
  rintro _ ⟨M, hm, rfl⟩
  rw [Net.path_eq_span_histories _ _ (Script.place_once _ _)] at hm
  let V := (cut c ρ).through (Clean A) (Clean B) Y
  refine Submodule.span_induction (p := fun m _ => blocks m ∈ V) ?_ V.zero_mem
    (fun _ _ _ _ => V.add_mem) (fun z _ _ => V.smul_mem z) hm
  rintro _ ⟨d, i, rfl⟩
  obtain ⟨n, hn, ht⟩ := Script.place_branch u he a d i
  exact h (hn.trans ha) ht

end

/-!
## The full installed alphabet, including both kinds of waits and the channel gates
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

theorem single_op_mem (M : Act Q B A) :
    M ∈ Submodule.span ℂ (Set.range (KrausFamily.single M).op) :=
  Submodule.subset_span ⟨(), rfl⟩

theorem clockedFinite {W : Target.SetUp Q} (h : W.letters.Finite) :
    Finite (Target.alphabet W).clocked.Symbol := by
  let _ := h.fintype
  let f : Target.Instruction W → W.letters ⊕ Fin 3
    | .apply u => .inl u
    | .wait => .inr 0
    | .fresh => .inr 1
    | .discard => .inr 2
  let _ : Finite (Target.Instruction W) := Finite.of_injective f (by
    intro u v he
    cases u <;> cases v <;> simp_all [f])
  exact inferInstanceAs (Finite (Option (Target.Instruction W)))

variable {W : Target.SetUp Q}

open Target

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)

local instance instructionsOne : Nonempty one.Carrier := ⟨()⟩

def reserve {Y : Space Q B A} (v : Tile G h.code k Y) : Tile G h.code k Y where
  duration := v.duration + 1
  make t := v.make (t + 1)
  timed t := v.timed _
  ticks t := by rw [v.ticks]; omega
  protects t := v.protects _

def waitTile (hq : 2 * k ≤ q) :
    Tile (alphabet W).clocked h.code k
      (Submodule.span ℂ (Set.range (Alphabet.idle Q).op)) := by
  let _ := h.sites
  refine h.reserve (Tile.after (h.memory_timed k) ?_)
  intro n hn M hm
  exact h.memory_step hq (single_op_mem (1 : Act Q one one)) hn hm

def tiles (hq : 2 * k ≤ q) (g : (alphabet W).clocked.Symbol) :
    Tile (alphabet W).clocked h.code k (alphabetSpace (alphabet W).clocked g) := by
  let _ := h.sites
  let _ := h.universal.fan_in
  rcases g with _ | (u | _ | _ | _)
  · exact h.waitTile hq
  · change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single u.val.val).op))
    refine Tile.after (B := W.arity) (A := W.arity) (h.guarded_timed k u) ?_
    intro n hn M hm
    exact h.active_step u hq (single_op_mem u.val.val) hn hm
  · exact h.waitTile hq
  · let x := loadWord (A := one) (Q := Q) (fun _ => W.blank)
    change Tile _ _ _ (Submodule.span ℂ (Set.range (KrausFamily.single x).op))
    refine Tile.after (B := one) (A := start) h.blank_timed ?_
    intro n hn M hm
    exact h.blank_step hn (by omega) (single_op_mem x) hm
  exact h.discardTile (by omega)

end Definition20

end

/-!
## A scheduled substitution book on the same physical alphabet
-/

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {c : Code Q S}

namespace Layout

variable (v : Layout G c k ρ) (h : v.count ≤ m)

def book : Book G S m := ⟨fun g => Script.place (v.script g) ((v.size g).trans h)⟩

theorem localRule : (v.book h).LocalRule (cut c ρ) k :=
  fun g a ha =>
    Protects.place (u := v.script g) (v.protects g) ((v.size g).trans h) a ha

theorem schedule (hp : ∀ g, 0 < max (Fintype.card (G.input g)) (Fintype.card (G.output g))) :
    (v.book h).Schedule v.time v.width where
  once _ := Script.place_once _ _
  timed g := (Script.place_timed _ _).mpr (v.timed g)
  ticks g := (Script.place_ticks _ _).trans (v.ticks g)
  space g := (Script.place_space _ _).le.trans
    ((v.space g).trans (Nat.le_mul_of_pos_left _ (hp g)))

end Layout

variable {W : Target.SetUp Q}

open Target

namespace Definition20

theorem ports (h : Definition20 (alphabet W) W S q ℓ) (g : (alphabet W).clocked.Symbol) :
    0 < max (Fintype.card ((alphabet W).clocked.input g))
      (Fintype.card ((alphabet W).clocked.output g)) := by
  rcases g with _ | (_ | _ | _ | _)
  · exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_left _ _)
  · let _ := h.universal.fan_in
    exact lt_of_lt_of_le (Fintype.card_pos (α := W.arity)) (le_max_left _ _)
  · exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_left _ _)
  · exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_right _ _)
  exact lt_of_lt_of_le (show 0 < Fintype.card one by decide) (le_max_left _ _)

variable (h : Definition20 (alphabet W) W S q 1)

def layout (hf : W.letters.Finite) (hq : 2 * k ≤ q) :
    Layout (alphabet W).clocked h.code k :=
  let _ := clockedFinite hf
  Recipes.layout (h.tiles hq)

end Definition20

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

/-!
## The wait that retains a discarded symbol has exactly the same address
-/

section

open Target

variable {W : SetUp Q}

def releaseSymbol (W : SetUp Q) : (alphabet W).clocked.Symbol := some Instruction.discard

def emptyMap : start → one := Empty.elim

inductive ReleasePair (W : SetUp Q) :
    ∀ g e : (alphabet W).clocked.Symbol,
      (((alphabet W).clocked.input g) → ((alphabet W).clocked.input e)) →
      (((alphabet W).clocked.output g) → ((alphabet W).clocked.output e)) → Prop
  | discard : ReleasePair W (releaseSymbol W) none id emptyMap

def counterpart (W : SetUp Q) : Companion (alphabet W).clocked where
  paired := ReleasePair W
  empty := by
    intro g f i o h
    cases h
    exact ⟨fun x => Empty.elim x⟩

theorem source_completed (u : Net (alphabet W).clocked J A B) : Completed (counterpart W) u := by
  classical
  apply Completed.of_symbols _ u
  intro j g
  let idle : Net (alphabet W).clocked J one one := Net.gate (G := (alphabet W).clocked) j none
  have hi : idle.Simple := single_line (1 : Act Q one one)
  by_cases he : g = releaseSymbol W
  · subst g
    refine ⟨one, .wires idle (Equiv.refl _) (hideAll one), hi, ?_, idle, hi⟩
    have ht : Shadow (counterpart W) id emptyMap
        (Net.gate (G := (alphabet W).clocked) j (releaseSymbol W)) idle :=
      Shadow.sink (R := counterpart W) j (ReleasePair.discard (W := W))
    exact ht.reroute _ _ (fun _ => rfl) (fun x => Empty.elim x)
  have hs : (Net.gate (G := (alphabet W).clocked) j g).Simple := by
    rcases g with _ | (x | _ | _ | _)
    · exact hi
    · exact single_line x.val.val
    · exact hi
    · exact single_line (loadWord (A := one) (Q := Q) (fun _ => W.blank))
    exact False.elim (he rfl)
  exact Spare.simple hs (Net.gate (G := (alphabet W).clocked) j (some Instruction.fresh))
    (single_line (loadWord (A := one) (Q := Q) (fun _ => W.blank))) idle hi

end

/-!
## Identifying the final physical wait on every output wire
-/

section

def WaitTail : {A B : Ports} → Net G.clocked J A B → Prop
  | _, _, .gate _ g => g = none
  | _, _, .thenDo _ v => WaitTail v
  | _, _, .both u v => WaitTail u ∧ WaitTail v
  | _, _, .wires u _ _ => WaitTail u

theorem tail_index (v : Net G.clocked J A B) (f : J → I) :
    WaitTail (v.index f) ↔ WaitTail v := by
  induction v with
  | gate => rfl
  | thenDo _ _ _ h => exact h
  | both _ _ a b => exact and_congr a b
  | wires _ _ _ h => exact h

variable {u : Script G.clocked S S}

theorem tail_place {v : Script G.clocked A B} (hn : v.events.length ≤ m) :
    WaitTail (Script.place v hn) ↔ WaitTail v := by
  have he : WaitTail (Script.place v hn).forget ↔ WaitTail (Script.place v hn) :=
    tail_index _ _
  rw [Script.place_forget] at he
  exact he.symm

theorem tail_panel {v : Net G.clocked (Fin m) S S} (h : WaitTail v)
    (t : ℕ) (tag : stripe t → Fin m → J) : WaitTail (Panel.stripes v t tag).net := by
  induction t with
  | zero => exact (tail_index _ _).mpr h
  | succ t ih => exact ⟨ih _, (tail_index _ _).mpr h⟩

theorem tail_parallel (h : WaitTail u) (A : Ports) [Nonempty A] :
    WaitTail (parallelRecovery u A) :=
  tail_panel ((tail_place le_rfl).mpr h) (Fintype.card A - 1)
    (fun _ _ => ())

theorem tail_delay (G : Alphabet Q) (S : Ports) [Nonempty S] (t : ℕ) :
    WaitTail (passes (delayBlock G S) t) := by
  have h : WaitTail (delayBlock G S) :=
    tail_parallel (u := delaySymbol G) rfl S
  cases t <;> exact h

end

section

open Target

variable {W : SetUp Q}

/-!
## Replacing the last waits with partial traces on the same clock and ledger
-/

structure Released (u : Net (alphabet W).clocked J A B) where
  endPorts : Ports
  empty : IsEmpty endPorts
  net : Net (alphabet W).clocked J A endPorts
  events : net.events = u.events
  ticks : net.ticks = u.ticks
  space : net.space ≤ u.space
  timed : u.Timed → net.Timed
  shadow : ∀ o : endPorts → B, Shadow (counterpart W) id o net u

namespace Released

def leaf (W : SetUp Q) (j : J) : Released (Net.gate (G := (alphabet W).clocked) j none) where
  endPorts := start
  empty := ⟨fun x => Empty.elim x⟩
  net := Net.gate (G := (alphabet W).clocked) j (releaseSymbol W)
  events := rfl
  ticks := rfl
  space := by
    change max (Fintype.card one) (Fintype.card start) ≤ max (Fintype.card one) (Fintype.card one)
    decide
  timed _ := trivial
  shadow o := by
    rw [show o = emptyMap from funext fun x => Empty.elim x]
    exact Shadow.sink (R := counterpart W) j (ReleasePair.discard (W := W))

variable {u : Net (alphabet W).clocked J A B} {v : Net (alphabet W).clocked J X Y}

def before (d : Released u) (w : Net (alphabet W).clocked J X A) : Released (w.thenDo u) where
  endPorts := d.endPorts
  empty := d.empty
  net := w.thenDo d.net
  events := congrArg (w.events ++ ·) d.events
  ticks := congrArg (w.ticks + ·) d.ticks
  space := max_le_max le_rfl d.space
  timed h := ⟨h.1, d.timed h.2⟩
  shadow o := (Shadow.same _).thenDo (d.shadow o)

def routed (d : Released u) (i : X ≃ A) (o : Y ≃ B) : Released (u.wires i o) where
  endPorts := d.endPorts
  empty := d.empty
  net := d.net.wires i (Equiv.refl d.endPorts)
  events := d.events
  ticks := d.ticks
  space := d.space
  timed := d.timed
  shadow f := (d.shadow (o ∘ f)).wires i (Equiv.refl d.endPorts) i o (fun _ => rfl) (fun _ => rfl)

end Released

namespace Released

/-!
## Termination at disjoint output ports after arbitrary interleavings
-/

section

variable {u : Net (alphabet W).clocked J A B} {v : Net (alphabet W).clocked J X Y}

def pair (d : Released u) (e : Released v) : Released (u.both v) where
  endPorts := side d.endPorts e.endPorts
  empty := ⟨Sum.elim d.empty.false e.empty.false⟩
  net := d.net.both e.net
  events := congrArg₂ List.append d.events e.events
  ticks := congrArg₂ max d.ticks e.ticks
  space := Nat.add_le_add d.space e.space
  timed h := ⟨d.timed h.1, e.timed h.2.1, d.ticks.trans (h.2.2.trans e.ticks.symm)⟩
  shadow f := by
    let a : d.endPorts → B := fun i => (d.empty.false i).elim
    let b : e.endPorts → Y := fun i => (e.empty.false i).elim
    have h := (d.shadow a).both (e.shadow b)
    have he : onBoth (id : A → A) (id : X → X) = id := by funext x; cases x <;> rfl
    have ho : onBoth a b = f := by
      funext x
      rcases x with x | y
      · exact (d.empty.false x).elim
      exact (e.empty.false y).elim
    rwa [he, ho] at h

theorem exists_of_tail (h : WaitTail u) : Nonempty (Released u) := by
  induction u with
  | gate j g =>
    change g = none at h
    subst g
    exact ⟨leaf W j⟩
  | thenDo u _ _ ih => exact ⟨(Classical.choice (ih h)).before u⟩
  | both _ _ a b => exact ⟨(Classical.choice (a h.1)).pair (Classical.choice (b h.2))⟩
  | wires _ i o ih => exact ⟨(Classical.choice (ih h)).routed i o⟩

end

/-!
## One physical book whose discard and retained versions have the same working period
-/

section

variable {P : Book (alphabet W).clocked S m} (d : Released (P.recipe none))

def outgoing : grid start S ≃ d.endPorts :=
  ⟨fun x => Empty.elim x.1, fun y => (d.empty.false y).elim,
    fun x => Empty.elim x.1, fun y => (d.empty.false y).elim⟩

def book : Book (alphabet W).clocked S m where
  recipe g := by
    rcases g with _ | (x | _ | _ | _)
    · exact (P.recipe none).wires (Equiv.refl _) (Equiv.refl _)
    · exact P.recipe (some (Instruction.apply x))
    · exact P.recipe (some Instruction.wait)
    · exact P.recipe (some Instruction.fresh)
    exact d.net.wires (Equiv.refl _) d.outgoing

theorem aligned : d.book.Aligned (counterpart W) := by
  intro g f i o h
  change ReleasePair W g f i o at h
  cases h
  exact (d.shadow fun x => (d.empty.false x).elim).wires (Equiv.refl _) d.outgoing
    (Equiv.refl _) (Equiv.refl _) (fun _ => rfl) (fun x => Empty.elim x.1)

theorem schedule (hp : P.Schedule w b) : d.book.Schedule w b where
  once g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.once none
    · exact hp.once (some (Instruction.apply x))
    · exact hp.once (some Instruction.wait)
    · exact hp.once (some Instruction.fresh)
    change d.net.events.Nodup
    rw [d.events]
    exact hp.once none
  timed g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.timed none
    · exact hp.timed (some (Instruction.apply x))
    · exact hp.timed (some Instruction.wait)
    · exact hp.timed (some Instruction.fresh)
    exact d.timed (hp.timed none)
  ticks g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.ticks none
    · exact hp.ticks (some (Instruction.apply x))
    · exact hp.ticks (some Instruction.wait)
    · exact hp.ticks (some Instruction.fresh)
    exact d.ticks.trans (hp.ticks none)
  space g := by
    rcases g with _ | (x | _ | _ | _)
    · exact hp.space none
    · exact hp.space (some (Instruction.apply x))
    · exact hp.space (some Instruction.wait)
    · exact hp.space (some Instruction.fresh)
    have he : max (Fintype.card one) (Fintype.card one) =
        max (Fintype.card one) (Fintype.card start) := by decide
    change d.net.space ≤ max (Fintype.card one) (Fintype.card start) * b
    rw [← he]
    exact d.space.trans (hp.space none)

end

end Released

end

end

section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder
open Target

/-!
## Preserving local reduction at every retained and discarded port
-/

section

variable {W : SetUp Q}

namespace Released

variable {P : Book (alphabet W).clocked S m} (d : Released (P.recipe none))

theorem rule [Nonempty Q] {c : Code Q S} {u : Script G S S}
    (hp : P.LocalRule (cut c ρ) k) (hc : Corrects c q u)
    (hr : RecoveryRange c u) (hk : ρ ≤ q) :
    d.book.LocalRule (cut c ρ) k := by
  intro g a ha
  rcases g with _ | (x | _ | _ | _)
  · rintro _ ⟨M, hm, rfl⟩
    change M ∈ ((P.recipe none).wires (Equiv.refl _) (Equiv.refl _)).path a at hm
    rw [Net.path] at hm
    obtain ⟨N, hn, rfl⟩ := hm
    exact hp none a ha (blocks_mem hn)
  · exact hp (some (Instruction.apply x)) a ha
  · exact hp (some Instruction.wait) a ha
  · exact hp (some Instruction.fresh) a ha
  exact fun M _ => through_discard hc hr hk M

end Released

namespace Definition20

variable (h : Definition20 (alphabet W) W S q 1)

variable (hf : W.letters.Finite) (hq : 2 * k ≤ q)

local instance retainedOne : Nonempty one.Carrier := ⟨()⟩

theorem wait_tail (t : ℕ) : WaitTail ((h.tiles hq none).make t) := by
  let _ := h.sites
  exact tail_parallel (tail_delay (alphabet W) S t) one

end Definition20

structure Prepared (W : SetUp Q) (c : Code Q S) (k : ℕ) (radius : ℕ := k)
    extends Layout (alphabet W).clocked c k radius where
  tail : WaitTail (script none)

def Recipes.prepare [Finite (alphabet W).clocked.Symbol] {c : Code Q S}
    (v : Recipes (alphabet W).clocked c k ρ)
    (ht : ∀ t, WaitTail ((v none).make t)) : Prepared W c k ρ :=
  ⟨v.layout, ht (v.layout.time - (v none).duration)⟩

def Definition20.prepared (h : Definition20 (alphabet W) W S q 1)
    (hf : W.letters.Finite) (hq : 2 * k ≤ q) : Prepared W h.code k :=
  let _ := clockedFinite hf
  Recipes.prepare (W := W) (c := h.code) (k := k) (h.tiles hq) (h.wait_tail hq)

end

/-!
## A closed-alphabet reduction rule with synchronized partial traces
-/

section

variable {W : SetUp Q} {c : Code Q S}

namespace Prepared

variable (L : Prepared W c k ρ) (hm : L.count ≤ m)

def released : Released ((L.toLayout.book hm).recipe none) :=
  Classical.choice (Released.exists_of_tail
    ((tail_place ((L.size none).trans hm)).mpr L.tail))

def matched := (L.released hm).book

theorem aligned : (L.matched hm).Aligned (counterpart W) := (L.released hm).aligned

theorem schedule (h : ∀ g, 0 < max (Fintype.card ((alphabet W).clocked.input g))
    (Fintype.card ((alphabet W).clocked.output g))) :
    (L.matched hm).Schedule L.time L.width :=
  (L.released hm).schedule (L.toLayout.schedule hm h)

theorem rule [Nonempty Q] {u : Script G S S} (hc : Corrects c q u)
    (hr : RecoveryRange c u) (hk : ρ ≤ q) :
    (L.matched hm).LocalRule (cut c ρ) k :=
  (L.released hm).rule (L.toLayout.localRule hm) hc hr hk

end Prepared

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
