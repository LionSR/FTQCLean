/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.Definition
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.TimedGraph

/-!
# Time slices under a change of gate set

Substitution of one gate by an equivalent gate preserves the order of the time cuts, and transports
joint noise from one timed circuit to the other.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Recast

variable {E D : Ports} {W : Target.SetUp Q}

/-!
## Substituting exactly one equivalent operation at each occupied site
-/

/-- Only the gates in the procedure count. A representative must have
the right input and output ports and the same channel on all matrices. -/
def Available (H : Alphabet Q) : {A B : Ports} → Net G J A B → Prop
  | _, _, .gate _ g => H.Has (G.gate g)
  | _, _, .thenDo u v => Available H u ∧ Available H v
  | _, _, .both u v => Available H u ∧ Available H v
  | _, _, .wires u _ _ => Available H u

theorem available_of_contains (h : H.Contains G) (u : Net G J A B) : Available H u := by
  induction u with
  | gate _ g => exact h g
  | thenDo _ _ a b | both _ _ a b => exact ⟨a, b⟩
  | wires _ _ _ a => exact a

inductive SameSites {Q : Ports} {G H : Alphabet Q} {J : Type} :
    {A B : Ports} → Net G J A B → Net H J A B → Prop
  | gate (j : J) (g : G.Symbol) (a : H.Symbol) (i : G.input g ≃ H.input a)
      (o : G.output g ≃ H.output a)
      (eq : ((H.gate a).reindex (move Q i) (move Q o)).map = (G.gate g).map) :
      SameSites (.gate j g) ((Net.gate j a).wires i o)
  | seq {A B C : Ports} {u : Net G J A B} {x : Net H J A B}
      {v : Net G J B C} {y : Net H J B C} (h : SameSites u x) (k : SameSites v y) :
      SameSites (u.thenDo v) (x.thenDo y)
  | par {A B C D : Ports} {u : Net G J A B} {x : Net H J A B}
      {v : Net G J C D} {y : Net H J C D} (h : SameSites u x) (k : SameSites v y) :
      SameSites (u.both v) (x.both y)
  | ports {A B C D : Ports} {u : Net G J A B} {x : Net H J A B}
      (h : SameSites u x) (i : C ≃ A) (o : D ≃ B) :
      SameSites (u.wires i o) (x.wires i o)

theorem Available.realize {u : Net G J A B} (h : Available H u) :
    ∃ v : Net H J A B, SameSites u v := by
  induction u with
  | gate j g =>
    obtain ⟨a, i, o, e⟩ := h
    exact ⟨_, .gate j g a i o e⟩
  | thenDo _ _ a b =>
    obtain ⟨_, ha⟩ := a h.1
    obtain ⟨_, hb⟩ := b h.2
    exact ⟨_, ha.seq hb⟩
  | both _ _ a b =>
    obtain ⟨_, ha⟩ := a h.1
    obtain ⟨_, hb⟩ := b h.2
    exact ⟨_, ha.par hb⟩
  | wires _ i o a =>
    obtain ⟨_, ha⟩ := a h
    exact ⟨_, ha.ports i o⟩

/-!
## Names, times, ideal channels and struck wires of a substitution
-/

section

variable {u : Net G J A B} {v : Net H J A B}

theorem SameSites.events (h : SameSites u v) : u.events = v.events := by
  induction h <;> simp_all only [Net.events]

theorem SameSites.ticks (h : SameSites u v) : u.ticks = v.ticks := by
  induction h <;> simp_all only [Net.ticks]

theorem SameSites.space (h : SameSites u v) : u.space = v.space := by
  induction h with
  | gate j g a i o _ =>
    rw [Net.space, Net.space, Net.space, Fintype.card_congr i, Fintype.card_congr o]
  | seq _ _ h k => exact congrArg₂ max h k
  | par _ _ h k => exact congrArg₂ (· + ·) h k
  | ports _ _ _ h => exact h

theorem SameSites.timed (h : SameSites u v) (hu : u.Timed) : v.Timed := by
  induction h with
  | gate => exact trivial
  | seq _ _ a b => exact ⟨a hu.1, b hu.2⟩
  | par x y a b => exact ⟨a hu.1, b hu.2.1, x.ticks.symm.trans (hu.2.2.trans y.ticks)⟩
  | ports _ _ _ h => exact h hu

theorem SameSites.strikes (h : SameSites u v) (a : J → Bool) : u.struck a = v.struck a := by
  induction h with
  | gate => rfl
  | seq _ _ _ k => exact k
  | par _ _ h k => exact congrArg₂ Sum.elim h k
  | ports _ _ o h => exact congrArg (· ∘ o) h

theorem SameSites.ideal (h : SameSites u v) : u.ideal.map = v.ideal.map := by
  induction h with
  | gate _ _ _ _ _ he => exact he.symm
  | seq _ _ h k =>
    apply LinearMap.ext
    intro M
    simp only [Net.ideal, Net.run, KrausFamily.map_comp] at h k ⊢
    rw [h, k]
  | par _ _ h k =>
    simp only [Net.ideal, Net.run, ← forward_product] at h k ⊢
    rw [h, k]
  | ports _ _ _ h =>
    simp only [Net.ideal, Net.run, ← forward_route] at h ⊢
    rw [h]

end

/-!
## The complete set of joint errors allowed at a single time step
-/

section

abbrev Transfer (Q A B : Ports) := Act Q A A →ₗ[ℂ] Act Q B B

def Permitted (z : Rows G J A B) (a : J → Bool) (L : Transfer Q A B) : Prop :=
  ∃ d : z.Noise a, (z.operate a d).map = L

def OneStep (s : B → Bool) (M L : Transfer Q A B) : Prop :=
  ∃ d : SliceFault Q s, (jointLift s d.val).map.comp M = L

variable {u : Net G J A B} {L₁ : Transfer Q A B}

theorem last_step (h : u.ticks = 1) (a : J → Bool) :
    Permitted (.last u h) a L₁ ↔ OneStep (u.struck a) u.ideal.map L₁ := by
  have he (d : SliceFault Q (u.struck a)) :
      ((Rows.last u h).operate a d).map = (jointLift (u.struck a) d.val).map.comp u.ideal.map :=
    LinearMap.ext fun _ => KrausFamily.map_comp _ _ _
  exact exists_congr fun d => ⟨fun h => (he d).symm.trans h, fun h => (he d).trans h⟩

theorem next_step (h : u.ticks = 1) (t : Rows G J B C) (a : J → Bool)
    {M : Transfer Q A C} :
    Permitted (.cons u h t) a M ↔
      ∃ (L : Transfer Q A B) (N : Transfer Q B C),
        OneStep (u.struck a) u.ideal.map L ∧ Permitted t a N ∧ N.comp L = M := by
  have he (d : SliceFault Q (u.struck a)) (e : t.Noise a) :
      ((Rows.cons u h t).operate a (d, e)).map =
        (t.operate a e).map.comp ((jointLift (u.struck a) d.val).map.comp u.ideal.map) := by
    apply LinearMap.ext
    intro X
    change ((t.operate a e).comp ((jointLift (u.struck a) d.val).comp u.ideal)).map X = _
    rw [KrausFamily.map_comp, KrausFamily.map_comp]
    rfl
  constructor
  · rintro ⟨⟨d, e⟩, rfl⟩
    exact ⟨_, _, ⟨d, rfl⟩, ⟨e, rfl⟩, (he d e).symm⟩
  rintro ⟨_, _, ⟨d, rfl⟩, ⟨e, rfl⟩, rfl⟩
  exact ⟨(d, e), he d e⟩

end

/-!
## Transferring complete noisy channels between two cuts of one graph
-/

section

open CircuitCode

variable {u : Rows G J A B} {v : Rows G I A B} {f : J → ℕ} {g : I → ℕ}

theorem transfer [Nonempty Q] {w : Net G ℕ A B}
    (h : Reorders w (u.net.index f)) (k : Reorders w (v.net.index g)) (hn : w.events.Nodup)
    (p : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j, p (f j) = a j) (hb : ∀ j, p (g j) = b j)
    {L : Transfer Q A B} (hl : Permitted v b L) : Permitted u a L := by
  have ht := h.ticks.symm.trans k.ticks
  rw [Net.ticks_index, Net.ticks_index] at ht
  have he := (graph_preserved h).symm.trans (graph_preserved k)
  have hs : Synchronized f g u v (Equiv.refl A) (Equiv.refl B) := by
    refine Synchronized.of_diagram (E := A) (t := 0) (z := Sum.inl) (w := Sum.inl)
      ht (h.events.nodup_iff.mp hn) (k.events.nodup_iff.mp hn)
      Sum.inl_injective (fun _ => rfl) ?_ (congrArg Prod.snd he)
    exact congrFun (congrArg Prod.fst he)
  obtain ⟨d, rfl⟩ := hl
  obtain ⟨c, hc⟩ := hs.operate p a b (fun j _ => ha j) (fun j _ => hb j) d
  exact ⟨c, LinearMap.ext fun M => hc M⟩

theorem cuts [Nonempty Q] {w : Net G ℕ A B}
    (h : Reorders w (u.net.index f)) (k : Reorders w (v.net.index g)) (hn : w.events.Nodup)
    (p : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j, p (f j) = a j) (hb : ∀ j, p (g j) = b j)
    (L : Transfer Q A B) : Permitted u a L ↔ Permitted v b L :=
  ⟨transfer k h hn p b a hb ha, transfer h k hn p a b ha hb⟩

end

/-!
## The represented symbols are available on the original device
-/

theorem SameSites.reverse {u : Net G J A B} {v : Net H J A B} (h : SameSites u v) :
    Available G v := by
  induction h with
  | gate j g a i o eq =>
    change G.Has (H.gate a)
    refine ⟨g, i.symm, o.symm, ?_⟩
    rw [← forward_route, ← eq, ← forward_route]
    apply LinearMap.ext
    intro M
    rw [realign_apply, Equiv.symm_symm, realign_eq]
    exact move_back o.symm _
  | seq _ _ h k | par _ _ h k => exact ⟨h, k⟩
  | ports _ _ _ h => exact h

def used (G H : Alphabet Q) : Alphabet Q where
  Symbol := {g : G.Symbol // H.Has (G.gate g)}
  input g := G.input g.val
  output g := G.output g.val
  gate g := G.gate g.val
  complete g := G.complete g.val

theorem Available.restrict {u : Net G J A B} (h : Available H u) :
    Available (used G H) u := by
  induction u with
  | gate _ g =>
    exact ⟨⟨g, h⟩, Alphabet.Represents.own (used G H) ⟨g, h⟩⟩
  | thenDo _ _ a b | both _ _ a b => exact ⟨a h.1, b h.2⟩
  | wires _ _ _ a => exact a h

theorem Available.balance {u : Net G J A B} (h : Available H u) {up : Bool}
    (hk : ∀ g, H.Has (G.gate g) →
      Net.moves up (Fintype.card (G.input g)) (Fintype.card (G.output g)) ∧
        (Fintype.card (G.input g) = Fintype.card (G.output g) → (G.gate g).map 1 = 1)) :
    u.Balance up := by
  obtain ⟨v, hv⟩ := h.restrict.realize
  rw [Net.Balance, hv.ideal]
  exact Net.balance (G := used G H) (fun g => hk g.val g.property) v

/-!
## The same sequence of time cuts is legal after substitution
-/

section

variable {u z : Net G J A B} {v : Net H J A B}

def Parallel : {A B : Ports} → Net G J A B → Net H J A B → Prop
  | _, _, .both u v, y => ∃ a b, SameSites u a ∧ SameSites v b ∧ y = a.both b
  | _, _, _, _ => True

theorem SameSites.parallel (h : SameSites u v) : Parallel u v := by
  cases h with
  | par p q => exact ⟨_, _, p, q, rfl⟩
  | _ => exact trivial

theorem SameSites.reorder (h : SameSites u v) (k : Reorders u z) :
    ∃ y : Net H J A B, Reorders v y ∧ SameSites z y := by
  induction k with
  | refl => exact ⟨_, .refl _, h⟩
  | trans _ _ a b =>
    obtain ⟨_, hm, hs⟩ := a h
    obtain ⟨_, hn, ht⟩ := b hs
    exact ⟨_, hm.trans hn, ht⟩
  | seq _ _ a b =>
    cases h with
    | seq p q =>
      obtain ⟨_, hm, hs⟩ := a p
      obtain ⟨_, hn, ht⟩ := b q
      exact ⟨_, hm.seq hn, hs.seq ht⟩
  | par _ _ a b =>
    obtain ⟨_, _, p, q, rfl⟩ := h.parallel
    obtain ⟨_, hm, hs⟩ := a p
    obtain ⟨_, hn, ht⟩ := b q
    exact ⟨_, hm.par hn, hs.par ht⟩
  | ports _ i o a =>
    cases h with
    | ports p =>
      obtain ⟨_, hm, hs⟩ := a p
      exact ⟨_, hm.ports i o, hs.ports i o⟩
  | assoc =>
    cases h with
    | seq p q =>
      cases p with
      | seq a b => exact ⟨_, .assoc _ _ _, a.seq (b.seq q)⟩
  | swap _ _ _ _ h₁ h₂ =>
    obtain ⟨_, _, p, q, rfl⟩ := h.parallel
    cases p with
    | seq a b =>
      cases q with
      | seq c d =>
        exact ⟨_, .swap _ _ _ _ (a.ticks.symm.trans (h₁.trans c.ticks))
          (b.ticks.symm.trans (h₂.trans d.ticks)), (a.par c).seq (b.par d)⟩
  | spread _ _ i o =>
    cases h with
    | ports p =>
      cases p with
      | seq a b =>
        exact ⟨_, .spread _ _ _ _, (a.ports i (Equiv.refl _)).seq (b.ports (Equiv.refl _) o)⟩

end

/-!
## Transporting a time cut without choosing independent fault channels
-/

/-- For every mask the set of whole channels agrees. A slice error is
an arbitrary TP operation on the joint collection of struck outputs. -/
theorem align (u : Rows G J A B) {v : Net H J A B} (h : SameSites u.net v) :
    ∃ z : Rows H J A B, z.net = v ∧
      ∀ a L, Permitted u a L ↔ Permitted z a L := by
  induction u with
  | last s hs =>
    have hv := h.ticks.symm.trans hs
    refine ⟨.last v hv, rfl, fun a L => ?_⟩
    rw [last_step, last_step]
    change SameSites s v at h
    rw [h.strikes, h.ideal]
  | cons s hs t ih =>
    change SameSites (s.thenDo t.net) _ at h
    cases h with
    | seq p q =>
      obtain ⟨z, rfl, hk⟩ := ih q
      refine ⟨.cons _ (p.ticks.symm.trans hs) z, rfl, fun a L => ?_⟩
      simp only [next_step, p.strikes, p.ideal, hk]

end Recast

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
