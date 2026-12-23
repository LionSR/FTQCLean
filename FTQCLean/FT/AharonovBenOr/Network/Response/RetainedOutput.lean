/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Channel.DiamondNorm

/-!
# Comparison circuits that retain the discarded wires

A discarded wire kept in a comparison circuit does not change the response of the circuit to marked
faults.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

section

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

/-!
## Compatibility with additional wires for linear responses

Neither response is required to be a channel. On a new hidden
component one may always use the ideal unital pullback.
-/

section

def Tied (i : A → C) (o : B → D) (L : Pull Q A B) (N : Pull Q C D) : Prop :=
  ∀ M, N (expose o M) = expose i (L M)

variable {i : A → C} {o : B → D} {L : Pull Q A B} {R : Pull Q C D}

theorem Tied.refl (L : Pull Q A B) : Tied id id L L := by
  intro M
  rw [expose_id, expose_id]

theorem Tied.thenDo {g : E → F} {U : Pull Q B E} {V : Pull Q D F}
    (h : Tied i o L R) (k : Tied o g U V) : Tied i g (L.comp U) (R.comp V) := by
  intro M
  rw [LinearMap.comp_apply, LinearMap.comp_apply, k, h]

theorem Tied.attach (h : Tied i o L R) (T : Pull Q E F) (ht : T 1 = 1) :
    Tied (onLeft E i) (onLeft F o) L (pullPair R T) := by
  intro M
  rw [expose_left, expose_left, pullPair_apply, h, ht]

theorem Tied.both {i : A → C} {o : B → D} {L : Pull Q A B} {R : Pull Q C D}
    {f : E → H} {g : F → K} {U : Pull Q E F} {V : Pull Q H K}
    (h : Tied i o L R) (k : Tied f g U V) :
    Tied (onBoth i f) (onBoth o g) (pullPair L U) (pullPair R V) := by
  intro M
  rw [Matrix.matrix_eq_sum_single M]
  simp only [map_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [side_single, expose_both, pullPair_apply, pullPair_apply, h, k, expose_both]

theorem Tied.wires {i' : E → H} {o' : F → K}
    (h : Tied i o L R) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
    (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
    Tied i' o' (realign a b L) (realign c d R) := by
  intro M
  rw [← move_back b M, expose_move hb, realign_eq, realign_eq, expose_move ha, h]

theorem Tied.reroute {i' : A → E} {o' : B → F}
    (h : Tied i o L R) (a : E ≃ C) (b : F ≃ D)
    (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
    Tied i' o' L (realign a b R) := by
  intro M
  have he {X Y Z : Ports} {j : X → Z} {k : X → Y} {u : Y ≃ Z}
      (hu : ∀ x, u (k x) = j x) (N : Act Q X X) :
      expose k N = rename u u (expose j N) := by
    exact expose_move (f := j) (g := k) (i := Equiv.refl X) (j := u) hu N
  rw [he hb, realign_eq, h, he ha]

end

/-!
## A marked discard is still a scalar trace

Noise in Definition 8 acts after the gate. At a zero-output gate,
a term of the joint expansion is a scalar, possibly complex. The
matching idle is multiplied by that scalar, without any positivity
or local trace-preservation assumption on the term.
-/

def visible (i : A → C) (o : B → D) (V : PullSpace Q C D) : PullSpace Q A B where
  carrier := {L | ∃ N ∈ V, Tied i o L N}
  zero_mem' := ⟨0, V.zero_mem, fun _ => by simp⟩
  add_mem' := by
    rintro L R ⟨M, hm, a⟩ ⟨N, hn, b⟩
    exact ⟨_, V.add_mem hm hn,
      fun X => by rw [LinearMap.add_apply, LinearMap.add_apply, a, b, map_add]⟩
  smul_mem' := by
    rintro z L ⟨M, hm, a⟩
    exact ⟨_, V.smul_mem z hm,
      fun X => by rw [LinearMap.smul_apply, LinearMap.smul_apply, a, map_smul]⟩

theorem visible_mem {i : A → C} {o : B → D} {V : PullSpace Q C D}
    {L : Pull Q A B} {N : Pull Q C D} (hn : N ∈ V) (he : Tied i o L N) :
    L ∈ visible i o V := ⟨_, hn, he⟩

theorem visible_post_sink (i : A → C) (o : B → D) (h : IsEmpty B) (L : Device Q A B)
    (hl : L.IsTP) (N : Device Q C D) (hn : N.IsTP) {V : PullSpace Q C D}
    (hv : N.adjoint.map ∈ V) (Z : Pull Q B B) :
    L.adjoint.map.comp Z ∈ visible i o V := by
  obtain ⟨z, _, hz⟩ := expose_sink o h (Z 1)
  refine visible_mem (V.smul_mem z hv) ?_
  intro M
  obtain ⟨a, he, hM⟩ := expose_sink o h M
  rw [he, hM, LinearMap.smul_apply, LinearMap.comp_apply]
  simp only [map_smul, hz, pull_one N hn, pull_one L hl, expose_one]
  exact smul_comm _ _ _

theorem visible_sink (a : J → Bool) (j : J) (g f : G.Symbol)
    (i : G.input g → G.input f) (o : G.output g → G.output f) (he : IsEmpty (G.output g)) :
    (Net.gate (G := G) j g).response a ≤
      visible i o ((Net.gate (G := G) j f).response a) := by
  have hn : (G.gate f).adjoint.map ∈ (Net.gate (G := G) j f).response a :=
    Net.response_ideal a _
  have hs := visible_post_sink i o he (G.gate g) (G.complete g) (G.gate f) (G.complete f) hn
  rw [Net.response]
  split
  · apply Submodule.span_le.mpr
    rintro _ ⟨X, Y, rfl⟩
    exact hs _
  apply Submodule.span_le.mpr
  rintro _ rfl
  exact hs LinearMap.id

/-!
## Comparisons with matching physical discard locations

For an error coherently shared between vertices one cannot drop
a whole hidden subcircuit using trace preservation of each factor.
The relation below pairs an actual trace with a single companion
vertex. Every other visible vertex keeps its label.
-/

section

structure Companion (G : Alphabet Q) where
  paired : ∀ g f, (G.input g → G.input f) → (G.output g → G.output f) → Prop
  empty : ∀ {g f i o}, paired g f i o → IsEmpty (G.output g)

inductive Shadow {Q : Ports} {G : Alphabet Q} (R : Companion G) {J : Type} :
    {A B C D : Ports} → (A → C) → (B → D) → Net G J A B → Net G J C D → Prop
  | same {A B : Ports} (u : Net G J A B) : Shadow R id id u u
  | sink (j : J) {g f : G.Symbol} {i : G.input g → G.input f} {o : G.output g → G.output f}
      (h : R.paired g f i o) : Shadow R i o (.gate j g) (.gate j f)
  | thenDo {A B C D E F : Ports} {i : A → C} {o : B → D} {g : E → F}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J B E} {z : Net G J D F}
      (h : Shadow R i o u v) (k : Shadow R o g w z) :
      Shadow R i g (.thenDo u w) (.thenDo v z)
  | both {A B C D E F H K : Ports} {i : A → C} {o : B → D} {f : E → H} {g : F → K}
      {u : Net G J A B} {v : Net G J C D} {w : Net G J E F} {z : Net G J H K}
      (h : Shadow R i o u v) (k : Shadow R f g w z) :
      Shadow R (onBoth i f) (onBoth o g) (.both u w) (.both v z)
  | attach {A B C D E F : Ports} {i : A → C} {o : B → D}
      {u : Net G J A B} {v : Net G J C D} (h : Shadow R i o u v) (w : Net G J E F) :
      Shadow R (onLeft E i) (onLeft F o) u (.both v w)
  | wires {A B C D E F H K : Ports} {i : A → C} {o : B → D}
      {i' : E → H} {o' : F → K} {u : Net G J A B} {v : Net G J C D}
      (h : Shadow R i o u v) (a : E ≃ A) (b : F ≃ B) (c : H ≃ C) (d : K ≃ D)
      (ha : ∀ x, c (i' x) = i (a x)) (hb : ∀ y, d (o' y) = o (b y)) :
      Shadow R i' o' (.wires u a b) (.wires v c d)
  | reroute {A B C D E F : Ports} {i : A → C} {o : B → D}
      {i' : A → E} {o' : B → F} {u : Net G J A B} {v : Net G J C D}
      (h : Shadow R i o u v) (a : E ≃ C) (b : F ≃ D)
      (ha : ∀ x, a (i' x) = i x) (hb : ∀ y, b (o' y) = o y) :
      Shadow R i' o' u (.wires v a b)

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.extension (h : Shadow R i o u v) : Extension i o u v := by
  induction h with
  | same => exact Extension.same _
  | sink _ h => exact Extension.sink (R.empty h)
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach w
  | wires _ j k l n x y e => exact e.wires j k l n x y
  | reroute _ j k x y e => exact e.reroute j k x y

theorem Shadow.index (h : Shadow R i o u v) (a : J → O) :
    Shadow R i o (u.index a) (v.index a) := by
  induction h with
  | same => exact Shadow.same _
  | sink j h => exact Shadow.sink (a j) h
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f => exact e.both f
  | attach _ w e => exact e.attach (w.index a)
  | wires _ j k l n x y e => exact e.wires j k l n x y
  | reroute _ j k x y e => exact e.reroute j k x y

end

/-!
## The local requirement for a matching comparison

Only the two recipes at the specified symbols need to be matched.
The same names then appear in every block and at every level.
-/

section

def Book.Aligned (P : Book G S m) (R : Companion G) : Prop :=
  ∀ {g f i o}, R.paired g f i o →
    Shadow R (gridLift S i) (gridLift S o) (P.recipe g) (P.recipe f)

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.grow (h : Shadow R i o u v) (hp : P.Aligned R) :
    Shadow R (gridLift S i) (gridLift S o) (P.grow u) (P.grow v) := by
  induction h with
  | same => exact Shadow.same _
  | sink j h => exact (hp h).index (Prod.mk j)
  | thenDo _ _ e f => exact e.thenDo f
  | both _ _ e f =>
    rw [Book.grow, Book.grow]
    refine (e.both f).wires _ _ _ _ ?_ ?_ <;> rintro ⟨x | y, z⟩ <;> rfl
  | attach _ w e =>
    rw [Book.grow]
    exact (e.attach (P.grow w)).reroute _ _ (fun _ => rfl) (fun _ => rfl)
  | wires _ j k l n x y e =>
    rw [Book.grow, Book.grow]
    exact e.wires _ _ _ _ (fun a => Prod.ext (x a.1) rfl) (fun b => Prod.ext (y b.1) rfl)
  | reroute _ j k x y e =>
    rw [Book.grow]
    exact e.reroute _ _ (fun a => Prod.ext (x a.1) rfl) (fun b => Prod.ext (y b.1) rfl)

theorem Shadow.compile (h : Shadow R i o u v) (hp : P.Aligned R) (r : ℕ) :
    Shadow R (regionMap S r i) (regionMap S r o) (P.compile r u) (P.compile r v) := by
  induction r generalizing J A B C D with
  | zero => exact h
  | succ r ih => exact ih (h.grow hp)

end

/-!
## Transporting the joint response to a circuit retaining its wires

All intervening tensor products and ports respect the comparison.
The spare wires used only in the proof carry noiseless vertices.
A response space always allows those vertices even at a marked label.
-/

section

variable {R : Companion G} {i : A → C} {o : B → D} {u : Net G J A B} {v : Net G J C D}

theorem Shadow.response (e : Shadow R i o u v) (a : J → Bool) :
    u.response a ≤ visible i o (v.response a) := by
  induction e with
  | same => exact fun _ h => visible_mem h (Tied.refl _)
  | sink j h => exact visible_sink a j _ _ _ _ (R.empty h)
  | thenDo _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.response_seq hL hR) (hM.thenDo hN)
  | both _ _ l n =>
    refine paired_le ?_
    intro M hm N hn
    obtain ⟨_, hL, hM⟩ := l hm
    obtain ⟨_, hR, hN⟩ := n hn
    exact visible_mem (Net.response_both hL hR) (hM.both hN)
  | attach _ w l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.response_both hL (w.response_ideal a))
      (hM.attach _ (pull_one _ w.ideal_tp))
  | wires _ j k p q x y l =>
    rintro _ ⟨M, hm, rfl⟩
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.response_wires p q hL) (hM.wires j k p q x y)
  | reroute _ j k x y l =>
    intro M hm
    obtain ⟨_, hL, hM⟩ := l hm
    exact visible_mem (Net.response_wires j k hL) (hM.reroute j k x y)

theorem Shadow.project {v : Net G J A D} (e : Shadow R id o u v)
    (hp : P.Aligned R) (a : J → Labels m r) {L : Pull Q (region S r A) (region S r B)}
    (hl : L ∈ (P.compile r u).response (flatten m r a)) :
    ∃ N ∈ (P.compile r v).response (flatten m r a),
      ∀ M, N (expose (regionMap S r o) M) = L M := by
  have he := (e.compile hp r).response _ hl
  rw [regionMap_id] at he
  obtain ⟨N, hn, hN⟩ := he
  exact ⟨N, hn, fun M => (hN M).trans (expose_id _)⟩

end

end

/-!
## Retaining all discarded outputs in a comparison circuit

This is a construction by recursion on the source. The auxiliary
vertices can reuse a label. They take no part in the clock, cost
or probability calculations for the executed circuit.
-/

section

/-- The last two witnesses allow a subsequent stage to carry
unobserved outputs forward without changing any visible wire. -/
def Retainable (u : Net G J A B) : Prop :=
  ∃ T : Ports, ∃ v : Net G J A (side B T), v.Simple ∧
    Extension id (onLeft T id) u v ∧ ∃ w : Net G J T T, w.Simple

def padRight (A : Ports) : A ≃ side A start :=
  ⟨Sum.inl, Sum.elim id Empty.elim, fun _ => rfl,
    by rintro (x | y) <;> first | rfl | cases y⟩

def hideAll (A : Ports) : side start A ≃ A :=
  ⟨Sum.elim Empty.elim id, Sum.inr, (by rintro (x | y) <;> first | rfl | cases x), fun _ => rfl⟩

variable {u : Net G J A B}

theorem Retainable.simple (h : u.Simple) (v : Net G J start C) (hv : v.Simple)
    (w : Net G J C C) (hw : w.Simple) : Retainable u := by
  refine ⟨C, .wires (.both u v) (padRight A) (Equiv.refl _), ⟨h, hv⟩,
    ?_, w, hw⟩
  exact ((Extension.same u).attach v).reroute _ _ (fun _ => rfl) (fun _ => rfl)

theorem Retainable.drop (v : Net G J A start) (w : Net G J A A) (hw : w.Simple) :
    Retainable v :=
  ⟨A, .wires w (Equiv.refl _) (hideAll A), hw, Extension.sink ⟨fun x => Empty.elim x⟩, w, hw⟩

theorem Retainable.thenDo {w : Net G J B C} (h : Retainable u) (k : Retainable w) :
    Retainable (.thenDo u w) := by
  obtain ⟨T, v, hv, e, l, hl⟩ := h
  obtain ⟨U, z, hz, d, n, hn⟩ := k
  refine ⟨side U T, .wires (.thenDo v (.both z l)) (Equiv.refl _) (Equiv.sumAssoc C U T).symm,
    ⟨hv, hz, hl⟩, ?_, .both n l, hn, hl⟩
  exact (e.thenDo (d.attach l)).reroute _ _ (fun _ => rfl) (fun _ => rfl)

theorem Retainable.both {w : Net G J C D} (h : Retainable u) (k : Retainable w) :
    Retainable (.both u w) := by
  obtain ⟨T, v, hv, e, l, hl⟩ := h
  obtain ⟨U, z, hz, d, n, hn⟩ := k
  refine ⟨side T U, .wires (.both v z) (Equiv.refl _) (Equiv.sumSumSumComm B D T U),
    ⟨hv, hz⟩, ?_, .both l n, hl, hn⟩
  refine (e.both d).reroute _ _ ?_ ?_ <;> rintro (x | y) <;> rfl

theorem Retainable.wires (h : Retainable u) (a : C ≃ A) (b : D ≃ B) :
    Retainable (.wires u a b) := by
  obtain ⟨T, v, hv, e, l, hl⟩ := h
  exact ⟨T, .wires v a (b.sumCongr (Equiv.refl _)), hv,
    e.wires a b _ _ (fun _ => rfl) (fun _ => rfl), l, hl⟩

theorem Retainable.of_symbols (h : ∀ j : J, ∀ g : G.Symbol,
    Retainable (Net.gate (G := G) j g)) (v : Net G J A B) : Retainable v := by
  induction v with
  | gate j g => exact h j g
  | thenDo _ _ a b => exact a.thenDo b
  | both _ _ a b => exact a.both b
  | wires _ i o a => exact a.wires i o

end

/-!
## Retaining an internal output with a specified companion gate

Unobserved cells can be carried forward by ideal single-line
auxiliary vertices. The construction is a proof about sparse terms
and makes no change to any physical resource count.
-/

section

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}

def Completed (R : Companion G) (u : Net G J A B) : Prop :=
  ∃ D : Ports, ∃ o : B → D, ∃ v : Net G J A D, v.Simple ∧ Shadow R id o u v

variable {R : Companion G} {u : Net G J A B}

theorem Completed.simple (h : u.Simple) : Completed R u :=
  ⟨_, id, u, h, Shadow.same u⟩

def Spare (R : Companion G) (u : Net G J A B) : Prop :=
  ∃ T : Ports, ∃ v : Net G J A (side B T), v.Simple ∧
    Shadow R id (onLeft T id) u v ∧ ∃ w : Net G J T T, w.Simple

theorem Spare.simple (h : u.Simple) (v : Net G J start C) (hv : v.Simple)
    (w : Net G J C C) (hw : w.Simple) : Spare R u := by
  refine ⟨C, .wires (.both u v) (padRight A) (Equiv.refl _), ⟨h, hv⟩,
    ?_, w, hw⟩
  exact ((Shadow.same u).attach v).reroute _ _ (fun _ => rfl) (fun _ => rfl)

theorem Spare.of_symbols (h : ∀ j : J, ∀ g : G.Symbol, Spare R (Net.gate (G := G) j g))
    (u : Net G J A B) : Spare R u := by
  induction u with
  | gate j g => exact h j g
  | @thenDo A B C _ _ l n =>
    obtain ⟨T, v, hv, e, b, hb⟩ := l
    obtain ⟨U, z, hz, d, w, hw⟩ := n
    refine ⟨side U T, .wires (.thenDo v (.both z b)) (Equiv.refl _) (Equiv.sumAssoc C U T).symm,
      ⟨hv, hz, hb⟩, ?_, .both w b, hw, hb⟩
    exact (e.thenDo (d.attach b)).reroute _ _ (fun _ => rfl) (fun _ => rfl)
  | @both A B C D _ _ l n =>
    obtain ⟨T, v, hv, e, b, hb⟩ := l
    obtain ⟨U, z, hz, d, w, hw⟩ := n
    refine ⟨side T U, .wires (.both v z) (Equiv.refl _) (Equiv.sumSumSumComm B D T U),
      ⟨hv, hz⟩, ?_, .both b w, hb, hw⟩
    refine (e.both d).reroute _ _ ?_ ?_ <;> rintro (x | y) <;> rfl
  | wires _ i o l =>
    obtain ⟨T, v, hv, e, b, hb⟩ := l
    exact ⟨T, .wires v i (o.sumCongr (Equiv.refl _)), hv,
      e.wires i o _ _ (fun _ => rfl) (fun _ => rfl), b, hb⟩

theorem Completed.of_symbols (h : ∀ j : J, ∀ g : G.Symbol, Spare R (Net.gate (G := G) j g))
    (u : Net G J A B) : Completed R u := by
  obtain ⟨_, v, hv, e, _⟩ := Spare.of_symbols h u
  exact ⟨_, _, v, hv, e⟩

end

end

end FTQCLean.AharonovBenOr.LevelReduction
