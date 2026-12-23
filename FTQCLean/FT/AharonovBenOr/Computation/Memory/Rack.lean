/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.Circuit.Compiler

/-!
# The repetition memory circuit

Fan-out and five-input majority on a rectangular grid, the data flow of a classical signal through
it, and independent copies of the grid on one fault register.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

/-!
## Charging a measured copy and a five-input majority as separate locations
-/

abbrev Cell := Ports.of (Fin 5)

inductive Op
  | copy
  | vote
  | rest
  deriving Fintype, DecidableEq

namespace Op

def take : Op → Ports
  | .vote => Cell
  | _ => one

def give : Op → Ports
  | .copy => Cell
  | _ => one

def value (x : Q) : (g : Op) → Wire g.take Q → Wire g.give Q
  | .copy, b => fun _ => b ()
  | .vote, b => fun _ => Reader.voteRow Cell x b
  | .rest, b => b

theorem bounded (g : Op) : 0 < arity g.take g.give ∧ arity g.take g.give ≤ 5 := by
  cases g <;> decide

end Op

def alphabet (x : Q) : Alphabet Q where
  Symbol := Op
  input := Op.take
  output := Op.give
  gate g := (SupportedChannel.compute (Op.value x g)).channel
  complete g := (SupportedChannel.compute (Op.value x g)).tp

theorem bounded (x : Q) : (alphabet x).Bounded 5 := Op.bounded

/-- Enough coordinates are certified, irrespective of the state on the
other coordinates. A guarantee is a sufficient condition for carrying
the specified classical value. False means no assertion at that pin. -/
def Except (n : ℕ) (p : Cell → Prop) :=
  ∃ e : Finset Cell, e.card ≤ n ∧ ∀ i ∉ e, p i

theorem Except.weaken {p q : Cell → Prop} (hp : Except n p) (h : ∀ i, p i → q i)
    (hn : n ≤ m) : Except m q := by
  obtain ⟨e, he, hx⟩ := hp
  exact ⟨e, he.trans hn, fun i hi => h i (hx i hi)⟩

def Op.need : (g : Op) → (g.take → Prop) → Prop
  | .copy, p => p ()
  | .vote, p => Except 2 p
  | .rest, p => p ()

def Carries (a : Q) (p : A → Prop) (b : Wire A Q) := ∀ i, p i → b i = a

theorem Op.correct (x : Q) (g : Op) {p : g.take → Prop} {b : Wire g.take Q}
    (hb : Carries a p b) (hp : g.need p) (i : g.give) : g.value x b i = a := by
  cases g with
  | copy => exact hb () hp
  | rest => exact hb i hp
  | vote =>
    obtain ⟨s, hs, h⟩ := hp
    exact Reader.voted_row (S := Cell) x a b s (by
      have : Fintype.card Cell = 5 := by decide
      omega) fun j hj => hb j (h j hj)

/-!
## Data flow of certified classical symbols in a fixed marked circuit
-/

abbrev Circuit (x : Q) (J : Type) (A B : Ports) := Net (alphabet x) J A B

def pass (h : J → Bool) : {A B : Ports} → Circuit x J A B → (A → Prop) → B → Prop
  | _, _, .gate j g, p, _ => h j = false ∧ Op.need g p
  | _, _, .thenDo u v, p, i => pass h v (pass h u p) i
  | _, _, .both u v, p, i => Sum.elim (pass h u (p ∘ Sum.inl)) (pass h v (p ∘ Sum.inr)) i
  | _, _, .wires u i o, p, j => pass h u (p ∘ i.symm) (o j)

theorem pass_gate (h : J → Bool) (j : J) (g : Op) (p : g.take → Prop) (i : g.give) :
    pass h (Net.gate (G := alphabet x) j g) p i ↔ (h j = false ∧ g.need p) := Iff.rfl

theorem pass_index (h : I → Bool) (f : J → I) (u : Circuit x J A B) (p : A → Prop) :
    pass h (u.index f) p = pass (h ∘ f) u p := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv =>
    change pass h (v.index f) (pass h (u.index f) p) = pass (h ∘ f) v (pass (h ∘ f) u p)
    rw [hu, hv]
  | both u v hu hv =>
    ext i
    cases i <;> simp only [Net.index, pass, Sum.elim_inl, Sum.elim_inr, hu, hv]
  | wires u i o hu => exact congrArg (fun z => z ∘ o) (hu (p ∘ i.symm))

theorem pass_mono (h : J → Bool) (u : Circuit x J A B)
    {p q : A → Prop} (hp : ∀ i, p i → q i) (j : B) : pass h u p j → pass h u q j := by
  induction u with
  | gate z g =>
    rintro ⟨h₁, h₂⟩
    refine ⟨h₁, ?_⟩
    change Op at g
    cases g with
    | vote => exact Except.weaken h₂ hp le_rfl
    | copy | rest => exact hp () h₂
  | thenDo u v hu hv => exact hv (hu hp) _
  | both u v hu hv =>
    rcases j with j | j
    · exact hu (fun i => hp (.inl i)) j
    exact hv (fun i => hp (.inr i)) j
  | wires u i o hu => exact hu (fun b => hp (i.symm b)) (o j)

/-!
## The signal invariant for arbitrary complex superpositions of fault branches
-/

theorem entry_span {D : Set (Act Q B A)} {M : Act Q B A}
    (hm : M ∈ Submodule.span ℂ D) {b : Wire A Q} {c : Wire B Q} (h : M c b ≠ 0) :
    ∃ T ∈ D, T c b ≠ 0 := by
  by_contra! h₀
  apply h
  refine Submodule.span_induction (p := fun N _ => N c b = 0)
    (fun T hT => h₀ T hT) rfl ?_ ?_ hm
  · intro U V _ _ hU hV
    rw [Matrix.add_apply, hU, hV, add_zero]
  · intro z U _ hU
    rw [Matrix.smul_apply, hU, smul_zero]

theorem pass_support (h : J → Bool) (u : Circuit x J A B)
    {p : A → Prop} {b : Wire A Q} {c : Wire B Q} (hb : Carries a p b)
    {M : Act Q B A} (hm : M ∈ u.path h) (he : M c b ≠ 0) : Carries a (pass h u p) c := by
  induction u with
  | gate j g =>
    intro i hi
    have hj := hi.1
    rw [Net.path, hj, ite_eq_right (by decide)] at hm
    obtain ⟨_, ⟨e, rfl⟩, h⟩ := entry_span hm he
    have hs := (SupportedChannel.compute (Op.value x g)).support e b c h
    rw [hs]
    exact Op.correct x g hb hi.2 i
  | thenDo u v hu hv =>
    obtain ⟨_, ⟨Y, hY, X, hX, rfl⟩, hh⟩ := entry_span hm he
    rw [Matrix.mul_apply] at hh
    obtain ⟨z, _, hz⟩ := exists_ne_zero_of_sum_ne_zero hh
    exact hv (hu hb hX (right_ne_zero_of_mul hz)) hY (left_ne_zero_of_mul hz)
  | @both A B C D u v hu hv =>
    obtain ⟨_, ⟨X, hX, Y, hY, rfl⟩, hh⟩ := entry_span hm he
    change X (c ∘ Sum.inl) (b ∘ Sum.inl) * Y (c ∘ Sum.inr) (b ∘ Sum.inr) ≠ 0 at hh
    rintro (i | i) hi
    · exact hu (p := p ∘ Sum.inl) (fun j => hb (.inl j)) hX (left_ne_zero_of_mul hh) i hi
    exact hv (p := p ∘ Sum.inr) (fun j => hb (.inr j)) hY (right_ne_zero_of_mul hh) i hi
  | wires u i o hu =>
    obtain ⟨T, ht, rfl⟩ := hm
    intro j hj
    have hh := hu (p := p ∘ i.symm) (b := move _ i b) (c := move _ o c)
      (fun l => hb (i.symm l)) ht he (o j) hj
    simpa only [move, Equiv.coe_fn_mk, Equiv.symm_apply_apply] using hh

/-!
## Linear combinations of simultaneous column paths
-/

def parallelMap : Act Q B A →ₗ[ℂ] Act Q F C →ₗ[ℂ] Act Q (side B F) (side A C) :=
  LinearMap.mk₂ ℂ beside
    (by intros; ext; simp [beside, add_mul])
    (by intros; ext; simp [beside, mul_assoc])
    (by intros; ext; simp [beside, mul_add])
    (by intros; ext; simp [beside, mul_left_comm])

def bunch (U : S → Space Q B A) : Space Q (grid B S) (grid A S) :=
  Submodule.span ℂ {M | ∃ L, (∀ i, L i ∈ U i) ∧ M = weave L}

theorem bunch_one (U : one → Space Q B A) :
    route (loneColumn B) (loneColumn A) (U ()) ≤ bunch U := by
  rintro _ ⟨M, hm, rfl⟩
  exact Submodule.subset_span ⟨fun _ => M, fun _ => hm, (weave_lone M).symm⟩

theorem bunch_pair (U : side S T → Space Q B A) :
    route (across B S T) (across A S T)
      (parallel (bunch (S := S) (U ∘ Sum.inl)) (bunch (S := T) (U ∘ Sum.inr))) ≤
        bunch U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨M, hm, N, hn, rfl⟩
  refine paired_of_span (f := parallelMap) ?_ hm hn
  rintro _ ⟨L, hl, rfl⟩ _ ⟨R, hr, rfl⟩
  refine Submodule.subset_span ⟨Sum.elim L R, ?_, (weave_side L R).symm⟩
  rintro (i | j)
  · exact hl i
  exact hr j

theorem bunch_order (e : T ≃ S) (U : T → Space Q B A) :
    route (orderColumns B e) (orderColumns A e)
      (bunch (S := S) (U ∘ e.symm)) ≤ bunch U := by
  apply Submodule.map_le_iff_le_comap.mpr
  apply Submodule.span_le.mpr
  rintro _ ⟨L, hl, rfl⟩
  refine Submodule.subset_span ⟨fun i => L (e i), ?_, (weave_order e L).symm⟩
  intro i
  simpa only [Function.comp_apply, Equiv.symm_apply_apply] using hl (e i)

theorem bunch_entry {U : S → Space Q B A} {M : Act Q (grid B S) (grid A S)}
    (hm : M ∈ bunch U) {c : Wire (grid B S) Q} {b : Wire (grid A S) Q} (h : M c b ≠ 0)
    (i : S) : ∃ N ∈ U i, N (fun j => c (j, i)) (fun j => b (j, i)) ≠ 0 := by
  obtain ⟨_, ⟨L, hl, rfl⟩, he⟩ := entry_span hm h
  rw [weave_entry] at he
  exact ⟨L i, hl i, (Finset.prod_ne_zero_iff.mp he) i (mem_univ _)⟩

/-!
## Simultaneous instances of a rectangular circuit with private occurrences
-/

def UniqueTag (tag : S → J → I) :=
  ∀ i j k l, tag i j = tag k l → i = k ∧ j = l

structure Rack (u : Net G J A B) (tag : S → J → I) where
  net : Net G I (grid A S) (grid B S)
  time : net.ticks = u.ticks
  width : net.space = Fintype.card S * u.space
  timed : u.Timed → net.Timed
  inside : ∀ i ∈ net.events, ∃ s j, tag s j = i
  once : u.events.Nodup → UniqueTag tag → net.events.Nodup
  paths : ∀ h, net.path h ≤ bunch (fun s => u.path (h ∘ tag s))

namespace Rack

variable {u : Net G J A B}

def single (u : Net G J A B) (tag : one → J → I) : Rack u tag where
  net := (u.index (tag ())).wires (loneColumn A) (loneColumn B)
  time := Net.ticks_index _ _
  width := by
    change (u.index _).space = Fintype.card Unit * u.space
    rw [Net.space_index, Fintype.card_unit, one_mul]
  timed := (Net.timed_index _ _).mpr
  inside i hi := by
    rw [Net.events, Net.events_index] at hi
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hi
    exact ⟨(), j, rfl⟩
  once hu ht := by
    rw [Net.events, Net.events_index]
    exact hu.map fun _ _ he => (ht _ _ _ _ he).2
  paths h := by
    rw [Net.path, Net.path_index]
    exact bunch_one (fun i => u.path (h ∘ tag i))

def pair (tag : side S T → J → I)
    (l : Rack u (S := S) (tag ∘ Sum.inl)) (r : Rack u (S := T) (tag ∘ Sum.inr)) :
    Rack u tag where
  net := (l.net.both r.net).wires (across A S T) (across B S T)
  time := by rw [Net.ticks, Net.ticks, l.time, r.time, max_self]
  width := by
    change l.net.space + r.net.space = Fintype.card (S ⊕ T) * u.space
    rw [l.width, r.width, Fintype.card_sum, add_mul]
  timed h := ⟨l.timed h, r.timed h, l.time.trans r.time.symm⟩
  inside i hi := by
    rw [Net.events, Net.events] at hi
    rcases List.mem_append.mp hi with h | h
    · obtain ⟨j, k, hk⟩ := l.inside i h
      exact ⟨.inl j, k, hk⟩
    obtain ⟨j, k, hk⟩ := r.inside i h
    exact ⟨.inr j, k, hk⟩
  once hu ht := by
    rw [Net.events, Net.events, List.nodup_append]
    refine ⟨l.once hu ?_, r.once hu ?_, ?_⟩
    · intro i j k n he
      obtain ⟨hi, hj⟩ := ht (.inl i) j (.inl k) n he
      exact ⟨Sum.inl.inj hi, hj⟩
    · intro i j k n he
      obtain ⟨hi, hj⟩ := ht (.inr i) j (.inr k) n he
      exact ⟨Sum.inr.inj hi, hj⟩
    intro i hi j hj he
    obtain ⟨a, k, rfl⟩ := l.inside _ hi
    obtain ⟨b, n, rfl⟩ := r.inside _ hj
    exact Sum.inl_ne_inr (ht (.inl a) k (.inr b) n he).1
  paths h := by
    refine le_trans ?_ (bunch_pair (S := S) (T := T) _)
    apply Submodule.map_mono
    apply Submodule.span_le.mpr
    rintro _ ⟨M, hm, N, hn, rfl⟩
    exact parallel_mem (l.paths _ hm) (r.paths _ hn)

end Rack

/-!
## A rectangular grid with one physical fault register
-/

namespace Rack

variable {u : Net G J A B}

def order (tag : T → J → I) (e : T ≃ S) (l : Rack u (tag ∘ e.symm)) : Rack u tag where
  net := l.net.wires (orderColumns A e) (orderColumns B e)
  time := l.time
  width := l.width.trans (by rw [Fintype.card_congr e])
  timed := l.timed
  inside i hi := by
    obtain ⟨j, k, hk⟩ := l.inside i hi
    exact ⟨e.symm j, k, hk⟩
  once hu ht := by
    refine l.once hu ?_
    intro i j k n he
    obtain ⟨hi, hj⟩ := ht (e.symm i) j (e.symm k) n he
    exact ⟨e.symm.injective hi, hj⟩
  paths h := by
    rw [Net.path]
    refine le_trans ?_ (bunch_order e (fun s => u.path (h ∘ tag s)))
    exact Submodule.map_mono (l.paths h)

def stripes (u : Net G J A B) : ∀ (n : ℕ) (tag : stripe n → J → I), Rack u tag
  | 0, tag => single u tag
  | n + 1, tag => pair (S := stripe n) (T := one) tag (stripes u n _) (single u _)

def make (u : Net G J A B) [Nonempty S] (tag : S → J → I) : Rack u tag :=
  order tag (stripeOrder S) (stripes u _ _)

end Rack

def label (S : Ports) (J : Type) (i : S) : J ↪ S × J :=
  ⟨Prod.mk i, fun _ _ he => (Prod.mk.inj he).2⟩

theorem label_unique (S : Ports) (J : Type) :
    UniqueTag (S := S) (fun i => label S J i) :=
  fun _ _ _ _ h => Prod.mk.inj h

def spread (u : Net G J A B) (S : Ports) [Nonempty S] :=
  Rack.make u (S := S) (fun i => label S J i)

theorem spread_once (u : Net G J A B) (S : Ports) [Nonempty S] (hn : u.events.Nodup) :
    (spread u S).net.events.Nodup :=
  (spread u S).once hn (label_unique S J)

/-!
## The five-column wiring at the level of individual input pins
-/

section

theorem stripe_pass (x : Q) (g : Op) (h : Fin m → Bool)
    (n : ℕ) (j : stripe n ↪ Fin m) (p : grid g.take (stripe n) → Prop)
    (b : g.give) (s : stripe n) :
    pass h (symbolStripe (G := alphabet x) g n j) p (b, s) ↔
      h (j s) = false ∧ g.need (fun a => p (a, s)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rcases s with s | s
    · exact ih (leftSlots j) (fun z => p (z.1, .inl z.2)) s
    rfl

theorem line_pass (x : Q) (g : Op) (h : Fin m → Bool) [Nonempty S] (j : S ↪ Fin m)
    (p : grid g.take S → Prop) (b : g.give) (s : S) :
    pass h (lineOf (G := alphabet x) g j) p (b, s) ↔
      h (j s) = false ∧ g.need (fun a => p (a, s)) := by
  let e := stripeOrder S
  have hh := stripe_pass x g h _ (e.symm.toEmbedding.trans j)
    (fun z => p (z.1, e.symm z.2)) b (e s)
  simp only [Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Equiv.symm_apply_apply] at hh
  exact hh

variable {p q : Cell → Prop}

theorem Except.and (h : Except n p) (g : Except m q) :
    Except (n + m) (fun i => p i ∧ q i) := by
  obtain ⟨s, hs, hf⟩ := h
  obtain ⟨t, ht, hg⟩ := g
  refine ⟨s ∪ t, (card_union_le _ _).trans (Nat.add_le_add hs ht), ?_⟩
  intro i hi
  exact ⟨hf i (fun h => hi (mem_union_left _ h)), hg i (fun h => hi (mem_union_right _ h))⟩

theorem Except.all (h : ∀ i, p i) : Except n p :=
  ⟨∅, Nat.zero_le _, fun i _ => h i⟩

theorem Except.single (s : Cell) (h : ∀ i, i ≠ s → p i) : Except 1 p :=
  ⟨{s}, by simp, fun i hi => h i fun he => hi (mem_singleton.mpr he)⟩

end

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
