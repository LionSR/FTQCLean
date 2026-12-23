/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.ProcedureTests

/-!
# Transversal layers on columns

Gates on the columns of several blocks, and their arrangement in one tick with explicit names of the
inputs and outputs.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {A B C D E F Q X Y Z : Ports}

/-!
## Column gates on flat registers

A gate at position i takes the i-th physical letter of every input
block. The two tensor factorizations below relate this view of a
transversal layer to the block coordinates at a cut.
-/

section

variable {S T : Ports}

def columns (A S Q : Ports) : Wire (grid A S) Q ≃ (S → Wire A Q) where
  toFun x i a := x (a, i)
  invFun x j := x j.2 j.1
  left_inv _ := rfl
  right_inv _ := rfl

def weave (L : S → Act Q B A) : Act Q (grid B S) (grid A S) :=
  (Matrix.piKron L).submatrix
    (columns B S Q) (columns A S Q)

theorem weave_entry (L : S → Act Q B A) (x : Wire (grid B S) Q) (y : Wire (grid A S) Q) :
    weave L x y = ∏ i : S, L i (fun b => x (b, i)) (fun a => y (a, i)) := rfl

theorem weave_mul (L : S → Act Q C B) (R : S → Act Q B A) :
    weave L * weave R = weave (fun i => L i * R i) := by
  rw [weave, weave, Matrix.submatrix_mul_equiv, Matrix.piKron_mul]
  rfl

theorem weave_one : weave (fun _ : S => (1 : Act Q A A)) = 1 := by
  rw [weave, Matrix.piKron_one, Matrix.submatrix_one_equiv]

theorem weave_adj (L : S → Act Q B A) : (weave L)ᴴ = weave (fun i => (L i)ᴴ) := by
  rw [weave, Matrix.conjTranspose_submatrix, Matrix.piKron_conjTranspose]
  rfl

theorem weave_rows (L : S → A → Mat Q Q) :
    blocks (weave (fun i => bank (L i))) =
      bank (A := A) (Q := words S Q) (X := words S Q) (fun a => bank (fun i => L i a)) := by
  ext x y
  exact Finset.prod_comm

/-- Distribution of a sum of column sets over a fixed set of rows. -/
def across (A S T : Ports) :
    grid A (side S T) ≃ side (grid A S) (grid A T) where
  toFun := fun
    | (a, .inl i) => .inl (a, i)
    | (a, .inr i) => .inr (a, i)
  invFun := fun
    | .inl (a, i) => (a, .inl i)
    | .inr (a, i) => (a, .inr i)
  left_inv x := by rcases x with ⟨_, _ | _⟩ <;> rfl
  right_inv x := by cases x <;> rfl

def orderColumns (A : Ports) (e : T ≃ S) : grid A T ≃ grid A S :=
  (Equiv.refl A).prodCongr e

def loneColumn (A : Ports) : grid A one ≃ A :=
  ⟨Prod.fst, fun a => (a, ()), fun _ => rfl, fun _ => rfl⟩

theorem weave_side (L : S → Act Q B A) (R : T → Act Q B A) :
    weave (S := side S T) (Sum.elim L R) =
      rename (across B S T) (across A S T) (beside (weave L) (weave R)) := by
  ext x y
  exact Fintype.prod_sum_type (fun j : S ⊕ T =>
    Sum.elim L R j (fun b => x (b, j)) (fun a => y (a, j)))

theorem weave_order (e : T ≃ S) (L : S → Act Q B A) :
    weave (fun i => L (e i)) =
      rename (orderColumns B e) (orderColumns A e) (weave L) := by
  ext x y
  rw [weave_entry, rename, Matrix.submatrix_apply, weave_entry, ← Equiv.prod_comp e]
  refine prod_congr rfl fun i _ => ?_
  change _ = L (e i) (fun b => x (b, e.symm (e i))) (fun a => y (a, e.symm (e i)))
  rw [Equiv.symm_apply_apply]

theorem weave_lone (M : Act Q B A) :
    weave (fun _ : one => M) = rename (loneColumn B) (loneColumn A) M := by
  ext x y
  change (∏ i : Unit, M (fun b => x (b, i)) (fun a => y (a, i))) = _
  rw [Fintype.prod_unique]
  rfl

end

section

variable {G : Alphabet Q} {S T : Ports} {m : ℕ}

/-!
## Primitive symbols with explicit input and output names

The ideal operation is a single isometry. When marked, the slot
can be replaced by any complete channel with the very same ports.
Renaming does not add a wire or a clock tick.
-/

inductive Primitive (G : Alphabet Q) : {A B : Ports} → Act Q B A → Type 1 where
  | symbol (g : G.Symbol) (L : Act Q (G.output g) (G.input g))
      (he : G.gate g = KrausFamily.single L) : Primitive G L
  | ports {A B C D : Ports} {L : Act Q B A} (d : C ≃ A) (e : D ≃ B)
      (w : Primitive G L) : Primitive G (rename e d L)

namespace Primitive

variable {L : Act Q B A} {J : Type}

def place (j : J) : {A B : Ports} → {L : Act Q B A} → Primitive G L → Net G J A B
  | _, _, _, .symbol g _ _ => .gate j g
  | _, _, _, .ports d e w => .wires (place j w) d e

theorem events (w : Primitive G L) (j : J) : (w.place j).events = [j] := by
  induction w with
  | symbol => rfl
  | ports _ _ _ ih => exact ih

theorem ticks (w : Primitive G L) (j : J) : (w.place j).ticks = 1 := by
  induction w with
  | symbol => rfl
  | ports _ _ _ ih => exact ih

theorem timed (w : Primitive G L) (j : J) : (w.place j).Timed := by
  induction w with
  | symbol => trivial
  | ports _ _ _ ih => exact ih

theorem space (w : Primitive G L) (j : J) :
    (w.place j).space = max (Fintype.card A) (Fintype.card B) := by
  induction w with
  | symbol => rfl
  | ports d e _ ih =>
    rw [place, Net.space, ih, Fintype.card_congr d, Fintype.card_congr e]

theorem clean (w : Primitive G L) (j : J) (h : J → Bool) (d : Hardware G J)
    (hj : h j = false) : ∀ i, ((w.place j).run h d).op i = L := by
  induction w with
  | symbol g M he => rw [place, Net.run, he, hj]; exact fun _ => rfl
  | ports i o w ih => exact fun t => congrArg (rename o i) (ih t)

theorem gram (w : Primitive G L) : Lᴴ * L = 1 := by
  induction w with
  | symbol g M he =>
    have ht := G.complete g
    rwa [he, KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single] at ht
  | ports d e w ih =>
    rw [rename, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
      ih, Matrix.submatrix_one_equiv]

end Primitive

/-!
## Build a one-tick transverse layer by disjoint sums of columns

The occurrence set is the exact image of the slot embedding.
The operator statement retains every internal replacement index.
The physical replacements can be functions of an arbitrary record.
-/

/-- A simultaneous physical tick, including mixed operations. -/
structure Tick (j : S ↪ Fin m) (u : Stage G m S A B) : Prop where
  once : u.events.Nodup
  used : ∀ x, x ∈ u.events ↔ ∃ i, j i = x
  timed : u.Timed
  ticks : u.ticks = 1
  space : u.space = Fintype.card S * max (Fintype.card A) (Fintype.card B)

/-- The operational and clock properties of a transverse layer. -/
structure Transverse (j : S ↪ Fin m) (L : S → Act Q B A) (u : Stage G m S A B) :
    Prop extends Tick j u where
  matrices : ∀ h d, ∀ i, ∃ M : S → Act Q B A,
    (∀ s, h (j s) = false → M s = L s) ∧ (u.run h d).op i = weave M

def singleColumn {L : Act Q B A} (j : one ↪ Fin m) (w : Primitive G L) :
    Stage G m one A B :=
  .wires (w.place (j ())) (loneColumn A) (loneColumn B)

theorem Transverse.single (j : one ↪ Fin m) (L : one → Act Q B A)
    (w : Primitive G (L ())) : Transverse j L (singleColumn j w) where
  once := by rw [singleColumn, Net.events, w.events]; exact List.nodup_singleton _
  used x := by
    rw [singleColumn, Net.events, w.events, List.mem_singleton]
    exact ⟨fun hx => ⟨(), hx.symm⟩, fun ⟨_, hi⟩ => hi.symm⟩
  timed := w.timed _
  ticks := w.ticks _
  space := by
    rw [singleColumn, Net.space, w.space]
    change _ = Fintype.card Unit * _
    rw [Fintype.card_unit, one_mul]
  matrices h d i := by
    let M := ((w.place (j ())).run h d).op i
    refine ⟨fun _ => M, fun _ hs => w.clean _ _ d hs i, (weave_lone M).symm⟩

def rewireColumns (e : T ≃ S) (u : Stage G m S A B) : Stage G m T A B :=
  .wires u (orderColumns A e) (orderColumns B e)

theorem Tick.rewire {u : Stage G m S A B} {j : S ↪ Fin m}
    (hu : Tick j u) (e : T ≃ S) (k : T ↪ Fin m)
    (hj : ∀ t, j (e t) = k t) :
    Tick k (rewireColumns e u) where
  once := hu.once
  used x := by
    rw [rewireColumns, Net.events, hu.used]
    constructor
    · rintro ⟨s, rfl⟩
      exact ⟨e.symm s, by rw [← hj, Equiv.apply_symm_apply]⟩
    rintro ⟨t, rfl⟩
    exact ⟨e t, hj t⟩
  timed := hu.timed
  ticks := hu.ticks
  space := by rw [rewireColumns, Net.space, hu.space, Fintype.card_congr e]

theorem Transverse.rewire {u : Stage G m S A B} {j : S ↪ Fin m} {L : S → Act Q B A}
    (hu : Transverse j L u) (e : T ≃ S) (k : T ↪ Fin m) (N : T → Act Q B A)
    (hj : ∀ t, j (e t) = k t) (hl : ∀ t, L (e t) = N t) :
    Transverse k N (rewireColumns e u) where
  toTick := hu.toTick.rewire e k hj
  matrices h d i := by
    obtain ⟨M, ha, hb⟩ := hu.matrices h d i
    refine ⟨fun t => M (e t), ?_, ?_⟩
    · intro t ht
      exact (ha (e t) (by rw [hj]; exact ht)).trans (hl t)
    rw [weave_order]
    exact congrArg (rename (orderColumns B e) (orderColumns A e)) hb

def joinColumns (u : Stage G m S A B) (v : Stage G m T A B) :
    Stage G m (side S T) A B :=
  .wires (.both u v) (across A S T) (across B S T)

def leftSlots (j : side S T ↪ Fin m) : S ↪ Fin m :=
  ⟨fun i => j (.inl i), fun _ _ h => Sum.inl.inj (j.injective h)⟩

def rightSlots (j : side S T ↪ Fin m) : T ↪ Fin m :=
  ⟨fun i => j (.inr i), fun _ _ h => Sum.inr.inj (j.injective h)⟩

theorem Tick.join {u : Stage G m S A B} {v : Stage G m T A B}
    (j : side S T ↪ Fin m)
    (hu : Tick (leftSlots j) u)
    (hv : Tick (rightSlots j) v) :
    Tick j (joinColumns u v) where
  once := by
    refine List.nodup_append.mpr ⟨hu.once, hv.once, ?_⟩
    intro a ha b hb he
    obtain ⟨i, rfl⟩ := (hu.used _).mp ha
    obtain ⟨k, rfl⟩ := (hv.used _).mp hb
    exact Sum.inl_ne_inr (j.injective he)
  used x := by
    rw [joinColumns, Net.events, Net.events, List.mem_append, hu.used, hv.used]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨.inl i, rfl⟩
      exact ⟨.inr i, rfl⟩
    rintro ⟨i | i, hi⟩
    · exact Or.inl ⟨i, hi⟩
    exact Or.inr ⟨i, hi⟩
  timed := ⟨hu.timed, hv.timed, hu.ticks.trans hv.ticks.symm⟩
  ticks := by rw [joinColumns, Net.ticks, Net.ticks, hu.ticks, hv.ticks, max_self]
  space := by
    rw [joinColumns, Net.space, Net.space, hu.space, hv.space]
    change _ = Fintype.card (S ⊕ T) * _
    rw [Fintype.card_sum, add_mul]

theorem Transverse.join {u : Stage G m S A B} {v : Stage G m T A B}
    (j : side S T ↪ Fin m) (L : side S T → Act Q B A)
    (hu : Transverse (leftSlots j) (fun i => L (.inl i)) u)
    (hv : Transverse (rightSlots j) (fun i => L (.inr i)) v) :
    Transverse j L (joinColumns u v) where
  toTick := Tick.join j hu.toTick hv.toTick
  matrices h d i := by
    obtain ⟨M, hm, hm'⟩ := hu.matrices h d i.1
    obtain ⟨N, hn, hn'⟩ := hv.matrices h d i.2
    refine ⟨Sum.elim M N, ?_, ?_⟩
    · rintro (k | k)
      · exact hm k
      exact hn k
    rw [weave_side]
    exact congrArg (rename (across B S T) (across A S T)) (congrArg₂ beside hm' hn')

end

/-!
## Transverse compiler for an arbitrary nonempty site set

Each position has one gate from the original alphabet. The construction
uses a row and column permutation and an explicit tree of parallel
compositions. It introduces no high-arity implementation primitive.
-/

section

variable {G : Alphabet Q} {S : Ports} {m : ℕ}

def stripe : ℕ → Ports
  | 0 => one
  | n + 1 => side (stripe n) one

theorem stripe_card (n : ℕ) : Fintype.card (stripe n) = n + 1 := by
  induction n with
  | zero => exact Fintype.card_unit
  | succ n ih =>
    change Fintype.card (stripe n ⊕ Unit) = _
    rw [Fintype.card_sum, Fintype.card_unit, ih]

def stripeOrder (S : Ports) [Nonempty S] : S ≃ stripe (Fintype.card S - 1) :=
  Fintype.equivOfCardEq (by rw [stripe_card, Nat.sub_add_cancel Fintype.card_pos])

def layStripe : (n : ℕ) → (j : stripe n ↪ Fin m) → (L : stripe n → Act Q B A) →
    (∀ i, Primitive G (L i)) → Stage G m (stripe n) A B
  | 0, j, _, w => singleColumn j (w ())
  | n + 1, j, L, w =>
    joinColumns (layStripe n (leftSlots j) (fun i => L (.inl i)) (fun i => w (.inl i)))
      (singleColumn (rightSlots j) (w (.inr ())))

theorem stripe_spec (n : ℕ) (j : stripe n ↪ Fin m) (L : stripe n → Act Q B A)
    (w : ∀ i, Primitive G (L i)) : Transverse j L (layStripe n j L w) := by
  induction n with
  | zero => exact Transverse.single j L (w ())
  | succ n ih =>
    exact Transverse.join (S := stripe n) (T := one) j L
      (ih _ _ (fun i => w (.inl i)))
      (Transverse.single _ (fun i => L (.inr i)) (w (.inr ())))

variable [Nonempty S]

def lay (j : S ↪ Fin m) (L : S → Act Q B A) (w : ∀ i, Primitive G (L i)) :
    Stage G m S A B :=
  let e := stripeOrder S
  rewireColumns e (layStripe _ (e.symm.toEmbedding.trans j)
    (fun i => L (e.symm i)) (fun i => w (e.symm i)))

theorem lay_spec (j : S ↪ Fin m) (L : S → Act Q B A) (w : ∀ i, Primitive G (L i)) :
    Transverse j L (lay j L w) := by
  let e := stripeOrder S
  exact (stripe_spec _ (e.symm.toEmbedding.trans j)
    (fun i => L (e.symm i)) (fun i => w (e.symm i))).rewire e j L
    (fun i => congrArg j (e.symm_apply_apply i))
    (fun i => congrArg L (e.symm_apply_apply i))

end

/-!
## One symbol per physical site, allowing irreversible channels

A destructive discard uses a whole line of one-letter discard
vertices. The address set is computed from the circuit syntax.
-/

section

variable {G : Alphabet Q} {m : ℕ} {S : Ports}

def vertexColumn (g : G.Symbol) (j : one ↪ Fin m) :
    Stage G m one (G.input g) (G.output g) :=
  .wires (.gate (j ()) g) (loneColumn _) (loneColumn _)

theorem vertex_tick (g : G.Symbol) (j : one ↪ Fin m) :
    Tick j (vertexColumn g j) where
  once := List.nodup_singleton _
  used x := by
    rw [vertexColumn, Net.events, Net.events, List.mem_singleton]
    exact ⟨fun hx => ⟨(), hx.symm⟩, fun ⟨_, hi⟩ => hi.symm⟩
  timed := trivial
  ticks := rfl
  space := by
    rw [vertexColumn, Net.space, Net.space]
    change _ = Fintype.card Unit * _
    rw [Fintype.card_unit, one_mul]

def symbolStripe (g : G.Symbol) : (n : ℕ) → (stripe n ↪ Fin m) →
    Stage G m (stripe n) (G.input g) (G.output g)
  | 0, j => vertexColumn g j
  | n + 1, j => joinColumns (symbolStripe g n (leftSlots j)) (vertexColumn g (rightSlots j))

theorem symbolStripe_tick (g : G.Symbol) (n : ℕ) (j : stripe n ↪ Fin m) :
    Tick j (symbolStripe g n j) := by
  induction n with
  | zero => exact vertex_tick g j
  | succ n ih => exact Tick.join (S := stripe n) (T := one) j (ih _) (vertex_tick _ _)

variable [Nonempty S]

def lineOf (g : G.Symbol) (j : S ↪ Fin m) : Stage G m S (G.input g) (G.output g) :=
  let e := stripeOrder S
  rewireColumns e (symbolStripe g _ (e.symm.toEmbedding.trans j))

theorem line_tick (g : G.Symbol) (j : S ↪ Fin m) : Tick j (lineOf g j) := by
  let e := stripeOrder S
  exact (symbolStripe_tick g _ (e.symm.toEmbedding.trans j)).rewire e j
    (fun i => congrArg j (e.symm_apply_apply i))

end

end

end FTQCLean.AharonovBenOr.LevelReduction
