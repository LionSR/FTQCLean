/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Rack

/-!
# Level reduction for the classical memory

One rectangle of the repetition memory, its clock and occurrences, and signed bounds for disjoint
tests on a fixed fault record.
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

section

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

/-!
## Restricting a signed inclusive bound to one family of occurrences
-/

open Classical in
/-- Inclusive control of signed weights is sufficient for a bound on
the selected event. The definition does not use a probability law. -/
def Charge (P : Finset J → Prop) (δ ρ : ℝ) : Prop :=
  ∀ (V : Type) [AddCommGroup V] (g : Gauge V) (W : Finset J → V) {b : ℝ},
    0 ≤ b → Bounded g W b δ → g.size (∑ F with P F, W F) ≤ ρ * b

omit [DecidableEq I] in
open Classical in
theorem Charge.on_key (h : Charge P δ ρ) (key : Finset I → Finset J)
    (test : Finset I → Prop) [DecidablePred test] (hc : 0 ≤ c)
    (hw : ∀ S : Finset J,
      g.size (∑ F with S ⊆ key F ∧ test F, W F) ≤ δ ^ S.card * c) :
    g.size (∑ F with P (key F) ∧ test F, W F) ≤ ρ * c := by
  let V F := if test F then W F else 0
  have he (R : Finset J → Prop) [DecidablePred R] :
      (∑ T with R T, push key V T) = ∑ F with R (key F) ∧ test F, W F := by
    rw [push_sum, ← filter_filter]
    exact (sum_filter _ _).symm
  rw [← he P]
  refine h _ g _ hc fun S => ?_
  rw [he (fun T => S ⊆ T)]
  exact hw S

def cut (f : J ↪ I) (F : Finset I) : Finset J := univ.filter fun j => f j ∈ F

omit [Fintype I] [DecidableEq J] in
theorem cut_iff (f : J ↪ I) (F : Finset I) (S : Finset J) :
    S ⊆ cut f F ↔ S.map f ⊆ F := by
  constructor
  · intro h i hi
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hi
    exact (mem_filter.mp (h hj)).2
  exact fun h j hj => mem_filter.mpr ⟨mem_univ _, h (mem_map.mpr ⟨j, hj, rfl⟩)⟩

omit [Fintype I] [Fintype J] [DecidableEq J] in
theorem cut_card (f : J ↪ I) (S : Finset J) (a : Finset I) (hd : ∀ j, f j ∉ a) :
    (S.map f ∪ a).card = S.card + a.card := by
  rw [card_union_of_disjoint, card_map]
  apply disjoint_left.mpr
  intro i hi
  obtain ⟨j, _, rfl⟩ := mem_map.mp hi
  exact hd j

/-!
## Multiplying bounds on disjoint tests without independent noise
-/

open Classical in
theorem Charge.request (h : Charge P δ ρ) (f : J ↪ I) (a : Finset I)
    (hd : ∀ j, f j ∉ a) (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hw : Bounded g W c δ) :
    g.size (∑ F with P (cut f F) ∧ a ⊆ F, W F) ≤ δ ^ a.card * (ρ * c) := by
  rw [mul_left_comm]
  apply h.on_key (cut f) (fun F => a ⊆ F) (by positivity)
  intro S
  simp_rw [cut_iff, ← union_subset_iff]
  apply (hw _).trans
  rw [cut_card _ _ _ hd, pow_add, mul_assoc]

open Classical in
theorem Charge.single (h : Charge P δ ρ) (f : J ↪ I)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hw : Bounded g W c δ) :
    g.size (∑ F with P (cut f F), W F) ≤ ρ * c := by
  simpa only [empty_subset, and_true, card_empty, pow_zero, one_mul] using
    h.request f ∅ (fun _ => notMem_empty _) hc hδ hw

open Classical in
theorem Charge.pair [Fintype L] [DecidableEq L] {R : Finset L → Prop}
    (h : Charge P δ ρ) (r : Charge R δ σ) (f : J ↪ I) (e : L ↪ I)
    (hd : ∀ i j, f i ≠ e j)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) (hw : Bounded g W c δ) :
    g.size (∑ F with P (cut f F) ∧ R (cut e F), W F) ≤ ρ * (σ * c) := by
  apply h.on_key (cut f) (fun F => R (cut e F)) (by positivity)
  intro S
  have he (j : L) : e j ∉ S.map f := fun hj => by
    obtain ⟨i, _, hi⟩ := mem_map.mp hj
    exact hd i j hi
  simp_rw [cut_iff, show ∀ F, S.map f ⊆ F ∧ R (cut e F) ↔ R (cut e F) ∧ S.map f ⊆ F
    from fun _ => and_comm]
  simpa only [card_map] using r.request e _ he hc hδ hw

/-!
## Inclusion and exclusion at the join of two disjoint occurrence sets
-/

omit [DecidableEq I] in
theorem or_bound (g : Gauge Z) (W : Finset I → Z)
    (P R : Finset I → Prop) [DecidablePred P] [DecidablePred R] :
    g.size (∑ F with P F ∨ R F, W F) ≤
      g.size (∑ F with P F, W F) + g.size (∑ F with R F, W F) +
        g.size (∑ F with P F ∧ R F, W F) := by
  have he : (∑ F with P F ∨ R F, W F) = (∑ F with P F, W F) +
      (∑ F with R F, W F) + (-1 : ℤ) • (∑ F with P F ∧ R F, W F) := by
    rw [sum_filter, sum_filter, sum_filter, sum_filter, Finset.smul_sum,
      ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : P i <;> by_cases k : R i <;> simp [h, k]
  rw [he]
  refine (g.add_le _ _).trans (add_le_add (g.add_le _ _) ?_)
  exact (g.zsmul_le _ _).trans (by simp)

theorem Charge.join {R : Finset I → Prop}
    (h : Charge P δ ρ) (r : Charge R δ σ) (hδ : 0 ≤ δ) (hσ : 0 ≤ σ) :
    Charge (fun F : Finset (J ⊕ I) => P F.toLeft ∨ R F.toRight)
      δ (ρ + σ + ρ * σ) := by
  classical
  intro V _ g W b hb hw
  let f : J ↪ J ⊕ I := ⟨Sum.inl, Sum.inl_injective⟩
  let e : I ↪ J ⊕ I := ⟨Sum.inr, Sum.inr_injective⟩
  have hf (F : Finset (J ⊕ I)) : F.toLeft = cut f F := by ext; simp [cut, f]
  have he (F : Finset (J ⊕ I)) : F.toRight = cut e F := by ext; simp [cut, e]
  have hor := or_bound g W (fun F => P (cut f F)) (fun F => R (cut e F))
  have hm := h.pair r f e (fun _ _ => Sum.inl_ne_inr) hb hδ hσ hw
  simp_rw [hf, he]
  rw [add_mul, add_mul, mul_assoc]
  exact hor.trans (add_le_add
    (add_le_add (h.single f hb hδ hw) (r.single e hb hδ hw)) hm)

end

/-!
## A shared occurrence ledger for three ticks of a repetition rectangle
-/

abbrev Slots (A : Ports) := grid A Cell ⊕ grid A Cell ⊕ Cell

theorem slot_count (g : Op) : Fintype.card (Slots g.take) ≤ Fintype.card (Fin 55) := by
  cases g <;> decide

def assign (g : Op) : Slots g.take ↪ Fin 55 :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (slot_count g))

def first (e : Slots A ↪ Fin m) : grid A Cell ↪ Fin m :=
  ⟨fun i => e (.inl i), fun _ _ h => Sum.inl.inj (e.injective h)⟩

def second (e : Slots A ↪ Fin m) : grid A Cell ↪ Fin m :=
  ⟨fun i => e (.inr (.inl i)), fun _ _ h => Sum.inl.inj (Sum.inr.inj (e.injective h))⟩

def third (e : Slots A ↪ Fin m) : Cell ↪ Fin m :=
  ⟨fun i => e (.inr (.inr i)), fun _ _ h => Sum.inr.inj (Sum.inr.inj (e.injective h))⟩

theorem exceptions {h : Fin m → Bool} (hh : tally h ≤ 1) (e : Slots A ↪ Fin m)
    (f : Slots A → Cell) : Except 1 (fun i => ∀ j, f j = i → h (e j) = false) := by
  by_cases hn : ∀ j, h (e j) = false
  · exact Except.all fun _ j _ => hn j
  push Not at hn
  obtain ⟨j, hj⟩ := hn
  apply Except.single (f j)
  intro k hk l hl
  by_contra hb
  rw [tally_eq_filter_card] at hh
  have he := Finset.card_le_one.mp hh
    (e l) (mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false hb⟩)
    (e j) (mem_filter.mpr ⟨mem_univ _, Bool.eq_true_of_not_eq_false hj⟩)
  exact hk (hl.symm.trans (congrArg f (e.injective he)))

theorem clean_columns {h : Fin m → Bool} (hh : tally h ≤ 1) (e : Slots A ↪ Fin m) :
    Except 1 (fun i => ∀ a, h (first e (a, i)) = false) ∧
    Except 1 (fun j => h (third e j) = false ∧ ∀ a, h (second e (a, j)) = false) := by
  have he := exceptions hh e (Sum.elim Prod.snd (Sum.elim Prod.snd id))
  exact ⟨he.weaken (fun i hi a => hi (.inl (a, i)) rfl) le_rfl,
    he.weaken (fun j hj => ⟨hj (.inr (.inr j)) rfl,
      fun a => hj (.inr (.inl (a, j))) rfl⟩) le_rfl⟩

/-!
## Physical fanout, permuted vote, then a layer of the requested operation
-/

section

def detach (A : Ports) : grid A Cell ≃ grid one (grid A Cell) :=
  ⟨fun z => ((), z), Prod.snd, fun _ => rfl, fun _ => rfl⟩

/-- Each vote takes one symbol from each old coordinate, using
a separate fanout output at each new coordinate. -/
def braid (A : Ports) : grid Cell (grid A Cell) ≃ grid Cell (grid A Cell) where
  toFun z := (z.2.2, z.2.1, z.1)
  invFun z := (z.2.2, z.2.1, z.1)
  left_inv _ := rfl
  right_inv _ := rfl

variable [Nonempty A]

local instance cellPins : Nonempty Cell.Carrier :=
  inferInstanceAs (Nonempty (Fin 5))

local instance rowPins : Nonempty (grid A Cell).Carrier :=
  inferInstanceAs (Nonempty (A × Cell))

def repair (x : Q) (e : Slots A ↪ Fin m) :
    Circuit x (Fin m) (grid A Cell) (grid A Cell) :=
  let u := lineOf (G := alphabet x) Op.copy (first e)
  let v := lineOf (G := alphabet x) Op.vote (second e)
  (u.wires (detach A) (braid A)).thenDo (v.wires (.refl _) (detach A))

theorem input_pins (g : Op) : Nonempty g.take := by
  cases g <;> exact ⟨by first | exact () | exact (0 : Fin 5)⟩

def body (x : Q) (g : Op) (e : Slots g.take ↪ Fin m) :
    Circuit x (Fin m) (grid g.take Cell) (grid g.give Cell) :=
  let _ := input_pins g
  (repair x e).thenDo (lineOf (G := alphabet x) g (third e))

def book (x : Q) : Book (alphabet x) Cell 55 :=
  ⟨fun g => body x g (assign g)⟩

theorem repair_pass (x : Q) (h : Fin m → Bool) (e : Slots A ↪ Fin m)
    (p : grid A Cell → Prop) (a : A) (j : Cell) :
    pass h (repair x e) p (a, j) ↔ h (second e (a, j)) = false ∧
      Except 2 (fun i => h (first e (a, i)) = false ∧ p (a, i)) := by
  let u := lineOf (G := alphabet x) Op.copy (first e)
  let t (i : grid Cell (grid A Cell)) :=
    pass h u (p ∘ (detach A).symm) (braid A i)
  apply (line_pass x Op.vote h (second e) t () (a, j)).trans
  refine and_congr_right fun _ => ?_
  change Except 2 (fun i => t (i, a, j)) ↔ Except 2 _
  have he (i : Cell) : t (i, a, j) ↔ h (first e (a, i)) = false ∧ p (a, i) :=
    line_pass x Op.copy h (first e) _ j (a, i)
  exact iff_of_eq (congrArg (Except 2) (funext fun i => propext (he i)))

end

section

attribute [local instance] cellPins rowPins

/-!
## Physical clock and non-overlapping occurrence sets of the classical book
-/

theorem body_schedule (x : Q) (g : Op) (e : Slots g.take ↪ Fin m) :
    (body x g e).events.Nodup ∧ (body x g e).Timed ∧ (body x g e).ticks = 3 ∧
    (body x g e).space ≤ max (Fintype.card g.take) (Fintype.card g.give) * 25 := by
  let _ := input_pins g
  have ha := line_tick (G := alphabet x) Op.copy (first e)
  have hb := line_tick (G := alphabet x) Op.vote (second e)
  have hc := line_tick (G := alphabet x) g (third e)
  refine ⟨?_, ⟨⟨ha.timed, hb.timed⟩, hc.timed⟩, ?_, ?_⟩
  · refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨ha.once, hb.once, ?_⟩, hc.once, ?_⟩
    · intro i hi j hj hij
      obtain ⟨s, rfl⟩ := (ha.used i).mp hi
      obtain ⟨t, rfl⟩ := (hb.used j).mp hj
      exact Sum.inl_ne_inr (e.injective hij)
    intro i hi j hj hij
    obtain ⟨t, rfl⟩ := (hc.used j).mp hj
    rcases List.mem_append.mp hi with hi | hi
    · obtain ⟨s, rfl⟩ := (ha.used i).mp hi
      exact Sum.inl_ne_inr (e.injective hij)
    obtain ⟨s, rfl⟩ := (hb.used i).mp hi
    exact Sum.inl_ne_inr (Sum.inr.inj (e.injective hij))
  · simp only [body, repair, Net.ticks, ha.ticks, hb.ticks]
    exact congrArg (2 + ·) hc.ticks
  simp only [body, repair, Net.space, ha.space, hb.space]
  erw [hc.space]
  change max (max (Fintype.card (grid g.take Cell) * 5)
    (Fintype.card (grid g.take Cell) * 5)) (5 * arity g.take g.give) ≤
      arity g.take g.give * 25
  rw [max_self]
  cases g <;> decide

theorem schedule (x : Q) : (book x).Schedule 3 25 :=
  ⟨fun g => (body_schedule x g (assign g)).1,
    fun g => (body_schedule x g (assign g)).2.1,
    fun g => (body_schedule x g (assign g)).2.2.1,
    fun g => (body_schedule x g (assign g)).2.2.2⟩

/-!
## One incoming deviation per certified block and one further faulty location
-/

def Close (p : A → Prop) (b : grid A Cell → Prop) :=
  ∀ i, p i → Except 1 (fun j => b (i, j))

theorem Op.need_mono (g : Op) {p q : g.take → Prop} (hp : ∀ i, p i → q i)
    (h : g.need p) : g.need q := by
  cases g with
  | copy | rest => exact hp () h
  | vote => exact Except.weaken h hp le_rfl

theorem body_correct (x : Q) (g : Op) (e : Slots g.take ↪ Fin m)
    {p : g.take → Prop} {b : grid g.take Cell → Prop}
    (hb : Close p b) {h : Fin m → Bool} (hh : tally h ≤ 1) (hg : g.need p)
    (i : g.give) : Except 1 (fun j => pass h (body x g e) b (i, j)) := by
  let _ := input_pins g
  obtain ⟨hl, hr⟩ := clean_columns hh e
  apply hr.weaken _ le_rfl
  intro j hj
  apply (line_pass x g h (third e) (pass h (repair x e) b) i j).mpr
  refine ⟨hj.1, g.need_mono (p := p) ?_ hg⟩
  intro a ha
  apply (repair_pass x h e b a j).mpr
  exact ⟨hj.2 a, (hl.and (hb a ha)).weaken (fun k hk => ⟨hk.1 a, hk.2⟩) le_rfl⟩

theorem gate_correct {g : Op} {p : g.take → Prop} {b : grid g.take Cell → Prop}
    (hb : Close p b) (x : Q) (j : J) (h : J × Fin 55 → Bool) :
    Close (pass (Book.promote 1 h) (Net.gate (G := alphabet x) j g) p)
      (pass h ((book x).grow (Net.gate (G := alphabet x) j g)) b) := by
  change Close _ (pass h ((body x g (assign g)).index (Prod.mk j)) b)
  rw [pass_index]
  intro i hi
  have hh : tally (h ∘ Prod.mk j) ≤ 1 := by
    simpa only [Book.promote, decide_eq_false_iff_not, not_lt] using hi.1
  exact body_correct x g (assign g) hb hh hi.2 i

end

/-!
## Removal of a full clock level on a fixed fault record
-/

theorem one_level (u : Circuit x J A B) (h : J × Fin 55 → Bool)
    {p : A → Prop} {b : grid A Cell → Prop} (hb : Close p b) :
    Close (pass (Book.promote 1 h) u p) (pass h ((book x).grow u) b) := by
  induction u with
  | gate j g => exact gate_correct hb x j h
  | thenDo u v hu hv => exact hv (hu hb)
  | @both A B C D u v hu hv =>
    rintro (i | i) hi
    · exact hu (p := p ∘ Sum.inl) (b := fun z => b (.inl z.1, z.2))
        (fun j => hb (.inl j)) i hi
    exact hv (p := p ∘ Sum.inr) (b := fun z => b (.inr z.1, z.2))
      (fun j => hb (.inr j)) i hi
  | wires u i o hu =>
    exact fun j hj => hu (p := p ∘ i.symm) (b := fun z => b (i.symm z.1, z.2))
      (fun l => hb (i.symm l)) (o j) hj

theorem all_close (A : Ports) : Close (A := A) (fun _ => True) (fun _ => True) :=
  fun _ _ => Except.all fun _ => trivial

theorem voted_output (u : Circuit x J A one) (h : J × Fin 55 → Bool)
    (hh : pass (Book.promote 1 h) u (fun _ => True) ()) :
    Except 2 (fun j => pass h ((book x).grow u) (fun _ => True) ((), j)) :=
  (one_level u h (all_close A) () hh).weaken (fun _ => id) (by decide)

/-!
## Recovering one raw control at any of the three clock residues
-/

def step (x : Q) (j : Fin 3) : Circuit x (Fin 3) one one :=
  Net.gate (G := alphabet x) j Op.rest

def pad (u : Circuit x (Fin 3) A one) : Fin 3 → Circuit x (Fin 3) A one
  | 0 => u
  | 1 => u.thenDo (step x 1)
  | 2 => (u.thenDo (step x 1)).thenDo (step x 2)

def idle (x : Q) : Circuit x (Fin 3) one one := step x 0

def shrink (x : Q) : Circuit x (Fin 3) (grid one Cell) one :=
  (Net.gate (G := alphabet x) 0 Op.vote).wires
    ⟨Prod.snd, fun j => ((), j), fun _ => rfl, fun _ => rfl⟩ (.refl _)

structure EndCap (u : Circuit x (Fin 3) A one) (k : ℕ) : Prop where
  once : u.events.Nodup
  timed : u.Timed
  clock : u.ticks = k + 1
  width : u.space ≤ 5

theorem idle_clock (x : Q) (k : Fin 3) : EndCap (pad (idle x) k) k.val := by
  fin_cases k <;> constructor
  all_goals
    first
    | rfl
    | trivial
    | exact (by decide : 1 ≤ 5)
    | exact (by decide : [0, 1, (2 : Fin 3)].Nodup)
    | exact (by decide : [0, (1 : Fin 3)].Nodup)
    | exact List.nodup_singleton _

theorem shrink_clock (x : Q) (k : Fin 3) : EndCap (pad (shrink x) k) k.val := by
  fin_cases k <;> constructor
  all_goals
    first
    | rfl
    | trivial
    | exact (by decide : [0, 1, (2 : Fin 3)].Nodup)
    | exact (by decide : [0, (1 : Fin 3)].Nodup)
    | exact List.nodup_singleton _

theorem padded {u : Circuit x (Fin 3) A one} (k : Fin 3)
    {p : A → Prop} {h : Fin 3 → Bool} (hh : ∀ i, h i = false) (hu : pass h u p ()) :
    pass h (pad u k) p () := by
  fin_cases k
  · exact hu
  · exact ⟨hh _, hu⟩
  exact ⟨hh _, hh _, hu⟩

theorem end_pass (u : Circuit x J A one) (h : J × Fin 55 → Bool)
    (hh : pass (Book.promote 1 h) u (fun _ => True) ()) (k : Fin 3)
    (f : Fin 3 → Bool) (hf : ∀ i, f i = false) :
    pass f (pad (shrink x) k) (pass h ((book x).grow u) (fun _ => True)) () :=
  padded k hf ⟨hf 0, voted_output u h hh⟩

/-!
## Occurrence masks for a final vote after a full level
-/

section

open SignedClock

def Hits (F : Finset J) (d : J → Bool) := ∀ j, d j = true → j ∈ F

theorem Hits.up [Fintype J] [DecidableEq J] {F : Finset (J × Fin m)}
    {d : J × Fin m → Bool} (h : Hits F d) :
    Hits (promote 1 F) (Book.promote 1 d) := by
  intro j hj
  rw [Book.promote, decide_eq_true_eq, tally_eq_filter_card] at hj
  exact mem_filter.mpr ⟨mem_univ _, hj.trans_le (card_le_card fun i hi =>
    mem_filter.mpr ⟨mem_univ _, h (j, i) (mem_filter.mp hi).2⟩)⟩

theorem Hits.left {F : Finset (J ⊕ I)} {d : J ⊕ I → Bool} (h : Hits F d) :
    Hits F.toLeft (d ∘ Sum.inl) :=
  fun i hi => mem_toLeft.mpr (h (.inl i) hi)

theorem Hits.none {F : Finset (J ⊕ I)} {d : J ⊕ I → Bool} (h : Hits F d)
    (he : ¬ F.toRight.Nonempty) : ∀ i, (d ∘ Sum.inr) i = false :=
  fun i => Bool.eq_false_iff.mpr fun hi => he ⟨i, mem_toRight.mpr (h (.inr i) hi)⟩

theorem separate (u : Circuit x J A B) (v : Circuit x I B C)
    (hu : u.events.Nodup) (hv : v.events.Nodup) :
    ((u.index (Sum.inl : J → J ⊕ I)).thenDo (v.index Sum.inr)).events.Nodup := by
  rw [Net.events, Net.events_index, Net.events_index]
  refine List.nodup_append.mpr ⟨hu.map Sum.inl_injective, hv.map Sum.inr_injective, ?_⟩
  intro a ha b hb he
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr he

end

/-!
## Clock plans and a polynomial bound on pins, workspace and occurrences
-/

/-- The nonzero duration is written in bijective base three. Each step
triples the previous duration, then adds a tail of one to three ticks. -/
inductive Plan : ℕ → Type
  | start (k : Fin 3) : Plan (k.val + 1)
  | more {t : ℕ} (p : Plan t) (k : Fin 3) : Plan (t * 3 + (k.val + 1))

theorem plan_at (t : ℕ) (ht : 0 < t) : Nonempty (Plan t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let k : Fin 3 := ⟨(t - 1) % 3, by omega⟩
    let n := (t - 1) / 3
    have eq : n * 3 + (k.val + 1) = t := by unfold n k; dsimp; omega
    by_cases hn : n = 0
    · exact (show k.val + 1 = t by omega) ▸ (⟨Plan.start k⟩ : Nonempty (Plan (k.val + 1)))
    obtain ⟨p⟩ := ih n (by omega) (by omega)
    exact eq ▸ (⟨Plan.more p k⟩ : Nonempty (Plan (n * 3 + (k.val + 1))))

def allowance (t : ℕ) := 5 * t ^ 4

theorem allowance_start (k : Fin 3) : 5 ≤ allowance (k.val + 1) := by
  fin_cases k <;> decide

theorem allowance_more (t : ℕ) (k : Fin 3) :
    allowance t * 55 + 3 ≤ allowance (t * 3 + (k.val + 1)) := by
  unfold allowance
  apply le_trans _ (Nat.mul_le_mul_left 5
    (Nat.pow_le_pow_left (show t * 3 + 1 ≤ t * 3 + (k.val + 1) by omega) 4))
  ring_nf
  omega

/-- A raw repeated classical input and one output pin. The event test
also certifies all exact subpaths of a passing physical fault set. -/
structure Relay (x : Q) (t : ℕ) where
  names : Ports
  pins : Ports
  used : Nonempty pins
  circuit : Circuit x names pins one
  once : circuit.events.Nodup
  timed : circuit.Timed
  clock : circuit.ticks = t
  slots : Fintype.card names ≤ allowance t
  copies : Fintype.card pins ≤ allowance t
  width : circuit.space ≤ allowance t
  bad : Finset names → Prop
  works : ∀ F, ¬ bad F → ∀ d, Hits F d → pass d circuit (fun _ => True) ()

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
