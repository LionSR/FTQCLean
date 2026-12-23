/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.TimedGraph

/-!
# Realizations of a printed wiring table

Outcome statistics and resource counts agree for two realizations, and local decoding runs in
polynomial time.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Computational preparation and an arbitrary final statistic
-/

section

open SupportedChannel

theorem density_move (x : Wire A Q) (i : A ≃ C) :
    Entrance.density x =
      (Entrance.density (move Q i x)).submatrix (move Q i) (move Q i) := by
  rw [Entrance.density_formula, Entrance.density_formula]
  ext j k
  simp only [Matrix.submatrix_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    loadWord, Matrix.of_apply, (move Q i).injective.eq_iff]

theorem SameChannel.born {k : Device Q A B} {l : Device Q C D}
    {i : A ≃ C} {o : B ≃ D} (h : SameChannel k l i o) (x : Wire A Q)
    {O : Type} [DecidableEq O] (p : Wire B Q → O) (q : Wire D Q → O)
    (he : ∀ y, p y = q (move Q o y)) :
    born p (k.map (Entrance.density x)) = born q (l.map (Entrance.density (move Q i x))) := by
  rw [density_move x i, h]
  funext z
  apply congrArg Complex.re
  unfold mass
  rw [sum_filter, sum_filter]
  refine Fintype.sum_equiv (move Q o) _ _ fun y => ?_
  simp only [he y, Matrix.submatrix_apply]

end

/-!
## Equality of noisy readout statistics for two realizations

The entire side record is retained. The diamond model uses a separate
transport of local post-gate maps with unchanged error bounds.
-/

section

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}
    {O : Type} [DecidableEq O] {η : ℝ}

open PhysicalClock SupportedChannel

namespace Exchange

theorem stochastic [DecidableEq J] [DecidableEq I] (h : Exchange u v i o f g n)
    (x : Wire A Q) (p : Wire B Q → O) (q : Wire D Q → O)
    (he : ∀ y, p y = q (move Q o y))
    {Ω : Type} [Fintype Ω] (P : FaultRecordLaw v.net.Live Ω)
    (hr : ∀ j, P.rates j ≤ η) (d : ∀ F, Ω → v.Fault F) :
    ∃ (R : FaultRecordLaw u.net.Live Ω) (c : ∀ F, Ω → u.Fault F),
      (∀ j, R.rates j ≤ η) ∧ u.law x p R c = v.law (move Q i x) q P d := by
  obtain ⟨e, hk⟩ := h.locations
  obtain ⟨r, hb⟩ := event_inverse h.right
  have copy (F : Finset u.net.Live) (a : Ω) :
      ∃ c : u.Fault F, SameChannel (u.operate (u.flags F) c)
        (v.operate (v.flags (e.finsetCongr F)) (d (e.finsetCongr F) a)) i o := by
    let b := v.flags (e.finsetCongr F)
    exact h.sync.operate (b ∘ r) (u.flags F) b (same_flags e hk hb F)
      (fun j hj => congrArg b (hb j hj)) _
  choose c hc using copy
  refine ⟨pullLaw e P, c, fun j => hr (e j), ?_⟩
  unfold Rows.law
  apply pullLaw_mix
  intro F a
  exact (hc F a).born x p q he

theorem local_noise (h : Exchange u v i o f g n) (d : PostGate G I) (hd : d.Within η) :
    ∃ c : PostGate G J, c.Within η ∧
      SameChannel (u.net.run (fun _ => true) c.after) (v.net.run (fun _ => true) d.after) i o := by
  obtain ⟨r, hb⟩ := event_inverse h.right
  let c : PostGate G J := ⟨fun j => d.noise (r (f j)), fun j => d.complete (r (f j))⟩
  refine ⟨c, fun j => hd (r (f j)), ?_⟩
  have he : v.net.run (fun _ => true) ((d.after.via r).via g) =
      v.net.run (fun _ => true) d.after := by
    refine v.net.run_congr fun j hj k => ?_
    change d.after.replace (r (g j)) k = d.after.replace j k
    rw [hb j hj]
  rw [← he]
  exact h.sync.local_channels true (d.after.via r)

theorem coherent (h : Exchange u v i o f g n)
    (x : Wire A Q) (p : Wire B Q → O) (q : Wire D Q → O)
    (he : ∀ y, p y = q (move Q o y)) (d : PostGate G I) (hd : d.Within η) :
    ∃ c : PostGate G J, c.Within η ∧
      u.net.noisy c.after (Entrance.density x) p =
        v.net.noisy d.after (Entrance.density (move Q i x)) q := by
  obtain ⟨c, hc, hh⟩ := h.local_noise d hd
  exact ⟨c, hc, hh.born x p q he⟩

end Exchange

end

/-!
## A finite description of the installed circuit

The table lists the input count, a multiset of timed gates with ordered
sources at each input port, and the ordered readout leads. A realization
need not share the serializer's expression tree or any internal wire types.
-/

section

structure PinTable (G : Alphabet Q) where
  inputs : ℕ
  nodes : Multiset (Node G ℕ ℕ)
  pins : List (Tip G ℕ ℕ)

def Wiring.table (p : Wiring G) : PinTable G :=
  let d := p.run 0 0 Sum.inl
  ⟨p.inputs, d.2, List.ofFn (fun j : Fin p.outputs => d.1 j.val)⟩

structure FitsTable (a : PinTable G) (u : Rows G J A B) (x : A → ℕ) (y : B → ℕ) : Prop where
  inputs : a.inputs = Fintype.card A
  outputs : a.pins.length = Fintype.card B
  first : Numbering (A := A) x
  last : Numbering (A := B) y
  records : ∃ f : J → ℕ,
    let d := diagram (u.net.index f) 0 (E := ℕ) (Sum.inl ∘ x)
    d.2 = a.nodes ∧ ∀ j, a.pins[y j]? = some (d.1 j)

variable {u : Rows G J A B} {v : Rows G I C D}
    {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {w : D → ℕ} {p : Wiring G}

theorem Indexed.pins (h : Indexed u.net x y p)
    (hy : Numbering (A := B) y) (j : B) :
    p.table.pins[y j]? = some ((p.run 0 0 Sum.inl).1 (y j)) := by
  simp only [Wiring.table]
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn, h.outputs]; exact hy.lt j),
    List.getElem_ofFn]

theorem Indexed.layout (h : Indexed u.net x y p)
    (hx : Numbering (A := A) x) (hy : Numbering (A := B) y) :
    FitsTable p.table u x y := by
  obtain ⟨f, _, he⟩ := h.realize
  refine ⟨h.inputs, List.length_ofFn.trans h.outputs, hx, hy, f, ?_⟩
  dsimp only
  rw [he 0 Sum.inl]
  exact ⟨rfl, h.pins hy⟩

theorem Indexed.exchange [Nonempty Q] (h : Indexed u.net x y p)
    (hx : Numbering (A := A) x) (hy : Numbering (A := B) y) (l : FitsTable p.table v z w) :
    ∃ (i : A ≃ C) (o : B ≃ D) (f : J → ℕ) (g : I → ℕ),
      (∀ j, x j = z (i j)) ∧ (∀ j, y j = w (o j)) ∧ Exchange u v i o f g p.size := by
  have a := h.layout hx hy
  obtain ⟨i, hi⟩ := matching_boundaries hx.inj l.first.inj
    (by rw [hx.full, l.first.full, ← a.inputs, ← l.inputs])
  obtain ⟨o, ho⟩ := matching_boundaries hy.inj l.last.inj
    (by rw [hy.full, l.last.full, ← a.outputs, ← l.outputs])
  obtain ⟨f, hf, he⟩ := h.realize
  obtain ⟨g, hg, hw⟩ := l.records
  have eq := (congrArg Prod.snd (he 0 Sum.inl)).trans hg.symm
  have hp := (diagram_events eq).symm.trans hf
  have ht := diagram_ticks eq
  rw [Net.ticks_index, Net.ticks_index] at ht
  refine ⟨i, o, f, g, hi, ho, hf, hp, ht, ?_⟩
  refine Synchronized.of_diagram (t := 0) (E := ℕ) (w := Sum.inl ∘ z) ht ?_ ?_
    (Sum.inl_injective.comp hx.inj) (fun j => congrArg Sum.inl (hi j)) ?_ eq
  · rw [Net.events_index]
    exact hf.nodup_iff.mpr List.nodup_range
  · rw [Net.events_index]
    exact hp.nodup_iff.mpr List.nodup_range
  intro j
  rw [he 0 Sum.inl]
  apply Option.some.inj
  change some ((p.run 0 0 Sum.inl).1 (y j)) = _
  rw [← h.pins hy j, ho j]
  exact hw (o j)

end

/-!
## Peak workspace at the layer where it is actually occupied
-/

def occupancy (s : Multiset (Node G J E)) (k : ℕ) : ℕ :=
  ((s.filter (fun p => p.1 = k)).map pinCount).sum

theorem singleton_layer (u : Net G J A B) (ht : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) (k : ℕ) :
    occupancy (diagram u t z).2 k = if k = t then u.space else 0 := by
  unfold occupancy
  have hn (p) (h : p ∈ (diagram u t z).2) : p.1 = t := by
    have e := record_bounds u t z p h
    omega
  split
  next e =>
    subst k
    rw [Multiset.filter_eq_self.mpr hn]
    exact (slice_resources u ht t z).2.symm
  next e =>
    have h (p) (hp : p ∈ (diagram u t z).2) : p.1 ≠ k :=
      (hn p hp) ▸ (Ne.symm e)
    rw [Multiset.filter_eq_nil.mpr h, Multiset.map_zero, Multiset.sum_zero]

theorem next_occupancy (u : Net G J A B) (v : Net G J B C) (hu : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) (k : ℕ) :
    occupancy (diagram (u.thenDo v) t z).2 k =
      if k = t then u.space
      else occupancy (diagram v (t + 1) (diagram u t z).1).2 k := by
  split
  next e =>
    subst k
    rw [occupancy, front_tick u v hu]
    exact (slice_resources u hu t z).2.symm
  next e =>
    have h := singleton_layer u hu t z k
    rw [ite_eq_right e] at h
    unfold occupancy at h ⊢
    rw [diagram, hu, Multiset.filter_add, Multiset.map_add, Multiset.sum_add, h, zero_add]

theorem peak_workspace (u : Rows G J A B) (f : J → L) (t : ℕ) (z : A → Tip G L E) :
    (∀ k, occupancy (diagram (u.net.index f) t z).2 k ≤ u.net.space) ∧
    ∃ k < t + u.net.ticks, t ≤ k ∧ occupancy (diagram (u.net.index f) t z).2 k = u.net.space := by
  induction u generalizing t with
  | last u hu =>
    have h := singleton_layer (u.index f) ((u.ticks_index f).trans hu) t z
    simp only [Rows.net, h, Net.space_index, hu]
    exact ⟨fun k => by split <;> omega, t, by omega, le_rfl, ite_eq_left rfl⟩
  | cons u hu v hv =>
    have h := next_occupancy (u.index f) (v.net.index f)
      ((u.ticks_index f).trans hu) t z
    obtain ⟨a, j, hj, hn, he⟩ := hv (t + 1) (diagram (u.index f) t z).1
    simp only [Rows.net, Net.index, h, Net.space_index, Net.ticks, hu, Net.space]
    constructor
    · intro k
      split
      · exact le_max_left _ _
      exact (a k).trans (le_max_right _ _)
    rcases le_total v.net.space u.space with e | e
    · exact ⟨t, by omega, le_rfl, by rw [ite_eq_left rfl, max_eq_left e]⟩
    exact ⟨j, by omega, by omega, by rw [ite_eq_right (by omega), he, max_eq_right e]⟩

/-!
## All three resource counts from the finite node list
-/

section

namespace PinTable

def duration (a : PinTable G) : ℕ :=
  (a.nodes.map Prod.fst).toFinset.sup (fun t => t + 1)

def workspace (a : PinTable G) : ℕ :=
  (range a.duration).sup (occupancy a.nodes)

end PinTable

variable {u : Rows G J A B} {x : A → ℕ} {y : B → ℕ} {a : PinTable G}

theorem FitsTable.locations (h : FitsTable a u x y) :
    a.nodes.card = u.net.events.length := by
  obtain ⟨f, he, _⟩ := h.records
  have hs := congrArg Multiset.card
    (record_names (u.net.index f) 0 (E := ℕ) (Sum.inl ∘ x))
  rw [he, Multiset.card_map, Multiset.coe_card, Net.events_index, List.length_map] at hs
  exact hs

theorem FitsTable.duration (h : FitsTable a u x y) :
    a.duration = u.net.ticks := by
  obtain ⟨f, he, _⟩ := h.records
  let z : A → Tip G ℕ ℕ := Sum.inl ∘ x
  unfold PinTable.duration
  rw [← he]
  apply le_antisymm
  · apply Finset.sup_le
    intro k hk
    obtain ⟨p, hp, rfl⟩ := Multiset.mem_map.mp (Multiset.mem_toFinset.mp hk)
    have b := record_bounds (u.net.index f) 0 z p hp
    rw [Net.ticks_index] at b
    omega
  obtain ⟨p, hp, he⟩ := last_record (u.net.index f) 0 z
  rw [Net.ticks_index, zero_add] at he
  apply Finset.le_sup_of_le (b := p.1)
  · exact Multiset.mem_toFinset.mpr (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)
  exact he.symm.le

theorem FitsTable.workspace (h : FitsTable a u x y) :
    a.workspace = u.net.space := by
  obtain ⟨f, he, _⟩ := h.records
  obtain ⟨ha, k, hk, _, hp⟩ := peak_workspace u f 0 (E := ℕ) (Sum.inl ∘ x)
  rw [PinTable.workspace, h.duration, ← he]
  rw [zero_add] at hk
  exact le_antisymm (Finset.sup_le fun j _ => ha j)
    (Finset.le_sup_of_le (mem_range.mpr hk) hp.symm.le)

end

/-!
## Unary row counts and addresses in polynomial time
-/

theorem quotient_step (hd : 0 < d) (i : ℕ) :
    (if (i / d + 1) * d ≤ i + 1 then i / d + 1 else i / d) = (i + 1) / d := by
  have h : i < (i / d + 1) * d := (Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (i / d))
  split
  next he =>
    apply le_antisymm ((Nat.le_div_iff_mul_le hd).mpr he)
    apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul (i / d + 1)]
    omega
  next he =>
    apply le_antisymm (Nat.div_le_div_right (Nat.le_succ _))
    exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hd).mpr (Nat.lt_of_not_ge he))

theorem quotient_fast (d : ℕ) (hd : 0 < d) : Fast unary unary (fun x => x / d) := by
  let f (_ : ℕ) (p : ℕ × ℕ) :=
    if decide ((p.2 + 1) * d ≤ p.1 + 1) then p.2 + 1 else p.2
  have h : Fast₂ unary (both unary unary) unary f :=
    (Fast₂.le.comp (Fast₂.mul.comp (Fast.succ.comp (Fast.snd.comp Fast.snd)) (Fast.const d))
      (Fast.succ.comp (Fast.fst.comp Fast.snd))).cond
        (Fast.succ.comp (Fast.snd.comp Fast.snd)) (Fast.snd.comp Fast.snd)
  refine Fast.recurse (s := fun _ i => i / d) (Fast.identity unary)
    (Fast.const (0 / d)) h ?_ (Bound.same _) ?_
  · intro x i _
    simpa only [f, decide_eq_true_eq] using quotient_step hd i
  intro x i hi
  rw [unary_length, FinitePrecision.BitTime.length, unary_length]
  exact (Nat.div_le_self _ _).trans hi

theorem indices_size (n : ℕ) :
    (lists unary (List.range n)).length ≤ n * (2 * n + 3) + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ]
    apply (append_size _ _ _).trans
    rw [lists_cons, unary_length, lists_nil]
    nlinarith

theorem indices_fast : Fast unary (lists unary) List.range := by
  let f (_ : ℕ) (p : ℕ × List ℕ) := p.2 ++ [p.1]
  have hf : Fast₂ unary (both unary (lists unary)) (lists unary) f :=
    Fast₂.append.comp (Fast.snd.comp Fast.snd)
      (single_fast (Fast.fst.comp Fast.snd))
  have h := (Fast.identity unary).unary_bound
  refine Fast.recurse (s := fun _ i => List.range i) (Fast.identity unary)
    (Fast.const []) hf (fun _ _ _ => List.range_succ.symm)
    (h.mul (((Bound.const _ 2).mul h).add (Bound.const _ 3))).succ ?_
  intro x i hi
  exact (indices_size _).trans (Nat.succ_le_succ
    (Nat.mul_le_mul hi (Nat.add_le_add_right (Nat.mul_le_mul_left _ hi) _)))

/-!
## A Turing decision table for a fixed finite row of observed symbols
-/

section

variable [DecidableEq E] {a : E → Bits} {b : F → Bits} {c : I → Bits}

def Tests (a : E → Bits) := ∀ i, Fast a flag (fun j => decide (j = i))

theorem flag_tests : Tests flag :=
  fun i => Fast.bool (fun j => decide (j = i)) flag

theorem symbol_tests (e : E ≃ Fin n) : Tests (symbol e) := by
  intro i
  have h : Fast (symbol e) unary (fun x => (e x).val) :=
    (Fast.identity _).change_output (fun _ => rfl)
  apply (Fast₂.eq.comp h (Fast.const (e i).val)).of_eq
  intro j
  exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq, ← Fin.ext_iff, e.injective.eq_iff])

theorem Tests.vector (ha : Tests a) (f : I → S → E) (hf : ∀ j, Fast c a (fun x => f x j))
    (v : S → E) : Fast c flag (fun x => decide (f x = v)) := by
  let e := Fintype.equivFin S
  have h : Fast c flag (fun x => decide (∀ i, f x (e.symm i) = v (e.symm i))) :=
    Fast.all (fun i => (ha (v (e.symm i))).comp (hf (e.symm i)))
  apply h.of_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro he
    funext j
    simpa only [Equiv.symm_apply_apply] using he (e j)
  rintro h j
  rw [h]

theorem Tests.table [Finite E] (ha : Tests a) (f : I → S → E)
    (hf : ∀ j, Fast c a (fun x => f x j))
    (g : (S → E) → F) (b : F → Bits) (zero : E) :
    Fast c b (fun x => g (f x)) := by
  let := Fintype.ofFinite E
  let z := g (fun _ => zero)
  have aux (s : Finset (S → E)) :
      Fast c b (fun x => if f x ∈ s then g (f x) else z) := by
    induction s using Finset.induction with
    | empty => simpa using (Fast.const (a := c) (b := b) z)
    | insert v s _ ih =>
      apply ((ha.vector f hf v).cond (Fast.const (g v)) ih).of_eq
      intro x
      by_cases h : f x = v
      · simp [h]
      simp [h]
  simpa using aux univ

end

/-!
## Input and output port order cannot be erased

Even for a single native gate, relabelling the pins while retaining
its arity, gate name, time and size fails the finite table test.
-/

theorem single_orders {g : G.Symbol} {j : J} {x : G.input g → ℕ} {y : G.output g → ℕ}
    (h : FitsTable (Wiring.gate (G := G) g).table
      (.last (.gate j g) rfl) x y) :
    x = position (G.input g) ∧ y = position (G.output g) := by
  obtain ⟨f, hn, ho⟩ := h.records
  change ({(0, f j, ⟨g, Sum.inl ∘ x⟩)} : Multiset (Node G ℕ ℕ)) =
    {(0, 0, ⟨g, Sum.inl ∘ position (G.input g)⟩)} at hn
  have he := (Prod.mk.inj (Prod.mk.inj (Multiset.singleton_inj.mp hn)).2).2
  have hi : (Sum.inl ∘ x : G.input g → Tip G ℕ ℕ) =
      Sum.inl ∘ position (G.input g) := by simpa using he
  refine ⟨funext fun i => Sum.inl.inj (congrFun hi i), ?_⟩
  funext i
  have hb := h.last.lt i
  have e := ho i
  simp only [Wiring.table, Wiring.gate, Rows.net, Net.index, diagram] at e
  rw [List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hb), List.getElem_ofFn,
    dite_eq_left hb] at e
  have hp : (Fintype.equivFin (G.output g)).symm ⟨y i, hb⟩ = i := by
    simpa using (Prod.mk.inj (Sum.inr.inj (Option.some.inj e))).2
  have h' := congrArg (Fintype.equivFin (G.output g)) hp
  rw [Equiv.apply_symm_apply] at h'
  exact congrArg Fin.val h'

end

section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## The ordered measurement word at the external pins
-/

section

variable {x : A → ℕ}

def symbols (hx : Numbering (A := A) x) (a : A → E) :=
  List.ofFn fun j => a (hx.rank.symm j)

theorem symbols_length (hx : Numbering (A := A) x) (a : A → E) :
    (symbols hx a).length = Fintype.card A := List.length_ofFn

theorem symbols_at (hx : Numbering (A := A) x) (a : A → E) (i : A) :
    (symbols hx a)[x i]? = some (a i) := by
  rw [symbols, List.getElem?_eq_getElem (by rw [List.length_ofFn]; exact hx.lt _),
    List.getElem_ofFn]
  change some (a (hx.rank.symm (hx.rank i))) = _
  rw [Equiv.symm_apply_apply]

theorem symbols_inj (hx : Numbering (A := A) x) : Function.Injective (symbols (E := E) hx) := by
  intro a b h
  funext i
  exact Option.some.inj ((symbols_at hx a i).symm.trans (h.symm ▸ symbols_at hx b i))

theorem symbols_eq (hx : Numbering (A := A) x) (a : A → E) {l : List E}
    (hl : l.length = Fintype.card A) (he : ∀ i, l[x i]? = some (a i)) :
    l = symbols hx a := by
  apply List.ext_getElem?
  intro j
  by_cases hj : j < Fintype.card A
  · obtain ⟨i, rfl⟩ := hx.cover hj
    rw [he, symbols_at hx]
  rw [List.getElem?_eq_none (by rwa [hl, ← not_lt]),
    List.getElem?_eq_none (by rwa [symbols_length, ← not_lt])]

end

/-!
## A fixed local rule on the consecutive rows of a classical word
-/

def groups (S : Ports) (f : (S → E) → F) (zero : E) (l : List E) :=
  (List.range (l.length / Fintype.card S)).map fun i =>
    f fun j => l[i * Fintype.card S + position S j]?.getD zero

theorem groups_length (S : Ports) (f : (S → E) → F) (zero : E) (l : List E) :
    (groups S f zero l).length = l.length / Fintype.card S := by
  rw [groups, List.length_map, List.length_range]

theorem groups_word (S : Ports) [Nonempty S] (f : (S → E) → F) (zero : E)
    {x : A → ℕ} (hx : Numbering (A := A) x) (a : grid A S → E) :
    groups S f zero (symbols (hx.blocks S) a) =
      symbols hx (fun i => f (fun j => a (i, j))) := by
  have hl : (symbols (hx.blocks S) a).length / Fintype.card S = Fintype.card A := by
    rw [symbols_length, grid_card, Nat.mul_div_cancel _ Fintype.card_pos]
  apply symbols_eq hx
  · exact (groups_length _ _ _ _).trans hl
  intro i
  rw [groups, hl, List.getElem?_map, List.getElem?_range (hx.lt i), Option.map_some]
  apply congrArg some
  apply congrArg f
  funext j
  have h := symbols_at (hx.blocks S) a (i, j)
  change (symbols (hx.blocks S) a)[x i * Fintype.card S + position S j]? = _ at h
  rw [h]
  rfl

end

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Polynomial time for a full local decoding pass
-/

section

theorem groups_fast [DecidableEq E] [Finite E] (S : Ports) [Nonempty S]
    {a : E → Bits} (ha : Tests a) (b : F → Bits) (f : (S → E) → F) (zero : E) :
    Fast (lists a) (lists b) (groups S f zero) := by
  have h := indices_fast.comp ((quotient_fast (Fintype.card S) Fintype.card_pos).comp
    (Fast.list_length a))
  let g (p : List E × ℕ) (j : S) := p.1[p.2 * Fintype.card S + position S j]?.getD zero
  have hg (j : S) : Fast (both (lists a) unary) a (fun p => g p j) :=
    Fast₂.getD.comp ((Fast₂.get a).comp Fast.fst
      (Fast₂.add.comp (Fast₂.mul.comp Fast.snd (Fast.const _)) (Fast.const _)))
      (Fast.const zero)
  have hv : Fast₂ (lists a) unary b (fun l i => f (g (l, i))) :=
    ha.table g hg f b zero
  exact h.map hv

variable [Fintype E]

def stride (a : E → Bits) := ∑ x, (2 * (a x).length + 2)

theorem list_bound (a : E → Bits) (l : List E) :
    (lists a l).length ≤ l.length * stride a + 1 := by
  induction l with
  | nil => simp
  | cons x l ih =>
    have h : 2 * (a x).length + 2 ≤ stride a :=
      Finset.single_le_sum (f := fun y => 2 * (a y).length + 2) (fun _ _ => Nat.zero_le _)
        (mem_univ x)
    rw [lists_cons, List.length_cons, Nat.succ_mul l.length]
    omega

end

/-!
## Timing, volume, space and external bit strings under relabelling
-/

section

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}

theorem Exchange.size (h : Exchange u v i o f g n) :
    u.net.events.length = n ∧ v.net.events.length = n := by
  simpa only [List.length_map, List.length_range] using
    And.intro h.left.length_eq h.right.length_eq

theorem Exchange.billing (h : Exchange u v i o f g n)
    {b : Entrance.Budget} {s : Net K L X Y} {k : ℕ} {ε : ℝ}
    (hs : b.Holds s u.net k ε) :
    v.net.events.Nodup ∧ v.net.Timed ∧ b.Holds s v.net k ε := by
  obtain ⟨ht, hw⟩ := h.sync.resources
  have he := h.size.1.trans h.size.2.symm
  exact ⟨List.Nodup.of_map g (h.right.nodup_iff.mpr List.nodup_range), ht,
    hw ▸ hs.space, h.clock ▸ hs.time, he ▸ hs.size⟩

theorem symbols_move {x : A → ℕ} {y : B → ℕ} (hx : Numbering (A := A) x)
    (hy : Numbering (A := B) y) (e : A ≃ B) (h : ∀ j, x j = y (e j)) (a : Wire A Q) :
    symbols hx a = symbols hy (move Q e a) := by
  apply symbols_eq
  · rw [symbols_length]
    exact Fintype.card_congr e
  intro j
  have he : y j = x (e.symm j) := by rw [h, Equiv.apply_symm_apply]
  rw [he, symbols_at hx]
  rfl

end

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
