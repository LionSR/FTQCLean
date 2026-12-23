/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Reader
import FTQCLean.FT.AharonovBenOr.Threshold.RepeatedInput.Threshold

/-!
# Addressed rows of raw inputs

Printing and parsing of the input conversions, whose digit depends on the address, through all
levels of the recursion.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

namespace Wiring

variable {p q : Wiring G} {R : ℕ → Wiring G} {h b k : ℕ}

/-!
## Addressed rows of fixed input and output widths and duration with different gate counts
-/

def base (R : ℕ → Wiring G) (i : ℕ) := ∑ j ∈ range i, (R j).size

def placed (w : ℕ) (R : ℕ → Wiring G) (b t : ℕ) (a : Leads G) (i : ℕ) :=
  (R i).run (b + base R i) t (shift (i * w) a)

structure Band (w d h : ℕ) (R : ℕ → Wiring G) (n : ℕ) (p : Wiring G) : Prop where
  inputs : p.inputs = n * w
  outputs : p.outputs = n * d
  ticks : p.ticks = h
  size : p.size = base R n
  gates : ∀ b t a, (p.run b t a).2 = ∑ i ∈ range n, (placed w R b t a i).2
  pin : ∀ b t a i j, i < n → j < d →
    (p.run b t a).1 (i * d + j) = (placed w R b t a i).1 j

theorem base_add (R : ℕ → Wiring G) (n k : ℕ) :
    base R (n + k) = base R n + base (fun j => R (n + j)) k :=
  sum_range_add _ _ _

theorem base_intervals (R : ℕ → Wiring G) (n b : ℕ) :
    ∑ i ∈ range n, interval (b + base R i) (R i).size = interval b (base R n) := by
  induction n with
  | zero => simp [base, interval]
  | succ n ih =>
    rw [sum_range_succ, ih, interval_join]
    simp only [base, sum_range_succ]

theorem placed_add (w : ℕ) (R : ℕ → Wiring G) (b t : ℕ) (a : Leads G) (n i : ℕ) :
    placed w R b t a (n + i) =
      placed w (fun j => R (n + j)) (b + base R n) t (shift (n * w) a) i := by
  have hs : shift ((n + i) * w) a = shift (i * w) (shift (n * w) a) := by
    funext j
    rw [shift, shift, shift, Nat.add_mul, Nat.add_assoc]
  simp only [placed, base_add R n i, hs, Nat.add_assoc]

theorem Band.first (hi : (R 0).inputs = w) (ho : (R 0).outputs = d)
    (ht : (R 0).ticks = h) : Band w d h R 1 (R 0) := by
  have zero (b t : ℕ) (a : Leads G) : placed w R b t a 0 = (R 0).run b t a := by
    have hz : shift 0 a = a := by funext j; simp only [shift, zero_add]
    simp only [placed, zero_mul, hz, base, range_zero, sum_empty, add_zero]
  refine ⟨by rw [one_mul]; exact hi, by rw [one_mul]; exact ho,
    ht, by simp [base], ?_, ?_⟩
  · intro b t a
    rw [sum_range_one, zero]
  intro b t a i j hil _
  rw [show i = 0 by omega, zero, zero_mul, zero_add]

/-!
## Concatenating and copying bands with verified offsets
-/

theorem Band.join (hp : Band w d h R n p)
    (hq : Band w d h (fun j => R (n + j)) m q) : Band w d h R (n + m) (p.par q) := by
  refine ⟨by rw [par, hp.inputs, hq.inputs, Nat.add_mul],
    by rw [par, hp.outputs, hq.outputs, Nat.add_mul],
    by rw [par, hp.ticks, hq.ticks, max_self],
    by rw [par, hp.size, hq.size, base_add], ?_, ?_⟩
  · intro b t a
    rw [sum_range_add]
    simp only [par, hp.inputs, hp.size, hp.gates, hq.gates, placed_add w R b t a n]
  intro b t a i j hi hj
  by_cases hv : i < n
  · have hl := Nat.mul_le_mul_right d (show i + 1 ≤ n from hv)
    rw [Nat.add_mul, one_mul] at hl
    have hu : i * d + j < n * d := by omega
    simpa only [par, hp.outputs, ite_eq_left hu] using hp.pin b t a i j hv hj
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hv)
  have he : (n + k) * d + j = n * d + (k * d + j) := by
    rw [Nat.add_mul, Nat.add_assoc]
  simp only [par, he, hp.inputs, hp.outputs, hp.size, placed_add w R b t a n,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]
  exact hq.pin _ t _ k j (by omega) hj

theorem Band.congr {S : ℕ → Wiring G} (hp : Band w d h R n p)
    (he : ∀ i, i < n → R i = S i) : Band w d h S n p := by
  have hb (i : ℕ) (hi : i ≤ n) : base R i = base S i := by
    refine sum_congr rfl fun j hj => ?_
    rw [he j ((mem_range.mp hj).trans_le hi)]
  have hs (b t : ℕ) (a : Leads G) (i : ℕ) (hi : i < n) :
      placed w R b t a i = placed w S b t a i := by
    rw [placed, placed, he i hi, hb i hi.le]
  refine ⟨hp.inputs, hp.outputs, hp.ticks, hp.size.trans (hb _ le_rfl), ?_, ?_⟩
  · intro b t a
    rw [hp.gates]
    refine sum_congr rfl fun i hi => ?_
    rw [hs b t a i (mem_range.mp hi)]
  intro b t a i j hi hj
  rw [hp.pin b t a i j hi hj, hs b t a i hi]

theorem Band.repeat (hp : Band w d h R n p) (e : ∀ j, R (n + j) = R j) (k : ℕ) :
    Band w d h R ((k + 1) * n) (p.copies k) := by
  induction k with
  | zero => rw [zero_add, one_mul]; exact hp
  | succ k ih =>
    rw [copies, Nat.succ_mul, Nat.add_comm _ n]
    exact hp.join (ih.congr fun i _ => (e i).symm)

end Wiring

/-!
## A fixed number of input digits and a variable number of protected sites
-/

def segments (l : ℕ → List (Token E)) (k : ℕ) : ℕ → List (Token E)
  | 0 => repeatFile k (l 0)
  | n + 1 => repeatFile k (l 0) ++ segments (fun i => l (1 + i)) k n ++ [adjacent]

theorem segments_fast (b : E → Bits) (l : ℕ → List (Token E)) (n : ℕ) :
    Fast unary (file b) (fun k => segments l k n) := by
  induction n generalizing l with
  | zero => exact repeat_fast b (l 0)
  | succ n ih =>
    exact Fast₂.append.comp (Fast₂.append.comp (repeat_fast _ (l 0))
      (ih fun i => l (1 + i))) (Fast.const _)

theorem flexible_repeat (b : E → Bits) :
    Fast₂ unary (file b) (file b) (fun k l => repeatFile k l) := by
  apply Fast₂.mk
  have hc := (fixed_copies unary 0).comp
    (Fast.fst (a := unary) (b := file b))
  have ho : Fast₂ (both unary (file b)) unary (file b) (fun x _ => x.2) :=
    Fast₂.mk (Fast.snd.comp Fast.fst)
  have hl := hc.flatMap ho
  refine Fast₂.append.comp (hl.of_eq ?_) ((fixed_copies _ adjacent).comp
    (Fast.pred.comp Fast.fst))
  rintro ⟨k, l⟩
  change (List.replicate k 0).flatMap (fun _ : ℕ => l) = (List.replicate k l).flatten
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.replicate_succ, List.flatMap_cons, List.flatten_cons, ih]

namespace Wiring

variable {p q : Wiring G} {R : ℕ → Wiring G} {h b k : ℕ}

theorem Band.uniform (hi : p.inputs = w) (ho : p.outputs = d)
    (ht : p.ticks = h) (k : ℕ) :
    Band w d h (fun _ => p) (k + 1) (p.copies k) := by
  have h0 := Band.first (R := fun _ => p) hi ho ht
  simpa only [Nat.mul_one] using h0.repeat (fun _ => rfl) k

theorem Band.block (hi : (R 0).inputs = w) (ho : (R 0).outputs = d)
    (ht : (R 0).ticks = h) (k : ℕ) :
    Band w d h (fun i => R (i / (k + 1))) (k + 1) ((R 0).copies k) :=
  (Band.uniform hi ho ht k).congr fun _ hv => congrArg R (Nat.div_eq_of_lt hv).symm

theorem Band.segments {l : ℕ → List (Token G.Symbol)} (hp : ∀ i, (R i).Parses (l i))
    (hi : ∀ i, (R i).inputs = w) (ho : ∀ i, (R i).outputs = d)
    (ht : ∀ i, (R i).ticks = h) (k n : ℕ) :
    ∃ p : Wiring G, p.Parses (CircuitCode.segments l (k + 1) n) ∧
      Band w d h (fun i => R (i / (k + 1))) ((n + 1) * (k + 1)) p := by
  have aux (R : ℕ → Wiring G) (i : ℕ) :
      R (1 + i / (k + 1)) = R ((k + 1 + i) / (k + 1)) := by
    rw [Nat.add_comm (k + 1) i, Nat.add_div_right _ (by omega), Nat.add_comm]
  induction n generalizing l R with
  | zero =>
    rw [zero_add, one_mul]
    exact ⟨_, (hp 0).copies k, Band.block (hi 0) (ho 0) (ht 0) k⟩
  | succ n ih =>
    obtain ⟨p, ha, hb⟩ := ih (R := fun i => R (1 + i)) (l := fun i => l (1 + i))
      (fun _ => hp _) (fun _ => hi _) (fun _ => ho _) (fun _ => ht _)
    rw [Nat.succ_mul, Nat.add_comm _ (k + 1)]
    exact ⟨_, ((hp 0).copies k).par ha, (Band.block (hi 0) (ho 0) (ht 0) k).join
      (hb.congr fun i _ => aux R i)⟩

end Wiring

/-!
## Parsing the periodic rows for each group of copies of one source letter
-/

section

variable [Nonempty X]

def portAt (X : Ports) [Nonempty X] (j : ℕ) : X :=
  (Fintype.equivFin X).symm ⟨j % Fintype.card X, Nat.mod_lt _ Fintype.card_pos⟩

theorem portAt_pos (j : X) (i : ℕ) :
    portAt X (i * Fintype.card X + position X j) = j := by
  refine (Fintype.equivFin X).injective ?_
  rw [portAt, Equiv.apply_symm_apply]
  apply Fin.ext
  change (_ + _) % _ = position X j
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ((natural_order X).lt j)]

def registerFile (l : X → List (Token E)) (a k : ℕ) :=
  repeatFile a (segments (l ∘ portAt X) k (Fintype.card X - 1))

theorem register_fast (b : E → Bits) (l : X → List (Token E)) :
    Fast₂ unary unary (file b) (registerFile l) :=
  (flexible_repeat b).comp Fast.fst ((segments_fast _ _ _).comp Fast.snd)

theorem register_parses {l : X → List (Token G.Symbol)} {R : X → Wiring G}
    (hp : ∀ i, (R i).Parses (l i))
    (hi : ∀ i, (R i).inputs = w) (ho : ∀ i, (R i).outputs = d)
    (ht : ∀ i, (R i).ticks = t) {a k : ℕ} (ha : 0 < a) (hk : 0 < k) :
    ∃ p : Wiring G, p.Parses (registerFile l a k) ∧
      Wiring.Band w d t (fun i => R (portAt X (i / k))) (a * (Fintype.card X * k)) p := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  obtain ⟨p, hp, hb⟩ := Wiring.Band.segments (l := l ∘ portAt X) (R := R ∘ portAt X)
    (fun _ => hp _) (fun _ => hi _) (fun _ => ho _) (fun _ => ht _) k (Fintype.card X - 1)
  rw [Nat.sub_add_cancel Fintype.card_pos] at hb
  refine ⟨_, hp.copies a, hb.repeat ?_ a⟩
  intro j
  change R (portAt X ((Fintype.card X * (k + 1) + j) / (k + 1))) = R (portAt X (j / _))
  rw [Nat.add_comm _ j, Nat.add_mul_div_right _ _ (by omega)]
  simp only [portAt, Nat.add_mod_right]

end

/-!
## Recovering a source digit from an address after recursive expansion
-/

section

open Entrance

theorem original_rank [Nonempty S] (r : ℕ) (x : A → ℕ) (i : region S r A) :
    regionOrder S r x i / Fintype.card S ^ r = x (original S r i) := by
  induction r generalizing A with
  | zero => rw [pow_zero, Nat.div_one]; rfl
  | succ r ih =>
    change (region S r (grid A S)).Carrier at i
    rw [pow_succ, ← Nat.div_div_eq_div_mul, regionOrder, ih (blocksOf S x) i]
    let j := original S r i
    change (x j.1 * Fintype.card S + position S j.2) / Fintype.card S = x j.1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
      Nat.div_eq_of_lt ((natural_order S).lt _), zero_add]

theorem selected_port [Nonempty S] [Nonempty X] (r : ℕ) (i : region S r (grid A X)) :
    portAt X (regionOrder S r (blocksOf X (position A)) i / Fintype.card S ^ r) =
      (original S r i).2 := by
  rw [original_rank]
  exact portAt_pos _ _

end

section

open InputMap
open CircuitCode.Wiring (placed base)

/-!
## Transporting individually addressed input maps through a panel
-/

section

variable {s : Finset X}
    {i : C → X × A} {o : D → X × B} {R : ℕ → Wiring H} {x : A → ℕ} {y : B → ℕ}
    {z : X → ℕ} {b : ℕ}

theorem index_prime (u : Net G I A B) (p : Plan Q A) (f : I → J) :
    (u.index f).primeInputs p = (u.primeInputs p).index f := by
  induction u with
  | gate => rfl
  | thenDo u v hu hv | both u v hu hv =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu, hv]
  | wires u i o hu =>
    rw [Net.index, Net.primeInputs, Net.primeInputs, Net.index, hu]

def DistinctRows (v : Net H J C D) (x : A → ℕ) (y : B → ℕ) (R : ℕ → Wiring H) (s : Finset X)
    (z : X → ℕ) (i : C → X × A) (o : D → X × B) (b : ℕ) :=
  ∃ e : Names J, e.map Prod.fst = ↑v.events ∧
    e.map Prod.snd = ∑ j ∈ s, interval (b + base R (z j)) (R (z j)).size ∧
    ∀ (f : J → ℕ), Assigns e f → ∀ t (a : Leads H),
      diagram (v.index f) t (fun k => a (z (i k).1 * Fintype.card A + x (i k).2)) =
        (fun k => (placed (Fintype.card A) R b t a (z (o k).1)).1 (y (o k).2),
          ∑ j ∈ s, (placed (Fintype.card A) R b t a (z j)).2)

theorem Describes.distinct {u : Net H I A B} {j : X}
    (h : Describes u x y (R (z j))) (tag : I → J) (b : ℕ) :
    DistinctRows (u.index tag) x y R {j} z (Prod.mk j) (Prod.mk j) b := by
  obtain ⟨e, he, hi, hu⟩ := h.names (b + base R (z j))
  refine ⟨e.map (Prod.map tag id), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, Net.events_index, ← Multiset.map_coe, ← he, Multiset.map_map]
    rfl
  · rw [Multiset.map_map, sum_singleton]
    exact hi
  intro f hf t a
  rw [CircuitCode.indexed, sum_singleton]
  exact hu (f ∘ tag) (hf.rename _ _) t (Wiring.shift (z j * Fintype.card A) a)

variable {v : Net H J C D}

theorem DistinctRows.side {w : Net H J U V} {l : U → X × A} {r : V → X × B}
    {d : Finset X} (h : DistinctRows v x y R s z i o b)
    (g : DistinctRows w x y R d z l r b) (hd : Disjoint s d) :
    DistinctRows (v.both w) x y R (s ∪ d) z (Sum.elim i l) (Sum.elim o r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  obtain ⟨e', he', hi', hw⟩ := g
  refine ⟨e + e', ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, he', Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hi', sum_union hd]
  intro f hf t a
  simp only [Net.index, diagram, Sum.elim_inl, Sum.elim_inr, hv f hf.left, hw f hf.right,
    sum_union hd]
  refine Prod.ext ?_ rfl
  funext j
  cases j <;> rfl

theorem DistinctRows.wires (h : DistinctRows v x y R s z i o b) (l : U ≃ C) (r : V ≃ D) :
    DistinctRows (v.wires l r) x y R s z (i ∘ l) (o ∘ r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  refine ⟨e, he, hi, ?_⟩
  intro f hf t a
  simp only [Net.index, diagram, Function.comp_apply, Equiv.apply_symm_apply, hv f hf]

end

/-!
## Parsing the expanded hardware rows with their actual initial operations
-/

section

variable {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} {R : ℕ → Wiring H} {x : A → ℕ} {y : B → ℕ}
    {z : X → ℕ} {b : ℕ}

variable (Z : Implementation (alphabet G) H m) (π : X → A → Q → Q)

def addressedInput (i : C → X × A) : Plan Q C :=
  some (fun k => π (i k).1 (i k).2)

theorem Tiling.distinct (g : Tiling u X s v i o)
    (h : ∀ j, Describes (Z.expand (u.primeInputs (some (π j)))) x y (R (z j)))
    (b : ℕ) :
    DistinctRows (Z.expand (v.primeInputs (addressedInput π i))) x y R s z i o b := by
  induction g with
  | leaf j tag =>
    rw [index_prime, index_expand]
    exact (h j).distinct _ _
  | side _ _ hd l r => exact l.side r hd
  | @wires C D U V s v i o _ l r hv =>
    have he : along (addressedInput π (i ∘ l)) l.symm = addressedInput π i := by
      simp only [along, addressedInput, Option.map_some]
      congr 1
      funext j
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
    rw [Net.primeInputs, he]
    exact hv.wires l r

theorem Tiling.addressed {p : Wiring H} (g : Tiling u X univ v i o)
    (h : ∀ j, Describes (Z.expand (u.primeInputs (some (π j)))) x y (R (z j)))
    (hy : Numbering (A := B) y) (hz : Numbering (A := X) z)
    (ht : Z.Fits t w)
    (hp : Wiring.Band (Fintype.card A) (Fintype.card B) (u.ticks * t) R (Fintype.card X) p) :
    Describes (Z.expand (v.primeInputs (addressedInput π i)))
      (productOrder (A := X) (B := A) z x ∘ i)
      (productOrder (A := X) (B := B) z y ∘ o) p := by
  obtain ⟨hi, ho, hd⟩ := g.dimensions
  rw [card_univ] at hi ho
  refine ⟨hp.inputs.trans hi.symm, hp.outputs.trans ho.symm, ?_, ?_⟩
  · rw [hp.ticks, ht.ticks_expand, Net.prime_ticks, hd]
  intro b
  obtain ⟨e, he, hj, hv⟩ := g.distinct Z π h b
  refine ⟨e, he, ?_, ?_⟩
  · rw [hj, hz.sum (fun j => interval (b + base R j) (R j).size),
      Wiring.base_intervals, hp.size]
  intro f hf t a
  change diagram _ _ (fun k => a (z (i k).1 * Fintype.card A + x (i k).2)) = _
  rw [hv f hf t a]
  refine Prod.ext ?_ ?_
  · funext k
    exact (hp.pin b t a _ _ (hz.lt (o k).1) (hy.lt (o k).2)).symm
  dsimp only
  rw [hz.sum (fun j => (placed (Fintype.card A) R b t a j).2), hp.gates]

end

end

/-!
## The expanded first clock uses the selected digit for every input copy
-/

section

open InputMap Entrance

variable [Nonempty X] {u : Net G I B B} {v : Net G J C D} {x : B → ℕ}
    (Z : Implementation (alphabet G) H m) (π : X → B → Q → Q)

def addressedFile (u : Net G I B B) (hx : Numbering (A := B) x) (j : X) :=
  expandFile Z (specify (u.primeInputs (some (π j))) hx hx)

structure Tags (X : Ports) [Nonempty X] (z : A → ℕ) (f : A → X) (a k : ℕ) : Prop where
  columns : 0 < a
  copies : 0 < k
  width : Fintype.card A = a * (Fintype.card X * k)
  digit : ∀ i, portAt X (z i / k) = f i

variable {z : A → ℕ} {f : A → X} {a k : ℕ}

theorem Tags.more [Nonempty S] (h : Tags X z f a k) :
    Tags X (blocksOf S z) (fun i => f i.1) a (k * Fintype.card S) := by
  refine ⟨h.columns, Nat.mul_pos h.copies Fintype.card_pos, ?_, ?_⟩
  · rw [grid_card, h.width, mul_assoc, mul_assoc]
  intro i
  rw [Nat.mul_comm k, ← Nat.div_div_eq_div_mul, blocksOf, productOrder,
    Nat.add_comm, Nat.add_mul_div_right _ _ Fintype.card_pos,
    Nat.div_eq_of_lt ((natural_order S).lt _), zero_add, h.digit]

theorem Tiling.choices {i : C → A × B} {o : D → A × B}
    (g : Tiling u A univ v i o) (hx : Numbering (A := B) x) (ht : Z.Fits t w)
    (hz : Numbering (A := A) z) (hf : Tags X z f a k) :
    let P := addressedInput (fun j => π (f j)) i
    ∃ p : Wiring H, p.Parses (registerFile (addressedFile Z π u hx) a k) ∧
      Describes (Z.expand (v.primeInputs P))
        (productOrder (A := A) (B := B) z x ∘ i)
        (productOrder (A := A) (B := B) z x ∘ o) p := by
  intro P
  have hh (j : X) := (expand_file Z (specified (u.primeInputs (some (π j))) hx hx)).parses
  choose R hp hd using hh
  have htick (j : X) : (R j).ticks = u.ticks * t := by
    rw [(hd j).ticks, ht.ticks_expand, Net.prime_ticks]
  obtain ⟨p, hp, hb⟩ := register_parses hp (fun j => (hd j).inputs)
    (fun j => (hd j).outputs) htick hf.columns hf.copies
  rw [← hf.width] at hb
  refine ⟨p, hp, g.addressed Z _ ?_ hx hz ht hb⟩
  intro j
  rw [hf.digit]
  exact hd _

end

/-!
## Preserving all later locations without any additional input conversion
-/

section

open InputMap

def ordinaryGate (G : Alphabet Q) (g : G.Symbol) :
    List (Token (alphabet G).Symbol) := [.inl ⟨g, none⟩]

def ordinaryFile (G : Alphabet Q) := replace (ordinaryGate G) 1

theorem Tiling.ordinary {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} (h : Tiling u X s v i o) :
    Tiling (u.primeInputs none) X s (v.primeInputs none) i o := by
  induction h with
  | leaf i t => rw [index_prime]; exact .leaf _ _
  | side _ _ hd l r => exact l.side r hd
  | wires _ i o h => exact h.wires i o

theorem Spells.ordinary {u : Net G I A B} {x y l} (h : Spells u x y l) :
    Spells (u.primeInputs none) x y (ordinaryFile G l) := by
  unfold ordinaryFile
  induction h with
  | gate j g =>
    rw [replace_gate]
    exact .gate _ _
  | seq _ _ h k =>
    rw [replace_serial]
    exact h.seq k
  | par _ _ h k =>
    rw [replace_adjacent]
    exact h.par k
  | wires _ i o h => exact h.wires i o
  | numbers _ i o h =>
    rw [replace_route, stretch_one, stretch_one]
    exact h.numbers i o
  | tiles _ p z i o h =>
    rw [replace_tiles]
    exact h.tiles p.ordinary z i o

theorem Describes.renamed {u : Net G I A B} {x y p} (h : Describes u x y p) (e : I → J) :
    Describes (u.index e) x y p := by
  refine ⟨h.inputs, h.outputs, by rw [Net.ticks_index, h.ticks], fun b => ?_⟩
  obtain ⟨a, ha, hi, hu⟩ := h.names b
  refine ⟨a.map (Prod.map e id), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, Net.events_index, ← Multiset.map_coe, ← ha, Multiset.map_map]
    rfl
  · rw [Multiset.map_map]
    exact hi
  intro f hf t a
  rw [CircuitCode.indexed]
  exact hu (f ∘ e) (hf.rename _ _) t a

end

section

open InputMap Entrance

/-!
## Physical syntax and hardware order for the measured computation on raw copies
-/

section

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)

def laterFile (G : Alphabet Q) (l : List (Token G.Symbol)) :=
  ordinaryFile (g.gates G) (digitFile g G l)

def RawRead (u : Net G J A B) (p : Plan T (grid A Y)) (x : A → ℕ) (y : B → ℕ)
    (l : List (Token (alphabet (g.gates G)).Symbol)) :=
  ∃ q : Wiring W, q.Parses (expandFile Z l) ∧
    Describes (Z.expand ((g.expand u).primeInputs p)) (blocksOf Y x) (blocksOf Y y) q

variable {g Z} {u : Net G I A B} {v : Net G I B C} {p : Plan T (grid A Y)}
    {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {l : List (Token (alphabet (g.gates G)).Symbol)}
    {r' : List (Token G.Symbol)}

theorem RawRead.index (h : RawRead g Z u p x y l) (e : I → J) :
    RawRead g Z (u.index e) p x y l := by
  obtain ⟨q, hq, hu⟩ := h
  refine ⟨q, hq, ?_⟩
  have he : g.expand (u.index e) = (g.expand u).index e := (digits g G).index u e
  rw [he, index_prime, index_expand]
  exact hu.renamed _

theorem RawRead.seq (h : RawRead g Z u p x y l) (k : Spells v y z r') :
    RawRead g Z (u.thenDo v) p x z (l ++ laterFile g G r' ++ [serial]) := by
  obtain ⟨q, hq, hu⟩ := h
  obtain ⟨r, hr, hv⟩ := (expand_file Z (digit_file g k).ordinary).parses
  refine ⟨q.seq r, ?_, hu.seq hv⟩
  rw [expandFile, replace_serial]
  exact hq.seq hr

theorem replace_segments (c : E → List (Token F)) (l : ℕ → List (Token E)) (k n : ℕ) :
    replace c 1 (segments l k n) = segments (fun i => replace c 1 (l i)) k n := by
  induction n generalizing l with
  | zero => rw [segments, replace_tiles, segments]
  | succ n ih =>
    rw [segments, replace_adjacent, replace_tiles, ih]
    rfl

theorem expand_register [Nonempty X] {H : Alphabet T} (Z : Implementation H W n)
    (l : X → List (Token H.Symbol)) (a k : ℕ) :
    expandFile Z (registerFile l a k) = registerFile (fun i => expandFile Z (l i)) a k := by
  rw [registerFile, expandFile, replace_tiles, replace_segments]
  rfl

end

/-!
## Digit-addressed hardware operations at the first recursive panel
-/

section

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)
    (a : Adapter T (words X Q)) (L : Reader G S m)

def fetchDigit (j : X) (i : grid S Y) (v : T) := g.embed (a.embed v j) i.2

def firstFile (j : X) :=
  specify ((g.expand L.body).primeInputs (some (fetchDigit (S := S) g a j)))
    ((natural_order S).blocks Y) ((natural_order S).blocks Y)

def copyPlan (S : Ports) (r : ℕ) (f : A → X) : Plan T (grid (region S r A) Y) :=
  some (fun i v => g.embed (a.embed v (f (original S r i.1))) i.2)

variable [Nonempty A] [Nonempty X] {z : A → ℕ} {f : A → X} {b k : ℕ}

theorem first_read (e : A ↪ J) (ht : Z.Fits t w)
    (hz : Numbering (A := A) z) (hf : Tags X z f b k) :
    RawRead g Z (L.panel e).net
      (some (fun i v => g.embed (a.embed v (f i.1.1)) i.2))
      (blocksOf S z) (blocksOf S z) (registerFile (firstFile g a L) b k) := by
  have h := Tiling.panel L.body (fun i => Prod.mk (e i))
  have hr := ((digits g G).tiles h).choices Z (fetchDigit (S := S) g a)
    ((natural_order S).blocks Y) ht hz hf
  obtain ⟨p, hp, he⟩ := hr
  erw [product_blocks (C := grid A S) (X := A) (A := S) Y z (position S) id] at he
  refine ⟨p, ?_, he⟩
  rw [expand_register]
  exact hp

end

section

variable (g : Adapter Q (words Y T)) {W : Alphabet T}
    (Z : Implementation (alphabet (g.gates G)) W n)
    (a : Adapter T (words X Q)) (L : Reader G S m)
    (P : Book G S m) (R : Reader G S m)

/-!
## The final pass prints the input conversions and the actual vote
-/

section

variable [Nonempty X]

def rawPass (b k : ℕ) (u : Buffer G.Symbol) :=
  registerFile (firstFile g a L) b k ++ laterFile g G (growFile P u.2.1) ++ [serial] ++
    laterFile g G (endFile P R u.1.2 u.2.2) ++ [serial]

variable [Nonempty A] [Nonempty B] {u : Net G J A B} {v : Terminal G J B}
    {x : A → ℕ} {y : B → ℕ} {f : A → X} {l d' : List (Token G.Symbol)} {b k : ℕ}

theorem raw_pass (e : A ↪ J) (ht : Z.Fits t w) (hf : Tags X x f b k)
    (hu : Spells u x y l) (hv : tailFile v y d') :
    RawRead g Z ((v.expand P R).finish (step P L e u))
      (copyPlan g a S 1 f) (blocksOf S x) (blocksOf S y)
      (rawPass g a L P R b k ((Fintype.card A, Fintype.card B), l, d')) := by
  have ha := (first_read g Z a L e ht hu.numbered.1 hf).seq (grow_file P hu)
  have he := hv.more P R hu.numbered.2
  rcases v with ⟨_ | v, e'⟩
  · exact ha.seq (v := (R.panel e').net) he
  exact ha.seq (v := (P.grow v).thenDo (R.panel e').net) he

end

/-!
## Addressed final-layer generation through arbitrary prior protection levels
-/

section

variable [Nonempty X] [Nonempty S] [Nonempty A] [Nonempty B]

theorem raw_recursive {u : Net G J A B} {v : Terminal G J B}
    {x : A → ℕ} {y : B → ℕ} {f : A → X} {l d' : List (Token G.Symbol)} {b k : ℕ}
    (e : A ↪ J) (ht : Z.Fits t w) (hf : Tags X x f b k)
    (hu : Spells u x y l) (hv : tailFile v y d') (r : ℕ) :
    RawRead g Z ((v.compile P R (r + 1)).finish (Entrance.compile P L (r + 1) e u))
      (copyPlan g a S (r + 1) f)
      (regionOrder S (r + 1) x) (regionOrder S (r + 1) y)
      (rawPass g a L P R b (k * Fintype.card S ^ r)
        ((pass P L R)^[r] ((Fintype.card A, Fintype.card B), l, d'))) := by
  induction r generalizing J A B k l d' with
  | zero =>
    rw [pow_zero, mul_one]
    exact raw_pass g Z a L P R e ht hf hu hv
  | succ r ih =>
    have h := (panel_file L e hu.numbered.1).seq (grow_file P hu)
    have h' := ih (L.below e) (hf.more (S := S)) h (hv.more P R hu.numbered.2)
    rw [grid_card, grid_card] at h'
    rw [pow_succ', ← Nat.mul_assoc, Function.iterate_succ_apply]
    exact h'

def rawProtected (r b d : ℕ) (l : List (Token G.Symbol)) :=
  rawPass g a L P R b (Fintype.card S ^ r)
    ((pass P L R)^[r] ((b * Fintype.card X, d * Fintype.card X), l, []))

theorem raw_protected [DecidableEq J] {u : Net G J (grid A X) (grid B X)}
    {l : List (Token G.Symbol)} (ht : Z.Fits t w)
    (hu : Spells u (blocksOf X (position A)) (blocksOf X (position B)) l) (r : ℕ) :
    RawRead g Z (physical P L R (r + 1) u) (selection S (r + 1) A a g)
      (regionOrder S (r + 1) (blocksOf X (position A)))
      (regionOrder S (r + 1) (blocksOf X (position B)))
      (rawProtected g a L P R r (Fintype.card A) (Fintype.card B) l) := by
  have hf : Tags X (blocksOf X (position A)) (fun i => i.2) (Fintype.card A) 1 := by
    refine ⟨Fintype.card_pos, Nat.one_pos, by rw [grid_card, mul_one], ?_⟩
    intro i
    rw [Nat.div_one]
    exact portAt_pos _ _
  have hx : Spells (front u) (blocksOf X (position A)) (blocksOf X (position B)) l :=
    hu.index _
  have hv : tailFile (Terminal.root G (Entrance.final J (grid A X) (grid B X)))
      (blocksOf X (position B)) [] := rfl
  have he := raw_recursive g Z a L P R (initial J (grid A X) (grid B X)) ht hf hx hv r
  rw [grid_card A X, grid_card B X, one_mul] at he
  have he' := he.index (address m (r + 1) ((J ⊕ grid A X) ⊕ grid B X))
  exact he'.index (addressed P L R (r + 1) u).enumerate

end

/-!
## Polynomial bit cost of the addressed pass and the growing panel widths
-/

section

variable [Nonempty X] [Nonempty S] (e : G.Symbol ≃ Fin r)
    (b : (alphabet (g.gates G)).Symbol → Bits)
    {c : E → Bits} {j : E → ℕ} {u : E → Buffer G.Symbol} {l : E → ℕ}

theorem later_fast :
    Fast (file (symbol e)) (file b) (laterFile g G) :=
  (replace_fast (fixed_gate e b (ordinaryGate (g.gates G))) 1).comp (digits_fast g G e)

theorem power_fast (s : ℕ) (hs : 0 < s) (hj : Fast c unary j)
    (hp : Bound (FinitePrecision.BitTime.length c) fun x => 2 ^ j x) :
    Fast c unary fun x => s ^ j x := by
  refine Fast.iterate (s := fun _ i => s ^ i) hj (Fast.const 1)
    (Fast₂.mul.comp (Fast.identity _) (Fast.const s))
    (fun _ _ _ => (pow_succ _ _).symm) (fixed_exp s hp) ?_
  intro x i hi
  rw [unary_length]
  exact Nat.pow_le_pow_right hs hi

theorem raw_pass_fast (hu : Fast c (memory (symbol e)) u)
    (hl : Fast c unary l) (hj : Fast c unary j)
    (hp : Bound (FinitePrecision.BitTime.length c) fun x => 2 ^ j x) :
    Fast c (file b) fun x => rawPass g a L P R (l x) (Fintype.card S ^ j x) (u x) := by
  have hw := (register_fast b (firstFile g a L)).comp hl
    (power_fast (Fintype.card S) Fintype.card_pos hj hp)
  have hc := (grow_fast P e).comp (Fast.fst.comp (Fast.snd.comp hu))
  have hd := (end_fast P R e).comp (Fast.snd.comp (Fast.fst.comp hu))
    (Fast.snd.comp (Fast.snd.comp hu))
  exact (serial_fast b).comp
    ((serial_fast b).comp hw ((later_fast g e b).comp hc)) ((later_fast g e b).comp hd)

theorem raw_fast {d : E → ℕ} {f : E → List (Token G.Symbol)}
    (hf : Fast c (file (symbol e)) f) (hl : Fast c unary l) (hd : Fast c unary d)
    (hj : Fast c unary j) (hp : Bound (FinitePrecision.BitTime.length c) fun x => 2 ^ j x) :
    Fast c (file b) fun x => rawProtected g a L P R (j x) (l x) (d x) (f x) := by
  have i := Fast₂.mul.comp hl (Fast.const (Fintype.card X))
  have o := Fast₂.mul.comp hd (Fast.const (Fintype.card X))
  have hu := levels_fast P L R e ((i.pair o).pair (hf.pair (Fast.const []))) hj hp
  exact raw_pass_fast g a L P R e b hu hl hj hp

end

end

end

/-!
## Parsing on arbitrary stacks forces conservation of the printed gate count
-/

namespace Wiring

def total (s : List (Wiring G)) := (s.map Wiring.size).sum

theorem total_next (s : List (Wiring G)) (x : Token G.Symbol) :
    total (next s x) = total s + count [x] ∨ next s x = [] := by
  rcases x with g | ⟨n, i, o⟩
  · left
    change 1 + total s = total s + 1
    exact Nat.add_comm _ _
  rw [count_routing, Nat.add_zero]
  rcases s with _ | ⟨q, _ | ⟨p, s⟩⟩
  · rcases n with _ | _ | _ | n <;> exact .inr rfl
  · rcases n with _ | _ | _ | n
    · exact .inr rfl
    · exact .inr rfl
    · exact .inl rfl
    exact .inr rfl
  rcases n with _ | _ | _ | n
  · left
    change p.size + q.size + total s = q.size + (p.size + total s)
    omega
  · left
    change p.size + q.size + total s = q.size + (p.size + total s)
    omega
  · exact .inl rfl
  exact .inr rfl

theorem total_fold (l : List (Token G.Symbol)) (s : List (Wiring G)) :
    total (l.foldl next s) = total s + count l ∨ total (l.foldl next s) ≤ count l := by
  induction l generalizing s with
  | nil => exact .inl (Nat.add_zero _).symm
  | cons x l ih =>
    have he : count (x :: l) = count [x] + count l := count_append [x] l
    rw [List.foldl_cons, he]
    rcases ih (next s x) with h | h
    · rw [h]
      rcases total_next s x with hx | hx
      · exact .inl (by rw [hx, Nat.add_assoc])
      rw [hx]
      change _ ∨ 0 + _ ≤ _
      omega
    exact .inr (h.trans (Nat.le_add_left _ _))

theorem Parses.count_eq {l : List (Token G.Symbol)} {p : Wiring G} (h : Parses l p) :
    count l = p.size := by
  have hc := total_fold l [{p with size := count l + 1}]
  rw [h] at hc
  change p.size + (count l + 1 + 0) = count l + 1 + 0 + count l ∨
    p.size + (count l + 1 + 0) ≤ count l at hc
  omega

end Wiring

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
