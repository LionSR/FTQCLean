/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.File.Protection
import FTQCLean.FT.AharonovBenOr.Printer.Names.Obstruction

/-!
# The reader of a printed circuit

A deterministic reader recovers the network, its gate positions and its ideal channel from the file;
the parameter of a gate can be visible in one probability.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Read physical pins, times and gate addresses from the postfix file
-/

abbrev Leads (G : Alphabet Q) := ℕ → Tip G ℕ ℕ

abbrev Drawing (G : Alphabet Q) := Leads G × Multiset (Node G ℕ ℕ)

/-- The first two arguments of `run` are the next unused gate number
and the starting tick. Only entries below `outputs` are visible. -/
structure Wiring (G : Alphabet Q) where
  inputs : ℕ
  outputs : ℕ
  ticks : ℕ
  size : ℕ
  run : ℕ → ℕ → Leads G → Drawing G

namespace Wiring

def gate (g : G.Symbol) : Wiring G where
  inputs := Fintype.card (G.input g)
  outputs := Fintype.card (G.output g)
  ticks := 1
  size := 1
  run b t a :=
    (fun j =>
      if h : j < Fintype.card (G.output g) then
        .inr (b, ⟨g, (Fintype.equivFin (G.output g)).symm ⟨j, h⟩⟩)
      else .inl 0,
      {(t, b, ⟨g, a ∘ position (G.input g)⟩)})

def seq (p q : Wiring G) : Wiring G where
  inputs := p.inputs
  outputs := q.outputs
  ticks := p.ticks + q.ticks
  size := p.size + q.size
  run b t a :=
    let x := p.run b t a
    let y := q.run (b + p.size) (t + p.ticks) x.1
    (y.1, x.2 + y.2)

def shift (n : ℕ) (a : Leads G) : Leads G := fun j => a (n + j)

def par (p q : Wiring G) : Wiring G where
  inputs := p.inputs + q.inputs
  outputs := p.outputs + q.outputs
  ticks := max p.ticks q.ticks
  size := p.size + q.size
  run b t a :=
    let x := p.run b t a
    let y := q.run (b + p.size) t (shift p.inputs a)
    (fun i => if i < p.outputs then x.1 i else y.1 (i - p.outputs), x.2 + y.2)

def route (p : Wiring G) (i o : List ℕ) : Wiring G :=
  { p with run := fun b t a =>
    let x := p.run b t (fun j => a (i.idxOf j))
    (fun j => x.1 (o[j]?.getD 0), x.2) }

def next : List (Wiring G) → Token G.Symbol → List (Wiring G)
  | s, .inl g => gate g :: s
  | q :: p :: s, .inr (0, _, _) => p.seq q :: s
  | q :: p :: s, .inr (1, _, _) => p.par q :: s
  | p :: s, .inr (2, i, o) => p.route i o :: s
  | _, _ => []

def Parses (l : List (Token G.Symbol)) (p : Wiring G) :=
  ∀ s, l.foldl next s = p :: s

theorem Parses.unique {l : List (Token G.Symbol)} {p q : Wiring G}
    (h : Parses l p) (g : Parses l q) : p = q :=
  (List.cons.inj ((h []).symm.trans (g []))).1

end Wiring

namespace Wiring

/-!
## Reading a fully expanded panel of identical gates or circuits
-/

section

variable {l k : List (Token G.Symbol)} {p q : Wiring G}

theorem Parses.seq (h : Parses l p) (g : Parses k q) :
    Parses (l ++ k ++ [serial]) (p.seq q) := by
  intro s
  rw [List.foldl_append, List.foldl_append, h s, g _]
  rfl

theorem Parses.par (h : Parses l p) (g : Parses k q) :
    Parses (l ++ k ++ [adjacent]) (p.par q) := by
  intro s
  rw [List.foldl_append, List.foldl_append, h s, g _]
  rfl

theorem Parses.route (h : Parses l p) (i o : List ℕ) :
    Parses (l ++ [permute i o]) (p.route i o) := by
  intro s
  rw [List.foldl_append, h s]
  rfl

/-- There are `n + 1` copies including the leftmost one. -/
def copies (p : Wiring G) : ℕ → Wiring G
  | 0 => p
  | n + 1 => p.par (copies p n)

theorem Parses.layers (h : Parses l p) (n : ℕ) (s : List (Wiring G)) :
    (List.replicate n l).flatten.foldl next s = List.replicate n p ++ s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, List.foldl_append, h s, ih,
      List.replicate_succ', List.append_assoc]
    rfl

theorem parallel_stack (p : Wiring G) (n : ℕ) (s : List (Wiring G)) :
    (List.replicate n adjacent).foldl next (List.replicate (n + 1) p ++ s) =
      p.copies n :: s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ' (a := adjacent), List.foldl_append, List.replicate_succ',
      List.append_assoc, ih]
    rfl

theorem Parses.copies (h : Parses l p) (n : ℕ) :
    Parses (repeatFile (n + 1) l) (p.copies n) := by
  intro s
  rw [repeatFile, List.foldl_append, h.layers]
  exact parallel_stack p n s

theorem copy_counts (p : Wiring G) (n : ℕ) :
    (p.copies n).inputs = (n + 1) * p.inputs ∧
    (p.copies n).outputs = (n + 1) * p.outputs ∧
    (p.copies n).ticks = p.ticks ∧ (p.copies n).size = (n + 1) * p.size := by
  induction n with
  | zero => simp [copies]
  | succ n ih =>
    simp only [copies, par, ih.1, ih.2.1, ih.2.2.1, ih.2.2.2, max_self]
    have add (x : ℕ) : x + (n + 1) * x = (n + 1 + 1) * x := by
      rw [Nat.add_mul (n + 1) 1, one_mul, Nat.add_comm x]
    exact ⟨add _, add _, trivial, add _⟩

end

/-!
## Pin and gate formulas for an arbitrary row of a printed panel
-/

def row (p : Wiring G) (b t : ℕ) (a : Leads G) (i : ℕ) :=
  p.run (b + i * p.size) t (shift (i * p.inputs) a)

theorem row_zero (p : Wiring G) (b t : ℕ) (a : Leads G) :
    p.row b t a 0 = p.run b t a := by
  have h : shift 0 a = a := by
    funext j
    exact congrArg a (Nat.zero_add j)
  simp only [row, zero_mul, add_zero, h]

theorem row_succ (p : Wiring G) (b t : ℕ) (a : Leads G) (i : ℕ) :
    p.row b t a (i + 1) = p.row (b + p.size) t (shift p.inputs a) i := by
  have h : shift (p.inputs + i * p.inputs) a = shift (i * p.inputs) (shift p.inputs a) := by
    funext j
    exact congrArg a (Nat.add_assoc _ _ j)
  simp only [row, h, Nat.succ_mul, add_assoc, Nat.add_comm (i * p.size) p.size,
    Nat.add_comm (i * p.inputs) p.inputs]

theorem panel_gates (p : Wiring G) (n b t : ℕ) (a : Leads G) :
    ((p.copies n).run b t a).2 = ∑ i ∈ range (n + 1), (p.row b t a i).2 := by
  induction n generalizing b a with
  | zero => simp [copies, row_zero]
  | succ n ih =>
    rw [sum_range_succ', add_comm _ (p.row b t a 0).2, row_zero]
    change (p.run b t a).2 + ((p.copies n).run (b + p.size) t (shift p.inputs a)).2 = _
    rw [ih]
    simp only [row_succ]

theorem panel_pin (p : Wiring G) (n b t : ℕ) (a : Leads G)
    {i j : ℕ} (hi : i < n + 1) (hj : j < p.outputs) :
    ((p.copies n).run b t a).1 (i * p.outputs + j) = (p.row b t a i).1 j := by
  induction n generalizing i b a with
  | zero =>
    have he : i = 0 := by omega
    simp only [he, copies, row_zero, zero_mul, zero_add]
  | succ n ih =>
    cases i with
    | zero =>
      simp only [copies, par, zero_mul, zero_add, ite_eq_left hj, row_zero]
    | succ i =>
      have he : (i + 1) * p.outputs + j = p.outputs + (i * p.outputs + j) := by
        rw [Nat.succ_mul, Nat.add_comm (i * p.outputs), Nat.add_assoc]
      simp only [copies, par, he, ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)),
        Nat.add_sub_cancel_left, row_succ]
      exact ih _ _ (by omega)

end Wiring

/-!
## Names used by the reader coincide with one interval of gate positions
-/

section

def interval (b n : ℕ) : Multiset ℕ := ↑(List.range' b n)

theorem interval_join (b m n : ℕ) :
    interval b m + interval (b + m) n = interval b (m + n) := by
  unfold interval
  rw [Multiset.coe_add]
  exact congrArg ((↑) : List ℕ → Multiset ℕ)
    (by simpa only [one_mul] using (List.range'_append (s := b) (m := m) (n := n) (step := 1)))

theorem interval_panels (b n m : ℕ) :
    ∑ i ∈ range m, interval (b + i * n) n = interval b (m * n) := by
  induction m with
  | zero => simp [interval]
  | succ m ih =>
    rw [sum_range_succ, ih, interval_join, Nat.succ_mul]

theorem Numbering.sum {z : X → ℕ} (h : Numbering (A := X) z)
    {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    ∑ i, f (z i) = ∑ i ∈ range (Fintype.card X), f i := by
  refine sum_bij (fun i _ => z i) (fun i _ => mem_range.mpr (h.lt i))
    (fun _ _ _ _ e => h.inj e) ?_ (fun _ _ => rfl)
  intro j hj
  let k := (⟨j, mem_range.mp hj⟩ : Fin (Fintype.card X))
  exact ⟨h.rank.symm k, mem_univ _, congrArg Fin.val (h.rank.apply_symm_apply k)⟩

abbrev Names (J : Type) := Multiset (J × ℕ)

def Assigns (e : Names J) (f : J → ℕ) := ∀ p ∈ e, f p.1 = p.2

variable {e d : Names J} {f : J → ℕ}

theorem Assigns.left (h : Assigns (e + d) f) : Assigns e f :=
  fun p hp => h p (Multiset.mem_add.mpr (Or.inl hp))

theorem Assigns.right (h : Assigns (e + d) f) : Assigns d f :=
  fun p hp => h p (Multiset.mem_add.mpr (Or.inr hp))

theorem Assigns.rename (e : Names I) (a : I → J)
    (h : Assigns (e.map (Prod.map a id)) f) : Assigns e (f ∘ a) :=
  fun p hp => h _ (Multiset.mem_map.mpr ⟨p, hp, rfl⟩)

end

/-!
## A correspondence between printed gate positions and physical occurrences
-/

section

structure Describes (u : Net G J A B) (x : A → ℕ) (y : B → ℕ) (p : Wiring G) : Prop where
  inputs : p.inputs = Fintype.card A
  outputs : p.outputs = Fintype.card B
  ticks : p.ticks = u.ticks
  names : ∀ b, ∃ e : Names J, e.map Prod.fst = ↑u.events ∧ e.map Prod.snd = interval b p.size ∧
    ∀ (f : J → ℕ), Assigns e f → ∀ t a,
      diagram (u.index f) t (a ∘ x) =
        ((p.run b t a).1 ∘ y, (p.run b t a).2)

theorem gate_description (j : J) (g : G.Symbol) :
    Describes (Net.gate (G := G) j g) (position _) (position _) (Wiring.gate g) := by
  refine ⟨rfl, rfl, rfl, fun b => ⟨{(j, b)}, ?_, ?_, ?_⟩⟩
  · rw [Multiset.map_singleton]
    rfl
  · rw [Multiset.map_singleton]
    rfl
  intro f hf t a
  have hj : f j = b := hf (j, b) (Multiset.mem_singleton_self _)
  simp only [Net.index, diagram, Wiring.gate, hj]
  refine Prod.ext ?_ rfl
  funext i
  dsimp only [Function.comp_apply]
  rw [dite_eq_left ((natural_order (G.output g)).lt i)]
  simp only [position, Fin.eta, Equiv.symm_apply_apply]

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Describes.seq {v : Net G J B C} {z : C → ℕ} {q : Wiring G}
    (h : Describes u x y p) (g : Describes v y z q) :
    Describes (u.thenDo v) x z (p.seq q) := by
  refine ⟨h.inputs, g.outputs, congrArg₂ Nat.add h.ticks g.ticks, fun b => ?_⟩
  obtain ⟨e, he, hi, hu⟩ := h.names b
  obtain ⟨d, hd, hj, hv⟩ := g.names (b + p.size)
  refine ⟨e + d, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, hd, Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hj, interval_join]
    rfl
  intro f hf t a
  simp only [Net.index, diagram, Net.ticks_index, hu f hf.left, hv f hf.right, Wiring.seq, h.ticks]

theorem Describes.wires (h : Describes u x y p) (i : C ≃ A) (o : D ≃ B) :
    Describes (u.wires i o) (x ∘ i) (y ∘ o) p := by
  refine ⟨h.inputs.trans (Fintype.card_congr i.symm), h.outputs.trans (Fintype.card_congr o.symm),
    h.ticks, fun b => ?_⟩
  obtain ⟨e, he, hi, hu⟩ := h.names b
  refine ⟨e, he, hi, ?_⟩
  intro f hf t a
  have hx : (fun j => (a ∘ (x ∘ i)) (i.symm j)) = a ∘ x := by
    funext j
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  rw [Net.index, diagram, hx, hu f hf]
  rfl

end

section

variable {u : Net G I A B} {v : Net G J C D} {s : Finset X}
    {i : C → X × A} {o : D → X × B} {p : Wiring G} {x : A → ℕ} {y : B → ℕ}

/-!
## Physical panels with arbitrary placement of the individual rows
-/

theorem Tiling.dimensions (h : Tiling u X s v i o) :
    Fintype.card C = s.card * Fintype.card A ∧ Fintype.card D = s.card * Fintype.card B ∧
      v.ticks = u.ticks := by
  have hw (A B : Ports) : Fintype.card (LevelReduction.side A B) =
      Fintype.card A + Fintype.card B := Fintype.card_sum
  induction h with
  | leaf =>
    simp only [card_singleton, one_mul, Net.ticks_index, and_self]
  | side _ _ hd l r =>
    simp only [hw, l.1, l.2.1, l.2.2, r.1, r.2.1, r.2.2, Finset.card_union_of_disjoint hd,
      Nat.add_mul, Net.ticks, max_self, and_self]
  | wires _ a b h =>
    exact ⟨(Fintype.card_congr a).trans h.1, (Fintype.card_congr b).trans h.2.1, h.2.2⟩

def Panels (v : Net G J C D) (x : A → ℕ) (y : B → ℕ) (p : Wiring G) (s : Finset X)
    (z : X → ℕ) (i : C → X × A) (o : D → X × B) (b : ℕ) :=
  ∃ e : Names J, e.map Prod.fst = ↑v.events ∧
    e.map Prod.snd = ∑ j ∈ s, interval (b + z j * p.size) p.size ∧
    ∀ (f : J → ℕ), Assigns e f → ∀ t (a : Leads G),
      diagram (v.index f) t (fun k => a (z (i k).1 * p.inputs + x (i k).2)) =
        (fun k => (p.row b t a (z (o k).1)).1 (y (o k).2),
          ∑ j ∈ s, (p.row b t a (z j)).2)

theorem Describes.panel (h : Describes u x y p) (z : X → ℕ)
    (j : X) (tag : I → J) (b : ℕ) :
    Panels (u.index tag) x y p {j} z (Prod.mk j) (Prod.mk j) b := by
  obtain ⟨e, he, hi, hu⟩ := h.names (b + z j * p.size)
  refine ⟨e.map (Prod.map tag id), ?_, ?_, ?_⟩
  · rw [Multiset.map_map, Net.events_index, ← Multiset.map_coe, ← he, Multiset.map_map]
    rfl
  · rw [Multiset.map_map, sum_singleton]
    exact hi
  intro f hf t a
  rw [indexed, sum_singleton]
  exact hu (f ∘ tag) (hf.rename _ _) t (Wiring.shift (z j * p.inputs) a)

/-!
## Composition of the disjoint rows, in any order
-/

section

variable {z : X → ℕ} {b : ℕ}

theorem Panels.side {w : Net G J U V} {l : U → X × A} {r : V → X × B} {d : Finset X}
    (h : Panels v x y p s z i o b) (g : Panels w x y p d z l r b) (hd : Disjoint s d) :
    Panels (v.both w) x y p (s ∪ d) z (Sum.elim i l) (Sum.elim o r) b := by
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

theorem Panels.wires (h : Panels v x y p s z i o b) (l : U ≃ C) (r : V ≃ D) :
    Panels (v.wires l r) x y p s z (i ∘ l) (o ∘ r) b := by
  obtain ⟨e, he, hi, hv⟩ := h
  refine ⟨e, he, hi, ?_⟩
  intro f hf t a
  simp only [Net.index, diagram, Function.comp_apply, Equiv.apply_symm_apply, hv f hf]

theorem Tiling.panels (h : Tiling u X s v i o) (g : Describes u x y p)
    (z : X → ℕ) (b : ℕ) : Panels v x y p s z i o b := by
  induction h with
  | leaf j tag => exact g.panel z j tag b
  | side _ _ hd l r => exact l.side r hd
  | wires _ i o h => exact h.wires i o

end

/-!
## The full panel reconstructs the disjoint union with the right gate numbers
-/

theorem Describes.tiles (h : Describes u x y p) (hy : Numbering (A := B) y)
    (g : Tiling u X univ v i o) {z : X → ℕ} (hz : Numbering (A := X) z)
    (hn : Fintype.card X = n + 1) :
    Describes v (productOrder (A := X) (B := A) z x ∘ i)
      (productOrder (A := X) (B := B) z y ∘ o) (p.copies n) := by
  obtain ⟨hi, ho, ht⟩ := g.dimensions
  obtain ⟨hp, hq, hr, hs⟩ := p.copy_counts n
  rw [card_univ, hn] at hi ho
  refine ⟨by rw [hp, h.inputs, hi], by rw [hq, h.outputs, ho],
    hr.trans (h.ticks.trans ht.symm), fun b => ?_⟩
  obtain ⟨e, he, hj, hv⟩ := g.panels h z b
  refine ⟨e, he, ?_, ?_⟩
  · rw [hj, hz.sum (fun j => interval (b + j * p.size) p.size), interval_panels, hn, hs]
  intro f hf t a
  have ha : a ∘ (productOrder (A := X) (B := A) z x ∘ i) =
      (fun k => a (z (i k).1 * p.inputs + x (i k).2)) := by
    rw [h.inputs]
    rfl
  rw [ha, hv f hf t a]
  refine Prod.ext ?_ ?_
  · funext k
    have hk : z (o k).1 < n + 1 := by rw [← hn]; exact hz.lt _
    have hl : y (o k).2 < p.outputs := by rw [h.outputs]; exact hy.lt _
    change (p.row b t a (z (o k).1)).1 (y (o k).2) =
      ((p.copies n).run b t a).1 (z (o k).1 * Fintype.card B + y (o k).2)
    rw [← h.outputs]
    exact (p.panel_pin n b t a hk hl).symm
  dsimp only
  rw [hz.sum (fun j => (p.row b t a j).2), hn, p.panel_gates]

end

/-!
## Effect of every declared route on the ordered terminals
-/

section

theorem Numbering.cover {x : A → ℕ} (h : Numbering (A := A) x)
    {j : ℕ} (hj : j < Fintype.card A) : ∃ i, x i = j :=
  ⟨h.rank.symm ⟨j, hj⟩, congrArg Fin.val (h.rank.apply_symm_apply ⟨j, hj⟩)⟩

theorem RouteFor.inverse {a x : A → ℕ} {i : List ℕ} (h : RouteFor (A := A) a x i)
    (hx : Numbering (A := A) x) (j : A) : i.idxOf (x j) = a j := by
  have hm : x j ∈ i := List.mem_of_getElem? (h.atPort j)
  have ht := List.idxOf_lt_length_iff.mpr hm
  rw [h.size] at ht
  obtain ⟨k, hk⟩ := h.order.cover ht
  have he := h.atPort k
  rw [hk, List.getElem?_idxOf hm] at he
  exact hk.symm.trans (congrArg a (hx.inj (Option.some.inj he).symm))

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Describes.route {c : A → ℕ} {d : B → ℕ} {i o : List ℕ}
    (h : Describes u x y p) (hx : Numbering (A := A) x)
    (hi : RouteFor (A := A) c x i) (ho : RouteFor (A := B) d y o) :
    Describes u c d (p.route i o) := by
  refine ⟨h.inputs, h.outputs, h.ticks, fun b => ?_⟩
  obtain ⟨e, he, hj, hu⟩ := h.names b
  refine ⟨e, he, hj, ?_⟩
  intro f hf t a
  let a' : Leads G := fun j => a (i.idxOf j)
  have ha : a ∘ c = a' ∘ x := by
    funext j
    exact congrArg a (hi.inverse hx j).symm
  rw [ha, hu f hf t a']
  refine Prod.ext ?_ rfl
  funext j
  change (p.run b t a').1 (y j) = (p.run b t a').1 (o[d j]?.getD 0)
  rw [ho.atPort]
  rfl

end

end

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Reading permutations from a numbered circuit file
-/

def Aligned (i : A ≃ B) := ∀ x, position B (i x) = position A x

theorem Aligned.refl (A : Ports) : Aligned (Equiv.refl A) := fun _ => rfl

theorem Aligned.unique {i j : A ≃ B} (h : Aligned i) (g : Aligned j) : i = j :=
  Equiv.ext fun x => (natural_order B).inj ((h x).trans (g x).symm)

theorem of_order {a : A → ℕ} {b : B → ℕ} (ha : Numbering (A := A) a)
    (hb : Numbering (A := B) b) (i : A ≃ B) (hi : ∀ x, b (i x) = a x)
    (h : order A a = order B b) : Aligned i := by
  intro x
  rw [← (port_order b).inverse hb (i x), ← (port_order a).inverse ha x, h, hi]

theorem Aligned.wires {i : A ≃ B} (hi : Aligned i) {j : C ≃ A} {k : D ≃ B}
    (h : portMap j = portMap k) : Aligned ((j.trans i).trans k.symm) := by
  refine of_order ((natural_order A).along j) ((natural_order B).along k) _ ?_ h
  intro x
  simp only [Function.comp_apply, Equiv.trans_apply, Equiv.apply_symm_apply, hi (j x)]

theorem Aligned.sum {i : A ≃ B} {j : C ≃ D} (hi : Aligned i) (hj : Aligned j)
    (h : portSum A C = portSum B D) :
    Aligned (A := side A C) (B := side B D) (Equiv.sumCongr i j) := by
  refine of_order ((natural_order A).side (natural_order C))
    ((natural_order B).side (natural_order D)) _ ?_ h
  rintro (x | x)
  · exact hi x
  change Fintype.card B + position D (j x) = Fintype.card A + position C x
  rw [Fintype.card_congr i, hj]

/-!
## The Kraus interpretation respects relabelled wires and indices
-/

section

def Relates (k : Device Q A B) (l : Device Q C D) (i : A ≃ C) (o : B ≃ D) :=
  ∃ e : k.Index ≃ l.Index, ∀ j,
    k.op j = (l.op (e j)).submatrix (move Q o) (move Q i)

theorem Relates.refl (k : Device Q A B) :
    Relates k k (Equiv.refl _) (Equiv.refl _) :=
  ⟨Equiv.refl _, fun _ => rfl⟩

variable {k : Device Q A B} {l : Device Q C D} {i : A ≃ C} {o : B ≃ D}

theorem Relates.seq {u : Device Q B S} {v : Device Q D T} {p : S ≃ T}
    (h : Relates k l i o) (g : Relates u v o p) : Relates (u.comp k) (v.comp l) i p := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.prodCongr f e, fun j => ?_⟩
  change u.op j.1 * k.op j.2 = (v.op (f j.1) * l.op (e j.2)).submatrix _ _
  rw [hf, he, Matrix.submatrix_mul_equiv]

theorem Relates.par {u : Device Q S X} {v : Device Q T Y} {p : S ≃ T} {q : X ≃ Y}
    (h : Relates k l i o) (g : Relates u v p q) :
    Relates (tensorDevice k u) (tensorDevice l v) (Equiv.sumCongr i p) (Equiv.sumCongr o q) := by
  obtain ⟨e, he⟩ := h
  obtain ⟨f, hf⟩ := g
  refine ⟨Equiv.prodCongr e f, fun j => ?_⟩
  change (k.op j.1 ⊗ₖ u.op j.2).submatrix (split B X Q) (split A S Q) = _
  rw [he, hf]
  rfl

theorem Relates.wires (h : Relates k l i o) (a : S ≃ A) (b : X ≃ B) (c : T ≃ C) (d : Y ≃ D) :
    Relates (k.reindex (move Q a) (move Q b)) (l.reindex (move Q c) (move Q d))
      ((a.trans i).trans c.symm) ((b.trans o).trans d.symm) := by
  obtain ⟨e, he⟩ := h
  refine ⟨e, fun j => ?_⟩
  have aux {U V Z R : Ports} (p : U ≃ V) (s : V ≃ Z) (t : R ≃ Z) (x : Wire U Q) :
      move Q t (move Q ((p.trans s).trans t.symm) x) = move Q s (move Q p x) := by
    funext z
    simp [move]
  apply Matrix.ext
  intro x y
  simp only [KrausFamily.reindex_op, Matrix.submatrix_apply, aux]
  rw [he j]
  rfl

theorem Relates.equal {u v : Device Q A B}
    (h : Relates u v (Equiv.refl _) (Equiv.refl _)) : u.map = v.map := by
  obtain ⟨e, he⟩ := h
  apply LinearMap.ext
  intro ρ
  rw [KrausFamily.map_apply, KrausFamily.map_apply]
  refine Fintype.sum_equiv e _ _ (fun i => ?_)
  rw [he]
  rfl

end

/-!
## The bit file determines the ideal channel even across hidden port types
-/

def Conforms (u : Net G J A B) (v : Net G I C D) :=
  ∃ (i : A ≃ C) (o : B ≃ D), Aligned i ∧ Aligned o ∧ Relates u.ideal v.ideal i o

theorem conforms {u : Net G J A B} {v : Net G I C D}
    (h : ordered u = ordered v) : Conforms u v := by
  induction u generalizing C D with
  | gate j g =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.gate.injEq] at h
    subst g
    exact ⟨_, _, .refl _, .refl _, Relates.refl _⟩
  | thenDo u u' hu hv =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.thenDo.injEq] at h
    obtain ⟨i, j, hi, hj, hk⟩ := hu h.1
    obtain ⟨j', o, hj', ho, hl⟩ := hv h.2
    obtain rfl := hj.unique hj'
    refine ⟨_, _, hi, ho, ?_⟩
    rw [Net.ideal, Net.ideal, Net.run, Net.run]
    exact hk.seq hl
  | both u u' hu hv =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.both.injEq] at h
    obtain ⟨i, j, hi, hj, hk⟩ := hu h.1
    obtain ⟨a, b, ha, hb, hl⟩ := hv h.2.1
    refine ⟨_, _, hi.sum ha h.2.2.1, hj.sum hb h.2.2.2, ?_⟩
    rw [Net.ideal, Net.ideal, Net.run, Net.run]
    exact hk.par hl
  | wires u a b hu =>
    cases v <;> simp only [ordered, reduceCtorEq, Tree.wires.injEq] at h
    obtain ⟨i, j, hi, hj, hk⟩ := hu h.1
    refine ⟨_, _, hi.wires h.2.1, hj.wires h.2.2, ?_⟩
    rw [Net.ideal, Net.ideal, Net.run, Net.run]
    exact hk.wires _ _ _ _

theorem same_ideal {u : Net G J A B} {v : Net G I A B}
    {a : G.Symbol → Bits} (ha : Function.Injective (file a))
    (h : file a (encode u) = file a (encode v)) : u.ideal.map = v.ideal.map := by
  have he := congrArg (fun t => List.foldl push [] t) (ha h)
  simp only [parse, List.cons.injEq, and_true] at he
  obtain ⟨i, j, hi, hj, hk⟩ := conforms he
  rw [hi.unique (.refl _), hj.unique (.refl _)] at hk
  exact hk.equal

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

open Turing StateTransition FinitePrecision.BitTime

variable {α β L J : Type} {n m k : ℕ}

open LevelReduction CircuitCode

/-!
## A single-event probability identifiable from a finite description
-/

abbrev Report (H : Alphabet CSSGates.bit) :=
  ProgramCode × Bits × (H.Symbol → Bits)

/-- Only one scalar prediction at each accuracy. No bound on runtime, gate
count, space, ancillas or path length, and no requirement of fault tolerance. -/
def Predicts (H : Alphabet CSSGates.bit) (r : Report H) (x : ℝ) :=
  Function.Injective (file r.2.2) ∧ ∀ ε : ℝ, 0 < ε →
    ∃ (I : Ports) (v : Net H I wires wires),
      r.1.Output (pair (unary (Program.request ε)) r.2.1) (file r.2.2 (encode v)) ∧
        |Entrance.expected v high id low - bias x| ≤ ε

theorem Predicts.unique {H : Alphabet CSSGates.bit} {r : Report H} {x y : ℝ}
    (h : Predicts H r x) (g : Predicts H r y) : x = y := by
  apply bias_injective
  by_contra hne
  let δ := |bias x - bias y| / 3
  have hp : 0 < δ := div_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) (by norm_num)
  obtain ⟨I, u, hu, hx⟩ := h.2 δ hp
  obtain ⟨J, v, hv, hy⟩ := g.2 δ hp
  have he := same_ideal h.1 (hu.unique hv)
  unfold Entrance.expected at hx hy
  rw [he] at hx
  have hl : |bias x - bias y| ≤ δ + δ := by
    apply abs_le.mpr
    obtain ⟨hx₁, hx₂⟩ := abs_le.mp hx
    obtain ⟨hy₁, hy₂⟩ := abs_le.mp hy
    constructor <;> linarith
  unfold δ at hp hl
  linarith

theorem predicts {H : Alphabet CSSGates.bit} {x : ℝ}
    (h : Efficient (Target.source (withCoin x)) H) : ∃ r, Predicts H r x := by
  obtain ⟨a, b, w, d, M, p, _, hb, _, hc⟩ := h
  refine ⟨⟨program M, file a (encode (toss x)), b⟩, hb, fun ε hp => ?_⟩
  obtain ⟨I, v, hv, hm⟩ := hc (toss x) (toss_timed x) ε hp
  refine ⟨I, v, program_outputs _ hm, ?_⟩
  rw [← toss_probability x]
  exact (Finset.single_le_sum (f := fun i =>
    |Entrance.expected v high id i - Entrance.expected (toss x) high id i|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ low)).trans (hv.output high id)

/-!
## Theorem 7(3) needs an effective convention for input gates
-/

theorem prediction_obstruction (H : Alphabet CSSGates.bit) [Finite H.Symbol] :
    ∃ x : ℝ, ∀ r : Report H, ¬Predicts H r x := by
  by_contra! he
  choose f hf using he
  have hi : Function.Injective f := by
    intro x y h
    have hx := hf x
    rw [h] at hx
    exact hx.unique (hf y)
  exact not_countable hi.countable

/-- The source is fixed before the choice of machine, bit encodings,
polynomial and accuracy. Both the combinators and the gates of every
output circuit must be represented in its bit file. -/
theorem theorem7_obstruction (H : Alphabet CSSGates.bit) [Finite H.Symbol] :
    ∃ K : Target.SetUp CSSGates.bit, K.Valid ∧ K.letters.Finite ∧
      ¬Efficient (Target.source K) H := by
  obtain ⟨x, hx⟩ := prediction_obstruction H
  refine ⟨withCoin x, withCoin_valid x, withCoin_finite x, fun h => ?_⟩
  obtain ⟨r, hr⟩ := predicts h
  exact hx r hr

theorem finite_hardware {W : Target.SetUp CSSGates.bit} (h : W.letters.Finite) :
    Finite (Target.alphabet W).Symbol := by
  change Finite (Target.Instruction W)
  let := h.fintype
  let f : Target.Instruction W → W.letters ⊕ Fin 3
    | .apply u => .inl u
    | .wait => .inr 0
    | .fresh => .inr 1
    | .discard => .inr 2
  refine Finite.of_injective f ?_
  intro u v he
  cases u <;> cases v <;> simp_all [f]

theorem theorem7_css_obstruction :
    ∃ K : Target.SetUp CSSGates.bit, K.Valid ∧ K.letters.Finite ∧
      ¬Efficient (Target.source K) (Target.alphabet CSSGates.presentation) := by
  let := finite_hardware CSSGates.presentation_finite
  exact theorem7_obstruction _

theorem theorem7_native_obstruction :
    ∃ K : Target.SetUp CSSGates.bit, K.Valid ∧ K.letters.Finite ∧
      ¬Efficient (Target.source K) CSSGates.alphabet := by
  let : Finite CSSGates.alphabet.Symbol := inferInstanceAs (Finite CSSGates.Gate)
  exact theorem7_obstruction _

end

end FTQCLean.AharonovBenOr.GateNames

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

section

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

/-!
## The two sides of an adjacent instruction occupy consecutive addresses
-/

theorem Describes.par {v : Net G J C D} {z : C → ℕ} {w : D → ℕ} {q : Wiring G}
    (h : Describes u x y p) (g : Describes v z w q) (hy : Numbering (A := B) y) :
    Describes (u.both v) (concatenate x z) (concatenate y w) (p.par q) := by
  have hw (A B : Ports) : Fintype.card (side A B) = Fintype.card A + Fintype.card B :=
    Fintype.card_sum
  refine ⟨(congrArg₂ Nat.add h.inputs g.inputs).trans (hw _ _).symm,
    (congrArg₂ Nat.add h.outputs g.outputs).trans (hw _ _).symm,
    congrArg₂ max h.ticks g.ticks, fun b => ?_⟩
  obtain ⟨e, he, hi, hu⟩ := h.names b
  obtain ⟨d, hd, hj, hv⟩ := g.names (b + p.size)
  refine ⟨e + d, ?_, ?_, ?_⟩
  · rw [Multiset.map_add, he, hd, Multiset.coe_add]
    rfl
  · rw [Multiset.map_add, hi, hj, interval_join]
    rfl
  intro f hf t a
  have hl : (fun i : A => (a ∘ concatenate x z) (.inl i)) = a ∘ x := rfl
  have hr : (fun i : C => (a ∘ concatenate x z) (.inr i)) =
      Wiring.shift p.inputs a ∘ z := by rw [h.inputs]; rfl
  rw [Net.index, diagram, hl, hr, hu f hf.left, hv f hf.right]
  refine Prod.ext ?_ rfl
  funext k
  change Sum.elim ((p.run b t a).1 ∘ y)
    ((q.run (b + p.size) t (Wiring.shift p.inputs a)).1 ∘ w) k =
    ((p.par q).run b t a).1 (concatenate y w k)
  rcases k with i | i
  · simp only [Wiring.par, Function.comp_apply, concatenate, Sum.elim_inl, h.outputs,
      ite_eq_left (hy.lt i)]
  simp only [Wiring.par, Function.comp_apply, concatenate, Sum.elim_inr, h.outputs,
    ite_eq_right (Nat.not_lt.mpr (Nat.le_add_right _ _)), Nat.add_sub_cancel_left]

/-!
## A deterministic file reader reconstructs every certified network
-/

theorem Spells.parses {l : List (Token G.Symbol)} (h : Spells u x y l) :
    ∃ p : Wiring G, p.Parses l ∧ Describes u x y p := by
  induction h with
  | gate j g => exact ⟨Wiring.gate g, fun _ => rfl, gate_description j g⟩
  | seq _ _ a b =>
    obtain ⟨p, hp, hu⟩ := a
    obtain ⟨q, hq, hv⟩ := b
    exact ⟨_, hp.seq hq, hu.seq hv⟩
  | par h _ a b =>
    obtain ⟨p, hp, hu⟩ := a
    obtain ⟨q, hq, hv⟩ := b
    exact ⟨_, hp.par hq, hu.par hv h.numbered.2⟩
  | wires _ i o a =>
    obtain ⟨p, hp, hu⟩ := a
    exact ⟨p, hp, hu.wires i o⟩
  | numbers h i o a =>
    obtain ⟨p, hp, hu⟩ := a
    exact ⟨_, hp.route _ _, hu.route h.numbered.1 i o⟩
  | @tiles I J X A B C D _ u v x y l z i o h g hz _ _ a =>
    obtain ⟨p, hp, hu⟩ := a
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero
      (Fintype.card_pos (α := X)).ne'
    refine ⟨p.copies n, ?_, hu.tiles h.numbered.2 g hz hn⟩
    rw [hn]
    exact hp.copies n

theorem decode_unique {l : List (Token G.Symbol)} (h : Spells u x y l) (hl : p.Parses l) :
    Describes u x y p := by
  obtain ⟨p', hp, hu⟩ := h.parses
  rwa [hl.unique hp]

end

/-!
## Injectivity of the canonical numbering for distinct physical occurrences
-/

section

theorem assignment (e : Names J) (h : (e.map Prod.fst).Nodup) :
    ∃ f : J → ℕ, Assigns e f := by
  classical
  let P (j : J) := ∃ p ∈ e, p.1 = j
  let f (j : J) := if hp : P j then hp.choose.2 else 0
  refine ⟨f, fun p hp => ?_⟩
  have hc : P p.1 := ⟨p, hp, rfl⟩
  rw [show f p.1 = hc.choose.2 by simp only [f, dite_eq_left hc]]
  exact congrArg Prod.snd (Multiset.inj_on_of_nodup_map h hc.choose hc.choose_spec.1
    p hp hc.choose_spec.2)

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

structure Indexed (u : Net G J A B) (x : A → ℕ) (y : B → ℕ) (p : Wiring G) : Prop where
  inputs : p.inputs = Fintype.card A
  outputs : p.outputs = Fintype.card B
  ticks : p.ticks = u.ticks
  realize : ∃ f : J → ℕ, (u.events.map f).Perm (List.range p.size) ∧
    ∀ (t : ℕ) (a : Leads G), diagram (u.index f) t (a ∘ x) =
      ((p.run 0 t a).1 ∘ y, (p.run 0 t a).2)

theorem Describes.indexed (h : Describes u x y p) (hn : u.events.Nodup) :
    Indexed u x y p := by
  obtain ⟨e, he, hi, hu⟩ := h.names 0
  have hc : (e.map Prod.fst).Nodup := he.symm ▸ Multiset.coe_nodup.mpr hn
  obtain ⟨f, hf⟩ := assignment e hc
  refine ⟨h.inputs, h.outputs, h.ticks, f, ?_, hu f hf⟩
  rw [List.range_eq_range', ← Multiset.coe_eq_coe, ← Multiset.map_coe, ← he, Multiset.map_map]
  exact (Multiset.map_congr rfl hf).trans hi

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
