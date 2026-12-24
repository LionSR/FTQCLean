/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Printer.Wiring.Reader
import FTQCLean.FT.AharonovBenOr.Printer.File.Machine

/-!
# The timed graph determines the schedule

Two realizations of one incidence graph have the same clock and the same channels on time slices, up
to renumbering of the locations.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.CircuitCode

noncomputable section

section

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Decoding recovers the exact synchronized schedule up to occurrence names
-/

section

theorem clock_index {u v : Net G J A B} (h : Reorders u v) (f : J → ℕ) :
    Reorders (u.index f) (v.index f) := by
  induction h with
  | refl => exact .refl _
  | trans _ _ a b => exact a.trans b
  | seq _ _ a b => exact a.seq b
  | par _ _ a b => exact a.par b
  | ports _ i o a => exact a.ports i o
  | assoc => exact .assoc _ _ _
  | spread => exact .spread _ _ _ _
  | swap u v w z h k =>
    exact .swap (u.index f) (v.index f) (w.index f) (z.index f)
      (by rw [Net.ticks_index, Net.ticks_index, h])
      (by rw [Net.ticks_index, Net.ticks_index, k])

variable {u : Net G J A B} {x : A → ℕ} {y : B → ℕ} {p : Wiring G}

theorem Indexed.reorder {v : Net G J A B} (h : Indexed u x y p) (g : Reorders u v) :
    Indexed v x y p := by
  obtain ⟨f, hf, hu⟩ := h.realize
  refine ⟨h.inputs, h.outputs, h.ticks.trans g.ticks, f,
    ((g.events.map f).symm.trans hf), ?_⟩
  intro t a
  exact (clock_diagram (clock_index g f) t (a ∘ x)).symm.trans (hu t a)

variable {z : Rows G J A B} {l : List (Token G.Symbol)}

theorem Scheduled.parse (h : Scheduled z x y l) (hn : z.net.events.Nodup) :
    ∃ p : Wiring G, p.Parses l ∧ Indexed z.net x y p := by
  obtain ⟨u, hu, e⟩ := h
  obtain ⟨p, hp, hd⟩ := hu.parses
  exact ⟨p, hp, (hd.indexed (e.events.nodup_iff.mpr hn)).reorder e⟩

theorem Scheduled.read (h : Scheduled z x y l) (hn : z.net.events.Nodup) (hp : p.Parses l) :
    Indexed z.net x y p := by
  obtain ⟨p', hp', hz⟩ := h.parse hn
  rwa [hp.unique hp']

end

/-!
## Agreement of clocks and all physical edges across realizations
-/

section

/-- The occurrences of both networks are numbered by the same initial
segment. The predecessor records agree as multisets, and every output
pin has the same origin. The input and output types may differ. -/
structure SameGraph (u : Net G J A B) (x : A → ℕ) (y : B → ℕ)
    (v : Net G I C D) (z : C → ℕ) (w : D → ℕ) (n : ℕ) : Prop where
  inputs : Fintype.card A = Fintype.card C
  outputs : Fintype.card B = Fintype.card D
  ticks : u.ticks = v.ticks
  nodes : ∃ (f : J → ℕ) (g : I → ℕ),
    (u.events.map f).Perm (List.range n) ∧ (v.events.map g).Perm (List.range n) ∧
    ∀ (t : ℕ) (a : Leads G),
      let l := diagram (u.index f) t (a ∘ x)
      let r := diagram (v.index g) t (a ∘ z)
      l.2 = r.2 ∧ ∀ i j, y i = w j → l.1 i = r.1 j

variable {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {w : D → ℕ}
    {u : Rows G J A B} {v : Rows G I C D}

theorem Scheduled.same {l : List (Token G.Symbol)} (h : Scheduled u x y l)
    (k : Scheduled v z w l) (hu : u.net.events.Nodup) (hv : v.net.events.Nodup) :
    SameGraph u.net x y v.net z w (count l) := by
  obtain ⟨p, hp, a⟩ := h.parse hu
  have b := k.read hv hp
  obtain ⟨f, hf, he⟩ := a.realize
  obtain ⟨g, hg, hj⟩ := b.realize
  have hh := hf.length_eq
  rw [List.length_map, List.length_range] at hh
  rw [h.occurrences, hh]
  refine ⟨a.inputs.symm.trans b.inputs, a.outputs.symm.trans b.outputs,
    a.ticks.symm.trans b.ticks, f, g, hf, hg, ?_⟩
  intro t s
  dsimp only
  rw [he t s, hj t s]
  exact ⟨rfl, fun i j h => congrArg (p.run 0 t s).1 h⟩

theorem Printer.Fabricates.same {M : Printer K G} {k : ℕ} {a : Net K L X Y}
    (h : M.Fabricates a k u x y) (h' : M.Fabricates a k v z w)
    (hu : u.net.events.Nodup) (hv : v.net.events.Nodup) :
    SameGraph u.net x y v.net z w u.net.events.length := by
  obtain ⟨l, hl, hs⟩ := h
  obtain ⟨r, hr, hs'⟩ := h'
  rw [hr.canonical hl] at hs'
  rw [← hs.occurrences]
  exact hs.same hs' hu hv

end

end

section

open FinitePrecision.BitTime
open Turing

variable {Q T S X Y A B C D U V : Ports} {G H : Alphabet Q} {K : Alphabet T}
    {I J L E F : Type} {m n w t d r : ℕ}

/-!
## Single-tick channel entries factor over disjoint gates

An entry has two input and two output assignments. Keeping the off-diagonal
entries lets us compose through arbitrary entangled intermediate states.
-/

section

def component (k : Device Q A B) (a b : Wire A Q) (x y : Wire B Q) :=
  k.map (Matrix.single a b 1) x y

theorem component_move (k : Device Q A B) (i : C ≃ A) (o : D ≃ B)
    (a b : Wire C Q) (x y : Wire D Q) :
    component (k.reindex (move Q i) (move Q o)) a b x y =
      component k (move Q i a) (move Q i b) (move Q o x) (move Q o y) := by
  rw [component, component, KrausFamily.map_matrixUnit_apply, KrausFamily.map_matrixUnit_apply]
  rfl

theorem component_tensor (k : Device Q A B) (l : Device Q C D)
    (a b : Wire (side A C) Q) (x y : Wire (side B D) Q) :
    component (tensorDevice k l) a b x y =
      component k (fun i => a (.inl i)) (fun i => b (.inl i))
          (fun i => x (.inl i)) (fun i => y (.inl i)) *
        component l (fun i => a (.inr i)) (fun i => b (.inr i))
          (fun i => x (.inr i)) (fun i => y (.inr i)) := by
  unfold component
  simp_rw [KrausFamily.map_matrixUnit_apply]
  change (∑ p : k.Index × l.Index,
    (k.op p.1 (fun i => x (.inl i)) (fun i => a (.inl i)) *
      l.op p.2 (fun i => x (.inr i)) (fun i => a (.inr i))) *
    star (k.op p.1 (fun i => y (.inl i)) (fun i => b (.inl i)) *
      l.op p.2 (fun i => y (.inr i)) (fun i => b (.inr i)))) = _
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [star_mul]
  ring

variable {k : Device Q A B} {l : Device Q C D} {i : A ≃ C} {o : B ≃ D}

def SameChannel (k : Device Q A B) (l : Device Q C D) (i : A ≃ C) (o : B ≃ D) :=
  ∀ M : Act Q C C,
    k.map (M.submatrix (move Q i) (move Q i)) = (l.map M).submatrix (move Q o) (move Q o)

theorem SameChannel.of_components
    (h : ∀ a b x y, component k a b x y =
      component l (move Q i a) (move Q i b) (move Q o x) (move Q o y)) :
    SameChannel k l i o := by
  have eq : k.map = (l.reindex (move Q i) (move Q o)).map := by
    apply LinearMap.ext
    intro M
    rw [Matrix.matrix_eq_sum_single M, map_sum, map_sum]
    refine sum_congr rfl fun a _ => ?_
    rw [map_sum, map_sum]
    refine sum_congr rfl fun b _ => ?_
    have hs : Matrix.single a b (M a b) = M a b • Matrix.single a b (1 : ℂ) := by
      rw [Matrix.smul_single, smul_eq_mul, mul_one]
    rw [hs, map_smul, map_smul]
    exact congrArg (fun N : Act Q B B => M a b • N)
      (Matrix.ext fun x y => (h a b x y).trans (component_move l i o a b x y).symm)
  intro M
  rw [eq, KrausFamily.map_apply, KrausFamily.map_apply, Matrix.submatrix_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [KrausFamily.reindex_op, Matrix.conjTranspose_submatrix,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem SameChannel.seq {u : Device Q B S} {v : Device Q D T} {p : S ≃ T}
    (h : SameChannel k l i o) (g : SameChannel u v o p) :
    SameChannel (u.comp k) (v.comp l) i p := by
  intro M
  rw [KrausFamily.map_comp, KrausFamily.map_comp, h, g]

theorem SameChannel.of_ops (e : k.Index ≃ l.Index)
    (h : ∀ j x y, k.op j x y = l.op (e j) (move Q o x) (move Q i y)) : SameChannel k l i o := by
  refine SameChannel.of_components (fun a b x y => ?_)
  rw [component, component, KrausFamily.map_matrixUnit_apply, KrausFamily.map_matrixUnit_apply]
  exact Fintype.sum_equiv e _ _ fun j => by rw [h, h]

theorem SameChannel.entries (h : SameChannel k l i o) (a b : Wire A Q) (x y : Wire B Q) :
    component k a b x y =
      component l (move Q i a) (move Q i b) (move Q o x) (move Q o y) := by
  have he := congrFun (congrFun (h (Matrix.single (move Q i a) (move Q i b) 1)) x) y
  rwa [Matrix.submatrix_single_equiv, Equiv.symm_apply_apply, Equiv.symm_apply_apply] at he

end

/-!
## Reconstructing the physical channel of one tick from its records
-/

def factor (h : Bool) (d : Hardware G J) (a b x y : Tip G J E → Q)
    (r : Node G J E) : ℂ :=
  let s := r.2.2.1
  let o : G.output s → Tip G J E := fun j => .inr (r.2.1, ⟨s, j⟩)
  component (if h then d.replace r.2.1 s else G.gate s)
    (a ∘ r.2.2.2) (b ∘ r.2.2.2) (x ∘ o) (y ∘ o)

theorem component_product (u : Net G J A B) (ht : u.ticks = 1)
    (h : Bool) (d : Hardware G J) (t : ℕ) (z : A → Tip G J E)
    (a b x y : Tip G J E → Q) :
    component (u.run (fun _ => h) d) (a ∘ z) (b ∘ z)
      (x ∘ (diagram u t z).1) (y ∘ (diagram u t z).1) =
      ((diagram u t z).2.map (factor h d a b x y)).prod := by
  induction u with
  | gate =>
    rw [diagram, Multiset.map_singleton, Multiset.prod_singleton]
    rfl
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [Net.ticks] at ht
    omega
  | both u v hu hv =>
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    rw [Net.ticks] at ht
    rw [Net.run, component_tensor, diagram, Multiset.map_add, Multiset.prod_add]
    exact congrArg₂ (· * ·) (hu (by omega) fun i => z (.inl i))
      (hv (by omega) fun i => z (.inr i))
  | wires u i o hu =>
    have swap (f : Tip G J E → Q) :
        move Q o (f ∘ (diagram (u.wires i o) t z).1) =
          f ∘ (diagram u t (z ∘ i.symm)).1 := by
      funext j
      simp only [move, diagram, Function.comp_apply, Equiv.coe_fn_mk, Equiv.apply_symm_apply]
      rfl
    rw [Net.run, component_move, swap x, swap y]
    exact hu ht (z ∘ i.symm)

theorem move_assign {P : Type} (a : P → Q) (z : A → P) (w : B → P) (i : A ≃ B)
    (h : ∀ j, z j = w (i j)) :
    move Q i (a ∘ z) = a ∘ w := by
  funext j
  change a (z (i.symm j)) = a (w j)
  rw [h, Equiv.apply_symm_apply]

theorem tick_channel [Nonempty Q] {u : Net G J A B} {v : Net G J C D}
    (hu : u.ticks = 1) (hv : v.ticks = 1) (h : Bool) (d : Hardware G J)
    {z : A → Tip G J E} {w : C → Tip G J E} {i : A ≃ C} {o : B ≃ D}
    (hi : Function.Injective z) (ho : Function.Injective (diagram u t z).1)
    (hin : ∀ j, z j = w (i j))
    (hout : ∀ j, (diagram u t z).1 j = (diagram v t w).1 (o j))
    (he : (diagram u t z).2 = (diagram v t w).2) :
    SameChannel (u.run (fun _ => h) d) (v.run (fun _ => h) d) i o := by
  refine SameChannel.of_components (fun a b x y => ?_)
  have aux {P : Ports} {q : P → Tip G J E} (hq : Function.Injective q) (r : Wire P Q) :
      ∃ c : Tip G J E → Q, r = c ∘ q := by
    let l := Classical.arbitrary Q
    exact ⟨Function.extend q r (fun _ => l), (Function.extend_comp hq _ _).symm⟩
  obtain ⟨a, rfl⟩ := aux hi a
  obtain ⟨b, rfl⟩ := aux hi b
  obtain ⟨x, rfl⟩ := aux ho x
  obtain ⟨y, rfl⟩ := aux ho y
  rw [move_assign a z w i hin, move_assign b z w i hin,
    move_assign x _ _ o hout, move_assign y _ _ o hout,
    component_product u hu h d t z, component_product v hv h d t w, he]

/-!
## Output pins and their physical occurrence labels

The same incidence data determines the joint support after each tick.
A discarded output has no pin.
-/

def emits (p : Tip G J E) (r : Node G J E) :=
  ∃ j : G.output r.2.2.1, Sum.inr (r.2.1, ⟨r.2.2.1, j⟩) = p

theorem emits_iff (u : Net G J A B) (ht : u.ticks = 1) (t : ℕ)
    (z : A → Tip G J E) (p : Tip G J E) :
    p ∈ Set.range (diagram u t z).1 ↔ ∃ r ∈ (diagram u t z).2, emits p r := by
  induction u with
  | gate =>
    rw [diagram]
    simp only [Set.mem_range, Multiset.mem_singleton, exists_eq_left]
    rfl
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [Net.ticks] at ht
    omega
  | both u v hu hv =>
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    rw [Net.ticks] at ht
    rw [diagram]
    simp only [Multiset.mem_add, or_and_right, exists_or,
      ← hu (by omega) (fun i => z (.inl i)), ← hv (by omega) (fun i => z (.inr i))]
    constructor
    · rintro ⟨i, rfl⟩
      cases i with
      | inl j => exact Or.inl ⟨j, rfl⟩
      | inr j => exact Or.inr ⟨j, rfl⟩
    rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨.inl i, rfl⟩
    exact ⟨.inr i, rfl⟩
  | wires u i o hu =>
    rw [diagram, ← hu ht]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨o j, rfl⟩
    rintro ⟨j, rfl⟩
    exact ⟨o.symm j, by simp only [Equiv.apply_symm_apply]⟩

theorem pin_origin (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) (j : B) :
    ∃ k ∈ u.events, ∃ p, (diagram u t z).1 j = .inr (k, p) ∧
      ∀ h : J → Bool, u.struck h j = h k := by
  induction u generalizing t with
  | gate k g => exact ⟨k, List.mem_cons_self, ⟨g, j⟩, rfl, fun _ => rfl⟩
  | thenDo u v _ hv =>
    obtain ⟨k, hk, p, hp⟩ := hv (t + u.ticks) (diagram u t z).1 j
    exact ⟨k, List.mem_append_right _ hk, p, hp⟩
  | both u v hu hv =>
    cases j with
    | inl j =>
      obtain ⟨k, hk, p, hp⟩ := hu t (fun i => z (.inl i)) j
      exact ⟨k, List.mem_append_left _ hk, p, hp⟩
    | inr j =>
      obtain ⟨k, hk, p, hp⟩ := hv t (fun i => z (.inr i)) j
      exact ⟨k, List.mem_append_right _ hk, p, hp⟩
  | wires u i o hu => exact hu t (z ∘ i.symm) (o j)

theorem unique_pins (u : Net G J A B) (hn : u.events.Nodup)
    (t : ℕ) (z : A → Tip G J E) : Function.Injective (diagram u t z).1 := by
  induction u generalizing t with
  | gate j g =>
    intro i k h
    change Sum.inr (α := E) (β := J × (Σ g, (G.output g).Carrier)) (j, ⟨g, i⟩) =
      .inr (j, ⟨g, k⟩) at h
    simpa using (Prod.mk.inj (Sum.inr.inj h)).2
  | thenDo u v _ hv =>
    exact hv (List.nodup_append.mp hn).2.1 (t + u.ticks) (diagram u t z).1
  | both u v hu hv =>
    obtain ⟨ha, hb, hp⟩ := List.nodup_append.mp hn
    let a := fun i => z (.inl i)
    let b := fun j => z (.inr j)
    have sep : ∀ i j, (diagram u t a).1 i ≠ (diagram v t b).1 j := by
      intro i j e
      obtain ⟨k, hk, x, hx, _⟩ := pin_origin u t a i
      obtain ⟨l, hl, y, hy, _⟩ := pin_origin v t b j
      rw [hx, hy] at e
      exact hp k hk l hl (Prod.mk.inj (Sum.inr.inj e)).1
    rintro (i | j) (k | l) he
    · exact congrArg Sum.inl (hu ha t a he)
    · exact (sep _ _ he).elim
    · exact (sep _ _ he.symm).elim
    exact congrArg Sum.inr (hv hb t b he)
  | wires u i o hu => exact (hu hn t (z ∘ i.symm)).comp o.injective

/-!
## Workspace, timing and faulty pins from the same graph
-/

def pinCount (r : Node G J E) : ℕ :=
  max (Fintype.card (G.input r.2.2.1)) (Fintype.card (G.output r.2.2.1))

theorem slice_resources (u : Net G J A B) (ht : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) :
    u.Timed ∧ u.space = ((diagram u t z).2.map pinCount).sum := by
  induction u with
  | gate =>
    refine ⟨trivial, ?_⟩
    rw [diagram, Multiset.map_singleton, Multiset.sum_singleton]
    rfl
  | thenDo u v _ _ =>
    have hu := u.ticks_pos
    have hv := v.ticks_pos
    rw [Net.ticks] at ht
    omega
  | both u v hu hv =>
    have hs := u.ticks_pos
    have hr := v.ticks_pos
    rw [Net.ticks] at ht
    obtain ⟨ha, he⟩ := hu (by omega) fun i => z (.inl i)
    obtain ⟨hb, hf⟩ := hv (by omega) fun i => z (.inr i)
    refine ⟨⟨ha, hb, by omega⟩, ?_⟩
    rw [diagram, Multiset.map_add, Multiset.sum_add, Net.space, he, hf]
  | wires u i o hu => exact hu ht (z ∘ i.symm)

theorem indexed_struck (u : Net G J A B) (f : J → L) (a : L → Bool) (b : J → Bool)
    (h : ∀ j ∈ u.events, a (f j) = b j) : (u.index f).struck a = u.struck b := by
  induction u with
  | gate j g => rw [Net.index, Net.struck, Net.struck, h j (List.mem_cons_self)]
  | thenDo u v _ hv =>
    exact hv (fun _ he => h _ (List.mem_append_right _ he))
  | both u v hu hv =>
    rw [Net.index, Net.struck, Net.struck,
      hu (fun _ he => h _ (List.mem_append_left _ he)),
      hv (fun _ he => h _ (List.mem_append_right _ he))]
  | wires u i o hu => rw [Net.index, Net.struck, Net.struck, hu h]

theorem matching_strikes (u : Net G J A B) (v : Net G J C D)
    {z : A → Tip G J E} {w : C → Tip G J E} {o : B ≃ D}
    (hout : ∀ j, (diagram u t z).1 j = (diagram v t w).1 (o j))
    (h : J → Bool) (j : B) :
    u.struck h j = v.struck h (o j) := by
  have e := hout j
  obtain ⟨a, _, p, hp, ha⟩ := pin_origin u t z j
  obtain ⟨b, _, q, hq, hb⟩ := pin_origin v t w (o j)
  rw [hp, hq] at e
  exact (ha h).trans ((congrArg h (Prod.mk.inj (Sum.inr.inj e)).1).trans (hb h).symm)

/-!
## Splitting the predecessor graph at a tick boundary
-/

theorem record_bounds (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) (p : Node G J E)
    (hp : p ∈ (diagram u t z).2) : t ≤ p.1 ∧ p.1 < t + u.ticks := by
  induction u generalizing t with
  | gate =>
    rw [diagram, Multiset.mem_singleton] at hp
    subst p
    exact ⟨le_rfl, Nat.lt_succ_self _⟩
  | thenDo u v hu hv =>
    rw [diagram, Multiset.mem_add] at hp
    rw [Net.ticks]
    rcases hp with a | b
    · have h := hu t z a
      omega
    have h := hv (t + u.ticks) (diagram u t z).1 b
    omega
  | both u v hu hv =>
    rw [diagram, Multiset.mem_add] at hp
    rw [Net.ticks]
    rcases hp with a | b
    · have h := hu t (fun i => z (.inl i)) a
      omega
    have h := hv t (fun i => z (.inr i)) b
    omega
  | wires u i o hu => exact hu t _ hp

theorem front_tick (u : Net G J A B) (v : Net G J B C) (hu : u.ticks = 1)
    (t : ℕ) (z : A → Tip G J E) :
    (diagram (u.thenDo v) t z).2.filter (fun p => p.1 = t) = (diagram u t z).2 := by
  rw [diagram, Multiset.filter_add]
  have first : (diagram u t z).2.filter (fun p => p.1 = t) = (diagram u t z).2 := by
    apply Multiset.filter_eq_self.mpr
    intro p hp
    have h := record_bounds u t z p hp
    omega
  rw [first, Multiset.filter_eq_nil.mpr, add_zero]
  intro p hp
  have h := record_bounds v _ _ p hp
  omega

theorem matching_boundaries {P : Type} {a : A → P} {b : B → P}
    (ha : Function.Injective a) (hb : Function.Injective b)
    (hr : Set.range a = Set.range b) : ∃ i : A ≃ B, ∀ j, a j = b (i j) := by
  choose f hf using fun j => show a j ∈ Set.range b from hr ▸ Set.mem_range_self (f := a) j
  have hi : Function.Injective f := by
    intro j k e
    exact ha ((hf j).symm.trans ((congrArg b e).trans (hf k)))
  have hs : Function.Surjective f := by
    intro j
    obtain ⟨i, h⟩ : b j ∈ Set.range a := hr.symm ▸ Set.mem_range_self (f := b) j
    exact ⟨i, hb ((hf i).trans h)⟩
  exact ⟨Equiv.ofBijective f ⟨hi, hs⟩, fun j => (hf j).symm⟩

theorem middle_order {u : Net G J A B} {v : Net G J C D}
    (hu : u.ticks = 1) (hv : v.ticks = 1)
    (hn : u.events.Nodup) (hm : v.events.Nodup) {z : A → Tip G J E} {w : C → Tip G J E}
    (he : (diagram u t z).2 = (diagram v t w).2) :
    ∃ o : B ≃ D, ∀ j, (diagram u t z).1 j = (diagram v t w).1 (o j) := by
  apply matching_boundaries (unique_pins u hn t z) (unique_pins v hm t w)
  ext p
  rw [emits_iff u hu, emits_iff v hv, he]

/-!
## Matching time slices with heterogeneous wire and location types
-/

section

structure TickMatch (f : J → ℕ) (g : I → ℕ) (u : Net G J A B) (v : Net G I C D)
    (i : A ≃ C) (o : B ≃ D) : Prop where
  timed : v.Timed
  space : u.space = v.space
  run : ∀ (h : Bool) (d : Hardware G ℕ),
    SameChannel (u.run (fun _ => h) (d.via f)) (v.run (fun _ => h) (d.via g)) i o
  strikes : ∀ (m : ℕ → Bool) (a : J → Bool) (b : I → Bool),
    (∀ j ∈ u.events, m (f j) = a j) → (∀ j ∈ v.events, m (g j) = b j) →
    ∀ j, u.struck a j = v.struck b (o j)

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}

theorem TickMatch.of_diagram [Nonempty Q] {u : Net G J A B} {v : Net G I C D}
    (hu : u.ticks = 1) (hv : v.ticks = 1)
    (hn : (u.index f).events.Nodup)
    {z : A → Tip G ℕ E} {w : C → Tip G ℕ E}
    (hi : Function.Injective z) (hin : ∀ j, z j = w (i j))
    (hout : ∀ j, (diagram (u.index f) t z).1 j = (diagram (v.index g) t w).1 (o j))
    (he : (diagram (u.index f) t z).2 = (diagram (v.index g) t w).2) :
    TickMatch f g u v i o := by
  have ha := (u.ticks_index f).trans hu
  have hb := (v.ticks_index g).trans hv
  obtain ⟨_, hs⟩ := slice_resources (u.index f) ha t z
  obtain ⟨ht, hr⟩ := slice_resources (v.index g) hb t w
  rw [Net.space_index, he, ← hr, Net.space_index] at hs
  refine ⟨(v.timed_index g).mp ht, hs, ?_, ?_⟩
  · intro h d
    rw [← u.run_index f (fun _ => h) (fun _ => h) d (fun _ _ => rfl),
      ← v.run_index g (fun _ => h) (fun _ => h) d (fun _ _ => rfl)]
    exact tick_channel ha hb h d hi (unique_pins _ hn t z) hin hout he
  intro m a b h k j
  rw [← indexed_struck u f m a h, ← indexed_struck v g m b k]
  exact matching_strikes _ _ hout m j

inductive Synchronized {Q : Ports} {G : Alphabet Q} {J I : Type} (f : J → ℕ) (g : I → ℕ) :
    {A B C D : Ports} → Rows G J A B → Rows G I C D → (A ≃ C) → (B ≃ D) → Prop
  | last {A B C D : Ports} {u : Net G J A B} {v : Net G I C D} {i o}
      {hu : u.ticks = 1} {hv : v.ticks = 1} (h : TickMatch f g u v i o) :
      Synchronized f g (.last u hu) (.last v hv) i o
  | cons {A B C D X Y : Ports} {u : Net G J A X} {v : Net G I C Y} {i o p}
      {s : Rows G J X B} {r : Rows G I Y D}
      {hu : u.ticks = 1} {hv : v.ticks = 1} (h : TickMatch f g u v i p)
      (k : Synchronized f g s r p o) :
      Synchronized f g (.cons u hu s) (.cons v hv r) i o

end

/-!
## Induction on the common clock of two decoded schedules
-/

section

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}

theorem Synchronized.of_diagram [Nonempty Q] {u : Rows G J A B} {v : Rows G I C D}
    (ht : u.net.ticks = v.net.ticks)
    (hn : (u.net.index f).events.Nodup) (hm : (v.net.index g).events.Nodup)
    {z : A → Tip G ℕ E} {w : C → Tip G ℕ E}
    (hi : Function.Injective z) (hin : ∀ j, z j = w (i j))
    (hout : ∀ j, (diagram (u.net.index f) t z).1 j = (diagram (v.net.index g) t w).1 (o j))
    (he : (diagram (u.net.index f) t z).2 = (diagram (v.net.index g) t w).2) :
    Synchronized f g u v i o := by
  induction u generalizing C D t with
  | last u hu =>
    cases v with
    | last v hv => exact .last (TickMatch.of_diagram hu hv hn hi hin hout he)
    | cons v hv r =>
      have hp := r.net.ticks_pos
      rw [Rows.net, Rows.net, Net.ticks] at ht
      omega
  | cons u hu s ih =>
    cases v with
    | last v hv =>
      have hp := s.net.ticks_pos
      rw [Rows.net, Rows.net, Net.ticks] at ht
      omega
    | cons v hv r =>
      rw [Rows.net, Rows.net, Net.ticks, Net.ticks, hu, hv] at ht
      simp only [Rows.net, Net.index, Net.events] at hn hm
      obtain ⟨ha, hs, _⟩ := List.nodup_append.mp hn
      obtain ⟨hb, hr, _⟩ := List.nodup_append.mp hm
      have tu := (u.ticks_index f).trans hu
      have tv := (v.ticks_index g).trans hv
      have first : (diagram (u.index f) t z).2 = (diagram (v.index g) t w).2 := by
        rw [← front_tick _ (s.net.index f) tu, ← front_tick _ (r.net.index g) tv]
        exact congrArg (Multiset.filter (fun p : Node G ℕ E => p.1 = t)) he
      obtain ⟨p, hp⟩ := middle_order tu tv ha hb first
      refine .cons (TickMatch.of_diagram hu hv ha hi hin hp first) ?_
      simp only [Rows.net, Net.index, diagram, tu, tv, first] at he hout
      exact ih (add_left_cancel ht) hs hr (unique_pins _ ha t z) hp hout (add_left_cancel he)

variable {u : Rows G J A B} {v : Rows G I C D}

theorem Synchronized.resources (h : Synchronized f g u v i o) :
    v.net.Timed ∧ u.net.space = v.net.space := by
  induction h with
  | last a => exact ⟨a.timed, a.space⟩
  | cons a _ ih =>
    exact ⟨⟨a.timed, ih.1⟩, congrArg₂ max a.space ih.2⟩

theorem Synchronized.local_channels (h : Synchronized f g u v i o)
    (a : Bool) (d : Hardware G ℕ) :
    SameChannel (u.net.run (fun _ => a) (d.via f)) (v.net.run (fun _ => a) (d.via g)) i o := by
  induction h with
  | last k => exact k.run a d
  | cons k _ ih => exact (k.run a d).seq ih

end

/-!
## Transport of a whole joint CPTP fault on a slice

Only the inactive subsystem carries the identity operator. The active
Kraus operators need not factor across gates or wires.
-/

section

variable {s : A → Bool} {r : B → Bool} {i : A ≃ B}

def activeRoute (h : ∀ j, s j = r (i j)) : active s ≃ active r :=
  Equiv.subtypeEquiv i (fun j => by rw [h])

def inactiveRoute (h : ∀ j, s j = r (i j)) : inactive s ≃ inactive r :=
  Equiv.subtypeEquiv i (fun j => by rw [h])

theorem joint_transfer (h : ∀ j, s j = r (i j)) (d : SliceFault Q r) :
    ∃ u : SliceFault Q s, SameChannel (jointLift s u.val) (jointLift r d.val) i i := by
  let e := move Q (activeRoute h)
  let v := move Q (inactiveRoute h)
  let u : SliceFault Q s := ⟨d.val.reindex e e, d.property.reindex e e⟩
  have he (j : (jointLift s u.val).Index) (x y : Wire A Q) :
      (jointLift s u.val).op j x y = (jointLift r d.val).op j (move Q i x) (move Q i y) := by
    change d.val.op j.1 (e ((parts s Q x).1)) (e ((parts s Q y).1)) *
        (1 : Act Q (inactive s) (inactive s)) (parts s Q x).2 (parts s Q y).2 =
      d.val.op j.1 (e ((parts s Q x).1)) (e ((parts s Q y).1)) *
        (1 : Act Q (inactive r) (inactive r)) (v ((parts s Q x).2)) (v ((parts s Q y).2))
    simp only [Matrix.one_apply, v.injective.eq_iff]
  refine ⟨u, SameChannel.of_components (fun a b x y => ?_)⟩
  rw [component, component, KrausFamily.map_matrixUnit_apply, KrausFamily.map_matrixUnit_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [he, he]

/-- The wires of the computation move by `i`, the environment stays. -/
def withEnvironment (i : A ≃ B) (Z : Ports) : side A Z ≃ side B Z :=
  Equiv.sumCongr i (Equiv.refl Z)

open Environment in
theorem interact_transfer {Z : Ports} (h : ∀ j, s j = r (i j))
    (d : {K : Device Q (side (active r) Z) (side (active r) Z) // K.IsTP}) :
    ∃ u : {K : Device Q (side (active s) Z) (side (active s) Z) // K.IsTP},
      SameChannel (interact s u.val) (interact r d.val)
        (withEnvironment i Z) (withEnvironment i Z) := by
  let e := move Q (withEnvironment (activeRoute h) Z)
  let v := move Q (inactiveRoute h)
  refine ⟨⟨d.val.reindex e e, d.property.reindex e e⟩, .of_ops (Equiv.refl _) fun j x y => ?_⟩
  have h₁ (x : Wire (side A Z) Q) :
      (sort r Q Z (move Q (withEnvironment i Z) x)).1 = e (sort s Q Z x).1 := by
    funext j
    cases j <;> rfl
  have h₂ (x : Wire (side A Z) Q) :
      (sort r Q Z (move Q (withEnvironment i Z) x)).2 = v (sort s Q Z x).2 := rfl
  change d.val.op j.1 (e (sort s Q Z x).1) (e (sort s Q Z y).1) *
      (1 : Act Q (inactive s) (inactive s)) (sort s Q Z x).2 (sort s Q Z y).2 =
    d.val.op j.1 (sort r Q Z (move Q (withEnvironment i Z) x)).1
      (sort r Q Z (move Q (withEnvironment i Z) y)).1 *
      (1 : Act Q (inactive r) (inactive r)) (sort r Q Z (move Q (withEnvironment i Z) x)).2
        (sort r Q Z (move Q (withEnvironment i Z) y)).2
  rw [h₁, h₁, h₂, h₂]
  simp only [Matrix.one_apply, v.injective.eq_iff]

end

/-!
## Transport along every intermediate interface of a scheduled network
-/

section

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}

theorem Synchronized.operate (h : Synchronized f g u v i o)
    (m : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j ∈ u.net.events, m (f j) = a j)
    (hb : ∀ j ∈ v.net.events, m (g j) = b j) (d : v.Noise b) :
    ∃ c : u.Noise a, SameChannel (u.operate a c) (v.operate b d) i o := by
  induction h with
  | last k =>
    obtain ⟨c, hc⟩ := joint_transfer (k.strikes m a b ha hb) d
    exact ⟨c, (k.run false (G.intact ℕ)).seq hc⟩
  | cons k _ ih =>
    have h₀ := k.strikes m a b (fun _ he => ha _ (List.mem_append_left _ he))
      (fun _ he => hb _ (List.mem_append_left _ he))
    obtain ⟨c, hc⟩ := joint_transfer h₀ d.1
    obtain ⟨p, hp⟩ := ih (fun _ he => ha _ (List.mem_append_right _ he))
      (fun _ he => hb _ (List.mem_append_right _ he)) d.2
    exact ⟨(c, p), ((k.run false (G.intact ℕ)).seq hc).seq hp⟩

section

open Environment

variable {Z : Ports}

theorem SameChannel.beside {k : Device Q A B} {l : Device Q C D} (h : SameChannel k l i o) :
    SameChannel (tensorDevice k (still Q Z)) (tensorDevice l (still Q Z))
      (withEnvironment i Z) (withEnvironment o Z) := by
  refine .of_components fun a b x y => ?_
  rw [component_tensor, component_tensor, h.entries]
  rfl

theorem attach_transfer (z : Wire Z Q) :
    SameChannel (attach A z) (attach C z) i (withEnvironment i Z) := by
  refine .of_ops (Equiv.refl _) fun j x y => ?_
  change (1 : Act Q (side A Z) (side A Z)) x (insertAt A z y) =
    (1 : Act Q (side C Z) (side C Z)) (move Q (withEnvironment i Z) x) (insertAt C z (move Q i y))
  have he : insertAt C z (move Q i y) = move Q (withEnvironment i Z) (insertAt A z y) := by
    funext j
    cases j <;> rfl
  rw [he]
  simp only [Matrix.one_apply, (move Q (withEnvironment i Z)).injective.eq_iff]

theorem release_transfer :
    SameChannel (release (Q := Q) B Z) (release D Z) (withEnvironment o Z) o := by
  refine .of_ops (Equiv.refl _) fun j x y => ?_
  change star ((1 : Matrix (Wire B Q × Wire Z Q) (Wire B Q × Wire Z Q) ℂ)
      (split B Z Q y) (x, j)) =
    star ((1 : Matrix (Wire D Q × Wire Z Q) (Wire D Q × Wire Z Q) ℂ)
      (split D Z Q (move Q (withEnvironment o Z) y)) (move Q o x, j))
  have he : split D Z Q (move Q (withEnvironment o Z) y) =
      (move Q o (split B Z Q y).1, (split B Z Q y).2) := rfl
  rw [he]
  congr 1
  rw [Matrix.one_apply, Matrix.one_apply]
  refine if_congr ?_ rfl rfl
  rw [Prod.ext_iff, Prod.ext_iff]
  exact and_congr_left' (move Q o).injective.eq_iff.symm

/-- The run on the computation and the environment, on two schedules of one timed graph. -/
theorem Synchronized.couple (h : Synchronized f g u v i o)
    (m : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j ∈ u.net.events, m (f j) = a j)
    (hb : ∀ j ∈ v.net.events, m (g j) = b j) (d : v.Coupling Z b) :
    ∃ c : u.Coupling Z a, SameChannel (u.couple Z a c) (v.couple Z b d)
      (withEnvironment i Z) (withEnvironment o Z) := by
  induction h with
  | last k =>
    obtain ⟨c, hc⟩ := interact_transfer (k.strikes m a b ha hb) d
    exact ⟨c, (k.run false (G.intact ℕ)).beside.seq hc⟩
  | cons k _ ih =>
    have h₀ := k.strikes m a b (fun _ he => ha _ (List.mem_append_left _ he))
      (fun _ he => hb _ (List.mem_append_left _ he))
    obtain ⟨c, hc⟩ := interact_transfer h₀ d.1
    obtain ⟨p, hp⟩ := ih (fun _ he => ha _ (List.mem_append_right _ he))
      (fun _ he => hb _ (List.mem_append_right _ he)) d.2
    exact ⟨(c, p), ((k.run false (G.intact ℕ)).beside.seq hc).seq hp⟩

/-- An adversary with memory on one schedule acts as one on every synchronized schedule. -/
theorem Synchronized.adversary (h : Synchronized f g u v i o)
    (m : ℕ → Bool) (a : J → Bool) (b : I → Bool)
    (ha : ∀ j ∈ u.net.events, m (f j) = a j)
    (hb : ∀ j ∈ v.net.events, m (g j) = b j) (d : v.Adversary b) :
    ∃ c : u.Adversary a, SameChannel c.channel d.channel i o := by
  obtain ⟨c, hc⟩ := h.couple m a b ha hb d.act
  exact ⟨⟨d.environment, d.blank, c⟩,
    ((attach_transfer d.blank).seq hc).seq release_transfer⟩

end

theorem Numbering.full {a : A → ℕ} (ha : Numbering (A := A) a) :
    Set.range a = Set.Iio (Fintype.card A) := by
  ext k
  constructor
  · rintro ⟨j, rfl⟩
    exact ha.lt j
  intro hk
  let j : Fin (Fintype.card A) := ⟨k, hk⟩
  exact ⟨ha.rank.symm j, congrArg Fin.val (ha.rank.apply_symm_apply j)⟩

variable {x : A → ℕ} {y : B → ℕ} {z : C → ℕ} {w : D → ℕ}

structure Exchange (u : Rows G J A B) (v : Rows G I C D) (i : A ≃ C) (o : B ≃ D)
    (f : J → ℕ) (g : I → ℕ) (n : ℕ) : Prop where
  left : (u.net.events.map f).Perm (List.range n)
  right : (v.net.events.map g).Perm (List.range n)
  clock : u.net.ticks = v.net.ticks
  sync : Synchronized f g u v i o

theorem SameGraph.exchange [Nonempty Q] (h : SameGraph u.net x y v.net z w n)
    (hx : Numbering (A := A) x) (hy : Numbering (A := B) y)
    (hz : Numbering (A := C) z) (hw : Numbering (A := D) w) :
    ∃ (i : A ≃ C) (o : B ≃ D) (f : J → ℕ) (g : I → ℕ),
      (∀ j, x j = z (i j)) ∧ (∀ j, y j = w (o j)) ∧ Exchange u v i o f g n := by
  obtain ⟨i, hi⟩ := matching_boundaries hx.inj hz.inj (by rw [hx.full, hz.full, h.inputs])
  obtain ⟨o, ho⟩ := matching_boundaries hy.inj hw.inj (by rw [hy.full, hw.full, h.outputs])
  obtain ⟨f, g, hf, hg, he⟩ := h.nodes
  obtain ⟨hk, hr⟩ := he 0 Sum.inl
  refine ⟨i, o, f, g, hi, ho, hf, hg, h.ticks, ?_⟩
  refine Synchronized.of_diagram (t := 0) (E := ℕ) (w := Sum.inl ∘ z) h.ticks ?_ ?_
    (Sum.inl_injective.comp hx.inj)
    (fun j => congrArg Sum.inl (hi j)) (fun j => hr j _ (ho j)) hk
  · rw [Net.events_index]
    exact hf.nodup_iff.mpr List.nodup_range
  rw [Net.events_index]
  exact hg.nodup_iff.mpr List.nodup_range

end

/-!
## Relabelling a local stochastic law with arbitrary side records
-/

section

variable {Ω O : Type} [Fintype Ω]

variable [Fintype J] [Fintype I] [DecidableEq J] [DecidableEq I]

open PhysicalClock

def pullLaw (e : J ≃ I) (p : FaultRecordLaw I Ω) : FaultRecordLaw J Ω where
  rates j := p.rates (e j)
  joint F := p.joint (e.finsetCongr F)
  joint_nonneg _ := p.joint_nonneg _
  stochastic := by
    refine ⟨fun _ => p.stochastic.nonneg _, ?_, ?_⟩
    · exact (Fintype.sum_equiv e.finsetCongr _ (fun F => ∑ o, p.joint F o)
        (fun _ => rfl)).trans p.stochastic.sum_eq_one
    intro S
    have h := p.stochastic.sum_superset_le (e.finsetCongr S)
    rw [Equiv.finsetCongr_apply, Finset.prod_map] at h
    refine le_trans (le_of_eq ?_) h
    rw [sum_filter, sum_filter]
    refine Fintype.sum_equiv e.finsetCongr _ _ fun F => ?_
    simp only [Equiv.finsetCongr_apply, Finset.map_subset_map]

theorem pullLaw_mix (e : J ≃ I) (p : FaultRecordLaw I Ω)
    (l : Finset J × Ω → O → ℝ) (r : Finset I × Ω → O → ℝ)
    (h : ∀ F o, l (F, o) = r (e.finsetCongr F, o)) :
    mix (pullLaw e p) l = mix p r := by
  funext x
  apply Fintype.sum_equiv (Equiv.prodCongr e.finsetCongr (Equiv.refl Ω))
  rintro ⟨F, o⟩
  rw [h]
  rfl

end

/-!
## The bijection on the live fault ledger

The label types may contain unused names or even be infinite. Only
locations in the physical event lists enter the probability law.
-/

section

variable {f : J → ℕ} {g : I → ℕ} {i : A ≃ C} {o : B ≃ D}
    {u : Rows G J A B} {v : Rows G I C D}

theorem event_inverse {a : Net G I C D} (h : (a.events.map g).Perm (List.range n)) :
    ∃ r : ℕ → I, ∀ j ∈ a.events, r (g j) = j := by
  classical
  let p := fun x : a.Live => g x.val
  have hi : Function.Injective p := by
    intro x y e
    exact Subtype.ext (List.inj_on_of_nodup_map (h.nodup_iff.mpr List.nodup_range)
      (List.mem_toFinset.mp x.property) (List.mem_toFinset.mp y.property) e)
  refine ⟨Function.extend p Subtype.val (fun _ => a.has_event.choose), fun j hj => ?_⟩
  exact hi.extend_apply _ _ (⟨j, List.mem_toFinset.mpr hj⟩ : a.Live)

variable [DecidableEq J] [DecidableEq I]

theorem Exchange.locations (h : Exchange u v i o f g n) :
    ∃ e : u.net.Live ≃ v.net.Live, ∀ j, g (e j).val = f j.val := by
  have ha := List.inj_on_of_nodup_map (h.left.nodup_iff.mpr List.nodup_range)
  have hb := List.inj_on_of_nodup_map (h.right.nodup_iff.mpr List.nodup_range)
  have hp := h.left.trans h.right.symm
  have exists_event (j : u.net.Live) : ∃ k : v.net.Live, g k.val = f j.val := by
    have hm := hp.mem_iff.mp (List.mem_map_of_mem (f := f) (List.mem_toFinset.mp j.property))
    obtain ⟨k, hk, he⟩ := List.mem_map.mp hm
    exact ⟨⟨k, List.mem_toFinset.mpr hk⟩, he⟩
  choose e he using exists_event
  have hi : Function.Injective e := by
    intro a b hab
    apply Subtype.ext
    apply ha (List.mem_toFinset.mp a.property) (List.mem_toFinset.mp b.property)
    rw [← he, ← he, hab]
  have hs : Function.Surjective e := by
    intro b
    have hm := hp.mem_iff.mpr (List.mem_map_of_mem (f := g) (List.mem_toFinset.mp b.property))
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp hm
    let x : u.net.Live := ⟨a, List.mem_toFinset.mpr ha⟩
    exact ⟨x, Subtype.ext (hb (List.mem_toFinset.mp (e x).property)
      (List.mem_toFinset.mp b.property) ((he x).trans heq))⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, he⟩

theorem same_flags (e : u.net.Live ≃ v.net.Live) (he : ∀ j, g (e j).val = f j.val)
    {r : ℕ → I} (hr : ∀ j ∈ v.net.events, r (g j) = j)
    (F : Finset u.net.Live) (j : J) (hj : j ∈ u.net.events) :
    v.flags (e.finsetCongr F) (r (f j)) = u.flags F j := by
  let x : u.net.Live := ⟨j, List.mem_toFinset.mpr hj⟩
  have hx : r (f j) = (e x).val :=
    (congrArg r (he x).symm).trans (hr _ (List.mem_toFinset.mp (e x).property))
  rw [hx]
  change decide (v.ledger (e x) ∈ (e.finsetCongr F).map v.ledger) =
    decide (u.ledger x ∈ F.map u.ledger)
  simp only [Finset.mem_map', Equiv.finsetCongr_apply]
  change decide (e.toEmbedding x ∈ F.map e.toEmbedding) = decide (x ∈ F)
  simp only [Finset.mem_map']

end

/-!
## Recovering gate multiplicity and elapsed time from incidence alone
-/

theorem record_names (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) :
    (diagram u t z).2.map (fun p => p.2.1) = ↑u.events := by
  induction u generalizing t with
  | gate =>
    rw [diagram, Multiset.map_singleton]
    rfl
  | thenDo u v hu hv =>
    rw [diagram, Multiset.map_add, hu, hv, Multiset.coe_add, Net.events]
  | both u v hu hv =>
    rw [diagram, Multiset.map_add, hu, hv, Multiset.coe_add, Net.events]
  | wires u i o hu => exact hu t _

theorem last_record (u : Net G J A B) (t : ℕ) (z : A → Tip G J E) :
    ∃ p ∈ (diagram u t z).2, p.1 + 1 = t + u.ticks := by
  induction u generalizing t with
  | gate k g =>
    exact ⟨(t, k, ⟨g, z⟩), Multiset.mem_singleton_self _, rfl⟩
  | thenDo u v _ hv =>
    obtain ⟨p, hp, he⟩ := hv (t + u.ticks) (diagram u t z).1
    exact ⟨p, Multiset.mem_add.mpr (Or.inr hp), he.trans (Nat.add_assoc _ _ _)⟩
  | both u v hu hv =>
    rcases le_total v.ticks u.ticks with e | e
    · obtain ⟨p, hp, he⟩ := hu t (fun i => z (.inl i))
      exact ⟨p, Multiset.mem_add.mpr (Or.inl hp), by rw [Net.ticks, max_eq_left e, he]⟩
    obtain ⟨p, hp, he⟩ := hv t (fun i => z (.inr i))
    exact ⟨p, Multiset.mem_add.mpr (Or.inr hp), by rw [Net.ticks, max_eq_right e, he]⟩
  | wires u i o hu => exact hu t _

theorem diagram_ticks {u : Net G J A B} {v : Net G J C D}
    {z : A → Tip G J E} {w : C → Tip G J E}
    (h : (diagram u t z).2 = (diagram v t w).2) : u.ticks = v.ticks := by
  obtain ⟨p, hp, ep⟩ := last_record u t z
  obtain ⟨q, hq, eq⟩ := last_record v t w
  rw [h] at hp
  rw [← h] at hq
  have a := record_bounds v t w p hp
  have b := record_bounds u t z q hq
  omega

theorem diagram_events {u : Net G J A B} {v : Net G I C D}
    {z : A → Tip G L E} {w : C → Tip G L E} {f : J → L} {g : I → L}
    (h : (diagram (u.index f) t z).2 = (diagram (v.index g) t w).2) :
    (u.events.map f).Perm (v.events.map g) := by
  apply Multiset.coe_eq_coe.mp
  rw [← Net.events_index, ← Net.events_index, ← record_names _ t z, ← record_names _ t w, h]

end

end

end FTQCLean.AharonovBenOr.LevelReduction.CircuitCode
