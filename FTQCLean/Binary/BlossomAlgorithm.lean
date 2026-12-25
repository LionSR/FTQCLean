/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.BlossomStructure

/-!
# Algorithm 17.6 with blossoms: states, steps and invariants

This file sets up Edmonds' algorithm (Algorithm 17.6) on a general graph, with blossoms
collapsed and expanded inside the iteration (Subroutines 17.2 and 17.3), and proves that every
step preserves the invariants. Termination and correctness are in
`FTQCLean.Binary.BlossomTermination`.

The dual variables are those of the matching linear program: a weight `xᵥ` per vertex and a
weight `z_B` per collapsed blossom `B` (`Edmonds.Dual`). The book's bookkeeping with modified
edge weights (Eq. (17.8)) and the blossom weight `x'_b = min_{v ∈ B} xᵥ` is the same thing
written in the collapsed graph: an edge entering `B` is tight in the collapsed graph exactly when
it is tight for these dual variables.

A state records

* the matching `M`, the vertex weights `x`, the collapsed blossoms `Ω` (odd vertex sets), their
  weights `z` and their cycles `cyc` (Definition 17.6, nested as in `Blossom.WF`);
* the *surface nodes* `S`: the vertices of the current collapsed graph, a partition of the
  vertex set into single vertices and outermost blossoms;
* the root `r` and the outer and inner surface nodes `O` and `I` of the planted tree
  (Definition 17.4). The tree itself is not stored: every outer node is the end of an even
  alternating walk of tight edges from the root, every inner node of an odd one, and the labels
  along these walks alternate between `O` and `I` (`Blossom.Walk`). This is all that the steps
  need.

The steps (`Blossom.Step`) are

* `augment` (Subroutine 17.1, steps 4 and 6(a)): replace `M` by a matching of tight edges that
  fits every blossom, covers the root, and uncovers only vertices of weight `0`; then abandon
  the tree. `Blossom.exists_lift` in `BlossomTermination` constructs the book's matching: an
  augmenting path in the collapsed graph, completed inside each blossom on it.
* `grow` (Subroutine 17.5, case 2);
* `shrink` (Subroutine 17.5, case 3 and Subroutine 17.2): collapse an odd cycle of tree nodes
  with a stem from the root into a new outer node of weight `z_B = 0`;
* `expand` (Subroutine 17.3 for an inner blossom of weight `0`, step 6(c)): replace the blossom
  by its sub-nodes, labelling those on the even path through it;
* `adjust` (Subroutine 17.4): when nothing else applies, move the dual variables by
  `Δ = min(Δ₁, Δ₂, Δ₃, Δ₄)`: the least outer vertex weight, the least slack of an edge from the
  tree to an unlabelled node, *half* the least slack of an edge between two outer nodes, and
  half the least weight of an inner blossom;
* `reroot` (step 2): start a new tree at an unmatched vertex of positive weight.

## Main results

* `Blossom.Step.inv`: every step preserves the invariants `Blossom.Inv`: a matching of tight
  edges that fits every blossom, nonnegative feasible dual variables, a partition into surface
  nodes, consistent tree labels with their alternating walks, and blossom cycles of tight edges.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Definitions 17.4–17.6, Subroutines 17.1–17.5, Algorithm 17.6).
-/

namespace Edmonds

namespace Blossom

open Finset

variable {V : Type*} [DecidableEq V]

/-- A state of Algorithm 17.6 with blossoms. -/
structure State (V : Type*) where
  /-- The matching. -/
  M : Finset (Sym2 V)
  /-- The vertex weights. -/
  x : V → ℚ
  /-- The collapsed blossoms. -/
  Ω : Finset (Finset V)
  /-- The blossom weights. -/
  z : Finset V → ℚ
  /-- The cycle of each blossom. -/
  cyc : Finset V → Cyc V
  /-- The surface nodes: the vertices of the collapsed graph. -/
  S : Finset (Finset V)
  /-- The root of the tree. -/
  r : V
  /-- The outer nodes of the tree. -/
  O : Finset (Finset V)
  /-- The inner nodes of the tree. -/
  I : Finset (Finset V)

namespace State

/-- The dual variables of a state. -/
def dual (σ : State V) : Dual V := ⟨σ.x, σ.Ω, σ.z⟩

/-- The vertices of outer nodes. -/
def Overt (σ : State V) : Finset V := σ.O.biUnion id

/-- The vertices of inner nodes. -/
def Ivert (σ : State V) : Finset V := σ.I.biUnion id

theorem mem_Overt {σ : State V} {v : V} : v ∈ σ.Overt ↔ ∃ X ∈ σ.O, v ∈ X := by
  simp [Overt]

theorem mem_Ivert {σ : State V} {v : V} : v ∈ σ.Ivert ↔ ∃ X ∈ σ.I, v ∈ X := by
  simp [Ivert]

end State

variable (E : Finset (Sym2 V)) (w : Sym2 V → ℚ)

/-- A tight edge (Eq. (17.6), with the blossom terms). -/
def Tight (σ : State V) (e : Sym2 V) : Prop := w e = σ.dual.load e

/-- An alternating walk of tight edges from the root in the collapsed graph, whose nodes are
alternately outer and inner: `node 0 ∋ r`, edge `i` joins `node i` to `node (i + 1)` and is
matched exactly when `i` is odd. -/
structure Walk (σ : State V) (n : ℕ) where
  /-- The nodes. -/
  node : ℕ → Finset V
  /-- The end of edge `i` in `node i`. -/
  src : ℕ → V
  /-- The end of edge `i` in `node (i + 1)`. -/
  tgt : ℕ → V
  root : σ.r ∈ node 0
  lab : ∀ i ≤ n, (Even i → node i ∈ σ.O) ∧ (Odd i → node i ∈ σ.I)
  src_mem : ∀ i < n, src i ∈ node i
  tgt_mem : ∀ i < n, tgt i ∈ node (i + 1)
  edge_mem : ∀ i < n, s(src i, tgt i) ∈ E
  tight : ∀ i < n, Tight w σ s(src i, tgt i)
  alt : ∀ i < n, (s(src i, tgt i) ∈ σ.M ↔ Odd i)

/-- The invariants of the algorithm. -/
structure Inv (σ : State V) : Prop where
  matching : IsMatching E σ.M
  x_nonneg : ∀ v, 0 ≤ σ.x v
  z_nonneg : ∀ B ∈ σ.Ω, 0 ≤ σ.z B
  feasible : ∀ e ∈ E, w e ≤ σ.dual.load e
  tight : ∀ e ∈ σ.M, Tight w σ e
  wf : WF E (Tight w σ) σ.Ω σ.cyc
  fits : ∀ B ∈ σ.Ω, Fits σ.M B (σ.cyc B)
  S_cover : ∀ v, ∃ X ∈ σ.S, v ∈ X
  S_disj : ∀ X ∈ σ.S, ∀ Y ∈ σ.S, ∀ v, v ∈ X → v ∈ Y → X = Y
  S_node : ∀ X ∈ σ.S, IsNode σ.Ω X
  inS : ∀ B ∈ σ.Ω, ∃ X ∈ σ.S, B ⊆ X
  O_sub : σ.O ⊆ σ.S
  I_sub : σ.I ⊆ σ.S
  OI : ∀ X ∈ σ.O, X ∉ σ.I
  root : σ.O.Nonempty → σ.r ∉ cover σ.M
  medge : ∀ e ∈ σ.M, ∀ X ∈ σ.S, ∀ Y ∈ σ.S, ∀ u ∈ e, ∀ v ∈ e, u ∈ X → v ∈ Y → X ≠ Y →
    (X ∈ σ.O → Y ∈ σ.I) ∧ (X ∈ σ.I → Y ∈ σ.O)
  inner_cover : ∀ Y ∈ σ.I, Y ⊆ cover σ.M
  outer_walk : ∀ X ∈ σ.O, ∃ n, ∃ W : Walk E w σ n, Even n ∧ W.node n = X
  inner_walk : ∀ Y ∈ σ.I, ∃ n, ∃ W : Walk E w σ n, Odd n ∧ W.node n = Y

variable {E w}

/-! ### Walks -/

namespace Walk

variable {σ τ : State V}

theorem node_mem_S (hinv : Inv E w σ) {n : ℕ} (W : Walk E w σ n) {i : ℕ} (hi : i ≤ n) :
    W.node i ∈ σ.S := by
  rcases Nat.even_or_odd i with h | h
  · exact hinv.O_sub ((W.lab i hi).1 h)
  · exact hinv.I_sub ((W.lab i hi).2 h)

/-- The first `k` edges of a walk. -/
def take {n : ℕ} (W : Walk E w σ n) (k : ℕ) (hk : k ≤ n) : Walk E w σ k where
  node := W.node
  src := W.src
  tgt := W.tgt
  root := W.root
  lab i hi := W.lab i (hi.trans hk)
  src_mem i hi := W.src_mem i (by omega)
  tgt_mem i hi := W.tgt_mem i (by omega)
  edge_mem i hi := W.edge_mem i (by omega)
  tight i hi := W.tight i (by omega)
  alt i hi := W.alt i (by omega)

/-- A walk read in another state, with its nodes enlarged. -/
def remap {n : ℕ} (W : Walk E w σ n) (nd : ℕ → Finset V) (hsub : ∀ i ≤ n, W.node i ⊆ nd i)
    (hr : τ.r = σ.r)
    (hlab : ∀ i ≤ n, (Even i → nd i ∈ τ.O) ∧ (Odd i → nd i ∈ τ.I))
    (ht : ∀ i < n, Tight w τ s(W.src i, W.tgt i))
    (hM : ∀ i < n, (s(W.src i, W.tgt i) ∈ τ.M ↔ s(W.src i, W.tgt i) ∈ σ.M)) :
    Walk E w τ n where
  node := nd
  src := W.src
  tgt := W.tgt
  root := hr ▸ hsub 0 (Nat.zero_le _) W.root
  lab := hlab
  src_mem i hi := hsub i hi.le (W.src_mem i hi)
  tgt_mem i hi := hsub (i + 1) hi (W.tgt_mem i hi)
  edge_mem := W.edge_mem
  tight := ht
  alt i hi := (hM i hi).trans (W.alt i hi)

@[simp] theorem remap_node {n : ℕ} (W : Walk E w σ n) (nd : ℕ → Finset V) (hsub hr hlab ht hM) :
    (W.remap (τ := τ) nd hsub hr hlab ht hM).node = nd := rfl

/-- A walk read in a state with the same root, matching and dual variables, and more
labels. -/
def mono {n : ℕ} (W : Walk E w σ n) (hr : τ.r = σ.r) (hO : σ.O ⊆ τ.O) (hI : σ.I ⊆ τ.I)
    (hd : τ.dual = σ.dual) (hM : τ.M = σ.M) : Walk E w τ n :=
  W.remap W.node (fun _ _ => subset_rfl) hr
    (fun i hi => ⟨fun h => hO ((W.lab i hi).1 h), fun h => hI ((W.lab i hi).2 h)⟩)
    (fun i hi => by unfold Tight; rw [hd]; exact W.tight i hi) (fun _ _ => by rw [hM])

@[simp] theorem mono_node {n : ℕ} (W : Walk E w σ n) (hr hO hI hd hM) :
    (W.mono (τ := τ) hr hO hI hd hM).node = W.node := rfl

/-- Append `k` edges to a walk: edge `p + t` runs from `sa t` to `sb t ∈ nd (t + 1)`. -/
def append {p : ℕ} (A : Walk E w σ p) (k : ℕ) (nd : ℕ → Finset V) (sa sb : ℕ → V)
    (h0 : sa 0 ∈ A.node p) (hsa : ∀ t, 0 < t → t < k → sa t ∈ nd t)
    (hsb : ∀ t < k, sb t ∈ nd (t + 1)) (he : ∀ t < k, s(sa t, sb t) ∈ E)
    (ht : ∀ t < k, Tight w σ s(sa t, sb t)) (hM : ∀ t < k, (s(sa t, sb t) ∈ σ.M ↔ Odd (p + t)))
    (hlab : ∀ t, 0 < t → t ≤ k → (Even (p + t) → nd t ∈ σ.O) ∧ (Odd (p + t) → nd t ∈ σ.I)) :
    Walk E w σ (p + k) where
  node i := if i ≤ p then A.node i else nd (i - p)
  src i := if i < p then A.src i else sa (i - p)
  tgt i := if i < p then A.tgt i else sb (i - p)
  root := by simp only [Nat.zero_le, ↓reduceIte]; exact A.root
  lab i hi := by
    split_ifs with h
    · exact A.lab i h
    · have := hlab (i - p) (by omega) (by omega)
      rwa [show p + (i - p) = i by omega] at this
  src_mem i hi := by
    by_cases h1 : i < p
    · simp only [h1, h1.le, ↓reduceIte]; exact A.src_mem i h1
    · simp only [h1, ↓reduceIte]
      by_cases h2 : i = p
      · subst h2; simp only [le_refl, ↓reduceIte, Nat.sub_self]; exact h0
      · simp only [show ¬ i ≤ p by omega, ↓reduceIte]; exact hsa _ (by omega) (by omega)
  tgt_mem i hi := by
    by_cases h1 : i < p
    · simp only [h1, show i + 1 ≤ p by omega, ↓reduceIte]; exact A.tgt_mem i h1
    · simp only [h1, show ¬ i + 1 ≤ p by omega, ↓reduceIte]
      rw [show i + 1 - p = i - p + 1 by omega]
      exact hsb _ (by omega)
  edge_mem i hi := by
    split_ifs with h
    · exact A.edge_mem i h
    · exact he _ (by omega)
  tight i hi := by
    split_ifs with h
    · exact A.tight i h
    · exact ht _ (by omega)
  alt i hi := by
    split_ifs with h
    · exact A.alt i h
    · rw [hM _ (by omega), show p + (i - p) = i by omega]

theorem append_node_le {p : ℕ} (A : Walk E w σ p) (k nd sa sb h0 hsa hsb he ht hM hlab) {i : ℕ}
    (hi : i ≤ p) : (A.append k nd sa sb h0 hsa hsb he ht hM hlab).node i = A.node i := by
  simp [append, hi]

theorem append_node_gt {p : ℕ} (A : Walk E w σ p) (k nd sa sb h0 hsa hsb he ht hM hlab) {i : ℕ}
    (hi : p < i) : (A.append k nd sa sb h0 hsa hsb he ht hM hlab).node i = nd (i - p) := by
  simp [append, show ¬ i ≤ p by omega]

/-- Remove a closed piece between two visits of the same node at indices of equal parity. -/
def cut {n : ℕ} (W : Walk E w σ n) {i j : ℕ} (hij : i < j) (hj : j ≤ n)
    (heq : W.node i = W.node j) (hpar : Even (j - i)) : Walk E w σ (n - (j - i)) where
  node t := if t ≤ i then W.node t else W.node (t + (j - i))
  src t := if t < i then W.src t else W.src (t + (j - i))
  tgt t := if t < i then W.tgt t else W.tgt (t + (j - i))
  root := by simp only [Nat.zero_le, ↓reduceIte]; exact W.root
  lab t ht := by
    split_ifs with h
    · exact W.lab t (by omega)
    · have := W.lab (t + (j - i)) (by omega)
      constructor
      · intro he
        refine this.1 ?_
        rcases hpar with ⟨a, ha⟩; rcases he with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
      · intro ho
        refine this.2 ?_
        rcases hpar with ⟨a, ha⟩; rcases ho with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
  src_mem t ht := by
    by_cases h1 : t < i
    · simp only [h1, h1.le, ↓reduceIte]; exact W.src_mem t (by omega)
    · simp only [h1, ↓reduceIte]
      by_cases h2 : t = i
      · subst h2
        simp only [le_refl, ↓reduceIte]
        rw [show t + (j - t) = j by omega, heq]
        exact W.src_mem j (by omega)
      · simp only [show ¬ t ≤ i by omega, ↓reduceIte]; exact W.src_mem _ (by omega)
  tgt_mem t ht := by
    by_cases h1 : t < i
    · simp only [h1, show t + 1 ≤ i by omega, ↓reduceIte]; exact W.tgt_mem t (by omega)
    · simp only [h1, show ¬ t + 1 ≤ i by omega, ↓reduceIte]
      rw [show t + 1 + (j - i) = t + (j - i) + 1 by omega]
      exact W.tgt_mem _ (by omega)
  edge_mem t ht := by
    split_ifs with h
    · exact W.edge_mem t (by omega)
    · exact W.edge_mem _ (by omega)
  tight t ht := by
    split_ifs with h
    · exact W.tight t (by omega)
    · exact W.tight _ (by omega)
  alt t ht := by
    split_ifs with h
    · exact W.alt t (by omega)
    · rw [W.alt _ (by omega)]
      rcases hpar with ⟨a, ha⟩
      constructor <;> rintro ⟨b, hb⟩ <;>
        first | (refine ⟨b - a, ?_⟩; omega) | (refine ⟨b + a, ?_⟩; omega)

/-- Every node is visited once. -/
def Simple {n : ℕ} (W : Walk E w σ n) : Prop :=
  ∀ i ≤ n, ∀ j ≤ n, W.node i = W.node j → i = j

/-- Two visits of a node have indices of equal parity. -/
theorem even_sub (hinv : Inv E w σ) {n : ℕ} (W : Walk E w σ n) {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ n) (heq : W.node i = W.node j) : Even (j - i) := by
  rcases Nat.even_or_odd i with hi | hi <;> rcases Nat.even_or_odd j with hj' | hj'
  · rcases hi with ⟨a, ha⟩; rcases hj' with ⟨b, hb⟩; exact ⟨b - a, by omega⟩
  · exact absurd (heq ▸ (W.lab i (hij.trans hj)).1 hi) (hinv.OI _ |> fun h => by
      intro hO; exact h hO ((W.lab j hj).2 hj'))
  · exact absurd ((W.lab j hj).1 hj') (by
      intro hO; exact hinv.OI _ hO (heq ▸ (W.lab i (hij.trans hj)).2 hi))
  · rcases hi with ⟨a, ha⟩; rcases hj' with ⟨b, hb⟩; exact ⟨b - a, by omega⟩

/-- **Shortcutting.** Every walk can be shortened to a simple walk to the same node, of the
same parity. -/
theorem exists_simple (hinv : Inv E w σ) {n : ℕ} (W : Walk E w σ n) :
    ∃ m, ∃ W' : Walk E w σ m, W'.Simple ∧ (Even m ↔ Even n) ∧ W'.node m = W.node n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hs : W.Simple
    · exact ⟨n, W, hs, Iff.rfl, rfl⟩
    · simp only [Simple, not_forall] at hs
      obtain ⟨i, hi, j, hj, heq, hne⟩ := hs
      wlog hij : i < j generalizing i j
      · exact this j hj i hi heq.symm (Ne.symm hne) (by omega)
      have hpar := even_sub hinv W hij.le hj heq
      obtain ⟨m, W', hW', hpar', hend⟩ := ih _ (by omega) (W.cut hij hj heq hpar)
      refine ⟨m, W', hW', ?_, ?_⟩
      · rw [hpar']
        rcases hpar with ⟨a, ha⟩
        constructor <;> rintro ⟨b, hb⟩ <;>
          first | (refine ⟨b + a, ?_⟩; omega) | (refine ⟨b - a, ?_⟩; omega)
      · rw [hend]
        by_cases h : n - (j - i) ≤ i
        · simp only [cut, h, ↓reduceIte]
          rw [show n - (j - i) = i by omega, heq, show j = n by omega]
        · simp only [cut, h, ↓reduceIte]
          rw [show n - (j - i) + (j - i) = n by omega]

end Walk

/-! ### Surface nodes -/

namespace Inv

variable {σ : State V}

theorem node_eq (hinv : Inv E w σ) {X Y : Finset V} (hX : X ∈ σ.S) (hY : Y ∈ σ.S) {v : V}
    (hvX : v ∈ X) (hvY : v ∈ Y) : X = Y := hinv.S_disj X hX Y hY v hvX hvY

theorem mem_Overt_iff (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S) {v : V} (hv : v ∈ X) :
    v ∈ σ.Overt ↔ X ∈ σ.O := by
  rw [State.mem_Overt]
  constructor
  · rintro ⟨Y, hY, hvY⟩
    rwa [hinv.node_eq hX (hinv.O_sub hY) hv hvY]
  · exact fun h => ⟨X, h, hv⟩

theorem mem_Ivert_iff (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S) {v : V} (hv : v ∈ X) :
    v ∈ σ.Ivert ↔ X ∈ σ.I := by
  rw [State.mem_Ivert]
  constructor
  · rintro ⟨Y, hY, hvY⟩
    rwa [hinv.node_eq hX (hinv.I_sub hY) hv hvY]
  · exact fun h => ⟨X, h, hv⟩

theorem not_mem_of_ne (hinv : Inv E w σ) {X Y : Finset V} (hX : X ∈ σ.S) (hY : Y ∈ σ.S)
    (hXY : X ≠ Y) {v : V} (hvY : v ∈ Y) : v ∉ X := fun hvX => hXY (hinv.node_eq hX hY hvX hvY)

/-- Every surface node has a base. -/
theorem base (hE : Loopless E) (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S) :
    ∃ β ∈ X, cover (inside σ.M X) = X.erase β :=
  exists_base hE hinv.wf hinv.matching hinv.fits X (hinv.S_node X hX)

/-- A surface node is matched to the outside by at most one edge. -/
theorem ext_unique (hE : Loopless E) (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S)
    {e f : Sym2 V} (he : e ∈ σ.M) (hf : f ∈ σ.M) {u u' : V} (hue : u ∈ e) (huX : u ∈ X)
    (heX : ¬ e.toFinset ⊆ X) (hu'f : u' ∈ f) (hu'X : u' ∈ X) (hfX : ¬ f.toFinset ⊆ X) :
    e = f := by
  obtain ⟨β, -, hβ⟩ := hinv.base hE hX
  exact Blossom.ext_unique hinv.matching hβ he hf hue huX heX hu'f hu'X hfX

/-- An edge with ends in two different surface nodes is not inside either. -/
theorem not_sub (hinv : Inv E w σ) {X Y : Finset V} (hX : X ∈ σ.S) (hY : Y ∈ σ.S) (hXY : X ≠ Y)
    {e : Sym2 V} {v : V} (hv : v ∈ e) (hvY : v ∈ Y) : ¬ e.toFinset ⊆ X :=
  fun h => hinv.not_mem_of_ne hX hY hXY hvY (h (Sym2.mem_toFinset.mpr hv))

/-- A surface node containing an unmatched vertex is not matched to the outside. -/
theorem no_ext_of_exposed (hE : Loopless E) (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S)
    {r : V} (hrX : r ∈ X) (hr : r ∉ cover σ.M) {e : Sym2 V} (he : e ∈ σ.M) {u : V}
    (hue : u ∈ e) (huX : u ∈ X) : e.toFinset ⊆ X := by
  by_contra hout
  obtain ⟨β, -, hβ⟩ := hinv.base hE hX
  have hu := ext_eq_base hinv.matching hβ he hue huX hout
  have hrβ : r = β := by
    by_contra hne
    have : r ∈ cover (inside σ.M X) := by rw [hβ]; exact mem_erase.mpr ⟨hne, hrX⟩
    exact hr (mem_cover.mpr (by
      obtain ⟨f, hf, hrf⟩ := mem_cover.mp this
      exact ⟨f, (mem_filter.mp hf).1, hrf⟩))
  exact hr (mem_cover.mpr ⟨e, he, hrβ ▸ hu ▸ hue⟩)

/-- Every vertex of a surface node with an outside matched edge is matched. -/
theorem sub_cover_of_ext (hE : Loopless E) (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S)
    {e : Sym2 V} (he : e ∈ σ.M) {u : V} (hue : u ∈ e) (huX : u ∈ X)
    (hout : ¬ e.toFinset ⊆ X) : X ⊆ cover σ.M := by
  obtain ⟨β, -, hβ⟩ := hinv.base hE hX
  have hu := ext_eq_base hinv.matching hβ he hue huX hout
  intro v hv
  by_cases hvβ : v = β
  · exact mem_cover.mpr ⟨e, he, hvβ ▸ hu ▸ hue⟩
  · have : v ∈ cover (inside σ.M X) := by rw [hβ]; exact mem_erase.mpr ⟨hvβ, hv⟩
    obtain ⟨f, hf, hvf⟩ := mem_cover.mp this
    exact mem_cover.mpr ⟨f, (mem_filter.mp hf).1, hvf⟩

end Inv

/-! ### The steps -/

variable (E w) in
/-- An admissible tree: its root is outer, and has positive weight (step 2). -/
def Valid (σ : State V) : Prop := σ.r ∈ σ.Overt ∧ 0 < σ.x σ.r

/-- Event `Δ₁`: an outer vertex other than the root has weight `0`. -/
def Ev1 (σ : State V) : Prop := ∃ v ∈ σ.Overt, v ≠ σ.r ∧ σ.x v = 0

variable (E w) in
/-- Event `Δ₂`: a tight edge from an outer vertex to an unlabelled vertex. -/
def Ev2 (σ : State V) : Prop :=
  ∃ a b, s(a, b) ∈ E ∧ a ∈ σ.Overt ∧ b ∉ σ.Overt ∧ b ∉ σ.Ivert ∧ Tight w σ s(a, b)

variable (E w) in
/-- Event `Δ₃`: a tight edge between two different outer nodes. -/
def Ev3 (σ : State V) : Prop :=
  ∃ a b, s(a, b) ∈ E ∧ a ∈ σ.Overt ∧ b ∈ σ.Overt ∧ (∀ X ∈ σ.S, a ∈ X → b ∉ X) ∧
    Tight w σ s(a, b)

/-- Event `Δ₄`: an inner blossom of weight `0`. -/
def Ev4 (σ : State V) : Prop := ∃ B ∈ σ.I, B ∈ σ.Ω ∧ σ.z B = 0

variable (w) in
/-- The slack of an edge. -/
def slack (σ : State V) (e : Sym2 V) : ℚ := σ.dual.load e - w e

/-- Edges from an outer vertex to an unlabelled vertex. -/
def Out2 (σ : State V) (e : Sym2 V) : Prop :=
  ∃ a b, e = s(a, b) ∧ a ∈ σ.Overt ∧ b ∉ σ.Overt ∧ b ∉ σ.Ivert

/-- Edges between two different outer nodes. -/
def Out3 (σ : State V) (e : Sym2 V) : Prop :=
  ∃ a b, e = s(a, b) ∧ a ∈ σ.Overt ∧ b ∈ σ.Overt ∧ ∀ X ∈ σ.S, a ∈ X → b ∉ X

variable (E w) in
/-- The candidate values of `Δ` (Subroutine 17.4): outer vertex weights, slacks of edges to
unlabelled vertices, half slacks of edges between outer nodes, half weights of inner
blossoms. -/
noncomputable def cands (σ : State V) : Finset ℚ := by
  classical exact σ.Overt.image σ.x ∪ (E.filter (Out2 σ)).image (slack w σ) ∪
    (E.filter (Out3 σ)).image (fun e => slack w σ e / 2) ∪
    (σ.I.filter (· ∈ σ.Ω)).image (fun B => σ.z B / 2)

variable (E w) in
/-- The step `Δ = min(Δ₁, Δ₂, Δ₃, Δ₄)` of Subroutine 17.4. -/
noncomputable def delta (σ : State V) : ℚ :=
  if h : (cands E w σ).Nonempty then (cands E w σ).min' h else 0

variable (E w) in
/-- The change of a vertex weight in Subroutine 17.4: `-Δ` on outer, `+Δ` on inner vertices. -/
noncomputable def dx (σ : State V) (v : V) : ℚ := by
  classical exact if v ∈ σ.Overt then -delta E w σ else if v ∈ σ.Ivert then delta E w σ else 0

variable (E w) in
/-- The change of a blossom weight: `+2Δ` on outer, `-2Δ` on inner blossoms. -/
noncomputable def dz (σ : State V) (B : Finset V) : ℚ :=
  if B ∈ σ.O then 2 * delta E w σ else if B ∈ σ.I then -(2 * delta E w σ) else 0

variable (E w) in
/-- The state after the weight adjustment of Subroutine 17.4. -/
noncomputable def adjusted (σ : State V) : State V :=
  { σ with x := fun v => σ.x v + dx E w σ v, z := fun B => σ.z B + dz E w σ B }

/-- The vertex set of a cycle. -/
def cycSet (c : Cyc V) : Finset V := (range c.n).biUnion c.C

/-- The nodes of a cycle. -/
def cycNodes (c : Cyc V) : Finset (Finset V) := (range c.n).image c.C

/-- The state after collapsing the cycle `c` into a new outer node (Subroutine 17.2). -/
def shrunk (σ : State V) (c : Cyc V) : State V :=
  { σ with
    Ω := insert (cycSet c) σ.Ω
    z := Function.update σ.z (cycSet c) 0
    cyc := Function.update σ.cyc (cycSet c) c
    S := insert (cycSet c) (σ.S \ cycNodes c)
    O := insert (cycSet c) (σ.O \ cycNodes c)
    I := σ.I \ cycNodes c }

/-- The state after expanding the inner blossom `B` (Subroutine 17.3): its sub-nodes become
surface nodes, and those on the even path `C (π 0), …, C (π (2m))` through it are labelled
alternately inner and outer. -/
def expanded (σ : State V) (B : Finset V) (m : ℕ) (π : ℕ → ℕ) : State V :=
  { σ with
    Ω := σ.Ω.erase B
    S := σ.S.erase B ∪ cycNodes (σ.cyc B)
    O := σ.O ∪ ((range (2 * m + 1)).filter Odd).image fun t => (σ.cyc B).C (π t)
    I := σ.I.erase B ∪ ((range (2 * m + 1)).filter Even).image fun t => (σ.cyc B).C (π t) }

variable (E w) in
/-- One step of Algorithm 17.6 with blossoms. -/
inductive Step : State V → State V → Prop
  /-- Augment (Subroutine 17.1, steps 4 and 6(a)): any matching of tight edges fitting every
  blossom, covering the root and every matched vertex of positive weight; then abandon the
  tree. -/
  | augment {σ : State V} (hv : Valid σ) (M' : Finset (Sym2 V)) (hm : IsMatching E M')
      (ht : ∀ e ∈ M', Tight w σ e) (hf : ∀ B ∈ σ.Ω, Fits M' B (σ.cyc B))
      (hc : ∀ v, v ∈ cover σ.M ∨ v = σ.r → v ∈ cover M' ∨ σ.x v = 0) :
      Step σ { σ with M := M', O := ∅, I := ∅ }
  /-- Grow the tree (Subroutine 17.5, case 2) along the tight edge `ab` from the outer node `X`
  to the unlabelled node `Y`, matched to `Z` by `cd`. -/
  | grow {σ : State V} (hv : Valid σ) {X Y Z : Finset V} {a b c d : V} (hX : X ∈ σ.O)
      (hY : Y ∈ σ.S) (hYO : Y ∉ σ.O) (hYI : Y ∉ σ.I) (ha : a ∈ X) (hb : b ∈ Y)
      (hab : s(a, b) ∈ E) (ht : Tight w σ s(a, b)) (hZ : Z ∈ σ.S) (hc : c ∈ Y) (hd : d ∈ Z)
      (hYZ : Y ≠ Z) (hcd : s(c, d) ∈ σ.M) :
      Step σ { σ with O := insert Z σ.O, I := insert Y σ.I }
  /-- Collapse a blossom (Subroutine 17.5, case 3 and Subroutine 17.2): an odd cycle of
  distinct tree nodes joined by tight edges, matched at odd positions, starting from an outer
  node `C 0` reached from the root by a walk `A` that avoids the rest of the cycle. -/
  | shrink {σ : State V} (hv : Valid σ) (c : Cyc V) (hodd : Odd c.n) (h3 : 3 ≤ c.n)
      (hC : ∀ i < c.n, c.C i ∈ σ.O ∨ c.C i ∈ σ.I) (hC0 : c.C 0 ∈ σ.O)
      (hinj : ∀ i < c.n, ∀ j < c.n, c.C i = c.C j → i = j)
      (ha : ∀ i < c.n, c.a i ∈ c.C i) (hb : ∀ i < c.n, c.b i ∈ c.C (nxt c.n i))
      (he : ∀ i < c.n, c.edge i ∈ E) (ht : ∀ i < c.n, Tight w σ (c.edge i))
      (halt : ∀ i < c.n, (c.edge i ∈ σ.M ↔ Odd i)) (p : ℕ) (A : Walk E w σ p) (hp : Even p)
      (hA : A.node p = c.C 0) (hAs : ∀ t < p, ∀ i < c.n, A.node t ≠ c.C i) :
      Step σ (shrunk σ c)
  /-- Expand an inner blossom `B` of weight `0` (Subroutine 17.3, step 6(c)): `W` reaches it by
  an edge into `C (π 0)`; the even alternating path `π` of its sub-nodes ends at the sub-node
  matched out of `B`. -/
  | expand {σ : State V} (hv : Valid σ) {B : Finset V} (hB : B ∈ σ.Ω) (hBI : B ∈ σ.I)
      (hz : σ.z B = 0) (q : ℕ) (W : Walk E w σ q) (hq : Odd q) (hWB : W.node q = B)
      (hWs : ∀ t < q, W.node t ≠ B) (m : ℕ) (π : ℕ → ℕ) (ps pt : ℕ → V)
      (hπ : ∀ t ≤ 2 * m, π t < (σ.cyc B).n)
      (hπinj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, π t = π t' → t = t')
      (hπ0 : W.tgt (q - 1) ∈ (σ.cyc B).C (π 0))
      (hps : ∀ t < 2 * m, ps t ∈ (σ.cyc B).C (π t))
      (hpt : ∀ t < 2 * m, pt t ∈ (σ.cyc B).C (π (t + 1)))
      (hpe : ∀ t < 2 * m, s(ps t, pt t) ∈ E) (hptt : ∀ t < 2 * m, Tight w σ s(ps t, pt t))
      (hpalt : ∀ t < 2 * m, (s(ps t, pt t) ∈ σ.M ↔ Even t))
      (hend : ∀ e ∈ σ.M, ∀ u ∈ e, u ∈ B → ¬ e.toFinset ⊆ B → u ∈ (σ.cyc B).C (π (2 * m))) :
      Step σ (expanded σ B m π)
  /-- Adjust the weights (Subroutine 17.4) when no other step of the tree applies. -/
  | adjust {σ : State V} (hv : Valid σ) (h1 : ¬ Ev1 σ) (h2 : ¬ Ev2 E w σ) (h3 : ¬ Ev3 E w σ)
      (h4 : ¬ Ev4 σ) : Step σ (adjusted E w σ)
  /-- Start a new tree at an unmatched vertex of positive weight (step 2). -/
  | reroot {σ : State V} (hv : ¬ Valid σ) (r' : V) (hr' : r' ∉ cover σ.M) (hx : 0 < σ.x r')
      (X : Finset V) (hX : X ∈ σ.S) (hrX : r' ∈ X) :
      Step σ { σ with r := r', O := {X}, I := ∅ }

/-! ### Augment, reroot and grow preserve the invariants -/

section Easy

variable {σ : State V}

theorem inv_augment (hinv : Inv E w σ) {M' : Finset (Sym2 V)} (hm : IsMatching E M')
    (ht : ∀ e ∈ M', Tight w σ e) (hf : ∀ B ∈ σ.Ω, Fits M' B (σ.cyc B)) :
    Inv E w { σ with M := M', O := ∅, I := ∅ } where
  matching := hm
  x_nonneg := hinv.x_nonneg
  z_nonneg := hinv.z_nonneg
  feasible := hinv.feasible
  tight := ht
  wf := hinv.wf
  fits := hf
  S_cover := hinv.S_cover
  S_disj := hinv.S_disj
  S_node := hinv.S_node
  inS := hinv.inS
  O_sub := empty_subset _
  I_sub := empty_subset _
  OI := by simp
  root := by simp
  medge := by simp
  inner_cover := by simp
  outer_walk := by simp
  inner_walk := by simp

/-- The walk consisting of a single node. -/
def Walk.single (σ : State V) (X : Finset V) (hr : σ.r ∈ X) (hX : X ∈ σ.O) : Walk E w σ 0 where
  node _ := X
  src _ := σ.r
  tgt _ := σ.r
  root := hr
  lab i hi := by
    obtain rfl : i = 0 := by omega
    exact ⟨fun _ => hX, fun h => absurd h (by decide)⟩
  src_mem i hi := absurd hi (by omega)
  tgt_mem i hi := absurd hi (by omega)
  edge_mem i hi := absurd hi (by omega)
  tight i hi := absurd hi (by omega)
  alt i hi := absurd hi (by omega)

theorem inv_reroot (hE : Loopless E) (hinv : Inv E w σ) {r' : V} (hr' : r' ∉ cover σ.M)
    {X : Finset V} (hX : X ∈ σ.S) (hrX : r' ∈ X) :
    Inv E w { σ with r := r', O := {X}, I := ∅ } where
  matching := hinv.matching
  x_nonneg := hinv.x_nonneg
  z_nonneg := hinv.z_nonneg
  feasible := hinv.feasible
  tight := hinv.tight
  wf := hinv.wf
  fits := hinv.fits
  S_cover := hinv.S_cover
  S_disj := hinv.S_disj
  S_node := hinv.S_node
  inS := hinv.inS
  O_sub := singleton_subset_iff.mpr hX
  I_sub := empty_subset _
  OI := by simp
  root := fun _ => hr'
  medge := by
    intro e he X' hX' Y hY u hue v hve huX hvY hne
    refine ⟨fun hO => ?_, fun hI => by simp at hI⟩
    rw [mem_singleton] at hO
    subst hO
    exact absurd (hinv.no_ext_of_exposed hE hX hrX hr' he hue huX)
      (hinv.not_sub hX hY hne hve hvY)
  inner_cover := by simp
  outer_walk := by
    intro X' hX'
    rw [mem_singleton] at hX'
    subst hX'
    exact ⟨0, Walk.single { σ with r := r', O := {X'}, I := ∅ } X' hrX (mem_singleton_self _),
      ⟨0, rfl⟩, rfl⟩
  inner_walk := by simp

theorem inv_grow (hE : Loopless E) (hinv : Inv E w σ) {X Y Z : Finset V}
    {a b c d : V} (hX : X ∈ σ.O) (hY : Y ∈ σ.S) (hYO : Y ∉ σ.O) (hYI : Y ∉ σ.I) (ha : a ∈ X)
    (hb : b ∈ Y) (hab : s(a, b) ∈ E) (ht : Tight w σ s(a, b)) (hZ : Z ∈ σ.S) (hc : c ∈ Y)
    (hd : d ∈ Z) (hYZ : Y ≠ Z) (hcd : s(c, d) ∈ σ.M) :
    Inv E w { σ with O := insert Z σ.O, I := insert Y σ.I } := by
  have hZO : Z ∉ σ.O := fun h =>
    hYI ((hinv.medge _ hcd Z hZ Y hY d (Sym2.mem_mk_right _ _) c (Sym2.mem_mk_left _ _) hd hc
      (Ne.symm hYZ)).1 h)
  have hZI : Z ∉ σ.I := fun h =>
    hYO ((hinv.medge _ hcd Z hZ Y hY d (Sym2.mem_mk_right _ _) c (Sym2.mem_mk_left _ _) hd hc
      (Ne.symm hYZ)).2 h)
  have hXY : X ≠ Y := fun h => hYO (h ▸ hX)
  have hcdY : ¬ (s(c, d)).toFinset ⊆ Y := hinv.not_sub hY hZ hYZ (Sym2.mem_mk_right _ _) hd
  have hcdZ : ¬ (s(c, d)).toFinset ⊆ Z :=
    hinv.not_sub hZ hY (Ne.symm hYZ) (Sym2.mem_mk_left _ _) hc
  have habM : s(a, b) ∉ σ.M := fun h =>
    hYI ((hinv.medge _ h X (hinv.O_sub hX) Y hY a (Sym2.mem_mk_left _ _) b
      (Sym2.mem_mk_right _ _) ha hb hXY).1 hX)
  -- the matched edge at `Y` or `Z` going out is `cd`
  have hext : ∀ {W'}, (W' = Y ∨ W' = Z) → ∀ e ∈ σ.M, ∀ u ∈ e, u ∈ W' →
      ¬ e.toFinset ⊆ W' → e = s(c, d) := by
    rintro W' (rfl | rfl) e he u hue huW hout
    · exact hinv.ext_unique hE hY he hcd hue huW hout (Sym2.mem_mk_left _ _) hc hcdY
    · exact hinv.ext_unique hE hZ he hcd hue huW hout (Sym2.mem_mk_right _ _) hd hcdZ
  let τ : State V := { σ with O := insert Z σ.O, I := insert Y σ.I }
  have hOτ : σ.O ⊆ τ.O := subset_insert _ _
  have hIτ : σ.I ⊆ τ.I := subset_insert _ _
  obtain ⟨p, WX, hp, hWX⟩ := hinv.outer_walk X hX
  let WX' : Walk E w τ p := WX.mono (τ := τ) rfl hOτ hIτ rfl rfl
  let WY : Walk E w τ (p + 1) := WX'.append 1 (fun _ => Y) (fun _ => a) (fun _ => b)
    (by change a ∈ WX.node p; rw [hWX]; exact ha) (fun t h1 h2 => by omega) (fun _ _ => hb)
    (fun _ _ => hab) (fun _ _ => ht)
    (fun t ht' => by
      obtain rfl : t = 0 := by omega
      simp only [add_zero]
      exact ⟨fun h => absurd h habM, fun h => absurd hp (Nat.not_even_iff_odd.mpr h)⟩)
    (fun t h1 h2 => by
      obtain rfl : t = 1 := by omega
      exact ⟨fun h => absurd h (by rw [Nat.even_add_one]; exact not_not.mpr hp),
        fun _ => mem_insert_self _ _⟩)
  let WZ : Walk E w τ (p + 2) := WX'.append 2 (fun t => if t = 1 then Y else Z)
    (fun t => if t = 0 then a else c) (fun t => if t = 0 then b else d)
    (by change (if 0 = 0 then a else c) ∈ WX.node p; rw [hWX]; simpa using ha)
    (fun t h1 h2 => by obtain rfl : t = 1 := by omega
                       simpa using hc)
    (fun t ht' => by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simpa using hb
      · simpa using hd)
    (fun t ht' => by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simpa using hab
      · simpa using hinv.matching.subset hcd)
    (fun t ht' => by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [↓reduceIte]; exact ht
      · simp only [one_ne_zero, ↓reduceIte]; exact hinv.tight _ hcd)
    (fun t ht' => by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl
      · simp only [add_zero, ↓reduceIte]
        exact ⟨fun h => absurd h habM, fun h => absurd hp (Nat.not_even_iff_odd.mpr h)⟩
      · simp only [one_ne_zero, ↓reduceIte]
        exact ⟨fun _ => hp.add_one, fun _ => hcd⟩)
    (fun t h1 h2 => by
      rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
      · simp only [↓reduceIte]
        exact ⟨fun h => absurd h (by rw [Nat.even_add_one]; exact not_not.mpr hp),
          fun _ => mem_insert_self _ _⟩
      · simp only [OfNat.ofNat_ne_one, ↓reduceIte]
        exact ⟨fun _ => mem_insert_self _ _,
          fun h => by rcases hp with ⟨k, hk⟩; rcases h with ⟨l, hl⟩; omega⟩)
  refine
    { matching := hinv.matching
      x_nonneg := hinv.x_nonneg
      z_nonneg := hinv.z_nonneg
      feasible := hinv.feasible
      tight := hinv.tight
      wf := hinv.wf
      fits := hinv.fits
      S_cover := hinv.S_cover
      S_disj := hinv.S_disj
      S_node := hinv.S_node
      inS := hinv.inS
      O_sub := insert_subset hZ hinv.O_sub
      I_sub := insert_subset hY hinv.I_sub
      OI := ?_
      root := fun _ => hinv.root ⟨X, hX⟩
      medge := ?_
      inner_cover := ?_
      outer_walk := ?_
      inner_walk := ?_ }
  · intro X' hO hI
    rcases mem_insert.mp hO with rfl | hO <;> rcases mem_insert.mp hI with h | hI
    · exact hYZ h.symm
    · exact hZI hI
    · exact hYO (h ▸ hO)
    · exact hinv.OI _ hO hI
  · intro e he X' hX' Y' hY' u hue v hve huX hvY hne
    have hout : ¬ e.toFinset ⊆ X' := hinv.not_sub hX' hY' hne hve hvY
    constructor
    · intro hO
      rcases mem_insert.mp hO with hXZ | hO
      · have := hext (Or.inr hXZ) e he u hue huX hout
        rw [this] at hve
        rcases Sym2.mem_iff.mp hve with h | h
        · rw [h] at hvY; rw [hinv.node_eq hY' hY hvY hc]; exact mem_insert_self _ _
        · rw [h] at hvY; exact absurd (hinv.node_eq hY' hX' hvY (hXZ ▸ hd)) (Ne.symm hne)
      · exact mem_insert_of_mem ((hinv.medge e he X' hX' Y' hY' u hue v hve huX hvY hne).1 hO)
    · intro hI
      rcases mem_insert.mp hI with hXY' | hI
      · have := hext (Or.inl hXY') e he u hue huX hout
        rw [this] at hve
        rcases Sym2.mem_iff.mp hve with h | h
        · rw [h] at hvY; exact absurd (hinv.node_eq hY' hX' hvY (hXY' ▸ hc)) (Ne.symm hne)
        · rw [h] at hvY; rw [hinv.node_eq hY' hZ hvY hd]; exact mem_insert_self _ _
      · exact mem_insert_of_mem ((hinv.medge e he X' hX' Y' hY' u hue v hve huX hvY hne).2 hI)
  · intro Y' hY'
    rcases mem_insert.mp hY' with rfl | hY'
    · exact hinv.sub_cover_of_ext hE hY hcd (Sym2.mem_mk_left _ _) hc hcdY
    · exact hinv.inner_cover Y' hY'
  · intro X' hX'
    rcases mem_insert.mp hX' with rfl | hX'
    · refine ⟨p + 2, WZ, hp.add (even_two), ?_⟩
      simp [WZ, Walk.append]
    · obtain ⟨n, W, hn, hW⟩ := hinv.outer_walk X' hX'
      exact ⟨n, W.mono rfl hOτ hIτ rfl rfl, hn, hW⟩
  · intro Y' hY'
    rcases mem_insert.mp hY' with rfl | hY'
    · refine ⟨p + 1, WY, hp.add_one, ?_⟩
      simp [WY, Walk.append]
    · obtain ⟨n, W, hn, hW⟩ := hinv.inner_walk Y' hY'
      exact ⟨n, W.mono rfl hOτ hIτ rfl rfl, hn, hW⟩

end Easy

/-! ### The weight adjustment preserves the invariants -/

section Adjust

variable {σ : State V}

theorem load_adjusted {u v : V} (huv : u ≠ v) :
    (adjusted E w σ).dual.load s(u, v) = σ.dual.load s(u, v) + (dx E w σ u + dx E w σ v) +
      ∑ B ∈ σ.Ω with s(u, v).toFinset ⊆ B, dz E w σ B := by
  simp only [Dual.load, State.dual, adjusted, pot_mk _ huv, sum_add_distrib]
  ring

theorem dx_of_mem (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S) {v : V} (hv : v ∈ X) :
    dx E w σ v = if X ∈ σ.O then -delta E w σ else if X ∈ σ.I then delta E w σ else 0 := by
  unfold dx
  simp only [hinv.mem_Overt_iff hX hv, hinv.mem_Ivert_iff hX hv]

theorem sum_dz_diff (hinv : Inv E w σ) {X Y : Finset V} (hX : X ∈ σ.S) (hY : Y ∈ σ.S)
    (hXY : X ≠ Y) {u v : V} (hu : u ∈ X) (hv : v ∈ Y) :
    ∑ B ∈ σ.Ω with s(u, v).toFinset ⊆ B, dz E w σ B = 0 := by
  refine sum_eq_zero fun B hB => ?_
  obtain ⟨-, hsub⟩ := mem_filter.mp hB
  have huB : u ∈ B := hsub (by simp)
  have hvB : v ∈ B := hsub (by simp)
  unfold dz
  split_ifs with h1 h2
  · exact absurd ((hinv.node_eq hX (hinv.O_sub h1) hu huB).trans
      (hinv.node_eq hY (hinv.O_sub h1) hv hvB).symm) hXY
  · exact absurd ((hinv.node_eq hX (hinv.I_sub h2) hu huB).trans
      (hinv.node_eq hY (hinv.I_sub h2) hv hvB).symm) hXY
  · rfl

theorem sum_dz_same (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S) {u v : V} (huv : u ≠ v)
    (hu : u ∈ X) (hv : v ∈ X) :
    ∑ B ∈ σ.Ω with s(u, v).toFinset ⊆ B, dz E w σ B = dz E w σ X := by
  have hXΩ : X ∈ σ.Ω := by
    rcases hinv.S_node X hX with h | ⟨y, rfl⟩
    · exact h
    · rw [mem_singleton] at hu hv; exact absurd (hu.trans hv.symm) huv
  rw [sum_eq_single_of_mem X (mem_filter.mpr ⟨hXΩ, by
    intro y hy; rw [Sym2.mem_toFinset, Sym2.mem_iff] at hy; rcases hy with rfl | rfl <;>
      assumption⟩)]
  intro B hB hBX
  obtain ⟨-, hsub⟩ := mem_filter.mp hB
  have huB : u ∈ B := hsub (by simp)
  unfold dz
  split_ifs with h1 h2
  · exact absurd (hinv.node_eq (hinv.O_sub h1) hX huB hu) hBX
  · exact absurd (hinv.node_eq (hinv.I_sub h2) hX huB hu) hBX
  · rfl

/-- Edges inside a surface node keep their load. -/
theorem load_adjusted_same (hinv : Inv E w σ) {X : Finset V} (hX : X ∈ σ.S) {u v : V}
    (huv : u ≠ v) (hu : u ∈ X) (hv : v ∈ X) :
    (adjusted E w σ).dual.load s(u, v) = σ.dual.load s(u, v) := by
  rw [load_adjusted huv, sum_dz_same hinv hX huv hu hv, dx_of_mem hinv hX hu,
    dx_of_mem hinv hX hv]
  unfold dz
  split_ifs <;> ring

/-- Edges between two surface nodes change by the changes of their ends. -/
theorem load_adjusted_diff (hinv : Inv E w σ) {X Y : Finset V} (hX : X ∈ σ.S) (hY : Y ∈ σ.S)
    (hXY : X ≠ Y) {u v : V} (hu : u ∈ X) (hv : v ∈ Y) :
    (adjusted E w σ).dual.load s(u, v) =
      σ.dual.load s(u, v) + (dx E w σ u + dx E w σ v) := by
  have huv : u ≠ v := fun h => hXY (hinv.node_eq hX hY hu (h ▸ hv))
  rw [load_adjusted huv, sum_dz_diff hinv hX hY hXY hu hv, add_zero]

theorem cands_nonneg (hinv : Inv E w σ) {q : ℚ} (hq : q ∈ cands E w σ) : 0 ≤ q := by
  classical
  simp only [cands, mem_union, mem_image, mem_filter] at hq
  rcases hq with ((⟨v, -, rfl⟩ | ⟨e, ⟨he, -⟩, rfl⟩) | ⟨e, ⟨he, -⟩, rfl⟩) | ⟨B, ⟨-, hB⟩, rfl⟩
  · exact hinv.x_nonneg v
  · unfold slack; linarith [hinv.feasible e he]
  · unfold slack; linarith [hinv.feasible e he]
  · linarith [hinv.z_nonneg B hB]

theorem cands_nonempty (hv : Valid σ) : (cands E w σ).Nonempty := by
  classical
  refine ⟨σ.x σ.r, ?_⟩
  simp only [cands, mem_union, mem_image]
  exact Or.inl (Or.inl (Or.inl ⟨σ.r, hv.1, rfl⟩))

theorem delta_le (hv : Valid σ) {q : ℚ} (hq : q ∈ cands E w σ) : delta E w σ ≤ q := by
  unfold delta
  simp only [cands_nonempty hv, ↓reduceDIte]
  exact min'_le _ _ hq

theorem delta_mem (hv : Valid σ) : delta E w σ ∈ cands E w σ := by
  unfold delta
  simp only [cands_nonempty hv, ↓reduceDIte]
  exact min'_mem _ _

theorem delta_nonneg (hinv : Inv E w σ) (hv : Valid σ) : 0 ≤ delta E w σ :=
  cands_nonneg hinv (delta_mem hv)

theorem delta_le_x (hv : Valid σ) {v : V} (hvO : v ∈ σ.Overt) : delta E w σ ≤ σ.x v := by
  classical
  refine delta_le hv ?_
  simp only [cands, mem_union, mem_image]
  exact Or.inl (Or.inl (Or.inl ⟨v, hvO, rfl⟩))

theorem delta_le_out2 (hv : Valid σ) {e : Sym2 V} (he : e ∈ E) (h2 : Out2 σ e) :
    delta E w σ ≤ slack w σ e := by
  classical
  refine delta_le hv ?_
  simp only [cands, mem_union, mem_image, mem_filter]
  exact Or.inl (Or.inl (Or.inr ⟨e, ⟨he, h2⟩, rfl⟩))

theorem delta_le_out3 (hv : Valid σ) {e : Sym2 V} (he : e ∈ E) (h3 : Out3 σ e) :
    delta E w σ ≤ slack w σ e / 2 := by
  classical
  refine delta_le hv ?_
  simp only [cands, mem_union, mem_image, mem_filter]
  exact Or.inl (Or.inr ⟨e, ⟨he, h3⟩, rfl⟩)

theorem delta_le_z (hv : Valid σ) {B : Finset V} (hBI : B ∈ σ.I) (hB : B ∈ σ.Ω) :
    delta E w σ ≤ σ.z B / 2 := by
  classical
  refine delta_le hv ?_
  simp only [cands, mem_union, mem_image, mem_filter]
  exact Or.inr ⟨B, ⟨hBI, hB⟩, rfl⟩

/-- The node of a vertex. -/
theorem Inv.exists_node (hinv : Inv E w σ) (v : V) : ∃ X ∈ σ.S, v ∈ X := hinv.S_cover v

/-- Loads of edges joining an outer and an inner node do not change. -/
theorem load_adjusted_OI (hinv : Inv E w σ) {X Y : Finset V} (hX : X ∈ σ.O) (hY : Y ∈ σ.I)
    {u v : V} (hu : u ∈ X) (hv : v ∈ Y) :
    (adjusted E w σ).dual.load s(u, v) = σ.dual.load s(u, v) := by
  have hXY : X ≠ Y := fun h => hinv.OI X hX (h ▸ hY)
  rw [load_adjusted_diff hinv (hinv.O_sub hX) (hinv.I_sub hY) hXY hu hv,
    dx_of_mem hinv (hinv.O_sub hX) hu, dx_of_mem hinv (hinv.I_sub hY) hv]
  have hYO : Y ∉ σ.O := fun h => hinv.OI Y h hY
  simp [hX, hY, hYO]

/-- A walk survives the adjustment: each of its edges joins an outer and an inner node. -/
noncomputable def Walk.toAdjusted (hinv : Inv E w σ) {n : ℕ} (W : Walk E w σ n) :
    Walk E w (adjusted E w σ) n :=
  W.remap W.node (fun _ _ => subset_rfl) rfl W.lab (fun i hi => by
    unfold Tight
    rcases Nat.even_or_odd i with h | h
    · rw [load_adjusted_OI hinv ((W.lab i hi.le).1 h) ((W.lab (i + 1) hi).2 h.add_one)
        (W.src_mem i hi) (W.tgt_mem i hi)]
      exact W.tight i hi
    · rw [Sym2.eq_swap, load_adjusted_OI hinv ((W.lab (i + 1) hi).1 h.add_one)
        ((W.lab i hi.le).2 h) (W.tgt_mem i hi) (W.src_mem i hi), ← Sym2.eq_swap]
      exact W.tight i hi) (fun _ _ => Iff.rfl)

theorem inv_adjusted (hE : Loopless E) (hinv : Inv E w σ) (hv : Valid σ) :
    Inv E w (adjusted E w σ) := by
  have hΔ := delta_nonneg hinv hv
  -- loads of edges inside a surface node do not change
  have same : ∀ e ∈ E, ∀ X ∈ σ.S, e.toFinset ⊆ X →
      (adjusted E w σ).dual.load e = σ.dual.load e := by
    intro e he X hX hsub
    induction e using Sym2.ind with
    | mk u v =>
      have huv : u ≠ v := fun h => hE _ he (Sym2.mk_isDiag_iff.mpr h)
      exact load_adjusted_same hinv hX huv (hsub (by simp)) (hsub (by simp))
  -- the M-edges and walk edges join an outer and an inner node, or two unlabelled nodes
  have tightM : ∀ e ∈ σ.M, (adjusted E w σ).dual.load e = σ.dual.load e := by
    intro e he
    induction e using Sym2.ind with
    | mk u v =>
      obtain ⟨X, hX, hu⟩ := hinv.S_cover u
      obtain ⟨Y, hY, hv'⟩ := hinv.S_cover v
      by_cases hXY : X = Y
      · subst hXY
        exact same _ (hinv.matching.subset he) X hX (by
          intro y hy; rw [Sym2.mem_toFinset, Sym2.mem_iff] at hy
          rcases hy with rfl | rfl <;> assumption)
      have h1 := hinv.medge _ he X hX Y hY u (Sym2.mem_mk_left _ _) v (Sym2.mem_mk_right _ _) hu
        hv' hXY
      have h2 := hinv.medge _ he Y hY X hX v (Sym2.mem_mk_right _ _) u (Sym2.mem_mk_left _ _) hv'
        hu (Ne.symm hXY)
      rw [load_adjusted_diff hinv hX hY hXY hu hv', dx_of_mem hinv hX hu,
        dx_of_mem hinv hY hv']
      by_cases hXO : X ∈ σ.O
      · have hYO : Y ∉ σ.O := fun h => hinv.OI Y h (h1.1 hXO)
        simp [hXO, h1.1 hXO, hYO]
      by_cases hXI : X ∈ σ.I
      · simp [hXO, hXI, h1.2 hXI]
      have hYO : Y ∉ σ.O := fun h => hXI (h2.1 h)
      have hYI : Y ∉ σ.I := fun h => hXO (h2.2 h)
      simp [hXO, hXI, hYO, hYI]
  have hT : ∀ e, e ∈ E → (∃ X ∈ σ.S, e.toFinset ⊆ X) →
      (Tight w (adjusted E w σ) e ↔ Tight w σ e) := by
    rintro e he ⟨X, hX, hsub⟩
    unfold Tight; rw [same e he X hX hsub]
  have wf := hinv.wf
  refine
    { matching := hinv.matching
      x_nonneg := ?_
      z_nonneg := ?_
      feasible := ?_
      tight := fun e he => by unfold Tight; rw [tightM e he]; exact hinv.tight e he
      wf := ?_
      fits := hinv.fits
      S_cover := hinv.S_cover
      S_disj := hinv.S_disj
      S_node := hinv.S_node
      inS := hinv.inS
      O_sub := hinv.O_sub
      I_sub := hinv.I_sub
      OI := hinv.OI
      root := hinv.root
      medge := hinv.medge
      inner_cover := hinv.inner_cover
      outer_walk := ?_
      inner_walk := ?_ }
  · intro v
    change 0 ≤ σ.x v + dx E w σ v
    unfold dx
    split_ifs with h1 h2
    · linarith [delta_le_x (E := E) (w := w) hv h1]
    · linarith [hinv.x_nonneg v]
    · linarith [hinv.x_nonneg v]
  · intro B hB
    change 0 ≤ σ.z B + dz E w σ B
    unfold dz
    split_ifs with h1 h2
    · linarith [hinv.z_nonneg B hB]
    · linarith [delta_le_z (E := E) (w := w) hv h2 hB]
    · linarith [hinv.z_nonneg B hB]
  · intro e he
    induction e using Sym2.ind with
    | mk u v =>
      obtain ⟨X, hX, hu⟩ := hinv.S_cover u
      obtain ⟨Y, hY, hv'⟩ := hinv.S_cover v
      have hf := hinv.feasible _ he
      by_cases hXY : X = Y
      · subst hXY
        rw [same _ he X hX (by
          intro y hy; rw [Sym2.mem_toFinset, Sym2.mem_iff] at hy
          rcases hy with rfl | rfl <;> assumption)]
        exact hf
      rw [load_adjusted_diff hinv hX hY hXY hu hv']
      have hdx : ∀ {Z : Finset V} {y : V}, Z ∈ σ.S → y ∈ Z → -delta E w σ ≤ dx E w σ y := by
        intro Z y hZ hy
        rw [dx_of_mem hinv hZ hy]
        split_ifs <;> linarith
      have hdxO : ∀ {Z : Finset V} {y : V}, Z ∈ σ.S → y ∈ Z → Z ∉ σ.O → 0 ≤ dx E w σ y := by
        intro Z y hZ hy hZO
        rw [dx_of_mem hinv hZ hy]
        split_ifs <;> linarith
      have hdxI : ∀ {Z : Finset V} {y : V}, Z ∈ σ.S → y ∈ Z → Z ∈ σ.I →
          dx E w σ y = delta E w σ := by
        intro Z y hZ hy hZI
        rw [dx_of_mem hinv hZ hy]
        have hZO : Z ∉ σ.O := fun h => hinv.OI Z h hZI
        simp [hZI, hZO]
      by_cases hXO : X ∈ σ.O <;> by_cases hYO : Y ∈ σ.O
      · -- two outer nodes: half the slack
        have := delta_le_out3 (w := w) hv he ⟨u, v, rfl, (hinv.mem_Overt_iff hX hu).mpr hXO,
          (hinv.mem_Overt_iff hY hv').mpr hYO, fun Z hZ huZ hvZ =>
            hXY ((hinv.node_eq hX hZ hu huZ).trans (hinv.node_eq hZ hY hvZ hv'))⟩
        unfold slack at this
        linarith [hdx hX hu, hdx hY hv']
      · by_cases hYI : Y ∈ σ.I
        · linarith [hdx hX hu, hdxI hY hv' hYI]
        · have := delta_le_out2 (w := w) hv he ⟨u, v, rfl, (hinv.mem_Overt_iff hX hu).mpr hXO,
            fun h => hYO ((hinv.mem_Overt_iff hY hv').mp h),
            fun h => hYI ((hinv.mem_Ivert_iff hY hv').mp h)⟩
          unfold slack at this
          linarith [hdx hX hu, hdxO hY hv' hYO]
      · by_cases hXI : X ∈ σ.I
        · linarith [hdx hY hv', hdxI hX hu hXI]
        · have := delta_le_out2 (w := w) hv he ⟨v, u, Sym2.eq_swap,
            (hinv.mem_Overt_iff hY hv').mpr hYO, fun h => hXO ((hinv.mem_Overt_iff hX hu).mp h),
            fun h => hXI ((hinv.mem_Ivert_iff hX hu).mp h)⟩
          unfold slack at this
          linarith [hdx hY hv', hdxO hX hu hXO]
      · linarith [hdxO hX hu hXO, hdxO hY hv' hYO]
  · exact
      { odd := wf.odd, three := wf.three, node := wf.node, a_mem := wf.a_mem, b_mem := wf.b_mem
        edge_mem := wf.edge_mem
        edge_T := fun B hB i hi => by
          obtain ⟨X, hX, hBX⟩ := hinv.inS B hB
          exact (hT _ (wf.edge_mem B hB i hi) ⟨X, hX, (wf.edge_subset hB hi).trans hBX⟩).mpr
            (wf.edge_T B hB i hi)
        disj := wf.disj, union := wf.union, nested := wf.nested }
  · intro X hX
    obtain ⟨n, W, hn, hW⟩ := hinv.outer_walk X hX
    exact ⟨n, W.toAdjusted hinv, hn, hW⟩
  · intro Y hY
    obtain ⟨n, W, hn, hW⟩ := hinv.inner_walk Y hY
    exact ⟨n, W.toAdjusted hinv, hn, hW⟩

end Adjust

/-! ### Collapsing a blossom preserves the invariants -/

section Shrink

variable {σ : State V}

theorem mem_cycSet {c : Cyc V} {v : V} : v ∈ cycSet c ↔ ∃ i < c.n, v ∈ c.C i := by
  simp [cycSet]

theorem mem_cycNodes {c : Cyc V} {X : Finset V} : X ∈ cycNodes c ↔ ∃ i < c.n, c.C i = X := by
  simp [cycNodes]

variable (E w) in
/-- The hypotheses of the `shrink` step on the cycle. -/
structure ShrinkData (σ : State V) (c : Cyc V) : Prop where
  odd : Odd c.n
  three : 3 ≤ c.n
  lab : ∀ i < c.n, c.C i ∈ σ.O ∨ c.C i ∈ σ.I
  zero : c.C 0 ∈ σ.O
  inj : ∀ i < c.n, ∀ j < c.n, c.C i = c.C j → i = j
  a_mem : ∀ i < c.n, c.a i ∈ c.C i
  b_mem : ∀ i < c.n, c.b i ∈ c.C (nxt c.n i)
  edge_mem : ∀ i < c.n, c.edge i ∈ E
  tight : ∀ i < c.n, Tight w σ (c.edge i)
  alt : ∀ i < c.n, (c.edge i ∈ σ.M ↔ Odd i)

namespace ShrinkData

variable {c : Cyc V}

theorem n_pos (hd : ShrinkData E w σ c) : 0 < c.n := by have := hd.three; omega

theorem C_S (hinv : Inv E w σ) (hd : ShrinkData E w σ c) {i : ℕ} (hi : i < c.n) :
    c.C i ∈ σ.S := by
  rcases hd.lab i hi with h | h
  · exact hinv.O_sub h
  · exact hinv.I_sub h

theorem idx (hinv : Inv E w σ) (hd : ShrinkData E w σ c) {i k : ℕ} (hi : i < c.n)
    (hk : k < c.n) {v : V} (h1 : v ∈ c.C i) (h2 : v ∈ c.C k) : i = k :=
  hd.inj i hi k hk (hinv.node_eq (hd.C_S hinv hi) (hd.C_S hinv hk) h1 h2)

theorem C_sub (_hd : ShrinkData E w σ c) {i : ℕ} (hi : i < c.n) : c.C i ⊆ cycSet c :=
  fun _ hv => mem_cycSet.mpr ⟨i, hi, hv⟩

theorem edge_sub (hd : ShrinkData E w σ c) {i : ℕ} (hi : i < c.n) {v : V}
    (hv : v ∈ c.edge i) : v ∈ cycSet c := by
  rcases Sym2.mem_iff.mp hv with rfl | rfl
  · exact hd.C_sub hi (hd.a_mem i hi)
  · exact hd.C_sub (nxt_lt hd.n_pos) (hd.b_mem i hi)

/-- The cycle is not inside one surface node. -/
theorem not_sub_node (hinv : Inv E w σ) (hd : ShrinkData E w σ c) {X : Finset V}
    (hX : X ∈ σ.S) (hsub : cycSet c ⊆ X) : False := by
  have h0 := hinv.node_eq (hd.C_S hinv hd.n_pos) hX (hd.a_mem 0 hd.n_pos)
    (hsub (hd.C_sub hd.n_pos (hd.a_mem 0 hd.n_pos)))
  have h1 := hinv.node_eq (hd.C_S hinv (by have := hd.three; omega : 1 < c.n)) hX
    (hd.a_mem 1 (by have := hd.three; omega))
    (hsub (hd.C_sub (by have := hd.three; omega) (hd.a_mem 1 (by have := hd.three; omega))))
  have := hd.inj 0 hd.n_pos 1 (by have := hd.three; omega) (h0.trans h1.symm)
  omega

theorem notMem_Ω (hinv : Inv E w σ) (hd : ShrinkData E w σ c) : cycSet c ∉ σ.Ω := by
  intro h
  obtain ⟨X, hX, hsub⟩ := hinv.inS _ h
  exact hd.not_sub_node hinv hX hsub

theorem notMem_S (hinv : Inv E w σ) (hd : ShrinkData E w σ c) : cycSet c ∉ σ.S :=
  fun h => hd.not_sub_node hinv h subset_rfl

/-- A matched edge leaving the cycle leaves it from `C 0`. -/
theorem ext_zero (hE : Loopless E) (hinv : Inv E w σ) (hd : ShrinkData E w σ c) {e : Sym2 V}
    (he : e ∈ σ.M) {u v : V} (hue : u ∈ e) (hve : v ∈ e) {i : ℕ} (hi : i < c.n)
    (hu : u ∈ c.C i) (hv : v ∉ cycSet c) : i = 0 := by
  by_contra hi0
  have hn := hd.n_pos
  -- the matched cycle edge at `C i`
  obtain ⟨k, hk, hkM, y, hyk, hyC, hz⟩ : ∃ k < c.n, c.edge k ∈ σ.M ∧ ∃ y ∈ c.edge k,
      y ∈ c.C i ∧ ∃ y' ∈ c.edge k, y' ∉ c.C i := by
    rcases Nat.even_or_odd i with hev | hodd
    · have hp := prv_eq hi
      simp only [hi0, ↓reduceIte] at hp
      have hpl : prv c.n i < c.n := prv_lt hn
      refine ⟨prv c.n i, hpl, (hd.alt _ hpl).mpr (by
        rw [hp]; rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩), c.b (prv c.n i),
        Sym2.mem_mk_right _ _, ?_, c.a (prv c.n i), Sym2.mem_mk_left _ _, fun h => ?_⟩
      · have := hd.b_mem _ hpl; rwa [nxt_prv hi] at this
      · have := hd.idx hinv hpl hi (hd.a_mem _ hpl) h
        rw [hp] at this; omega
    · refine ⟨i, hi, (hd.alt i hi).mpr hodd, c.a i, Sym2.mem_mk_left _ _, hd.a_mem i hi,
        c.b i, Sym2.mem_mk_right _ _, fun h => ?_⟩
      have := hd.idx hinv (nxt_lt hn) hi (hd.b_mem i hi) h
      exact nxt_ne_self (by have := hd.three; omega) hi this
  obtain ⟨y', hy'k, hy'C⟩ := hz
  have heq := hinv.ext_unique hE (hd.C_S hinv hi) he hkM hue hu
    (fun h => hv (hd.C_sub hi (h (Sym2.mem_toFinset.mpr hve)))) hyk hyC
    (fun h => hy'C (h (Sym2.mem_toFinset.mpr hy'k)))
  exact hv (hd.edge_sub hk (heq ▸ hve))

end ShrinkData

theorem load_shrunk (hinv : Inv E w σ) {c : Cyc V} (hd : ShrinkData E w σ c) (e : Sym2 V) :
    (shrunk σ c).dual.load e = σ.dual.load e := by
  have hB := hd.notMem_Ω hinv
  simp only [Dual.load, State.dual, shrunk]
  congr 1
  rw [filter_insert]
  split_ifs
  · rw [sum_insert (fun h => hB (mem_filter.mp h).1), Function.update_self, zero_add]
    refine sum_congr rfl fun B' hB' => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hB (mem_filter.mp hB').1)]
  · refine sum_congr rfl fun B' hB' => ?_
    rw [Function.update_of_ne (by rintro rfl; exact hB (mem_filter.mp hB').1)]

theorem tight_shrunk (hinv : Inv E w σ) {c : Cyc V} (hd : ShrinkData E w σ c) (e : Sym2 V) :
    Tight w (shrunk σ c) e ↔ Tight w σ e := by
  unfold Tight; rw [load_shrunk hinv hd]

set_option linter.longDeclaration false in
theorem inv_shrunk (hE : Loopless E) (hinv : Inv E w σ) (hv : Valid σ) {c : Cyc V}
    (hd : ShrinkData E w σ c) {p : ℕ} (A : Walk E w σ p) (hp : Even p) (hA : A.node p = c.C 0)
    (hAs : ∀ t < p, ∀ i < c.n, A.node t ≠ c.C i) : Inv E w (shrunk σ c) := by
  have hn := hd.n_pos
  have hBΩ := hd.notMem_Ω hinv
  have hBS := hd.notMem_S hinv
  have hT := tight_shrunk hinv hd
  have wf := hinv.wf
  have hIne : ∀ {X}, X ∈ σ.I → X ≠ cycSet c := by
    rintro X hX rfl; exact hBS (hinv.I_sub hX)
  -- a surface node meeting `(cycSet c)` is a cycle node
  have meetB : ∀ {X v}, X ∈ σ.S → v ∈ X → v ∈ (cycSet c) → X ∈ cycNodes c := by
    intro X v hX hvX hvB
    obtain ⟨i, hi, hvi⟩ := mem_cycSet.mp hvB
    exact mem_cycNodes.mpr ⟨i, hi, hinv.node_eq (hd.C_S hinv hi) hX hvi hvX⟩
  have cycB : ∀ {X}, X ∈ cycNodes c → X ⊆ (cycSet c) := by
    intro X hX
    obtain ⟨i, hi, rfl⟩ := mem_cycNodes.mp hX
    exact hd.C_sub hi
  -- walks avoiding the cycle survive
  have lab' : ∀ {X : Finset V}, X ∉ cycNodes c →
      (X ∈ σ.O → X ∈ (shrunk σ c).O) ∧ (X ∈ σ.I → X ∈ (shrunk σ c).I) := fun hX =>
    ⟨fun h => mem_insert_of_mem (mem_sdiff.mpr ⟨h, hX⟩), fun h => mem_sdiff.mpr ⟨h, hX⟩⟩
  -- the stem, ending at the new node `(cycSet c)`
  let A' : Walk E w (shrunk σ c) p := A.remap (fun t => if t < p then A.node t else (cycSet c))
    (fun t ht => by
      split_ifs with h
      · exact subset_rfl
      · rw [show t = p by omega, hA]; exact hd.C_sub hn)
    rfl
    (fun t ht => by
      split_ifs with h
      · have hnot : A.node t ∉ cycNodes c := fun hm => by
          obtain ⟨i, hi, hi'⟩ := mem_cycNodes.mp hm
          exact hAs t h i hi hi'.symm
        exact ⟨fun he => (lab' hnot).1 ((A.lab t ht).1 he),
          fun ho => (lab' hnot).2 ((A.lab t ht).2 ho)⟩
      · rw [show t = p by omega]
        exact ⟨fun _ => mem_insert_self _ _, fun ho => absurd hp (Nat.not_even_iff_odd.mpr ho)⟩)
    (fun i hi => (hT _).mpr (A.tight i hi)) (fun _ _ => Iff.rfl)
  have hA'p : A'.node p = cycSet c := by
    change (if p < p then A.node p else cycSet c) = cycSet c
    simp
  -- splicing a walk after its last visit to the cycle
  have splice : ∀ {m} (W : Walk E w σ m), W.node m ∉ cycNodes c →
      ∃ m', ∃ W' : Walk E w (shrunk σ c) m', (Even m' ↔ Even m) ∧ W'.node m' = W.node m := by
    intro m W hWm
    by_cases hvis : ∃ t ≤ m, W.node t ∈ cycNodes c
    · classical
      obtain ⟨q, hqdef⟩ : ∃ q, q = Nat.findGreatest (fun t => W.node t ∈ cycNodes c) m :=
        ⟨_, rfl⟩
      have hq : W.node q ∈ cycNodes c := by
        obtain ⟨t, ht, htN⟩ := hvis
        rw [hqdef]
        exact Nat.findGreatest_spec (P := fun t => W.node t ∈ cycNodes c) ht htN
      have hqm : q ≤ m := hqdef ▸ Nat.findGreatest_le m
      have hqlt : q < m := lt_of_le_of_ne hqm fun h => by
        subst h; exact hWm hq
      have hafter : ∀ t, q < t → t ≤ m → W.node t ∉ cycNodes c := fun t h1 h2 => by
        rw [hqdef] at h1; exact Nat.findGreatest_is_greatest h1 h2
      obtain ⟨i, hi, hiq⟩ := mem_cycNodes.mp hq
      -- the last visit has even index
      have hqe : Even q := by
        by_contra hqo
        rw [Nat.not_even_iff_odd] at hqo
        have hI := (W.lab q hqm).2 hqo
        have hi0 : i ≠ 0 := fun h => by
          subst h; exact hinv.OI _ hd.zero (hiq ▸ hI)
        apply hi0
        refine hd.ext_zero hE hinv ((W.alt q hqlt).mpr hqo) (Sym2.mem_mk_left _ _)
          (Sym2.mem_mk_right _ _) hi (hiq ▸ W.src_mem q hqlt) fun h => ?_
        exact hafter (q + 1) (by omega) hqlt (meetB (W.node_mem_S hinv hqlt)
          (W.tgt_mem q hqlt) h)
      let W' := A'.append (m - q) (fun t => W.node (q + t)) (fun t => W.src (q + t))
        (fun t => W.tgt (q + t))
        (by rw [hA'p, add_zero]; exact cycB hq (W.src_mem q hqlt))
        (fun t _ h2 => W.src_mem _ (by omega))
        (fun t h => by rw [← add_assoc]; exact W.tgt_mem _ (by omega))
        (fun t h => W.edge_mem _ (by omega))
        (fun t h => (hT _).mpr (W.tight _ (by omega)))
        (fun t h => by
          change _ ∈ σ.M ↔ _
          rw [W.alt _ (by omega)]
          rcases hp with ⟨a, ha⟩; rcases hqe with ⟨b, hb⟩
          constructor <;> rintro ⟨k, hk⟩ <;>
            first | (refine ⟨k + a - b, ?_⟩; omega) | (refine ⟨k + b - a, ?_⟩; omega))
        (fun t h1 h2 => by
          have hnot := hafter (q + t) (by omega) (by omega)
          rcases hp with ⟨a, ha⟩; rcases hqe with ⟨b, hb⟩
          refine ⟨fun he => (lab' hnot).1 ((W.lab _ (by omega)).1 ?_),
            fun ho => (lab' hnot).2 ((W.lab _ (by omega)).2 ?_)⟩
          · rcases he with ⟨k, hk⟩; exact ⟨k + b - a, by omega⟩
          · rcases ho with ⟨k, hk⟩; exact ⟨k + b - a, by omega⟩)
      refine ⟨p + (m - q), W', ?_, ?_⟩
      · rcases hp with ⟨a, ha⟩; rcases hqe with ⟨b, hb⟩
        constructor <;> rintro ⟨k, hk⟩ <;>
          first | (refine ⟨k + b - a, ?_⟩; omega) | (refine ⟨k + a - b, ?_⟩; omega)
      · rw [Walk.append_node_gt _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
        congr 1; omega
    · push Not at hvis
      refine ⟨m, W.remap W.node (fun _ _ => subset_rfl) rfl (fun t ht =>
        ⟨fun he => (lab' (hvis t ht)).1 ((W.lab t ht).1 he),
          fun ho => (lab' (hvis t ht)).2 ((W.lab t ht).2 ho)⟩)
        (fun i hi => (hT _).mpr (W.tight i hi)) (fun _ _ => Iff.rfl), Iff.rfl, rfl⟩
  refine
    { matching := hinv.matching
      x_nonneg := hinv.x_nonneg
      z_nonneg := ?_
      feasible := fun e he => by rw [load_shrunk hinv hd]; exact hinv.feasible e he
      tight := fun e he => (hT e).mpr (hinv.tight e he)
      wf := ?_
      fits := ?_
      S_cover := ?_
      S_disj := ?_
      S_node := ?_
      inS := ?_
      O_sub := ?_
      I_sub := ?_
      OI := ?_
      root := fun _ => hinv.root ⟨_, (State.mem_Overt.mp hv.1).choose_spec.1⟩
      medge := ?_
      inner_cover := fun Y hY => hinv.inner_cover Y (mem_sdiff.mp hY).1
      outer_walk := ?_
      inner_walk := ?_ }
  · intro B' hB'
    change 0 ≤ Function.update σ.z (cycSet c) 0 B'
    rcases mem_insert.mp hB' with rfl | hB'
    · rw [Function.update_self]
    · rw [Function.update_of_ne (by rintro rfl; exact hBΩ hB')]; exact hinv.z_nonneg B' hB'
  · -- the nested blossoms
    have cyc_old : ∀ {B'}, B' ∈ σ.Ω → (shrunk σ c).cyc B' = σ.cyc B' := fun hB' =>
      Function.update_of_ne (by rintro rfl; exact hBΩ hB') _ _
    have cyc_new : (shrunk σ c).cyc (cycSet c) = c := Function.update_self _ _ _
    have node' : ∀ {X}, IsNode σ.Ω X → IsNode (shrunk σ c).Ω X := by
      rintro X (h | h)
      · exact Or.inl (mem_insert_of_mem h)
      · exact Or.inr h
    refine
      { odd := ?_, three := ?_, node := ?_, a_mem := ?_, b_mem := ?_, edge_mem := ?_
        edge_T := ?_, disj := ?_, union := ?_, nested := ?_ } <;>
      intro B' hB' <;> rcases mem_insert.mp hB' with rfl | hB'
    · rw [cyc_new]; exact hd.odd
    · rw [cyc_old hB']; exact wf.odd B' hB'
    · rw [cyc_new]; exact hd.three
    · rw [cyc_old hB']; exact wf.three B' hB'
    · rw [cyc_new]; exact fun i hi => node' (hinv.S_node _ (hd.C_S hinv hi))
    · rw [cyc_old hB']; exact fun i hi => node' (wf.node B' hB' i hi)
    · rw [cyc_new]; exact hd.a_mem
    · rw [cyc_old hB']; exact wf.a_mem B' hB'
    · rw [cyc_new]; exact hd.b_mem
    · rw [cyc_old hB']; exact wf.b_mem B' hB'
    · rw [cyc_new]; exact hd.edge_mem
    · rw [cyc_old hB']; exact wf.edge_mem B' hB'
    · rw [cyc_new]; exact fun i hi => (hT _).mpr (hd.tight i hi)
    · rw [cyc_old hB']; exact fun i hi => (hT _).mpr (wf.edge_T B' hB' i hi)
    · rw [cyc_new]; exact fun i hi j hj v h1 h2 => hd.idx hinv hi hj h1 h2
    · rw [cyc_old hB']; exact wf.disj B' hB'
    · rw [cyc_new]; rfl
    · rw [cyc_old hB']; exact wf.union B' hB'
    · rw [cyc_new]
      intro B'' hB'' hsub
      rcases mem_insert.mp hB'' with h | hB''
      · exact Or.inl h
      · right
        obtain ⟨X, hX, hB''X⟩ := hinv.inS B'' hB''
        obtain ⟨y, hy⟩ := wf.node_nonempty (Or.inl hB'')
        obtain ⟨i, hi, hyi⟩ := mem_cycSet.mp (hsub hy)
        exact ⟨i, hi, hinv.node_eq hX (hd.C_S hinv hi) (hB''X hy) hyi ▸ hB''X⟩
    · rw [cyc_old hB']
      intro B'' hB'' hsub
      rcases mem_insert.mp hB'' with rfl | hB''
      · obtain ⟨X, hX, hB'X⟩ := hinv.inS B' hB'
        exact (hd.not_sub_node hinv hX (hsub.trans hB'X)).elim
      · exact wf.nested B' hB' B'' hB'' hsub
  · intro B' hB'
    rcases mem_insert.mp hB' with rfl | hB'
    · change Fits σ.M _ (Function.update σ.cyc _ c _)
      rw [Function.update_self]
      refine ⟨0, hn, fun i hi => ?_, fun e he heB => ?_⟩
      · rw [off_eq hi hn]; simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero]; exact hd.alt i hi
      · induction e using Sym2.ind with
        | mk u v =>
          obtain ⟨i, hi, hui⟩ := mem_cycSet.mp
            (heB (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left u v)))
          obtain ⟨k, hk, hvk⟩ := mem_cycSet.mp
            (heB (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right u v)))
          by_cases hik : i = k
          · subst hik
            refine Or.inl ⟨i, hi, fun y hy => ?_⟩
            rw [Sym2.mem_toFinset, Sym2.mem_iff] at hy
            rcases hy with rfl | rfl <;> assumption
          · right
            -- one end is not in `C 0`; its node's matched cycle edge is `e`
            have key : ∀ {i k u v}, i < c.n → k < c.n → i ≠ k → u ∈ c.C i → v ∈ c.C k →
                s(u, v) ∈ σ.M → k ≠ 0 → ∃ j < c.n, s(u, v) = c.edge j := by
              intro i k u v hi hk hik hu hv he hk0
              obtain ⟨j, hj, hjM, y, hyj, hyC, y', hy'j, hy'C⟩ : ∃ j < c.n, c.edge j ∈ σ.M ∧
                  ∃ y ∈ c.edge j, y ∈ c.C k ∧ ∃ y' ∈ c.edge j, y' ∉ c.C k := by
                rcases Nat.even_or_odd k with hev | hodd
                · have hp' := prv_eq hk
                  simp only [hk0, ↓reduceIte] at hp'
                  have hpl : prv c.n k < c.n := prv_lt hn
                  refine ⟨prv c.n k, hpl, (hd.alt _ hpl).mpr (by
                    rw [hp']; rcases hev with ⟨m, hm⟩; exact ⟨m - 1, by omega⟩), c.b (prv c.n k),
                    Sym2.mem_mk_right _ _, ?_, c.a (prv c.n k), Sym2.mem_mk_left _ _, fun h => ?_⟩
                  · have := hd.b_mem _ hpl; rwa [nxt_prv hk] at this
                  · have := hd.idx hinv hpl hk (hd.a_mem _ hpl) h
                    rw [hp'] at this; omega
                · refine ⟨k, hk, (hd.alt k hk).mpr hodd, c.a k, Sym2.mem_mk_left _ _,
                    hd.a_mem k hk, c.b k, Sym2.mem_mk_right _ _, fun h => ?_⟩
                  have := hd.idx hinv (nxt_lt hn) hk (hd.b_mem k hk) h
                  exact nxt_ne_self (by have := hd.three; omega) hk this
              refine ⟨j, hj, hinv.ext_unique hE (hd.C_S hinv hk) he hjM (Sym2.mem_mk_right _ _)
                hv (fun h => ?_) hyj hyC (fun h => hy'C (h (Sym2.mem_toFinset.mpr hy'j)))⟩
              exact hik (hd.idx hinv hi hk hu (h (by simp)))
            by_cases hk0 : k = 0
            · have hi0 : i ≠ 0 := fun h => hik (h.trans hk0.symm)
              obtain ⟨j, hj, hj'⟩ := key hk hi (Ne.symm hik) hvk hui
                (by rw [Sym2.eq_swap]; exact he) hi0
              exact ⟨j, hj, by rw [Sym2.eq_swap]; exact hj'⟩
            · exact key hi hk hik hui hvk he hk0
    · change Fits σ.M B' (Function.update σ.cyc _ c B')
      rw [Function.update_of_ne (by rintro rfl; exact hBΩ hB')]
      exact hinv.fits B' hB'
  · intro v
    obtain ⟨X, hX, hvX⟩ := hinv.S_cover v
    by_cases hXN : X ∈ cycNodes c
    · exact ⟨(cycSet c), mem_insert_self _ _, cycB hXN hvX⟩
    · exact ⟨X, mem_insert_of_mem (mem_sdiff.mpr ⟨hX, hXN⟩), hvX⟩
  · intro X hX Y hY v hvX hvY
    rcases mem_insert.mp hX with rfl | hX <;> rcases mem_insert.mp hY with rfl | hY
    · rfl
    · exact absurd (meetB (mem_sdiff.mp hY).1 hvY hvX) (mem_sdiff.mp hY).2
    · exact absurd (meetB (mem_sdiff.mp hX).1 hvX hvY) (mem_sdiff.mp hX).2
    · exact hinv.node_eq (mem_sdiff.mp hX).1 (mem_sdiff.mp hY).1 hvX hvY
  · intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact Or.inl (mem_insert_self _ _)
    · rcases hinv.S_node X (mem_sdiff.mp hX).1 with h | h
      · exact Or.inl (mem_insert_of_mem h)
      · exact Or.inr h
  · intro B' hB'
    rcases mem_insert.mp hB' with rfl | hB'
    · exact ⟨_, mem_insert_self _ _, subset_rfl⟩
    · obtain ⟨X, hX, hB'X⟩ := hinv.inS B' hB'
      by_cases hXN : X ∈ cycNodes c
      · exact ⟨(cycSet c), mem_insert_self _ _, hB'X.trans (cycB hXN)⟩
      · exact ⟨X, mem_insert_of_mem (mem_sdiff.mpr ⟨hX, hXN⟩), hB'X⟩
  · exact insert_subset_insert _ (sdiff_subset_sdiff hinv.O_sub subset_rfl)
  · exact (sdiff_subset_sdiff hinv.I_sub subset_rfl).trans (subset_insert _ _)
  · intro X hX hXI
    rcases mem_insert.mp hX with rfl | hX
    · exact hIne (mem_sdiff.mp hXI).1 rfl
    · exact hinv.OI X (mem_sdiff.mp hX).1 (mem_sdiff.mp hXI).1
  · intro e he X hX Y hY u hue v hve huX hvY hXY
    -- an edge of `M` from `(cycSet c)` to the outside leaves from `C 0`
    have fromB : ∀ {u v Y}, u ∈ e → v ∈ e → u ∈ (cycSet c) → Y ∈ σ.S \ cycNodes c → v ∈ Y →
        Y ∈ σ.I := by
      intro u v Y hu hv huB hY hvY
      obtain ⟨i, hi, hui⟩ := mem_cycSet.mp huB
      have hvB : v ∉ (cycSet c) := fun h => (mem_sdiff.mp hY).2 (meetB (mem_sdiff.mp hY).1 hvY h)
      have hi0 := hd.ext_zero hE hinv he hu hv hi hui hvB
      subst hi0
      refine (hinv.medge e he _ (hd.C_S hinv hn) Y (mem_sdiff.mp hY).1 u hu v hv hui hvY
        fun h => (mem_sdiff.mp hY).2 (h ▸ mem_cycNodes.mpr ⟨0, hn, rfl⟩)).1 hd.zero
    rcases mem_insert.mp hX with rfl | hX <;> rcases mem_insert.mp hY with rfl | hY
    · exact absurd rfl hXY
    · exact ⟨fun _ => mem_sdiff.mpr ⟨fromB hue hve huX hY hvY, (mem_sdiff.mp hY).2⟩,
        fun h => absurd rfl (hIne (mem_sdiff.mp h).1)⟩
    · refine ⟨fun hO => ?_, fun _ => mem_insert_self _ _⟩
      rcases mem_insert.mp hO with h | hO
      · exact absurd h hXY
      · exact absurd (fromB hve hue hvY hX huX) (hinv.OI X (mem_sdiff.mp hO).1)
    · have h := hinv.medge e he X (mem_sdiff.mp hX).1 Y (mem_sdiff.mp hY).1 u hue v hve huX hvY
        hXY
      refine ⟨fun hO => ?_, fun hI => ?_⟩
      · rcases mem_insert.mp hO with h' | hO
        · exact absurd h' (by rintro rfl; exact hBS (mem_sdiff.mp hX).1)
        · exact mem_sdiff.mpr ⟨h.1 (mem_sdiff.mp hO).1, (mem_sdiff.mp hY).2⟩
      · exact mem_insert_of_mem (mem_sdiff.mpr ⟨h.2 (mem_sdiff.mp hI).1, (mem_sdiff.mp hY).2⟩)
  · intro X hX
    rcases mem_insert.mp hX with rfl | hX
    · exact ⟨p, A', hp, hA'p⟩
    · obtain ⟨m, W, hm, hW⟩ := hinv.outer_walk X (mem_sdiff.mp hX).1
      obtain ⟨m', W', hpar, hend⟩ := splice W (hW ▸ (mem_sdiff.mp hX).2)
      exact ⟨m', W', hpar.mpr hm, hend.trans hW⟩
  · intro Y hY
    obtain ⟨m, W, hm, hW⟩ := hinv.inner_walk Y (mem_sdiff.mp hY).1
    obtain ⟨m', W', hpar, hend⟩ := splice W (hW ▸ (mem_sdiff.mp hY).2)
    refine ⟨m', W', ?_, hend.trans hW⟩
    rw [← Nat.not_even_iff_odd, hpar, Nat.not_even_iff_odd]; exact hm

end Shrink

/-! ### Expanding an inner blossom preserves the invariants -/

section Expand

variable {σ : State V}

variable (E w) in
/-- The hypotheses of the `expand` step. -/
structure ExpandData (σ : State V) (B : Finset V) {q : ℕ} (W : Walk E w σ q) (m : ℕ)
    (π : ℕ → ℕ) (ps pt : ℕ → V) : Prop where
  mem : B ∈ σ.Ω
  inner : B ∈ σ.I
  zero : σ.z B = 0
  odd : Odd q
  last : W.node q = B
  avoid : ∀ t < q, W.node t ≠ B
  lt : ∀ t ≤ 2 * m, π t < (σ.cyc B).n
  inj : ∀ t ≤ 2 * m, ∀ t' ≤ 2 * m, π t = π t' → t = t'
  entry : W.tgt (q - 1) ∈ (σ.cyc B).C (π 0)
  ps_mem : ∀ t < 2 * m, ps t ∈ (σ.cyc B).C (π t)
  pt_mem : ∀ t < 2 * m, pt t ∈ (σ.cyc B).C (π (t + 1))
  edge_mem : ∀ t < 2 * m, s(ps t, pt t) ∈ E
  tight : ∀ t < 2 * m, Tight w σ s(ps t, pt t)
  alt : ∀ t < 2 * m, (s(ps t, pt t) ∈ σ.M ↔ Even t)
  exit : ∀ e ∈ σ.M, ∀ u ∈ e, u ∈ B → ¬ e.toFinset ⊆ B → u ∈ (σ.cyc B).C (π (2 * m))

theorem load_expanded {B : Finset V} (hz : σ.z B = 0) (m : ℕ) (π : ℕ → ℕ)
    (e : Sym2 V) : (expanded σ B m π).dual.load e = σ.dual.load e := by
  simp only [Dual.load, State.dual, expanded]
  congr 1
  rw [filter_erase]
  by_cases h : e.toFinset ⊆ B
  · exact sum_erase _ hz
  · rw [erase_eq_of_notMem (fun h' => h (mem_filter.mp h').2)]

theorem mem_PO {c : Cyc V} {m : ℕ} {π : ℕ → ℕ} {X : Finset V} :
    X ∈ ((range (2 * m + 1)).filter Odd).image (fun t => c.C (π t)) ↔
      ∃ t ≤ 2 * m, Odd t ∧ c.C (π t) = X := by
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, by omega, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨by omega, h2⟩, h3⟩

theorem mem_PI {c : Cyc V} {m : ℕ} {π : ℕ → ℕ} {X : Finset V} :
    X ∈ ((range (2 * m + 1)).filter Even).image (fun t => c.C (π t)) ↔
      ∃ t ≤ 2 * m, Even t ∧ c.C (π t) = X := by
  simp only [mem_image, mem_filter, mem_range]
  constructor
  · rintro ⟨t, ⟨h1, h2⟩, h3⟩; exact ⟨t, by omega, h2, h3⟩
  · rintro ⟨t, h1, h2, h3⟩; exact ⟨t, ⟨by omega, h2⟩, h3⟩

set_option linter.longDeclaration false in
theorem inv_expanded (hE : Loopless E) (hinv : Inv E w σ) (hv : Valid σ) {B : Finset V}
    {q : ℕ} {W : Walk E w σ q} {m : ℕ} {π : ℕ → ℕ} {ps pt : ℕ → V}
    (hd : ExpandData E w σ B W m π ps pt) : Inv E w (expanded σ B m π) := by
  have wf := hinv.wf
  have hBS : B ∈ σ.S := hinv.I_sub hd.inner
  have hn : 0 < (σ.cyc B).n := wf.n_pos hd.mem
  have hT : ∀ e, Tight w (expanded σ B m π) e ↔ Tight w σ e := fun e => by
    unfold Tight; rw [load_expanded hd.zero]
  have Csub : ∀ {i}, i < (σ.cyc B).n → (σ.cyc B).C i ⊆ B := fun hi => wf.C_subset hd.mem hi
  have Cidx : ∀ {i k}, i < (σ.cyc B).n → k < (σ.cyc B).n → ∀ {v}, v ∈ (σ.cyc B).C i →
      v ∈ (σ.cyc B).C k → i = k := fun hi hk _ h1 h2 => wf.disj B hd.mem _ hi _ hk _ h1 h2
  have Ceq : ∀ {i k}, i < (σ.cyc B).n → k < (σ.cyc B).n → (σ.cyc B).C i = (σ.cyc B).C k →
      i = k := fun hi hk h => by
    obtain ⟨v, hv⟩ := wf.C_nonempty hd.mem hi
    exact Cidx hi hk hv (h ▸ hv)
  have Cne : ∀ {i}, i < (σ.cyc B).n → (σ.cyc B).C i ≠ B := fun hi h => by
    have := wf.card_C_lt hd.mem hi; rw [h] at this; omega
  have oldB : ∀ {X v}, X ∈ σ.S → X ≠ B → v ∈ X → v ∉ B := fun hX hXB hv hvB =>
    hXB (hinv.node_eq hX hBS hv hvB)
  have CnotS : ∀ {i}, i < (σ.cyc B).n → (σ.cyc B).C i ∉ σ.S := fun hi h => by
    obtain ⟨v, hv⟩ := wf.C_nonempty hd.mem hi
    exact oldB h (Cne hi) hv (Csub hi hv)
  have hπn := hd.lt
  have πeq : ∀ {t t'}, t ≤ 2 * m → t' ≤ 2 * m → (σ.cyc B).C (π t) = (σ.cyc B).C (π t') →
      t = t' := fun ht ht' h => hd.inj _ ht _ ht' (Ceq (hπn _ ht) (hπn _ ht') h)
  -- the matched edge leaving `B`
  obtain ⟨eB, heB, β, hβe, hβB, heBout⟩ : ∃ eB ∈ σ.M, ∃ β ∈ eB, β ∈ B ∧ ¬ eB.toFinset ⊆ B := by
    obtain ⟨β, hβ, hcov⟩ := hinv.base hE hBS
    obtain ⟨f, hf, hβf⟩ := mem_cover.mp (hinv.inner_cover B hd.inner hβ)
    refine ⟨f, hf, β, hβf, hβ, fun hsub => ?_⟩
    have : β ∈ cover (inside σ.M B) := mem_cover.mpr ⟨f, mem_filter.mpr ⟨hf, hsub⟩, hβf⟩
    rw [hcov] at this
    exact notMem_erase _ _ this
  -- external matched edges of a sub-node are unique
  have extC : ∀ {i}, i < (σ.cyc B).n → ∀ {e f}, e ∈ σ.M → f ∈ σ.M → ∀ {u u'}, u ∈ e →
      u ∈ (σ.cyc B).C i → ¬ e.toFinset ⊆ (σ.cyc B).C i → u' ∈ f → u' ∈ (σ.cyc B).C i →
      ¬ f.toFinset ⊆ (σ.cyc B).C i → e = f := by
    intro i hi e f he hf u u' hue hu heo hu'f hu' hfo
    obtain ⟨β', -, hβ'⟩ := exists_base hE wf hinv.matching hinv.fits _ (wf.node B hd.mem i hi)
    exact Blossom.ext_unique hinv.matching hβ' he hf hue hu heo hu'f hu' hfo
  -- labels of the nodes of the new partition
  have labOld : ∀ {X}, X ∈ σ.S → X ≠ B →
      (X ∈ (expanded σ B m π).O ↔ X ∈ σ.O) ∧ (X ∈ (expanded σ B m π).I ↔ X ∈ σ.I) := by
    intro X hX hXB
    have hnot : ∀ t ≤ 2 * m, (σ.cyc B).C (π t) ≠ X := fun t ht h =>
      CnotS (hπn t ht) (h ▸ hX)
    refine ⟨⟨fun h => ?_, fun h => mem_union_left _ h⟩, ⟨fun h => ?_, fun h =>
      mem_union_left _ (mem_erase.mpr ⟨hXB, h⟩)⟩⟩
    · rcases mem_union.mp h with h | h
      · exact h
      · obtain ⟨t, ht, -, h'⟩ := mem_PO.mp h; exact absurd h' (hnot t ht)
    · rcases mem_union.mp h with h | h
      · exact (mem_erase.mp h).2
      · obtain ⟨t, ht, -, h'⟩ := mem_PI.mp h; exact absurd h' (hnot t ht)
  have labC : ∀ {i}, i < (σ.cyc B).n →
      ((σ.cyc B).C i ∈ (expanded σ B m π).O ↔ ∃ t ≤ 2 * m, Odd t ∧ π t = i) ∧
      ((σ.cyc B).C i ∈ (expanded σ B m π).I ↔ ∃ t ≤ 2 * m, Even t ∧ π t = i) := by
    intro i hi
    refine ⟨⟨fun h => ?_, fun ⟨t, ht, ho, hti⟩ => mem_union_right _ (mem_PO.mpr ⟨t, ht, ho,
      by rw [hti]⟩)⟩, ⟨fun h => ?_, fun ⟨t, ht, he, hti⟩ => mem_union_right _ (mem_PI.mpr
      ⟨t, ht, he, by rw [hti]⟩)⟩⟩
    · rcases mem_union.mp h with h | h
      · exact absurd (hinv.O_sub h) (CnotS hi)
      · obtain ⟨t, ht, ho, h'⟩ := mem_PO.mp h
        exact ⟨t, ht, ho, Ceq (hπn t ht) hi h'⟩
    · rcases mem_union.mp h with h | h
      · exact absurd (hinv.I_sub (mem_erase.mp h).2) (CnotS hi)
      · obtain ⟨t, ht, he, h'⟩ := mem_PI.mp h
        exact ⟨t, ht, he, Ceq (hπn t ht) hi h'⟩
  -- the walk through `B` along the path `π`
  have hq1 : 1 ≤ q := by rcases hd.odd with ⟨k, hk⟩; omega
  let W0 : Walk E w (expanded σ B m π) (q - 1) := (W.take (q - 1) (by omega)).remap W.node
    (fun _ _ => subset_rfl) rfl
    (fun t ht => by
      have hXS := W.node_mem_S hinv (show t ≤ q by omega)
      have hXB := hd.avoid t (by omega)
      exact ⟨fun he => (labOld hXS hXB).1.mpr ((W.lab t (by omega)).1 he),
        fun ho => (labOld hXS hXB).2.mpr ((W.lab t (by omega)).2 ho)⟩)
    (fun i hi => (hT _).mpr (W.tight i (by omega))) (fun _ _ => Iff.rfl)
  have hqe : Even (q - 1) := by rcases hd.odd with ⟨k, hk⟩; exact ⟨k, by omega⟩
  let WP : Walk E w (expanded σ B m π) (q - 1 + (2 * m + 1)) := W0.append (2 * m + 1)
    (fun s => (σ.cyc B).C (π (s - 1)))
    (fun s => if s = 0 then W.src (q - 1) else ps (s - 1))
    (fun s => if s = 0 then W.tgt (q - 1) else pt (s - 1))
    (by simp only [↓reduceIte]; exact W.src_mem _ (by omega))
    (fun s h1 h2 => by
      simp only [show s ≠ 0 by omega, ↓reduceIte]; exact hd.ps_mem _ (by omega))
    (fun s hs => by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp only [↓reduceIte, Nat.zero_add, Nat.sub_self]; exact hd.entry
      · simp only [show s ≠ 0 by omega, ↓reduceIte, Nat.add_sub_cancel]
        have := hd.pt_mem (s - 1) (by omega)
        rwa [show s - 1 + 1 = s by omega] at this)
    (fun s hs => by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp only [↓reduceIte]; exact W.edge_mem _ (by omega)
      · simp only [show s ≠ 0 by omega, ↓reduceIte]; exact hd.edge_mem _ (by omega))
    (fun s hs => by
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp only [↓reduceIte]; exact (hT _).mpr (W.tight _ (by omega))
      · simp only [show s ≠ 0 by omega, ↓reduceIte]; exact (hT _).mpr (hd.tight _ (by omega)))
    (fun s hs => by
      change _ ∈ σ.M ↔ _
      rcases Nat.eq_zero_or_pos s with rfl | h
      · simp only [↓reduceIte, add_zero]; exact W.alt _ (by omega)
      · simp only [show s ≠ 0 by omega, ↓reduceIte]
        rw [hd.alt _ (by omega)]
        rcases hqe with ⟨a, ha⟩
        constructor
        · rintro ⟨b, hb⟩; exact ⟨a + b, by omega⟩
        · rintro ⟨b, hb⟩; exact ⟨b - a, by omega⟩)
    (fun s h1 h2 => by
      have hl := labC (hπn (s - 1) (by omega))
      rcases hqe with ⟨a, ha⟩
      refine ⟨fun he => hl.1.mpr ⟨s - 1, by omega, ?_, rfl⟩,
        fun ho => hl.2.mpr ⟨s - 1, by omega, ?_, rfl⟩⟩
      · rcases he with ⟨b, hb⟩; exact ⟨b - a - 1, by omega⟩
      · rcases ho with ⟨b, hb⟩; exact ⟨b - a, by omega⟩)
  have hWPnode : ∀ s, 1 ≤ s → s ≤ 2 * m + 1 →
      WP.node (q - 1 + s) = (σ.cyc B).C (π (s - 1)) := by
    intro s h1 h2
    rw [Walk.append_node_gt _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
    congr 2; omega
  -- splicing a walk after its last visit to `B`
  have splice : ∀ {l} (V' : Walk E w σ l), V'.node l ≠ B →
      ∃ l', ∃ W' : Walk E w (expanded σ B m π) l', (Even l' ↔ Even l) ∧
        W'.node l' = V'.node l := by
    intro l V' hVl
    by_cases hvis : ∃ t ≤ l, V'.node t = B
    · classical
      obtain ⟨j, hjdef⟩ : ∃ j, j = Nat.findGreatest (fun t => V'.node t = B) l := ⟨_, rfl⟩
      have hj : V'.node j = B := by
        obtain ⟨t, ht, htB⟩ := hvis
        rw [hjdef]; exact Nat.findGreatest_spec (P := fun t => V'.node t = B) ht htB
      have hjl : j ≤ l := hjdef ▸ Nat.findGreatest_le l
      have hjlt : j < l := lt_of_le_of_ne hjl fun h => by subst h; exact hVl hj
      have hafter : ∀ t, j < t → t ≤ l → V'.node t ≠ B := fun t h1 h2 => by
        rw [hjdef] at h1; exact Nat.findGreatest_is_greatest h1 h2
      have hjo : Odd j := by
        rcases Nat.even_or_odd j with h | h
        · exact absurd (hj ▸ (V'.lab j hjl).1 h) (fun hO => hinv.OI B hO hd.inner)
        · exact h
      -- the edge leaving `B` is matched, so it starts in the last node of the path
      have hsrc : V'.src j ∈ (σ.cyc B).C (π (2 * m)) := by
        refine hd.exit _ ((V'.alt j hjlt).mpr hjo) _ (Sym2.mem_mk_left _ _)
          (hj ▸ V'.src_mem j hjlt) fun hsub => ?_
        exact oldB (V'.node_mem_S hinv hjlt) (hafter (j + 1) (by omega) hjlt)
          (V'.tgt_mem j hjlt) (hsub (by simp))
      let W' := WP.append (l - j) (fun t => V'.node (j + t)) (fun t => V'.src (j + t))
        (fun t => V'.tgt (j + t))
        (by rw [hWPnode (2 * m + 1) (by omega) le_rfl, add_zero, Nat.add_sub_cancel]
            exact hsrc)
        (fun t _ h2 => V'.src_mem _ (by omega))
        (fun t h => by rw [← add_assoc]; exact V'.tgt_mem _ (by omega))
        (fun t h => V'.edge_mem _ (by omega))
        (fun t h => (hT _).mpr (V'.tight _ (by omega)))
        (fun t h => by
          change _ ∈ σ.M ↔ _
          rw [V'.alt _ (by omega)]
          rcases hqe with ⟨a, ha⟩; rcases hjo with ⟨b, hb⟩
          constructor <;> rintro ⟨k, hk⟩ <;>
            first | (refine ⟨k + a + m - b, ?_⟩; omega) | (refine ⟨k + b - a - m, ?_⟩; omega))
        (fun t h1 h2 => by
          have hXS := V'.node_mem_S hinv (show j + t ≤ l by omega)
          have hXB := hafter (j + t) (by omega) (by omega)
          rcases hqe with ⟨a, ha⟩; rcases hjo with ⟨b, hb⟩
          refine ⟨fun he => (labOld hXS hXB).1.mpr ((V'.lab _ (by omega)).1 ?_),
            fun ho => (labOld hXS hXB).2.mpr ((V'.lab _ (by omega)).2 ?_)⟩
          · rcases he with ⟨k, hk⟩; exact ⟨k + b - a - m, by omega⟩
          · rcases ho with ⟨k, hk⟩; exact ⟨k + b - a - m, by omega⟩)
      refine ⟨_, W', ?_, ?_⟩
      · rcases hqe with ⟨a, ha⟩; rcases hjo with ⟨b, hb⟩
        constructor <;> rintro ⟨k, hk⟩ <;>
          first | (refine ⟨k + b - a - m, ?_⟩; omega) | (refine ⟨k + a + m - b, ?_⟩; omega)
      · rw [Walk.append_node_gt _ _ _ _ _ _ _ _ _ _ _ _ (by omega)]
        congr 1; omega
    · push Not at hvis
      refine ⟨l, V'.remap V'.node (fun _ _ => subset_rfl) rfl (fun t ht =>
        ⟨fun he => (labOld (V'.node_mem_S hinv ht) (hvis t ht)).1.mpr ((V'.lab t ht).1 he),
          fun ho => (labOld (V'.node_mem_S hinv ht) (hvis t ht)).2.mpr ((V'.lab t ht).2 ho)⟩)
        (fun i hi => (hT _).mpr (V'.tight i hi)) (fun _ _ => Iff.rfl), Iff.rfl, rfl⟩
  -- the matched edges of the sub-nodes on the path
  have pathM : ∀ {t}, t ≤ 2 * m → ∀ e ∈ σ.M, ∀ u ∈ e, ∀ v ∈ e,
      u ∈ (σ.cyc B).C (π t) → v ∉ (σ.cyc B).C (π t) →
      (Odd t → ∃ k ≤ 2 * m, Even k ∧ v ∈ (σ.cyc B).C (π k)) ∧
      (Even t → v ∈ B → ∃ k ≤ 2 * m, Odd k ∧ v ∈ (σ.cyc B).C (π k)) := by
    intro t ht e he u hue v hve hu hv
    have hit := hπn t ht
    constructor
    · intro ho
      have ht1 : t - 1 < 2 * m := by rcases ho with ⟨a, ha⟩; omega
      have hpm := (hd.alt (t - 1) ht1).mpr (by rcases ho with ⟨a, ha⟩; exact ⟨a, by omega⟩)
      have hptm := hd.pt_mem (t - 1) ht1
      rw [show t - 1 + 1 = t by rcases ho with ⟨a, ha⟩; omega] at hptm
      have hpsm := hd.ps_mem (t - 1) ht1
      have hne : (σ.cyc B).C (π (t - 1)) ≠ (σ.cyc B).C (π t) := fun h => by
        have := πeq (by omega) ht h; rcases ho with ⟨a, ha⟩; omega
      have heq := extC hit he hpm hue hu (fun h => hv (h (Sym2.mem_toFinset.mpr hve)))
        (Sym2.mem_mk_right _ _) hptm (fun h => by
          obtain ⟨y, hy⟩ := wf.C_nonempty hd.mem (hπn (t - 1) (by omega))
          exact hne (by
            have := Cidx (hπn _ (by omega)) hit hpsm (h (by simp))
            rw [this]))
      rw [heq] at hve
      rcases Sym2.mem_iff.mp hve with rfl | rfl
      · exact ⟨t - 1, by omega, by rcases ho with ⟨a, ha⟩; exact ⟨a, by omega⟩, hpsm⟩
      · exact absurd hptm hv
    · intro hev hvB
      by_cases htm : t = 2 * m
      · -- the last sub-node is matched out of `B`
        subst htm
        have heq := extC hit he heB hue hu (fun h => hv (h (Sym2.mem_toFinset.mpr hve))) hβe
          (hd.exit eB heB β hβe hβB heBout) (fun h => heBout (h.trans (Csub hit)))
        rw [heq] at hve
        by_cases hvβ : v = β
        · exact absurd (hvβ ▸ hd.exit eB heB β hβe hβB heBout) hv
        · have := (Sym2.mem_and_mem_iff (Ne.symm hvβ)).mp ⟨hβe, hve⟩
          refine absurd ?_ heBout
          rw [this]
          intro y hy
          rw [Sym2.mem_toFinset, Sym2.mem_iff] at hy
          rcases hy with rfl | rfl
          · exact hβB
          · exact hvB
      · have ht1 : t < 2 * m := lt_of_le_of_ne ht htm
        have hpm := (hd.alt t ht1).mpr hev
        have hpsm := hd.ps_mem t ht1
        have hptm := hd.pt_mem t ht1
        have hne : (σ.cyc B).C (π (t + 1)) ≠ (σ.cyc B).C (π t) := fun h => by
          have := πeq (by omega) ht h; omega
        have heq := extC hit he hpm hue hu (fun h => hv (h (Sym2.mem_toFinset.mpr hve)))
          (Sym2.mem_mk_left _ _) hpsm (fun h => hne (by
            have := Cidx (hπn _ (by omega)) hit hptm (h (by simp))
            rw [this]))
        rw [heq] at hve
        rcases Sym2.mem_iff.mp hve with rfl | rfl
        · exact absurd hpsm hv
        · exact ⟨t + 1, by omega, hev.add_one, hptm⟩
  have hBne : B.Nonempty := wf.node_nonempty (Or.inl hd.mem)
  have supB : ∀ {B'}, B' ∈ σ.Ω → B ⊆ B' → B' = B := by
    intro B' hB' hsub
    obtain ⟨X, hX, hB'X⟩ := hinv.inS B' hB'
    obtain ⟨y, hy⟩ := hBne
    have := hinv.node_eq hX hBS (hB'X (hsub hy)) hy
    exact Finset.Subset.antisymm (this ▸ hB'X) hsub
  have nodeErase : ∀ {X}, IsNode σ.Ω X → X ≠ B → IsNode (σ.Ω.erase B) X := by
    rintro X (h | h) hXB
    · exact Or.inl (mem_erase.mpr ⟨hXB, h⟩)
    · exact Or.inr h
  have hS' : ∀ {X}, X ∈ (expanded σ B m π).S ↔ (X ∈ σ.S ∧ X ≠ B) ∨
      ∃ i < (σ.cyc B).n, (σ.cyc B).C i = X := by
    intro X
    simp only [expanded, mem_union, mem_erase, mem_cycNodes]
    tauto
  have BnotO : B ∉ σ.O := fun h => hinv.OI B h hd.inner
  refine
    { matching := hinv.matching
      x_nonneg := hinv.x_nonneg
      z_nonneg := fun B' hB' => hinv.z_nonneg B' (mem_of_mem_erase hB')
      feasible := fun e he => by rw [load_expanded hd.zero]; exact hinv.feasible e he
      tight := fun e he => (hT e).mpr (hinv.tight e he)
      wf := ?_
      fits := fun B' hB' => hinv.fits B' (mem_of_mem_erase hB')
      S_cover := ?_
      S_disj := ?_
      S_node := ?_
      inS := ?_
      O_sub := ?_
      I_sub := ?_
      OI := ?_
      root := fun _ => hinv.root ⟨_, (State.mem_Overt.mp hv.1).choose_spec.1⟩
      medge := ?_
      inner_cover := ?_
      outer_walk := ?_
      inner_walk := ?_ }
  · exact
      { odd := fun B' h => wf.odd B' (mem_of_mem_erase h)
        three := fun B' h => wf.three B' (mem_of_mem_erase h)
        node := fun B' h i hi => by
          refine nodeErase (wf.node B' (mem_of_mem_erase h) i hi) fun hC => ?_
          have hlt := wf.card_C_lt (mem_of_mem_erase h) hi
          have := supB (mem_of_mem_erase h) (hC ▸ wf.C_subset (mem_of_mem_erase h) hi)
          exact (mem_erase.mp h).1 this
        a_mem := fun B' h => wf.a_mem B' (mem_of_mem_erase h)
        b_mem := fun B' h => wf.b_mem B' (mem_of_mem_erase h)
        edge_mem := fun B' h => wf.edge_mem B' (mem_of_mem_erase h)
        edge_T := fun B' h i hi => (hT _).mpr (wf.edge_T B' (mem_of_mem_erase h) i hi)
        disj := fun B' h => wf.disj B' (mem_of_mem_erase h)
        union := fun B' h => wf.union B' (mem_of_mem_erase h)
        nested := fun B' h B'' h'' hs =>
          wf.nested B' (mem_of_mem_erase h) B'' (mem_of_mem_erase h'') hs }
  · intro v
    obtain ⟨X, hX, hvX⟩ := hinv.S_cover v
    by_cases hXB : X = B
    · subst hXB
      obtain ⟨i, hi, hvi⟩ := wf.exists_idx hd.mem hvX
      exact ⟨_, hS'.mpr (Or.inr ⟨i, hi, rfl⟩), hvi⟩
    · exact ⟨X, hS'.mpr (Or.inl ⟨hX, hXB⟩), hvX⟩
  · intro X hX Y hY v hvX hvY
    rcases hS'.mp hX with ⟨hX, hXB⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hS'.mp hY with ⟨hY, hYB⟩ | ⟨k, hk, rfl⟩
    · exact hinv.node_eq hX hY hvX hvY
    · exact absurd (Csub hk hvY) (oldB hX hXB hvX)
    · exact absurd (Csub hi hvX) (oldB hY hYB hvY)
    · rw [Cidx hi hk hvX hvY]
  · intro X hX
    rcases hS'.mp hX with ⟨hX, hXB⟩ | ⟨i, hi, rfl⟩
    · exact nodeErase (hinv.S_node X hX) hXB
    · exact nodeErase (wf.node B hd.mem i hi) (Cne hi)
  · intro B' hB'
    obtain ⟨X, hX, hB'X⟩ := hinv.inS B' (mem_of_mem_erase hB')
    by_cases hXB : X = B
    · subst hXB
      rcases wf.nested X hd.mem B' (mem_of_mem_erase hB') hB'X with h | ⟨i, hi, hsub⟩
      · exact absurd h (mem_erase.mp hB').1
      · exact ⟨_, hS'.mpr (Or.inr ⟨i, hi, rfl⟩), hsub⟩
    · exact ⟨X, hS'.mpr (Or.inl ⟨hX, hXB⟩), hB'X⟩
  · intro X hX
    rcases mem_union.mp hX with h | h
    · exact hS'.mpr (Or.inl ⟨hinv.O_sub h, fun h' => BnotO (h' ▸ h)⟩)
    · obtain ⟨t, ht, -, rfl⟩ := mem_PO.mp h
      exact hS'.mpr (Or.inr ⟨_, hπn t ht, rfl⟩)
  · intro X hX
    rcases mem_union.mp hX with h | h
    · exact hS'.mpr (Or.inl ⟨hinv.I_sub (mem_erase.mp h).2, (mem_erase.mp h).1⟩)
    · obtain ⟨t, ht, -, rfl⟩ := mem_PI.mp h
      exact hS'.mpr (Or.inr ⟨_, hπn t ht, rfl⟩)
  · intro X hXO hXI
    rcases mem_union.mp hXO with h1 | h1 <;> rcases mem_union.mp hXI with h2 | h2
    · exact hinv.OI X h1 (mem_erase.mp h2).2
    · obtain ⟨t, ht, -, rfl⟩ := mem_PI.mp h2
      exact CnotS (hπn t ht) (hinv.O_sub h1)
    · obtain ⟨t, ht, -, rfl⟩ := mem_PO.mp h1
      exact CnotS (hπn t ht) (hinv.I_sub (mem_erase.mp h2).2)
    · obtain ⟨t, ht, ho, h⟩ := mem_PO.mp h1
      obtain ⟨t', ht', he, h'⟩ := mem_PI.mp h2
      have := πeq ht ht' (h.trans h'.symm)
      subst this
      exact (Nat.not_even_iff_odd.mpr ho) he
  · intro e he X hX Y hY u hue v hve huX hvY hXY
    rcases hS'.mp hX with ⟨hX, hXB⟩ | ⟨i, hi, rfl⟩ <;>
      rcases hS'.mp hY with ⟨hY, hYB⟩ | ⟨k, hk, rfl⟩
    · have h := hinv.medge e he X hX Y hY u hue v hve huX hvY hXY
      exact ⟨fun h1 => (labOld hY hYB).2.mpr (h.1 ((labOld hX hXB).1.mp h1)),
        fun h1 => (labOld hY hYB).1.mpr (h.2 ((labOld hX hXB).2.mp h1))⟩
    · -- from an old node into `B`
      have hvexit := hd.exit e he v hve (Csub hk hvY) (fun hsub =>
        oldB hX hXB huX (hsub (Sym2.mem_toFinset.mpr hue)))
      have hk' := Cidx hk (hπn _ le_rfl) hvY hvexit
      subst hk'
      have h := hinv.medge e he X hX B hBS u hue v hve huX (Csub hk hvY) hXB
      refine ⟨fun _ => (labC (hπn _ le_rfl)).2.mpr ⟨2 * m, le_rfl, even_two_mul m, rfl⟩,
        fun h1 => ?_⟩
      exact absurd (h.2 ((labOld hX hXB).2.mp h1)) BnotO
    · -- from `B` into an old node
      have huexit := hd.exit e he u hue (Csub hi huX) (fun hsub =>
        oldB hY hYB hvY (hsub (Sym2.mem_toFinset.mpr hve)))
      have hi' := Cidx hi (hπn _ le_rfl) huX huexit
      subst hi'
      have h := hinv.medge e he B hBS Y hY u hue v hve (Csub hi huX) hvY (Ne.symm hYB)
      refine ⟨fun h1 => ?_, fun _ => (labOld hY hYB).1.mpr (h.2 hd.inner)⟩
      obtain ⟨t, ht, ho, hπt⟩ := (labC hi).1.mp h1
      have := hd.inj t ht _ le_rfl hπt
      subst this
      exact absurd (even_two_mul m) (Nat.not_even_iff_odd.mpr ho)
    · have hik : i ≠ k := fun h => hXY (by rw [h])
      have hvi : v ∉ (σ.cyc B).C i := fun h => hik (Cidx hi hk h hvY)
      constructor
      · intro h1
        obtain ⟨t, ht, ho, rfl⟩ := (labC hi).1.mp h1
        obtain ⟨k', hk', hev, hvk'⟩ := (pathM ht e he u hue v hve huX hvi).1 ho
        rw [Cidx hk (hπn k' hk') hvY hvk']
        exact (labC (hπn k' hk')).2.mpr ⟨k', hk', hev, rfl⟩
      · intro h1
        obtain ⟨t, ht, hev, rfl⟩ := (labC hi).2.mp h1
        obtain ⟨k', hk', ho, hvk'⟩ := (pathM ht e he u hue v hve huX hvi).2 hev (Csub hk hvY)
        rw [Cidx hk (hπn k' hk') hvY hvk']
        exact (labC (hπn k' hk')).1.mpr ⟨k', hk', ho, rfl⟩
  · intro Y hY
    rcases mem_union.mp hY with h | h
    · exact hinv.inner_cover Y (mem_erase.mp h).2
    · obtain ⟨t, ht, -, rfl⟩ := mem_PI.mp h
      exact (Csub (hπn t ht)).trans (hinv.inner_cover B hd.inner)
  · intro X hX
    rcases mem_union.mp hX with h | h
    · obtain ⟨l, V', hl, hV'⟩ := hinv.outer_walk X h
      obtain ⟨l', W', hpar, hend⟩ := splice V' (hV' ▸ fun h' => BnotO (h' ▸ h))
      exact ⟨l', W', hpar.mpr hl, hend.trans hV'⟩
    · obtain ⟨t, ht, ho, rfl⟩ := mem_PO.mp h
      refine ⟨q - 1 + (t + 1), WP.take _ (by omega), ?_, ?_⟩
      · rcases hqe with ⟨a, ha⟩; rcases ho with ⟨b, hb⟩; exact ⟨a + b + 1, by omega⟩
      · change WP.node _ = _
        rw [hWPnode (t + 1) (by omega) (by omega), Nat.add_sub_cancel]
  · intro Y hY
    rcases mem_union.mp hY with h | h
    · obtain ⟨l, V', hl, hV'⟩ := hinv.inner_walk Y (mem_erase.mp h).2
      obtain ⟨l', W', hpar, hend⟩ := splice V' (hV' ▸ (mem_erase.mp h).1)
      refine ⟨l', W', ?_, hend.trans hV'⟩
      rw [← Nat.not_even_iff_odd, hpar, Nat.not_even_iff_odd]; exact hl
    · obtain ⟨t, ht, he, rfl⟩ := mem_PI.mp h
      refine ⟨q - 1 + (t + 1), WP.take _ (by omega), ?_, ?_⟩
      · rcases hqe with ⟨a, ha⟩; rcases he with ⟨b, hb⟩; exact ⟨a + b, by omega⟩
      · change WP.node _ = _
        rw [hWPnode (t + 1) (by omega) (by omega), Nat.add_sub_cancel]

end Expand

/-- **Every step preserves the invariants.** -/
theorem Step.inv (hE : Loopless E) {σ τ : State V} (hinv : Inv E w σ) (h : Step E w σ τ) :
    Inv E w τ := by
  cases h with
  | augment hv M' hm ht hf hc => exact inv_augment hinv hm ht hf
  | grow hv hX hY hYO hYI ha hb hab ht hZ hc hd hYZ hcd =>
    exact inv_grow hE hinv hX hY hYO hYI ha hb hab ht hZ hc hd hYZ hcd
  | shrink hv c hodd h3 hC hC0 hinj ha hb he ht halt p A hp hA hAs =>
    exact inv_shrunk hE hinv hv ⟨hodd, h3, hC, hC0, hinj, ha, hb, he, ht, halt⟩ A hp hA hAs
  | expand hv hB hBI hz q W hq hWB hWs m π ps pt hπ hπinj hπ0 hps hpt hpe hptt hpalt hend =>
    exact inv_expanded hE hinv hv
      ⟨hB, hBI, hz, hq, hWB, hWs, hπ, hπinj, hπ0, hps, hpt, hpe, hptt, hpalt, hend⟩
  | adjust hv _ _ _ _ => exact inv_adjusted hE hinv hv
  | reroot hv r' hr' hx X hX hrX => exact inv_reroot hE hinv hr' hX hrX

end Blossom

end Edmonds
