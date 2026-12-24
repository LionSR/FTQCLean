/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.LocalArchitecture

/-!
# Self-similar local layouts: the gate range stays bounded at every level

Gottesman's Section 15.2.2 makes a concatenated protocol local by converting *one level* of it to
nearest-neighbour gates and concatenating the converted protocol: "the architecture of the
computer becomes self-similar. Local blocks of some size `R` store a single block of the QECC with
one level of encoding and all the ancillas needed for level one fault-tolerant gadgets. Within a
larger region of size `R²`, some of the local blocks combine to form a qubit encoded with two
levels of concatenation [...]" (Figures 15.2 and 15.3). The threshold theorems of
`FTQCLean.FT.Assumptions.LocalArchitecture` (`strip_toleratesRate_localTower`,
`grid_toleratesRate_localTower`) take as a hypothesis `hr` that the gates of the simulation at
every level act on qubits at distance at most `R`. This file derives `hr` at every level from the
self-similar placement.

## The model

At level `k + 1` of a local tower the simulation `S k` of the (converted, nearest-neighbour)
level `k` acts on data qubits, and every physical wire `w` of the level `k` is encoded in the
*block* of the data qubits `B w, …, B w + B - 1` (on the grid, the `B × B` square with corner
`(B u, B v)`), which holds the code block and all the ancillas of the gadgets of that wire. A
simulation is **block-local** (`SelfSimilar.BlockLocal`) when every gate is attached to a
location of the level `k` and acts on qubits of the blocks of the wires of that location: the
gadget of a location acts on the blocks of its qubits (Definition 10.6). Since the locations of
the converted level `k` act on nearest neighbours (`LocalFrame.Layout.isNN_localize`), the gates
of a block-local simulation act on qubits of neighbouring blocks, at distance at most `3 B - 1`
on the strip and `2 B - 1` per coordinate on the grid, whatever the level.

## Results

* `SelfSimilar.dist_le_of_strip`, `SelfSimilar.dist_le_of_grid`: gates in neighbouring blocks.
* `SelfSimilar.strip_range_le`, `SelfSimilar.grid_range_le`: **the gate range of a block-local
  simulation of a converted level is bounded**, independently of the level and of the circuit.
* `SelfSimilar.strip_toleratesRate_selfSimilar`, `SelfSimilar.grid_toleratesRate_selfSimilar`:
  the local thresholds `p_th / (6 B + 1) ^ 2` (strip) and `p_th / (16 B - 1) ^ 2` (grid) for
  self-similar towers, without the range hypothesis at the levels `k ≥ 1` (only the first
  simulation `S 0` of the logical circuit, which has no geometry, needs a range bound).
* `SelfSimilar.stripHome_mem_region`: **the self-similar nesting of Figure 15.3** on the strip:
  the data of the block of a wire of the region `[(2B)^j w, (2B)^j (w + 1))` lie in the region
  `[(2B)^(j+1) w, (2B)^(j+1) (w + 1))` at the next level, so a level-`k` wire is spread over a
  segment of `(2B)^j` wires `j` levels further, and gadgets stay inside segments of this size.
* `SelfSimilar.sliceGate`, `SelfSimilar.transversal`, `SelfSimilar.transTower`,
  `SelfSimilar.transTower_range_le`: a construction, for every level, of a block-local
  simulation (the transversal part of the gadgets, one slice per position of the block), and the
  resulting self-similar strip tower in which every gate at every level acts at distance at most
  `max r₀ (3 B - 1)`. This shows that the block-locality hypothesis is satisfiable at every level
  of a tower.

## Restrictions (explicit)

The level reductions `R k` of the simulations are hypotheses of the threshold theorems of this
file, which remove the range hypothesis only. The thresholds for self-similar towers with all
gadgets constructed, under completely positive noise and without level hypotheses, are
`HilbertMB.MemTower.FProg.threshold_gateSet_grid` on the square lattice and
`HilbertMB.MemTower.FProg.threshold_gateSet_local` on two lines, with the extents of the layouts in
`FTQCLean.FT.GridCP.Extent` and `FTQCLean.FT.LocalCP.Extent`. The construction `transTower` is the
transversal part of a simulation only (no error correction), and serves to show that every level
can be laid out.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.2.2 (Figures 15.2 and 15.3), Section 15.2.3, Definition 10.6.
-/

open Finset LocalFrame Geometry SwapCircuit

namespace SelfSimilar

/-! ### Arithmetic of blocks -/

theorem add_one_le_of_div_le {B s a b : ℕ} (hB : 0 < B) (h : a / B ≤ b / B + s) :
    a + 1 ≤ b + B * s + B := by
  have h1 := Nat.lt_div_mul_add (a := a) hB
  have h2 := Nat.div_mul_le_self b B
  have h3 : a / B * B ≤ (b / B + s) * B := Nat.mul_le_mul_right B h
  rw [add_mul, mul_comm s B] at h3
  omega

/-- Two qubits whose blocks are at distance at most `s` are at distance at most `B s + B - 1`. -/
theorem dist_le_of_div {B s a b : ℕ} (hB : 0 < B) (h : (a / B - b / B) + (b / B - a / B) ≤ s) :
    (a - b) + (b - a) ≤ B * s + (B - 1) := by
  have h1 := add_one_le_of_div_le (s := s) (a := a) (b := b) hB (by omega)
  have h2 := add_one_le_of_div_le (s := s) (a := b) (b := a) hB (by omega)
  omega

theorem div_slice {B : ℕ} (w : ℕ) {i : ℕ} (hi : i < B) : (B * w + i) / B = w := by
  have hB : 0 < B := lt_of_le_of_lt (Nat.zero_le i) hi
  rw [Nat.mul_add_div hB, Nat.div_eq_of_lt hi, add_zero]

/-! ### Block-local simulations -/

variable {G : Type*} [AddCommGroup G]

/-- Two qubits in the blocks of the wires of a nearest-neighbour location of the strip are at
distance at most `3 B - 1`. -/
theorem dist_le_of_strip {B : ℕ} (hB : 0 < B) {o : Op ℕ G} (hNN : IsNN StripAdj o) {a b : ℕ}
    (ha : a / B ∈ o.supp) (hb : b / B ∈ o.supp) : (a - b) + (b - a) ≤ 3 * B - 1 := by
  have h : (a / B - b / B) + (b / B - a / B) ≤ 2 := by
    by_cases hab : a / B = b / B
    · omega
    · have := hNN _ ha _ hb hab
      unfold StripAdj LineAdj at this
      omega
  have := dist_le_of_div hB h
  omega

/-- The block of the data qubit `d` of the grid: its coordinates divided by `B`. -/
def gridBlock (B : ℕ) (d : ℕ × ℕ) : ℕ × ℕ := (d.1 / B, d.2 / B)

/-- Two qubits in the blocks of the wires of a nearest-neighbour location of the grid have
coordinates at distance at most `2 B - 1`. -/
theorem dist_le_of_grid {B : ℕ} (hB : 0 < B) {o : Op (ℕ × ℕ) G} (hNN : IsNN GridAdj o)
    {a b : ℕ × ℕ} (ha : gridBlock B a ∈ o.supp) (hb : gridBlock B b ∈ o.supp) :
    (a.1 - b.1) + (b.1 - a.1) ≤ 2 * B - 1 ∧ (a.2 - b.2) + (b.2 - a.2) ≤ 2 * B - 1 := by
  have h : (a.1 / B - b.1 / B) + (b.1 / B - a.1 / B) ≤ 1 ∧
      (a.2 / B - b.2 / B) + (b.2 / B - a.2 / B) ≤ 1 := by
    by_cases hab : gridBlock B a = gridBlock B b
    · simp only [gridBlock, Prod.mk.injEq] at hab
      omega
    · have := hNN _ ha _ hb hab
      unfold GridAdj gridBlock at this
      simp only at this
      omega
  have h1 := dist_le_of_div hB h.1
  have h2 := dist_le_of_div hB h.2
  omega

/-- **A block-local simulation** of a circuit of locations `op` on wires `W`: every gate is
attached to a location and acts on qubits of the blocks (`blk`) of the wires of that location,
as the gadget of a location acts on the blocks encoding its qubits (Gottesman, Definition 10.6),
with all the ancillas of a gadget stored in the blocks of its qubits (Section 15.2.2). -/
def BlockLocal {D W Loc : Type*} [DecidableEq D] (blk : D → W) (op : Loc → Op W G) {m : ℕ}
    (S : Fin m → Gate2 D G) : Prop :=
  ∀ i, ∃ x, blk (S i).a ∈ (op x).supp ∧ blk (S i).b ∈ (op x).supp

variable {Out : Type*} {m m' : ℕ}

/-- **The gate range of a block-local simulation of a converted level is bounded on the
strip**: at most `3 B - 1`, whatever the level and the circuit. -/
theorem strip_range_le {B : ℕ} (hB : 0 < B) (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out)
    (S' : Fin m' → Gate2 ℕ G) (h : BlockLocal (· / B) (Layout.strip.localize S obs).op S')
    (i : Fin m') : ((S' i).a - (S' i).b) + ((S' i).b - (S' i).a) ≤ 3 * B - 1 := by
  obtain ⟨x, ha, hb⟩ := h i
  exact dist_le_of_strip hB (Layout.strip.isNN_localize S obs x) ha hb

/-- **The gate range of a block-local simulation of a converted level is bounded on the grid**:
at most `2 B - 1` in each coordinate. -/
theorem grid_range_le {B : ℕ} (hB : 0 < B) (S : Fin m → Gate2 (ℕ × ℕ) G)
    (obs : (ℕ × ℕ → G) → Out) (S' : Fin m' → Gate2 (ℕ × ℕ) G)
    (h : BlockLocal (gridBlock B) (Layout.grid.localize S obs).op S') (i : Fin m') :
    ((S' i).a.1 - (S' i).b.1) + ((S' i).b.1 - (S' i).a.1) ≤ 2 * B - 1 ∧
      ((S' i).a.2 - (S' i).b.2) + ((S' i).b.2 - (S' i).a.2) ≤ 2 * B - 1 := by
  obtain ⟨x, ha, hb⟩ := h i
  exact dist_le_of_grid hB (Layout.grid.isNN_localize S obs x) ha hb

/-! ### Self-similar towers and their thresholds -/

section Thresholds

variable {G Out : Type} [AddCommGroup G] {m : ℕ → ℕ}

/-- **In a self-similar strip tower the gate range is bounded at every level**: if the first
simulation has range at most `r` and every later simulation is block-local with blocks of `B`
qubits relative to the converted level below, with `3 B - 1 ≤ r`, every gate of every level acts
at distance at most `r`. -/
theorem strip_range_tower {B r : ℕ} (hB : 0 < B) (hBr : 3 * B - 1 ≤ r)
    (S : ∀ k, Fin (m k) → Gate2 ℕ G) (obs : ℕ → (ℕ → G) → Out)
    (h0 : ∀ i, ((S 0 i).a - (S 0 i).b) + ((S 0 i).b - (S 0 i).a) ≤ r)
    (hloc : ∀ k, BlockLocal (· / B) (Layout.strip.localize (S k) (obs k)).op (S (k + 1))) :
    ∀ k i, ((S k i).a - (S k i).b) + ((S k i).b - (S k i).a) ≤ r
  | 0, i => h0 i
  | k + 1, i => (strip_range_le hB (S k) (obs k) (S (k + 1)) (hloc k) i).trans hBr

/-- **Threshold of a self-similar tower on two lines of qubits** (Gottesman, Sections 15.2.2
and 15.2.3, Figure 15.3). Let every level `k + 1` of a tower be the strip conversion of a
simulation `S k` of the level `k`, with the level reductions `R k` of
`strip_toleratesRate_localTower`, let the first simulation have range at most `r`, and let
every later simulation be block-local with blocks of `B` qubits, `3 B - 1 ≤ r`. Then the tower
tolerates every rate `p < p_th / (2 r + 3) ^ 2`; with `r = 3 B - 1`, `p < p_th / (6 B + 1) ^ 2`.
The range hypothesis of `strip_toleratesRate_localTower` at the levels `k ≥ 1` is derived. -/
theorem strip_toleratesRate_selfSimilar [Fintype Out] [DecidableEq Out] (Loc₀ : Type)
    [Finite Loc₀] [DecidableEq Loc₀] (S : ∀ k, Fin (m k) → Gate2 ℕ G)
    (M₀ : NoisyCircuit Loc₀ Out) (obs : ℕ → (ℕ → G) → Out)
    (R : ∀ k, LevelReduction (Layout.source (S k) (obs k)).toNoisy
      (Layout.strip.localTower Loc₀ S M₀ obs k))
    {A₀ : ℕ} (hA₀2 : 2 ≤ A₀) (E : ∀ k, Layout.strip.towerLoc Loc₀ S k → Finset (Fin (m k)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    {B r : ℕ} (hB : 0 < B) (hBr : 3 * B - 1 ≤ r)
    (h0 : ∀ i, ((S 0 i).a - (S 0 i).b) + ((S 0 i).b - (S 0 i).a) ≤ r)
    (hloc : ∀ k, BlockLocal (· / B) (Layout.strip.localize (S k) (obs k)).op (S (k + 1)))
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < (A₀.choose 2 : ℝ)⁻¹ / ((2 * r + 3 : ℕ) : ℝ) ^ 2) :
    ToleratesRate I (Layout.strip.localTower Loc₀ S M₀ obs) p :=
  Layout.strip_toleratesRate_localTower Loc₀ S M₀ obs R hA₀2 E hE hA₀
    (strip_range_tower hB hBr S obs h0 hloc) hp hlt

/-- **In a self-similar grid tower the gate range is bounded at every level**. -/
theorem grid_range_tower {B r : ℕ} (hB : 0 < B) (hBr : 2 * B - 1 ≤ r)
    (S : ∀ k, Fin (m k) → Gate2 (ℕ × ℕ) G) (obs : ℕ → (ℕ × ℕ → G) → Out)
    (h0 : ∀ i, ((S 0 i).a.1 - (S 0 i).b.1) + ((S 0 i).b.1 - (S 0 i).a.1) ≤ r ∧
      ((S 0 i).a.2 - (S 0 i).b.2) + ((S 0 i).b.2 - (S 0 i).a.2) ≤ r)
    (hloc : ∀ k, BlockLocal (gridBlock B) (Layout.grid.localize (S k) (obs k)).op (S (k + 1))) :
    ∀ k i, ((S k i).a.1 - (S k i).b.1) + ((S k i).b.1 - (S k i).a.1) ≤ r ∧
      ((S k i).a.2 - (S k i).b.2) + ((S k i).b.2 - (S k i).a.2) ≤ r
  | 0, i => h0 i
  | k + 1, i =>
    let h := grid_range_le hB (S k) (obs k) (S (k + 1)) (hloc k) i
    ⟨h.1.trans hBr, h.2.trans hBr⟩

/-- **Threshold of a self-similar tower in two dimensions** (Gottesman, Sections 15.2.2 and
15.2.3, Figure 15.2): as `strip_toleratesRate_selfSimilar` on the square lattice with `B × B`
blocks and `2 B - 1 ≤ r`; the rate `p < p_th / (8 r + 7) ^ 2` is tolerated, with `r = 2 B - 1`
the threshold `p_th / (16 B - 1) ^ 2`. -/
theorem grid_toleratesRate_selfSimilar [Fintype Out] [DecidableEq Out] (Loc₀ : Type)
    [Finite Loc₀] [DecidableEq Loc₀] (S : ∀ k, Fin (m k) → Gate2 (ℕ × ℕ) G)
    (M₀ : NoisyCircuit Loc₀ Out) (obs : ℕ → (ℕ × ℕ → G) → Out)
    (R : ∀ k, LevelReduction (Layout.source (S k) (obs k)).toNoisy
      (Layout.grid.localTower Loc₀ S M₀ obs k))
    {A₀ : ℕ} (hA₀2 : 2 ≤ A₀) (E : ∀ k, Layout.grid.towerLoc Loc₀ S k → Finset (Fin (m k)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    {B r : ℕ} (hB : 0 < B) (hBr : 2 * B - 1 ≤ r)
    (h0 : ∀ i, ((S 0 i).a.1 - (S 0 i).b.1) + ((S 0 i).b.1 - (S 0 i).a.1) ≤ r ∧
      ((S 0 i).a.2 - (S 0 i).b.2) + ((S 0 i).b.2 - (S 0 i).a.2) ≤ r)
    (hloc : ∀ k, BlockLocal (gridBlock B) (Layout.grid.localize (S k) (obs k)).op (S (k + 1)))
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < (A₀.choose 2 : ℝ)⁻¹ / ((8 * r + 7 : ℕ) : ℝ) ^ 2) :
    ToleratesRate I (Layout.grid.localTower Loc₀ S M₀ obs) p :=
  Layout.grid_toleratesRate_localTower Loc₀ S M₀ obs R hA₀2 E hE hA₀
    (fun k i => (grid_range_tower hB hBr S obs h0 hloc k i).1)
    (fun k i => (grid_range_tower hB hBr S obs h0 hloc k i).2) hp hlt

end Thresholds

/-! ### The self-similar nesting of the regions (Figure 15.3) -/

/-- The region of the strip descending from the wire `w` after `j` levels: `(2 B) ^ j` wires. -/
def region (B j w : ℕ) : Finset ℕ := Ico ((2 * B) ^ j * w) ((2 * B) ^ j * (w + 1))

theorem card_region (B j w : ℕ) : #(region B j w) = (2 * B) ^ j := by
  rw [region, Nat.card_Ico, Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel_left]

/-- **The self-similar nesting** (Gottesman, Section 15.2.2, Figure 15.3): a wire `x` of the
region of `w` at level `j` is encoded at the next level in the block of the data qubits
`B x + i`, `i < B`, which sit on the strip wires `2 (B x + i)`; these lie in the region of `w` at
level `j + 1`. Iterating, a wire of a level is spread over `(2 B) ^ j` consecutive wires `j`
levels further, and the gadgets of a level act within segments of this size. -/
theorem stripHome_mem_region {B j w x i : ℕ} (hx : x ∈ region B j w) (hi : i < B) :
    Layout.stripHome (B * x + i) ∈ region B (j + 1) w := by
  rw [region, mem_Ico] at hx ⊢
  rw [Layout.stripHome_apply, pow_succ]
  obtain ⟨h1, h2⟩ := hx
  have e1 : (2 * B) ^ j * (2 * B) * w = 2 * B * ((2 * B) ^ j * w) := by ring
  have e2 : (2 * B) ^ j * (2 * B) * (w + 1) = 2 * B * ((2 * B) ^ j * (w + 1)) := by ring
  rw [e1, e2]
  have h3 : 2 * B * ((2 * B) ^ j * w) ≤ 2 * B * x := Nat.mul_le_mul_left _ h1
  have h4 : 2 * B * (x + 1) ≤ 2 * B * ((2 * B) ^ j * (w + 1)) := Nat.mul_le_mul_left _ h2
  constructor <;> nlinarith

/-! ### A block-local simulation at every level: transversal slices -/

section Transversal

/-- The wire `w` of the slice `i` of blocks of `B` qubits: the data qubit `B w + i`. -/
def sliceEmb (B i : ℕ) (hB : 0 < B) : ℕ ↪ ℕ :=
  ⟨fun w => B * w + i, fun u v h => by
    simp only [add_left_inj] at h
    exact Nat.eq_of_mul_eq_mul_left hB h⟩

/-- **The slice `i` of a location** acting on the wires `p` and `q`: the same location on the
data qubits `B p + i` and `B q + i` (one gate of a transversal gadget). -/
noncomputable def sliceGate (B i : ℕ) (hB : 0 < B) (o : Op ℕ G) (p q : ℕ)
    (h : o.supp = {p, q}) : Gate2 ℕ G where
  a := B * p + i
  b := B * q + i
  op := Op.ext (sliceEmb B i hB) o
  supp_eq := by simp [Op.ext, h]; rfl

/-- Every location of a converted level acts on two wires (possibly equal). -/
theorem exists_supp_pair (Λ : Layout ℕ ℕ) (g : Gate2 ℕ G) {o : Op ℕ G} (ho : o ∈ Λ.block g) :
    ∃ p q : ℕ, o.supp = {p, q} := by
  simp only [Layout.block, routed, swaps, List.mem_append, List.mem_map, List.mem_cons,
    List.mem_reverse] at ho
  rcases ho with ⟨x, -, rfl⟩ | rfl | ⟨x, -, rfl⟩
  · exact ⟨x.1, x.2, rfl⟩
  · refine ⟨netPerm (Λ.route g.a g.b) (Λ.home g.a), netPerm (Λ.route g.a g.b) (Λ.home g.b), ?_⟩
    simp [Op.conj, Op.ext, g.supp_eq]
  · exact ⟨x.1, x.2, rfl⟩

variable {Out : Type*} {m : ℕ}

theorem exists_supp_pair_localize (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G)
    (obs : (ℕ → G) → Out) (x : Σ k : Fin m, Fin (Λ.block (S k)).length) :
    ∃ p q : ℕ, ((Λ.localize S obs).op x).supp = {p, q} :=
  exists_supp_pair Λ (S x.1) (List.get_mem _ _)

/-- The locations of a converted level. -/
abbrev LocOf (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G) : Type :=
  Σ k : Fin m, Fin (Λ.block (S k)).length

/-- The number of gates of the transversal simulation: `B` per location. -/
noncomputable def transCard (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G) (B : ℕ) : ℕ :=
  Fintype.card (LocOf Λ S × Fin B)

/-- The two wires of a location of a converted level. -/
noncomputable def pairOf (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out)
    (x : LocOf Λ S) : ℕ × ℕ :=
  ((exists_supp_pair_localize Λ S obs x).choose,
    (exists_supp_pair_localize Λ S obs x).choose_spec.choose)

theorem pairOf_spec (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out)
    (x : LocOf Λ S) :
    ((Λ.localize S obs).op x).supp = {(pairOf Λ S obs x).1, (pairOf Λ S obs x).2} :=
  (exists_supp_pair_localize Λ S obs x).choose_spec.choose_spec

/-- **The transversal simulation of a converted level** with blocks of `B` qubits: every location
of the level is done on every slice of the blocks of its wires. -/
noncomputable def transversal (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out)
    (B : ℕ) (hB : 0 < B) : Fin (transCard Λ S B) → Gate2 ℕ G := fun j =>
  let y := (Fintype.equivFin (LocOf Λ S × Fin B)).symm j
  sliceGate B y.2 hB ((Λ.localize S obs).op y.1) (pairOf Λ S obs y.1).1 (pairOf Λ S obs y.1).2
    (pairOf_spec Λ S obs y.1)

/-- **The transversal simulation is block-local.** -/
theorem blockLocal_transversal (Λ : Layout ℕ ℕ) (S : Fin m → Gate2 ℕ G) (obs : (ℕ → G) → Out)
    (B : ℕ) (hB : 0 < B) :
    BlockLocal (· / B) (Λ.localize S obs).op (transversal Λ S obs B hB) := by
  intro j
  set y := (Fintype.equivFin (LocOf Λ S × Fin B)).symm j
  refine ⟨y.1, ?_, ?_⟩
  · change (B * (pairOf Λ S obs y.1).1 + (y.2 : ℕ)) / B ∈ _
    rw [div_slice _ y.2.isLt, pairOf_spec]
    simp
  · change (B * (pairOf Λ S obs y.1).2 + (y.2 : ℕ)) / B ∈ _
    rw [div_slice _ y.2.isLt, pairOf_spec]
    simp

/-- **A self-similar strip tower of transversal simulations**: the gates `S₀` of the first level,
and at every level `k + 1` the transversal simulation of the strip conversion of the level `k`. -/
noncomputable def transTower (B : ℕ) (hB : 0 < B) (m₀ : ℕ) (S₀ : Fin m₀ → Gate2 ℕ G)
    (obs : ℕ → (ℕ → G) → Out) : ℕ → Σ m : ℕ, Fin m → Gate2 ℕ G
  | 0 => ⟨m₀, S₀⟩
  | k + 1 =>
    let T := transTower B hB m₀ S₀ obs k
    ⟨transCard Layout.strip T.2 B, transversal Layout.strip T.2 (obs k) B hB⟩

/-- **The gate range of the transversal self-similar tower is bounded at every level** by
`max r₀ (3 B - 1)`, where `r₀` bounds the range of the first level. -/
theorem transTower_range_le (B : ℕ) (hB : 0 < B) (m₀ : ℕ) (S₀ : Fin m₀ → Gate2 ℕ G)
    (obs : ℕ → (ℕ → G) → Out) {r₀ : ℕ}
    (h0 : ∀ i, ((S₀ i).a - (S₀ i).b) + ((S₀ i).b - (S₀ i).a) ≤ r₀) :
    ∀ k i, (((transTower B hB m₀ S₀ obs k).2 i).a - ((transTower B hB m₀ S₀ obs k).2 i).b) +
      (((transTower B hB m₀ S₀ obs k).2 i).b - ((transTower B hB m₀ S₀ obs k).2 i).a) ≤
        max r₀ (3 * B - 1)
  | 0, i => (h0 i).trans (le_max_left _ _)
  | k + 1, i =>
    (strip_range_le hB (transTower B hB m₀ S₀ obs k).2 (obs k) _
      (blockLocal_transversal Layout.strip _ (obs k) B hB) i).trans (le_max_right _ _)

end Transversal

end SelfSimilar
