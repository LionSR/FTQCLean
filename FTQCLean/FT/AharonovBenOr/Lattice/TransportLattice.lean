/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Lattice.Cell
import FTQCLean.FT.AharonovBenOr.Lattice.TransportCompile

/-!
# Tiles of the lattice

A site of the lattice `ℤ^(d+1)` is replaced by `M` consecutive sites in the direction `0`. The
other coordinates do not change. After `r` replacements the tile has side `M ^ r`, so a finite set
of sites grows by the factor `M ^ r`. Placements on lines and tiles are invariant under
translations, so it is enough to place each recipe at the origin.
-/

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q T A B F S : Ports} {G : Alphabet Q} {H : Alphabet T} {J : Type} {d M m s : ℕ}

namespace Lattice

/-!
## Tiles and their unions
-/

/-- The `M` sites that replace the site `x`. -/
def tile (M : ℕ) (x : Lattice d) : Set (Lattice d) := Set.range fun j : Fin M => stretch M x j.val

theorem mem_tile {x y : Lattice d} :
    y ∈ tile M x ↔ (M * x 0 ≤ y 0 ∧ y 0 < M * x 0 + M) ∧ ∀ i, i ≠ 0 → y i = x i := by
  constructor
  · rintro ⟨j, rfl⟩
    have := j.isLt
    refine ⟨?_, fun i hi => (stretch_apply x _ i).trans (ite_eq_right hi)⟩
    have h₀ : stretch M x j.val 0 = M * x 0 + j.val :=
      (stretch_apply x _ 0).trans (ite_eq_left rfl)
    simp only [h₀]
    omega
  · rintro ⟨h, hn⟩
    refine ⟨⟨(y 0 - M * x 0).toNat, by omega⟩, ?_⟩
    change Function.update _ _ _ = _
    rw [Function.update_eq_iff]
    exact ⟨by simp only; omega, fun i hi => (hn i hi).symm⟩

/-- Multiplication of the first coordinate by `M`. -/
def dilate (M : ℕ) (x : Lattice d) : Lattice d := Function.update x 0 (M * x 0)

/-- The site whose tile of side `M` contains `y`. -/
def coarse (M : ℕ) (y : Lattice d) : Lattice d := Function.update y 0 (y 0 / M)

theorem mem_tile_iff (hM : 0 < M) {x y : Lattice d} : y ∈ tile M x ↔ coarse M y = x := by
  have hM' : (0 : ℤ) < M := by exact_mod_cast hM
  have h : (M * x 0 ≤ y 0 ∧ y 0 < M * x 0 + M) ↔ y 0 / M = x 0 := by
    rw [Int.ediv_eq_iff_of_pos hM', mul_comm]
  rw [mem_tile, h, coarse, Function.update_eq_iff]

theorem disjoint_tile (M : ℕ) {x y : Lattice d} (h : x ≠ y) :
    Disjoint (tile M x) (tile M y) := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  exact h (stretch_inj hj).1.symm

/-- The tiles of side `M`, with the symbols of a block at the places given by `s`. -/
def tiles (M : ℕ) (_hM : 0 < M) (s : S ↪ Fin M) : Tiles (Lattice d) S (Lattice d) where
  tile := tile M
  seat x i := stretch M x (s i).val
  disjoint := disjoint_tile M
  mem _ i := ⟨s i, rfl⟩
  injective _ _ _ h := s.injective (stretch_inj h).2

section

variable (hM : 0 < M) (e : S ↪ Fin M)

theorem tiles_tile (x : Lattice d) : (tiles M hM e).tile x = tile M x := rfl

theorem tiles_seat (x : Lattice d) (i : S) :
    (tiles M hM e).seat x i = stretch M x (e i).val := rfl

theorem tiles_cover (R : Set (Lattice d)) : (tiles M hM e).cover R = ⋃ x ∈ R, tile M x := rfl

end

theorem iUnion_tile (hM : 0 < M) (R : Set (Lattice d)) :
    ⋃ x ∈ R, tile M x = coarse M ⁻¹' R := by
  ext y
  simp [mem_tile_iff hM]

theorem coarse_coarse (M N : ℕ) (y : Lattice d) : coarse N (coarse M y) = coarse (M * N) y := by
  simp only [coarse, Function.update_self, Function.update_idem, Nat.cast_mul]
  rw [Int.ediv_ediv_of_nonneg (Int.natCast_nonneg M)]

/-- The iterated tiles are the tiles of side `M ^ r`. -/
theorem tiles_covers (hM : 0 < M) (e : S ↪ Fin M) (r : ℕ) (R : Set (Lattice d)) :
    (tiles M hM e).covers r R = ⋃ x ∈ R, tile (M ^ r) x := by
  rw [iUnion_tile (Nat.pow_pos hM)]
  induction r generalizing R with
  | zero =>
    ext y
    simp [Tiles.covers, coarse]
  | succ r ih =>
    rw [Tiles.covers, ih, tiles_cover, iUnion_tile hM]
    ext y
    rw [Set.mem_preimage, Set.mem_preimage, Set.mem_preimage, coarse_coarse, pow_succ]

/-- The union of tiles is the image of the product with the places in a tile. -/
theorem iUnion_tile_eq_image (M : ℕ) (R : Set (Lattice d)) :
    ⋃ x ∈ R, tile M x =
      (fun z : Lattice d × Fin M => stretch M z.1 z.2.val) '' (R ×ˢ Set.univ) := by
  ext y
  simp [tile]

theorem finite_iUnion_tile (M : ℕ) {R : Set (Lattice d)} (h : R.Finite) :
    (⋃ x ∈ R, tile M x).Finite := by
  rw [iUnion_tile_eq_image]
  exact (h.prod Set.finite_univ).image _

/-- The tiles of a set of sites have `M` times as many sites. -/
theorem ncard_iUnion_tile (M : ℕ) (R : Set (Lattice d)) :
    (⋃ x ∈ R, tile M x).ncard = M * R.ncard := by
  rw [iUnion_tile_eq_image, Set.ncard_image_of_injective _ fun _ _ h =>
    Prod.ext (stretch_inj h).1 (stretch_inj h).2, Set.ncard_prod, Set.ncard_univ,
    Nat.card_fin, mul_comm]

theorem finite_cover (hM : 0 < M) (e : S ↪ Fin M) {R : Set (Lattice d)} (h : R.Finite) :
    ((tiles M hM e).cover R).Finite := finite_iUnion_tile M h

theorem ncard_cover (hM : 0 < M) (e : S ↪ Fin M) (R : Set (Lattice d)) :
    ((tiles M hM e).cover R).ncard = M * R.ncard := ncard_iUnion_tile M R

theorem finite_covers (hM : 0 < M) (e : S ↪ Fin M) (r : ℕ) {R : Set (Lattice d)}
    (h : R.Finite) :
    ((tiles M hM e).covers r R).Finite := by
  induction r generalizing R with
  | zero => exact h
  | succ r ih => exact ih (finite_cover hM e h)

/-- The iterated tiles of a set of sites have `M ^ r` times as many sites. -/
theorem ncard_covers (hM : 0 < M) (e : S ↪ Fin M) (r : ℕ) (R : Set (Lattice d)) :
    ((tiles M hM e).covers r R).ncard = M ^ r * R.ncard := by
  induction r generalizing R with
  | zero => simp [Tiles.covers]
  | succ r ih => rw [Tiles.covers, ih, ncard_cover, pow_succ, mul_assoc]

/-- The position of a physical symbol in the iterated tile of its original symbol. -/
def digits (e : S ↪ Fin M) : (r : ℕ) → {A : Ports} → region S r A → ℕ
  | 0, _, _ => 0
  | r + 1, _, i => M ^ r * e (region.owner r i).2 + digits e r i

/-- The sites of the physical symbols: the site of the original symbol, with the first coordinate
written to the base `M`. -/
theorem places_eq (hM : 0 < M) (e : S ↪ Fin M) (r : ℕ) (p : A → Lattice d) (i : region S r A) :
    (tiles M hM e).places r p i = Function.update (p (region.owner r i)) 0
      ((M : ℤ) ^ r * p (region.owner r i) 0 + digits e r i) := by
  induction r generalizing A with
  | zero =>
    change p i = Function.update (p i) 0 (_ * p i 0 + 0)
    simp
  | succ r ih =>
    refine (ih ((tiles M hM e).place p) i).trans ?_
    change Function.update ((tiles M hM e).seat (p (region.owner r i).1) (region.owner r i).2) 0
      ((M : ℤ) ^ r * (tiles M hM e).seat (p (region.owner r i).1) (region.owner r i).2 0 + _) = _
    rw [tiles_seat, stretch]
    rw [Function.update_self, Function.update_idem]
    congr 1
    simp only [digits, region.owner]
    push_cast
    ring

/-!
## Tiles along a line
-/

/-- The tiles of `n` consecutive sites form a cell. -/
theorem iUnion_tile_shift (M n : ℕ) (x : Lattice d) (μ : Fin (d + 1)) :
    ⋃ i : Fin n, tile M (x.shift μ (i.val : ℤ)) =
      Set.range (cellSite x μ : Cell n M → Lattice d) := by
  ext y
  simp only [Set.mem_iUnion, tile, Set.mem_range]
  exact ⟨fun ⟨i, j, h⟩ => ⟨(i, j), h⟩, fun ⟨v, h⟩ => ⟨v.1, v.2, h⟩⟩

/-- A cell with one site is a tile. -/
theorem range_cellSite_one (M : ℕ) (x : Lattice d) (μ : Fin (d + 1)) :
    Set.range (cellSite x μ : Cell 1 M → Lattice d) = tile M x := by
  rw [← iUnion_tile_shift]
  exact (iSup_unique (ι := Fin 1) _).trans (congrArg (tile M) (shift_zero x μ))

/-- Tiles along the direction `0` form one line. -/
theorem iUnion_tile_shift_zero (M n : ℕ) (x : Lattice d) :
    ⋃ i : Fin n, tile M (x.shift 0 (i : ℕ)) =
      {y | (M * x 0 ≤ y 0 ∧ y 0 < M * x 0 + M * n) ∧ ∀ i, i ≠ 0 → y i = x i} := by
  ext y
  simp only [Set.mem_iUnion, mem_tile, shift, Set.mem_ofPred_eq, Function.update_self]
  constructor
  · rintro ⟨i, ⟨h₁, h₂⟩, h⟩
    refine ⟨⟨?_, ?_⟩, fun j hj => (h j hj).trans (Function.update_of_ne hj _ _)⟩
    · nlinarith [Int.natCast_nonneg M, Int.natCast_nonneg (i : ℕ),
        mul_nonneg (Int.natCast_nonneg M) (Int.natCast_nonneg (i : ℕ))]
    · have hi : ((i : ℕ) : ℤ) + 1 ≤ n := by exact_mod_cast i.isLt
      nlinarith [mul_le_mul_of_nonneg_left hi (Int.natCast_nonneg M)]
  · rintro ⟨⟨h₁, h₂⟩, h⟩
    have hM : (0 : ℤ) < M := by
      rcases Nat.eq_zero_or_pos M with rfl | hM
      · simp only [Nat.cast_zero, zero_mul] at h₁ h₂
        omega
      · exact_mod_cast hM
    have hk : 0 ≤ (y 0 - M * x 0) / M := Int.ediv_nonneg (by linarith) hM.le
    have hn : (y 0 - M * x 0) / M < n := by
      rw [Int.ediv_lt_iff_lt_mul hM]
      nlinarith
    refine ⟨⟨((y 0 - M * x 0) / M).toNat, by omega⟩, ?_,
      fun j hj => (h j hj).trans (Function.update_of_ne hj _ _).symm⟩
    have h₃ := Int.mul_ediv_add_emod (y 0 - M * x 0) M
    have h₄ := Int.emod_nonneg (y 0 - M * x 0) hM.ne'
    have h₅ := Int.emod_lt_of_pos (y 0 - M * x 0) hM
    rw [Fin.val_mk, Int.toNat_of_nonneg hk, mul_add]
    constructor <;> linarith

/-- Tiles along another direction form a rectangle. -/
theorem iUnion_tile_shift_ne (M n : ℕ) (x : Lattice d) {μ : Fin (d + 1)} (hμ : μ ≠ 0) :
    ⋃ i : Fin n, tile M (x.shift μ (i : ℕ)) =
      {y | (M * x 0 ≤ y 0 ∧ y 0 < M * x 0 + M) ∧ (x μ ≤ y μ ∧ y μ < x μ + n) ∧
        ∀ i, i ≠ 0 → i ≠ μ → y i = x i} := by
  ext y
  simp only [Set.mem_iUnion, mem_tile, shift, Set.mem_ofPred_eq, Function.update_of_ne hμ.symm]
  constructor
  · rintro ⟨i, h₀, h⟩
    have hy := h μ hμ
    rw [Function.update_self] at hy
    have := i.isLt
    exact ⟨h₀, by omega, fun j hj hn => (h j hj).trans (Function.update_of_ne hn _ _)⟩
  · rintro ⟨h₀, hy, h⟩
    refine ⟨⟨(y μ - x μ).toNat, by omega⟩, h₀, fun j hj => ?_⟩
    by_cases hn : j = μ
    · subst hn
      rw [Function.update_self]
      simp only
      omega
    · rw [Function.update_of_ne hn, h j hj hn]

/-!
## Translations
-/

theorem shift_add (x v : Lattice d) (μ : Fin (d + 1)) (n : ℤ) :
    shift (x + v) μ n = shift x μ n + v := by
  funext i
  by_cases h : i = μ
  · subst h
    simp only [shift, Function.update_self, Pi.add_apply]
    ring
  · simp only [shift, Function.update_of_ne h, Pi.add_apply]

theorem dilate_add (M : ℕ) (x v : Lattice d) : dilate M (x + v) = dilate M x + dilate M v := by
  funext i
  by_cases h : i = 0
  · subst h
    simp only [dilate, Function.update_self, Pi.add_apply]
    ring
  · simp only [dilate, Function.update_of_ne h, Pi.add_apply]

theorem mem_tile_add (M : ℕ) (x v y : Lattice d) :
    y + dilate M v ∈ tile M (x + v) ↔ y ∈ tile M x := by
  rw [mem_tile, mem_tile]
  refine and_congr ?_ (forall₂_congr fun i hi => ?_)
  · simp only [dilate, Pi.add_apply, Function.update_self, mul_add]
    omega
  · simp only [dilate, Pi.add_apply, Function.update_of_ne hi]
    omega

/-- The tile of a translated site is the tile translated by the dilated vector. -/
theorem tile_add (M : ℕ) (x v : Lattice d) :
    tile M (x + v) = (fun y => y + dilate M v) '' tile M x := by
  ext y
  constructor
  · intro h
    refine ⟨y - dilate M v, ?_, sub_add_cancel _ _⟩
    rw [← mem_tile_add M x v, sub_add_cancel]
    exact h
  · rintro ⟨z, hz, rfl⟩
    exact (mem_tile_add M x v z).mpr hz

/-- The seats of a translated site are the seats translated by the dilated vector. -/
theorem seat_add (hM : 0 < M) (e : S ↪ Fin M) (x v : Lattice d) (i : S) :
    (tiles M hM e).seat (x + v) i = (tiles M hM e).seat x i + dilate M v := by
  funext j
  by_cases h : j = 0
  · subst h
    simp only [tiles_seat, stretch, dilate, Function.update_self, Pi.add_apply]
    ring
  · simp only [tiles_seat, stretch, dilate, Function.update_of_ne h, Pi.add_apply]

theorem place_add (hM : 0 < M) (e : S ↪ Fin M) (p : A → Lattice d) (v : Lattice d) :
    (tiles M hM e).place (fun i => p i + v) = fun i => (tiles M hM e).place p i + dilate M v :=
  funext fun _ => seat_add hM e _ _ _

theorem cover_add (hM : 0 < M) (e : S ↪ Fin M) (R : Set (Lattice d)) (v : Lattice d) :
    (tiles M hM e).cover ((fun x => x + v) '' R) =
      (fun y => y + dilate M v) '' (tiles M hM e).cover R := by
  rw [tiles_cover, tiles_cover, Set.biUnion_image, Set.image_iUnion₂]
  exact Set.iUnion₂_congr fun x _ => tile_add M x v

theorem cellSite_add {n : ℕ} (x v : Lattice d) (μ : Fin (d + 1)) (w : Cell n M) :
    cellSite (x + v) μ w = cellSite x μ w + dilate M v := by
  unfold cellSite
  rw [shift_add]
  exact seat_add w.2.pos (S := .of (Fin M)) (.refl _) _ _ w.2

end Lattice

/-!
## Placements on lines
-/

namespace Lines

variable (ℓ : Lines G d)

/-- The sites of the inputs of a symbol whose line starts at `x`. -/
def inputs (g : G.Symbol) (x : Lattice d) : G.input g → Lattice d :=
  fun i => x.shift (ℓ.dir g) (ℓ.source g i : ℕ)

/-- The sites of the outputs of a symbol whose line starts at `x`. -/
def outputs (g : G.Symbol) (x : Lattice d) : G.output g → Lattice d :=
  fun i => x.shift (ℓ.dir g) (ℓ.target g i : ℕ)

variable {ℓ}

theorem shape_iff {g : G.Symbol} {p : G.input g → Lattice d} {q : G.output g → Lattice d} :
    ℓ.shape g p q ↔ ∃ x, p = ℓ.inputs g x ∧ q = ℓ.outputs g x :=
  exists_congr fun _ => and_congr funext_iff.symm funext_iff.symm

theorem inputs_add (g : G.Symbol) (x v : Lattice d) :
    ℓ.inputs g (x + v) = fun i => ℓ.inputs g x i + v := funext fun _ => Lattice.shift_add _ _ _ _

theorem outputs_add (g : G.Symbol) (x v : Lattice d) :
    ℓ.outputs g (x + v) = fun i => ℓ.outputs g x i + v :=
  funext fun _ => Lattice.shift_add _ _ _ _

/-- Placements on lines are invariant under translations of the lattice. -/
theorem shape_add {g : G.Symbol} {p : G.input g → Lattice d} {q : G.output g → Lattice d}
    (h : ℓ.shape g p q) (v : Lattice d) :
    ℓ.shape g (fun i => p i + v) (fun i => q i + v) := by
  obtain ⟨x, rfl, rfl⟩ := shape_iff.mp h
  exact shape_iff.mpr ⟨x + v, (inputs_add g x v).symm, (outputs_add g x v).symm⟩

/-- The sites of a symbol are the `len g` consecutive sites of its line. -/
theorem range_union (g : G.Symbol) (x : Lattice d) :
    Set.range (ℓ.inputs g x) ∪ Set.range (ℓ.outputs g x) =
      ⋃ i : Fin (ℓ.len g), {x.shift (ℓ.dir g) (i : ℕ)} := by
  ext y
  simp only [Set.mem_union, Set.mem_range, Set.mem_iUnion, Set.mem_singleton_iff]
  constructor
  · rintro (⟨a, rfl⟩ | ⟨a, rfl⟩)
    · exact ⟨ℓ.source g a, rfl⟩
    · exact ⟨ℓ.target g a, rfl⟩
  · rintro ⟨i, rfl⟩
    rcases ℓ.cover g i with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact .inl ⟨a, rfl⟩
    · exact .inr ⟨a, rfl⟩

/-- The tiles of the sites of a symbol are the tiles of the consecutive sites of its line. -/
theorem tiles_range_union (t : Tiles (Lattice d) S (Lattice d)) (g : G.Symbol) (x : Lattice d) :
    t.cover (Set.range (ℓ.inputs g x) ∪ Set.range (ℓ.outputs g x)) =
      ⋃ i : Fin (ℓ.len g), t.tile (x.shift (ℓ.dir g) (i : ℕ)) := by
  rw [range_union, Tiles.cover_iUnion]
  exact Set.iUnion_congr fun i => t.cover_singleton _

/-- The tiles of the sites of a symbol at an allowed placement. -/
theorem exists_base (t : Tiles (Lattice d) S (Lattice d)) {g : G.Symbol}
    {p : G.input g → Lattice d} {q : G.output g → Lattice d} (h : ℓ.shape g p q) :
    ∃ x, p = ℓ.inputs g x ∧ q = ℓ.outputs g x ∧ t.cover (Set.range p ∪ Set.range q) =
      ⋃ i : Fin (ℓ.len g), t.tile (x.shift (ℓ.dir g) (i : ℕ)) := by
  obtain ⟨x, rfl, rfl⟩ := shape_iff.mp h
  exact ⟨x, rfl, rfl, tiles_range_union t g x⟩

/-- The labels in the cell of the symbols of the input blocks. -/
def cellInputs (ℓ : Lines G d) (e : S ↪ Fin M) (g : G.Symbol) :
    grid (G.input g) S → Lattice.Cell (ℓ.len g) M := fun i => (ℓ.source g i.1, e i.2)

/-- The labels in the cell of the symbols of the output blocks. -/
def cellOutputs (ℓ : Lines G d) (e : S ↪ Fin M) (g : G.Symbol) :
    grid (G.output g) S → Lattice.Cell (ℓ.len g) M := fun i => (ℓ.target g i.1, e i.2)

theorem place_inputs (hM : 0 < M) (e : S ↪ Fin M) (g : G.Symbol) (x : Lattice d) :
    (Lattice.tiles M hM e).place (ℓ.inputs g x) =
      Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellInputs e g := rfl

theorem place_outputs (hM : 0 < M) (e : S ↪ Fin M) (g : G.Symbol) (x : Lattice d) :
    (Lattice.tiles M hM e).place (ℓ.outputs g x) =
      Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellOutputs e g := rfl

/-- The tiles of the sites of a symbol form its cell. -/
theorem cover_eq_cell (hM : 0 < M) (e : S ↪ Fin M) (g : G.Symbol) (x : Lattice d) :
    (Lattice.tiles M hM e).cover (Set.range (ℓ.inputs g x) ∪ Set.range (ℓ.outputs g x)) =
      Set.range (Lattice.cellSite x (ℓ.dir g) : Lattice.Cell (ℓ.len g) M → Lattice d) := by
  rw [tiles_range_union, ← Lattice.iUnion_tile_shift]
  rfl

/-- At an allowed placement the blocks sit in the cell of the gate and fill its region. -/
theorem exists_cell (hM : 0 < M) (e : S ↪ Fin M) {g : G.Symbol} {p : G.input g → Lattice d}
    {q : G.output g → Lattice d} (h : ℓ.shape g p q) :
    ∃ x, (Lattice.tiles M hM e).place p = Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellInputs e g ∧
      (Lattice.tiles M hM e).place q = Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellOutputs e g ∧
      (Lattice.tiles M hM e).cover (Set.range p ∪ Set.range q) =
        Set.range (Lattice.cellSite x (ℓ.dir g) : Lattice.Cell (ℓ.len g) M → Lattice d) := by
  obtain ⟨x, rfl, rfl⟩ := shape_iff.mp h
  exact ⟨x, rfl, rfl, cover_eq_cell hM e g x⟩

end Lines

/-- A translation of the lattice moves a circuit with placements on lines. -/
theorem LaidOut.translate {ℓ : Lines G d} {u : Net G J A B} {R : Set (Lattice d)}
    {p : A → Lattice d} {q : B → Lattice d} (h : LaidOut ℓ.shape u R p q) (v : Lattice d) :
    LaidOut ℓ.shape u ((fun x => x + v) '' R) (fun i => p i + v) (fun i => q i + v) :=
  h.image (fun x => x + v) (add_left_injective v).injOn fun _ _ _ hg _ _ => ℓ.shape_add hg v

/-!
## Recipes in the cell of a gate
-/

/-- A circuit laid out in the cell at the origin is laid out in the cell at every site. -/
theorem LaidOut.cell_of_origin {ℓ : Lines G d} {n : ℕ} {μ : Fin (d + 1)} {u : Net G J A B}
    {a : A → Lattice.Cell n M} {b : B → Lattice.Cell n M}
    (h : LaidOut ℓ.shape u (Set.range (Lattice.cellSite 0 μ : Lattice.Cell n M → Lattice d))
      (Lattice.cellSite 0 μ ∘ a) (Lattice.cellSite 0 μ ∘ b)) (x : Lattice d) :
    LaidOut ℓ.shape u (Set.range (Lattice.cellSite x μ : Lattice.Cell n M → Lattice d))
      (Lattice.cellSite x μ ∘ a) (Lattice.cellSite x μ ∘ b) := by
  have hx (v : Lattice.Cell n M) :
      Lattice.cellSite 0 μ v + Lattice.dilate M x = Lattice.cellSite x μ v := by
    rw [← Lattice.cellSite_add, zero_add]
  have h' := h.translate (Lattice.dilate M x)
  simp only [Function.comp_apply, hx] at h'
  refine h'.mono ?_
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  exact ⟨v, (hx v).symm⟩

/-- A book is laid out on the tiles if each recipe is laid out in the cell of its gate. By
`LaidOut.cell_of_origin` the base point `0` is enough. -/
theorem Book.laidOn_of_cell {P : Book G S m} {ℓ ℓ' : Lines G d} (hM : 0 < M) (e : S ↪ Fin M)
    (h : ∀ g x, LaidOut ℓ'.shape (P.recipe g)
      (Set.range (Lattice.cellSite x (ℓ.dir g) : Lattice.Cell (ℓ.len g) M → Lattice d))
      (Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellInputs e g)
      (Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellOutputs e g)) :
    P.LaidOn (Lattice.tiles M hM e) ℓ.shape ℓ'.shape := by
  intro g p q hg _ _
  obtain ⟨x, hp, hq, hR⟩ := Lines.exists_cell hM e hg
  rw [hp, hq, hR]
  exact h g x

/-- A gate library is laid out on the tiles if each circuit is laid out in the cell of its
gate. -/
theorem Implementation.laidOn_of_cell {a : Adapter Q (words F T)}
    {L : Implementation (a.gates G) H s} {ℓ : Lines G d} {ℓ' : Lines H d} (hM : 0 < M)
    (e : F ↪ Fin M)
    (h : ∀ (g : G.Symbol) x, LaidOut (A := grid (G.input g) F) (B := grid (G.output g) F) ℓ'.shape
      (L.body g) (Set.range (Lattice.cellSite x (ℓ.dir g) : Lattice.Cell (ℓ.len g) M → Lattice d))
      (Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellInputs e g)
      (Lattice.cellSite x (ℓ.dir g) ∘ ℓ.cellOutputs e g)) :
    L.LaidOn (Lattice.tiles M hM e) ℓ.shape ℓ'.shape := by
  intro g p q hg _ _
  obtain ⟨x, hp, hq, hR⟩ := Lines.exists_cell hM e hg
  rw [hp, hq, hR]
  exact h g x

/-- A gate library with workspace is laid out on the tiles if each circuit is laid out in the cell
of its gate. -/
theorem Implementation.spotOn_of_cell {K : Alphabet Q} {L : Implementation G K s} {ℓ : Lines G d}
    {ℓ' : Lines K d} (hM : 0 < M) (e : one ↪ Fin M)
    (h : ∀ g x, LaidOut ℓ'.shape (L.body g)
      (Set.range (Lattice.cellSite x (ℓ.dir g) : Lattice.Cell (ℓ.len g) M → Lattice d))
      (fun i => Lattice.cellSite x (ℓ.dir g) (ℓ.source g i, e ()))
      (fun i => Lattice.cellSite x (ℓ.dir g) (ℓ.target g i, e ()))) :
    L.SpotOn (Lattice.tiles M hM e) ℓ.shape ℓ'.shape := by
  intro g p q hg _ _
  obtain ⟨x, rfl, rfl⟩ := Lines.shape_iff.mp hg
  rw [Lines.cover_eq_cell]
  exact h g x

/-- A reader is laid out on every tile if it is laid out on the tile of the origin. -/
theorem Reader.laidOn_of_origin {L : Reader G S m} {ℓ : Lines G d} (hM : 0 < M) (e : S ↪ Fin M)
    (h : LaidOut ℓ.shape L.body (Lattice.tile M (0 : Lattice d))
      ((Lattice.tiles M hM e).seat 0) ((Lattice.tiles M hM e).seat 0)) :
    L.LaidOn (Lattice.tiles M hM e) ℓ.shape := fun x => by
  have h' := h.translate (Lattice.dilate M x)
  rw [← Lattice.tile_add, zero_add] at h'
  refine h'.congr ?_ ?_ <;>
  · funext i
    rw [← Lattice.seat_add, zero_add]

end

end FTQCLean.AharonovBenOr.LevelReduction
