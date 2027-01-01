/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.TensorCodes.DualTensorCodes

/-!
# Quantum Tanner codes

Quantum Tanner codes (Leverrier–Zémor) were the second family of asymptotically good quantum
LDPC codes. They live on a *left-right Cayley complex*. We use its quadripartite form: given a
finite group `G` and subsets `A, B ⊆ G`, the squares are the triples `q = (g, a, b)` with vertices

* `g` of type `00`, `a g` of type `10`, `g b` of type `01`, `a g b` of type `11`.

Each square has exactly one vertex of each type. The squares at a vertex `v` are parametrised by
their coordinates `(a, b) ∈ A × B`, so every vertex sees an `A × B` array of qubits. Fix
classical codes `C_A ≤ 𝔽₂^A` and `C_B ≤ 𝔽₂^B`.

* `X`-checks: at every vertex of type `00` or `11`, the codewords of `C_A ⊗ C_B` placed on the
  squares at that vertex.
* `Z`-checks: at every vertex of type `10` or `01`, the codewords of `C_A^⊥ ⊗ C_B^⊥`.

An `X`-vertex and a `Z`-vertex share either nothing, one row `{a₀} × B` of their common array, or
one column `A × {b₀}`. The coordinates agree because they are components of the square. Rows of
`C_A ⊗ C_B` lie in `C_B` and rows of `C_A^⊥ ⊗ C_B^⊥` in `C_B^⊥` (columns likewise), so the
checks commute.

## Main results

* `QuantumTanner.code`: the quantum Tanner code, a `CSSCode` on the `|G| |A| |B|` squares.
* `QuantumTanner.place_dotProduct_place_*`: the four kinds of `X`/`Z` overlaps are orthogonal.
* `QuantumTanner.card_le_numLogical_add`:
  `|G| |A| |B| ≤ k + 2 |G| (k_A k_B + (|A| - k_A)(|B| - k_B))`. With `k_A = ρ |A|` and
  `k_B = (1 - ρ) |B|` this gives rate at least `(1 - 2 ρ)²`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641.
* A. Leverrier and G. Zémor, *Decodable quantum LDPC codes beyond the √n distance barrier using
  high-dimensional expanders*, FOCS 2020 (the quadripartite complex).
* S. Gu, C. A. Pattison and E. Tang, *An efficient decoder for a linear distance quantum LDPC
  code*, STOC 2023.
-/

open Finset Matrix

namespace QuantumTanner

variable {G : Type*} (A B : Finset G)

/-- The squares `(g, a, b)` of the quadripartite left-right Cayley complex. -/
abbrev Sq := G × A × B

/-- The vertex of type `00` of a square. -/
def L00 (q : Sq A B) : G := q.1
/-- The vertex of type `10` of a square. -/
def L10 [Group G] (q : Sq A B) : G := (q.2.1 : G) * q.1
/-- The vertex of type `01` of a square. -/
def L01 [Group G] (q : Sq A B) : G := q.1 * (q.2.2 : G)
/-- The vertex of type `11` of a square. -/
def L11 [Group G] (q : Sq A B) : G := (q.2.1 : G) * q.1 * (q.2.2 : G)

variable {A B}

/-- Place an `A × B` array on the squares at the vertex `h` of the type with labelling `L`. -/
def place [DecidableEq G] (L : Sq A B → G) (h : G) : (A × B → F2) →ₗ[F2] (Sq A B → F2) where
  toFun c q := if L q = h then c (q.2.1, q.2.2) else 0
  map_add' c c' := by funext q; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a c := by funext q; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

theorem place_apply [DecidableEq G] (L : Sq A B → G) (h : G) (c : A × B → F2) (q : Sq A B) :
    place L h c q = if L q = h then c (q.2.1, q.2.2) else 0 := rfl

/-! ### Overlaps of local generators -/

/-- The inner product of two placed arrays, as a sum over local coordinates weighted by the
number of squares at both vertices with those coordinates. -/
theorem place_dotProduct_place [Fintype G] [DecidableEq G] (L L' : Sq A B → G) (h h' : G)
    (c c' : A × B → F2) :
    place L h c ⬝ᵥ place L' h' c' =
      ∑ a : A, ∑ b : B, (∑ g : G, if L (g, a, b) = h ∧ L' (g, a, b) = h' then 1 else 0) *
        (c (a, b) * c' (a, b)) := by
  unfold dotProduct
  simp only [place_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun g _ => ?_
  by_cases h1 : L (g, a, b) = h <;> by_cases h2 : L' (g, a, b) = h' <;> simp [h1, h2]

/-- If the overlap count depends only on the row and the rows are orthogonal, the inner product
vanishes. -/
theorem sum_row_eq_zero (M : A → F2) {c c' : A × B → F2}
    (hc : ∀ a, LinearCode.row c a ⬝ᵥ LinearCode.row c' a = 0) :
    ∑ a : A, ∑ b : B, M a * (c (a, b) * c' (a, b)) = 0 := by
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [← Finset.mul_sum]
  have := hc a
  unfold dotProduct LinearCode.row at this
  rw [this, mul_zero]

/-- The column version of `sum_row_eq_zero`. -/
theorem sum_col_eq_zero (M : B → F2) {c c' : A × B → F2}
    (hc : ∀ b, LinearCode.col c b ⬝ᵥ LinearCode.col c' b = 0) :
    ∑ a : A, ∑ b : B, M b * (c (a, b) * c' (a, b)) = 0 := by
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun b _ => ?_
  rw [← Finset.mul_sum]
  have := hc b
  unfold dotProduct LinearCode.col at this
  rw [this, mul_zero]

/-- A sum over `g` of an indicator pinned to one value of `g`. -/
theorem sum_ite_eq_and [Fintype G] (g₀ : G) (P : Prop) [Decidable P] (Q : G → Prop)
    [DecidablePred Q]
    (hQ : ∀ g, Q g ↔ g = g₀ ∧ P) :
    (∑ g : G, if Q g then (1 : F2) else 0) = if P then 1 else 0 := by
  rw [Finset.sum_eq_single g₀]
  · simp [hQ]
  · intro g _ hg
    simp [hQ, hg]
  · intro h
    exact absurd (Finset.mem_univ _) h

variable {CA : LinearCode F2 A} {CB : LinearCode F2 B}

theorem row_orth {c c' : A × B → F2} (hc : c ∈ LinearCode.productCode CA CB)
    (hc' : c' ∈ LinearCode.productCode CA.dual CB.dual) (a : A) :
    LinearCode.row c a ⬝ᵥ LinearCode.row c' a = 0 :=
  LinearCode.mem_dual.1 (hc'.1 a) _ (hc.1 a)

theorem col_orth {c c' : A × B → F2} (hc : c ∈ LinearCode.productCode CA CB)
    (hc' : c' ∈ LinearCode.productCode CA.dual CB.dual) (b : B) :
    LinearCode.col c b ⬝ᵥ LinearCode.col c' b = 0 :=
  LinearCode.mem_dual.1 (hc'.2 b) _ (hc.2 b)

variable [Group G] [Fintype G] [DecidableEq G] {c c' : A × B → F2}
  (hc : c ∈ LinearCode.productCode CA CB)
  (hc' : c' ∈ LinearCode.productCode CA.dual CB.dual)
include hc hc'

/-- Type `00` against type `10`: they share the row `a = h' h⁻¹`. -/
theorem place_dotProduct_place_00_10 (h h' : G) :
    place (L00 A B) h c ⬝ᵥ place (L10 A B) h' c' = 0 := by
  rw [place_dotProduct_place]
  have hM : ∀ (a : A) (b : B), (∑ g : G, if L00 A B (g, a, b) = h ∧ L10 A B (g, a, b) = h'
      then (1 : F2) else 0) = if (a : G) * h = h' then 1 else 0 := by
    intro a b
    refine sum_ite_eq_and h _ _ fun g => ?_
    simp only [L00, L10]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
  simp only [hM]
  exact sum_row_eq_zero (fun a : A => if (a : G) * h = h' then 1 else 0) (row_orth hc hc')

/-- Type `00` against type `01`: they share the column `b = h⁻¹ h'`. -/
theorem place_dotProduct_place_00_01 (h h' : G) :
    place (L00 A B) h c ⬝ᵥ place (L01 A B) h' c' = 0 := by
  rw [place_dotProduct_place]
  have hM : ∀ (a : A) (b : B), (∑ g : G, if L00 A B (g, a, b) = h ∧ L01 A B (g, a, b) = h'
      then (1 : F2) else 0) = if h * (b : G) = h' then 1 else 0 := by
    intro a b
    refine sum_ite_eq_and h _ _ fun g => ?_
    simp only [L00, L01]
    constructor
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
    · rintro ⟨rfl, h2⟩; exact ⟨rfl, h2⟩
  simp only [hM]
  exact sum_col_eq_zero (fun b : B => if h * (b : G) = h' then 1 else 0) (col_orth hc hc')

/-- Type `11` against type `10`: they share the column `b = h'⁻¹ k`. -/
theorem place_dotProduct_place_11_10 (k h' : G) :
    place (L11 A B) k c ⬝ᵥ place (L10 A B) h' c' = 0 := by
  rw [place_dotProduct_place]
  have hM : ∀ (a : A) (b : B), (∑ g : G, if L11 A B (g, a, b) = k ∧ L10 A B (g, a, b) = h'
      then (1 : F2) else 0) = if h' * (b : G) = k then 1 else 0 := by
    intro a b
    refine sum_ite_eq_and ((a : G)⁻¹ * h') _ _ fun g => ?_
    simp only [L11, L10]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨by group, h1⟩
    · rintro ⟨rfl, h2⟩; exact ⟨by rw [← h2]; group, by group⟩
  simp only [hM]
  exact sum_col_eq_zero (fun b : B => if h' * (b : G) = k then 1 else 0) (col_orth hc hc')

/-- Type `11` against type `01`: they share the row `a = k h'⁻¹`. -/
theorem place_dotProduct_place_11_01 (k h' : G) :
    place (L11 A B) k c ⬝ᵥ place (L01 A B) h' c' = 0 := by
  rw [place_dotProduct_place]
  have hM : ∀ (a : A) (b : B), (∑ g : G, if L11 A B (g, a, b) = k ∧ L01 A B (g, a, b) = h'
      then (1 : F2) else 0) = if (a : G) * h' = k then 1 else 0 := by
    intro a b
    refine sum_ite_eq_and (h' * (b : G)⁻¹) _ _ fun g => ?_
    simp only [L11, L01]
    constructor
    · rintro ⟨h1, rfl⟩; exact ⟨by group, by rw [← h1]; group⟩
    · rintro ⟨rfl, h2⟩; exact ⟨by rw [← h2]; group, by group⟩
  simp only [hM]
  exact sum_row_eq_zero (fun a : A => if (a : G) * h' = k then 1 else 0) (row_orth hc hc')

omit hc hc'

/-! ### The code -/

/-- Place one array of `P` at every vertex of the labelling `L`. -/
def placeAll (L : Sq A B → G) (P : LinearCode F2 (A × B)) : (G → P) →ₗ[F2] (Sq A B → F2) :=
  ∑ h, (place L h).comp (P.subtype.comp (LinearMap.proj h))

omit [Group G] in
theorem placeAll_apply (L : Sq A B → G) (P : LinearCode F2 (A × B)) (u : G → P) :
    placeAll L P u = ∑ h, place L h (u h) := by
  simp [placeAll]

/-- The checks of two vertex types, with local codewords from `P`. -/
def checkMap (L L' : Sq A B → G) (P : LinearCode F2 (A × B)) :
    (G → P) × (G → P) →ₗ[F2] (Sq A B → F2) :=
  (placeAll L P).coprod (placeAll L' P)

omit [Group G] in
theorem checkMap_apply (L L' : Sq A B → G) (P : LinearCode F2 (A × B)) (u v : G → P) :
    checkMap L L' P (u, v) = ∑ h, place L h (u h) + ∑ h, place L' h (v h) := by
  simp [checkMap, placeAll_apply]

variable (CA CB) in
/-- **The quantum Tanner code.** `X`-checks are the codewords of `C_A ⊗ C_B` at the vertices of
types `00` and `11`; `Z`-checks are the codewords of `C_A^⊥ ⊗ C_B^⊥` at the vertices of types
`10` and `01`. -/
def code : CSSCode (Sq A B) where
  C_X := LinearMap.range (checkMap (L00 A B) (L11 A B) (LinearCode.productCode CA CB))
  C_Z := LinearMap.range (checkMap (L10 A B) (L01 A B) (LinearCode.productCode CA.dual CB.dual))
  orth := by
    rintro x ⟨⟨u, v⟩, rfl⟩
    refine LinearCode.mem_dual.2 ?_
    rintro z ⟨⟨u', v'⟩, rfl⟩
    rw [dotProduct_comm, checkMap_apply, checkMap_apply]
    simp only [add_dotProduct, dotProduct_add, sum_dotProduct, dotProduct_sum]
    simp [place_dotProduct_place_00_10 (u _).property (u' _).property,
      place_dotProduct_place_00_01 (u _).property (v' _).property,
      place_dotProduct_place_11_10 (v _).property (u' _).property,
      place_dotProduct_place_11_01 (v _).property (v' _).property]

omit [Group G] [DecidableEq G] in
theorem finrank_pi_submodule (P : LinearCode F2 (A × B)) :
    Module.finrank F2 (G → P) = Fintype.card G * Module.finrank F2 P := by
  rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, smul_eq_mul]

/-- **Rate of quantum Tanner codes**:
`|G| |A| |B| ≤ k + 2 |G| (k_A k_B + k_A^⊥ k_B^⊥)`, where `k_A^⊥ = |A| - k_A`. -/
theorem card_le_numLogical_add :
    Fintype.card G * (A.card * B.card) ≤ (code CA CB).toStabCode.numLogical +
      2 * Fintype.card G * (Module.finrank F2 CA * Module.finrank F2 CB +
        Module.finrank F2 CA.dual * Module.finrank F2 CB.dual) := by
  have h := (code CA CB).numLogical_toStabCode_add
  have hX : Module.finrank F2 (code CA CB).C_X ≤
      2 * Fintype.card G * (Module.finrank F2 CA * Module.finrank F2 CB) := by
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [Module.finrank_prod, finrank_pi_submodule, LinearCode.finrank_productCode]
    ring
  have hZ : Module.finrank F2 (code CA CB).C_Z ≤
      2 * Fintype.card G * (Module.finrank F2 CA.dual * Module.finrank F2 CB.dual) := by
    refine (LinearMap.finrank_range_le _).trans (le_of_eq ?_)
    rw [Module.finrank_prod, finrank_pi_submodule, LinearCode.finrank_productCode]
    ring
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_coe, Fintype.card_coe] at h
  nlinarith

/-! ### Local views and the Tanner structure of `C_X^⊥` -/

/-- The square of type-`00` vertex `h` with coordinates `(a, b)`. -/
def sq00 (h : G) (p : A × B) : Sq A B := (h, p.1, p.2)
/-- The square of type-`10` vertex `h` with coordinates `(a, b)`. -/
def sq10 (h : G) (p : A × B) : Sq A B := ((p.1 : G)⁻¹ * h, p.1, p.2)
/-- The square of type-`01` vertex `h` with coordinates `(a, b)`. -/
def sq01 (h : G) (p : A × B) : Sq A B := (h * (p.2 : G)⁻¹, p.1, p.2)
/-- The square of type-`11` vertex `h` with coordinates `(a, b)`. -/
def sq11 (h : G) (p : A × B) : Sq A B := ((p.1 : G)⁻¹ * h * (p.2 : G)⁻¹, p.1, p.2)

/-- A parametrisation of the squares at each vertex of a type by their coordinates. -/
structure IsChart (L : Sq A B → G) (s : G → A × B → Sq A B) : Prop where
  label : ∀ h p, L (s h p) = h
  coords : ∀ h p, ((s h p).2.1, (s h p).2.2) = p
  eq : ∀ q, s (L q) (q.2.1, q.2.2) = q

omit [Group G] [Fintype G] [DecidableEq G] in
theorem isChart_00 : IsChart (L00 A B) sq00 :=
  ⟨fun _ _ => rfl, fun _ _ => rfl, fun _ => rfl⟩

omit [Fintype G] [DecidableEq G] in
theorem isChart_10 : IsChart (L10 A B) sq10 :=
  ⟨fun h p => by simp [L10, sq10], fun _ _ => rfl, fun q => by simp [L10, sq10]⟩

omit [Fintype G] [DecidableEq G] in
theorem isChart_01 : IsChart (L01 A B) sq01 :=
  ⟨fun h p => by simp [L01, sq01], fun _ _ => rfl, fun q => by simp [L01, sq01]⟩

omit [Fintype G] [DecidableEq G] in
theorem isChart_11 : IsChart (L11 A B) sq11 :=
  ⟨fun h p => by simp [L11, sq11, mul_assoc],
    fun _ _ => rfl, fun q => by simp [L11, sq11, mul_assoc]⟩

/-- The local view of a word at the vertex `h`: the `A × B` array of its values on the squares
at `h`. -/
def view (s : G → A × B → Sq A B) (h : G) (x : Sq A B → F2) : A × B → F2 := fun p => x (s h p)

omit [Group G] in
/-- Pairing a placed array with a word reads the word's local view. -/
theorem place_dotProduct {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s) (h : G)
    (c : A × B → F2) (x : Sq A B → F2) : place L h c ⬝ᵥ x = c ⬝ᵥ view s h x := by
  unfold dotProduct view
  simp only [place_apply, ite_mul, zero_mul]
  rw [← Finset.sum_filter]
  refine Finset.sum_nbij' (fun q => (q.2.1, q.2.2)) (s h) ?_ ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_univ _
  · intro p _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hs.label h p
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← hq]; exact hs.eq q
  · intro p _; exact hs.coords h p
  · intro q hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
    rw [← hq, hs.eq q]

omit [Group G] in
/-- A word is orthogonal to all checks of the labelling `L` with local code `P` iff all its local
views lie in `P^⊥`. -/
theorem mem_dual_range_placeAll_iff {L : Sq A B → G} {s : G → A × B → Sq A B}
    (hs : IsChart L s) (P : LinearCode F2 (A × B)) (x : Sq A B → F2) :
    (∀ u : G → P, placeAll L P u ⬝ᵥ x = 0) ↔ ∀ h, view s h x ∈ P.dual := by
  constructor
  · intro H h
    refine LinearCode.mem_dual.2 fun c hc => ?_
    classical
    have := H (Pi.single h ⟨c, hc⟩)
    rw [placeAll_apply, sum_dotProduct, Finset.sum_eq_single h] at this
    · rw [← place_dotProduct hs]; simpa using this
    · intro h' _ hh'
      simp [hh']
    · intro hh; exact absurd (Finset.mem_univ _) hh
  · intro H u
    rw [placeAll_apply, sum_dotProduct]
    refine Finset.sum_eq_zero fun h _ => ?_
    rw [place_dotProduct hs]
    exact LinearCode.mem_dual.1 (H h) _ (u h).property

/-- **`C_X^⊥` is a Tanner code**: a word commutes with all `X`-checks iff its local view at every
vertex of type `00` and `11` lies in the dual tensor code `C_A^⊥ ⊗ 𝔽₂^B + 𝔽₂^A ⊗ C_B^⊥`. -/
theorem mem_dual_C_X_iff (x : Sq A B → F2) :
    x ∈ (code CA CB).C_X.dual ↔
      ∀ h, view sq00 h x ∈ LinearCode.dualTensor CA.dual CB.dual ∧
        view sq11 h x ∈ LinearCode.dualTensor CA.dual CB.dual := by
  rw [LinearCode.dualTensor_eq_dual_productCode, LinearCode.dual_dual, LinearCode.dual_dual]
  constructor
  · intro hx h
    have h1 := (mem_dual_range_placeAll_iff isChart_00 (LinearCode.productCode CA CB) x).1
      (fun u => LinearCode.mem_dual.1 hx (placeAll (L00 A B) _ u)
        ⟨(u, 0), by simp [checkMap]⟩) h
    have h2 := (mem_dual_range_placeAll_iff isChart_11 (LinearCode.productCode CA CB) x).1
      (fun v => LinearCode.mem_dual.1 hx (placeAll (L11 A B) _ v)
        ⟨(0, v), by simp [checkMap]⟩) h
    exact ⟨h1, h2⟩
  · intro H
    refine LinearCode.mem_dual.2 ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    have h1 := (mem_dual_range_placeAll_iff isChart_00 (LinearCode.productCode CA CB) x).2
      (fun h => (H h).1) u
    have h2 := (mem_dual_range_placeAll_iff isChart_11 (LinearCode.productCode CA CB) x).2
      (fun h => (H h).2) v
    simp only [checkMap, LinearMap.coprod_apply, add_dotProduct, h1, h2, add_zero]

/-- **`C_Z^⊥` is a Tanner code**: a word commutes with all `Z`-checks iff its local view at every
vertex of type `10` and `01` lies in the dual tensor code `C_A ⊗ 𝔽₂^B + 𝔽₂^A ⊗ C_B`. -/
theorem mem_dual_C_Z_iff (x : Sq A B → F2) :
    x ∈ (code CA CB).C_Z.dual ↔
      ∀ h, view sq10 h x ∈ LinearCode.dualTensor CA CB ∧
        view sq01 h x ∈ LinearCode.dualTensor CA CB := by
  rw [LinearCode.dualTensor_eq_dual_productCode]
  constructor
  · intro hx h
    have h1 := (mem_dual_range_placeAll_iff isChart_10
      (LinearCode.productCode CA.dual CB.dual) x).1
      (fun u => LinearCode.mem_dual.1 hx (placeAll (L10 A B) _ u)
        ⟨(u, 0), by simp [checkMap]⟩) h
    have h2 := (mem_dual_range_placeAll_iff isChart_01
      (LinearCode.productCode CA.dual CB.dual) x).1
      (fun v => LinearCode.mem_dual.1 hx (placeAll (L01 A B) _ v)
        ⟨(0, v), by simp [checkMap]⟩) h
    exact ⟨h1, h2⟩
  · intro H
    refine LinearCode.mem_dual.2 ?_
    rintro _ ⟨⟨u, v⟩, rfl⟩
    have h1 := (mem_dual_range_placeAll_iff isChart_10
      (LinearCode.productCode CA.dual CB.dual) x).2 (fun h => (H h).1) u
    have h2 := (mem_dual_range_placeAll_iff isChart_01
      (LinearCode.productCode CA.dual CB.dual) x).2 (fun h => (H h).2) v
    simp only [checkMap, LinearMap.coprod_apply, add_dotProduct, h1, h2, add_zero]

/-! ### The square graphs -/

omit [Group G] in
/-- Every vertex of a charted type meets `|A| |B|` squares. -/
theorem card_filter_label {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (h : G) : #{q | L q = h} = A.card * B.card := by
  rw [← Fintype.card_coe A, ← Fintype.card_coe B, ← Fintype.card_prod, ← Finset.card_univ]
  refine Finset.card_nbij' (fun q => (q.2.1, q.2.2)) (s h) ?_ ?_ ?_ ?_
  · intro q _; exact Finset.mem_coe.2 (Finset.mem_univ _)
  · intro p _
    simp only [Finset.coe_filter, Finset.mem_univ, true_and]
    exact hs.label h p
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hq
    rw [← hq]; exact hs.eq q
  · intro p _; exact hs.coords h p

end QuantumTanner
