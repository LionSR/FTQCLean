/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.DualTensorCodes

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
* `QuantumTanner.numLogical_add_le`:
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
    simp [place_dotProduct_place_00_10 (u _).2 (u' _).2,
      place_dotProduct_place_00_01 (u _).2 (v' _).2,
      place_dotProduct_place_11_10 (v _).2 (u' _).2,
      place_dotProduct_place_11_01 (v _).2 (v' _).2]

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

end QuantumTanner
