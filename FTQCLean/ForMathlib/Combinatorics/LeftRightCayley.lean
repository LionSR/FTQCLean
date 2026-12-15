/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Cayley
import Mathlib.Data.Fintype.Prod

/-!
# Cayley graphs and the left–right Cayley complex

For a group `G` and a set `H ⊆ G`, the right-Cayley graph has a directed edge `g → g h` for
`h ∈ H`; when `H` is closed under inverses these edges come in opposite pairs and the graph is
undirected. Mathlib's `SimpleGraph.mulCayley H` is the undirected graph of this relation.

The left–right Cayley complex of `G` with two subsets `A`, `B` has four copies of `G` as
vertices, `(g, ij)` for `i, j ∈ {0, 1}`; we write the label `ij` as a pair of booleans `(i, j)`,
where `i` is changed by right multiplication by `b ∈ B` and `j` by left multiplication by
`a ∈ A`. Its `A`-edges join `(g, i0)` to `(a g, i1)`, its `B`-edges join `(g, 0j)` to `(g b, 1j)`,
and for `g ∈ G`, `a ∈ A`, `b ∈ B` the face `F_g^{a,b}` is the square
`{(g, 00), (g b, 10), (a g, 01), (a g b, 11)}`. We index faces by the triples `(g, a, b)`. Every
vertex `v` lies in exactly `|A| |B|` faces, and the faces at `v` are in bijection with `A × B`;
in this bijection the face `F_g^{a,b}` receives the coordinate `(a, b)` at each of its four
corners.

Source: R. Trivedi, NAT7038 (Winter 2026), notes *Quantum Tanner codes*, Section 1
(equations (1.1)–(1.2) and the list of the sets `Q(v)`).

## Main definitions

* `LeftRightCayley.corner f i j`: the group element of the corner of label `(i, j)` of the face
  `f = (g, a, b)`, that is `a^j g b^i`.
* `LeftRightCayley.face f`: the set of the four vertices of the face `f`.
* `LeftRightCayley.edgesA A`, `LeftRightCayley.edgesB B`: the `A`-edges and the `B`-edges.
* `LeftRightCayley.localFace v (a, b)`: the face at `v` of local coordinate `(a, b)`.
* `LeftRightCayley.facesAt A B v`: the set `Q(v)` of the faces containing `v`.

## Main statements

* `SimpleGraph.mulCayley_adj_of_inv_mem`: for `H` closed under inverses, the Cayley graph joins
  `u` and `v` exactly when `v = u h` for some `h ∈ H`.
* `LeftRightCayley.edgesA_adj_of_inv_mem`, `LeftRightCayley.edgesB_adj_of_inv_mem`: the same for
  the edges of the complex.
* `LeftRightCayley.face_eq`: `F_g^{a,b} = {(g, 00), (g b, 10), (a g, 01), (a g b, 11)}`.
* `LeftRightCayley.face_injective`: distinct triples give distinct faces.
* `LeftRightCayley.edgesA_adj_corner`, `LeftRightCayley.edgesB_adj_corner`: the sides of a face
  are edges of the complex.
* `LeftRightCayley.localFace_corner`: a face has the same local coordinate at each corner.
* `LeftRightCayley.card_facesAt`: `|Q(v)| = |A| |B|`.
-/

open Finset

namespace SimpleGraph

/-- For a set `H` closed under inverses, the right-Cayley graph joins two distinct elements `u`,
`v` exactly when `v = u h` for some `h ∈ H`: the directed edges `g → g h` come in opposite
pairs, so the graph is undirected (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1,
first item). -/
theorem mulCayley_adj_of_inv_mem {G : Type*} [Group G] {H : Set G}
    (hH : ∀ h ∈ H, h⁻¹ ∈ H) (u v : G) :
    (mulCayley H).Adj u v ↔ u ≠ v ∧ ∃ h ∈ H, u * h = v := by
  rw [mulCayley_adj']
  refine and_congr_right fun _ ↦ ⟨?_, fun ⟨h, hh, e⟩ ↦ ⟨h, hh, Or.inl e⟩⟩
  rintro ⟨h, hh, e | e⟩
  · exact ⟨h, hh, e⟩
  · exact ⟨h⁻¹, hH h hh, by rw [e, mul_inv_cancel_right]⟩

end SimpleGraph

namespace LeftRightCayley

variable {G : Type*} [Group G] {A B : Finset G}

/-- The group element `a^j g b^i` at the corner of label `(i, j)` of the face `f = (g, a, b)`;
`a^1 = a`, `a^0 = 1`, and similarly for `b` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*,
Section 1, diagram (1.2)). -/
def corner (f : G × A × B) (i j : Bool) : G :=
  (if j then (f.2.1 : G) else 1) * f.1 * (if i then (f.2.2 : G) else 1)

/-- The face `F_g^{a,b}` of the left–right Cayley complex, as the set of its four vertices
`(a^j g b^i, ij)` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1, the item after
diagram (1.2)). -/
def face (f : G × A × B) : Set (G × Bool × Bool) :=
  {v | corner f v.2.1 v.2.2 = v.1}

theorem mem_face {f : G × A × B} {v : G × Bool × Bool} :
    v ∈ face f ↔ corner f v.2.1 v.2.2 = v.1 :=
  Iff.rfl

/-- The face `F_g^{a,b}` is the square `{(g, 00), (g b, 10), (a g, 01), (a g b, 11)}`
(Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1). -/
theorem face_eq (g : G) (a : A) (b : B) :
    face (g, a, b) = {(g, false, false), (g * b, true, false), (a * g, false, true),
      (a * g * b, true, true)} := by
  ext ⟨h, i, j⟩
  cases i <;> cases j <;> simp [mem_face, corner, eq_comm]

/-- Distinct triples `(g, a, b)` give distinct faces: `F_g^{a,b} = F_{g'}^{a',b'}` implies
`g = g'`, `a = a'` and `b = b'` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1). -/
theorem face_injective : Function.Injective (face : G × A × B → Set (G × Bool × Bool)) := by
  rintro ⟨g, a, b⟩ ⟨g', a', b'⟩ h
  have h00 : (g, false, false) ∈ face (g', a', b') := by rw [← h]; simp [mem_face, corner]
  have h10 : (g * b, true, false) ∈ face (g', a', b') := by rw [← h]; simp [mem_face, corner]
  have h01 : (a * g, false, true) ∈ face (g', a', b') := by rw [← h]; simp [mem_face, corner]
  simp only [mem_face, corner, Bool.false_eq_true, ite_false, ite_true, one_mul,
    mul_one] at h00 h10 h01
  subst h00
  simp only [mul_left_cancel_iff, mul_right_cancel_iff] at h10 h01
  rw [Subtype.ext h10, Subtype.ext h01]

/-! ### Edges -/

variable (A B)

/-- The `A`-edges of the left–right Cayley complex, joining `(g, i0)` to `(a g, i1)` for
`a ∈ A` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1, diagram (1.2)). -/
def edgesA : SimpleGraph (G × Bool × Bool) :=
  SimpleGraph.fromRel fun u v ↦
    u.2.1 = v.2.1 ∧ u.2.2 = false ∧ v.2.2 = true ∧ ∃ a ∈ A, a * u.1 = v.1

/-- The `B`-edges of the left–right Cayley complex, joining `(g, 0j)` to `(g b, 1j)` for
`b ∈ B` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1, diagram (1.2)).

**Local fix (B-edges):** the notes list the `B`-edges as `((g, 00), (g b, 10))` and
`((g, 10), (g b, 11))`; by diagram (1.2) the second family is `((g, 01), (g b, 11))`, the edge
from `(a g, 01)` to `(a g b, 11)`. Recorded in
`docs/paper-gaps/trivedi_left_right_cayley_edges.tex`. -/
def edgesB : SimpleGraph (G × Bool × Bool) :=
  SimpleGraph.fromRel fun u v ↦
    u.2.2 = v.2.2 ∧ u.2.1 = false ∧ v.2.1 = true ∧ ∃ b ∈ B, u.1 * b = v.1

variable {A B}

/-- When `A` is closed under inverses, the `A`-edges are undirected: two vertices are joined
exactly when they have the same first label, different second labels, and the group element
of the second is `a` times that of the first for some `a ∈ A` (Trivedi, NAT7038 (2026),
*Quantum Tanner codes*, Section 1, remark after diagram (1.2)). -/
theorem edgesA_adj_of_inv_mem (hA : ∀ a ∈ A, a⁻¹ ∈ A) (u v : G × Bool × Bool) :
    (edgesA A).Adj u v ↔ u.2.1 = v.2.1 ∧ u.2.2 ≠ v.2.2 ∧ ∃ a ∈ A, a * u.1 = v.1 := by
  obtain ⟨g, i, j⟩ := u
  obtain ⟨g', i', j'⟩ := v
  simp only [edgesA, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨hi, hj, hj', a, ha, e⟩ | ⟨hi, hj, hj', a, ha, e⟩⟩
    · subst hj hj'
      exact ⟨hi, by simp, a, ha, e⟩
    · subst hj hj'
      exact ⟨hi.symm, by simp, a⁻¹, hA a ha, by rw [← e, inv_mul_cancel_left]⟩
  · rintro ⟨hi, hj, a, ha, e⟩
    refine ⟨fun h ↦ hj h.2.2, ?_⟩
    cases j <;> cases j'
    · exact absurd rfl hj
    · exact Or.inl ⟨hi, rfl, rfl, a, ha, e⟩
    · exact Or.inr ⟨hi.symm, rfl, rfl, a⁻¹, hA a ha, by rw [← e, inv_mul_cancel_left]⟩
    · exact absurd rfl hj

/-- When `B` is closed under inverses, the `B`-edges are undirected: two vertices are joined
exactly when they have different first labels, the same second label, and the group element
of the second is that of the first times some `b ∈ B` (Trivedi, NAT7038 (2026), *Quantum
Tanner codes*, Section 1, remark after diagram (1.2)). -/
theorem edgesB_adj_of_inv_mem (hB : ∀ b ∈ B, b⁻¹ ∈ B) (u v : G × Bool × Bool) :
    (edgesB B).Adj u v ↔ u.2.1 ≠ v.2.1 ∧ u.2.2 = v.2.2 ∧ ∃ b ∈ B, u.1 * b = v.1 := by
  obtain ⟨g, i, j⟩ := u
  obtain ⟨g', i', j'⟩ := v
  simp only [edgesB, SimpleGraph.fromRel_adj, ne_eq, Prod.mk.injEq]
  constructor
  · rintro ⟨-, ⟨hj, hi, hi', b, hb, e⟩ | ⟨hj, hi, hi', b, hb, e⟩⟩
    · subst hi hi'
      exact ⟨by simp, hj, b, hb, e⟩
    · subst hi hi'
      exact ⟨by simp, hj.symm, b⁻¹, hB b hb, by rw [← e, mul_inv_cancel_right]⟩
  · rintro ⟨hi, hj, b, hb, e⟩
    refine ⟨fun h ↦ hi h.2.1, ?_⟩
    cases i <;> cases i'
    · exact absurd rfl hi
    · exact Or.inl ⟨hj, rfl, rfl, b, hb, e⟩
    · exact Or.inr ⟨hj.symm, rfl, rfl, b⁻¹, hB b hb, by rw [← e, mul_inv_cancel_right]⟩
    · exact absurd rfl hi

/-- The two sides of a face that change the second label are `A`-edges (Trivedi, NAT7038
(2026), *Quantum Tanner codes*, Section 1, diagram (1.2)). -/
theorem edgesA_adj_corner (f : G × A × B) (i : Bool) :
    (edgesA A).Adj (corner f i false, i, false) (corner f i true, i, true) := by
  refine (SimpleGraph.fromRel_adj _ _ _).2
    ⟨by simp, Or.inl ⟨rfl, rfl, rfl, f.2.1, f.2.1.property, ?_⟩⟩
  simp [corner, mul_assoc]

/-- The two sides of a face that change the first label are `B`-edges (Trivedi, NAT7038
(2026), *Quantum Tanner codes*, Section 1, diagram (1.2)). -/
theorem edgesB_adj_corner (f : G × A × B) (j : Bool) :
    (edgesB B).Adj (corner f false j, false, j) (corner f true j, true, j) := by
  refine (SimpleGraph.fromRel_adj _ _ _).2
    ⟨by simp, Or.inl ⟨rfl, rfl, rfl, f.2.2, f.2.2.property, ?_⟩⟩
  simp [corner]

/-! ### The faces at a vertex -/

/-- The face at the vertex `v = (h, ij)` of local coordinate `(a, b)`, namely
`F_{a^{-j} h b^{-i}}^{a,b}` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1, the
list of the sets `Q(v)`). -/
def localFace (v : G × Bool × Bool) (p : A × B) : G × A × B :=
  ((if v.2.2 then (p.1 : G)⁻¹ else 1) * v.1 * (if v.2.1 then (p.2 : G)⁻¹ else 1), p.1, p.2)

/-- The four cases of `localFace`, as listed in the notes: the faces at `(g, 00)`, `(g, 01)`,
`(g, 10)`, `(g, 11)` of coordinate `(a, b)` are `F_g^{a,b}`, `F_{a⁻¹ g}^{a,b}`,
`F_{g b⁻¹}^{a,b}` and `F_{a⁻¹ g b⁻¹}^{a,b}` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*,
Section 1). -/
theorem localFace_eq (g : G) (a : A) (b : B) :
    localFace (g, false, false) (a, b) = (g, a, b) ∧
      localFace (g, false, true) (a, b) = ((a : G)⁻¹ * g, a, b) ∧
      localFace (g, true, false) (a, b) = (g * (b : G)⁻¹, a, b) ∧
      localFace (g, true, true) (a, b) = ((a : G)⁻¹ * g * (b : G)⁻¹, a, b) := by
  simp [localFace]

/-- The corner of `f` of label `(i, j)` is `h` exactly when `f` is the face at `(h, ij)` of
local coordinate `(a, b)`. -/
theorem corner_eq_iff {f : G × A × B} {h : G} {i j : Bool} :
    corner f i j = h ↔ f = localFace (h, i, j) (f.2.1, f.2.2) := by
  obtain ⟨g, a, b⟩ := f
  simp only [corner, localFace, Prod.mk.injEq, and_true]
  cases i <;> cases j <;>
    simp [eq_mul_inv_iff_mul_eq, eq_inv_mul_iff_mul_eq, mul_assoc]

/-- The face at `v` of local coordinate `p` contains `v`. -/
theorem mem_face_localFace (v : G × Bool × Bool) (p : A × B) : v ∈ face (localFace v p) :=
  corner_eq_iff.2 rfl

/-- A face receives the same local coordinate `(a, b)` at each of its four corners. -/
theorem localFace_corner (f : G × A × B) (i j : Bool) :
    localFace (corner f i j, i, j) (f.2.1, f.2.2) = f :=
  (corner_eq_iff.1 rfl).symm

variable (A B)

variable [Fintype G] [DecidableEq G]

/-- The set `Q(v)` of the faces containing the vertex `v` (Trivedi, NAT7038 (2026), *Quantum
Tanner codes*, Section 1). -/
def facesAt (v : G × Bool × Bool) : Finset (G × A × B) :=
  univ.filter fun f ↦ corner f v.2.1 v.2.2 = v.1

variable {A B}

theorem mem_facesAt {v : G × Bool × Bool} {f : G × A × B} :
    f ∈ facesAt A B v ↔ v ∈ face f := by
  simp [facesAt, mem_face]

/-- The faces at `v` are in bijection with `A × B` through `localFace` (Trivedi, NAT7038
(2026), *Quantum Tanner codes*, Section 1). -/
def localFaceEquiv (v : G × Bool × Bool) : A × B ≃ facesAt A B v where
  toFun p := ⟨localFace v p, mem_facesAt.2 (mem_face_localFace v p)⟩
  invFun f := (f.val.2.1, f.val.2.2)
  left_inv _ := rfl
  right_inv f := Subtype.ext (corner_eq_iff.1 (mem_facesAt.1 f.property)).symm

/-- Every vertex lies in `|A| |B|` faces: `|Q(v)| = |A| |B|`, which is `Δ²` when
`|A| = |B| = Δ` (Trivedi, NAT7038 (2026), *Quantum Tanner codes*, Section 1). -/
theorem card_facesAt (v : G × Bool × Bool) : #(facesAt A B v) = #A * #B := by
  rw [← Fintype.card_coe, ← Fintype.card_congr (localFaceEquiv v), Fintype.card_prod,
    Fintype.card_coe, Fintype.card_coe]

end LeftRightCayley
