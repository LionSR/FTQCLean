/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS

/-!
# The complex of Dinur, Hsieh, Lin and Vidick

Let `G` be a finite group and let `A`, `B` be finite families of elements of `G`. The left-right
Cayley complex of `A` and `B`, in its quadripartite form, has

* the vertices `(r, c, h)`: four copies `V₀₀`, `V₀₁`, `V₁₀`, `V₁₁` of `G`;
* the horizontal edges `(r, h, b)`, from `(r, 0, h)` to `(r, 1, h b)`, and the vertical edges
  `(c, h, a)`, from `(0, c, h)` to `(1, c, a h)`;
* the faces `(g, a, b)`, with the corners `g`, `g b`, `a g`, `a g b`.

Given `H_A : 𝔽₂^A → 𝔽₂^{m_a}` and `H_B : 𝔽₂^B → 𝔽₂^{m_b}`, the complex `X(C_A, C_B)` of Dinur,
Hsieh, Lin and Vidick (arXiv:2206.07750, Section 4.1), with `C_A = ker H_A` and `C_B = ker H_B`,
is `C₂ → C₁ → C₀`. A chain of `C₂` has a bit on every face, a chain of `C₁` has `m_a` bits on
every horizontal and `m_b` bits on every vertical edge, and a chain of `C₀` has `m_a m_b` bits at
every vertex. The boundary of a face `(g, a, b)` is the column `a` of `H_A` on its two horizontal
edges and the column `b` of `H_B` on its two vertical edges. At a vertex, `∂₁` applies `H_B` to
the bits on the horizontal edges and `H_A` to the bits on the vertical edges, and adds them.

`DHLV.faceMat` and `DHLV.vertMat` are the matrices of the two maps: `∂₂ c = c ᵥ* faceMat HA HB` and
`∂₁ c = vertMat HA HB *ᵥ c`. Their product is zero (`DHLV.faceMat_mul_vertMat_transpose`): at each
corner of a face its two edges contribute the same array `(H_A)_{i a} (H_B)_{j b}`. `DHLV.code` is
the CSS code with the bits of `C₁` as qubits, the faces as `X`-checks and the bits of `C₀` as
`Z`-checks.

## References

* I. Dinur, M.-H. Hsieh, T.-C. Lin and T. Vidick, *Good quantum LDPC codes with linear time
  decoders*, arXiv:2206.07750, Section 4.1.
-/

open Finset Matrix

namespace DHLV

/-- A finite family of elements of `G`, for example a finite subset of `G`. -/
structure GenFamily (G : Type*) where
  /-- The index type of the family. -/
  Index : Type
  /-- The element of `G` with a given index. -/
  elt : Index → G
  [fintype : Fintype Index]
  [decidableEq : DecidableEq Index]

namespace GenFamily

variable {G : Type*}

instance : CoeSort (GenFamily G) Type := ⟨Index⟩

instance (A : GenFamily G) : Fintype A := A.fintype

instance (A : GenFamily G) : DecidableEq A := A.decidableEq

instance (A : GenFamily G) : CoeOut A G := ⟨A.elt⟩

/-- The number of members of the family. -/
abbrev card (A : GenFamily G) : ℕ := Fintype.card A

end GenFamily

variable {G : Type*}

/-- The faces `(g, a, b)`. -/
abbrev Face (G : Type*) (A B : GenFamily G) := G × A × B

/-- The bits on the edges: `(r, h, b, i)` is bit `i` on a horizontal edge, and `(c, h, a, j)` is
bit `j` on a vertical edge. -/
abbrev Qubit (G : Type*) (A B : GenFamily G) (ma mb : ℕ) :=
  (Bool × G × B × Fin ma) ⊕ (Bool × G × A × Fin mb)

/-- The bits at the vertices: `((r, c, h), i, j)` is bit `(i, j)` at the vertex `(r, c, h)`. -/
abbrev VCheck (G : Type*) (ma mb : ℕ) := (Bool × Bool × G) × Fin ma × Fin mb

variable [Group G]

/-- The end in column `c` of the horizontal edge at `h` with label `b`. -/
def hEnd (c : Bool) (h b : G) : G := cond c (h * b) h

/-- The end in row `r` of the vertical edge at `h` with label `a`. -/
def vEnd (r : Bool) (h a : G) : G := cond r (a * h) h

theorem hEnd_vEnd (r c : Bool) (g a b : G) : hEnd c (vEnd r g a) b = vEnd r (hEnd c g b) a := by
  cases r <;> cases c <;> simp [hEnd, vEnd, mul_assoc]

variable [DecidableEq G] {A B : GenFamily G} {ma mb : ℕ}

/-- The matrix of `∂₂`, with a row for every face. -/
def faceMat (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2) :
    Matrix (Face G A B) (Qubit G A B ma mb) F2
  | (g, a, b), Sum.inl (r, h, b', i) => if vEnd r g a = h ∧ b' = b then HA i a else 0
  | (g, a, b), Sum.inr (c, h, a', j) => if hEnd c g b = h ∧ a' = a then HB j b else 0

/-- The matrix of `∂₁`, with a row for every bit at a vertex. -/
def vertMat (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2) :
    Matrix (VCheck G ma mb) (Qubit G A B ma mb) F2
  | ((r, c, h), i, j), Sum.inl (r', h', b, i') =>
      if r' = r ∧ hEnd c h' b = h ∧ i' = i then HB j b else 0
  | ((r, c, h), i, j), Sum.inr (c', h', a, j') =>
      if c' = c ∧ vEnd r h' a = h ∧ j' = j then HA i a else 0

/-- `∂₁ ∂₂ = 0`. -/
theorem faceMat_mul_vertMat_transpose [Fintype G] (HA : Matrix (Fin ma) A F2)
    (HB : Matrix (Fin mb) B F2) : faceMat HA HB * (vertMat HA HB)ᵀ = 0 := by
  refine Matrix.ext fun ⟨g, a, b⟩ ⟨⟨r, c, h⟩, i, j⟩ => ?_
  rw [mul_apply', dotProduct_comm]
  change ∑ q, vertMat HA HB ((r, c, h), i, j) q * faceMat HA HB (g, a, b) q = 0
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, faceMat, vertMat, ite_and, ite_mul,
    zero_mul, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero, sum_ite_eq, sum_ite_eq',
    mem_univ, ite_true, hEnd_vEnd]
  rw [mul_comm (HB j b)]
  exact CharTwo.add_self_eq_zero _

/-- The CSS code of the complex: qubits on the edges, `X`-checks on the faces, `Z`-checks at the
vertices. -/
def code [Fintype G] (HA : Matrix (Fin ma) A F2) (HB : Matrix (Fin mb) B F2) :
    CSSCode (Qubit G A B ma mb) :=
  CSSCode.ofCheck (faceMat HA HB) (vertMat HA HB) (faceMat_mul_vertMat_transpose HA HB)

end DHLV
