/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTanner
import FTQCLean.Classical.BipartiteTanner

/-!
# Expansion of the square graphs of a left-right Cayley complex

The squares `(g, a, b)` of the quadripartite left-right Cayley complex join the vertex `g` of
type `00` to the vertex `a g b` of type `11`. This *square graph* is the bipartite graph
`(L00, L11) : Sq → G × G` of `Bipartite`, `|A| |B|`-regular on both sides. Its biadjacency
operator factors as `L_A ∘ R_B`, where `(R_B v) g = ∑_b v (g b)` and `(L_A w) g = ∑_a w (a g)` are
the adjacency operators of the right Cayley graph `Cay(G, B)` and the left Cayley graph
`Cay(G, A)`. Both preserve the vectors summing to zero, so spectral bounds multiply.

* `QuantumTanner.isRegular_L00`, `QuantumTanner.isRegular_L11`: regularity.
* `QuantumTanner.isSpectral_square`: if `‖L_A w‖ ≤ λ_A ‖w‖` and `‖R_B v‖ ≤ λ_B ‖v‖` on vectors
  summing to zero, the square graph is a `λ_A λ_B`-spectral expander.
* `QuantumTanner.le_hammingNorm_of_mem_tanner`: hence the Tanner code on the square graph with
  local codes of distance `δ` has distance at least `δ (δ - λ_A λ_B) |G| / (|A| |B|)`.

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §3.
* I. Dinur, S. Evra, R. Livne, A. Lubotzky and S. Mozes, *Locally testable codes with constant
  rate, distance, and locality*, STOC 2022 (left-right Cayley complexes).
-/

open Finset

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

omit [Group G] in
theorem isRegular_L00 : Bipartite.IsRegular (L00 A B) (A.card * B.card) :=
  card_filter_label isChart_00

theorem isRegular_L11 : Bipartite.IsRegular (L11 A B) (A.card * B.card) :=
  card_filter_label isChart_11

omit [DecidableEq G] in
/-- Right translation permutes the group. -/
theorem sum_mul_right (v : G → ℝ) (b : G) : ∑ g, v (g * b) = ∑ g, v g :=
  Fintype.sum_equiv (Equiv.mulRight b) _ _ fun _ => rfl

omit [DecidableEq G] in
/-- Left translation permutes the group. -/
theorem sum_mul_left (v : G → ℝ) (a : G) : ∑ g, v (a * g) = ∑ g, v g :=
  Fintype.sum_equiv (Equiv.mulLeft a) _ _ fun _ => rfl

variable (A B) in
/-- The adjacency operator `(R_B v) g = ∑_b v (g b)` of the right Cayley graph `Cay(G, B)`. -/
def rightOp (v : G → ℝ) (g : G) : ℝ := ∑ b : B, v (g * b)

variable (A B) in
/-- The adjacency operator `(L_A w) g = ∑_a w (a g)` of the left Cayley graph `Cay(G, A)`. -/
def leftOp (w : G → ℝ) (g : G) : ℝ := ∑ a : A, w (a * g)

omit [DecidableEq G] in
theorem sum_rightOp_eq_zero {v : G → ℝ} (hv : ∑ g, v g = 0) : ∑ g, rightOp B v g = 0 := by
  unfold rightOp
  rw [Finset.sum_comm]
  exact Finset.sum_eq_zero fun b _ => by rw [sum_mul_right, hv]

omit [DecidableEq G] in
/-- The biadjacency form of the square graph is `⟨u, L_A R_B v⟩`. -/
theorem bil_square (u v : G → ℝ) :
    Bipartite.bil (L00 A B) (L11 A B) u v = ∑ g, u g * leftOp A (rightOp B v) g := by
  unfold Bipartite.bil leftOp rightOp
  simp only [Fintype.sum_prod_type, L00, L11, Finset.mul_sum]

omit [DecidableEq G] in
/-- **The square graph expands**: spectral bounds `λ_A` for `Cay(G, A)` and `λ_B` for `Cay(G, B)`
(as operator-norm bounds on vectors summing to zero) make the square graph a
`λ_A λ_B`-spectral expander. -/
theorem isSpectral_square {lamA lamB : ℝ}
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2) :
    Bipartite.IsSpectral (L00 A B) (L11 A B) (lamA * lamB) := by
  intro u v _ hv
  rw [bil_square]
  have h1 := hA _ (sum_rightOp_eq_zero (B := B) hv)
  have h2 := hB v hv
  calc (∑ g, u g * leftOp A (rightOp B v) g) ^ 2
      ≤ (∑ g, u g ^ 2) * ∑ g, leftOp A (rightOp B v) g ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ g, u g ^ 2) * (lamA ^ 2 * (lamB ^ 2 * ∑ g, v g ^ 2)) := by
        have : 0 ≤ ∑ g, u g ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        gcongr
        exact h1.trans (mul_le_mul_of_nonneg_left h2 (sq_nonneg _))
    _ = (lamA * lamB) ^ 2 * (∑ g, u g ^ 2) * ∑ g, v g ^ 2 := by ring

/-- **Tanner codes on the square graph**: with local codes of distance `δ` at all vertices of
types `00` and `11`, every nonzero codeword has weight at least
`δ (δ - λ_A λ_B) |G| / (|A| |B|)`. -/
theorem le_hammingNorm_of_mem_tanner [Nonempty G] {lamA lamB : ℝ} (hlamA : 0 ≤ lamA)
    (hlamB : 0 ≤ lamB)
    (hA : ∀ w : G → ℝ, ∑ g, w g = 0 → ∑ g, leftOp A w g ^ 2 ≤ lamA ^ 2 * ∑ g, w g ^ 2)
    (hB : ∀ v : G → ℝ, ∑ g, v g = 0 → ∑ g, rightOp B v g ^ 2 ≤ lamB ^ 2 * ∑ g, v g ^ 2)
    {δ : ℕ} {CX : ∀ h, LinearCode F2 {q // L00 A B q = h}}
    {CY : ∀ h, LinearCode F2 {q // L11 A B q = h}}
    (hCX : ∀ h, ∀ y ∈ CX h, y ≠ 0 → δ ≤ hammingNorm y)
    (hCY : ∀ h, ∀ z ∈ CY h, z ≠ 0 → δ ≤ hammingNorm z) {x : Sq A B → F2}
    (hx : x ∈ Bipartite.tannerCode (L00 A B) (L11 A B) CX CY) (hx0 : x ≠ 0) :
    δ * (δ - lamA * lamB) * Fintype.card G / (A.card * B.card) ≤ hammingNorm x := by
  have h := Bipartite.le_hammingNorm_tanner isRegular_L00 isRegular_L11
    (mul_nonneg hlamA hlamB) (isSpectral_square hA hB) hCX hCY hx hx0
  have hE : (Fintype.card (Sq A B) : ℝ) = Fintype.card G * (A.card * B.card) := by
    simp [Fintype.card_prod]
  rw [hE] at h
  have hG : (0 : ℝ) < Fintype.card G := by exact_mod_cast Fintype.card_pos
  rcases (Nat.zero_le (A.card * B.card)).eq_or_lt with h0 | h0
  · -- no squares: the bound is `0`
    have : ((A.card : ℝ) * B.card) = 0 := by exact_mod_cast h0.symm
    rw [this, div_zero]
    exact Nat.cast_nonneg _
  · have hAB : (0 : ℝ) < A.card * B.card := by exact_mod_cast h0
    calc (δ : ℝ) * (δ - lamA * lamB) * Fintype.card G / (A.card * B.card)
        = δ * (δ - lamA * lamB) * (Fintype.card G * Fintype.card G) /
            (Fintype.card G * (A.card * B.card)) := by
          field_simp
      _ ≤ hammingNorm x := h

end QuantumTanner
