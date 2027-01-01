/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Expander.LiftedExpander.RandomLiftExpander
import FTQCLean.Stabilizer.Expander.SmallSetFlip.HGP

/-!
# Random lifts satisfy the expansion hypotheses of quantum expander codes

The hypergraph product `CSSCode.hgp H H` of a biregular check matrix `H` whose Tanner graph is
left and right expanding with `δ < 1/6` is a quantum expander code
(Leverrier–Tillich–Zémor, arXiv:1504.00822, §2 and Theorem 1;
`SmallSetFlip.IsLTZExpanding`). This file shows that the lifts of
`FTQCLean/Stabilizer/Expander/LiftedExpander/RandomLiftExpander.lean` supply such matrices with any
constant `δ < 1/6` once the degrees satisfy `2 ≤ δ q` and `2 ≤ δ p`, and with `p > q` (more bits
than checks) the code has constant rate.

* `RandomLift.isVertexExpanding_of_leftExpands`: lossless expansion with defect `d ≤ δ q`
  is vertex expansion `(1 - δ) q |S| ≤ |N(S)|` in the sense of LTZ, §2.
* `RandomLift.exists_isLTZExpanding`: for `2 ≤ d_L ≤ δ q`, `2 ≤ d_R ≤ δ p`, `d_L < q`,
  `d_R < p`, `δ < 1/6` and `8 p 3^q m ≤ b`, `8 q 3^p m ≤ b`, there is a check matrix `H` with
  rows `Q × B` and columns `P × B` such that `IsLTZExpanding H H q p m m δ δ` and
  `dim ker H ≥ p b - q b`. This is a counting (first-moment) existence proof
  (`RandomLift.exists_two_sided`): the matrix is not constructed explicitly.
* `CSSCode.sq_card_sub_le_numLogical_hgp_self`: the hypergraph product of `H` with itself
  encodes at least `(n - r)^2` logical qubits (Tillich–Zémor, Proposition 14,
  `CSSCode.numLogical_hgp`).
-/

open Finset Matrix

namespace RandomLift

variable {P Q B : Type*} [Fintype P] [Fintype Q] [Fintype B] [DecidableEq P] [DecidableEq Q]
  [DecidableEq B]

omit [Fintype P] [DecidableEq P] in
/-- **Lossless expansion gives vertex expansion**: if every set `S` of at most `m` left vertices
has `(q - d) |S|` neighbours and `d ≤ δ q`, the lift matrix is vertex expanding with parameters
`(q, m, δ)` (LTZ, arXiv:1504.00822, §2: `|N(S)| ≥ (1 - δ) q |S|`). -/
theorem isVertexExpanding_of_leftExpands {π : P × Q → Equiv.Perm B} {d m : ℕ} {δ : ℝ}
    (h : LeftExpands π d m) (hd : d ≤ Fintype.card Q) (hδ : (d : ℝ) ≤ δ * Fintype.card Q) :
    SmallSetFlip.IsVertexExpanding (liftMatrix π) (Fintype.card Q) m δ := by
  intro S hS
  have h1 : (((Fintype.card Q - d) * #S : ℕ) : ℝ) ≤
      (#(S.biUnion fun j ↦ univ.filter fun i ↦ liftMatrix π i j ≠ 0) : ℝ) := by
    exact_mod_cast h S hS
  rw [Nat.cast_mul, Nat.cast_sub hd] at h1
  have h2 : (1 - δ) * Fintype.card Q * #S ≤ ((Fintype.card Q : ℝ) - d) * #S :=
    mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  exact h2.trans h1

/-- **Existence of check matrices for quantum expander codes with constant rate** (a counting,
first-moment existence proof). Let `|P| = p`, `|Q| = q`, `|B| = b`, `2 ≤ d_L < q`,
`2 ≤ d_R < p`, `d_L ≤ δ q`, `d_R ≤ δ p`, `δ < 1/6`, `8 p 3^q m ≤ b` and `8 q 3^p m ≤ b`. Then
some lift `H` of `K_{P,Q}` (rows `Q × B`, columns `P × B`) has every column of weight `q`, every
row of weight `p`, `(m, δ)`-vertex expansion on both sides — the hypotheses
`IsLTZExpanding H H q p m m δ δ` of LTZ, arXiv:1504.00822, Theorem 1 — and a code of dimension at
least `p b - q b`. Compare the existence statement quoted in Fawzi–Grospellier–Leverrier,
arXiv:1808.03821v1, §2, Theorem `thm:exist` (`main.tex` lines 242–247), which asks for degrees
above `1/δ`; here the degrees are at least `2/δ`. -/
theorem exists_isLTZExpanding {dL dR m : ℕ} {δ : ℝ} (hL : 2 ≤ dL) (hLq : dL < Fintype.card Q)
    (hR : 2 ≤ dR) (hRp : dR < Fintype.card P)
    (hb₁ : 8 * (Fintype.card P * 3 ^ Fintype.card Q) * m ≤ Fintype.card B)
    (hb₂ : 8 * (Fintype.card Q * 3 ^ Fintype.card P) * m ≤ Fintype.card B)
    (hδL : (dL : ℝ) ≤ δ * Fintype.card Q) (hδR : (dR : ℝ) ≤ δ * Fintype.card P)
    (hδ : δ < 1 / 6) :
    ∃ H : Matrix (Q × B) (P × B) F2,
      SmallSetFlip.IsLTZExpanding H H (Fintype.card Q) (Fintype.card P) m m δ δ ∧
      Fintype.card (P × B) ≤ Module.finrank F2 (LinearCode.ofCheck H) + Fintype.card (Q × B) := by
  obtain ⟨π, h1, h2⟩ := exists_two_sided hL hLq hR hRp hb₁ hb₂
  have hP : Nonempty P := Fintype.card_pos_iff.1 (by omega)
  have hQ : Nonempty Q := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨a₀⟩ := hP
  obtain ⟨c₀⟩ := hQ
  refine ⟨liftMatrix π, ⟨hammingNorm_col_liftMatrix π, hammingNorm_row_liftMatrix π,
    by omega, by omega, isVertexExpanding_of_leftExpands h1 hLq.le hδL, ?_, hδ, hδ,
    fun i ↦ ⟨(a₀, (π (a₀, i.1))⁻¹ i.2), ?_⟩, fun j ↦ ⟨(c₀, π (j.1, c₀) j.2), ?_⟩⟩, ?_⟩
  · rw [transpose_liftMatrix]
    exact isVertexExpanding_of_leftExpands h2 hRp.le hδR
  · rw [liftMatrix_ne_zero_iff]
    simp
  · rw [liftMatrix_ne_zero_iff]
  · have hk := LinearCode.finrank_ofCheck_add_rank (liftMatrix π)
    have hr := Matrix.rank_le_card_height (liftMatrix π)
    omega

end RandomLift

/-- **The hypergraph product of a code with itself encodes at least `(n - r)^2` qubits**: if the
code of `H` (with `r` checks on `n` bits) has dimension at least `n - r`, then `hgp H H` has at
least `(n - r)^2` logical qubits (Tillich–Zémor, Proposition 14: `k = k₁ k₂ + k₁ᵀ k₂ᵀ`). -/
theorem CSSCode.sq_card_sub_le_numLogical_hgp_self {R N : Type*} [Fintype R] [Fintype N]
    [DecidableEq R] [DecidableEq N] (H : Matrix R N F2)
    (h : Fintype.card N ≤ Module.finrank F2 (LinearCode.ofCheck H) + Fintype.card R) :
    (Fintype.card N - Fintype.card R) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical := by
  rw [CSSCode.numLogical_hgp, sq]
  have hk : Fintype.card N - Fintype.card R ≤ Module.finrank F2 (LinearCode.ofCheck H) := by
    omega
  exact (Nat.mul_le_mul hk hk).trans (Nat.le_add_right _ _)
