/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.CommunicationComplexity
import FTQCLean.ForMathlib.Matrix.FlatteningRank
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset

/-!
# The rank lower bound in communication complexity

For `F : X → Y → Bool` let `M_F` be its communication matrix over `ℚ` (`1` where `F` is true).

* `CommunicationRank.rank_le_leafPaths`: if a protocol `P` computes `F`, then
  `rank M_F ≤` (number of transcripts of `P` with output `1`): `M_F` is the sum of the indicator
  matrices of the `1`-rectangles.
* `CommunicationRank.log_rank`: hence `rank M_F ≤ 2^depth`, and `rank M_F + 1 ≤ 2^depth` if `F`
  takes the value `0` somewhere (Mehlhorn–Schmidt).
* `CommunicationRank.rank_disj`: the disjointness matrix on `n`-bit strings is invertible (it is
  the `n`-fold Kronecker power of `[[1, 1], [1, 0]]`), so it has rank `2ⁿ`.
* `CommunicationRank.disj_lower_bound`: **set disjointness needs `n + 1` bits** of deterministic
  communication.

## References

* K. Mehlhorn, E. M. Schmidt, *Las Vegas is better than determinism in VLSI and distributed
  computing*, STOC (1982).
* E. Kushilevitz, N. Nisan, *Communication Complexity*, CUP 1997, §1.4.
-/

open Finset Matrix CommunicationComplexity CommunicationComplexity.Protocol

namespace CommunicationRank

variable {X Y : Type*} [Fintype Y]

/-- The communication matrix of `F` over `ℚ`. -/
def mat (F : X → Y → Bool) : Matrix X Y ℚ := fun x y => if F x y then 1 else 0

omit [Fintype Y] in
lemma card_leafPaths_node (b : Bool) (p0 p1 : Protocol X Y) :
    ((p0.leafPaths b).image (List.cons false) ∪ (p1.leafPaths b).image (List.cons true)).card =
      (p0.leafPaths b).card + (p1.leafPaths b).card := by
  rw [card_union_of_disjoint, card_image_of_injective _ (List.cons_injective),
    card_image_of_injective _ (List.cons_injective)]
  refine disjoint_left.mpr fun l h1 h2 => ?_
  obtain ⟨a, -, rfl⟩ := mem_image.mp h1
  obtain ⟨c, -, hc⟩ := mem_image.mp h2
  simp at hc

omit [Fintype Y] in
/-- **Rank bound.** The rank of the matrix computed by `P` is at most its number of
`1`-transcripts. -/
theorem rank_le_leafPaths [Finite X] [Finite Y] (P : Protocol X Y) :
    (mat P.eval).rank ≤ (P.leafPaths true).card := by
  classical
  have := Fintype.ofFinite X
  have := Fintype.ofFinite Y
  induction P with
  | leaf b =>
    cases b
    · have : mat (Protocol.leaf false : Protocol X Y).eval = 0 := by
        ext x y; simp [mat, eval]
      rw [this, rank_zero]
      exact Nat.zero_le _
    · have : mat (Protocol.leaf true : Protocol X Y).eval = vecMulVec (fun _ => 1) fun _ => 1 := by
        ext x y; simp [mat, eval, vecMulVec_apply]
      rw [this]
      simpa [leafPaths] using rank_vecMulVec_le (fun _ : X => (1 : ℚ)) fun _ : Y => (1 : ℚ)
  | alice f p0 p1 ih0 ih1 =>
    have : mat (Protocol.alice f p0 p1).eval =
        diagonal (fun x => if f x then (1 : ℚ) else 0) * mat p1.eval +
          diagonal (fun x => if f x then (0 : ℚ) else 1) * mat p0.eval := by
      ext x y
      simp only [Matrix.add_apply, diagonal_mul]
      simp only [mat, eval]
      split_ifs <;> simp_all
    rw [this, leafPaths, card_leafPaths_node]
    refine (rank_add_le _ _).trans ?_
    have := rank_mul_le_right (diagonal fun x => if f x then (1 : ℚ) else 0) (mat p1.eval)
    have := rank_mul_le_right (diagonal fun x => if f x then (0 : ℚ) else 1) (mat p0.eval)
    omega
  | bob g p0 p1 ih0 ih1 =>
    have : mat (Protocol.bob g p0 p1).eval =
        mat p1.eval * diagonal (fun y => if g y then (1 : ℚ) else 0) +
          mat p0.eval * diagonal (fun y => if g y then (0 : ℚ) else 1) := by
      ext x y
      simp only [Matrix.add_apply, mul_diagonal]
      simp only [mat, eval]
      split_ifs <;> simp_all
    rw [this, leafPaths, card_leafPaths_node]
    refine (rank_add_le _ _).trans ?_
    have := rank_mul_le_left (mat p1.eval) (diagonal fun y => if g y then (1 : ℚ) else 0)
    have := rank_mul_le_left (mat p0.eval) (diagonal fun y => if g y then (0 : ℚ) else 1)
    omega

omit [Fintype Y] in
/-- **The log-rank lower bound.** -/
theorem log_rank [Finite X] [Finite Y] {F : X → Y → Bool} {P : Protocol X Y} (hP : P.Computes F) :
    (mat F).rank ≤ 2 ^ P.depth ∧ (∀ x₀ y₀, F x₀ y₀ = false → (mat F).rank + 1 ≤ 2 ^ P.depth) := by
  have hM : mat F = mat P.eval := by ext x y; simp [mat, hP x y]
  have h1 := rank_le_leafPaths P
  have h2 := card_leafPaths_le P
  rw [← hM] at h1
  refine ⟨by omega, fun x₀ y₀ h₀ => ?_⟩
  have hmem := path_mem P x₀ y₀
  rw [hP, h₀] at hmem
  have : 0 < (P.leafPaths false).card := card_pos.mpr ⟨_, hmem⟩
  omega

/-! ### Disjointness -/

/-- Set disjointness: `x` and `y` (as subsets of `Fin n`) are disjoint. -/
def disj (n : ℕ) (x y : Fin n → Bool) : Bool := decide (∀ i, ¬(x i = true ∧ y i = true))

/-- The `2 × 2` disjointness matrix `[[1, 1], [1, 0]]`. -/
def M0 (a b : Bool) : ℚ := if ¬(a = true ∧ b = true) then 1 else 0

/-- Its inverse `[[0, 1], [1, -1]]`. -/
def N0 (a b : Bool) : ℚ := if a then (if b then -1 else 1) else (if b then 1 else 0)

lemma M0_N0 (a c : Bool) : ∑ b, M0 a b * N0 b c = if a = c then 1 else 0 := by
  cases a <;> cases c <;> simp [M0, N0]

/-- The disjointness matrix is invertible: it has rank `2ⁿ`. -/
theorem rank_disj (n : ℕ) : (mat (disj n)).rank = 2 ^ n := by
  let N : Matrix (Fin n → Bool) (Fin n → Bool) ℚ := fun y z => ∏ i, N0 (y i) (z i)
  have hM : mat (disj n) = Matrix.of fun x y => ∏ i, M0 (x i) (y i) := by
    ext x y
    simp only [mat, disj, M0, of_apply]
    rw [Fintype.prod_boole]
    simp
  have hMN : mat (disj n) * N = 1 := by
    ext x z
    rw [hM, Matrix.mul_apply]
    simp only [N, of_apply]
    simp_rw [← prod_mul_distrib]
    rw [← Fintype.prod_sum (fun i b => M0 (x i) b * N0 b (z i))]
    simp_rw [M0_N0]
    rw [Fintype.prod_boole, Matrix.one_apply]
    simp [funext_iff]
  refine le_antisymm ?_ ?_
  · refine (rank_le_card_width _).trans ?_
    simp
  · have := rank_mul_le_left (mat (disj n)) N
    rw [hMN, rank_one] at this
    simpa using this

/-- **Disjointness needs `n + 1` bits.** -/
theorem disj_lower_bound {n : ℕ} (hn : 0 < n) {P : Protocol (Fin n → Bool) (Fin n → Bool)}
    (hP : P.Computes (disj n)) : n + 1 ≤ P.depth := by
  have h0 : disj n (fun _ => true) (fun _ => true) = false := by
    simp only [disj, decide_eq_false_iff_not, not_forall, not_not]
    exact ⟨⟨0, hn⟩, by simp⟩
  have := (log_rank hP).2 _ _ h0
  rw [rank_disj] at this
  by_contra hlt
  have : 2 ^ P.depth ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) (by omega)
  omega

end CommunicationRank
