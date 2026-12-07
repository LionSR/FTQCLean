/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.Classical.HammingCode
import FTQCSkel.Classical.ReedMuller.Basic

/-!
# Reed-Muller codes: distance and duality

The distance `2 ^ (m - r)` of the Reed-Muller code `R(r, m)`, by induction through the
decomposition `(u | u + v)` of `R(r + 1, m + 1)`; the duality between `R(r, m)` and
`R(m - r - 1, m)`; and the identification of the first-order code without constants, read on
the nonzero points, with the dual of the binary Hamming code.

Source: Gottesman, Section 4.2.3 (Theorem 4.8, Claim 4.9) and Section 4.3 (Theorems 4.10 and
4.11, Corollary 4.12).

## Main statements

* `mem_reedMuller_succ_iff`, `two_mul_le_minDist_reedMuller_succ`: the decomposition
  `(u | u + v)` and Claim 4.9.
* `minDist_reedMuller`, `reedMuller_hasParams`: Theorem 4.8.
* `dual_reedMuller`, `isSelfDual_reedMuller`, `isWeaklySelfDual_reedMuller`: Theorem 4.11 and
  Corollary 4.12.
* `restrict_span_coord_eq_dual_binaryHammingCode`: Theorem 4.10.
-/

open Finset Function Module

/-! ### The decomposition of a word along the first variable -/

-- SKEL unit=classical.rmdistance size=M route=split off the first variable: f = u + x₀ v
/-- The decomposition `(u | u + v)`: a word of `R(r + 1, m + 1)` restricted to the points with
first coordinate `b` is `u + b v` with `u` in `R(r + 1, m)` and `v` in `R(r, m)`, and every such
pair occurs (Gottesman, proof of Claim 4.9, p. 68). -/
theorem mem_reedMuller_succ_iff {r m : ℕ} {f : (Fin (m + 1) → ZMod 2) → ZMod 2} :
    f ∈ reedMuller (r + 1) (m + 1) ↔
      ∃ u ∈ reedMuller (r + 1) m, ∃ v ∈ reedMuller r m,
        ∀ (b : ZMod 2) (y : Fin m → ZMod 2), f (Fin.cons b y) = u y + b * v y := by
  sorry

-- SKEL unit=classical.rmdistance size=M route=mem_reedMuller_succ_iff, cases u = 0, u = v
/-- The induction step for the distance of Reed-Muller codes: if `R(r, m)` has distance at
least `2 * d` and `R(r + 1, m)` has distance at least `d`, then `R(r + 1, m + 1)` has distance
at least `2 * d` (Gottesman, Claim 4.9, p. 68, with `d = 2 ^ (m - r - 1)`).

**Book erratum:** the claim is stated with equalities, but its proof uses and gives lower
bounds only (it says that words have a given weight where it means at least that weight). The
equalities are part of Theorem 4.8. -/
theorem two_mul_le_minDist_reedMuller_succ {r m d : ℕ}
    (h1 : ((2 * d : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist (reedMuller r m : Set ((Fin m → ZMod 2) → ZMod 2)))
    (h2 : (d : ℕ∞) ≤
      ClassicalCode.minDist (reedMuller (r + 1) m : Set ((Fin m → ZMod 2) → ZMod 2))) :
    ((2 * d : ℕ) : ℕ∞) ≤ ClassicalCode.minDist
      (reedMuller (r + 1) (m + 1) : Set ((Fin (m + 1) → ZMod 2) → ZMod 2)) := by
  sorry

-- SKEL unit=classical.rmdistance size=L route=induct on s with Claim 4.9; a monomial for ≤
/-- The distance of `R(r, m)` is `2 ^ (m - r)` for `r ≤ m`
(Gottesman, Theorem 4.8, p. 67). With `m = r + s` the distance is `2 ^ s`.

**Book erratum:** the text after Definition 4.10 gives the weight of a product of `s` vectors
as `2 ^ (n - s)`; the exponent is `m - s`. -/
theorem minDist_reedMuller (r s : ℕ) :
    ClassicalCode.minDist (reedMuller r (r + s) : Set ((Fin (r + s) → ZMod 2) → ZMod 2)) =
      ((2 ^ s : ℕ) : ℕ∞) := by
  sorry

/-- For `r ≤ m`, the Reed-Muller code `R(r, m)` has length `2 ^ m`, dimension
`∑ i ≤ r, (m choose i)` and distance `2 ^ (m - r)` (Gottesman, Theorem 4.8, p. 67). -/
theorem reedMuller_hasParams (r s : ℕ) :
    (reedMuller r (r + s)).HasParams (2 ^ (r + s)) (∑ i ∈ range (r + 1), (r + s).choose i)
      (2 ^ s) where
  card_index := by simp
  finrank_eq := finrank_reedMuller r (r + s)
  minDist_eq := minDist_reedMuller r s

/-! ### Duality -/

-- SKEL unit=classical.rmdistance size=M route=product of ≤ m - 1 variables has even weight
/-- The dual of `R(r, m)` is `R(m - r - 1, m)` for `r < m`
(Gottesman, Theorem 4.11, p. 69). With `m = r + s + 1` the dual of `R(r, m)` is `R(s, m)`. -/
theorem dual_reedMuller (r s : ℕ) :
    (reedMuller r (r + s + 1)).dual = reedMuller s (r + s + 1) := by
  sorry

/-- `R(r, 2 r + 1)` is self-dual (Gottesman, Corollary 4.12, p. 69). -/
theorem isSelfDual_reedMuller (r : ℕ) : (reedMuller r (2 * r + 1)).IsSelfDual := by
  have h : 2 * r + 1 = r + r + 1 := by omega
  rw [h]
  exact dual_reedMuller r r

/-- `R(r, m)` is weakly self-dual for `m ≥ 2 r + 1`
(Gottesman, Corollary 4.12, p. 69). -/
theorem isWeaklySelfDual_reedMuller {r m : ℕ} (h : 2 * r + 1 ≤ m) :
    (reedMuller r m).IsWeaklySelfDual := by
  obtain ⟨s, rfl⟩ : ∃ s, m = r + s + 1 := ⟨m - r - 1, by omega⟩
  rw [LinearCode.IsWeaklySelfDual, dual_reedMuller]
  exact reedMuller_mono (by omega) _

/-! ### The punctured first-order code -/

/-- The words of `R(1, m)` without constant term, restricted to the nonzero points, form the
dual of the binary Hamming code with `m` checks (Gottesman, Theorem 4.10, p. 69). Its
parameters `[2 ^ m - 1, m, 2 ^ (m - 1)]` are `hasParams_dual_binaryHammingCode`.

**Book erratum:** the proof says that the columns of the matrix are the binary expansions of
the vectors `v_i`; they are the binary expansions of the coordinate labels `j`. With the
coordinates indexed by points, the column at the point `x` is `x` itself. -/
theorem restrict_span_coord_eq_dual_binaryHammingCode (m : ℕ) :
    LinearCode.restrict (Subtype.val : {v : Fin m → ZMod 2 // v ≠ 0} → Fin m → ZMod 2)
        (Submodule.span (ZMod 2) (Set.range fun (i : Fin m) (x : Fin m → ZMod 2) => x i)) =
      (binaryHammingCode (Fin m)).dual := by
  rw [binaryHammingCode, LinearCode.dual_ofCheck, LinearCode.restrict, Submodule.map_span,
    LinearCode.ofGenerator, ← Set.range_comp]
  rfl
