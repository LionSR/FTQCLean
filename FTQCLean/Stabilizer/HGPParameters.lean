/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.HGPTannerGraph

/-!
# Parameters of the hypergraph product of two codes; the Tanner graph of a CSS code

Breuckmann and Eberhardt state (arXiv:2103.06309v2, §4.1, main.tex L502) that the hypergraph
product of two classical `[nᵢ, kᵢ, dᵢ]` codes with `rᵢ` linearly independent checks is a
`[[n₁n₂ + r₁r₂, k₁k₂, min{d₁, d₂}]]` code (primary source: Tillich–Zémor, arXiv:0903.0566,
Theorem 15). This file assembles that statement from the separate results of
`FTQCLean.Stabilizer.HGP`: in general the number of logical qubits is `k₁k₂ + k₁ᵀk₂ᵀ`
(`CSSCode.numLogical_hgp`), and independent checks make `kᵢᵀ = 0`.

**Local fix (distance):** the distance is at least `min{d₁, d₂}` always, and equal to it when
`k₁, k₂ ≥ 1`; if `k₁ = 0` the code encodes nothing and its distance is `⊤`. Recorded as E4 in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

The second part is the three-layer Tanner graph of a CSS code (§2.2.2, L273–282): the entry
`(H_X H_Zᵀ)ᵢⱼ` is the parity of the number of qubits adjacent to both the `X`-check `i` and the
`Z`-check `j`, so `H_X H_Zᵀ = 0` exactly when every such common neighbourhood is even.

## Main statements

* `CSSCode.ofCheck_transpose_eq_bot_of_linearIndependent`: independent checks give `ker Hᵀ = 0`.
* `CSSCode.hgp_parameters`: `n₁n₂ + r₁r₂` qubits, `k₁k₂` logical qubits, distance
  `≥ min{d₁, d₂}`.
* `CSSCode.xDistance_hgp_of_linearIndependent`, `CSSCode.zDistance_hgp_of_linearIndependent`,
  `CSSCode.distance_hgp_of_linearIndependent`: equality of the distances when `k₁, k₂ ≥ 1`.
* `mul_transpose_apply_eq_card_inter`, `mul_transpose_eq_zero_iff_even_tannerGraph`: the even
  overlap condition.
-/

open Finset Matrix Module

namespace CSSCode

/-- The code checked by `Hᵀ` is zero when the rows of `H` are linearly independent (any finite
index type of checks). -/
theorem ofCheck_transpose_eq_bot_of_linearIndependent {r ι : Type*} [Fintype r]
    {H : Matrix r ι F2} (hli : LinearIndependent F2 H.row) : LinearCode.ofCheck Hᵀ = ⊥ := by
  rw [eq_bot_iff]
  intro y hy
  rw [LinearCode.mem_ofCheck, Matrix.mulVec_transpose] at hy
  rw [Submodule.mem_bot]
  have := Fintype.linearIndependent_iff.1 hli y
  funext i
  refine this ?_ i
  rw [← hy, Matrix.vecMul_eq_sum]
  rfl

variable {r₁ n₁ r₂ n₂ : Type*}
    [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq r₁] [DecidableEq n₁] [DecidableEq r₂] [DecidableEq n₂]

/-- **Hypergraph product parameters** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L502;
Tillich–Zémor, arXiv:0903.0566, Theorem 15). If `H₁ : 𝔽₂^{r₁ × n₁}` and `H₂ : 𝔽₂^{r₂ × n₂}` have
linearly independent rows and check codes of dimensions `kᵢ` and distances `dᵢ`, then the
hypergraph product has `n₁n₂ + r₁r₂` qubits, `k₁k₂` logical qubits and distance at least
`min{d₁, d₂}`. For the equality of the distance see `CSSCode.distance_hgp_of_linearIndependent`. -/
theorem hgp_parameters (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (h₁ : LinearIndependent F2 H₁.row) (h₂ : LinearIndependent F2 H₂.row) :
    Fintype.card ((n₁ × n₂) ⊕ (r₁ × r₂)) =
        Fintype.card n₁ * Fintype.card n₂ + Fintype.card r₁ * Fintype.card r₂ ∧
      (CSSCode.hgp H₁ H₂).toStabCode.numLogical =
        finrank F2 (LinearCode.ofCheck H₁) * finrank F2 (LinearCode.ofCheck H₂) ∧
      min (ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)))
          (ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2))) ≤
        (CSSCode.hgp H₁ H₂).toStabCode.distance := by
  have hb₁ := ofCheck_transpose_eq_bot_of_linearIndependent h₁
  have hb₂ := ofCheck_transpose_eq_bot_of_linearIndependent h₂
  refine ⟨by simp [Fintype.card_sum, Fintype.card_prod], ?_, ?_⟩
  · rw [CSSCode.numLogical_hgp, hb₁, finrank_bot, zero_mul, add_zero]
  · refine le_trans ?_ (CSSCode.min_minDist_le_distance_hgp H₁ H₂)
    rw [hb₁, hb₂, LinearCode.minDist_bot, LinearCode.minDist_bot]
    simp

/-- The `X`-distance of the hypergraph product of two codes with independent checks is `d₂`,
provided `k₁ ≥ 1` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L502; Tillich–Zémor,
arXiv:0903.0566, Theorem 15).

**Local fix (E4):** the hypothesis `ker H₁ ≠ 0` is not in the review; without it the statement
fails (`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem xDistance_hgp_of_linearIndependent (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (h₁ : LinearIndependent F2 H₁.row) (hk₁ : LinearCode.ofCheck H₁ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).xDistance =
      ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2)) := by
  refine le_antisymm (CSSCode.xDistance_hgp_le_right H₁ H₂ hk₁) ?_
  have h := CSSCode.min_minDist_le_xDistance_hgp H₁ H₂
  rwa [ofCheck_transpose_eq_bot_of_linearIndependent h₁, LinearCode.minDist_bot,
    min_eq_left le_top] at h

/-- The `Z`-distance of the hypergraph product of two codes with independent checks is `d₁`,
provided `k₂ ≥ 1` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1, L502).

**Local fix (E4):** the hypothesis `ker H₂ ≠ 0` is not in the review
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem zDistance_hgp_of_linearIndependent (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (h₂ : LinearIndependent F2 H₂.row) (hk₂ : LinearCode.ofCheck H₂ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).zDistance =
      ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)) := by
  rw [CSSCode.zDistance_hgp_eq_xDistance_swap]
  exact xDistance_hgp_of_linearIndependent H₂ H₁ h₂ hk₂

/-- **Distance of the hypergraph product** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.1,
L502; Tillich–Zémor, arXiv:0903.0566, Theorem 15): for independent checks and `k₁, k₂ ≥ 1` the
distance is `min{d₁, d₂}`.

**Local fix (E4):** the review states the equality without `k₁, k₂ ≥ 1`; only the lower bound
(`CSSCode.hgp_parameters`) holds without them
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem distance_hgp_of_linearIndependent (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (h₁ : LinearIndependent F2 H₁.row) (h₂ : LinearIndependent F2 H₂.row)
    (hk₁ : LinearCode.ofCheck H₁ ≠ ⊥) (hk₂ : LinearCode.ofCheck H₂ ≠ ⊥) :
    (CSSCode.hgp H₁ H₂).toStabCode.distance =
      min (ClassicalCode.minDist (LinearCode.ofCheck H₁ : Set (n₁ → F2)))
        (ClassicalCode.minDist (LinearCode.ofCheck H₂ : Set (n₂ → F2))) := by
  rw [CSSCode.distance_toStabCode, xDistance_hgp_of_linearIndependent H₁ H₂ h₁ hk₁,
    zDistance_hgp_of_linearIndependent H₁ H₂ h₂ hk₂, min_comm]

end CSSCode

/-! ### The three-layer Tanner graph of a CSS code -/

section TannerOverlap

variable {mX mZ ι : Type*} [Fintype ι]

private theorem f2_mul_eq_ite (a b : F2) : a * b = if a ≠ 0 ∧ b ≠ 0 then 1 else 0 := by
  revert a b; decide

/-- The entry `(H_X H_Zᵀ)ᵢⱼ` is the number, modulo two, of qubits involved in both the `X`-check
`i` and the `Z`-check `j` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §2.2.2, L280–282). -/
theorem mul_transpose_apply_eq_card_inter (HX : Matrix mX ι F2) (HZ : Matrix mZ ι F2)
    (i : mX) (j : mZ) :
    (HX * HZᵀ) i j = (#{q | HX i q ≠ 0 ∧ HZ j q ≠ 0} : F2) := by
  rw [Matrix.mul_apply]
  simp_rw [Matrix.transpose_apply, f2_mul_eq_ite]
  rw [Finset.sum_boole]

/-- **The commutativity constraint as even overlap** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§2.2.2, L280–282): in the three-layer Tanner graph of a CSS code, with `X`-checks and `Z`-checks
joined to the qubits they act on, `H_X H_Zᵀ = 0` if and only if the common neighbourhood of every
`X`-check and every `Z`-check has an even number of qubits. -/
theorem mul_transpose_eq_zero_iff_even_tannerGraph (HX : Matrix mX ι F2) (HZ : Matrix mZ ι F2) :
    HX * HZᵀ = 0 ↔ ∀ i j, Even ({q | (tannerGraph HX).Adj (.inr i) (.inl q)} ∩
      {q | (tannerGraph HZ).Adj (.inr j) (.inl q)}).ncard := by
  classical
  have hset : ∀ i j, ({q | (tannerGraph HX).Adj (.inr i) (.inl q)} ∩
      {q | (tannerGraph HZ).Adj (.inr j) (.inl q)}) =
      (({q | HX i q ≠ 0 ∧ HZ j q ≠ 0} : Finset ι) : Set ι) := by
    intro i j
    ext q
    simp
  constructor
  · intro h i j
    have hij := congrFun (congrFun h i) j
    rw [mul_transpose_apply_eq_card_inter, Matrix.zero_apply,
      ZMod.natCast_eq_zero_iff_even] at hij
    rwa [hset, Set.ncard_coe_finset]
  · intro h
    ext i j
    rw [mul_transpose_apply_eq_card_inter, Matrix.zero_apply, ZMod.natCast_eq_zero_iff_even]
    have := h i j
    rwa [hset, Set.ncard_coe_finset] at this

end TannerOverlap
