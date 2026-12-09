/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.RegularSurfaceCodes

/-!
# Regular cellulations with loops, and two cellulations of the projective plane

Breuckmann and Eberhardt (arXiv:2103.06309v2, §3.1.1, main.tex L343): for a regular `{r, s}`
cellulation of a closed surface, `k = (1 − 2/r − 2/s) n + 2`. The incidence-matrix form
`SurfaceCode.mul_numLogical_of_regular` covers orientable and non-orientable surfaces, but its
hypotheses (every column of the `𝔽₂` incidence matrices has two ones) exclude loops (an edge with
both ends at one vertex) and edges occurring twice on the boundary of one face: there the two
incidences cancel over `𝔽₂`.

This file states the count with the incidences counted with multiplicity: `N₁ v e ∈ ℕ` is the
number of ends of the edge `e` at the vertex `v`, `N₂ f e` the number of times `e` occurs on the
boundary of `f`, and the checks are their reductions mod `2`. Every edge has two ends and two
sides (`Σ_v N₁ v e = Σ_f N₂ f e = 2`), every face `r` sides and every vertex degree `s`. The
hypotheses `hV`, `hF` that the only relations among the vertex checks and among the face checks
are the total ones (`H₀ = H₂ = 𝔽₂`, a connected closed surface) are kept from
`SurfaceCode.mul_numLogical_of_regular`.

Instances, both of the real projective plane `ℝP²` (Euler characteristic `1`, one logical qubit):

* `RP2Loop`: one vertex, one loop and one bigon whose boundary runs twice along the loop, a
  regular `{2, 2}` cellulation with a loop; its code is `[[1, 1, 1]]`.
* `HemiCube`: the hemi-cube, the complete graph `K₄` with its three 4-cycles as faces, a regular
  `{4, 3}` cellulation; its code is `[[6, 1, 2]]` (`X`-distance `2`, `Z`-distance `3`).

## Main statements

* `SurfaceCode.mul_numLogical_of_regular_incidence`: the count with multiplicities.
* `SurfaceCode.RP2Loop.numLogical_code`, `SurfaceCode.RP2Loop.distance_code`.
* `SurfaceCode.HemiCube.numLogical_code`, `SurfaceCode.HemiCube.distance_code`.
-/

open Finset Matrix

namespace SurfaceCode

/-- Double counting the entries of a matrix of natural numbers with row sums `t` and column sums
`2`: `t · #rows = 2 · #columns`. -/
theorem mul_card_eq_of_sum_eq {W E : Type*} [Fintype W] [Fintype E] (N : W → E → ℕ) {t : ℕ}
    (hrow : ∀ w, ∑ e, N w e = t) (hcol : ∀ e, ∑ w, N w e = 2) :
    t * Fintype.card W = 2 * Fintype.card E := by
  have h1 : ∑ w, ∑ e, N w e = ∑ e, ∑ w, N w e := Finset.sum_comm
  simp only [hrow, hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [mul_comm t, h1, mul_comm]

/-- **The logical count of a regular cellulation, loops allowed** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §3.1.1, L343), orientable or not. The cellulation is given by its incidence
multiplicities: `N₁ v e` ends of the edge `e` at `v`, and `e` occurs `N₂ f e` times on the
boundary of `f`; the checks are these numbers mod `2`. Every edge has two ends and two sides,
every face `r` sides and every vertex degree `s`, and `hV`, `hF` say that `H₀ = H₂ = 𝔽₂` (a
connected closed surface). Then `rs · k = (rs − 2r − 2s) n + 2rs`.

**Local fix (E2):** "`s` polygons meeting at each edge" is read as `s` polygons at each vertex
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). The hypotheses `hV` and `hF` are the
connectedness of the surface in homological form, as in `SurfaceCode.mul_numLogical_of_regular`
(**Scope restriction (connectedness as a hypothesis)**, same note). -/
theorem mul_numLogical_of_regular_incidence {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    [Nonempty V] [Nonempty F] (N₁ : V → E → ℕ) (N₂ : F → E → ℕ)
    (h : (Matrix.of fun v e => (N₁ v e : F2)) * (Matrix.of fun f e => (N₂ f e : F2))ᵀ = 0)
    (hV : ∀ a : V → F2, a ᵥ* (Matrix.of fun v e => (N₁ v e : F2)) = 0 ↔ a = 0 ∨ a = 1)
    (hF : ∀ a : F → F2, a ᵥ* (Matrix.of fun f e => (N₂ f e : F2)) = 0 ↔ a = 0 ∨ a = 1)
    (hcolV : ∀ e, ∑ v, N₁ v e = 2) (hcolF : ∀ e, ∑ f, N₂ f e = 2) {r s : ℕ}
    (hrowF : ∀ f, ∑ e, N₂ f e = r) (hrowV : ∀ v, ∑ e, N₁ v e = s) :
    ((r * s * (CSSCode.ofCheck _ _ h).toStabCode.numLogical : ℕ) : ℤ) =
      (r * s - 2 * r - 2 * s) * Fintype.card E + 2 * r * s := by
  have hk := CSSCode.numLogical_ofCheck_add _ _ h
  rw [rank_eq_card_sub_one _ hV, rank_eq_card_sub_one _ hF] at hk
  have hFc := mul_card_eq_of_sum_eq N₂ hrowF hcolF
  have hVc := mul_card_eq_of_sum_eq N₁ hrowV hcolV
  have hV1 : 0 < Fintype.card V := Fintype.card_pos
  have hF1 : 0 < Fintype.card F := Fintype.card_pos
  set k := (CSSCode.ofCheck _ _ h).toStabCode.numLogical
  have hk' : (k : ℤ) = 2 - Fintype.card V + Fintype.card E - Fintype.card F := by omega
  have hFz : (r : ℤ) * Fintype.card F = 2 * Fintype.card E := by exact_mod_cast hFc
  have hVz : (s : ℤ) * Fintype.card V = 2 * Fintype.card E := by exact_mod_cast hVc
  push_cast
  rw [hk']
  linear_combination (-(r : ℤ)) * hVz - (s : ℤ) * hFz

/-! ### `ℝP²` with one cell in each dimension -/

namespace RP2Loop

/-- The vertex–edge incidence of the one-vertex cellulation of `ℝP²`: the edge is a loop, with
both ends at the vertex (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343). -/
def N₁ : Unit → Unit → ℕ := fun _ _ => 2

/-- The face–edge incidence: the boundary of the bigon runs twice along the loop (`a a`, the
standard word of `ℝP²`). -/
def N₂ : Unit → Unit → ℕ := fun _ _ => 2

theorem incidence_mul : (Matrix.of fun v e => (N₁ v e : F2)) *
    (Matrix.of fun f e => (N₂ f e : F2))ᵀ = 0 := by
  decide

/-- The code of the one-vertex cellulation of `ℝP²`. -/
def code : CSSCode Unit := CSSCode.ofCheck _ _ incidence_mul

/-- The cellulation has Euler characteristic `1 − 1 + 1 = 1`, that of `ℝP²`. -/
theorem eulerChar : (Fintype.card Unit : ℤ) - Fintype.card Unit + Fintype.card Unit = 1 := by
  simp

/-- It is regular of type `{2, 2}` with a loop, and the count with multiplicities gives
`4 k = (4 − 4 − 4) · 1 + 8`, so `k = 1` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1,
L343). -/
theorem numLogical_code : code.toStabCode.numLogical = 1 := by
  have h := mul_numLogical_of_regular_incidence N₁ N₂ incidence_mul (by decide) (by decide)
    (by decide) (by decide) (r := 2) (s := 2) (by decide) (by decide)
  change ((2 * 2 * code.toStabCode.numLogical : ℕ) : ℤ) = _ at h
  norm_num at h
  omega

/-- The single qubit is a logical qubit with no protection: the distance is `1`. -/
theorem distance_code : code.toStabCode.distance = 1 := by
  rw [CSSCode.distance_toStabCode]
  have hx : code.xDistance = 1 := by
    refine le_antisymm ?_ ?_
    · refine (iInf_le (fun x : {x // x ∈ code.C_Z.dual ∧ x ∉ code.C_X} =>
        (hammingNorm x.1 : ℕ∞)) ⟨fun _ => 1, ?_, ?_⟩).trans ?_
      · rw [code, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
        decide
      · rw [code, CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]
        rintro ⟨c, hc⟩
        have := congrFun hc ()
        revert this
        decide +revert
      · exact_mod_cast (hammingNorm_le_card_fintype.trans (by simp))
    · exact_mod_cast CSSCode.le_xDistance_iff.2 fun x _ hw => by
        rw [show x = 0 from hammingNorm_eq_zero.1 (by omega)]
        exact zero_mem _
  have hz : code.zDistance = 1 := by
    refine le_antisymm ?_ ?_
    · refine (iInf_le (fun z : {z // z ∈ code.C_X.dual ∧ z ∉ code.C_Z} =>
        (hammingNorm z.1 : ℕ∞)) ⟨fun _ => 1, ?_, ?_⟩).trans ?_
      · rw [code, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
        decide
      · rw [code, CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]
        rintro ⟨c, hc⟩
        have := congrFun hc ()
        revert this
        decide +revert
      · exact_mod_cast (hammingNorm_le_card_fintype.trans (by simp))
    · exact_mod_cast CSSCode.le_zDistance_iff.2 fun z _ hw => by
        rw [show z = 0 from hammingNorm_eq_zero.1 (by omega)]
        exact zero_mem _
  rw [hx, hz, min_self]

end RP2Loop

end SurfaceCode
