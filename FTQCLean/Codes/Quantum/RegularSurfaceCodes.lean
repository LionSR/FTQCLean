/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ClosedSurfaceCodes

/-!
# Surface codes from regular `{r, s}` cellulations

Breuckmann and Eberhardt (arXiv:2103.06309v2, §3.1.1, main.tex L343–344) state that for a
regular tessellation of a closed surface by `r`-gons, `s` of them meeting at each vertex, the
surface code encodes `k = (1 - 2/r - 2/s) n + 2` qubits, and that its `Z`-checks have weight `r`
and its `X`-checks weight `s`.

The count is double counting plus `k = 2 - χ`: the `n` edges have `2n` sides, so `r F = 2n`
and `s V = 2n`, and then `rs k = rs (2 - V + n - F) = (rs - 2r - 2s) n + 2rs`. It holds for
every regular map, spherical, flat or hyperbolic, so it is stated over `ℤ`
(`CombinatorialMap.mul_numLogical_of_isRegular`) and in the review's form over `ℚ`
(`CombinatorialMap.numLogical_eq_of_isRegular`).

**Local fix (E2):** the review says "`s` polygons meeting at each edge"; at every edge exactly
two polygons meet, and `s` is the number of polygons at each *vertex* (the degree). Recorded in
`docs/paper-gaps/breuckmann_eberhardt_errata.tex`.

For closed orientable surfaces the statement is proved on the library's combinatorial maps. The
same count holds on non-orientable surfaces (`SurfaceCode.mul_numLogical_of_regular`), for a
cellulation given by its vertex–edge and face–edge incidence matrices.

## Main definitions

* `CombinatorialMap.IsRegular M r s`: every face has `r` darts and every vertex `s` darts.

## Main statements

* `CombinatorialMap.card_darts_eq_mul_card_face`, `CombinatorialMap.card_darts_eq_mul_card_vertex`:
  `r F = 2n = s V`.
* `CombinatorialMap.mul_numLogical_of_isRegular`, `CombinatorialMap.numLogical_eq_of_isRegular`:
  the logical count.
* `CombinatorialMap.hammingNorm_faceCheck_of_isRegular`,
  `CombinatorialMap.hammingNorm_starCheck_of_isRegular`: check weights `r` and `s`.
* `SurfaceCode.mul_numLogical_of_regular`: the count for cellulations given by incidence
  matrices, orientable or not.
-/

open Equiv Equiv.Perm Finset Matrix

namespace SurfaceCode

section Fibers

variable {D : Type*} [Fintype D] [DecidableEq D]

/-- If every cycle of `π` has `r` points, there are `|D| = r · #cycles` points. -/
theorem card_eq_mul_card_orbits_of_fiber (π : Perm D) {r : ℕ}
    (hr : ∀ d, (univ.filter fun d' => orbit π d' = orbit π d).card = r) :
    Fintype.card D = r * Fintype.card (Orbits π) := by
  rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise (f := orbit π) (t := univ)
    (fun _ _ => mem_univ _)]
  rw [Finset.sum_congr rfl fun x _ => (show (univ.filter fun d' => orbit π d' = x).card = r by
    induction x using Quotient.ind with | _ d => exact hr d)]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

end Fibers

/-- Double counting the ones of a matrix with constant row weight `t` and column weight `2`. -/
theorem mul_card_eq_of_regular {W E : Type*} [Fintype W] [Fintype E] (d : Matrix W E F2)
    {t : ℕ} (hrow : ∀ w, (univ.filter fun e => d w e ≠ 0).card = t)
    (hcol : ∀ e, (univ.filter fun w => d w e ≠ 0).card = 2) :
    t * Fintype.card W = 2 * Fintype.card E := by
  have h1 : ∑ w : W, (univ.filter fun e => d w e ≠ 0).card =
      ∑ e : E, (univ.filter fun w => d w e ≠ 0).card := by
    simp_rw [Finset.card_filter]
    exact Finset.sum_comm
  simp only [hrow, hcol, Finset.sum_const, Finset.card_univ, smul_eq_mul] at h1
  rw [mul_comm t, h1, mul_comm]

/-- **The logical count of a regular cellulation** of a closed connected surface, orientable or
not (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343). The cellulation is given by its
vertex–edge incidence `d₁` and its face–edge incidence `d₂`, with every edge on two vertices and
two faces, `r` edges on every face and `s` at every vertex. The hypotheses `hV` and `hF` say that
the only relations among the vertex checks and among the face checks are the total ones, as for
a connected closed surface (`H₀ = H₂ = 𝔽₂`). Then `rs · k = (rs − 2r − 2s) n + 2rs`.

**Scope restriction (no loops or repeated edges):** an edge with both ends at one vertex, or
on both sides of one face, has a column of weight `0` in the incidence matrix, so the column
hypotheses exclude such cellulations; for orientable surfaces they are covered without this
restriction by `CombinatorialMap.mul_numLogical_of_isRegular`
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`, E2).

**Local fix (E2):** "`s` polygons meeting at each edge" is read as `s` polygons at each vertex
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem mul_numLogical_of_regular {V E F : Type*} [Fintype V] [Fintype E] [Fintype F]
    [Nonempty V] [Nonempty F] (d₁ : Matrix V E F2) (d₂ : Matrix F E F2) (h : d₁ * d₂ᵀ = 0)
    (hV : ∀ a : V → F2, a ᵥ* d₁ = 0 ↔ a = 0 ∨ a = 1)
    (hF : ∀ a : F → F2, a ᵥ* d₂ = 0 ↔ a = 0 ∨ a = 1)
    (hcolV : ∀ e, (univ.filter fun v => d₁ v e ≠ 0).card = 2)
    (hcolF : ∀ e, (univ.filter fun f => d₂ f e ≠ 0).card = 2) {r s : ℕ}
    (hrowF : ∀ f, (univ.filter fun e => d₂ f e ≠ 0).card = r)
    (hrowV : ∀ v, (univ.filter fun e => d₁ v e ≠ 0).card = s) :
    ((r * s * (CSSCode.ofCheck d₁ d₂ h).toStabCode.numLogical : ℕ) : ℤ) =
      (r * s - 2 * r - 2 * s) * Fintype.card E + 2 * r * s := by
  have hk := CSSCode.numLogical_ofCheck_add d₁ d₂ h
  rw [rank_eq_card_sub_one _ hV, rank_eq_card_sub_one _ hF] at hk
  have hFc := mul_card_eq_of_regular d₂ hrowF hcolF
  have hVc := mul_card_eq_of_regular d₁ hrowV hcolV
  have hV1 : 0 < Fintype.card V := Fintype.card_pos
  have hF1 : 0 < Fintype.card F := Fintype.card_pos
  set k := (CSSCode.ofCheck d₁ d₂ h).toStabCode.numLogical
  have hk' : (k : ℤ) = 2 - Fintype.card V + Fintype.card E - Fintype.card F := by omega
  have hFz : (r : ℤ) * Fintype.card F = 2 * Fintype.card E := by exact_mod_cast hFc
  have hVz : (s : ℤ) * Fintype.card V = 2 * Fintype.card E := by exact_mod_cast hVc
  push_cast
  rw [hk']
  linear_combination (-(r : ℤ)) * hVz - (s : ℤ) * hFz

end SurfaceCode

namespace SurfaceCode.CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D)

/-- A combinatorial map is **regular of type `{r, s}`** when every face has `r` darts (an
`r`-gon) and every vertex `s` darts (degree `s`) (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§3.1.1, L343). -/
def IsRegular (r s : ℕ) : Prop :=
  (∀ d, (univ.filter fun d' => orbit M.φ d' = orbit M.φ d).card = r) ∧
    ∀ d, (univ.filter fun d' => orbit M.σ d' = orbit M.σ d).card = s

variable {M}

/-- In a regular `{r, s}` map, `r F = 2n`. -/
theorem card_darts_eq_mul_card_face {r s : ℕ} (hM : M.IsRegular r s) :
    r * Fintype.card M.Face = 2 * Fintype.card M.Edge := by
  rw [← M.card_darts]
  exact (card_eq_mul_card_orbits_of_fiber M.φ hM.1).symm

/-- In a regular `{r, s}` map, `s V = 2n`. -/
theorem card_darts_eq_mul_card_vertex {r s : ℕ} (hM : M.IsRegular r s) :
    s * Fintype.card M.Vertex = 2 * Fintype.card M.Edge := by
  rw [← M.card_darts]
  exact (card_eq_mul_card_orbits_of_fiber M.σ hM.2).symm

/-- **The logical count of a regular surface code** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§3.1.1, L343): for a connected regular `{r, s}` map on `n` edges,
`rs · k = (rs − 2r − 2s) n + 2rs`.

**Local fix (E2):** `s` is the number of polygons at each vertex, not at each edge
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem mul_numLogical_of_isRegular [Nonempty D] (hc : M.Connected) {r s : ℕ}
    (hM : M.IsRegular r s) :
    ((r * s * M.code.toStabCode.numLogical : ℕ) : ℤ) =
      (r * s - 2 * r - 2 * s) * Fintype.card M.Edge + 2 * r * s := by
  have hk := M.natCast_numLogical hc
  have hF : (r : ℤ) * Fintype.card M.Face = 2 * Fintype.card M.Edge := by
    exact_mod_cast card_darts_eq_mul_card_face hM
  have hV : (s : ℤ) * Fintype.card M.Vertex = 2 * Fintype.card M.Edge := by
    exact_mod_cast card_darts_eq_mul_card_vertex hM
  rw [eulerChar] at hk
  push_cast
  rw [hk]
  linear_combination (-(r : ℤ)) * hV - (s : ℤ) * hF

/-- **`k = (1 − 2/r − 2/s) n + 2`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343),
in the review's form, for a connected regular `{r, s}` map with `r, s ≠ 0`.

**Local fix (E2):** `s` is the number of polygons at each vertex
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem numLogical_eq_of_isRegular [Nonempty D] (hc : M.Connected) {r s : ℕ}
    (hM : M.IsRegular r s) (hr : r ≠ 0) (hs : s ≠ 0) :
    (M.code.toStabCode.numLogical : ℚ) =
      (1 - 2 / r - 2 / s) * Fintype.card M.Edge + 2 := by
  have h := mul_numLogical_of_isRegular hc hM
  have hq : ((r : ℚ) * s * M.code.toStabCode.numLogical) =
      (r * s - 2 * r - 2 * s) * Fintype.card M.Edge + 2 * r * s := by
    exact_mod_cast h
  have hr' : (r : ℚ) ≠ 0 := by exact_mod_cast hr
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs
  field_simp
  linear_combination hq

/-- If no edge has both of its darts in one cycle of `π`, the row of the incidence matrix at a
cycle `x` has as many ones as `x` has darts. -/
theorem hammingNorm_incidence (π : Perm D) (h : ∀ d, ¬SameCycle π d (M.α d)) (x : Orbits π) :
    hammingNorm (M.incidence π x) = (univ.filter fun d => orbit π d = x).card := by
  have hval : ∀ d, M.incidence π x (orbit M.α d) ≠ 0 ↔
      orbit π d = x ∨ orbit π (M.α d) = x := by
    intro d
    rw [incidence_apply_orbit]
    by_cases h1 : orbit π d = x <;> by_cases h2 : orbit π (M.α d) = x
    · exact absurd (orbit_eq_orbit_iff.1 (h1.trans h2.symm)) (h d)
    all_goals simp [h1, h2]
  have himage : (univ.filter fun e => M.incidence π x e ≠ 0) =
      (univ.filter fun d => orbit π d = x).image (orbit M.α) := by
    ext e
    induction e using Quotient.ind with | _ d => ?_
    simp only [mem_filter, mem_univ, true_and, mem_image]
    change M.incidence π x (orbit M.α d) ≠ 0 ↔ _
    rw [hval]
    constructor
    · rintro (h1 | h2)
      · exact ⟨d, h1, rfl⟩
      · exact ⟨M.α d, h2, orbit_eq_orbit_iff.2
          ((sameCycle_iff_of_involution M.α_α).2 (Or.inr (M.α_α d).symm))⟩
    · rintro ⟨d', hd', he⟩
      rcases (sameCycle_iff_of_involution M.α_α).1 (orbit_eq_orbit_iff.1 he) with rfl | rfl
      · exact Or.inl hd'
      · right
        rw [M.α_α]
        exact hd'
  rw [hammingNorm, himage]
  refine Finset.card_image_of_injOn fun d hd d' hd' he => ?_
  replace hd := (Finset.mem_filter.1 (Finset.mem_coe.1 hd)).2
  replace hd' := (Finset.mem_filter.1 (Finset.mem_coe.1 hd')).2
  rcases (sameCycle_iff_of_involution M.α_α).1 (orbit_eq_orbit_iff.1 he) with h' | h'
  · exact h'.symm
  · exact absurd (orbit_eq_orbit_iff.1 (hd.trans (h' ▸ hd').symm)) (h d)

/-- **`Z`-check weight `r`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L344): in a
regular `{r, s}` map in which no edge lies twice on one face, every face check has weight `r`. -/
theorem hammingNorm_faceCheck_of_isRegular {r s : ℕ} (hM : M.IsRegular r s)
    (h : ∀ d, ¬SameCycle M.φ d (M.α d)) (f : M.Face) : hammingNorm (M.faceCheck f) = r := by
  rw [faceCheck, hammingNorm_incidence M.φ h]
  induction f using Quotient.ind with | _ d => exact hM.1 d

/-- **`X`-check weight `s`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L344): in a
regular `{r, s}` map without loops, every vertex check has weight `s`. -/
theorem hammingNorm_starCheck_of_isRegular {r s : ℕ} (hM : M.IsRegular r s)
    (h : ∀ d, ¬SameCycle M.σ d (M.α d)) (v : M.Vertex) : hammingNorm (M.starCheck v) = s := by
  rw [starCheck, hammingNorm_incidence M.σ h]
  induction v using Quotient.ind with | _ d => exact hM.2 d

/-- The torus map `torus1` with one square face and one vertex of degree `4` is regular of type
`{4, 4}`, and the count gives `16 k = 0 · 2 + 32`, so `k = 2`. -/
theorem torus1_isRegular : torus1.IsRegular 4 4 := by
  refine ⟨fun d => ?_, fun d => ?_⟩ <;> revert d <;> decide

end SurfaceCode.CombinatorialMap
