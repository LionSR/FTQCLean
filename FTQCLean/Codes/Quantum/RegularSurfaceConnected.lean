/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.RegularSurfaceLoops

/-!
# Connectedness of a cellulation from the connectivity of its graphs

`SurfaceCode.mul_numLogical_of_regular_incidence` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§3.1.1, L343) takes the connectedness of the surface in homological form: the only vectors
annihilated by the vertex checks and by the face checks are `0` and `1`. This file derives that
form from graph connectivity. For an incidence matrix `N : W → E → ℕ` whose columns sum to `2`
(every edge has two ends, or two sides), let two distinct rows be adjacent when they share a
column with nonzero entries (`SurfaceCode.incidenceGraph`). A column with two distinct nonzero
entries has both equal to `1`, so a vector `a` with `a N = 0` over `𝔽₂` is constant along every
edge of this graph, hence constant if the graph is connected; conversely `1 N = 0` since the
column sums are even. For `N = N₁` the graph is the 1-skeleton of the cellulation; for `N = N₂`
it is the dual graph (faces adjacent across an edge).

## Main definitions

* `SurfaceCode.incidenceGraph N`: rows adjacent when they share a column.

## Main statements

* `SurfaceCode.vecMul_eq_zero_iff_of_connected`: the kernel form of connectedness.
* `SurfaceCode.mul_numLogical_of_regular_incidence_of_connected`: the logical count of a regular
  cellulation, loops allowed, with connectedness of the 1-skeleton and the dual graph in place of
  the homological hypotheses.
-/

open Finset Matrix

namespace SurfaceCode

variable {W E : Type*} [Fintype W]

/-- **The incidence graph of `N`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343): two
distinct rows are adjacent when some column has nonzero entries in both. For the vertex–edge
incidences of a cellulation this is its 1-skeleton (loops dropped); for the face–edge incidences
it is the dual graph. -/
def incidenceGraph (N : W → E → ℕ) : SimpleGraph W :=
  SimpleGraph.fromRel fun u w ↦ ∃ e, N u e ≠ 0 ∧ N w e ≠ 0

/-- A column summing to `2` with nonzero entries at two distinct rows has the entries `1` there
and `0` elsewhere. -/
theorem col_eq_of_sum_eq_two (N : W → E → ℕ) {e : E} (hcol : ∑ v, N v e = 2) {u w : W}
    (huw : u ≠ w) (hu : N u e ≠ 0) (hw : N w e ≠ 0) :
    N u e = 1 ∧ N w e = 1 ∧ ∀ v, v ≠ u → v ≠ w → N v e = 0 := by
  classical
  have hsplit : ∑ v, N v e = N u e + N w e + ∑ v ∈ (univ.erase u).erase w, N v e := by
    rw [← Finset.add_sum_erase _ _ (mem_univ u),
      ← Finset.add_sum_erase _ _ (mem_erase.2 ⟨huw.symm, mem_univ w⟩), add_assoc]
  rw [hcol] at hsplit
  refine ⟨by omega, by omega, fun v hvu hvw ↦ ?_⟩
  have hrest : ∑ v ∈ (univ.erase u).erase w, N v e = 0 := by omega
  exact (Finset.sum_eq_zero_iff.1 hrest) v
    (mem_erase.2 ⟨hvw, mem_erase.2 ⟨hvu, mem_univ v⟩⟩)

omit [Fintype W] in
/-- A function constant along the edges of a connected graph is constant. -/
theorem eq_of_connected {G : SimpleGraph W} (hG : G.Connected) {f : W → F2}
    (hf : ∀ u w, G.Adj u w → f u = f w) (u w : W) : f u = f w := by
  obtain ⟨p⟩ := hG.preconnected u w
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hf _ _ hadj).trans ih

/-- **The kernel form of connectedness** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1,
L343): if the columns of `N` sum to `2` and the incidence graph of `N` is connected, then the
only vectors `a` with `a N = 0` over `𝔽₂` are `0` and `1`. -/
theorem vecMul_eq_zero_iff_of_connected (N : W → E → ℕ)
    (hcol : ∀ e, ∑ v, N v e = 2) (hconn : (incidenceGraph N).Connected) (a : W → F2) :
    a ᵥ* (Matrix.of fun v e ↦ (N v e : F2)) = 0 ↔ a = 0 ∨ a = 1 := by
  constructor
  · intro ha
    have hadj : ∀ u w, (incidenceGraph N).Adj u w → a u = a w := by
      intro u w h
      have key : ∀ u w, u ≠ w → (∃ e, N u e ≠ 0 ∧ N w e ≠ 0) → a u = a w := by
        rintro u w huw ⟨e, hu, hw⟩
        obtain ⟨h1, h2, h0⟩ := col_eq_of_sum_eq_two N (hcol e) huw hu hw
        have he := congrFun ha e
        simp only [vecMul, dotProduct, of_apply, Pi.zero_apply] at he
        rw [Fintype.sum_eq_add u w huw fun v hv ↦ by rw [h0 v hv.1 hv.2]; simp, h1, h2]
          at he
        simp only [Nat.cast_one, mul_one] at he
        have : a u = -a w := eq_neg_of_add_eq_zero_left he
        rw [this, ZMod.neg_eq_self_mod_two]
      rcases h with ⟨huw, h | h⟩
      · exact key u w huw h
      · exact (key w u (Ne.symm huw) h).symm
    obtain ⟨v₀⟩ := hconn.nonempty
    have hconst : ∀ v, a v = a v₀ := fun v ↦ eq_of_connected hconn hadj v v₀
    rcases F2.eq_zero_or_eq_one (a v₀) with h0 | h1
    · exact Or.inl (funext fun v ↦ by rw [hconst v, h0]; rfl)
    · exact Or.inr (funext fun v ↦ by rw [hconst v, h1]; rfl)
  · rintro (rfl | rfl)
    · exact zero_vecMul _
    · funext e
      simp only [vecMul, dotProduct, of_apply, Pi.one_apply, one_mul, Pi.zero_apply]
      rw [← Nat.cast_sum, hcol e]
      rfl

/-- **The logical count of a regular cellulation, loops allowed, from connected graphs**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343), orientable or not: the hypotheses of
`SurfaceCode.mul_numLogical_of_regular_incidence`, with the homological connectedness replaced by
the connectivity of the 1-skeleton (`incidenceGraph N₁`) and of the dual graph
(`incidenceGraph N₂`). Then `rs · k = (rs − 2r − 2s) n + 2rs`.

**Local fix (E2):** "`s` polygons meeting at each edge" is read as `s` polygons at each vertex
(`docs/paper-gaps/breuckmann_eberhardt_errata.tex`). -/
theorem mul_numLogical_of_regular_incidence_of_connected {V E F : Type*} [Fintype V] [Fintype E]
    [Fintype F] (N₁ : V → E → ℕ) (N₂ : F → E → ℕ)
    (h : (Matrix.of fun v e => (N₁ v e : F2)) * (Matrix.of fun f e => (N₂ f e : F2))ᵀ = 0)
    (hV : (incidenceGraph N₁).Connected) (hF : (incidenceGraph N₂).Connected)
    (hcolV : ∀ e, ∑ v, N₁ v e = 2) (hcolF : ∀ e, ∑ f, N₂ f e = 2) {r s : ℕ}
    (hrowF : ∀ f, ∑ e, N₂ f e = r) (hrowV : ∀ v, ∑ e, N₁ v e = s) :
    ((r * s * (CSSCode.ofCheck _ _ h).toStabCode.numLogical : ℕ) : ℤ) =
      (r * s - 2 * r - 2 * s) * Fintype.card E + 2 * r * s := by
  have : Nonempty V := hV.nonempty
  have : Nonempty F := hF.nonempty
  exact mul_numLogical_of_regular_incidence N₁ N₂ h
    (vecMul_eq_zero_iff_of_connected N₁ hcolV hV)
    (vecMul_eq_zero_iff_of_connected N₂ hcolF hF) hcolV hcolF hrowF hrowV

end SurfaceCode
