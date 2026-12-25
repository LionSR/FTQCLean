/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.KunnethSystole

/-!
# Distances of the `D`-dimensional toric codes; the 4D toric code `[[6L⁴, 6, L²]]`

Breuckmann–Eberhardt (arXiv:2103.06309v2, §3.1.1, L334–336): "the 4D toric code … has six
minimal logical classes, which are 2-dimensional tori". The 4D toric code is the CSS code on the
2-cells of the tensor product of four cyclic repetition complexes (`BasedComplex.toric4D`), with
`n = 6L⁴` qubits and `k = 6` logical qubits (`BasedComplex.numLogical_toric4D_css`, from the
Künneth formula `BasedComplex.betti_tensor_eq`). This file proves that its distance is `L²`.

More generally, for the code on the `k`-cells of the `D`-dimensional torus `(ℤ/L)^D`
(`1 ≤ k ≤ D`), the `Z`-distance is `L^k` and the `X`-distance is `L^(D-k)`. Both bounds come
from the product counting argument of `FTQCLean/Stabilizer/KunnethSystole.lean`: a cycle graph
has `L` disjoint edge cocycles in the nontrivial class of `H¹` and `L` disjoint vertex cycles in
the nontrivial class of `H₀`, and the upper bounds are cross products of a vertex with full
cycles (the coordinate `k`-tori) and of full vertex cochains with single edges.

## Main statements

* `BasedComplex.sysGE_toricComplex`, `BasedComplex.cosysGE_toricComplex`: every nontrivial
  `k`-cycle of the `D`-torus has weight at least `L^k`, every nontrivial `k`-cocycle at least
  `L^(D-k)`.
* `BasedComplex.hasSysLE_toricComplex`, `BasedComplex.hasCosysLE_toricComplex`: both bounds are
  attained for `k ≤ D`.
* `BasedComplex.zDistance_toricComplex_css`, `BasedComplex.xDistance_toricComplex_css`.
* `BasedComplex.card_qubits_toric4D_css`, `BasedComplex.distance_toric4D_css`,
  `BasedComplex.toric4D_css_parameters`: the 4D toric code is a `[[6L⁴, 6, L²]]` code.
-/

open Finset Matrix

namespace BasedComplex

/-! ### Single cells -/

/-- A single cell has weight at most one. -/
theorem hammingNorm_single_one_le {ι : Type} [Fintype ι] [DecidableEq ι] (t : ι) :
    hammingNorm (Pi.single t (1 : F2) : ι → F2) ≤ 1 := by
  refine (Finset.card_le_card fun v hv => ?_).trans (Finset.card_singleton t).le
  rw [Finset.mem_filter] at hv
  by_contra hvt
  exact hv.2 (Pi.single_eq_of_ne (Finset.notMem_singleton.1 hvt) 1)

/-- Distinct single cells have disjoint supports. -/
theorem single_one_disjoint {ι : Type} [DecidableEq ι] (t t' : ι) (htt' : t ≠ t') (v : ι)
    (hv : (Pi.single t (1 : F2) : ι → F2) v ≠ 0) : (Pi.single t' (1 : F2) : ι → F2) v = 0 := by
  by_cases hvt : v = t
  · subst hvt
    exact Pi.single_eq_of_ne htt' 1
  · exact absurd (Pi.single_eq_of_ne hvt 1) hv

/-- If `ω` is not orthogonal to the all-ones word, every single cell differs from `ω` by a word
orthogonal to the all-ones word (on `F₂`, `⟨1, ω⟩ = 1 = ⟨1, e_t⟩`). -/
theorem single_one_sub_mem_dual_span {L : ℕ} {ω : Fin L → F2}
    (hω : ω ∉ LinearCode.dual (Submodule.span F2 {fun _ : Fin L => (1 : F2)})) (t : Fin L) :
    Pi.single t 1 - ω ∈ LinearCode.dual (Submodule.span F2 {fun _ : Fin L => (1 : F2)}) := by
  rw [LinearCode.mem_dual] at hω ⊢
  push Not at hω
  obtain ⟨x, hx, hxω⟩ := hω
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
  have h1 : (fun _ : Fin L => (1 : F2)) ⬝ᵥ ω = 1 := by
    rw [smul_dotProduct, smul_eq_mul] at hxω
    exact F2.eq_one_of_ne_zero (right_ne_zero_of_mul hxω)
  intro y hy
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.1 hy
  rw [smul_dotProduct, dotProduct_sub, h1, dotProduct_single, mul_one, sub_self, smul_zero]

/-! ### The cycle graph -/

section Circle

variable (L : ℕ) (hL : 2 ≤ L)

/-- The `1`-cycles of the cycle graph are the multiples of the all-ones word (its repetition
code). -/
theorem cycles_one_circleComplex :
    (circleComplex L hL).cycles 1 = Submodule.span F2 {fun _ : Fin L => (1 : F2)} :=
  ofCheck_ringRepCheck_eq_span L hL

/-- The `0`-cocycles of the cycle graph are the multiples of the all-ones word. -/
theorem cocycles_zero_circleComplex :
    (circleComplex L hL).cocycles 0 = Submodule.span F2 {fun _ : Fin L => (1 : F2)} :=
  (ofCheck_ringRepCheck_transpose_eq L hL).trans (ofCheck_ringRepCheck_eq_span L hL)

/-- Every `1`-cochain of the cycle graph is a cocycle (there are no `2`-cells). -/
theorem mem_cocycles_one_circleComplex (ξ : (circleComplex L hL).Cell 1 → F2) :
    ξ ∈ (circleComplex L hL).cocycles 1 :=
  LinearMap.mem_ker.2 (funext fun e => (show Empty from e).elim)

/-- The all-ones vertex cochain is a `0`-cocycle of the cycle graph. -/
theorem one_mem_cocycles_zero_circleComplex :
    (fun _ : Fin L => (1 : F2)) ∈ (circleComplex L hL).cocycles 0 := by
  have h : (fun _ : Fin L => (1 : F2)) ∈ LinearCode.ofCheck (ringRepCheck L hL)ᵀ := by
    rw [ofCheck_ringRepCheck_transpose_eq, ofCheck_ringRepCheck_eq_span]
    exact Submodule.mem_span_singleton_self _
  exact h

/-- The all-ones edge chain is a `1`-cycle of the cycle graph. -/
theorem one_mem_cycles_one_circleComplex :
    (fun _ : Fin L => (1 : F2)) ∈ (circleComplex L hL).cycles 1 := by
  have h : (fun _ : Fin L => (1 : F2)) ∈ LinearCode.ofCheck (ringRepCheck L hL) := by
    rw [ofCheck_ringRepCheck_eq_span]
    exact Submodule.mem_span_singleton_self _
  exact h

/-- The cycle graph has no `2`-cells. -/
instance isEmpty_cell_circleComplex (q : ℕ) : IsEmpty ((circleComplex L hL).Cell (q + 2)) :=
  inferInstanceAs (IsEmpty Empty)

/-- **The `L` edges of a cycle graph are disjoint cohomologous representatives** of its nontrivial
`1`-cohomology class (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem hasDisjointCoreps_one_circleComplex : (circleComplex L hL).HasDisjointCoreps 1 L := by
  intro ω _ hω
  rw [coboundaries_eq_dual, cycles_one_circleComplex] at hω
  refine ⟨fun t => Pi.single t 1, fun t => ⟨mem_cocycles_one_circleComplex L hL _, ?_⟩,
    single_one_disjoint⟩
  rw [coboundaries_eq_dual, cycles_one_circleComplex]
  exact single_one_sub_mem_dual_span hω t

/-- **The `L` vertices of a cycle graph are disjoint homologous representatives** of its nontrivial
`0`-homology class (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem hasDisjointReps_zero_circleComplex : (circleComplex L hL).HasDisjointReps 0 L := by
  have hB : (circleComplex L hL).boundaries 0 =
      LinearCode.dual (Submodule.span F2 {fun _ : Fin L => (1 : F2)}) := by
    have h := (circleComplex L hL).cocycles_eq_dual 0
    rw [cocycles_zero_circleComplex] at h
    have h' := congrArg LinearCode.dual h
    exact (LinearCode.dual_dual _).symm.trans h'.symm
  intro y _ hy
  rw [hB] at hy
  refine ⟨fun t => Pi.single t 1, fun t => ⟨Submodule.mem_top, ?_⟩, single_one_disjoint⟩
  rw [hB]
  exact single_one_sub_mem_dual_span hy t

/-- A vertex is a nontrivial `0`-cycle of weight one. -/
theorem hasSysLE_zero_circleComplex : (circleComplex L hL).HasSysLE 0 1 := by
  refine ⟨Pi.single (⟨0, by omega⟩ : Fin L) 1, Submodule.mem_top,
    ⟨fun _ => 1, ?_, ?_⟩, hammingNorm_single_one_le _⟩
  · exact one_mem_cocycles_zero_circleComplex L hL
  · change (fun _ : Fin L => (1 : F2)) ⬝ᵥ Pi.single _ 1 ≠ 0
    rw [dotProduct_single, mul_one]
    exact one_ne_zero

/-- The whole cycle is a nontrivial `1`-cycle of weight `L`. -/
theorem hasSysLE_one_circleComplex : (circleComplex L hL).HasSysLE 1 L := by
  refine ⟨fun _ => 1, ?_, ⟨Pi.single (⟨0, by omega⟩ : Fin L) 1,
    mem_cocycles_one_circleComplex L hL _, ?_⟩, ?_⟩
  · exact one_mem_cycles_one_circleComplex L hL
  · change Pi.single _ 1 ⬝ᵥ (fun _ : Fin L => (1 : F2)) ≠ 0
    rw [single_dotProduct, one_mul]
    exact one_ne_zero
  · exact hammingNorm_le_card_fintype.trans (Fintype.card_fin L).le

/-- The all-ones vertex cochain is a nontrivial `0`-cocycle of weight `L`. -/
theorem hasCosysLE_zero_circleComplex : (circleComplex L hL).HasCosysLE 0 L := by
  refine ⟨fun _ => 1, ?_, ⟨Pi.single (⟨0, by omega⟩ : Fin L) 1, Submodule.mem_top, ?_⟩, ?_⟩
  · exact one_mem_cocycles_zero_circleComplex L hL
  · change (fun _ : Fin L => (1 : F2)) ⬝ᵥ Pi.single _ 1 ≠ 0
    rw [dotProduct_single, mul_one]
    exact one_ne_zero
  · exact hammingNorm_le_card_fintype.trans (Fintype.card_fin L).le

/-- An edge is a nontrivial `1`-cocycle of weight one. -/
theorem hasCosysLE_one_circleComplex : (circleComplex L hL).HasCosysLE 1 1 := by
  refine ⟨Pi.single (⟨0, by omega⟩ : Fin L) 1, mem_cocycles_one_circleComplex L hL _,
    ⟨fun _ => 1, ?_, ?_⟩, hammingNorm_single_one_le _⟩
  · exact one_mem_cycles_one_circleComplex L hL
  · change Pi.single _ 1 ⬝ᵥ (fun _ : Fin L => (1 : F2)) ≠ 0
    rw [single_dotProduct, one_mul]
    exact one_ne_zero

end Circle

/-! ### The point -/

/-- The point is a nontrivial `0`-cycle of weight one. -/
theorem hasSysLE_zero_pointComplex : pointComplex.HasSysLE 0 1 :=
  ⟨Pi.single (0 : Fin 1) 1, Submodule.mem_top,
    ⟨Pi.single (0 : Fin 1) 1, LinearMap.mem_ker.2 (funext fun i => (show Fin 0 from i).elim0), by
      change Pi.single (0 : Fin 1) (1 : F2) ⬝ᵥ Pi.single 0 1 ≠ 0
      rw [single_dotProduct, one_mul, Pi.single_eq_same]
      exact one_ne_zero⟩, hammingNorm_single_one_le _⟩

/-- The point is a nontrivial `0`-cocycle of weight one. -/
theorem hasCosysLE_zero_pointComplex : pointComplex.HasCosysLE 0 1 := by
  refine ⟨Pi.single (0 : Fin 1) 1, ?_, ⟨Pi.single (0 : Fin 1) 1, Submodule.mem_top, ?_⟩,
    hammingNorm_single_one_le _⟩
  · exact LinearMap.mem_ker.2 (funext fun i => (show Fin 0 from i).elim0)
  · change Pi.single (0 : Fin 1) (1 : F2) ⬝ᵥ Pi.single 0 1 ≠ 0
    rw [single_dotProduct, one_mul, Pi.single_eq_same]
    exact one_ne_zero

/-! ### The `D`-dimensional torus -/

section Torus

variable (L : ℕ) (hL : 2 ≤ L)

/-- The `D`-torus has no cells of dimension above `D`. -/
theorem isEmpty_cell_toricComplex {D k : ℕ} (hk : D < k) :
    IsEmpty ((toricComplex L hL D).Cell k) :=
  ⟨fun x => absurd (le_of_toricComplex_cell L hL x) (by omega)⟩

/-- `HasSysLE` is monotone in the bound. -/
theorem HasSysLE.mono {C : BasedComplex} {k s s' : ℕ} (h : C.HasSysLE k s) (hs : s ≤ s') :
    C.HasSysLE k s' :=
  let ⟨z, hz, hζ, hzs⟩ := h
  ⟨z, hz, hζ, hzs.trans hs⟩

/-- `HasCosysLE` is monotone in the bound. -/
theorem HasCosysLE.mono {C : BasedComplex} {k s s' : ℕ} (h : C.HasCosysLE k s) (hs : s ≤ s') :
    C.HasCosysLE k s' :=
  let ⟨ξ, hξ, hz, hξs⟩ := h
  ⟨ξ, hξ, hz, hξs.trans hs⟩

/-- **Every nontrivial `k`-cycle of the `D`-torus has weight at least `L^k`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336), by induction on `D` with the
product bound `BasedComplex.sysGE_tensor`. -/
theorem sysGE_toricComplex : ∀ D k, (toricComplex L hL D).SysGE k (L ^ k)
  | 0, 0 => by rw [pow_zero]; exact sysGE_one _ 0
  | 0, k + 1 => by
    have := isEmpty_cell_toricComplex L hL (D := 0) (k := k + 1) (by omega)
    exact sysGE_of_isEmpty _ _
  | D + 1, k => by
    have hL0 : 0 < L := by omega
    change ((toricComplex L hL D).tensor (circleComplex L hL)).SysGE k (L ^ k)
    refine sysGE_tensor fun p q hpq => ?_
    match q, hpq with
    | 0, hpq =>
      obtain rfl : p = k := by omega
      exact ⟨L ^ p, 1, sysGE_toricComplex D p, hasDisjointCoreps_one _ _, by rw [mul_one]⟩
    | 1, hpq =>
      obtain rfl : k = p + 1 := by omega
      exact ⟨L ^ p, L, sysGE_toricComplex D p, hasDisjointCoreps_one_circleComplex L hL,
        by rw [pow_succ]⟩
    | q + 2, _ =>
      exact ⟨L ^ p, L ^ k, sysGE_toricComplex D p, hasDisjointCoreps_of_isEmpty _ _,
        Nat.le_mul_of_pos_left _ (pow_pos hL0 p)⟩

/-- **Every nontrivial `k`-cocycle of the `D`-torus has weight at least `L^(D-k)`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336), by induction on `D` with the
product bound `BasedComplex.cosysGE_tensor`. -/
theorem cosysGE_toricComplex : ∀ D k, (toricComplex L hL D).CosysGE k (L ^ (D - k))
  | 0, k => by rw [Nat.zero_sub, pow_zero]; exact cosysGE_one _ k
  | D + 1, k => by
    have hL0 : 0 < L := by omega
    change ((toricComplex L hL D).tensor (circleComplex L hL)).CosysGE k (L ^ (D + 1 - k))
    refine cosysGE_tensor fun p q hpq => ?_
    match q, hpq with
    | 0, hpq =>
      obtain rfl : p = k := by omega
      refine ⟨L ^ (D - p), L, cosysGE_toricComplex D p, hasDisjointReps_zero_circleComplex L hL,
        ?_⟩
      rw [← pow_succ]
      exact Nat.pow_le_pow_right hL0 (by omega)
    | 1, hpq =>
      obtain rfl : k = p + 1 := by omega
      refine ⟨L ^ (D - p), 1, cosysGE_toricComplex D p, hasDisjointReps_one _ _, ?_⟩
      rw [mul_one]
      exact Nat.pow_le_pow_right hL0 (by omega)
    | q + 2, _ =>
      exact ⟨L ^ (D - p), L ^ (D + 1 - k), cosysGE_toricComplex D p,
        hasDisjointReps_of_isEmpty _ _, Nat.le_mul_of_pos_left _ (pow_pos hL0 _)⟩

/-- **The coordinate `k`-tori**: for `k ≤ D` the `D`-torus has a nontrivial `k`-cycle of weight
`L^k` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem hasSysLE_toricComplex : ∀ D k, k ≤ D → (toricComplex L hL D).HasSysLE k (L ^ k)
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    rw [pow_zero]
    exact hasSysLE_zero_pointComplex
  | D + 1, k, hk => by
    change ((toricComplex L hL D).tensor (circleComplex L hL)).HasSysLE k (L ^ k)
    by_cases hkD : k ≤ D
    · exact ((hasSysLE_toricComplex D k hkD).tensor (hasSysLE_zero_circleComplex L hL)).mono
        (by rw [mul_one])
    · obtain rfl : k = D + 1 := by omega
      exact ((hasSysLE_toricComplex D D le_rfl).tensor (hasSysLE_one_circleComplex L hL)).mono
        (by rw [pow_succ])

/-- **The dual coordinate tori**: for `k ≤ D` the `D`-torus has a nontrivial `k`-cocycle of
weight `L^(D-k)` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem hasCosysLE_toricComplex :
    ∀ D k, k ≤ D → (toricComplex L hL D).HasCosysLE k (L ^ (D - k))
  | 0, k, hk => by
    obtain rfl : k = 0 := by omega
    rw [Nat.sub_zero, pow_zero]
    exact hasCosysLE_zero_pointComplex
  | D + 1, k, hk => by
    change ((toricComplex L hL D).tensor (circleComplex L hL)).HasCosysLE k (L ^ (D + 1 - k))
    by_cases hkD : k ≤ D
    · refine ((hasCosysLE_toricComplex D k hkD).tensor
        (hasCosysLE_zero_circleComplex L hL)).mono ?_
      rw [← pow_succ, show D - k + 1 = D + 1 - k by omega]
    · obtain rfl : k = D + 1 := by omega
      refine ((hasCosysLE_toricComplex D D le_rfl).tensor
        (hasCosysLE_one_circleComplex L hL)).mono ?_
      rw [Nat.sub_self, Nat.sub_self, mul_one]

/-- **The `Z`-distance of the `D`-dimensional toric code on `(i + 1)`-cells is `L^(i+1)`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem zDistance_toricComplex_css {D i : ℕ} (hi : i + 1 ≤ D) :
    ((toricComplex L hL D).css i).zDistance = (L ^ (i + 1) : ℕ) :=
  le_antisymm (zDistance_css_le _ (hasSysLE_toricComplex L hL D (i + 1) hi))
    (le_zDistance_css _ (sysGE_toricComplex L hL D (i + 1)))

/-- **The `X`-distance of the `D`-dimensional toric code on `(i + 1)`-cells is `L^(D-i-1)`**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem xDistance_toricComplex_css {D i : ℕ} (hi : i + 1 ≤ D) :
    ((toricComplex L hL D).css i).xDistance = (L ^ (D - (i + 1)) : ℕ) :=
  le_antisymm (xDistance_css_le _ (hasCosysLE_toricComplex L hL D (i + 1) hi))
    (le_xDistance_css _ (cosysGE_toricComplex L hL D (i + 1)))

/-- The distance of the `D`-dimensional toric code on `(i + 1)`-cells is
`min (L^(i+1)) (L^(D-i-1))` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L334–336). -/
theorem distance_toricComplex_css {D i : ℕ} (hi : i + 1 ≤ D) :
    ((toricComplex L hL D).css i).toStabCode.distance =
      min ((L ^ (D - (i + 1)) : ℕ) : ℕ∞) ((L ^ (i + 1) : ℕ) : ℕ∞) := by
  rw [CSSCode.distance_toStabCode, xDistance_toricComplex_css L hL hi,
    zDistance_toricComplex_css L hL hi]

/-! ### The 4D toric code -/

/-- **The 4D toric code has `6L⁴` qubits** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1,
L334–336): the 2-cells of `(ℤ/L)⁴`. -/
theorem card_qubits_toric4D_css : Fintype.card ((toric4D L hL).Cell 2) = 6 * L ^ 4 :=
  card_cell_toricComplex L hL 4 2

/-- **The 4D toric code has distance `L²`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1,
L334–336): its minimal logical operators are the coordinate 2-tori, of `L²` plaquettes, on both
the `X` and the `Z` side. -/
theorem distance_toric4D_css : ((toric4D L hL).css 1).toStabCode.distance = (L ^ 2 : ℕ) := by
  rw [distance_toricComplex_css L hL (D := 4) (i := 1) (by omega), min_self]

/-- **The 4D toric code is a `[[6L⁴, 6, L²]]` code** (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§3.1.1, L334–336). -/
theorem toric4D_css_parameters :
    Fintype.card ((toric4D L hL).Cell 2) = 6 * L ^ 4 ∧
      ((toric4D L hL).css 1).toStabCode.numLogical = 6 ∧
      ((toric4D L hL).css 1).toStabCode.distance = (L ^ 2 : ℕ) :=
  ⟨card_qubits_toric4D_css L hL, numLogical_toric4D_css L hL, distance_toric4D_css L hL⟩

end Torus

end BasedComplex
