/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.BoundedSurfaceErasure
import FTQCLean.FT.UnionFind.PauliDecoding
import FTQCLean.Stabilizer.HGP

/-!
# Threshold theorems for union-find decoding of surface codes with boundaries

Surface codes with rough and smooth boundaries, perfect syndrome measurement, and local stochastic
Pauli errors and erasures on the qubits.

* `BoundedSurface.Cellulation.surface_unionFind_fail_le`: **every surface code with boundaries**
  (`Cellulation.code R S`: any genus, any holes) with at most `D` edges at every checked vertex and
  around every checked face, and distance at least `d`. The open boundaries may be arbitrarily long.
* `SurfaceCode.planar_unionFind_fail_le`, `SurfaceCode.planar_unionFind_threshold`: **the planar
  code** `[[d² + (d - 1)², 1, d]]` (`surfaceCode m`, `d = m + 1`), without hypotheses on the graph
  or the distance: failure probability at most `(p / p_th) ^ (d / 6)` with `p_th = 66 ^ (-6)`.
* `SurfaceCode.planar_unionFind_mixed_le`, `SurfaceCode.planar_unionFind_errors_threshold`: the
  optimal exponent, `d / 2` for errors without erasures, with a much smaller threshold.
* `SurfaceCode.planar_expected_rounds_le`: at most `6 + 4 log₂ d` rounds of growth in expectation.

Compare Yoshida, Lake and Yamasaki, arXiv:2602.20238, Theorem 1, for the rotated surface code under
circuit-level noise. For circuit-level noise see `FTQCLean/FT/UnionFind/CircuitLevel.lean`.
-/

open Finset Matrix Peeling UnionFind

/-! ### General surface codes with boundaries -/

namespace BoundedSurface.Cellulation

variable {V E F : Type*} [Fintype V] [Fintype E] [Fintype F] [DecidableEq V] [DecidableEq F]
  (K : Cellulation V E F) (R : Finset V) (S : Finset F)

/-- **Exponential suppression for every surface code with boundaries.** Let at most `D ≥ 2` edges
end at every vertex outside the rough boundaries `R` and border every face outside the smooth
boundaries `S`, and let `d ≥ 2` be at most the distance of the code. For local stochastic Pauli
errors and erasures of rate `p ≤ s ^ 6` with `r = 2eΔs < 1`, `Δ = 2 (D - 1)`, union-find decoding
leaves an error that is not a stabilizer with probability at most `2 |E|/(eΔ) · r^d / (1 - r)`. -/
theorem surface_unionFind_fail_le [DecidableEq E] {d D : ℕ} (hd2 : 2 ≤ d) (hD : 2 ≤ D)
    (hd : (d : ℕ∞) ≤ (K.code R S).toStabCode.distance)
    (hDV : ∀ v ∉ R, #(univ.filter fun e => (K.ends e).1 = v ∨ (K.ends e).2 = v) ≤ D)
    (hDF : ∀ f ∉ S, #(univ.filter fun e => (K.sides e).1 = f ∨ (K.sides e).2 = f) ≤ D)
    {w : Finset E → ℝ} {p s : ℝ} (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p)
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) (hps : p ≤ s ^ 6)
    (hr : 2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s < 1) :
    eventProb w (PauliFails K.sides (· ∈ S) K.ends (· ∈ R) (K.code R S).C_X (K.code R S).C_Z) ≤
      2 * ((Fintype.card E : ℝ) / (Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ)) *
        (2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s) ^ d /
        (1 - 2 * Real.exp 1 * ((2 * (D - 1) : ℕ) : ℝ) * s)) := by
  rw [CSSCode.distance_toStabCode] at hd
  have hX := CSSCode.le_zDistance_iff.mp
    (show (d : ℕ∞) ≤ (K.dual.code S R).zDistance from hd.trans (min_le_left _ _))
  have hZ := CSSCode.le_zDistance_iff.mp (hd.trans (min_le_right _ _))
  exact prob_pauliFails_le hd2 hD
    (fun w hw0 h => hX w ((K.dual.mem_C_X_dual_iff_relBd S R w).2 hw0) h)
    (fun w hw0 h => hZ w ((K.mem_C_X_dual_iff_relBd R S w).2 hw0) h) hDF hDV hw hp0 hs0 hs1 hps hr

end BoundedSurface.Cellulation

/-! ### Parity checks that are the vertices of a graph -/

namespace UnionFind

variable {r E : Type*} [Fintype r] [DecidableEq r] [Fintype E]

/-- The graph `ends` has the checks of `H` as its vertices and one open vertex `none`: the check `i`
acts on the edges that end at `some i`. -/
def IsCheckGraph (H : Matrix r E F2) (ends : E → Option r × Option r) : Prop :=
  ∀ i e, H i e = EndpointPairing.mark (ends e).1 (ends e).2 (some i)

variable {H : Matrix r E F2} {ends : E → Option r × Option r}

omit [Fintype r] in
theorem IsCheckGraph.mulVec_eq_zero (h : IsCheckGraph H ends) {z : E → F2}
    (hz : relBd ends (· = none) z = 0) : H *ᵥ z = 0 := by
  funext i
  have h1 := congrFun hz (some i)
  rw [relBd_apply, ite_eq_right (by simp)] at h1
  refine Eq.trans (sum_congr rfl fun e _ => ?_) h1
  change H i e * z e = _
  rw [h i e, mul_comm]

omit [Fintype r] in
theorem IsCheckGraph.card_filter_le (h : IsCheckGraph H ends)
    (hne : ∀ e, (ends e).1 ≠ (ends e).2) {D : ℕ} (hD : H.RowWeightLe D) (v : Option r)
    (hv : ¬ v = none) : #(univ.filter fun e => (ends e).1 = v ∨ (ends e).2 = v) ≤ D := by
  obtain ⟨i, rfl⟩ := Option.ne_none_iff_exists'.1 hv
  refine (card_le_card fun e he => mem_filter.2 ⟨mem_univ _, ?_⟩).trans (hD i)
  change H i e ≠ 0
  rw [h i e, mark_eq_one (hne e) (mem_filter.1 he).2]
  exact one_ne_zero

end UnionFind

/-! ### The planar code -/

namespace SurfaceCode

variable {m : ℕ}

/-- The qubits of the planar code `surfaceCode m`. -/
abbrev PlanarQubit (m : ℕ) : Type := (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)

/-- The graph of the `X`-checks, on which `Z` errors are decoded. The open vertex `none` stands for
the two rough boundaries. -/
def planarEndsZ : PlanarQubit m → Option (Fin m × Fin (m + 1)) × Option (Fin m × Fin (m + 1))
  | .inl (i, j) => (if h : 0 < i.val then some (⟨i - 1, by omega⟩, j) else none,
      if h : i.val < m then some (⟨i, h⟩, j) else none)
  | .inr (i, j) => (some (i, j.castSucc), some (i, j.succ))

/-- The graph of the `Z`-checks, on which `X` errors are decoded. The open vertex `none` stands for
the two smooth boundaries. -/
def planarEndsX : PlanarQubit m → Option (Fin (m + 1) × Fin m) × Option (Fin (m + 1) × Fin m)
  | .inl (i, j) => (if h : 0 < j.val then some (i, ⟨j - 1, by omega⟩) else none,
      if h : j.val < m then some (i, ⟨j, h⟩) else none)
  | .inr (i, j) => (some (i.castSucc, j), some (i.succ, j))

theorem planarEndsZ_ne (hm : 1 ≤ m) (e : PlanarQubit m) :
    (planarEndsZ e).1 ≠ (planarEndsZ e).2 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [planarEndsZ]
  · split_ifs <;> simp [Fin.ext_iff] <;> omega
  · simp [Fin.ext_iff]

theorem planarEndsX_ne (hm : 1 ≤ m) (e : PlanarQubit m) :
    (planarEndsX e).1 ≠ (planarEndsX e).2 := by
  rcases e with ⟨i, j⟩ | ⟨i, j⟩ <;> simp only [planarEndsX]
  · split_ifs <;> simp [Fin.ext_iff] <;> omega
  · simp [Fin.ext_iff]

theorem mark_some_apply {r : Type*} [DecidableEq r] {a b : Option r} (hab : a ≠ b) (i : r) :
    EndpointPairing.mark a b (some i) = if a = some i ∨ b = some i then 1 else 0 := by
  split_ifs with h
  · exact mark_eq_one hab h
  · rw [not_or] at h
    exact mark_eq_zero h.1 h.2

theorem isCheckGraph_planarEndsZ (hm : 1 ≤ m) :
    IsCheckGraph (hgpHX (openRepCheck m) (openRepCheck m)) planarEndsZ := by
  rintro ⟨i, j⟩ e
  rw [mark_some_apply (planarEndsZ_ne hm e)]
  rcases e with ⟨i', j'⟩ | ⟨i', j'⟩
  · rw [hgpHX_apply_inl]
    simp only [planarEndsZ, openRepCheck, of_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    split_ifs <;> simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff,
      false_or, or_false] <;> omega
  · rw [hgpHX_apply_inr]
    simp only [planarEndsZ, openRepCheck, of_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega

theorem isCheckGraph_planarEndsX (hm : 1 ≤ m) :
    IsCheckGraph (hgpHZ (openRepCheck m) (openRepCheck m)) planarEndsX := by
  rintro ⟨i, j⟩ e
  rw [mark_some_apply (planarEndsX_ne hm e)]
  rcases e with ⟨i', j'⟩ | ⟨i', j'⟩
  · rw [hgpHZ_apply_inl]
    simp only [planarEndsX, openRepCheck, of_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    split_ifs <;> simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff,
      false_or, or_false] <;> omega
  · rw [hgpHZ_apply_inr]
    simp only [planarEndsX, openRepCheck, of_apply]
    rw [← ite_and]
    refine if_congr ?_ rfl rfl
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
    omega

/-- A cycle of the graph of the `X`-checks with fewer than `m + 1` edges is a `Z` stabilizer. -/
theorem mem_C_Z_of_relBd (hm : 1 ≤ m) (w : PlanarQubit m → F2)
    (hw0 : relBd planarEndsZ (· = none) w = 0) (hw : #(univ.filter (w · ≠ 0)) < m + 1) :
    w ∈ (surfaceCode m).C_Z := by
  have hd : (surfaceCode m).ZDistGE (m + 1) :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_surfaceCode])
  refine hd w ?_ hw
  change w ∈ (LinearCode.ofGenerator (hgpHX (openRepCheck m) (openRepCheck m))).dual
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact (isCheckGraph_planarEndsZ hm).mulVec_eq_zero hw0

/-- A cycle of the graph of the `Z`-checks with fewer than `m + 1` edges is an `X` stabilizer. -/
theorem mem_C_X_of_relBd (hm : 1 ≤ m) (w : PlanarQubit m → F2)
    (hw0 : relBd planarEndsX (· = none) w = 0) (hw : #(univ.filter (w · ≠ 0)) < m + 1) :
    w ∈ (surfaceCode m).C_X := by
  have hd : (surfaceCode m).XDistGE (m + 1) :=
    CSSCode.le_xDistance_iff.mp (by rw [xDistance_surfaceCode])
  refine hd w ?_ hw
  change w ∈ (LinearCode.ofGenerator (hgpHZ (openRepCheck m) (openRepCheck m))).dual
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  exact (isCheckGraph_planarEndsX hm).mulVec_eq_zero hw0

theorem card_filter_planarEndsZ_le (hm : 1 ≤ m) (v : Option (Fin m × Fin (m + 1)))
    (hv : ¬ v = none) :
    #(univ.filter fun e => (planarEndsZ e).1 = v ∨ (planarEndsZ e).2 = v) ≤ 4 :=
  (isCheckGraph_planarEndsZ hm).card_filter_le (planarEndsZ_ne hm)
    (rowWeightLe_hgpHX_openRepCheck m) v hv

theorem card_filter_planarEndsX_le (hm : 1 ≤ m) (v : Option (Fin (m + 1) × Fin m))
    (hv : ¬ v = none) :
    #(univ.filter fun e => (planarEndsX e).1 = v ∨ (planarEndsX e).2 = v) ≤ 4 :=
  (isCheckGraph_planarEndsX hm).card_filter_le (planarEndsX_ne hm)
    (rowWeightLe_hgpHZ_openRepCheck m) v hv

theorem card_planarQubit_le (m : ℕ) : Fintype.card (PlanarQubit m) ≤ 2 * (m + 1) ^ 2 := by
  rw [card_qubits_surfaceCode]
  have : m ^ 2 ≤ (m + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ m) 2
  omega

/-- The event that the two union-find decoders of the planar code can fail for a Pauli error and an
erasure inside the fault set. -/
abbrev PlanarFails (m : ℕ) : Finset (PlanarQubit m) → Prop :=
  UnionFind.PauliFails planarEndsX (· = none) planarEndsZ (· = none)
    (surfaceCode m).C_X (surfaceCode m).C_Z

/-- **Exponential suppression for union-find decoding of the planar code** of distance
`d = m + 1 ≥ 2`. For local stochastic Pauli errors and erasures of rate `p ≤ (ρ / 33) ^ 6` with
`ρ < 1`, the residual error is not a stabilizer with probability at most
`d² ρ ^ d / (4 (1 - ρ))`. -/
theorem planar_unionFind_fail_le (hm : 1 ≤ m) {w : Finset (PlanarQubit m) → ℝ} {p ρ : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1)
    (hp : p ≤ (ρ / 33) ^ 6) :
    eventProb w (PlanarFails m) ≤ ((m + 1 : ℕ) : ℝ) ^ 2 / 4 * ρ ^ (m + 1) / (1 - ρ) := by
  refine (prob_pauliFails_le_of_degree_four (by omega) (mem_C_X_of_relBd hm)
    (mem_C_Z_of_relBd hm) (card_filter_planarEndsX_le hm) (card_filter_planarEndsZ_le hm) hw hp0
    hρ0 hρ1 hp).trans ?_
  have h : (Fintype.card (PlanarQubit m) : ℝ) ≤ 2 * ((m + 1 : ℕ) : ℝ) ^ 2 := by
    exact_mod_cast card_planarQubit_le m
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    (by linarith)

/-- **The threshold theorem for union-find decoding of the planar code** of distance
`d = m + 1 ≥ 2`: for local stochastic Pauli errors and erasures of rate `p < p_th = 66 ^ (-6)`, the
residual error is not a stabilizer with probability at most `(p / p_th) ^ (d / 6)`. -/
theorem planar_unionFind_threshold (hm : 1 ≤ m) {w : Finset (PlanarQubit m) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / 66 ^ 6) :
    eventProb w (PlanarFails m) ≤ (p / (1 / 66 ^ 6)) ^ (((m + 1 : ℕ) : ℝ) / 6) :=
  prob_pauliFails_le_rpow (by omega) (mem_C_X_of_relBd hm) (mem_C_Z_of_relBd hm)
    (card_filter_planarEndsX_le hm) (card_filter_planarEndsZ_le hm) (card_planarQubit_le m) hw hp0
    hp

/-- **The optimal exponent for union-find decoding of the planar code**: for local stochastic
erasures of rate `pₑ ≤ y` and Pauli errors of rate `p ≤ y²` with `2 · 131^10 · y ≤ 1`, the residual
error is not a stabilizer with probability at most `(2 · 131^10 · y) ^ d`. -/
theorem planar_unionFind_mixed_le (hm : 1 ≤ m)
    {w : Finset (PlanarQubit m ⊕ PlanarQubit m) → ℝ} {pₑ p y : ℝ}
    (hw : IsLocalStochastic w (Sum.elim (fun _ => pₑ) fun _ => p)) (hpₑ0 : 0 ≤ pₑ) (hp0 : 0 ≤ p)
    (hy0 : 0 ≤ y) (hpₑ : pₑ ≤ y) (hp : p ≤ y ^ 2) (hy : 2 * 131 ^ 10 * y ≤ 1) :
    eventProb w (PauliFailsMixed planarEndsX (· = none) planarEndsZ (· = none)
      (surfaceCode m).C_X (surfaceCode m).C_Z) ≤
      (2 * 131 ^ 10 * y) ^ (m + 1 : ℕ) :=
  prob_pauliFailsMixed_le (by omega) (mem_C_X_of_relBd hm) (mem_C_Z_of_relBd hm)
    (card_filter_planarEndsX_le hm) (card_filter_planarEndsZ_le hm) (card_planarQubit_le m)
    hw hpₑ0 hp0 hy0 hpₑ hp hy

/-- **The threshold theorem with exponent `d / 2` for the planar code**: for local stochastic
Pauli errors of rate `p < p_th = 1 / (4 · 131 ^ 20)` without erasures, the residual error is not a
stabilizer with probability at most `(p / p_th) ^ (d / 2)`. -/
theorem planar_unionFind_errors_threshold (hm : 1 ≤ m) {w : Finset (PlanarQubit m) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p < 1 / (4 * 131 ^ 20)) :
    eventProb w (PauliFailsErrors planarEndsX (· = none) planarEndsZ (· = none)
      (surfaceCode m).C_X (surfaceCode m).C_Z) ≤
      (p / (1 / (4 * 131 ^ 20))) ^ (((m + 1 : ℕ) : ℝ) / 2) :=
  prob_pauliFailsErrors_le_rpow (by omega) (mem_C_X_of_relBd hm) (mem_C_Z_of_relBd hm)
    (card_filter_planarEndsX_le hm) (card_filter_planarEndsZ_le hm) (card_planarQubit_le m)
    hw hp0 hp

/-- **The expected number of rounds of growth on the planar code** is at most `6 + 4 log₂ d`, for
the decoding of `Z` errors (first part) and of `X` errors (second part), with local stochastic Pauli
errors and erasures of rate `p ≤ 66 ^ (-3)`. -/
theorem planar_expected_rounds_le (hm : 1 ≤ m) {w : Finset (PlanarQubit m) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 66 ^ 3)
    {z : Finset (PlanarQubit m) → PlanarQubit m → F2} (hz : ∀ Φ e, z Φ e ≠ 0 → e ∈ Φ)
    {ε : Finset (PlanarQubit m) → Finset (PlanarQubit m)} (hε : ∀ Φ, ε Φ ⊆ Φ) :
    ∑ Φ, w Φ * rounds planarEndsZ (· = none) (z Φ) (ε Φ) ≤
        6 + 4 * Real.logb 2 ((m + 1 : ℕ) : ℝ) ∧
      ∑ Φ, w Φ * rounds planarEndsX (· = none) (z Φ) (ε Φ) ≤
        6 + 4 * Real.logb 2 ((m + 1 : ℕ) : ℝ) :=
  ⟨expected_rounds_le_of_degree_four (by omega) (card_filter_planarEndsZ_le hm)
    (card_planarQubit_le m) hw hp0 hp hz hε,
    expected_rounds_le_of_degree_four (by omega) (card_filter_planarEndsX_le hm)
    (card_planarQubit_le m) hw hp0 hp hz hε⟩

end SurfaceCode
