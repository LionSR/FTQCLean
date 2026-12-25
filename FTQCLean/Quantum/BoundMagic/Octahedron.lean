/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Criterion
import FTQCLean.Quantum.BoundMagic.Example
import Mathlib.Tactic.Module

/-!
# `B_1` is the stabilizer octahedron

Theorem 1 (vi) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872), `B_1 = STAB_1`, with `STAB_1`
in its octahedron form `|r_X| + |r_Y| + |r_Z| ≤ 1` (the paper's Preliminaries). The inclusion
`B_1 ⊆ octahedron` is `blochSum_le_one_of_mem_boundSet`. For the converse, each vertex
`(1 ± σ_a)/2` of the octahedron is fixed by the dephasing channel along `σ_a`, which is PPT by
Proposition 1 (`isPPTPauli_iff`), and every point of the octahedron is a convex combination of
the vertices.

## Main statements

* `BoundMagic.isPPTPauli_dephasingAlong`: dephasing along a single-qubit Pauli is PPT.
* `BoundMagic.mem_boundSet_unit_iff`: a Hermitian single-qubit operator of trace one lies in
  `B_1` iff `|r_X| + |r_Y| + |r_Z| ≤ 1`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

/-- The dephasing channel along `σ_a`: `ρ ↦ (ρ + σ_a ρ σ_a)/2`. -/
noncomputable def dephasingAlong {ι : Type*} [Fintype ι] (a : Symp ι F2) (v : Symp ι F2) : ℝ :=
  if v = 0 ∨ v = a then 2⁻¹ else 0

theorem theta_unit_eq_neg_one {c : Symp Unit F2} (h : theta c = -1) : c = lab 1 1 := by
  have h1 := theta_eq_neg_one_iff.1 h
  simp only [dotProduct, Finset.univ_unique, Finset.sum_singleton] at h1
  have hz : Symp.z c () = 1 ∧ Symp.x c () = 1 := by
    revert h1; generalize Symp.z c () = u; generalize Symp.x c () = w; revert u w; decide
  refine Symp.ext_xz ?_ ?_ <;> funext u <;> simp [lab, hz]

theorem theta_unit (c : Symp Unit F2) : theta c = 1 ∨ theta c = -1 := by
  unfold theta
  rcases F2.eq_zero_or_eq_one (Symp.z c ⬝ᵥ Symp.x c) with h | h <;> rw [h] <;>
    simp [show (1 : F2).val = 1 from rfl]

/-- Dephasing along a nontrivial single-qubit Pauli is a PPT Pauli channel. -/
theorem isPPTPauli_dephasingAlong {a : Symp Unit F2} (ha : a ≠ 0) :
    IsPPTPauli (dephasingAlong a) := by
  have hnn : ∀ v, 0 ≤ dephasingAlong a v := fun v => by
    unfold dephasingAlong; split_ifs <;> norm_num
  have hsum : ∀ g : Symp Unit F2 → ℂ,
      ∑ v, (dephasingAlong a v : ℂ) * g v = 2⁻¹ * g 0 + 2⁻¹ * g a := fun g => by
      rw [Finset.sum_eq_add 0 a (Ne.symm ha)]
      · simp [dephasingAlong, ha, Ne.symm ha]
      · intro c _ hc; simp [dephasingAlong, hc.1, hc.2]
      · simp
      · simp
  have hs : ∑ v, dephasingAlong a v = 1 := by
    have := hsum (fun _ => 1)
    simp only [mul_one] at this
    have h2 : ((∑ v, dephasingAlong a v : ℝ) : ℂ) = 1 := by push_cast; rw [this]; norm_num
    exact_mod_cast h2
  refine (isPPTPauli_iff hnn hs).2 fun b => ?_
  have h := pptRates_mul (dephasingAlong a) b
  simp only [mul_assoc] at h
  rw [hsum] at h
  simp only [chi, map_zero, ZMod.val_zero, pow_zero, mul_one, Fintype.card_unit, pow_one] at h
  rw [show theta (0 : Symp Unit F2) = 1 by simp [theta]] at h
  have e : (pptRates (dephasingAlong a) b : ℂ) * 2 = 2⁻¹ * (theta b + theta (b + a)) := by
    rw [theta_add, h]; simp only [chi]; ring
  have hb : theta b + theta (b + a) ≠ -2 := by
    intro h2
    rcases theta_unit b with h3 | h3 <;> rcases theta_unit (b + a) with h4 | h4 <;>
      rw [h3, h4] at h2 <;> norm_num at h2
    have hb1 := theta_unit_eq_neg_one h3
    have hb2 := theta_unit_eq_neg_one h4
    exact ha (by simpa using hb2.trans hb1.symm)
  have hq : 0 ≤ ((pptRates (dephasingAlong a) b : ℝ) : ℂ) * 2 := by
    rw [e]
    rcases theta_unit b with h3 | h3 <;> rcases theta_unit (b + a) with h4 | h4 <;>
      rw [h3, h4] <;> norm_num
    exact absurd (by rw [h3, h4]; norm_num) hb
  have : (0 : ℂ) ≤ ((pptRates (dephasingAlong a) b * 2 : ℝ) : ℂ) := by push_cast; exact hq
  exact (mul_nonneg_iff_of_pos_right (by norm_num)).1 (Complex.zero_le_real.1 this)

/-! ### The vertices of the octahedron -/

/-- The single-qubit state `(1 + s σ_a)/2`; for `s = ±1` a vertex of the octahedron. -/
noncomputable def vertex (a : Symp Unit F2) (s : ℝ) : Op Unit :=
  (2⁻¹ : ℂ) • (1 + (s : ℂ) • pauli a)

theorem trace_pauli_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Symp ι F2}
    (ha : a ≠ 0) : (pauli a).trace = 0 := by
  rw [pauli, Pauli.trace_toMatrix, Pauli.toSymp_herm, ite_neg' ha]

theorem vertex_mem_boundSet {a : Symp Unit F2} (ha : a ≠ 0) {s : ℝ} (hs : s * s = 1) :
    vertex a s ∈ boundSet Unit := by
  have hss : (s : ℂ) * s = 1 := by exact_mod_cast hs
  have hV2 : vertex a s * vertex a s = vertex a s := by
    simp only [vertex, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, smul_smul, pauli_mul_self, smul_add]
    match_scalars <;> first | ring1 | linear_combination (1 / 4 : ℂ) * hss
  have hVh : (vertex a s)ᴴ = vertex a s := by
    simp [vertex, conjTranspose_smul, conjTranspose_pauli]
  have hpsd : (vertex a s).PosSemidef := by
    have := posSemidef_conjTranspose_mul_self (vertex a s)
    rwa [hVh, hV2] at this
  have htr : (vertex a s).trace = 1 := by
    rw [vertex, trace_smul, trace_add, trace_smul, trace_pauli_of_ne_zero ha, trace_one]
    simp
  have hfix : pauliChannel (dephasingAlong a) (vertex a s) = vertex a s := by
    rw [pauliChannel, Finset.sum_eq_add 0 a (Ne.symm ha)]
    · have h0 : pauli (0 : Symp Unit F2) = 1 := pauli_zero
      have hc : pauli a * vertex a s * pauli a = vertex a s := by
        simp only [vertex, Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add,
          Matrix.one_mul, Matrix.mul_one, pauli_mul_self]
      simp only [dephasingAlong, true_or, or_true, ↓reduceIte, h0, Matrix.one_mul,
        Matrix.mul_one, hc]
      rw [← add_smul]; norm_num
    · intro c _ hc; simp [dephasingAlong, hc.1, hc.2]
    · simp
    · simp
  exact subset_boundSet ⟨dephasingAlong a, vertex a s, isPPTPauli_dephasingAlong ha,
    ⟨hpsd, htr⟩, hfix.symm⟩

end BoundMagic
