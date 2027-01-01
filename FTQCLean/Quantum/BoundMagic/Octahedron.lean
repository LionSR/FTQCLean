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
* `BoundMagic.mem_boundSet_of_blochSum_le`: the octahedron is contained in `B_1`.
* `BoundMagic.mem_boundSet_unit_iff`: `B_1` is the octahedron: a single-qubit operator lies in
  `B_1` iff it is Hermitian of trace one with `|r_X| + |r_Y| + |r_Z| ≤ 1`.
* `BoundMagic.isState_of_mem_boundSet`: elements of `B_n` are states.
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
noncomputable def vertex (a : Symp Unit F2) (s : ℝ) : QubitOp Unit :=
  (2⁻¹ : ℂ) • (1 + (s : ℂ) • pauli a)

theorem trace_pauli_of_ne_zero {ι : Type*} [Fintype ι] [DecidableEq ι] {a : Symp ι F2}
    (ha : a ≠ 0) : (pauli a).trace = 0 := by
  rw [pauli, Pauli.trace_toMatrix, Pauli.toSymp_herm, ite_eq_right ha]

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

theorem lab_zero : lab 0 0 = 0 := by
  funext x; cases x <;> rfl

theorem lab_ne_zero_X : lab 1 0 ≠ 0 := fun h => by
  have := congrFun h (Sum.inl ()); exact absurd this (by decide)

theorem lab_ne_zero_Y : lab 1 1 ≠ 0 := fun h => by
  have := congrFun h (Sum.inl ()); exact absurd this (by decide)

theorem lab_ne_zero_Z : lab 0 1 ≠ 0 := fun h => by
  have := congrFun h (Sum.inr ()); exact absurd this (by decide)

/-- `|r| (1 + sgn(r) σ_a)/2 = |r|/2 + (r/2) σ_a`. -/
theorem abs_smul_vertex (a : Symp Unit F2) (r : ℝ) :
    ((|r| : ℝ) : ℂ) • vertex a (if 0 ≤ r then 1 else -1) =
      ((|r| / 2 : ℝ) : ℂ) • 1 + ((r / 2 : ℝ) : ℂ) • pauli a := by
  by_cases h : 0 ≤ r
  · rw [ite_eq_left h, abs_of_nonneg h, vertex]
    push_cast; module
  · rw [ite_eq_right h, abs_of_neg (lt_of_not_ge h), vertex]
    push_cast; module

/-- The Pauli expansion of a Hermitian single-qubit operator of trace one:
`ρ = (1 + r_X σ_X + r_Y σ_Y + r_Z σ_Z)/2`. -/
theorem eq_bloch_expansion {ρ : QubitOp Unit} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1) :
    ρ = (2⁻¹ : ℂ) • 1 + ((blochCoord (lab 0 1) ρ / 2 : ℝ) : ℂ) • pauli (lab 0 1) +
      (((blochCoord (lab 1 0) ρ / 2 : ℝ) : ℂ) • pauli (lab 1 0) +
        ((blochCoord (lab 1 1) ρ / 2 : ℝ) : ℂ) • pauli (lab 1 1)) := by
  have hreal : ∀ a, (pauli a * ρ).trace = (blochCoord a ρ : ℂ) := fun a => by
    have h : star ((pauli a * ρ).trace) = (pauli a * ρ).trace := by
      rw [← trace_conjTranspose, conjTranspose_mul, hρ.eq, conjTranspose_pauli,
        Matrix.trace_mul_comm]
    exact (Complex.conj_eq_iff_re.1 h).symm
  conv_lhs => rw [Pauli.eq_sum_trace_smul_toMatrix_herm ρ]
  change ∑ v : Symp Unit F2, (((2 : ℂ) ^ Fintype.card Unit)⁻¹ * (pauli v * ρ).trace) • pauli v = _
  rw [sum_symp_unit, lab_zero, pauli_zero, Matrix.one_mul, htr, hreal, hreal, hreal]
  simp only [Fintype.card_unit, pow_one]
  push_cast
  module

/-- Every point of the octahedron is a convex combination of its six vertices: it lies in any
convex set of trace-one operators that contains the vertices `(1 ± σ_a)/2`. -/
theorem mem_of_blochSum_le {S : Set (QubitOp Unit)} (hSc : Convex ℝ S)
    (hS1 : ∀ X ∈ S, X.trace = 1)
    (hV : ∀ a : Symp Unit F2, a ≠ 0 → ∀ s : ℝ, s * s = 1 → vertex a s ∈ S)
    {ρ : QubitOp Unit} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hb : blochSum ρ ≤ 1) : ρ ∈ S := by
  set rX := blochCoord (lab 1 0) ρ
  set rY := blochCoord (lab 1 1) ρ
  set rZ := blochCoord (lab 0 1) ρ
  have hS : 0 ≤ (1 - (|rX| + |rY| + |rZ|)) / 2 := by unfold blochSum at hb; linarith
  have hsgn : ∀ r : ℝ, (if 0 ≤ r then (1 : ℝ) else -1) * (if 0 ≤ r then 1 else -1) = 1 :=
    fun r => by split_ifs <;> norm_num
  have hin : ∀ {X : QubitOp Unit}, X ∈ S → IsInCone S X :=
    fun hX => ⟨1, zero_le_one, _, hX, by simp⟩
  have cX := (hin (hV _ lab_ne_zero_X _ (hsgn rX))).smul (abs_nonneg rX)
  have cY := (hin (hV _ lab_ne_zero_Y _ (hsgn rY))).smul (abs_nonneg rY)
  have cZ := (hin (hV _ lab_ne_zero_Z _ (hsgn rZ))).smul (abs_nonneg rZ)
  have cP := (hin (hV _ lab_ne_zero_Z _ (by norm_num : (1 : ℝ) * 1 = 1))).smul hS
  have cM := (hin (hV _ lab_ne_zero_Z _ (by norm_num : (-1 : ℝ) * -1 = 1))).smul hS
  have hsum := (((cX.add hSc cY).add hSc cZ).add hSc
    cP).add hSc cM
  rw [abs_smul_vertex, abs_smul_vertex, abs_smul_vertex] at hsum
  have e : ((|rX| / 2 : ℝ) : ℂ) • (1 : QubitOp Unit) + ((rX / 2 : ℝ) : ℂ) • pauli (lab 1 0) +
      (((|rY| / 2 : ℝ) : ℂ) • 1 + ((rY / 2 : ℝ) : ℂ) • pauli (lab 1 1)) +
      (((|rZ| / 2 : ℝ) : ℂ) • 1 + ((rZ / 2 : ℝ) : ℂ) • pauli (lab 0 1)) +
      (((1 - (|rX| + |rY| + |rZ|)) / 2 : ℝ) : ℂ) • vertex (lab 0 1) 1 +
      (((1 - (|rX| + |rY| + |rZ|)) / 2 : ℝ) : ℂ) • vertex (lab 0 1) (-1) = ρ := by
    conv_rhs => rw [eq_bloch_expansion hρ htr]
    simp only [vertex]
    push_cast
    module
  rw [e] at hsum
  obtain ⟨c, _, σ, hσ, he⟩ := hsum
  have hc : (c : ℂ) = 1 := by
    have := congrArg Matrix.trace he
    rwa [htr, trace_smul, hS1 σ hσ, smul_eq_mul, mul_one, eq_comm] at this
  rw [he, hc, one_smul]
  exact hσ

/-- **Theorem 1 (vi)** of arXiv:2611.34872, `STAB_1 ⊆ B_1` in octahedron form: every Hermitian
single-qubit operator of trace one with `|r_X| + |r_Y| + |r_Z| ≤ 1` lies in `B_1`. -/
theorem mem_boundSet_of_blochSum_le {ρ : QubitOp Unit} (hρ : ρ.IsHermitian) (htr : ρ.trace = 1)
    (hb : blochSum ρ ≤ 1) : ρ ∈ boundSet Unit :=
  mem_of_blochSum_le convex_boundSet (fun _ h => trace_of_mem_boundSet h)
    (fun _ ha _ hs => vertex_mem_boundSet ha hs) hρ htr hb

/-- Every element of `B_n` is a state. -/
theorem isState_of_mem_boundSet {ι : Type*} [Fintype ι] [DecidableEq ι] {ρ : QubitOp ι}
    (hρ : ρ ∈ boundSet ι) : IsState ρ := by
  have hc : Convex ℝ {X : QubitOp ι | IsState X} := by
    intro X hX Y hY a b ha hb hab
    refine ⟨?_, ?_⟩
    · rw [← Complex.coe_smul, ← Complex.coe_smul]
      exact (hX.1.smul (by exact_mod_cast ha)).add (hY.1.smul (by exact_mod_cast hb))
    · rw [trace_add, trace_smul, trace_smul, hX.2, hY.2, Complex.real_smul, Complex.real_smul,
        mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]
  refine convexHull_min ?_ hc hρ
  rintro _ ⟨p, ω, hp, hω, rfl⟩
  refine ⟨?_, ?_⟩
  · refine Matrix.posSemidef_sum _ fun v _ => ?_
    have := hω.1.mul_mul_conjTranspose_same (pauli v)
    rw [conjTranspose_pauli] at this
    exact this.smul (by exact_mod_cast hp.nonneg v)
  · rw [trace_pauliChannel, hp.sum_eq_one, hω.2]; simp

/-- **Theorem 1 (vi)** of arXiv:2611.34872, `B_1 = STAB_1`, with `STAB_1` in its octahedron
form: a single-qubit operator lies in `B_1` iff it is Hermitian of trace one with
`|r_X| + |r_Y| + |r_Z| ≤ 1`. -/
theorem mem_boundSet_unit_iff {ρ : QubitOp Unit} :
    ρ ∈ boundSet Unit ↔ ρ.IsHermitian ∧ ρ.trace = 1 ∧ blochSum ρ ≤ 1 :=
  ⟨fun h => ⟨(isState_of_mem_boundSet h).1.1, trace_of_mem_boundSet h,
    blochSum_le_one_of_mem_boundSet h⟩,
    fun ⟨h1, h2, h3⟩ => mem_boundSet_of_blochSum_le h1 h2 h3⟩

end BoundMagic
