/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universality
import FTQCLean.FT.GateTeleportation
import FTQCLean.Clifford.Matrix.Generation
import Mathlib.Algebra.Quaternion

/-!
# Universality of the Clifford group plus any non-Clifford single-qubit gate

Gottesman's Theorem 6.9 states that any group of gates `G ⊆ SU(2^n)` with `Ĉ_n ⊊ G` is dense
in `SU(2^n)`; the book defers the proof. `FTQCLean.FT.Universality` proves density only for the
specific gate set `Clifford + T`. Here we prove the theorem for one qubit in full, and for `n`
qubits whenever the extra gate is a single-qubit gate (on any qubit):

1. **Quaternion model.** Unit quaternions `ℍ[ℝ]` are identified with `SU(2)` via `quatMat`
   (matching `su2OfAxis`), and `MemQ K q` says that `q` is represented in a subgroup `K`. The
   single-qubit determinant-one Clifford group is `cliffordSU2 = ⟨su2H, su2S⟩` (the binary
   octahedral group); we exhibit its `48` elements `±1, ±i, …, (±1 ± i)/√2, …, (±1 ± i ± j ± k)/2`.

2. **Covering radius.** Every unit quaternion `q` has squared inner product at least `18/25`
   with some element `o ∈ Ĉ₁` (`exists_memQ_cover`; the optimal constant is
   `(3 + 2√2)/8 ≈ 0.7286`). This is a real inequality in four variables (`cover_ineq`), proved by
   reducing to the case where the two largest coordinates are known and splitting once more.

3. **Descent.** If `K ⊇ Ĉ₁` contains `a ≠ ±1` with `s = 1 - a.re² ≤ 7/25`, then `K` contains
   `b ≠ ±1` with `1 - b.re² ≤ (224/225) s` (`descent`). After conjugating the dominant coordinate
   of the rotation axis to `z`, `b` is the group commutator of `a` with its conjugate by a quarter
   turn around `z` (`Re[a, w] = 1 - 2|v × v'|²`, with `|v × v'|² ≤ 8 s²/9`); if the axis is
   exactly a coordinate axis, `b` is either the commutator with a quarter-turn conjugate around
   `x` or the product of `a` with a quarter turn around `z`.

4. **One-parameter subgroups.** A closed subgroup of `SU(2)` with elements `≠ ±1` arbitrarily
   close to `±1` contains a whole one-parameter rotation subgroup (`exists_circle_of_small`;
   the `SU(2)` case of Cartan's closed-subgroup theorem, via a convergent subsequence of axes and
   powers `b_n ^ ⌊t / α_n⌋`). With a quarter turn of `Ĉ₁` around the least aligned coordinate
   axis this gives two axes with `2 (u · u')² - 1 < 0`, and `su2_eq_top_of_two_axes` concludes.

5. **Many qubits.** Via `Qubit.onSite`, conjugation by swaps, a phase-extension of the closure,
   and the density of `Clifford + T` (`cliffordT_dense_specialUnitaryGroup`), a subgroup of
   `SU(2^n)` containing `Ĉ_n` and one single-qubit non-Clifford gate is dense; likewise in
   `U(2^n)` for subgroups containing the Clifford group (with its phases).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 6.5, Theorem 6.9. The descent argument is the classical commutator argument
(Jordan, Bieberbach) specialised to the binary octahedral group.

## Main definitions

* `Universality.quatMat`, `Universality.MemQ`: quaternions as `SU(2)` matrices.
* `Universality.cliffordSU2`: the single-qubit determinant-one Clifford group `Ĉ₁ = ⟨H, S⟩`.
* `Universality.phaseExt`: the phase extension of a subgroup of `SU(2^n)` inside `U(2^n)`.

## Main statements

* `Universality.exists_memQ_cover`: the covering radius of `Ĉ₁` in `SU(2)`.
* `Universality.descent`, `Universality.exists_small`: the commutator descent.
* `Universality.exists_circle_of_small`: small elements give a one-parameter subgroup.
* `Universality.topologicalClosure_eq_top_of_cliffordSU2_le`,
  `Universality.dense_of_cliffordSU2_lt`: **Theorem 6.9 for one qubit**: every subgroup of
  `SU(2)` strictly containing `Ĉ₁` is dense.
* `Universality.dense_closure_insert_of_not_mem`: `⟨H, S, W⟩` is dense for every `W ∉ Ĉ₁`.
* `Universality.dense_of_clifford_le_of_onSite`,
  `Universality.dense_of_clifford_le_of_onSite_not_mem_clifford`: **Theorem 6.9 for `n` qubits
  with a single-qubit extra gate**, in `SU(2^n)`.
* `Universality.dense_unitary_of_clifford_le_of_onSite`,
  `Universality.dense_closure_gateSet_insert_onSite`: the same in `U(2^n)`, and for the explicit
  gate set `{H, S, CNOT, phases, V}`.
* `Universality.su2TSU_not_mem_cliffordSU2`, `Universality.dense_closure_cliffordSU2_T`:
  consistency with the `Clifford + T` case.

The theorem for an arbitrary extra gate is in `FTQCLean.FT.UniversalityInfinite` (for `U(2^n)`) and
`FTQCLean.Clifford.Matrix.Universality` (for `SU(2^n)`); its proof uses the case of this file.
-/

open Matrix Filter Topology Quaternion
open scoped Matrix ComplexConjugate

namespace Universality

/-! ### Real quaternions as `SU(2)` matrices -/

section Quat

/-- The `2 × 2` complex matrix of a real quaternion `q = c + x i + y j + z k`, namely
`c I - i (x X + y Y + z Z)`. -/
def quatMat (q : ℍ[ℝ]) : Matrix F2 F2 ℂ :=
  su2OfAxis q.re q.imI q.imJ q.imK

theorem quatMat_mul (p q : ℍ[ℝ]) : quatMat (p * q) = quatMat p * quatMat q := by
  rw [quatMat, quatMat, quatMat, su2OfAxis_mul]
  congr 1 <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul,
      Quaternion.imK_mul] <;> ring

theorem quatMat_star (q : ℍ[ℝ]) : quatMat (star q) = (quatMat q)ᴴ := by
  rw [quatMat, quatMat, su2OfAxis_conjTranspose]
  simp

theorem quatMat_one : quatMat 1 = 1 := by
  simpa [quatMat] using su2OfAxis_one

theorem quatMat_mem_iff (q : ℍ[ℝ]) :
    quatMat q ∈ Matrix.specialUnitaryGroup F2 ℂ ↔ normSq q = 1 := by
  rw [quatMat, su2OfAxis_mem_specialUnitaryGroup_iff, Quaternion.normSq_def']

/-- Every element of `SU(2)` is the matrix of a unit quaternion. -/
theorem exists_quatMat (W : Matrix.specialUnitaryGroup F2 ℂ) :
    ∃ q : ℍ[ℝ], normSq q = 1 ∧ (W : Matrix F2 F2 ℂ) = quatMat q := by
  obtain ⟨c, x, y, z, hn, hW⟩ := exists_su2OfAxis_of_mem_specialUnitaryGroup W.property
  refine ⟨⟨c, x, y, z⟩, ?_, hW⟩
  rw [Quaternion.normSq_def']
  exact hn

theorem quatMat_injective : Function.Injective quatMat := by
  intro p q h
  obtain ⟨h1, h2, h3, h4⟩ := su2OfAxis_injective h
  exact Quaternion.ext _ _ h1 h2 h3 h4

/-- The quaternion `q` is represented in the subgroup `K` of `SU(2)`. -/
def MemQ (K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)) (q : ℍ[ℝ]) : Prop :=
  ∃ W ∈ K, (W : Matrix F2 F2 ℂ) = quatMat q

variable {K L : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)} {p q : ℍ[ℝ]}

theorem MemQ.mul (hp : MemQ K p) (hq : MemQ K q) : MemQ K (p * q) := by
  obtain ⟨W, hW, hWe⟩ := hp
  obtain ⟨V, hV, hVe⟩ := hq
  exact ⟨W * V, K.mul_mem hW hV, by rw [quatMat_mul, ← hWe, ← hVe]; rfl⟩

theorem MemQ.starQ (hq : MemQ K q) : MemQ K (star q) := by
  obtain ⟨W, hW, hWe⟩ := hq
  exact ⟨W⁻¹, K.inv_mem hW, by rw [quatMat_star, ← hWe]; rfl⟩

theorem MemQ.one : MemQ K 1 := ⟨1, K.one_mem, quatMat_one.symm⟩

theorem MemQ.congr (hq : MemQ K q) (h : q = p) : MemQ K p := h ▸ hq

theorem MemQ.mono (hq : MemQ K q) (h : K ≤ L) : MemQ L q := by
  obtain ⟨W, hW, hWe⟩ := hq
  exact ⟨W, h hW, hWe⟩

theorem MemQ.mem {W : Matrix.specialUnitaryGroup F2 ℂ} (hq : MemQ K q)
    (hW : (W : Matrix F2 F2 ℂ) = quatMat q) : W ∈ K := by
  obtain ⟨V, hV, hVe⟩ := hq
  have : W = V := Subtype.ext (hW.trans hVe.symm)
  rw [this]
  exact hV

theorem MemQ.conj (ho : MemQ K p) (hq : MemQ K q) : MemQ K (p * q * star p) :=
  (ho.mul hq).mul ho.starQ

end Quat

/-- `(√2)⁻¹`. -/
noncomputable def rt : ℝ := (Real.sqrt 2)⁻¹

theorem rt_sq : rt ^ 2 = 1 / 2 := by
  rw [rt, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num

theorem rt_pow_three : rt ^ 3 = rt / 2 := by
  rw [pow_succ, rt_sq]; ring

theorem rt_pow_four : rt ^ 4 = 1 / 4 := by
  rw [show rt ^ 4 = (rt ^ 2) ^ 2 by ring, rt_sq]; norm_num

theorem rt_mul_rt : rt * rt = 1 / 2 := by rw [← sq, rt_sq]

theorem rt_pos : 0 < rt := by rw [rt]; positivity

/-- Normalize a polynomial identity in `rt` using `rt ^ 2 = 1 / 2`. -/
macro "rt_ring" : tactic =>
  `(tactic| (ring_nf <;> (try rw [rt_pow_four]) <;> (try rw [rt_pow_three]) <;>
    (try rw [rt_sq]) <;> ring_nf))

/-- Prove an identity of quaternions with coordinates polynomial in `rt`. -/
macro "quat_rt" : tactic =>
  `(tactic| (apply Quaternion.ext <;> simp <;> rt_ring))

theorem rt_eq_sqrt_two_div_two : Real.sqrt 2 / 2 = rt := by
  rw [rt]
  have hpos : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  exact Real.sq_sqrt (by norm_num)

/-! ### The binary octahedral group `⟨H, S⟩ ⊆ SU(2)` -/

section Octahedral

/-- The determinant-one phase gate `S = R_{π/4}` as an element of `SU(2)`. -/
noncomputable def su2SSU : Matrix.specialUnitaryGroup F2 ℂ :=
  ⟨su2S, su2S_mem_specialUnitaryGroup⟩

/-- The single-qubit determinant-one Clifford group `Ĉ₁ = ⟨H, S⟩ ≤ SU(2)` generated by the
normalized Hadamard `su2H = -i H` and phase gate `su2S = R_{π/4}`: the binary octahedral group of
order `48`. -/
noncomputable def cliffordSU2 : Subgroup (Matrix.specialUnitaryGroup F2 ℂ) :=
  Subgroup.closure {su2HSU, su2SSU}

/-- The quaternion of `su2H`: `(i + k) / √2`. -/
noncomputable def qH : ℍ[ℝ] := ⟨0, rt, 0, rt⟩

/-- The quaternion of `su2S`, the rotation by `π/2` around `z`: `(1 + k) / √2`. -/
noncomputable def qS : ℍ[ℝ] := ⟨rt, 0, 0, rt⟩

/-- The rotation by `π/2` around `x`: `(1 + i) / √2`. -/
noncomputable def qX : ℍ[ℝ] := ⟨rt, rt, 0, 0⟩

/-- The rotation by `π/2` around `y`: `(1 + j) / √2`. -/
noncomputable def qY : ℍ[ℝ] := ⟨rt, 0, rt, 0⟩

/-- The rotation by `2π/3` around `(1, 1, 1)`: `(1 + i + j + k) / 2`. -/
noncomputable def qR : ℍ[ℝ] := ⟨1 / 2, 1 / 2, 1 / 2, 1 / 2⟩

theorem su2S_eq_quatMat : su2S = quatMat qS := by
  rw [su2S, rot_eq_rotAxis_ez, rotAxis, quatMat, qS, Real.cos_pi_div_four,
    Real.sin_pi_div_four, rt_eq_sqrt_two_div_two]
  simp [ez]

theorem su2H_eq_quatMat : su2H = quatMat qH := by
  rw [su2H_eq_su2OfAxis]
  rfl

variable {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}

theorem memQ_qH : MemQ cliffordSU2 qH :=
  ⟨su2HSU, Subgroup.subset_closure (by simp), su2H_eq_quatMat⟩

theorem memQ_qS : MemQ cliffordSU2 qS :=
  ⟨su2SSU, Subgroup.subset_closure (by simp), su2S_eq_quatMat⟩

theorem memQ_qX : MemQ cliffordSU2 qX :=
  ((memQ_qH.mul memQ_qS).mul memQ_qH.starQ).congr (by simp only [qH, qS, qX]; quat_rt)

theorem memQ_qY : MemQ cliffordSU2 qY :=
  ((memQ_qX.starQ.mul memQ_qS).mul memQ_qX).congr (by simp only [qS, qX, qY]; quat_rt)

theorem memQ_k : MemQ cliffordSU2 ⟨0, 0, 0, 1⟩ :=
  (memQ_qS.mul memQ_qS).congr (by simp only [qS]; quat_rt)

theorem memQ_i : MemQ cliffordSU2 ⟨0, 1, 0, 0⟩ :=
  (memQ_qX.mul memQ_qX).congr (by simp only [qX]; quat_rt)

theorem memQ_j : MemQ cliffordSU2 ⟨0, 0, 1, 0⟩ :=
  (memQ_k.mul memQ_i).congr (by quat_rt)

theorem memQ_negOne : MemQ cliffordSU2 ⟨-1, 0, 0, 0⟩ :=
  (memQ_k.mul memQ_k).congr (by quat_rt)

theorem memQ_qR : MemQ cliffordSU2 qR :=
  (memQ_qX.mul memQ_qY).congr (by simp only [qX, qY, qR]; quat_rt)

theorem MemQ.neg {q : ℍ[ℝ]} (hneg : MemQ K ⟨-1, 0, 0, 0⟩) (hq : MemQ K q) : MemQ K (-q) :=
  (hneg.mul hq).congr (by apply Quaternion.ext <;> simp)

theorem MemQ.normSq_eq_one {q : ℍ[ℝ]} (hq : MemQ K q) : normSq q = 1 := by
  obtain ⟨W, -, hW⟩ := hq
  rw [← quatMat_mem_iff, ← hW]
  exact W.property

end Octahedral

section Octahedral2

/-- All sixteen quaternions `(±1 ± i ± j ± k) / 2` lie in `⟨H, S⟩`. -/
theorem memQ_quad {s₀ s₁ s₂ s₃ : ℝ} (h₀ : s₀ = 1 ∨ s₀ = -1) (h₁ : s₁ = 1 ∨ s₁ = -1)
    (h₂ : s₂ = 1 ∨ s₂ = -1) (h₃ : s₃ = 1 ∨ s₃ = -1) :
    MemQ cliffordSU2 ⟨s₀ / 2, s₁ / 2, s₂ / 2, s₃ / 2⟩ := by
  rcases h₀ with rfl | rfl <;> rcases h₁ with rfl | rfl <;> rcases h₂ with rfl | rfl <;>
    rcases h₃ with rfl | rfl
  · exact memQ_qR
  · exact (memQ_negOne.mul ((memQ_qR.mul memQ_qR).mul memQ_j)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul ((memQ_qR.mul memQ_qR).mul memQ_i)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qR.mul memQ_j)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul ((memQ_qR.mul memQ_qR).mul memQ_k)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qR.mul memQ_k)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qR.mul memQ_i)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qR.mul memQ_qR)).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_qR.mul memQ_qR).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_qR.mul memQ_i).congr
      (by simp only [qR]; quat_rt)
  · exact (memQ_qR.mul memQ_k).congr
      (by simp only [qR]; quat_rt)
  · exact ((memQ_qR.mul memQ_qR).mul memQ_k).congr (by simp only [qR]; quat_rt)
  · exact (memQ_qR.mul memQ_j).congr
      (by simp only [qR]; quat_rt)
  · exact ((memQ_qR.mul memQ_qR).mul memQ_i).congr (by simp only [qR]; quat_rt)
  · exact ((memQ_qR.mul memQ_qR).mul memQ_j).congr (by simp only [qR]; quat_rt)
  · exact (memQ_negOne.mul memQ_qR).congr
      (by simp only [qR]; quat_rt)

theorem memQ_pair_re_imI {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    MemQ cliffordSU2 ⟨s * rt, t * rt, 0, 0⟩ := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact memQ_qX.congr (by simp only [qX]; quat_rt)
  · exact memQ_qX.starQ.congr (by simp only [qX]; quat_rt)
  · exact (memQ_negOne.mul memQ_qX.starQ).congr (by simp only [qX]; quat_rt)
  · exact (memQ_negOne.mul memQ_qX).congr (by simp only [qX]; quat_rt)

theorem memQ_pair_re_imJ {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    MemQ cliffordSU2 ⟨s * rt, 0, t * rt, 0⟩ := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact memQ_qY.congr (by simp only [qY]; quat_rt)
  · exact memQ_qY.starQ.congr (by simp only [qY]; quat_rt)
  · exact (memQ_negOne.mul memQ_qY.starQ).congr (by simp only [qY]; quat_rt)
  · exact (memQ_negOne.mul memQ_qY).congr (by simp only [qY]; quat_rt)

theorem memQ_pair_re_imK {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    MemQ cliffordSU2 ⟨s * rt, 0, 0, t * rt⟩ := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact memQ_qS.congr (by simp only [qS]; quat_rt)
  · exact memQ_qS.starQ.congr (by simp only [qS]; quat_rt)
  · exact (memQ_negOne.mul memQ_qS.starQ).congr (by simp only [qS]; quat_rt)
  · exact (memQ_negOne.mul memQ_qS).congr (by simp only [qS]; quat_rt)

theorem memQ_pair_imI_imJ {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    MemQ cliffordSU2 ⟨0, s * rt, t * rt, 0⟩ := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (memQ_qS.mul memQ_i).congr (by simp only [qS]; quat_rt)
  · exact (memQ_qS.starQ.mul memQ_i).congr (by simp only [qS]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qS.starQ.mul memQ_i)).congr (by simp only [qS]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qS.mul memQ_i)).congr (by simp only [qS]; quat_rt)

theorem memQ_pair_imI_imK {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    MemQ cliffordSU2 ⟨0, s * rt, 0, t * rt⟩ := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (memQ_qY.mul memQ_k).congr (by simp only [qY]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qY.starQ.mul memQ_k)).congr (by simp only [qY]; quat_rt)
  · exact (memQ_negOne.mul (memQ_negOne.mul (memQ_qY.starQ.mul memQ_k))).congr
      (by simp only [qY]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qY.mul memQ_k)).congr (by simp only [qY]; quat_rt)

theorem memQ_pair_imJ_imK {s t : ℝ} (hs : s = 1 ∨ s = -1) (ht : t = 1 ∨ t = -1) :
    MemQ cliffordSU2 ⟨0, 0, s * rt, t * rt⟩ := by
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl
  · exact (memQ_qX.mul memQ_j).congr (by simp only [qX]; quat_rt)
  · exact (memQ_qX.starQ.mul memQ_j).congr (by simp only [qX]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qX.starQ.mul memQ_j)).congr (by simp only [qX]; quat_rt)
  · exact (memQ_negOne.mul (memQ_qX.mul memQ_j)).congr (by simp only [qX]; quat_rt)


end Octahedral2

/-! ### The covering radius of the binary octahedral group -/

section Covering

set_option maxHeartbeats 1000000 in
-- The two final `nlinarith` calls search products of seven linear constraints.
/-- The sorted case of the covering inequality: if `x ≥ y ≥ u, v ≥ 0` then the three squared
inner products `x²`, `(x + y)² / 2`, `(x + y + u + v)² / 4` cannot all be below `18/25`. -/
theorem cover_key {x y u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hyx : y ≤ x) (huy : u ≤ y)
    (hvy : v ≤ y) (hsum : x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2 = 1) (hx : x ^ 2 < 18 / 25)
    (hxy : (x + y) ^ 2 < 36 / 25) (hall : (x + y + u + v) ^ 2 < 72 / 25) : False := by
  have hy0 : 0 ≤ y := le_trans hu huy
  have hx0 : 0 ≤ x := le_trans hy0 hyx
  have hx' : x ≤ 4243 / 5000 :=
    ((pow_lt_pow_iff_left₀ hx0 (by norm_num) two_ne_zero).1 (by linarith)).le
  have hxy' : x + y ≤ 6 / 5 :=
    ((pow_lt_pow_iff_left₀ (by linarith) (by norm_num) two_ne_zero).1 (by linarith)).le
  have hall' : x + y + (u + v) ≤ 16971 / 10000 :=
    ((pow_lt_pow_iff_left₀ (by linarith) (by norm_num) two_ne_zero).1
      (by rw [← add_assoc]; linarith)).le
  have e1 : (u + v) ^ 2 - 2 * y * (u + v) + 3 * y ^ 2 + x ^ 2 - 1 =
      2 * ((y - u) * (y - v)) := by
    linear_combination hsum
  have e2 : (u + v) ^ 2 + x ^ 2 + y ^ 2 - 1 = 2 * (u * v) := by linear_combination hsum
  have p1 := mul_nonneg (sub_nonneg.2 huy) (sub_nonneg.2 hvy)
  have p2 := mul_nonneg hu hv
  have h1 : 1 ≤ (u + v) ^ 2 - 2 * y * (u + v) + 3 * y ^ 2 + x ^ 2 := by linarith
  have h2 : 1 ≤ (u + v) ^ 2 + x ^ 2 + y ^ 2 := by linarith
  have hr0 : 0 ≤ u + v := add_nonneg hu hv
  have hr2 : u + v ≤ 2 * y := by linarith
  clear e1 e2 p1 p2 hx hxy hall hsum huy hvy
  generalize u + v = r at h1 h2 hr0 hr2 hall'
  rcases le_total y r with hyr | hry
  · clear h2 hu hv hx0 hy0
    nlinarith [mul_nonneg (sub_nonneg.2 hyr) (sub_nonneg.2 hr2),
      mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hxy'),
      mul_nonneg (sub_nonneg.2 hxy') (sub_nonneg.2 hall'),
      mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hall'),
      mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 hx'),
      mul_nonneg (sub_nonneg.2 hyr) (sub_nonneg.2 hall')]
  · clear h1 hu hv hx0 hy0 hr2
    nlinarith [mul_nonneg hr0 (sub_nonneg.2 hry),
      mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hxy'),
      mul_nonneg (sub_nonneg.2 hxy') (sub_nonneg.2 hall'),
      mul_nonneg (sub_nonneg.2 hx') (sub_nonneg.2 hall'),
      mul_nonneg (sub_nonneg.2 hyx) (sub_nonneg.2 hx'),
      mul_nonneg (sub_nonneg.2 hry) (sub_nonneg.2 hall')]

theorem cover_max {x y u v : ℝ} (hy : 0 ≤ y) (hu : 0 ≤ u) (hv : 0 ≤ v) (hyx : y ≤ x)
    (hux : u ≤ x) (hvx : v ≤ x) (hsum : x ^ 2 + y ^ 2 + u ^ 2 + v ^ 2 = 1) (hx : x ^ 2 < 18 / 25)
    (hxy : (x + y) ^ 2 < 36 / 25) (hxu : (x + u) ^ 2 < 36 / 25) (hxv : (x + v) ^ 2 < 36 / 25)
    (hall : (x + y + u + v) ^ 2 < 72 / 25) : False := by
  rcases le_total u y with h1 | h1 <;> rcases le_total v y with h2 | h2 <;>
    rcases le_total v u with h3 | h3
  all_goals first
    | exact cover_key hu hv hyx h1 h2 hsum hx hxy hall
    | exact cover_key hy hv hux (by linarith) (by linarith) (by linear_combination hsum) hx hxu
        ((by ring : (x + u + y + v) ^ 2 = (x + y + u + v) ^ 2).trans_lt hall)
    | exact cover_key hy hu hvx (by linarith) (by linarith) (by linear_combination hsum) hx hxv
        ((by ring : (x + v + y + u) ^ 2 = (x + y + u + v) ^ 2).trans_lt hall)

/-- **Covering inequality** for the `24` axes of the binary octahedral group: for nonnegative
`a, b, c, d` with `a² + b² + c² + d² = 1`, one of the squared inner products with a coordinate
vector, with some `(e_μ + e_ν)/√2`, or with `(e₀ + e₁ + e₂ + e₃)/2` is at least `18/25`. -/
theorem cover_ineq {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hsum : a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 = 1) :
    18 / 25 ≤ a ^ 2 ∨ 18 / 25 ≤ b ^ 2 ∨ 18 / 25 ≤ c ^ 2 ∨ 18 / 25 ≤ d ^ 2 ∨
      36 / 25 ≤ (a + b) ^ 2 ∨ 36 / 25 ≤ (a + c) ^ 2 ∨ 36 / 25 ≤ (a + d) ^ 2 ∨
      36 / 25 ≤ (b + c) ^ 2 ∨ 36 / 25 ≤ (b + d) ^ 2 ∨ 36 / 25 ≤ (c + d) ^ 2 ∨
      72 / 25 ≤ (a + b + c + d) ^ 2 := by
  by_contra hcon
  simp only [not_or, not_le] at hcon
  obtain ⟨h_a, h_b, h_c, h_d, h_ab, h_ac, h_ad, h_bc, h_bd, h_cd, hS⟩ := hcon
  rcases le_total a b with o1 | o1
  · rcases le_total b c with o2 | o2
    · rcases le_total c d with o3 | o3
      · exact cover_max ha hb hc (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_d
          (by rw [add_comm]; exact h_ad)
          (by rw [add_comm]; exact h_bd)
          (by rw [add_comm]; exact h_cd)
          ((by ring : (d + a + b + c) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
      · exact cover_max ha hb hd (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_c
          (by rw [add_comm]; exact h_ac)
          (by rw [add_comm]; exact h_bc)
          h_cd
          ((by ring : (c + a + b + d) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
    · rcases le_total b d with o3 | o3
      · exact cover_max ha hb hc (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_d
          (by rw [add_comm]; exact h_ad)
          (by rw [add_comm]; exact h_bd)
          (by rw [add_comm]; exact h_cd)
          ((by ring : (d + a + b + c) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
      · exact cover_max ha hc hd (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_b
          (by rw [add_comm]; exact h_ab)
          h_bc
          h_bd
          ((by ring : (b + a + c + d) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
  · rcases le_total a c with o2 | o2
    · rcases le_total c d with o3 | o3
      · exact cover_max ha hb hc (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_d
          (by rw [add_comm]; exact h_ad)
          (by rw [add_comm]; exact h_bd)
          (by rw [add_comm]; exact h_cd)
          ((by ring : (d + a + b + c) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
      · exact cover_max ha hb hd (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_c
          (by rw [add_comm]; exact h_ac)
          (by rw [add_comm]; exact h_bc)
          h_cd
          ((by ring : (c + a + b + d) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
    · rcases le_total a d with o3 | o3
      · exact cover_max ha hb hc (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_d
          (by rw [add_comm]; exact h_ad)
          (by rw [add_comm]; exact h_bd)
          (by rw [add_comm]; exact h_cd)
          ((by ring : (d + a + b + c) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)
      · exact cover_max hb hc hd (by linarith) (by linarith) (by linarith)
          (by linear_combination hsum) h_a
          h_ab
          h_ac
          h_ad
          ((by ring : (a + b + c + d) ^ 2 = (a + b + c + d) ^ 2).trans_lt hS)


/-- The sign `±1` of a real number, with `sgn 0 = 1`. -/
noncomputable def sgn (v : ℝ) : ℝ := if 0 ≤ v then 1 else -1

theorem sgn_cases (v : ℝ) : sgn v = 1 ∨ sgn v = -1 := by
  unfold sgn
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

theorem sgn_mul_self (v : ℝ) : sgn v * v = |v| := by
  unfold sgn
  split_ifs with h
  · rw [one_mul, abs_of_nonneg h]
  · rw [abs_of_neg (not_le.mp h)]
    ring

theorem re_star_mul (o q : ℍ[ℝ]) :
    (star o * q).re = o.re * q.re + o.imI * q.imI + o.imJ * q.imJ + o.imK * q.imK := by
  simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

theorem memQ_single_re {s : ℝ} (hs : s = 1 ∨ s = -1) : MemQ cliffordSU2 ⟨s, 0, 0, 0⟩ := by
  rcases hs with rfl | rfl
  · exact MemQ.one.congr (by apply Quaternion.ext <;> simp)
  · exact memQ_negOne

theorem memQ_single_imI {s : ℝ} (hs : s = 1 ∨ s = -1) : MemQ cliffordSU2 ⟨0, s, 0, 0⟩ := by
  rcases hs with rfl | rfl
  · exact memQ_i
  · exact (memQ_negOne.mul memQ_i).congr (by quat_rt)

theorem memQ_single_imJ {s : ℝ} (hs : s = 1 ∨ s = -1) : MemQ cliffordSU2 ⟨0, 0, s, 0⟩ := by
  rcases hs with rfl | rfl
  · exact memQ_j
  · exact (memQ_negOne.mul memQ_j).congr (by quat_rt)

theorem memQ_single_imK {s : ℝ} (hs : s = 1 ∨ s = -1) : MemQ cliffordSU2 ⟨0, 0, 0, s⟩ := by
  rcases hs with rfl | rfl
  · exact memQ_k
  · exact (memQ_negOne.mul memQ_k).congr (by quat_rt)

private theorem cover_case {o q : ℍ[ℝ]} (ho : MemQ cliffordSU2 o) (v : ℝ)
    (he : o.re * q.re + o.imI * q.imI + o.imJ * q.imJ + o.imK * q.imK = v)
    (hv : 18 / 25 ≤ v ^ 2) : ∃ o, MemQ cliffordSU2 o ∧ 18 / 25 ≤ (star o * q).re ^ 2 :=
  ⟨o, ho, by rw [re_star_mul, he]; exact hv⟩

/-- **Covering lemma**: every unit quaternion `q` has squared inner product at least `18/25` with
some element `o` of the binary octahedral group; equivalently `o⁻¹ q` is within
`1 - (o⁻¹ q).re² ≤ 7/25` of `±1`. (The optimal constant is `(3 + 2√2)/8 ≈ 0.7286`.) -/
theorem exists_memQ_cover (q : ℍ[ℝ]) (hq : normSq q = 1) :
    ∃ o, MemQ cliffordSU2 o ∧ 18 / 25 ≤ (star o * q).re ^ 2 := by
  have hn : q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 = 1 := by
    have h := Quaternion.normSq_def' q
    rw [hq] at h
    exact h.symm
  have hsum : |q.re| ^ 2 + |q.imI| ^ 2 + |q.imJ| ^ 2 + |q.imK| ^ 2 = 1 := by
    simpa only [sq_abs] using hn
  have s₀ := sgn_cases q.re
  have s₁ := sgn_cases q.imI
  have s₂ := sgn_cases q.imJ
  have s₃ := sgn_cases q.imK
  rcases cover_ineq (abs_nonneg q.re) (abs_nonneg q.imI) (abs_nonneg q.imJ) (abs_nonneg q.imK)
      hsum with h | h | h | h | h | h | h | h | h | h | h
  · exact cover_case (memQ_single_re s₀) |q.re|
      (by dsimp only; rw [← sgn_mul_self q.re]; ring) h
  · exact cover_case (memQ_single_imI s₁) |q.imI|
      (by dsimp only; rw [← sgn_mul_self q.imI]; ring) h
  · exact cover_case (memQ_single_imJ s₂) |q.imJ|
      (by dsimp only; rw [← sgn_mul_self q.imJ]; ring) h
  · exact cover_case (memQ_single_imK s₃) |q.imK|
      (by dsimp only; rw [← sgn_mul_self q.imK]; ring) h
  · exact cover_case (memQ_pair_re_imI s₀ s₁) (rt * (|q.re| + |q.imI|))
      (by dsimp only; rw [← sgn_mul_self q.re, ← sgn_mul_self q.imI]; ring)
      (by rw [mul_pow, rt_sq]; linarith)
  · exact cover_case (memQ_pair_re_imJ s₀ s₂) (rt * (|q.re| + |q.imJ|))
      (by dsimp only; rw [← sgn_mul_self q.re, ← sgn_mul_self q.imJ]; ring)
      (by rw [mul_pow, rt_sq]; linarith)
  · exact cover_case (memQ_pair_re_imK s₀ s₃) (rt * (|q.re| + |q.imK|))
      (by dsimp only; rw [← sgn_mul_self q.re, ← sgn_mul_self q.imK]; ring)
      (by rw [mul_pow, rt_sq]; linarith)
  · exact cover_case (memQ_pair_imI_imJ s₁ s₂) (rt * (|q.imI| + |q.imJ|))
      (by dsimp only; rw [← sgn_mul_self q.imI, ← sgn_mul_self q.imJ]; ring)
      (by rw [mul_pow, rt_sq]; linarith)
  · exact cover_case (memQ_pair_imI_imK s₁ s₃) (rt * (|q.imI| + |q.imK|))
      (by dsimp only; rw [← sgn_mul_self q.imI, ← sgn_mul_self q.imK]; ring)
      (by rw [mul_pow, rt_sq]; linarith)
  · exact cover_case (memQ_pair_imJ_imK s₂ s₃) (rt * (|q.imJ| + |q.imK|))
      (by dsimp only; rw [← sgn_mul_self q.imJ, ← sgn_mul_self q.imK]; ring)
      (by rw [mul_pow, rt_sq]; linarith)
  · exact cover_case (memQ_quad s₀ s₁ s₂ s₃) ((|q.re| + |q.imI| + |q.imJ| + |q.imK|) / 2)
      (by
        dsimp only
        rw [← sgn_mul_self q.re, ← sgn_mul_self q.imI, ← sgn_mul_self q.imJ,
          ← sgn_mul_self q.imK]
        ring)
      (by rw [div_pow]; linarith)

end Covering


/-! ### Descent: elements of `⟨Ĉ₁, g⟩` arbitrarily close to `±1` -/

section Descent

variable {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}

/-- Conjugation by `S` rotates the vector part by `π/2` around `z`. -/
theorem conj_qS (q : ℍ[ℝ]) : qS * q * star qS = ⟨q.re, -q.imJ, q.imI, q.imK⟩ := by
  simp only [qS]; quat_rt

/-- Conjugation by `(1 + i)/√2` rotates the vector part by `π/2` around `x`. -/
theorem conj_qX (q : ℍ[ℝ]) : qX * q * star qX = ⟨q.re, q.imI, -q.imK, q.imJ⟩ := by
  simp only [qX]; quat_rt

/-- Conjugation by the Hadamard quaternion exchanges `x` and `z` and negates `y`. -/
theorem conj_qH (q : ℍ[ℝ]) : qH * q * star qH = ⟨q.re, q.imK, -q.imJ, q.imI⟩ := by
  simp only [qH]; quat_rt

/-- The real part of a group commutator of quaternions: `Re(a w a⋆ w⋆) = |a|² |w|² - 2 |v × v'|²`,
where `v`, `v'` are the vector parts of `a`, `w`. -/
theorem re_comm (a w : ℍ[ℝ]) :
    (a * w * star a * star w).re =
      (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2) *
          (w.re ^ 2 + w.imI ^ 2 + w.imJ ^ 2 + w.imK ^ 2) -
        2 * ((a.imJ * w.imK - a.imK * w.imJ) ^ 2 + (a.imK * w.imI - a.imI * w.imK) ^ 2 +
          (a.imI * w.imJ - a.imJ * w.imI) ^ 2) := by
  simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star]
  ring

theorem normSq_eq_sum (q : ℍ[ℝ]) :
    normSq q = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 :=
  Quaternion.normSq_def' q

/-- The commutator estimate behind the descent in the generic case: if `0 < X ≤ 8 s² / 9` and
`s ≤ 7/25` then `0 < 1 - (1 - 2X)² ≤ (224/225) s`. -/
theorem comm_bound {X s : ℝ} (hX : 0 < X) (hXs : X ≤ 8 / 9 * s ^ 2) (hs0 : 0 ≤ s)
    (hs : s ≤ 7 / 25) : 0 < 1 - (1 - 2 * X) ^ 2 ∧ 1 - (1 - 2 * X) ^ 2 ≤ 224 / 225 * s := by
  have hs2 : s ^ 2 ≤ 7 / 25 * s := by nlinarith
  have hX1 : X < 1 := by nlinarith
  have e : 1 - (1 - 2 * X) ^ 2 = 4 * X * (1 - X) := by ring
  rw [e]
  constructor
  · have : 0 < 1 - X := by linarith
    positivity
  · nlinarith

/-- The commutator estimate in the axis case: if `X = s²` and `0 < s ≤ 1/5` then
`0 < 1 - (1 - 2X)² ≤ (224/225) s`. -/
theorem comm_bound_axis {s : ℝ} (hs0 : 0 < s) (hs : s ≤ 1 / 5) :
    0 < 1 - (1 - 2 * s ^ 2) ^ 2 ∧ 1 - (1 - 2 * s ^ 2) ^ 2 ≤ 224 / 225 * s := by
  have e : 1 - (1 - 2 * s ^ 2) ^ 2 = 4 * s ^ 2 * (1 - s ^ 2) := by ring
  rw [e]
  have hs2 : s ^ 2 ≤ 1 / 5 * s := by nlinarith
  constructor
  · have : 0 < 1 - s ^ 2 := by nlinarith
    positivity
  · nlinarith [sq_nonneg s]

/-- The half-turn estimate in the axis case: if `c² + z² = 1`, `1/5 < z² ≤ 7/25` and `w = |c z|`
then `0 < (1 - 2 w) / 2 ≤ (224/225) z²`. -/
theorem quarter_bound {c z w : ℝ} (hn : c ^ 2 + z ^ 2 = 1) (h5 : 1 / 5 < z ^ 2)
    (h7 : z ^ 2 ≤ 7 / 25) (hw : w ^ 2 = c ^ 2 * z ^ 2) (hw0 : 0 ≤ w) :
    0 < (1 - 2 * w) / 2 ∧ (1 - 2 * w) / 2 ≤ 224 / 225 * z ^ 2 := by
  have hc : c ^ 2 = 1 - z ^ 2 := by linarith
  rw [hc] at hw
  have hlo : 4 / 25 ≤ w ^ 2 := by nlinarith
  have hhi : w ^ 2 < 1 / 4 := by nlinarith
  have hw2 : 2 / 5 ≤ w := by nlinarith
  have hw3 : w < 1 / 2 := by nlinarith
  constructor <;> linarith

/-- **Descent step, `z` the dominant axis coordinate.** If `a ∈ K` is not `±1` but within
`1 - a.re² ≤ 7/25` of `±1`, and the `z`-coordinate dominates its axis, then `K` contains an element
`b ≠ ±1` with `1 - b.re² ≤ (224/225)(1 - a.re²)`. -/
theorem descent_z (hK : cliffordSU2 ≤ K) {a : ℍ[ℝ]} (ha : MemQ K a)
    (hzx : a.imI ^ 2 ≤ a.imK ^ 2) (hzy : a.imJ ^ 2 ≤ a.imK ^ 2)
    (hpos : 0 < 1 - a.re ^ 2) (hsmall : 1 - a.re ^ 2 ≤ 7 / 25) :
    ∃ b, MemQ K b ∧ 0 < 1 - b.re ^ 2 ∧ 1 - b.re ^ 2 ≤ 224 / 225 * (1 - a.re ^ 2) := by
  have hn := ha.normSq_eq_one
  rw [normSq_eq_sum] at hn
  have hs : 1 - a.re ^ 2 = a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 := by linarith
  have hSK := memQ_qS.mono hK
  have hXK := memQ_qX.mono hK
  by_cases hxy : a.imI ^ 2 + a.imJ ^ 2 = 0
  · have hx : a.imI = 0 := by
      have : a.imI ^ 2 = 0 := by linarith [sq_nonneg a.imI, sq_nonneg a.imJ]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    have hy : a.imJ = 0 := by
      have : a.imJ ^ 2 = 0 := by linarith [sq_nonneg a.imI, sq_nonneg a.imJ]
      exact pow_eq_zero_iff two_ne_zero |>.1 this
    rw [hx, hy] at hs
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at hs
    have hn' : a.re ^ 2 + a.imK ^ 2 = 1 := by rw [hx, hy] at hn; linarith
    by_cases h5 : a.imK ^ 2 ≤ 1 / 5
    · -- commutator with the conjugate by a quarter turn around `x`
      obtain ⟨w, hw⟩ : ∃ w : ℍ[ℝ], w = ⟨a.re, a.imI, -a.imK, a.imJ⟩ := ⟨_, rfl⟩
      have hwK : MemQ K w := (hXK.conj ha).congr ((conj_qX a).trans hw.symm)
      refine ⟨a * w * star a * star w, ((ha.mul hwK).mul ha.starQ).mul hwK.starQ, ?_⟩
      have hre : (a * w * star a * star w).re = 1 - 2 * (a.imK ^ 2) ^ 2 := by
        rw [re_comm, hw]
        dsimp only
        rw [hx, hy]
        linear_combination (a.re ^ 2 + a.imK ^ 2 + 1) * hn'
      rw [hre, hs]
      exact comm_bound_axis (by rw [← hs]; exact hpos) h5
    · -- multiplication by a quarter turn around `z`
      replace h5 := not_le.mp h5
      rcases le_total 0 (a.re * a.imK) with hcz | hcz
      · refine ⟨a * star qS, ha.mul hSK.starQ, ?_⟩
        have hre : (a * star qS).re = rt * (a.re + a.imK) := by
          simp only [qS, Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star,
            Quaternion.imJ_star, Quaternion.imK_star]
          ring
        have e : 1 - (rt * (a.re + a.imK)) ^ 2 = (1 - 2 * (a.re * a.imK)) / 2 := by
          rw [mul_pow, rt_sq]; linear_combination (-1 / 2 : ℝ) * hn'
        rw [hre, e, hs]
        exact quarter_bound hn' h5 (by rw [← hs]; exact hsmall) (by ring) hcz
      · refine ⟨a * qS, ha.mul hSK, ?_⟩
        have hre : (a * qS).re = rt * (a.re - a.imK) := by
          simp only [qS, Quaternion.re_mul]
          ring
        have e : 1 - (rt * (a.re - a.imK)) ^ 2 = (1 - 2 * (-(a.re * a.imK))) / 2 := by
          rw [mul_pow, rt_sq]; linear_combination (-1 / 2 : ℝ) * hn'
        rw [hre, e, hs]
        exact quarter_bound hn' h5 (by rw [← hs]; exact hsmall) (by ring) (by linarith)
  · -- commutator with the conjugate by a quarter turn around `z`
    have hp : 0 < a.imI ^ 2 + a.imJ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
    obtain ⟨w, hw⟩ : ∃ w : ℍ[ℝ], w = ⟨a.re, -a.imJ, a.imI, a.imK⟩ := ⟨_, rfl⟩
    have hwK : MemQ K w := (hSK.conj ha).congr ((conj_qS a).trans hw.symm)
    refine ⟨a * w * star a * star w, ((ha.mul hwK).mul ha.starQ).mul hwK.starQ, ?_⟩
    have hre : (a * w * star a * star w).re =
        1 - 2 * ((a.imI ^ 2 + a.imJ ^ 2) * (a.imI ^ 2 + a.imJ ^ 2 + 2 * a.imK ^ 2)) := by
      rw [re_comm, hw]
      dsimp only
      linear_combination (a.re ^ 2 + a.imI ^ 2 + a.imJ ^ 2 + a.imK ^ 2 + 1) * hn
    rw [hre]
    refine comm_bound (s := 1 - a.re ^ 2) (by positivity) ?_ hpos.le hsmall
    rw [hs]
    nlinarith [mul_nonneg (by positivity : (0 : ℝ) ≤ 4 * a.imK ^ 2 + (a.imI ^ 2 + a.imJ ^ 2))
      (by linarith : (0 : ℝ) ≤ 2 * a.imK ^ 2 - (a.imI ^ 2 + a.imJ ^ 2))]

/-- **Descent step.** If `K ⊇ Ĉ₁` contains a quaternion `a ≠ ±1` with `1 - a.re² ≤ 7/25`, then
`K` contains `b ≠ ±1` with `1 - b.re² ≤ (224/225)(1 - a.re²)`. -/
theorem descent (hK : cliffordSU2 ≤ K) {a : ℍ[ℝ]} (ha : MemQ K a)
    (hpos : 0 < 1 - a.re ^ 2) (hsmall : 1 - a.re ^ 2 ≤ 7 / 25) :
    ∃ b, MemQ K b ∧ 0 < 1 - b.re ^ 2 ∧ 1 - b.re ^ 2 ≤ 224 / 225 * (1 - a.re ^ 2) := by
  by_cases hz : a.imI ^ 2 ≤ a.imK ^ 2 ∧ a.imJ ^ 2 ≤ a.imK ^ 2
  · exact descent_z hK ha hz.1 hz.2 hpos hsmall
  by_cases hx : a.imJ ^ 2 ≤ a.imI ^ 2 ∧ a.imK ^ 2 ≤ a.imI ^ 2
  · -- rotate the dominant `x`-coordinate to `z` with the Hadamard gate
    have h' : MemQ K ⟨a.re, a.imK, -a.imJ, a.imI⟩ := ((memQ_qH.mono hK).conj ha).congr (conj_qH a)
    exact descent_z (a := ⟨a.re, a.imK, -a.imJ, a.imI⟩) hK h' (by simpa using hx.2)
      (by simpa using hx.1) hpos hsmall
  · -- rotate the dominant `y`-coordinate to `z` with a quarter turn around `x`
    have h' : MemQ K ⟨a.re, a.imI, -a.imK, a.imJ⟩ := ((memQ_qX.mono hK).conj ha).congr (conj_qX a)
    have hyx : a.imI ^ 2 ≤ a.imJ ^ 2 := by
      by_contra h
      replace h := not_le.mp h
      refine hx ⟨h.le, ?_⟩
      by_contra h'
      exact hz ⟨by linarith [not_le.mp h'], by linarith [not_le.mp h']⟩
    have hyz : a.imK ^ 2 ≤ a.imJ ^ 2 := by
      by_contra h
      replace h := not_le.mp h
      refine hz ⟨?_, h.le⟩
      by_contra h''
      exact hx ⟨by linarith [not_le.mp h''], by linarith [not_le.mp h'']⟩
    exact descent_z (a := ⟨a.re, a.imI, -a.imK, a.imJ⟩) hK h' (by simpa using hyx)
      (by simpa using hyz) hpos hsmall

/-- Iterating the descent: `K` contains elements `b ≠ ±1` with `1 - b.re²` arbitrarily small. -/
theorem exists_small (hK : cliffordSU2 ≤ K) {a : ℍ[ℝ]} (ha : MemQ K a)
    (hpos : 0 < 1 - a.re ^ 2) (hsmall : 1 - a.re ^ 2 ≤ 7 / 25) {ε : ℝ} (hε : 0 < ε) :
    ∃ b, MemQ K b ∧ 0 < 1 - b.re ^ 2 ∧ 1 - b.re ^ 2 < ε := by
  have hiter : ∀ n : ℕ, ∃ b, MemQ K b ∧ 0 < 1 - b.re ^ 2 ∧
      1 - b.re ^ 2 ≤ (224 / 225) ^ n * (1 - a.re ^ 2) := by
    intro n
    induction n with
    | zero => exact ⟨a, ha, hpos, by simp⟩
    | succ n ih =>
      obtain ⟨b, hb, hbpos, hble⟩ := ih
      have hpow : (224 / 225 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      have hb7 : 1 - b.re ^ 2 ≤ 7 / 25 := by nlinarith
      obtain ⟨b', hb', hb'pos, hb'le⟩ := descent hK hb hbpos hb7
      refine ⟨b', hb', hb'pos, ?_⟩
      rw [pow_succ (224 / 225 : ℝ) n]
      nlinarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (div_pos hε hpos) (by norm_num : (224 / 225 : ℝ) < 1)
  obtain ⟨b, hb, hbpos, hble⟩ := hiter n
  refine ⟨b, hb, hbpos, lt_of_le_of_lt hble ?_⟩
  rwa [lt_div_iff₀ hpos] at hn

end Descent

/-! ### From small elements to a one-parameter subgroup, and density -/

section Density

theorem continuous_normSq3 : Continuous normSq3 := by
  unfold normSq3 dot3
  fun_prop

theorem continuous_rotAxis_prod : Continuous fun p : (Fin 3 → ℝ) × ℝ => rotAxis p.1 p.2 := by
  have h : (fun p : (Fin 3 → ℝ) × ℝ => rotAxis p.1 p.2) =
      (fun p : ℝ × ℝ × ℝ × ℝ => su2OfAxis p.1 p.2.1 p.2.2.1 p.2.2.2) ∘
        fun p => (Real.cos p.2, Real.sin p.2 * p.1 0, Real.sin p.2 * p.1 1,
          Real.sin p.2 * p.1 2) := rfl
  rw [h]
  exact continuous_su2OfAxis.comp (by fun_prop)

theorem normSq3_eq (u : Fin 3 → ℝ) : normSq3 u = u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 := by
  simp only [normSq3, dot3, sq]

theorem norm_le_one_of_normSq3 {u : Fin 3 → ℝ} (hu : normSq3 u = 1) : ‖u‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  rw [normSq3_eq] at hu
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] <;> constructor <;>
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

theorem tendsto_rotAxis {u : ℕ → Fin 3 → ℝ} {u₀ : Fin 3 → ℝ} {s : ℕ → ℝ} {t : ℝ}
    (hu : Tendsto u atTop (𝓝 u₀)) (hs : Tendsto s atTop (𝓝 t)) :
    Tendsto (fun n => rotAxis (u n) (s n)) atTop (𝓝 (rotAxis u₀ t)) := by
  have h := (continuous_rotAxis_prod.tendsto (u₀, t)).comp (hu.prodMk_nhds hs)
  exact h

/-- A unit quaternion `q ≠ ±1` with `q.re ≥ 0` is the rotation `rotAxis u α` around the unit
axis `u = v / |v|` (`v` its vector part) by the half-angle `α = arcsin |v| ∈ (0, π/2]`. -/
theorem quatMat_eq_rotAxis {q : ℍ[ℝ]} (hn : normSq q = 1) (hre : 0 ≤ q.re)
    (hpos : 0 < 1 - q.re ^ 2) :
    quatMat q = rotAxis ![q.imI / Real.sqrt (1 - q.re ^ 2), q.imJ / Real.sqrt (1 - q.re ^ 2),
        q.imK / Real.sqrt (1 - q.re ^ 2)] (Real.arcsin (Real.sqrt (1 - q.re ^ 2))) ∧
      normSq3 ![q.imI / Real.sqrt (1 - q.re ^ 2), q.imJ / Real.sqrt (1 - q.re ^ 2),
        q.imK / Real.sqrt (1 - q.re ^ 2)] = 1 := by
  rw [normSq_eq_sum] at hn
  set σ := Real.sqrt (1 - q.re ^ 2) with hσ
  have hσpos : 0 < σ := Real.sqrt_pos.2 hpos
  have hσsq : σ ^ 2 = 1 - q.re ^ 2 := Real.sq_sqrt hpos.le
  have hσle : σ ≤ 1 := by
    rw [hσ, Real.sqrt_le_one]
    nlinarith [sq_nonneg q.re]
  have hσne : σ ≠ 0 := hσpos.ne'
  constructor
  · rw [rotAxis, quatMat, Real.cos_arcsin, Real.sin_arcsin (by linarith) hσle, hσsq,
      show 1 - (1 - q.re ^ 2) = q.re ^ 2 by ring, Real.sqrt_sq hre]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    congr 1 <;> field_simp
  · rw [normSq3_eq]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, div_pow, hσsq]
    field_simp
    linarith

/-- **Closed subgroups with small elements contain a one-parameter subgroup** (the `SU(2)` case of
Cartan's closed-subgroup theorem): if a closed subgroup `K ∋ -1` of `SU(2)` contains quaternions
`b ≠ ±1` with `1 - b.re²` arbitrarily small, then `K` contains a full one-parameter rotation
subgroup `t ↦ rotAxis u t` around some unit axis `u`. -/
theorem exists_circle_of_small {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (hKc : IsClosed (K : Set (Matrix.specialUnitaryGroup F2 ℂ)))
    (hneg : MemQ K ⟨-1, 0, 0, 0⟩)
    (hsmall : ∀ ε > 0, ∃ b, MemQ K b ∧ 0 < 1 - b.re ^ 2 ∧ 1 - b.re ^ 2 < ε) :
    ∃ (u : Fin 3 → ℝ) (hu : normSq3 u = 1), ∀ t : ℝ, rotAxisSU u hu t ∈ K := by
  have hseq : ∀ n : ℕ, ∃ b : ℍ[ℝ], MemQ K b ∧ 0 ≤ b.re ∧ 0 < 1 - b.re ^ 2 ∧
      1 - b.re ^ 2 < (1 / ((n : ℝ) + 1)) ^ 2 := by
    intro n
    obtain ⟨b, hb, hbpos, hblt⟩ := hsmall ((1 / ((n : ℝ) + 1)) ^ 2) (by positivity)
    rcases le_total 0 b.re with h | h
    · exact ⟨b, hb, h, hbpos, hblt⟩
    · exact ⟨-b, MemQ.neg hneg hb, by simpa using h, by simpa using hbpos, by simpa using hblt⟩
  choose b hbK hbre hbpos hblt using hseq
  set σ : ℕ → ℝ := fun n => Real.sqrt (1 - (b n).re ^ 2) with hσ
  set α : ℕ → ℝ := fun n => Real.arcsin (σ n) with hα
  set u : ℕ → Fin 3 → ℝ :=
    fun n => ![(b n).imI / σ n, (b n).imJ / σ n, (b n).imK / σ n] with hu
  have hrep : ∀ n, quatMat (b n) = rotAxis (u n) (α n) ∧ normSq3 (u n) = 1 := fun n =>
    quatMat_eq_rotAxis (hbK n).normSq_eq_one (hbre n) (hbpos n)
  have hσpos : ∀ n, 0 < σ n := fun n => Real.sqrt_pos.2 (hbpos n)
  have hαdef : ∀ n, α n = Real.arcsin (σ n) := fun n => rfl
  have hσdef : ∀ n, σ n = Real.sqrt (1 - (b n).re ^ 2) := fun n => rfl
  clear_value u α σ
  have hσlt : ∀ n, σ n < 1 / ((n : ℝ) + 1) := fun n => by
    have := Real.sqrt_lt_sqrt (hbpos n).le (hblt n)
    rwa [Real.sqrt_sq (by positivity), ← hσdef] at this
  have hαpos : ∀ n, 0 < α n := fun n => by rw [hαdef]; exact Real.arcsin_pos.2 (hσpos n)
  have hσlim : Tendsto σ atTop (𝓝 0) :=
    squeeze_zero (fun n => (hσpos n).le) (fun n => (hσlt n).le)
      tendsto_one_div_add_atTop_nhds_zero_nat
  have hαlim : Tendsto α atTop (𝓝 0) := by
    have := (Real.continuous_arcsin.tendsto 0).comp hσlim
    rw [Real.arcsin_zero] at this
    exact this.congr fun n => (hαdef n).symm
  have hScpt : IsCompact {v : Fin 3 → ℝ | normSq3 v = 1} := by
    refine (isCompact_univ_pi fun _ => isCompact_Icc (a := (-1 : ℝ)) (b := 1)).of_isClosed_subset
      (isClosed_eq continuous_normSq3 continuous_const) ?_
    intro v hv
    simp only [Set.mem_ofPred_eq] at hv
    simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
    intro i
    have h := norm_le_one_of_normSq3 hv
    have hi := norm_le_pi_norm v i
    rw [Real.norm_eq_abs] at hi
    exact abs_le.1 (hi.trans h)
  obtain ⟨u₀, hu₀, φ, hφ, hlim⟩ := hScpt.tendsto_subseq (x := u) (fun n => (hrep n).2)
  simp only [Set.mem_ofPred_eq] at hu₀
  refine ⟨u₀, hu₀, fun t => ?_⟩
  obtain ⟨m, hm⟩ : ∃ m : ℕ → ℤ, ∀ n, m n = ⌊t / α (φ n)⌋ := ⟨_, fun _ => rfl⟩
  have hmem : ∀ n, (⟨rotAxis (u (φ n)) ((m n : ℝ) * α (φ n)),
      rotAxis_mem_specialUnitaryGroup (hrep (φ n)).2 _⟩ :
      Matrix.specialUnitaryGroup F2 ℂ) ∈ K := by
    intro n
    obtain ⟨W, hW, hWe⟩ := hbK (φ n)
    have hW' : W = rotAxisSU (u (φ n)) (hrep (φ n)).2 (α (φ n)) :=
      Subtype.ext (hWe.trans (hrep (φ n)).1)
    have := zpow_mem hW (m n)
    rw [hW', rotAxisSU_zpow] at this
    exact this
  have hαφ : Tendsto (α ∘ φ) atTop (𝓝 0) := hαlim.comp hφ.tendsto_atTop
  have hmα : Tendsto (fun n => (m n : ℝ) * α (φ n)) atTop (𝓝 t) := by
    have hle : ∀ n, (m n : ℝ) * α (φ n) ≤ t := fun n => by
      have h := Int.floor_le (t / α (φ n))
      rw [← hm n] at h
      calc (m n : ℝ) * α (φ n) ≤ t / α (φ n) * α (φ n) :=
            mul_le_mul_of_nonneg_right h (hαpos _).le
        _ = t := div_mul_cancel₀ t (hαpos _).ne'
    have hge : ∀ n, t - α (φ n) ≤ (m n : ℝ) * α (φ n) := fun n => by
      have h := Int.lt_floor_add_one (t / α (φ n))
      rw [← hm n, div_lt_iff₀ (hαpos _)] at h
      linarith
    have hlow : Tendsto (fun n => t - α (φ n)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds (x := t)).sub hαφ
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds hge hle
  have hconv : Tendsto (fun n => rotAxis (u (φ n)) ((m n : ℝ) * α (φ n))) atTop
      (𝓝 (rotAxis u₀ t)) :=
    tendsto_rotAxis hlim hmα
  have hconv' : Tendsto (fun n => (⟨rotAxis (u (φ n)) ((m n : ℝ) * α (φ n)),
      rotAxis_mem_specialUnitaryGroup (hrep (φ n)).2 _⟩ : Matrix.specialUnitaryGroup F2 ℂ))
      atTop (𝓝 (rotAxisSU u₀ hu₀ t)) :=
    tendsto_subtype_rng.2 hconv
  exact hKc.mem_of_tendsto hconv' (Eventually.of_forall hmem)

theorem rotAxis_ex_quarter : rotAxis ex (Real.pi / 4) = quatMat qX := by
  rw [rotAxis, quatMat, qX, Real.cos_pi_div_four, Real.sin_pi_div_four, rt_eq_sqrt_two_div_two]
  simp [ex]

theorem rotAxis_ey_quarter : rotAxis ey (Real.pi / 4) = quatMat qY := by
  rw [rotAxis, quatMat, qY, Real.cos_pi_div_four, Real.sin_pi_div_four, rt_eq_sqrt_two_div_two]
  simp [ey]

theorem rotAxis_ez_quarter : rotAxis ez (Real.pi / 4) = quatMat qS := by
  rw [rotAxis, quatMat, qS, Real.cos_pi_div_four, Real.sin_pi_div_four, rt_eq_sqrt_two_div_two]
  simp [ez]

/-- A closed subgroup of `SU(2)` containing `Ĉ₁` and a one-parameter rotation subgroup is all of
`SU(2)`: a quarter turn of `Ĉ₁` around the coordinate axis least aligned with the rotation axis
`u` produces a second axis `u₂` with `u · u₂ = u_i² ≤ 1/3`, and two such axes generate. -/
theorem eq_top_of_circle {K : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (hK : cliffordSU2 ≤ K) {u : Fin 3 → ℝ} (hu : normSq3 u = 1)
    (hcirc : ∀ t : ℝ, rotAxisSU u hu t ∈ K) : K = ⊤ := by
  have hsum := hu
  rw [normSq3_eq] at hsum
  have finish : ∀ (e : Fin 3 → ℝ) (he : normSq3 e = 1),
      rotAxisSU e he (Real.pi / 4) ∈ K → (dot3 e u) ^ 2 ≤ 1 / 3 → K = ⊤ := by
    intro e he hω hd
    set ω := rotAxisSU e he (Real.pi / 4)
    have hu₂ : normSq3 (adjAct ω u) = 1 := by rw [normSq3_adjAct, hu]
    have hcirc₂ : ∀ t, rotAxisSU (adjAct ω u) hu₂ t ∈ K := fun t => by
      have h := K.mul_mem (K.mul_mem hω (hcirc t)) (K.inv_mem hω)
      rwa [conj_rotAxisSU] at h
    have hdot : dot3 u (adjAct ω u) = (dot3 e u) ^ 2 := by
      rw [dot3_adjAct_rotAxisSU he hu, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
        Real.cos_pi_div_two]
      ring
    exact su2_eq_top_of_two_axes hu hu₂ hcirc hcirc₂ (by
      rw [hdot]
      nlinarith [sq_nonneg (dot3 e u)])
  by_cases h0 : u 0 ^ 2 ≤ 1 / 3
  · exact finish ex normSq3_ex ((memQ_qX.mono hK).mem rotAxis_ex_quarter)
      (by simpa [dot3, ex] using h0)
  by_cases h1 : u 1 ^ 2 ≤ 1 / 3
  · exact finish ey normSq3_ey ((memQ_qY.mono hK).mem rotAxis_ey_quarter)
      (by simpa [dot3, ey] using h1)
  · exact finish ez normSq3_ez ((memQ_qS.mono hK).mem rotAxis_ez_quarter)
      (by simp [dot3, ez]; linarith [not_le.mp h0, not_le.mp h1])

/-- **Theorem 6.9 for one qubit, closure form.** Let `G ≤ SU(2)` contain the single-qubit
determinant-one Clifford group `Ĉ₁ = ⟨H, S⟩` and one further element `W ∉ Ĉ₁`. Then the closure
of `G` is all of `SU(2)`. -/
theorem topologicalClosure_eq_top_of_cliffordSU2_le
    {G : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)} (hG : cliffordSU2 ≤ G)
    {W : Matrix.specialUnitaryGroup F2 ℂ} (hWG : W ∈ G) (hW : W ∉ cliffordSU2) :
    G.topologicalClosure = ⊤ := by
  set K := G.topologicalClosure
  have hKc : IsClosed (K : Set (Matrix.specialUnitaryGroup F2 ℂ)) :=
    G.isClosed_topologicalClosure
  have hGK : G ≤ K := G.le_topologicalClosure
  have hK : cliffordSU2 ≤ K := hG.trans hGK
  obtain ⟨q, hq, hWq⟩ := exists_quatMat W
  obtain ⟨o, ho, hcov⟩ := exists_memQ_cover q hq
  have hqK : MemQ K q := ⟨W, hGK hWG, hWq⟩
  have haK : MemQ K (star o * q) := (ho.mono hK).starQ.mul hqK
  have hsmall : 1 - (star o * q).re ^ 2 ≤ 7 / 25 := by linarith
  have hpos : 0 < 1 - (star o * q).re ^ 2 := by
    by_contra hle
    have hn := haK.normSq_eq_one
    rw [normSq_eq_sum] at hn
    generalize hA : star o * q = a at hn hle
    have hI : a.imI = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK])
    have hJ : a.imJ = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK])
    have hK' : a.imK = 0 := pow_eq_zero_iff two_ne_zero |>.1 (by
      nlinarith [sq_nonneg a.imI, sq_nonneg a.imJ, sq_nonneg a.imK])
    have hre : (a.re - 1) * (a.re + 1) = 0 := by
      rw [hI, hJ, hK'] at hn
      linear_combination hn
    have haC : MemQ cliffordSU2 a := by
      rcases mul_eq_zero.1 hre with h | h
      · exact MemQ.one.congr (Quaternion.ext _ _ (by simp; linarith) (by simp [hI])
          (by simp [hJ]) (by simp [hK']))
      · exact memQ_negOne.congr (Quaternion.ext _ _ (by simp; linarith) (by simp [hI])
          (by simp [hJ]) (by simp [hK']))
    have hqC : MemQ cliffordSU2 q := (ho.mul haC).congr (by
      rw [← hA, ← mul_assoc, Quaternion.self_mul_star, ho.normSq_eq_one]
      simp)
    exact hW (hqC.mem hWq)
  obtain ⟨u, hu, hcirc⟩ := exists_circle_of_small hKc (memQ_negOne.mono hK)
    (fun ε hε => exists_small hK haK hpos hsmall hε)
  exact eq_top_of_circle hK hu hcirc

/-- **Gottesman, Theorem 6.9, for one qubit.** Every subgroup `G ≤ SU(2)` that strictly contains
the determinant-one single-qubit Clifford group `Ĉ₁ = ⟨H, S⟩` is dense in `SU(2)`. -/
theorem dense_of_cliffordSU2_lt {G : Subgroup (Matrix.specialUnitaryGroup F2 ℂ)}
    (h : cliffordSU2 < G) : Dense (G : Set (Matrix.specialUnitaryGroup F2 ℂ)) := by
  obtain ⟨W, hWG, hW⟩ := exists_mem_notMem_of_lt h
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
    topologicalClosure_eq_top_of_cliffordSU2_le h.le hWG hW]
  rfl

/-- **Clifford plus any one non-Clifford gate is universal on one qubit**: for every
`W ∈ SU(2) \ Ĉ₁`, the subgroup generated by `H`, `S` and `W` is dense in `SU(2)`. -/
theorem dense_closure_insert_of_not_mem {W : Matrix.specialUnitaryGroup F2 ℂ}
    (hW : W ∉ cliffordSU2) :
    Dense (Subgroup.closure {su2HSU, su2SSU, W} : Set (Matrix.specialUnitaryGroup F2 ℂ)) := by
  have hle : cliffordSU2 ≤ Subgroup.closure {su2HSU, su2SSU, W} :=
    Subgroup.closure_mono (by intro x hx; simp only [Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx ⊢; tauto)
  have hW' : W ∈ Subgroup.closure {su2HSU, su2SSU, W} := Subgroup.subset_closure (by simp)
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe,
    topologicalClosure_eq_top_of_cliffordSU2_le hle hW' hW]
  rfl

end Density

/-! ### Multi-qubit lift: Theorem 6.9 for any single-qubit non-Clifford gate -/

section MultiQubit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Global phases lie in the Clifford group. -/
theorem phase_mem_clifford {U : Matrix.unitaryGroup (ι → F2) ℂ} {μ : ℂ}
    (hU : (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1) : U ∈ Clifford ι :=
  Clifford.mem_hierarchy_two_iff.1
    (Clifford.hierarchy_mono (k := 0) (l := 2) (by norm_num) (Clifford.mem_hierarchy_zero_iff.2
      ⟨μ, hU⟩))

/-- A phase multiple of a Clifford unitary is Clifford. -/
theorem smul_mem_clifford {U C : Matrix.unitaryGroup (ι → F2) ℂ} {μ : ℂ} (hC : C ∈ Clifford ι)
    (hU : (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • (C : Matrix (ι → F2) (ι → F2) ℂ)) :
    U ∈ Clifford ι := by
  have h1 : ((U * C⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      μ • 1 := by
    change (U : Matrix (ι → F2) (ι → F2) ℂ) * star (C : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1
    rw [hU, Matrix.smul_mul, Unitary.mul_star_self_of_mem C.property]
  have := (Clifford ι).mul_mem (phase_mem_clifford h1) hC
  simpa using this

/-- The single-qubit determinant-one Clifford group acts by Clifford unitaries on every qubit. -/
theorem onSite_mem_clifford_of_mem_cliffordSU2 (j : ι) {W : Matrix.specialUnitaryGroup F2 ℂ}
    (hW : W ∈ cliffordSU2) :
    (⟨Qubit.onSite j W.val, onSite_mem_unitaryGroup j W.property.1⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
  induction hW using Subgroup.closure_induction with
  | mem x hx =>
    rcases hx with rfl | rfl
    · refine smul_mem_clifford (Clifford.hadamard_mem_clifford j) (μ := -Complex.I) ?_
      change Qubit.onSite j su2H = -Complex.I • Clifford.hadamard j
      rw [su2H, onSite_smul]
      rfl
    · exact Clifford.phaseGate_mem_clifford j
  | one =>
    have h : (⟨Qubit.onSite j (1 : Matrix.specialUnitaryGroup F2 ℂ).val,
        onSite_mem_unitaryGroup j (1 : Matrix.specialUnitaryGroup F2 ℂ).property.1⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) = 1 := Subtype.ext (Qubit.onSite_one j)
    rw [h]
    exact (Clifford ι).one_mem
  | mul x y _ _ hx hy =>
    have h : (⟨Qubit.onSite j (x * y).val, onSite_mem_unitaryGroup j (x * y).property.1⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) =
        ⟨Qubit.onSite j x.val, onSite_mem_unitaryGroup j x.property.1⟩ *
          ⟨Qubit.onSite j y.val, onSite_mem_unitaryGroup j y.property.1⟩ :=
      Subtype.ext (Qubit.onSite_mul j x.val y.val).symm
    rw [h]
    exact (Clifford ι).mul_mem hx hy
  | inv x _ hx =>
    have h : (⟨Qubit.onSite j x⁻¹.val, onSite_mem_unitaryGroup j x⁻¹.property.1⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) =
        (⟨Qubit.onSite j x.val, onSite_mem_unitaryGroup j x.property.1⟩)⁻¹ :=
      Subtype.ext (Qubit.onSite_conjTranspose j x.val).symm
    rw [h]
    exact (Clifford ι).inv_mem hx

private theorem onSite_apply' (j : ι) (K : Matrix F2 F2 ℂ) (t s : ι → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  unfold Qubit.onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

omit [Fintype ι] in
private theorem comp_swap_comp_swap (a b : ι) (t : ι → F2) :
    (t ∘ Equiv.swap a b) ∘ Equiv.swap a b = t := by
  funext i
  simp [Equiv.swap_apply_self]

private theorem swap_mul_apply (a b : ι) (M : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) :
    (Clifford.swap a b * M) t s = M (t ∘ Equiv.swap a b) s := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (t ∘ Equiv.swap a b)]
  · simp [Clifford.swap, comp_swap_comp_swap]
  · intro x _ hx
    have : ¬ t = x ∘ Equiv.swap a b := by
      intro h
      apply hx
      rw [h, comp_swap_comp_swap]
    simp [Clifford.swap, this]
  · simp

private theorem mul_swap_apply (a b : ι) (M : Matrix (ι → F2) (ι → F2) ℂ) (t s : ι → F2) :
    (M * Clifford.swap a b) t s = M t (s ∘ Equiv.swap a b) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (s ∘ Equiv.swap a b)]
  · simp [Clifford.swap]
  · intro x _ hx
    simp [Clifford.swap, hx]
  · simp

/-- Conjugation by the swap of qubits `a` and `b` moves a single-qubit gate from `a` to `b`. -/
theorem swap_mul_onSite_mul_swap (a b : ι) (K : Matrix F2 F2 ℂ) :
    Clifford.swap a b * Qubit.onSite a K * Clifford.swap a b = Qubit.onSite b K := by
  ext t s
  rw [mul_swap_apply, swap_mul_apply, onSite_apply', onSite_apply']
  simp only [Function.comp_apply, Equiv.swap_apply_left]
  congr 1
  apply propext
  constructor
  · intro h i hi
    by_cases hia : i = a
    · subst hia
      by_cases hab : i = b
      · exact absurd hab hi
      · have := h b (Ne.symm hab)
        rwa [Equiv.swap_apply_right] at this
    · have := h (Equiv.swap a b i) (by
        intro h'
        apply hi
        rw [← Equiv.swap_apply_self a b i, h', Equiv.swap_apply_left])
      rwa [Equiv.swap_apply_self] at this
  · intro h i hi
    exact h _ (by
      intro h'
      apply hi
      rw [← Equiv.swap_apply_self a b i, h', Equiv.swap_apply_right])

/-- The swap gate as a Clifford unitary: a product of three `CNOT`s. -/
noncomputable def swapUnitary {a b : ι} (h : a ≠ b) : Matrix.unitaryGroup (ι → F2) ℂ :=
  ⟨Clifford.cnot a b, Clifford.cnot_mem_unitaryGroup h⟩ *
    ⟨Clifford.cnot b a, Clifford.cnot_mem_unitaryGroup h.symm⟩ *
    ⟨Clifford.cnot a b, Clifford.cnot_mem_unitaryGroup h⟩

theorem coe_swapUnitary {a b : ι} (h : a ≠ b) :
    (swapUnitary h : Matrix (ι → F2) (ι → F2) ℂ) = Clifford.swap a b :=
  (Clifford.swap_eq a b h).symm

theorem swapUnitary_mem_clifford {a b : ι} (h : a ≠ b) : swapUnitary h ∈ Clifford ι :=
  (Clifford ι).mul_mem ((Clifford ι).mul_mem (GateTeleportation.cnot_mem_clifford h)
    (GateTeleportation.cnot_mem_clifford h.symm)) (GateTeleportation.cnot_mem_clifford h)

/-- Every unitary is a phase times a special unitary. -/
theorem exists_phase_root {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    (U : Matrix.unitaryGroup n ℂ) :
    ∃ μ : ℂ, ‖μ‖ = 1 ∧ μ⁻¹ • (U : Matrix n n ℂ) ∈ Matrix.specialUnitaryGroup n ℂ := by
  have hpos : 0 < Fintype.card n := Fintype.card_pos
  have hdet_norm : ‖U.val.det‖ = 1 := by
    have h := congrArg Matrix.det (Matrix.mem_unitaryGroup_iff'.mp U.property)
    rw [Matrix.det_mul, Matrix.det_one, Matrix.star_eq_conjTranspose,
      Matrix.det_conjTranspose, Complex.star_def, Complex.conj_mul'] at h
    exact_mod_cast (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
      (by exact_mod_cast h)
  obtain ⟨μ, hμ⟩ := IsAlgClosed.exists_pow_nat_eq U.val.det hpos
  have hμn : ‖μ‖ = 1 := by
    have h : ‖μ‖ ^ Fintype.card n = 1 := by rw [← norm_pow, hμ, hdet_norm]
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) hpos.ne').mp h
  refine ⟨μ, hμn, ?_⟩
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      show star μ⁻¹ * μ⁻¹ = 1 by
        rw [star_inv₀, ← mul_inv, Complex.star_def, Complex.conj_mul', hμn]; simp,
      one_smul]
    exact Matrix.mem_unitaryGroup_iff'.mp U.property
  · rw [Matrix.det_smul, inv_pow, hμ, inv_mul_cancel₀]
    intro h
    rw [h] at hdet_norm
    simp at hdet_norm

/-- A phase multiple of a unitary matrix is unitary. -/
theorem smul_mem_unitaryGroup {n : Type*} [Fintype n] [DecidableEq n] {A : Matrix n n ℂ}
    {μ : ℂ} (hμ : ‖μ‖ = 1) (hA : A ∈ Matrix.unitaryGroup n ℂ) :
    μ • A ∈ Matrix.unitaryGroup n ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.star_def, Complex.mul_conj', hμ]
  have := Matrix.mem_unitaryGroup_iff.mp hA
  rw [Matrix.star_eq_conjTranspose] at this
  rw [this]
  simp

/-- The phase-extension of a subgroup `K` of `SU(2^n)`: all `μ • W` with `|μ| = 1`, `W ∈ K`. -/
def phaseExt (K : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)) :
    Subgroup (Matrix.unitaryGroup (ι → F2) ℂ) where
  carrier := {W | ∃ μ : ℂ, ‖μ‖ = 1 ∧ ∃ W' ∈ K,
    (W : Matrix (ι → F2) (ι → F2) ℂ) = μ • (W' : Matrix (ι → F2) (ι → F2) ℂ)}
  mul_mem' := by
    rintro W V ⟨μ, hμ, W', hW', hW⟩ ⟨ν, hν, V', hV', hV⟩
    refine ⟨μ * ν, by rw [norm_mul, hμ, hν, one_mul], W' * V', K.mul_mem hW' hV', ?_⟩
    change (W : Matrix (ι → F2) (ι → F2) ℂ) * V = (μ * ν) • (W'.val * V'.val)
    rw [hW, hV, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  one_mem' := ⟨1, norm_one, 1, K.one_mem, by simp⟩
  inv_mem' := by
    rintro W ⟨μ, hμ, W', hW', hW⟩
    refine ⟨star μ, by rw [norm_star, hμ], W'⁻¹, K.inv_mem hW', ?_⟩
    change star (W : Matrix (ι → F2) (ι → F2) ℂ) = star μ • star W'.val
    rw [hW, StarModule.star_smul]

/-- If a subgroup of `SU(2^n)` contains the Clifford unitaries of determinant one, its phase
extension contains the Clifford group. -/
theorem clifford_le_phaseExt {K : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)}
    (hC : ∀ U : Matrix.specialUnitaryGroup (ι → F2) ℂ,
      specialUnitaryToUnitary ι U ∈ Clifford ι → U ∈ K) : Clifford ι ≤ phaseExt K := by
  intro C hCmem
  obtain ⟨μ, hμ, hsu⟩ := exists_phase_root C
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  refine ⟨μ, hμ, ⟨μ⁻¹ • C.val, hsu⟩, hC _ ?_, ?_⟩
  · exact smul_mem_clifford hCmem rfl
  · change (C : Matrix (ι → F2) (ι → F2) ℂ) = μ • μ⁻¹ • (C : Matrix (ι → F2) (ι → F2) ℂ)
    rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]

/-- If a subgroup of `SU(2^n)` contains the Clifford unitaries of determinant one, among them the
phases of determinant one, its phase extension adds nothing of determinant one. -/
theorem mem_of_mem_phaseExt {K : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)}
    (hC : ∀ U : Matrix.specialUnitaryGroup (ι → F2) ℂ,
      specialUnitaryToUnitary ι U ∈ Clifford ι → U ∈ K)
    {W : Matrix.specialUnitaryGroup (ι → F2) ℂ}
    (hW : specialUnitaryToUnitary ι W ∈ phaseExt K) : W ∈ K := by
  obtain ⟨μ, hμ, W', hW'K, hWeq⟩ := hW
  change W.val = μ • W'.val at hWeq
  have hdet : μ ^ Fintype.card (ι → F2) = 1 := by
    have h := congrArg Matrix.det hWeq
    rw [Matrix.det_smul, (Matrix.mem_specialUnitaryGroup_iff.1 W.property).2,
      (Matrix.mem_specialUnitaryGroup_iff.1 W'.property).2, mul_one] at h
    exact h.symm
  have hZ : μ • (1 : Matrix (ι → F2) (ι → F2) ℂ) ∈ Matrix.specialUnitaryGroup (ι → F2) ℂ :=
    Matrix.mem_specialUnitaryGroup_iff.2
      ⟨smul_mem_unitaryGroup hμ (Matrix.unitaryGroup _ ℂ).one_mem,
        by rw [Matrix.det_smul, Matrix.det_one, mul_one, hdet]⟩
  have hWeq' : W = ⟨μ • 1, hZ⟩ * W' := by
    apply Subtype.ext
    change W.val = μ • 1 * W'.val
    rw [Matrix.smul_mul, Matrix.one_mul, hWeq]
  rw [hWeq']
  exact K.mul_mem (hC _ (phase_mem_clifford rfl)) hW'K

/-- **Gottesman, Theorem 6.9, with a single-qubit extra gate.** Let `G ≤ SU(2^n)` contain every
determinant-one Clifford unitary (`Ĉ_n ⊆ G`), and the gate `V` on some qubit `j`, where
`V ∈ SU(2)` is not in the single-qubit Clifford group `Ĉ₁`. Then `G` is dense in `SU(2^n)`. -/
theorem dense_of_clifford_le_of_onSite
    {G : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)}
    (hC : ∀ U : Matrix.specialUnitaryGroup (ι → F2) ℂ,
      (⟨U.val, U.property.1⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι → U ∈ G)
    {j : ι} {V : Matrix.specialUnitaryGroup F2 ℂ} (hV : V ∉ cliffordSU2)
    (hVG : (⟨Qubit.onSite j V.val, onSite_mem_specialUnitaryGroup j V.property⟩ :
      Matrix.specialUnitaryGroup (ι → F2) ℂ) ∈ G) :
    Dense (G : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) := by
  set K := G.topologicalClosure with hKdef
  have hGK : G ≤ K := G.le_topologicalClosure
  have hKc : IsClosed (K : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) :=
    G.isClosed_topologicalClosure
  -- Step 1: every gate `onSite j W`, `W ∈ SU(2)`, lies in `K`.
  let φ : Matrix.specialUnitaryGroup F2 ℂ →* Matrix.specialUnitaryGroup (ι → F2) ℂ :=
    { toFun := fun v => ⟨Qubit.onSite j v.val, onSite_mem_specialUnitaryGroup j v.property⟩
      map_one' := Subtype.ext (Qubit.onSite_one j)
      map_mul' := fun v w => Subtype.ext (Qubit.onSite_mul j v.val w.val).symm }
  have hφc : Continuous φ := ((continuous_onSite j).comp continuous_subtypeVal).subtype_mk _
  have hcl : cliffordSU2 ≤ G.comap φ := fun W hW =>
    hC (φ W) (onSite_mem_clifford_of_mem_cliffordSU2 j hW)
  have honSite : ∀ W : Matrix.specialUnitaryGroup F2 ℂ, φ W ∈ K := by
    intro W
    have htop := topologicalClosure_eq_top_of_cliffordSU2_le hcl (W := V) hVG hV
    have hW : W ∈ closure ((G.comap φ : Subgroup _) : Set (Matrix.specialUnitaryGroup F2 ℂ)) := by
      rw [← Subgroup.topologicalClosure_coe, htop]
      trivial
    have h := image_closure_subset_closure_image hφc ⟨W, hW, rfl⟩
    refine closure_mono ?_ h
    rintro _ ⟨x, hx, rfl⟩
    exact hx
  -- Step 2: the phase extension of `K` contains the Clifford group and every `T` gate.
  set Φ := phaseExt K
  have hCliff : Clifford ι ≤ Φ := clifford_le_phaseExt fun U hU => hGK (hC U hU)
  have hT : ∀ k : ι, (⟨Clifford.tGate k, Clifford.tGate_mem_unitaryGroup k⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Φ := by
    have hTj : (⟨Clifford.tGate j, Clifford.tGate_mem_unitaryGroup j⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) ∈ Φ :=
      ⟨1, norm_one, φ su2TSU, honSite su2TSU, by
        change Clifford.tGate j = (1 : ℂ) • Qubit.onSite j su2T
        rw [one_smul]
        rfl⟩
    intro k
    by_cases hjk : j = k
    · subst hjk
      exact hTj
    · have hsw := hCliff (swapUnitary_mem_clifford hjk)
      have h := Φ.mul_mem (Φ.mul_mem hsw hTj) hsw
      have heq : swapUnitary hjk * ⟨Clifford.tGate j, Clifford.tGate_mem_unitaryGroup j⟩ *
          swapUnitary hjk = ⟨Clifford.tGate k, Clifford.tGate_mem_unitaryGroup k⟩ := by
        apply Subtype.ext
        change (swapUnitary hjk : Matrix (ι → F2) (ι → F2) ℂ) * Clifford.tGate j *
          swapUnitary hjk = Clifford.tGate k
        rw [coe_swapUnitary, Clifford.tGate, Clifford.tGate, Clifford.rot, Clifford.rot,
          swap_mul_onSite_mul_swap]
      rwa [heq] at h
  have hCT : cliffordTSubgroup ι ≤ Φ := by
    rw [cliffordTSubgroup, Subgroup.closure_le]
    rintro U ((⟨k, rfl⟩ | ⟨k, rfl⟩) | ⟨c, t, hct, rfl⟩)
    · exact hCliff (Clifford.hadamard_mem_clifford k)
    · exact hT k
    · exact hCliff (GateTeleportation.cnot_mem_clifford hct)
  -- Step 3: the determinant-one `Clifford + T` subgroup lies in `K`.
  have hCTK : cliffordTSpecialSubgroup ι ≤ K := fun W hW =>
    mem_of_mem_phaseExt (fun U hU => hGK (hC U hU)) (hCT hW)
  -- Step 4: density of `Clifford + T`.
  rw [dense_iff_closure_eq, ← Subgroup.topologicalClosure_coe, ← hKdef, Set.eq_univ_iff_forall]
  intro U
  have hU := cliffordT_dense_specialUnitaryGroup (ι := ι) U
  have hsub : U ∈ closure (K : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) :=
    closure_mono (show (cliffordTSpecialSubgroup ι : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ))
      ⊆ K from fun x hx => hCTK hx) hU
  rwa [hKc.closure_eq] at hsub


/-- **Gottesman, Theorem 6.9, single-qubit extra gate, determinant-one form**, with the
non-Clifford hypothesis stated in the multi-qubit Clifford group: if `G ≤ SU(2^n)` contains
`Ĉ_n` and a gate `onSite j V` (`V ∈ SU(2)`) that is not Clifford, then `G` is dense. -/
theorem dense_of_clifford_le_of_onSite_not_mem_clifford
    {G : Subgroup (Matrix.specialUnitaryGroup (ι → F2) ℂ)}
    (hC : ∀ U : Matrix.specialUnitaryGroup (ι → F2) ℂ,
      (⟨U.val, U.property.1⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι → U ∈ G)
    {j : ι} {V : Matrix.specialUnitaryGroup F2 ℂ}
    (hV : (⟨Qubit.onSite j V.val, onSite_mem_unitaryGroup j V.property.1⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι)
    (hVG : (⟨Qubit.onSite j V.val, onSite_mem_specialUnitaryGroup j V.property⟩ :
      Matrix.specialUnitaryGroup (ι → F2) ℂ) ∈ G) :
    Dense (G : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) :=
  dense_of_clifford_le_of_onSite hC (fun h => hV (onSite_mem_clifford_of_mem_cliffordSU2 j h)) hVG

/-- **Gottesman, Theorem 6.9, single-qubit extra gate, unitary form.** Let `G ≤ U(2^n)` contain
the Clifford group (which contains all global phases) and a single-qubit gate `onSite j V`,
`V ∈ U(2)`, that is not Clifford. Then `G` is dense in `U(2^n)`. -/
theorem dense_unitary_of_clifford_le_of_onSite
    {G : Subgroup (Matrix.unitaryGroup (ι → F2) ℂ)} (hCG : Clifford ι ≤ G)
    {j : ι} {V : Matrix.unitaryGroup F2 ℂ}
    (hV : (⟨Qubit.onSite j V.val, onSite_mem_unitaryGroup j V.property⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι)
    (hVG : (⟨Qubit.onSite j V.val, onSite_mem_unitaryGroup j V.property⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ G) :
    Dense (G : Set (Matrix.unitaryGroup (ι → F2) ℂ)) := by
  set G' := G.comap (specialUnitaryToUnitary ι)
  obtain ⟨μ, hμ, hsu⟩ := exists_phase_root V
  have hμ0 : μ ≠ 0 := by rintro rfl; simp at hμ
  set V' : Matrix.specialUnitaryGroup F2 ℂ := ⟨μ⁻¹ • V.val, hsu⟩
  have hμinv : ‖μ⁻¹‖ = 1 := by rw [norm_inv, hμ, inv_one]
  have hphase : (⟨μ⁻¹ • 1, smul_mem_unitaryGroup hμinv (Matrix.unitaryGroup _ ℂ).one_mem⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := phase_mem_clifford rfl
  have hV'eq : (⟨Qubit.onSite j V'.val, onSite_mem_unitaryGroup j V'.property.1⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) =
      ⟨μ⁻¹ • 1, smul_mem_unitaryGroup hμinv (Matrix.unitaryGroup _ ℂ).one_mem⟩ *
        ⟨Qubit.onSite j V.val, onSite_mem_unitaryGroup j V.property⟩ := by
    apply Subtype.ext
    change Qubit.onSite j (μ⁻¹ • V.val) = μ⁻¹ • 1 * Qubit.onSite j V.val
    rw [onSite_smul, Matrix.smul_mul, Matrix.one_mul]
  have hV' : V' ∉ cliffordSU2 := by
    intro h
    apply hV
    refine smul_mem_clifford (onSite_mem_clifford_of_mem_cliffordSU2 j h) (μ := μ) ?_
    change Qubit.onSite j V.val = μ • Qubit.onSite j (μ⁻¹ • V.val)
    rw [onSite_smul, smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  have hdense : Dense (G' : Set (Matrix.specialUnitaryGroup (ι → F2) ℂ)) := by
    refine dense_of_clifford_le_of_onSite (j := j) (fun U hU => hCG hU) hV' ?_
    change (⟨Qubit.onSite j V'.val, onSite_mem_unitaryGroup j V'.property.1⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ G
    rw [hV'eq]
    exact G.mul_mem (hCG hphase) hVG
  rw [dense_iff_closure_eq, Set.eq_univ_iff_forall]
  intro X
  obtain ⟨ν, hν, hXsu⟩ := exists_phase_root X
  have hν0 : ν ≠ 0 := by rintro rfl; simp at hν
  let ψ : Matrix.specialUnitaryGroup (ι → F2) ℂ → Matrix.unitaryGroup (ι → F2) ℂ :=
    fun g => ⟨ν • g.val, smul_mem_unitaryGroup hν g.property.1⟩
  have hψc : Continuous ψ :=
    ((continuous_const : Continuous fun _ : Matrix.specialUnitaryGroup (ι → F2) ℂ => ν).smul
      continuous_subtypeVal).subtype_mk _
  have hψG : ψ '' (G' : Set _) ⊆ (G : Set _) := by
    rintro _ ⟨g, hg, rfl⟩
    have hph : (⟨ν • 1, smul_mem_unitaryGroup hν (Matrix.unitaryGroup _ ℂ).one_mem⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) ∈ G := hCG (phase_mem_clifford rfl)
    have h := G.mul_mem hph hg
    have heq : (⟨ν • 1, smul_mem_unitaryGroup hν (Matrix.unitaryGroup _ ℂ).one_mem⟩ :
        Matrix.unitaryGroup (ι → F2) ℂ) * specialUnitaryToUnitary ι g = ψ g := by
      apply Subtype.ext
      change ν • 1 * g.val = ν • g.val
      rw [Matrix.smul_mul, Matrix.one_mul]
    rwa [heq] at h
  have hX : X = ψ ⟨ν⁻¹ • X.val, hXsu⟩ := by
    apply Subtype.ext
    change X.val = ν • ν⁻¹ • X.val
    rw [smul_smul, mul_inv_cancel₀ hν0, one_smul]
  rw [hX]
  exact closure_mono hψG (image_closure_subset_closure_image hψc ⟨_, hdense _, rfl⟩)

/-- The Hadamard, phase and `CNOT` gates generate the Clifford group together with the phases. -/
theorem clifford_le_closure_gateSet_union_phases (S : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :
    Clifford ι ≤ Subgroup.closure (Clifford.gateSet ι ∪
      {U | ∃ μ : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1} ∪ S) := by
  intro C hC
  obtain ⟨c, W, hW, hCW⟩ := Clifford.exists_smul_mem_closure_gateSet ⟨C, hC⟩
  have hC' : (C : Matrix (ι → F2) (ι → F2) ℂ) = c • (W : Matrix (ι → F2) (ι → F2) ℂ) := hCW
  have hcWinv : ((C * W⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) =
      c • 1 := by
    change (C : Matrix (ι → F2) (ι → F2) ℂ) * star (W : Matrix (ι → F2) (ι → F2) ℂ) = c • 1
    rw [hC', Matrix.smul_mul, Unitary.mul_star_self_of_mem W.property]
  rw [← inv_mul_cancel_right C W]
  exact mul_mem (Subgroup.subset_closure (Or.inl (Or.inr ⟨c, hcWinv⟩)))
    (Subgroup.closure_mono (fun x hx => Or.inl (Or.inl hx)) hW)

/-- **Clifford gates plus any single-qubit non-Clifford gate are universal**: the subgroup of
`U(2^n)` generated by the Hadamard, phase and `CNOT` gates, the global phases, and one
single-qubit gate `V` on qubit `j` that is not Clifford, is dense in `U(2^n)`. -/
theorem dense_closure_gateSet_insert_onSite {j : ι} {V : Matrix.unitaryGroup F2 ℂ}
    (hV : (⟨Qubit.onSite j V.val, onSite_mem_unitaryGroup j V.property⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∉ Clifford ι) :
    Dense (Subgroup.closure (Clifford.gateSet ι ∪
        {U | ∃ μ : ℂ, (U : Matrix (ι → F2) (ι → F2) ℂ) = μ • 1} ∪
        {⟨Qubit.onSite j V.val, onSite_mem_unitaryGroup j V.property⟩}) :
      Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  dense_unitary_of_clifford_le_of_onSite (clifford_le_closure_gateSet_union_phases _) hV
    (Subgroup.subset_closure (Or.inr rfl))

/-- The `T` gate is not in the single-qubit Clifford group `Ĉ₁`. -/
theorem su2TSU_not_mem_cliffordSU2 : su2TSU ∉ cliffordSU2 := by
  intro h
  have h' := onSite_mem_clifford_of_mem_cliffordSU2 () h
  have heq : (⟨Qubit.onSite () su2TSU.val, onSite_mem_unitaryGroup () su2TSU.property.1⟩ :
      Matrix.unitaryGroup (Unit → F2) ℂ) =
      ⟨Clifford.tGate (), Clifford.tGate_mem_unitaryGroup ()⟩ := by
    apply Subtype.ext
    change Qubit.onSite () su2T = Qubit.onSite () (Qubit.rot (Real.pi / 8))
    rw [su2T]
  rw [heq] at h'
  exact Clifford.tGate_notMem_clifford () h'

/-- Sanity check: the general theorem recovers the single-qubit density of `⟨H, S, T⟩`. -/
theorem dense_closure_cliffordSU2_T :
    Dense (Subgroup.closure {su2HSU, su2SSU, su2TSU} :
      Set (Matrix.specialUnitaryGroup F2 ℂ)) :=
  dense_closure_insert_of_not_mem su2TSU_not_mem_cliffordSU2

end MultiQubit

end Universality
