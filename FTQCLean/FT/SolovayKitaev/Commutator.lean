/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universality
import Mathlib.Analysis.Quaternion

/-!
# Group commutators for the Solovay–Kitaev theorem

This file contains the two analytic ingredients of the Solovay–Kitaev theorem (Gottesman,
Theorem 15.1) in the form used by Dawson and Nielsen:

1. **Part 1 — Group commutator estimates in a C⋆-ring.** For unitaries `a, b` of any C⋆-ring
   (in particular `Matrix n n ℂ` with the `L²` operator norm, i.e. `U(d)` and `SU(d)`), the group
   commutator `[a, b] = a b a⋆ b⋆` satisfies `‖[a, b] - 1‖ = ‖a b - b a‖ ≤ 2 ‖a - 1‖ ‖b - 1‖`,
   and the perturbation bound
   `‖[a', b'] - [a, b]‖ ≤ 2 δ (‖a - 1‖ + ‖b - 1‖ + δ) + 4 δ ‖a - 1‖ ‖b - 1‖`
   whenever `‖a' - a‖, ‖b' - b‖ ≤ δ`. Conversely, `[a, b]` with `‖[a, b] - 1‖ = ε` forces
   `max (‖a - 1‖, ‖b - 1‖) ≥ √(ε / 2)`, so the `√ε` scaling below is optimal.

2. **Part 2 — Balanced commutators of unit quaternions.** The rotations `t + s i` and
   `t + s j` (`t² + s² = 1`) have a commutator with real part `1 - 2 s⁴`. Two unit quaternions
   with equal real part are conjugate (we construct the conjugating unit quaternion explicitly
   as a normalization of `|P|² - Q P`, or of a vector orthogonal to `P` when `Q = -P`). Hence
   every unit quaternion `q` is a commutator `[v, w]` with `‖v - 1‖, ‖w - 1‖ ≤ √‖q - 1‖`:
   choose `s² = ‖q - 1‖ / 2` and conjugate.

3. **Part 3 — Transfer to `SU(2)`.** The map `quatToMat : ℍ → M₂(ℂ)`,
   `q ↦ q₀ I - i (q₁ X + q₂ Y + q₃ Z)` (`Universality.su2OfAxis`), is multiplicative,
   `⋆`-preserving, maps the unit quaternions onto `SU(2)`, and is an isometry for the `L²`
   operator norm. Consequently every `U ∈ SU(2)` is `V W V⁻¹ W⁻¹` with
   `‖V - 1‖, ‖W - 1‖ ≤ √‖U - 1‖` (balanced commutator constant `C = 1`, valid on all of
   `SU(2)`).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Section 15.1; C. M. Dawson and M. A. Nielsen, *The Solovay–Kitaev algorithm*,
Quantum Inf. Comput. 6 (2006), 81–95 (`quant-ph/0505030`), Sections 3 and 4.1; A. Yu. Kitaev,
A. H. Shen, M. N. Vyalyi, *Classical and Quantum Computation*, Section 8.3.

## Main definitions

* `SolovayKitaev.groupComm`: the group commutator `a b a⋆ b⋆` in a C⋆-ring.
* `SolovayKitaev.quatAxisI`, `SolovayKitaev.quatAxisJ`: rotations `t + s i`, `t + s j`.
* `SolovayKitaev.quatToMat`, `SolovayKitaev.quatToSU`: quaternions as `2 × 2` matrices.

## Main statements

* `SolovayKitaev.norm_groupComm_sub_one_le`: `‖[a, b] - 1‖ ≤ 2 ‖a - 1‖ ‖b - 1‖`.
* `SolovayKitaev.norm_groupComm_sub_groupComm_le`: the commutator perturbation lemma.
* `SolovayKitaev.sqrt_half_le_max_of_groupComm`: optimality of the `√ε` scaling.
* `SolovayKitaev.exists_unitary_conj_eq`: unit quaternions with equal real part are conjugate.
* `SolovayKitaev.exists_balanced_groupComm_quat`: balanced commutators in the unit quaternions.
* `SolovayKitaev.norm_quatToMat`: `quatToMat` is an isometry onto its image.
* `SolovayKitaev.su2_exists_balanced_groupComm`: balanced commutator decomposition of `SU(2)`
  with `‖V - 1‖, ‖W - 1‖ ≤ √‖U - 1‖`.
-/

open Matrix
open scoped Matrix.Norms.L2Operator Quaternion

namespace SolovayKitaev

/-! ### Part 1: Group commutator estimates in a C⋆-ring -/

section CStarRing

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E]

/-- The group commutator `[a, b] = a b a⋆ b⋆`; for unitaries `a⋆ = a⁻¹`, so this is the usual
group commutator `a b a⁻¹ b⁻¹`. -/
def groupComm (a b : E) : E :=
  a * b * star a * star b

omit [CStarRing E] in
theorem groupComm_def (a b : E) : groupComm a b = a * b * star a * star b := rfl

omit [CStarRing E] in
theorem groupComm_mem_unitary {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    groupComm a b ∈ unitary E :=
  mul_mem (mul_mem (mul_mem ha hb) (Unitary.star_mem ha)) (Unitary.star_mem hb)

omit [CStarRing E] in
/-- `[a, b] - 1 = (a b - b a) a⋆ b⋆` for unitaries `a, b`. -/
theorem groupComm_sub_one {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    groupComm a b - 1 = (a * b - b * a) * (star a * star b) := by
  have h : b * a * (star a * star b) = 1 := by
    rw [mul_assoc, ← mul_assoc a, Unitary.mul_star_self_of_mem ha, one_mul,
      Unitary.mul_star_self_of_mem hb]
  rw [sub_mul, h, groupComm]
  simp only [mul_assoc]

omit [StarRing E] [CStarRing E] in
/-- The additive commutator `a b - b a` only depends on the displacements `a - 1`, `b - 1`. -/
theorem mul_sub_mul_eq_sub_one (a b : E) :
    a * b - b * a = (a - 1) * (b - 1) - (b - 1) * (a - 1) := by
  noncomm_ring

omit [StarRing E] [CStarRing E] in
/-- `‖a b - b a‖ ≤ 2 ‖a - 1‖ ‖b - 1‖`. -/
theorem norm_mul_sub_mul_le (a b : E) :
    ‖a * b - b * a‖ ≤ 2 * (‖a - 1‖ * ‖b - 1‖) := by
  rw [mul_sub_mul_eq_sub_one]
  calc ‖(a - 1) * (b - 1) - (b - 1) * (a - 1)‖
      ≤ ‖(a - 1) * (b - 1)‖ + ‖(b - 1) * (a - 1)‖ := norm_sub_le _ _
    _ ≤ ‖a - 1‖ * ‖b - 1‖ + ‖b - 1‖ * ‖a - 1‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ = 2 * (‖a - 1‖ * ‖b - 1‖) := by ring

/-- The distance of a group commutator from the identity equals the norm of the additive
commutator: `‖[a, b] - 1‖ = ‖a b - b a‖`. -/
theorem norm_groupComm_sub_one {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    ‖groupComm a b - 1‖ = ‖a * b - b * a‖ := by
  rw [groupComm_sub_one ha hb,
    CStarRing.norm_mul_mem_unitary _ (mul_mem (Unitary.star_mem ha) (Unitary.star_mem hb))]

/-- **Quantitative group commutator lemma** (Dawson–Nielsen, Section 4.1): for unitaries
`a, b`, `‖[a, b] - 1‖ ≤ 2 ‖a - 1‖ ‖b - 1‖`. -/
theorem norm_groupComm_sub_one_le {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    ‖groupComm a b - 1‖ ≤ 2 * (‖a - 1‖ * ‖b - 1‖) := by
  rw [norm_groupComm_sub_one ha hb]
  exact norm_mul_sub_mul_le a b

/-- Products of unitaries are `1`-Lipschitz in each factor:
`‖a b - a' b'‖ ≤ ‖a - a'‖ + ‖b - b'‖`. -/
theorem norm_mul_sub_mul_le_of_unitary {a a' b b' : E} (ha : a ∈ unitary E)
    (hb' : b' ∈ unitary E) :
    ‖a * b - a' * b'‖ ≤ ‖a - a'‖ + ‖b - b'‖ := by
  have h : a * b - a' * b' = a * (b - b') + (a - a') * b' := by noncomm_ring
  rw [h]
  calc ‖a * (b - b') + (a - a') * b'‖ ≤ ‖a * (b - b')‖ + ‖(a - a') * b'‖ := norm_add_le _ _
    _ = ‖b - b'‖ + ‖a - a'‖ := by
        rw [CStarRing.norm_mem_unitary_mul _ ha, CStarRing.norm_mul_mem_unitary _ hb']
    _ = ‖a - a'‖ + ‖b - b'‖ := add_comm _ _

omit [StarRing E] [CStarRing E] in
/-- A product of displacements is stable: `‖x' y' - x y‖ ≤ δ (‖y‖ + δ) + ‖x‖ δ` whenever
`‖x' - x‖ ≤ δ` and `‖y' - y‖ ≤ δ`. -/
theorem norm_mul_sub_mul_le_of_close {x x' y y' : E} {δ : ℝ}
    (hx : ‖x' - x‖ ≤ δ) (hy : ‖y' - y‖ ≤ δ) :
    ‖x' * y' - x * y‖ ≤ δ * (‖y‖ + δ) + ‖x‖ * δ := by
  have h : x' * y' - x * y = (x' - x) * y' + x * (y' - y) := by noncomm_ring
  have hy' : ‖y'‖ ≤ ‖y‖ + δ := by
    calc ‖y'‖ = ‖y + (y' - y)‖ := by rw [add_sub_cancel]
      _ ≤ ‖y‖ + ‖y' - y‖ := norm_add_le _ _
      _ ≤ ‖y‖ + δ := by linarith
  have hδ : 0 ≤ δ := le_trans (norm_nonneg _) hx
  rw [h]
  calc ‖(x' - x) * y' + x * (y' - y)‖ ≤ ‖(x' - x) * y'‖ + ‖x * (y' - y)‖ := norm_add_le _ _
    _ ≤ ‖x' - x‖ * ‖y'‖ + ‖x‖ * ‖y' - y‖ := add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
    _ ≤ δ * (‖y‖ + δ) + ‖x‖ * δ := by
        gcongr

/-- **Perturbation lemma for group commutators** (Dawson–Nielsen, Section 4): if the unitaries
`a', b'` are `δ`-close to the unitaries `a, b`, then
`‖[a', b'] - [a, b]‖ ≤ 2 δ (‖a - 1‖ + ‖b - 1‖ + δ) + 4 δ ‖a - 1‖ ‖b - 1‖`. -/
theorem norm_groupComm_sub_groupComm_le {a a' b b' : E} (ha : a ∈ unitary E)
    (hb : b ∈ unitary E) (ha' : a' ∈ unitary E) (hb' : b' ∈ unitary E) {δ : ℝ}
    (hδa : ‖a' - a‖ ≤ δ) (hδb : ‖b' - b‖ ≤ δ) :
    ‖groupComm a' b' - groupComm a b‖ ≤
      2 * δ * (‖a - 1‖ + ‖b - 1‖ + δ) + 4 * δ * (‖a - 1‖ * ‖b - 1‖) := by
  set K : E := a * b - b * a
  set K' : E := a' * b' - b' * a'
  set P : E := star a * star b
  set P' : E := star a' * star b'
  have hP' : P' ∈ unitary E := mul_mem (Unitary.star_mem ha') (Unitary.star_mem hb')
  have hdiff : groupComm a' b' - groupComm a b = (K' - K) * P' + K * (P' - P) := by
    have h1 := groupComm_sub_one ha' hb'
    have h2 := groupComm_sub_one ha hb
    calc groupComm a' b' - groupComm a b
        = (groupComm a' b' - 1) - (groupComm a b - 1) := by abel
      _ = K' * P' - K * P := by rw [h1, h2]
      _ = (K' - K) * P' + K * (P' - P) := by noncomm_ring
  -- displacements
  have hx : ‖(a' - 1) - (a - 1)‖ ≤ δ := by rwa [sub_sub_sub_cancel_right]
  have hy : ‖(b' - 1) - (b - 1)‖ ≤ δ := by rwa [sub_sub_sub_cancel_right]
  have hK : ‖K' - K‖ ≤ 2 * δ * (‖a - 1‖ + ‖b - 1‖ + δ) := by
    have hK'eq : K' - K =
        ((a' - 1) * (b' - 1) - (a - 1) * (b - 1)) -
          ((b' - 1) * (a' - 1) - (b - 1) * (a - 1)) := by
      simp only [K, K', mul_sub_mul_eq_sub_one a b, mul_sub_mul_eq_sub_one a' b']
      abel
    rw [hK'eq]
    have h1 := norm_mul_sub_mul_le_of_close hx hy
    have h2 := norm_mul_sub_mul_le_of_close hy hx
    calc _ ≤ ‖(a' - 1) * (b' - 1) - (a - 1) * (b - 1)‖ +
          ‖(b' - 1) * (a' - 1) - (b - 1) * (a - 1)‖ := norm_sub_le _ _
      _ ≤ (δ * (‖b - 1‖ + δ) + ‖a - 1‖ * δ) + (δ * (‖a - 1‖ + δ) + ‖b - 1‖ * δ) :=
          add_le_add h1 h2
      _ = 2 * δ * (‖a - 1‖ + ‖b - 1‖ + δ) := by ring
  have hP : ‖P' - P‖ ≤ 2 * δ := by
    have hsa : ‖star a' - star a‖ ≤ δ := by rwa [← star_sub, norm_star]
    have hsb : ‖star b' - star b‖ ≤ δ := by rwa [← star_sub, norm_star]
    calc ‖P' - P‖ ≤ ‖star a' - star a‖ + ‖star b' - star b‖ :=
          norm_mul_sub_mul_le_of_unitary (Unitary.star_mem ha') (Unitary.star_mem hb)
      _ ≤ 2 * δ := by linarith
  have hKn : ‖K‖ ≤ 2 * (‖a - 1‖ * ‖b - 1‖) := norm_mul_sub_mul_le a b
  rw [hdiff]
  calc ‖(K' - K) * P' + K * (P' - P)‖ ≤ ‖(K' - K) * P'‖ + ‖K * (P' - P)‖ := norm_add_le _ _
    _ ≤ ‖K' - K‖ + ‖K‖ * ‖P' - P‖ := by
        rw [CStarRing.norm_mul_mem_unitary _ hP']
        gcongr
        exact norm_mul_le _ _
    _ ≤ 2 * δ * (‖a - 1‖ + ‖b - 1‖ + δ) + 2 * (‖a - 1‖ * ‖b - 1‖) * (2 * δ) := by
        gcongr
    _ = 2 * δ * (‖a - 1‖ + ‖b - 1‖ + δ) + 4 * δ * (‖a - 1‖ * ‖b - 1‖) := by ring


omit [CStarRing E] in
/-- Conjugating both arguments of a group commutator by a unitary conjugates the commutator. -/
theorem groupComm_conj {u : E} (hu : u ∈ unitary E) (a b : E) :
    groupComm (u * a * star u) (u * b * star u) = u * groupComm a b * star u := by
  have h : star u * u = 1 := Unitary.star_mul_self_of_mem hu
  simp only [groupComm, star_mul, star_star, mul_assoc]
  simp only [← mul_assoc (star u) u, h, one_mul]

/-- Conjugation by a unitary preserves the distance to the identity. -/
theorem norm_conj_sub_one {u : E} (hu : u ∈ unitary E) (a : E) :
    ‖u * a * star u - 1‖ = ‖a - 1‖ := by
  have h : u * a * star u - 1 = u * (a - 1) * star u := by
    rw [mul_sub, sub_mul, mul_one, Unitary.mul_star_self_of_mem hu]
  rw [h, CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu),
    CStarRing.norm_mem_unitary_mul _ hu]

/-- The `√ε` scaling of the balanced commutator decomposition is optimal: if `u = [a, b]`, then
one of `‖a - 1‖`, `‖b - 1‖` is at least `√(‖u - 1‖ / 2)`. -/
theorem sqrt_half_le_max_of_groupComm {a b : E} (ha : a ∈ unitary E) (hb : b ∈ unitary E) :
    √(‖groupComm a b - 1‖ / 2) ≤ max ‖a - 1‖ ‖b - 1‖ := by
  set m := max ‖a - 1‖ ‖b - 1‖
  have hm : 0 ≤ m := le_trans (norm_nonneg _) (le_max_left _ _)
  have h := norm_groupComm_sub_one_le ha hb
  have h1 : ‖a - 1‖ * ‖b - 1‖ ≤ m * m :=
    mul_le_mul (le_max_left _ _) (le_max_right _ _) (norm_nonneg _) hm
  rw [Real.sqrt_le_left hm]
  nlinarith

end CStarRing

/-! ### Part 2: Unit quaternions and the balanced commutator decomposition -/

section Quaternion

open Quaternion

theorem sq_norm_quat (a : ℍ) : ‖a‖ ^ 2 = normSq a := by
  rw [sq, normSq_eq_norm_mul_self]

/-- A quaternion of norm one is unitary (`star q = q⁻¹`). -/
theorem quat_mem_unitary_of_norm_eq_one {q : ℍ} (hq : ‖q‖ = 1) : q ∈ unitary ℍ := by
  have h : normSq q = 1 := by rw [normSq_eq_norm_mul_self, hq, mul_one]
  rw [Unitary.mem_iff, Quaternion.star_mul_self, Quaternion.self_mul_star, h]
  exact ⟨by simp, by simp⟩

theorem quat_norm_eq_one_of_mem_unitary {q : ℍ} (hq : q ∈ unitary ℍ) : ‖q‖ = 1 :=
  CStarRing.norm_of_mem_unitary hq

theorem quat_normSq_eq_one_of_mem_unitary {q : ℍ} (hq : q ∈ unitary ℍ) : normSq q = 1 := by
  rw [normSq_eq_norm_mul_self, quat_norm_eq_one_of_mem_unitary hq, mul_one]

theorem quat_mem_unitary_of_normSq_eq_one {q : ℍ} (hq : normSq q = 1) : q ∈ unitary ℍ := by
  apply quat_mem_unitary_of_norm_eq_one
  rw [normSq_eq_norm_mul_self] at hq
  nlinarith [norm_nonneg q]

/-- For a unit quaternion, `‖q - 1‖² = 2 - 2 Re q`. -/
theorem sq_norm_quat_sub_one {q : ℍ} (hq : q ∈ unitary ℍ) :
    ‖q - 1‖ ^ 2 = 2 - 2 * q.re := by
  have h := quat_normSq_eq_one_of_mem_unitary hq
  rw [sq_norm_quat, normSq_def']
  rw [normSq_def'] at h
  simp only [Quaternion.re_sub, Quaternion.re_one, Quaternion.imI_sub, Quaternion.imI_one,
    Quaternion.imJ_sub, Quaternion.imJ_one, Quaternion.imK_sub, Quaternion.imK_one, sub_zero]
  linear_combination h

/-- The quaternion `t + s i` (a rotation about the `x`-axis when `t² + s² = 1`). -/
def quatAxisI (t s : ℝ) : ℍ := ⟨t, s, 0, 0⟩

/-- The quaternion `t + s j` (a rotation about the `y`-axis when `t² + s² = 1`). -/
def quatAxisJ (t s : ℝ) : ℍ := ⟨t, 0, s, 0⟩

theorem quatAxisI_mem_unitary {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    quatAxisI t s ∈ unitary ℍ := by
  apply quat_mem_unitary_of_normSq_eq_one
  rw [normSq_def']
  simp only [quatAxisI]
  linear_combination h

theorem quatAxisJ_mem_unitary {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    quatAxisJ t s ∈ unitary ℍ := by
  apply quat_mem_unitary_of_normSq_eq_one
  rw [normSq_def']
  simp only [quatAxisJ]
  linear_combination h

/-- The real part (half the trace) of the group commutator of two rotations by the same angle
about orthogonal axes: `Re [t + s i, t + s j] = 1 - 2 s⁴`. -/
theorem re_groupComm_quatAxis {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    (groupComm (quatAxisI t s) (quatAxisJ t s)).re = 1 - 2 * s ^ 4 := by
  simp only [groupComm, quatAxisI, quatAxisJ, Quaternion.re_mul, Quaternion.imI_mul,
    Quaternion.imJ_mul, Quaternion.imK_mul, Quaternion.re_star, Quaternion.imI_star,
    Quaternion.imJ_star, Quaternion.imK_star]
  linear_combination (t ^ 2 + s ^ 2 + 1) * h

theorem sq_norm_quatAxisI_sub_one {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    ‖quatAxisI t s - 1‖ ^ 2 = 2 - 2 * t := by
  rw [sq_norm_quat_sub_one (quatAxisI_mem_unitary h)]; rfl

theorem sq_norm_quatAxisJ_sub_one {t s : ℝ} (h : t ^ 2 + s ^ 2 = 1) :
    ‖quatAxisJ t s - 1‖ ^ 2 = 2 - 2 * t := by
  rw [sq_norm_quat_sub_one (quatAxisJ_mem_unitary h)]; rfl

/-- A pure-imaginary quaternion anticommutes with some nonzero pure-imaginary quaternion
(any nonzero vector orthogonal to it). -/
theorem exists_anticomm_of_re_eq_zero {P : ℍ} (hP : P.re = 0) :
    ∃ w : ℍ, w ≠ 0 ∧ w * P = -(P * w) := by
  by_cases hab : P.imI = 0 ∧ P.imJ = 0
  · refine ⟨⟨0, 1, 0, 0⟩, fun h => by simpa using congrArg (fun x : ℍ => x.imI) h, ?_⟩
    ext <;> simp [hP, hab.1, hab.2]
  · refine ⟨⟨0, -P.imJ, P.imI, 0⟩, fun h => hab ⟨?_, ?_⟩, ?_⟩
    · simpa using congrArg (fun x : ℍ => x.imJ) h
    · simpa using congrArg (fun x : ℍ => x.imI) h
    · ext <;> simp [hP] <;> ring

/-- Normalizing a nonzero quaternion gives a unit quaternion. -/
theorem quat_normalize_mem_unitary {w : ℍ} (hw : w ≠ 0) : (‖w‖⁻¹ • w) ∈ unitary ℍ := by
  apply quat_mem_unitary_of_norm_eq_one
  rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)]

/-- **Conjugacy of quaternions with equal real part and norm**: if `Re p = Re q` and
`|p| = |q|`, then `q = u p u⋆` for some unit quaternion `u`. (In `SU(2)`: two elements with the
same trace are conjugate.) -/
theorem exists_unitary_conj_eq {p q : ℍ} (hre : p.re = q.re) (hn : normSq p = normSq q) :
    ∃ u ∈ unitary ℍ, u * p * star u = q := by
  suffices hsuf : ∃ u ∈ unitary ℍ, u * p = q * u by
    obtain ⟨u, hu, hup⟩ := hsuf
    refine ⟨u, hu, ?_⟩
    rw [hup, mul_assoc, Unitary.mul_star_self_of_mem hu, mul_one]
  set P : ℍ := p.im
  set Q : ℍ := q.im
  have hp : p = (p.re : ℍ) + P := (re_add_im p).symm
  have hq : q = (q.re : ℍ) + Q := (re_add_im q).symm
  have hPQ : normSq P = normSq Q := by
    have h1 : normSq p = p.re ^ 2 + normSq P := by
      rw [normSq_def', normSq_def']; simp [P]; ring
    have h2 : normSq q = q.re ^ 2 + normSq Q := by
      rw [normSq_def', normSq_def']; simp [Q]; ring
    rw [h1, h2, hre] at hn
    linarith
  set r : ℝ := normSq P
  have hPP : P * P = -(r : ℍ) := by rw [← sq]; exact Quaternion.im_sq p
  have hQQ : Q * Q = -(r : ℍ) := by rw [← sq, hPQ]; exact Quaternion.im_sq q
  -- it suffices to intertwine the imaginary parts
  suffices hsuf : ∃ u ∈ unitary ℍ, u * P = Q * u by
    obtain ⟨u, hu, huP⟩ := hsuf
    refine ⟨u, hu, ?_⟩
    rw [hp, hq, mul_add, add_mul, huP, ← hre, Quaternion.coe_commutes]
  set s : ℍ := (r : ℍ) - Q * P
  have hs : s * P = Q * s := by
    have h1 : s * P = (r : ℍ) * P - Q * (P * P) := by simp only [s, sub_mul, mul_assoc]
    have h2 : Q * s = Q * (r : ℍ) - (Q * Q) * P := by simp only [s, mul_sub, mul_assoc]
    rw [h1, h2, hPP, hQQ, mul_neg, neg_mul, sub_neg_eq_add, sub_neg_eq_add,
      ← Quaternion.coe_commutes r Q, add_comm]
  by_cases hs0 : s = 0
  · by_cases hP0 : P = 0
    · have hQ0 : Q = 0 := by
        rw [← normSq_eq_zero, ← hPQ, normSq_eq_zero]; exact hP0
      exact ⟨1, one_mem _, by rw [hP0, hQ0]; simp⟩
    · -- `Q P = r = -P²`, hence `Q = -P`
      have hQP : Q = -P := by
        have hQPr : Q * P = (r : ℍ) := (sub_eq_zero.mp hs0).symm
        have h1 : (Q + P) * P = 0 := by rw [add_mul, hPP, hQPr]; simp
        have h2 : Q + P = 0 := (mul_eq_zero.mp h1).resolve_right hP0
        exact eq_neg_of_add_eq_zero_left h2
      have hPre : P.re = 0 := by simp [P]
      obtain ⟨w, hw0, hw⟩ := exists_anticomm_of_re_eq_zero hPre
      refine ⟨‖w‖⁻¹ • w, quat_normalize_mem_unitary hw0, ?_⟩
      rw [smul_mul_assoc, mul_smul_comm, hw, hQP, neg_mul, smul_neg]
  · exact ⟨‖s‖⁻¹ • s, quat_normalize_mem_unitary hs0, by rw [smul_mul_assoc, mul_smul_comm, hs]⟩

/-- **Balanced group commutator decomposition in the unit quaternions**: every unit quaternion
`q` is a group commutator `q = [v, w] = v w v⋆ w⋆` of unit quaternions with
`‖v - 1‖, ‖w - 1‖ ≤ √‖q - 1‖`. Construction (Dawson–Nielsen, Section 4.1): rotations by the same
angle about two orthogonal axes have a commutator with real part `1 - 2 s⁴`; choosing
`s² = ‖q - 1‖ / 2` matches the real part of `q`, and conjugating by a unit quaternion matches
`q` itself. -/
theorem exists_balanced_groupComm_quat {q : ℍ} (hq : q ∈ unitary ℍ) :
    ∃ v ∈ unitary ℍ, ∃ w ∈ unitary ℍ, groupComm v w = q ∧
      ‖v - 1‖ ≤ √‖q - 1‖ ∧ ‖w - 1‖ ≤ √‖q - 1‖ := by
  set ρ : ℝ := ‖q - 1‖
  have hρ0 : 0 ≤ ρ := norm_nonneg _
  have hρ2 : ρ ≤ 2 := by
    calc ρ ≤ ‖q‖ + ‖(1 : ℍ)‖ := norm_sub_le _ _
      _ = 2 := by rw [quat_norm_eq_one_of_mem_unitary hq, norm_one]; norm_num
  set s : ℝ := √(ρ / 2)
  have hs2 : s ^ 2 = ρ / 2 := Real.sq_sqrt (by linarith)
  set t : ℝ := √(1 - s ^ 2)
  have ht2 : t ^ 2 = 1 - s ^ 2 := Real.sq_sqrt (by linarith)
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  have ht1 : t ≤ 1 := by nlinarith
  have hts : t ^ 2 + s ^ 2 = 1 := by linarith
  have hv₀ := quatAxisI_mem_unitary hts
  have hw₀ := quatAxisJ_mem_unitary hts
  have hp := groupComm_mem_unitary hv₀ hw₀
  have hre : (groupComm (quatAxisI t s) (quatAxisJ t s)).re = q.re := by
    rw [re_groupComm_quatAxis hts]
    have h := sq_norm_quat_sub_one hq
    have h4 : s ^ 4 = (ρ / 2) ^ 2 := by rw [← hs2]; ring
    rw [h4]
    nlinarith
  have hn : normSq (groupComm (quatAxisI t s) (quatAxisJ t s)) = normSq q := by
    rw [quat_normSq_eq_one_of_mem_unitary hp, quat_normSq_eq_one_of_mem_unitary hq]
  obtain ⟨u, hu, hconj⟩ := exists_unitary_conj_eq hre hn
  have hbound : ∀ x : ℍ, ‖x - 1‖ ^ 2 = 2 - 2 * t → ‖x - 1‖ ≤ √ρ := by
    intro x hx
    apply Real.le_sqrt_of_sq_le
    rw [hx]
    nlinarith
  refine ⟨u * quatAxisI t s * star u, mul_mem (mul_mem hu hv₀) (Unitary.star_mem hu),
    u * quatAxisJ t s * star u, mul_mem (mul_mem hu hw₀) (Unitary.star_mem hu), ?_, ?_, ?_⟩
  · rw [groupComm_conj hu, hconj]
  · rw [norm_conj_sub_one hu]
    exact hbound _ (sq_norm_quatAxisI_sub_one hts)
  · rw [norm_conj_sub_one hu]
    exact hbound _ (sq_norm_quatAxisJ_sub_one hts)

end Quaternion

/-! ### Part 3: From unit quaternions to `SU(2)` in the `L²` operator norm -/

section SU2

open Universality Quaternion

/-- The `ℝ`-algebra embedding of the quaternions into `2 × 2` complex matrices,
`q ↦ q₀ I - i (q₁ X + q₂ Y + q₃ Z)`, written with `Universality.su2OfAxis`. It maps the unit
quaternions onto `SU(2)`. -/
def quatToMat (q : ℍ) : Matrix F2 F2 ℂ :=
  su2OfAxis q.re q.imI q.imJ q.imK

theorem quatToMat_mul (p q : ℍ) : quatToMat (p * q) = quatToMat p * quatToMat q := by
  rw [quatToMat, quatToMat, quatToMat, su2OfAxis_mul]
  congr 1 <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    ring

theorem quatToMat_one : quatToMat 1 = 1 := by
  simpa [quatToMat] using su2OfAxis_one

theorem quatToMat_star (q : ℍ) : quatToMat (star q) = (quatToMat q)ᴴ := by
  rw [quatToMat, quatToMat, su2OfAxis_conjTranspose]
  simp

theorem quatToMat_sub (p q : ℍ) : quatToMat (p - q) = quatToMat p - quatToMat q := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    apply Complex.ext <;> simp [quatToMat] <;> ring

theorem quatToMat_coe (r : ℝ) :
    quatToMat (r : ℍ) = Matrix.diagonal fun _ => (r : ℂ) := by
  ext a b
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    apply Complex.ext <;> simp [quatToMat]

/-- The embedding `ℍ → M₂(ℂ)` is an isometry for the `L²` operator norm. -/
theorem norm_quatToMat (q : ℍ) : ‖quatToMat q‖ = ‖q‖ := by
  have h : (quatToMat q)ᴴ * quatToMat q =
      Matrix.diagonal fun _ : F2 => ((normSq q : ℝ) : ℂ) := by
    rw [← quatToMat_star, ← quatToMat_mul, Quaternion.star_mul_self, quatToMat_coe]
  have h2 := Matrix.l2_opNorm_conjTranspose_mul_self (quatToMat q)
  rw [h, Matrix.l2_opNorm_diagonal, pi_norm_const, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (normSq_nonneg), normSq_eq_norm_mul_self] at h2
  exact (mul_self_inj (norm_nonneg _) (norm_nonneg _)).mp h2.symm

theorem norm_quatToMat_sub_one (q : ℍ) : ‖quatToMat q - 1‖ = ‖q - 1‖ := by
  rw [← quatToMat_one, ← quatToMat_sub, norm_quatToMat]

theorem quatToMat_mem_specialUnitaryGroup {q : ℍ} (hq : q ∈ unitary ℍ) :
    quatToMat q ∈ Matrix.specialUnitaryGroup F2 ℂ := by
  rw [quatToMat, su2OfAxis_mem_specialUnitaryGroup_iff, ← normSq_def']
  exact quat_normSq_eq_one_of_mem_unitary hq

/-- Every element of `SU(2)` is the image of a unit quaternion. -/
theorem exists_quat_of_mem_specialUnitaryGroup {U : Matrix F2 F2 ℂ}
    (hU : U ∈ Matrix.specialUnitaryGroup F2 ℂ) :
    ∃ q ∈ unitary ℍ, U = quatToMat q := by
  obtain ⟨c, x, y, z, hnorm, rfl⟩ := exists_su2OfAxis_of_mem_specialUnitaryGroup hU
  refine ⟨⟨c, x, y, z⟩, quat_mem_unitary_of_normSq_eq_one ?_, rfl⟩
  rw [normSq_def']
  exact hnorm

/-- `quatToMat` bundled as a map from unit quaternions into `SU(2)`. -/
def quatToSU {q : ℍ} (hq : q ∈ unitary ℍ) : Matrix.specialUnitaryGroup F2 ℂ :=
  ⟨quatToMat q, quatToMat_mem_specialUnitaryGroup hq⟩

/-- **Balanced group commutator decomposition in `SU(2)`** (Dawson–Nielsen, Section 4.1):
every `U ∈ SU(2)` equals `V W V⁻¹ W⁻¹` with `‖V - 1‖, ‖W - 1‖ ≤ √‖U - 1‖` in the `L²` operator
norm. -/
theorem su2_exists_balanced_groupComm (U : Matrix.specialUnitaryGroup F2 ℂ) :
    ∃ V W : Matrix.specialUnitaryGroup F2 ℂ, U = V * W * V⁻¹ * W⁻¹ ∧
      ‖(V : Matrix F2 F2 ℂ) - 1‖ ≤ √‖(U : Matrix F2 F2 ℂ) - 1‖ ∧
      ‖(W : Matrix F2 F2 ℂ) - 1‖ ≤ √‖(U : Matrix F2 F2 ℂ) - 1‖ := by
  obtain ⟨q, hq, hUq⟩ := exists_quat_of_mem_specialUnitaryGroup U.property
  obtain ⟨v, hv, w, hw, hcomm, hvn, hwn⟩ := exists_balanced_groupComm_quat hq
  refine ⟨quatToSU hv, quatToSU hw, ?_, ?_, ?_⟩
  · apply Subtype.ext
    change (U : Matrix F2 F2 ℂ) =
      quatToMat v * quatToMat w * star (quatToMat v) * star (quatToMat w)
    rw [hUq, ← hcomm, groupComm, quatToMat_mul, quatToMat_mul, quatToMat_mul, quatToMat_star,
      quatToMat_star]
    rfl
  · change ‖quatToMat v - 1‖ ≤ _
    rw [norm_quatToMat_sub_one, hUq, norm_quatToMat_sub_one]; exact hvn
  · change ‖quatToMat w - 1‖ ≤ _
    rw [norm_quatToMat_sub_one, hUq, norm_quatToMat_sub_one]; exact hwn

end SU2

end SolovayKitaev
