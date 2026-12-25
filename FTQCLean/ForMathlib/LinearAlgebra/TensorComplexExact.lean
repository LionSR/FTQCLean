/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Pi
import Mathlib.Algebra.BigOperators.Pi

/-!
# Exactness of the tensor complex of two surjective maps

Let `H_A : K^A → K^{M_A}` and `H_B : K^B → K^{M_B}` be linear maps over a field. They act on
arrays `A × B → K` along the first and the second coordinate (`TensorComplex.left`,
`TensorComplex.right`). The two actions commute (`TensorComplex.left_right_comm`).

The complex `Y(H_A, H_B)` of Dinur, Hsieh, Lin and Vidick (arXiv:2206.07750, equation
`lem:exact`) is
`K^{A × B} → K^{A × M_B} ⊕ K^{M_A × B} → K^{M_A × M_B}`, `c ↦ (H_B c, H_A c)`,
`(c_a, c_b) ↦ H_A c_a - H_B c_b`. If `H_A` and `H_B` are surjective it is exact in the middle
(`TensorComplex.exists_preimage`): if `H_A c_a = H_B c_b`, then `c_a = H_B c` and `c_b = H_A c`
for some array `c`. The source derives this from the Künneth formula. The proof here picks right
inverses of `H_A` and `H_B`.
-/

namespace TensorComplex

variable {K : Type*} [Field K] {A B M N : Type*}

/-- `H` applied to every column: `(H c)(m, b) = H (c(·, b)) m`. -/
def left (H : (A → K) →ₗ[K] (M → K)) : (A × B → K) →ₗ[K] (M × B → K) where
  toFun c p := H (fun a => c (a, p.2)) p.1
  map_add' c d := by
    funext p
    simp only [Pi.add_apply]
    rw [show (fun a => c (a, p.2) + d (a, p.2)) = (fun a => c (a, p.2)) + fun a => d (a, p.2)
      from rfl, map_add, Pi.add_apply]
  map_smul' r c := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (fun a => r * c (a, p.2)) = r • fun a => c (a, p.2) from rfl, map_smul,
      Pi.smul_apply, smul_eq_mul]

/-- `H` applied to every row: `(H c)(a, n) = H (c(a, ·)) n`. -/
def right (H : (B → K) →ₗ[K] (N → K)) : (A × B → K) →ₗ[K] (A × N → K) where
  toFun c p := H (fun b => c (p.1, b)) p.2
  map_add' c d := by
    funext p
    simp only [Pi.add_apply]
    rw [show (fun b => c (p.1, b) + d (p.1, b)) = (fun b => c (p.1, b)) + fun b => d (p.1, b)
      from rfl, map_add, Pi.add_apply]
  map_smul' r c := by
    funext p
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    rw [show (fun b => r * c (p.1, b)) = r • fun b => c (p.1, b) from rfl, map_smul,
      Pi.smul_apply, smul_eq_mul]

theorem left_apply (H : (A → K) →ₗ[K] (M → K)) (c : A × B → K) (m : M) (b : B) :
    left H c (m, b) = H (fun a => c (a, b)) m := rfl

theorem right_apply (H : (B → K) →ₗ[K] (N → K)) (c : A × B → K) (a : A) (n : N) :
    right H c (a, n) = H (fun b => c (a, b)) n := rfl

/-- A linear map out of `K^A` is the sum of its values on the basis vectors. -/
theorem apply_eq_sum [Fintype A] [DecidableEq A] (H : (A → K) →ₗ[K] (M → K)) (x : A → K) (m : M) :
    H x m = ∑ a, x a * H (fun j => if a = j then 1 else 0) m := by
  conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ H x]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

/-- The actions on the two coordinates commute. -/
theorem left_right_comm [Finite A] [Finite B] (HA : (A → K) →ₗ[K] (M → K))
    (HB : (B → K) →ₗ[K] (N → K)) (c : A × B → K) :
    left HA (right HB c) = right HB (left HA c) := by
  classical
  have := Fintype.ofFinite A
  have := Fintype.ofFinite B
  funext ⟨m, n⟩
  simp only [left_apply, right_apply]
  rw [apply_eq_sum HA, apply_eq_sum HB]
  simp only [apply_eq_sum HB (fun b => c (_, b)) n, apply_eq_sum HA (fun a => c (a, _)) m,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  ring

/-- A right inverse applied to every column is a right inverse there. -/
theorem left_left_of_comp {H : (A → K) →ₗ[K] (M → K)} {S : (M → K) →ₗ[K] (A → K)}
    (hS : H.comp S = LinearMap.id) (d : M × B → K) : left H (left S d) = d := by
  funext ⟨m, b⟩
  simp only [left_apply]
  exact congrFun (LinearMap.congr_fun hS fun m' => d (m', b)) m

/-- A right inverse applied to every row is a right inverse there. -/
theorem right_right_of_comp {H : (B → K) →ₗ[K] (N → K)} {S : (N → K) →ₗ[K] (B → K)}
    (hS : H.comp S = LinearMap.id) (d : A × N → K) : right H (right S d) = d := by
  funext ⟨a, n⟩
  simp only [right_apply]
  exact congrFun (LinearMap.congr_fun hS fun n' => d (a, n')) n

/-- `H` applied to every column is onto when `H` is. -/
theorem left_surjective {H : (A → K) →ₗ[K] (M → K)} (hH : Function.Surjective H) :
    Function.Surjective (left (B := B) H) := fun y => by
  choose c hc using fun b => hH fun m => y (m, b)
  exact ⟨fun p => c p.2 p.1, funext fun p => congrFun (hc p.2) p.1⟩

/-- `H` applied to every row is onto when `H` is. -/
theorem right_surjective {H : (B → K) →ₗ[K] (N → K)} (hH : Function.Surjective H) :
    Function.Surjective (right (A := A) H) := fun y => by
  choose c hc using fun a => hH fun n => y (a, n)
  exact ⟨fun p => c p.1 p.2, funext fun p => congrFun (hc p.1) p.2⟩

/-- **The tensor complex is exact in the middle** (Dinur, Hsieh, Lin and Vidick,
arXiv:2206.07750, the exactness of `Y(H_A, H_B)` in equation `lem:exact`). If `H_A` and `H_B`
are surjective and `H_A c_a = H_B c_b`, then there is an array `c` with `H_B c = c_a` along the
rows and `H_A c = c_b` along the columns. -/
theorem exists_preimage [Finite A] [Finite B] [Finite M] [Finite N] {HA : (A → K) →ₗ[K] (M → K)}
    {HB : (B → K) →ₗ[K] (N → K)} (hA : Function.Surjective HA) (hB : Function.Surjective HB)
    {ca : A × N → K} {cb : M × B → K} (h : left HA ca = right HB cb) :
    ∃ c : A × B → K, right HB c = ca ∧ left HA c = cb := by
  classical
  have := Fintype.ofFinite M
  have := Fintype.ofFinite N
  obtain ⟨SA, hSA⟩ := HA.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hA)
  obtain ⟨SB, hSB⟩ := HB.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hB)
  -- first a row preimage of `c_a`, then a column correction in the kernel of `H_B`
  set c₀ := right SB ca
  have h₀ : right HB c₀ = ca := right_right_of_comp hSB ca
  set d := cb - left HA c₀
  have hd : right HB d = 0 := by
    simp only [d, map_sub, ← left_right_comm, h₀, h, sub_self]
  refine ⟨c₀ + left SA d, ?_, ?_⟩
  · rw [map_add, h₀, ← left_right_comm, hd, map_zero, add_zero]
  · rw [map_add, left_left_of_comp hSA, add_sub_cancel]

end TensorComplex
