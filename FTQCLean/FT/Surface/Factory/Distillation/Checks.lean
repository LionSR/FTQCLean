/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Factory.Distillation.Product

/-!
# The four X checks and their acceptance rule

For every string of readout bits, the remaining target amplitudes
are the signed sums over the original four check bits. The all-zero
string is the accepted branch. If all children are perfect then every
nonzero string has zero norm.
-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

variable {n : ℕ}

noncomputable def linearMap (f : Logical.Bits n → Logical.State n) :
    Logical.State n →ₗ[ℂ] Logical.State n where
  toFun := linear f
  map_add' := by
    intro x y
    simp only [linear, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' := by
    intro c x
    simp only [linear, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
      Finset.smul_sum, mul_smul]

theorem linear_ket (f : Logical.Bits n → Logical.State n) (x : Logical.Bits n) :
    linearMap f (ket x) = f x := by
  change linear f (ket x) = f x
  simp [linear, ket, Pi.single_apply, ite_smul]

noncomputable def testX (i : Fin n) (b : F2) : Logical.State n →ₗ[ℂ] Logical.State n :=
  (linearMap (readColumn i b)).comp (linearMap (Logical.Gate.had i).column)

noncomputable def coeff (b x : F2) : ℂ :=
  if b = 0 then invRoot else invRoot * (-1 : ℂ) ^ x.val

theorem testX_ket (i : Fin n) (b : F2) (z : Logical.Bits n) :
    testX i b (ket z) = coeff b (z i) • ket (Function.update z i 0) := by
  rw [testX, LinearMap.comp_apply, linear_ket, Logical.Gate.column, map_smul, map_add,
    map_smul, linear_ket, linear_ket]
  rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    simp [readColumn, coeff, invRoot, smul_smul]

def clear (S : Finset (Fin 4)) (x : Four) : Four := fun i => if i ∈ S then 0 else x i

theorem reset_insert (S : Finset (Fin 4)) (x : Four) (t : F2) (i : Fin 4) :
    Function.update (join t (clear S x)) i.succ 0 = join t (clear (insert i S) x) := by
  funext j
  cases j using Fin.cases with
  | zero => rw [Function.update_of_ne (Fin.succ_ne_zero i).symm, join_head, join_head]
  | succ j =>
    by_cases h : j = i
    · subst j
      simp [clear]
    · simp [clear, h]

def joinEquiv : F2 × Four ≃ Word where
  toFun x := join x.1 x.2
  invFun z := (z 0, tail z)
  left_inv := fun ⟨t, x⟩ => by simp
  right_inv := join_tail

theorem decompose (ψ : Wave) :
    ∑ t, ∑ x, ψ (join t x) • ket (join t x) = ψ := by
  have h : ∑ z, ψ z • ket z = ψ := by
    funext y
    simp [Finset.sum_apply, ket, Pi.single_apply]
  rw [← Equiv.sum_comp joinEquiv, Fintype.sum_prod_type] at h
  exact h

noncomputable def checked (ψ : Wave) (S : Finset (Fin 4)) (y : Four) : Wave :=
  ∑ t, ∑ x, (ψ (join t x) * ∏ i ∈ S, coeff (y i) (x i)) • ket (join t (clear S x))

theorem checked_empty (ψ : Wave) (y : Four) : checked ψ ∅ y = ψ := by
  have h (x : Four) : clear ∅ x = x := by funext i; simp [clear]
  simpa [checked, h] using decompose ψ

theorem checked_insert (ψ : Wave) {S : Finset (Fin 4)} (y : Four) (i : Fin 4)
    (h : i ∉ S) (b : F2) :
    testX i.succ b (checked ψ S y) = checked ψ (insert i S) (Function.update y i b) := by
  rw [checked, checked, map_sum]
  refine sum_congr rfl fun t _ => ?_
  rw [map_sum]
  refine sum_congr rfl fun x _ => ?_
  have eq : (∏ j ∈ S, coeff ((Function.update y i b) j) (x j)) =
      ∏ j ∈ S, coeff (y j) (x j) :=
    prod_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_of_not_mem hj h)]
  have hx : clear S x i = x i := by simp [clear, h]
  rw [map_smul, testX_ket, join_succ, hx, reset_insert, prod_insert h,
    Function.update_self, eq, smul_smul, mul_assoc, mul_comm _ (coeff b (x i))]

noncomputable def result (ψ : Wave) (y : Four) (t : F2) : ℂ :=
  ∑ x, ψ (join t x) * ∏ i, coeff (y i) (x i)

theorem checked_full (ψ : Wave) (y : Four) :
    checked ψ univ y = ∑ t, result ψ y t • ket (join t 0) := by
  have h (x : Four) : clear univ x = 0 := by funext i; simp [clear]
  simp only [checked, result, h, Finset.sum_smul]

noncomputable def prep : Wave := fun _ => invRoot ^ 5

theorem prep_unit : mass prep = 1 := by
  have h : Complex.normSq invRoot = (2 : ℝ)⁻¹ := by
    rw [invRoot, map_inv₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have hc : Fintype.card Word = 32 := by
    simp [Word, Logical.Bits, F2, ZMod.card]
  rw [mass]
  change ∑ _ : Word, Complex.normSq (invRoot ^ 5) = _
  rw [sum_const, nsmul_eq_mul, card_univ, hc, map_pow, h]
  norm_num

noncomputable def post (f : Factors) : Wave := fun z => amplitude f (z 0) (tail z) * prep z

theorem accepted_result {E : Finset QRM15Point} (h : #E ≤ 2) (f : Factors)
    (clean : ∀ u ∉ E, f u = 1) :
    ∃ c : ℂ, ∀ t, result (post f) 0 t = c * tPhase ^ t.val := by
  obtain ⟨a, ha⟩ := accepted h f clean
  refine ⟨a * invRoot ^ 5 * invRoot ^ 4, fun t => ?_⟩
  simp only [result, post, prep, join_head, tail_join, Pi.zero_apply, coeff, ↓reduceIte,
    prod_const, card_univ, Fintype.card_fin, ← Finset.sum_mul, ha]
  ring

theorem rejected_result {y : Four} (hy : y ≠ 0) (t : F2) : result (post 1) y t = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
  have ho := (ZMod.two_ne_zero_iff_eq_one _).mp hi
  have hz : ∑ x : F2, coeff (y i) x = 0 := by
    rw [ho, show ∀ f : F2 → ℂ, ∑ b, f b = f 0 + f 1 from fun f => Fin.sum_univ_two f]
    simp [coeff, ZMod.val_one]
  have hp : ∏ j, ∑ a : F2, coeff (y j) a = 0 := prod_eq_zero (mem_univ i) hz
  rw [Fintype.prod_sum] at hp
  simp only [result, post, prep, join_head, tail_join, clean_amplitude, ← Finset.mul_sum]
  exact mul_eq_zero_of_right _ hp

end LatticeSurgery.Seam.Parallel.Register.Factory
