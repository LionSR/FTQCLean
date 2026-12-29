/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErrorModels
import FTQCLean.Quantum.Channel.PhaseGap

/-!
# Physical coherence budget for independent dephasing

The squared visibility, rather than visibility, enters the collision bound.
The finite-size hypothesis-testing version for the dephasing channel is known
(Renes, arXiv:1504.05376, and Tomamichel, Berta and Renes, arXiv:1504.04617).
Here we apply the same classical comparison to syndrome instruments at any cut.
-/

open Finset

namespace KrausFamily

variable {A : Type} [Fintype A] [DecidableEq A]

/-- Distribution of independent hidden phase flips with site probabilities `p`. -/
noncomputable def phaseLaw (p : A → ℝ) (x : A → F2) : ℝ :=
  ∏ i, if x i = 0 then 1 - p i else p i

omit [DecidableEq A] in
theorem phaseLaw_nonneg {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1) (x : A → F2) :
    0 ≤ phaseLaw p x := by
  unfold phaseLaw
  exact prod_nonneg fun i _ => ite_nonneg (sub_nonneg.mpr (hq i)) (hp i)

private theorem sum_bit (f : F2 → ℝ) : ∑ x, f x = f 0 + f 1 := Fin.sum_univ_two f

theorem sum_phaseLaw (p : A → ℝ) : ∑ x, phaseLaw p x = 1 := by
  unfold phaseLaw
  rw [← Fintype.prod_sum (fun (i : A) (x : F2) => if x = 0 then 1 - p i else p i)]
  simp [sum_bit]

theorem collision_phaseLaw (p : A → ℝ) :
    2 ^ Fintype.card A * ∑ x, phaseLaw p x ^ 2 = ∏ i, (1 + (1 - 2 * p i) ^ 2) := by
  simp only [phaseLaw, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (i : A) (x : F2) => (if x = 0 then 1 - p i else p i) ^ 2),
    ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  simp only [sum_bit, ↓reduceIte, one_ne_zero]
  ring

omit [DecidableEq A] in
private theorem sign_prod {R : Type} [CommMonoid R] [HasDistribNeg R] (x v : A → F2) :
    (-1 : R) ^ (x ⬝ᵥ v).val = ∏ i, (-1 : R) ^ (x i * v i).val := by
  suffices ∀ s : Finset A, (-1 : R) ^ (∑ i ∈ s, x i * v i).val =
      ∏ i ∈ s, (-1 : R) ^ (x i * v i).val from this univ
  classical
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, prod_insert hi, F2.neg_one_pow_val_add, ih]

/-- Fourier coefficient of the phase law, hence the attenuation on
an observable with X component `v`. -/
theorem character_phaseLaw (p : A → ℝ) (v : A → F2) :
    ∑ x, phaseLaw p x * (-1 : ℝ) ^ (x ⬝ᵥ v).val = ∏ i with v i ≠ 0, (1 - 2 * p i) := by
  let f := fun i (b : F2) => (if b = 0 then 1 - p i else p i) * (-1 : ℝ) ^ (b * v i).val
  have h (i : A) : (∑ b, f i b) = if v i ≠ 0 then 1 - 2 * p i else 1 := by
    rw [sum_bit]
    rcases F2.eq_zero_or_eq_one (v i) with hi | hi <;> simp [hi, f, ZMod.val_one]
    ring
  simp only [phaseLaw, sign_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum f, prod_filter]
  exact prod_congr rfl fun i _ => h i

private theorem dephasing_entry (p : ℝ) (x u v : F2) :
    (dephasingChannel p).op x u v =
      ((√(if x = 0 then 1 - p else p) : ℝ) : ℂ) *
        if u = v then (-1) ^ (x * v).val else 0 := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one v with rfl | rfl <;>
      simp +contextual [dephasingChannel, KrausFamily.mixture, Matrix.pauliZ, Matrix.diagonal_apply,
        Matrix.one_apply, ZMod.val_one]

/-- The hidden-word model agrees Kraus operator by Kraus operator with
the tensor product of the library's physical dephasing channels. -/
theorem pi_dephasing_op {p : A → ℝ} (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, p i ≤ 1) (x : A → F2) :
    (KrausFamily.pi fun i => dephasingChannel (p i)).op x =
      ((√(phaseLaw p x) : ℝ) : ℂ) • Pauli.toMatrix (Pauli.ofZ x) := by
  ext u v
  change Matrix.piKron (fun i => (dephasingChannel (p i)).op (x i)) u v = _
  rw [Matrix.piKron_apply, Matrix.smul_apply, Pauli.toMatrix_apply, phaseLaw,
    Real.sqrt_prod _ (fun i _ => ite_nonneg (sub_nonneg.mpr (hq i)) (hp i)),
    Complex.ofReal_prod]
  simp [dephasing_entry, Finset.prod_mul_distrib, Finset.prod_ite_zero, funext_iff, sign_prod]

namespace HasTestBudget

variable {g : (A → F2) → ℝ} {d b : ℝ}

/-- A finite-size constraint in terms of the individual qubit visibilities. -/
theorem independent (h : HasTestBudget d (b * 2 ^ Fintype.card A) g)
    (hd : 0 ≤ d) (p : A → ℝ) :
    d * (∑ x, phaseLaw p x * g x) ^ 2 ≤ b * ∏ i, (1 + (1 - 2 * p i) ^ 2) := by
  refine (h.collision hd (phaseLaw p)).trans_eq ?_
  rw [mul_comm, mul_assoc, collision_phaseLaw]

/-- Uninterrupted wait of duration `t` and common dephasing time `T₂`. -/
theorem wait (h : HasTestBudget d (b * 2 ^ Fintype.card A) g)
    (hd : 0 ≤ d) (T₂ t : ℝ) :
    d * (∑ x, phaseLaw (fun _ => t2DephasingParam T₂ t) x * g x) ^ 2 ≤
      b * (1 + Real.exp (-(2 * t) / T₂)) ^ Fintype.card A := by
  have h1 : 1 - 2 * t2DephasingParam T₂ t = Real.exp (-t / T₂) := by
    unfold t2DephasingParam
    ring
  refine (h.independent hd (fun _ => t2DephasingParam T₂ t)).trans_eq ?_
  simp only [h1, sq, ← Real.exp_add, Finset.prod_const, Finset.card_univ,
    show -t / T₂ + -t / T₂ = -(2 * t) / T₂ by ring]

end HasTestBudget

end KrausFamily
