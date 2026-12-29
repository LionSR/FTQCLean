/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Letters
import FTQCLean.Stabilizer.Hilbert.AncillaMeasurement

/-!
# Binary Fourier expansion of the syndrome projector

The existing ideal projector in `AncillaMeas` is an ordered
product. Its Walsh expansion therefore works without any independence
or commutation assumptions on the list of Pauli operators.
-/

open Matrix Pauli AncillaMeas

noncomputable section

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] {r : ℕ}

/-- Binary Fourier sign. -/
def sign (s b : κ → F2) : ℂ := (-1) ^ (s ⬝ᵥ b).val

/-- One normalized change of basis on each wire. -/
def unit (n : ℕ) := (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ n

@[simp] theorem unit_zero : unit 0 = 1 := pow_zero _

theorem unit_add (m n : ℕ) : unit (m + n) = unit m * unit n := pow_add _ _ _

theorem unit_squared (n : ℕ) : unit n * unit n * (2 : ℂ) ^ n = 1 := by
  have h : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  rw [unit, ← mul_pow, ← mul_pow, ← sq, inv_pow, h, inv_mul_cancel₀ (by norm_num), one_pow]

theorem unit_reduce {m n : ℕ} (h : m ≤ n) :
    unit n * unit m * (2 : ℂ) ^ m = unit (n - m) := by
  conv_lhs => rw [← Nat.sub_add_cancel h, unit_add]
  rw [mul_assoc (unit (n - m)), mul_assoc (unit (n - m)), unit_squared, mul_one]

theorem unit_real (n : ℕ) : star (unit n) = unit n := by simp [unit]

theorem unit_norm (n : ℕ) : star (unit n) * unit n = ((2 : ℂ) ^ n)⁻¹ := by
  apply mul_right_cancel₀ (by positivity : (2 : ℂ) ^ n ≠ 0)
  rw [unit_real, unit_squared, inv_mul_cancel₀ (by positivity)]

/-- A Fourier sign is a product of one-wire signs. -/
theorem sign_prod (s b : κ → F2) :
    sign s b = ∏ j, (-1 : ℂ) ^ (s j * b j).val := by
  classical
  unfold sign dotProduct
  generalize (Finset.univ : Finset κ) = T
  induction T using Finset.induction_on with
  | empty => simp
  | insert j T hj ih =>
    rw [Finset.sum_insert hj, F2.neg_one_pow_val_add, ih, Finset.prod_insert hj]

private theorem one_bit (P : Pauli ι) (s : F2) :
    (∑ b : F2, ((-1 : ℂ) ^ (s * b).val) • toMatrix (select P b)) =
      (2 : ℂ) • P.measProj s := by
  rw [F2.sum_eq]
  simp only [select, mul_zero, mul_one, ZMod.val_zero, pow_zero, zero_ne_one,
    ↓reduceIte, map_one, one_smul]
  rcases F2.eq_zero_or_eq_one s with rfl | rfl
  · rw [measProj_zero_eq, smul_smul]
    norm_num
  rw [measProj_one_eq, smul_smul, show (1 : F2).val = 1 from rfl]
  norm_num [sub_eq_add_neg]

/-- **Ordered Walsh expansion.** This is an identity of complex
matrices, before specializing the input to a code or syndrome space. -/
theorem projector_expansion (M : Fin r → Pauli ι) (s : Fin r → F2) :
    (∑ b : Fin r → F2, sign s b • toMatrix (serial (fun j => select (M j) (b j)))) =
      ((2 : ℂ) ^ r) • synProj M s := by
  induction r with
  | zero =>
    simp [serial, synProj, sign, dotProduct]
  | succ r ih =>
    let N := fun j : Fin r => M j.succ
    let t := fun j : Fin r => s j.succ
    let A := fun x : F2 => ((-1 : ℂ) ^ (s 0 * x).val) • toMatrix (select (M 0) x)
    let B := fun b : Fin r → F2 => sign t b • toMatrix (serial (fun j => select (N j) (b j)))
    calc
      _ = ∑ x : F2, ∑ b : Fin r → F2, A x * B b := by
        rw [← (Fin.consEquiv (fun _ : Fin (r + 1) => F2)).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Fin.consEquiv_apply, serial, List.ofFn_succ, List.prod_cons, Fin.cons_zero,
          Fin.cons_succ, sign, dotProduct, Fin.sum_univ_succ, F2.neg_one_pow_val_add, map_mul,
          A, B, N, t, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
        rw [mul_comm (_ ^ _ : ℂ) (_ ^ _)]
      _ = (∑ x, A x) * ∑ b, B b := by rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]
      _ = _ := by
        unfold A B
        rw [one_bit, ih N t, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pow_succ']
        conv_rhs => rw [synProj, List.ofFn_succ, List.prod_cons]
        rfl

end PauliReadout
