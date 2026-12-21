/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisDecision

/-!
# Repeated independent merge tasks with persistent classical memory

Each new input is a fresh encoded pair with one unknown bit. A
strategy emits one irrevocable answer after its allowed prefix,
then sees the entire past record and the answer it emitted. Even
the complete past is admitted as state for the next decision.
Within a task, the delayed rows still come from that same noisy
physical process. No conditioning of an inherited fault bound is
used.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

inductive Strategy (m T w : ℕ) : ℕ → Type
  | done : Strategy m T w 0
  | step {k : ℕ} (D : Decision m T w) (next : Reports m T → F2 → Strategy m T w k) :
      Strategy m T w (k + 1)

abbrev Bits (k : ℕ) := Fin k → F2

variable {w k : ℕ} {p : ℝ}

noncomputable def repeated (p : ℝ) :
    {k : ℕ} → Strategy m T w k → Bits k → Bits k → ℝ
  | _, .done, _, _ => 1
  | _, .step D next, b, y =>
      ∑ o, raw p (b 0) o * D.answer o (y 0) * repeated p (next o (y 0)) (Fin.tail b) (Fin.tail y)

theorem normalized (hp : 0 < p) (hu : p ≤ 1 / 2) (S : Strategy m T w k) (b : Bits k) :
    IsProbDist (repeated p S b) := by
  induction S with
  | done =>
    constructor
    · intro y
      exact zero_le_one
    simp [repeated, Bits]
  | @step k D next ih =>
    constructor
    · intro y
      rw [repeated]
      exact sum_nonneg fun o _ => mul_nonneg
        (mul_nonneg ((raw_prob hp hu _).nonneg _) ((D.prob o).nonneg _))
        ((ih o _ _).nonneg _)
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => F2).sum_comp, Fintype.sum_prod_type]
    refine Eq.trans (sum_congr rfl fun a _ => ?_) (bit_prob D hp hu (b 0)).sum_eq_one
    simp only [Fin.consEquiv_apply, repeated, Fin.cons_zero, Fin.tail_cons]
    rw [sum_comm]
    simp_rw [← mul_sum, fun o => (ih o a (Fin.tail b)).sum_eq_one, mul_one]
    rfl

theorem victories (hp : 0 < p) (hu : p ≤ 1 / 2) {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, bitLaw D p b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∑ b, repeated p S b b ≤ (2 * c) ^ k := by
  induction S with
  | done => simp [Bits, repeated]
  | @step k D next ih =>
    rw [pow_succ', ← (Fin.consEquiv fun _ : Fin (k + 1) => F2).sum_comp, Fintype.sum_prod_type]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (upper D)
      (pow_nonneg (mul_nonneg (by norm_num) hc) k))
    rw [sum_mul]
    apply sum_le_sum
    intro a _
    simp only [Fin.consEquiv_apply, repeated, Fin.cons_zero, Fin.tail_cons]
    rw [sum_comm, bitLaw, sum_mul]
    apply sum_le_sum
    intro o _
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (ih o a)
      (mul_nonneg ((raw_prob hp hu a).nonneg _) ((D.prob o).nonneg _))

theorem hard (hp : 0 < p) (hu : p ≤ 1 / 2) {c : ℝ}
    (hc : 0 ≤ c) (upper : ∀ D : Decision m T w, ∑ b, bitLaw D p b b ≤ 2 * c)
    (S : Strategy m T w k) :
    ∃ b, repeated p S b b ≤ c ^ k := by
  by_contra! h
  have h' : ∑ _ : Bits k, c ^ k < ∑ b, repeated p S b b :=
    sum_lt_sum_of_nonempty univ_nonempty fun b _ => h b
  have eq : ∑ _ : Bits k, c ^ k = (2 * c) ^ k := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_pow]
    simp only [Bits, Fintype.card_fun, Fintype.card_fin, show Fintype.card F2 = 2 from rfl,
      Nat.cast_pow, Nat.cast_ofNat]
  exact (not_lt_of_ge (victories hp hu hc upper S)) (eq ▸ h')

end LatticeSurgery.Seam.Parallel.Merged.Deadline
