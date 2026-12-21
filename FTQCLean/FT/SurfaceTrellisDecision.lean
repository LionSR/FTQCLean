/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceTrellisRecord

/-!
# A converse for controllers with an early parity deadline

Any stochastic decision rule on both measured streams is allowed.
Its output distribution must already be fixed after w rounds.
There is no bound here on classical storage or computation. This
is a constraint on when the visible bit becomes irrevocable.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

structure Decision (m T w : ℕ) where
  answer : Reports m T → F2 → ℝ
  prob : ∀ o, IsProbDist (answer o)
  past : ∀ o r, (∀ i : Fin (T + 1), i.val < w → o i = r i) → answer o = answer r

variable {w : ℕ} {p : ℝ}

def deterministic {D : Reports m T → F2} (h : Commits w D) : Decision m T w where
  answer o y := if y = D o then 1 else 0
  prob o := ⟨fun y => by split <;> norm_num, by simp⟩
  past o r he := by rw [h o r he]

variable (D : Decision m T w)

theorem sealed_answer (j₀ : Fin (m + 1)) (o : Reports m T) :
    D.answer (twin j₀ T w o) = D.answer o := by
  apply D.past
  intro i hi
  change relabel j₀ w o i = _
  simp [relabel, late, hi]

noncomputable def bitLaw (p : ℝ) (b y : F2) :=
  ∑ o, raw p b o * D.answer o y

theorem bit_prob (hp : 0 < p) (hu : p ≤ 1 / 2) (b : F2) : IsProbDist (bitLaw D p b) := by
  constructor
  · exact fun y => sum_nonneg fun o _ =>
      mul_nonneg ((raw_prob hp hu b).nonneg o) ((D.prob o).nonneg y)
  unfold bitLaw
  rw [sum_comm]
  simp_rw [← mul_sum, fun o => (D.prob o).sum_eq_one, mul_one]
  exact (raw_prob hp hu b).sum_eq_one

theorem indistinguishable (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (y : F2) :
    odds p ^ w * bitLaw D p 0 y ≤ bitLaw D p 1 y ∧
    odds p ^ w * bitLaw D p 1 y ≤ bitLaw D p 0 y := by
  have e : bitLaw D p 1 y = ∑ o, raw p 1 (twin (0 : Fin (m + 1)) T w o) * D.answer o y := by
    rw [bitLaw, ← (twin (0 : Fin (m + 1)) T w).sum_comp]
    simp_rw [sealed_answer]
  rw [e, bitLaw, mul_sum, mul_sum]
  constructor
  · refine sum_le_sum fun o _ => ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (comparison 0 hp hu hw o) ((D.prob o).nonneg _)
  refine sum_le_sum fun o _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (reverse 0 hp hu hw o) ((D.prob o).nonneg _)

noncomputable def ceiling (p : ℝ) (w : ℕ) := 1 / (1 + odds p ^ w)

theorem gap (hp : 0 < p) (hu : p ≤ 1 / 2) (w : ℕ) :
    0 < ceiling p w ∧ ceiling p w < 1 := by
  have a : 0 < odds p ^ w := pow_pos (div_pos hp (by linarith : 0 < 1 - p)) _
  exact ⟨one_div_pos.mpr (by linarith), (div_lt_one (by linarith : 0 < 1 + odds p ^ w)).mpr
    (by linarith)⟩

theorem sum_bits (f : F2 → ℝ) : ∑ b, f b = f 0 + f 1 := Fin.sum_univ_two f

theorem binary (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) :
    ∑ b, bitLaw D p b b ≤ 2 * ceiling p w := by
  have u (b) := (bit_prob D hp hu b).sum_eq_one
  simp_rw [sum_bits] at u
  have z := (indistinguishable D hp hu hw 0).1
  have t := (indistinguishable D hp hu hw 1).2
  have a : 0 < odds p ^ w := pow_pos (div_pos hp (by linarith : 0 < 1 - p)) _
  rw [sum_bits, ceiling, ← mul_div_assoc, le_div_iff₀ (by linarith)]
  linarith only [u 0, u 1, z, t]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
