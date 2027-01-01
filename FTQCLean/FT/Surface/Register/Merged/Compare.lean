/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Marks

/-!
# Exact comparison with an initial Pauli and a record displacement

The sparse comparison list touches only preparation waits and
classical readout records. Its matrix is the product of the ideal
diagonal Z check and an explicit input Pauli, up to a unit scalar
that depends only on the data marks.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open Memory.Extraction (project)

variable {m : ℕ}

theorem report_clock (b : Word m) (k : Clock) : atClock k (reports b) = 1 := by
  unfold reports
  induction (F2.support b).toList with
  | nil => rfl
  | cons j l ih =>
    rw [List.map_cons, ← List.singleton_append, Bell.at_prepend, ih, one_mul]
    simp [atClock, tell, bit, inserted]

theorem late (a : Mask (Data m)) {k : Clock} (hk : (.inl () : Clock) ≠ k) :
    atClock k (inputs a) = 1 := by
  unfold inputs
  induction (active a).toList with
  | nil => rfl
  | cons q l ih =>
    rw [List.map_cons, ← List.singleton_append, Bell.at_prepend, ih, one_mul]
    simp [atClock, put, entry, clock, hk]

theorem after (a : Mask (Data m)) (b : Word m) (ks : List Clock)
    (hk : (.inl () : Clock) ∉ ks) : run (marks a b) ks = run [] ks := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    have ne : (.inl () : Clock) ≠ k := fun e => hk (List.mem_cons.mpr (.inl e))
    rw [run, run, ih (fun h => hk (List.mem_cons_of_mem _ h))]
    simp only [marks, Bell.at_prepend, report_clock, late a ne, one_mul]
    rfl

theorem start (a : Mask (Data m)) (b : Word m) :
    run (marks a b) clocks = run [] clocks * Pauli.toMatrix (stamp a) := by
  let rest := ticks.map (fun d => (Sum.inr (.inl d) : Clock)) ++
    [.inr (.inr false), .inr (.inr true)]
  have h : (.inl () : Clock) ∉ rest := by simp [rest]
  change run _ (.inl () :: rest) = run _ (.inl () :: rest) * _
  have g : gatesK (m := m) (enabled (.inl ())) = 1 := rfl
  rw [run, run, after a b rest h, g, Matrix.mul_one, Matrix.mul_one, Matrix.mul_assoc]
  have k : atClock (.inl ()) (marks a b) = stamp a := by
    rw [marks, Bell.at_prepend, report_clock, one_mul]
    rfl
  rw [k, show atClock (.inl ()) ([] : List (Mark m)) = 1 from rfl, map_one, Matrix.one_mul]

theorem stamp_matrix (a : Mask (Data m)) :
    Pauli.toMatrix (stamp a) =
      Complex.I ^ (stamp a).phase.val • pa (blank a.1, blank a.2) := by
  ext y x
  rw [Matrix.smul_apply, smul_eq_mul, pa_apply, Pauli.toMatrix_apply, (bits a).1, (bits a).2]
  split <;> simp [*, F2.sign]

theorem cap (M : Matrix (Bits m) (Bits m) ℂ) (s : Word m) (a : Mask (Data m)) :
    capped s M * pa a = capped s (M * pa (blank a.1, blank a.2)) := by
  ext y x
  rw [pa_right, capped_eq, capped_eq, Matrix.submatrix_apply, Matrix.submatrix_apply, pa_right]
  have eq : Sum.elim (0 : Word m) x + blank a.1 = Sum.elim (0 : Word m) (x + a.1) := by
    funext i
    cases i <;> simp [blank]
  have dot : blank a.2 ⬝ᵥ Sum.elim (0 : Word m) x = a.2 ⬝ᵥ x := by
    simp [dotProduct, Fintype.sum_sum_type, blank]
  rw [eq, dot]

noncomputable def gain (a : Mask (Data m)) :=
  Complex.I ^ (stamp a).phase.val * F2.sign ℂ (a.2 ⬝ᵥ a.1)

theorem gain_unit (a : Mask (Data m)) : ‖gain a‖ = 1 := by simp [gain, F2.sign]

theorem measured_eq (a : Mask (Data m)) (b s : Word m) :
    measured (marks a b) s =
      gain a • (project (surfaceMergeHZ m) (s + b) * (zph a.2 * shift a.1)) := by
  have h : capped (s + b) (run [] clocks) = project (surfaceMergeHZ m) (s + b) := by
    have eq := measured_empty (s + b)
    rw [measured, show flips ([] : List (Mark m)) = 0 from rfl, add_zero, clean_eq,
      serial_diag] at eq
    exact eq
  rw [measured, flips_marks, start, stamp_matrix, Matrix.mul_smul]
  have k (c : ℂ) (M : Matrix (Bits m) (Bits m) ℂ) :
      capped (s + b) (c • M) = c • capped (s + b) M := by
    rw [capped_eq, capped_eq]
    rfl
  rw [k, ← cap, h, pa, CodeGrowth.W, shift_mul_zph, Matrix.mul_smul, smul_smul]
  rfl

end LatticeSurgery.Seam.Parallel.Merged
