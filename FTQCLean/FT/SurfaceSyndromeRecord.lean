/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceSyndromeFrame

/-!
# A recorded noisy syndrome scan on arbitrary data

Each native matching precedes the Pauli marks of that pulse. A list of
couplings is stored with the latest pulse at the head. The first and last
marks follow preparation and precede measurement respectively. The exact
branch matrix is a signed noisy projector, also for impossible records.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

variable {P C : Type} [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C]

noncomputable def project (A : Matrix C P F2) (s : C → F2) :
    Matrix (P → F2) (P → F2) ℂ :=
  diagonal fun b => if A *ᵥ b = s then 1 else 0

theorem move_flip {ι : Type} (s t v : ι → F2) : s = t + v ↔ t = s + v := by
  constructor <;> rintro rfl <;> rw [add_assoc, F2.vec_add_self, add_zero]

omit [Fintype P] [Fintype C] [DecidableEq P] [DecidableEq C] in
private theorem packed (s t : C → F2) (x y : P → F2) :
    Sum.elim s x = Sum.elim t y ↔ s = t ∧ x = y := by
  rw [Scan.pack_eq]
  exact and_congr funext_iff.symm funext_iff.symm

namespace Scan

variable (S : Scan P C) (f : Draw P C)

noncomputable def track : List Color → Frame P C
  | [] => (0 : Frame P C).update 0 (S.hit f first)
  | t :: ts => (track ts).update (S.partialCheck (t :: ts)) (S.hit f (link t))

noncomputable def frame : Frame P C :=
  (S.track f order).update S.check (S.hit f last)

omit [DecidableEq P] [DecidableEq C] in
theorem track_zero (ts : List Color) : S.track 0 ts = 0 := by
  induction ts with
  | nil => rw [track, hit_zero, Frame.update_zero]
  | cons t ts ih => rw [track, hit_zero, Frame.update_zero, ih]

omit [DecidableEq P] [DecidableEq C] in
theorem frame_zero : S.frame 0 = 0 := by
  rw [frame, hit_zero, Frame.update_zero, track_zero]

noncomputable def circuit : List Color → Matrix (C ⊕ P → F2) (P → F2) ℂ
  | [] => Frame.noise (S.hit f first) * S.start
  | t :: ts => Frame.noise (S.hit f (link t)) * (S.couple t * circuit ts)

theorem prefix_sound (ts : List Color) :
    (S.track f ts).Sound (S.partialCheck ts) (S.circuit f ts) := by
  induction ts with
  | nil =>
    rw [track, partial_nil, circuit]
    exact (Frame.sound_start S).fault _
  | cons t ts ih =>
    rw [track, circuit, partial_cons]
    exact (ih.cnot S t).fault _

noncomputable def record (s : C → F2) : Matrix (P → F2) (P → F2) ℂ :=
  S.finish s * (Frame.noise (S.hit f last) * S.circuit f order)

theorem record_eq (s : C → F2) :
    S.record f s = bitSign (S.frame f).phase •
      (project S.check (s + (S.frame f).flip) * (zph (S.frame f).z * shift (S.frame f).x)) := by
  have p := S.prefix_sound f order
  rw [partial_all] at p
  have h : (S.frame f).Sound S.check (Frame.noise (S.hit f last) * S.circuit f order) :=
    p.fault _
  ext y b
  rw [record, Matrix.mul_apply]
  simp only [finish_apply, ite_mul, one_mul, zero_mul, sum_ite_eq, mem_univ, ite_true]
  rw [h, Frame.pos, Matrix.smul_apply, project, Matrix.diagonal_mul, zph_eq,
    Matrix.diagonal_mul, LatticeSurgery.Seam.Persistent.shift_apply, smul_eq_mul]
  simp only [packed]
  by_cases e : y = b + (S.frame f).x
  · subst y
    simp only [move_flip s, Frame.exponent, sign_add, and_true, ite_true, mul_one]
    split_ifs <;> simp
  · simp [e]

/-- Clean scan as an exact operator on the full data space. -/
theorem clean (s : C → F2) : S.record 0 s = project S.check s := by
  rw [record_eq, frame_zero]
  change bitSign 0 • (project S.check (s + 0) * (zph 0 * shift 0)) = _
  simp [bitSign]

end Scan

end LatticeSurgery.Seam.Parallel.Memory.Extraction
