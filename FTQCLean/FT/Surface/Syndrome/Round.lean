/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Syndrome.Basis

/-!
# Two successive noisy scans in complementary bases

The real record contains the Z scan followed by the X scan. Moving the
data error to the beginning also changes the first reported syndrome by
the Z syndrome of the X error contributed by the second scan. Both bases
use the same physical draw. A separate entry time charges one Pauli on each
data wire after a transversal operation, a preparation, or an idle.
-/

open Finset Matrix ManyBody QuantumCircuit
open ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Memory.Extraction

open LatticeSurgery.Seam.Time (shift_mul_shift)

abbrev Beat := Unit ⊕ Pulse ⊕ Pulse
abbrev single : Beat := .inl ()
abbrev zBeat (a : Pulse) : Beat := .inr (.inl a)
abbrev xBeat (a : Pulse) : Beat := .inr (.inr a)

theorem beat_count : Fintype.card Beat = 21 := by
  simp [Beat, Fintype.card_sum]

abbrev Vertex (P Z X : Type) := P ⊕ Z ⊕ X
abbrev Pattern (P Z X : Type) := Vertex P Z X → Beat → Stamp

structure Round (P Z X : Type) [Fintype P] [Fintype Z] [Fintype X] where
  sz : Scan P Z
  sx : Scan P X

variable {P Z X : Type} [Fintype P] [Fintype Z] [Fintype X]

def zDraw (f : Pattern P Z X) : Draw P Z :=
  Sum.elim (fun c t => f (.inr (.inl c)) (zBeat t)) (fun q t => f (.inl q) (zBeat t))

def xDraw (f : Pattern P Z X) : Draw P X :=
  Sum.elim (fun c t => f (.inr (.inr c)) (xBeat t)) (fun q t => f (.inl q) (xBeat t))

def beforeX (f : Pattern P Z X) (q : P) := (f (.inl q) single).1.1

def beforeZ (f : Pattern P Z X) (q : P) := (f (.inl q) single).1.2

namespace Round

variable (R : Round P Z X) (f : Pattern P Z X)

noncomputable def scanX := (R.sx.frame (xDraw f)).z + (R.sz.frame (zDraw f)).x
noncomputable def scanZ := (R.sx.frame (xDraw f)).x + (R.sz.frame (zDraw f)).z
noncomputable def zFlip :=
  (R.sz.frame (zDraw f)).flip + R.sz.check *ᵥ (R.sx.frame (xDraw f)).z
noncomputable def xFlip := (R.sx.frame (xDraw f)).flip
noncomputable def scanSign := (R.sx.frame (xDraw f)).phase + (R.sz.frame (zDraw f)).phase +
  R.scanZ f ⬝ᵥ (R.sx.frame (xDraw f)).z

noncomputable def dataX := R.scanX f + beforeX f
noncomputable def dataZ := R.scanZ f + beforeZ f
noncomputable def phase := R.scanSign f + beforeZ f ⬝ᵥ R.scanX f

noncomputable def effective : Vertex P Z X → F2 × F2
  | .inl q => (R.dataX f q, R.dataZ f q)
  | .inr (.inl c) => (R.zFlip f c, 0)
  | .inr (.inr c) => (0, R.xFlip f c)

variable [DecidableEq P]

private theorem phase_project (A : Matrix Z P F2) (s : Z → F2) (v : P → F2) :
    zph v * project A s = project A s * zph v := by
  rw [zph_eq, project, diagonal_mul_diagonal, diagonal_mul_diagonal]
  congr 1
  funext w
  exact mul_comm _ _

private theorem shift_project (A : Matrix Z P F2) (s : Z → F2) (v : P → F2) :
    shift v * project A s = project A (s + A *ᵥ v) * shift v := by
  ext y x
  rw [project, project, Matrix.mul_diagonal, Matrix.diagonal_mul,
    LatticeSurgery.Seam.Persistent.shift_apply]
  by_cases e : y = x + v
  · simp [e, Matrix.mulVec_add]
  · simp [e]

private theorem combine (A : Matrix Z P F2) (s : Z → F2) (a b c d : P → F2) :
    shift a * zph b * (project A s * (zph d * shift c)) =
      F2.sign ℂ ((b + d) ⬝ᵥ a) •
        (project A (s + A *ᵥ a) * (zph (b + d) * shift (a + c))) := by
  rw [Matrix.mul_assoc, ← Matrix.mul_assoc (zph b), phase_project, Matrix.mul_assoc _ (zph b),
    ← Matrix.mul_assoc (zph b), ← zph_add, ← Matrix.mul_assoc, shift_project,
    Matrix.mul_assoc, ← Matrix.mul_assoc (shift a), shift_mul_zph, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_assoc (zph _), shift_mul_shift]

variable [DecidableEq Z] [DecidableEq X]

noncomputable def scans (s : Z → F2) (t : X → F2) :=
  R.sx.recordX (xDraw f) t * R.sz.record (zDraw f) s

theorem scans_eq (s : Z → F2) (t : X → F2) :
    R.scans f s t = F2.sign ℂ (R.scanSign f) •
      (xMeas R.sx.check (t + R.xFlip f) *
        (project R.sz.check (s + R.zFlip f) * (zph (R.scanZ f) * shift (R.scanX f)))) := by
  rw [scans, Scan.recordX_eq, Scan.record_eq, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.mul_assoc, combine, Matrix.mul_smul, smul_smul, smul_smul, ← sign_add, ← sign_add,
    add_assoc s]
  rfl

noncomputable def record (s : Z → F2) (t : X → F2) :=
  R.scans f s t * (zph (beforeZ f) * shift (beforeX f))

theorem record_eq (s : Z → F2) (t : X → F2) :
    R.record f s t = F2.sign ℂ (R.phase f) •
      (xMeas R.sx.check (t + R.xFlip f) *
        (project R.sz.check (s + R.zFlip f) * (zph (R.dataZ f) * shift (R.dataX f)))) := by
  rw [record, scans_eq, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc (project _ _),
    Matrix.mul_assoc (zph _), ← Matrix.mul_assoc (shift _), shift_mul_zph, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, ← sign_add,
    Matrix.mul_assoc (zph (beforeZ f)), Seam.Time.shift_mul_shift, ← Matrix.mul_assoc (zph _),
        ← zph_add]
  rfl

theorem clean (s : Z → F2) (t : X → F2) :
    R.record 0 s t = xMeas R.sx.check t * project R.sz.check s := by
  have z : zDraw (0 : Pattern P Z X) = 0 := by funext w a; cases w <;> rfl
  have x : xDraw (0 : Pattern P Z X) = 0 := by funext w a; cases w <;> rfl
  rw [record, scans, z, x, Scan.cleanX, Scan.clean]
  change _ * (zph (0 : P → F2) * shift 0) = _
  simp

end Round

end LatticeSurgery.Seam.Parallel.Memory.Extraction
