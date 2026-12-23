/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Live.PrivateRejectionFlags
import FTQCLean.FT.AharonovBenOr.Gadget.Recovery.FlaggedFourierBranch

/-!
# Using the physical private flag sites

Reindex the coherent prepared bank so its actual output qudits are the
controls of the transversal phase-check coupling. The probe and compiler
workspace remain live. The data and target here are already in the
rotated basis.
-/

open Matrix QuantumCircuit
open FTQCLean.ReversibleArithmetic

namespace FTQCLean.AharonovBenOr.PrivateRejectionFlags

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime]

abbrev SpareBank (I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  I → {s : CompilerSite I p // s ≠ flagSite p} → ZMod p

/-- Separate the designated flag site in every lane without copying
or measuring it. -/
def splitFlags : Bank I p ≃ SpareBank I p × Word I p where
  toFun z := (fun j s => z j s.val, flags p z)
  invFun a j s := if h : s = flagSite p then a.2 j else a.1 j ⟨s, h⟩
  left_inv z := by
    funext j s
    by_cases h : s = flagSite p
    · subst s
      simp [flags]
    · simp [h]
  right_inv a := by
    apply Prod.ext
    · funext j s
      exact dite_eq_right s.property
    · funext j
      simp [flags]

abbrev LiveData (R I : Type) (p : ℕ) := (R × Word I p) × Word I p
abbrev ControlInput (R I : Type) (p : ℕ) := Input (LiveData R I p) I p
abbrev ControlOutput (R I : Type) (p : ℕ) [Fintype I] [NeZero p] :=
  Output (LiveData R I p) I p

abbrev Spectator (R I : Type) (p : ℕ) [Fintype I] [Fact p.Prime] :=
  (R × Word I p) × SpareBank I p

-- Keep typeclass search for the nested joint matrix bases at the word
-- and workspace boundaries.
local instance : DecidableEq (Word I p) := inferInstance
local instance : DecidableEq (Bank I p) := inferInstance
local instance : DecidableEq (SpareBank I p) := inferInstance
local instance : DecidableEq (LiveData R I p) := inferInstance
local instance : DecidableEq (ControlInput R I p) := inferInstance
local instance : DecidableEq (ControlOutput R I p) := inferInstance
local instance : DecidableEq (Spectator R I p) := inferInstance

/-- Only reindex physical ports: the flag word supplied to #94 is the
word on the independent predicate output sites. -/
def controlBasis : ControlOutput R I p ≃
    FlaggedCoupling.Joint (Spectator R I p) I p × Word I p where
  toFun
    | ((((r, x), y), w), bank) =>
      (((((r, w), (splitFlags p bank).1), (splitFlags p bank).2), x), y)
  invFun
    | (((((r, w), spare), f), x), y) => ((((r, x), y), w), (splitFlags p).symm (spare, f))
  left_inv z := by
    rcases z with ⟨⟨⟨⟨r, x⟩, y⟩, w⟩, bank⟩
    change ((((r, x), y), w), (splitFlags p).symm (splitFlags p bank)) = _
    rw [Equiv.symm_apply_apply]
  right_inv z := by
    rcases z with ⟨⟨⟨⟨⟨r, w⟩, spare⟩, f⟩, x⟩, y⟩
    dsimp only
    rw [Equiv.apply_symm_apply]

def controlPerm (g : Word I p) : Equiv.Perm (ControlOutput R I p) :=
  (controlBasis p).trans
    ((controlledAdd (FlaggedCoupling.jointOffset p g)).trans (controlBasis p).symm)

/-- Native conditional layer evaluated on the prepared layout. -/
noncomputable def nativeControl (R : Type) [DecidableEq R] (g : Word I p) :
    Matrix (ControlOutput R I p) (ControlOutput R I p) ℂ :=
  (FlaggedCoupling.withReference p (Spectator R I p) g).submatrix (controlBasis p) (controlBasis p)

omit [Fintype R] in
theorem nativeControl_eq (g : Word I p) :
    nativeControl p R g = Qudit.permMatrix (controlPerm p g) := by
  ext y x
  rw [nativeControl, FlaggedCoupling.withReference_eq, Matrix.submatrix_apply,
    Qudit.permMatrix_apply]
  simp only [forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq, controlPerm, Equiv.trans_apply]
  exact ite_congr (propext ((controlBasis p).eq_symm_apply.symm)) (fun _ => rfl) (fun _ => rfl)

noncomputable def controlledPrepared (C : Set (Word I p)) (g : Word I p) :
    ControlInput R I p ↪ ControlOutput R I p :=
  (prepared p C).trans (controlPerm p g).toEmbedding

/-- Compose the actual flag preparation with the actual native coupling. -/
noncomputable def prepareAndControl (R : Type) [Fintype R] [DecidableEq R]
    (C : Set (Word I p)) (g : Word I p) : Matrix (ControlOutput R I p) (ControlInput R I p) ℂ :=
  nativeControl p R g * prepare p (LiveData R I p) C

theorem prepareAndControl_eq (C : Set (Word I p)) (g : Word I p) :
    prepareAndControl p R C g = Matrix.basisInclusion (controlledPrepared p C g) := by
  ext y x
  rw [prepareAndControl, nativeControl_eq, prepare_eq, Matrix.mul_basisInclusion_apply,
    Qudit.permMatrix_apply]
  rfl

omit [Fintype R] [DecidableEq R] in
/-- The actual target addition is enabled at a coordinate by that
lane's own physical rejection result. -/
theorem controlledPrepared_target (C : Set (Word I p)) (g : Word I p)
    (r : R) (x y w : Word I p) :
    (controlledPrepared p C g ((((r, x), y), w) : ControlInput R I p)).1.1.2 =
      y + FlaggedCoupling.offset p g (fun _ => reject p C w) x := by
  rfl

/-- The coherent control has unit amplitudes on its output image and
preserves arbitrary input coherences including a live reference. -/
theorem prepareAndControl_map_on_image (C : Set (Word I p)) (g : Word I p)
    (ρ : Matrix (ControlInput R I p) (ControlInput R I p) ℂ) (a b : ControlInput R I p) :
    (KrausFamily.single (prepareAndControl p R C g)).map ρ
        (controlledPrepared p C g a) (controlledPrepared p C g b) = ρ a b := by
  rw [KrausFamily.map_single, prepareAndControl_eq,
    Matrix.mul_conjTranspose_basisInclusion_apply_self, Matrix.basisInclusion_mul_apply_self]

end FTQCLean.AharonovBenOr.PrivateRejectionFlags
