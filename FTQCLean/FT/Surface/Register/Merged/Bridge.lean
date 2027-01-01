/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Round

/-!
# The final merged data layer and bridge read

Every wire, including every bridge wire, receives one physical
two-component mark at the final boundary. The native contraction
is computed directly with the bridge X bras. A bridge X contributes
a sign on the reported branch. No fault value is consulted to
change a public bit or apply a correction.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open Memory.Extraction
open Noise (bridgeRead)

variable {m T : ℕ}

variable (f : Ledger m T)

def finalX := fun q => (finalMark f q).1

def finalZ := fun q => (finalMark f q).2

def oldX := finalX f ∘ Sum.inl

noncomputable def idle := Matrix.piKronecker (fun q => wirePauli (finalMark f q))

theorem idle_eq : idle f = zph (finalZ f) * shift (finalX f) := by
  rw [tensor_pauli]
  rfl

variable (t : Fin m → F2)

noncomputable def read := Pauli.toMatrix (Split.frame t) * (bridgeRead t * idle f)

def bridgeSign :=
  finalZ f ⬝ᵥ finalX f + t ⬝ᵥ (finalX f ∘ Sum.inr) + Split.frameMask t ⬝ᵥ oldX f

theorem reverse_order {I : Type} [Fintype I] [DecidableEq I] (x z : I → F2) :
    zph z * shift x = F2.sign ℂ (z ⬝ᵥ x) • (shift x * zph z) := by
  rw [shift_mul_zph, smul_smul, F2.sign_mul_self, one_smul]

theorem shift_read :
    bridgeRead t * shift (finalX f) =
      F2.sign ℂ (t ⬝ᵥ (finalX f ∘ Sum.inr)) • (shift (oldX f) * bridgeRead t) := by
  have h := Noise.bridgeRead_pauli t (Pauli.ofX (finalX f))
  rw [GenPauli.ofX_x, GenPauli.ofX_z, show (0 : DataBits m) ∘ Sum.inr = 0 from rfl,
    add_zero] at h
  exact h

theorem read_eq :
    F2.sign ℂ (bridgeSign f t) • read f t =
      shift (history f).terminal * (Pauli.toMatrix (Split.frame t) *
        (bridgeRead t * zph (FrameDem.data (history f).extra (Fin.last (T + 1))))) := by
  have e : (history f).terminal = oldX f := rfl
  rw [read, idle_eq, reverse_order, Matrix.mul_smul, ← Matrix.mul_assoc (bridgeRead _),
    shift_read, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Time.frame_toMatrix, ← Matrix.mul_assoc (zph _), ← Matrix.mul_assoc (zph _),
    reverse_order (oldX f), Matrix.smul_mul, Matrix.smul_mul, smul_smul, smul_smul,
    smul_smul, ← sign_add, ← sign_add, ← sign_add, e, late_z]
  have zero : bridgeSign f t + (finalZ f ⬝ᵥ finalX f + (t ⬝ᵥ (finalX f ∘ Sum.inr) +
      Split.frameMask t ⬝ᵥ oldX f)) = 0 := by
    rw [← add_assoc (finalZ f ⬝ᵥ finalX f), ← bridgeSign, CharTwo.add_self_eq_zero]
  rw [add_assoc, add_assoc, zero]
  simp only [F2.sign, ZMod.val_zero, pow_zero, one_smul, Matrix.mul_assoc]
  rfl

end LatticeSurgery.Seam.Parallel.Merged
