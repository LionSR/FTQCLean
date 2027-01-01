/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Merged.Circuit

/-!
# The physical surgery instrument with an arbitrary reference

The raw chronological circuit and its rephased representative have
the same unnormalized operator on each record. Thus the representative
can be substituted in arbitrary continuations, even if the bridge bit
is visible. Both orientations and both logical parities are covered.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged

open Bell (Mask pa pa_apply pa_right)
open Noise (DataBits)

open scoped Kronecker
open PatchRegister
open Bell (EndDraw MergeTape Joint evolve)

variable {m T n : ℕ} {J : Type} [Fintype J] [DecidableEq J]
    (g : Pair n) (f : Ledger m T) (d : EndDraw m)

noncomputable def surgery (r : MergeTape m T) :=
  PatchRegister.lift g.i g.j (g.oriented (merge f d r))

/-- A change of Kraus phase alone. There is no operation or
control wire for this choice of representative. -/
noncomputable def representative (r : MergeTape m T) := scalar f r.1 • surgery g f d r

theorem representative_eq :
    representative g f d = Bell.surgery g (history f) d := by
  funext r
  unfold representative surgery Bell.surgery
  rw [← merge_eq]
  have orient : g.oriented (scalar f r.1 • merge f d r) =
      scalar f r.1 • g.oriented (merge f d r) := by
    unfold Pair.oriented
    split
    · rw [Matrix.mul_smul, Matrix.smul_mul]
    · rfl
  rw [orient]
  ext x y
  simp only [PatchRegister.lift, Matrix.smul_apply, smul_eq_mul, mul_assoc]

theorem representative_tp : Kraus.IsTP (representative g f d) := by
  rw [representative_eq]
  exact Bell.surgery_tp _ _ _

theorem scalar_star (r : Bell.SplitTape m T) : scalar f r * star (scalar f r) = 1 := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, scalar_unit]
  norm_num

theorem surgery_tp : Kraus.IsTP (surgery g f d) := by
  refine Eq.trans ?_ (representative_tp g f d)
  apply sum_congr rfl
  intro r _
  rw [representative, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, mul_comm (star _), scalar_star, one_smul]

theorem record_channel (r : MergeTape m T) (ρ : Joint n m J) :
    evolve (surgery g f d r) ρ = evolve (representative g f d r) ρ := by
  unfold evolve
  rw [representative, smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, scalar_star, one_smul]

theorem merge_channel (ρ : Joint n m J) (herm : ρ.IsHermitian)
    (enc : ∀ r j, (fun x => ρ (x, r) j) ∈ surfRegCode n m)
    (a : Bell.Frame n m)
    (good : ¬ (Bell.augmented (history f) (Bell.enter g a) d.arrive).Fails) (b : F2) :
    (∑ t with Bell.parity t = b, evolve (surgery g f d t) (evolve a.op ρ)) =
      evolve (Bell.leave g a d).op (evolve (g.ideal m b) ρ) := by
  simp only [record_channel, representative_eq]
  exact Bell.merge_channel ρ herm enc a g _ d good b

end LatticeSurgery.Seam.Parallel.Merged
