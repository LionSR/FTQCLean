/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Decision

/-!
# Completing the destructive split does not repair an emitted bit

Run the actual idle, bridge measurement, frame feedback and
Bell terminal. The terminal faults are arbitrary, even as a
function of the private prefix. Summing out the new outcomes
gives exactly the raw mass used by the likelihood comparison.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open Noise (bridgeRead)
open Bell (EndDraw Sheet)

theorem split_tp (f : Ledger m T) : Kraus.IsTP (read f) := by
  have h : (idle f)ᴴ * idle f = 1 := by
    rw [idle_eq, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (zph _)ᴴ, (Matrix.conjTranspose_mul_of_mem_unitaryGroup
        (Pauli.toMatrix_mem_unitaryGroup _)), Matrix.one_mul,
        (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _))]
  exact tp_correct (tp_after (tp_bridgeRead m) h) (A := fun t => Pauli.toMatrix (Split.frame t))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))

theorem preserves {I X Y : Type} [Fintype X] [Fintype I] [Fintype Y] [DecidableEq X]
    {L : I → Matrix Y X ℂ} (h : Kraus.IsTP L) (v : X → ℂ) :
    ∑ i, mass (L i *ᵥ v) = mass v := by
  unfold Kraus.IsTP at h
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum, mass_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, ← dotProduct_sum, ← Matrix.sum_mulVec, h, Matrix.one_mulVec]

theorem after (f : Ledger m T) (d : (Fin m → F2) → EndDraw m) (o : Reports m T) (b : F2) :
    ∑ t, ∑ r : Sheet m, mass (Merged.merge f (d t) ((o, t), r) *ᵥ basis m b 0) =
      born f b o := by
  refine Eq.trans (sum_congr rfl fun t _ => ?_) (preserves (split_tp f)
    (channel f o *ᵥ basis m b 0))
  simp only [Merged.merge, Merged.split, ← Matrix.mulVec_mulVec]
  exact mass_tp ((d t).terminal_tp (Bell.mergeDecode (o, t))) _

variable {w : ℕ} (D : Decision m T w)

noncomputable def finished (p : ℝ)
    (d : Support m T → Reports m T → (Fin m → F2) → EndDraw m) (b y : F2) :=
  ∑ S : Support m T, faultWeight (fun _ => p) S *
    ∑ o : Reports m T,
      (∑ t, ∑ r : Sheet m,
        mass (Merged.merge (ledger S) (d S o t) ((o, t), r) *ᵥ basis m b 0)) * D.answer o y

theorem marginal (p : ℝ) (d : Support m T → Reports m T → (Fin m → F2) → EndDraw m)
    (b : F2) : finished D p d b = bitLaw D p b := by
  funext y
  unfold finished bitLaw raw
  simp_rw [after, mul_sum, sum_mul, mul_assoc]
  rw [sum_comm]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
