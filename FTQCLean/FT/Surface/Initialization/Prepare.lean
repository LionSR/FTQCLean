/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Readings

/-!
# The physical state on each private record

All unnormalized output vectors are proportional to the same
Pauli displacement of the desired state. Total probability is one
for each fixed fault draw. This uses both check families and all
preparation, storage, readout and feedback marks.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

variable (f : Pulse P X Z)

noncomputable def displaced := pa (B.residual plus f) *ᵥ B.goal plus

theorem displaced_mass : mass (B.displaced plus f) = 1 :=
  (Register.mass_isometry (Bell.pa_iso _) _).trans (B.unit plus)

theorem total : ∑ r, mass (B.prepare plus f r) = 1 :=
  (mass_tp (B.complete plus f) _).trans (start plus P)

/-- It suffices to check each open-boundary correction on precisely
the compatible records. The zero-weight branches impose no condition. -/
theorem pureWith (r : Tape P X Z) (u x : Mask P)
    (cx : ∀ s, Detector.Matches B.x.H (!plus) (B.R.xHistory f) s (fun i => (r i).1) →
      B.x.state (!plus) (u.1 + FrameDem.final (B.R.xHistory f) + B.x.gauge (!plus) s) =
        B.x.state (!plus) x.1)
    (cz : ∀ t, Detector.Matches B.z.H plus (B.R.zHistory f) t (fun i => (r i).2) →
      B.z.state plus (u.2 + FrameDem.final (B.R.zHistory f) + B.z.gauge plus t) =
        B.z.state plus x.2) :
    ∃ c : ℂ, (pa (finalFault f) * (pa u * B.R.run f r (Fin.last _))) *ᵥ product plus P =
      c • (pa x *ᵥ B.goal plus) := by
  obtain ⟨s, t, a, e, ok⟩ := B.branchWith plus f r u
  rw [e]
  by_cases ha : a = 0
  · exact ⟨0, by simp [ha]⟩
  by_cases h : M B.G.HZ B.G.HX s t *ᵥ product plus P = 0
  · exact ⟨0, by simp [h]⟩
  obtain ⟨hs, ht⟩ := B.first plus h
  have hx := compatible B.x (!plus) (B.R.xHistory f) s (fun i => (r i).1) hs
    (fun i => by rw [B.dataX]; exact (ok ha i).1)
  have hz := compatible B.z plus (B.R.zHistory f) t (fun i => (r i).2) ht
    (fun i => by rw [B.dataZ]; exact (ok ha i).2)
  let v : Mask P := (B.x.gauge (!plus) s, B.z.gauge plus t)
  obtain ⟨b, hb⟩ := B.projected plus
  obtain ⟨d, hd⟩ := Bell.pa_mul (u + B.after f) v
  obtain ⟨l, hl⟩ := B.equivalent plus (u + B.after f + v) x
    (cx _ hx) (cz _ hz)
  refine ⟨a * (b * (d * l)), ?_⟩
  rw [B.gauge plus hs ht, hb, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  change a • b • ((pa (u + B.after f) * pa v) *ᵥ B.goal plus) = _
  rw [hd, Matrix.smul_mulVec, hl, smul_smul, smul_smul, smul_smul]
  simp only [mul_assoc]

theorem pure (r : Tape P X Z) :
    ∃ c : ℂ, B.prepare plus f r = c • B.displaced plus f :=
  B.pureWith plus f r (B.feed plus r) (B.residual plus f)
    (fun _ h => B.x.correct _ h) (fun _ h => B.z.correct _ h)

theorem decomposition :
    ∃ c : Tape P X Z → ℂ, (∑ r, Complex.normSq (c r)) = 1 ∧
      ∀ r, B.prepare plus f r = c r • B.displaced plus f := by
  choose c hc using B.pure plus f
  refine ⟨c, ?_, hc⟩
  simpa only [hc, mass_smul, B.displaced_mass, mul_one] using B.total plus f

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
