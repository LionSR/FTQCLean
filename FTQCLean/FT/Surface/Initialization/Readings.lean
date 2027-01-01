/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Initialization.Equivalence

/-!
# Reading both open-boundary histories from the same scans

Move the marks to their effective locations. Only branches compatible
with both histories can have nonzero mass. The final Pauli includes
the faults incurred by the feedback pulse itself.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)
open FrameDem

theorem compatible {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q) (known : Bool)
    (g : Checks.Site P Q → F2) (s : Q → F2) (r : Checks.Reports P Q)
    (h : known = true → s = 0) (e : ∀ i, r i + flip g i + A.H *ᵥ acc g i.castSucc = s) :
    Detector.Matches A.H known g s r := by
  refine ⟨h, fun i => ?_⟩
  have eq : flipE g i.castSucc = flip g i := by
    simp only [flipE, Fin.val_castSucc, Fin.is_lt, ↓reduceDIte]
  rw [FrameDem.record, eq, ← e i, add_assoc (r i), add_comm (flip g i),
    add_left_comm, F2.vec_add_self, add_zero]

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool)

variable (f : Pulse P X Z) (r : Tape P X Z)

noncomputable def before : Mask P :=
  (acc (B.R.xHistory f) (Fin.last _).castSucc, acc (B.R.zHistory f) (Fin.last _).castSucc)

noncomputable def after : Mask P := (final (B.R.xHistory f), final (B.R.zHistory f))

theorem combineWith (u : Mask P) :
    Bell.Scales (pa (finalFault f) * (pa u * pa (B.before f)))
      (pa (u + B.after f)) := by
  refine ((Bell.pa_mul _ _).left _).trans ((Bell.pa_mul _ _).trans ?_)
  have e : finalFault f + B.before f = B.after f := by
    apply Prod.ext
    · change (fun q => (finalMark f q).1) + _ = _
      rw [← B.R.x_end]
      exact acc_final _
    change (fun q => (finalMark f q).2) + _ = _
    rw [← B.R.z_end]
    exact acc_final _
  rw [add_left_comm, e]

theorem combine :
    Bell.Scales (pa (finalFault f) * (pa (B.feed plus r) * pa (B.before f)))
      (pa (B.feed plus r + B.after f)) := B.combineWith f _

theorem branchWith (u : Mask P) :
    ∃ (s : Z → F2) (t : X → F2) (c : ℂ),
      (pa (finalFault f) * (pa u * B.R.run f r (Fin.last _))) *ᵥ product plus P =
        c • (pa (u + B.after f) *ᵥ (M B.G.HZ B.G.HX s t *ᵥ product plus P)) ∧
      (c ≠ 0 → ∀ i,
        (r i).1 + flip (B.R.xHistory f) i + B.G.HZ *ᵥ acc (B.R.xHistory f) i.castSucc = s ∧
        (r i).2 + flip (B.R.zHistory f) i + B.G.HX *ᵥ acc (B.R.zHistory f) i.castSucc = t) := by
  obtain ⟨a, e, good⟩ := B.G.rounds_eq (B.R.xHistory f) (B.R.zHistory f)
    (fun i => (r i).1) (fun i => (r i).2) (Fin.last _)
  obtain ⟨b, h⟩ := B.combineWith f u
  have step : W (acc (B.R.xHistory f) (Fin.last _).castSucc)
      (acc (B.R.zHistory f) (Fin.last _).castSucc) = pa (B.before f) := rfl
  let k := F2.sign ℂ
    (totalPhase (B.R.growthSign f) (Fin.last (Fintype.card P)))
  refine ⟨B.G.sZ0 (B.R.xHistory f) (fun i => (r i).1),
    B.G.sX0 (B.R.zHistory f) (fun i => (r i).2), k * a * b, ?_, fun hn i => ?_⟩
  · rw [B.R.growth_through f B.G B.scanZ B.scanX, e, smul_smul,
      Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc (pa u),
      ← Matrix.mul_assoc, step, h, Matrix.smul_mul, smul_smul, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec]
  have ha : a ≠ 0 := fun z => hn (by rw [z, mul_zero, zero_mul])
  exact good ha i (Fin.le_last _)

theorem branch :
    ∃ (s : Z → F2) (t : X → F2) (c : ℂ),
      B.prepare plus f r = c • (pa (B.feed plus r + B.after f) *ᵥ
        (M B.G.HZ B.G.HX s t *ᵥ product plus P)) ∧
      (c ≠ 0 → ∀ i,
        (r i).1 + flip (B.R.xHistory f) i + B.G.HZ *ᵥ acc (B.R.xHistory f) i.castSucc = s ∧
        (r i).2 + flip (B.R.zHistory f) i + B.G.HX *ᵥ acc (B.R.zHistory f) i.castSucc = t) :=
  B.branchWith plus f r _

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
