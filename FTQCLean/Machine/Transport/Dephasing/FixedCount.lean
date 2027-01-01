/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MaskChannel
import FTQCLean.Machine.Transport.Dephasing.UniformSurvivors
import FTQCLean.Machine.Transport.Timing.ContactLength

/-!
# Fixed-count correlated dephasing on the movers only

An explicit joint law for the adaptive converses. At each move keep
exactly the integer part of the allowed number of survivors, uniformly
without replacement. All other commands and stationary atoms are noiseless.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.UniformSurvivors

variable {A : Type} [Fintype A] {T₂ : ℝ}

/-- Atoms whose sites change under the command. -/
def movers (c : Conf A) : Op A → Finset A
  | .move p _ => univ.filter fun i => p i ≠ c.pos i
  | _ => ∅

private noncomputable def cap (T₂ : ℝ) (o : Op A) : ℝ := exp (-(moving o / T₂))

/-- Number of moving atoms that retain their phase. -/
noncomputable def count (T₂ : ℝ) (c : Conf A) (o : Op A) : ℕ :=
  ⌊cap T₂ o * (movers c o).card⌋₊

omit [Fintype A] in
private theorem cap_le (hT : 0 < T₂) (o : Op A) : cap T₂ o ≤ 1 :=
  exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))

private theorem count_le (hT : 0 < T₂) (c : Conf A) (o : Op A) :
    count T₂ c o ≤ (movers c o).card :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (by positivity) (cap_le hT o))

/-- The underlying upper profile is definitionally
`SiteLaw.movingOnly A hT`, as for independent dephasing. -/
noncomputable def movingOnly (A : Type) [Fintype A] [DecidableEq A] (hT : 0 < T₂) :
    JointLaw A :=
  JointLaw.ofMasks (SiteLaw.movingOnly A hT)
    (fun c o => law (movers c o) (count T₂ c o))
    (fun c o => nonneg _ _)
    (fun c o => total (count_le hT c o))
    (fun c o => by
      have he : (SiteLaw.movingOnly A hT).keep c o =
          fun i => if i ∈ movers c o then cap T₂ o else 1 := by
        funext i
        cases o <;> simp [SiteLaw.movingOnly, movers, cap, moving]
      rw [he]
      exact survival (count_le hT c o) (exp_pos _).le (cap_le hT o)
        (Nat.floor_le (by unfold cap; positivity)))

end AtomArray.Transport.PhaseNoise.UniformSurvivors
