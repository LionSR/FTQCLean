/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Unmask
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Fixed

/-!
# Attaining the contrast bound at every finite size

In the physical readout-only model, averaging the attainable
rule over the independent physical draw produces the product
of the row contrasts exactly. Thus the oracle lower bound is
tight even for the ordinary controller.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Readout

open ToggleLaw

variable {w : ℕ} (hw : w ≤ T + 1) {p : ℝ} (hp : 0 < p) (hu : p < 1)

theorem average {A : Type} [Fintype A] (M : Source A) (g : Support m T → ℝ) :
    ∑ z, M.weight z * g (Marked.support z) = ∑ S, weight M.p S * g S := by
  have e (S : Support m T) : weight M.p S = fiberWeight Marked.support M.weight S :=
    (Marked.marginal S M.p M.valid.sum_eq_one).symm
  simp_rw [e, fiberWeight, sum_filter, sum_mul]
  rw [sum_comm (s := (univ : Finset (Support m T)))]
  simp [ite_mul]

theorem achieves (m : ℕ) (b : F2) :
    (source hp hu).law (rule hw p m) b b = success p m w := by
  let M := source hp hu
  have k := factor_vote p (fun j : Fin (m + 1) => firstSites j hw) univ
    (fun _ _ _ _ ne => separate hw ne)
  rw [card_univ, Fintype.card_fin] at k
  change ∑ S : Support m T, weight p S * gain (p := p) hw S =
    contrast p (Fin w) ^ (m + 1) at k
  have step : M.law (rule hw p m) b b =
      ∑ z : Tape Unit m T, M.weight z *
        ((1 + gain (p := p) hw (Marked.support z)) / 2) := by
    unfold Source.law Source.raw
    simp_rw [sum_mul]
    rw [sum_comm]
    refine sum_congr rfl fun z _ => ?_
    simp only [mul_assoc, ← mul_sum]
    exact congrArg (M.weight z * ·) (success_on_tape hw hp hu z b)
  rw [step, average M (fun S : Support m T => (1 + gain (p := p) hw S) / 2)]
  change (∑ S : Support m T, weight p S * ((1 + gain (p := p) hw S) / 2)) = _
  simp only [← mul_div_assoc, mul_add, mul_one, ← sum_div, sum_add_distrib, k, success]
  rw [show ∑ S : Support m T, weight p S = 1 from sum_faultWeight _]

theorem exact_chance (m : ℕ) :
    (source hp hu).chance hw m = success p m w := by
  have a := ((source hp hu).envelope hw m).2
  rw [rate] at a
  have b := (source hp hu).pair_sum hw (rule hw p m)
  rw [F2.sum_eq, achieves, achieves] at b
  linarith only [a, b]

include hw in
theorem sharp (m k : ℕ) :
    (source hp hu).informed m T w k = 1 - success p m w ^ k := by
  rw [Source.sharp _ hw, exact_chance]

end Readout
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
