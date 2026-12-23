/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Physical

/-!
# Measured memory bound for local channels close in diamond norm
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

open SignedClock Entrance SupportedChannel
variable {δ : ℝ}

namespace Relay

variable (z : Relay x t) (S : Ports) [Nonempty S]

theorem coherent (hz : Charge z.bad δ (128 * δ)) (hδ : 0 ≤ δ)
    (b : Wire S Q) (T : Finset S) (d : Hardware (alphabet x) (S × z.names)) (hd : d.Close δ) :
    let M := density (z.coding S b)
    IsProbDist ((z.rows S).net.noisy d M (wrong b T)) ∧
    (z.rows S).net.noisy d M (wrong b T) true ≤ (128 * δ) ^ T.card := by
  intro M
  have hp := density_psd (z.coding S b)
  have he : M.trace.re = 1 := by rw [density_trace, Complex.one_re]
  refine ⟨Net.noisy_dist _ d hp he _, ?_⟩
  have hr : rectangularTraceNorm M = 1 := by
    rw [rectangularTraceNorm_eq_re_trace_of_posSemidef hp, he]
  let X := (z.net S).reports d M (wrong b T)
  have hi := Net.inclusive_bound _ (z.once_net S) d hd hδ M (wrong b T)
  rw [hr] at hi
  have hu : enabled (Seam.active (S × z.names)) = fun _ => true := by
    funext j
    simp [enabled, Seam.active]
  rw [Net.noisy, (z.ordered S).run d, ← hu]
  refine (z.tests S).measured (fun _ => hz) hδ (by positivity) X hi T true ?_
  intro F hF E hE
  have hh : Hits F (enabled (mask (Seam.active _) E)) := by
    intro i hi
    by_contra hn
    simp [enabled, mask, show i ∉ E from fun he => hn (hE he)] at hi
  exact z.report S b hh hF (cross_pull _ ((z.net S).run_mem _ d))

end Relay

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
