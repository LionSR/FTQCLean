/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Mistake
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Law
import FTQCLean.FT.AharonovBenOr.Network.Basis.Law
import FTQCLean.FT.AharonovBenOr.Threshold.Backend.ClockCoherence

/-!
# Observed wrong-symbol probabilities on actual noisy rows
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

open SignedClock PhysicalClock Entrance SupportedChannel
variable {δ : ℝ}

namespace Relay

variable (z : Relay x t) (S : Ports) [Nonempty S]

def rows : Rows (alphabet x) (S × z.names) (grid z.pins S) S :=
  (z.net S).timeline (z.timed_net S)

theorem ordered : Reorders (z.net S) (z.rows S).net :=
  (z.net S).timeline_spec _

theorem stochastic (hz : Charge z.bad δ (128 * δ)) (hδ : 0 ≤ δ)
    (b : Wire S Q) (T : Finset S) {Ω : Type} [Fintype Ω]
    (law : FaultRecordLaw (z.rows S).net.Live Ω) (hb : ∀ i, law.rates i ≤ δ)
    (d : ∀ F, Ω → (z.rows S).Fault F) :
    IsProbDist ((z.rows S).law (z.coding S b) (wrong b T) law d) ∧
    (z.rows S).law (z.coding S b) (wrong b T) law d true ≤ (128 * δ) ^ T.card := by
  let r := z.rows S
  let out (y : Finset r.net.Live × Ω) := born (wrong b T)
    ((r.operate (r.flags y.1) (d y.1 y.2)).map (density (z.coding S b)))
  have hd (y) : IsProbDist (out y) := by
    refine born_dist _ (KrausFamily.map_posSemidef _ (density_psd _)) ?_
    rw [KrausFamily.trace_map (r.operate_tp _ _), density_trace, Complex.one_re]
  refine ⟨mix_isProbDist law out hd,
    (z.tests S).actual (fun _ => hz) hδ (by positivity) law r.ledger
      (injective_rate law r.ledger hδ hb) out hd T true ?_⟩
  intro y hy
  rw [← map_eq_image] at hy
  exact z.report S b (fun _ hi => of_decide_eq_true hi) hy
    ((z.net S).response_le _ ((z.ordered S).response _ (r.operate_mem _ _)))

end Relay

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
