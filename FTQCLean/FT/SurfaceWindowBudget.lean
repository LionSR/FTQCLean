/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowSingleCharge
import FTQCLean.FT.SurfaceWindowCount

/-!
# Common physical rate for buffered feedback

Overflow and the original compiler's failures on the comparison
draw have separate witnesses on the original probability space.
Sliding feedback needs the same physical cutoff. Only the failure
budget changes to allow the additional cluster event.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

@[irreducible] noncomputable def rate : ℝ := Prepared.rate

theorem rate_eq : rate = Prepared.rate := by
  unfold rate
  rfl

theorem rate_pos : 0 < rate := by
  rw [rate_eq]
  exact Prepared.rate_pos

theorem previous_le : Prepared.rate ≤ 1 := Prepared.rate_le_one

private theorem small_enough :
    Sweep.Latency.Concurrent.Live.rate ≤ Buffer.t ^ 3 := by
  norm_num [Sweep.Latency.Concurrent.Live.rate, Sweep.Latency.Concurrent.Live.q, Buffer.t]

private theorem within_limit {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) (ht : p ≤ Buffer.t ^ 3) :
    Initialization.rate p ≤ Buffer.limit p := by
  refine le_min le_rfl ?_
  have a : 0 ≤ Charges.sideRate p := sq_nonneg _
  have b := Charges.side_le hp hu
  have c : loss (Charges.sideRate p) ≤ p := by unfold loss; nlinarith
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (sq_nonneg _) (c.trans ht) 17)
    (by norm_num)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

def Bad (ω : Ω) :=
  (pool path L).fails ω ∨ Prepared.Bad (pool path L).path (pool path L).mark ω

noncomputable def budget (K r n k : ℕ) := 2 * Prepared.budget K r n k

theorem witnessed (hk : 0 < k) {ρ : Location K r n k → ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ rate) :
    Witnessed path ρ univ (Bad path L) (budget K r n k) := by
  rw [rate_eq, Prepared.rate_eq] at bound
  have hb := transfer path L pos bound Sweep.Latency.Concurrent.Live.rate_pos.le
    Prepared.effective_le (Prepared.joint_bound _ (pool path L).mark)
  have hf : Witnessed path ρ univ (pool path L).fails
      (Fintype.card (Basis.Slot K r n k) * _root_.LatticeSurgery.Seam.Parallel.Register.cost
        Sweep.Latency.Concurrent.Live.q (K + 2)) := by
    have lo := Sweep.Latency.Concurrent.Live.rate_pos.le
    have hi := Prepared.effective_le
    have ht := small_enough
    generalize Sweep.Latency.Concurrent.Live.rate = p at lo hi ht bound
    have positive : 0 ≤ p / 2 := by positivity
    have v := (fraction positive (by linarith)).trans (half_le_self lo)
    exact overflow_paid path L pos
      (fun i => (bound i).trans (within_limit (by positivity) (v.trans hi) (v.trans ht)))
      (by positivity) (v.trans hi)
  apply (hf.or pos hb).mono (subset_univ _) (fun _ h => h)
  rw [budget, two_mul]
  exact add_le_add_left (slots_le hk) _

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
