/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowCount

/-!
# Common physical rate for buffered feedback

Overflow and the original compiler's failures on the comparison
draw have separate witnesses on the original probability space.
The comparison causes a conservative further reduction of the rate.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

@[irreducible] noncomputable def rate : ℝ := Buffer.limit Prepared.rate

theorem rate_eq : rate = Buffer.limit Prepared.rate := by
  unfold rate
  rfl

theorem rate_pos : 0 < rate := by
  rw [rate_eq]
  exact Buffer.limit_pos Prepared.rate_pos

theorem previous_le : Prepared.rate ≤ 1 := by
  rw [Prepared.rate_eq]
  have h := Sweep.Latency.Concurrent.Live.rate_pos
  have u := Prepared.effective_le
  generalize Sweep.Latency.Concurrent.Live.rate = t at h u ⊢
  have v : t / 2 ≤ 1 := by linarith
  exact (Initialization.physical_le (half_pos h).le v).trans v

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

def Bad (ω : Ω) :=
  (pool path L).fails ω ∨ Prepared.Bad (pool path L).path (pool path L).mark ω

noncomputable def budget (K r n k : ℕ) := 2 * Prepared.budget K r n k

theorem witnessed (hk : 0 < k) {ρ : Location K r n k → ℝ} (pos : ∀ i, 0 ≤ ρ i)
    (bound : ∀ i, ρ i ≤ rate) :
    Witnessed path ρ univ (Bad path L) (budget K r n k) := by
  rw [rate_eq] at bound
  have hc := comparison_paid path L pos bound Prepared.rate_pos.le previous_le
  have hf := overflow_paid path L pos bound Prepared.rate_pos.le previous_le
  have hb := hc.transfer pos (Prepared.witnessed _ (pool path L).mark
    (fun _ => Prepared.rate_pos.le) (fun _ => le_rfl))
  apply (hf.or pos hb).mono (subset_univ _) (fun _ h => h)
  rw [budget, two_mul]
  exact add_le_add_left (slots_le hk) _

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
