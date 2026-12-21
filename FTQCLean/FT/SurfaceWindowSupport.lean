/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceWindowParameters
import FTQCLean.FT.SurfaceWindowModel

/-!
# Fixed-support corollary and a nontrivial buffer

For a fixed number of adversarially marked locations take the
witness cost below the corresponding power of the rate. The
distance can simultaneously exceed three, so the one-error test
can be run inside the same compiled circuit.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open _root_.LatticeSurgery.Seam.Parallel.Register (cost)
open Sweep.Latency.Concurrent.Live (q)

theorem rate_le_one : rate ≤ 1 := by
  rw [rate_eq]
  exact (Buffer.limit_le Prepared.rate_pos.le previous_le).trans previous_le

theorem clear {Ω : Type} {K r n k d : ℕ} (hk : 0 < k)
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (pay : budget K r n k < rate ^ d) {ω : Ω} (limit : #(path ω) ≤ d) : ¬ Bad path L ω :=
  Scanned.supported (witnessed path L hk (ρ := fun _ => rate) (fun _ => rate_pos.le)
    (fun _ => le_rfl)) rate_pos.le rate_le_one pay limit

theorem fit (n : ℕ) {k : ℕ} (hk : 0 < k) (d : ℕ) :
    ∃ K r, 4 ≤ K + 2 ∧ budget K r n k < rate ^ d := by
  have hc (t : ℕ) (ht : 1 ≤ t) : 0 < cost q t := by
    have h := Buffer.positive
    exact lt_of_lt_of_le (by positivity) (Buffer.allowance t ht)
  let ε := min (rate ^ d) (min (cost q 2) (cost q 3))
  have hp : 0 < ε := lt_min (pow_pos rate_pos d) (lt_min (hc _ (by decide)) (hc _ (by decide)))
  have hu : ε ≤ 1 := (min_le_left ..).trans (pow_le_one₀ rate_pos.le rate_le_one)
  obtain ⟨_, _, f⟩ := parameters
  obtain ⟨K, r, _, _, pay⟩ := f n k (ε / 2) (half_pos hp) (by linarith)
  have low : cost q (K + 2) < ε := by
    have card : 1 ≤ (Fintype.card (Basis.Slot K r n k) : ℝ) := by
      let _ : Nonempty (Basis.Slot K r n k) := ⟨Basis.site (Basis.first K r n hk)⟩
      exact_mod_cast Fintype.card_pos_iff.mpr (by infer_instance : Nonempty (Basis.Slot K r n k))
    have h := (le_mul_of_one_le_left (Relay.Tree.cost_nonneg K) card).trans (slots_le hk)
    unfold budget at pay
    linarith
  refine ⟨K, r, ?_, (pay.trans_lt (half_lt_self hp)).trans_le (min_le_left ..)⟩
  by_contra! h
  have e : K = 0 ∨ K = 1 := by omega
  have j := low.trans_le (min_le_right ..)
  rcases e with rfl|rfl
  · exact (j.trans_le (min_le_left ..)).false
  exact (j.trans_le (min_le_right ..)).false

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
