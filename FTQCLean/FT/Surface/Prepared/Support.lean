/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Prepared.Execution

/-!
# Worst-case faults in the entire preparation and computation ledger

This uses a pointwise witness argument, so arbitrary joint Pauli
marks may be placed on any prescribed number of physical sites.
There is no stochastic premise in this guarantee.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

open Relay (Packet PortIndex RowIndex Roots)
open Relay (Seeds)
open Route (origins history comparison)

variable {Ω : Type} {K r n k : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

theorem rate_le_one : rate ≤ 1 := by
  rw [rate_eq]
  have h := Sweep.Latency.Concurrent.Live.rate_pos
  have u := effective_le
  exact (Initialization.physical_le (r := Sweep.Latency.Concurrent.Live.rate / 2)
    (by positivity) (by linarith)).trans (by linarith)

theorem clear {d : ℕ} (pay : budget K r n k < rate ^ d) {ω : Ω} (limit : #(path ω) ≤ d) :
    ¬ Bad path L ω :=
  Scanned.supported (witnessed path L (ρ := fun _ => rate) (fun _ => rate_pos.le)
    (fun _ => le_rfl)) rate_pos.le rate_le_one pay limit

theorem fit_below (n k d : ℕ) {p : ℝ} (a : 0 < p) (b : p ≤ 1) :
    ∃ K r, budget K r n k < p ^ d := by
  obtain ⟨_, _, f⟩ := parameters
  have h := pow_pos a d
  have u := pow_le_one₀ a.le b (n := d)
  obtain ⟨K, r, _, _, pay⟩ := f n k (p ^ d / 2) (half_pos h) (by linarith)
  exact ⟨K, r, pay.trans_lt (half_lt_self h)⟩

theorem fit (n k d : ℕ) : ∃ K r, budget K r n k < rate ^ d :=
  fit_below n k d (p := rate) rate_pos rate_le_one

theorem choose_clear (n k d : ℕ) :
    ∃ K r, ∀ {Ω : Type} (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
      (ω : Ω), #(path ω) ≤ d → ¬ Bad path L ω := by
  obtain ⟨K, r, pay⟩ := fit n k d
  exact ⟨K, r, fun {_} f g _ h => clear f g pay h⟩

theorem bounded_support (n k d : ℕ) (hn : 0 < n) :
    ∃ K r, ∀ {Ω Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)
      (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (ω : Ω),
      #(path ω) ≤ d → Scheduled path L hn P ω ∧ ∀ ψ, evaluate path L hn P ω ψ = P.law ψ := by
  obtain ⟨K, r, ok⟩ := choose_clear n k d
  refine ⟨K, r, ?_⟩
  intro Ω Y _ P path L ω limit
  exact ⟨scheduled path L hn P ω, evaluate_eq path L hn P (ok path L ω limit)⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
