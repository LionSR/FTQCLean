/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Scanned.Execution

/-!
# Exact worst-case correction for bounded physical support

The same witness family gives a deterministic result. A single
witness of size at most d would cost at least rate to the power d.
This argument is pointwise for arbitrary Pauli labels at all the
selected circuit occurrences. It makes no assumption on a law.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Scanned

open Logical
open Memory.Extraction (Stamp)
open Relay.Ledger (PortEvent DeviceSpace)
open Bell (Contact Origin)
open Sweep.Latency.Concurrent.Live (q small)
open Sweep.Latency.Concurrent.Live (rate rate_pos)
open Sweep.Latency (selectSite)

theorem supported {Ω X : Type} {path : Ω → Finset X} {S : Finset X}
    {E : Ω → Prop} {b p : ℝ} {d : ℕ} (w : Witnessed path (fun _ => p) S E b)
    (hp : 0 ≤ p) (hp' : p ≤ 1) (small : b < p ^ d) {ω : Ω} (limit : #(path ω) ≤ d) :
    ¬ E ω := by
  intro bad
  obtain ⟨F, _, cover, cost⟩ := w
  obtain ⟨u, hu, sub⟩ := cover ω bad
  have low := pow_le_pow_of_le_one hp hp' ((card_le_card sub).trans limit)
  unfold BadFamily.enumerator at cost
  simp only [prod_const] at cost
  exact small.not_ge (low.trans ((single_le_sum
    (fun t _ => pow_nonneg hp (#t)) hu).trans cost))

variable {Ω : Type} {K r n k d : ℕ}
    (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)

theorem clear (pay : Relay.budget K r n k < rate ^ d) {ω : Ω} (limit : #(path ω) ≤ d) :
    ¬ Bad path L ω := by
  have w := witnessed (Wiring.padded path) (Wiring.expand L)
    (ρ := fun _ => rate) (fun _ => rate_pos.le) (fun _ => le_rfl) (Wiring.admitted path)
  exact supported w rate_pos.le (by linarith [Relay.Corner.high]) pay (ω := ω)
    (by rwa [Wiring.padded, card_map])

/-- Uniform over the locations themselves. This includes arbitrary
joint two-qubit Paulis, readout flips, idle faults, faulty boundary
feedback and all private production branches. -/
theorem bounded_support (n k d : ℕ) (hn : 0 < n) :
    ∃ K r, ∀ {Ω Y : Type} [DecidableEq Y] (P : Logical.Circuit n Y k)
      (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k) (ω : Ω),
      #(path ω) ≤ d →
      Clock.Executes hn K (Timing.ticks K r) k (driver path L ω) (root path L ω)
        (P.compile selectSite) 0 (evaluate path L hn P ω) ∧
      ∀ ψ, evaluate path L hn P ω (encode (K + 1) ψ) = P.law ψ := by
  obtain ⟨_, _, f⟩ := Relay.parameters
  have h := pow_pos rate_pos d
  have le := pow_le_one₀ rate_pos.le (show rate ≤ 1 by linarith [Relay.Corner.high]) (n := d)
  obtain ⟨K, r, _, _, pay⟩ := f n k (rate ^ d / 2) (half_pos h) (by linarith)
  refine ⟨K, r, ?_⟩
  intro Ω Y _ P path L ω limit
  exact ⟨scheduled path L hn P ω, good_eq path L hn P
    (clear path L (pay.trans_lt (half_lt_self h)) limit)⟩

end LatticeSurgery.Seam.Parallel.Register.Factory.Scanned
