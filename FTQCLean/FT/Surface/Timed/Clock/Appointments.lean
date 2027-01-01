/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Clock.RoundTimes

/-!
# Static preparation deadlines inside the recursive factory

Bell supplies enter immediately after the scans. Replacement
patches enter at the destructive read. Round inputs and standby
companions enter at the start of a round. The fallback is prepared
in parallel with the three attempts and delivered at selection.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

namespace Calendar

open Relay.Tree (slot branch)
variable {K r n k : ℕ}

def dueAt (K begin finish t : ℕ) : Aim → ℕ
  | .inl _ => t + scan (K + 1)
  | .inr (.inl _) => begin
  | .inr (.inr (.inl _)) => t + span (K + 1)
  | .inr (.inr (.inr false)) => begin
  | .inr (.inr (.inr true)) => finish

theorem range {begin finish t : ℕ} (h : begin ≤ t) (b : t + span (K + 1) ≤ finish) (x : Aim) :
    begin ≤ dueAt K begin finish t x ∧ dueAt K begin finish t x ≤ finish := by
  rcases x with p|i|u|(_|_) <;> simp only [dueAt, span] at * <;> omega

noncomputable def factory (K : ℕ) : (r : ℕ) → Relay.Tree.Ports r → Aim → ℕ
  | 0, p, _ => nomatch p
  | r + 1, (_, .inl a), x =>
      dueAt K (duration K r) (duration K (r + 1)) (duration K r + positionAt K a) x
  | r + 1, (_, .inr (_, t)), x => factory K r t x

theorem finish_by (K : ℕ) (p : Relay.Tree.Ports r) (x : Aim) :
    factory K r p x ≤ duration K r := by
  induction r with
  | zero => exact nomatch p
  | succ r ih =>
    rcases p with ⟨c, a|⟨u, e⟩⟩
    · rw [factory]
      exact (range (Nat.le_add_right _ _) (inside K (slot r c a)) x).2
    exact (ih e).trans (duration_mono (Nat.le_succ _))

theorem before_bell (K : ℕ) (p : Relay.Tree.Ports r) (b d : Bool) :
    factory K r p (.inl (b, d)) = within K r p + scan (K + 1) := by
  induction r with
  | zero => exact nomatch p
  | succ r ih =>
    rcases p with ⟨c, a|⟨u, e⟩⟩
    · rfl
    exact ih e

theorem reset (K : ℕ) (p : Relay.Tree.Ports r) (b : Kind) :
    factory K r p (.inr (.inr (.inl b))) = within K r p + span (K + 1) := by
  induction r with
  | zero => exact nomatch p
  | succ r ih =>
    rcases p with ⟨c, a|⟨u, e⟩⟩
    · rfl
    exact ih e

theorem descendant (K r : ℕ) (c : Retry) (u : QRM15Point) (p : Relay.Tree.Ports r) (x : Aim) :
    factory K (r + 1) (Relay.Tree.branch r c u p) x = factory K r p x := rfl

theorem startup (K r : ℕ) (c : Retry) (i : Fin 6) :
    factory K (r + 1) (slot r c Setup.anchor) (.inr (.inl i)) = duration K r := rfl

theorem companion (K r : ℕ) (c : Retry) (u : QRM15Point) :
    factory K (r + 1) (slot r c (Hold.address u (Storage.beginAt u)))
      (.inr (.inr (.inr false))) = duration K r := rfl

theorem fallback (K r : ℕ) :
    factory K (r + 1) (slot r 0 Setup.anchor) (.inr (.inr (.inr true))) =
      duration K (r + 1) := rfl

end Calendar

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
