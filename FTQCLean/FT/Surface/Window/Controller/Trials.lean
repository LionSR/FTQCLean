/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Controller.Network

/-!
# Counting candidate tests in one execution

Include all slots, even if an alternative is never selected.
The total is fixed before sampling. The map to one occurrence
of each job bounds the number of jobs by physical volume.
These bounds count candidate tests, without pricing arithmetic
or the classical operations between tests.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Buffered

open Timed.SpaceTime Timed.SpaceTime.Epoch
open Timed.Calendar (Wired supply signal)
open Initialization.Patch (Slots Controller)

namespace Feedback

variable {K r n k m : ℕ} {Ω : Type}

def allowance (d : ℕ) := 2 * ((3 * d ^ 2 + 1) * 2 ^ (6 * (d + 1) * d ^ 2))

private theorem counted {P X Z : Type} [Fintype P] [DecidableEq P]
    [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    (G : Initialization.Patch P X Z) (b : Bool) (d : ℕ)
    (size : Fintype.card P + 1 ≤ 3 * d ^ 2) :
    ∃ c ≤ allowance d, ∀ w, attempts G b d w = c := by
  refine ⟨G.x.cost (!b) d + G.z.cost b d, ?_, ?_⟩
  · rw [allowance, two_mul]
    exact Nat.add_le_add (G.x.total_trials _ _ size) (G.z.total_trials _ _ size)
  intro w
  rw [attempts, Checks.work_eq, Checks.work_eq]

theorem Linked.cost {P E : Type} [Fintype P] [DecidableEq P]
    {d : ℕ} {t : E → ℕ} {l : Ω → E → Stamp} {D : Ω → Draw (Block P)} {C : Driver E d D}
    (h : Linked d t l D C) (size : Fintype.card P + 1 ≤ 3 * d ^ 2) :
    ∃ c ≤ allowance d, ∀ ψ w, C.trials ψ w = c := by
  cases h with
  | plain G b d e f t _ l _ =>
    obtain ⟨c, bound, eq⟩ := counted G b d size
    exact ⟨c, bound, fun _ => eq⟩
  | @input m b e f t _ l _ =>
    obtain ⟨c, bound, eq⟩ := counted (square m) false _ size
    exact ⟨c, bound, fun _ => eq⟩
  | @y m e f t _ l _ =>
    obtain ⟨c, bound, eq⟩ := counted (square m) true _ size
    exact ⟨c, bound, fun _ => eq⟩

theorem jobs (K r n k : ℕ) :
    Fintype.card (Basis.Slot K r n k) ≤ Fintype.card (Location K r n k) := by
  let f (j : Basis.Slot K r n k) : Timed.Calendar.Key K r n k :=
    .inr (.inr ⟨j, (Wiring.Preparation.output j (Classical.choice (nonempty j))).1⟩)
  refine Fintype.card_le_of_injective (Timed.Calendar.idOf ∘ f) ?_
  intro j u h
  exact (Sigma.mk.inj (Sum.inr.inj (Sum.inr.inj (Timed.Calendar.idOf.injective h)))).1

variable (path : Ω → Finset (Location K r n k)) (L : FaultLabels Ω K r n k)
    (x : Logical.Bits n) (C : Network path L x)

noncomputable def trials (ω : Ω) (w : (sample path (Timed.fuse L) x ω).Tape) :=
  ∑ j, (C j).trials ω (w j)

theorem measured (fixed : ∀ j, Linked (K + 2) (fun a => (Timed.Calendar.jobTime j a).val)
    (fun ψ => supply path L ψ j) (fun ψ => source path (Timed.fuse L) x ψ j) (C j)) :
    ∃ c ≤ Fintype.card (Location K r n k) * allowance (K + 2),
      ∀ ψ w, trials path L x C ψ w = c := by
  choose v hv eq using fun j => (fixed j).cost (Timed.Calendar.area j)
  refine ⟨∑ j, v j, ?_, fun ψ w => sum_congr rfl fun j _ => eq j ψ (w j)⟩
  refine (sum_le_sum fun j _ => hv j).trans ?_
  rw [sum_const, card_univ, smul_eq_mul]
  exact Nat.mul_le_mul_right _ (jobs K r n k)

end Feedback

end Buffered

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
