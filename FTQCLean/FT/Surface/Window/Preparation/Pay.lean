/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Window.Preparation.Patch
import FTQCLean.FT.Surface.Window.Preparation.Rate

/-!
# Returning the new failure and residual tests to the original ledger

The contact relation is shared by the two bills. Each physical
pair location supplies both Pauli outputs under its original
label. The two bills use the same draw, with no conditioning.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization

open SurfaceComputation.Window

open ZFrame CodeGrowth SurfaceGrowth
open LatticeSurgery.Seam.Persistent (shift)
open Register.Factory Memory.Extraction
open Bell (pa Mask)
open Bell (Contact)
open Layout (frameX frameZ)
open Register.Factory.Sweep.Latency.Concurrent.Live (q)

namespace Patch

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z] (B : Patch P X Z) (plus : Bool) (b : ℕ)

variable {Ω : Type} (path : Ω → Finset B.Location) (M : Ω → B.Location → Stamp)
    {ρ : B.Location → ℝ}

def fails (ω : Ω) := B.overflow plus b (B.draw path M ω)
noncomputable def proxy (ω : Ω) := B.substitute plus b (B.draw path M ω)

variable (pos : ∀ i, 0 ≤ ρ i)

include pos in
theorem transfer {Q : Type} [Fintype Q]
    (e : Checks.Site P Q ↪ Node P X Z) (g : Ω → Checks.Site P Q → F2)
    (h : ∀ ω j, g ω j ≠ 0 → (B.R.series _).values (B.draw path M ω) (e j) ≠ 0)
    {p w : ℝ} {E : Ω → Prop} (hp : 0 ≤ p) (u : p ≤ 1)
    (bound : ∀ i, ρ i ≤ p ^ 17 / 357)
    (bill : Witnessed (fun ω => F2.support (g ω)) (fun _ => p) univ E w) :
    Witnessed path ρ univ E w := by
  refine (narrow B.contacts e).transfer path pos hp u bound ?_ bill
  intro ω j hj
  obtain ⟨i, hi, hit⟩ := B.seen path M ω (e j) (h ω j (F2.mem_support.mp hj))
  exact Contact.sees _ path hi hit

include pos in
theorem proxy_paid {r : ℝ} (bound : ∀ i, ρ i ≤ rate r) (hr : 0 ≤ r) (hu : r ≤ 1) :
    Charges path ρ univ (fun ω => support (B.proxy plus b path M ω)) r := by
  have a : 0 ≤ Charges.sideRate r := sq_nonneg _
  have t := (Charges.side_le hr hu).trans hu
  have c : loss (Charges.sideRate r) ≤ 1 := by unfold loss; nlinarith
  refine Charges.either pos hr hu ?_ ?_
  · intro U
    exact B.transfer path M pos frameX (fun ω => B.R.xHistory (B.draw path M ω))
      (fun _ _ ne he => ne (congrArg Prod.fst he)) (sq_nonneg _) c bound
      (B.x.proxy_bound (!plus) b _ a t U)
  intro U
  exact B.transfer path M pos frameZ (fun ω => B.R.zHistory (B.draw path M ω))
    (fun _ _ ne he => ne (congrArg Prod.snd he)) (sq_nonneg _) c bound
    (B.z.proxy_bound plus b _ a t U)

omit [DecidableEq P] in
private theorem area {Q : Type} [Fintype Q] (A : Checks P Q)
    (size : Fintype.card P + 1 ≤ 3 * b ^ 2) :
    Fintype.card (Checks.Site P Q) ≤ 18 * b ^ 4 := by
  simp only [Checks.Site, FrameDem.Fault, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul size size, Nat.mul_le_mul_left (Fintype.card P + 1) A.count]

include pos in
theorem failure_paid (bound : ∀ i, ρ i ≤ (Buffer.t ^ 3) ^ 17 / 357)
    (hb : 1 ≤ b) (size : Fintype.card P + 1 ≤ 3 * b ^ 2) :
    Witnessed path ρ univ (B.fails plus b path M) (Register.cost q b) := by
  have ht := Buffer.positive.le
  have u : Buffer.t ^ 3 ≤ 1 := pow_le_one₀ ht (by linarith [Buffer.low])
  have x := B.transfer path M pos frameX (fun ω => B.R.xHistory (B.draw path M ω))
    (fun _ _ ne he => ne (congrArg Prod.fst he)) (by positivity) u bound
    (charged (Detector.dem B.x.H (!plus) _) (Detector.degree _ _ B.x.row B.x.col)
      ht Buffer.low hb _)
  have z := B.transfer path M pos frameZ (fun ω => B.R.zHistory (B.draw path M ω))
    (fun _ _ ne he => ne (congrArg Prod.snd he)) (by positivity) u bound
    (charged (Detector.dem B.z.H plus _) (Detector.degree _ _ B.z.row B.z.col)
      ht Buffer.low hb _)
  refine (x.or pos z).mono (subset_univ _) (fun _ h => h) (le_trans ?_ (Buffer.allowance b hb))
  have a := Nat.cast_le (α := ℝ) |>.mpr (area b B.x size)
  have c := Nat.cast_le (α := ℝ) |>.mpr (area b B.z size)
  push_cast at a c
  unfold charge
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)

end Patch

end LatticeSurgery.Seam.Parallel.Initialization
