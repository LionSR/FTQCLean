/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Source

/-!
# Separate the time buffer from the square's area

In the component witness the prefactor counts detector
variables, while the exponent counts committed-window
lookahead. Keeping the two parameters separate matters when
the chosen distance is much larger than the required buffer.
-/

open Finset Matrix SurfaceComputation
open HGP.OpenPatch (Qubit)
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified

open SurfaceComputation.Window FrameDem

open SurfaceUniversal
open Memory.Extraction (Stamp)

open Register.Factory.Layout (frameX frameZ)
open Register.Factory.Relay.Ledger (lift)

variable {Ω : Type} {m b : ℕ} {p : ℝ} (s : Source Ω m)

noncomputable def rate := min Joint.threshold ((((1 : ℝ) / 128) ^ 3) ^ 17 / 357)

noncomputable def cost (m b : ℕ) := 72 * (m + 1 : ℝ) ^ 4 * (1 / 2 : ℝ) ^ b

theorem rate_pos : 0 < rate :=
  lt_min Joint.threshold_pos (by positivity)

theorem size {P Q : Type} [Fintype P] [Fintype Q] (A : Checks P Q)
    (area : Fintype.card P + 1 ≤ 3 * (m + 1) ^ 2) :
    Fintype.card (Checks.Site P Q) ≤ 18 * (m + 1) ^ 4 := by
  simp only [Checks.Site, FrameDem.Fault, Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  nlinarith [Nat.mul_le_mul area area, Nat.mul_le_mul_left (Fintype.card P + 1) A.count]

theorem area (m : ℕ) : Fintype.card (Qubit m m) + 1 ≤ 3 * (m + 1) ^ 2 := by
  simp only [Qubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  nlinarith

theorem overflow_bound (hb : 1 ≤ b) (hp : 0 ≤ p) (h : p ≤ rate) :
    Witnessed s.path (fun _ => p) univ (Overflow s b) (cost m b) := by
  let A := square m
  let prep := fun ω => (s.path ω).toLeft
  let t := (1 : ℝ) / 128
  have ht : 0 ≤ t := by unfold t; norm_num
  have low : 64 * t ≤ 1 / 2 := by unfold t; norm_num
  have u : t ^ 3 ≤ 1 := pow_le_one₀ ht (by unfold t; norm_num)
  have c : ∀ _ : A.Location, p ≤ (t ^ 3) ^ 17 / 357 := fun _ => h.trans (min_le_right _ _)
  have x := A.transfer prep s.mark (fun _ => hp) frameX
    (fun ω => A.R.xHistory (pulse s ω)) (fun _ _ ne he => ne (congrArg Prod.fst he))
    (pow_nonneg ht _) u c
    (charged (Detector.dem A.x.H true _) (Detector.degree _ _ A.x.row A.x.col)
      ht low hb _)
  have z := A.transfer prep s.mark (fun _ => hp) frameZ
    (fun ω => A.R.zHistory (pulse s ω)) (fun _ _ ne he => ne (congrArg Prod.snd he))
    (pow_nonneg ht _) u c
    (charged (Detector.dem A.z.H false _) (Detector.degree _ _ A.z.row A.z.col)
      ht low hb _)
  have paid : Witnessed prep (fun _ => p) univ (Overflow s b) (cost m b) := by
    refine (x.or (fun _ => hp) z).mono (subset_univ _) (fun _ e => e) ?_
    have a := Nat.cast_le (α := ℝ) |>.mpr (size A.x (area m))
    have d := Nat.cast_le (α := ℝ) |>.mpr (size A.z (area m))
    push_cast at a d
    unfold Checks.Site at a d
    unfold Window.charge cost
    rw [← add_mul, show 64 * t = 1 / 2 by unfold t; norm_num]
    exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  unfold prep at paid
  rw [← Joint.left_eq] at paid
  exact (lift _ (path := s.path) (ρ := fun _ => p) paid).mono
    (subset_univ _) (fun _ e => e) le_rfl

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Certified
