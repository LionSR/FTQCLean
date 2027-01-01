/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Converse
import FTQCLean.FT.Surface.Window.Decoder.Fold
import FTQCLean.FT.Surface.Trellis.Scan.Parity

/-!
# Applying the one-carry window rule to seam parity

Use the existing band decoder on the incoming seam detector.
Only the time-zero columns have a parity signal. Irrevocably
emitting those columns at lookahead b therefore fixes the bit
after b+1 reports, even if the entire sweep is subsequently run.
This is a seam specialization of that rule, separate from its
use for preparing isolated patches.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open Time Time.Detector Window

def band (m T : ℕ) : Band (problem m T) where
  time := Frontier.clock T
  row j := j.1.val
  span := Frontier.parity_span

theorem later (v : Time.Detector.Slot m T) (h : ¬ (band m T).time v < 1) :
    L m T () v = 0 := by
  rw [L, Finset.sum_apply]
  refine sum_eq_zero fun r _ => ?_
  change ¬ Frontier.clock T v < 1 at h
  rcases v with (⟨i, q⟩|⟨i, c⟩)|q
  · have e : i ≠ 0 := by rintro rfl; exact h (Nat.zero_lt_succ _)
    simp [Time.Detector.fresh, e]
  · have e : (i, c) ≠ ((0 : Fin (T + 1)), Sum.inr r) := by
      intro same
      obtain rfl := (Prod.mk.inj same).1
      exact h (Nat.zero_lt_succ _)
    simp [Time.Detector.fresh, e]
  simp [Time.Detector.fresh]

noncomputable def decideBit (b : ℕ) (r : Reports m T) :=
  let o : Time.Tape m T := fun i => (r i).1
  Time.bit (o 0 ∘ Sum.inr) + (L m T *ᵥ (band m T).decode b (differences o)) ()

theorem first_step (b : ℕ) (r : Reports m T) :
    decideBit b r = Time.bit ((r 0).1 ∘ Sum.inr) +
      ((band m T).sweep (Frontier.seam m T).signal b
        (differences (fun i => (r i).1)) 1).2 () := by
  rw [Band.sweep_eq]
  let y := differences (T := T) (fun i => (r i).1)
  change Time.bit ((r 0).1 ∘ Sum.inr) + (L m T *ᵥ (band m T).decode b y) () =
    Time.bit ((r 0).1 ∘ Sum.inr) + (L m T *ᵥ (band m T).past 1 ((band m T).decode b y)) ()
  apply congrArg (Time.bit ((r 0).1 ∘ Sum.inr) + ·)
  apply sum_congr rfl
  intro v _
  by_cases h : (band m T).time v < 1
  · simp [Band.past, h]
  simp [later v h]

theorem commits (m T b : ℕ) : Commits (b + 1) (decideBit (m := m) (T := T) b) := by
  intro o r seen
  have e := seen 0 (Nat.zero_lt_succ b)
  have q : (band m T).sweep (Frontier.seam m T).signal b
        (differences (fun i => (o i).1)) 1 =
      (band m T).sweep (Frontier.seam m T).signal b
        (differences (fun i => (r i).1)) 1 := by
    apply Band.causal
    rintro ⟨i, c⟩ h
    change i.val < 1 + b at h
    cases i using Fin.cases with
    | zero => simp only [differences, Fin.cases_zero, e]
    | succ j =>
      simp only [Fin.val_succ] at h
      simp only [differences, Fin.cases_succ, seen j.succ (by simp; omega),
        seen j.castSucc (by simp; omega)]
  rw [first_step, first_step b r, q, e]

theorem window {p : ℝ} (hp : 0 < p) (hu : p ≤ 1 / 2) (m T b : ℕ) (hb : b ≤ T) :
    ∃ a, 1 - ceiling p (b + 1) ≤
      statDist (bitLaw (deterministic (commits m T b)) p a) (expected m a) :=
  one hp hu (Nat.succ_le_succ hb) _

end LatticeSurgery.Seam.Parallel.Merged.Deadline
