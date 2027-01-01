/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Witness
import FTQCLean.FT.Surface.Rolling.Lookahead.Couple

/-!
# Preparation is a bottleneck even with reliable terminal recovery

On the same support the two controllers can produce mutually
singular output laws. Each private tape is summed. This is
stronger than separation of their failure certificates.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint

open SurfaceComputation.Window FrameDem

open SurfaceUniversal ToggleLaw

variable {m b : ℕ} {p : ℝ}

noncomputable def streaming (b : ℕ) (T : Finset (Scene m)) := live (noisy b T) (mask T)

noncomputable def law (m b : ℕ) (p : ℝ) := mix p (streaming (m := m) b)

def Split (b : ℕ) (T : Finset (Scene m)) : Prop :=
  (∀ a, buffered b T a = if 1 = a then 1 else 0) ∧ streaming b T = Read.ideal m

theorem same_support (hp : 0 ≤ p) (h : p ≤ threshold) (wide : 2 * (b + 2) ≤ m + 1) :
    Row.crossing p b (m + 1) (Row.stages m b) * Read.reliability m p - Read.risk m Row.rate ≤
      Odds.chance p (Split (m := m) b) := by
  have u := (Row.small hp (h.trans below)).1.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  rw [← Row.exact_chance p (Row.size_of wide), Read.reliability, ← Odds.product]
  refine (sub_le_sub_left (tail (m := m) b hp h) _).trans
    (Odds.subtract hp u _ _ _ ?_)
  rintro T ⟨through,good⟩ ok
  exact ⟨Row.wrong T.toLeft (mask T) (Row.size_of wide) through good,
    agrees (noisy b T) (mask T) ok⟩

theorem normalized (hp : 0 ≤ p) (h : p ≤ threshold) (m b : ℕ) :
    IsProbDist (law m b p) :=
  mix_prob _ hp ((Row.small hp (h.trans below)).1.trans (by norm_num))
    (fun _ => distribution _ _)

theorem upper (hp : 0 ≤ p) (h : p ≤ threshold) (m b : ℕ) :
    statDist (law m b p) (Read.ideal m) ≤ Read.risk m Row.rate := by
  rw [bit_tv (normalized hp h m b)]
  have u := (Row.small hp (h.trans below)).1.trans (by norm_num : (1 : ℝ) / 2 ≤ 1)
  exact (Odds.dominated hp u _ (fun _ => distribution _ _) _ (fun _ => correct _ _)).trans
    (tail b hp h)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Joint
