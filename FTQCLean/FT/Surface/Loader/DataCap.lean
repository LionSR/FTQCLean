/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Loader.ReportChannel
import FTQCLean.FT.Surface.Loader.DistanceWindow
import FTQCLean.FT.Surface.Loader.CompilerResponse
import FTQCLean.FT.Surface.Loader.DataBound

/-!
# A necessary data lookahead at each distance
-/

section

/-!
## A common cap on heterogeneous lookaheads

Increasing a horizon need not improve every decision. The
explicit contraction estimates can still be bounded together,
using the fewest rows and the smallest entry probability.
-/

open Finset Matrix SurfaceComputation
open SurfaceGrowth

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

open SurfaceComputation.Window FrameDem

open Track (factor population)

variable {p ε : ℝ} {m B k : ℕ}

def MassBound (p : ℝ) (m : ℕ) :=
  ∀ {b n : ℕ}, n + 2 * (b + 2) = m + 1 → p ^ (b + 2) ≤ 2 * Track.chance p m b n

noncomputable def capScore (p : ℝ) (m B : ℕ) :=
  (1 + (1 - p ^ (B + 2)) ^ population m B) / 2

theorem cap_bound (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (h : MassBound p m)
    {b n : ℕ} (fit : n + 2 * (b + 2) = m + 1) (hb : b ≤ B) :
    0 ≤ Track.score p m b n ∧ Track.score p m b n ≤ capScore p m B := by
  obtain ⟨a,c⟩ := Track.base hp hu fit
  have g : gap b ≤ gap B := by unfold gap;omega
  have d : population m B ≤ population m b :=
    Nat.add_le_add_right (Nat.div_le_div_left g (by unfold gap;omega)) 1
  have t : 1 - 2 * Track.chance p m b n ≤ 1 - p ^ (B + 2) :=
    sub_le_sub_left ((pow_le_pow_of_le_one hp (by linarith) (Nat.add_le_add_right hb 2)).trans
      (h fit)) _
  have z : factor p m b n ≤ (1 - p ^ (B + 2)) ^ population m B :=
    (pow_le_pow_of_le_one a c d).trans (pow_le_pow_left₀ a t _)
  unfold Track.score capScore
  exact ⟨by unfold factor; positivity, by linarith only [z]⟩

theorem word_cap (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (h : MassBound p m)
    {b n : Fin k → ℕ} (fit : Disclosure.Fits b n m) (hb : ∀ i, b i ≤ B) :
    Disclosure.score b n m p ≤ capScore p m B ^ k := by
  have v (i) := cap_bound hp hu h (fit i) (hb i)
  rw [show capScore p m B ^ k = ∏ _ : Fin k, capScore p m B by
    rw [prod_const,card_univ,Fintype.card_fin]]
  exact prod_le_prod₀ (fun i _ => (v i).1) fun i _ => (v i).2

theorem cost_of_cap (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (hk : 0 < k) (he : ε ≤ 1 / 4)
    (h : 1 - capScore p m B ^ k ≤ ε) :
    k * (m + 1 : ℝ) * p ^ (B + 2) ≤ 8 * ε * gap B := by
  have a : 0 ≤ 1 - p ^ (B + 2) := sub_nonneg.mpr (pow_le_one₀ hp (by linarith))
  have t := ToggleLaw.penalty (d := population m B) a (sub_le_self _ (pow_nonneg hp _)) hk he h
  rw [sub_sub_cancel] at t
  have e : (m + 1 : ℝ) ≤ (population m B : ℝ) * (gap B : ℝ) :=
    by exact_mod_cast Track.breadth m B
  refine le_trans ?_ (mul_le_mul_of_nonneg_right t (Nat.cast_nonneg (gap B)))
  rw [mul_right_comm _ (p ^ (B + 2)),mul_assoc (k : ℝ) (population m B) (gap B)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left e (Nat.cast_nonneg k))
    (pow_nonneg hp _)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes

end

section

/-!
## A necessary condition on the timed adaptive compiler

A word reader alone forces this bound on every lookahead
allocation serving all programs at the given distance. The
remaining preparation windows, clock, factory level and all
random tapes after initial release are unrestricted within the
same physical implementation.
-/

open Finset Matrix SurfaceComputation
open ZFrame SurfaceGrowth PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

open SurfaceComputation.Window FrameDem

open Register.Factory
open Register.Factory.Prepared
open Relay (RowIndex Roots)

variable {K r n k : ℕ}
open Memory.Extraction (Stamp)
open Lanes
variable (hk : 0 < k)
variable {p ε : ℝ} {B : ℕ}

theorem read_limit (hp : 0 < p) (hu : p ≤ 1 / 2) (hn : 0 < n) (fit : Timed.Fits n)
    (h : MassBound p (K + 1)) {b : Policy n} (hb : ∀ i, b.data i ≤ B)
    (room : 2 * (B + 2) ≤ K + 2) (ok : Accurate hn fit K r b p ε) :
    1 - capScore p (K + 1) B ^ n ≤ ε := by
  have u : p ≤ 1 := by linarith
  obtain ⟨P,reads⟩ := exists_reader n
  let Z : Location K r n n → Stamp := fun _ => Memory.Extraction.xStamp
  have covers (i : Fin n) : 2 * (b.data i + 2) ≤ K + 2 := by have := hb i;omega
  obtain ⟨x,_,v⟩ := many_rows hn fit P b Z hp.le hu reads covers
  have a := word_cap hp.le hu h (fits_rows b covers) hb
  refine ((sub_le_sub_left a _).trans v).trans ?_
  exact (ok P id (multi hn b.data Z) (ToggleLaw.weight p)
    (faultWeight_nonneg (fun _ => hp.le) (fun _ => u))
    (Streaming.Comparison.independent hp u) x).2

theorem required_at_distance (hp : 0 < p) (hu : p ≤ 1 / 4) :
    ∃ N : ℕ, ∀ {K r n B : ℕ} {ε : ℝ}, N ≤ K → ∀ (hn : 0 < n) (fit : Timed.Fits n),
      0 < ε → ε ≤ 1 / 4 → Certified.distance n (ε / 2) ≤ K + 2 →
      ∀ b : Policy n, (∀ i, b.data i ≤ B) → Accurate hn fit K r b p ε →
        Real.log (n * ((K + 1 : ℕ) + 1 : ℝ) / ε) ≤
          (B + 2 : ℝ) * (-Real.log p) + Real.log (8 * (gap B : ℝ)) := by
  have u : p ≤ 1 / 2 := by linarith
  obtain ⟨N,hN⟩ := Track.mass_floor hp u
  refine ⟨N,?_⟩
  intro K r n B ε hK hn fit he ht hd b hb a
  apply Track.logarithm hp hn he
  rcases le_total (K + 2) (2 * (B + 2)) with e|e
  · exact Track.wide hp.le hu hn he hd e
  exact cost_of_cap hp.le u hn ht
    (read_limit hp u hn fit (fun f => hN (by omega : N ≤ K + 1) f) hb e a)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Loader.Execution

end
