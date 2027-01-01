/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.BandDecoder.Fair
import FTQCLean.FT.Surface.Trellis.BandDecoder.ShortAttains

/-!
# Repeated irrevocable decisions of the band decoder

Each fresh encoded pair gets a new detector and a new physical
ledger. Compare the actual output word law with the ideal word,
for every choice of inputs. The multiplicative identity for an
entirely correct word holds even at distances below the useful
regime of the upper bound.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

namespace Mixed
namespace Source

open ToggleLaw

variable {A : Type} [Fintype A] (M : Source A) {r k : ℕ}

noncomputable def windows (m T r : ℕ) : (k : ℕ) → Strategy m T (r + 1) k
  | 0 => .done
  | k + 1 => .step (Short.window m T r) (fun _ _ => windows m T r k)

theorem exact_word (m T r : ℕ) (b : Bits k) :
    Trial.run M.raw (windows m T r k) b b = M.accuracy m T r ^ k := by
  induction k with
  | zero => simp [windows, Trial.run]
  | succ k ih =>
    rw [windows, Trial.run]
    simp only [ih, ← sum_mul, pow_succ']
    exact congrArg (· * M.accuracy m T r ^ k) (M.equitable m T r (b 0))

noncomputable def bandRisk (m T r : ℕ) (b : Bits k) :=
  statDist (Trial.run M.raw (windows m T r k) b) (ideal m b)

theorem band_tv (m T r : ℕ) (b : Bits k) :
    M.bandRisk m T r b = 1 - M.accuracy m T r ^ k := by
  rw [bandRisk, exact_tv (Trial.normalized _ M.raw_prob _ b), exact_word]

theorem band_floor (hr : r ≤ T) (m : ℕ) (b : Bits k) :
    1 - success M.rate m (r + 1) ^ k ≤ M.bandRisk m T r b := by
  rw [band_tv]
  apply sub_le_sub_left
  apply pow_le_pow_left₀ (M.unit_accuracy m T r).1
  unfold success
  linarith only [(abs_le.mp (M.band_bias hr m)).2]

theorem band_cost (hr : r ≤ T) (hp : M.p ≤ Short.rate) (m : ℕ) (b : Bits k) :
    M.bandRisk m T r b ≤ (k : ℝ) * Short.cost m r Short.target := by
  rw [band_tv]
  exact accumulate (M.unit_accuracy m T r).1
    (M.success_for hr hp _ (Short.window_recognizes hr) 0) k

end Source
end Mixed

end LatticeSurgery.Seam.Parallel.Merged.Deadline
