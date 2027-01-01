/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.DecisionLimits.Anti
import FTQCLean.FT.Surface.Trellis.RowContrast.Product

/-!
# Exponential loss of distinguishability with seam length

For a fixed deadline w the difference of answer probabilities for
the two inputs contracts by a factor strictly below one for each
of the m+1 rows independently. The rest of the physical draw is
unrestricted. The bound applies to every randomized controller.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Merged.Deadline

open Memory.Extraction
open Noise (DataBits basis)

variable {m T : ℕ}

open ToggleLaw

variable {w : ℕ} {p : ℝ}

theorem influence (hp : 0 < p) (hu : p < 1) (hw : w ≤ T + 1) (D : Decision m T w) (y : F2) :
    |bitLaw D p 0 y - bitLaw D p 1 y| ≤ contrast p (Fin w) ^ (m + 1) := by
  rw [mixture]
  have e := product_limit p hp.le hu.le 1 (fun i : Fin (m + 1) => firstSites i hw)
    univ (fun _ _ _ _ h => separate hw h) (fun s => gapAt D s y)
    (fun s => small D s y) (fun i _ => antisymmetric hw D i y)
  rw [card_univ, Fintype.card_fin, mul_one] at e
  exact e

noncomputable def success (p : ℝ) (m w : ℕ) := (1 + contrast p (Fin w) ^ (m + 1)) / 2

theorem strict (hp : 0 < p) (hu : p < 1) (m w : ℕ) :
    1 / 2 ≤ success p m w ∧ success p m w < 1 := by
  obtain ⟨a, b⟩ := range_contrast p (Fin w) hp hu
  unfold success
  constructor
  · linarith only [pow_nonneg a (m + 1)]
  have h : contrast p (Fin w) ^ (m + 1) < 1 := pow_lt_one₀ a b (by omega)
  linarith only [h]

theorem indistinct (hp : 0 < p) (hu : p ≤ 1 / 2) (hw : w ≤ T + 1) (D : Decision m T w) :
    ∑ b, bitLaw D p b b ≤ 2 * success p m w := by
  have z := (bit_prob D hp hu 1).sum_eq_one
  have h := (abs_le.mp (influence hp (by linarith) hw D 0)).2
  rw [F2.sum_eq] at z
  rw [F2.sum_eq, success]
  linarith only [z, h]

end LatticeSurgery.Seam.Parallel.Merged.Deadline
