/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Response.JointThreshold
import FTQCLean.FT.AharonovBenOr.Foundation.SignedOutput

/-!
# Counting the remaining signed response

Möbius inversion on the actual occurrence set cancels every nonempty
sparse coefficient of an exact sparse readout. The recursive norm
estimate is on the inclusive sums before that cancellation.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D E F H K S : Ports} {G : Alphabet Q} {J O : Type}

variable {m k r : ℕ} {P : Book G S m} {c : Coding Q S}
open SignedClock PhysicalClock

variable [Fintype J] [DecidableEq J] {I : Type} [Fintype I] [DecidableEq I]

theorem empty_marks (m r k : ℕ) :
    classify k (∅ : Finset (J × Address m r)) = ∅ := by
  apply (classified _).mpr
  intro j
  have hh (n : ℕ) : Address.label (fun _ : Address m n => false) =
      Labels.constant false n := by
    induction n with
    | zero => rfl
    | succ n ih => exact funext fun _ => ih
  have he : marks (∅ : Finset (J × Address m r)) j = Labels.constant false r := by
    simp [marks, Address.faultLabels, hh]
  rw [he]
  exact Labels.sparse_empty

omit [Fintype I] in
theorem coarse_mono (wire : J × Address m r → Option I) {L H : Finset I} (h : L ⊆ H) :
    coarse wire k L ⊆ coarse wire k H := by
  apply classify_mono
  intro j hj
  obtain ⟨i, hi, he⟩ := (mem_pull _ _ _).mp hj
  exact (mem_pull _ _ _).mpr ⟨i, h hi, he⟩

theorem signed_error [Fintype O] (wire : J × Address m r → Option I)
    {μ : ℕ} (hm : ReuseLE wire μ) (hk : 0 < k)
    (T : (I → Mode) → O → ℝ) (u : O → ℝ)
    (ht : Bounded (variation O) (paths T (fun _ => .actual)) 1 (limit m ^ μ))
    (hg : ∀ F, coarse wire k F = ∅ → T (mask (fun _ => .actual) F) = u) :
    statDist (T (fun _ => .actual)) u ≤
      (1 / 2) * ((1 + rate m k (limit m) r) ^ Fintype.card J - 1) := by
  have h₀ : coarse wire k ∅ = ∅ := by
    have he : pull wire ∅ = ∅ := by ext; simp [mem_pull]
    rw [coarse, he, empty_marks]
  have he := error_expansion T (fun _ => .actual) (fun F => (coarse wire k F).Nonempty)
    (fun _ _ hFG hF => hF.mono (coarse_mono wire hFG)) (by simp [h₀]) u
    (fun F hF => hg F (not_nonempty_iff_eq_empty.mp hF))
  change (1 / 2 : ℝ) * (variation O).size (T (fun _ => .actual) - u) ≤ _
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  simpa only [mul_one] using bad_le wire hm ht zero_le_one (limit_pos m).le
    (limit_le m) ((limit_gain m hk).trans (by norm_num))

end

end FTQCLean.AharonovBenOr.LevelReduction
