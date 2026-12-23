/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Selector.Incidence

/-!
# Rescaling a signed estimate through bounded incidence
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Selector

open Stored

variable {x a : Q}

open SignedClock RecordChronology

namespace Incidence

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {W : Finset I → Z}

theorem charge (f : Incidence I J w d) (hw : 0 < w)
    (hc : 0 ≤ c) (hδ : 0 ≤ δ) (hρ : 0 ≤ ρ) (hr : ρ ≤ 1) (he : δ ≤ ρ ^ w)
    (h : Bounded g W c δ) :
    Bounded g (push f.mark W) c (4 ^ d * ρ) := by
  intro T
  have ha : ∃ n : ℕ, T.card ≤ w * n :=
    ⟨T.card, Nat.le_mul_of_pos_left _ hw⟩
  have hi : δ ≤ 1 := he.trans (pow_le_one₀ hρ hr)
  let t := Nat.find ha
  have ht (F : Finset I) (hf : T ⊆ f.mark F) : t ≤ F.card :=
    Nat.find_min' ha ((card_le_card hf).trans (f.output F))
  have hk : T.card ≤ w * t := Nat.find_spec ha
  rw [push_sum]
  apply (h.restricted hc hδ hi _ t (fun F => T ⊆ f.mark F) (f.restrict T) ht).trans
  apply mul_le_mul_of_nonneg_right _ hc
  rw [mul_pow, ← pow_mul]
  refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (f.inputs T)) ?_
    (by positivity) (by positivity)
  exact (pow_le_pow_left₀ hδ he _).trans (by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hρ hr hk)

end Incidence

end Selector

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
