/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Storage

/-!
# Charging a last use together with the preceding memory
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

variable {δ : ℝ}

theorem one_charge (δ : ℝ) : Charge (Finset.Nonempty (α := Unit)) δ δ := by
  intro V _ g W b _ hw
  have he (F : Finset Unit) : F.Nonempty ↔ ({()} : Finset Unit) ⊆ F := by
    rw [singleton_subset_iff]
    exact ⟨fun ⟨u, hu⟩ => hu, fun h => ⟨(), h⟩⟩
  simp_rw [he]
  simpa only [card_singleton, pow_one] using hw {()}

namespace Relay

variable (z : Relay x t)

def alarm (F : Finset (z.names ⊕ Unit)) := z.bad F.toLeft ∨ F.toRight.Nonempty

theorem alarm_charge (hz : Charge z.bad δ (128 * δ)) (hδ : 0 ≤ δ) (hu : δ ≤ ceiling) :
    Charge z.alarm δ (256 * δ) := by
  apply Charge.raise (hz.join (one_charge δ) hδ hδ)
  have he := (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 64)).trans ceiling_le
  nlinarith [mul_le_mul_of_nonneg_left he hδ]

theorem clear {F : Finset (z.names ⊕ Unit)} (hF : ¬z.alarm F) :
    ¬ z.bad F.toLeft ∧ Sum.inr () ∉ F :=
  ⟨(not_or.mp hF).1, fun hj => (not_or.mp hF).2 ⟨(), mem_toRight.mpr hj⟩⟩

end Relay

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
