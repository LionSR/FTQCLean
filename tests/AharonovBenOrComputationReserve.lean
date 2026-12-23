/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Reservation
import FTQCLean.FT.AharonovBenOr.Computation.Code.LargerSpread

/-!
# A single occupied location across the whole reservation
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

variable {W : SetUp Q} [Nonempty S]

-- No standalone spread certificate for the recovery or the bare gate.
-- The input of M ranges over the entire block, including outside the code.
example (h : Definition20 (alphabet W) W S 6 2) {M : Act Q S S}
    (hm : Branch h.reserved 1 M) :
    ∃ L T, Reads h.code 2 L ∧ T ∈ sector h.code 2 ∧ M = T * L :=
  h.reserve_reset (by decide) (by decide) le_rfl hm

-- With zero occupied locations the outgoing block is re-encoded exactly.
example (h : Definition20 (alphabet W) W S q ℓ) (hl : 1 < ℓ) (hq : (ℓ + 1) * ℓ ≤ q)
    {M : Act Q S S} (hm : Branch h.reserved 0 M) :
    ∃ L, Reads h.code ℓ L ∧ M = h.code.embed * L := by
  obtain ⟨L, T, hL, hT, rfl⟩ := h.reserve_reset hl hq (by decide) hm
  obtain ⟨z, rfl⟩ := Reserve.sector_zero (by simpa using hT : T ∈ sector h.code 0)
  refine ⟨z • L, ?_, by rw [Matrix.smul_mul, Matrix.mul_smul]⟩
  intro P hp
  obtain ⟨v, hv⟩ := hL P hp
  exact ⟨z * v, by rw [Matrix.smul_mul, hv, smul_smul]⟩

-- The numerical test in Lemma 9 does not suffice for this argument.
example : 2 * 1 * 2 ≤ (4 : ℕ) ∧ ¬ insertion 4 2 1 ∧ ¬ (2 + 1) * 2 ≤ (4 : ℕ) :=
  ⟨larger_budget_gap.1, larger_budget_gap.2, by decide⟩

#check Definition20.armed_physical

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
