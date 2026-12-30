/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSSLogical
import FTQCLean.Stabilizer.CSSLogicalBasis

/-!
# Prescribing two logical words in a CSS basis

New lemmas for exact distance calculations in interleaved concatenation.
Given any nontrivial X word and any nontrivial Z word, there is a basis
containing both. They may commute, in which case they belong to distinct
logical qubits. In particular, the two minimum weights can be attained
in the same basis even if no minimum pair anticommutes.
-/

open Matrix

namespace CSSCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {C : CSSCode ι}
  {lx lz : κ → ι → F2}

namespace IsLogicalBasis

variable (b : C.IsLogicalBasis lx lz)

include b

/-- A nontrivial logical X has nonzero pairing with some basis Z. -/
theorem exists_pairing {x : ι → F2} (hx : x ∈ C.C_Z.dual) (hn : x ∉ C.C_X) :
    ∃ i, x ⬝ᵥ lz i = 1 := by
  by_contra! h
  exact hn (b.mem_C_X_of_forall hx fun i => (F2.eq_zero_or_eq_one _).resolve_right (h i))

/-- Pivot the X basis at a position where the new word pairs to one.
Correct the dual basis by subtracting multiples of the pivot Z. -/
theorem replaceX [DecidableEq κ] {x : ι → F2} (hx : x ∈ C.C_Z.dual)
    (i : κ) (hi : x ⬝ᵥ lz i = 1) :
    C.IsLogicalBasis (fun j => if j = i then x else lx j)
      (fun j => if j = i then lz i else lz j - (x ⬝ᵥ lz j) • lz i) := by
  apply ofPairing _ _ _ b.card_eq
  · intro j
    split_ifs
    · exact hx
    · exact b.lx_mem j
  · intro j
    split_ifs
    · exact b.lz_mem i
    · exact C.C_X.dual.sub_mem (b.lz_mem j) (C.C_X.dual.smul_mem _ (b.lz_mem i))
  · intro l j
    by_cases hl : l = i
    · subst l
      by_cases hj : j = i
      · subst j
        simp [dotProduct_comm (lz i) x, hi]
      · simp [hj, b.lz_dotProduct_lx]
    · by_cases hj : j = i
      · subst j
        simp [hl, sub_dotProduct, smul_dotProduct, dotProduct_comm (lz l) x,
          dotProduct_comm (lz i) x, hi]
      · simp [hl, hj, sub_dotProduct, smul_dotProduct, b.lz_dotProduct_lx, Ne.symm hj]

/-- A logical X basis word has weight at least the X distance. -/
theorem xDistance_le_weight (i : κ) : C.xDistance ≤ hammingNorm (lx i) := by
  apply xDistance_le (b.lx_mem i)
  intro h
  exact zero_ne_one ((b.dotProduct_lz_eq_zero h i).symm.trans (b.dotProduct_self i))

theorem zDistance_le_weight (i : κ) : C.zDistance ≤ hammingNorm (lz i) :=
  b.dual.xDistance_le_weight i

end IsLogicalBasis

/-- Every CSS code admits a full paired logical basis in bit-string form. -/
theorem exists_isLogicalBasis (C : CSSCode ι) :
    ∃ lx lz : Fin C.toStabCode.numLogical → ι → F2, C.IsLogicalBasis lx lz := by
  obtain ⟨x, z, hx, hz, h, h'⟩ := C.exists_logicalVectors
  refine ⟨x, z, IsLogicalBasis.ofPairing hx hz ?_ (Fintype.card_fin _)⟩
  intro i j
  split_ifs with he
  · subst j
    exact h i
  · exact h' i j he

/-- Include any two prescribed nontrivial words, one of each type.
Their indices agree exactly when the two logical operators anticommute. -/
theorem exists_logicalBasis_containing {x z : ι → F2}
    (hx : x ∈ C.C_Z.dual) (hnx : x ∉ C.C_X) (hz : z ∈ C.C_X.dual) (hnz : z ∉ C.C_Z) :
    ∃ lx lz : Fin C.toStabCode.numLogical → ι → F2, C.IsLogicalBasis lx lz ∧
      ∃ i j, lx i = x ∧ lz j = z ∧ (i = j ↔ x ⬝ᵥ z = 1) := by
  obtain ⟨u, v, b⟩ := C.exists_isLogicalBasis
  obtain ⟨i, hi⟩ := b.exists_pairing hx hnx
  let u' := fun j => if j = i then x else u j
  have hui : u' i = x := ite_eq_left rfl
  have b' := b.replaceX hx i hi
  obtain ⟨j, hj, hij⟩ : ∃ j, z ⬝ᵥ u' j = 1 ∧ (i = j ↔ x ⬝ᵥ z = 1) := by
    rcases F2.eq_zero_or_eq_one (x ⬝ᵥ z) with he | he
    · obtain ⟨j, hj⟩ := b'.dual.exists_pairing hz hnz
      change z ⬝ᵥ u' j = 1 at hj
      have hne : i ≠ j := by
        intro h
        subst j
        rw [hui, dotProduct_comm, he] at hj
        exact zero_ne_one hj
      exact ⟨j, hj, by simp [he, hne]⟩
    · exact ⟨i, by rw [hui, dotProduct_comm, he], by simp [he]⟩
  refine ⟨_, _, (b'.dual.replaceX hz j hj).dual, i, j, ?_, ite_eq_left rfl, hij⟩
  change (if i = j then u' j else u' i - (z ⬝ᵥ u' i) • u' j) = x
  by_cases he : i = j
  · rw [ite_eq_left he, ← he, hui]
  · have h0 := (F2.eq_zero_or_eq_one _).resolve_right (mt hij.mpr he)
    rw [ite_eq_right he, hui, dotProduct_comm z x, h0, zero_smul, sub_zero]

/-- A finite X distance is attained by some logical word. -/
theorem exists_x_of_distance {d : ℕ} (h : C.xDistance = d) :
    ∃ x ∈ C.C_Z.dual, x ∉ C.C_X ∧ hammingNorm x = d := by
  have hn : ¬ C.XDistGE (d + 1) := by
    rw [← le_xDistance_iff, h]
    exact_mod_cast Nat.not_succ_le_self d
  unfold XDistGE at hn
  push Not at hn
  obtain ⟨x, hx, hw, hn⟩ := hn
  exact ⟨x, hx, hn, le_antisymm (Nat.le_of_lt_succ hw)
    (le_of_not_gt fun hlt => hn (le_xDistance_iff.mp h.ge x hx hlt))⟩

/-- Minimum-weight X and Z logical words can be chosen in a single basis. -/
theorem exists_logicalBasis_min {dx dz : ℕ} (hx : C.xDistance = dx) (hz : C.zDistance = dz) :
    ∃ lx lz : Fin C.toStabCode.numLogical → ι → F2, C.IsLogicalBasis lx lz ∧
      ∃ i j, hammingNorm (lx i) = dx ∧ hammingNorm (lz j) = dz := by
  obtain ⟨x, hx', hnx, hwx⟩ := exists_x_of_distance hx
  obtain ⟨z, hz', hnz, hwz⟩ := exists_x_of_distance (C := C.dual) hz
  obtain ⟨lx, lz, b, i, j, rfl, rfl, _⟩ := exists_logicalBasis_containing hx' hnx hz' hnz
  exact ⟨lx, lz, b, i, j, hwx, hwz⟩

end CSSCode
