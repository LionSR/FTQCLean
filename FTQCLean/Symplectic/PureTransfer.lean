/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Symplectic.Puncture

/-!
# Transferring pure check-space bounds to degenerate codes

Delete the support of a nonzero dual word of weight below the
distance. This costs at most `d−1` sites, eliminates at least
one independent check and preserves the distance test. Iteration
takes place among arbitrary check spaces since deletion can lose
isotropy. We also prove that a rank below `d−1` forces at least
as many checks as sites.
-/

open Module Finset

namespace Symp

universe u

variable {ι : Type u} [Fintype ι] {K : Type*} [Field K] [DecidableEq K]
  {U : Submodule K (Symp ι K)} {d : ℕ}

/-- When the distance exceeds the length the dual is contained
in the checks, so the rate is nonpositive. -/
theorem le_finrank_of_short (hd : ∀ v ∈ dual U, weight v < d → v ∈ U)
    (hn : Fintype.card ι < d) : Fintype.card ι ≤ finrank K U := by
  have h : dual U ≤ U := fun v hv => hd _ hv ((weight_le_card v).trans_lt hn)
  have := Submodule.finrank_mono h
  have := finrank_add_finrank_dual U
  omega

/-- Puncturing down to `min(n,d−1)` sites gives an elementary
rank bound, valid even for noncommuting checks. -/
theorem min_le_finrank (hd : ∀ v ∈ dual U, weight v < d → v ∈ U) :
    min (Fintype.card ι) (d - 1) ≤ finrank K U := by
  classical
  rcases Nat.eq_zero_or_pos d with rfl | hh
  · simp
  obtain ⟨W, _, hW⟩ := exists_subset_card_eq (s := (univ : Finset ι))
    (show Fintype.card ι - (d - 1) ≤ #univ by simp)
  have hc : Fintype.card {i // i ∉ W} = min (Fintype.card ι) (d - 1) := by
    rw [Fintype.card_subtype_compl (· ∈ W), Fintype.card_coe, hW]
    omega
  have h := le_finrank_of_short (mem_map_puncture_of_weight_lt hd W) (by omega)
  have := finrank_puncture_add U W
  omega

/-- **Pure to degenerate transfer.** Prove the desired statement
`P n r` on pure check spaces, handle small ranks, and check the
cost of reinstating a support while increasing the rank. -/
theorem pure_transfer (hd : ∀ v ∈ dual U, weight v < d → v ∈ U)
    {P : ℕ → ℕ → Prop}
    (pure : ∀ {α : Type u} [Fintype α] (V : Submodule K (Symp α K)),
      (∀ v ∈ dual V, weight v < d → v = 0) → P (Fintype.card α) (finrank K V))
    (short : ∀ n r, r < d - 1 → n ≤ r → P n r)
    (step : ∀ n r m s, d - 1 ≤ r → s < r → n ≤ m + (d - 1) → P m s → P n r) :
    P (Fintype.card ι) (finrank K U) := by
  classical
  generalize hr : finrank K U = r
  induction r using Nat.strong_induction_on generalizing ι with
  | ind r ih =>
    by_cases ht : r < d - 1
    · exact short _ _ ht (by have := min_le_finrank hd; omega)
    by_cases hp : ∀ v ∈ dual U, weight v < d → v = 0
    · exact hr ▸ pure U hp
    push Not at hp
    obtain ⟨v, hv, hw, hn⟩ := hp
    let W := support v
    have he : 0 < finrank K (U ⊓ supported (W : Set ι) : Submodule K (Symp ι K)) := by
      apply Submodule.one_le_finrank_iff.mpr
      intro h
      have hv' : v ∈ (U ⊓ supported (W : Set ι) : Submodule K (Symp ι K)) :=
        ⟨hd v hv hw, mem_supported_iff.mpr Set.Subset.rfl⟩
      rw [h] at hv'
      exact hn (by simpa using hv')
    have hl : finrank K (U.map (puncture W)) < r := by
      have := finrank_puncture_add U W
      omega
    refine step _ _ _ _ (by omega) hl ?_
      (ih _ hl (mem_map_puncture_of_weight_lt hd W) rfl)
    rw [Fintype.card_subtype_compl (· ∈ W), Fintype.card_coe]
    change #W < d at hw
    omega

end Symp
