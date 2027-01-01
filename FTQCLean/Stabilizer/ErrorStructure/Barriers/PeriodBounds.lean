/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.BallGrowth
import FTQCLean.Stabilizer.ErrorStructure.Barriers.PeriodCovering
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting
import FTQCLean.Symplectic.PauliVolume

/-!
# A weight lower bound for checks missed by an error space

A check lost on passing to the largest seed must have large support
unless the stabilizer rank is small. The proof counts the syndromes
of all checks on the complement of the support. No bound on degree
is needed, and the set of generators may be redundant.
-/

open Symp Module Finset

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {e r w : ℕ}
    {x v : Symp ι F2} {G : κ → Pauli ι}

/-- Numerical form of complementary covering, retaining the number
of independent complementary checks. -/
theorem period_cover_bound [DecidableEq ι] {A : Finset ι}
    (hv : v ∈ S.errorPeriods {P | P.weight ≤ e}) (hr : 0 < r)
    (hc : ∀ p, p - v ∈ dual (S.checksWithin (A : Set ι)) → r ≤ weight p) :
    2 ^ finrank F2 (S.checksWithin (Aᶜ : Finset ι)) ≤
      hammingBallCard 4 (Fintype.card ι - #A) (e - r) := by
  rw [← card_compl]
  apply pow_finrank_le_ball_of_cover
  intro p
  obtain ⟨q, hq, hw, hh⟩ := cover_compl_of_period hv hr hc p
  rw [coe_compl]
  exact ⟨q, hq, by omega, hh⟩

/-- **Locality obstruction.** Each nonzero stabilizer on `A` gives a
dimension in the local normalizer. Losing any check on `A` therefore
forces the complement to cover at least `2^(rank + 1 - 2*|A|)` syndromes. -/
theorem lost_check_bound (hx : x ∈ S.hat)
    (hn : x ∉ (S.errorSeed {P | P.weight ≤ e}).hat) :
    2 ^ (S.rank + 1 - 2 * weight x) ≤
      hammingBallCard 4 (Fintype.card ι - weight x) (e - 1) := by
  classical
  let A := support x
  have hz : x ≠ 0 := fun he => hn (he.symm ▸ Submodule.zero_mem _)
  have ha : x ∈ supported (A : Set ι) := mem_supported_iff.2 (Set.Subset.refl _)
  have hp : 0 < finrank F2 (dual S.hat ⊓ supported (A : Set ι) : Submodule F2 (Symp ι F2)) :=
    Module.finrank_pos_iff.2 ⟨⟨x, S.hat_le_dual hx, ha⟩, 0, fun he =>
      hz (congrArg Subtype.val he)⟩
  change _ ≤ hammingBallCard 4 (Fintype.card ι - #A) _
  rw [← card_compl]
  have hb : 2 ^ finrank F2 (S.checksWithin (Aᶜ : Finset ι)) ≤ hammingBallCard 4 #Aᶜ (e - 1) := by
    apply pow_finrank_le_ball_of_cover
    intro p
    obtain ⟨q, hq, hw, hh⟩ := cover_compl_of_lost_check (A := (A : Set ι)) ⟨hx, ha⟩ hn p
    rw [coe_compl]
    exact ⟨q, hq, by omega, hh⟩
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) ?_) hb
  have h₁ := S.finrank_dual_inf_supported A
  have h₂ := card_add_card_compl A
  change finrank F2 S.hat + 1 - 2 * #A ≤
    finrank F2 (S.hat ⊓ supported (Aᶜ : Finset ι) : Submodule F2 (Symp ι F2))
  omega

/-- If each generator lies below the support obstruction, the
stabilizer itself is the largest seed of its coherent error space. -/
theorem IsGeneratedBy.errorSeed_eq_of_rank (hg : S.IsGeneratedBy G)
    (hw : ∀ j, (G j).weight ≤ w)
    (h : hammingBallCard 4 (Fintype.card ι) (e - 1) < 2 ^ (S.rank + 1 - 2 * w)) :
    S.errorSeed {P | P.weight ≤ e} = S := by
  apply eq_of_le_of_hat_le (S.errorSeed_le _)
  rw [hg.hat_eq, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  by_contra hn
  have hi : weight (G i).toSymp ≤ w := hw i
  apply h.not_ge
  refine le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) (show S.rank + 1 - 2 * w ≤
    S.rank + 1 - 2 * weight (G i).toSymp by omega)) ?_
  refine le_trans (lost_check_bound (toSymp_mem_hat (hg.mem i)) hn) ?_
  exact hammingBallCard_mono_length _ _ (Nat.sub_le _ _)

end StabCode
