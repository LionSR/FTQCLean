/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.TriangleCounting
import FTQCLean.Stabilizer.CheckCost.Layouts.CollisionTriangles
import FTQCLean.Stabilizer.CheckCost.Priority.FreeReadout
import FTQCLean.Stabilizer.CheckCost.SilentPairs

/-!
# A rank converse for flagged double errors

Selecting `k` free sites in an arbitrary stabilizer and
counting all Pauli columns gives `3k` disjoint triangles.
All off-site mixed solutions force silent failures, so the
number of triangles is at most `6k + 18b` if `b` double
supports can fail silently. Fox–Lovász now lower bounds
the check cost with the sharp exponent.
-/

open Symp Symp.Checks Finset Real F2.Triangles

namespace StabCode

variable {ι κ α : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- An off-site collision on a free restriction forces the corresponding physical pair. -/
theorem collision_forced [DecidableEq ι] (hd : S.DistGE 3)
    (hm : S.IsGeneratedBy M) (f : α ↪ ι)
    (hf : ∀ v ∈ S.hat, (↑v.support : Set ι) ⊆ Set.range f → v = 0) :
    let g := fun j => comap f (M j).toSymp
    ∀ p q r, columns g p + columns g q = columns g r →
      p.1 ≠ q.1 → {f p.1, f q.1} ∈ S.silentPairs := by
  intro g
  rintro ⟨i, a⟩ ⟨j, b⟩ ⟨k, c⟩ he hn
  have hij := f.injective.ne (show i ≠ j from hn)
  let A := letter (f i, a) + letter (f j, b)
  let B := letter (f k, c)
  have ha : A.support ⊆ {f i, f j} := (support_add_subset _ _).trans (by simp)
  have hh : S.Confused A B := by
    constructor
    · rw [hm.hat_eq, mem_dual_iff, map_sub, sub_eq_zero]
      unfold A B
      rw [map_add, readout_letter, readout_letter, readout_letter]
      exact he
    intro hv
    apply letter_sum_ne hij a b (f k, c)
    apply hf _ hv
    rw [sub_eq_add_neg]
    refine Set.Subset.trans (coe_subset.mpr (support_add_subset _ _)) ?_
    rw [support_neg, coe_union]
    refine Set.union_subset ((coe_subset.mpr ha).trans ?_) ?_
    · simp only [coe_insert, coe_singleton]
      exact Set.insert_subset (Set.mem_range_self i) (Set.singleton_subset_iff.mpr
        (Set.mem_range_self j))
    simp [B]
  exact hh.pair hd ha (by simp [hij]) (by simp [B])

/-- Collision certificate extracted without any purity assumption. -/
theorem DistGE.silent_triangles (hd : S.DistGE 3) :
    ∃ x y z : Fin S.numLogical × Fin 3 → Fin S.rank → F2, F2.Triangles x y z ∧
      count x y z ≤ 6 * S.numLogical + 18 * #S.silentPairs := by
  classical
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  obtain ⟨M, hm⟩ := S.exists_isBasis
  have hs := separate_iff.mpr (hm.isGeneratedBy.free_restriction hd f hf)
  refine ⟨_, _, _, hs.triangles, ?_⟩
  simpa only [Fintype.card_fin] using hs.count_le f silentPairs_card
    (collision_forced hd hm.isGeneratedBy f hf)

/-- **Silent-error converse.** Counts independent checks, even if
the detector measures a longer, redundant generating family. -/
theorem DistGE.silent_log (hd : S.DistGE 3) (hk : 0 < S.numLogical) :
    (1 + gap) * log (3 * S.numLogical) ≤ S.rank * F2.Tricolor.rate +
      gap * log (6 * S.numLogical + 18 * #S.silentPairs) := by
  let : NeZero S.numLogical := ⟨hk.ne'⟩
  obtain ⟨x, y, z, ht, he⟩ := hd.silent_triangles
  have h₁ := ht.log_bound
  have hw : 0 < count x y z := (card_pos.mpr univ_nonempty).trans_le (ht.card_le _)
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_ofNat, mul_comm (S.numLogical : ℝ) 3] at h₁
  have hl := log_le_log (by positivity) (Nat.cast_le (α := ℝ) |>.mpr he)
  push_cast at hl
  exact h₁.trans (by gcongr; exact gap_pos.le)

/-- Pure integer check for a proposed triple of payload, rank
and vulnerable-pair budget. -/
theorem DistGE.silent_integer (hd : S.DistGE 3) :
    (3 * S.numLogical) ^ 53 ≤
      (2 ^ S.rank) ^ 45 * (6 * S.numLogical + 18 * #S.silentPairs) ^ 4 := by
  rcases Nat.eq_zero_or_pos S.numLogical with hk | hk
  · simp [hk]
  let : NeZero S.numLogical := ⟨hk.ne'⟩
  obtain ⟨x, y, z, ht, he⟩ := hd.silent_triangles
  have h := ht.integer_bound
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_fin,
    mul_comm S.numLogical 3] at h
  exact h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he _))

end StabCode
