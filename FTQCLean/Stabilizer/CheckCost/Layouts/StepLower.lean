/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Layouts.StepTiles
import FTQCLean.Stabilizer.CheckCost.Incidence.SparseIncidence

/-!
# Integer incidence price for one-error stabilizers

Rounding *on each site* saves a factor in the converse at every
odd syndrome threshold. The possible savings below that threshold
are bounded by a weighted binary ball, even for degenerate codes.
-/

open Finset F2.WeightFloor

namespace F2.WeightFloor

/-- The truncated shortage over a selected subset of the cube. -/
theorem deficit_bound {κ : Type*} [Fintype κ] (T : Finset (κ → F2)) (s : ℕ) :
    ∑ x ∈ T, (s - hammingNorm x) ≤ saving (Fintype.card κ) s := by
  let U := T.filter fun x => hammingNorm x ≤ s
  have hh : ∑ x ∈ U, (s - hammingNorm x) = ∑ x ∈ T, (s - hammingNorm x) := by
    exact sum_subset (filter_subset _ _) fun x hx h =>
      Nat.sub_eq_zero_of_le (le_of_not_ge fun h' => h (mem_filter.mpr ⟨hx, h'⟩))
  have he : (∑ x ∈ U, (s - hammingNorm x)) + (∑ x ∈ U, hammingNorm x) = #U * s := by
    rw [← sum_add_distrib, ← smul_eq_mul, ← sum_const]
    exact sum_congr rfl fun _ hx => Nat.sub_add_cancel (mem_filter.mp hx).2
  have := weight_lower U s
  omega

end F2.WeightFloor

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → Symp ι F2}

/-- Every occupied row contributes two set bits at this site. -/
theorem local_weight [DecidableEq ι] (g : κ → Symp ι F2) (i : ι) :
    ∑ t, hammingNorm (columns g (i, t)) = 2 * siteLoad g i := by
  simp only [hammingNorm, siteLoad, card_filter, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simp only [Fin.sum_univ_three, columns, triple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply, mem_support]
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    simp [hx, hz, F2.add_self]

theorem Separate.deficit (h : Separate g) (s : ℕ) :
    (∑ p, (s - hammingNorm (columns g p))) + s ≤ saving (Fintype.card κ) s := by
  classical
  have hh := deficit_bound (syndromes g) s
  rw [syndromes, sum_insert h.zero_notMem, hammingNorm_zero, Nat.sub_zero,
    sum_image h.2.injOn, add_comm] at hh
  exact hh

/-- **Integer price.** Light columns may reduce the local charge
by at most their combined deficit. If there is no deficit, the
full rounded price must be paid. -/
theorem Separate.integer_price (h : Separate g) (s : ℕ) :
    unitCost s * Fintype.card ι + s ≤ ∑ j, Symp.weight (g j) + saving (Fintype.card κ) s := by
  classical
  have hi (i : ι) : unitCost s ≤ siteLoad g i + ∑ t, (s - hammingNorm (columns g (i, t))) := by
    have hh := local_weight g i
    rw [Fin.sum_univ_three] at hh ⊢
    unfold unitCost
    omega
  have hh := sum_le_sum (s := univ) fun i _ => hi i
  rw [sum_const, card_univ, smul_eq_mul, mul_comm, sum_add_distrib, sum_siteLoad] at hh
  have hc := h.deficit s
  rw [Fintype.sum_prod_type] at hc
  omega

end Symp.Checks

namespace StabCode

open Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {S : StabCode ι} {M : κ → Pauli ι}
  {r s : ℕ}

/-- **All generating lists**, including redundant ones. Each of
the `k` free sites costs `⌈3s/2⌉` except for the light columns. -/
theorem IsGeneratedBy.step_charge (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (s : ℕ) :
    unitCost s * S.numLogical + s ≤ ∑ j, (M j).weight + saving r s := by
  obtain ⟨e, hb, hw⟩ := hM.exists_basis_embedding
  obtain ⟨g, hg, hp⟩ := hb.isGeneratedBy.exists_restricted_checks hd
  have hh := Separate.integer_price (separate_iff.mpr hp) s
  rw [Fintype.card_fin, Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add ((sum_le_sum fun j _ => hg j).trans hw) (saving_mono hr s))

/-- A simpler asymptotic version using powers of the redundancy. -/
theorem IsGeneratedBy.step_power (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hr : S.rank ≤ r) (hs : 2 ≤ s) (hm : 3 * s ≤ r) :
    unitCost s * Fintype.card ι ≤ ∑ j, (M j).weight + (unitCost s + 4) * r ^ (s - 1) := by
  have h₁ := hM.step_charge hd hr s
  have h₂ := saving_le_power (r := r) (w := s - 1) (by omega)
  rw [Nat.sub_add_cancel (by omega)] at h₂
  have h₃ := Nat.le_self_pow (show s - 1 ≠ 0 by omega) r
  have h₄ := Nat.mul_le_mul_left (unitCost s) (hr.trans h₃)
  rw [← S.rank_add_numLogical, mul_add, add_mul]
  omega

end StabCode
