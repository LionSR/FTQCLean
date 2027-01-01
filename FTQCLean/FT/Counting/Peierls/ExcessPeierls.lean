/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.BadFamily

/-!
# A Peierls bound in the excess above an odd minimum weight

Cluster counts at *absolute* weight often cost an exponential factor
already at the minimum weight. Instead pair weights `d + 2s` and
`d + 2s + 1`, which need the same number of faults. Counting at most
`A B^s` witnesses (double-counting the second weight) leaves the
central binomial coefficient of the minimum layer intact. In
particular this estimate loses no constant in the leading term if
there are exactly `A` shortest witnesses and none one site longer.
-/

open Finset

namespace BadFamily

variable {Ω : Type*}

def sizeCount (F : BadFamily Ω) (k : ℕ) : ℕ := #(F.filter fun X => X.card = k)

private theorem shifted_choose {d t : ℕ} (hd : d + 1 = 2 * t) (r k : ℕ) :
    (d + r).choose k ≤ d.choose t * 2 ^ r := by
  induction r generalizing k with
  | zero =>
    rw [add_zero, pow_zero, mul_one]
    exact (Nat.choose_le_middle k d).trans_eq (Nat.choose_symm_of_eq_add (by omega))
  | succ r ih =>
    rw [pow_succ, ← mul_assoc, mul_two, ← add_assoc]
    cases k with
    | zero => exact le_add_right (by simpa using ih 0)
    | succ k =>
      rw [Nat.choose_succ_succ]
      exact Nat.add_le_add (ih k) (ih _)

private theorem sum_pairs {f : ℕ → ℝ} {a x : ℝ}
    (h : ∀ s, f (2 * s) + f (2 * s + 1) ≤ a * x ^ s) (n : ℕ) :
    ∑ j ∈ range (2 * n), f j ≤ a * ∑ j ∈ range n, x ^ j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = 2 * n + 1 + 1 by ring, sum_range_succ, sum_range_succ,
      sum_range_succ, mul_add, add_assoc]
    exact add_le_add ih (h n)

/-- A geometric bound that pays for witness growth only above the
minimum weight. The growth factor `B` is per two extra sites. -/
theorem enumerator_halfBad_le_excess [DecidableEq Ω] (F : BadFamily Ω)
    {d t : ℕ} {p A B : ℝ} (hd : d + 1 = 2 * t) (hp : 0 ≤ p)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (hr : 4 * B * p < 1)
    (hmin : ∀ C ∈ F, d ≤ C.card)
    (hcount : ∀ s, (F.sizeCount (d + 2 * s) : ℝ) +
      2 * F.sizeCount (d + 2 * s + 1) ≤ A * B ^ s) :
    (halfBad F).enumerator (fun _ => p) ≤
      p ^ t * (A * d.choose t) / (1 - 4 * B * p) := by
  set n := F.sup card + 1
  let f := fun k : ℕ => (F.sizeCount k : ℝ) * (k.choose ((k + 1) / 2) * p ^ ((k + 1) / 2))
  have hsub : F.image card ⊆ Ico d (d + 2 * n) := fun _ hs => by
    obtain ⟨C, hc, rfl⟩ := mem_image.mp hs
    have := le_sup (f := card) hc
    exact mem_Ico.mpr ⟨hmin C hc, by omega⟩
  have hshift (r : ℕ) : f (d + r) ≤
      F.sizeCount (d + r) * (d.choose t * (2 : ℝ) ^ r * p ^ (t + r / 2)) := by
    unfold f
    rw [show (d + r + 1) / 2 = t + r / 2 by omega]
    gcongr
    exact_mod_cast shifted_choose hd r _
  calc (halfBad F).enumerator (fun _ => p)
      ≤ ∑ C ∈ F, enumerator (C.powersetCard ((C.card + 1) / 2)) (fun _ => p) :=
        enumerator_biUnion_le F _ fun _ => hp
    _ = ∑ C ∈ F, C.card.choose ((C.card + 1) / 2) * p ^ ((C.card + 1) / 2) := by
        refine sum_congr rfl fun C _ => ?_
        rw [enumerator, sum_congr rfl fun S hS => by
          rw [prod_const, (mem_powersetCard.mp hS).2], sum_const, card_powersetCard, nsmul_eq_mul]
    _ = ∑ k ∈ F.image card, f k := by
        rw [sum_comp (fun k : ℕ => (k.choose ((k + 1) / 2) : ℝ) * p ^ ((k + 1) / 2)) card]
        simp only [nsmul_eq_mul, f, sizeCount]
    _ ≤ ∑ k ∈ Ico d (d + 2 * n), f k :=
        sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by unfold f; positivity
    _ ≤ p ^ t * (A * d.choose t) * ∑ s ∈ range n, (4 * B * p) ^ s := by
        rw [sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
        refine sum_pairs (f := fun j => f (d + j)) (fun s => ?_) _
        refine (add_le_add (hshift _) (hshift _)).trans ?_
        rw [show 2 * s / 2 = s by omega, show (2 * s + 1) / 2 = s by omega,
          ← add_assoc d, pow_succ, pow_mul, show (2 : ℝ) ^ 2 = 4 by norm_num]
        refine le_trans ?_ (le_trans (mul_le_mul_of_nonneg_right (hcount s)
          (by positivity : 0 ≤ (d.choose t : ℝ) * 4 ^ s * p ^ (t + s))) (le_of_eq ?_))
        · exact le_of_eq (by ring)
        · ring
    _ ≤ _ := by
        rw [le_div_iff₀ (sub_pos.mpr hr), mul_assoc, mul_comm (∑ s ∈ range n, _),
          mul_neg_geom_sum]
        exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

end BadFamily
