/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.FiniteBound
import FTQCLean.Stabilizer.Distance
import Mathlib.Algebra.Order.Floor.Div

/-!
# Check weight and logarithmic distance for general binary stabilizer codes

Extract an independent subset of an arbitrary generating family. The incidence
bound gives an explicit logarithmic distance threshold above which the encoded
fraction cannot exceed w(w−3)/(w²+2w+2) by more than a term of order 1/q.
Neither CSS form nor a bound on column weights is needed.
-/

open Finset Module Submodule

namespace CheckWeight

variable {ι κ : Type*} [Fintype ι] {w q a t m d : ℕ} {S : StabCode ι} {M : κ → Pauli ι}

/-- Number of parallel shortening layers in one sufficient schedule. -/
def rounds (w q : ℕ) : ℕ :=
  if 3 < w then (w ⌈/⌉ (w - 3)) * (Nat.log 2 ((w - 3) * q + 1) + 1) else w * q

theorem savings_rounds (hw : 3 ≤ w) (q : ℕ) :
    q * w ^ rounds w q ≤ savings w (w - 3) (rounds w q) := by
  unfold rounds
  split
  · apply savings_log (by omega)
    rw [mul_comm]
    exact (ceilDiv_le_iff_le_mul (show 0 < w - 3 by omega)).1 le_rfl
  exact savings_linear (by omega) _ _

/-- The coefficient of the block length's binary logarithm. It depends only
on the check weight and the desired rate tolerance. -/
def factor (w q : ℕ) : ℕ := (2 * q + 1) * (q * (w - 1) ^ rounds w q)

theorem factor_ge (hw : 3 ≤ w) (q : ℕ) : q ≤ factor w q := by
  unfold factor
  exact (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)).trans
    (Nat.le_mul_of_pos_left _ (by omega))

/-- **Finite distance-rate tradeoff.** The shortening depth and Moore radius
can be chosen separately. Only the rank of the generating list enters the
bound, so redundant checks incur no penalty. -/
theorem rank_bound (hw : a + 3 ≤ w) (hM : S.IsGeneratedBy M)
    (hg : ∀ j, (M j).weight ≤ w) (hs : q * w ^ t ≤ savings w a t)
    (hm : q ^ m * (S.rank + 1) < (q + 1) ^ m)
    (hd : S.DistGE d) (hl : (2 * m + 1) * (q * (w - 1) ^ t) < d) :
    q * ((5 * w + 2) * Fintype.card ι) ≤ q * ((w ^ 2 + 2 * w + 2) * S.rank) +
      (w + 1) * (S.rank + q + 1) + (6 * w + 2) * Fintype.card ι := by
  let U := Set.range fun i => (M i).toSymp
  have hU : S.hat = span F2 U := hM.hat_eq
  obtain ⟨g, hmem, hspan, _⟩ := exists_fun_fin_finrank_span_eq F2 U
  have he : span F2 (Set.range g) = S.hat := hspan.trans hU.symm
  have hr : Fintype.card (Fin (finrank F2 (span F2 U))) = S.rank := by
    rw [Fintype.card_fin, ← hU]
    rfl
  have hw' (j : Fin (finrank F2 (span F2 U))) : Symp.weight (g j) ≤ w := by
    obtain ⟨i, hi⟩ := hmem j
    rw [← hi]
    exact hg i
  rw [← hr] at hm ⊢
  refine incidence hw hw' hs hm ?_
  intro v _ hv hz
  rw [syndrome_eq_zero, he] at hz
  rw [he]
  exact StabCode.distGE_iff_symp.1 hd _ hz (lt_of_le_of_lt hv hl)

/-- **Logarithmic distance bound in integer form.** For each positive q, the
finite-size excess in the rate is at most (8w+4)/(q(w²+2w+2)). There is no
lower bound on block length. -/
theorem logical_bound (hw : 3 ≤ w) (hq : 0 < q) (hM : S.IsGeneratedBy M)
    (hg : ∀ j, (M j).weight ≤ w) (hd : S.DistGE d)
    (hl : factor w q * (Nat.log 2 (Fintype.card ι + 1) + 1) < d) :
    q * ((w ^ 2 + 2 * w + 2) * S.numLogical) ≤
      (q * (w * (w - 3)) + 8 * w + 4) * Fintype.card ι := by
  by_cases hk : S.numLogical = 0
  · simp [hk]
  have hn : d ≤ Fintype.card ι :=
    Nat.cast_le.1 ((StabCode.le_distance_iff.2 hd).trans (StabCode.distance_le_card hk))
  have hq' : q + 1 ≤ Fintype.card ι :=
    (Nat.succ_le_of_lt (lt_of_le_of_lt ((factor_ge hw q).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))) hl)).trans hn
  let L := Nat.log 2 (Fintype.card ι + 1) + 1
  have hm : q ^ (q * L) * (S.rank + 1) < (q + 1) ^ (q * L) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.add_le_add_right S.rank_le_card 1))
      (pow_growth hq (show q ≤ q * 1 by simp) _)
  have hl' : (2 * (q * L) + 1) * (q * (w - 1) ^ rounds w q) < d := by
    refine lt_of_le_of_lt ?_ hl
    change _ ≤ factor w q * L
    rw [factor, mul_right_comm]
    apply Nat.mul_le_mul_right
    have hL : 1 ≤ L := Nat.succ_pos _
    linarith only [hL]
  have h := rank_bound (by omega : w - 3 + 3 ≤ w) hM hg (savings_rounds hw q) hm hd hl'
  have he : w * (w - 3) + 5 * w + 2 = w ^ 2 + 2 * w + 2 := by
    linarith only [congrArg (w * ·) (Nat.sub_add_cancel hw)]
  have hr : S.rank + q + 1 ≤ 2 * Fintype.card ι := by have := S.rank_le_card; omega
  linarith only [h, Nat.mul_le_mul_left (w + 1) hr,
    congrArg (fun x => q * ((w ^ 2 + 2 * w + 2) * x)) S.rank_add_numLogical,
    congrArg (fun x => q * (x * Fintype.card ι)) he]

end CheckWeight
