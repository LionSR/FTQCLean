/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Memory.FailurePrice.PairBalance
import FTQCLean.FT.Memory.CheckBudget.Labeled

/-!
# Sharp pair prices at low redundancy

The low-weight check rank and the number of sacrificed singleton
faults can both be eliminated. In particular, at most `n-1`
pair probabilities can be saved with `6n-4` syndrome addresses,
even without distance-three or purity assumptions. This threshold
will be attained one site above each sufficiently large perfect
length.
-/

open Finset Symp QCode IsLocalStochastic

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {X : Finset ι} {A : Finset (Finset ι)} {k : ℕ}

theorem CorrectsFamily.subgraph_pivot (h : S.CorrectsFamily (X.supportBall 1 ∪ A))
    (ha : A ⊆ X.powersetCard 2) (hl : 4 * (k + 1) + 10 ≤ #X) :
    1 + 3 * #X + 9 * #A ≤ 2 ^ S.rank + k * (2 * (1 + 3 * (Fintype.card ι - 1))) ∨
      2 ^ (k + 1) * (1 + 3 * (#X - 4 * (k + 1))) ≤ 2 ^ S.rank := by
  have hh : S.CorrectsFamily (X.supportBall 1) :=
    fun U hu V hv => h U (mem_union_left _ hu) V (mem_union_left _ hv)
  have hd : IncidenceLE (X.supportBall 1) 3 := by simpa [volume] using incidence_ball X 0
  have he (m) : volume 1 m = 1 + 3 * m := by simp [volume, sum_range_succ]
  have hi : X.supportBall 1 ∪ A ⊆ X.supportBall 2 := by
    rw [supportBall_step _ 1]
    exact union_subset_union Subset.rfl ha
  have hv : labelCount (X.supportBall 1) = 1 + 3 * #X := by rw [labelCount_ball, he]
  have hx := h.separates.pivot_alternative (k := k) hh.separates
    (fun _ hu => (mem_supportBall.mp (hi hu)).2) (fun _ hu => (mem_supportBall.mp hu).2)
    hd (by omega)
  rw [labelCount_add ha, hv, he] at hx
  rcases hx with hx | hx
  · exact .inl (le_trans (by omega) hx)
  exact .inr ((Nat.mul_le_mul_left _ (show 1 + 3 * (#X - 4 * (k + 1)) ≤
    1 + 3 * #X - (k + 1) * 12 by omega)).trans hx)

namespace Memory

variable {p δ : ℝ} {n b W : ℕ}

/-- Keep a common witness for the number of sacrificed sites in
all bounds. Their contribution to the effective labeled volume
is quadratic, so the witness cannot be large at low check rank. -/
theorem answerRank_pivots (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hu : δ + b * p ^ 2 < (n.choose 2 + 1) * p ^ 2) :
    ∃ a ≤ n, 2 * b + a * a + a ≤ 2 * 2 ^ answerRank n p δ ∧
      ∀ k : ℕ, a + 4 * (k + 1) + 10 ≤ n →
        1 + 3 * (n - a) + 9 * (b + (a + 1).choose 2) ≤
          2 ^ answerRank n p δ + k * (2 * (1 + 3 * (n - 1))) ∨
        2 ^ (k + 1) * (1 + 3 * (n - a - 4 * (k + 1))) ≤ 2 ^ answerRank n p δ := by
  obtain ⟨S, hs, P, h, hc⟩ := answerRank_attained n p hδ
  obtain ⟨X, A, ha, hb, hh⟩ := h.subgraph hc hp he (by simpa) (by simpa using hu)
  have hx := card_le_univ X
  rw [Fintype.card_fin] at hx hb
  let a := n - #X
  have hi : b + (a + 1).choose 2 ≤ 2 ^ S.rank :=
    hb.trans ((card_le_card subset_union_right).trans hh.packing)
  rw [← hs]
  refine ⟨a, Nat.sub_le _ _, ?_, ?_⟩
  · have hw := twice_choose (a + 1)
    rw [Nat.add_sub_cancel, add_mul, one_mul] at hw
    omega
  intro k hk
  have hax : n - a = #X := Nat.sub_sub_self hx
  have ht := hh.subgraph_pivot ha (k := k) (by omega)
  rw [Fintype.card_fin] at ht
  rw [hax]
  exact ht.imp_left (fun h' => (Nat.add_le_add_left (Nat.mul_le_mul_left 9 hb) _).trans h')

private theorem few_singles {a n W : ℕ} (hl : 128 ≤ n) (hw : W + 4 ≤ 6 * n)
    (ha : a * a ≤ 2 * W) : 3 * a < n := by
  by_contra! h
  nlinarith

/-- At most one pivot's worth of volume can be lost at this
address count. No cap on the singleton sacrifice is assumed. -/
theorem answerRank_low (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hu : δ + b * p ^ 2 < (n.choose 2 + 1) * p ^ 2) (hl : 128 ≤ n)
    (hw : 2 ^ answerRank n p δ + 4 ≤ 6 * n) :
    1 + 3 * n + 9 * b ≤ 2 ^ answerRank n p δ + 2 * (1 + 3 * (n - 1)) := by
  obtain ⟨a, ha, hb, hc⟩ := answerRank_pivots hp hδ he hn hu
  have ht := few_singles (a := a) hl hw (by omega)
  have hv := hc 1 (by omega)
  have hh := twice_choose (a + 1)
  rw [Nat.add_sub_cancel, add_mul, one_mul] at hh
  omega

/-- A shape-independent lower bound on minimax risk. One
stabilized site plus a perfect code saturates the threshold. -/
theorem answerRank_star_price (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hl : 128 ≤ n) (hw : 2 ^ answerRank n p δ + 4 ≤ 6 * n) :
    (n - 1).choose 2 * p ^ 2 ≤ δ := by
  by_contra! hd
  have hi : n.choose 2 = (n - 1).choose 2 + (n - 1) := by
    simpa only [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n),
      Nat.choose_one_right, add_comm] using
      Nat.choose_succ_succ (n - 1) 1
  have hx : (n.choose 2 : ℝ) + 1 = (n - 1).choose 2 + (n : ℝ) := by
    rw [hi, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    ring
  have ht := answerRank_low (b := n) hp hδ he hn (by rw [hx]; linarith) hl hw
  omega

end Memory
end StabCode
