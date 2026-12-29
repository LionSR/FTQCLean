/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LayerPivots
import FTQCLean.FT.MemoryLayerTrade

/-!
# Risk-aware Pauli packing without a distance assumption

Even if single faults can be discarded, a risk bound constrains
how many. Counting the surviving Pauli labels gives two sharper
converses for joint memory schedules. For sparse pair demand
a collision must leave room for twice a slightly smaller single
ball. For sufficiently dense demand each missing pair probability
costs nine addresses outright.
-/

open Finset QCode Symp

namespace IsLocalStochastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Finset ι → Prop}
  [DecidablePred P] {p δ : ℝ} {a t : ℕ}

/-- At most `a` bad supports, hence at most `a * 3^t` missing
Pauli labels, on the entire ball of radius `t`. -/
theorem EventBudget.label_loss (h : EventBudget P p δ) (hp : 0 ≤ p) (he : δ < 1)
    (hn : Fintype.card ι * p ≤ 1) (ha : δ < (a + 1 : ℝ) * p ^ t) :
    volume t (Fintype.card ι) ≤
      labelCount ((univ.supportBall t).filter fun U => ¬P U) + a * 3 ^ t := by
  let G := (univ : Finset ι).supportBall t
  have hg : G = univ.filter fun U : Finset ι => #U ≤ t := by ext; simp [G]
  have hc : #(G.filter P) ≤ a := by
    by_contra! hh
    have ht : (a + 1 : ℝ) ≤ #(G.filter P) := by exact_mod_cast hh
    rw [hg] at ht
    exact ha.not_ge ((mul_le_mul_of_nonneg_right ht (by positivity)).trans (h.ball hp he hn t))
  have hi : labelCount (G.filter P) ≤ a * 3 ^ t :=
    (labelCount_le (t := t) (fun _ hu => (mem_supportBall.mp (mem_filter.mp hu).1).2)).trans
      (Nat.mul_le_mul_right _ hc)
  have hv : labelCount G = volume t (Fintype.card ι) := by rw [labelCount_ball, card_univ]
  have hh : labelCount (G.filter P) + labelCount (G.filter fun U => ¬P U) = labelCount G :=
    sum_filter_add_sum_filter_not _ _ _
  rw [← hv]
  change labelCount G ≤ labelCount (G.filter fun U => ¬P U) + _
  omega

end IsLocalStochastic

namespace StabCode.Memory

open IsLocalStochastic

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {P : Finset ι → Prop}
  {n a b t L v : ℕ} {p δ : ℝ}

theorem ObstructionCover.safe_ball [DecidablePred P] (h : ObstructionCover S P) (t : ℕ) :
    S.CorrectsFamily ((univ.supportBall t).filter fun U => ¬P U) :=
  fun U hu V hv => h U V (mem_filter.mp hu).2 (mem_filter.mp hv).2

/-- A finite test for any radius, accounting for all Pauli labels
and all losses in the ball. The cutoff `L` is freely chosen. -/
theorem answerRank_labels (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (ha : δ < (a + 1 : ℝ) * p ^ (t + 1)) (hv : v + a * 3 ^ (t + 1) ≤ volume (t + 1) n)
    (hc : 3 ^ (t + 1) * v + 2 ^ L * (L * (2 * (t + 1) * (3 * volume t (n - 1)))) ≤
      2 ^ L * v) :
    v ≤ 2 ^ answerRank n p δ := by
  classical
  obtain ⟨S, hs, P, h, hb⟩ := answerRank_attained n p hδ
  have hl := hb.label_loss hp he (by simpa) ha
  have hd := incidence_ball (univ : Finset (Fin n)) t
  rw [card_univ, Fintype.card_fin] at hd
  rw [Fintype.card_fin] at hl
  rw [← hs]
  exact (h.safe_ball (t + 1)).separates.target
    (fun _ hu => (mem_supportBall.mp (mem_filter.mp hu).1).2) (hd.mono (filter_subset _ _))
    (Nat.le_of_add_le_add_right (hv.trans hl)) hc

private theorem v_one (n : ℕ) : volume 1 n = 1 + 3 * n := by simp [volume, sum_range_succ]

private theorem v_two (n : ℕ) : volume 2 n = 1 + 3 * n + 9 * n.choose 2 := by
  norm_num [volume, sum_range_succ]

/-- At sufficient density every requested pair costs nine
addresses over the full price of the singles. -/
theorem answerRank_dense (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hb : b ≤ n.choose 2) (hd : 28 * n ≤ b)
    (hu : δ + b * p ^ 2 < (n.choose 2 + 1) * p ^ 2) (hpos : 0 < n) :
    1 + 3 * n + 9 * b ≤ 2 ^ answerRank n p δ := by
  apply answerRank_labels (t := 1) (L := 5) (a := n.choose 2 - b) hp hδ he hn
  · rw [Nat.cast_sub hb, show (1 : ℕ) + 1 = 2 by rfl]; linarith
  · rw [v_two]; omega
  rw [v_one]
  norm_num
  omega

/-- For each cutoff `k`, either pay for all labels up to the
explicit pivot loss, or pay a local penalty on the singles. -/
theorem answerRank_pivot {k : ℕ} (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hb : b ≤ n.choose 2) (hu : δ + b * p ^ 2 < (n.choose 2 + 1) * p ^ 2)
    (ha : δ < (a + 1 : ℝ) * p) (hl : a + 4 * (k + 1) + 10 ≤ n) :
    1 + 3 * n + 9 * b ≤ 2 ^ answerRank n p δ + k * (2 * (1 + 3 * (n - 1))) ∨
      2 ^ (k + 1) * (1 + 3 * (n - a - 4 * (k + 1))) ≤ 2 ^ answerRank n p δ := by
  classical
  obtain ⟨S, hs, P, h, hc⟩ := answerRank_attained n p hδ
  have hw : δ < (((n.choose 2 - b : ℕ) : ℝ) + 1) * p ^ 2 := by
    rw [Nat.cast_sub hb]; linarith
  have h₂ := hc.label_loss hp he (by simpa) hw
  have h₁ := hc.label_loss hp he (by simpa) (t := 1) (a := a) (by simpa)
  rw [Fintype.card_fin, v_two] at h₂
  rw [Fintype.card_fin, v_one] at h₁
  have hd : IncidenceLE ((univ : Finset (Fin n)).supportBall 1) 3 := by
    simpa [volume] using incidence_ball (univ : Finset (Fin n)) 0
  have hh := (h.safe_ball 2).separates.pivot_alternative (k := k) (h.safe_ball 1).separates
    (fun _ hv => (mem_supportBall.mp (mem_filter.mp hv).1).2)
    (fun _ hv => (mem_supportBall.mp (mem_filter.mp hv).1).2)
    (hd.mono (filter_subset _ _)) (by omega)
  rw [Fintype.card_fin, v_one] at hh
  rw [← hs, rank]
  rcases hh with hx | hx
  · exact .inl (by omega)
  exact .inr ((Nat.mul_le_mul_left _ (show 1 + 3 * (n - a - 4 * (k + 1)) ≤
    labelCount ((univ.supportBall 1).filter fun U => ¬P U) - (k + 1) * 12 by omega)).trans hx)

/-- Even below the density cutoff, a collision would force
the surviving singles into half the address space. -/
theorem answerRank_alternative (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hb : b ≤ n.choose 2) (hu : δ + b * p ^ 2 < (n.choose 2 + 1) * p ^ 2)
    (ha : δ < (a + 1 : ℝ) * p) (hl : a + 14 ≤ n) :
    1 + 3 * n + 9 * b ≤ 2 ^ answerRank n p δ ∨
      2 * (1 + 3 * (n - a - 4)) ≤ 2 ^ answerRank n p δ := by
  simpa using answerRank_pivot (k := 0) hp hδ he hn hb hu ha (by omega)

/-- A uniform price across the whole transition, including very
irregular graphs and permitted losses among the singles. -/
theorem answerRank_one_bit (hp : 0 ≤ p) (hδ : 0 ≤ δ) (he : δ < 1) (hn : n * p ≤ 1)
    (hb : b ≤ n.choose 2) (hu : δ + b * p ^ 2 < (n.choose 2 + 1) * p ^ 2)
    (ha : δ < (a + 1 : ℝ) * p) (hl : 8 * a ≤ n) (hs : 128 ≤ n) :
    1 + 3 * n + 9 * b ≤ 2 * 2 ^ answerRank n p δ + 12 * a + 84 := by
  rcases le_total (28 * n) b with hd | hd
  · have := answerRank_dense hp hδ he hn hb hd hu (by omega)
    omega
  apply price_of_pivots hs hl hd
  intro k hk
  exact answerRank_pivot hp hδ he hn hb hu ha (by omega)

end StabCode.Memory
