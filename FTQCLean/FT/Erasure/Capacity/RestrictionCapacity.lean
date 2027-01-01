/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.RestrictionFidelity
import FTQCLean.FT.Erasure.Capacity.ReadCapacity

/-!
# Stabilizer capacity for sequences of correlated erasure laws

At each n, maximize K − E g over the n-site stabilizers S. For a
monotone loss rule with subquadratic total read weight, the liminf of
this maximum divided by n equals the largest achievable stabilizer
rate. No disjoint coupling, stationarity or convergence of the optima
is assumed. The decoder can be any trace-preserving quantum channel.
-/

open Filter Finset Real
open scoped Topology

namespace PatternLoss

section General

variable {Ω : ℕ → Type} [∀ n, Fintype (Ω n)]
  (loss : ∀ n, Ω n → Finset (Fin n)) (w : ∀ n, Ω n → ℝ)

/-- Operational rates when the encoder is a stabilizer isometry. -/
def StabilizerAchievable (R : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∃ (k : ℕ) (S : StabCode (Fin n)) (_ : S.numLogical = k)
    (U : Encoder S.codeSpace (Fin (2 ^ k)))
    (D : KrausFamily (Fin n → Option F2) (Fin (2 ^ k))),
    (R - ε) * n ≤ k ∧ D.IsTP ∧
      1 - fidelity (loss n) (w n) (KrausFamily.single U.toMatrix) D ≤ ε

/-- Net logical qubits per physical qubit after optimizing the initial code. -/
noncomputable def optimumRate (n : ℕ) : ℝ := stabilizerOptimum (loss n) (w n) / n

variable {loss w} {R : ℝ}

theorem StabilizerAchievable.achievable (h : StabilizerAchievable loss w R) :
    Achievable loss w R := by
  intro ε hε
  filter_upwards [h ε hε, eventually_gt_atTop 0] with n hn hpos
  obtain ⟨k, _, _, U, D, hk, hd, he⟩ := hn
  refine ⟨2 ^ k, by positivity, ?_, CanTransmit.of_stabilizer U hd he⟩
  rwa [Nat.cast_pow, Nat.cast_ofNat, logb_pow, logb_self_eq_one (by norm_num), mul_one,
    le_div_iff₀ (by positivity)]

theorem optimumRate_nonneg (n : ℕ) : 0 ≤ optimumRate loss w n :=
  div_nonneg (stabilizerOptimum_nonneg _ _) (Nat.cast_nonneg _)

theorem optimumRate_le (hw : ∀ n a, 0 ≤ w n a) (n : ℕ) : optimumRate loss w n ≤ 1 := by
  rcases n.eq_zero_or_pos with hn | hn
  · simp [hn, optimumRate]
  rw [optimumRate, div_le_iff₀ (by positivity), one_mul]
  simpa only [Fintype.card_fin] using stabilizerOptimum_le (loss n) (hw n)

private theorem trivial_code {n : ℕ} (hw : ∀ a, 0 ≤ w n a) (hs : ∑ a, w n a = 1)
    {ε : ℝ} (hε : 0 < ε) (h : R ≤ ε) :
    ∃ (k : ℕ) (S : StabCode (Fin n)) (_ : S.numLogical = k)
      (U : Encoder S.codeSpace (Fin (2 ^ k)))
      (D : KrausFamily (Fin n → Option F2) (Fin (2 ^ k))),
      (R - ε) * n ≤ k ∧ D.IsTP ∧
        1 - fidelity (loss n) (w n) (KrausFamily.single U.toMatrix) D ≤ ε := by
  obtain ⟨S, hk, U, D, hd, hf⟩ := exists_fidelity_ge (loss n) (Nat.zero_le _) hw
  refine ⟨0, S, hk, U, D, ?_, hd, ?_⟩
  · rw [Nat.cast_zero]
    exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 h) (Nat.cast_nonneg _)
  have ha : 1 ≤ dyadicFidelity 0 := by simpa using inv_le_dyadicFidelity (le_refl 0)
  simp only [StabCode.erasureMoment, StabCode.logicalFraction, pow_zero, sub_self, mul_zero,
    zero_div, ← sum_mul, hs, one_mul] at hf
  exact (sub_nonpos.2 (ha.trans hf)).trans hε.le

end General

variable {β : ℕ → Type} [∀ n, Fintype (β n)] [∀ n, DecidableEq (β n)]
  {loss : ∀ n, Finset (β n) → Finset (Fin n)} {H : ∀ n, β n → Finset (Fin n)}
  {p : ∀ n, β n → ℝ} {b : ∀ n, Fin n → ℝ} {R : ℝ}
  (hp : ∀ n j, 0 ≤ p n j) (hp' : ∀ n j, p n j ≤ 1)
  (hm : ∀ᶠ n in atTop, Monotone (loss n))
  (hr : ∀ᶠ n in atTop, Reads (loss n) (H n) (b n))
  (hb : Tendsto (fun n : ℕ => (∑ i, b n i) / (n : ℝ) ^ 2) atTop (𝓝 0))

include hp hp' hm hr hb

/-- The direct part can use any eventual family of inner codes. -/
theorem stabilizerAchievable_of_netLogical
    (h : ∀ δ > 0, ∀ᶠ n in atTop, ∃ S, (R - δ) * n ≤ netLogical (loss n) S (faultWeight (p n))) :
    StabilizerAchievable loss (fun n => faultWeight (p n)) R := by
  intro ε hε
  by_cases hsmall : R ≤ ε
  · exact Eventually.of_forall fun n =>
      trivial_code (loss := loss) (n := n) (w := fun i => faultWeight (p i))
        (faultWeight_nonneg (hp n) (hp' n)) (sum_faultWeight _) hε hsmall
  have ht := h (ε / 4) (by positivity)
  have hc := hb.eventually_lt_const (show 0 < ε ^ 3 / 9 by positivity)
  filter_upwards [ht, hr, hm, hc, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (4 / ε))] with n hT hread hmono hcost hn
  have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
  rw [div_lt_iff₀ hε] at hn
  obtain ⟨T, hT⟩ := hT
  let k := ⌊(R - 3 * ε / 4) * n⌋₊
  have hk : (k : ℝ) ≤ (R - 3 * ε / 4) * n :=
    Nat.floor_le (mul_nonneg (by linarith) hn'.le)
  have hl : (k : ℝ) + ε / 2 * n ≤ netLogical (loss n) T (faultWeight (p n)) := by
    linarith only [hk, hT]
  obtain ⟨S, _, hkS, U, D, hd, hf⟩ := hread.exists_refinement_le_exp T hmono (hp n) (hp' n)
    (by positivity) hl
  have hle := hread.card_le_sum
  rw [Fintype.card_fin] at hle
  refine ⟨k, S, hkS, U, D, ?_, hd, hf.trans (read_error_small hn' (hn'.trans_le hle) hε hcost)⟩
  have := Nat.lt_floor_add_one ((R - 3 * ε / 4) * n)
  change _ < (k : ℝ) + 1 at this
  linarith only [this, hn]

/-- **Exact stabilizer capacity.** The optimized net logical count
per site gives the operational limit inferior, even for unpaired
families and nonconvergent optima. -/
theorem stabilizer_capacity_of_reads :
    IsGreatest {R : ℝ | StabilizerAchievable loss (fun n => faultWeight (p n)) R}
      (liminf (optimumRate loss (fun n => faultWeight (p n))) atTop) := by
  let w := fun n => faultWeight (p n)
  let r := optimumRate loss w
  have hl : IsBoundedUnder (· ≥ ·) atTop r :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => optimumRate_nonneg n)
  have hu : IsCoboundedUnder (· ≥ ·) atTop r :=
    isCoboundedUnder_ge_of_le atTop
      (fun n => optimumRate_le (loss := loss) (fun i => faultWeight_nonneg (hp i) (hp' i)) n)
  constructor
  · refine stabilizerAchievable_of_netLogical hp hp' hm hr hb ?_
    intro δ hδ
    have ht := eventually_lt_of_lt_liminf (sub_lt_self (liminf r atTop) hδ) hl
    filter_upwards [ht, eventually_gt_atTop 0] with n hn hpos
    obtain ⟨S, hs⟩ := exists_optimum (loss n) (w n)
    refine ⟨S, le_trans ?_ hs.ge⟩
    exact ((lt_div_iff₀ (by positivity : 0 < (n : ℝ))).1 hn).le
  · intro R hR
    refine le_of_forall_sub_le fun ε hε => le_liminf_of_le hu ?_
    let δ := min ε (1 / 4)
    have hδ : 0 < δ := lt_min hε (by norm_num)
    have hc := hb.eventually_lt_const (show 0 < δ ^ 3 / 9 by positivity)
    filter_upwards [hr, hm, hc, hR (δ / 2) (by positivity), eventually_gt_atTop 0]
      with n hread hmono hcost hcode hn
    have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
    obtain ⟨k, S, he, U, D, hk, hd, hf⟩ := hcode
    change R - ε ≤ stabilizerOptimum (loss n) (w n) / n
    rw [le_div_iff₀ hn']
    by_contra! hbad
    have hgap : stabilizerOptimum (loss n) (w n) + δ / 2 * n ≤ S.numLogical := by
      rw [he]
      linarith only [hbad, hk, mul_le_mul_of_nonneg_right (min_le_left ε (1 / 4)) hn'.le]
    have hle := hread.card_le_sum
    rw [Fintype.card_fin] at hle
    have hh := (hread.fidelity_le_of_optimum hmono (hp n) (hp' n) (by positivity)
      hgap U hd).trans (read_error_small hn' (hn'.trans_le hle) hδ hcost)
    have hδ' : δ ≤ 1 / 4 := min_le_right _ _
    linarith only [hf, hh, hδ']

end PatternLoss
