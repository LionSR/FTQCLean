/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.ReadChannel
import FTQCLean.Quantum.Channel.Erasure.PatternCapacity

/-!
# Exact quantum capacity for paired erasures of subquadratic read weight

The number and rates of the triggers and their footprints may vary with n.
The total read weight is subquadratic, for example if each trigger can
influence o(n) sites. No restriction on the number of triggers read by an
atom, or monotonicity of its erasure rule, is needed. With a disjoint
self-coupling, the unrestricted capacity is one minus twice the limiting
mean fraction of lost sites.
-/

open Filter Real Finset
open scoped Topology

namespace PatternLoss

/-- An explicit sufficient block size for the quadratic error bound. -/
theorem read_error_small {n A δ : ℝ} (hn : 0 < n) (ha : 0 < A) (hd : 0 < δ)
    (h : A / n ^ 2 < δ ^ 3 / 9) :
    exp (-(4 * (δ / 2 * n) ^ 2) / (9 * A)) ≤ δ := by
  rw [neg_div, exp_neg, inv_le_iff_one_le_mul₀ (exp_pos _)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (add_one_le_exp _) hd.le)
  rw [mul_add, mul_one, ← mul_div_assoc, ← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  rw [div_lt_iff₀ (by positivity)] at h
  linarith only [h, mul_pos hd ha]

variable {β : ℕ → Type} [∀ n, Fintype (β n)] [∀ n, DecidableEq (β n)]
  {loss : ∀ n, Finset (β n) → Finset (Fin n)} {H : ∀ n, β n → Finset (Fin n)}
  {p : ∀ n, β n → ℝ} {b : ∀ n, Fin n → ℝ} {ρ : ℝ}
  (hp : ∀ n j, 0 ≤ p n j) (hp' : ∀ n j, p n j ≤ 1)
  (hr : ∀ᶠ n in atTop, Reads (loss n) (H n) (b n))
  (hb : Tendsto (fun n : ℕ => (∑ i, b n i) / (n : ℝ) ^ 2) atTop (𝓝 0))
  (hρ : Tendsto (fraction loss (fun n => faultWeight (p n))) atTop (𝓝 ρ))

include hp hp' hr hb hρ

/-- **Direct coding theorem.** The lower bound uses no coupling. -/
theorem achievable_of_reads :
    Achievable loss (fun n => faultWeight (p n)) (1 - 2 * ρ) := by
  have hρ₀ : 0 ≤ ρ := ge_of_tendsto hρ (Eventually.of_forall fun n =>
    div_nonneg (sum_nonneg fun A _ => mul_nonneg (faultWeight_nonneg (hp n) (hp' n) A)
      (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
  refine achievable_of_codes (fun n => faultWeight_nonneg (hp n) (hp' n))
    (fun n => sum_faultWeight (p n)) (by linarith) ?_
  intro δ hδ
  have hμ := hρ.eventually_lt_const (show ρ < ρ + δ / 4 by linarith)
  have hc := hb.eventually_lt_const (show 0 < δ ^ 3 / 9 by positivity)
  filter_upwards [hr, hc, hμ, eventually_gt_atTop 0] with n hread hcost hmean hn
  intro k hk hk'
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.2 hn
  have hlo := hread.card_le_sum
  rw [Fintype.card_fin] at hlo
  rw [fraction, div_lt_iff₀ hn'] at hmean
  have he := read_error_small hn' (hn'.trans_le hlo) hδ hcost
  obtain ⟨S, _, U, D, hd, hf⟩ := hread.exists_error_le_exp (hp n) (hp' n)
    (k := k) (by rwa [Fintype.card_fin]) (show 0 ≤ δ / 2 * n by positivity)
    (by rw [Fintype.card_fin]; linarith only [hmean, hk'])
  exact CanTransmit.of_stabilizer U hd (hf.trans he)

/-- **Exact capacity for correlated erasures.** All quantum encoders are
allowed. Random stabilizer codes attain the bound in the limit. -/
theorem capacity_of_reads
    (hq : ∀ᶠ n in atTop, Nonempty (ErasurePairing (loss n) (faultWeight (p n)))) :
    IsGreatest {R : ℝ | Achievable loss (fun n => faultWeight (p n)) R} (1 - 2 * ρ) :=
  ⟨achievable_of_reads hp hp' hr hb hρ, fun _ h =>
    Achievable.le_of_pairing h (fun n => faultWeight_nonneg (hp n) (hp' n))
      (fun n => sum_faultWeight (p n)) hq hρ⟩

end PatternLoss
