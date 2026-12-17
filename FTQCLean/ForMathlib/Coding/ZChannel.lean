/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCapacity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Capacity via the golden formula, and the Z-channel

* `DiscreteEntropy.golden`: for every output distribution `R`,
  `∑ₐ P(a) D(W(a) ‖ R) = I(P; W) + D(PW ‖ R)` (the *golden formula*);
* `DiscreteEntropy.info_le_of_kl_le`: hence if `D(W(a) ‖ R) ≤ C` for every input letter `a` then
  `I(P; W) ≤ C` for **every** input distribution — a certificate of an upper bound on capacity
  (the minimax / Gallager–Ryabko characterization's easy half);
* `DiscreteEntropy.info_eq_of_kl_eq`: if moreover `R = PW` and all `D(W(a) ‖ R) = C`, then
  `I(P; W) = C`, so `C` is the capacity, attained at `P`.

**The Z-channel** sends `0 ↦ 0` and `1 ↦ 1` with probability `1 - p` (else `0`). With
`s = p ^ (p / (1 - p))`:

* `DiscreteEntropy.zChannel_info_le`: every input has `I(P; Z) ≤ log (1 + (1 - p) s)`;
* `DiscreteEntropy.zChannel_capacity`: the input with `P(1) = s / (1 + (1 - p) s)` attains it,
  so the capacity of the Z-channel is `log (1 + (1 - p) p ^ (p / (1 - p)))`.
-/

open Finset Real

namespace DiscreteEntropy

section Golden

variable {α β : Type*} [Fintype α] [Fintype β]

/-- **Golden formula**: `∑ₐ P(a) D(W(a) ‖ R) = I(P; W) + D(PW ‖ R)`. -/
theorem golden (W : α → β → ℝ) (P : α → ℝ) (R : β → ℝ) :
    ∑ a, P a * kl (W a) R = info W P + kl (out W P) R := by
  have h1 : ∀ a, kl (W a) R =
      kl (W a) (out W P) + ∑ b, W a b * (log (out W P b) - log (R b)) := fun a => by
    simp only [kl, ← sum_add_distrib]
    exact sum_congr rfl fun b _ => by ring
  simp only [h1, mul_add, sum_add_distrib, ← info_eq_sum_kl]
  congr 1
  simp only [kl, out, mul_sum, sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun b _ => sum_congr rfl fun a _ => by ring

/-- **Capacity certificate**: if every `D(W(a) ‖ R) ≤ C`, then `I(P; W) ≤ C` for all inputs. -/
theorem info_le_of_kl_le {W : α → β → ℝ} (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1)
    {P : α → ℝ} (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) {R : β → ℝ} (hR0 : ∀ b, 0 < R b)
    (hR1 : ∑ b, R b = 1) {C : ℝ} (hC : ∀ a, kl (W a) R ≤ C) : info W P ≤ C := by
  have hout0 : ∀ b, 0 ≤ out W P b := fun b => sum_nonneg fun a _ => mul_nonneg (hP0 a) (hW0 a b)
  have hout1 : ∑ b, out W P b = 1 := by
    simp only [out]; rw [sum_comm]; simp only [← mul_sum, hW1, mul_one, hP1]
  have hkl : 0 ≤ kl (out W P) R :=
    kl_nonneg hout0 hout1 (fun b => (hR0 b).le) hR1.le fun b _ => hR0 b
  have hg := golden W P R
  have : ∑ a, P a * kl (W a) R ≤ ∑ a, P a * C :=
    sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hC a) (hP0 a)
  rw [← sum_mul, hP1, one_mul] at this
  linarith

/-- **Capacity attained**: if `R = PW` and every `D(W(a) ‖ R) = C`, then `I(P; W) = C`. -/
theorem info_eq_of_kl_eq {W : α → β → ℝ} {P : α → ℝ} (hP1 : ∑ a, P a = 1) {C : ℝ}
    (hC : ∀ a, kl (W a) (out W P) = C) : info W P = C := by
  rw [info_eq_sum_kl]
  simp only [hC, ← sum_mul, hP1, one_mul]

end Golden

section ZChannel

/-- The Z-channel with crossover `p` on the input `1`. -/
def zChannel (p : ℝ) : Bool → Bool → ℝ
  | false, false => 1
  | false, true => 0
  | true, false => p
  | true, true => 1 - p

/-- `t = (1 - p) p ^ (p / (1 - p))`. -/
noncomputable def zT (p : ℝ) : ℝ := (1 - p) * p ^ (p / (1 - p))

/-- The optimal output distribution. -/
noncomputable def zOut (p : ℝ) : Bool → ℝ :=
  fun b => if b then zT p / (1 + zT p) else 1 / (1 + zT p)

theorem zT_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) : 0 < zT p :=
  mul_pos (by linarith) (rpow_pos_of_pos hp0 _)

theorem kl_zChannel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (a : Bool) :
    kl (zChannel p a) (zOut p) = log (1 + zT p) := by
  have ht := zT_pos hp0 hp1
  have h1t : 0 < 1 + zT p := by linarith
  have hlogT : log (zT p) = log (1 - p) + p / (1 - p) * log p := by
    rw [zT, log_mul (by linarith) (rpow_pos_of_pos hp0 _).ne', log_rpow hp0]
  cases a
  · simp only [kl, Fintype.sum_bool, zChannel, zOut, ↓reduceIte, Bool.false_eq_true, log_one,
      zero_mul, one_mul, log_div one_ne_zero h1t.ne', zero_sub, sub_neg_eq_add,
      zero_add]
  · simp only [kl, Fintype.sum_bool, zChannel, zOut, ↓reduceIte, Bool.false_eq_true,
      log_div ht.ne' h1t.ne', log_div one_ne_zero h1t.ne', log_one, hlogT]
    have : (1 - p) * (p / (1 - p) * log p) = p * log p := by
      field_simp
    have e : (1 - p)⁻¹ * (1 - p) = 1 := inv_mul_cancel₀ (by linarith)
    linear_combination this + (-2 * p * log p) * e

/-- **Z-channel converse**: every input has `I(P; Z) ≤ log (1 + (1 - p) p ^ (p / (1 - p)))`. -/
theorem zChannel_info_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {P : Bool → ℝ}
    (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) :
    info (zChannel p) P ≤ log (1 + (1 - p) * p ^ (p / (1 - p))) := by
  have ht := zT_pos hp0 hp1
  refine info_le_of_kl_le (fun a b => ?_) (fun a => ?_) hP0 hP1 (fun b => ?_) ?_
    fun a => (kl_zChannel hp0 hp1 a).le
  · cases a <;> cases b <;> simp [zChannel] <;> linarith
  · cases a <;> simp [zChannel]
  · cases b <;> simp only [zOut, Bool.false_eq_true, ↓reduceIte] <;> positivity
  · simp only [zOut, Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    field_simp
    ring

/-- The capacity-achieving input: `P(1) = s / (1 + (1 - p) s)`. -/
noncomputable def zIn (p : ℝ) : Bool → ℝ :=
  fun a => if a then p ^ (p / (1 - p)) / (1 + zT p) else 1 - p ^ (p / (1 - p)) / (1 + zT p)

/-- **Capacity of the Z-channel**: the input `zIn p` attains
`I = log (1 + (1 - p) p ^ (p / (1 - p)))`. -/
theorem zChannel_capacity {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    info (zChannel p) (zIn p) = log (1 + (1 - p) * p ^ (p / (1 - p))) := by
  have ht := zT_pos hp0 hp1
  have hout : out (zChannel p) (zIn p) = zOut p := by
    funext b
    have h1t : (1 + zT p) ≠ 0 := by linarith
    cases b <;> simp only [out, Fintype.sum_bool, zChannel, zIn, zOut, ↓reduceIte,
      Bool.false_eq_true, zT] <;> field_simp <;> ring
  refine info_eq_of_kl_eq (by simp [zIn]) fun a => ?_
  rw [hout, kl_zChannel hp0 hp1, zT]

end ZChannel

end DiscreteEntropy
