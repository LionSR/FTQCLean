/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.DataProcessing

/-!
# Channel capacity

This file packages the channel coding theorem as statements about rates (in nats).

* **Achievability** (`DiscreteEntropy.achievable`): if `0 ≤ R < I(P; W)`, then for every
  `η > 0` and all large `n` there is a code of length `n` with `⌊e^{n R}⌋` messages and error
  probability at most `η`.
* **Converse** (`DiscreteEntropy.err_ge_of_rate`): if `I(P; W) ≤ C` for every input `P`, a code
  with `|M| ≥ e^{n R} ≥ 2` has error probability at least `1 - (n C + log 2) / (n R)`.

So the capacity is `max_P I(P; W)`. We compute it for two channels:

* the binary symmetric channel: `C = log 2 - h(ε)`, attained by the uniform input
  (`DiscreteEntropy.info_bsc_uniform`);
* the binary erasure channel: `I(P; W) = (1 - ε) H(P)`, so `C = (1 - ε) log 2`
  (`DiscreteEntropy.info_bec`).

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948).
* P. Elias, *Coding for noisy channels*, IRE Convention Record (1955).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.1 and §7.7.
-/

open Finset Real

namespace DiscreteEntropy

section Rates

variable {α β : Type*} [Fintype α] [Fintype β] {W : α → β → ℝ} {P : α → ℝ}

theorem varDens_nonneg (hW0 : ∀ a b, 0 ≤ W a b) (hP0 : ∀ a, 0 ≤ P a) :
    0 ≤ varDens W P :=
  sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (hP0 _) (hW0 _ _)) (sq_nonneg _)

/-- **Achievability.** Every rate `R` with `0 ≤ R < I(P; W)` is achievable. -/
theorem achievable (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) (hP0 : ∀ a, 0 ≤ P a)
    (hP1 : ∑ a, P a = 1) {R : ℝ} (hR0 : 0 ≤ R) (hR : R < info W P) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin ⌊exp (n * R)⌋₊ → Fin n → α,
      ∃ g : (Fin n → β) → Fin ⌊exp (n * R)⌋₊, err (joint W f) g ≤ η := by
  set δ := (info W P - R) / 2 with hδdef
  have hδ : 0 < δ := by rw [hδdef]; linarith
  set V := varDens W P
  have hV : 0 ≤ V := varDens_nonneg hW0 hP0
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * V / (η * δ ^ 2) + 2 / (η * δ))
  refine ⟨N, fun n hn => ?_⟩
  have hnN : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by
    have : 0 < 2 * V / (η * δ ^ 2) + 2 / (η * δ) := by
      have : 0 < 2 / (η * δ) := by positivity
      have : 0 ≤ 2 * V / (η * δ ^ 2) := by positivity
      linarith
    linarith
  have hnpos : 0 < n := by exact_mod_cast hn0
  have hfloor : 1 ≤ ⌊exp (n * R)⌋₊ := by
    rw [Nat.one_le_floor_iff]
    exact one_le_exp (mul_nonneg hn0.le hR0)
  have : Nonempty (Fin ⌊exp (n * R)⌋₊) := ⟨⟨0, hfloor⟩⟩
  have hM : ((Fintype.card (Fin ⌊exp (n * R)⌋₊) : ℕ) : ℝ) ≤
      exp ((Fintype.card (Fin n) : ℝ) * (info W P - 2 * δ)) := by
    rw [Fintype.card_fin, Fintype.card_fin]
    have : info W P - 2 * δ = R := by rw [hδdef]; ring
    rw [this]
    exact Nat.floor_le (exp_pos _).le
  obtain ⟨f, g, hfg⟩ := exists_code (ι := Fin n) hW0 hW1 hP0 hP1 hδ
    (by rw [Fintype.card_fin]; exact hnpos) hM
  refine ⟨f, g, hfg.trans ?_⟩
  rw [Fintype.card_fin]
  -- both terms are at most `η / 2`
  have h1 : V / (n * δ ^ 2) ≤ η / 2 := by
    rw [div_le_iff₀ (by positivity)]
    have : 2 * V / (η * δ ^ 2) ≤ n := by
      have : 0 ≤ 2 / (η * δ) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    nlinarith
  have h2 : exp (-(n * δ)) ≤ η / 2 := by
    have hx : 0 < n * δ := mul_pos hn0 hδ
    have he : n * δ < exp (n * δ) := by linarith [add_one_le_exp (n * δ)]
    have : 2 / (η * δ) ≤ n := by
      have : 0 ≤ 2 * V / (η * δ ^ 2) := by positivity
      linarith
    rw [div_le_iff₀ (by positivity)] at this
    rw [exp_neg, inv_le_comm₀ (exp_pos _) (by positivity)]
    calc (η / 2)⁻¹ = 2 / η := by rw [inv_div]
      _ ≤ n * δ := by rw [div_le_iff₀ hη]; nlinarith
      _ ≤ exp (n * δ) := he.le
  linarith

/-- **Converse.** If every input has `I(P; W) ≤ C`, a code with `|M| ≥ e^{n R} ≥ 2` has error
probability at least `1 - (n C + log 2) / (n R)`. -/
theorem err_ge_of_rate (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {C : ℝ}
    (hC : ∀ ρ : α → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a, ρ a = 1 → info W ρ ≤ C) {M ι : Type*}
    [Fintype M] [DecidableEq M] [Fintype ι] [DecidableEq ι] (f : M → ι → α)
    (g : (ι → β) → M) {R : ℝ} (hR : 0 < R) (hM2 : 2 ≤ Fintype.card M)
    (hM : exp (Fintype.card ι * R) ≤ Fintype.card M) (hn : 0 < Fintype.card ι) :
    1 - (Fintype.card ι * C + log 2) / (Fintype.card ι * R) ≤ err (joint W f) g := by
  classical
  have h := weak_converse hW0 hW1 hC f g hM2
  have hn0 : (0 : ℝ) < Fintype.card ι := by exact_mod_cast hn
  have : Nonempty M := Fintype.card_pos_iff.1 (by omega)
  have hp0 := joint_nonneg hW0 f
  have hp1 := sum_joint hW1 f
  have hPe1 : err (joint W f) g ≤ 1 := by
    rw [err, ← hp1]
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ => hp0 x
  have hlog : Fintype.card ι * R ≤ log (Fintype.card M) := by
    have := log_le_log (exp_pos _) hM
    rwa [log_exp] at this
  have hkey : (1 - err (joint W f) g) * (Fintype.card ι * R) ≤ Fintype.card ι * C + log 2 :=
    (mul_le_mul_of_nonneg_left hlog (by linarith)).trans h
  have hnR : 0 < Fintype.card ι * R := mul_pos hn0 hR
  have : 1 - err (joint W f) g ≤ (Fintype.card ι * C + log 2) / (Fintype.card ι * R) := by
    rw [le_div_iff₀ hnR]
    exact hkey
  linarith

end Rates

section Binary

/-- The binary symmetric channel has `I = log 2 - h(ε)` at the uniform input. -/
theorem info_bsc_uniform (ε : ℝ) : info (bsc ε) (fun _ => 1 / 2) = log 2 - binEntropy ε := by
  have hout : out (bsc ε) (fun _ => (1 : ℝ) / 2) = fun _ => 1 / 2 := by
    funext b
    rw [out, Fintype.sum_bool]
    cases b <;> simp [bsc] <;> ring
  rw [info, hout]
  simp only [H_bsc]
  simp only [H, Fintype.sum_bool, negMulLog, one_div, log_inv]
  ring

/-- **Capacity of the binary symmetric channel, achievability.** Every rate below
`log 2 - h(ε)` is achievable. -/
theorem bsc_achievable {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < log 2 - binEntropy ε) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin ⌊exp (n * R)⌋₊ → Fin n → Bool,
      ∃ g : (Fin n → Bool) → Fin ⌊exp (n * R)⌋₊, err (joint (bsc ε) f) g ≤ η :=
  achievable (P := fun _ => 1 / 2) (fun a b => by unfold bsc; split_ifs <;> linarith)
    (fun a => by cases a <;> simp [bsc]) (fun _ => by norm_num)
    (by simp) hR0 (by rw [info_bsc_uniform]; exact hR) hη

/-- The binary erasure channel: the input is erased (`none`) with probability `ε`. -/
def bec (ε : ℝ) (a : Bool) : Option Bool → ℝ
  | none => ε
  | some b => if a = b then 1 - ε else 0

theorem H_bec (ε : ℝ) (a : Bool) : H (bec ε a) = binEntropy ε := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub, H, Fintype.sum_option, Fintype.sum_bool]
  cases a <;> simp [bec]

/-- The binary erasure channel has `I(ρ; W) = (1 - ε) H(ρ)`. -/
theorem info_bec (ε : ℝ) {ρ : Bool → ℝ} (hρ1 : ∑ a, ρ a = 1) :
    info (bec ε) ρ = (1 - ε) * H ρ := by
  have h1 : out (bec ε) ρ none = ε := by
    simp only [out, bec, ← sum_mul, hρ1, one_mul]
  have h2 : ∀ b, out (bec ε) ρ (some b) = (1 - ε) * ρ b := by
    intro b
    cases b <;> simp [out, bec, mul_comm]
  rw [info]
  simp only [H_bec, ← sum_mul, hρ1, one_mul]
  rw [H, Fintype.sum_option, h1]
  simp only [h2, negMulLog_mul]
  rw [sum_add_distrib, ← sum_mul, hρ1, ← mul_sum, binEntropy_eq_negMulLog_add_negMulLog_one_sub, H]
  ring

theorem bec_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (a : Bool) (b : Option Bool) :
    0 ≤ bec ε a b := by
  cases b with
  | none => exact h0
  | some b =>
    simp only [bec]
    split_ifs <;> linarith

theorem sum_bec (ε : ℝ) (a : Bool) : ∑ b, bec ε a b = 1 := by
  rw [Fintype.sum_option, Fintype.sum_bool]
  cases a <;> simp [bec]

/-- Every input of the binary erasure channel has `I ≤ (1 - ε) log 2`. -/
theorem info_bec_le {ε : ℝ} (h1 : ε ≤ 1) {ρ : Bool → ℝ} (hρ0 : ∀ a, 0 ≤ ρ a)
    (hρ1 : ∑ a, ρ a = 1) : info (bec ε) ρ ≤ (1 - ε) * log 2 := by
  rw [info_bec ε hρ1]
  have := H_le_log_card hρ0 hρ1
  rw [Fintype.card_bool, Nat.cast_ofNat] at this
  exact mul_le_mul_of_nonneg_left this (by linarith)

/-- **Weak converse for the binary erasure channel.** -/
theorem weak_converse_bec {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {M ι : Type*} [Fintype M]
    [DecidableEq M] [Fintype ι] [DecidableEq ι] (f : M → ι → Bool) (g : (ι → Option Bool) → M)
    (hM : 2 ≤ Fintype.card M) :
    (1 - err (joint (bec ε) f) g) * log (Fintype.card M) ≤
      Fintype.card ι * ((1 - ε) * log 2) + log 2 :=
  weak_converse (bec_nonneg h0 h1) (sum_bec ε) (fun _ hρ0 hρ1 => info_bec_le h1 hρ0 hρ1) f g hM

/-- **Capacity of the binary erasure channel, achievability.** Every rate below
`(1 - ε) log 2` is achievable. -/
theorem bec_achievable {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {R : ℝ} (hR0 : 0 ≤ R)
    (hR : R < (1 - ε) * log 2) {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, ∀ n ≥ N, ∃ f : Fin ⌊exp (n * R)⌋₊ → Fin n → Bool,
      ∃ g : (Fin n → Option Bool) → Fin ⌊exp (n * R)⌋₊, err (joint (bec ε) f) g ≤ η := by
  have hu : ∑ a : Bool, (fun _ => (1 : ℝ) / 2) a = 1 := by simp
  refine achievable (bec_nonneg h0 h1) (sum_bec ε) (fun _ => by norm_num) hu hR0 ?_ hη
  rw [info_bec ε hu]
  have : H (fun _ : Bool => (1 : ℝ) / 2) = log 2 := by
    simp only [H, Fintype.sum_bool, negMulLog, one_div, log_inv]
    ring
  rw [this]
  exact hR

end Binary

end DiscreteEntropy
