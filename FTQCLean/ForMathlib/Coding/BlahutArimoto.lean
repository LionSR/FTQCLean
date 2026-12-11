/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.DataProcessing

/-!
# The Blahut–Arimoto algorithm

For a channel `W : α → β → ℝ` and a strictly positive input distribution `p`, one
Blahut–Arimoto step reweights each input letter by `c_p(a) = exp D(W(a, ·) ‖ p W)`:
`p'(a) = p(a) c_p(a) / Z_p` with `Z_p = ∑ₐ p(a) c_p(a)`.

**Theorem** (`BlahutArimoto.info_sub_le`, Arimoto 1972). Let `p_T` be the `T`-th iterate from a
strictly positive `p₀`. For every input distribution `q` and `T ≥ 1`,
`I(q; W) - I(p_T; W) ≤ D(q ‖ p₀) / T`. Hence `I(p_T; W) → C(W)` at rate `O(1/T)`. From the
uniform start the gap is at most `log |α| / T` (`BlahutArimoto.info_sub_le_uniform`).

**Proof.**
* *Average-divergence identity* (`sum_kl_sub`): `∑ₐ q(a) D(W_a ‖ r) = I(q; W) + D(q W ‖ r)`.
  This is pure algebra.
* *Three-point inequality*: `D(q ‖ p) - D(q ‖ p') = ∑ₐ q(a) D(W_a ‖ p W) - log Z_p`, which is
  `≥ I(q; W) - log Z_p` by Gibbs' inequality.
* *Sandwich*: `I(p; W) ≤ log Z_p ≤ I(p'; W)`. The left inequality is Jensen for `log`. For
  the right, `I(p') = log Z_p + D(p' ‖ p) - D(p' W ‖ p W)`, and data processing gives the bound.
* Telescoping the three-point inequality over `t < T`, and using that `I(p_t)` is
  nondecreasing, gives `T (I(q) - I(p_T)) ≤ D(q ‖ p₀) - D(q ‖ p_T) ≤ D(q ‖ p₀)`.

The identity also gives an a-posteriori certificate: for every strictly positive `p`,
`C(W) ≤ maxₐ D(W_a ‖ p W)` (`BlahutArimoto.info_le_of_kl_le`).

## References

* S. Arimoto, *An algorithm for computing the capacity of arbitrary discrete memoryless
  channels*, IEEE Trans. Inform. Theory 18 (1972).
* R. Blahut, *Computation of channel capacity and rate-distortion functions*, IEEE Trans.
  Inform. Theory 18 (1972).
* I. Csiszár and G. Tusnády, *Information geometry and alternating minimization procedures*,
  Statistics and Decisions, Suppl. 1 (1984).
-/

open Finset Real DiscreteEntropy

namespace BlahutArimoto

variable {α β : Type*} [Fintype α] [Fintype β] {W : α → β → ℝ}

omit [Fintype β] in
theorem out_nonneg (hW0 : ∀ a b, 0 ≤ W a b) {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) (b : β) :
    0 ≤ out W q b :=
  sum_nonneg fun a _ => mul_nonneg (hq0 a) (hW0 a b)

theorem sum_out (hW1 : ∀ a, ∑ b, W a b = 1) {q : α → ℝ} (hq1 : ∑ a, q a = 1) :
    ∑ b, out W q b = 1 := by
  simp only [out]
  rw [sum_comm]
  simp only [← mul_sum, hW1, mul_one, hq1]

omit [Fintype β] in
theorem out_pos (hW0 : ∀ a b, 0 ≤ W a b) {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) {a : α} {b : β}
    (hqa : 0 < q a) (hW : 0 < W a b) : 0 < out W q b :=
  lt_of_lt_of_le (mul_pos hqa hW)
    (single_le_sum (f := fun a' => q a' * W a' b) (fun a' _ => mul_nonneg (hq0 a') (hW0 a' b))
      (mem_univ a))

/-- **Average-divergence identity**:
`∑ₐ q(a) D(W_a ‖ r) - ∑ₐ q(a) D(W_a ‖ q W) = D(q W ‖ r)`. -/
theorem sum_kl_sub (W : α → β → ℝ) (q : α → ℝ) (r : β → ℝ) :
    ∑ a, q a * kl (W a) r - ∑ a, q a * kl (W a) (out W q) = kl (out W q) r := by
  simp only [kl, mul_sum, ← sum_sub_distrib]
  rw [sum_comm]
  refine sum_congr rfl fun b _ => ?_
  rw [out, sum_mul]
  exact sum_congr rfl fun a _ => by ring

/-- For every input distribution `q` and strictly positive `p`,
`I(q; W) ≤ ∑ₐ q(a) D(W_a ‖ p W)`. -/
theorem info_le_avg (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {q p : α → ℝ}
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) :
    info W q ≤ ∑ a, q a * kl (W a) (out W p) := by
  have h := sum_kl_sub W q (out W p)
  have hk : 0 ≤ kl (out W q) (out W p) := by
    refine kl_nonneg (out_nonneg hW0 hq0) (sum_out hW1 hq1)
      (out_nonneg hW0 fun a => (hp0 a).le) (sum_out hW1 hp1).le fun b hb => ?_
    obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ))
      (g := fun a => q a * W a b) (by simpa [out] using hb)
    have := pos_and_pos_of_mul (hq0 a) (hW0 a b) ha
    exact out_pos hW0 (fun a => (hp0 a).le) (hp0 a) this.2
  rw [info_eq_sum_kl]
  linarith

/-- **Capacity certificate**: if `D(W_a ‖ p W) ≤ M` for every input letter, then
`I(q; W) ≤ M` for every input distribution `q`; so `C(W) ≤ maxₐ D(W_a ‖ p W)`. -/
theorem info_le_of_kl_le (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {q p : α → ℝ}
    (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1)
    {M : ℝ} (hM : ∀ a, kl (W a) (out W p) ≤ M) : info W q ≤ M := by
  refine (info_le_avg hW0 hW1 hq0 hq1 hp0 hp1).trans ?_
  calc ∑ a, q a * kl (W a) (out W p) ≤ ∑ a, q a * M :=
        sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (hM a) (hq0 a)
    _ = M := by rw [← sum_mul, hq1, one_mul]

variable (W)

/-- The Blahut–Arimoto weight `c_p(a) = exp D(W_a ‖ p W)`. -/
noncomputable def weight (p : α → ℝ) (a : α) : ℝ := exp (kl (W a) (out W p))

/-- The normalizer `Z_p = ∑ₐ p(a) c_p(a)`. -/
noncomputable def norm (p : α → ℝ) : ℝ := ∑ a, p a * weight W p a

/-- One Blahut–Arimoto step. -/
noncomputable def step (p : α → ℝ) (a : α) : ℝ := p a * weight W p a / norm W p

/-- The `t`-th Blahut–Arimoto iterate. -/
noncomputable def iter (p : α → ℝ) (t : ℕ) : α → ℝ := (step W)^[t] p

variable {W}

theorem norm_pos {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) : 0 < norm W p := by
  obtain ⟨a, -, ha⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := p)
    (by simp [hp1])
  exact lt_of_lt_of_le (mul_pos ha (exp_pos _))
    (single_le_sum (f := fun a' => p a' * weight W p a')
      (fun a' _ => mul_nonneg (hp0 a').le (exp_pos _).le) (mem_univ a))

theorem step_pos {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (a : α) :
    0 < step W p a :=
  div_pos (mul_pos (hp0 a) (exp_pos _)) (norm_pos hp0 hp1)

theorem sum_step {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) :
    ∑ a, step W p a = 1 := by
  simp only [step, ← sum_div]
  exact div_self (norm_pos hp0 hp1).ne'

theorem log_step {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (a : α) :
    log (step W p a) = log (p a) + kl (W a) (out W p) - log (norm W p) := by
  rw [step, weight, log_div (mul_pos (hp0 a) (exp_pos _)).ne' (norm_pos hp0 hp1).ne',
    log_mul (hp0 a).ne' (exp_pos _).ne', log_exp]

/-- **Three-point identity**:
`D(q ‖ p) - D(q ‖ p') = ∑ₐ q(a) D(W_a ‖ p W) - log Z_p`. -/
theorem kl_sub_kl_step {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) {q : α → ℝ}
    (hq1 : ∑ a, q a = 1) :
    kl q p - kl q (step W p) = ∑ a, q a * kl (W a) (out W p) - log (norm W p) := by
  have : ∑ a, q a * kl (W a) (out W p) - log (norm W p) =
      ∑ a, q a * (kl (W a) (out W p) - log (norm W p)) := by
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hq1, one_mul]
  rw [this, kl, kl, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [log_step hp0 hp1]
  ring

/-- **Lower sandwich** (Jensen): `I(p; W) ≤ log Z_p`. -/
theorem info_le_log_norm {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) :
    info W p ≤ log (norm W p) := by
  have hZ := norm_pos (W := W) hp0 hp1
  rw [info_eq_sum_kl]
  have h : ∀ a, p a * (kl (W a) (out W p) - log (norm W p)) ≤
      p a * (weight W p a / norm W p - 1) := by
    intro a
    refine mul_le_mul_of_nonneg_left ?_ (hp0 a).le
    have := log_le_sub_one_of_pos (div_pos (exp_pos (kl (W a) (out W p))) hZ)
    rwa [log_div (exp_pos _).ne' hZ.ne', log_exp] at this
  have hs := sum_le_sum fun a (_ : a ∈ univ) => h a
  have hr : ∑ a, p a * (weight W p a / norm W p - 1) = 0 := by
    simp only [mul_sub, mul_one, sum_sub_distrib, hp1, ← mul_div_assoc, ← sum_div]
    rw [← norm, div_self hZ.ne', sub_self]
  rw [hr] at hs
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, hp1, one_mul] at hs
  linarith

/-- **Upper sandwich** (data processing): `log Z_p ≤ I(p'; W)`. -/
theorem log_norm_le_info_step (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1)
    {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) :
    log (norm W p) ≤ info W (step W p) := by
  have hpos := step_pos (W := W) hp0 hp1
  have h1 := sum_kl_sub W (step W p) (out W p)
  have h2 := kl_sub_kl_step (W := W) hp0 hp1 (sum_step (W := W) hp0 hp1)
  have h3 : kl (step W p) (step W p) = 0 := by simp [kl]
  have h4 : kl (out W (step W p)) (out W p) ≤ kl (step W p) p :=
    kl_push_le hW0 hW1 (fun a => (hpos a).le) (fun a => (hp0 a).le) fun a _ => hp0 a
  rw [info_eq_sum_kl]
  linarith

/-- **Three-point inequality**: `I(q; W) - log Z_p ≤ D(q ‖ p) - D(q ‖ p')`. -/
theorem info_sub_log_norm_le (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1)
    {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) :
    info W q - log (norm W p) ≤ kl q p - kl q (step W p) := by
  rw [kl_sub_kl_step hp0 hp1 hq1]
  linarith [info_le_avg hW0 hW1 hq0 hq1 hp0 hp1]

theorem iter_pos {p : α → ℝ} (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) (t : ℕ) :
    (∀ a, 0 < iter W p t a) ∧ ∑ a, iter W p t a = 1 := by
  induction t with
  | zero => exact ⟨hp0, hp1⟩
  | succ t ih =>
    simp only [iter, Function.iterate_succ_apply'] at ih ⊢
    exact ⟨step_pos ih.1 ih.2, sum_step ih.1 ih.2⟩

theorem iter_succ (p : α → ℝ) (t : ℕ) : iter W p (t + 1) = step W (iter W p t) := by
  simp only [iter, Function.iterate_succ_apply']

/-- The mutual information of the iterates is nondecreasing. -/
theorem info_iter_mono (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {p : α → ℝ}
    (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) : Monotone fun t => info W (iter W p t) := by
  refine monotone_nat_of_le_succ fun t => ?_
  have h := iter_pos (W := W) hp0 hp1 t
  simp only [iter_succ]
  exact (info_le_log_norm h.1 h.2).trans (log_norm_le_info_step hW0 hW1 h.1 h.2)

/-- **Arimoto's convergence theorem**: for every input distribution `q` and `T ≥ 1`,
`I(q; W) - I(p_T; W) ≤ D(q ‖ p₀) / T`. -/
theorem info_sub_le (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {p : α → ℝ}
    (hp0 : ∀ a, 0 < p a) (hp1 : ∑ a, p a = 1) {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a)
    (hq1 : ∑ a, q a = 1) {T : ℕ} (hT : 0 < T) :
    info W q - info W (iter W p T) ≤ kl q p / T := by
  have htel : ∀ n, ∑ t ∈ range n, (info W q - info W (iter W p (t + 1))) ≤
      kl q p - kl q (iter W p n) := by
    intro n
    induction n with
    | zero => simp [iter]
    | succ n ih =>
      have h := iter_pos (W := W) hp0 hp1 n
      have h3 := info_sub_log_norm_le hW0 hW1 h.1 h.2 hq0 hq1
      have h4 := log_norm_le_info_step hW0 hW1 h.1 h.2
      rw [sum_range_succ, iter_succ]
      linarith
  have hT' := htel T
  have hkl : 0 ≤ kl q (iter W p T) := by
    have h := iter_pos (W := W) hp0 hp1 T
    exact kl_nonneg hq0 hq1 (fun a => (h.1 a).le) h.2.le fun a _ => h.1 a
  have hmono : ∑ t ∈ range T, (info W q - info W (iter W p T)) ≤
      ∑ t ∈ range T, (info W q - info W (iter W p (t + 1))) := by
    refine sum_le_sum fun t ht => ?_
    have := info_iter_mono hW0 hW1 hp0 hp1 (Nat.succ_le_of_lt (mem_range.1 ht))
    simp only at this
    linarith
  rw [sum_const, card_range, nsmul_eq_mul] at hmono
  rw [le_div_iff₀ (by exact_mod_cast hT)]
  linarith

/-- The uniform input distribution. -/
noncomputable def unif (α : Type*) [Fintype α] (_ : α) : ℝ := 1 / Fintype.card α

theorem kl_unif_le {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) :
    kl q (unif α) ≤ log (Fintype.card α) := by
  have hle : ∀ a, q a ≤ 1 := fun a => hq1 ▸
    single_le_sum (f := q) (fun a _ => hq0 a) (mem_univ a)
  have h : kl q (unif α) = ∑ a, q a * log (q a) + log (Fintype.card α) := by
    simp only [kl, unif, one_div, log_inv, sub_neg_eq_add, mul_add, sum_add_distrib, ← sum_mul,
      hq1, one_mul]
  rw [h]
  linarith [sum_nonpos fun a (_ : a ∈ univ) => mul_log_nonpos (hq0 a) (hle a)]

/-- **Convergence from the uniform start**: `I(q; W) - I(p_T; W) ≤ log |α| / T`. -/
theorem info_sub_le_uniform [Nonempty α] (hW0 : ∀ a b, 0 ≤ W a b)
    (hW1 : ∀ a, ∑ b, W a b = 1) {q : α → ℝ} (hq0 : ∀ a, 0 ≤ q a) (hq1 : ∑ a, q a = 1) {T : ℕ}
    (hT : 0 < T) : info W q - info W (iter W (unif α) T) ≤ log (Fintype.card α) / T := by
  have hc : (0 : ℝ) < Fintype.card α := by exact_mod_cast Fintype.card_pos
  have hu0 : ∀ a, 0 < unif α a := fun _ => by simp only [unif]; positivity
  have hu1 : ∑ a, unif α a = 1 := by
    simp only [unif, sum_const, card_univ, nsmul_eq_mul]
    field_simp
  refine (info_sub_le hW0 hW1 hu0 hu1 hq0 hq1 hT).trans ?_
  exact div_le_div_of_nonneg_right (kl_unif_le hq0 hq1) (by positivity)

end BlahutArimoto
