/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.BoundedDifferences
import FTQCLean.ForMathlib.Coding.DataProcessing

/-!
# The PAC-Bayes bound

A finite hypothesis class `H` carries a *prior* `P`, fixed before seeing data. After seeing an
i.i.d. sample `S ~ r^m`, the learner may output any *posterior* distribution `Q` on `H`.
Losses lie in `[0, 1]`.

**Theorem** (`PACBayes.pac_bayes`, McAllester 1999; Catoni 2007). For `λ > 0` and `δ ∈ (0, 1]`,
with probability at least `1 - δ` over the sample, *simultaneously for all posteriors `Q`*,
`λ (E_Q[R] - E_Q[R̂_S]) ≤ KL(Q ‖ P) + λ²/(2m) + log(1/δ)`.
The complexity of a posterior is measured by its divergence from the prior, not by the size or
VC dimension of `H`.

**Proof.**
* *Donsker–Varadhan* (`PACBayes.donsker_varadhan`): `E_Q[φ] ≤ KL(Q ‖ P) + log E_P[e^φ]`,
  which is Gibbs' inequality for `Q` against the Gibbs distribution `∝ P e^φ`.
* *Hoeffding*: for each `h`, `R̂_S(h)` has bounded differences `1/m`, so
  `E_S[e^{λ(R(h) - R̂_S(h))}] ≤ e^{λ²/(2m)}` (`BoundedDifferences.mgf_le`). Swapping the order
  of expectation gives `E_S E_P[e^{λ(R - R̂_S)}] ≤ e^{λ²/(2m)}`.
* *Markov*: outside an event of probability `≤ δ`, `E_P[e^{λ(R - R̂_S)}] ≤ e^{λ²/(2m)}/δ`. Apply
  Donsker–Varadhan with `φ = λ(R - R̂_S)`.

## References

* D. McAllester, *PAC-Bayesian model averaging*, COLT (1999).
* O. Catoni, *PAC-Bayesian supervised classification*, IMS Lecture Notes 56 (2007).
* P. Alquier, *User-friendly introduction to PAC-Bayes bounds*, Found. Trends Mach. Learn.
  (2024), Theorem 2.1.
-/

open Finset Real DiscreteEntropy

namespace PACBayes

variable {H : Type*} [Fintype H]

/-- **The Donsker–Varadhan inequality**: `E_Q[φ] ≤ KL(Q ‖ P) + log E_P[e^φ]`. -/
theorem donsker_varadhan {Q P : H → ℝ} (hQ0 : ∀ h, 0 ≤ Q h) (hQ1 : ∑ h, Q h = 1)
    (hP0 : ∀ h, 0 < P h) (φ : H → ℝ) :
    ∑ h, Q h * φ h ≤ kl Q P + log (∑ h, P h * exp (φ h)) := by
  have hZ : 0 < ∑ h, P h * exp (φ h) := by
    obtain ⟨h, -, hh⟩ := exists_lt_of_sum_lt (s := univ) (f := fun _ => (0 : ℝ)) (g := Q)
      (by simp [hQ1])
    exact lt_of_lt_of_le (mul_pos (hP0 h) (exp_pos _))
      (single_le_sum (f := fun h => P h * exp (φ h))
        (fun h _ => (mul_pos (hP0 h) (exp_pos _)).le) (mem_univ h))
  set Z := ∑ h, P h * exp (φ h)
  set G : H → ℝ := fun h => P h * exp (φ h) / Z
  have hG0 : ∀ h, 0 < G h := fun h => div_pos (mul_pos (hP0 h) (exp_pos _)) hZ
  have hG1 : ∑ h, G h = 1 := by simp only [G, ← sum_div]; exact div_self hZ.ne'
  have hkl := kl_nonneg hQ0 hQ1 (fun h => (hG0 h).le) hG1.le fun h _ => hG0 h
  have hlog : ∀ h, log (G h) = log (P h) + φ h - log Z := fun h => by
    simp only [G]
    rw [log_div (mul_pos (hP0 h) (exp_pos _)).ne' hZ.ne', log_mul (hP0 h).ne' (exp_pos _).ne',
      log_exp]
  have : kl Q G = kl Q P - ∑ h, Q h * φ h + (∑ h, Q h) * log Z := by
    simp only [kl, hlog, sum_mul, ← sum_sub_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun h _ => by ring
  rw [hQ1, one_mul] at this
  linarith

variable {α : Type*} [Fintype α] {r : α → ℝ} {m : ℕ}

/-- The true risk. -/
noncomputable def risk (r : α → ℝ) (ℓ : H → α → ℝ) (h : H) : ℝ := ∑ a, r a * ℓ h a

/-- The empirical risk on the sample `x`. -/
noncomputable def empRisk (ℓ : H → α → ℝ) (x : Fin m → α) (h : H) : ℝ := (∑ i, ℓ h (x i)) / m

omit [Fintype H] in
/-- **Hoeffding's bound for one hypothesis**: `E_S[e^{λ(R(h) - R̂_S(h))}] ≤ e^{λ²/(2m)}`. -/
theorem mgf_risk_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (hm : 0 < m) {ℓ : H → α → ℝ}
    (hℓ : ∀ h a, 0 ≤ ℓ h a ∧ ℓ h a ≤ 1) (h : H) (l : ℝ) :
    ∑ x : Fin m → α, iid r x * exp (l * (risk r ℓ h - empRisk ℓ x h)) ≤
      exp (l ^ 2 / (2 * m)) := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  set f : (Fin m → α) → ℝ := fun x => -empRisk ℓ x h
  have hbd : BoundedDifferences.BD (fun _ : Fin m => 1 / (m : ℝ)) f := by
    intro x y i hxy
    simp only [f, empRisk]
    have hsplit : ∀ z : Fin m → α, ∑ j, ℓ h (z j) =
        ℓ h (z i) + ∑ j ∈ univ.erase i, ℓ h (z j) := fun z =>
      (add_sum_erase _ _ (mem_univ i)).symm
    rw [hsplit x, hsplit y, sum_congr rfl fun j hj => by rw [hxy j (ne_of_mem_erase hj)]]
    rw [show -((ℓ h (x i) + ∑ j ∈ univ.erase i, ℓ h (y j)) / m) -
        -((ℓ h (y i) + ∑ j ∈ univ.erase i, ℓ h (y j)) / m) = (ℓ h (y i) - ℓ h (x i)) / m by ring,
      abs_div, abs_of_pos (by positivity : (0 : ℝ) < m)]
    exact div_le_div_of_nonneg_right (abs_le.2 ⟨by linarith [hℓ h (x i), hℓ h (y i)],
      by linarith [hℓ h (x i), hℓ h (y i)]⟩) (by positivity)
  have hmean : ∑ y : Fin m → α, iid r y * f y = -risk r ℓ h := by
    simp only [f, empRisk, mul_neg, sum_neg_distrib, mul_div_assoc', ← sum_div, mul_sum]
    rw [sum_comm]
    simp only [sum_iid_mul_one hr1, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, risk]
    field_simp
  have h := BoundedDifferences.mgf_le hr0 hr1 m _ f hbd l
  rw [hmean] at h
  simp only [f, sub_neg_eq_add, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  refine (le_of_eq (sum_congr rfl fun x _ => by ring_nf)).trans (h.trans (le_of_eq ?_))
  congr 1
  field_simp

/-- **The PAC-Bayes theorem**: with probability at least `1 - δ` over the sample, every
posterior `Q` satisfies `λ (E_Q[R] - E_Q[R̂_S]) ≤ KL(Q ‖ P) + λ²/(2m) + log(1/δ)`. -/
theorem pac_bayes (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (hm : 0 < m) {ℓ : H → α → ℝ}
    (hℓ : ∀ h a, 0 ≤ ℓ h a ∧ ℓ h a ≤ 1) {P : H → ℝ} (hP0 : ∀ h, 0 < P h)
    (hP1 : ∑ h, P h = 1) (l : ℝ) {δ : ℝ} (hδ0 : 0 < δ) :
    haveI := Classical.decPred fun x : Fin m → α => ∃ Q : H → ℝ, (∀ h, 0 ≤ Q h) ∧
      ∑ h, Q h = 1 ∧ kl Q P + l ^ 2 / (2 * m) + log (1 / δ) <
        l * (∑ h, Q h * risk r ℓ h - ∑ h, Q h * empRisk ℓ x h)
    ∑ x : Fin m → α, iid r x * (if ∃ Q : H → ℝ, (∀ h, 0 ≤ Q h) ∧ ∑ h, Q h = 1 ∧
      kl Q P + l ^ 2 / (2 * m) + log (1 / δ) <
        l * (∑ h, Q h * risk r ℓ h - ∑ h, Q h * empRisk ℓ x h) then 1 else 0) ≤ δ := by
  classical
  set Φ : (Fin m → α) → ℝ := fun x => ∑ h, P h * exp (l * (risk r ℓ h - empRisk ℓ x h))
  have hΦ0 : ∀ x, 0 < Φ x := fun x => by
    obtain ⟨h⟩ : Nonempty H := by
      by_contra hc
      rw [not_nonempty_iff] at hc
      simp at hP1
    exact lt_of_lt_of_le (mul_pos (hP0 h) (exp_pos _))
      (single_le_sum (f := fun h => P h * exp (l * (risk r ℓ h - empRisk ℓ x h)))
        (fun h _ => (mul_pos (hP0 h) (exp_pos _)).le) (mem_univ h))
  set B := exp (l ^ 2 / (2 * m))
  -- `E_S[Φ] ≤ e^{λ²/(2m)}`
  have hEΦ : ∑ x : Fin m → α, iid r x * Φ x ≤ B := by
    calc ∑ x : Fin m → α, iid r x * Φ x
        = ∑ h, P h * ∑ x : Fin m → α, iid r x * exp (l * (risk r ℓ h - empRisk ℓ x h)) := by
          simp only [Φ, mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun h _ => sum_congr rfl fun x _ => by ring
      _ ≤ ∑ h, P h * B :=
          sum_le_sum fun h _ => mul_le_mul_of_nonneg_left
            (mgf_risk_le hr0 hr1 hm hℓ h l) (hP0 h).le
      _ = B := by rw [← sum_mul, hP1, one_mul]
  -- on the good event `Φ ≤ B/δ`, Donsker–Varadhan gives the bound for every posterior
  have hpt : ∀ x : Fin m → α,
      (if ∃ Q : H → ℝ, (∀ h, 0 ≤ Q h) ∧ ∑ h, Q h = 1 ∧
        kl Q P + l ^ 2 / (2 * m) + log (1 / δ) <
          l * (∑ h, Q h * risk r ℓ h - ∑ h, Q h * empRisk ℓ x h) then (1 : ℝ) else 0) ≤
        Φ x * δ / B := by
    intro x
    split_ifs with hx
    · obtain ⟨Q, hQ0, hQ1, hQ⟩ := hx
      have hdv := donsker_varadhan hQ0 hQ1 hP0 fun h => l * (risk r ℓ h - empRisk ℓ x h)
      have hlin : ∑ h, Q h * (l * (risk r ℓ h - empRisk ℓ x h)) =
          l * (∑ h, Q h * risk r ℓ h - ∑ h, Q h * empRisk ℓ x h) := by
        rw [mul_sub, mul_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun h _ => by ring
      rw [hlin] at hdv
      -- so `log Φ > λ²/(2m) + log(1/δ) = log (B/δ)`
      change _ ≤ kl Q P + log (Φ x) at hdv
      have hlog : log (B / δ) < log (Φ x) := by
        rw [log_div (exp_pos _).ne' hδ0.ne', log_exp]
        rw [one_div, log_inv] at hQ
        linarith
      have := (log_lt_log_iff (div_pos (exp_pos _) hδ0) (hΦ0 x)).1 hlog
      rw [le_div_iff₀ (exp_pos _), one_mul]
      rw [div_lt_iff₀ hδ0] at this
      linarith
    · exact div_nonneg (mul_nonneg (hΦ0 x).le hδ0.le) (exp_pos _).le
  calc ∑ x : Fin m → α, iid r x * (if ∃ Q : H → ℝ, (∀ h, 0 ≤ Q h) ∧ ∑ h, Q h = 1 ∧
        kl Q P + l ^ 2 / (2 * m) + log (1 / δ) <
          l * (∑ h, Q h * risk r ℓ h - ∑ h, Q h * empRisk ℓ x h) then 1 else 0)
      ≤ ∑ x : Fin m → α, iid r x * (Φ x * δ / B) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (iid_nonneg hr0 x)
    _ = (∑ x : Fin m → α, iid r x * Φ x) * δ / B := by
        rw [sum_mul, sum_div]
        exact sum_congr rfl fun x _ => by ring
    _ ≤ B * δ / B := by
        gcongr
    _ = δ := mul_div_cancel_left₀ δ (exp_pos _).ne'

end PACBayes
