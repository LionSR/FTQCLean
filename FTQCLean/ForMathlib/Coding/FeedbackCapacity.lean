/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelConverse

/-!
# Feedback does not increase the capacity of a memoryless channel

In a code *with feedback*, the encoder sees all previous channel outputs before choosing each
input letter. The `t`-th input is `f t m y`, where `m` is the message and `y` the received word.
The encoder may read only the outputs `y j` with `j < t` (`FeedbackCapacity.Causal`).

**Theorem** (`FeedbackCapacity.weak_converse_feedback`; Shannon 1956). If every input
distribution has `I(ρ; W) ≤ C`, then every feedback code with `|M| ≥ 2` messages and block
length `n` has error probability `Pₑ` satisfying `(1 - Pₑ) log |M| ≤ n C + log 2`.
This is exactly the bound without feedback (`DiscreteEntropy.weak_converse`), so the
capacity of a discrete memoryless channel is unchanged by feedback.

**Proof.** The only new ingredient is the *causal step* (`FeedbackCapacity.causal_step`): for a
causal input sequence, the conditional law of `yₜ` given the past is `W(xₜ, ·)`. It is proved by
peeling off the last coordinate. It gives
* `H(m, y) = log |M| + ∑ₜ ∑ₐ ρₜ(a) H(W a)`, where `ρₜ` is the law of the `t`-th input letter
  (memorylessness along the causal chain), and
* the `t`-th output letter has law `ρₜ W`.
Then the proof without feedback applies unchanged: subadditivity of entropy, the bound
`I(ρₜ; W) ≤ C`, and Fano's inequality.

## References

* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2 (1956).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, 2nd ed. (2006), §7.12.
-/

open Finset Real DiscreteEntropy

namespace FeedbackCapacity

variable {α β : Type*} [Fintype β] {W : α → β → ℝ}

/-- `e t y` depends only on the coordinates `y j` with `j < t`. -/
def Causal {n : ℕ} {γ : Type*} (e : Fin n → (Fin n → β) → γ) : Prop :=
  ∀ t y y', (∀ j, j < t → y j = y' j) → e t y = e t y'

/-- The probability of the received word `y` when the inputs follow the causal rule `e`. -/
def P {n : ℕ} (W : α → β → ℝ) (e : Fin n → (Fin n → β) → α) (y : Fin n → β) : ℝ :=
  ∏ t, W (e t y) (y t)

/-- **The causal chain rule**: the received-word probabilities sum to one, and the conditional
law of `yₜ` given the past is `W(xₜ, ·)`. -/
theorem causal_step [Nonempty β] (hW1 : ∀ a, ∑ b, W a b = 1) :
    ∀ (n : ℕ) (e : Fin n → (Fin n → β) → α), Causal e →
      ∑ y, P W e y = 1 ∧ ∀ (t : Fin n) (φ : α → β → ℝ),
        ∑ y, P W e y * φ (e t y) (y t) = ∑ y, P W e y * ∑ b, W (e t y) b * φ (e t y) b
  | 0, e, _ => ⟨by simp [P], fun t => t.elim0⟩
  | n + 1, e, he => by
    set b₀ : β := Classical.arbitrary β
    set e' : Fin n → (Fin n → β) → α := fun t y' => e t.castSucc (Fin.snoc y' b₀)
    have he' : Causal e' := fun t y y' h => he _ _ _ fun j hj => by
      induction j using Fin.lastCases with
      | last => exact absurd hj (not_lt.2 (Fin.le_last _))
      | cast j => simp only [Fin.snoc_castSucc]; exact h j (Fin.castSucc_lt_castSucc_iff.1 hj)
    obtain ⟨ih1, ih2⟩ := causal_step hW1 n e' he'
    -- the input in the last round does not depend on the last output
    set x : (Fin n → β) → α := fun y' => e (Fin.last n) (Fin.snoc y' b₀)
    have hx : ∀ y' b, e (Fin.last n) (Fin.snoc y' b) = x y' := fun y' b =>
      he _ _ _ fun j hj => by
        induction j using Fin.lastCases with
        | last => exact absurd hj (lt_irrefl _)
        | cast j => simp
    have hcs : ∀ (s : Fin n) y' b, e s.castSucc (Fin.snoc y' b) = e' s y' := fun s y' b =>
      he _ _ _ fun j hj => by
        induction j using Fin.lastCases with
        | last => exact absurd hj (not_lt.2 (Fin.le_last _))
        | cast j => simp
    have hP : ∀ y' b, P W e (Fin.snoc y' b) = P W e' y' * W (x y') b := fun y' b => by
      simp only [P, Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, hcs, hx]
    have hsum : ∀ F : (Fin (n + 1) → β) → ℝ,
        ∑ y, F y = ∑ y' : Fin n → β, ∑ b, F (Fin.snoc y' b) := fun F => by
      rw [← (Fin.snocEquiv fun _ => β).sum_comp, Fintype.sum_prod_type, sum_comm]
      rfl
    refine ⟨?_, fun t φ => ?_⟩
    · rw [hsum]
      simp only [hP, ← mul_sum, hW1, mul_one]
      exact ih1
    · induction t using Fin.lastCases with
      | last =>
        rw [hsum, hsum]
        refine sum_congr rfl fun y' _ => ?_
        simp only [hP, hx, Fin.snoc_last, mul_assoc, ← mul_sum]
        congr 1
        rw [← sum_mul, hW1, one_mul]
      | cast s =>
        rw [hsum, hsum]
        simp only [hP, hcs, Fin.snoc_castSucc, mul_comm (P W e' _) (W _ _), mul_assoc,
          ← sum_mul, hW1, one_mul]
        exact ih2 s φ

/-- `-x log x` of a product: `negMulLog (∏ wᵢ) = (∏ wᵢ) ∑ (-log wᵢ)`. -/
theorem negMulLog_prod_eq {ι : Type*} (s : Finset ι) (w : ι → ℝ) :
    negMulLog (∏ i ∈ s, w i) = (∏ i ∈ s, w i) * ∑ i ∈ s, -log (w i) := by
  by_cases h : ∏ i ∈ s, w i = 0
  · rw [h]; simp
  · have hne : ∀ i ∈ s, w i ≠ 0 := fun i hi hi0 => h (prod_eq_zero hi hi0)
    rw [negMulLog, log_prod hne, sum_neg_distrib]
    ring

section Code

variable {M : Type*} [Fintype M] [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M]
  {n : ℕ}

/-- The joint law of the message and the received word for the feedback encoder `f`, with a
uniformly random message. -/
noncomputable def jointFB (W : α → β → ℝ) (f : Fin n → M → (Fin n → β) → α)
    (x : M × (Fin n → β)) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * P W (fun t => f t x.1) x.2

/-- The law of the `t`-th input letter. -/
noncomputable def inLawFB (W : α → β → ℝ) (f : Fin n → M → (Fin n → β) → α) (t : Fin n) :
    α → ℝ :=
  law (jointFB W f) fun x => f t x.1 x.2

variable {f : Fin n → M → (Fin n → β) → α}

omit [Fintype β] [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem jointFB_nonneg (hW0 : ∀ a b, 0 ≤ W a b) (x : M × (Fin n → β)) : 0 ≤ jointFB W f x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (prod_nonneg fun _ _ => hW0 _ _)

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem fst_jointFB [Nonempty β] (hW1 : ∀ a, ∑ b, W a b = 1)
    (hf : ∀ m, Causal fun t => f t m) (m : M) : fst (jointFB W f) m = (Fintype.card M : ℝ)⁻¹ := by
  simp only [fst, jointFB]
  rw [← mul_sum, (causal_step hW1 n _ (hf m)).1, mul_one]

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem sum_jointFB [Nonempty β] [Nonempty M] (hW1 : ∀ a, ∑ b, W a b = 1)
    (hf : ∀ m, Causal fun t => f t m) : ∑ x, jointFB W f x = 1 := by
  rw [← sum_fst]
  simp only [fst_jointFB hW1 hf, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem H_fst_jointFB [Nonempty β] [Nonempty M] (hW1 : ∀ a, ∑ b, W a b = 1)
    (hf : ∀ m, Causal fun t => f t m) : H (fst (jointFB W f)) = log (Fintype.card M) := by
  have : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [H, fst_jointFB hW1 hf, sum_const, card_univ, nsmul_eq_mul, negMulLog, log_inv]
  field_simp

omit [DecidableEq β] [DecidableEq M] in
/-- Memorylessness along the causal chain: `H(m, y) = log |M| + ∑ₜ ∑ₐ ρₜ(a) H(W a)`. -/
theorem H_jointFB [Nonempty β] [Nonempty M] (hW1 : ∀ a, ∑ b, W a b = 1)
    (hf : ∀ m, Causal fun t => f t m) :
    H (jointFB W f) = log (Fintype.card M) + ∑ t, ∑ a, inLawFB W f t a * H (W a) := by
  have hc : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  -- the per-message entropy of the received word
  have hm : ∀ m, ∑ y, negMulLog (P W (fun t => f t m) y) =
      ∑ t, ∑ y, P W (fun t => f t m) y * H (W (f t m y)) := fun m => by
    simp only [P, negMulLog_prod_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => ?_
    have := (causal_step hW1 n _ (hf m)).2 t fun a b => -log (W a b)
    simp only [P] at this
    rw [this]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    simp only [H, negMulLog]
    exact sum_congr rfl fun b _ => by ring
  rw [H, Fintype.sum_prod_type]
  simp only [jointFB, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hm]
  have h1 : ∀ m : M, ∑ y, P W (fun t => f t m) y = 1 := fun m => (causal_step hW1 n _ (hf m)).1
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one]
  congr 1
  · simp only [negMulLog, log_inv]
    field_simp
  · simp only [inLawFB, sum_law_mul, jointFB, Fintype.sum_prod_type, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun t _ => sum_congr rfl fun m _ => sum_congr rfl fun y _ => ?_
    ring

omit [Fintype α] [DecidableEq α] [DecidableEq M] in
theorem law_snd_jointFB : law (jointFB W f) Prod.snd = snd (jointFB W f) := by
  funext y
  rw [law_eq_sum, Fintype.sum_prod_type, snd]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  simp

omit [DecidableEq M] in
/-- The `t`-th output letter has law `ρₜ W`. -/
theorem law_coord_jointFB [Nonempty β] (hW1 : ∀ a, ∑ b, W a b = 1)
    (hf : ∀ m, Causal fun t => f t m) (t : Fin n) (b : β) :
    law (jointFB W f) (fun x => x.2 t) b = out W (inLawFB W f t) b := by
  simp only [out, inLawFB, sum_law_mul]
  rw [law_eq_sum, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  simp only [jointFB, mul_assoc, ← mul_sum]
  congr 1
  have := (causal_step hW1 n _ (hf m)).2 t fun _ b' => if b' = b then 1 else 0
  rw [this]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]

omit [DecidableEq M] [Fintype α] [DecidableEq β] in
theorem inLawFB_nonneg (hW0 : ∀ a b, 0 ≤ W a b) (t : Fin n) (a : α) : 0 ≤ inLawFB W f t a :=
  law_nonneg (jointFB_nonneg hW0) _ _

omit [DecidableEq M] [DecidableEq β] in
theorem sum_inLawFB [Nonempty β] [Nonempty M] (hW1 : ∀ a, ∑ b, W a b = 1)
    (hf : ∀ m, Causal fun t => f t m) (t : Fin n) : ∑ a, inLawFB W f t a = 1 := by
  rw [inLawFB, sum_law, sum_jointFB hW1 hf]

omit [DecidableEq α] [DecidableEq β] in
/-- **Feedback does not increase capacity** (weak converse with feedback). If every input
distribution has `I(ρ; W) ≤ C`, then every causal feedback code with `|M| ≥ 2` messages and
block length `n` has error probability `Pₑ` with `(1 - Pₑ) log |M| ≤ n C + log 2`. -/
theorem weak_converse_feedback [Nonempty α] (hW0 : ∀ a b, 0 ≤ W a b)
    (hW1 : ∀ a, ∑ b, W a b = 1) {C : ℝ}
    (hC : ∀ ρ : α → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a, ρ a = 1 → info W ρ ≤ C)
    (f : Fin n → M → (Fin n → β) → α) (hf : ∀ m, Causal fun t => f t m)
    (g : (Fin n → β) → M) (hM : 2 ≤ Fintype.card M) :
    (1 - err (jointFB W f) g) * log (Fintype.card M) ≤ n * C + log 2 := by
  classical
  have : Nonempty M := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty β := by
    obtain ⟨a⟩ := ‹Nonempty α›
    by_contra hb
    rw [not_nonempty_iff] at hb
    have := hW1 a
    simp at this
  set p := jointFB W f with hpdef
  have hp0 : ∀ x, 0 ≤ p x := jointFB_nonneg hW0
  have hp1 : ∑ x, p x = 1 := sum_jointFB hW1 hf
  have hsnd : H (snd p) ≤ ∑ t, H (out W (inLawFB W f t)) := by
    have h := ent_le_sum_ent hp0 hp1 (Prod.snd : M × (Fin n → β) → Fin n → β)
    rw [ent, law_snd_jointFB] at h
    refine h.trans (le_of_eq (sum_congr rfl fun t _ => ?_))
    rw [ent]
    congr 1
    funext b
    exact law_coord_jointFB hW1 hf t b
  have hinfo : ∑ t, info W (inLawFB W f t) ≤ n * C := by
    calc ∑ t, info W (inLawFB W f t) ≤ ∑ _t : Fin n, C :=
          sum_le_sum fun t _ => hC _ (inLawFB_nonneg hW0 t) (sum_inLawFB hW1 hf t)
      _ = n * C := by simp
  simp only [info, sum_sub_distrib] at hinfo
  have hfano := fano hp0 hp1 g hM
  have hPe : 0 ≤ err p g := sum_nonneg fun x _ => hp0 x
  have hcard : (2 : ℝ) ≤ Fintype.card M := by exact_mod_cast hM
  have hlog : log (Fintype.card M - 1) ≤ log (Fintype.card M) :=
    log_le_log (by linarith) (by linarith)
  have hbin : binEntropy (err p g) ≤ log 2 := binEntropy_le_log_two
  have h1 := H_fst_jointFB hW1 hf
  have h2 := H_jointFB hW1 hf
  rw [← hpdef] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left hlog hPe]

end Code

end FeedbackCapacity
