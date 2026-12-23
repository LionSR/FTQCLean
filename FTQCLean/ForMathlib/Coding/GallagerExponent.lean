/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCapacity
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

/-!
# Gallager's random coding exponent

For a discrete memoryless channel `W`, an input law `Q` and `0 ≤ ρ ≤ 1`, Gallager's function is
`E₀(ρ, Q) = -log ∑_y (∑_x Q(x) W(y | x)^{1/(1+ρ)})^{1+ρ}`.

* `DiscreteEntropy.exists_code_ml`: a random code with i.i.d. codewords of law `Q`, decoded by
  maximum likelihood, has expected error at most `(|M| - 1)^ρ ∑_y (∑_x Q W^{1/(1+ρ)})^{1+ρ}`.
  The proof bounds the error indicator by `(∑_{m' ≠ m} (W(y|x_{m'}) / W(y|x_m))^{1/(1+ρ)})^ρ`
  and then uses Jensen's inequality for the concave map `t ↦ t^ρ`.
* `DiscreteEntropy.gallager_sum_block`: the sum tensorises over `n` channel uses.
* `DiscreteEntropy.gallager`: **Gallager's random coding bound.** For `n` channel uses and
  `|M| ≤ e^{nR}` some block code has error probability at most `e^{-n (E₀(ρ, Q) - ρ R)}`.
* `DiscreteEntropy.E0_nonneg`, `DiscreteEntropy.E0_zero`: `E₀(ρ, Q) ≥ 0` and `E₀(0, Q) = 0`.
-/

open Finset Real

namespace DiscreteEntropy

section Indep

variable {M γ : Type*} [Fintype M] [DecidableEq M] [Fintype γ] {r : γ → ℝ}

/-- If `H` does not depend on the coordinate `m`, the sum of `K (c m) * H c` factorises. -/
theorem sum_mul_of_update [DecidableEq γ] (m : M) (K : γ → ℝ) (H : (M → γ) → ℝ)
    (hH : ∀ c a, H (Function.update c m a) = H c) (a₀ : γ) :
    ∑ c : M → γ, K (c m) * H c =
      (∑ a, K a) * ∑ c ∈ univ.filter (fun c : M → γ => c m = a₀), H c := by
  rw [← sum_fiberwise univ (fun c : M → γ => c m), sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_congr rfl (fun c hc => by rw [(mem_filter.1 hc).2]), ← mul_sum]
  congr 1
  refine sum_nbij' (fun c => Function.update c m a₀) (fun c => Function.update c m a) ?_ ?_ ?_ ?_ ?_
  · intro c _
    simp
  · intro c _
    simp
  · intro c hc
    have hc' : c m = a := (mem_filter.1 hc).2
    simp only [Function.update_idem]
    rw [← hc', Function.update_eq_self]
  · intro c hc
    have hc' : c m = a₀ := (mem_filter.1 hc).2
    simp only [Function.update_idem]
    rw [← hc', Function.update_eq_self]
  · intro c _
    exact (hH c a₀).symm

/-- **Independence of one coordinate.** If `G` does not depend on the coordinate `m`, then
`E[F (c m) G c] = E[F] E[G]` under the i.i.d. law. -/
theorem sum_iid_mul_indep (hr1 : ∑ a, r a = 1) (m : M) (F : γ → ℝ) (G : (M → γ) → ℝ)
    (hG : ∀ c a, G (Function.update c m a) = G c) :
    ∑ c, iid r c * (F (c m) * G c) = (∑ a, r a * F a) * ∑ c, iid r c * G c := by
  classical
  set R : (M → γ) → ℝ := fun c => ∏ j ∈ univ.erase m, r (c j) with hR
  have hiid : ∀ c : M → γ, iid r c = r (c m) * R c := fun c =>
    (mul_prod_erase univ (fun j => r (c j)) (mem_univ m)).symm
  have hRu : ∀ c a, R (Function.update c m a) = R c := by
    intro c a
    refine prod_congr rfl fun j hj => ?_
    rw [Function.update_of_ne (ne_of_mem_erase hj)]
  have hHu : ∀ c a, R (Function.update c m a) * G (Function.update c m a) = R c * G c :=
    fun c a => by rw [hRu, hG]
  obtain ⟨a₀⟩ : Nonempty γ := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hr1
  have h1 := sum_mul_of_update m (fun a => r a * F a) (fun c => R c * G c) hHu a₀
  have h2 := sum_mul_of_update m r (fun c => R c * G c) hHu a₀
  rw [hr1, one_mul] at h2
  calc ∑ c, iid r c * (F (c m) * G c) = ∑ c : M → γ, (r (c m) * F (c m)) * (R c * G c) := by
        refine sum_congr rfl fun c _ => ?_
        rw [hiid]
        ring
    _ = (∑ a, r a * F a) * ∑ c, iid r c * G c := by
        rw [h1, ← h2]
        congr 1
        refine sum_congr rfl fun c _ => ?_
        rw [hiid]
        ring

end Indep

section OneShot

variable {α β M : Type*} [Fintype α] [Fintype β] [Fintype M] [DecidableEq M]
  {W : α → β → ℝ} {Q : α → ℝ}

omit [Fintype α] [Fintype β] [DecidableEq M] in
/-- A maximum-likelihood decoder for the codebook `c`. -/
noncomputable def mlDec [Nonempty M] (W : α → β → ℝ) (c : M → α) (y : β) : M :=
  (univ.exists_max_image (fun m => W (c m) y) univ_nonempty).choose

omit [Fintype α] [Fintype β] [DecidableEq M] in
theorem le_mlDec [Nonempty M] (W : α → β → ℝ) (c : M → α) (y : β) (m : M) :
    W (c m) y ≤ W (c (mlDec W c y)) y :=
  (univ.exists_max_image (fun m => W (c m) y) univ_nonempty).choose_spec.2 m (mem_univ m)

/-- Gallager's sum `∑_y (∑_x Q(x) W(y|x)^{1/(1+ρ)})^{1+ρ}`. -/
noncomputable def gSum (W : α → β → ℝ) (Q : α → ℝ) (ρ : ℝ) : ℝ :=
  ∑ y, (∑ x, Q x * W x y ^ (1 / (1 + ρ))) ^ (1 + ρ)

/-- Gallager's function `E₀(ρ, Q)`. -/
noncomputable def E0 (W : α → β → ℝ) (Q : α → ℝ) (ρ : ℝ) : ℝ := -log (gSum W Q ρ)

omit [Fintype α] [Fintype β] in
/-- The error indicator of maximum-likelihood decoding is bounded by a power sum. -/
theorem err_ml_le [Nonempty M] (hW0 : ∀ a b, 0 ≤ W a b) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (c : M → α)
    (y : β) (m : M) :
    W (c m) y * (if mlDec W c y ≠ m then 1 else 0) ≤
      W (c m) y ^ (1 / (1 + ρ)) * (∑ m' ∈ univ.erase m, W (c m') y ^ (1 / (1 + ρ))) ^ ρ := by
  set s := 1 / (1 + ρ) with hs
  have hs0 : 0 < s := by rw [hs]; positivity
  have hR : 0 ≤ W (c m) y ^ s * (∑ m' ∈ univ.erase m, W (c m') y ^ s) ^ ρ :=
    mul_nonneg (rpow_nonneg (hW0 _ _) _)
      (rpow_nonneg (sum_nonneg fun _ _ => rpow_nonneg (hW0 _ _) _) _)
  split_ifs with h
  swap
  · simpa using hR
  rw [mul_one]
  set w := W (c m) y
  rcases (hW0 (c m) y).eq_or_lt with hw | hw
  · exact (show w = 0 from hw.symm).trans_le hR
  have hmem : mlDec W c y ∈ univ.erase m := mem_erase.2 ⟨h, mem_univ _⟩
  have h1 : w ^ s ≤ ∑ m' ∈ univ.erase m, W (c m') y ^ s :=
    (rpow_le_rpow hw.le (le_mlDec W c y m) hs0.le).trans
      (single_le_sum (f := fun m' => W (c m') y ^ s) (fun _ _ => rpow_nonneg (hW0 _ _) _) hmem)
  have h2 : (w ^ s) ^ ρ ≤ (∑ m' ∈ univ.erase m, W (c m') y ^ s) ^ ρ :=
    rpow_le_rpow (rpow_nonneg hw.le _) h1 hρ0
  have hρ' : (1 + ρ) ≠ 0 := by linarith
  have hss : s + s * ρ = 1 := by
    rw [hs]
    field_simp
  have h3 : w = w ^ s * (w ^ s) ^ ρ := by
    rw [← rpow_mul hw.le, ← rpow_add hw, hss, rpow_one]
  calc w = w ^ s * (w ^ s) ^ ρ := h3
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (rpow_nonneg hw.le _)

/-- **Gallager's one-shot bound.** Some code with message set `M`, decoded by maximum
likelihood, has average error at most `(|M| - 1)^ρ ∑_y (∑_x Q W^{1/(1+ρ)})^{1+ρ}`. -/
theorem exists_code_ml [Nonempty M] (hW0 : ∀ a b, 0 ≤ W a b) (hQ0 : ∀ a, 0 ≤ Q a)
    (hQ1 : ∑ a, Q a = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) :
    ∃ c : M → α, avgErr W c (mlDec W c) ≤ ((Fintype.card M : ℝ) - 1) ^ ρ * gSum W Q ρ := by
  classical
  set s := 1 / (1 + ρ) with hs
  set φ : α → β → ℝ := fun x y => W x y ^ s with hφ
  have hφ0 : ∀ x y, 0 ≤ φ x y := fun x y => rpow_nonneg (hW0 x y) _
  have hcardM : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos
  -- the expected error for a fixed message and output
  have key : ∀ m : M, ∀ y : β, ∑ c : M → α, iid Q c *
      (φ (c m) y * (∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ) ≤
        ((Fintype.card M : ℝ) - 1) ^ ρ * (∑ x, Q x * φ x y) ^ (1 + ρ) := by
    intro m y
    rw [sum_iid_mul_indep hQ1 m (fun x => φ x y)
      (fun c => (∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ)]
    swap
    · intro c a
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hJ : ∑ c : M → α, iid Q c * (∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ ≤
        (∑ c : M → α, iid Q c * ∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ := by
      have := (concaveOn_rpow hρ0 hρ1).le_map_sum (t := univ) (w := iid Q)
        (p := fun c : M → α => ∑ m' ∈ univ.erase m, φ (c m') y)
        (fun c _ => iid_nonneg hQ0 c) (sum_iid hQ1)
        (fun c _ => Set.mem_Ici.2 (sum_nonneg fun _ _ => hφ0 _ _))
      simpa only [smul_eq_mul] using this
    have hE : ∑ c : M → α, iid Q c * ∑ m' ∈ univ.erase m, φ (c m') y =
        ((Fintype.card M : ℝ) - 1) * ∑ x, Q x * φ x y := by
      simp only [mul_sum]
      rw [sum_comm]
      rw [sum_congr rfl fun m' _ => sum_iid_mul_one hQ1 m' (fun x => φ x y), sum_const,
        card_erase_of_mem (mem_univ m), card_univ, nsmul_eq_mul,
        Nat.cast_sub Fintype.card_pos, Nat.cast_one, mul_sum]
    have hA : 0 ≤ ∑ x, Q x * φ x y := sum_nonneg fun x _ => mul_nonneg (hQ0 x) (hφ0 x y)
    calc (∑ x, Q x * φ x y) * ∑ c, iid Q c * (∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ
        ≤ (∑ x, Q x * φ x y) * (((Fintype.card M : ℝ) - 1) * ∑ x, Q x * φ x y) ^ ρ :=
          mul_le_mul_of_nonneg_left (hJ.trans_eq (by rw [hE])) hA
      _ = ((Fintype.card M : ℝ) - 1) ^ ρ * (∑ x, Q x * φ x y) ^ (1 + ρ) := by
          rw [mul_rpow (by linarith) hA, rpow_add' hA (by linarith), rpow_one]
          ring
  refine exists_le_of_sum_le (fun c => iid_nonneg hQ0 c) (sum_iid hQ1) ?_
  have hM0 : (0 : ℝ) < Fintype.card M := by linarith
  calc ∑ c : M → α, iid Q c * avgErr W c (mlDec W c)
      ≤ ∑ c : M → α, iid Q c * ((Fintype.card M : ℝ)⁻¹ * ∑ m, ∑ y,
          φ (c m) y * (∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ) := by
        refine sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hQ0 c)
        rw [avgErr]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact sum_le_sum fun m _ => sum_le_sum fun y _ => err_ml_le hW0 hρ0 c y m
    _ = (Fintype.card M : ℝ)⁻¹ * ∑ m, ∑ y, ∑ c : M → α, iid Q c *
          (φ (c m) y * (∑ m' ∈ univ.erase m, φ (c m') y) ^ ρ) := by
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun m _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun y _ => ?_
        refine sum_congr rfl fun c _ => ?_
        ring
    _ ≤ (Fintype.card M : ℝ)⁻¹ * ∑ m : M, ∑ y,
          ((Fintype.card M : ℝ) - 1) ^ ρ * (∑ x, Q x * φ x y) ^ (1 + ρ) :=
        mul_le_mul_of_nonneg_left (sum_le_sum fun m _ => sum_le_sum fun y _ => key m y)
          (by positivity)
    _ = ((Fintype.card M : ℝ) - 1) ^ ρ * gSum W Q ρ := by
        rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hM0.ne', one_mul,
          gSum, mul_sum]

/-- `E₀(ρ, Q) ≥ 0`: Gallager's sum is at most one. -/
theorem gSum_le_one (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) (hQ0 : ∀ a, 0 ≤ Q a)
    (hQ1 : ∑ a, Q a = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) : gSum W Q ρ ≤ 1 := by
  have h1 : ∀ y, (∑ x, Q x * W x y ^ (1 / (1 + ρ))) ^ (1 + ρ) ≤ ∑ x, Q x * W x y := by
    intro y
    have := (convexOn_rpow (p := 1 + ρ) (by linarith)).map_sum_le (t := univ) (w := Q)
      (p := fun x => W x y ^ (1 / (1 + ρ))) (fun x _ => hQ0 x) hQ1
      (fun x _ => Set.mem_Ici.2 (rpow_nonneg (hW0 x y) _))
    simp only [smul_eq_mul] at this
    refine this.trans_eq (sum_congr rfl fun x _ => ?_)
    rw [← rpow_mul (hW0 x y), one_div, inv_mul_cancel₀ (by linarith), rpow_one]
  calc gSum W Q ρ ≤ ∑ y, ∑ x, Q x * W x y := sum_le_sum fun y _ => h1 y
    _ = 1 := by
        rw [sum_comm]
        simp only [← mul_sum, hW1, mul_one, hQ1]

theorem gSum_pos (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) (hQ0 : ∀ a, 0 ≤ Q a)
    (hQ1 : ∑ a, Q a = 1) (ρ : ℝ) : 0 < gSum W Q ρ := by
  obtain ⟨x, hx⟩ : ∃ x, 0 < Q x := by
    by_contra h
    push Not at h
    have := sum_nonpos (s := univ) fun x _ => h x
    linarith
  obtain ⟨y, hy⟩ : ∃ y, 0 < W x y := by
    by_contra h
    push Not at h
    have := sum_nonpos (s := univ) fun y _ => h y
    linarith [hW1 x]
  have hin : 0 < ∑ x, Q x * W x y ^ (1 / (1 + ρ)) :=
    (sum_pos_iff_of_nonneg fun x' _ => mul_nonneg (hQ0 x') (rpow_nonneg (hW0 x' y) _)).2
      ⟨x, mem_univ _, mul_pos hx (rpow_pos_of_pos hy _)⟩
  exact (sum_pos_iff_of_nonneg fun y' _ => rpow_nonneg (sum_nonneg fun x' _ =>
    mul_nonneg (hQ0 x') (rpow_nonneg (hW0 x' y') _)) _).2 ⟨y, mem_univ _, rpow_pos_of_pos hin _⟩

theorem E0_nonneg (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) (hQ0 : ∀ a, 0 ≤ Q a)
    (hQ1 : ∑ a, Q a = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) : 0 ≤ E0 W Q ρ := by
  rw [E0, neg_nonneg]
  exact log_nonpos (gSum_pos hW0 hW1 hQ0 hQ1 ρ).le (gSum_le_one hW0 hW1 hQ0 hQ1 hρ0)

theorem E0_zero (hW1 : ∀ a, ∑ b, W a b = 1) (hQ1 : ∑ a, Q a = 1) : E0 W Q 0 = 0 := by
  rw [E0, gSum]
  simp only [add_zero, div_one, rpow_one]
  rw [sum_comm]
  simp only [← mul_sum, hW1, mul_one, hQ1, log_one, neg_zero]

end OneShot

section Block

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
  {W : α → β → ℝ} {Q : α → ℝ}

/-- Gallager's sum tensorises: for `n` uses of the channel it is the `n`-th power of the
single-letter sum. -/
theorem gallager_sum_block (hW0 : ∀ a b, 0 ≤ W a b) (hQ0 : ∀ a, 0 ≤ Q a) (ρ : ℝ) :
    gSum (blockW (ι := ι) W) (iid Q) ρ = gSum W Q ρ ^ Fintype.card ι := by
  classical
  rw [gSum, gSum]
  set s := 1 / (1 + ρ)
  have hin : ∀ y : ι → β, ∑ x : ι → α, iid Q x * blockW W x y ^ s =
      ∏ i, ∑ a, Q a * W a (y i) ^ s := by
    intro y
    rw [Fintype.prod_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [iid, blockW, ← Real.finsetProd_rpow _ _ (fun i _ => hW0 _ _), ← prod_mul_distrib]
  simp only [hin]
  rw [← card_univ, ← prod_const]
  refine Eq.trans ?_ (Fintype.prod_sum _).symm
  refine sum_congr rfl fun y _ => ?_
  rw [Real.finsetProd_rpow _ _ (fun i _ => sum_nonneg fun a _ =>
    mul_nonneg (hQ0 a) (rpow_nonneg (hW0 _ _) _))]

/-- **Gallager's random coding bound.** For `0 ≤ ρ ≤ 1` and a message set with
`|M| ≤ e^{nR}`, where `n = |ι|`, some block code has error probability at most
`e^{-n (E₀(ρ, Q) - ρ R)}`. -/
theorem gallager (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) (hQ0 : ∀ a, 0 ≤ Q a)
    (hQ1 : ∑ a, Q a = 1) {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) {R : ℝ} {M : Type*} [Fintype M]
    [DecidableEq M] [Nonempty M] (hM : (Fintype.card M : ℝ) ≤ exp (Fintype.card ι * R)) :
    ∃ f : M → ι → α, ∃ g : (ι → β) → M,
      err (joint W f) g ≤ exp (-(Fintype.card ι * (E0 W Q ρ - ρ * R))) := by
  obtain ⟨c, hc⟩ := exists_code_ml (W := blockW (ι := ι) W) (Q := iid Q) (M := M)
    (fun x y => blockW_nonneg hW0 x y) (fun x => iid_nonneg hQ0 x) (sum_iid hQ1) hρ0 hρ1
  refine ⟨c, mlDec (blockW W) c, ?_⟩
  rw [err_joint_eq]
  refine hc.trans ?_
  rw [gallager_sum_block hW0 hQ0]
  have hpos := gSum_pos hW0 hW1 hQ0 hQ1 ρ
  have hcard : (1 : ℝ) ≤ Fintype.card M := by exact_mod_cast Fintype.card_pos
  have h1 : ((Fintype.card M : ℝ) - 1) ^ ρ ≤ exp (Fintype.card ι * R * ρ) := by
    rw [exp_mul]
    exact rpow_le_rpow (by linarith) (by linarith) hρ0
  have h2 : gSum W Q ρ ^ Fintype.card ι = exp (-(Fintype.card ι * E0 W Q ρ)) := by
    rw [E0, mul_neg, neg_neg, exp_natCast_mul, exp_log hpos]
  rw [h2]
  calc ((Fintype.card M : ℝ) - 1) ^ ρ * exp (-(Fintype.card ι * E0 W Q ρ))
      ≤ exp (Fintype.card ι * R * ρ) * exp (-(Fintype.card ι * E0 W Q ρ)) :=
        mul_le_mul_of_nonneg_right h1 (exp_pos _).le
    _ = exp (-(Fintype.card ι * (E0 W Q ρ - ρ * R))) := by
        rw [← exp_add]
        congr 1
        ring

end Block

end DiscreteEntropy
