/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.SteinLemma
import FTQCLean.ForMathlib.Coding.DataProcessing
import Mathlib.Analysis.Convex.Mul

/-!
# The rate–distortion theorem (achievability)

A source `X ~ P` is described by one of `|M|` codewords, and the decoder outputs that
codeword; the encoder picks the codeword of least distortion (`DiscreteEntropy.bestD`).
For a test channel `W` with mean distortion at most `D`, random codebooks of rate above
`I(P; W)` achieve distortion close to `D`.

* `DiscreteEntropy.one_sub_mul_pow_le`: `(1 - a b)^M ≤ 1 - a + e^{-b M}` for `a, b ∈ [0, 1]`.
* `DiscreteEntropy.exists_code_rd`: **the one-shot covering lemma.**  If every pair of a set
  `T` has distortion at most `D'` and satisfies `W(b | a) ≤ e^θ (P W)(b)`, some codebook of
  size `|M|` has mean distortion at most `D' + d_max (P W(Tᶜ) + e^{-e^{-θ} |M|})`.
* `DiscreteEntropy.info_nonneg`: `I(P; W) ≥ 0`.
* `DiscreteEntropy.rate_distortion`: for `n` source letters and `|M| ≥ e^{n (I(P; W) + 2δ)}`,
  some codebook has mean per-letter distortion at most
  `D + δ + d_max ((V_d + V_i) / (n δ²) + e^{-e^{n δ}})`.
-/

open Finset Real

namespace DiscreteEntropy

/-- The key estimate behind the covering lemma: `(1 - a b)^M ≤ 1 - a + e^{-b M}`. -/
theorem one_sub_mul_pow_le {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb1 : b ≤ 1)
    (n : ℕ) : (1 - a * b) ^ n ≤ 1 - a + exp (-(b * n)) := by
  have hconv := (convexOn_pow (𝕜 := ℝ) n).2 (Set.mem_Ici.2 zero_le_one)
    (Set.mem_Ici.2 (show (0 : ℝ) ≤ 1 - b by linarith)) (show 0 ≤ 1 - a by linarith) ha0
    (by ring)
  simp only [smul_eq_mul, one_pow, mul_one] at hconv
  have h1 : (1 - a) + a * (1 - b) = 1 - a * b := by ring
  rw [h1] at hconv
  have h2 : (1 - b) ^ n ≤ exp (-(b * n)) := by
    calc (1 - b) ^ n ≤ (exp (-b)) ^ n :=
          pow_le_pow_left₀ (by linarith) (by linarith [add_one_le_exp (-b)]) n
      _ = exp (-(b * n)) := by
          rw [← exp_natCast_mul]
          congr 1
          ring
  have h3 : a * (1 - b) ^ n ≤ (1 - b) ^ n :=
    mul_le_of_le_one_left (pow_nonneg (by linarith) n) ha1
  linarith

section Prod

variable {M γ : Type*} [Fintype M] [Fintype γ] {r : γ → ℝ}

/-- The i.i.d. expectation of a product of functions of the coordinates. -/
theorem sum_iid_prod [DecidableEq M] (g : γ → ℝ) :
    ∑ c : M → γ, iid r c * ∏ m, g (c m) = (∑ a, r a * g a) ^ Fintype.card M := by
  simp only [iid, ← prod_mul_distrib]
  refine (Fintype.prod_sum (fun (_ : M) a => r a * g a)).symm.trans ?_
  rw [prod_const, card_univ]

end Prod

section OneShot

variable {α β M : Type*} [Fintype α] [Fintype β] [Fintype M] [Nonempty M]
  {W : α → β → ℝ} {P : α → ℝ} {d : α → β → ℝ}

omit [Fintype α] [Fintype β] in
/-- The distortion of the best codeword for `x`. -/
noncomputable def bestD (d : α → β → ℝ) (c : M → β) (x : α) : ℝ :=
  univ.inf' univ_nonempty fun m => d x (c m)

omit [Fintype α] [Fintype β] in
theorem bestD_le (d : α → β → ℝ) (c : M → β) (x : α) (m : M) : bestD d c x ≤ d x (c m) :=
  inf'_le _ (mem_univ m)

omit [Fintype α] [Fintype β] in
theorem bestD_le_ind {dmax : ℝ} (hdm : ∀ a b, d a b ≤ dmax) (T : α → β → Prop)
    [∀ a b, Decidable (T a b)] {D' : ℝ} (hD' : 0 ≤ D') (hT : ∀ a b, T a b → d a b ≤ D')
    (c : M → β) (x : α) :
    bestD d c x ≤ D' + dmax * ∏ m, (if T x (c m) then (0 : ℝ) else 1) := by
  by_cases h : ∃ m, T x (c m)
  · obtain ⟨m, hm⟩ := h
    have hprod : ∏ m, (if T x (c m) then (0 : ℝ) else 1) = 0 :=
      prod_eq_zero (mem_univ m) (by simp [hm])
    rw [hprod, mul_zero, add_zero]
    exact (bestD_le d c x m).trans (hT _ _ hm)
  · push Not at h
    have hprod : ∏ m, (if T x (c m) then (0 : ℝ) else 1) = 1 :=
      prod_eq_one fun m _ => by simp [h m]
    rw [hprod, mul_one]
    obtain ⟨m⟩ := ‹Nonempty M›
    have := (bestD_le d c x m).trans (hdm x (c m))
    linarith

/-- **The one-shot covering lemma.**  If the pairs of `T` have distortion at most `D'` and
satisfy `W(b | a) ≤ e^θ (P W)(b)`, then a random codebook of `|M|` i.i.d. codewords of law
`P W` has mean distortion at most `D' + d_max (P W(Tᶜ) + e^{-e^{-θ} |M|})`. -/
theorem exists_code_rd (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (hW0 : ∀ a b, 0 ≤ W a b)
    (hW1 : ∀ a, ∑ b, W a b = 1) {dmax : ℝ} (hdm : ∀ a b, d a b ≤ dmax) (hdmax : 0 ≤ dmax)
    (T : α → β → Prop) [∀ a b, Decidable (T a b)] {D' : ℝ} (hD' : 0 ≤ D')
    (hT : ∀ a b, T a b → d a b ≤ D') {θ : ℝ} (hθ : 0 ≤ θ)
    (hTW : ∀ a b, T a b → W a b ≤ exp θ * out W P b) :
    ∃ c : M → β, ∑ x, P x * bestD d c x ≤
      D' + dmax * (∑ x, P x * ∑ b, W x b * (if T x b then 0 else 1) +
        exp (-(exp (-θ) * Fintype.card M))) := by
  classical
  set Q := out W P with hQ
  have hQ0 : ∀ b, 0 ≤ Q b := fun b => sum_nonneg fun a _ => mul_nonneg (hP0 a) (hW0 a b)
  have hQ1 : ∑ b, Q b = 1 := by
    rw [hQ]
    simp only [out]
    rw [sum_comm]
    simp only [← mul_sum, hW1, mul_one, hP1]
  set E := exp (-(exp (-θ) * Fintype.card M))
  -- the probability that a single codeword covers `x`
  set q : α → ℝ := fun x => ∑ b, Q b * (if T x b then 1 else 0) with hq
  set a : α → ℝ := fun x => ∑ b, W x b * (if T x b then 1 else 0) with ha
  have hmiss : ∀ x, ∑ b, Q b * (if T x b then 0 else 1) = 1 - q x := by
    intro x
    have h : ∀ b, Q b * (if T x b then 0 else 1) = Q b - Q b * (if T x b then 1 else 0) :=
      fun b => by split_ifs <;> ring
    rw [sum_congr rfl fun b _ => h b, sum_sub_distrib, hQ1]
  have hamiss : ∀ x, ∑ b, W x b * (if T x b then 0 else 1) = 1 - a x := by
    intro x
    have h : ∀ b, W x b * (if T x b then 0 else 1) = W x b - W x b * (if T x b then 1 else 0) :=
      fun b => by split_ifs <;> ring
    rw [sum_congr rfl fun b _ => h b, sum_sub_distrib, hW1 x]
  have ha0 : ∀ x, 0 ≤ a x := fun x => sum_nonneg fun b _ =>
    mul_nonneg (hW0 x b) (by split_ifs <;> norm_num)
  have ha1 : ∀ x, a x ≤ 1 := by
    intro x
    have : 0 ≤ ∑ b, W x b * (if T x b then 0 else 1) := sum_nonneg fun b _ =>
      mul_nonneg (hW0 x b) (by split_ifs <;> norm_num)
    linarith [hamiss x]
  have hqa : ∀ x, exp (-θ) * a x ≤ q x := by
    intro x
    rw [ha, hq, mul_sum]
    refine sum_le_sum fun b _ => ?_
    split_ifs with h
    · have := hTW x b h
      rw [mul_one, mul_one]
      calc exp (-θ) * W x b ≤ exp (-θ) * (exp θ * Q b) :=
            mul_le_mul_of_nonneg_left this (exp_pos _).le
        _ = Q b := by rw [← mul_assoc, ← exp_add, neg_add_cancel, exp_zero, one_mul]
    · simp
  have hq1 : ∀ x, q x ≤ 1 := by
    intro x
    have : 0 ≤ ∑ b, Q b * (if T x b then 0 else 1) := sum_nonneg fun b _ =>
      mul_nonneg (hQ0 b) (by split_ifs <;> norm_num)
    linarith [hmiss x]
  have hθ1 : exp (-θ) ≤ 1 := exp_le_one_iff.2 (by linarith)
  -- the expected miss probability
  have hpow : ∀ x, (1 - q x) ^ Fintype.card M ≤ 1 - a x + E := by
    intro x
    calc (1 - q x) ^ Fintype.card M ≤ (1 - a x * exp (-θ)) ^ Fintype.card M := by
          refine pow_le_pow_left₀ (by linarith [hq1 x]) ?_ _
          linarith [hqa x]
      _ ≤ 1 - a x + E := one_sub_mul_pow_le (ha0 x) (ha1 x) hθ1 _
  have hswap : ∀ x, ∑ c : M → β, iid Q c * (P x * (D' + dmax * ∏ m,
      (if T x (c m) then (0 : ℝ) else 1))) =
      P x * (D' + dmax * (1 - q x) ^ Fintype.card M) := by
    intro x
    have h1 : ∀ c : M → β, iid Q c * (P x * (D' + dmax * ∏ m,
        (if T x (c m) then (0 : ℝ) else 1))) = P x * D' * iid Q c +
          P x * dmax * (iid Q c * ∏ m, (if T x (c m) then (0 : ℝ) else 1)) := fun c => by ring
    rw [sum_congr rfl fun c _ => h1 c, sum_add_distrib, ← mul_sum, ← mul_sum, sum_iid hQ1,
      sum_iid_prod (fun b => if T x b then (0 : ℝ) else 1), hmiss]
    ring
  refine exists_le_of_sum_le (fun c => iid_nonneg hQ0 c) (sum_iid hQ1) ?_
  calc ∑ c : M → β, iid Q c * ∑ x, P x * bestD d c x
      ≤ ∑ c : M → β, iid Q c * ∑ x, P x * (D' + dmax * ∏ m,
          (if T x (c m) then (0 : ℝ) else 1)) :=
        sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (bestD_le_ind hdm T hD' hT c x) (hP0 x))
          (iid_nonneg hQ0 c)
    _ = ∑ x, P x * (D' + dmax * (1 - q x) ^ Fintype.card M) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => hswap x
    _ ≤ ∑ x, P x * (D' + dmax * (1 - a x + E)) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hpow x) hdmax)) (hP0 x)
    _ = D' + dmax * (∑ x, P x * ∑ b, W x b * (if T x b then 0 else 1) + E) := by
        simp only [hamiss]
        have : ∀ x, P x * (D' + dmax * (1 - a x + E)) =
            D' * P x + dmax * (P x * (1 - a x)) + dmax * E * P x := fun x => by ring
        rw [sum_congr rfl fun x _ => this x, sum_add_distrib, sum_add_distrib, ← mul_sum,
          ← mul_sum, ← mul_sum, hP1]
        ring

end OneShot

section InfoNonneg

variable {α β : Type*} [Fintype α] [Fintype β] {W : α → β → ℝ} {P : α → ℝ}

/-- Mutual information is nonnegative. -/
theorem info_nonneg (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (hW0 : ∀ a b, 0 ≤ W a b)
    (hW1 : ∀ a, ∑ b, W a b = 1) : 0 ≤ info W P := by
  rw [info_eq_sum_kl]
  refine sum_nonneg fun a _ => ?_
  rcases (hP0 a).eq_or_lt with h | h
  · rw [← h, zero_mul]
  refine mul_nonneg h.le (kl_nonneg (hW0 a) (hW1 a)
    (fun b => sum_nonneg fun a' _ => mul_nonneg (hP0 a') (hW0 a' b)) ?_ ?_)
  · simp only [out]
    rw [sum_comm]
    simp only [← mul_sum, hW1, mul_one, hP1, le_refl]
  · intro b hb
    exact lt_of_lt_of_le (mul_pos h hb) (single_le_sum (f := fun a' => P a' * W a' b)
      (fun a' _ => mul_nonneg (hP0 a') (hW0 a' b)) (mem_univ a))

end InfoNonneg

section Block

variable {α β ι : Type*} [Fintype α] [Fintype β] [Fintype ι] [DecidableEq ι]
  {W : α → β → ℝ} {P : α → ℝ} {d : α → β → ℝ}

/-- The per-letter distortion of a block. -/
noncomputable def blockD (d : α → β → ℝ) (x : ι → α) (y : ι → β) : ℝ :=
  (∑ i, d (x i) (y i)) / Fintype.card ι

/-- The mean distortion of the test channel. -/
noncomputable def meanD (d : α → β → ℝ) (W : α → β → ℝ) (P : α → ℝ) : ℝ :=
  ∑ z : α × β, P z.1 * W z.1 z.2 * d z.1 z.2

/-- The variance of the distortion under the test channel. -/
noncomputable def varD (d : α → β → ℝ) (W : α → β → ℝ) (P : α → ℝ) : ℝ :=
  ∑ z : α × β, P z.1 * W z.1 z.2 * (d z.1 z.2 - meanD d W P) ^ 2

/-- Pairs of sequences under `Pⁿ Wⁿ` are sequences of pairs under `P W`. -/
theorem sum_pair_block (G : (ι → α) → (ι → β) → ℝ) :
    ∑ x, iid P x * ∑ y, blockW W x y * G x y =
      ∑ z : ι → α × β, iid (fun z : α × β => P z.1 * W z.1 z.2) z *
        G (fun i => (z i).1) (fun i => (z i).2) := by
  simp only [mul_sum]
  rw [← Fintype.sum_prod_type' (f := fun x y => iid P x * (blockW W x y * G x y)),
    ← (Equiv.arrowProdEquivProdArrow ι (fun _ => α) (fun _ => β)).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, iid, blockW, prod_mul_distrib]
  ring

/-- The upper tail of an i.i.d. sum. -/
theorem iid_upper {γ : Type*} [Fintype γ] {r : γ → ℝ} (hr0 : ∀ a, 0 ≤ r a)
    (hr1 : ∑ a, r a = 1) (f : γ → ℝ) {δ : ℝ} (hδ : 0 < δ) (hn : 0 < Fintype.card ι) :
    ∑ c : ι → γ, iid r c *
        (if Fintype.card ι * (∑ a, r a * f a) + Fintype.card ι * δ ≤ ∑ j, f (c j) then 1 else 0)
      ≤ (∑ a, r a * (f a - ∑ a, r a * f a) ^ 2) / (Fintype.card ι * δ ^ 2) := by
  have htail := iid_tail (ι := ι) hr0 hr1 (fun a => -f a) hδ hn
  have hmean : ∑ a, r a * -f a = -∑ a, r a * f a := by
    simp only [mul_neg, sum_neg_distrib]
  have hvar : ∑ a, r a * (-f a - ∑ a, r a * -f a) ^ 2 = ∑ a, r a * (f a - ∑ a, r a * f a) ^ 2 := by
    rw [hmean]
    exact sum_congr rfl fun a _ => by ring
  rw [hvar, hmean] at htail
  refine le_trans (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 c)) htail
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    simp only [sum_neg_distrib]
    linarith
  · norm_num
  · exact le_rfl

omit [Fintype β] in
/-- On the support, passing the threshold test means a large information density. -/
theorem ind_pass_le (hW0 : ∀ a b, 0 ≤ W a b) (hP0 : ∀ a, 0 ≤ P a) (θ : ℝ) (x : ι → α)
    (y : ι → β) :
    iid P x * blockW W x y * (if pass (blockW W) (iid P) θ x y then 1 else 0) ≤
      iid P x * blockW W x y * (if θ ≤ ∑ i, dens W P (x i) (y i) then 1 else 0) := by
  have hw0 : 0 ≤ iid P x * blockW W x y := mul_nonneg (iid_nonneg hP0 x) (blockW_nonneg hW0 x y)
  rcases hw0.eq_or_lt with h | h
  · rw [← h, zero_mul, zero_mul]
  refine mul_le_mul_of_nonneg_left ?_ hw0
  have hpos : ∀ i, 0 < P (x i) ∧ 0 < W (x i) (y i) := by
    intro i
    by_contra hc
    have : P (x i) * W (x i) (y i) = 0 := by
      rcases not_and_or.1 hc with hc | hc
      · rw [le_antisymm (not_lt.1 hc) (hP0 _), zero_mul]
      · rw [le_antisymm (not_lt.1 hc) (hW0 _ _), mul_zero]
    have h0 : iid P x * blockW W x y = 0 := by
      rw [iid, blockW, ← prod_mul_distrib]
      exact prod_eq_zero (mem_univ i) this
    linarith
  have hout : ∀ i, 0 < out W P (y i) := fun i =>
    lt_of_lt_of_le (mul_pos (hpos i).1 (hpos i).2)
      (single_le_sum (f := fun a => P a * W a (y i))
        (fun a _ => mul_nonneg (hP0 a) (hW0 a _)) (mem_univ (x i)))
  by_cases hp : pass (blockW W) (iid P) θ x y
  · simp only [hp, ↓reduceIte]
    have hlt : exp θ * ∏ i, out W P (y i) < blockW W x y := by
      unfold pass at hp
      rw [out_blockW] at hp
      exact hp
    have hlog := log_lt_log (mul_pos (exp_pos θ) (prod_pos fun i _ => hout i)) hlt
    rw [log_mul (exp_pos θ).ne' (prod_pos fun i _ => hout i).ne', log_exp,
      blockW, log_prod (fun i _ => (hpos i).2.ne'), log_prod (fun i _ => (hout i).ne')] at hlog
    have : θ ≤ ∑ i, dens W P (x i) (y i) := by
      simp only [dens, sum_sub_distrib]
      linarith
    simp [this]
  · simp only [hp, ↓reduceIte]
    split_ifs <;> norm_num

/-- **The rate–distortion theorem (achievability).**  Let `W` be a test channel with mean
distortion at most `D`, and `0 ≤ d ≤ d_max`.  For `n` source letters and
`|M| ≥ e^{n (I(P; W) + 2δ)}` codewords, some codebook has mean per-letter distortion at most
`D + δ + d_max ((V_d + V_i) / (n δ²) + e^{-e^{n δ}})`, where `V_d` and `V_i` are the variances of
the distortion and of the information density. -/
theorem rate_distortion (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) (hW0 : ∀ a b, 0 ≤ W a b)
    (hW1 : ∀ a, ∑ b, W a b = 1) (hd0 : ∀ a b, 0 ≤ d a b) {dmax : ℝ}
    (hdm : ∀ a b, d a b ≤ dmax) {D : ℝ} (hD : meanD d W P ≤ D) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) {M : Type*} [Fintype M] [Nonempty M]
    (hM : exp (Fintype.card ι * (info W P + 2 * δ)) ≤ Fintype.card M) :
    ∃ c : M → ι → β, ∑ x, iid P x * bestD (blockD d) c x ≤
      D + δ + dmax * ((varD d W P + varDens W P) / (Fintype.card ι * δ ^ 2) +
        exp (-exp (Fintype.card ι * δ))) := by
  classical
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have hn0 : 0 < n := by rw [hn_def]; exact_mod_cast hn
  have hI := info_nonneg hP0 hP1 hW0 hW1
  set θ := n * (info W P + δ) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  have hdmax : 0 ≤ dmax := by
    obtain ⟨a⟩ : Nonempty α := by
      by_contra h
      rw [not_nonempty_iff] at h
      simp at hP1
    obtain ⟨b⟩ : Nonempty β := by
      by_contra h
      rw [not_nonempty_iff] at h
      have := hW1 a
      simp at this
    exact (hd0 a b).trans (hdm a b)
  have hmean0 : 0 ≤ meanD d W P := sum_nonneg fun z _ =>
    mul_nonneg (mul_nonneg (hP0 _) (hW0 _ _)) (hd0 _ _)
  set T : (ι → α) → (ι → β) → Prop := fun x y =>
    ∑ i, d (x i) (y i) ≤ n * (D + δ) ∧ ¬ pass (blockW W) (iid P) θ x y with hT
  obtain ⟨c, hc⟩ := exists_code_rd (M := M) (P := iid P) (W := blockW (ι := ι) W)
    (d := blockD d) (iid_nonneg hP0) (sum_iid hP1) (blockW_nonneg hW0)
    (fun x => sum_prod_channel hW1 x) (dmax := dmax) (fun x y => by
      rw [blockD, div_le_iff₀ hn0]
      calc ∑ i, d (x i) (y i) ≤ ∑ _i : ι, dmax := sum_le_sum fun i _ => hdm _ _
        _ = dmax * n := by rw [sum_const, card_univ, nsmul_eq_mul, mul_comm])
    hdmax T (D' := D + δ) (by linarith) (fun x y hxy => by
      rw [blockD, div_le_iff₀ hn0, mul_comm]
      exact hxy.1) hθ0 (fun x y hxy => not_lt.1 hxy.2)
  refine ⟨c, hc.trans ?_⟩
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) hdmax)
  · -- the probability of the atypical pairs
    set r : α × β → ℝ := fun z => P z.1 * W z.1 z.2 with hr
    have hr0 : ∀ z, 0 ≤ r z := fun z => mul_nonneg (hP0 _) (hW0 _ _)
    have hr1 : ∑ z, r z = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [hr, ← mul_sum, hW1, mul_one, hP1]
    have hsplit : ∀ x y, iid P x * (blockW W x y * (if T x y then (0 : ℝ) else 1)) ≤
        iid P x * (blockW W x y *
          (if n * meanD d W P + n * δ ≤ ∑ i, d (x i) (y i) then 1 else 0)) +
        iid P x * (blockW W x y * (if n * info W P + n * δ ≤ ∑ i, dens W P (x i) (y i)
          then 1 else 0)) := by
      intro x y
      have hp := ind_pass_le hW0 hP0 θ x y
      have hw0 : 0 ≤ iid P x * blockW W x y :=
        mul_nonneg (iid_nonneg hP0 x) (blockW_nonneg hW0 x y)
      have hθe : θ = n * info W P + n * δ := by rw [hθ]; ring
      rw [hθe] at hp
      have hI1 : (if n * (D + δ) < ∑ i, d (x i) (y i) then (1 : ℝ) else 0) ≤
          (if n * meanD d W P + n * δ ≤ ∑ i, d (x i) (y i) then 1 else 0) := by
        split_ifs with h1 h2 h2
        · exact le_rfl
        · exfalso
          apply h2
          have := mul_le_mul_of_nonneg_left hD hn0.le
          linarith
        · norm_num
        · exact le_rfl
      have hsp : (if T x y then (0 : ℝ) else 1) ≤
          (if n * (D + δ) < ∑ i, d (x i) (y i) then 1 else 0) +
            (if pass (blockW W) (iid P) (n * info W P + n * δ) x y then 1 else 0) := by
        by_cases hTxy : T x y
        · simp only [hTxy, ↓reduceIte]
          split_ifs <;> norm_num
        · simp only [hTxy, ↓reduceIte]
          simp only [hT, not_and_or, not_le, not_not, hθe] at hTxy
          rcases hTxy with h | h
          · simp only [h, ↓reduceIte]
            split_ifs <;> norm_num
          · simp only [h, ↓reduceIte]
            split_ifs <;> norm_num
      calc iid P x * (blockW W x y * (if T x y then (0 : ℝ) else 1))
          = iid P x * blockW W x y * (if T x y then (0 : ℝ) else 1) := by ring
        _ ≤ iid P x * blockW W x y * ((if n * (D + δ) < ∑ i, d (x i) (y i) then 1 else 0) +
            (if pass (blockW W) (iid P) (n * info W P + n * δ) x y then 1 else 0)) :=
          mul_le_mul_of_nonneg_left hsp hw0
        _ = iid P x * blockW W x y * (if n * (D + δ) < ∑ i, d (x i) (y i) then 1 else 0) +
            iid P x * blockW W x y *
              (if pass (blockW W) (iid P) (n * info W P + n * δ) x y then 1 else 0) := by ring
        _ ≤ iid P x * blockW W x y *
              (if n * meanD d W P + n * δ ≤ ∑ i, d (x i) (y i) then 1 else 0) +
            iid P x * blockW W x y * (if n * info W P + n * δ ≤ ∑ i, dens W P (x i) (y i)
              then 1 else 0) := add_le_add (mul_le_mul_of_nonneg_left hI1 hw0) hp
        _ = _ := by ring
    have hA := iid_upper (ι := ι) hr0 hr1 (fun z => d z.1 z.2) hδ hn
    have hB := iid_upper (ι := ι) hr0 hr1 (fun z => dens W P z.1 z.2) hδ hn
    have hmd : ∑ z, r z * d z.1 z.2 = meanD d W P := rfl
    have hmi : ∑ z, r z * dens W P z.1 z.2 = info W P := sum_dens W P
    simp only [hmd, hmi] at hA hB
    rw [← sum_pair_block (P := P) (W := W) (fun x y =>
      if n * meanD d W P + n * δ ≤ ∑ i, d (x i) (y i) then (1 : ℝ) else 0)] at hA
    rw [← sum_pair_block (P := P) (W := W) (fun x y =>
      if n * info W P + n * δ ≤ ∑ i, dens W P (x i) (y i) then (1 : ℝ) else 0)] at hB
    rw [add_div]
    refine le_trans ?_ (add_le_add hA hB)
    simp only [mul_sum, ← sum_add_distrib]
    exact sum_le_sum fun x _ => sum_le_sum fun y _ => hsplit x y
  · -- the covering failure
    refine exp_le_exp.2 (neg_le_neg ?_)
    calc exp (n * δ) = exp (-θ) * exp (n * (info W P + 2 * δ)) := by
          rw [← exp_add, hθ]
          congr 1
          ring
      _ ≤ exp (-θ) * Fintype.card M := mul_le_mul_of_nonneg_left hM (exp_pos _).le

end Block

end DiscreteEntropy
