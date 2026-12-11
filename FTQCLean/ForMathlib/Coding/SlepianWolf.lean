/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.SteinLemma

/-!
# The Slepian–Wolf theorem (achievability)

Two correlated sources `X` and `Y`, with joint law `p` on `A × B`, are compressed separately
into `K₁` and `K₂` bins and decoded jointly.  Random binning shows that the error probability
tends to zero as soon as `log K₁ > n H(X | Y)`, `log K₂ > n H(Y | X)` and
`log (K₁ K₂) > n H(X, Y)`.

* `DiscreteEntropy.exists_sw_oneShot`: for any set `T` of pairs, some pair of binnings, decoded
  by "a pair of `T` in the received bins", errs with probability at most
  `P(Tᶜ) + L₁ / K₁ + L₂ / K₂ + |T| / (K₁ K₂)`, where `L₁` and `L₂` bound the fibres of `T`.
* `DiscreteEntropy.pr_heavy_le`: sequences with `Pⁿ(x) > e^{-n (H - δ)}` have probability at most
  `Var / (n δ²)`.
* `DiscreteEntropy.slepian_wolf`: the block bound with the jointly typical set.
* `DiscreteEntropy.slepian_wolf_rates`: at rates `H(X|Y) + 3δ`, `H(Y|X) + 3δ`, `H(X,Y) + 2δ`
  the error is at most `V / (n δ²) + 3 e^{-n δ}`.
-/

open Finset Real

namespace DiscreteEntropy

/-- The uniform law on `Fin K`. -/
noncomputable def unifK (K : ℕ) (_ : Fin K) : ℝ := (K : ℝ)⁻¹

theorem sum_unifK {K : ℕ} (hK : 0 < K) : ∑ i : Fin K, unifK K i = 1 := by
  simp only [unifK, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by exact_mod_cast hK.ne')

/-- Two distinct points collide under a uniformly random binning with probability `1 / K`. -/
theorem sum_iid_unif_coll {M : Type*} [Fintype M] [DecidableEq M] {K : ℕ} (hK : 0 < K)
    (a a' : M) :
    ∑ b : M → Fin K, iid (unifK K) b * (if b a = b a' then 1 else 0) =
      if a = a' then 1 else (K : ℝ)⁻¹ := by
  split_ifs with h
  · subst h
    simp only [↓reduceIte, mul_one]
    exact sum_iid (sum_unifK hK)
  · rw [sum_iid_mul_two (sum_unifK hK) h (fun u v => if u = v then (1 : ℝ) else 0)]
    simp only [unifK, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ↓reduceIte, sum_const,
      card_univ, Fintype.card_fin, nsmul_eq_mul]
    have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
    field_simp

section OneShot

variable {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] {K₁ K₂ : ℕ}

/-- The binning decoder: output some pair of `T` in the received bins. -/
noncomputable def swDec (T : Finset (A × B)) (b₁ : A → Fin K₁) (b₂ : B → Fin K₂) (z₀ : A × B)
    (ij : Fin K₁ × Fin K₂) : A × B :=
  open scoped Classical in
  if h : ∃ z ∈ T, b₁ z.1 = ij.1 ∧ b₂ z.2 = ij.2 then h.choose else z₀

omit [Fintype A] [Fintype B] in
theorem ind_swDec_le (T : Finset (A × B)) (b₁ : A → Fin K₁) (b₂ : B → Fin K₂) (z₀ z : A × B) :
    (if swDec T b₁ b₂ z₀ (b₁ z.1, b₂ z.2) ≠ z then (1 : ℝ) else 0) ≤
      (if z ∈ T then 0 else 1) + ∑ v ∈ T.erase z,
        (if b₁ v.1 = b₁ z.1 then 1 else 0) * (if b₂ v.2 = b₂ z.2 then 1 else 0) := by
  have hS : 0 ≤ ∑ v ∈ T.erase z,
      (if b₁ v.1 = b₁ z.1 then (1 : ℝ) else 0) * (if b₂ v.2 = b₂ z.2 then 1 else 0) :=
    sum_nonneg fun _ _ => by split_ifs <;> norm_num
  have hL : (if swDec T b₁ b₂ z₀ (b₁ z.1, b₂ z.2) ≠ z then (1 : ℝ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  by_cases hz : z ∈ T
  · by_cases hother : ∃ v ∈ T.erase z, b₁ v.1 = b₁ z.1 ∧ b₂ v.2 = b₂ z.2
    · obtain ⟨v, hv, h1, h2⟩ := hother
      have : 1 ≤ ∑ v ∈ T.erase z,
          (if b₁ v.1 = b₁ z.1 then (1 : ℝ) else 0) * (if b₂ v.2 = b₂ z.2 then 1 else 0) := by
        refine le_trans (le_of_eq ?_) (single_le_sum (f := fun v =>
          (if b₁ v.1 = b₁ z.1 then (1 : ℝ) else 0) * (if b₂ v.2 = b₂ z.2 then 1 else 0))
          (fun _ _ => by split_ifs <;> norm_num) hv)
        simp [h1, h2]
      simp only [hz, ↓reduceIte, zero_add]
      linarith
    · push Not at hother
      have hex : ∃ v ∈ T, b₁ v.1 = (b₁ z.1, b₂ z.2).1 ∧ b₂ v.2 = (b₁ z.1, b₂ z.2).2 :=
        ⟨z, hz, rfl, rfl⟩
      have hdec : swDec T b₁ b₂ z₀ (b₁ z.1, b₂ z.2) = z := by
        unfold swDec
        split_ifs
        by_contra hne
        obtain ⟨hm, h1, h2⟩ := hex.choose_spec
        exact hother _ (mem_erase.2 ⟨hne, hm⟩) h1 h2
      simp only [hdec, ne_eq, not_true_eq_false, ↓reduceIte, hz, zero_add]
      exact hS
  · simp only [hz, ↓reduceIte]
    linarith

/-- **One-shot Slepian–Wolf bound.** For any set `T` of pairs whose fibres have at most `L₁`
(over a fixed `y`) and `L₂` (over a fixed `x`) points, some binnings `b₁, b₂` with the decoder
`swDec T` err with probability at most `P(Tᶜ) + L₁ / K₁ + L₂ / K₂ + |T| / (K₁ K₂)`. -/
theorem exists_sw_oneShot {p : A × B → ℝ} (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1)
    (T : Finset (A × B)) (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) (z₀ : A × B) {L₁ L₂ : ℝ}
    (hL₁ : ∀ y, (#(T.filter fun v => v.2 = y) : ℝ) ≤ L₁)
    (hL₂ : ∀ x, (#(T.filter fun v => v.1 = x) : ℝ) ≤ L₂) :
    ∃ b₁ : A → Fin K₁, ∃ b₂ : B → Fin K₂,
      ∑ z, p z * (if swDec T b₁ b₂ z₀ (b₁ z.1, b₂ z.2) ≠ z then 1 else 0) ≤
        ∑ z ∈ univ.filter (· ∉ T), p z + (L₁ / K₁ + L₂ / K₂ + #T / (K₁ * K₂)) := by
  classical
  set w : (A → Fin K₁) × (B → Fin K₂) → ℝ := fun b => iid (unifK K₁) b.1 * iid (unifK K₂) b.2
    with hw
  have hu₁ : ∀ i, 0 ≤ unifK K₁ i := fun _ => by unfold unifK; positivity
  have hu₂ : ∀ i, 0 ≤ unifK K₂ i := fun _ => by unfold unifK; positivity
  have hw0 : ∀ b, 0 ≤ w b := fun b => mul_nonneg (iid_nonneg hu₁ _) (iid_nonneg hu₂ _)
  have hw1 : ∑ b, w b = 1 := by
    rw [Fintype.sum_prod_type]
    simp only [hw, ← mul_sum, sum_iid (sum_unifK hK₂), mul_one]
    exact sum_iid (sum_unifK hK₁)
  have hk₁ : (0 : ℝ) ≤ (K₁ : ℝ)⁻¹ := by positivity
  have hk₂ : (0 : ℝ) ≤ (K₂ : ℝ)⁻¹ := by positivity
  -- the collision probability of two pairs
  have hE : ∀ v z : A × B, ∑ b, w b * ((if b.1 v.1 = b.1 z.1 then (1 : ℝ) else 0) *
      (if b.2 v.2 = b.2 z.2 then 1 else 0)) =
      (if v.1 = z.1 then 1 else (K₁ : ℝ)⁻¹) * (if v.2 = z.2 then 1 else (K₂ : ℝ)⁻¹) := by
    intro v z
    rw [Fintype.sum_prod_type, ← sum_iid_unif_coll hK₁ v.1 z.1, ← sum_iid_unif_coll hK₂ v.2 z.2,
      sum_mul_sum]
    refine sum_congr rfl fun b₁ _ => sum_congr rfl fun b₂ _ => ?_
    simp only [hw]
    ring
  have hc : ∀ v z : A × B, v ≠ z →
      (if v.1 = z.1 then 1 else (K₁ : ℝ)⁻¹) * (if v.2 = z.2 then 1 else (K₂ : ℝ)⁻¹) ≤
        (if v.2 = z.2 then (K₁ : ℝ)⁻¹ else 0) + (if v.1 = z.1 then (K₂ : ℝ)⁻¹ else 0) +
          (K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹ := by
    intro v z hvz
    split_ifs <;>
      first
      | exact absurd (Prod.ext ‹v.1 = z.1› ‹v.2 = z.2›) hvz
      | nlinarith [mul_nonneg hk₁ hk₂]
  -- the expected number of confusable pairs
  have hconf : ∀ z : A × B, ∑ v ∈ T.erase z,
      (if v.1 = z.1 then 1 else (K₁ : ℝ)⁻¹) * (if v.2 = z.2 then 1 else (K₂ : ℝ)⁻¹) ≤
        L₁ / K₁ + L₂ / K₂ + #T / (K₁ * K₂) := by
    intro z
    calc ∑ v ∈ T.erase z,
          (if v.1 = z.1 then 1 else (K₁ : ℝ)⁻¹) * (if v.2 = z.2 then 1 else (K₂ : ℝ)⁻¹)
        ≤ ∑ v ∈ T.erase z, ((if v.2 = z.2 then (K₁ : ℝ)⁻¹ else 0) +
            (if v.1 = z.1 then (K₂ : ℝ)⁻¹ else 0) + (K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹) :=
          sum_le_sum fun v hv => hc v z (ne_of_mem_erase hv)
      _ ≤ ∑ v ∈ T, ((if v.2 = z.2 then (K₁ : ℝ)⁻¹ else 0) +
            (if v.1 = z.1 then (K₂ : ℝ)⁻¹ else 0) + (K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹) :=
          sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun v _ _ => by
            split_ifs <;> positivity
      _ = #(T.filter fun v => v.2 = z.2) * (K₁ : ℝ)⁻¹ +
            #(T.filter fun v => v.1 = z.1) * (K₂ : ℝ)⁻¹ + #T * ((K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹) := by
          rw [sum_add_distrib, sum_add_distrib, ← sum_filter, ← sum_filter, sum_const, sum_const,
            sum_const, nsmul_eq_mul, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ L₁ * (K₁ : ℝ)⁻¹ + L₂ * (K₂ : ℝ)⁻¹ + #T * ((K₁ : ℝ)⁻¹ * (K₂ : ℝ)⁻¹) := by
          gcongr
          · exact hL₁ _
          · exact hL₂ _
      _ = L₁ / K₁ + L₂ / K₂ + #T / (K₁ * K₂) := by
          rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
  set Bd := L₁ / K₁ + L₂ / K₂ + #T / (K₁ * K₂)
  obtain ⟨b, hb⟩ := exists_le_of_sum_le hw0 hw1 (F := fun b => ∑ z, p z *
    (if swDec T b.1 b.2 z₀ (b.1 z.1, b.2 z.2) ≠ z then 1 else 0))
    (B := ∑ z ∈ univ.filter (· ∉ T), p z + Bd) (by
      calc ∑ b, w b * ∑ z, p z * (if swDec T b.1 b.2 z₀ (b.1 z.1, b.2 z.2) ≠ z then 1 else 0)
          ≤ ∑ b, w b * ∑ z, p z * ((if z ∈ T then 0 else 1) + ∑ v ∈ T.erase z,
              (if b.1 v.1 = b.1 z.1 then 1 else 0) * (if b.2 v.2 = b.2 z.2 then 1 else 0)) :=
            sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_left (ind_swDec_le T b.1 b.2 z₀ z) (hp0 z)) (hw0 b)
        _ = ∑ z, p z * ((if z ∈ T then 0 else 1) + ∑ v ∈ T.erase z,
              (if v.1 = z.1 then 1 else (K₁ : ℝ)⁻¹) * (if v.2 = z.2 then 1 else (K₂ : ℝ)⁻¹)) := by
            simp only [mul_sum]
            rw [sum_comm]
            refine sum_congr rfl fun z _ => ?_
            simp only [mul_add, sum_add_distrib, mul_sum]
            congr 1
            · rw [← sum_mul, hw1, one_mul]
            · rw [sum_comm]
              refine sum_congr rfl fun v _ => ?_
              rw [← hE v z, mul_sum]
              refine sum_congr rfl fun b _ => ?_
              ring
        _ ≤ ∑ z, p z * ((if z ∈ T then 0 else 1) + Bd) :=
            sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (add_le_add le_rfl (hconf z)) (hp0 z)
        _ = ∑ z ∈ univ.filter (· ∉ T), p z + Bd := by
            simp only [mul_add, sum_add_distrib, ← sum_mul, hp1, one_mul, sum_filter]
            congr 1
            refine sum_congr rfl fun z _ => ?_
            split_ifs <;> simp)
  exact ⟨b.1, b.2, hb⟩

end OneShot

section Tails

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι] {P : α → ℝ}

/-- Sequences of too high probability: `Pⁿ(x) > e^{-n (H - δ)}` has probability at most
`Var / (n δ²)`. -/
theorem pr_heavy_le (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) :
    ∑ x : ι → α, iid P x * (if exp (-(Fintype.card ι * (H P - δ))) < iid P x then 1 else 0) ≤
      varLog P / (Fintype.card ι * δ ^ 2) := by
  have htail := iid_tail (ι := ι) hP0 hP1 (fun a => -log (P a)) hδ hn
  have hmean : ∑ a, P a * -log (P a) = H P := sum_mul_neg_log P
  have hvar : ∑ a, P a * (-log (P a) - ∑ a, P a * -log (P a)) ^ 2 = varLog P := by
    rw [hmean, varLog]
  rw [hvar, hmean] at htail
  refine le_trans (sum_le_sum fun x _ => ?_) htail
  refine mul_le_mul_of_nonneg_left ?_ (iid_nonneg hP0 x)
  split_ifs with h1 h2
  · exact le_rfl
  · exfalso
    apply h2
    have h0 : 0 < iid P x := (exp_pos _).trans h1
    obtain ⟨-, hlog⟩ := log_iid hP0 h0
    have := log_lt_log (exp_pos _) h1
    rw [log_exp, hlog] at this
    simp only [sum_neg_distrib]
    linarith
  · norm_num
  · exact le_rfl

/-- Sequences of too low probability: `Pⁿ(x) < e^{-n (H + δ)}` has probability at most
`Var / (n δ²)`. -/
theorem pr_light_le (hP0 : ∀ a, 0 ≤ P a) (hP1 : ∑ a, P a = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) :
    ∑ x : ι → α, iid P x * (if iid P x < exp (-(Fintype.card ι * (H P + δ))) then 1 else 0) ≤
      varLog P / (Fintype.card ι * δ ^ 2) := by
  classical
  have h := pr_typical_ge (ι := ι) hP0 hP1 hδ hn
  have hsplit := sum_filter_add_sum_filter_not univ (fun x => x ∈ typical (ι := ι) P δ)
    (fun x => iid P x)
  rw [sum_iid hP1, filter_mem_eq_inter, univ_inter] at hsplit
  have heq : ∑ x : ι → α, iid P x *
      (if iid P x < exp (-(Fintype.card ι * (H P + δ))) then 1 else 0) =
      ∑ x ∈ univ.filter (fun x => x ∉ typical (ι := ι) P δ), iid P x := by
    rw [sum_filter]
    refine sum_congr rfl fun x _ => ?_
    simp only [typical, mem_filter, mem_univ, true_and, not_le, mul_ite, mul_one, mul_zero]
  linarith

end Tails

section Block

variable {A B ι : Type*} [Fintype A] [Fintype B] [Fintype ι] [DecidableEq A] [DecidableEq B]
  [DecidableEq ι] {p : A × B → ℝ}

/-- The first marginal. -/
def margX (p : A × B → ℝ) (a : A) : ℝ := ∑ b, p (a, b)

/-- The second marginal. -/
def margY (p : A × B → ℝ) (b : B) : ℝ := ∑ a, p (a, b)

/-- The law of `n` independent pairs, as a law on pairs of sequences. -/
def pairLaw (p : A × B → ℝ) (z : (ι → A) × (ι → B)) : ℝ := ∏ i, p (z.1 i, z.2 i)

omit [Fintype A] [DecidableEq A] [DecidableEq B] [DecidableEq ι] in
theorem margX_nonneg (hp0 : ∀ z, 0 ≤ p z) (a : A) : 0 ≤ margX p a :=
  sum_nonneg fun _ _ => hp0 _

omit [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq ι] in
theorem margY_nonneg (hp0 : ∀ z, 0 ≤ p z) (b : B) : 0 ≤ margY p b :=
  sum_nonneg fun _ _ => hp0 _

omit [DecidableEq A] [DecidableEq B] [DecidableEq ι] in
theorem sum_margX (hp1 : ∑ z, p z = 1) : ∑ a, margX p a = 1 := by
  rw [← hp1, Fintype.sum_prod_type]
  rfl

omit [DecidableEq A] [DecidableEq B] [DecidableEq ι] in
theorem sum_margY (hp1 : ∑ z, p z = 1) : ∑ b, margY p b = 1 := by
  rw [← hp1, Fintype.sum_prod_type, sum_comm]
  rfl

omit [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [DecidableEq ι] in
theorem pairLaw_nonneg (hp0 : ∀ z, 0 ≤ p z) (z : (ι → A) × (ι → B)) : 0 ≤ pairLaw p z :=
  prod_nonneg fun _ _ => hp0 _

omit [Fintype A] [DecidableEq A] [DecidableEq B] in
theorem sum_pairLaw_fst (x : ι → A) : ∑ y, pairLaw p (x, y) = iid (margX p) x := by
  unfold pairLaw iid margX
  exact (Fintype.prod_sum (fun i b => p (x i, b))).symm

omit [Fintype B] [DecidableEq A] [DecidableEq B] in
theorem sum_pairLaw_snd (y : ι → B) : ∑ x, pairLaw p (x, y) = iid (margY p) y := by
  unfold pairLaw iid margY
  exact (Fintype.prod_sum (fun i a => p (a, y i))).symm

omit [DecidableEq A] [DecidableEq B] in
theorem sum_pairLaw (hp1 : ∑ z, p z = 1) : ∑ z, pairLaw (ι := ι) p z = 1 := by
  rw [Fintype.sum_prod_type, sum_comm]
  simp only [sum_pairLaw_snd]
  exact sum_iid (sum_margY hp1)

omit [DecidableEq A] [DecidableEq B] in
/-- Pairs of sequences are sequences of pairs. -/
theorem sum_pairLaw_eq (G : (ι → A) × (ι → B) → ℝ) :
    ∑ z, pairLaw p z * G z =
      ∑ w : ι → A × B, iid p w * G (fun i => (w i).1, fun i => (w i).2) := by
  rw [← (Equiv.arrowProdEquivProdArrow ι (fun _ => A) (fun _ => B)).sum_comp]
  refine sum_congr rfl fun w _ => ?_
  simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_mk, pairLaw, iid]

omit [DecidableEq A] [DecidableEq B] in
theorem sum_pairLaw_mul_fst (G : (ι → A) → ℝ) :
    ∑ z, pairLaw p z * G z.1 = ∑ x, iid (margX p) x * G x := by
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  dsimp only
  rw [← sum_mul, sum_pairLaw_fst]

omit [DecidableEq A] [DecidableEq B] in
theorem sum_pairLaw_mul_snd (G : (ι → B) → ℝ) :
    ∑ z, pairLaw p z * G z.2 = ∑ y, iid (margY p) y * G y := by
  rw [Fintype.sum_prod_type, sum_comm]
  refine sum_congr rfl fun y _ => ?_
  dsimp only
  rw [← sum_mul, sum_pairLaw_snd]

/-- The jointly typical pairs. -/
noncomputable def swTyp (p : A × B → ℝ) (δ : ℝ) : Finset ((ι → A) × (ι → B)) :=
  univ.filter fun z => exp (-(Fintype.card ι * (H p + δ))) ≤ pairLaw p z ∧
    iid (margX p) z.1 ≤ exp (-(Fintype.card ι * (H (margX p) - δ))) ∧
    iid (margY p) z.2 ≤ exp (-(Fintype.card ι * (H (margY p) - δ)))

omit [DecidableEq A] [DecidableEq B] in
theorem card_swTyp_le (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) (δ : ℝ) :
    (#(swTyp (ι := ι) p δ) : ℝ) ≤ exp (Fintype.card ι * (H p + δ)) := by
  have h : #(swTyp (ι := ι) p δ) * exp (-(Fintype.card ι * (H p + δ))) ≤ 1 := by
    calc #(swTyp (ι := ι) p δ) * exp (-(Fintype.card ι * (H p + δ)))
        = ∑ _z ∈ swTyp (ι := ι) p δ, exp (-(Fintype.card ι * (H p + δ))) := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ z ∈ swTyp (ι := ι) p δ, pairLaw p z :=
          sum_le_sum fun z hz => (mem_filter.1 hz).2.1
      _ ≤ ∑ z, pairLaw (ι := ι) p z :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => pairLaw_nonneg hp0 z
      _ = 1 := sum_pairLaw hp1
  rw [exp_neg, ← div_eq_mul_inv, div_le_one (exp_pos _)] at h
  exact h

omit [DecidableEq A] in
theorem card_fiber_snd_le (hp0 : ∀ z, 0 ≤ p z) (δ : ℝ) (y : ι → B) :
    (#((swTyp (ι := ι) p δ).filter fun v => v.2 = y) : ℝ) ≤
      exp (Fintype.card ι * (H p - H (margY p) + 2 * δ)) := by
  set F := (swTyp (ι := ι) p δ).filter fun v => v.2 = y
  rcases F.eq_empty_or_nonempty with hF | ⟨z, hz⟩
  · rw [hF, card_empty, Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨hzT, hzy⟩ := mem_filter.1 hz
  have hY := (mem_filter.1 hzT).2.2.2
  rw [hzy] at hY
  have h : #F * exp (-(Fintype.card ι * (H p + δ))) ≤
      exp (-(Fintype.card ι * (H (margY p) - δ))) := by
    calc #F * exp (-(Fintype.card ι * (H p + δ)))
        = ∑ _v ∈ F, exp (-(Fintype.card ι * (H p + δ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ F, pairLaw p v := sum_le_sum fun v hv => (mem_filter.1 (mem_filter.1 hv).1).2.1
      _ = ∑ v ∈ swTyp (ι := ι) p δ, if v.2 = y then pairLaw p v else 0 := sum_filter _ _
      _ ≤ ∑ v, if v.2 = y then pairLaw p v else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
            split_ifs
            · exact pairLaw_nonneg hp0 v
            · exact le_rfl
      _ = ∑ x, pairLaw p (x, y) := by
          rw [Fintype.sum_prod_type]
          simp only [sum_ite_eq', mem_univ, ↓reduceIte]
      _ = iid (margY p) y := sum_pairLaw_snd y
      _ ≤ _ := hY
  calc (#F : ℝ) = #F * exp (-(Fintype.card ι * (H p + δ))) *
        exp (Fintype.card ι * (H p + δ)) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ exp (-(Fintype.card ι * (H (margY p) - δ))) * exp (Fintype.card ι * (H p + δ)) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

omit [DecidableEq B] in
theorem card_fiber_fst_le (hp0 : ∀ z, 0 ≤ p z) (δ : ℝ) (x : ι → A) :
    (#((swTyp (ι := ι) p δ).filter fun v => v.1 = x) : ℝ) ≤
      exp (Fintype.card ι * (H p - H (margX p) + 2 * δ)) := by
  set F := (swTyp (ι := ι) p δ).filter fun v => v.1 = x
  rcases F.eq_empty_or_nonempty with hF | ⟨z, hz⟩
  · rw [hF, card_empty, Nat.cast_zero]
    exact (exp_pos _).le
  obtain ⟨hzT, hzx⟩ := mem_filter.1 hz
  have hX := (mem_filter.1 hzT).2.2.1
  rw [hzx] at hX
  have h : #F * exp (-(Fintype.card ι * (H p + δ))) ≤
      exp (-(Fintype.card ι * (H (margX p) - δ))) := by
    calc #F * exp (-(Fintype.card ι * (H p + δ)))
        = ∑ _v ∈ F, exp (-(Fintype.card ι * (H p + δ))) := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ v ∈ F, pairLaw p v := sum_le_sum fun v hv => (mem_filter.1 (mem_filter.1 hv).1).2.1
      _ = ∑ v ∈ swTyp (ι := ι) p δ, if v.1 = x then pairLaw p v else 0 := sum_filter _ _
      _ ≤ ∑ v, if v.1 = x then pairLaw p v else 0 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ => by
            split_ifs
            · exact pairLaw_nonneg hp0 v
            · exact le_rfl
      _ = ∑ y, pairLaw p (x, y) := by
          rw [Fintype.sum_prod_type, sum_eq_single x]
          · simp only [↓reduceIte]
          · intro b _ hb
            simp only [hb, ↓reduceIte, sum_const_zero]
          · intro h
            exact absurd (mem_univ x) h
      _ = iid (margX p) x := sum_pairLaw_fst x
      _ ≤ _ := hX
  calc (#F : ℝ) = #F * exp (-(Fintype.card ι * (H p + δ))) *
        exp (Fintype.card ι * (H p + δ)) := by
        rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    _ ≤ exp (-(Fintype.card ι * (H (margX p) - δ))) * exp (Fintype.card ι * (H p + δ)) :=
        mul_le_mul_of_nonneg_right h (exp_pos _).le
    _ = _ := by
        rw [← exp_add]
        congr 1
        ring

/-- The jointly typical set has probability at least `1 - V / (n δ²)`, where `V` is the sum of
the three log-variances. -/
theorem pr_not_swTyp_le (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) :
    ∑ z ∈ univ.filter (· ∉ swTyp (ι := ι) p δ), pairLaw p z ≤
      (varLog p + varLog (margX p) + varLog (margY p)) / (Fintype.card ι * δ ^ 2) := by
  set n : ℝ := (Fintype.card ι : ℝ) with hn_def
  have h1 := pr_light_le (ι := ι) hp0 hp1 hδ hn
  have h2 := pr_heavy_le (ι := ι) (margX_nonneg hp0) (sum_margX hp1) hδ hn
  have h3 := pr_heavy_le (ι := ι) (margY_nonneg hp0) (sum_margY hp1) hδ hn
  rw [← sum_pairLaw_mul_fst (p := p)
    (fun x => if exp (-(n * (H (margX p) - δ))) < iid (margX p) x then (1 : ℝ) else 0)] at h2
  rw [← sum_pairLaw_mul_snd (p := p)
    (fun y => if exp (-(n * (H (margY p) - δ))) < iid (margY p) y then (1 : ℝ) else 0)] at h3
  have h1' : ∑ z : (ι → A) × (ι → B), pairLaw p z *
      (if pairLaw p z < exp (-(n * (H p + δ))) then (1 : ℝ) else 0) ≤ varLog p / (n * δ ^ 2) := by
    rw [sum_pairLaw_eq (p := p)
      (fun z : (ι → A) × (ι → B) => if pairLaw p z < exp (-(n * (H p + δ))) then 1 else 0)]
    refine le_trans (le_of_eq (sum_congr rfl fun w _ => ?_)) h1
    have : pairLaw p (fun i => (w i).1, fun i => (w i).2) = iid p w := by
      simp only [pairLaw, iid]
    rw [this]
  rw [add_div, add_div]
  refine le_trans ?_ (add_le_add (add_le_add h1' h2) h3)
  rw [sum_filter, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  have hz0 := pairLaw_nonneg (ι := ι) hp0 z
  by_cases hz : z ∈ swTyp (ι := ι) p δ
  · simp only [hz, not_true_eq_false, ↓reduceIte]
    positivity
  · simp only [hz, not_false_eq_true, ↓reduceIte]
    simp only [swTyp, mem_filter, mem_univ, true_and, not_and_or, not_le, ← hn_def] at hz
    rcases hz with hz | hz | hz
    · simp only [hz, ↓reduceIte, mul_one]
      have : 0 ≤ pairLaw p z * (if exp (-(n * (H (margX p) - δ))) < iid (margX p) z.1
          then (1 : ℝ) else 0) + pairLaw p z * (if exp (-(n * (H (margY p) - δ))) <
            iid (margY p) z.2 then (1 : ℝ) else 0) := by positivity
      linarith
    · simp only [hz, ↓reduceIte, mul_one]
      have : 0 ≤ pairLaw p z * (if pairLaw p z < exp (-(n * (H p + δ))) then (1 : ℝ) else 0) +
          pairLaw p z * (if exp (-(n * (H (margY p) - δ))) < iid (margY p) z.2
            then (1 : ℝ) else 0) := by positivity
      linarith
    · simp only [hz, ↓reduceIte, mul_one]
      have : 0 ≤ pairLaw p z * (if pairLaw p z < exp (-(n * (H p + δ))) then (1 : ℝ) else 0) +
          pairLaw p z * (if exp (-(n * (H (margX p) - δ))) < iid (margX p) z.1
            then (1 : ℝ) else 0) := by positivity
      linarith

/-- **The Slepian–Wolf theorem (achievability).** Binning `Xⁿ` into `K₁` and `Yⁿ` into `K₂`
bins and decoding to a jointly typical pair errs with probability at most
`V / (n δ²) + e^{n (H(X|Y) + 2δ)} / K₁ + e^{n (H(Y|X) + 2δ)} / K₂ + e^{n (H(X,Y) + δ)} / (K₁ K₂)`
for suitable binnings. -/
theorem slepian_wolf (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂) :
    ∃ e₁ : (ι → A) → Fin K₁, ∃ e₂ : (ι → B) → Fin K₂,
      ∃ d : Fin K₁ × Fin K₂ → (ι → A) × (ι → B),
        ∑ z, pairLaw p z * (if d (e₁ z.1, e₂ z.2) ≠ z then 1 else 0) ≤
          (varLog p + varLog (margX p) + varLog (margY p)) / (Fintype.card ι * δ ^ 2) +
            (exp (Fintype.card ι * (H p - H (margY p) + 2 * δ)) / K₁ +
              exp (Fintype.card ι * (H p - H (margX p) + 2 * δ)) / K₂ +
              exp (Fintype.card ι * (H p + δ)) / (K₁ * K₂)) := by
  classical
  obtain ⟨a₀, b₀⟩ : Nonempty (A × B) := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp at hp1
  obtain ⟨b₁, b₂, hb⟩ := exists_sw_oneShot (pairLaw_nonneg (ι := ι) hp0) (sum_pairLaw hp1)
    (swTyp p δ) hK₁ hK₂ (fun _ => a₀, fun _ => b₀) (card_fiber_snd_le hp0 δ)
    (card_fiber_fst_le hp0 δ)
  refine ⟨b₁, b₂, swDec (swTyp p δ) b₁ b₂ (fun _ => a₀, fun _ => b₀), hb.trans ?_⟩
  have hK : (0 : ℝ) < K₁ * K₂ := by positivity
  gcongr
  · exact pr_not_swTyp_le hp0 hp1 hδ hn
  · exact card_swTyp_le hp0 hp1 δ

/-- **Slepian–Wolf at rates above the entropies.** If `K₁ ≥ e^{n (H(X|Y) + 3δ)}`,
`K₂ ≥ e^{n (H(Y|X) + 3δ)}` and `K₁ K₂ ≥ e^{n (H(X,Y) + 2δ)}`, the error is at most
`V / (n δ²) + 3 e^{-n δ}`. -/
theorem slepian_wolf_rates (hp0 : ∀ z, 0 ≤ p z) (hp1 : ∑ z, p z = 1) {δ : ℝ} (hδ : 0 < δ)
    (hn : 0 < Fintype.card ι) {K₁ K₂ : ℕ} (hK₁ : 0 < K₁) (hK₂ : 0 < K₂)
    (h₁ : exp (Fintype.card ι * (H p - H (margY p) + 3 * δ)) ≤ K₁)
    (h₂ : exp (Fintype.card ι * (H p - H (margX p) + 3 * δ)) ≤ K₂)
    (h₁₂ : exp (Fintype.card ι * (H p + 2 * δ)) ≤ (K₁ : ℝ) * K₂) :
    ∃ e₁ : (ι → A) → Fin K₁, ∃ e₂ : (ι → B) → Fin K₂,
      ∃ d : Fin K₁ × Fin K₂ → (ι → A) × (ι → B),
        ∑ z, pairLaw p z * (if d (e₁ z.1, e₂ z.2) ≠ z then 1 else 0) ≤
          (varLog p + varLog (margX p) + varLog (margY p)) / (Fintype.card ι * δ ^ 2) +
            3 * exp (-(Fintype.card ι * δ)) := by
  obtain ⟨e₁, e₂, d, h⟩ := slepian_wolf (ι := ι) hp0 hp1 hδ hn hK₁ hK₂
  refine ⟨e₁, e₂, d, h.trans ?_⟩
  set n : ℝ := (Fintype.card ι : ℝ)
  have key : ∀ (u c : ℝ), exp (n * (u + 3 * δ)) ≤ c → exp (n * (u + 2 * δ)) / c ≤
      exp (-(n * δ)) := by
    intro u c hc
    have hc0 : 0 < c := (exp_pos _).trans_le hc
    rw [div_le_iff₀ hc0]
    calc exp (n * (u + 2 * δ)) = exp (-(n * δ)) * exp (n * (u + 3 * δ)) := by
          rw [← exp_add]
          congr 1
          ring
      _ ≤ exp (-(n * δ)) * c := mul_le_mul_of_nonneg_left hc (exp_pos _).le
  have k₁ := key _ _ h₁
  have k₂ := key _ _ h₂
  have k₃ : exp (n * (H p + δ)) / (K₁ * K₂) ≤ exp (-(n * δ)) := by
    have := key (H p - δ) ((K₁ : ℝ) * K₂) (by
      convert h₁₂ using 3
      ring)
    convert this using 3
    ring
  linarith

end Block

end DiscreteEntropy
