/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.Shearer

/-!
# The weak converse of the channel coding theorem

A discrete memoryless channel `W : α → β → ℝ` maps each input letter `a` to a distribution
`W a` on output letters. For an input distribution `ρ`, the mutual information between input and
output is `I(ρ; W) = H(ρ W) - ∑ₐ ρ(a) H(W a)`.

Take a block code with messages `M`, encoder `f : M → ι → α` and decoder `g : (ι → β) → M`, and
send a uniformly random message through `n = |ι|` independent uses of `W`. If every input
distribution has `I(ρ; W) ≤ C`, then the error probability `Pₑ` satisfies

`(1 - Pₑ) log |M| ≤ n C + log 2`.

So a rate above `C` forces `Pₑ` away from `0`.

**Proof.** Let `p` be the joint law of the message `m` and the received word `y`.
* The message is uniform, so `H(m) = log |M|`.
* By memorylessness, `H(m, y) = log |M| + ∑ᵢ ∑ₐ ρᵢ(a) H(W a)`, where `ρᵢ` is the law of the
  `i`-th input letter (`DiscreteEntropy.H_joint`). The entropy of a product distribution is
  the sum of the entropies (`DiscreteEntropy.H_pi`).
* Entropy is subadditive (`DiscreteEntropy.ent_le_sum_ent`, from Shearer's lemma), and the
  `i`-th output letter has law `ρᵢ W`. Hence `I(m; y) ≤ ∑ᵢ I(ρᵢ; W) ≤ n C`.
* Fano's inequality gives `H(m | y) ≤ h(Pₑ) + Pₑ log (|M| - 1) ≤ log 2 + Pₑ log |M|`.

Adding the last two bounds gives `log |M| = I(m; y) + H(m | y) ≤ n C + log 2 + Pₑ log |M|`.

For the binary symmetric channel with crossover probability `ε`, every input distribution has
`I(ρ; W) ≤ log 2 - h(ε)` (`DiscreteEntropy.info_bsc_le`), which gives
`DiscreteEntropy.weak_converse_bsc`.

## Main results

* `DiscreteEntropy.H_pi`: `H(∏ᵢ qᵢ) = ∑ᵢ H(qᵢ)`.
* `DiscreteEntropy.ent_le_sum_ent`: `H(X) ≤ ∑ᵢ H(Xᵢ)`.
* `DiscreteEntropy.weak_converse`: `(1 - Pₑ) log |M| ≤ n C + log 2`.
* `DiscreteEntropy.weak_converse_bsc`: the binary symmetric channel.

## References

* C. E. Shannon, *A mathematical theory of communication*, Bell Syst. Tech. J. 27 (1948).
* T. M. Cover and J. A. Thomas, *Elements of Information Theory*, §7.9.
-/

open Finset Real

namespace DiscreteEntropy

section Product

variable {ι β : Type*} [Fintype ι] [DecidableEq ι] [Fintype β]

/-- Summing out every coordinate except `i`. -/
theorem sum_mul_prod_erase (q : ι → β → ℝ) (i : ι) (F : β → ℝ) :
    ∑ y : ι → β, F (y i) * ∏ j ∈ univ.erase i, q j (y j) =
      (∑ b, F b) * ∏ j ∈ univ.erase i, ∑ b, q j b := by
  set Q : ι → β → ℝ := fun j => if j = i then F else q j with hQ
  have hQi : Q i = F := by simp [hQ]
  have hQj : ∀ j ∈ univ.erase i, Q j = q j := fun j hj => by simp [hQ, ne_of_mem_erase hj]
  have h1 : ∀ y : ι → β, F (y i) * ∏ j ∈ univ.erase i, q j (y j) = ∏ j, Q j (y j) := by
    intro y
    rw [← mul_prod_erase univ (fun j => Q j (y j)) (mem_univ i), hQi]
    congr 1
    exact prod_congr rfl fun j hj => by rw [hQj j hj]
  have h2 : (∑ b, F b) * ∏ j ∈ univ.erase i, ∑ b, q j b = ∏ j, ∑ b, Q j b := by
    rw [← mul_prod_erase univ (fun j => ∑ b, Q j b) (mem_univ i), hQi]
    congr 1
    exact prod_congr rfl fun j hj => by rw [hQj j hj]
  rw [h2, Fintype.prod_sum]
  exact sum_congr rfl fun y _ => h1 y

omit [Fintype ι] in
/-- `-x log x` of a product. -/
theorem negMulLog_prod (s : Finset ι) (w : ι → ℝ) :
    negMulLog (∏ i ∈ s, w i) = ∑ i ∈ s, negMulLog (w i) * ∏ j ∈ s.erase i, w j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha, negMulLog_mul, ih, sum_insert ha, erase_insert ha, mul_sum]
    congr 1
    · ring
    · refine sum_congr rfl fun i hi => ?_
      have hai : a ≠ i := by
        rintro rfl
        exact ha hi
      rw [erase_insert_of_ne hai, prod_insert fun h => ha (mem_of_mem_erase h)]
      ring

/-- The entropy of a product distribution is the sum of the entropies. -/
theorem H_pi (q : ι → β → ℝ) (hq1 : ∀ i, ∑ b, q i b = 1) :
    H (fun y : ι → β => ∏ i, q i (y i)) = ∑ i, H (q i) := by
  rw [H]
  simp_rw [negMulLog_prod]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_mul_prod_erase q i fun b => negMulLog (q i b), prod_eq_one fun j _ => hq1 j, mul_one]
  rfl

end Product

section Subadditive

variable {Ω : Type*} [Fintype Ω] {ι : Type*} [Fintype ι] [DecidableEq ι]
  {α : Type*} [Fintype α] [DecidableEq α] {r : Ω → ℝ}

/-- Entropy is subadditive: `H(X) ≤ ∑ᵢ H(Xᵢ)`. -/
theorem ent_le_sum_ent (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (X : Ω → ι → α) :
    ent r X ≤ ∑ i, ent r (fun ω => X ω i) := by
  have h := shearer hr hr1 X (fun j => {j}) univ 1 fun i => by
    rw [show (univ.filter fun j => i ∈ ({j} : Finset ι)) = {i} by ext; simp [eq_comm]]
    simp
  rw [Nat.cast_one, one_mul] at h
  refine h.trans (sum_le_sum fun j _ => ?_)
  refine (ent_eq_of_factor hr (F := fun ω => res ({j} : Finset ι) (X ω))
    (G := fun ω => X ω j) (fun (a : α) (_ : ({j} : Finset ι)) => a)
    (fun y => y ⟨j, mem_singleton_self j⟩) (fun ω => ?_) fun _ => rfl).le
  funext ⟨k, hk⟩
  rw [mem_singleton] at hk
  subst hk
  rfl

end Subadditive

section Channel

variable {α β M ι : Type*} [Fintype α] [Fintype β] [Fintype M] [Fintype ι]
  [DecidableEq α] [DecidableEq β] [DecidableEq M] [DecidableEq ι]

/-- The output distribution of the channel `W` on the input distribution `ρ`. -/
def out (W : α → β → ℝ) (ρ : α → ℝ) (b : β) : ℝ := ∑ a, ρ a * W a b

/-- The mutual information `I(ρ; W) = H(ρ W) - ∑ₐ ρ(a) H(W a)` between input and output. -/
noncomputable def info (W : α → β → ℝ) (ρ : α → ℝ) : ℝ := H (out W ρ) - ∑ a, ρ a * H (W a)

/-- The joint law of the message and the received word for the encoder `f`, with a uniformly
random message and `|ι|` independent uses of the channel `W`. -/
noncomputable def joint (W : α → β → ℝ) (f : M → ι → α) (x : M × (ι → β)) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * ∏ i, W (f x.1 i) (x.2 i)

/-- The law of the `i`-th input letter. -/
noncomputable def inLaw (f : M → ι → α) (i : ι) : α → ℝ :=
  law (fun _ : M => (Fintype.card M : ℝ)⁻¹) (fun m => f m i)

variable {W : α → β → ℝ}

omit [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [DecidableEq M]
  [DecidableEq ι] in
theorem joint_nonneg (hW0 : ∀ a b, 0 ≤ W a b) (f : M → ι → α) (x : M × (ι → β)) :
    0 ≤ joint W f x :=
  mul_nonneg (inv_nonneg.2 (Nat.cast_nonneg _)) (prod_nonneg fun _ _ => hW0 _ _)

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem sum_prod_channel (hW1 : ∀ a, ∑ b, W a b = 1) (c : ι → α) :
    ∑ y : ι → β, ∏ i, W (c i) (y i) = 1 := by
  rw [← Fintype.prod_sum]
  exact prod_eq_one fun i _ => hW1 _

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem fst_joint (hW1 : ∀ a, ∑ b, W a b = 1) (f : M → ι → α) (m : M) :
    fst (joint W f) m = (Fintype.card M : ℝ)⁻¹ := by
  classical
  simp only [fst, joint]
  rw [← mul_sum, sum_prod_channel hW1, mul_one]

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem sum_joint (hW1 : ∀ a, ∑ b, W a b = 1) (f : M → ι → α) [Nonempty M] :
    ∑ x, joint W f x = 1 := by
  rw [← sum_fst]
  simp only [fst_joint hW1, sum_const, card_univ, nsmul_eq_mul]
  have : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp

omit [Fintype α] [DecidableEq α] [DecidableEq β] [DecidableEq M] in
theorem H_fst_joint (hW1 : ∀ a, ∑ b, W a b = 1) (f : M → ι → α) [Nonempty M] :
    H (fst (joint W f)) = log (Fintype.card M) := by
  have : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [H, fst_joint hW1, sum_const, card_univ, nsmul_eq_mul, negMulLog, log_inv]
  field_simp

omit [DecidableEq β] [DecidableEq M] in
/-- By memorylessness, `H(m, y) = log |M| + ∑ᵢ ∑ₐ ρᵢ(a) H(W a)`. -/
theorem H_joint (hW1 : ∀ a, ∑ b, W a b = 1) (f : M → ι → α) [Nonempty M] :
    H (joint W f) = log (Fintype.card M) + ∑ i, ∑ a, inLaw f i a * H (W a) := by
  have hc : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hP : ∀ m, ∑ y : ι → β, negMulLog (∏ i, W (f m i) (y i)) = ∑ i, H (W (f m i)) :=
    fun m => H_pi (fun i => W (f m i)) fun _ => hW1 _
  rw [H, Fintype.sum_prod_type]
  simp only [joint, negMulLog_mul, sum_add_distrib, ← sum_mul, ← mul_sum, hP, inLaw,
    sum_law_mul]
  simp only [sum_prod_channel hW1, sum_const, card_univ, nsmul_eq_mul, mul_one]
  rw [sum_comm (s := (univ : Finset ι))]
  congr 1
  simp only [negMulLog, log_inv]
  field_simp

omit [Fintype α] [DecidableEq α] [DecidableEq M] in
/-- The received word has law `snd (joint W f)`. -/
theorem law_snd_joint (f : M → ι → α) :
    law (joint W f) Prod.snd = snd (joint W f) := by
  funext y
  rw [law_eq_sum, Fintype.sum_prod_type, snd]
  refine sum_congr rfl fun m _ => ?_
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq']
  simp

omit [DecidableEq M] in
/-- The `i`-th output letter has law `ρᵢ W`. -/
theorem law_coord_joint (hW1 : ∀ a, ∑ b, W a b = 1) (f : M → ι → α) (i : ι) (b : β) :
    law (joint W f) (fun x => x.2 i) b = out W (inLaw f i) b := by
  simp only [out, inLaw, sum_law_mul]
  rw [law_eq_sum, Fintype.sum_prod_type]
  refine sum_congr rfl fun m _ => ?_
  simp only [joint, mul_assoc, ← mul_sum]
  congr 1
  have key : ∀ y : ι → β, (∏ j, W (f m j) (y j)) * (if y i = b then 1 else 0) =
      (W (f m i) (y i) * if y i = b then 1 else 0) * ∏ j ∈ univ.erase i, W (f m j) (y j) := by
    intro y
    rw [← mul_prod_erase univ (fun j => W (f m j) (y j)) (mem_univ i)]
    ring
  simp only [key]
  rw [sum_mul_prod_erase (fun j => W (f m j)) i (fun c => W (f m i) c * if c = b then 1 else 0),
    prod_eq_one fun j _ => hW1 _, mul_one]
  simp

omit [Fintype α] [DecidableEq M] [Fintype ι] [DecidableEq ι] in
theorem inLaw_nonneg (f : M → ι → α) (i : ι) (a : α) : 0 ≤ inLaw f i a :=
  law_nonneg (fun _ => inv_nonneg.2 (Nat.cast_nonneg _)) _ _

omit [DecidableEq M] [Fintype ι] [DecidableEq ι] in
theorem sum_inLaw (f : M → ι → α) (i : ι) [Nonempty M] : ∑ a, inLaw f i a = 1 := by
  have : (Fintype.card M : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [inLaw, sum_law]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  field_simp

omit [DecidableEq α] [DecidableEq β] in
/-- **Weak converse of the channel coding theorem.** If every input distribution has
`I(ρ; W) ≤ C`, then any code with `|M| ≥ 2` messages sent over `n = |ι|` uses of `W` has error
probability `Pₑ` with `(1 - Pₑ) log |M| ≤ n C + log 2`. -/
theorem weak_converse (hW0 : ∀ a b, 0 ≤ W a b) (hW1 : ∀ a, ∑ b, W a b = 1) {C : ℝ}
    (hC : ∀ ρ : α → ℝ, (∀ a, 0 ≤ ρ a) → ∑ a, ρ a = 1 → info W ρ ≤ C)
    (f : M → ι → α) (g : (ι → β) → M) (hM : 2 ≤ Fintype.card M) :
    (1 - err (joint W f) g) * log (Fintype.card M) ≤ Fintype.card ι * C + log 2 := by
  classical
  have : Nonempty M := Fintype.card_pos_iff.1 (by omega)
  set p := joint W f with hpdef
  have hp0 : ∀ x, 0 ≤ p x := joint_nonneg hW0 f
  have hp1 : ∑ x, p x = 1 := sum_joint hW1 f
  have hsnd : H (snd p) ≤ ∑ i, H (out W (inLaw f i)) := by
    have h := ent_le_sum_ent hp0 hp1 (Prod.snd : M × (ι → β) → ι → β)
    rw [ent, law_snd_joint] at h
    refine h.trans (le_of_eq (sum_congr rfl fun i _ => ?_))
    rw [ent]
    congr 1
    funext b
    exact law_coord_joint hW1 f i b
  have hinfo : ∑ i, info W (inLaw f i) ≤ Fintype.card ι * C := by
    calc ∑ i, info W (inLaw f i) ≤ ∑ _i : ι, C :=
          sum_le_sum fun i _ => hC _ (inLaw_nonneg f i) (sum_inLaw f i)
      _ = Fintype.card ι * C := by simp
  simp only [info, sum_sub_distrib] at hinfo
  have hfano := fano hp0 hp1 g hM
  have hPe : 0 ≤ err p g := sum_nonneg fun x _ => hp0 x
  have hcard : (2 : ℝ) ≤ Fintype.card M := by exact_mod_cast hM
  have hlog : log (Fintype.card M - 1) ≤ log (Fintype.card M) :=
    log_le_log (by linarith) (by linarith)
  have hbin : binEntropy (err p g) ≤ log 2 := binEntropy_le_log_two
  have h1 := H_fst_joint hW1 f
  have h2 := H_joint hW1 f
  rw [← hpdef] at h1 h2
  nlinarith [mul_le_mul_of_nonneg_left hlog hPe]

end Channel

section BSC

/-- The binary symmetric channel with crossover probability `ε`. -/
def bsc (ε : ℝ) (a b : Bool) : ℝ := if a = b then 1 - ε else ε

theorem H_bsc (ε : ℝ) (a : Bool) : H (bsc ε a) = binEntropy ε := by
  rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  cases a <;> simp [H, bsc, add_comm]

/-- Every input distribution of the binary symmetric channel has `I(ρ; W) ≤ log 2 - h(ε)`. -/
theorem info_bsc_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {ρ : Bool → ℝ} (hρ0 : ∀ a, 0 ≤ ρ a)
    (hρ1 : ∑ a, ρ a = 1) : info (bsc ε) ρ ≤ log 2 - binEntropy ε := by
  have hout0 : ∀ b, 0 ≤ out (bsc ε) ρ b := fun b =>
    sum_nonneg fun a _ => mul_nonneg (hρ0 a) (by unfold bsc; split_ifs <;> linarith)
  have hout1 : ∑ b, out (bsc ε) ρ b = 1 := by
    simp only [out, Fintype.sum_bool, bsc] at hρ1 ⊢
    simp only [Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte]
    linear_combination hρ1
  have hH := H_le_log_card hout0 hout1
  rw [Fintype.card_bool, Nat.cast_ofNat] at hH
  simp only [info, H_bsc, ← sum_mul, hρ1, one_mul]
  linarith

/-- **Weak converse for the binary symmetric channel.** -/
theorem weak_converse_bsc {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) {M ι : Type*} [Fintype M]
    [DecidableEq M] [Fintype ι] [DecidableEq ι] (f : M → ι → Bool) (g : (ι → Bool) → M)
    (hM : 2 ≤ Fintype.card M) :
    (1 - err (joint (bsc ε) f) g) * log (Fintype.card M) ≤
      Fintype.card ι * (log 2 - binEntropy ε) + log 2 :=
  weak_converse (fun a b => by unfold bsc; split_ifs <;> linarith)
    (fun a => by cases a <;> simp [bsc])
    (fun _ hρ0 hρ1 => info_bsc_le h0 h1 hρ0 hρ1) f g hM

end BSC

end DiscreteEntropy
