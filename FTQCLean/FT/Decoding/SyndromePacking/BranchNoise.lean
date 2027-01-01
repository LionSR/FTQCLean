/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.SyndromePacking.BranchCode

/-!
# Stochastic fault distributions on a random path

Select a path uniformly. To prescribe sites on the path, one must
prescribe the path up to the deepest required branch. This gives
precise control of all local stochastic constraints even when the mask
of faulty levels itself has high density. Independent blocks of balanced
masks can hide complementary patterns with identical syndromes.
-/

open Finset Matrix

namespace SyndromePacking.BranchCode

variable {b n h : ℕ} [NeZero b] {Ω : Type*} [Fintype Ω] {w : Ω → ℝ}
  {S : Ω → Finset (Fin n)} {θ p : ℝ}

/-- An experiment on depth masks. With probability `θ` sample a mask
and place it on a uniform path. With remaining probability do nothing.
A set of required levels up to `j` can use the inverse probability
of a particular prefix through `j`. -/
structure MaskLaw (b h : ℕ) (S : Ω → Finset (Fin n)) (w : Ω → ℝ) (θ p : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ w x
  total : ∑ x, w x = 1
  lo : 0 ≤ θ
  hi : θ ≤ 1
  rate : 0 ≤ p
  bound : ∀ (j : Fin n) (T : Finset (Fin n)), T ⊆ Iic j →
    θ * (∑ x with T ⊆ S x, w x) ≤ (b : ℝ) ^ min j.val h * p ^ #T

/-- The distribution over physical sites of the tree. -/
noncomputable def along (b h : ℕ) [NeZero b] (S : Ω → Finset (Fin n))
    (w : Ω → ℝ) (θ : ℝ) (D : Finset (Node b n h)) : ℝ :=
  θ / (b : ℝ) ^ n * (∑ a : (Fin n → Fin b) × Ω with pattern h a.1 (S a.2) = D, w a.2) +
    if D = ∅ then 1 - θ else 0

theorem along_prob (P : Finset (Node b n h) → Prop) [DecidablePred P] :
    ∑ D with P D, along b h S w θ D =
      θ / (b : ℝ) ^ n * (∑ a : (Fin n → Fin b) × Ω with P (pattern h a.1 (S a.2)), w a.2) +
        if P ∅ then 1 - θ else 0 := by
  rw [SmallSetFlip.sum_filter_eq_sum_fiber (fun a : (Fin n → Fin b) × Ω => w a.2)
    (fun a => pattern h a.1 (S a.2)) P]
  simp only [along, sum_add_distrib, ← mul_sum, sum_ite_eq', mem_filter, mem_univ, true_and]

theorem MaskLaw.along_total (hw : MaskLaw b h S w θ p) : ∑ D, along b h S w θ D = 1 := by
  have hb := NeZero.pos b
  have he := along_prob (S := S) (w := w) (θ := θ) (fun _ : Finset (Node b n h) => True)
  simpa [Fintype.sum_prod_type, hw.total, div_mul_cancel₀ _ (show (b : ℝ) ^ n ≠ 0 by positivity)]
    using he

theorem MaskLaw.along_bound (hw : MaskLaw b h S w θ p)
    (D : Finset (Node b n h)) (hne : D.Nonempty) :
    ∑ F with D ⊆ F, along b h S w θ F ≤ p ^ #D := by
  classical
  rw [along_prob, ite_eq_right (fun h => hne.ne_empty (subset_empty.mp h)), add_zero]
  let E := univ.filter fun a : (Fin n → Fin b) × Ω => D ⊆ pattern h a.1 (S a.2)
  change θ / (b : ℝ) ^ n * (∑ a ∈ E, w a.2) ≤ p ^ #D
  have hbpos := NeZero.pos b
  have hp := hw.rate
  rcases E.eq_empty_or_nonempty with hE | ⟨a, ha⟩
  · rw [hE, sum_empty, mul_zero]
    positivity
  have h₁ := (mem_filter.mp ha).2
  let T := D.image level
  have hin : Set.InjOn level (D : Set (Node b n h)) := by
    intro x hx y hy he
    exact (mem_pattern.mp (h₁ hx)).2.symm.trans
      ((congrArg (node h a.1) he).trans (mem_pattern.mp (h₁ hy)).2)
  have hc : #T = #D := card_image_of_injOn hin
  obtain ⟨v, hv, hmax⟩ := exists_max_image D level hne
  let A := univ.filter fun f : Fin n → Fin b => v ∈ path h f
  let B := univ.filter fun x => T ⊆ S x
  have hs : E ⊆ A ×ˢ B := by
    intro e he
    have hsub := (mem_filter.mp he).2
    exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, mem_path.mpr
      (mem_pattern.mp (hsub hv)).2⟩, mem_filter.mpr ⟨mem_univ _,
      image_subset_iff.mpr fun _ hi => (mem_pattern.mp (hsub hi)).1⟩⟩
  have hb := hw.bound (level v) T (image_subset_iff.mpr fun x hx => mem_Iic.mpr (hmax x hx))
  have ht := hw.lo
  let k := min (level v).val h
  have hcnt : #A = b ^ (n - k) := count_paths v
  have hn : k ≤ n := (min_le_left _ _).trans (level v).isLt.le
  have hsum : ∑ e ∈ A ×ˢ B, w e.2 = (b : ℝ) ^ (n - k) * ∑ x ∈ B, w x := by
    rw [sum_product]
    change (∑ _ ∈ A, ∑ x ∈ B, w x) = _
    rw [sum_const, nsmul_eq_mul, hcnt, Nat.cast_pow]
  refine (mul_le_mul_of_nonneg_left
    (sum_le_sum_of_subset_of_nonneg hs (fun e _ _ => hw.nonneg e.2))
    (show 0 ≤ θ / (b : ℝ) ^ n by positivity)).trans ?_
  rw [hsum]
  calc
    _ = (b : ℝ) ^ (n - k) / (b : ℝ) ^ n * (θ * ∑ x ∈ B, w x) := by ring
    _ ≤ (b : ℝ) ^ (n - k) / (b : ℝ) ^ n * ((b : ℝ) ^ k * p ^ #T) :=
      mul_le_mul_of_nonneg_left hb (by positivity)
    _ = _ := by
      rw [hc, ← mul_assoc, div_mul_eq_mul_div, ← pow_add, Nat.sub_add_cancel hn,
        div_self (by positivity), one_mul]

/-- **All local stochastic constraints on the tree** from a bound on
each prefix of the depth mask. -/
theorem MaskLaw.localStochastic (hw : MaskLaw b h S w θ p) :
    IsLocalStochastic (along b h S w θ) (fun _ => p) := by
  have hθ := hw.lo
  refine ⟨fun F => ?_, hw.along_total, fun D => ?_⟩
  · exact add_nonneg (mul_nonneg (by positivity) (sum_nonneg fun a _ => hw.nonneg a.2))
      (ite_nonneg (sub_nonneg.mpr hw.hi) le_rfl)
  · rw [prod_const]
    rcases D.eq_empty_or_nonempty with rfl | hne
    · simp [hw.along_total]
    exact hw.along_bound D hne

/-- A lower bound for any event known to occur on a fixed share of
the masks on every path. -/
theorem MaskLaw.event_ge (hw : MaskLaw b h S w θ p) (P : Finset (Node b n h) → Prop)
    [DecidablePred P] {r : ℝ} (he : ∀ f, r ≤ ∑ x with P (pattern h f (S x)), w x) :
    θ * r ≤ ∑ F with P F, along b h S w θ F := by
  have hθ := hw.lo
  have hb := NeZero.pos b
  rw [along_prob]
  refine le_add_of_le_of_nonneg ?_ (ite_nonneg (sub_nonneg.mpr hw.hi) le_rfl)
  have hsum : (b : ℝ) ^ n * r ≤
      ∑ a : (Fin n → Fin b) × Ω with P (pattern h a.1 (S a.2)), w a.2 := by
    rw [sum_filter, Fintype.sum_prod_type]
    have hle := sum_le_sum (s := univ) fun f _ => he f
    simpa only [sum_const, nsmul_eq_mul, card_univ, Fintype.card_fun, Fintype.card_fin,
      Nat.cast_pow, sum_filter] using hle
  exact (show θ * r = θ / (b : ℝ) ^ n * ((b : ℝ) ^ n * r) by
    rw [← mul_assoc, div_mul_cancel₀ _ (by positivity)]).le.trans
      (mul_le_mul_of_nonneg_left hsum (by positivity))

namespace Blocks

variable {k L : ℕ} {T : Finset (Fin (k * L))} {A : Fin k → Finset (Fin L)}

/-- A block mask and the set of levels it covers. -/
def flatten (x : Fin k → Finset (Fin L)) : Finset (Fin (k * L)) :=
  univ.filter fun j => j.modNat ∈ x j.divNat

def slice (T : Finset (Fin (k * L))) (i : Fin k) : Finset (Fin L) :=
  univ.filter fun j => finProdFinEquiv (i, j) ∈ T

@[simp]
theorem mem_flatten {j : Fin (k * L)} :
    j ∈ flatten A ↔ j.modNat ∈ A j.divNat := by simp [flatten]

@[simp]
theorem mem_slice {i : Fin k} {j : Fin L} :
    j ∈ slice T i ↔ finProdFinEquiv (i, j) ∈ T := by simp [slice]

@[simp]
theorem slice_flatten (A : Fin k → Finset (Fin L)) (i : Fin k) :
    slice (flatten A) i = A i := by
  ext j
  rw [mem_slice]
  rw [mem_flatten]
  have he : ((finProdFinEquiv (i, j)).divNat, (finProdFinEquiv (i, j)).modNat) = (i, j) :=
    finProdFinEquiv.symm_apply_apply (i, j)
  exact (congrArg (fun x => x.2 ∈ A x.1) he).to_iff

theorem flatten_slice (T : Finset (Fin (k * L))) : flatten (slice T) = T := by
  ext j
  rw [mem_flatten, mem_slice, show finProdFinEquiv (j.divNat, j.modNat) = j from
    finProdFinEquiv.apply_symm_apply j]

theorem subset_flatten : T ⊆ flatten A ↔ ∀ i, slice T i ⊆ A i := by
  constructor
  · intro h i j hj
    rw [← slice_flatten A i]
    exact mem_slice.mpr (h (mem_slice.mp hj))
  · intro h j hj
    apply mem_flatten.mpr
    exact h j.divNat (mem_flatten.mp (show j ∈ flatten (slice T) by rwa [flatten_slice]))

theorem sum_card_slice (T : Finset (Fin (k * L))) : ∑ i, #(slice T i) = #T := by
  calc
    _ = ∑ x : Fin k × Fin L, if finProdFinEquiv x ∈ T then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [slice, card_filter]
    _ = ∑ i, if i ∈ T then 1 else 0 :=
      Equiv.sum_comp finProdFinEquiv (fun i => if i ∈ T then 1 else (0 : ℕ))
    _ = _ := by simp

theorem card_flatten (A : Fin k → Finset (Fin L)) : #(flatten A) = ∑ i, #(A i) := by
  simpa using (sum_card_slice (flatten A)).symm

theorem slice_empty {j : Fin (k * L)} (ht : T ⊆ Iic j) (i : Fin k)
    (hi : j.divNat < i) : slice T i = ∅ := by
  apply eq_empty_of_forall_notMem
  intro t ht'
  have hle := mem_Iic.mp (ht (mem_slice.mp ht'))
  have he : (finProdFinEquiv (i, t)).divNat = i :=
    congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (i, t))
  have hl : (finProdFinEquiv (i, t)).divNat ≤ j.divNat := Nat.div_le_div_right hle
  rw [he] at hl
  exact hi.not_ge hl

/-- A distribution in one block, with a factor `r` paid once when this
block is charged to a prefix. -/
structure Block (μ : Finset (Fin L) → ℝ) (r p : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ μ x
  total : ∑ x, μ x = 1
  factor : 0 ≤ r
  bound : ∀ U, r * (∑ x with U ⊆ x, μ x) ≤ p ^ #U

noncomputable def product (μ : Fin k → Finset (Fin L) → ℝ) (A : Fin k → Finset (Fin L)) : ℝ :=
  ∏ i, μ i (A i)

theorem product_sum (μ : Fin k → Finset (Fin L) → ℝ) (T : Finset (Fin (k * L))) :
    ∑ A with T ⊆ flatten A, product μ A = ∏ i, ∑ x with slice T i ⊆ x, μ i x := by
  have he : (univ.filter fun A => T ⊆ flatten A) =
      Fintype.piFinset (fun i => univ.filter fun x => slice T i ⊆ x) := by
    ext A
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, subset_flatten]
  rw [he, prod_univ_sum]
  rfl

variable {μ : Fin k → Finset (Fin L) → ℝ} {r : Fin k → ℝ}

theorem prefix_bound (hμ : ∀ i, Block (μ i) (r i) p)
    {j : Fin (k * L)} (ht : T ⊆ Iic j) :
    (∏ i ∈ Iic j.divNat, r i) * (∑ A with T ⊆ flatten A, product μ A) ≤ p ^ #T := by
  rw [product_sum, ← sum_card_slice T, ← prod_pow_eq_pow_sum,
    ← filter_univ_mem (Iic j.divNat), prod_filter, ← prod_mul_distrib]
  refine prod_le_prod₀ (fun i _ => mul_nonneg
    (ite_nonneg (hμ i).factor zero_le_one) (sum_nonneg fun x _ => (hμ i).nonneg x)) ?_
  intro i _
  split
  next hi => exact (hμ i).bound _
  next hi =>
    rw [mem_Iic] at hi
    simp [slice_empty ht i (lt_of_not_ge hi), (hμ i).total]

/-- A scalar inequality at the start of each block suffices for all
superset events, including those spanning many blocks. -/
theorem maskLaw (hμ : ∀ i, Block (μ i) (r i) p)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) (hp : 0 ≤ p)
    (hb : ∀ i : Fin k, θ ≤ (b : ℝ) ^ min (i.val * L) h * ∏ j ∈ Iic i, r j) :
    MaskLaw b h flatten (product μ) θ p := by
  have ht : ∑ A, product μ A = 1 := by
    simpa only [Fintype.prod_sum, product, (fun i => (hμ i).total), prod_const_one] using
      (Fintype.prod_sum μ).symm
  have hn (A) : 0 ≤ product μ A := prod_nonneg fun i _ => (hμ i).nonneg _
  refine ⟨hn, ht, hθ, hθ', hp, fun j T hT => ?_⟩
  have hle : j.divNat.val * L ≤ j.val := Nat.div_mul_le_self j.val L
  refine (mul_le_mul_of_nonneg_right (hb j.divNat) (sum_nonneg fun A _ => hn A)).trans ?_
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left (prefix_bound hμ hT) (by positivity)).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (by exact_mod_cast NeZero.pos b : (1 : ℝ) ≤ b) (min_le_min_right _ hle)) (by positivity))

variable {m t : ℕ}

/-- Uniform distribution on half-filled blocks. -/
noncomputable def balanced (m : ℕ) (x : Finset (Fin (2 * m))) : ℝ :=
  if #x = m then (m.centralBinom : ℝ)⁻¹ else 0

/-- Probability under Bernoulli noise of a half-filled block. -/
noncomputable def mass (m : ℕ) (p : ℝ) : ℝ :=
  m.centralBinom * (p * (1 - p)) ^ m

/-- Each full block supplies this factor from branching and mask density. -/
noncomputable def gain (b m : ℕ) (p : ℝ) := (b : ℝ) ^ (2 * m) * mass m p

theorem mass_nonneg (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : 0 ≤ mass m p :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (mul_nonneg hp (sub_nonneg.mpr hp')) _)

theorem mass_pos (m : ℕ) (hp : 0 < p) (hp' : p < 1) : 0 < mass m p :=
  mul_pos (Nat.cast_pos.mpr (Nat.centralBinom_pos m)) (pow_pos (mul_pos hp (sub_pos.mpr hp')) _)

theorem balanced_total (m : ℕ) : ∑ x, balanced m x = 1 := by
  have hc : 0 < (m.centralBinom : ℝ) := Nat.cast_pos.mpr (Nat.centralBinom_pos m)
  unfold balanced
  rw [← sum_filter, univ_filter_card_eq, sum_const, nsmul_eq_mul, card_powersetCard, card_univ,
    Fintype.card_fin, ← Nat.centralBinom_eq_two_mul_choose, mul_inv_cancel₀ hc.ne']

theorem balanced_block (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : Block (balanced m) (mass m p) p := by
  refine ⟨fun _ => ite_nonneg (by positivity) le_rfl, balanced_total _,
    mass_nonneg m hp hp', fun U => ?_⟩
  rw [mul_sum, ← prod_const, ← sum_faultWeight_superset]
  refine sum_le_sum fun x _ => ?_
  unfold balanced
  split
  next hx =>
    have hc : (m.centralBinom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.centralBinom_ne_zero _)
    rw [mass, mul_right_comm, mul_inv_cancel₀ hc, one_mul, faultWeight_eq_pow,
      Fintype.card_fin, hx, show 2 * m - m = m by omega, mul_pow]
  next => rw [mul_zero]; exact faultWeight_nonneg (fun _ => hp) (fun _ => hp') _

theorem mass_le_one (m : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) : mass m p ≤ 1 := by
  have hm := balanced_block m hp hp'
  simpa [hm.total] using hm.bound ∅

/-- Number `k` of blocks, of which the first `t` levels of blocks
branch. Remaining levels can have fanout one. -/
noncomputable def share (b m k t : ℕ) (p : ℝ) :=
  mass m p * min 1 (gain b m p ^ t * mass m p ^ (k - t))

theorem share_bounds (b m k t : ℕ) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    0 ≤ share b m k t p ∧ share b m k t p ≤ 1 := by
  have hm := mass_nonneg m hp hp'
  have ha : 0 ≤ gain b m p := by unfold gain; positivity
  exact ⟨by unfold share; positivity,
    (mul_le_of_le_one_right hm (min_le_left _ _)).trans (mass_le_one m hp hp')⟩

theorem balanced_budget (b m : ℕ) (ht : t ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) (i : Fin k) :
    share b m k t p ≤ (b : ℝ) ^ min (i.val * (2 * m)) (t * (2 * m)) *
      ∏ _ ∈ Iic i, mass m p := by
  have hm := mass_nonneg m hp hp'
  have hm' := mass_le_one m hp hp'
  have ha : 0 ≤ gain b m p := by unfold gain; positivity
  rw [share, prod_const, Fin.card_Iic, pow_succ, mul_comm (mass m p) (min _ _), ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hm
  rcases le_total i.val t with hi | hi
  · rw [min_eq_left (Nat.mul_le_mul_right _ hi), Nat.mul_comm i.val, pow_mul, ← mul_pow]
    rcases le_total 1 (gain b m p) with h | h
    · exact (min_le_left _ _).trans (one_le_pow₀ h)
    exact (min_le_right _ _).trans ((mul_le_of_le_one_right (pow_nonneg ha _)
      (pow_le_one₀ hm hm')).trans (pow_le_pow_of_le_one ha h hi))
  · rw [min_eq_right (Nat.mul_le_mul_right _ hi), Nat.mul_comm t, pow_mul]
    refine (min_le_right _ _).trans ?_
    rw [gain, mul_pow, mul_assoc, ← pow_add, Nat.add_sub_of_le ht]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hm hm' i.isLt.le) (by positivity)

/-- Random independent balanced blocks, diluted by `share`, obey all
local stochastic constraints on the tree. -/
theorem balanced_mask (m : ℕ) (ht : t ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    MaskLaw b (t * (2 * m)) flatten (product fun _ : Fin k => balanced m) (share b m k t p) p :=
  maskLaw (fun _ => balanced_block m hp hp') (share_bounds _ _ _ _ hp hp').1
    (share_bounds _ _ _ _ hp hp').2 hp (balanced_budget b m ht hp hp')

/-- Complement on all the blocks of a path at once. -/
def flip : Equiv.Perm (Fin k → Finset (Fin L)) :=
  ⟨fun x i => (x i)ᶜ, fun x i => (x i)ᶜ, fun x => by ext; simp, fun x => by ext; simp⟩

theorem flip_flatten (x : Fin k → Finset (Fin L)) :
    flatten (flip x) = univ \ flatten x := by
  ext j
  simp [flip]

theorem flip_product (x : Fin k → Finset (Fin (2 * m))) :
    product (fun _ => balanced m) (flip x) = product (fun _ => balanced m) x := by
  refine prod_congr rfl fun i _ => ?_
  change balanced m (x i)ᶜ = balanced m (x i)
  have hi := card_le_univ (x i)
  rw [Fintype.card_fin] at hi
  simp only [balanced, card_compl, Fintype.card_fin,
    show 2 * m - #(x i) = m ↔ #(x i) = m by omega]

/-- Complementary pairs on a path. Any event covering at least one
member of every pair has conditional probability at least one half. -/
theorem half (P : Finset (Fin (k * (2 * m))) → Prop) [DecidablePred P]
    (hP : ∀ T, P T ∨ P (univ \ T)) :
    1 / 2 ≤ ∑ A with P (flatten A), product (fun _ => balanced m) A := by
  let μ := product (fun _ : Fin k => balanced m)
  let f (A : Fin k → Finset (Fin (2 * m))) := if P (flatten A) then μ A else 0
  have h : ∑ A, μ A = 1 := by
    simpa only [μ, product, balanced_total, prod_const_one] using
      (Fintype.prod_sum (fun _ : Fin k => balanced m)).symm
  have hn (A) : 0 ≤ μ A := prod_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl
  have hf : ∑ A, μ A ≤ ∑ A, (f A + f (flip A)) := by
    refine sum_le_sum fun A _ => ?_
    unfold f
    rw [flip_flatten, show μ (flip A) = μ A from flip_product A]
    rcases hP (flatten A) with h | h
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_right (ite_nonneg (hn A) le_rfl)
    · rw [ite_eq_left h]
      exact le_add_of_nonneg_left (ite_nonneg (hn A) le_rfl)
  rw [h, sum_add_distrib, Equiv.sum_comp flip f] at hf
  rw [sum_filter]
  change 1 / 2 ≤ ∑ A, f A
  linarith

/-- The fault distribution used against every syndrome-only decoder. -/
noncomputable def noise (b m k t : ℕ) [NeZero b] (p : ℝ) :=
  along b (t * (2 * m)) flatten (product fun _ : Fin k => balanced m) (share b m k t p)

theorem noise_ls (m : ℕ) (ht : t ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    IsLocalStochastic (noise b m k t p) (fun _ => p) :=
  (balanced_mask m ht hp hp').localStochastic

/-- A single correlated law works against every choice of the root bit
from the syndrome, including inconsistent choices. -/
theorem miss [NeZero (k * (2 * m))] (ht : t ≤ k) (hp : 0 ≤ p) (hp' : p ≤ 1)
    (δ : (Node b (k * (2 * m)) (t * (2 * m)) → F2) → F2) :
    share b m k t p / 2 ≤
      ∑ D with δ (H b _ _ *ᵥ F2.indicator D) ≠ F2.indicator D (root b _ _), noise b m k t p D := by
  rw [← mul_one_div]
  refine (balanced_mask (b := b) m ht hp hp').event_ge _ fun w => ?_
  exact half (fun T => δ (H b _ _ *ᵥ F2.indicator (pattern _ w T)) ≠
    F2.indicator (pattern _ w T) (root b _ _)) (ambiguous δ w)

end Blocks

end SyndromePacking.BranchCode
