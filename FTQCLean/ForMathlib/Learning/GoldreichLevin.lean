/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KKL

/-!
# The Goldreich–Levin / Kushilevitz–Mansour algorithm

Given membership-query access to a `±1`-valued `f` on `{0,1}ⁿ`, the Goldreich–Levin algorithm
finds every large Fourier coefficient. It searches the binary tree of *buckets*. The bucket
of a prefix `p` at level `k` contains the sets `T` agreeing with `p` on the first `k`
coordinates, and has weight `W_k(p) = ∑_{T ≈ₖ p} f̂(T)²`.

**Bucket identity** (`GL.bucket_eq`). The weight is an expectation of a `±1`-valued
quantity that two queries compute:

`W_k(p) = 𝔼_{x} 𝔼_{w ⊆ [k]} f(x) f(x ⊕ w) χ_p(w)`.

So `W_k(p)` can be estimated from random samples (`GL.autocorr`, `GL.sum_sub_χ`).

**Search** (`GL.search_correct`). Start with the empty prefix. At each level keep the children
whose estimated weight is at least `θ/2`. Suppose every estimate requested on the buckets of
weight `≥ θ/4` and their children is accurate to `θ/4`. Then at every level the kept prefixes
include all buckets of weight `≥ 3θ/4` and only buckets of weight `≥ θ/4`. There are at most
`4/θ` such buckets per level (`GL.card_V_le`). At level `n`, the output contains every `S`
with `f̂(S)² ≥ 3θ/4`, contains only sets with `f̂(S)² ≥ θ/4`, and has at most `4/θ`
elements.

## References

* O. Goldreich and L. Levin, *A hard-core predicate for all one-way functions*, STOC (1989).
* E. Kushilevitz and Y. Mansour, *Learning decision trees using the Fourier spectrum*,
  SIAM J. Comput. 22 (1993).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §3.5.
-/

open Finset Real Bonami KKL

namespace GL

variable {n : ℕ}

/-- `x ⊕ w`. -/
def xorv (x w : Fin n → Bool) : Fin n → Bool := fun i => xor (x i) (w i)

theorem χ_xorv (T x w : Fin n → Bool) : χ T (xorv x w) = χ T x * χ T w := by
  rw [χ_comm T (xorv x w), χ_comm T x, χ_comm T w, χ_mul]
  rfl

/-- **Autocorrelation**: `𝔼ₓ f(x) f(x ⊕ w) = ∑_T f̂(T)² χ_T(w)`. -/
theorem autocorr (f : (Fin n → Bool) → ℝ) (w : Fin n → Bool) :
    ∑ x, f x * f (xorv x w) = 2 ^ n * ∑ T, fhat f T ^ 2 * χ T w := by
  have hN : (2 : ℝ) ^ n ≠ 0 := by positivity
  calc ∑ x, f x * f (xorv x w) = ∑ x, f x * ∑ T, fhat f T * χ T (xorv x w) := by
        simp only [inversion]
    _ = ∑ T, fhat f T * χ T w * ∑ x, f x * χ T x := by
        simp only [χ_xorv, mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun T _ => sum_congr rfl fun x _ => by ring
    _ = ∑ T, fhat f T * χ T w * (2 ^ n * fhat f T) := by
        refine sum_congr rfl fun T _ => ?_
        rw [fhat, mul_div_cancel₀ _ hN]
    _ = 2 ^ n * ∑ T, fhat f T ^ 2 * χ T w := by
        rw [mul_sum]; exact sum_congr rfl fun T _ => by ring

/-- `T` agrees with `p` on the first `k` coordinates. -/
def Agree (k : ℕ) (p T : Fin n → Bool) : Prop := ∀ i : Fin n, i.val < k → T i = p i

instance (k : ℕ) (p T : Fin n → Bool) : Decidable (Agree k p T) := by
  unfold Agree; infer_instance

/-- The vectors supported on the first `k` coordinates. -/
def Sub (k : ℕ) : Finset (Fin n → Bool) := univ.filter fun w => ∀ i : Fin n, k ≤ i.val → w i = false

/-- Characters summed over the vectors supported on `[k]`. -/
theorem sum_sub_χ {k : ℕ} (hk : k ≤ n) (u : Fin n → Bool) :
    ∑ w ∈ Sub k, χ u w = if (∀ i : Fin n, i.val < k → u i = false) then 2 ^ k else 0 := by
  classical
  set g : Fin n → Bool → ℝ := fun i b =>
    if k ≤ i.val ∧ b = true then 0 else if (u i && b) = true then -1 else 1 with hg
  have hL : ∑ w ∈ Sub k, χ u w = ∑ w : Fin n → Bool, ∏ i, g i (w i) := by
    rw [Sub, sum_filter]
    refine sum_congr rfl fun w _ => ?_
    split_ifs with hw
    · simp only [χ, hg]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : k ≤ i.val
      · simp [hi, hw i hi]
      · simp [hi]
    · push Not at hw
      obtain ⟨i, hi, hwi⟩ := hw
      have hwt : w i = true := by simpa using hwi
      exact (prod_eq_zero (mem_univ i) (by simp [hg, hi, hwt])).symm
  rw [hL, ← Fintype.prod_sum]
  have hfac : ∀ i : Fin n, ∑ b, g i b =
      if k ≤ i.val then 1 else if u i = true then 0 else 2 := fun i => by
    by_cases hi : k ≤ i.val <;> by_cases hu : u i = true <;> simp [hg, hi, hu]
  simp only [hfac]
  split_ifs with hu
  · have : ∀ i : Fin n, (if k ≤ i.val then (1 : ℝ) else if u i = true then 0 else 2) =
        if i.val < k then 2 else 1 := fun i => by
      by_cases hi : k ≤ i.val
      · simp [hi, not_lt.mpr hi]
      · have := hu i (not_le.mp hi); simp [hi, not_le.mp hi, this]
    simp only [this]
    rw [prod_ite, prod_const_one, mul_one, prod_const, Fin.card_filter_val_lt, min_eq_right hk]
  · push Not at hu
    obtain ⟨i, hi, hui⟩ := hu
    refine prod_eq_zero (mem_univ i) ?_
    simp [not_le.mpr hi, hui]

/-- The bucket weight `W_k(p) = ∑_{T ≈ₖ p} f̂(T)²`. -/
noncomputable def W (f : (Fin n → Bool) → ℝ) (k : ℕ) (p : Fin n → Bool) : ℝ :=
  ∑ T, if Agree k p T then fhat f T ^ 2 else 0

theorem W_nonneg (f : (Fin n → Bool) → ℝ) (k : ℕ) (p : Fin n → Bool) : 0 ≤ W f k p :=
  sum_nonneg fun T _ => by split_ifs <;> simp [sq_nonneg]

/-- **Bucket identity**: `W_k(p) = 𝔼_x 𝔼_{w ⊆ [k]} f(x) f(x ⊕ w) χ_p(w)`. -/
theorem bucket_eq (f : (Fin n → Bool) → ℝ) {k : ℕ} (hk : k ≤ n) (p : Fin n → Bool) :
    W f k p = (∑ w ∈ Sub k, χ p w * ∑ x, f x * f (xorv x w)) / (2 ^ k * 2 ^ n) := by
  have hN : (2 : ℝ) ^ k * 2 ^ n ≠ 0 := by positivity
  rw [eq_div_iff hN]
  simp only [autocorr, mul_sum]
  rw [sum_comm]
  rw [W, sum_mul]
  refine sum_congr rfl fun T _ => ?_
  have : ∑ w ∈ Sub k, χ p w * (2 ^ n * (fhat f T ^ 2 * χ T w)) =
      2 ^ n * fhat f T ^ 2 * ∑ w ∈ Sub k, χ (fun i => xor (p i) (T i)) w := by
    rw [mul_sum]
    exact sum_congr rfl fun w _ => by rw [← χ_mul]; ring
  rw [this, sum_sub_χ hk]
  have hiff : (∀ i : Fin n, i.val < k → xor (p i) (T i) = false) ↔ Agree k p T := by
    constructor
    · intro h i hi; have := h i hi; cases hp : p i <;> cases hT : T i <;> simp_all
    · intro h i hi; rw [h i hi]; simp
  split_ifs with h1 h2 h2
  · ring
  · exact absurd (hiff.mpr h1) h2
  · exact absurd (hiff.mp h2) h1
  · ring

/-! ### The search tree -/

/-- `p` is a normalized level-`k` prefix: it vanishes from coordinate `k` on. -/
def Norm (k : ℕ) (p : Fin n → Bool) : Prop := ∀ i : Fin n, k ≤ i.val → p i = false

instance (k : ℕ) (p : Fin n → Bool) : Decidable (Norm k p) := by
  unfold Norm; infer_instance

/-- The truncation of `T` to its first `k` coordinates. -/
def trunc (k : ℕ) (T : Fin n → Bool) : Fin n → Bool := fun i => if i.val < k then T i else false

theorem eq_trunc {k : ℕ} {p T : Fin n → Bool} (hp : Norm k p) (hA : Agree k p T) :
    p = trunc k T := by
  funext i
  simp only [trunc]
  split_ifs with hi
  · exact (hA i hi).symm
  · exact hp i (not_lt.mp hi)

/-- The two children of a level-`k` prefix. -/
def children (k : ℕ) (p : Fin n → Bool) : Finset (Fin n → Bool) :=
  {p, fun i => if i.val = k then true else p i}

theorem norm_children {k : ℕ} {p q : Fin n → Bool} (hp : Norm k p) (hq : q ∈ children k p) :
    Norm (k + 1) q := by
  intro i hi
  simp only [children, mem_insert, mem_singleton] at hq
  rcases hq with rfl | rfl
  · exact hp i (by omega)
  · simp only [show i.val ≠ k by omega, ↓reduceIte]; exact hp i (by omega)

/-- The weight of a child is at most that of its parent. -/
theorem W_child_le (f : (Fin n → Bool) → ℝ) {k : ℕ} {p q : Fin n → Bool}
    (hq : q ∈ children k p) : W f (k + 1) q ≤ W f k p := by
  refine sum_le_sum fun T _ => ?_
  by_cases hA : Agree (k + 1) q T
  · have hA' : Agree k p T := fun i hi => by
      rw [hA i (by omega)]
      simp only [children, mem_insert, mem_singleton] at hq
      rcases hq with rfl | rfl
      · rfl
      · simp [show i.val ≠ k by omega]
    simp [hA, hA']
  · simp only [hA, ↓reduceIte]
    split_ifs <;> simp [sq_nonneg]

/-- The buckets of weight at least `θ/4`. -/
noncomputable def V (f : (Fin n → Bool) → ℝ) (θ : ℝ) (k : ℕ) : Finset (Fin n → Bool) :=
  univ.filter fun p => Norm k p ∧ θ / 4 ≤ W f k p

/-- Normalized buckets are disjoint, so there are at most `4/θ` buckets of weight `≥ θ/4`. -/
theorem card_V_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (θ : ℝ) (k : ℕ) :
    (#(V f θ k) : ℝ) * (θ / 4) ≤ 1 := by
  classical
  calc (#(V f θ k) : ℝ) * (θ / 4) = ∑ p ∈ V f θ k, θ / 4 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ V f θ k, W f k p := sum_le_sum fun p hp => (mem_filter.mp hp).2.2
    _ = ∑ T, fhat f T ^ 2 * ∑ p ∈ V f θ k, (if Agree k p T then 1 else 0) := by
        simp only [W]
        rw [sum_comm]
        refine sum_congr rfl fun T _ => ?_
        rw [mul_sum]
        exact sum_congr rfl fun p _ => by split_ifs <;> simp
    _ ≤ ∑ T, fhat f T ^ 2 * 1 := by
        refine sum_le_sum fun T _ => mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
        have : (V f θ k).filter (fun p => Agree k p T) ⊆ {trunc k T} := fun p hp => by
          simp only [V, mem_filter, mem_univ, true_and] at hp
          exact mem_singleton.mpr (eq_trunc hp.1.1 hp.2)
        exact_mod_cast (card_le_card this).trans (card_singleton _).le
    _ = 1 := by simp [sum_fhat_sq hf]

/-- The prefixes kept by the search at each level, from estimates `est`. -/
noncomputable def L (est : ℕ → (Fin n → Bool) → ℝ) (θ : ℝ) : ℕ → Finset (Fin n → Bool)
  | 0 => {zero}
  | k + 1 => ((L est θ k).biUnion (children k)).filter fun p => θ / 2 ≤ est (k + 1) p

/-- The candidates whose estimates matter at level `k + 1`. -/
noncomputable def Cand (f : (Fin n → Bool) → ℝ) (θ : ℝ) (k : ℕ) : Finset (Fin n → Bool) :=
  (V f θ k).biUnion (children k)

theorem W_zero {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (p : Fin n → Bool) : W f 0 p = 1 := by
  simp only [W]
  have : ∀ T, Agree 0 p T := fun T i hi => absurd hi (Nat.not_lt_zero _)
  simp only [this, ↓reduceIte, sum_fhat_sq hf]

theorem norm_zero_iff (p : Fin n → Bool) : Norm 0 p ↔ p = zero := by
  constructor
  · intro h; funext i; exact h i (Nat.zero_le _)
  · rintro rfl i _; rfl

/-- The search only keeps buckets of weight `≥ θ/4`. -/
theorem L_subset_V {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {θ : ℝ} (hθ1 : θ ≤ 1)
    {est : ℕ → (Fin n → Bool) → ℝ}
    (hacc : ∀ k, ∀ p ∈ Cand f θ k, |est (k + 1) p - W f (k + 1) p| ≤ θ / 4) :
    ∀ k, L est θ k ⊆ V f θ k
  | 0 => fun p hp => by
      rw [L, mem_singleton] at hp
      subst hp
      simp only [V, mem_filter, mem_univ, true_and, norm_zero_iff, W_zero hf]
      linarith
  | k + 1 => fun p hp => by
      simp only [L, mem_filter, mem_biUnion] at hp
      obtain ⟨⟨q, hq, hpq⟩, hest⟩ := hp
      have hqV := L_subset_V hf hθ1 hacc k hq
      have hC : p ∈ Cand f θ k := mem_biUnion.mpr ⟨q, hqV, hpq⟩
      have := hacc k p hC
      rw [abs_le] at this
      simp only [V, mem_filter, mem_univ, true_and]
      exact ⟨norm_children (mem_filter.mp hqV).2.1 hpq, by linarith⟩

/-- The search keeps every bucket of weight `≥ 3θ/4`. -/
theorem heavy_mem_L {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {est : ℕ → (Fin n → Bool) → ℝ}
    (hacc : ∀ k, ∀ p ∈ Cand f θ k, |est (k + 1) p - W f (k + 1) p| ≤ θ / 4) :
    ∀ k (p : Fin n → Bool), Norm k p → 3 * θ / 4 ≤ W f k p → p ∈ L est θ k
  | 0, p, hp, _ => by
      rw [norm_zero_iff] at hp
      simp [L, hp]
  | k + 1, p, hp, hW => by
      set q : Fin n → Bool := fun i => if i.val = k then false else p i with hqdef
      have hqn : Norm k q := fun i hi => by
        simp only [hqdef]
        split_ifs with h
        · rfl
        · exact hp i (by omega)
      have hpq : p ∈ children k q := by
        simp only [children, mem_insert, mem_singleton]
        by_cases hpk : ∃ i : Fin n, i.val = k ∧ p i = true
        · right
          obtain ⟨i₀, hi₀, hpi₀⟩ := hpk
          funext i
          by_cases h : i.val = k
          · have : i = i₀ := Fin.ext (h.trans hi₀.symm)
            rw [this]; simp [hi₀, hpi₀]
          · simp [hqdef, h]
        · left
          push Not at hpk
          funext i
          by_cases h : i.val = k
          · simp only [hqdef, h, ↓reduceIte]
            cases hpi : p i
            · rfl
            · exact absurd hpi (by simp [hpk i h])
          · simp [hqdef, h]
      have hWq : 3 * θ / 4 ≤ W f k q := hW.trans (W_child_le f hpq)
      have hqL := heavy_mem_L hf hθ hθ1 hacc k q hqn hWq
      have hqV : q ∈ V f θ k := by
        simp only [V, mem_filter, mem_univ, true_and]; exact ⟨hqn, by linarith⟩
      have hC : p ∈ Cand f θ k := mem_biUnion.mpr ⟨q, hqV, hpq⟩
      have := hacc k p hC
      rw [abs_le] at this
      simp only [L, mem_filter, mem_biUnion]
      exact ⟨⟨q, hqL, hpq⟩, by linarith⟩

theorem W_full (f : (Fin n → Bool) → ℝ) (p : Fin n → Bool) : W f n p = fhat f p ^ 2 := by
  rw [W, sum_eq_single p]
  · simp [Agree]
  · intro T _ hT
    have : ¬Agree n p T := fun h => hT (funext fun i => h i i.isLt)
    simp [this]
  · simp

/-- **Correctness of the Goldreich–Levin search**: if the estimates on the candidate buckets
are `θ/4`-accurate, the output contains every `S` with `f̂(S)² ≥ 3θ/4`, contains only sets
with `f̂(S)² ≥ θ/4`, and has at most `4/θ` elements. -/
theorem search_correct {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {θ : ℝ} (hθ : 0 < θ)
    (hθ1 : θ ≤ 1) {est : ℕ → (Fin n → Bool) → ℝ}
    (hacc : ∀ k, ∀ p ∈ Cand f θ k, |est (k + 1) p - W f (k + 1) p| ≤ θ / 4) :
    (∀ S, 3 * θ / 4 ≤ fhat f S ^ 2 → S ∈ L est θ n) ∧
      (∀ S ∈ L est θ n, θ / 4 ≤ fhat f S ^ 2) ∧ (#(L est θ n) : ℝ) * (θ / 4) ≤ 1 := by
  refine ⟨fun S hS => ?_, fun S hS => ?_, ?_⟩
  · exact heavy_mem_L hf hθ hθ1 hacc n S (fun i hi => absurd i.isLt (not_lt.mpr hi))
      (by rw [W_full]; exact hS)
  · have := L_subset_V hf hθ1 hacc n hS
    simp only [V, mem_filter, mem_univ, true_and, W_full] at this
    exact this.2
  · calc (#(L est θ n) : ℝ) * (θ / 4) ≤ (#(V f θ n) : ℝ) * (θ / 4) := by
          gcongr
          exact L_subset_V hf hθ1 hacc n
      _ ≤ 1 := card_V_le hf θ n

/-- The number of estimates the search depends on: at most `2 · 4/θ` per level. -/
theorem card_Cand_le {f : (Fin n → Bool) → ℝ} (hf : IsBool f) {θ : ℝ} (hθ : 0 < θ) (k : ℕ) :
    (#(Cand f θ k) : ℝ) * (θ / 4) ≤ 2 := by
  have h1 : #(Cand f θ k) ≤ 2 * #(V f θ k) := by
    refine card_biUnion_le.trans ?_
    calc ∑ p ∈ V f θ k, #(children k p) ≤ ∑ _p ∈ V f θ k, 2 :=
          sum_le_sum fun p _ => card_le_two
      _ = 2 * #(V f θ k) := by rw [sum_const, smul_eq_mul, mul_comm]
  have h2 := card_V_le hf θ k
  have : (#(Cand f θ k) : ℝ) ≤ 2 * #(V f θ k) := by exact_mod_cast h1
  nlinarith

end GL
