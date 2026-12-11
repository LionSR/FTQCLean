/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.DecisionTree

/-!
# The OSSS inequality: variance is bounded by revealment-weighted influences

For a decision tree `T` on `{0,1}ⁿ` let `δᵢ(T) = Pr_x[T queries xᵢ on input x]` (the
*revealment* of coordinate `i`).

**Theorem** (`OSSS.var_le`; O'Donnell–Saks–Schramm–Servedio 2005). If `T` computes a
`±1`-valued function `f`, then `Var f ≤ ∑ᵢ δᵢ(T) Infᵢ f`.

In fact for every real-valued tree (`OSSS.mean_abs_le`),
`𝔼_{x,y} |f(x) - f(y)| ≤ ∑ᵢ δᵢ(T) · 𝔼_{x,y} |f(x) - f(x^{i ← yᵢ})|`.

Since `∑ᵢ δᵢ(T) = 𝔼[#queries] ≤ depth T`, some variable has influence at least
`Var f / depth T` (`OSSS.exists_inf_ge`).

**Proof.** Let `x, y` be independent and uniform, and let `J(x)` be the set of coordinates `T`
queries on `x`. Let `u` agree with `y` on `J(x)` and with `x` elsewhere.
* `u` is uniform and independent of `f(x)` (`OSSS.sum_hyb_eq`), since `f(x)` depends only on
  `x|_{J(x)}`, which `u` forgets.
* Walking down the path of `x` and switching the queried coordinates from `x` to `y` one at a
  time is a telescoping chain from `x` to `u` (`OSSS.A_le`). When the walk is at a node
  querying `i`, the current hybrid is uniform given the path so far, and the step re-randomizes
  coordinate `i`. Its expected cost is the influence of `i`, and the walk visits such a node
  with probability `δᵢ`.
Both are proved by induction on the tree, resolving repeated queries of the root variable
(`DTree.restrict`).

## References

* R. O'Donnell, M. Saks, O. Schramm and R. Servedio, *Every decision tree has an influential
  variable*, FOCS 2005.
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §8.6.
-/

open Finset KKL

variable {n : ℕ}

namespace DTree

/-- Resolve every query of `xᵢ` in `T` as `xᵢ = b`. -/
def restrict : DTree n → Fin n → Bool → DTree n
  | leaf v, _, _ => leaf v
  | node j lo hi, i, b =>
    if j = i then (if b then restrict hi i b else restrict lo i b)
    else node j (restrict lo i b) (restrict hi i b)

theorem depth_restrict : ∀ (T : DTree n) (i : Fin n) (b : Bool), depth (restrict T i b) ≤ depth T
  | leaf v, _, _ => le_rfl
  | node j lo hi, i, b => by
    have h1 := depth_restrict lo i b
    have h2 := depth_restrict hi i b
    simp only [restrict, depth]
    split_ifs
    · omega
    · omega
    · simp only [depth]; omega

theorem eval_restrict : ∀ (T : DTree n) (i : Fin n) (b : Bool) (x : Fin n → Bool),
    eval (restrict T i b) x = eval T (Function.update x i b)
  | leaf v, _, _, _ => rfl
  | node j lo hi, i, b, x => by
    simp only [restrict]
    split_ifs with hj hb
    · subst hj; simp [eval, hb, eval_restrict hi]
    · subst hj; simp [eval, hb, eval_restrict lo]
    · simp only [eval, Function.update_of_ne hj, eval_restrict lo, eval_restrict hi]

theorem queries_restrict : ∀ (T : DTree n) (i : Fin n) (b : Bool) (x : Fin n → Bool),
    queries (restrict T i b) x = (queries T (Function.update x i b)).erase i
  | leaf v, _, _, _ => by simp [restrict, queries]
  | node j lo hi, i, b, x => by
    simp only [restrict]
    split_ifs with hj hb
    · subst hj; simp [queries, hb, queries_restrict hi]
    · subst hj; simp [queries, hb, queries_restrict lo]
    · simp only [queries, Function.update_of_ne hj, erase_insert_of_ne hj]
      split_ifs
      · rw [queries_restrict hi]
      · rw [queries_restrict lo]

theorem not_mem_queries_restrict (T : DTree n) (i : Fin n) (b : Bool) (x : Fin n → Bool) :
    i ∉ queries (restrict T i b) x := by
  rw [queries_restrict]; exact notMem_erase i _

end DTree

namespace OSSS

open DTree

/-- The hybrid point: `y` on `J`, `x` off `J`. -/
def hyb (J : Finset (Fin n)) (y x : Fin n → Bool) : Fin n → Bool :=
  fun j => if j ∈ J then y j else x j

theorem hyb_update_y {J : Finset (Fin n)} {i : Fin n} (hi : i ∉ J) (y x : Fin n → Bool) (c : Bool) :
    hyb J (Function.update y i c) x = hyb J y x := by
  funext j
  simp only [hyb]
  split_ifs with hj
  · rw [Function.update_of_ne (by rintro rfl; exact hi hj)]
  · rfl

@[simp] theorem hyb_empty (y x : Fin n → Bool) : hyb ∅ y x = x := by
  funext j; simp [hyb]

/-- The unnormalized hybrid distance `∑_{x,y} |F(x) - F(u)|`. -/
noncomputable def A (T : DTree n) (F : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x, ∑ y, |F x - F (hyb (queries T x) y x)|

/-- The unnormalized influence `∑_{x,y} |F(x) - F(x^{i ← yᵢ})|`. -/
noncomputable def D (i : Fin n) (F : (Fin n → Bool) → ℝ) : ℝ :=
  ∑ x : Fin n → Bool, ∑ y : Fin n → Bool, |F x - F (Function.update x i (y i))|

/-- The number of inputs on which `T` queries `xᵢ`. -/
noncomputable def Q (i : Fin n) (T : DTree n) : ℝ := ∑ x, if i ∈ queries T x then 1 else 0

theorem update_flip (i : Fin n) (x : Fin n → Bool) (b : Bool) :
    Function.update (KKL.flip i x) i b = Function.update x i b := by
  simp [KKL.flip]

theorem flip_apply_self (i : Fin n) (x : Fin n → Bool) : KKL.flip i x i = !x i := by simp [KKL.flip]

theorem sum_bool_update {M : Type*} [AddCommMonoid M] (i : Fin n) (x : Fin n → Bool)
    (g : Bool → (Fin n → Bool) → M) :
    ∑ b, g b (Function.update x i b) = g (x i) x + g (!x i) (KKL.flip i x) := by
  rw [Fintype.sum_bool]
  cases h : x i
  · have h1 : Function.update x i false = x := by rw [← h]; exact Function.update_eq_self i x
    have h2 : Function.update x i true = KKL.flip i x := by simp [KKL.flip, h]
    rw [h1, h2, add_comm, Bool.not_false]
  · have h1 : Function.update x i true = x := by rw [← h]; exact Function.update_eq_self i x
    have h2 : Function.update x i false = KKL.flip i x := by simp [KKL.flip, h]
    rw [h1, h2, Bool.not_true]

/-- **Averaging over the root variable**: `∑_b ∑_x φ(b, x^{i ← b}) = 2 ∑_x φ(xᵢ, x)`. -/
theorem sum_update {M : Type*} [AddCommMonoid M] (i : Fin n) (φ : Bool → (Fin n → Bool) → M) :
    ∑ b, ∑ x, φ b (Function.update x i b) = 2 • ∑ x, φ (x i) x := by
  rw [sum_comm]
  simp only [sum_bool_update, sum_add_distrib]
  rw [two_nsmul]
  congr 1
  rw [← KKL.sum_flip i]
  simp [KKL.flip_flip, flip_apply_self]

/-- **Change of variables for one hybrid step**: if each `g_b(x', ·)` ignores `yᵢ`, then
`∑_{x,y} g_{xᵢ}(x^{i ← yᵢ}, y) = ½ ∑_b ∑_{x,y} g_b(x, y)`. -/
theorem sum_step (i : Fin n) (g : Bool → (Fin n → Bool) → (Fin n → Bool) → ℝ)
    (hg : ∀ b x y c, g b x (Function.update y i c) = g b x y) :
    ∑ x, ∑ y, g (x i) (Function.update x i (y i)) y = (1 / 2) * ∑ b, ∑ x, ∑ y, g b x y := by
  -- pair `y` with `KKL.flip i y`
  have hpair : ∀ x, ∑ y, g (x i) (Function.update x i (y i)) y =
      (1 / 2) * ∑ y, (g (x i) x y + g (x i) (KKL.flip i x) y) := by
    intro x
    have hy : ∀ y, g (x i) (Function.update x i (y i)) y +
        g (x i) (Function.update x i (KKL.flip i y i)) (KKL.flip i y) =
        g (x i) x y + g (x i) (KKL.flip i x) y := by
      intro y
      have hfy : g (x i) (Function.update x i (KKL.flip i y i)) (KKL.flip i y) =
          g (x i) (Function.update x i (!y i)) y := by
        rw [flip_apply_self]; exact hg _ _ _ _
      rw [hfy]
      have hself : Function.update x i (x i) = x := Function.update_eq_self i x
      cases hx : x i <;> cases hyi : y i <;> rw [hx] at hself <;>
        simp [KKL.flip, hx, hself, add_comm]
    have := sum_congr rfl fun y (_ : y ∈ univ) => hy y
    rw [sum_add_distrib, KKL.sum_flip i (fun y => g (x i) (Function.update x i (y i)) y)] at this
    rw [← this]; ring
  simp only [hpair, ← mul_sum]
  congr 1
  rw [sum_comm (s := univ) (t := univ) (f := fun b x => ∑ y, g b x y)]
  simp only [sum_add_distrib]
  rw [← KKL.sum_flip i (fun x => ∑ y, g (x i) (KKL.flip i x) y)]
  simp only [KKL.flip_flip, flip_apply_self]
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  cases x i <;> simp [add_comm]

/-- The subtree selected by the root variable, with the root variable resolved. -/
def R (i : Fin n) (lo hi : DTree n) (b : Bool) : DTree n :=
  restrict (if b then hi else lo) i b

theorem hyb_node (i : Fin n) (lo hi : DTree n) (x y : Fin n → Bool) :
    hyb (queries (node i lo hi) x) y x =
      hyb (queries (R i lo hi (x i)) (Function.update x i (y i))) y
        (Function.update x i (y i)) := by
  funext j
  simp only [hyb, R, queries, queries_restrict, Function.update_idem, Function.update_eq_self]
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]
    simp only [mem_insert, hj, false_or, mem_erase, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> rfl

theorem eval_node_R (i : Fin n) (lo hi : DTree n) (x : Fin n → Bool) (c : Bool) :
    eval (node i lo hi) x = eval (R i lo hi (x i)) (Function.update x i c) := by
  simp only [R, eval_restrict, Function.update_idem, Function.update_eq_self, eval]
  split_ifs <;> rfl

theorem Q_node (i : Fin n) (lo hi : DTree n) (j : Fin n) :
    Q j (node i lo hi) = (if j = i then 2 ^ n else 0) + (1 / 2) * ∑ b, Q j (R i lo hi b) := by
  have h := sum_update i (fun b z => if j ∈ (queries (if b then hi else lo) z).erase i
    then (1 : ℝ) else 0)
  simp only [Q, R, queries_restrict]
  rw [h, nsmul_eq_mul, ← mul_assoc, show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, one_mul]
  split_ifs with hj
  · subst hj
    simp [queries, sum_const, card_univ, Fintype.card_bool, Fintype.card_fin]
  · rw [zero_add]
    refine sum_congr rfl fun x _ => ?_
    simp only [queries, mem_insert, hj, false_or, mem_erase, ne_eq, not_false_eq_true, true_and]
    split_ifs <;> simp_all

theorem Q_restrict_self (i : Fin n) (T : DTree n) (b : Bool) : Q i (restrict T i b) = 0 := by
  simp [Q, not_mem_queries_restrict]

theorem not_mem_queries_R (i : Fin n) (lo hi : DTree n) (b : Bool) (x : Fin n → Bool) :
    i ∉ queries (R i lo hi b) x :=
  not_mem_queries_restrict _ i b x

theorem A_leaf (v : ℝ) (F : (Fin n → Bool) → ℝ) : A (leaf v) F = 0 := by
  simp [A, queries]

theorem rhs_nonneg (T : DTree n) (F : (Fin n → Bool) → ℝ) : 0 ≤ ∑ j, Q j T * D j F := by
  refine sum_nonneg fun j _ => mul_nonneg ?_ ?_
  · exact sum_nonneg fun _ _ => by split_ifs <;> norm_num
  · exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => abs_nonneg _

/-- **The hybrid chain bound**: `2ⁿ ∑_{x,y} |F(x) - F(u)| ≤ ∑ᵢ Qᵢ(T) Dᵢ(F)`, for every `F`. -/
theorem A_le (F : (Fin n → Bool) → ℝ) :
    ∀ (d : ℕ) (T : DTree n), depth T ≤ d → 2 ^ n * A T F ≤ ∑ j, Q j T * D j F := by
  intro d
  induction d with
  | zero =>
    intro T hT
    cases T with
    | leaf v =>
      rw [A_leaf, mul_zero]; exact rhs_nonneg _ _
    | node i lo hi => simp [depth] at hT
  | succ d ih =>
    intro T hT
    cases T with
    | leaf v =>
      rw [A_leaf, mul_zero]; exact rhs_nonneg _ _
    | node i lo hi =>
      have hd : ∀ b, depth (R i lo hi b) ≤ d := by
        intro b
        refine (depth_restrict _ i b).trans ?_
        simp only [depth] at hT
        cases b <;> simp <;> omega
      set g : Bool → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun b x' y =>
        |F x' - F (hyb (queries (R i lo hi b) x') y x')|
      have hg : ∀ b x y c, g b x (Function.update y i c) = g b x y := fun b x y c => by
        simp only [g, hyb_update_y (not_mem_queries_R i lo hi b x)]
      -- triangle inequality through `x^{i ← yᵢ}`
      have htri : A (node i lo hi) F ≤ D i F +
          ∑ x, ∑ y, g (x i) (Function.update x i (y i)) y := by
        rw [D, ← sum_add_distrib]
        refine sum_le_sum fun x _ => ?_
        rw [← sum_add_distrib]
        refine sum_le_sum fun y _ => ?_
        rw [hyb_node]
        exact abs_sub_le _ _ _
      rw [sum_step i g hg] at htri
      have hA : ∀ b, ∑ x, ∑ y, g b x y = A (R i lo hi b) F := fun b => rfl
      simp only [hA] at htri
      have hIH : ∀ b, 2 ^ n * A (R i lo hi b) F ≤ ∑ j, Q j (R i lo hi b) * D j F :=
        fun b => ih _ (hd b)
      have hsum : ∑ j, Q j (node i lo hi) * D j F =
          2 ^ n * D i F + (1 / 2) * ∑ b, ∑ j, Q j (R i lo hi b) * D j F := by
        simp only [Q_node, add_mul, sum_add_distrib, ite_mul, zero_mul, sum_ite_eq', mem_univ,
          ↓reduceIte, mul_sum, sum_mul]
        congr 1
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun b _ => by ring
      rw [hsum]
      have h2 : (0 : ℝ) ≤ 2 ^ n := by positivity
      have := mul_le_mul_of_nonneg_left htri h2
      have hb := add_le_add (hIH true) (hIH false)
      simp only [Fintype.sum_bool] at this ⊢
      nlinarith

/-- **The hybrid point is uniform and independent of `f(x)`**:
`∑_{x,y} φ(f(x), u) = ∑_{x,y} φ(f(x), y)`. -/
theorem sum_hyb_eq (φ : ℝ → (Fin n → Bool) → ℝ) :
    ∀ (d : ℕ) (T : DTree n), depth T ≤ d →
      ∑ x, ∑ y, φ (eval T x) (hyb (queries T x) y x) = ∑ x, ∑ y, φ (eval T x) y := by
  intro d
  induction d with
  | zero =>
    intro T hT
    cases T with
    | leaf v => simp only [queries, hyb_empty, eval]; exact sum_comm
    | node i lo hi => simp [depth] at hT
  | succ d ih =>
    intro T hT
    cases T with
    | leaf v => simp only [queries, hyb_empty, eval]; exact sum_comm
    | node i lo hi =>
      have hd : ∀ b, depth (R i lo hi b) ≤ d := by
        intro b
        refine (depth_restrict _ i b).trans ?_
        simp only [depth] at hT
        cases b <;> simp <;> omega
      set g : Bool → (Fin n → Bool) → (Fin n → Bool) → ℝ := fun b x' y =>
        φ (eval (R i lo hi b) x') (hyb (queries (R i lo hi b) x') y x')
      have hg : ∀ b x y c, g b x (Function.update y i c) = g b x y := fun b x y c => by
        simp only [g, hyb_update_y (not_mem_queries_R i lo hi b x)]
      have hL : ∑ x, ∑ y, φ (eval (node i lo hi) x) (hyb (queries (node i lo hi) x) y x) =
          ∑ x, ∑ y, g (x i) (Function.update x i (y i)) y := by
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        rw [hyb_node, eval_node_R i lo hi x (y i)]
      rw [hL, sum_step i g hg]
      simp only [g, ih _ (hd _)]
      -- the right side
      have h := sum_update i (fun b z => ∑ y, φ (eval (R i lo hi b) z) y)
      simp only [R, eval_restrict, Function.update_idem] at h
      simp only [R, eval_restrict]
      have h' : ∑ b, ∑ x, ∑ y, φ (eval (if b then hi else lo) (Function.update x i b)) y =
          2 * ∑ x, ∑ y, φ (eval (node i lo hi) x) y := by
        rw [h, nsmul_eq_mul]
        congr 1
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        simp only [Function.update_eq_self, eval]
        split_ifs <;> simp_all
      rw [h']; ring

/-- **OSSS, real-valued form**: `2ⁿ ∑_{x,y} |f(x) - f(y)| ≤ ∑ᵢ Qᵢ(T) Dᵢ(f)`, i.e.
`𝔼|f(x) - f(y)| ≤ ∑ᵢ δᵢ(T) 𝔼|f(x) - f(x^{i ← yᵢ})|`. -/
theorem mean_abs_le (T : DTree n) :
    2 ^ n * ∑ x, ∑ y, |eval T x - eval T y| ≤ ∑ j, Q j T * D j (eval T) := by
  have h := sum_hyb_eq (fun v u => |v - eval T u|) (depth T) T le_rfl
  have := A_le (eval T) (depth T) T le_rfl
  simp only [A] at this
  rwa [h] at this

/-- The unnormalized influence in terms of flips: `Dᵢ(F) = 2ⁿ⁻¹ ∑ₓ |F(x) - F(x ⊕ eᵢ)|`. -/
theorem D_eq (i : Fin n) (F : (Fin n → Bool) → ℝ) :
    2 * D i F = 2 ^ n * ∑ x, |F x - F (KKL.flip i x)| := by
  rw [D, mul_sum, mul_sum]
  refine sum_congr rfl fun x _ => ?_
  have h : ∀ y, |F x - F (Function.update x i (y i))| +
      |F x - F (Function.update x i (KKL.flip i y i))| = |F x - F (KKL.flip i x)| := by
    intro y
    rw [flip_apply_self]
    have hself : Function.update x i (x i) = x := Function.update_eq_self i x
    cases hx : x i <;> cases hy : y i <;> rw [hx] at hself <;> simp [KKL.flip, hx, hself]
  have hs := sum_congr rfl fun y (_ : y ∈ univ) => h y
  rw [sum_add_distrib, KKL.sum_flip i (fun y => |F x - F (Function.update x i (y i))|)] at hs
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
    nsmul_eq_mul] at hs
  push_cast at hs
  linarith

/-- For `±1`-valued `f`: `∑_{x,y} |f(x) - f(y)| = 4ⁿ Var f`. -/
theorem sum_abs_eq_var {f : (Fin n → Bool) → ℝ} (hf : IsBool f) :
    ∑ x, ∑ y, |f x - f y| = 4 ^ n * var f := by
  have habs : ∀ x y, |f x - f y| = 1 - f x * f y := by
    intro x y
    rcases hf x with h1 | h1 <;> rcases hf y with h2 | h2 <;> rw [h1, h2] <;> norm_num
  have hsq : ∑ x, f x ^ 2 = 2 ^ n := by
    rw [show (2 : ℝ) ^ n = ∑ _x : Fin n → Bool, (1 : ℝ) by
      simp [card_univ, Fintype.card_bool, Fintype.card_fin]]
    exact sum_congr rfl fun x _ => by rcases hf x with h | h <;> rw [h] <;> norm_num
  have hvar : var f = ∑ y, fhat f y ^ 2 - fhat f zero ^ 2 := by
    rw [var, eq_sub_iff_add_eq]
    calc (∑ y, if y = zero then 0 else fhat f y ^ 2) + fhat f zero ^ 2
        = (∑ y, if y = zero then 0 else fhat f y ^ 2) +
            ∑ y, (if y = zero then fhat f y ^ 2 else 0) := by rw [sum_ite_eq']; simp
      _ = _ := by
        rw [← sum_add_distrib]
        exact sum_congr rfl fun y _ => by split_ifs <;> simp
  have hpar : ∑ y, fhat f y ^ 2 = 1 := by
    have := sum_sq_eq f
    rw [hsq] at this
    have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
    field_simp at this
    linarith
  have hzero : fhat f zero = (∑ x, f x) / 2 ^ n := by
    rw [fhat]
    congr 1
    refine sum_congr rfl fun x _ => ?_
    simp [Bonami.χ, zero]
  simp only [habs, sum_sub_distrib, sum_const, card_univ, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_fin, nsmul_eq_mul, mul_one, ← mul_sum, ← sum_mul]
  rw [hvar, hpar, hzero]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  push_cast
  field_simp

/-- For `±1`-valued `f`: `Dᵢ(f) = 4ⁿ Infᵢ f`. -/
theorem D_eq_inf {f : (Fin n → Bool) → ℝ} (hf : IsBool f) (i : Fin n) :
    D i f = 4 ^ n * inf i f := by
  have h := D_eq i f
  have hlap : ∀ x, lap i f x ^ 2 = |f x - f (KKL.flip i x)| / 2 := by
    intro x
    unfold lap
    rcases hf x with h1 | h1 <;> rcases hf (KKL.flip i x) with h2 | h2 <;> rw [h1, h2] <;>
      norm_num
  unfold KKL.inf
  simp only [hlap, ← sum_div]
  rw [show (4 : ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num]
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  field_simp
  linarith

/-- The revealment `δᵢ(T) = Pr_x[T queries xᵢ]`. -/
noncomputable def δ (i : Fin n) (T : DTree n) : ℝ := Q i T / 2 ^ n

/-- **The OSSS inequality**: a `±1`-valued decision tree satisfies
`Var f ≤ ∑ᵢ δᵢ(T) Infᵢ f`. -/
theorem var_le {T : DTree n} (hT : IsPM T) : var (eval T) ≤ ∑ i, δ i T * inf i (eval T) := by
  have hb := isBool_eval hT
  have h := mean_abs_le T
  rw [sum_abs_eq_var hb] at h
  simp only [D_eq_inf hb] at h
  have h4 : (0 : ℝ) < 4 ^ n := by positivity
  have h2 : (0 : ℝ) < 2 ^ n := by positivity
  have : ∑ i, Q i T * (4 ^ n * inf i (eval T)) =
      2 ^ n * 4 ^ n * ∑ i, δ i T * inf i (eval T) := by
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [δ]; field_simp
  rw [this, mul_assoc] at h
  exact le_of_mul_le_mul_left (le_of_mul_le_mul_left h h2) h4

/-- **Every decision tree has an influential variable**: `Var f ≤ maxᵢ Infᵢ f · 𝔼[#queries]`,
so some coordinate has influence at least `Var f / depth T`. -/
theorem exists_inf_ge {T : DTree n} (hT : IsPM T) (hn : 0 < n) :
    ∃ i, var (eval T) ≤ depth T * inf i (eval T) := by
  obtain ⟨i, -, hi⟩ := exists_max_image univ (fun i => inf i (eval T))
    ⟨⟨0, hn⟩, mem_univ _⟩
  refine ⟨i, (var_le hT).trans ?_⟩
  have hδ : ∀ j, 0 ≤ δ j T := fun j =>
    div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> norm_num) (by positivity)
  have hsum : ∑ j, δ j T ≤ depth T := by
    have hN : (0 : ℝ) < 2 ^ n := by positivity
    calc ∑ j, δ j T = (∑ x, (#(queries T x) : ℝ)) / 2 ^ n := by
          simp only [δ, Q, ← sum_div]
          congr 1
          rw [sum_comm]
          refine sum_congr rfl fun x _ => ?_
          rw [sum_boole]
          congr 2
          ext j; simp
      _ ≤ (∑ _x : Fin n → Bool, (depth T : ℝ)) / 2 ^ n :=
          div_le_div_of_nonneg_right (sum_le_sum fun x _ => by
            exact_mod_cast card_queries_le T x) hN.le
      _ = depth T := by
          rw [sum_const, card_univ, nsmul_eq_mul]
          simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
          push_cast
          field_simp
  calc ∑ j, δ j T * inf j (eval T) ≤ ∑ j, δ j T * inf i (eval T) :=
        sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi j (mem_univ j)) (hδ j)
    _ = (∑ j, δ j T) * inf i (eval T) := by rw [sum_mul]
    _ ≤ depth T * inf i (eval T) := by
        have : 0 ≤ inf i (eval T) := div_nonneg (sum_nonneg fun _ _ => sq_nonneg _)
          (by positivity)
        exact mul_le_mul_of_nonneg_right hsum this

end OSSS
