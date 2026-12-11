/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.FKN

/-!
# Fourier analysis of decision trees

A *decision tree* on `{0,1}ⁿ` queries a coordinate at each internal node and branches on the
answer. Its leaves carry real values.

* `DTree.isDeg_eval`: a tree of depth `d` computes a polynomial of degree at most `d`.
* `DTree.l1_le`: its spectral norm `∑_S |f̂(S)|` is at most the sum of the absolute values at
  its leaves. For a `±1`-valued tree with `s` leaves this is at most `s`.
* `DTree.sparse_approx` (**Kushilevitz–Mansour**): a function of spectral norm `L` is
  `ε`-approximated in `L²` by its at most `L²/ε` coefficients of size `≥ ε/L`. So a size-`s`
  decision tree is `ε`-concentrated on `s²/ε` Fourier coefficients.
* `DTree.inf_le` (**influence is bounded by query probability**): for a `±1`-valued tree,
  `Infᵢ(f) ≤ Pr[the tree queries xᵢ on input x]`. Summing over `i`, the total influence is at
  most the expected number of queries, hence at most the depth (`DTree.totalInf_le_depth`).

**Proof.** At a node querying `xᵢ`, `f = ((1 + χ_{{i}}) f₀ + (1 - χ_{{i}}) f₁)/2`. Multiplying by
`χ_{{i}}` shifts the spectrum by `S ↦ S Δ {i}`. This raises degrees by at most one and
preserves the spectral norm. For influences: if the tree does not query `xᵢ` on input `x`, it
follows the same path on `x ⊕ eᵢ`.

## References

* E. Kushilevitz and Y. Mansour, *Learning decision trees using the Fourier spectrum*,
  SIAM J. Comput. 22 (1993).
* R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press (2014), §3.2
  and §8.6.
-/

open Finset Real Bonami KKL

variable {n : ℕ}

/-- A decision tree with real leaves. -/
inductive DTree (n : ℕ) : Type
  | leaf (b : ℝ) : DTree n
  | node (i : Fin n) (lo hi : DTree n) : DTree n

namespace DTree

/-- The function computed by a tree: at `node i lo hi` follow `hi` if `xᵢ = 1`. -/
def eval : DTree n → (Fin n → Bool) → ℝ
  | leaf b, _ => b
  | node i lo hi, x => if x i then eval hi x else eval lo x

/-- The depth of a tree. -/
def depth : DTree n → ℕ
  | leaf _ => 0
  | node _ lo hi => max (depth lo) (depth hi) + 1

/-- The number of leaves. -/
def leaves : DTree n → ℕ
  | leaf _ => 1
  | node _ lo hi => leaves lo + leaves hi

/-- The sum of `|b|` over the leaves. -/
noncomputable def mass : DTree n → ℝ
  | leaf b => |b|
  | node _ lo hi => mass lo + mass hi

/-- All leaves are `±1`. -/
def IsPM : DTree n → Prop
  | leaf b => b = 1 ∨ b = -1
  | node _ lo hi => IsPM lo ∧ IsPM hi

/-- The coordinates queried on input `x`. -/
def queries : DTree n → (Fin n → Bool) → Finset (Fin n)
  | leaf _, _ => ∅
  | node i lo hi, x => insert i (if x i then queries hi x else queries lo x)

/-- The spectral norm `∑_S |f̂(S)|`. -/
noncomputable def l1 (f : (Fin n → Bool) → ℝ) : ℝ := ∑ y, |fhat f y|

theorem mass_le_leaves : ∀ {T : DTree n}, IsPM T → mass T ≤ leaves T
  | leaf b, h => by rcases h with h | h <;> simp [mass, leaves, h]
  | node _ lo hi, h => by
      simp only [mass, leaves, Nat.cast_add]
      exact add_le_add (mass_le_leaves h.1) (mass_le_leaves h.2)

theorem isBool_eval : ∀ {T : DTree n}, IsPM T → IsBool (eval T)
  | leaf b, h => fun _ => h
  | node i lo hi, h => fun x => by
      simp only [eval]
      split_ifs
      · exact isBool_eval h.2 x
      · exact isBool_eval h.1 x

/-! ### The node decomposition -/

/-- `e i` is the singleton `{i}`. -/
abbrev e (i : Fin n) : Fin n → Bool := single i

/-- `S Δ {i}`. -/
def shift (i : Fin n) (y : Fin n → Bool) : Fin n → Bool := fun j => xor (y j) (e i j)

theorem shift_shift (i : Fin n) (y : Fin n → Bool) : shift i (shift i y) = y := by
  funext j; simp [shift]

theorem eval_node (i : Fin n) (lo hi : DTree n) (x : Fin n → Bool) :
    eval (node i lo hi) x = ((1 + χ (e i) x) * eval lo x + (1 - χ (e i) x) * eval hi x) / 2 := by
  simp only [eval, e, χ_single]
  split_ifs <;> ring

theorem fhat_add (f g : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (fun x => f x + g x) y = fhat f y + fhat g y := by
  simp only [fhat, add_mul, sum_add_distrib, add_div]

theorem fhat_smul (c : ℝ) (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (fun x => c * f x) y = c * fhat f y := by
  simp only [fhat, mul_assoc, ← mul_sum, mul_div_assoc]

theorem fhat_χ_mul (i : Fin n) (f : (Fin n → Bool) → ℝ) (y : Fin n → Bool) :
    fhat (fun x => χ (e i) x * f x) y = fhat f (shift i y) := by
  simp only [fhat]
  congr 1
  refine sum_congr rfl fun x _ => ?_
  rw [mul_comm (χ (e i) x), mul_assoc, χ_mul]
  unfold shift
  congr 2
  funext j
  exact Bool.xor_comm _ _

theorem fhat_node (i : Fin n) (lo hi : DTree n) (y : Fin n → Bool) :
    fhat (eval (node i lo hi)) y = (fhat (eval lo) y + fhat (eval hi) y) / 2 +
      (fhat (eval lo) (shift i y) - fhat (eval hi) (shift i y)) / 2 := by
  have : eval (node i lo hi) = fun x => (1 / 2 : ℝ) * eval lo x + ((1 / 2 : ℝ) * eval hi x +
      ((1 / 2 : ℝ) * (χ (e i) x * eval lo x) + (-1 / 2 : ℝ) * (χ (e i) x * eval hi x))) := by
    funext x; rw [eval_node]; ring
  rw [this, fhat_add, fhat_add, fhat_add, fhat_smul, fhat_smul, fhat_smul, fhat_smul,
    fhat_χ_mul, fhat_χ_mul]
  ring

theorem wt_shift_ge (i : Fin n) (y : Fin n → Bool) : wt y ≤ wt (shift i y) + 1 := by
  have h := FKN.wt_xor_le (shift i y) (e i)
  have : (fun j => xor (shift i y j) (e i j)) = y := by funext j; simp [shift]
  rw [this, FKN.wt_single] at h
  exact h

/-! ### Degree and spectral norm -/

/-- **Degree is at most depth.** -/
theorem fhat_eq_zero : ∀ (T : DTree n) (y : Fin n → Bool), depth T < wt y → fhat (eval T) y = 0
  | leaf b, y, hy => by
      have hy0 : y ≠ zero := fun h => by rw [h, FKN.wt_zero] at hy; exact lt_irrefl _ hy
      have : eval (leaf b : DTree n) = fun x => b * χ zero x := by
        funext x; simp [eval, χ, zero]
      rw [this, fhat_expand' b y]
      simp only [hy0, ↓reduceIte]
  | node i lo hi, y, hy => by
      rw [fhat_node]
      simp only [depth] at hy
      have h1 := wt_shift_ge i y
      rw [fhat_eq_zero lo y (by omega), fhat_eq_zero hi y (by omega),
        fhat_eq_zero lo (shift i y) (by omega), fhat_eq_zero hi (shift i y) (by omega)]
      ring
where
  fhat_expand' (b : ℝ) (y : Fin n → Bool) :
      fhat (fun x => b * χ zero x) y = if y = zero then b else 0 := by
    have := fhat_expand (fun z => if z = zero then b else 0) y
    simp only [ite_mul, zero_mul, sum_ite_eq', mem_univ, ↓reduceIte] at this
    exact this

theorem isDeg_eval (T : DTree n) : IsDeg (depth T) (eval T) :=
  FKN.isDeg_of_fhat (fhat_eq_zero T)

/-- **Spectral norm is at most the leaf mass.** -/
theorem l1_le : ∀ T : DTree n, l1 (eval T) ≤ mass T
  | leaf b => by
      have : eval (leaf b : DTree n) = fun x => b * χ zero x := by
        funext x; simp [eval, χ, zero]
      rw [l1, this]
      simp only [fhat_eq_zero.fhat_expand', apply_ite, abs_zero, sum_ite_eq', mem_univ,
        ↓reduceIte, mass, le_refl]
  | node i lo hi => by
      have hperm : ∀ g : (Fin n → Bool) → ℝ, ∑ y, |g (shift i y)| = ∑ y, |g y| := fun g =>
        Equiv.sum_comp (Function.Involutive.toPerm (shift i) (shift_shift i)) (fun y => |g y|)
      calc l1 (eval (node i lo hi))
          ≤ ∑ y, ((|fhat (eval lo) y| + |fhat (eval hi) y|) / 2 +
              (|fhat (eval lo) (shift i y)| + |fhat (eval hi) (shift i y)|) / 2) := by
            refine sum_le_sum fun y _ => ?_
            rw [fhat_node]
            refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
            · rw [abs_div, abs_two]
              exact div_le_div_of_nonneg_right (abs_add_le _ _) (by norm_num)
            · rw [abs_div, abs_two]
              exact div_le_div_of_nonneg_right (abs_sub _ _) (by norm_num)
        _ = l1 (eval lo) + l1 (eval hi) := by
            simp only [sum_add_distrib, ← sum_div, hperm, l1]
            ring
        _ ≤ mass (node i lo hi) := add_le_add (l1_le lo) (l1_le hi)

/-- **Kushilevitz–Mansour sparse approximation**: a function of spectral norm at most `L` is
`ε`-close in `L²` to the span of its at most `L²/ε` coefficients of absolute value `≥ ε/L`. -/
theorem sparse_approx (f : (Fin n → Bool) → ℝ) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    (hf : l1 f ≤ L) :
    (#(univ.filter fun y => ε / L ≤ |fhat f y|) : ℝ) ≤ L ^ 2 / ε ∧
      ∑ y, (if ε / L ≤ |fhat f y| then 0 else fhat f y ^ 2) ≤ ε := by
  classical
  set H := univ.filter fun y => ε / L ≤ |fhat f y|
  have hεL : 0 < ε / L := div_pos hε hL
  constructor
  · have : (#H : ℝ) * (ε / L) ≤ L := by
      calc (#H : ℝ) * (ε / L) = ∑ y ∈ H, ε / L := by rw [sum_const, nsmul_eq_mul]
        _ ≤ ∑ y ∈ H, |fhat f y| := sum_le_sum fun y hy => (mem_filter.mp hy).2
        _ ≤ l1 f := sum_le_sum_of_subset_of_nonneg (subset_univ _) fun y _ _ => abs_nonneg _
        _ ≤ L := hf
    rw [le_div_iff₀ hε]
    have h2 := (le_div_iff₀ hεL).mpr this
    calc (#H : ℝ) * ε = (#H : ℝ) * (ε / L) * L := by field_simp
      _ ≤ L * L := mul_le_mul_of_nonneg_right this hL.le
      _ = L ^ 2 := by ring
  · calc ∑ y, (if ε / L ≤ |fhat f y| then 0 else fhat f y ^ 2)
        ≤ ∑ y, ε / L * |fhat f y| := sum_le_sum fun y _ => by
          split_ifs with h
          · positivity
          · rw [← sq_abs]
            exact mul_le_mul_of_nonneg_right (not_le.mp h).le (abs_nonneg _) |>.trans_eq'
              (by ring)
      _ = ε / L * l1 f := by rw [l1, mul_sum]
      _ ≤ ε / L * L := mul_le_mul_of_nonneg_left hf hεL.le
      _ = ε := div_mul_cancel₀ ε hL.ne'

/-! ### Influences and queries -/

/-- If the tree does not query `xᵢ` on `x`, flipping `xᵢ` does not change the output. -/
theorem eval_flip_of_not_mem : ∀ (T : DTree n) (i : Fin n) (x : Fin n → Bool),
    i ∉ queries T x → eval T (KKL.flip i x) = eval T x
  | leaf b, _, _, _ => rfl
  | node j lo hi, i, x, h => by
      simp only [queries, mem_insert, not_or] at h
      have hji : j ≠ i := fun e => h.1 e.symm
      simp only [eval, Huang.flip_ne hji]
      split_ifs with hx
      · simp only [hx, ↓reduceIte] at h; exact eval_flip_of_not_mem hi i x h.2
      · simp only [hx, Bool.false_eq_true, ↓reduceIte] at h; exact eval_flip_of_not_mem lo i x h.2

/-- **Influence is bounded by query probability**: for a `±1`-valued tree,
`Infᵢ(f) ≤ Pr[xᵢ is queried]`. -/
theorem inf_le {T : DTree n} (hT : IsPM T) (i : Fin n) :
    inf i (eval T) ≤ (#(univ.filter fun x => i ∈ queries T x) : ℝ) / 2 ^ n := by
  unfold KKL.inf
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  rw [card_filter, Nat.cast_sum]
  refine sum_le_sum fun x _ => ?_
  split_ifs with h
  · rcases lap_cases (isBool_eval hT) i x with h' | h' | h' <;> rw [h'] <;> norm_num
  · simp [lap, eval_flip_of_not_mem T i x h]

theorem card_queries_le : ∀ (T : DTree n) (x : Fin n → Bool), #(queries T x) ≤ depth T
  | leaf _, _ => by simp [queries, depth]
  | node i lo hi, x => by
      simp only [queries, depth]
      refine (card_insert_le _ _).trans ?_
      split_ifs
      · have := card_queries_le hi x; omega
      · have := card_queries_le lo x; omega

/-- **Total influence is at most the depth.** -/
theorem totalInf_le_depth {T : DTree n} (hT : IsPM T) : totalInf (eval T) ≤ depth T := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  calc totalInf (eval T) ≤ ∑ i, (#(univ.filter fun x => i ∈ queries T x) : ℝ) / 2 ^ n :=
        sum_le_sum fun i _ => inf_le hT i
    _ = (∑ x, (#(queries T x) : ℝ)) / 2 ^ n := by
        rw [← sum_div]
        congr 1
        simp only [card_filter, Nat.cast_sum]
        rw [sum_comm]
        refine sum_congr rfl fun x _ => ?_
        rw [← Nat.cast_sum, ← card_filter]
        congr 2
        ext i; simp
    _ ≤ (∑ _x : Fin n → Bool, (depth T : ℝ)) / 2 ^ n :=
        div_le_div_of_nonneg_right (sum_le_sum fun x _ => by
          exact_mod_cast card_queries_le T x) hN.le
    _ = depth T := by
        rw [sum_const, card_univ, nsmul_eq_mul]
        simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
        push_cast
        field_simp

end DTree
