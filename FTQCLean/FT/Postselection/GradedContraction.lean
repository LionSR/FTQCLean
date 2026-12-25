/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.GradedCone
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Projective contraction of good detection rounds

Lemma 2 and Corollary 2' of `docs/research/memoryless_postselection.md`, for the *good* rounds
`S` on the graded junk space `𝒱 = ⊕_w V w`, whose no-syndrome sector `V w₀` is a line spanned by
the unit vector `e₀`.

* `GradedContraction.IsGood`: the hypotheses (S0)–(S2) of the note: `S w₀ w₀ = 1`, off-diagonal
  blocks of norm at most `η ^ |wt w - wt w'|`, diagonal junk blocks of norm at most `ρ`.
* `GradedContraction.norm_run_le_mul` (**Lemma 2**): two cone vectors with no-syndrome component
  `e₀` grow, through any number of good rounds, at rates within a factor `G = exp (2/63)` of each
  other.
* `GradedContraction.split_le` (**Corollary 2'**): the growth of `e₀` over `k + 1 + m` rounds is
  at least `(126/127) G⁻¹` times the product of its growths over the first `k` and the last `m`.

The constants are those of the note with `ρ ≤ 1/4` and `η ≤ 1/32`, rounded: the note's `γ₀`
becomes `1/127`, its `c` becomes `1/2`, and its `G ≤ 1.028` becomes `exp (2/63) ≤ 1.033`.
-/

open Finset

namespace GradedContraction

open GradedCone

variable {ι : Type*} [Fintype ι] {V : ι → Type*}
  [∀ w, NormedAddCommGroup (V w)] [∀ w, NormedSpace ℂ (V w)]

/-! ### Rounds applied in sequence -/

/-- `run A i n x` applies the rounds `A i, A (i + 1), …, A (i + n - 1)` to `x`. -/
def run (A : ℕ → ∀ w' w : ι, V w →L[ℂ] V w') : ℕ → ℕ → (∀ w, V w) → ∀ w, V w
  | _, 0, x => x
  | i, n + 1, x => run A (i + 1) n (act (A i) x)

theorem act_smul (A : ∀ w' w : ι, V w →L[ℂ] V w') (c : ℂ) (x : ∀ w, V w) :
    act A (c • x) = c • act A x := by
  funext w'; simp [act, smul_sum]

theorem act_sub (A : ∀ w' w : ι, V w →L[ℂ] V w') (x y : ∀ w, V w) :
    act A (x - y) = act A x - act A y := by
  funext w'; simp [act, sum_sub_distrib]

theorem act_add (A : ∀ w' w : ι, V w →L[ℂ] V w') (x y : ∀ w, V w) :
    act A (x + y) = act A x + act A y := by
  funext w'; simp [act, sum_add_distrib]

theorem run_smul (A : ℕ → ∀ w' w : ι, V w →L[ℂ] V w') (c : ℂ) :
    ∀ n i (x : ∀ w, V w), run A i n (c • x) = c • run A i n x
  | 0, _, _ => rfl
  | n + 1, i, x => by rw [run, run, act_smul, run_smul A c n]

theorem run_add (A : ℕ → ∀ w' w : ι, V w →L[ℂ] V w') :
    ∀ n i (x y : ∀ w, V w), run A i n (x + y) = run A i n x + run A i n y
  | 0, _, _, _ => rfl
  | n + 1, i, x, y => by rw [run, run, run, act_add, run_add A n]

theorem run_steps (A : ℕ → ∀ w' w : ι, V w →L[ℂ] V w') :
    ∀ a i b (x : ∀ w, V w), run A i (a + b) x = run A (i + a) b (run A i a x)
  | 0, i, b, x => by simp [run]
  | a + 1, i, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by ring, run, run_steps A a (i + 1) b, run,
      show i + 1 + a = i + (a + 1) by ring]

/-! ### Good rounds -/

/-- **A good round** (hypotheses (S0)–(S2) of the note). -/
structure IsGood (wt : ι → ℕ) (w₀ : ι) (η ρ : ℝ) (S : ∀ w' w : ι, V w →L[ℂ] V w') :
    Prop where
  diag0 : S w₀ w₀ = ContinuousLinearMap.id ℂ (V w₀)
  off : ∀ w' w, w' ≠ w → ‖S w' w‖ ≤ η ^ Nat.dist (wt w) (wt w')
  diag : ∀ w, w ≠ w₀ → ‖S w w‖ ≤ ρ

variable {wt : ι → ℕ} {w₀ : ι} {η ρ : ℝ} {e₀ : V w₀} {coord : V w₀ →L[ℂ] ℂ}

/-- The standing hypotheses: weights, parameters, and the line `V w₀ = ℂ e₀`. -/
structure Setting (wt : ι → ℕ) (w₀ : ι) (η ρ : ℝ) (e₀ : V w₀) (coord : V w₀ →L[ℂ] ℂ) :
    Prop where
  inj : Function.Injective wt
  wt₀ : wt w₀ = 0
  η0 : 0 ≤ η
  η1 : η ≤ 1 / 32
  ρ1 : ρ ≤ 1 / 4
  coord_smul : ∀ v, coord v • e₀ = v
  norm_e₀ : ‖e₀‖ = 1

omit [Fintype ι] in
theorem Setting.norm_eq (hs : Setting wt w₀ η ρ e₀ coord) (v : V w₀) : ‖v‖ = ‖coord v‖ := by
  conv_lhs => rw [← hs.coord_smul v]
  rw [norm_smul, hs.norm_e₀, mul_one]

omit [Fintype ι] in
theorem Setting.coord_e₀ (hs : Setting wt w₀ η ρ e₀ coord) : coord e₀ = 1 := by
  have h := hs.coord_smul e₀
  have hne : e₀ ≠ 0 := fun h0 => by simpa [h0] using hs.norm_e₀
  have : (coord e₀ - 1) • e₀ = 0 := by rw [sub_smul, h, one_smul, sub_self]
  exact sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_right hne)

/-- A good round is a round of `GradedCone.act_inCone`. -/
theorem IsGood.inCone (hs : Setting wt w₀ η ρ e₀ coord) {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {x : ∀ w, V w} (hx : InCone wt w₀ η x) :
    InCone wt w₀ η (act S x) ∧ 15 / 16 * ‖x w₀‖ ≤ ‖act S x w₀‖ ∧
      ‖act S x w₀‖ ≤ 17 / 16 * ‖x w₀‖ :=
  act_inCone hs.inj hs.wt₀ hs.η0 hs.η1 (le_refl _ |>.trans (by norm_num) : (0 : ℝ) ≤ 1 / 32)
    (fun z => by rw [hS.diag0]; simp)
    (fun w' w h => (hS.off w' w h).trans (by
      have := pow_nonneg hs.η0 (Nat.dist (wt w) (wt w')); linarith))
    (fun w h => (hS.diag w h).trans (by linarith [hs.ρ1])) hx

/-- The no-syndrome component after a good round: `(1 + a) e₀` with `a` the leak. -/
theorem act_zero_eq [DecidableEq ι] (hs : Setting wt w₀ η ρ e₀ coord)
    {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {x : ∀ w, V w} (hx : x w₀ = e₀) :
    act S x w₀ = (1 + coord (∑ w ∈ univ.erase w₀, S w₀ w (x w))) • e₀ := by
  rw [add_smul, one_smul, hs.coord_smul, act, ← add_sum_erase _ _ (mem_univ w₀), hS.diag0, hx]
  rfl

/-- The leak of a vector with graded bounds `X` into the no-syndrome line: at most `X / 127`. -/
theorem norm_leak_le [DecidableEq ι] (hs : Setting wt w₀ η ρ e₀ coord)
    {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {X : ℝ} (hX : 0 ≤ X) {x : ∀ w, V w}
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * X) :
    ‖coord (∑ w ∈ univ.erase w₀, S w₀ w (x w))‖ ≤ X / 127 := by
  rw [← hs.norm_eq]
  have := norm_offdiag_zero_le hs.inj hs.wt₀ hs.η0 hs.η1 zero_le_one hX
    (fun w' w h => by rw [one_mul]; exact hS.off w' w h) hx
  linarith

/-- **One good round on two normalized cone vectors.** Their growth factors differ by at most
`t / 127`, and the normalized images are within `t / 2` of each other. -/
theorem step (hs : Setting wt w₀ η ρ e₀ coord) {S : ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : IsGood wt w₀ η ρ S) {t : ℝ} (ht : 0 ≤ t) {x y : ∀ w, V w} (hx0 : x w₀ = e₀)
    (hy0 : y w₀ = e₀) (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * 1)
    (hy : ∀ w, ‖y w‖ ≤ (8 * η) ^ wt w * 1) (hxy : ∀ w, ‖x w - y w‖ ≤ (8 * η) ^ wt w * t) :
    ∃ mx my : ℂ, act S x w₀ = mx • e₀ ∧ act S y w₀ = my • e₀ ∧
      126 / 127 ≤ ‖mx‖ ∧ 126 / 127 ≤ ‖my‖ ∧ ‖mx - my‖ ≤ t / 127 ∧
      (∀ w, ‖(mx⁻¹ • act S x) w‖ ≤ (8 * η) ^ wt w * 1) ∧
      (∀ w, ‖(my⁻¹ • act S y) w‖ ≤ (8 * η) ^ wt w * 1) ∧
      (∀ w, ‖(mx⁻¹ • act S x) w - (my⁻¹ • act S y) w‖ ≤ (8 * η) ^ wt w * (t / 2)) := by
  classical
  set ax := coord (∑ w ∈ univ.erase w₀, S w₀ w (x w))
  set ay := coord (∑ w ∈ univ.erase w₀, S w₀ w (y w))
  have hax := norm_leak_le hs hS zero_le_one hx
  have hay := norm_leak_le hs hS zero_le_one hy
  have hd : ∀ w, ‖(x - y) w‖ ≤ (8 * η) ^ wt w * t := hxy
  have haxy : ‖ax - ay‖ ≤ t / 127 := by
    have e : ax - ay = coord (∑ w ∈ univ.erase w₀, S w₀ w ((x - y) w)) := by
      simp only [ax, ay, Pi.sub_apply, map_sub, sum_sub_distrib]
    rw [e]
    exact norm_leak_le hs hS ht hd
  have hmx : 126 / 127 ≤ ‖1 + ax‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ax); simp at this; linarith
  have hmy : 126 / 127 ≤ ‖1 + ay‖ := by
    have := norm_sub_norm_le (1 : ℂ) (-ay); simp at this; linarith
  have hmy' : ‖1 + ay‖ ≤ 128 / 127 := by
    have := norm_add_le (1 : ℂ) ay; simp at this; linarith
  have hconex : InCone wt w₀ η x := fun w => by rw [hx0, hs.norm_e₀]; exact hx w
  have hconey : InCone wt w₀ η y := fun w => by rw [hy0, hs.norm_e₀]; exact hy w
  obtain ⟨hcx, -, -⟩ := hS.inCone hs hconex
  obtain ⟨hcy, -, -⟩ := hS.inCone hs hconey
  have ex := act_zero_eq hs hS hx0
  have ey := act_zero_eq hs hS hy0
  have nx : ‖act S x w₀‖ = ‖1 + ax‖ := by rw [ex, norm_smul, hs.norm_e₀, mul_one]
  have ny : ‖act S y w₀‖ = ‖1 + ay‖ := by rw [ey, norm_smul, hs.norm_e₀, mul_one]
  have hmx0 : (1 + ax) ≠ 0 := fun h => by rw [h] at hmx; norm_num at hmx
  have hmy0 : (1 + ay) ≠ 0 := fun h => by rw [h] at hmy; norm_num at hmy
  refine ⟨1 + ax, 1 + ay, ex, ey, hmx, hmy, by simpa using haxy, ?_, ?_, ?_⟩
  · intro w
    rw [Pi.smul_apply, norm_smul, norm_inv, ← nx]
    have := hcx w
    rw [inv_mul_le_iff₀ (by rw [nx]; linarith)]
    linarith
  · intro w
    rw [Pi.smul_apply, norm_smul, norm_inv, ← ny]
    have := hcy w
    rw [inv_mul_le_iff₀ (by rw [ny]; linarith)]
    linarith
  · intro w
    by_cases hw : w = w₀
    · subst hw
      rw [Pi.smul_apply, Pi.smul_apply, ex, ey, smul_smul, smul_smul, inv_mul_cancel₀ hmx0,
        inv_mul_cancel₀ hmy0, sub_self, norm_zero]
      exact mul_nonneg (pow_nonneg (by linarith [hs.η0]) _) (by linarith)
    -- the junk sector
    have hP : 0 ≤ (8 * η) ^ wt w := pow_nonneg (by linarith [hs.η0]) _
    have hJ : ‖act S (x - y) w‖ ≤ (8 * η) ^ wt w * t * (1 / 4 + (1 / 7 + 1 / 127)) := by
      have hsplit : act S (x - y) w =
          S w w ((x - y) w) + ∑ w'' ∈ univ.erase w, S w w'' ((x - y) w'') :=
        (add_sum_erase _ _ (mem_univ w)).symm
      rw [hsplit]
      have h1 : ‖S w w ((x - y) w)‖ ≤ 1 / 4 * ((8 * η) ^ wt w * t) :=
        ((S w w).le_opNorm _).trans
          (mul_le_mul ((hS.diag w hw).trans hs.ρ1) (hd w) (norm_nonneg _) (by norm_num))
      have h2 := norm_offdiag_le hs.inj hs.η0 hs.η1 zero_le_one ht
        (fun w' w h => by rw [one_mul]; exact hS.off w' w h) hd w
      have := norm_add_le (S w w ((x - y) w)) (∑ w'' ∈ univ.erase w, S w w'' ((x - y) w''))
      nlinarith
    have hSy : ‖act S y w‖ ≤ (8 * η) ^ wt w * (128 / 127) := by
      have := hcy w; rw [ny] at this; nlinarith
    have hsub : (1 + ax)⁻¹ • act S x w - (1 + ay)⁻¹ • act S y w =
        (1 + ax)⁻¹ • act S (x - y) w +
          (((1 + ay) - (1 + ax)) * ((1 + ax)⁻¹ * (1 + ay)⁻¹)) • act S y w := by
      have hc : ((1 + ay) - (1 + ax)) * ((1 + ax)⁻¹ * (1 + ay)⁻¹) = (1 + ax)⁻¹ - (1 + ay)⁻¹ := by
        field_simp
      rw [hc, act_sub, Pi.sub_apply, smul_sub, sub_smul]
      abel
    rw [Pi.smul_apply, Pi.smul_apply, hsub]
    have hix : ‖(1 + ax)⁻¹‖ ≤ 127 / 126 := by
      rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hiy : ‖(1 + ay)⁻¹‖ ≤ 127 / 126 := by
      rw [norm_inv]; exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
    have hdiff : ‖(1 + ay) - (1 + ax)‖ ≤ t / 127 := by
      rw [show (1 + ay) - (1 + ax) = -(ax - ay) by ring, norm_neg]; exact haxy
    calc ‖(1 + ax)⁻¹ • act S (x - y) w +
          (((1 + ay) - (1 + ax)) * ((1 + ax)⁻¹ * (1 + ay)⁻¹)) • act S y w‖
        ≤ ‖(1 + ax)⁻¹‖ * ‖act S (x - y) w‖ +
            ‖(1 + ay) - (1 + ax)‖ * (‖(1 + ax)⁻¹‖ * ‖(1 + ay)⁻¹‖) * ‖act S y w‖ := by
          refine (norm_add_le _ _).trans (add_le_add (norm_smul_le _ _) ?_)
          rw [norm_smul, norm_mul, norm_mul]
      _ ≤ 127 / 126 * ((8 * η) ^ wt w * t * (1 / 4 + (1 / 7 + 1 / 127))) +
            t / 127 * (127 / 126 * (127 / 126)) * ((8 * η) ^ wt w * (128 / 127)) := by
          gcongr
      _ ≤ (8 * η) ^ wt w * (t / 2) := by nlinarith

/-- The geometric product of the growth ratios is at most `exp (t / 63)`. -/
theorem prod_le_exp {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    ∏ k ∈ range n, (1 + t / (126 * 2 ^ k)) ≤ Real.exp (t / 63) := by
  calc ∏ k ∈ range n, (1 + t / (126 * 2 ^ k)) ≤ ∏ k ∈ range n, Real.exp (t / (126 * 2 ^ k)) :=
        prod_le_prod₀ (fun _ _ => by positivity) fun k _ => by
          linarith [Real.add_one_le_exp (t / (126 * 2 ^ k))]
    _ = Real.exp (∑ k ∈ range n, t / (126 * 2 ^ k)) := (Real.exp_sum _ _).symm
    _ ≤ Real.exp (t / 63) := by
        refine Real.exp_le_exp.2 ?_
        have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n)
          (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
        rw [← range_eq_Ico, pow_zero] at hg
        have : ∑ k ∈ range n, t / (126 * 2 ^ k) = t / 126 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k := by
          rw [mul_sum]; refine sum_congr rfl fun k _ => ?_; rw [one_div_pow]; field_simp
        rw [this]
        calc t / 126 * ∑ k ∈ range n, (1 / 2 : ℝ) ^ k ≤ t / 126 * (1 / (1 - 1 / 2)) :=
              mul_le_mul_of_nonneg_left hg (by positivity)
          _ = t / 63 := by ring

/-- The induction behind Lemma 2, with a geometric product of growth ratios. -/
theorem norm_run_le_prod (hs : Setting wt w₀ η ρ e₀ coord) {S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : ∀ i, IsGood wt w₀ η ρ (S i)) :
    ∀ n i (t : ℝ) (x y : ∀ w, V w), 0 ≤ t → x w₀ = e₀ → y w₀ = e₀ →
      (∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * 1) → (∀ w, ‖y w‖ ≤ (8 * η) ^ wt w * 1) →
      (∀ w, ‖x w - y w‖ ≤ (8 * η) ^ wt w * t) →
      ‖run S i n x w₀‖ ≤ (∏ k ∈ range n, (1 + t / (126 * 2 ^ k))) * ‖run S i n y w₀‖
  | 0, i, t, x, y, _, hx0, hy0, _, _, _ => by simp [run, hx0, hy0]
  | n + 1, i, t, x, y, ht, hx0, hy0, hx, hy, hxy => by
    obtain ⟨mx, my, ex, ey, hmx, hmy, hmxy, hx', hy', hxy'⟩ :=
      step hs (hS i) ht hx0 hy0 hx hy hxy
    have hmx0 : mx ≠ 0 := fun h => by rw [h] at hmx; norm_num at hmx
    have hmy0 : my ≠ 0 := fun h => by rw [h] at hmy; norm_num at hmy
    have nx0 : (mx⁻¹ • act (S i) x) w₀ = e₀ := by
      rw [Pi.smul_apply, ex, smul_smul, inv_mul_cancel₀ hmx0, one_smul]
    have ny0 : (my⁻¹ • act (S i) y) w₀ = e₀ := by
      rw [Pi.smul_apply, ey, smul_smul, inv_mul_cancel₀ hmy0, one_smul]
    have IH := norm_run_le_prod hs hS n (i + 1) (t / 2) _ _ (by positivity) nx0 ny0 hx' hy' hxy'
    set x' := mx⁻¹ • act (S i) x with hx'
    set y' := my⁻¹ • act (S i) y with hy'
    have rx : run S i (n + 1) x = mx • run S (i + 1) n x' := by
      rw [run, ← run_smul, hx', smul_smul, mul_inv_cancel₀ hmx0, one_smul]
    have ry : run S i (n + 1) y = my • run S (i + 1) n y' := by
      rw [run, ← run_smul, hy', smul_smul, mul_inv_cancel₀ hmy0, one_smul]
    rw [rx, ry, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul, prod_range_succ']
    have hratio : ‖mx‖ ≤ (1 + t / (126 * 2 ^ 0)) * ‖my‖ := by
      have h1 : t / 127 ≤ t / 126 * ‖my‖ := by
        calc t / 127 = t / 126 * (126 / 127) := by ring
          _ ≤ t / 126 * ‖my‖ := mul_le_mul_of_nonneg_left hmy (by positivity)
      have h2 := norm_le_norm_add_norm_sub' mx my
      rw [pow_zero, mul_one]
      nlinarith
    have hprod : ∏ k ∈ range n, (1 + t / 2 / (126 * 2 ^ k)) =
        ∏ k ∈ range n, (1 + t / (126 * 2 ^ (k + 1))) :=
      prod_congr rfl fun k _ => by rw [pow_succ]; ring
    rw [hprod] at IH
    have hP : 0 ≤ ∏ k ∈ range n, (1 + t / (126 * 2 ^ (k + 1))) :=
      prod_nonneg fun _ _ => by positivity
    calc ‖mx‖ * ‖run S (i + 1) n x' w₀‖
        ≤ ((1 + t / (126 * 2 ^ 0)) * ‖my‖) *
            ((∏ k ∈ range n, (1 + t / (126 * 2 ^ (k + 1)))) * ‖run S (i + 1) n y' w₀‖) :=
          mul_le_mul hratio IH (norm_nonneg _) (by positivity)
      _ = _ := by ring

/-- **Lemma 2 of the note.** Two cone vectors with no-syndrome component `e₀` grow, through any
number of good rounds, at rates within the factor `G = exp (2/63)` of each other. -/
theorem norm_run_le_mul (hs : Setting wt w₀ η ρ e₀ coord) {S : ℕ → ∀ w' w : ι, V w →L[ℂ] V w'}
    (hS : ∀ i, IsGood wt w₀ η ρ (S i)) {x y : ∀ w, V w} (hx0 : x w₀ = e₀) (hy0 : y w₀ = e₀)
    (hx : ∀ w, ‖x w‖ ≤ (8 * η) ^ wt w * 1) (hy : ∀ w, ‖y w‖ ≤ (8 * η) ^ wt w * 1) (i n : ℕ) :
    ‖run S i n x w₀‖ ≤ Real.exp (2 / 63) * ‖run S i n y w₀‖ := by
  have h := norm_run_le_prod hs hS n i 2 x y (by norm_num) hx0 hy0 hx hy fun w => by
    have := norm_sub_le (x w) (y w); linarith [hx w, hy w]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  have := prod_le_exp (by norm_num : (0 : ℝ) ≤ 2) n
  rwa [show (2 : ℝ) / 63 = 2 / 63 by rfl] at this

end GradedContraction
