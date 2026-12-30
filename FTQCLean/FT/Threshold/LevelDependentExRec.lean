/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.LevelDependent

/-!
# Extended rectangles that grow with the level

Yamasaki and Koashi (arXiv:2207.08826v3) concatenate a different code at every level: the level
`l` code is the quantum Hamming code `Q_{l+2}` of `2^{l+2} - 1` qubits, and the size `A(l)` of its
extended rectangles grows with the block size. This file proves their threshold theorem for a
chain of `LevelReduction`s whose malignant sets are pairs of locations of extended rectangles of
at most `A(l)` locations:

* if `C(A(l), 2) ≤ 2^{α l}`, the accuracy at level `L` is `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}`
  (`statDist_out_ideal_le_of_exRecs_of_le_two_rpow`) and the threshold is `2^{-2α}`
  (`exists_level_of_exRecs_of_le_two_rpow`), uniformly in the chains whose top circuit has at
  most `T` locations;
* extended rectangles polynomial in the block size, `A(l) ≤ a 2^{b (l + 2)}`, satisfy the
  hypothesis with `α = 6 (log₂ a + b)` (`choose_two_le_two_rpow_of_le_mul_two_rpow`).

The second half of the file generalizes both the analytic recursions and the extended-rectangle
level-reduction threshold theorem to arbitrary error-correction order `t ≥ 1` (`r = t + 1 ≥ 2`)
and arbitrary polynomial-exponential growth `A(l) ≤ exp(C l^d)`:

* `le_div_two_rpow_of_rec_pow_le_two_rpow_sq`, `le_threshold_of_rec_pow_le_two_rpow_sq`:
  quadratic-exponent constants `c_l ≤ 2^{α l²}` for arbitrary `r ≥ 2`, with closed-form threshold
  `2^{-α r (r + 1) / (r - 1)^3}` (recovering `2^{-6α}` at `r = 2`);
* `exists_threshold_of_rec_pow_le_exp_poly`: arbitrary degree-`d` polynomial-exponential
  constants `0 ≤ c_l ≤ exp(C l^d)` for arbitrary `r ≥ 2`;
* `statDist_out_ideal_le_of_exRecs_pow_of_le_two_rpow`,
  `exists_level_of_exRecs_pow_of_le_two_rpow`,
  `exists_threshold_of_exRecs_pow_of_le_exp_poly`,
  `choose_succ_le_two_rpow_of_le_mul_two_rpow`: iterated `LevelReduction` threshold theorems for
  arbitrary `t ≥ 1` (`malignant j ⊆ (E m j).powersetCard (t + 1)`) under both `2^{α l}` and
  `exp(C l^d)` growth, matching Yamasaki–Koashi Theorem `general_logical_error_rate` at the
  abstract level-reduction layer.

The levels are counted from the physical circuit `M 0` to the circuit `M L` to be computed.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Proof of existence of threshold", eqs. `bound`, `p_th`,
`p_L`, `poly_overhead_threshold`, and Theorem `general_logical_error_rate`.
-/

open Finset Filter Topology

universe u v w

section Chain

variable {Out : Type v} [Fintype Out] {I : Type*} [Fintype I]

/-- **The accuracy of a chain of codes changing with the level** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs. `bound` and `p_L`).
Let the level `m` simulate the level `m + 1` for `m < L`, with malignant pairs of locations of
extended rectangles of at most `A (m + 1)` locations, and let `C(A l, 2) ≤ 2^{α l}`. Under
adversarial local stochastic noise of rate `p` on the physical circuit `M 0`, the outcome
distribution is within `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}` of the ideal one of `M L`, `T` the
number of locations of `M L`. -/
theorem statDist_out_ideal_le_of_exRecs_of_le_two_rpow {Loc : ℕ → Type u}
    [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)] (M : ∀ m, NoisyCircuit (Loc m) Out) (L : ℕ)
    [Fintype (Loc L)]
    (R : ∀ m < L, LevelReduction (M m) (M (m + 1))) (E : ∀ m, Loc (m + 1) → Finset (Loc m))
    {A : ℕ → ℕ} (hE : ∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard 2)
    (hA : ∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) {α p : ℝ}
    (hα : ∀ m < L, ((A (m + 1)).choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ))) (hp : 0 ≤ p)
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (M L).ideal ≤
      Fintype.card (Loc L) * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) :=
  statDist_out_ideal_le_of_le_two_rpow_mul M (c := fun l => ((A l).choose 2 : ℝ)) hp L
    (fun _ _ => Nat.cast_nonneg _) hα
    (fun m hm => (R m hm).levelReduces_choose (t := 1) (E m) (hE m hm) (hA m hm)
      (levelRate_nonneg (c := fun l => ((A l).choose 2 : ℝ)) hp (fun _ _ => Nat.cast_nonneg _) m
        hm.le)) ν hν

/-- Below the threshold `2^{-2α}` the bound of
`statDist_out_ideal_le_of_exRecs_of_le_two_rpow` tends to zero, uniformly in circuits of at most
`T` locations (Yamasaki–Koashi, arXiv:2207.08826v3, eqs. `p_th` and `p_L`). -/
theorem exists_level_mul_two_rpow_le {α p : ℝ} (hα : 0 ≤ α) (hp : 0 ≤ p)
    (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ n ≤ T,
      (n : ℝ) * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) ≤ ε := by
  have h2 : (0 : ℝ) < (2 : ℝ) ^ (2 * α) := Real.rpow_pos_of_pos two_pos _
  set x := (2 : ℝ) ^ (2 * α) * p
  have hx0 : 0 ≤ x := mul_nonneg h2.le hp
  have hx1 : x < 1 := by
    calc x < (2 : ℝ) ^ (2 * α) * (2 : ℝ) ^ (-(2 * α)) := mul_lt_mul_of_pos_left hpth h2
      _ = 1 := by rw [← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
  have ht : Tendsto (fun n : ℕ => (T : ℝ) * x ^ n) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul (T : ℝ)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨L₀, fun L hL n hn => (?_ : _ ≤ (T : ℝ) * x ^ 2 ^ L).trans
    (hL₀ _ (hL.trans Nat.lt_two_pow_self.le))⟩
  refine mul_le_mul (by exact_mod_cast hn) ?_ (div_nonneg (pow_nonneg hx0 _)
    (Real.rpow_nonneg zero_le_two _)) (Nat.cast_nonneg _)
  refine div_le_self (pow_nonneg hx0 _) (Real.one_le_rpow one_le_two ?_)
  positivity

/-- **The threshold `2^{-2α}` for codes changing with the level** (Yamasaki–Koashi,
arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eq. `p_th`). Let
`C(A l, 2) ≤ 2^{α l}` for `l ≥ 1`, `α ≥ 0` and `0 ≤ p < 2^{-2α}`. For every `T` and `ε > 0` there
is a level `L₀` such that for every `L ≥ L₀`, every chain of `L` level reductions with malignant
pairs of locations of extended rectangles of at most `A l` locations, whose top circuit has at
most `T` locations, computes the ideal outcome distribution of its top circuit within `ε` under
every adversarial local stochastic noise of rate `p` on its physical circuit. -/
theorem exists_level_of_exRecs_of_le_two_rpow {A : ℕ → ℕ} {α p : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ m, ((A (m + 1)).choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ))) (hp : 0 ≤ p)
    (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∀ (Loc : ℕ → Type u) [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)] [Fintype (Loc L)]
      (M : ∀ m, NoisyCircuit (Loc m) Out) (R : ∀ m < L, LevelReduction (M m) (M (m + 1)))
      (E : ∀ m, Loc (m + 1) → Finset (Loc m)),
      (∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard 2) →
      (∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) → Fintype.card (Loc L) ≤ T →
      ∀ ν : AdvNoise (M 0) I, (∀ l, ν.rate l ≤ p) → statDist ν.out (M L).ideal ≤ ε := by
  obtain ⟨L₀, hL₀⟩ := exists_level_mul_two_rpow_le hα0 hp hpth T hε
  exact ⟨L₀, fun L hL Loc _ _ _ M R E hE hA hT ν hν =>
    (statDist_out_ideal_le_of_exRecs_of_le_two_rpow M L R E hE hA (fun m _ => hα m) hp ν hν).trans
      (hL₀ L hL _ hT)⟩

end Chain

/-! ### Extended rectangles polynomial in the block size -/

/-- An extended rectangle of at most `2^{β (l + 2)}` locations has at most `2^{6 β l}` pairs of
locations, for `l ≥ 1` (Yamasaki–Koashi, arXiv:2207.08826v3, the bound `A(l) ≤ 2^{α l}` from
eq. `G_l_def`). -/
theorem choose_two_le_two_rpow_of_le {A : ℕ} {β : ℝ} (hβ : 0 ≤ β) {l : ℕ} (hl : 1 ≤ l)
    (hA : (A : ℝ) ≤ (2 : ℝ) ^ (β * (l + 2))) : (A.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * β * l) := by
  have hc : (A.choose 2 : ℝ) ≤ (A : ℝ) ^ 2 := by exact_mod_cast Nat.choose_le_pow A 2
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  calc (A.choose 2 : ℝ) ≤ (A : ℝ) ^ 2 := hc
    _ ≤ ((2 : ℝ) ^ (β * (l + 2))) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hA 2
    _ = (2 : ℝ) ^ (2 * β * (l + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        ring_nf
    _ ≤ (2 : ℝ) ^ (6 * β * l) := Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)

/-- **Extended rectangles polynomial in the block size**: if `A ≤ a 2^{b (l + 2)}` with `a ≥ 1`
and `b ≥ 0`, then `C(A, 2) ≤ 2^{α l}` for `l ≥ 1`, with `α = 6 (log₂ a + b)`. The block size of
the level `l` code `Q_{l+2}` is `2^{l+2} - 1`, so a bound `a N^b` on the extended rectangles in
terms of the block size `N` is of this form (Yamasaki–Koashi, arXiv:2207.08826v3,
`A(l) ≤ 2^{α l}`). -/
theorem choose_two_le_two_rpow_of_le_mul_two_rpow {A : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    {l : ℕ} (hl : 1 ≤ l) (hA : (A : ℝ) ≤ a * (2 : ℝ) ^ (b * (l + 2))) :
    (A.choose 2 : ℝ) ≤ (2 : ℝ) ^ (6 * (Real.logb 2 a + b) * l) := by
  have hla : 0 ≤ Real.logb 2 a := Real.logb_nonneg one_lt_two ha
  refine choose_two_le_two_rpow_of_le (add_nonneg hla hb) hl (hA.trans ?_)
  have hl2 : (1 : ℝ) ≤ (l : ℝ) + 2 := by linarith [(Nat.cast_nonneg l : (0 : ℝ) ≤ l)]
  calc a * (2 : ℝ) ^ (b * (l + 2)) = (2 : ℝ) ^ (Real.logb 2 a) * (2 : ℝ) ^ (b * (l + 2)) := by
        rw [Real.rpow_logb two_pos (by norm_num) (by linarith)]
    _ ≤ (2 : ℝ) ^ (Real.logb 2 a * (l + 2)) * (2 : ℝ) ^ (b * (l + 2)) := by
        refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
          (Real.rpow_nonneg zero_le_two _)
        nlinarith
    _ = (2 : ℝ) ^ ((Real.logb 2 a + b) * (l + 2)) := by
        rw [← Real.rpow_add two_pos]
        ring_nf

/-! ### General order `t ≥ 1` (`r = t + 1 ≥ 2`) and `exp(O(poly l))` growth -/

section GeneralOrder

/-- `(2^a x)^n / 2^b ≤ (x / 2^{-a})^n 2^{-a}` when `a ≤ b` and `0 ≤ x`. -/
private theorem div_two_rpow_le_of_le {x : ℝ} (hx : 0 ≤ x) {a b : ℝ} (n : ℕ) (hab : a ≤ b) :
    ((2 : ℝ) ^ a * x) ^ n / (2 : ℝ) ^ b ≤ (x / (2 : ℝ) ^ (-a)) ^ n * (2 : ℝ) ^ (-a) := by
  rw [Real.rpow_neg zero_le_two a, div_inv_eq_mul, mul_comm x, div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (mul_nonneg
    (Real.rpow_nonneg zero_le_two _) hx) _)
  exact inv_anti₀ (Real.rpow_pos_of_pos two_pos _)
    (Real.rpow_le_rpow_of_exponent_le one_le_two hab)

/-- **Doubly exponential suppression for general `r = t + 1 ≥ 2` with constants `c_l ≤ 2^{α l²}`**
(generalizing Yamasaki–Koashi, eq. `poly_overhead_threshold`, from `r = 2` to all `r ≥ 2`).
With `g(l) = α (l² / (r - 1) + 2 r l / (r - 1)² + r (r + 1) / (r - 1)³)`,
`q_L ≤ (2^{α r (r + 1) / (r - 1)³} q_0)^{r^L} / 2^{g(L)}`. -/
theorem le_div_two_rpow_of_rec_pow_le_two_rpow_sq {r : ℕ} (hr : 2 ≤ r) {q c : ℕ → ℝ} {α : ℝ}
    (L : ℕ) (hq0 : ∀ l ≤ L, 0 ≤ q l) (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ r)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * ((l + 1 : ℕ) : ℝ) ^ 2)) :
    let d : ℝ := (r : ℝ) - 1
    let g : ℕ → ℝ := fun l =>
      α * (((l : ℝ) ^ 2) / d + (2 * (r : ℝ) * (l : ℝ)) / d ^ 2 +
        (r : ℝ) * ((r : ℝ) + 1) / d ^ 3)
    q L ≤ ((2 : ℝ) ^ (α * (r : ℝ) * ((r : ℝ) + 1) / d ^ 3) * q 0) ^ r ^ L / (2 : ℝ) ^ g L := by
  have hd : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  let d : ℝ := (r : ℝ) - 1
  let g : ℕ → ℝ := fun l =>
    α * (((l : ℝ) ^ 2) / d + (2 * (r : ℝ) * (l : ℝ)) / d ^ 2 +
      (r : ℝ) * ((r : ℝ) + 1) / d ^ 3)
  have hdiv := le_div_two_rpow_of_rec_pow (r := r) (g := g) L hq0 hrec fun l hl => by
    refine (hc l hl).trans_eq ?_
    congr 1
    simp only [g, d]
    push_cast
    field_simp [hd.ne']
    ring
  have hg0 : g 0 = α * (r : ℝ) * ((r : ℝ) + 1) / d ^ 3 := by
    simp only [g, Nat.cast_zero]
    ring
  simpa only [d, g, hg0] using hdiv

/-- **The closed-form threshold `2^{-α r (r + 1) / (r - 1)³}` for `c_l ≤ 2^{α l²}` and arbitrary
`r = t + 1 ≥ 2`** (recovering `2^{-6α}` at `r = 2`). -/
theorem le_threshold_of_rec_pow_le_two_rpow_sq {r : ℕ} (hr : 2 ≤ r) {q c : ℕ → ℝ} {α : ℝ}
    (hα : 0 ≤ α) (L : ℕ) (hq0 : ∀ l ≤ L, 0 ≤ q l)
    (hrec : ∀ l < L, q (l + 1) ≤ c (l + 1) * q l ^ r)
    (hc : ∀ l < L, c (l + 1) ≤ (2 : ℝ) ^ (α * ((l + 1 : ℕ) : ℝ) ^ 2)) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * (r : ℝ) * ((r : ℝ) + 1) / ((r : ℝ) - 1) ^ 3))
    q L ≤ (q 0 / pth) ^ r ^ L * pth := by
  have hd : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (2 : ℝ) ≤ r := by exact_mod_cast hr
    linarith
  refine (le_div_two_rpow_of_rec_pow_le_two_rpow_sq hr L hq0 hrec hc).trans
    (div_two_rpow_le_of_le (hq0 0 (Nat.zero_le _)) _ ?_)
  have h1 : 0 ≤ α * (((L : ℝ) ^ 2) / ((r : ℝ) - 1)) := by positivity
  have h2 : 0 ≤ α * ((2 * (r : ℝ) * (L : ℝ)) / ((r : ℝ) - 1) ^ 2) := by positivity
  have heq : α * (((L : ℝ) ^ 2) / ((r : ℝ) - 1) +
      (2 * (r : ℝ) * (L : ℝ)) / ((r : ℝ) - 1) ^ 2 +
      (r : ℝ) * ((r : ℝ) + 1) / ((r : ℝ) - 1) ^ 3) =
      α * (((L : ℝ) ^ 2) / ((r : ℝ) - 1)) +
      α * ((2 * (r : ℝ) * (L : ℝ)) / ((r : ℝ) - 1) ^ 2) +
      α * (r : ℝ) * ((r : ℝ) + 1) / ((r : ℝ) - 1) ^ 3 := by ring
  linarith

/-- For every `r ≥ 2` and `d : ℕ`, the series `∑ (l + 1)^d / r^{l + 1}` converges. -/
theorem summable_pow_div_pow {r : ℕ} (hr : 2 ≤ r) (d : ℕ) :
    Summable fun l : ℕ => ((l + 1 : ℕ) : ℝ) ^ d / (r : ℝ) ^ (l + 1) := by
  have hr1 : (1 : ℝ) < r := by exact_mod_cast (by omega : 1 < r)
  have hrpos : (0 : ℝ) < r := by linarith
  have hinv_lt : (r : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr1
  have hshift : Tendsto (fun l : ℕ => ((l + 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    have hfun : (fun l : ℕ => ((l + 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) =
        fun l : ℕ => 1 + (1 : ℝ) / ((l : ℝ) + 1) := by
      funext l
      push_cast
      have hne : (l : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hne]
      ring
    rw [hfun]
    have h0 : Tendsto (fun l : ℕ => (1 : ℝ) / ((l : ℝ) + 1)) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat
    simpa using tendsto_const_nhds.add h0
  have hratio_lim : Tendsto
      (fun l : ℕ => (((l + 2 : ℕ) : ℝ) / ((l + 1 : ℕ) : ℝ)) ^ d * (r : ℝ)⁻¹)
      atTop (𝓝 ((1 : ℝ) ^ d * (r : ℝ)⁻¹)) :=
    (hshift.pow d).mul_const _
  simp only [one_pow, one_mul] at hratio_lim
  refine summable_of_ratio_test_tendsto_lt_one hinv_lt ?_ ?_
  · refine Eventually.of_forall fun l => ?_
    positivity
  · refine hratio_lim.congr' (Eventually.of_forall fun l => ?_)
    dsimp only
    have hnorm : ∀ k : ℕ, ‖((k + 1 : ℕ) : ℝ) ^ d / (r : ℝ) ^ (k + 1)‖ =
        ((k + 1 : ℕ) : ℝ) ^ d / (r : ℝ) ^ (k + 1) := fun k =>
      Real.norm_of_nonneg (by positivity)
    rw [hnorm (l + 1), hnorm l, div_pow, pow_succ]
    have hl1 : ((l + 1 : ℕ) : ℝ) ^ d ≠ 0 := by positivity
    have hrp : (r : ℝ) ^ (l + 1) ≠ 0 := by positivity
    field_simp [hl1, hrp, hrpos.ne']

/-- **Positive threshold under `exp(O(poly l))` growth for arbitrary `r = t + 1 ≥ 2`**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for arbitrary
`t ≥ 1` and polynomial degree `d`). If `c l ≤ exp(C l^d)`, there is `p_th > 0`
such that every nonnegative sequence with `q_l ≤ c_l q_{l-1}^r` satisfies
`q_L ≤ (q_0 / p_th)^{r^L} p_th` for all `L`. -/
theorem exists_threshold_of_rec_pow_le_exp_poly {r : ℕ} (hr : 2 ≤ r) (C : ℝ) (d : ℕ) :
    ∃ pth : ℝ, 0 < pth ∧ ∀ (q c : ℕ → ℝ),
      (∀ l, 0 ≤ q l) →
      (∀ l, c (l + 1) ≤ Real.exp (C * ((l + 1 : ℕ) : ℝ) ^ d)) →
      (∀ l, q (l + 1) ≤ c (l + 1) * q l ^ r) →
      ∀ L, q L ≤ (q 0 / pth) ^ r ^ L * pth := by
  let cBar : ℕ → ℝ := fun l => Real.exp (C * (l : ℝ) ^ d)
  have hcBar_pos : ∀ l, 0 < cBar (l + 1) := fun _ => Real.exp_pos _
  have hsum : Summable fun l : ℕ => Real.log (cBar (l + 1)) / (r : ℝ) ^ (l + 1) := by
    have heq : (fun l : ℕ => Real.log (cBar (l + 1)) / (r : ℝ) ^ (l + 1)) =
        fun l : ℕ => C * (((l + 1 : ℕ) : ℝ) ^ d / (r : ℝ) ^ (l + 1)) := by
      funext l
      simp only [cBar, Real.log_exp]
      ring
    rw [heq]
    exact (summable_pow_div_pow hr d).mul_left C
  obtain ⟨pth, hpth_pos, hbound⟩ := exists_threshold_of_summable_log_pow hr hcBar_pos hsum
  refine ⟨pth, hpth_pos, fun q c hq0 hc hrec L => hbound q hq0 (fun l => ?_) L⟩
  exact (hrec l).trans (mul_le_mul_of_nonneg_right (hc l) (pow_nonneg (hq0 l) r))

/-- General-`t` version of `choose_two_le_two_rpow_of_le_mul_two_rpow`: if
`A ≤ a * 2^{b (l + 2)}` with `a ≥ 1`, `b ≥ 0`, `l ≥ 1`, then
`C(A, t + 1) ≤ 2^{3 (t + 1) (log₂ a + b) l}`. -/
theorem choose_succ_le_two_rpow_of_le_mul_two_rpow {A t : ℕ} {a b : ℝ} (ha : 1 ≤ a) (hb : 0 ≤ b)
    {l : ℕ} (hl : 1 ≤ l) (hA : (A : ℝ) ≤ a * (2 : ℝ) ^ (b * (l + 2))) :
    (A.choose (t + 1) : ℝ) ≤ (2 : ℝ) ^ (3 * (t + 1 : ℕ) * (Real.logb 2 a + b) * l) := by
  have hla : 0 ≤ Real.logb 2 a := Real.logb_nonneg one_lt_two ha
  have hl' : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have hA' : (A : ℝ) ≤ (2 : ℝ) ^ ((Real.logb 2 a + b) * (l + 2)) := by
    refine hA.trans ?_
    calc a * (2 : ℝ) ^ (b * (l + 2)) = (2 : ℝ) ^ (Real.logb 2 a) * (2 : ℝ) ^ (b * (l + 2)) := by
          rw [Real.rpow_logb two_pos (by norm_num) (by linarith)]
      _ ≤ (2 : ℝ) ^ (Real.logb 2 a * (l + 2)) * (2 : ℝ) ^ (b * (l + 2)) := by
          refine mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le one_le_two ?_)
            (Real.rpow_nonneg zero_le_two _)
          nlinarith
      _ = (2 : ℝ) ^ ((Real.logb 2 a + b) * (l + 2)) := by
          rw [← Real.rpow_add two_pos]
          ring_nf
  have hc : (A.choose (t + 1) : ℝ) ≤ (A : ℝ) ^ (t + 1) := by
    exact_mod_cast Nat.choose_le_pow A (t + 1)
  calc (A.choose (t + 1) : ℝ) ≤ (A : ℝ) ^ (t + 1) := hc
    _ ≤ ((2 : ℝ) ^ ((Real.logb 2 a + b) * (l + 2))) ^ (t + 1) :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hA' (t + 1)
    _ = (2 : ℝ) ^ (((t + 1 : ℕ) : ℝ) * (Real.logb 2 a + b) * (l + 2)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
        ring_nf
    _ ≤ (2 : ℝ) ^ (3 * (t + 1 : ℕ) * (Real.logb 2 a + b) * l) := by
        refine Real.rpow_le_rpow_of_exponent_le one_le_two ?_
        have hpos : 0 ≤ ((t + 1 : ℕ) : ℝ) * (Real.logb 2 a + b) := by positivity
        nlinarith

section GeneralChain

variable {Out : Type v} [Fintype Out] {I : Type*} [Fintype I]

/-- **Accuracy of a chain of `t`-error-correcting codes changing with the level**
(Yamasaki–Koashi, arXiv:2207.08826v3, Theorem `general_logical_error_rate` for arbitrary
`t ≥ 1`). Let level `m` simulate level `m + 1` with malignant `(t + 1)`-sets inside extended
rectangles of at most `A (m + 1)` locations and `C(A l, t + 1) ≤ 2^{α l}`. With
`p_th = 2^{-α (t + 1) / t²}`, under adversarial local stochastic noise of rate `p`,
`statDist ν.out (M L).ideal ≤ T (p / p_th)^{(t + 1)^L} p_th`. -/
theorem statDist_out_ideal_le_of_exRecs_pow_of_le_two_rpow {Loc : ℕ → Type u}
    [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)] {t : ℕ} (ht : 1 ≤ t)
    (M : ∀ m, NoisyCircuit (Loc m) Out) (L : ℕ) [Fintype (Loc L)]
    (R : ∀ m < L, LevelReduction (M m) (M (m + 1))) (E : ∀ m, Loc (m + 1) → Finset (Loc m))
    {A : ℕ → ℕ}
    (hE : ∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard (t + 1))
    (hA : ∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) {α p : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ m < L, ((A (m + 1)).choose (t + 1) : ℝ) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ))) (hp : 0 ≤ p)
    (ν : AdvNoise (M 0) I) (hν : ∀ l, ν.rate l ≤ p) :
    let pth : ℝ := (2 : ℝ) ^ (-(α * ((t + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) - 1) ^ 2))
    statDist ν.out (M L).ideal ≤ Fintype.card (Loc L) * ((p / pth) ^ (t + 1) ^ L * pth) :=
  statDist_out_ideal_le_of_le_two_rpow_mul_pow (r := t + 1) (by omega) M
    (c := fun l => ((A l).choose (t + 1) : ℝ)) hα0 hp L (fun _ _ => Nat.cast_nonneg _) hα
    (fun m hm => (R m hm).levelReduces_choose (t := t) (E m) (hE m hm) (hA m hm)
      (levelRatePow_nonneg (r := t + 1) (c := fun l => ((A l).choose (t + 1) : ℝ)) hp
        (fun _ _ => Nat.cast_nonneg _) m hm.le)) ν hν

/-- Below a threshold `p_th > 0`, `T (p / p_th)^{r^L} p_th → 0` as `L → ∞` for any `r ≥ 2`. -/
theorem exists_level_mul_threshold_pow_le {r : ℕ} (hr : 2 ≤ r) {pth p : ℝ} (hpth_pos : 0 < pth)
    (hp : 0 ≤ p) (hplt : p < pth) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ n ≤ T, (n : ℝ) * ((p / pth) ^ r ^ L * pth) ≤ ε := by
  set x := p / pth
  have hx0 : 0 ≤ x := div_nonneg hp hpth_pos.le
  have hx1 : x < 1 := (div_lt_one hpth_pos).2 hplt
  have ht : Tendsto (fun k : ℕ => ((T : ℝ) * pth) * x ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1).const_mul ((T : ℝ) * pth)
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 (ht.eventually (ge_mem_nhds hε))
  refine ⟨L₀, fun L hL n hn => ?_⟩
  have hpow : L ≤ r ^ L := le_trans Nat.lt_two_pow_self.le (Nat.pow_le_pow_left hr L)
  have hle : (n : ℝ) * (x ^ r ^ L * pth) ≤ ((T : ℝ) * pth) * x ^ r ^ L := by
    have hn' : (n : ℝ) ≤ T := by exact_mod_cast hn
    have hxp : 0 ≤ x ^ r ^ L * pth := mul_nonneg (pow_nonneg hx0 _) hpth_pos.le
    calc (n : ℝ) * (x ^ r ^ L * pth) ≤ (T : ℝ) * (x ^ r ^ L * pth) :=
          mul_le_mul_of_nonneg_right hn' hxp
      _ = ((T : ℝ) * pth) * x ^ r ^ L := by ring
  exact hle.trans (hL₀ _ (hL.trans hpow))

/-- **Uniform threshold `2^{-α (t + 1) / t²}` for `t`-error-correcting growing codes**
(Yamasaki–Koashi, Theorem `general_logical_error_rate` for arbitrary `t ≥ 1`). -/
theorem exists_level_of_exRecs_pow_of_le_two_rpow {t : ℕ} (ht : 1 ≤ t) {A : ℕ → ℕ} {α p : ℝ}
    (hα0 : 0 ≤ α)
    (hα : ∀ m, ((A (m + 1)).choose (t + 1) : ℝ) ≤ (2 : ℝ) ^ (α * (m + 1 : ℕ))) (hp : 0 ≤ p)
    (hpth : p < (2 : ℝ) ^ (-(α * ((t + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) - 1) ^ 2)))
    (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
      ∀ (Loc : ℕ → Type u) [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)] [Fintype (Loc L)]
      (M : ∀ m, NoisyCircuit (Loc m) Out) (R : ∀ m < L, LevelReduction (M m) (M (m + 1)))
      (E : ∀ m, Loc (m + 1) → Finset (Loc m)),
      (∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard (t + 1)) →
      (∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) → Fintype.card (Loc L) ≤ T →
      ∀ ν : AdvNoise (M 0) I, (∀ l, ν.rate l ≤ p) → statDist ν.out (M L).ideal ≤ ε := by
  let pth : ℝ := (2 : ℝ) ^ (-(α * ((t + 1 : ℕ) : ℝ) / (((t + 1 : ℕ) : ℝ) - 1) ^ 2))
  obtain ⟨L₀, hL₀⟩ := exists_level_mul_threshold_pow_le (r := t + 1) (by omega)
    (Real.rpow_pos_of_pos two_pos _) hp hpth T hε
  exact ⟨L₀, fun L hL Loc _ _ _ M R E hE hA hT ν hν =>
    (statDist_out_ideal_le_of_exRecs_pow_of_le_two_rpow ht M L R E hE hA hα0
      (fun m _ => hα m) hp ν hν).trans (hL₀ L hL _ hT)⟩

/-- **Yamasaki–Koashi Theorem `general_logical_error_rate` for arbitrary `t ≥ 1` and
`A(l) ≤ exp(C l^d)` against the abstract `LevelReduction` interface.**
If the extended-rectangle sizes grow at most as `A(l) ≤ exp(C l^d)` (`C ≥ 0`, `d : ℕ`), there
exists a positive threshold `p_th > 0` such that every chain of `L` level reductions with
malignant `(t + 1)`-sets inside rectangles of size at most `A(l)` satisfies
`statDist ν.out (M L).ideal ≤ T (p / p_th)^{(t + 1)^L} p_th`, and for every `0 ≤ p < p_th`,
`T`, and `ε > 0`, sufficiently large `L` achieves `statDist ≤ ε`. -/
theorem exists_threshold_of_exRecs_pow_of_le_exp_poly {t : ℕ} (ht : 1 ≤ t) {A : ℕ → ℕ}
    (C : ℝ) (d : ℕ)
    (hA_exp : ∀ m, (A (m + 1) : ℝ) ≤ Real.exp (C * ((m + 1 : ℕ) : ℝ) ^ d)) :
    ∃ pth : ℝ, 0 < pth ∧
      (∀ (L : ℕ) (Loc : ℕ → Type u) [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)]
        [Fintype (Loc L)] (M : ∀ m, NoisyCircuit.{u, v, w} (Loc m) Out)
        (R : ∀ m < L, LevelReduction (M m) (M (m + 1)))
        (E : ∀ m, Loc (m + 1) → Finset (Loc m)),
        (∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard (t + 1)) →
        (∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) →
        ∀ {p : ℝ}, 0 ≤ p → ∀ ν : AdvNoise (M 0) I, (∀ l, ν.rate l ≤ p) →
        statDist ν.out (M L).ideal ≤ Fintype.card (Loc L) * ((p / pth) ^ (t + 1) ^ L * pth)) ∧
      (∀ {p : ℝ}, 0 ≤ p → p < pth → ∀ (T : ℕ) {ε : ℝ}, 0 < ε →
        ∃ L₀ : ℕ, ∀ L, L₀ ≤ L →
          ∀ (Loc : ℕ → Type u) [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)]
          [Fintype (Loc L)] (M : ∀ m, NoisyCircuit.{u, v, w} (Loc m) Out)
          (R : ∀ m < L, LevelReduction (M m) (M (m + 1)))
          (E : ∀ m, Loc (m + 1) → Finset (Loc m)),
          (∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard (t + 1)) →
          (∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) → Fintype.card (Loc L) ≤ T →
          ∀ ν : AdvNoise (M 0) I, (∀ l, ν.rate l ≤ p) → statDist ν.out (M L).ideal ≤ ε) := by
  obtain ⟨pth, hpth_pos, hrec⟩ :=
    exists_threshold_of_rec_pow_le_exp_poly (r := t + 1) (by omega) (((t + 1 : ℕ) : ℝ) * C) d
  let c : ℕ → ℝ := fun l => ((A l).choose (t + 1) : ℝ)
  have hc_le : ∀ m, c (m + 1) ≤ Real.exp (((t + 1 : ℕ) : ℝ) * C * ((m + 1 : ℕ) : ℝ) ^ d) := by
    intro m
    have hch : c (m + 1) ≤ (A (m + 1) : ℝ) ^ (t + 1) := by
      dsimp only [c]
      exact_mod_cast Nat.choose_le_pow (A (m + 1)) (t + 1)
    calc c (m + 1) ≤ (A (m + 1) : ℝ) ^ (t + 1) := hch
      _ ≤ (Real.exp (C * ((m + 1 : ℕ) : ℝ) ^ d)) ^ (t + 1) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) (hA_exp m) (t + 1)
      _ = Real.exp (((t + 1 : ℕ) : ℝ) * C * ((m + 1 : ℕ) : ℝ) ^ d) := by
          rw [← Real.exp_natCast_mul]
          ring_nf
  have hmain : ∀ (L : ℕ) (Loc : ℕ → Type u) [∀ m, DecidableEq (Loc m)] [∀ m, Finite (Loc m)]
      [Fintype (Loc L)] (M : ∀ m, NoisyCircuit.{u, v, w} (Loc m) Out)
      (R : ∀ m < L, LevelReduction (M m) (M (m + 1)))
      (E : ∀ m, Loc (m + 1) → Finset (Loc m)),
      (∀ m (hm : m < L) j, (R m hm).malignant j ⊆ (E m j).powersetCard (t + 1)) →
      (∀ m < L, ∀ j, #(E m j) ≤ A (m + 1)) →
      ∀ {p : ℝ}, 0 ≤ p → ∀ ν : AdvNoise (M 0) I, (∀ l, ν.rate l ≤ p) →
      statDist ν.out (M L).ideal ≤ Fintype.card (Loc L) * ((p / pth) ^ (t + 1) ^ L * pth) := by
    intro L Loc _ _ _ M R E hE hA p hp ν hν
    have hnonneg : ∀ m, 0 ≤ levelRatePow (t + 1) c p m := fun m =>
      levelRatePow_nonneg (r := t + 1) (c := c) hp (fun _ _ => Nat.cast_nonneg _) m le_rfl
    have hred : ∀ m < L, LevelReduces I (M m) (M (m + 1))
        (levelRatePow (t + 1) c p m) (levelRatePow (t + 1) c p (m + 1)) := fun m hm =>
      (R m hm).levelReduces_choose (t := t) (E m) (hE m hm) (hA m hm) (hnonneg m)
    obtain ⟨ν', hout, hrate⟩ := LevelReduces.chain M (levelRatePow (t + 1) c p) L hred ν hν
    rw [← hout]
    refine (ν'.statDist_out_ideal_le_card_mul hrate).trans ?_
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    exact hrec (levelRatePow (t + 1) c p) c hnonneg hc_le (fun _ => le_rfl) L
  refine ⟨pth, hpth_pos, hmain, fun {p} hp hplt T {ε} hε => ?_⟩
  obtain ⟨L₀, hL₀⟩ := exists_level_mul_threshold_pow_le (r := t + 1) (by omega) hpth_pos hp hplt T
    hε
  exact ⟨L₀, fun L hL Loc _ _ _ M R E hE hA hT ν hν =>
    (hmain L Loc M R E hE hA hp ν hν).trans (hL₀ L hL _ hT)⟩

end GeneralChain

end GeneralOrder
