/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.HypercubeLogSobolev
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Herbst's argument: sub-Gaussian concentration from log-Sobolev on the hypercube

Let `g : {0,1}ⁿ → ℝ` and suppose that the *local squared variation* is bounded pointwise:
`∑ᵢ (g x - g xⁱ)² ≤ L²` for every `x`, where `xⁱ` flips coordinate `i`. Then under the uniform
measure

`P(g ≥ E g + t) ≤ exp (-t² / L²)`   (`Herbst.card_ge_le`).

This is stronger than McDiarmid's inequality, which needs `∑ᵢ (supₓ |g x - g xⁱ|)² ≤ L²`.

## Proof

* `ent_exp_le`: apply the log-Sobolev inequality (`LogSobolev.logSobolev`) to `e^{λg/2}`, use
  `(e^{a/2} - e^{b/2})² ≤ (a - b)²/4 · (eᵃ + eᵇ)` and the involution `x ↦ xⁱ`, to get
  `Ent(e^{λg}) ≤ (λ² L² / 4) E e^{λg}`.
* `log_M_le` (Herbst): with `H(λ) = E e^{λg}`, `Ent(e^{λg}) = λ H' - H log H`, so
  `K(λ) = log H(λ) / λ - L² λ / 4` has `K' ≤ 0` on `(0, ∞)`; as `K(0⁺) = E g`,
  `log E e^{λg} ≤ λ E g + L² λ² / 4`.
* `card_ge_le`: Chernoff with `λ = 2t / L²`.
-/

open Finset Real Filter Topology Set

namespace Herbst

open LogSobolev

variable {n : ℕ}

/-- Flip coordinate `i`. -/
def flip (x : Fin n → Bool) (i : Fin n) : Fin n → Bool := Function.update x i (!x i)

lemma flip_flip (x : Fin n → Bool) (i : Fin n) : flip (flip x i) i = x := by
  simp [flip]

lemma sum_flip (F : (Fin n → Bool) → ℝ) (i : Fin n) : ∑ x, F (flip x i) = ∑ x, F x :=
  Fintype.sum_bijective (flip · i) (Function.Involutive.bijective fun x => flip_flip x i) _ _
    fun _ => rfl

lemma exp_half_sub_sq (a b : ℝ) :
    (exp (a / 2) - exp (b / 2)) ^ 2 ≤ (a - b) ^ 2 / 4 * (exp a + exp b) := by
  wlog hab : b ≤ a generalizing a b
  · have := this b a (le_of_not_ge hab)
    calc (exp (a / 2) - exp (b / 2)) ^ 2 = (exp (b / 2) - exp (a / 2)) ^ 2 := by ring
      _ ≤ (b - a) ^ 2 / 4 * (exp b + exp a) := this
      _ = (a - b) ^ 2 / 4 * (exp a + exp b) := by ring
  have h1 : 1 - exp (-((a - b) / 2)) ≤ (a - b) / 2 := by
    have := add_one_le_exp (-((a - b) / 2)); linarith
  have h2 : exp (a / 2) - exp (b / 2) = exp (a / 2) * (1 - exp (-((a - b) / 2))) := by
    rw [mul_sub, mul_one, ← exp_add, show a / 2 + -((a - b) / 2) = b / 2 by ring]
  have h3 : 0 ≤ 1 - exp (-((a - b) / 2)) := by
    rw [sub_nonneg]; exact exp_le_one_iff.mpr (by linarith)
  have h4 : exp (a / 2) ^ 2 = exp a := by rw [sq, ← exp_add]; ring_nf
  rw [h2, mul_pow, h4]
  have h5 : (1 - exp (-((a - b) / 2))) ^ 2 ≤ ((a - b) / 2) ^ 2 := pow_le_pow_left₀ h3 h1 2
  have h6 := mul_le_mul_of_nonneg_left h5 (exp_pos a).le
  nlinarith [exp_pos b, sq_nonneg (a - b)]

/-- **Entropy of `e^{λg}`** from the log-Sobolev inequality: if `∑ᵢ (g x - g xⁱ)² ≤ L²`
pointwise, then `Ent(e^{λg}) ≤ (λ² L² / 4) E e^{λg}`. -/
theorem ent_exp_le (g : (Fin n → Bool) → ℝ) {L : ℝ}
    (hL : ∀ x, ∑ i, (g x - g (flip x i)) ^ 2 ≤ L ^ 2) (l : ℝ) :
    Ent (fun x => exp (l * g x)) ≤ l ^ 2 * L ^ 2 / 4 * E (fun x => exp (l * g x)) := by
  have hls := logSobolev (fun x => exp (l * g x / 2))
  have hsq : ∀ x, exp (l * g x / 2) ^ 2 = exp (l * g x) := fun x => by
    rw [sq, ← exp_add]; ring_nf
  simp only [hsq] at hls
  refine hls.trans ?_
  have step : ∀ i, E (fun x => (exp (l * g x / 2) - exp (l * g (flip x i) / 2)) ^ 2) / 2 ≤
      E (fun x => l ^ 2 * (g x - g (flip x i)) ^ 2 / 4 * exp (l * g x)) := by
    intro i
    set A : (Fin n → Bool) → ℝ := fun x => l ^ 2 * (g x - g (flip x i)) ^ 2 / 4 * exp (l * g x)
    have hB : ∑ x, A (flip x i) = ∑ x, A x := sum_flip A i
    have hsplit : ∑ x, (l * g x - l * g (flip x i)) ^ 2 / 4 *
        (exp (l * g x) + exp (l * g (flip x i))) = 2 * ∑ x, A x := by
      calc _ = ∑ x, (A x + A (flip x i)) :=
            sum_congr rfl fun x _ => by simp only [A, flip_flip]; ring
        _ = 2 * ∑ x, A x := by rw [sum_add_distrib, hB]; ring
    unfold E
    calc (∑ x, (exp (l * g x / 2) - exp (l * g (flip x i) / 2)) ^ 2) / 2 ^ n / 2
        ≤ (∑ x, (l * g x - l * g (flip x i)) ^ 2 / 4 *
            (exp (l * g x) + exp (l * g (flip x i)))) / 2 ^ n / 2 := by
          gcongr with x; exact exp_half_sub_sq _ _
      _ = (∑ x, A x) / 2 ^ n := by rw [hsplit]; field_simp
  calc ∑ i, E (fun x => (exp (l * g x / 2) -
          exp (l * g (Function.update x i (!x i)) / 2)) ^ 2) / 2
      ≤ ∑ i, E (fun x => l ^ 2 * (g x - g (flip x i)) ^ 2 / 4 * exp (l * g x)) :=
        sum_le_sum fun i _ => step i
    _ = E (fun x => l ^ 2 / 4 * exp (l * g x) * ∑ i, (g x - g (flip x i)) ^ 2) := by
        unfold E; rw [← sum_div, sum_comm]; congr 1
        refine sum_congr rfl fun x _ => ?_
        dsimp only; rw [mul_sum]; exact sum_congr rfl fun i _ => by ring
    _ ≤ E (fun x => l ^ 2 / 4 * exp (l * g x) * L ^ 2) :=
        E_mono fun x => mul_le_mul_of_nonneg_left (hL x) (by positivity)
    _ = l ^ 2 * L ^ 2 / 4 * E (fun x => exp (l * g x)) := by
        unfold E; rw [mul_div_assoc', mul_sum]; congr 1
        exact sum_congr rfl fun x _ => by ring

/-- The moment generating function `λ ↦ E e^{λ g}`. -/
noncomputable def M (g : (Fin n → Bool) → ℝ) (l : ℝ) : ℝ := E (fun x => exp (l * g x))

lemma M_pos (g : (Fin n → Bool) → ℝ) (l : ℝ) : 0 < M g l := by
  unfold M E
  exact div_pos (sum_pos (fun _ _ => exp_pos _) univ_nonempty) (by positivity)

lemma M_zero (g : (Fin n → Bool) → ℝ) : M g 0 = 1 := by
  simp [M, E]

lemma hasDerivAt_M (g : (Fin n → Bool) → ℝ) (l : ℝ) :
    HasDerivAt (M g) (E (fun x => g x * exp (l * g x))) l := by
  unfold M E
  have : HasDerivAt (fun l => ∑ x, exp (l * g x)) (∑ x, g x * exp (l * g x)) l := by
    refine HasDerivAt.fun_sum fun x _ => ?_
    have := ((hasDerivAt_id l).mul_const (g x)).exp
    simpa [mul_comm] using this
  exact this.div_const ((2 : ℝ) ^ n)

lemma ent_eq (g : (Fin n → Bool) → ℝ) (l : ℝ) :
    Ent (fun x => exp (l * g x)) =
      l * E (fun x => g x * exp (l * g x)) - M g l * log (M g l) := by
  unfold Ent M
  congr 1
  unfold E
  rw [mul_div_assoc', mul_sum]
  congr 1
  exact sum_congr rfl fun x _ => by dsimp only; rw [log_exp]; ring

/-- **Herbst's argument**: `log E e^{λ g} ≤ λ E g + L² λ² / 4` for `λ > 0`. -/
theorem log_M_le (g : (Fin n → Bool) → ℝ) {L : ℝ}
    (hL : ∀ x, ∑ i, (g x - g (flip x i)) ^ 2 ≤ L ^ 2) {l : ℝ} (hl : 0 < l) :
    log (M g l) ≤ l * E g + L ^ 2 / 4 * l ^ 2 := by
  set c := L ^ 2 / 4
  set K : ℝ → ℝ := fun μ => log (M g μ) / μ - c * μ
  have hK : ∀ μ, 0 < μ → HasDerivAt K
      ((E (fun x => g x * exp (μ * g x)) / M g μ * μ - log (M g μ) * 1) / μ ^ 2 - c * 1) μ :=
    fun μ hμ => (((hasDerivAt_M g μ).log (M_pos g μ).ne').div (hasDerivAt_id' μ)
      hμ.ne').sub ((hasDerivAt_id' μ).const_mul c)
  have hanti : AntitoneOn K (Ioi 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ioi 0)
    · exact fun μ hμ => (hK μ hμ).continuousAt.continuousWithinAt
    · rw [interior_Ioi]
      exact fun μ hμ => (hK μ hμ).differentiableAt.differentiableWithinAt
    · intro μ hμ
      rw [interior_Ioi] at hμ
      rw [(hK μ hμ).deriv]
      have hM := M_pos g μ
      have hent := ent_exp_le g hL μ
      rw [ent_eq] at hent
      have hμ' : (0 : ℝ) < μ := hμ
      have key : E (fun x => g x * exp (μ * g x)) / M g μ * μ - log (M g μ) * 1 =
          (μ * E (fun x => g x * exp (μ * g x)) - M g μ * log (M g μ)) / M g μ := by
        field_simp
        ring_nf
      rw [key, sub_nonpos, div_le_iff₀ (by positivity), div_le_iff₀ hM]
      have hc : c = L ^ 2 / 4 := rfl
      rw [hc]
      unfold M at hent ⊢
      linarith
  have hd : HasDerivAt (fun μ => log (M g μ)) (E g) 0 := by
    have := (hasDerivAt_M g 0).log (M_pos g 0).ne'
    simpa [M_zero] using this
  have hlim : Tendsto (fun μ => log (M g μ) / μ) (𝓝[>] 0) (𝓝 (E g)) := by
    refine hd.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t => ?_)
    simp [M_zero, smul_eq_mul, div_eq_inv_mul]
  have hKlim : Tendsto K (𝓝[>] 0) (𝓝 (E g - c * 0)) :=
    hlim.sub (((continuous_const.mul continuous_id).tendsto 0).mono_left nhdsWithin_le_nhds)
  have hKl : K l ≤ E g - c * 0 := by
    refine ge_of_tendsto hKlim ?_
    filter_upwards [Ioo_mem_nhdsGT hl] with μ hμ
    exact hanti hμ.1 hl hμ.2.le
  simp only [K, mul_zero, sub_zero] at hKl
  have : log (M g l) / l ≤ E g + c * l := by linarith
  rw [div_le_iff₀ hl] at this
  nlinarith

/-- **Sub-Gaussian concentration on the hypercube** (Herbst): if `∑ᵢ (g x - g xⁱ)² ≤ L²` for
every `x`, then `P(g ≥ E g + t) ≤ exp (-t² / L²)`. -/
theorem card_ge_le (g : (Fin n → Bool) → ℝ) {L : ℝ} (hL0 : 0 < L)
    (hL : ∀ x, ∑ i, (g x - g (flip x i)) ^ 2 ≤ L ^ 2) {t : ℝ} (ht : 0 < t) :
    (#{x | E g + t ≤ g x} : ℝ) / 2 ^ n ≤ exp (-t ^ 2 / L ^ 2) := by
  set l := 2 * t / L ^ 2
  have hl : 0 < l := by positivity
  have hM : M g l ≤ exp (l * E g + L ^ 2 / 4 * l ^ 2) :=
    (log_le_iff_le_exp (M_pos g l)).mp (log_M_le g hL hl)
  have h1 : (#{x | E g + t ≤ g x} : ℝ) ≤ ∑ x, exp (l * g x) / exp (l * (E g + t)) := by
    calc (#{x | E g + t ≤ g x} : ℝ) = ∑ x ∈ {x | E g + t ≤ g x}, (1 : ℝ) := by simp
      _ ≤ ∑ x ∈ {x | E g + t ≤ g x}, exp (l * g x) / exp (l * (E g + t)) := by
          refine sum_le_sum fun x hx => ?_
          rw [mem_filter] at hx
          rw [← exp_sub]
          exact one_le_exp (by nlinarith [hx.2])
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
  calc (#{x | E g + t ≤ g x} : ℝ) / 2 ^ n
      ≤ (∑ x, exp (l * g x) / exp (l * (E g + t))) / 2 ^ n := by gcongr
    _ = M g l / exp (l * (E g + t)) := by
        unfold M E; rw [← sum_div]; ring
    _ ≤ exp (l * E g + L ^ 2 / 4 * l ^ 2) / exp (l * (E g + t)) := by gcongr
    _ = exp (-t ^ 2 / L ^ 2) := by
        rw [← exp_sub]; congr 1; simp only [l]; field_simp; ring

end Herbst
