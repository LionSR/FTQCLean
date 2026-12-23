/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field

/-!
# Pure differential privacy: post-processing, composition and the exponential mechanism

A *mechanism* maps each dataset `d : D` to a probability vector `M d : R → ℝ` on a finite
output set. Given a neighbouring relation `Adj` on datasets, `M` is `ε`-differentially private
if `Pr[M d ∈ S] ≤ e^ε Pr[M d' ∈ S]` for all neighbours `d, d'` and all events `S`
(`DP.IsDP`). On a finite output set this is equivalent to the pointwise bound
`M d r ≤ e^ε M d' r` (`DP.isDP_iff`).

* `DP.postprocess`: post-processing by any (randomized) map preserves `ε`-DP.
* `DP.compose`: adaptive composition of an `ε₁`-DP and an `ε₂`-DP mechanism is
  `(ε₁ + ε₂)`-DP. In particular `k` independent runs are `kε`-DP (`DP.compose_iter`).
* `DP.group`: datasets at distance `k` are protected with parameter `kε`.
* `DP.randomizedResponse_isDP`: Warner's randomized response, reporting a bit truthfully with
  probability `e^ε/(1 + e^ε)`, is `ε`-DP.
* `DP.expMech_isDP` (McSherry–Talwar 2007): for a score of sensitivity `Δ`, sampling `r` with
  probability `∝ exp(ε q(d, r)/(2Δ))` is `ε`-DP.
* `DP.expMech_utility`: it outputs a score below `OPT - c` with probability at most
  `|R| exp(-εc/(2Δ))`.

## References

* C. Dwork, F. McSherry, K. Nissim and A. Smith, *Calibrating noise to sensitivity in private
  data analysis*, TCC 2006.
* F. McSherry and K. Talwar, *Mechanism design via differential privacy*, FOCS 2007.
* C. Dwork and A. Roth, *The Algorithmic Foundations of Differential Privacy*, Found. Trends
  Theor. Comput. Sci. 9 (2014), §2–3.
-/

open Finset Real

namespace DP

variable {D R R' : Type*} [Fintype R] [Fintype R']

/-- `M` is `ε`-differentially private with respect to `Adj`. -/
def IsDP (Adj : D → D → Prop) (ε : ℝ) (M : D → R → ℝ) : Prop :=
  ∀ d d', Adj d d' → ∀ S : Finset R, ∑ r ∈ S, M d r ≤ exp ε * ∑ r ∈ S, M d' r

omit [Fintype R] in
/-- **Pointwise characterization** of pure differential privacy on a finite output set. -/
theorem isDP_iff {Adj : D → D → Prop} {ε : ℝ} {M : D → R → ℝ} :
    IsDP Adj ε M ↔ ∀ d d', Adj d d' → ∀ r, M d r ≤ exp ε * M d' r := by
  constructor
  · intro h d d' hd r
    simpa using h d d' hd {r}
  · intro h d d' hd S
    rw [mul_sum]
    exact sum_le_sum fun r _ => h d d' hd r

omit [Fintype R'] in
/-- **Post-processing**: applying a randomized map `K` (a nonnegative kernel) to the output of an
`ε`-DP mechanism gives an `ε`-DP mechanism. -/
theorem postprocess {Adj : D → D → Prop} {ε : ℝ} {M : D → R → ℝ} (hM : IsDP Adj ε M)
    (K : R → R' → ℝ) (hK : ∀ r r', 0 ≤ K r r') :
    IsDP Adj ε (fun d r' => ∑ r, M d r * K r r') := by
  rw [isDP_iff] at hM ⊢
  intro d d' hd r'
  rw [mul_sum]
  exact sum_le_sum fun r _ => by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right (hM d d' hd r) (hK r r')

omit [Fintype R] [Fintype R'] in
/-- **Adaptive composition**: run `M₁`, then `M₂` on the same data with the first output as
auxiliary input. -/
theorem compose {Adj : D → D → Prop} {ε₁ ε₂ : ℝ} {M₁ : D → R → ℝ} {M₂ : D → R → R' → ℝ}
    (h₁ : IsDP Adj ε₁ M₁) (h₂ : ∀ r, IsDP Adj ε₂ (fun d => M₂ d r))
    (hM₁ : ∀ d r, 0 ≤ M₁ d r) (hM₂ : ∀ d r r', 0 ≤ M₂ d r r') :
    IsDP Adj (ε₁ + ε₂) (fun d (p : R × R') => M₁ d p.1 * M₂ d p.1 p.2) := by
  rw [isDP_iff] at h₁ ⊢
  intro d d' hd p
  have h2 := (isDP_iff.mp (h₂ p.1)) d d' hd p.2
  calc M₁ d p.1 * M₂ d p.1 p.2 ≤ (exp ε₁ * M₁ d' p.1) * (exp ε₂ * M₂ d' p.1 p.2) :=
        mul_le_mul (h₁ d d' hd p.1) h2 (hM₂ _ _ _) (by positivity [hM₁ d' p.1])
    _ = exp (ε₁ + ε₂) * (M₁ d' p.1 * M₂ d' p.1 p.2) := by rw [exp_add]; ring

/-- The `k`-fold independent repetition of a mechanism. -/
def iter (M : D → R → ℝ) : (k : ℕ) → D → (Fin k → R) → ℝ
  | 0 => fun _ _ => 1
  | k + 1 => fun d x => M d (x 0) * iter M k d (Fin.tail x)

omit [Fintype R] in
theorem iter_nonneg {M : D → R → ℝ} (hM : ∀ d r, 0 ≤ M d r) :
    ∀ k d x, 0 ≤ iter M k d x
  | 0, _, _ => zero_le_one
  | k + 1, d, _ => mul_nonneg (hM _ _) (iter_nonneg hM k d _)

omit [Fintype R] in
/-- **Basic composition**: `k` independent runs of an `ε`-DP mechanism are `kε`-DP. -/
theorem compose_iter {Adj : D → D → Prop} {ε : ℝ} {M : D → R → ℝ} (hM : IsDP Adj ε M)
    (hM0 : ∀ d r, 0 ≤ M d r) : ∀ k : ℕ, IsDP Adj (k * ε) (iter M k) := by
  intro k
  rw [isDP_iff] at hM ⊢
  induction k with
  | zero => intro d d' _ x; simp [iter]
  | succ k ih =>
    intro d d' hd x
    simp only [iter]
    calc M d (x 0) * iter M k d (Fin.tail x)
        ≤ (exp ε * M d' (x 0)) * (exp (k * ε) * iter M k d' (Fin.tail x)) :=
          mul_le_mul (hM d d' hd _) (ih d d' hd _) (iter_nonneg hM0 _ _ _)
            (by positivity [hM0 d' (x 0)])
      _ = exp ((↑(k + 1) : ℝ) * ε) * (M d' (x 0) * iter M k d' (Fin.tail x)) := by
          rw [show ((↑(k + 1) : ℝ)) * ε = ε + k * ε by push_cast; ring, exp_add]; ring

/-- Datasets reachable in exactly `k` neighbour steps. -/
def Reach (Adj : D → D → Prop) : ℕ → D → D → Prop
  | 0 => fun d d' => d = d'
  | k + 1 => fun d d' => ∃ e, Adj d e ∧ Reach Adj k e d'

omit [Fintype R] in
/-- **Group privacy**: at distance `k`, `M d r ≤ e^{kε} M d' r`. -/
theorem group {Adj : D → D → Prop} {ε : ℝ} {M : D → R → ℝ} (hM : IsDP Adj ε M) :
    ∀ (k : ℕ) (d d' : D), Reach Adj k d d' →
      ∀ r, M d r ≤ exp (k * ε) * M d' r := by
  rw [isDP_iff] at hM
  intro k
  induction k with
  | zero => intro d d' h r; subst h; simp
  | succ k ih =>
    rintro d d' ⟨e, hde, hed⟩ r
    calc M d r ≤ exp ε * M e r := hM d e hde r
      _ ≤ exp ε * (exp (k * ε) * M d' r) :=
          mul_le_mul_of_nonneg_left (ih e d' hed r) (exp_pos _).le
      _ = exp ((↑(k + 1) : ℝ) * ε) * M d' r := by
          rw [show ((↑(k + 1) : ℝ)) * ε = ε + k * ε by push_cast; ring, exp_add]; ring

/-! ### Randomized response -/

/-- Randomized response on one bit: tell the truth with probability `e^ε/(1 + e^ε)`. -/
noncomputable def randomizedResponse (ε : ℝ) (b r : Bool) : ℝ :=
  if r = b then exp ε / (1 + exp ε) else 1 / (1 + exp ε)

theorem randomizedResponse_sum (ε : ℝ) (b : Bool) : ∑ r, randomizedResponse ε b r = 1 := by
  have h : (0 : ℝ) < 1 + exp ε := by positivity
  rw [Fintype.sum_bool]
  cases b
  · simp only [randomizedResponse]; simp; field_simp
  · simp only [randomizedResponse]; simp; field_simp; ring

/-- **Randomized response is `ε`-DP** (any two bits are neighbours). -/
theorem randomizedResponse_isDP {ε : ℝ} (hε : 0 ≤ ε) :
    IsDP (fun _ _ => True) ε (randomizedResponse ε) := by
  rw [isDP_iff]
  intro b b' _ r
  have h : (0 : ℝ) < 1 + exp ε := by positivity
  have h1 : (1 : ℝ) ≤ exp ε := one_le_exp hε
  simp only [randomizedResponse]
  split_ifs <;> rw [mul_div_assoc'] <;> apply div_le_div_of_nonneg_right _ h.le <;> nlinarith

/-! ### The exponential mechanism -/

variable [Nonempty R]

/-- The exponential mechanism with score `q`, privacy `ε` and sensitivity `Δ`. -/
noncomputable def expMech (q : D → R → ℝ) (ε Δ : ℝ) (d : D) (r : R) : ℝ :=
  exp (ε * q d r / (2 * Δ)) / ∑ s, exp (ε * q d s / (2 * Δ))

theorem Z_pos (q : D → R → ℝ) (ε Δ : ℝ) (d : D) : 0 < ∑ s : R, exp (ε * q d s / (2 * Δ)) :=
  sum_pos (fun _ _ => exp_pos _) univ_nonempty

theorem expMech_nonneg (q : D → R → ℝ) (ε Δ : ℝ) (d : D) (r : R) : 0 ≤ expMech q ε Δ d r :=
  div_nonneg (exp_pos _).le (Z_pos q ε Δ d).le

theorem expMech_sum (q : D → R → ℝ) (ε Δ : ℝ) (d : D) : ∑ r, expMech q ε Δ d r = 1 := by
  simp only [expMech, ← Finset.sum_div]
  exact div_self (Z_pos q ε Δ d).ne'

/-- **The exponential mechanism is `ε`-DP** for a score of sensitivity `Δ`. -/
theorem expMech_isDP {Adj : D → D → Prop} {q : D → R → ℝ} {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ)
    (hq : ∀ d d', Adj d d' → ∀ r, |q d r - q d' r| ≤ Δ) :
    IsDP Adj ε (expMech q ε Δ) := by
  rw [isDP_iff]
  intro d d' hd r
  have hstep : ∀ s, ε * q d s / (2 * Δ) ≤ ε * q d' s / (2 * Δ) + ε / 2 := by
    intro s
    have h := abs_le.mp (hq d d' hd s)
    have : ε * q d s / (2 * Δ) - ε * q d' s / (2 * Δ) ≤ ε / 2 ∧
        ε * q d' s / (2 * Δ) - ε * q d s / (2 * Δ) ≤ ε / 2 := by
      constructor <;> rw [← sub_div, div_le_div_iff₀ (by positivity) (by norm_num)] <;>
        nlinarith [h.1, h.2]
    linarith [this.1, this.2]
  have hstep' : ∀ s, ε * q d' s / (2 * Δ) ≤ ε * q d s / (2 * Δ) + ε / 2 := by
    intro s
    have h := abs_le.mp (hq d d' hd s)
    have : ε * q d s / (2 * Δ) - ε * q d' s / (2 * Δ) ≤ ε / 2 ∧
        ε * q d' s / (2 * Δ) - ε * q d s / (2 * Δ) ≤ ε / 2 := by
      constructor <;> rw [← sub_div, div_le_div_iff₀ (by positivity) (by norm_num)] <;>
        nlinarith [h.1, h.2]
    linarith [this.1, this.2]
  have hnum : exp (ε * q d r / (2 * Δ)) ≤ exp (ε / 2) * exp (ε * q d' r / (2 * Δ)) := by
    rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hstep r])
  have hden : ∑ s, exp (ε * q d' s / (2 * Δ)) ≤ exp (ε / 2) * ∑ s, exp (ε * q d s / (2 * Δ)) := by
    rw [mul_sum]
    exact sum_le_sum fun s _ => by rw [← exp_add]; exact exp_le_exp.mpr (by linarith [hstep' s])
  have hZ := Z_pos q ε Δ d
  have hZ' := Z_pos q ε Δ d'
  simp only [expMech]
  rw [div_le_iff₀ hZ, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hZ']
  calc exp (ε * q d r / (2 * Δ)) * ∑ s, exp (ε * q d' s / (2 * Δ))
      ≤ (exp (ε / 2) * exp (ε * q d' r / (2 * Δ))) *
          (exp (ε / 2) * ∑ s, exp (ε * q d s / (2 * Δ))) :=
        mul_le_mul hnum hden hZ'.le (by positivity)
    _ = exp ε * exp (ε * q d' r / (2 * Δ)) * ∑ s, exp (ε * q d s / (2 * Δ)) := by
        rw [show exp ε = exp (ε / 2) * exp (ε / 2) by rw [← exp_add]; ring_nf]; ring

/-- **Utility of the exponential mechanism**: with `OPT = maxᵣ q(d, r)`, the probability of
outputting a score at most `OPT - c` is at most `|R| exp(-εc/(2Δ))`. -/
theorem expMech_utility (q : D → R → ℝ) {ε Δ : ℝ} (hε : 0 ≤ ε) (hΔ : 0 < Δ) (d : D) (c : ℝ) :
    ∑ r ∈ univ.filter (fun r => q d r ≤ univ.sup' univ_nonempty (q d) - c), expMech q ε Δ d r ≤
      Fintype.card R * exp (-(ε * c) / (2 * Δ)) := by
  set OPT := univ.sup' univ_nonempty (q d)
  obtain ⟨r₀, -, hr₀⟩ := exists_mem_eq_sup' univ_nonempty (q d)
  have hZ : exp (ε * OPT / (2 * Δ)) ≤ ∑ s, exp (ε * q d s / (2 * Δ)) := by
    rw [show OPT = q d r₀ from hr₀]
    exact single_le_sum (f := fun s => exp (ε * q d s / (2 * Δ))) (fun s _ => (exp_pos _).le)
      (mem_univ r₀)
  have hZpos := Z_pos q ε Δ d
  have hbad : ∀ r ∈ univ.filter (fun r => q d r ≤ OPT - c),
      expMech q ε Δ d r ≤ exp (-(ε * c) / (2 * Δ)) := by
    intro r hr
    have hr' := (mem_filter.mp hr).2
    simp only [expMech]
    rw [div_le_iff₀ hZpos]
    calc exp (ε * q d r / (2 * Δ)) ≤ exp (-(ε * c) / (2 * Δ)) * exp (ε * OPT / (2 * Δ)) := by
          rw [← exp_add]
          apply exp_le_exp.mpr
          rw [← add_div]
          apply div_le_div_of_nonneg_right _ (by positivity)
          nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left hZ (exp_pos _).le
  calc _ ≤ ∑ r ∈ univ.filter (fun r => q d r ≤ OPT - c), exp (-(ε * c) / (2 * Δ)) :=
        sum_le_sum hbad
    _ ≤ ∑ _r : R, exp (-(ε * c) / (2 * Δ)) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (exp_pos _).le)
    _ = _ := by rw [sum_const, card_univ, nsmul_eq_mul]

end DP
