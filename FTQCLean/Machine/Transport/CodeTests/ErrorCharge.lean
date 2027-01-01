/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.DefectCharge
import FTQCLean.Machine.Transport.CodeTests.ErrorBall

/-!
# Testing coherent proximity to a stabilizer code

For a geometric deficit `q` and generators of weight at most `w`, pay the
volume of a quaternary ball on at most `min n (w*q)` effective sites.
This works even for a noninteger deficit and without a column-weight bound.
The visible space and the set of relevant sites can vary across noise histories.
-/

open Real Finset Module Pauli KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {C : StabCode δ} {G : B → Pauli δ} {w : ℕ} {f : δ ↪ A}
  {params : Params} {c : Conf A} {σ : List (Op A)} {ν : Conf A → PhaseNoise A}
  {q p : ℝ}

namespace PhaseNoise

theorem evolve_mul (u : ℝ) (T : FlatCircuit A → ℝ) :
    evolve ν params c σ (fun m => u * T m) = u * evolve ν params c σ T := by
  simpa only [Fintype.sum_unique] using
    evolve_weighted (ν := ν) (params := params) (c := c) (σ := σ)
      (fun _ : Unit => u) (fun _ => T)

/-- The test probability is the mass of the reachable syndromes under the
actual output law, including all the unobserved phase errors. -/
theorem evolve_errorTest [Fintype B] (hG : C.IsGeneratedBy G)
    (r : ℕ) (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2) :
    evolve ν params c σ (errorTest C r g f a F x) =
      ∑ s ∈ errorSyndromes G r, outputLaw ν params c σ G g f a F x s := by
  classical
  let S := errorSyndromes G r
  have he := evolve_weighted (ν := ν) (params := params) (c := c) (σ := σ)
    (fun _ : S => 1) (fun s m => (corrected m g f a F).syndromeLaw G x s.val)
  simp only [one_mul] at he
  rw [← sum_attach S]
  refine Eq.trans ?_ he
  congr 1
  funext m
  rw [errorTest, errorProbability_eq _ hG, ← sum_attach S]
  rfl

theorem evolve_error_le_one (C : StabCode δ)
    (r : ℕ) (g f : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2) :
    evolve ν params c σ (errorTest C r g f a F x) ≤ 1 := by
  obtain ⟨M, hM⟩ := C.exists_isBasis
  rw [evolve_errorTest hM.isGeneratedBy]
  refine le_trans ?_ (sum_outputLaw (ν := ν) (params := params) (c := c) (σ := σ)
    hM.isGeneratedBy g f a F x).le
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => outputLaw_nonneg ..

end PhaseNoise

open PhaseNoise MaskedLayer

omit [DecidableEq δ] in
/-- An affine upper bound on the conditional log score transfers to the
effective deficit, even if the intercept is nonzero. -/
theorem CheckDeficit.log_budget (h : CheckDeficit C f (evolve ν params c σ) q)
    {η : ℝ} (hη : 0 < η) (hη' : η ≤ log 2) (b : ℝ) (T : FlatCircuit A → ℝ)
    (hT : ∀ L : List (MaskedLayer A),
      exp (((C.rank - finrank F2 (checks L f C) : ℕ) : ℝ) * η) * mix L T ≤ exp b) :
    evolve ν params c σ T ≤ exp (b - q * η) := by
  have hc : CheckBound C f η (fun m => exp (-b) * T m) := by
    refine ⟨hη, hη', fun L => ?_⟩
    rw [mix_mul, mul_left_comm, exp_neg, inv_mul_le_iff₀ (exp_pos _), mul_one]
    exact hT L
  have he := h hc
  rw [evolve_mul, exp_neg, inv_mul_le_iff₀ (exp_pos _), ← exp_add, ← sub_eq_add_neg] at he
  exact he

/-- A probability controlled by a quaternary volume on at most
`min n (w*t)` sites for `t` missing checks. The scalar `z` is the
unnormalized branch mass, including possibly impossible records. -/
structure BallEstimate (n w r : ℕ) (q P : ℝ) : Prop where
  le_one : P ≤ 1
  charge : ∀ ⦃η b : ℝ⦄, 0 < η → η ≤ log 2 →
    (∀ ⦃t : ℕ⦄ ⦃y z : ℝ⦄, 0 ≤ z →
      2 ^ t * y ≤ hammingBallCard 4 (min n (w * t)) r * z →
        exp (t * η) * y ≤ exp b * z) → P ≤ exp (b - q * η)

/-- A fixed schedule obeys the conditional ball estimate without any
independence requirement on the physical output errors. -/
theorem CheckDeficit.ball (h : CheckDeficit C f (evolve ν params c σ) q)
    (hG : C.IsGeneratedBy G) (hw : ∀ i, (G i).support.card ≤ w)
    (r : ℕ) (g : δ ↪ A) (a : A → F2) (F : List F2 → Outside f → Pauli δ) (x : δ → F2) :
    BallEstimate (Fintype.card δ) w r q (evolve ν params c σ (errorTest C r g f a F x)) := by
  refine ⟨evolve_error_le_one .., fun _ b hη hη' hc => h.log_budget hη hη' b _ fun L => ?_⟩
  rw [← mul_one (exp b)]
  exact hc zero_le_one (by rw [mul_one]; exact error_ball L hG hw r g f a F x)

private theorem volume_price {n w t r : ℕ} {y z a b : ℝ} (hz : 0 ≤ z)
    (hy : 2 ^ t * y ≤ hammingBallCard 4 (min n (w * t)) r * z)
    (hp : 0 < p) (hp' : p ≤ 1)
    (ha : (min n (w * t) : ℕ) ≤ b + a * t) :
    exp (t * (log 2 - a * log (1 + 3 * p))) * y ≤
      exp (b * log (1 + 3 * p) - r * log p) * z := by
  let u := log (1 + 3 * p)
  let N := min n (w * t)
  have hu : 0 ≤ u := log_nonneg (by linarith)
  have he : exp (t * log 2 + r * log p) * y ≤ exp ((b + a * t) * u) * z := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right ha hu)) hz)
    unfold u
    rw [exp_add, exp_natCast_mul, exp_log (by norm_num : (0 : ℝ) < 2),
      exp_natCast_mul, exp_log hp, exp_natCast_mul, exp_log (by positivity), mul_right_comm]
    refine (mul_le_mul_of_nonneg_right hy (pow_nonneg hp.le r)).trans ?_
    rw [mul_right_comm]
    refine mul_le_mul_of_nonneg_right ?_ hz
    simpa using hammingBallCard_mul_pow_le 4 N r hp.le hp'
  apply le_of_mul_le_mul_left _ (exp_pos (a * t * u + r * log p))
  rw [← mul_assoc, ← exp_add, ← mul_assoc, ← exp_add]
  convert he using 2 <;> unfold u <;> congr 1 <;> ring

variable {n r : ℕ} {P : ℝ}

/-- **Coherent error-ball bound.** The number of effective sites is the
smaller of the data length and `w * q`. Pay a factor two for each missing
check, and a volume factor for all possible locations and types of errors. -/
theorem BallEstimate.exponential (h : BallEstimate n w r q P)
    (hq : 0 ≤ q) (hp : 0 < p) (hp' : p ≤ 1) :
    P ≤ exp (min (n : ℝ) (w * q) * log (1 + 3 * p) - q * log 2 - r * log p) := by
  let u := log (1 + 3 * p)
  have hu : 0 ≤ u := log_nonneg (by linarith)
  have aff (α b : ℝ) (ha : 0 ≤ α) (hη : α * u < log 2)
      (hl : ∀ t : ℕ, (min n (w * t) : ℕ) ≤ b + α * t) :
      P ≤ exp ((b + α * q) * u - q * log 2 - r * log p) := by
    refine (h.charge (b := b * u - r * log p)
      (sub_pos.mpr hη) (sub_le_self _ (mul_nonneg ha hu))
      (fun _ _ _ hz hy => volume_price hz hy hp hp' (hl _))).trans_eq ?_
    congr 1
    ring
  by_cases hn : (n : ℝ) ≤ w * q
  · rw [min_eq_left hn]
    simpa [u] using aff 0 n le_rfl
      (by rw [zero_mul]; exact log_pos (by norm_num)) (by intro t; simp)
  rw [min_eq_right (not_le.mp hn).le]
  by_cases hη : w * u < log 2
  · simpa [u] using aff w 0 (Nat.cast_nonneg _) hη (by intro t; simp)
  refine h.le_one.trans (one_le_exp_iff.mpr ?_)
  unfold u at hη
  linarith only [mul_le_mul_of_nonneg_right (not_lt.mp hη) hq,
    mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg r) (log_nonpos hp.le hp')]

end AtomArray.Transport
