/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.VCUniform
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Rademacher complexity, Massart's lemma and generalisation in expectation

For a sign pattern `σ ∈ {±1}^m` (encoded by the set `T` of coordinates with `σᵢ = -1`) and a
finite set `A ⊆ ℝ^m`, the **Rademacher average** is `E_σ max_{a ∈ A} ⟨σ, a⟩`.

* **Massart's finite class lemma** (`Rademacher.massart`). If `‖a‖ ≤ R` for all `a ∈ A`, then
  `E_σ max_{a ∈ A} ⟨σ, a⟩ ≤ R √(2 log |A|)`. Proof: by Jensen and `cosh x ≤ e^{x²/2}`,
  `exp (λ E max) ≤ E exp (λ max) ≤ ∑_a E e^{λ⟨σ, a⟩} ≤ |A| e^{λ² R²/2}`; optimise `λ`.
* **VC classes** (`Rademacher.rad_le`). On a sample of size `m`, a family of VC dimension at most
  `d` has at most `Φ_d(m)` distinct indicator vectors, each of norm at most `√m`, so its
  empirical Rademacher average is at most `√m √(2 log Φ_d(m))`.
* **Generalisation in expectation** (`Rademacher.expected_sup_le`). For samples drawn from `r`,
  `E_x max_{A ∈ 𝒜} (m r(A) - #{i : xᵢ ∈ A}) ≤ 2 √m √(2 log Φ_d(m))`: replace `m r(A)` by the
  count in a ghost sample, swap coordinates with random signs, and split the supremum.

## References

* P. Massart, *Some applications of concentration inequalities to statistics*, Ann. Fac. Sci.
  Toulouse Math. 9 (2000).
* P. Bartlett and S. Mendelson, *Rademacher and Gaussian complexities: risk bounds and structural
  results*, J. Mach. Learn. Res. 3 (2002).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Chapter 26.
-/

open Finset DiscreteEntropy Real EpsilonNet UniformConvergence

namespace Rademacher

section Massart

variable {m : ℕ}

theorem sgn_compl (T : Finset (Fin m)) (i : Fin m) : sgn Tᶜ i = -sgn T i := by
  by_cases hi : i ∈ T <;> simp [sgn, hi]

/-- Flipping all signs does not change a Rademacher average. -/
theorem sum_neg_sgn (F : (Fin m → ℝ) → ℝ) :
    ∑ T : Finset (Fin m), F (fun i => -sgn T i) = ∑ T : Finset (Fin m), F (sgn T) := by
  refine Fintype.sum_equiv ⟨compl, compl, compl_compl, compl_compl⟩ _ _ fun T => ?_
  simp only [Equiv.coe_fn_mk]
  congr 1
  funext i
  rw [sgn_compl]

/-- One exponential is at most the sum of all of them. -/
private theorem exp_le_sum_exp {ι : Type*} (A : Finset ι) (F : ι → ℝ) {a : ι} (ha : a ∈ A) :
    exp (F a) ≤ ∑ b ∈ A, exp (F b) :=
  single_le_sum (f := fun b => exp (F b)) (fun b _ => (exp_pos (F b)).le) ha

/-- The exponential form of Massart's lemma: for every `l > 0`,
`l E_σ max_a ⟨σ, a⟩ ≤ log |A| + l² R² / 2`. -/
theorem massart_aux (A : Finset (Fin m → ℝ)) (hA : A.Nonempty) {R : ℝ}
    (hR : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ R ^ 2) {l : ℝ} (hl : 0 < l) :
    l * ((∑ T : Finset (Fin m), A.sup' hA fun a => ∑ i, sgn T i * a i) / 2 ^ m) ≤
      log #A + l ^ 2 * R ^ 2 / 2 := by
  set M : Finset (Fin m) → ℝ := fun T => A.sup' hA fun a => ∑ i, sgn T i * a i
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hcard : (Fintype.card (Finset (Fin m)) : ℝ) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]
    push_cast
    ring
  have hjensen : exp (l * ((∑ T, M T) / 2 ^ m)) ≤ (∑ T, exp (l * M T)) / 2 ^ m := by
    have h := convexOn_exp.map_sum_le (t := univ) (w := fun _ : Finset (Fin m) => 1 / 2 ^ m)
      (p := fun T => l * M T) (fun _ _ => by positivity)
      (by rw [sum_const, card_univ, nsmul_eq_mul, hcard]; field_simp) (fun _ _ => Set.mem_univ _)
    simp only [smul_eq_mul] at h
    have e1 : l * ((∑ T, M T) / 2 ^ m) = ∑ T : Finset (Fin m), 1 / 2 ^ m * (l * M T) := by
      rw [← mul_sum, ← mul_sum]
      ring
    have e2 : (∑ T, exp (l * M T)) / 2 ^ m = ∑ T : Finset (Fin m), 1 / 2 ^ m * exp (l * M T) := by
      rw [← mul_sum]
      ring
    rw [e1, e2]
    exact h
  have hpt : ∀ T, exp (l * M T) ≤ ∑ a ∈ A, exp (l * ∑ i, sgn T i * a i) := by
    intro T
    obtain ⟨a, ha, hMa⟩ := exists_mem_eq_sup' hA (fun a => ∑ i, sgn T i * a i)
    have hM : M T = ∑ i, sgn T i * a i := hMa
    rw [hM]
    exact exp_le_sum_exp A (fun a => l * ∑ i, sgn T i * a i) ha
  have hsum : ∀ a ∈ A, ∑ T : Finset (Fin m), exp (l * ∑ i, sgn T i * a i) ≤
      2 ^ m * exp (l ^ 2 * R ^ 2 / 2) := by
    intro a ha
    rw [sum_exp_sgn]
    calc ∏ i, (exp (-(l * a i)) + exp (l * a i)) ≤ ∏ i, (2 * exp (l ^ 2 * a i ^ 2 / 2)) :=
          prod_le_prod₀ (fun _ _ => by positivity) fun i _ => by
            have h1 : exp (-(l * a i)) + exp (l * a i) = 2 * cosh (l * a i) := by
              rw [cosh_eq]
              ring
            have h2 := cosh_le_exp_half_sq (l * a i)
            rw [mul_pow] at h2
            rw [h1]
            linarith
      _ = 2 ^ m * exp (l ^ 2 * (∑ i, a i ^ 2) / 2) := by
          rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← exp_sum]
          congr 2
          rw [mul_sum, sum_div]
      _ ≤ 2 ^ m * exp (l ^ 2 * R ^ 2 / 2) := by
          gcongr
          exact hR a ha
  have hbound : (∑ T, exp (l * M T)) / 2 ^ m ≤ #A * exp (l ^ 2 * R ^ 2 / 2) := by
    rw [div_le_iff₀ h2m]
    calc ∑ T, exp (l * M T) ≤ ∑ T : Finset (Fin m), ∑ a ∈ A, exp (l * ∑ i, sgn T i * a i) :=
          sum_le_sum fun T _ => hpt T
      _ = ∑ a ∈ A, ∑ T : Finset (Fin m), exp (l * ∑ i, sgn T i * a i) := sum_comm
      _ ≤ ∑ _a ∈ A, 2 ^ m * exp (l ^ 2 * R ^ 2 / 2) := sum_le_sum hsum
      _ = #A * exp (l ^ 2 * R ^ 2 / 2) * 2 ^ m := by
          rw [sum_const, nsmul_eq_mul]
          ring
  have hA0 : (0 : ℝ) < #A := by exact_mod_cast hA.card_pos
  have hlog := log_le_log (exp_pos _) (hjensen.trans hbound)
  rwa [log_exp, log_mul hA0.ne' (exp_pos _).ne', log_exp] at hlog

/-- **Massart's finite class lemma**: `E_σ max_{a ∈ A} ⟨σ, a⟩ ≤ R √(2 log |A|)` when every
`a ∈ A` has norm at most `R`. -/
theorem massart (A : Finset (Fin m → ℝ)) (hA : A.Nonempty) {R : ℝ} (hR0 : 0 < R)
    (hR : ∀ a ∈ A, ∑ i, a i ^ 2 ≤ R ^ 2) :
    (∑ T : Finset (Fin m), A.sup' hA fun a => ∑ i, sgn T i * a i) / 2 ^ m ≤
      R * sqrt (2 * log #A) := by
  set E := (∑ T : Finset (Fin m), A.sup' hA fun a => ∑ i, sgn T i * a i) / 2 ^ m
  have hA1 : (1 : ℝ) ≤ #A := by exact_mod_cast hA.card_pos
  have hR2 : 0 < R ^ 2 := by positivity
  rcases (log_nonneg hA1).eq_or_lt with h0 | hpos
  · rw [← h0, mul_zero, sqrt_zero, mul_zero]
    by_contra hE
    push Not at hE
    have h := massart_aux A hA hR (l := E / R ^ 2) (by positivity)
    rw [← h0, zero_add] at h
    have hu : E / R ^ 2 * R ^ 2 = E := div_mul_cancel₀ _ hR2.ne'
    have h' : E / R ^ 2 * E ≤ E / R ^ 2 * E / 2 := by
      calc E / R ^ 2 * E ≤ (E / R ^ 2) ^ 2 * R ^ 2 / 2 := h
        _ = E / R ^ 2 * (E / R ^ 2 * R ^ 2) / 2 := by ring
        _ = E / R ^ 2 * E / 2 := by rw [hu]
    have : 0 < E / R ^ 2 * E := by positivity
    linarith
  · set s := sqrt (2 * log #A)
    have hs : 0 < s := sqrt_pos.2 (by linarith)
    have hs2 : s ^ 2 = 2 * log #A := sq_sqrt (by linarith)
    have h := massart_aux A hA hR (l := s / R) (by positivity)
    have key : s / R * E ≤ s / R * (R * s) := by
      calc s / R * E ≤ log #A + (s / R) ^ 2 * R ^ 2 / 2 := h
        _ = s / R * (R * s) := by
          rw [div_pow, div_mul_cancel₀ _ hR2.ne', show s / R * (R * s) = s ^ 2 by
            field_simp, hs2]
          ring
    exact le_of_mul_le_mul_left key (by positivity)

end Massart

section VC

variable {α : Type*} [DecidableEq α] {m : ℕ}

/-- The empirical Rademacher average of `𝒜` on the sample `x`. -/
noncomputable def rad (𝒜 : Finset (Finset α)) (h𝒜 : 𝒜.Nonempty) (x : Fin m → α) : ℝ :=
  (∑ T : Finset (Fin m), 𝒜.sup' h𝒜 fun A => ∑ i, sgn T i * (if x i ∈ A then 1 else 0)) / 2 ^ m

/-- **Rademacher complexity of VC classes**: on `m` points, a family of VC dimension at most `d`
has empirical Rademacher average at most `√m √(2 log Φ_d(m))`. -/
theorem rad_le (𝒜 : Finset (Finset α)) (h𝒜 : 𝒜.Nonempty) {d : ℕ} (hd : 𝒜.vcDim ≤ d)
    (hm : 0 < m) (x : Fin m → α) :
    rad 𝒜 h𝒜 x ≤ sqrt m * sqrt (2 * log (∑ i ∈ Iic d, m.choose i : ℕ)) := by
  set vec : Finset α → Fin m → ℝ := fun A i => if x i ∈ A then 1 else 0
  set V := 𝒜.image vec
  have hV : V.Nonempty := h𝒜.image vec
  have hrad : rad 𝒜 h𝒜 x =
      (∑ T : Finset (Fin m), V.sup' hV fun v => ∑ i, sgn T i * v i) / 2 ^ m := by
    unfold rad
    congr 1
    exact sum_congr rfl fun T _ => (sup'_image hV (fun v => ∑ i, sgn T i * v i)).symm
  have hR : ∀ v ∈ V, ∑ i, v i ^ 2 ≤ sqrt m ^ 2 := by
    intro v hv
    obtain ⟨A, -, rfl⟩ := mem_image.1 hv
    rw [sq_sqrt (Nat.cast_nonneg m)]
    calc ∑ i, vec A i ^ 2 ≤ ∑ _i : Fin m, (1 : ℝ) :=
          sum_le_sum fun i _ => by simp only [vec]; split_ifs <;> norm_num
      _ = m := by simp
  have hVcard : #V ≤ ∑ i ∈ Iic d, m.choose i := by
    have hVeq : V = (trace x 𝒜).image fun S i => if i ∈ S then (1 : ℝ) else 0 := by
      simp only [V, trace, image_image]
      refine image_congr fun A _ => ?_
      funext i
      simp [vec]
    rw [hVeq]
    refine card_image_le.trans ((card_trace_le x 𝒜 hd).trans_eq ?_)
    rw [Fintype.card_fin]
  rw [hrad]
  refine (massart V hV (Real.sqrt_pos.2 (Nat.cast_pos.2 hm)) hR).trans ?_
  have hV1 : (0 : ℝ) < #V := by exact_mod_cast hV.card_pos
  gcongr

end VC

section Expectation

variable {α : Type*} [Fintype α] [DecidableEq α] {r : α → ℝ} {m : ℕ}

theorem sum_iid_count (hr1 : ∑ a, r a = 1) (A : Finset α) :
    ∑ y : Fin m → α, iid r y * (#(univ.filter fun j => y j ∈ A) : ℝ) = m * ∑ a ∈ A, r a := by
  have h : ∀ y : Fin m → α, (#(univ.filter fun j => y j ∈ A) : ℝ) =
      ∑ j, (if y j ∈ A then 1 else 0) := fun y => by rw [sum_boole]
  simp only [h, mul_sum]
  rw [sum_comm]
  have hj : ∀ j : Fin m, ∑ y : Fin m → α, iid r y * (if y j ∈ A then (1 : ℝ) else 0) =
      ∑ a ∈ A, r a := by
    intro j
    rw [sum_iid_mul_one hr1 j (fun a => if a ∈ A then (1 : ℝ) else 0)]
    simp only [mul_ite, mul_one, mul_zero]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter]
  rw [sum_congr rfl fun j _ => hj j, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_sum]

/-- **Generalisation in expectation**: the expected worst-case gap between true and empirical
counts over a VC class is at most twice the Rademacher bound,
`E_x max_{A ∈ 𝒜} (m r(A) - #{i : xᵢ ∈ A}) ≤ 2 √m √(2 log Φ_d(m))`. -/
theorem expected_sup_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (𝒜 : Finset (Finset α))
    (h𝒜 : 𝒜.Nonempty) {d : ℕ} (hd : 𝒜.vcDim ≤ d) (hm : 0 < m) :
    ∑ x : Fin m → α, iid r x *
        𝒜.sup' h𝒜 (fun A => m * ∑ a ∈ A, r a - #(univ.filter fun i => x i ∈ A)) ≤
      2 * (sqrt m * sqrt (2 * log (∑ i ∈ Iic d, m.choose i : ℕ))) := by
  set B := sqrt m * sqrt (2 * log (∑ i ∈ Iic d, m.choose i : ℕ))
  set ind : α → Finset α → ℝ := fun a A => if a ∈ A then 1 else 0
  have hw : ∀ p : (Fin m → α) × (Fin m → α), 0 ≤ iid r p.1 * iid r p.2 :=
    fun p => mul_nonneg (iid_nonneg hr0 _) (iid_nonneg hr0 _)
  set F : (Fin m → α) × (Fin m → α) → ℝ := fun p =>
    𝒜.sup' h𝒜 fun A => ∑ i, (ind (p.2 i) A - ind (p.1 i) A)
  have hcount : ∀ (x : Fin m → α) (A : Finset α),
      (#(univ.filter fun i => x i ∈ A) : ℝ) = ∑ i, ind (x i) A := fun x A => by
    simp only [ind]
    rw [sum_boole]
  -- Step 1: ghost sample.
  have step1 : ∀ x : Fin m → α,
      𝒜.sup' h𝒜 (fun A => m * ∑ a ∈ A, r a - #(univ.filter fun i => x i ∈ A)) ≤
        ∑ y : Fin m → α, iid r y * F (x, y) := by
    intro x
    refine sup'_le _ _ fun A hA => ?_
    rw [← sum_iid_count hr1 A]
    have : ∑ y : Fin m → α, iid r y * (#(univ.filter fun j => y j ∈ A) : ℝ) -
        #(univ.filter fun i => x i ∈ A) =
        ∑ y : Fin m → α, iid r y * ∑ i, (ind (y i) A - ind (x i) A) := by
      have h1 : ∑ y : Fin m → α, iid r y = 1 := sum_iid hr1
      simp only [hcount, sum_sub_distrib, mul_sub, ← sum_mul, h1, one_mul]
    rw [this]
    refine sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (iid_nonneg hr0 y)
    exact le_sup' (fun A => ∑ i, (ind (y i) A - ind (x i) A)) hA
  -- Step 2: swapping.
  have hswapF : ∀ (T : Finset (Fin m)) (p : (Fin m → α) × (Fin m → α)),
      F (swap T p) ≤ 𝒜.sup' h𝒜 (fun A => ∑ i, sgn T i * ind (p.2 i) A) +
        𝒜.sup' h𝒜 (fun A => ∑ i, (-sgn T i) * ind (p.1 i) A) := by
    intro T p
    refine sup'_le _ _ fun A hA => ?_
    have : ∑ i, (ind ((swap T p).2 i) A - ind ((swap T p).1 i) A) =
        ∑ i, sgn T i * ind (p.2 i) A + ∑ i, (-sgn T i) * ind (p.1 i) A := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : i ∈ T <;> simp [swap, sgn, hi] <;> ring
    rw [this]
    exact add_le_add (le_sup' (fun A => ∑ i, sgn T i * ind (p.2 i) A) hA)
      (le_sup' (fun A => ∑ i, (-sgn T i) * ind (p.1 i) A) hA)
  have hradeq : ∀ x : Fin m → α,
      ∑ T : Finset (Fin m), 𝒜.sup' h𝒜 (fun A => ∑ i, (-sgn T i) * ind (x i) A) =
        2 ^ m * rad 𝒜 h𝒜 x := by
    intro x
    rw [sum_neg_sgn (fun s => 𝒜.sup' h𝒜 fun A => ∑ i, s i * ind (x i) A), rad]
    field_simp
    rfl
  have hradeq' : ∀ x : Fin m → α,
      ∑ T : Finset (Fin m), 𝒜.sup' h𝒜 (fun A => ∑ i, sgn T i * ind (x i) A) =
        2 ^ m * rad 𝒜 h𝒜 x := by
    intro x
    rw [rad]
    field_simp
    rfl
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hcardT : (Fintype.card (Finset (Fin m)) : ℝ) = 2 ^ m := by
    rw [Fintype.card_finset, Fintype.card_fin]
    push_cast
    ring
  have step2 : ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * F p ≤ 2 * B := by
    have key : (2 : ℝ) ^ m * ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * F p ≤
        2 ^ m * (2 * B) := by
      calc (2 : ℝ) ^ m * ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * F p
          = ∑ T : Finset (Fin m), ∑ p : (Fin m → α) × (Fin m → α),
              iid r p.1 * iid r p.2 * F (swap T p) := by
            rw [← hcardT, ← nsmul_eq_mul, ← card_univ, ← sum_const]
            exact sum_congr rfl fun T _ => (sum_swap r T F).symm
        _ = ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 *
              ∑ T : Finset (Fin m), F (swap T p) := by
            rw [sum_comm]
            exact sum_congr rfl fun p _ => by rw [mul_sum]
        _ ≤ ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 *
              (2 ^ m * rad 𝒜 h𝒜 p.2 + 2 ^ m * rad 𝒜 h𝒜 p.1) := by
            refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
            rw [← hradeq' p.2, ← hradeq p.1, ← sum_add_distrib]
            exact sum_le_sum fun T _ => hswapF T p
        _ ≤ ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * (2 ^ m * (2 * B)) := by
            refine sum_le_sum fun p _ => mul_le_mul_of_nonneg_left ?_ (hw p)
            have h1 := rad_le 𝒜 h𝒜 hd hm p.1
            have h2 := rad_le 𝒜 h𝒜 hd hm p.2
            nlinarith
        _ = 2 ^ m * (2 * B) := by rw [← sum_mul, sum_weight hr1, one_mul]
    exact le_of_mul_le_mul_left key h2m
  calc ∑ x : Fin m → α, iid r x *
        𝒜.sup' h𝒜 (fun A => m * ∑ a ∈ A, r a - #(univ.filter fun i => x i ∈ A))
      ≤ ∑ x : Fin m → α, iid r x * ∑ y : Fin m → α, iid r y * F (x, y) :=
        sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (step1 x) (iid_nonneg hr0 x)
    _ = ∑ p : (Fin m → α) × (Fin m → α), iid r p.1 * iid r p.2 * F p := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun x _ => by rw [mul_sum]; exact sum_congr rfl fun y _ => by ring
    _ ≤ 2 * B := step2

end Expectation

end Rademacher
