/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Combinatorics.SimpleGraph.CycleGraph

/-!
# Lovász's bound on the Shannon capacity; `Θ(C₅) = √5`

A channel with input alphabet `V` and **confusability relation** `R` (symmetric, irreflexive)
admits a zero-error code `C ⊆ Vᵏ` of length `k` iff any two distinct codewords are
non-confusable in some coordinate. The Shannon capacity is `Θ = lim |C_max|^{1/k}`.

An **orthonormal representation** of `R` is a family of unit vectors `u_v` with
`⟨u_v, u_w⟩ = 0` whenever `v ≠ w` are non-confusable. With a unit "handle" `c`:

* `card_mul_le` (**umbrella bound**): if `⟨c, u_v⟩² ≥ t` for all `v`, every independent set
  `S` has `|S| t ≤ 1` (Bessel's inequality);
* `inner_tprod`: tensor products of vectors on `ι^k` multiply inner products;
* `code_card_mul_pow_le` (**Lovász 1979**): every zero-error code of length `k` has
  `|C| tᵏ ≤ 1`, because the tensor powers `u^{⊗k}` represent the `k`-th strong power;
* `pentagon_code_card_sq_le`: for the pentagon `C₅`, the Lovász umbrella has `t² = 1/5`, so every
  zero-error code satisfies `|C|² ≤ 5ᵏ`, i.e. `Θ(C₅) ≤ √5`;
* `pentagon_code`: the code `{(i, 2i)}` has 5 words of length 2, so `Θ(C₅) = √5`
  (Shannon's lower bound; the upper bound was Shannon's 1956 open problem).

## References

* C. E. Shannon, *The zero error capacity of a noisy channel*, IRE Trans. Inform. Theory 2
  (1956).
* L. Lovász, *On the Shannon capacity of a graph*, IEEE Trans. Inform. Theory 25 (1979).
-/

open Finset Real

namespace LovaszCapacity

section General

variable {W ι : Type*} [Fintype ι]

/-- An orthonormal representation of the confusability relation `R`. -/
structure OrthRep (R : W → W → Prop) (u : W → EuclideanSpace ℝ ι) : Prop where
  inner_self : ∀ a, inner ℝ (u a) (u a) = 1
  inner_eq_zero : ∀ a b, a ≠ b → ¬R a b → inner ℝ (u a) (u b) = 0

/-- **Umbrella bound**: an independent set has `|S| t ≤ 1` when `⟨c, u_v⟩² ≥ t`. -/
theorem card_mul_le {R : W → W → Prop} {u : W → EuclideanSpace ℝ ι} (hu : OrthRep R u)
    {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) {t : ℝ} (ht : ∀ a, t ≤ inner ℝ c (u a) ^ 2)
    (S : Finset W) (hS : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → ¬R a b) : #S * t ≤ 1 := by
  classical
  have hon : Orthonormal ℝ fun a : S => u a := by
    rw [orthonormal_iff_ite]
    intro a b
    split_ifs with h
    · rw [h]; exact hu.inner_self _
    · exact hu.inner_eq_zero _ _ (fun e => h (Subtype.ext e)) (hS _ a.property _ b.property fun e =>
        h (Subtype.ext e))
  have hB := hon.sum_inner_products_le (x := c) (s := univ)
  rw [hc, one_pow] at hB
  calc (#S : ℝ) * t = ∑ a : S, t := by simp
    _ ≤ ∑ a : S, ‖inner ℝ (u a) c‖ ^ 2 := sum_le_sum fun a _ => by
        rw [Real.norm_eq_abs, sq_abs, real_inner_comm]; exact ht a
    _ ≤ 1 := hB

/-- Tensor product of `k` vectors, as a vector on `ι^k`. -/
noncomputable def tprod {k : ℕ} (v : Fin k → EuclideanSpace ℝ ι) :
    EuclideanSpace ℝ (Fin k → ι) :=
  WithLp.toLp 2 fun f => ∏ i, v i (f i)

/-- Inner products of tensor products multiply. -/
theorem inner_tprod {k : ℕ} (v w : Fin k → EuclideanSpace ℝ ι) :
    inner ℝ (tprod v) (tprod w) = ∏ i, inner ℝ (v i) (w i) := by
  classical
  simp only [tprod, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  rw [prod_univ_sum]
  simp only [Fintype.piFinset_univ]
  refine sum_congr rfl fun f _ => ?_
  rw [← prod_mul_distrib]

/-- The `k`-th strong power of a confusability relation: distinct words are confusable iff
they are equal or confusable in every coordinate. -/
def powRel (R : W → W → Prop) (k : ℕ) (x y : Fin k → W) : Prop := ∀ i, x i = y i ∨ R (x i) (y i)

/-- Tensor powers of an orthonormal representation represent the strong power. -/
theorem orthRep_pow {R : W → W → Prop} {u : W → EuclideanSpace ℝ ι} (hu : OrthRep R u)
    (k : ℕ) : OrthRep (powRel R k) fun x => tprod fun i => u (x i) where
  inner_self x := by rw [inner_tprod]; exact prod_eq_one fun i _ => hu.inner_self _
  inner_eq_zero x y hxy hR := by
    rw [inner_tprod]
    simp only [powRel, not_forall, not_or] at hR
    obtain ⟨i, hi, hr⟩ := hR
    exact prod_eq_zero (mem_univ i) (hu.inner_eq_zero _ _ hi hr)

/-- **Lovász's bound**: a zero-error code of length `k` has `|C| tᵏ ≤ 1`. -/
theorem code_card_mul_pow_le {R : W → W → Prop} {u : W → EuclideanSpace ℝ ι} (hu : OrthRep R u)
    {c : EuclideanSpace ℝ ι} (hc : ‖c‖ = 1) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : ∀ a, t ≤ inner ℝ c (u a) ^ 2) (k : ℕ) (C : Finset (Fin k → W))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬powRel R k x y) : #C * t ^ k ≤ 1 := by
  have hck : ‖tprod fun _ : Fin k => c‖ = 1 := by
    rw [norm_eq_sqrt_real_inner, inner_tprod]
    simp [hc]
  refine card_mul_le (orthRep_pow hu k) hck (fun x => ?_) C hC
  rw [inner_tprod, ← prod_pow]
  calc t ^ k = ∏ _i : Fin k, t := by simp
    _ ≤ _ := prod_le_prod₀ (fun _ _ => ht0) fun i _ => ht _

end General

section Pentagon

/-- `c = cos(π/5)` is the positive root of `4c² - 2c - 1`. -/
lemma cos_pi_div_five_pos : 0 < cos (π / 5) :=
  cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], by linarith [pi_pos]⟩

lemma cos_two_pi_mul_div_five {m : ℤ} (hm : m = 2 ∨ m = -2 ∨ m = 3 ∨ m = -3) :
    cos (2 * π * m / 5) = -cos (π / 5) := by
  have h2 : cos (2 * π * 2 / 5) = -cos (π / 5) := by
    rw [show 2 * π * 2 / 5 = π - π / 5 by ring, cos_pi_sub]
  have h3 : cos (2 * π * 3 / 5) = -cos (π / 5) := by
    rw [show 2 * π * 3 / 5 = π / 5 + π by ring, cos_add_pi]
  rcases hm with rfl | rfl | rfl | rfl
  · exact_mod_cast h2
  · rw [show 2 * π * ((-2 : ℤ) : ℝ) / 5 = -(2 * π * 2 / 5) by push_cast; ring, cos_neg, h2]
  · exact_mod_cast h3
  · rw [show 2 * π * ((-3 : ℤ) : ℝ) / 5 = -(2 * π * 3 / 5) by push_cast; ring, cos_neg, h3]

/-- The Lovász umbrella for the pentagon: `u_j ∝ (cos(2πj/5), sin(2πj/5), √(cos(π/5)))`. -/
noncomputable def umbrella (j : Fin 5) : EuclideanSpace ℝ (Fin 3) :=
  (√(1 + cos (π / 5)))⁻¹ • !₂[cos (2 * π * (j : ℕ) / 5), sin (2 * π * (j : ℕ) / 5),
    √(cos (π / 5))]

/-- The handle of the umbrella. -/
noncomputable def handle : EuclideanSpace ℝ (Fin 3) := !₂[0, 0, 1]

lemma inner_umbrella (j k : Fin 5) :
    inner ℝ (umbrella j) (umbrella k) =
      (cos (2 * π * (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) / 5) + cos (π / 5)) /
        (1 + cos (π / 5)) := by
  have hc := cos_pi_div_five_pos
  simp only [umbrella, inner_smul_left, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons]
  have e2 : 2 * π * ((((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) : ℤ) : ℝ) / 5 =
      2 * π * ((j : ℕ) : ℝ) / 5 - 2 * π * ((k : ℕ) : ℝ) / 5 := by push_cast; ring
  rw [e2, cos_sub, Real.mul_self_sqrt hc.le, ← mul_assoc, ← mul_inv,
    Real.mul_self_sqrt (by linarith), div_eq_inv_mul]
  ring

lemma pentagon_nonadj : ∀ j k : Fin 5, j ≠ k → ¬(SimpleGraph.cycleGraph 5).Adj j k →
    (((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) = 2 ∨ ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) = -2 ∨
      ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) = 3 ∨ ((j : ℕ) : ℤ) - ((k : ℕ) : ℤ) = -3) := by
  decide

/-- The umbrella is an orthonormal representation of the pentagon. -/
theorem orthRep_umbrella : OrthRep (SimpleGraph.cycleGraph 5).Adj umbrella where
  inner_self j := by
    have hc := cos_pi_div_five_pos
    rw [inner_umbrella, sub_self, Int.cast_zero, mul_zero, zero_div, cos_zero]
    field_simp
  inner_eq_zero j k hjk hR := by
    rw [inner_umbrella, cos_two_pi_mul_div_five (pentagon_nonadj j k hjk hR), neg_add_cancel,
      zero_div]

lemma norm_handle : ‖handle‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [handle, Fin.sum_univ_three]

lemma inner_handle_sq (j : Fin 5) :
    inner ℝ handle (umbrella j) ^ 2 = cos (π / 5) / (1 + cos (π / 5)) := by
  have hc := cos_pi_div_five_pos
  simp only [umbrella, handle, inner_smul_right, PiLp.inner_apply, Fin.sum_univ_three,
    RCLike.inner_apply, conj_trivial, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  rw [mul_pow, inv_pow, Real.sq_sqrt (by linarith)]
  simp only [mul_zero, zero_add, mul_one, Real.sq_sqrt hc.le]
  ring

/-- The umbrella value `t = c/(1 + c)` satisfies `5 t² = 1`, i.e. `θ(C₅) = 1/t = √5`. -/
lemma five_mul_sq : 5 * (cos (π / 5) / (1 + cos (π / 5))) ^ 2 = 1 := by
  have hc := cos_pi_div_five_pos
  have hq := quadratic_root_cos_pi_div_five
  field_simp
  linear_combination hq

/-- **Lovász's theorem**: every zero-error code of length `k` for the pentagon channel has
`|C|² ≤ 5ᵏ`; hence `Θ(C₅) ≤ √5`. -/
theorem pentagon_code_card_sq_le (k : ℕ) (C : Finset (Fin k → Fin 5))
    (hC : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬powRel (SimpleGraph.cycleGraph 5).Adj k x y) :
    (#C : ℝ) ^ 2 ≤ 5 ^ k := by
  have hc := cos_pi_div_five_pos
  set t := cos (π / 5) / (1 + cos (π / 5))
  have ht0 : 0 < t := by positivity
  have h := code_card_mul_pow_le orthRep_umbrella norm_handle ht0.le
    (fun j => (inner_handle_sq j).ge) k C hC
  have h5 : t ^ 2 = 1 / 5 := by have := five_mul_sq; simp only [t] at *; linarith
  have hsq : ((#C : ℝ) * t ^ k) ^ 2 ≤ 1 := by
    have : 0 ≤ (#C : ℝ) * t ^ k := by positivity
    nlinarith
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, h5, one_div, inv_pow] at hsq
  have h5k : (0 : ℝ) < 5 ^ k := by positivity
  rwa [mul_inv_le_iff₀ h5k, one_mul] at hsq

/-- **Shannon's code**: the five words `(i, 2i)` are pairwise distinguishable over the
pentagon channel, so `Θ(C₅) ≥ √5` and the bound above is tight. -/
theorem pentagon_code :
    ∃ C : Finset (Fin 2 → Fin 5), #C = 5 ∧
      ∀ x ∈ C, ∀ y ∈ C, x ≠ y → ¬powRel (SimpleGraph.cycleGraph 5).Adj 2 x y := by
  refine ⟨univ.image fun i : Fin 5 => ![i, 2 * i], ?_, ?_⟩
  · rw [card_image_of_injective _ fun i j h => by simpa using congrFun h 0]
    rfl
  · simp only [mem_image, mem_univ, true_and]
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hij
    have hij' : i ≠ j := fun h => hij (h ▸ rfl)
    revert i j
    unfold powRel
    decide

end Pentagon

end LovaszCapacity
