/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Sensitivity

/-!
# Statistical query lower bound for parities

In the **statistical query** (SQ) model (Kearns 1998), a learner never sees examples. It asks
queries `φ : {0,1}ⁿ × {±1} → [-1, 1]` and receives the expectation `𝔼ₓ φ(x, c(x))` up to an
additive tolerance `τ`. Queries may be chosen adaptively. Most noise-tolerant learning
algorithms are SQ algorithms.

**Theorem** (`SQ.lower_bound`; Blum–Furst–Jackson–Kearns–Mansour–Rudich 1994). A deterministic
SQ learner making `q` queries of tolerance `τ` with `q / τ² + 1 < 2ⁿ` fails on some parity
`χ_S`: there is an oracle whose answers are all valid for target `χ_S`, yet the learner's output
`h` has `𝔼[(h - χ_S)²] ≥ 1/2`. So learning parities in the SQ model needs at least
`(2ⁿ - 1) τ²` queries, even though Gaussian elimination learns them from `n` examples.

**Proof.** For target `χ_S`, `𝔼 φ(x, χ_S(x)) = A(φ) + ĝ_φ(S)`, where
`A(φ) = 𝔼 (φ(x, 1) + φ(x, -1))/2` does not depend on `S` and `g_φ = (φ(·, 1) - φ(·, -1))/2`
(`SQ.val_parity`). By Parseval `∑_S ĝ_φ(S)² = 𝔼 g_φ² ≤ 1`, so the label-independent answer
`A(φ)` is invalid for at most `1/τ²` parities (`SQ.card_bad_le`). The adversary answers every
query with `A(φ)`. This fixes the transcript, and the `q` queries rule out at most `q/τ²`
parities. Two parities `χ_S ≠ χ_{S'}` survive. The learner outputs the same `h` for both. Since
`𝔼(χ_S - χ_{S'})² = 2`, one of them has `𝔼(h - χ)² ≥ 1/2`.

## References

* A. Blum, M. Furst, J. Jackson, M. Kearns, Y. Mansour and S. Rudich, *Weakly learning DNF and
  characterizing statistical query learning using Fourier analysis*, STOC (1994).
* M. Kearns, *Efficient noise-tolerant learning from statistical queries*, J. ACM 45 (1998).
-/

open Finset Real Bonami KKL

namespace SQ

variable {n : ℕ}

/-- A statistical query: a function of an example and its `±1` label. -/
abbrev Query (n : ℕ) := (Fin n → Bool) → ℝ → ℝ

/-- Queries take values in `[-1, 1]`. -/
def Bounded (φ : Query n) : Prop := ∀ x b, |φ x b| ≤ 1

/-- The exact value `𝔼ₓ φ(x, c(x))` of a query for the target `c`. -/
noncomputable def val (φ : Query n) (c : (Fin n → Bool) → ℝ) : ℝ := (∑ x, φ x (c x)) / 2 ^ n

/-- The label-independent part `A(φ) = 𝔼ₓ (φ(x, 1) + φ(x, -1))/2`. -/
noncomputable def null (φ : Query n) : ℝ := (∑ x, (φ x 1 + φ x (-1)) / 2) / 2 ^ n

/-- The correlational part `g_φ(x) = (φ(x, 1) - φ(x, -1))/2`. -/
noncomputable def corr (φ : Query n) (x : Fin n → Bool) : ℝ := (φ x 1 - φ x (-1)) / 2

theorem val_parity (φ : Query n) (S : Fin n → Bool) :
    val φ (χ S) = null φ + fhat (corr φ) S := by
  have h2 : (2 : ℝ) ^ n ≠ 0 := by positivity
  have hpt : ∀ x, φ x (χ S x) = (φ x 1 + φ x (-1)) / 2 + corr φ x * χ S x := fun x => by
    rcases mul_self_eq_one_iff.mp (Huang.χ_sq S x) with h | h <;> rw [h] <;> simp [corr] <;> ring
  simp only [val, null, fhat, hpt, sum_add_distrib, add_div]

theorem sum_fhat_corr_sq {φ : Query n} (hφ : Bounded φ) : ∑ S, fhat (corr φ) S ^ 2 ≤ 1 := by
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  have h := sum_sq_eq (corr φ)
  have hle : ∑ x, corr φ x ^ 2 ≤ 2 ^ n := by
    calc ∑ x, corr φ x ^ 2 ≤ ∑ _x : Fin n → Bool, (1 : ℝ) := sum_le_sum fun x _ => by
          have h1 := hφ x 1
          have h2 := hφ x (-1)
          rw [abs_le] at h1 h2
          simp only [corr]
          nlinarith
      _ = 2 ^ n := by simp
  nlinarith

/-- The parities for which the label-independent answer to `φ` is not `τ`-accurate. -/
noncomputable def bad (φ : Query n) (τ : ℝ) : Finset (Fin n → Bool) :=
  univ.filter fun S => τ < |fhat (corr φ) S|

/-- A bounded query distinguishes at most `1/τ²` parities from the null answer. -/
theorem card_bad_le {φ : Query n} (hφ : Bounded φ) (τ : ℝ) (hτ : 0 < τ) :
    (#(bad φ τ) : ℝ) * τ ^ 2 ≤ 1 := by
  calc (#(bad φ τ) : ℝ) * τ ^ 2 = ∑ S ∈ bad φ τ, τ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ S ∈ bad φ τ, fhat (corr φ) S ^ 2 := sum_le_sum fun S hS => by
        simp only [bad, mem_filter, mem_univ, true_and] at hS
        have := sq_le_sq' (by linarith [abs_nonneg (fhat (corr φ) S)]) hS.le
        rwa [sq_abs] at this
    _ ≤ ∑ S, fhat (corr φ) S ^ 2 :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) fun S _ _ => sq_nonneg _
    _ ≤ 1 := sum_fhat_corr_sq hφ

/-- A deterministic adaptive SQ learner: the next query and the final hypothesis depend on the
answers received so far. -/
structure Learner (n : ℕ) where
  /-- The next query, given the answers so far. -/
  ask : List ℝ → Query n
  /-- The hypothesis, given all answers. -/
  out : List ℝ → (Fin n → Bool) → ℝ

/-- The transcript when every query is answered by its label-independent part. -/
noncomputable def nullRun (L : Learner n) : ℕ → List ℝ
  | 0 => []
  | k + 1 => nullRun L k ++ [null (L.ask (nullRun L k))]

/-- The null transcript is a valid run of `q` queries with tolerance `τ` for target `c`. -/
def Valid (L : Learner n) (τ : ℝ) (q : ℕ) (c : (Fin n → Bool) → ℝ) : Prop :=
  ∀ k < q, |null (L.ask (nullRun L k)) - val (L.ask (nullRun L k)) c| ≤ τ

/-- Two orthogonal parities cannot both be approximated: `𝔼(h - χ_S)² + 𝔼(h - χ_T)² ≥ 1`. -/
theorem err_add_err_ge (h : (Fin n → Bool) → ℝ) {S T : Fin n → Bool} (hST : S ≠ T) :
    2 ^ n ≤ ∑ x, (h x - χ S x) ^ 2 + ∑ x, (h x - χ T x) ^ 2 := by
  have hsq : ∀ U : Fin n → Bool, ∑ x, χ U x ^ 2 = 2 ^ n := fun U => by
    simp only [sq, sum_χ_mul, ↓reduceIte]
  have hd : ∑ x, (χ S x - χ T x) ^ 2 = 2 * 2 ^ n := by
    have : ∀ x, (χ S x - χ T x) ^ 2 = χ S x ^ 2 + χ T x ^ 2 - 2 * (χ S x * χ T x) :=
      fun x => by ring
    simp only [this, sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_χ_mul, hST, ↓reduceIte,
      hsq]
    ring
  have hpt : ∀ x, (χ S x - χ T x) ^ 2 ≤ 2 * (h x - χ S x) ^ 2 + 2 * (h x - χ T x) ^ 2 :=
    fun x => by nlinarith [sq_nonneg (2 * h x - χ S x - χ T x)]
  have := sum_le_sum fun x (_ : x ∈ univ) => hpt x
  rw [hd, sum_add_distrib, ← mul_sum, ← mul_sum] at this
  linarith

/-- **SQ lower bound for parities**: if `q / τ² + 1 < 2ⁿ`, some parity `χ_S` is consistent
with the null oracle on all `q` queries, yet the learner's output has `𝔼(h - χ_S)² ≥ 1/2`. -/
theorem lower_bound (L : Learner n) (hL : ∀ l, Bounded (L.ask l)) {τ : ℝ} (hτ : 0 < τ)
    (q : ℕ) (hq : (q : ℝ) / τ ^ 2 + 1 < 2 ^ n) :
    ∃ S, Valid L τ q (χ S) ∧
      1 / 2 ≤ (∑ x, (L.out (nullRun L q) x - χ S x) ^ 2) / 2 ^ n := by
  classical
  set B := (range q).biUnion fun k => bad (L.ask (nullRun L k)) τ with hB
  have hτ2 : 0 < τ ^ 2 := by positivity
  have hBcard : (#B : ℝ) ≤ q / τ ^ 2 := by
    calc (#B : ℝ) ≤ ∑ k ∈ range q, (#(bad (L.ask (nullRun L k)) τ) : ℝ) := by
          exact_mod_cast card_biUnion_le
      _ ≤ ∑ k ∈ range q, 1 / τ ^ 2 := sum_le_sum fun k _ => by
          rw [le_div_iff₀ hτ2]; exact card_bad_le (hL _) τ hτ
      _ = q / τ ^ 2 := by rw [sum_const, card_range, nsmul_eq_mul]; ring
  -- at least two parities survive
  have hsurv : 1 < #(univ \ B) := by
    have h1 : (#(univ \ B) : ℝ) = 2 ^ n - #B := by
      rw [card_sdiff_of_subset (subset_univ _), card_univ]
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have hle : #B ≤ 2 ^ n := by
        have := card_le_univ B
        simpa [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] using this
      rw [Nat.cast_sub hle]
      push_cast
      ring
    have : (1 : ℝ) < #(univ \ B) := by rw [h1]; linarith
    exact_mod_cast this
  obtain ⟨S, hS, T, hT, hST⟩ := one_lt_card.mp hsurv
  have hvalid : ∀ U ∈ univ \ B, Valid L τ q (χ U) := by
    intro U hU k hk
    rw [val_parity, sub_add_cancel_left, abs_neg]
    by_contra hlt
    apply (mem_sdiff.mp hU).2
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hk, by simp [bad, not_le.mp hlt]⟩
  set h := L.out (nullRun L q)
  have herr := err_add_err_ge h hST
  have hN : (0 : ℝ) < 2 ^ n := by positivity
  by_cases hSbig : 2 ^ n / 2 ≤ ∑ x, (h x - χ S x) ^ 2
  · refine ⟨S, hvalid S hS, ?_⟩
    rw [le_div_iff₀ hN]; linarith
  · refine ⟨T, hvalid T hT, ?_⟩
    rw [le_div_iff₀ hN]; linarith

end SQ
