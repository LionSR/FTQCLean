/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Complex.ExponentialBounds
import FTQCLean.FT.LocalDecoder.Hierarchical.HierarchicalDecoder

/-!
# Hierarchical decoders with several levels

`hier D L₀ T₀ [R₁, …, R_m]` is the decoder with the local parameters `R₁, …, R_m` on blocks of sides
`1`, `b₁`, `b₁ b₂`, …, where `b_j = 14 R_j + 3`, and with a local decoder of parameter `L₀` on the
torus of the largest blocks, of side `L₀`. The whole torus has side `L = b₁ ⋯ b_m L₀`.

* `suppresses_step`: noise of rate `exp(-A)` becomes noise of rate `exp(-A R / K)` on the blocks.
* `suppresses_hier`: for all local stochastic noise of rate `p = exp(-A)`, `A ≥ 2040 (D+1)`, the
  failure probability is at most `2 (T₀+1) L₀^D exp(-A L / (20 (17 K)^m))`, where
  `K = 40 (D+1) 3^(D+1)`, if all `R_j ≥ K`.

So a fixed number of levels keeps the failure probability `exp(-Ω(L))`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

/-- The factor lost in the exponent of the rate. -/
def lossK (D : ℕ) : ℕ := 40 * ((D + 1) * 3 ^ (D + 1))

variable {D L T L' T' : ℕ} [NeZero L] [NeZero L']

/-- The conditions on the rate `exp(-A)` for `q = exp(-A/10)`. -/
theorem rate_facts {A : ℝ} (hA : 2040 * ((D : ℝ) + 1) ≤ A) :
    Real.exp (-A) ≤ Real.exp (-A / 10) ^ 10 ∧
      16 * Real.exp 1 * (D + 1) * Real.exp (-A / 10) ≤ 1 ∧
      8 * Real.exp 1 * (D + 1) * Real.exp (-A / 10) ≤ Real.exp (-A / 20) := by
  have he := Real.exp_one_lt_d9
  have hD : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hbig : ∀ x y : ℝ, 0 ≤ y → y ≤ x → y ≤ Real.exp x := fun x y _ h => by
    linarith [Real.add_one_le_exp x]
  refine ⟨le_of_eq ?_, ?_, ?_⟩
  · rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring
  · have h1 : 16 * Real.exp 1 * (D + 1) ≤ Real.exp (A / 10) :=
      hbig _ _ (by positivity) (by nlinarith)
    rw [neg_div, Real.exp_neg]
    rw [mul_inv_le_iff₀ (Real.exp_pos _), one_mul]
    exact h1
  · have h1 : 8 * Real.exp 1 * (D + 1) ≤ Real.exp (A / 20) :=
      hbig _ _ (by positivity) (by nlinarith)
    calc _ ≤ Real.exp (A / 20) * Real.exp (-A / 10) := by gcongr
      _ = Real.exp (-A / 20) := by rw [← Real.exp_add]; congr 1; ring

/-- **One level in the exponents.** -/
theorem suppresses_step {R : ℕ} (hD : 0 < D) (hT : T + 1 = (14 * R + 3) * (T' + 1))
    (hL : L = (14 * R + 3) * L') (hR : 1 ≤ R) {A δ : ℝ} (hA : 2040 * ((D : ℝ) + 1) ≤ A)
    {dec' : StDecoder D L' T'} (h : Suppresses dec' (Real.exp (-(A * R / lossK D))) δ) :
    Suppresses (compose hT (Nat.succ_pos _) hL R dec') (Real.exp (-A)) δ := by
  obtain ⟨h1, h2, h3⟩ := rate_facts hA
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hA0 : 0 ≤ A := by nlinarith
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast hR
  refine suppresses_compose hD hT _ hL le_rfl (Real.exp_nonneg _) (Real.exp_nonneg _) h1 h2
    (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (neg_nonpos.2 (by positivity))) ?_ h
  have h4 : (3 * ((14 * R + 3 : ℕ) : ℝ)) ≤ Real.exp (51 * R) := by
    push_cast
    linarith [Real.add_one_le_exp (51 * (R : ℝ))]
  calc (3 * ((14 * R + 3 : ℕ) : ℝ)) ^ (D + 1) *
        (8 * Real.exp 1 * (D + 1) * Real.exp (-A / 10)) ^ (R + 1)
      ≤ Real.exp (51 * R) ^ (D + 1) * Real.exp (-A / 20) ^ (R + 1) := by gcongr
    _ = Real.exp (51 * R * (D + 1) - A / 20 * (R + 1)) := by
        rw [← Real.exp_natCast_mul, ← Real.exp_natCast_mul, ← Real.exp_add]
        congr 1; push_cast; ring
    _ ≤ Real.exp (-(A * R / 40)) := by
        rw [Real.exp_le_exp]
        nlinarith [mul_le_mul_of_nonneg_right hA (Nat.cast_nonneg (α := ℝ) R)]
    _ = Real.exp (-(A * R / lossK D)) ^ ((D + 1) * 3 ^ (D + 1)) := by
        rw [← Real.exp_natCast_mul]
        congr 1
        unfold lossK
        push_cast
        field_simp

/-! ### Several levels -/

/-- The side of the torus. -/
def side (L₀ : ℕ) : List ℕ → ℕ
  | [] => L₀
  | R :: Rs => (14 * R + 3) * side L₀ Rs

/-- The number of noisy rounds. -/
def rounds (T₀ : ℕ) : List ℕ → ℕ
  | [] => T₀
  | R :: Rs => (14 * R + 3) * (rounds T₀ Rs + 1) - 1

theorem rounds_cons (T₀ R : ℕ) (Rs : List ℕ) :
    rounds T₀ (R :: Rs) + 1 = (14 * R + 3) * (rounds T₀ Rs + 1) :=
  Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

instance (L₀ : ℕ) [NeZero L₀] (Rs : List ℕ) : NeZero (side L₀ Rs) := ⟨by
  induction Rs with
  | nil => exact NeZero.ne L₀
  | cons R Rs ih => exact Nat.mul_ne_zero (Nat.succ_ne_zero _) ih⟩

/-- **The hierarchical decoder.** -/
noncomputable def hier (D L₀ T₀ : ℕ) [NeZero L₀] :
    ∀ Rs : List ℕ, StDecoder D (side L₀ Rs) (rounds T₀ Rs)
  | [] => localDecoder D L₀ T₀ L₀
  | R :: Rs => compose (rounds_cons T₀ R Rs) (Nat.succ_pos _) rfl R (hier D L₀ T₀ Rs)

/-- **The hierarchical decoder suppresses errors exponentially in the distance.** -/
theorem suppresses_hier (hD : 0 < D) {L₀ T₀ : ℕ} [NeZero L₀] (hL₀ : 2 ≤ L₀) (Rs : List ℕ)
    (hRs : ∀ R ∈ Rs, lossK D ≤ R) {A : ℝ} (hA : 2040 * ((D : ℝ) + 1) ≤ A) :
    Suppresses (hier D L₀ T₀ Rs) (Real.exp (-A)) (2 * (T₀ + 1) * (L₀ : ℝ) ^ D *
      Real.exp (-(A * side L₀ Rs / (20 * (17 * lossK D) ^ Rs.length)))) := by
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hK : (1 : ℝ) ≤ lossK D := by
    have : 1 ≤ lossK D := Nat.one_le_iff_ne_zero.2 (by unfold lossK; positivity)
    exact_mod_cast this
  induction Rs generalizing A with
  | nil =>
    obtain ⟨h1, h2, h3⟩ := rate_facts hA
    have hA0 : 0 ≤ A := by nlinarith
    have h4 := suppresses_local (T := T₀) (R := L₀) hD hL₀ (Real.exp_nonneg (-A))
      (Real.exp_nonneg _) h1 h2
    intro w hw
    refine (h4 w hw).trans ?_
    have h5 : (8 * Real.exp 1 * (D + 1) * Real.exp (-A / 10)) ^ L₀ ≤
        Real.exp (-(A * L₀ / 20)) := by
      calc _ ≤ Real.exp (-A / 20) ^ L₀ := by gcongr
        _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring
    have h6 : (8 * Real.exp 1 * (D + 1) * Real.exp (-A / 10)) ^ (L₀ + 1) ≤
        Real.exp (-(A * L₀ / 20)) :=
      (pow_le_pow_of_le_one (by positivity)
        (h3.trans (Real.exp_le_one_iff.2 (by linarith))) (Nat.le_succ L₀)).trans h5
    calc _ ≤ ((T₀ : ℝ) + 1) * (L₀ : ℝ) ^ D *
          (Real.exp (-(A * L₀ / 20)) + Real.exp (-(A * L₀ / 20))) := by gcongr
      _ = _ := by simp only [side, List.length_nil, pow_zero, mul_one]; ring
  | cons R Rs ih =>
    have hR : lossK D ≤ R := hRs R List.mem_cons_self
    have hR' : (lossK D : ℝ) ≤ R := by exact_mod_cast hR
    have hR1 : (1 : ℝ) ≤ R := hK.trans hR'
    have hA0 : 0 ≤ A := by nlinarith
    have hA' : A ≤ A * R / lossK D := by
      rw [le_div_iff₀ (by linarith)]
      exact mul_le_mul_of_nonneg_left hR' hA0
    have h1 := ih (fun R' hR' => hRs R' (List.mem_cons_of_mem _ hR')) (hA.trans hA')
    refine suppresses_step hD (rounds_cons T₀ R Rs) rfl (by exact_mod_cast hR1) hA ?_
    intro w hw
    refine (h1 w hw).trans ?_
    gcongr 2 * (_ + 1) * _ * Real.exp (-?_)
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    simp only [side, List.length_cons]
    push_cast
    have h2 : (14 * (R : ℝ) + 3) ≤ 17 * R := by linarith
    have h3 : (0 : ℝ) ≤ A * side L₀ Rs * (20 * (17 * lossK D) ^ Rs.length) := by positivity
    calc A * ((14 * (R : ℝ) + 3) * side L₀ Rs) * (20 * (17 * lossK D) ^ Rs.length)
        = (14 * (R : ℝ) + 3) * (A * side L₀ Rs * (20 * (17 * lossK D) ^ Rs.length)) := by ring
      _ ≤ 17 * R * (A * side L₀ Rs * (20 * (17 * lossK D) ^ Rs.length)) := by gcongr
      _ = _ := by rw [pow_succ]; field_simp

end LocalDecoder.Memory
