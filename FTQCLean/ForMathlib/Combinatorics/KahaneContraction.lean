/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.LevyInequality
import FTQCLean.ForMathlib.Combinatorics.DoobWeak
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Normed.Module.Convex

/-!
# Kahane's contraction principle

Let `εᵢ` be independent uniform random signs and `T_a = ∑ᵢ aᵢ εᵢ xᵢ`.

**Theorem** (`KahaneContraction.contraction`). For every convex `F : ℝ → ℝ` and every
`a` with `|aᵢ| ≤ 1`, `𝔼 F(∑ᵢ aᵢ εᵢ xᵢ) ≤ 𝔼 F(∑ᵢ εᵢ xᵢ)`; in particular
`𝔼 |∑ᵢ aᵢ εᵢ xᵢ| ≤ 𝔼 |∑ᵢ εᵢ xᵢ|` (`KahaneContraction.contraction_abs`).

**Proof.** One coordinate at a time. With the other signs fixed, write
`T_a = c + aⱼ εⱼ xⱼ`; convexity gives
`F(c + aⱼ εⱼ xⱼ) ≤ (1 + aⱼ)/2 F(c + εⱼ xⱼ) + (1 - aⱼ)/2 F(c - εⱼ xⱼ)`, and flipping `εⱼ`
(`LevyInequality.E_reflect`) shows that the two terms on the right have the same expectation.
So replacing `aⱼ` by `1` does not decrease `𝔼 F(T_a)`.

## References
* J.-P. Kahane, *Some Random Series of Functions*, Cambridge (1985).
* M. Ledoux and M. Talagrand, *Probability in Banach Spaces*, Springer (1991), Thm. 4.4.
-/

open Finset EfronStein LevyInequality

namespace KahaneContraction

variable {n : ℕ}

/-- The sign `±1` of a Boolean. -/
def sgn : Bool → ℝ
  | true => 1
  | false => -1

theorem sgn_not (b : Bool) : sgn (!b) = -sgn b := by cases b <;> simp [sgn]

/-- The uniform law on signs. -/
noncomputable def half : Bool → ℝ := fun _ => 1 / 2

/-- The Rademacher sum `∑ᵢ aᵢ εᵢ xᵢ`. -/
noncomputable def T (a x : Fin n → ℝ) (ε : Fin n → Bool) : ℝ := ∑ i, a i * sgn (ε i) * x i

/-- Flip the sign at coordinate `j`. -/
def flipAt (j : Fin n) : Fin n → Bool → Bool := fun i b => if i = j then !b else b

theorem T_update (a x : Fin n → ℝ) (j : Fin n) (b : ℝ) (ε : Fin n → Bool) :
    T (Function.update a j b) x ε = T a x ε - a j * sgn (ε j) * x j + b * sgn (ε j) * x j := by
  simp only [T]
  rw [← add_sum_erase _ _ (mem_univ j),
    ← add_sum_erase (s := univ) (f := fun i => a i * sgn (ε i) * x i) (mem_univ j)]
  simp only [Function.update_self]
  have : ∑ i ∈ univ.erase j, Function.update a j b i * sgn (ε i) * x i =
      ∑ i ∈ univ.erase j, a i * sgn (ε i) * x i :=
    sum_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [this]; ring

/-- Flipping the sign at `j` turns `aⱼ = -1` into `aⱼ = 1`. -/
theorem T_reflect (a x : Fin n → ℝ) (j : Fin n) (ε : Fin n → Bool) :
    T (Function.update a j (-1)) x (reflect (flipAt j) 0 ε) = T (Function.update a j 1) x ε := by
  simp only [T]
  refine sum_congr rfl fun i _ => ?_
  simp only [reflect, Nat.zero_le, ↓reduceIte, flipAt]
  by_cases hij : i = j
  · subst hij; simp [sgn_not]
  · simp [hij]

theorem step {F : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F) (a x : Fin n → ℝ) (j : Fin n)
    (hj : |a j| ≤ 1) :
    E half (fun ε => F (T a x ε)) ≤ E half (fun ε => F (T (Function.update a j 1) x ε)) := by
  have hinv : ∀ i, Function.Involutive (flipAt j i) := fun i b => by
    simp only [flipAt]; split_ifs <;> simp
  have hrefl := E_reflect (r := half) (flipAt j) hinv (fun _ _ => rfl) 0
    (fun ε => F (T (Function.update a j (-1)) x ε))
  simp only [T_reflect] at hrefl
  obtain ⟨h1, h2⟩ := abs_le.mp hj
  have hpt : ∀ ε, F (T a x ε) ≤ (1 + a j) / 2 * F (T (Function.update a j 1) x ε) +
      (1 - a j) / 2 * F (T (Function.update a j (-1)) x ε) := by
    intro ε
    have := hF.2 (Set.mem_univ (T (Function.update a j 1) x ε))
      (Set.mem_univ (T (Function.update a j (-1)) x ε))
      (show (0 : ℝ) ≤ (1 + a j) / 2 by linarith) (show (0 : ℝ) ≤ (1 - a j) / 2 by linarith)
      (by ring)
    simp only [smul_eq_mul] at this
    convert this using 2
    rw [T_update, T_update]; ring
  have := E_mono (r := half) (fun _ => by norm_num [half]) hpt
  rw [E_add, DoobWeak.E_smul, DoobWeak.E_smul, ← hrefl] at this
  linarith

/-- **Kahane's contraction principle.** -/
theorem contraction {F : ℝ → ℝ} (hF : ConvexOn ℝ Set.univ F) (x a : Fin n → ℝ)
    (ha : ∀ i, |a i| ≤ 1) :
    E half (fun ε => F (T a x ε)) ≤ E half (fun ε => F (T (fun _ => 1) x ε)) := by
  classical
  have key : ∀ s : Finset (Fin n), E half (fun ε => F (T a x ε)) ≤
      E half (fun ε => F (T (fun i => if i ∈ s then 1 else a i) x ε)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      refine ih.trans ?_
      have e : (fun i => if i ∈ insert j s then (1 : ℝ) else a i) =
          Function.update (fun i => if i ∈ s then 1 else a i) j 1 := by
        funext i
        by_cases hij : i = j
        · subst hij; simp
        · simp [hij]
      rw [e]
      exact step hF _ x j (by simp only [hj, ↓reduceIte]; exact ha j)
  simpa using key univ

/-- The contraction principle for the first absolute moment. -/
theorem contraction_abs (x a : Fin n → ℝ) (ha : ∀ i, |a i| ≤ 1) :
    E half (fun ε => |T a x ε|) ≤ E half (fun ε => |T (fun _ => 1) x ε|) := by
  simpa [Real.norm_eq_abs] using
    contraction (F := fun t : ℝ => ‖t‖) (convexOn_norm convex_univ) x a ha

end KahaneContraction
