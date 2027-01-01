/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.PauliPath
import FTQCLean.Codes.Quantum.ExtractionLimits.LogicalVisibility
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Accumulating phase exposure

For each logical observable, count the time spent with an X component
on each physical atom. A bound on the mean Laplace transform of these
counts is preserved by addition, with no independence required between
the exposed sets of observables at different times.
-/

open Finset Real Pauli FlatCircuit

namespace AtomArray.Transport

variable {G : Type} [Fintype G] {k t u : ℕ} {X Y : G → ℕ}

/-- A lower bound on exposure expressed through its Laplace transform.
The comparison random variable is `t` times the weight of `k` uniform bits. -/
def Exposed (k t : ℕ) (X : G → ℕ) : Prop :=
  ∀ s : ℝ, 0 ≤ s → ∑ P, exp (-s * X P) ≤ Fintype.card G * ((1 + exp (-s * t)) / 2) ^ k

theorem Exposed.zero (k : ℕ) : Exposed k 0 (fun _ : G => 0) := by
  intro s _
  simp [show ((1 : ℝ) + 1) / 2 = 1 by norm_num]

theorem Exposed.mono (h : Exposed k t X) (hle : ∀ P, X P ≤ Y P) : Exposed k t Y := by
  intro s hs
  refine le_trans (sum_le_sum fun P _ => exp_le_exp.mpr ?_) (h s hs)
  exact mul_le_mul_of_nonpos_left (Nat.cast_le.mpr (hle P)) (neg_nonpos.mpr hs)

/-- Time-weighted Jensen inequality. Consecutive intervals can have entirely
different exposed observables. No independence between `X` and `Y` is assumed. -/
theorem Exposed.add (hx : Exposed k t X) (hy : Exposed k u Y) :
    Exposed k (t + u) (X + Y) := by
  by_cases ht : t = 0
  · rw [ht, zero_add]
    exact hy.mono fun _ => Nat.le_add_left _ _
  by_cases hu : u = 0
  · rw [hu, add_zero]
    exact hx.mono fun _ => Nat.le_add_right _ _
  intro s hs
  let a := (t : ℝ) / (t + u : ℕ)
  let b := (u : ℝ) / (t + u : ℕ)
  have ha : 0 ≤ a := by unfold a; positivity
  have hb : 0 ≤ b := by unfold b; positivity
  have hab : a + b = 1 := by
    unfold a b
    rw [← add_div, Nat.cast_add, div_self (by positivity)]
  let c := s * (t + u : ℕ)
  have hc : 0 ≤ c := by unfold c; positivity
  have h (P : G) : exp (-s * (X + Y) P) ≤
      a * exp (-(c / t) * X P) + b * exp (-(c / u) * Y P) := by
    have he : -s * ((↑((X + Y) P)) : ℝ) =
        a * (-(c / t) * X P) + b * (-(c / u) * Y P) := by
      simp only [Pi.add_apply, Nat.cast_add, a, b, c]
      field_simp
      ring
    rw [he]
    exact convexOn_exp.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  refine (sum_le_sum fun P _ => h P).trans ?_
  rw [sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (hx (c / t) (by positivity)) ha)
    (mul_le_mul_of_nonneg_left (hy (c / u) (by positivity)) hb)).trans_eq ?_
  rw [neg_mul, div_mul_cancel₀ _ (by positivity), neg_mul, div_mul_cancel₀ _ (by positivity),
    ← add_mul, hab, one_mul, neg_mul s]

/-- Observing a family of Pauli paths in a single interval exposes
at least one independent coordinate per tested symplectic pair. -/
theorem path_exposed {A δ : Type} [Fintype A] [Fintype δ]
    (V : Submodule F2 (Symp δ F2)) [Fintype ↥(ofSympSubmodule V)]
    (T : PauliPath δ A) [Fintype ↥(Symp.dual T.live)] (t : ℕ) :
    Exposed (Symp.pairCount V) t
      (fun P : ofSympSubmodule V => t * hammingNorm (T.observe P.val.toSymp)) := by
  intro s hs
  have h₁ : exp (-s * t) ≤ 1 :=
    exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hs) (by positivity))
  refine le_trans (sum_le_sum fun P _ => le_of_eq ?_)
    (Symp.visibility V T.observe T.observe_isotropic (exp_pos _).le h₁)
  rw [Nat.cast_mul, ← Real.exp_natCast_mul]
  congr 1
  ring

end AtomArray.Transport
