/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.FirstPassageThreshold

/-!
# Exact rational tests for the first-passage bound

First solve the two equations for a direction and its reverse with no
adjustments. Use these masses to estimate the triangle sums and adjust
the potential for each incoming direction. Solve again. We check the
inequalities themselves, so no regularity or invertibility hypothesis
on that formula is needed. The test is independent of the patch size
and can be evaluated in the Lean kernel.
-/

open Finset

namespace FowlerCircuit.Directed

abbrev Rates := LineKind → Bool → ℚ

/-- Solve the pair of equations for the two directions of a link. -/
def solvePair (b : CheckBasis) (r y : Rates) (t : ℚ) (E : Dir → ℚ) (d : Dir) (s : Bool) : ℚ :=
  let c := r d.1 s / y d.1 s + y d.1 s
  c * (t ^ (vec b d).2.1 * (1 - E (rev d)) - c * (1 - E d)) / (1 - c ^ 2)

def triangleSum (b : CheckBasis) (A : Dir → Bool → ℚ) (d : Dir) : ℚ :=
  ∑ x ∈ triangles b d, A x.1 false * min (A x.2 false) (A x.2 true)

/-- Estimate the allowed shift by the triangle sum less a common
reserve. Rounding here only makes the candidate cheaper to evaluate.
The test below still compares all rates and prices exactly. -/
def shift (b : CheckBasis) (r y : Rates) (t : ℚ) (d : Dir) : ℚ :=
  let q := 3 / 4 * triangleSum b (solvePair b r y t (fun _ => 0)) d - 3 / 200
  (⌊100000 * q⌋ : ℤ) / (100000 : ℚ)

def candidate (b : CheckBasis) (r y : Rates) (t : ℚ) : Dir → Bool → ℚ :=
  solvePair b r y t (shift b r y t)

/-- Fourteen signed directions, each with an interior and an exterior value. -/
def Test (b : CheckBasis) (r y : Rates) (t : ℚ) : Prop :=
  let E := shift b r y t
  let A := candidate b r y t
  let z := ∑ d, A d false
  1 ≤ t ∧
  (∀ d : Dir, ∀ s, 0 ≤ A d s ∧ A d s ≤ 1 / 4 ∧
    (-(1 / 16) ≤ E d ∧ E d ≤ 1 / 16 ∧ A d s + E d ≤ 1 / 4) ∧
    (r d.1 s / y d.1 s + y d.1 s) * t ^ (vec b d).2.1 * (1 - A (rev d) s - E (rev d)) ≤ A d s) ∧
  z ≤ 5 / 4 ∧
  (∀ upper : Bool, (∑ d, if (if upper then (vec b d).2.2 ≤ 0 else 0 ≤ (vec b d).2.2)
    then A d (decide ((vec b d).2.2 = 0)) else 0) ≤ 15 / 16) ∧
  (∀ d, z + E d ≤ 1 + 3 / 4 * triangleSum b A d)

instance (b : CheckBasis) (r y : Rates) (t : ℚ) : Decidable (Test b r y t) := by
  unfold Test
  infer_instance

/-- Soundness of the rational test, including both closed sides. -/
theorem Test.prices {b : CheckBasis} {r y : Rates} {t : ℚ}
    {R Y : LineKind → Bool → ℝ} (h : Test b r y t)
    (hr : ∀ k s, (r k s : ℝ) = R k s) (hy : ∀ k s, (y k s : ℝ) = Y k s) :
    Prices b R Y t (fun d s => (candidate b r y t d s : ℝ))
      (fun d _ => (shift b r y t d : ℝ)) := by
  obtain ⟨ht,ha,hz,hs,htr⟩ := h
  refine ⟨⟨fun d s => ?_, fun d s => ?_, fun d s => ?_, ?_, fun s => ?_, fun d => ?_⟩,
    ?_, fun d s => ?_⟩
  · exact_mod_cast (ha d s).1
  · have aux := (Rat.cast_le (K := ℝ)).mpr (ha d s).2.1
    push_cast at aux
    exact aux
  · obtain ⟨hl,hu,hc⟩ := (ha d s).2.2.1
    have lo := (Rat.cast_le (K := ℝ)).mpr hl
    have hi := (Rat.cast_le (K := ℝ)).mpr hu
    have cap := (Rat.cast_le (K := ℝ)).mpr hc
    push_cast at lo hi cap
    exact ⟨lo,hi,cap⟩
  · have aux := (Rat.cast_le (K := ℝ)).mpr hz
    push_cast at aux
    exact aux
  · unfold side
    have aux := (Rat.cast_le (K := ℝ)).mpr (hs s)
    push_cast [apply_ite] at aux
    exact aux
  · unfold bulk overlap
    have aux := (Rat.cast_le (K := ℝ)).mpr (htr d)
    unfold triangleSum at aux
    push_cast at aux
    exact aux
  · exact_mod_cast ht
  · have aux := (Rat.cast_le (K := ℝ)).mpr (ha d s).2.2.2
    push_cast [hr,hy] at aux
    exact aux

end FowlerCircuit.Directed
