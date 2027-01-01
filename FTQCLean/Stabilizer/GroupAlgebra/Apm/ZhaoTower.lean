/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.GroupAlgebra.Apm.ZhaoExact
import FTQCLean.Stabilizer.Concatenation.InterleavedBatch

/-!
# Interleaving the 1,152-qubit code

New application of the exact distances to a family of quantum
memories. Reuse one logical basis at every level. All three
parameters, the level needed for a target distance and the minimum
physical cost of a batch in this family are exact. The power law for
overhead per logical qubit refers to full blocks.
-/

open CSSCode Finset

namespace ApmZhaoTableA1.Tower

open Scan

noncomputable section

abbrev Sites (L : ℕ) := IterIndex (fun _ => Site) L

private theorem spec :
    ∃ lx lz : Fin css.toStabCode.numLogical → Site → F2, ∃ f : css.IsLogicalBasis lx lz, ∀ L,
      (iterate (fun _ => css) (fun _ => f) L).xDistance = ↑(12 ^ L : ℕ) ∧
      (iterate (fun _ => css) (fun _ => f) L).zDistance = ↑(12 ^ L : ℕ) :=
  exists_exact_repeat xDistance_eq zDistance_eq

/-- Choose once, independently of the depth. -/
def x := spec.choose

def z := spec.choose_spec.choose

theorem basis : css.IsLogicalBasis x z := spec.choose_spec.choose_spec.choose

/-- At each level place 580 logical lanes in each 1,152-qubit block. -/
def code (L : ℕ) : CSSCode (Sites L) :=
  iterate (fun _ => css) (fun _ => basis) L

theorem card (L : ℕ) : Fintype.card (Sites L) = 1152 ^ L := by
  simp [Sites, card_iterIndex, Site, Col]

theorem logical (L : ℕ) : (code L).toStabCode.numLogical = 580 ^ L := by
  simp [code, numLogical_iterate, numLogical_eq]

theorem sectors (L : ℕ) : (code L).xDistance = ↑(12 ^ L : ℕ) ∧
    (code L).zDistance = ↑(12 ^ L : ℕ) :=
  spec.choose_spec.choose_spec.choose_spec L

/-- Exact distance, with both an upper and a lower bound at every depth. -/
theorem distance (L : ℕ) : (code L).toStabCode.distance = ↑(12 ^ L : ℕ) := by
  rw [distance_toStabCode, (sectors L).1, (sectors L).2, min_self]

theorem depth (L D : ℕ) : (code L).toStabCode.DistGE D ↔ Nat.clog 12 D ≤ L :=
  depth_iff (by decide : 1 < 12) (distance L) D

theorem corrects (L t : ℕ) :
    QCode.Corrects (code L).toStabCode.codeSpace
      (siteErrors (fun _ : Sites L => F2) t :
        Set (Matrix (Sites L → F2) (Sites L → F2) ℂ)) ↔ Nat.clog 12 (2 * t + 1) ≤ L := by
  rw [← QCode.distGE_iff_corrects_siteErrors, StabCode.distGE_codeSpace_iff, depth]

theorem erasures (L t : ℕ) :
    QCode.Corrects (code L).toStabCode.codeSpace (erasureErrors (fun _ : Sites L => F2) t) ↔
    Nat.clog 12 (t + 1) ≤ L := by
  rw [← QCode.distGE_succ_iff_corrects_erasureErrors, StabCode.distGE_codeSpace_iff, depth]

/-- Exact number of physical data qubits for a batch of size `B` with
required distance `D`, allowing independent blocks of any depths. -/
def budget (D B : ℕ) := powerBudget 1152 580 (Nat.clog 12 D) B

/-- A CSS code at this budget. -/
theorem attained (D B : ℕ) :
    let L := Nat.clog 12 D
    let m := B ⌈/⌉ 580 ^ L
    Fintype.card (Sites L × Fin m) = budget D B ∧
    B ≤ ((code L).copies (Fin m)).toStabCode.numLogical ∧
    ((code L).copies (Fin m)).toStabCode.DistGE D :=
  powerBudget_attained (by decide : 0 < 580) (card _) (logical _)
    ((depth _ _).mpr le_rfl) B

/-- Matching converse for any mix of depths in this family. -/
theorem minimal {κ : Type*} [Fintype κ] {D B : ℕ} (levels : κ → ℕ)
    (hel : ∀ j, (code (levels j)).toStabCode.DistGE D)
    (hcap : B ≤ ∑ j, (code (levels j)).toStabCode.numLogical) :
    budget D B ≤ ∑ j, Fintype.card (Sites (levels j)) := by
  simp only [logical] at hcap
  simp only [card]
  exact powerBudget_le (by decide) (by decide) levels (fun j => (depth _ _).mp (hel j)) hcap

def exponent := Real.logb 12 (1152 / 580)

private theorem compare {u v : ℕ}
    (hl : 12 ^ u * 580 ^ v < 1152 ^ v) : (u : ℝ) < v * exponent := by
  have h : (12 : ℝ) ^ u < (1152 / 580 : ℝ) ^ v := by
    rw [div_pow, lt_div_iff₀ (by positivity)]
    exact_mod_cast hl
  have h' := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 12) (by positivity) h
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h'

private theorem compare' {u v : ℕ}
    (hu : 1152 ^ v < 12 ^ u * 580 ^ v) : v * exponent < (u : ℝ) := by
  have h : (1152 / 580 : ℝ) ^ v < (12 : ℝ) ^ u := by
    rw [div_pow, div_lt_iff₀ (by positivity)]
    exact_mod_cast hu
  have h' := Real.logb_lt_logb (by norm_num : (1 : ℝ) < 12) (by positivity) h
  rwa [Real.logb_pow, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one] at h'

/-- An interval for the exponent, proved by comparisons of integer powers. -/
theorem exponent_bounds : 276 / 1000 < exponent ∧ exponent < 277 / 1000 := by
  have hl := compare (u := 69) (v := 250) (by decide +kernel)
  have hu := compare' (u := 29) (v := 105) (by decide +kernel)
  push_cast at hl hu
  constructor <;> linarith

/-- Cost for a full block at the minimum depth. The factor `1152 / 580`
accounts for rounding the number of levels up to an integer. -/
theorem overhead {D : ℕ} (hD : 0 < D) :
    let L := Nat.clog 12 D
    let r := (Fintype.card (Sites L) : ℝ) / (code L).toStabCode.numLogical
    (D : ℝ) ^ exponent ≤ r ∧ r ≤ (1152 / 580) * (D : ℝ) ^ exponent := by
  dsimp only
  rw [card, logical, Nat.cast_pow, Nat.cast_pow, ← div_pow]
  exact overhead_bounds (by decide : 1 < 12) (by norm_num) hD

end

end ApmZhaoTableA1.Tower
