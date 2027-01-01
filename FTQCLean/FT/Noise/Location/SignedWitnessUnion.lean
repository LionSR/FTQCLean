/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Location.SignedExpansion
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Analysis.Normed.Group.Int
import Mathlib.Analysis.Normed.Ring.Basic

/-!
# Signed unions of overlapping physical fault witnesses

The same physical address is charged once in a union, even if it is
required by several witnesses. A signed fault path is not a probability.
The coefficients of coincident unions are combined before taking norms.
-/

open Finset
open scoped BigOperators

namespace FTQCLean.SignedExpansion

section Witnesses

variable {Loc : Type} [Fintype Loc] [DecidableEq Loc]

/-- Insert one witness into an existing union polynomial. Multiplication
of square-free monomials uses the union of their physical supports. -/
def addWitness (w : Finset Loc) (c : Finset Loc → ℤ) (S : Finset Loc) : ℤ :=
  c S + (if S = w then 1 else 0) - ∑ T : Finset Loc, if T ∪ w = S then c T else 0

/-- Exact signed coefficients of the union event on a finite physical clock. -/
def witnessCoefficients : List (Finset Loc) → Finset Loc → ℤ
  | [] => 0
  | w :: rest => addWitness w (witnessCoefficients rest)

/-- Evaluation at the Boolean assignment which marks precisely `F`. -/
def onMask (c : Finset Loc → ℤ) (F : Finset Loc) : ℤ := ∑ S ∈ F.powerset, c S

private theorem powerset_eq_filter (F : Finset Loc) :
    F.powerset = univ.filter (· ⊆ F) := by
  ext S
  simp

theorem onMask_addWitness (w : Finset Loc) (c : Finset Loc → ℤ) (F : Finset Loc) :
    onMask (addWitness w c) F = if w ⊆ F then 1 else onMask c F := by
  classical
  have hc : (∑ S ∈ F.powerset, ∑ T : Finset Loc, if T ∪ w = S then c T else 0) =
      if w ⊆ F then onMask c F else 0 := by
    rw [sum_comm]
    simp only [sum_ite_eq, mem_powerset, union_subset_iff]
    by_cases hw : w ⊆ F
    · simp [hw, onMask, powerset_eq_filter, sum_filter]
    · simp [hw]
  simp only [onMask, addWitness, sum_sub_distrib, sum_add_distrib, hc]
  simp only [sum_ite_eq', mem_powerset]
  by_cases hw : w ⊆ F <;> simp [hw]

/-- The compiler works with repeated or nonminimal witnesses as well as an
antichain; the right hand side is the indicator of their union event. -/
theorem onMask_witnessCoefficients (ws : List (Finset Loc)) (F : Finset Loc) :
    onMask (witnessCoefficients ws) F = if ∃ w ∈ ws, w ⊆ F then 1 else 0 := by
  classical
  induction ws with
  | nil => simp [witnessCoefficients, onMask]
  | cons w ws ih =>
    rw [witnessCoefficients, onMask_addWitness, ih]
    by_cases hw : w ⊆ F <;> simp [List.mem_cons, hw]

variable {W : Type} [AddCommGroup W]

/-- The inclusive term at `S` sums exact marked terms over all masks
containing `S`; all other positions are unconstrained. -/
def inclusiveTerm (E : Finset Loc → W) (S : Finset Loc) : W :=
  ∑ F : Finset Loc, if S ⊆ F then E F else 0

/-- The signed bad operator, not the weight of an event. -/
def badOperator (E : Finset Loc → W) (ws : List (Finset Loc)) : W :=
  ∑ F : Finset Loc, if ∃ w ∈ ws, w ⊆ F then E F else 0

theorem badOperator_eq_inclusive (E : Finset Loc → W) (ws : List (Finset Loc)) :
    badOperator E ws =
      ∑ S : Finset Loc, witnessCoefficients ws S • inclusiveTerm E S := by
  classical
  rw [badOperator]
  simp only [inclusiveTerm, smul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro F _
  simp only [smul_ite, smul_zero, ← sum_filter]
  rw [← powerset_eq_filter, ← sum_smul]
  change (if ∃ w ∈ ws, w ⊆ F then E F else 0) =
    onMask (witnessCoefficients ws) F • E F
  rw [onMask_witnessCoefficients]
  split <;> simp_all

end Witnesses

section Multilinear

variable {Loc R : Type} [Fintype Loc] [DecidableEq Loc] [CommRing R]
  {Slot : Loc → Type} [∀ l, AddCommGroup (Slot l)] [∀ l, Module R (Slot l)]
  {W : Type} [AddCommGroup W] [Module R W]

/-- Multilinearity resums all unconstrained slots in the actual circuit,
without commuting operations or counting a shared occurrence twice. -/
theorem inclusiveTerm_markedInput (eval : MultilinearMap (RingHom.id R) Slot W)
    (scale : Loc → R) (ideal actual : ∀ l, Slot l) (S : Finset Loc) :
    inclusiveTerm (fun F => eval (markedInput scale ideal actual F)) S =
      eval (S.piecewise (fun i => actual i - scale i • ideal i) actual) := by
  classical
  let base : ∀ i, Slot i := fun i => scale i • ideal i
  let δ : ∀ i, Slot i := actual - base
  let b := S.piecewise δ base
  have he : S.piecewise (fun i => actual i - scale i • ideal i) actual =
      (univ \ S).piecewise (δ + b) b := by
    funext i
    by_cases h : i ∈ S <;> simp [b, δ, base, h]
  rw [he, eval.map_piecewise_add, inclusiveTerm, ← sum_filter]
  apply sum_bij (fun F _ => F \ S)
  · intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF
    exact mem_powerset.mpr (sdiff_subset_sdiff (subset_univ _) le_rfl)
  · intro F hF G hG h
    simp only [mem_filter, mem_univ, true_and] at hF hG
    have eF := sdiff_union_of_subset hF
    have eG := sdiff_union_of_subset hG
    exact eF.symm.trans ((congrArg (· ∪ S) h).trans eG)
  · intro T hT
    have ht := mem_powerset.mp hT
    refine ⟨T ∪ S, by simp, ?_⟩
    exact union_sdiff_cancel_right (disjoint_of_subset_left ht disjoint_sdiff_self_left)
  · intro F hF
    simp only [mem_filter, mem_univ, true_and] at hF
    congr 1
    funext i
    by_cases hS : i ∈ S
    · have hFi := hF hS
      simp [markedInput, b, δ, base, hS, hFi]
    · by_cases hFi : i ∈ F <;> simp [markedInput, b, δ, base, hS, hFi]

/-- Change from the exact-mask expansion to a norm-boundable sum whose
unforced positions contain the physical operation itself. -/
theorem badOperator_eq_forced (eval : MultilinearMap (RingHom.id R) Slot W)
    (scale : Loc → R) (ideal actual : ∀ l, Slot l) (ws : List (Finset Loc)) :
    badOperator (fun F => eval (markedInput scale ideal actual F)) ws =
      ∑ S : Finset Loc, witnessCoefficients ws S •
        eval (S.piecewise (fun i => actual i - scale i • ideal i) actual) := by
  rw [badOperator_eq_inclusive]
  simp only [inclusiveTerm_markedInput]

end Multilinear

section Norm

variable {Loc W : Type} [Fintype Loc] [DecidableEq Loc] [SeminormedAddCommGroup W]

/-- A signed replacement for the stochastic witness union bound. The
inclusive estimates must be proved on the physical evaluation, not
deduced from the deterministic support ledger. -/
theorem norm_badOperator_le (E : Finset Loc → W) (ws : List (Finset Loc)) (ε : Loc → ℝ)
    (h : ∀ S, ‖inclusiveTerm E S‖ ≤ ∏ i ∈ S, ε i) :
    ‖badOperator E ws‖ ≤
      ∑ S : Finset Loc, (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i := by
  rw [badOperator_eq_inclusive]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro S _
  refine (norm_zsmul_le _ _).trans ?_
  simp only [Int.norm_eq_abs, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
  exact mul_le_mul_of_nonneg_left (h S) (Nat.cast_nonneg _)

end Norm

section Chronological

variable {W : Type} [SeminormedRing W] [NormOneClass W] [Algebra ℝ W] {n : ℕ}

local notation "chronological" => MultilinearMap.mkPiAlgebraFin ℝ n W

/-- On a fixed chronological clock, a forced slot costs its deviation
norm, and an unforced slot uses the full physical contraction. The
ring need not commute. An actual noisy wait is an ordinary slot. -/
theorem norm_inclusiveTerm_chronological_le
    (scale ε : Fin n → ℝ) (ideal actual : Fin n → W)
    (hc : ∀ i, ‖actual i‖ ≤ 1) (hd : ∀ i, ‖actual i - scale i • ideal i‖ ≤ ε i)
    (S : Finset (Fin n)) :
    ‖inclusiveTerm (fun F => chronological (markedInput scale ideal actual F)) S‖ ≤
      ∏ i ∈ S, ε i := by
  rw [inclusiveTerm_markedInput, MultilinearMap.mkPiAlgebraFin_apply]
  set v := S.piecewise (fun i => actual i - scale i • ideal i) actual
  refine (List.norm_prod_le _).trans ?_
  rw [List.map_ofFn, List.prod_ofFn]
  let b (i : Fin n) := if i ∈ S then ε i else 1
  have he : (∏ i ∈ S, ε i) = ∏ i, b i := by
    rw [← Finset.prod_subset S.subset_univ (f := b)]
    · exact prod_congr rfl fun i hi => by simp [b, hi]
    · intro i _ hi
      simp [b, hi]
  rw [he]
  refine prod_le_prod₀ (fun i _ => norm_nonneg (v i)) ?_
  intro i _
  by_cases hi : i ∈ S
  · simpa [v, b, hi] using hd i
  · simpa [v, b, hi] using hc i

/-- Fully resummed signed bad part for a chronological product of
contractive physical operations and bounded deviations. Establishing
those local inequalities for a particular record-controlled native
instrument is separate from this bound. -/
theorem norm_badOperator_chronological_le
    (scale ε : Fin n → ℝ) (ideal actual : Fin n → W)
    (hc : ∀ i, ‖actual i‖ ≤ 1) (hd : ∀ i, ‖actual i - scale i • ideal i‖ ≤ ε i)
    (ws : List (Finset (Fin n))) :
    ‖badOperator (fun F => chronological (markedInput scale ideal actual F)) ws‖ ≤
      ∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, ε i :=
  norm_badOperator_le _ ws ε (norm_inclusiveTerm_chronological_le scale ε ideal actual hc hd)

end Chronological

end FTQCLean.SignedExpansion
