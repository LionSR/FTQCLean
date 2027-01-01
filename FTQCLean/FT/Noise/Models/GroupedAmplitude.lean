/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.AmplitudeChoice
import FTQCLean.ForMathlib.Fintype.Enumeration
import FTQCLean.Quantum.Register.MatrixIdentities

/-!
# Grouping coherent fault locations without an independence assumption

Given a map from elementary locations to charges, substitute all slots
of a charge at once. A failed charge is a telescoping sum choosing one
of its elementary slots for the normalized difference. The others are
either actual or ideal. The resulting choice model has strength bounded
by the sum of strengths in a charge, even if the charge classes are
interleaved in physical time and all perturbations share a bath.

The ordering used to telescope can be arbitrary. It never changes the
order of the factors in the quantum circuit.
-/

open Finset Equiv Matrix

namespace AmplitudeMasks.Grouped

noncomputable section

variable {L I X : Type} [Fintype L] [DecidableEq L] [Fintype I] [DecidableEq I]
  [AddCommGroup X] [Module ℂ X] {η : ℝ}

/-- A location-dependent version of separate linearity. -/
def Varying (P : (L → Mode) → X) (q : L → ℝ) : Prop :=
  ∀ l a, Varies l a → Split (fun m => P (a m)) (q l)

variable (f : L → I) (q : L → ℝ) (P : (L → Mode) → X)

/-- Sum of elementary strengths on one charge. -/
def load (i : I) : ℝ := ∑ l, if f l = i then q l else 0

/-- A normalized distribution for each substitution. At a failed charge
the coefficients may add up to less than one. -/
def weight (η : ℝ) (i : I) : Mode → Option L → ℝ
  | .fault, some l => if f l = i then q l / η else 0
  | .fault, none => 0
  | _, some _ => 0
  | _, none => 1

omit [Fintype L] [DecidableEq L] [Fintype I] in
theorem weight_nonneg (hq : ∀ l, 0 ≤ q l) (hη : 0 ≤ η) (i : I) (m : Mode) (d : Option L) :
    0 ≤ weight f q η i m d := by
  cases m <;> cases d <;> simp only [weight, zero_le_one, le_refl]
  split
  · exact div_nonneg (hq _) hη
  · exact le_rfl

omit [DecidableEq L] [Fintype I] in
theorem weight_sum (h : ∀ i, load f q i ≤ η) (hη : 0 ≤ η) (i : I) (m : Mode) :
    ∑ d, weight f q η i m d ≤ 1 := by
  cases m with
  | actual | ideal => simp [weight]
  | fault =>
    rw [Fintype.sum_option]
    have he : (∑ l, weight f q η i .fault (some l)) = load f q i / η := by
      simp only [load, Finset.sum_div, weight, ite_div, zero_div]
    rw [he, weight, zero_add]
    rcases hη.eq_or_lt with h0 | h'
    · simp [← h0]
    · exact (div_le_one h').mpr (h i)

/-- A selected slot is faulty, earlier slots of its charge are actual
and later ones ideal. -/
def assign (l : L) : Mode → Option L → Mode
  | .actual, _ => .actual
  | .ideal, _ => .ideal
  | .fault, none => .ideal
  | .fault, some r => if l = r then .fault else if Fintype.index l < Fintype.index r then .actual
        else .ideal

def install (i : I) (b : L → Mode) (m : Mode) (d : Option L) (l : L) : Mode :=
  if f l = i then assign l m d else b l

def prefixAt (i : I) (b : L → Mode) (k : ℕ) (l : L) : Mode :=
  if f l = i then (if Fintype.index l < k then .actual else .ideal) else b l

omit [Fintype I] in
theorem difference (hp : Varying P q) (i : I) (b : L → Mode) (l : L) :
    P (prefixAt f i b (Fintype.index l + 1)) - P (prefixAt f i b (Fintype.index l)) =
      if f l = i then (q l : ℂ) • P (install f i b .fault (some l)) else 0 := by
  have hne (r : L) (hr : r ≠ l) : Fintype.index r ≠ Fintype.index l := by
    intro e
    exact hr ((Fintype.equivFin L).injective (Fin.ext e))
  have away (r : L) (hr : r ≠ l) :
      prefixAt f i b (Fintype.index l + 1) r = prefixAt f i b (Fintype.index l) r := by
    have h : Fintype.index r < Fintype.index l + 1 ↔ Fintype.index r < Fintype.index l := by
      have := hne r hr
      omega
    simp only [prefixAt, h]
  by_cases h : f l = i
  · let a (m : Mode) (r : L) := if r = l then m else prefixAt f i b (Fintype.index l) r
    have ha : Varies l a :=
      ⟨fun m => by simp [a], fun r hr m => by simp [a, hr]⟩
    have act : prefixAt f i b (Fintype.index l + 1) = a .actual := by
      funext r
      by_cases hr : r = l
      · subst r; simp [a, prefixAt, h]
      · simp [a, away r hr, hr]
    have idl : prefixAt f i b (Fintype.index l) = a .ideal := by
      funext r
      by_cases hr : r = l
      · subst r; simp [a, prefixAt, h]
      · simp [a, hr]
    have err : install f i b .fault (some l) = a .fault := by
      funext r
      by_cases hr : r = l
      · subst r; simp [a, install, assign, h]
      · simp [a, install, assign, prefixAt, hr]
    have he : P (a .actual) = P (a .ideal) + (q l : ℂ) • P (a .fault) := hp l a ha
    rw [ite_eq_left h, act, idl, err, he, add_sub_cancel_left]
  · have he : prefixAt f i b (Fintype.index l + 1) = prefixAt f i b (Fintype.index l) := by
      funext r
      by_cases hr : r = l
      · subst r; simp [prefixAt, h]
      · exact away _ hr
    rw [ite_eq_right h, he, sub_self]

omit [Fintype I] in
theorem telescope (hp : Varying P q) (i : I) (b : L → Mode) :
    P (install f i b .actual none) - P (install f i b .ideal none) =
      ∑ l, if f l = i then (q l : ℂ) • P (install f i b .fault (some l)) else 0 := by
  have hx : install f i b .actual none = prefixAt f i b (Fintype.card L) := by
    funext l
    simp [install, assign, prefixAt, Fintype.index]
  have hy : install f i b .ideal none = prefixAt f i b 0 := by
    funext l
    simp [install, assign, prefixAt]
  let z := fun k => P (prefixAt f i b k)
  rw [hx, hy, ← sum_range_sub z (Fintype.card L),
    ← Fin.sum_univ_eq_sum_range (fun k => z (k + 1) - z k),
    ← (Fintype.equivFin L).sum_comp]
  exact sum_congr rfl fun l _ => difference f q P hp i b l

omit [Fintype I] in
theorem column (hp : Varying P q) (hq : ∀ l, 0 ≤ q l) (h : ∀ i, load f q i ≤ η)
    (i : I) (b : L → Mode) :
    Split (fun m => ∑ d, (weight f q η i m d : ℂ) • P (install f i b m d)) η := by
  rw [Split]
  simp only [Fintype.sum_option, weight, Complex.ofReal_one, one_smul, Complex.ofReal_zero,
    zero_smul, Finset.sum_const_zero, add_zero, zero_add, Finset.smul_sum]
  rw [← sub_eq_iff_eq_add', telescope f q P hp]
  refine sum_congr rfl fun l _ => ?_
  by_cases hl : f l = i
  · have hq' := single_le_sum (f := fun x => if f x = i then q x else 0)
      (fun x _ => by split <;> first | exact hq _ | exact le_rfl) (mem_univ l)
    rw [ite_eq_left hl] at hq'
    have he : η * (q l / η) = q l := by
      by_cases he : η = 0
      · have hz := (hq l).antisymm ((hq'.trans (h i)).trans_eq he)
        simp [hz.symm]
      exact mul_div_cancel₀ _ he
    rw [ite_eq_left hl, ite_eq_left hl, smul_smul, ← Complex.ofReal_mul, he]
  · simp [hl]

/-- Install a simultaneous selection of microscopic substitutions. -/
def expand (a : I → Mode) (d : I → Option L) (l : L) : Mode := assign l (a (f l)) (d (f l))

def coeff (η : ℝ) (a : I → Mode) (d : I → Option L) : ℝ :=
  ∏ i, weight f q η i (a i) (d i)

/-- One operation per charge. -/
def group (η : ℝ) (a : I → Mode) : X :=
  ∑ d, (coeff f q η a d : ℂ) • P (expand f a d)

theorem actual :
    group f q P η (fun _ => .actual) = P (fun _ => .actual) := by
  rw [group, sum_eq_single_of_mem (fun _ => none) (mem_univ _) ?_]
  · have he : expand f (fun _ => .actual) (fun _ => none) = fun _ => .actual := rfl
    simp [coeff, weight, he]
  · intro d _ hd
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hd
    have he : coeff f q η (fun _ => .actual) d = 0 := by
      apply Finset.prod_eq_zero (mem_univ i)
      cases hh : d i with
      | none => exact (hi hh).elim
      | some l => rfl
    simp [he]

omit [Fintype L] [DecidableEq L] in
theorem nonneg (hη : 0 ≤ η) (hq : ∀ l, 0 ≤ q l) (a : I → Mode) (d : I → Option L) :
    0 ≤ coeff f q η a d :=
  Finset.prod_nonneg (fun i _ => weight_nonneg f q hq hη i (a i) _)

omit [DecidableEq L] in
theorem total (hη : 0 ≤ η) (hq : ∀ l, 0 ≤ q l) (h : ∀ i, load f q i ≤ η)
    (a : I → Mode) : ∑ d, coeff f q η a d ≤ 1 := by
  unfold coeff
  rw [← Fintype.prod_sum (fun i r => weight f q η i (a i) r)]
  exact prod_le_one₀ (fun i _ => sum_nonneg fun _ _ => weight_nonneg f q hq hη _ _ _)
    (fun i _ => weight_sum f q h hη i (a i))

/-- Grouping preserves the substitution identity for any assignment
to the other charges. -/
theorem expands (hp : Varying P q) (hq : ∀ l, 0 ≤ q l) (h : ∀ i, load f q i ≤ η) :
    Expands (group f q P η) η := by
  intro i a ha
  let D := ({j : I // j ≠ i} → Option L)
  let e : D × Option L ≃ (I → Option L) :=
    (Equiv.prodComm _ _).trans (Equiv.funSplitAt i _).symm
  rw [Split]
  simp only [group, ← e.sum_comp, Fintype.sum_prod_type, Finset.smul_sum,
    ← Finset.sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  let b := expand f (a .actual) (e (d,none))
  let r := ∏ j ∈ univ.erase i, weight f q η j (a .actual j) (e (d,none) j)
  have at_i (x : Option L) : e (d,x) i = x := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt]
  have away (j : I) (hj : j ≠ i) (x : Option L) : e (d,x) j = e (d,none) j := by
    simp [e, Equiv.funSplitAt, Equiv.piSplitAt, hj]
  have hw (m : Mode) (x : Option L) :
      coeff f q η (a m) (e (d,x)) = r * weight f q η i m x := by
    rw [coeff, ← Finset.prod_erase_mul _ _ (mem_univ i), at_i, ha.here]
    refine congrArg (· * _) (prod_congr rfl fun j hj => ?_)
    rw [ha.away _ (mem_erase.mp hj).1, away _ (mem_erase.mp hj).1]
  have hv (m : Mode) (x : Option L) :
      expand f (a m) (e (d,x)) = install f i b m x := by
    funext l
    by_cases hl : f l = i
    · simp only [expand, install, hl, ite_true, at_i, ha.here]
    · simp only [expand, install, hl, ite_false, ha.away _ hl, away _ hl, b]
  rw [Finset.sum_add_distrib]
  simp only [hw, hv, Complex.ofReal_mul, mul_smul, ← Finset.smul_sum]
  rw [smul_comm (η : ℂ) (r : ℂ), ← smul_add]
  exact congrArg ((r : ℂ) • ·) (column f q P hp hq h i b)

section Operators

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

variable {N : Type} [Fintype N] [DecidableEq N]

theorem gram_iff (M : Matrix N N ℂ) : Mᴴ * M ≤ 1 ↔ ‖M‖ ≤ 1 := by
  rw [← CStarAlgebra.norm_le_one_iff_of_nonneg _
    (nonneg_iff_posSemidef.mpr (posSemidef_conjTranspose_mul_self M)),
    ← Matrix.star_eq_conjTranspose, CStarRing.norm_star_mul_self]
  constructor
  · intro h
    nlinarith
  · intro h
    exact (mul_le_of_le_one_right (norm_nonneg _) h).trans h

/-- The total strength assumption is enough even though a failed
charge has no single designated faulty microscopic slot. -/
theorem gram (G : (L → Mode) → Matrix N N ℂ) (hg : ∀ b, (G b)ᴴ * G b ≤ 1)
    (hη : 0 ≤ η) (hq : ∀ l, 0 ≤ q l) (h : ∀ i, load f q i ≤ η) (a : I → Mode) :
    (group f q G η a)ᴴ * group f q G η a ≤ 1 := by
  rw [gram_iff, group]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun d _ => ?_).trans (total f q hη hq h a))
  have hn := nonneg f q hη hq a d
  rw [norm_smul, Complex.norm_of_nonneg hn]
  exact mul_le_of_le_one_right hn ((gram_iff _).mp (hg _))

end Operators

section Instruments

open scoped ComplexOrder

variable {N R : Type} [Fintype N] [Fintype R]

/-- Stack the amplitudes of all the outputs of an instrument. -/
private def stack (v : N → ℂ) :
    (R → Matrix N N ℂ) →ₗ[ℂ] EuclideanSpace ℂ (R × N) where
  toFun a := WithLp.toLp 2 (fun p => (a p.1 *ᵥ v) p.2)
  map_add' := by
    intro a b
    ext p
    simp [Matrix.add_mulVec]
  map_smul' := by
    intro k a
    ext p
    simp [Matrix.smul_mulVec]

private theorem stack_le (A : R → Matrix N N ℂ) (v : N → ℂ) :
    mass (fun y => A y *ᵥ v) ≤ star v ⬝ᵥ v ↔ ‖stack v A‖ ≤ ‖WithLp.toLp 2 v‖ := by
  let u := fun p : R × N => (A p.1 *ᵥ v) p.2
  have he : mass (fun y => A y *ᵥ v) = star u ⬝ᵥ u := by
    simp only [mass, dotProduct, Fintype.sum_prod_type]
    rfl
  rw [he, Matrix.star_dotProduct_self_eq_norm_sq, Matrix.star_dotProduct_self_eq_norm_sq,
      Complex.real_le_real]
  exact sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)

/-- Grouping interleaved pulse faults preserves the bound on the *sum*
of all branch probabilities, even when further noisy gates follow the
measurement. Bounding each output separately could cost an exponential
factor in the number of measured bits. -/
theorem instrument (U : (L → Mode) → R → Matrix N N ℂ)
    (hu : ∀ b v, mass (fun y => U b y *ᵥ v) ≤ star v ⬝ᵥ v)
    (hη : 0 ≤ η) (hq : ∀ l, 0 ≤ q l) (h : ∀ i, load f q i ≤ η) (a : I → Mode)
    (v : N → ℂ) :
    mass (fun y => group f q U η a y *ᵥ v) ≤ star v ⬝ᵥ v := by
  rw [stack_le, group, map_sum]
  refine (norm_sum_le _ _).trans ((sum_le_sum (g := fun d => coeff f q η a d * ‖WithLp.toLp 2 v‖)
    fun d _ => ?_).trans ?_)
  · have hn := nonneg f q hη hq a d
    rw [map_smul, norm_smul, Complex.norm_of_nonneg hn]
    exact mul_le_mul_of_nonneg_left ((stack_le _ _).mp (hu _ v)) hn
  · rw [← Finset.sum_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (total f q hη hq h a)

end Instruments

end

end AmplitudeMasks.Grouped
