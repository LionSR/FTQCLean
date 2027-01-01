/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Rolling.Lookahead.Cylinders

/-!
# Signed estimates from disjoint fault events
-/

section

/-!
## Toggling from a more crowded to a less crowded support

The entry sites are present and the exit sites need not be.
If the two sets have the same size then their simultaneous
complement cannot increase the number of faults. This saves
a whole endpoint string in the lower bound.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

open ToggleLaw
open scoped symmDiff

variable {I : Type} [DecidableEq I] [Fintype I] {p : ℝ}

theorem lighter {S U : Finset I} (hp : 0 ≤ p) (hu : p ≤ 1 / 2) (h : U.card ≤ S.card) :
    weight p S ≤ weight p U := by
  have z : 0 ≤ 1 - p := by linarith
  have e : S.card = U.card + (S.card - U.card) := (Nat.add_sub_of_le h).symm
  have a : (Uᶜ).card = (Sᶜ).card + (S.card - U.card) := by
    have := card_le_univ S
    rw [card_compl, card_compl]
    omega
  simp only [weight,faultWeight,prod_const]
  conv_lhs => rw [e,pow_add,mul_right_comm]
  conv_rhs => rw [a,pow_add,← mul_assoc]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp (by linarith) _) (by positivity)

omit [Fintype I] in
theorem count {A B S : Finset I} (h : A ⊆ S) (e : B.card ≤ A.card) :
    (ToggleLaw.change (A ∪ B) S).card ≤ S.card := by
  have u : ToggleLaw.change (A ∪ B) S ⊆ (S \ A) ∪ B := by
    intro j hj
    change j ∈ S ∆ (A ∪ B) at hj
    simp only [mem_symmDiff,mem_union] at hj
    rcases hj with ⟨a,b⟩|⟨a,b⟩
    · exact mem_union_left _ (mem_sdiff.mpr ⟨a,fun m => b (Or.inl m)⟩)
    exact mem_union_right _ (a.resolve_left fun m => b (h m))
  exact (card_le_card u).trans ((card_union_le _ _).trans
    ((Nat.add_le_add_left e _).trans_eq (card_sdiff_add_card_eq_card h)))

omit [Fintype I] in
theorem emptied {A B S : Finset I} (h : A ⊆ S) (a : A.Nonempty) :
    ¬A ⊆ ToggleLaw.change (A ∪ B) S := by
  obtain ⟨j,hj⟩ := a
  intro g
  exact (here _ _ (mem_union_left B hj)).mp (g hj) (h hj)

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

end

section

/-!
## Refreshing an arbitrary region with independent physical noise

Use a second draw on the same physical sites. Exchange the
coordinates inside the specified region, an involution
preserving the product weight pointwise.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

open ToggleLaw
open scoped symmDiff

variable {I : Type} [DecidableEq I] [Fintype I] {p : ℝ}

def blend (C S R : Finset I) := (S \ C) ∪ (R ∩ C)

omit [Fintype I] in
theorem inside (C S R : Finset I) {j : I} (h : j ∈ C) :
    j ∈ blend C S R ↔ j ∈ R := by simp [blend,h]

omit [Fintype I] in
theorem outside (C S R : Finset I) {j : I} (h : j ∉ C) :
    j ∈ blend C S R ↔ j ∈ S := by simp [blend,h]

omit [Fintype I] in
theorem recover (C S R : Finset I) : blend C (blend C S R) (blend C R S) = S := by
  ext j
  by_cases h : j ∈ C
  · rw [inside _ _ _ h,inside _ _ _ h]
  rw [outside _ _ _ h,outside _ _ _ h]

def exchange (C : Finset I) : Equiv.Perm (Finset I × Finset I) :=
  have h : Function.Involutive (fun z : Finset I × Finset I =>
      (blend C z.1 z.2, blend C z.2 z.1)) :=
    fun z => Prod.ext (recover C z.1 z.2) (recover C z.2 z.1)
  ⟨fun z => (blend C z.1 z.2, blend C z.2 z.1),
    fun z => (blend C z.1 z.2, blend C z.2 z.1),h,h⟩

theorem exchange_weight (C S R : Finset I) (p : ℝ) :
    weight p (blend C S R) * weight p (blend C R S) = weight p S * weight p R := by
  simp only [weight, expand, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases h : j ∈ C
  · simp only [factor,inside _ _ _ h,mul_comm]
  simp only [factor,outside _ _ _ h]

noncomputable def average (C : Finset I) (p : ℝ) (f : Finset I → ℝ) (S : Finset I) :=
  ∑ R, weight p R * f (blend C S R)

theorem stationary (C : Finset I) (p : ℝ) (f : Finset I → ℝ) :
    ∑ S, weight p S * average C p f S = ∑ S, weight p S * f S := by
  let g := fun z : Finset I × Finset I => weight p z.1 * weight p z.2 * f z.1
  calc
    _ = ∑ z, g (exchange C z) := by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun S _ => ?_
      rw [average,mul_sum]
      refine sum_congr rfl fun R _ => ?_
      change _ = weight p (blend C S R) * weight p (blend C R S) * f (blend C S R)
      rw [exchange_weight,mul_assoc]
    _ = ∑ z, g z := Equiv.sum_comp (exchange C) g
    _ = _ := by
      simp only [Fintype.sum_prod_type,g,← sum_mul,← mul_sum,
        show ∑ R : Finset I, weight p R = 1 from sum_faultWeight _,mul_one]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

end

section

/-!
## A signed test loses twice the paired probability

For each trigger support the translated support is outside
the trigger set and is at least as probable. The two sets
therefore consume twice the trigger mass. A one-sided
inequality and its negative give the absolute bound.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

open ToggleLaw

variable {I : Type} [DecidableEq I] [Fintype I]
variable (p : ℝ) (C A : Finset I) (E : Finset I → Prop)

def Anti (f : Finset I → ℝ) := ∀ S, E S → f (ToggleLaw.change A S) = -f S

structure Pair : Prop where
  nonneg : ∀ S : Finset I, 0 ≤ weight p S
  outside : ∀ S, E S → ¬E (ToggleLaw.change A S)
  raises : ∀ S, E S → weight p S ≤ weight p (ToggleLaw.change A S)

variable {p A E} {b : ℝ} {f : Finset I → ℝ}

theorem upper (h : Pair p A E) (a : Anti A E f) (le : ∀ S, f S ≤ b) :
    ∑ S, weight p S * f S ≤ (1 - 2 * Odds.chance p E) * b := by
  classical
  let U := univ.filter E
  let g (S : Finset I) := weight p S * (b - f S)
  have sep : Disjoint U (U.image (ToggleLaw.change A)) := by
    apply disjoint_left.mpr
    intro S hs z
    obtain ⟨R,hr,rfl⟩ := mem_image.mp z
    exact h.outside _ (mem_filter.mp hr).2 (mem_filter.mp hs).2
  have e : 2 * Odds.chance p E * b ≤ ∑ S, g S := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg
      (subset_univ (U ∪ U.image (ToggleLaw.change A))) (fun R _ _ =>
        mul_nonneg (h.nonneg R) (sub_nonneg.mpr (le R))))
    rw [sum_union sep,sum_image (ToggleLaw.change A).injective.injOn,← sum_add_distrib,
      Odds.chance,mul_sum,sum_mul]
    refine sum_le_sum fun S hS => ?_
    have u := mul_le_mul_of_nonneg_right (h.raises S (mem_filter.mp hS).2)
      (sub_nonneg.mpr (le (ToggleLaw.change A S)))
    unfold g
    refine le_trans ?_ (add_le_add le_rfl u)
    rw [a _ (mem_filter.mp hS).2]
    exact le_of_eq (by ring)
  have total : ∑ S, g S = b - ∑ S, weight p S * f S := by
    simp only [g,mul_sub,sum_sub_distrib,← sum_mul,
      show ∑ S : Finset I, weight p S = 1 from sum_faultWeight _,one_mul]
  rw [total] at e
  linarith only [e]

theorem paired (h : Pair p A E) (a : Anti A E f) (le : ∀ S, |f S| ≤ b) :
    |∑ S, weight p S * f S| ≤ (1 - 2 * Odds.chance p E) * b := by
  have na : Anti A E (fun S => -f S) := fun S hS => congrArg Neg.neg (a S hS)
  have d := upper h na fun S => (neg_le_abs _).trans (le S)
  simp only [mul_neg,sum_neg_distrib] at d
  exact abs_le.mpr ⟨neg_le.mp d,upper h a fun S => (le_abs_self _).trans (le S)⟩

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

end

section

/-!
## Locality of the witness, with a global decoder response

Only the trigger and the change of support must be local to
the specified region. The test may depend on every location.
Refreshing one region preserves the sign relation at all
disjoint regions.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

open ToggleLaw

variable {I : Type} [DecidableEq I] [Fintype I]
variable (p : ℝ) (C A : Finset I) (E : Finset I → Prop)

structure Confined : Prop where
  subset : A ⊆ C
  stable : ∀ S R : Finset I, (∀ i ∈ C, i ∈ S ↔ i ∈ R) → (E S ↔ E R)

variable {A C E} {D : Finset I} {f : Finset I → ℝ}

omit [Fintype I] in
theorem insert_toggle (s : A ⊆ C) (S R : Finset I) :
    blend C S (ToggleLaw.change A R) = ToggleLaw.change A (blend C S R) := by
  ext j
  by_cases h : j ∈ C
  · rw [inside _ _ _ h]
    by_cases a : j ∈ A
    · rw [here _ _ a,here _ _ a,inside _ _ _ h]
    rw [away _ _ a,away _ _ a,inside _ _ _ h]
  rw [outside _ _ _ h,away _ _ (show j ∉ A from fun a => h (s a)),outside _ _ _ h]

omit [Fintype I] in
theorem commute (s : Disjoint A D) (S R : Finset I) :
    blend D (ToggleLaw.change A S) R = ToggleLaw.change A (blend D S R) := by
  ext j
  by_cases h : j ∈ D
  · rw [inside _ _ _ h,away _ _ (disjoint_right.mp s h),inside _ _ _ h]
  rw [outside _ _ _ h]
  by_cases a : j ∈ A
  · rw [here _ _ a,here _ _ a,outside _ _ _ h]
  rw [away _ _ a,away _ _ a,outside _ _ _ h]

theorem inherited (u : Confined C A E) (d : Disjoint C D) (a : Anti A E f) :
    Anti A E (average D p f) := by
  intro S hs
  rw [average,average,← sum_neg_distrib]
  refine sum_congr rfl fun R _ => ?_
  have z := (u.stable _ S (fun i hi => outside D S R (disjoint_left.mp d hi))).mpr hs
  rw [commute (Disjoint.mono_left u.subset d),a _ z,mul_neg]

theorem contraction {p b : ℝ} (h : Pair p A E) (u : Confined C A E)
    (a : Anti A E f) (le : ∀ S, |f S| ≤ b) (S : Finset I) :
    |average C p f S| ≤ (1 - 2 * Odds.chance p E) * b := by
  refine paired (f := fun R => f (blend C S R)) h ?_ fun _ => le _
  intro R hr
  have z := (u.stable _ R (fun i hi => inside C S R hi)).mpr hr
  dsimp only
  rw [insert_toggle u.subset, a _ z]

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

end

section

/-!
## Product bound for many disjoint opportunities

Repeatedly exchange a region with an independent copy. Each
exchange contracts the uniform bound on the signed test and
leaves all the other cancellation identities available.
-/

open Finset Matrix SurfaceComputation

namespace LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

open ToggleLaw

variable {I : Type} [DecidableEq I] [Fintype I] {p : ℝ}

theorem nonneg {A : Finset I} {E : Finset I → Prop} (h : Pair p A E) :
    0 ≤ 1 - 2 * Odds.chance p E := by
  have e := paired (b := 1) (f := fun _ => 0) h (fun _ _ => by simp) (fun _ => by simp)
  simpa using e

theorem many {U : Type} (hp : 0 ≤ p) (hu : p ≤ 1)
    (q : ℝ) (C A : U → Finset I) (E : U → Finset I → Prop) (L : Finset U)
    (separate : ∀ i ∈ L, ∀ j ∈ L, i ≠ j → Disjoint (C i) (C j))
    (isPair : ∀ i ∈ L, Pair p (A i) (E i))
    (confined : ∀ i ∈ L, Confined (C i) (A i) (E i))
    (chance : ∀ i ∈ L, Odds.chance p (E i) = q)
    (b : ℝ) (f : Finset I → ℝ) (bound : ∀ S, |f S| ≤ b)
    (anti : ∀ i ∈ L, Anti (A i) (E i) f) :
    |∑ S, weight p S * f S| ≤ (1 - 2 * q) ^ L.card * b := by
  classical
  induction L using Finset.induction_on generalizing b f with
  | empty =>
    rw [card_empty, pow_zero, one_mul]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ S : Finset I, weight p S * b := by
        refine sum_le_sum fun S _ => ?_
        have h : 0 ≤ weight p S := faultWeight_nonneg (fun _ => hp) (fun _ => hu) S
        rw [abs_mul, abs_of_nonneg h]
        exact mul_le_mul_of_nonneg_left (bound S) h
      _ = b := by rw [← sum_mul, show ∑ S : Finset I, weight p S = 1 from sum_faultWeight _,
        one_mul]
  | @insert i L hi ih =>
    have at_i : i ∈ insert i L := mem_insert_self _ _
    have up {j} (hj : j ∈ L) : j ∈ insert i L := mem_insert.mpr (Or.inr hj)
    rw [card_insert_of_notMem hi,pow_succ,mul_assoc,← stationary (C i)]
    refine ih (fun a ha z hz => separate a (up ha) z (up hz))
      (fun j hj => isPair j (up hj)) (fun j hj => confined j (up hj))
      (fun j hj => chance j (up hj)) _ _ ?_ ?_
    · rw [← chance i at_i]
      exact contraction (isPair i at_i) (confined i at_i) (anti i at_i) bound
    intro j hj
    exact inherited p (confined j (up hj))
      (separate j (up hj) i at_i fun e => hi (e ▸ hj)) (anti j (up hj))

end LatticeSurgery.Seam.Parallel.Initialization.Rolling.Lanes.Pairing

end
