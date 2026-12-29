/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailControl

/-!
# Motion of active pairs and all dormant partners

For each interval give independent signed phases on active pairs and
on individual dormant atoms. Remove the scalar phase that the latter
would accumulate in their fresh state. The resulting operator is a
full-space unitary. It still acts nontrivially on leaked partners.
-/

open Finset Matrix ConstantOverheadCSS PermutationCat

namespace AtomArray.Transport.Rail

noncomputable section

open Echo (turn rotation)
open Cat.Timeline (select)

variable {A B : Type}

/-- One integrated angle per pair, one per dormant atom. Entries of
`parked` for selected partners are immaterial. -/
structure Field (A B : Type) where
  paired : A → ℝ
  parked : B → ℝ

namespace Field

variable (e : A ↪ B) (f : Field A B)

def extra : A ⊕ B → ℝ := Sum.elim 0 (Function.extend e 0 f.parked)

def profile := angles e f.paired + f.extra e

theorem common (a : A) :
    f.profile e (.inl a) = f.paired a ∧ f.profile e (.inr (e a)) = f.paired a := by
  simp [profile, angles, extra, e.injective.extend_apply]

theorem spectator {b : B} (h : ¬ ∃ a, e a = b) : f.profile e (.inr b) = f.parked b := by
  simp [profile, angles, extra, Function.extend_apply' _ _ _ h]

variable [Fintype B]

def scalar : ℂ := ∏ j : B, turn (f.extra e (.inr j)) 1 1

theorem unimodular : star (f.scalar e) * f.scalar e = 1 := by
  rw [scalar, star_prod, ← prod_mul_distrib]
  refine prod_eq_one fun j _ => ?_
  rw [← Matrix.conjTranspose_apply (i := 1) (j := 1), Echo.turn_star]
  simp [turn, ← Complex.exp_add]

variable [Fintype A] [DecidableEq A] [DecidableEq B]

/-- The global phase convention is independent of all observed and
discarded outcomes and of the fault-path expansion. -/
def apply : Quantum.Op (A ⊕ B) := star (f.scalar e) • rotation (f.profile e)

theorem gram : (f.apply e)ᴴ * f.apply e = 1 := by
  rw [apply, Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul,
    Echo.rotation_unitary, smul_smul, mul_comm, unimodular, one_smul]

theorem preserves (Z : Finset (A ⊕ B)) : Keeps Z (f.apply e) := by
  intro N hn
  obtain ⟨H,hh,he⟩ := Keeps.rotation Z (f.profile e) hn
  exact ⟨H,hh,by rw [apply, Matrix.smul_mul, Matrix.mul_smul, he]⟩

theorem diagonal_commute (g : (A → F2) → ℂ) :
    Commute (f.apply e) (lift B (diagonal g)) := by
  rw [Commute, SemiconjBy, apply, lift_diagonal, Echo.rotation_diagonal,
    Matrix.smul_mul, Matrix.mul_smul, diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg (fun h => star (f.scalar e) • diagonal h) (funext fun _ => mul_comm _ _)

theorem on_word (x : A ⊕ B → F2) (h : ∀ b, x (.inr b) = 1) :
    (∏ w, turn (f.profile e w) (copyToPartners e x w) (copyToPartners e x w)) =
      f.scalar e := by
  have hs : (∏ w, turn (f.extra e w) (copyToPartners e x w) (copyToPartners e x w)) =
      f.scalar e := by
    rw [Fintype.prod_sum_type, prod_eq_one (s := (univ : Finset A)) ?_, one_mul]
    · refine prod_congr rfl fun j _ => ?_
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := hj
        simp [extra, e.injective.extend_apply, Echo.turn_zero]
      · rw [other e _ (fun i he => hj ⟨i,he.symm⟩), h]
    · intro i _
      simp [extra, Echo.turn_zero]
  have hv (a b : ℝ) (c : F2) : turn (a + b) c c = turn a c c * turn b c c := by
    rw [Echo.turn_add, turn, turn, diagonal_mul_diagonal]
    simp
  simp only [profile, Pi.add_apply, hv, prod_mul_distrib,
    neutral e f.paired (x := x) (fun i => h _), hs, one_mul]

theorem fixed :
    f.apply e * (encode e * (select A (1 : B → F2))ᴴ) =
      encode e * (select A (1 : B → F2))ᴴ := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  funext w
  obtain ⟨x,rfl⟩ := (involutive e).surjective w
  rw [apply, Matrix.smul_mulVec, Pi.smul_apply, Echo.rotation_diagonal, mulVec_diagonal,
    encode_apply, involutive]
  by_cases h : ∀ b, x (.inr b) = 1
  · rw [f.on_word e x h, smul_eq_mul, ← mul_assoc, f.unimodular e, one_mul]
  · have hx : ∀ d, Sum.elim d (1 : B → F2) ≠ x :=
      fun _ he => h fun b => (congrFun he (.inr b)).symm
    simp [mulVec, dotProduct, select, hx]

end Field

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  (e : A ↪ B) (l : List (Field A B))

def journey := l.map (fun f => f.apply e)

theorem clean_journey : Clean (journey e l) := by
  intro g hg
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  exact f.gram e

theorem preserves_journey (Z : Finset (A ⊕ B)) : Preserves Z (journey e l) := by
  intro g hg
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  exact f.preserves e Z

theorem commute_journey (g : (A → F2) → ℂ) :
    Commute (total (journey e l)) (lift B (diagonal g)) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons f l ih =>
    rw [show total (journey e (f :: l)) = total (journey e l) * f.apply e by
      simp [total, journey]]
    exact ih.mul_left (f.diagonal_commute e g)

theorem fixed_journey :
    total (journey e l) * (encode e * (select A (1 : B → F2))ᴴ) =
      encode e * (select A (1 : B → F2))ᴴ := by
  induction l with
  | nil => simp [total,journey]
  | cons f l ih =>
    rw [show total (journey e (f :: l)) = total (journey e l) * f.apply e by
      simp [total, journey], Matrix.mul_assoc, f.fixed e, ih]

theorem carries_visit (r : List (Field A B)) (g : (A → F2) → ℂ) :
    encode e * total (journey e r) * lift B (diagonal g) * total (journey e l) *
      encode e * (select A (1 : B → F2))ᴴ = (select A (1 : B → F2))ᴴ * diagonal g := by
  simp only [Matrix.mul_assoc]
  rw [fixed_journey, ← Matrix.mul_assoc (total _), (commute_journey e r g).eq,
    Matrix.mul_assoc (lift B _), fixed_journey, ← Matrix.mul_assoc,
    ← (commute_encode e g).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (encode e), twice,
    Matrix.one_mul, select_lift]

end

end AtomArray.Transport.Rail
