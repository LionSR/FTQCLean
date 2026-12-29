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

/-- A list of local CNOT matchings and the fields it rejects. The
locality condition holds on the entire space, including leakage. -/
structure Shield (A B Φ : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] where
  tracks : List (A ↪ B)
  word : B → F2
  phase : Φ → Quantum.Op (A ⊕ B)
  gram : ∀ f, (phase f)ᴴ * phase f = 1
  preserves : ∀ f Z, Keeps Z (phase f)
  diagonal_commute : ∀ f g, Commute (phase f) (lift B (diagonal g))
  twice : total (tracks.map fun a => encode a) * total (tracks.map fun a => encode a) = 1
  fixed : ∀ f, phase f * (total (tracks.map fun a => encode a) * (select A word)ᴴ) =
    total (tracks.map fun a => encode a) * (select A word)ᴴ

def Field.shield (e : A ↪ B) : Shield A B (Field A B) where
  tracks := [e]
  word := 1
  phase f := f.apply e
  gram f := f.gram e
  preserves f := f.preserves e
  diagonal_commute f := f.diagonal_commute e
  twice := by simpa [total] using twice e
  fixed f := by simpa [total] using f.fixed e

variable {Φ : Type} (G : Shield A B Φ) (l : List Φ)

abbrev Shield.gate := total (G.tracks.map fun a => encode a)

theorem Shield.commutes (g : (A → F2) → ℂ) :
    Commute G.gate (lift B (diagonal g)) := by
  unfold gate
  generalize G.tracks = a
  induction a with
  | nil => exact Commute.one_left _
  | cons e a ih =>
    rw [show total ((e :: a).map fun a => encode a) = total (a.map fun a => encode a) * encode e by
      simp [total]]
    exact ih.mul_left (commute_encode _ _).symm

def journey := l.map (fun f => G.phase f)

theorem clean_journey : Clean (journey G l) := by
  intro g hg
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  exact G.gram f

theorem preserves_journey (Z : Finset (A ⊕ B)) : Preserves Z (journey G l) := by
  intro g hg
  obtain ⟨f,_,rfl⟩ := List.mem_map.mp hg
  exact G.preserves f Z

theorem commute_journey (g : (A → F2) → ℂ) :
    Commute (total (journey G l)) (lift B (diagonal g)) := by
  induction l with
  | nil => exact Commute.one_left _
  | cons f l ih =>
    rw [show total (journey G (f :: l)) = total (journey G l) * G.phase f by
      simp [total, journey]]
    exact ih.mul_left (G.diagonal_commute f g)

theorem fixed_journey :
    total (journey G l) * (G.gate * (select A G.word)ᴴ) =
      G.gate * (select A G.word)ᴴ := by
  induction l with
  | nil => simp [total,journey]
  | cons f l ih =>
    rw [show total (journey G (f :: l)) = total (journey G l) * G.phase f by
      simp [total, journey], Matrix.mul_assoc, G.fixed f, ih]

theorem carries_visit (r : List Φ) (g : (A → F2) → ℂ) :
    G.gate * total (journey G r) * lift B (diagonal g) * total (journey G l) *
      G.gate * (select A G.word)ᴴ = (select A G.word)ᴴ * diagonal g := by
  simp only [Matrix.mul_assoc]
  rw [fixed_journey, ← Matrix.mul_assoc (total (journey G r)),
    (commute_journey G r g).eq,
    Matrix.mul_assoc (lift B _), fixed_journey, ← Matrix.mul_assoc,
    (G.commutes g).eq, Matrix.mul_assoc, ← Matrix.mul_assoc G.gate,
    show G.gate * G.gate = 1 from G.twice,
    Matrix.one_mul, select_lift]

end

end AtomArray.Transport.Rail
