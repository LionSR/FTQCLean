/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Echo
import FTQCLean.Machine.Transport.Array.ReturnChannel

/-!
# A fresh partner for a long diagonal gate

Use one additional qubit in state |1⟩ per wire during a visit. Encode
with a matching of CNOTs, act diagonally on the first rails, then
decode. Arbitrary collective rotations on each pair before and after
the gate need not agree. The rotation is the identity only on the
constant-excitation subspace. Perturbations are allowed to leave it.

See Ouyang, https://arxiv.org/abs/2010.00538, and Lai, Liou and Ouyang,
https://arxiv.org/abs/2507.10395, for dual-rail codes and syndrome
extraction under collective coherent noise.
-/

open Finset Matrix Equiv ConstantOverheadCSS
open scoped Kronecker

namespace AtomArray.Transport.Rail

noncomputable section

open Cat (pairs pairs_apply pairs_matching)
open Echo (turn rotation)

variable {A B : Type} [Fintype A] (e : A ↪ B)

local notation "H" => Matrix (A ⊕ B → F2) (A ⊕ B → F2) ℂ

/-- Pair each primary with its designated fresh secondary wire. -/
def links : List ((A ⊕ B) × (A ⊕ B)) := pairs Sum.inl (Sum.inr ∘ e)

theorem matching :
    ((links e).flatMap fun p => [p.1, p.2]).Nodup :=
  pairs_matching Sum.inl_injective (Sum.inr_injective.comp e.injective) (by simp)

variable [DecidableEq A] [DecidableEq B]

def copyToPartners (x : A ⊕ B → F2) := (links e).foldr cxMap x

@[simp] theorem primary (x : A ⊕ B → F2) (i : A) :
    copyToPartners e x (.inl i) = x (.inl i) := by
  rw [copyToPartners, links, pairs_apply _ _ (by simp)]
  simp

@[simp] theorem partner (x : A ⊕ B → F2) (i : A) :
    copyToPartners e x (.inr (e i)) = x (.inr (e i)) + x (.inl i) := by
  rw [copyToPartners, links, pairs_apply _ _ (by simp)]
  simp

theorem other (x : A ⊕ B → F2) {j : B} (hj : ∀ i, j ≠ e i) :
    copyToPartners e x (.inr j) = x (.inr j) := by
  rw [copyToPartners, links, pairs_apply _ _ (by simp)]
  simp [hj]

theorem involutive : Function.Involutive (copyToPartners e) := by
  intro x
  funext w
  cases w with
  | inl => simp
  | inr j =>
    by_cases hj : ∃ i, j = e i
    · obtain ⟨i,rfl⟩ := hj
      simp [add_assoc, F2.add_self]
    · push Not at hj
      rw [other _ _ hj, other _ _ hj]

variable [Fintype B]

def encode : H := zeroOp (controlled (links e))

theorem encode_apply (v : (A ⊕ B → F2) → ℂ) (x : A ⊕ B → F2) :
    (encode e *ᵥ v) x = v (copyToPartners e x) := zeroOp_controlled (matching e) v x

theorem twice : encode e * encode e = 1 := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, one_mulVec]
  funext x
  rw [encode_apply, encode_apply, involutive]

theorem encode_star : (encode e)ᴴ = encode e := by
  have he : (encode e)ᴴ * encode e = 1 :=
    Cat.Amplitude.gram_zeroOp _ (numMeas_controlled _)
  exact (Matrix.mul_one _).symm.trans (by rw [← twice e, ← Matrix.mul_assoc, he, Matrix.one_mul])

/-- Project onto fresh partners. All other wires are unrestricted. -/
def ready : H := diagonal fun x => if ∀ i, x (.inr (e i)) = 1 then 1 else 0

/-- A possibly different integrated phase for every pair. -/
def angles (θ : A → ℝ) : A ⊕ B → ℝ := Sum.elim θ (Function.extend e θ 0)

def drift (θ : A → ℝ) : H := rotation (angles e θ)

theorem drift_add (θ φ : A → ℝ) : drift e (θ + φ) = drift e θ * drift e φ := by
  rw [drift, drift, drift, ← Echo.rotation_add]
  congr 1
  funext w
  rcases w with i | j
  · rfl
  · by_cases hj : ∃ i, e i = j
    · obtain ⟨i,rfl⟩ := hj
      simp [angles, e.injective.extend_apply]
    · simp [angles, Function.extend_apply' _ _ _ hj]

private theorem opposite (t : ℝ) (b : F2) :
    turn t b b * turn t (1 + b) (1 + b) = 1 := by
  rcases F2.eq_zero_or_eq_one b with h | h <;>
    simp [h, turn, F2.add_self, ← Complex.exp_add]

theorem neutral (θ : A → ℝ) {x : A ⊕ B → F2} (hx : ∀ i, x (.inr (e i)) = 1) :
    (∏ w, turn (angles e θ w) (copyToPartners e x w) (copyToPartners e x w)) = 1 := by
  rw [Fintype.prod_sum_type]
  have he : (∏ j : B, turn (angles e θ (.inr j)) (copyToPartners e x (.inr j))
      (copyToPartners e x (.inr j))) =
      ∏ i, turn (θ i) (1 + x (.inl i)) (1 + x (.inl i)) := by
    rw [← prod_subset (subset_univ (univ.map e)) ?_, Finset.prod_map]
    · simp [angles, e.injective.extend_apply, hx]
    · intro j _ hj
      have h : ¬ ∃ i, e i = j := by simpa using hj
      simp [angles, Function.extend_apply' _ _ _ h, Echo.turn_zero]
  rw [he, ← Finset.prod_mul_distrib]
  exact prod_eq_one fun i _ => by simpa [angles] using opposite (θ i) (x (.inl i))

/-- No hypothesis on the magnitude or sign of the motion-induced phase. -/
theorem fixed (θ : A → ℝ) : drift e θ * (encode e * ready e) = encode e * ready e := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  funext x
  obtain ⟨y,rfl⟩ := (involutive e).surjective x
  rw [drift, Echo.rotation_diagonal, mulVec_diagonal, encode_apply, involutive,
    ready, mulVec_diagonal]
  by_cases h : ∀ i, y (.inr (e i)) = 1
  · rw [neutral e θ h, one_mul]
  · rw [ite_eq_right h, zero_mul, mul_zero]

/-- Real enlarged support of an interaction on one primary cell. -/
def includePartners (S : Finset A) := S.disjSum (S.map e)

theorem closed (S : Finset A) :
    Cat.Contacts.Closed (includePartners e S) (controlled (links e)) := by
  apply Cat.Contacts.closed_controlled
  intro g hg
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hg
  simp [includePartners]

theorem supports {N : H} {S : Finset A} (hn : N.IsSupportedOn (includePartners e S)) :
    (encode e * N * encode e).IsSupportedOn (includePartners e S) := by
  obtain ⟨M,hm,he⟩ := Cat.Spectators.pull (closed e S) hn
  change N * encode e = encode e * M at he
  rw [Matrix.mul_assoc, he, ← Matrix.mul_assoc, twice, Matrix.one_mul]
  exact hm

/-- Embed a primary gate without changing the secondary register. -/
def lift (B : Type) [Fintype B] [DecidableEq B] (G : Matrix (A → F2) (A → F2) ℂ) :
    Matrix (A ⊕ B → F2) (A ⊕ B → F2) ℂ :=
  (G ⊗ₖ (1 : Matrix (B → F2) (B → F2) ℂ)).submatrix
    (sumArrowEquivProdArrow A B F2) (sumArrowEquivProdArrow A B F2)

omit [DecidableEq A] in
theorem lift_diagonal (g : (A → F2) → ℂ) :
    lift B (diagonal g) = diagonal (fun x => g (x ∘ Sum.inl)) := by
  ext x y
  change diagonal g (x ∘ Sum.inl) (y ∘ Sum.inl) *
    (1 : Matrix (B → F2) (B → F2) ℂ) (x ∘ Sum.inr) (y ∘ Sum.inr) = _
  by_cases he : x = y
  · subst y
    simp
  · rw [diagonal_apply_ne _ he, diagonal_apply, Matrix.one_apply]
    split_ifs with h₁ h₂
    · exact (he ((sumArrowEquivProdArrow A B F2).injective (Prod.ext h₁ h₂))).elim
    all_goals simp

theorem commute_encode (g : (A → F2) → ℂ) :
    Commute (lift B (diagonal g)) (encode e) := by
  rw [Commute, SemiconjBy, lift_diagonal]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  funext x
  have he : copyToPartners e x ∘ Sum.inl = x ∘ Sum.inl := funext fun i => primary e x i
  rw [mulVec_diagonal, encode_apply, encode_apply, mulVec_diagonal, he]

theorem commute_drift (g : (A → F2) → ℂ) (θ : A → ℝ) :
    Commute (lift B (diagonal g)) (drift e θ) := by
  rw [Commute, SemiconjBy, lift_diagonal, drift, Echo.rotation_diagonal,
    diagonal_mul_diagonal, diagonal_mul_diagonal]
  exact congrArg diagonal (funext fun _ => mul_comm _ _)

/-- Protected visit in the absence of residual errors. The two
independent phase fields can vary arbitrarily between visits. -/
theorem visit (g : (A → F2) → ℂ) (θ φ : A → ℝ) :
    encode e * drift e φ * lift B (diagonal g) * drift e θ * encode e * ready e =
      lift B (diagonal g) * ready e := by
  simp only [Matrix.mul_assoc]
  rw [fixed, ← Matrix.mul_assoc (drift e φ), ← (commute_drift e g φ).eq,
    Matrix.mul_assoc (lift B (diagonal g)), fixed, ← Matrix.mul_assoc,
    ← (commute_encode e g).eq, Matrix.mul_assoc, ← Matrix.mul_assoc (encode e),
    twice, Matrix.one_mul]

/-- Restrict a primary operator to the block between two fixed
secondary words. -/
theorem select_lift (G : Matrix (A → F2) (A → F2) ℂ) (y : B → F2) :
    lift B G * (Cat.Timeline.select A y)ᴴ = (Cat.Timeline.select A y)ᴴ * G := by
  ext x d
  obtain ⟨⟨x,y'⟩,rfl⟩ := (sumArrowEquivProdArrow A B F2).symm.surjective x
  change (lift B G * (Cat.Timeline.select A y)ᴴ) (Sum.elim x y') d = _
  have he (u v : A → F2) (j k : B → F2) :
      (Sum.elim u j = Sum.elim v k) ↔ u = v ∧ j = k := by
    exact ((sumArrowEquivProdArrow A B F2).symm.injective.eq_iff
      (a := (u,j)) (b := (v,k))).trans (by simp)
  have hx : lift B G (Sum.elim x y') (Sum.elim d y) = G x d * if y' = y then 1 else 0 :=
    congrArg (G x d * ·) Matrix.one_apply
  change _ = ((Cat.Timeline.select A y)ᴴ * G) (Sum.elim x y') d
  by_cases h : y' = y
  · subst y'
    simp [Matrix.mul_apply, Cat.Timeline.select, ite_mul, mul_ite, he, hx]
  · simp [Matrix.mul_apply, Cat.Timeline.select, mul_ite, he, hx, h, Ne.symm h]

theorem fresh : ready e * (Cat.Timeline.select A (1 : B → F2))ᴴ =
    (Cat.Timeline.select A (1 : B → F2))ᴴ := by
  ext x d
  rw [ready, diagonal_mul]
  by_cases h : Sum.elim d (1 : B → F2) = x
  · subst x
    simp
  · simp [Cat.Timeline.select, h]

theorem encoded_gate (g : (A → F2) → ℂ) (θ φ : A → ℝ) :
    encode e * drift e φ * lift B (diagonal g) * drift e θ * encode e *
        (Cat.Timeline.select A (1 : B → F2))ᴴ =
      (Cat.Timeline.select A (1 : B → F2))ᴴ * diagonal g := by
  rw [← select_lift, ← fresh e, ← Matrix.mul_assoc, visit, Matrix.mul_assoc, fresh]

end

end AtomArray.Transport.Rail
