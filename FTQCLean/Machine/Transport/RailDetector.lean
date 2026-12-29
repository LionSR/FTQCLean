/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailControl

/-!
# Read the primary rails at the detector

The detector record is obtained at the turnaround. Uncompute the
encoding only on the way back and trace out the partners and the
measured atoms only after the last noisy operation. In a proof of
support we can insert a *coherent* resolution of the identity on the
partner wires. In a proof of the total mass we retain all these wires.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat AmplitudeMasks
  PauliFrame.ECCircuit
open PermutationCat.Quantum (MassBound)
open PersistentEnv (Joint envBlock envBlock_mul envBlock_kronecker_one_mul)
open scoped Kronecker MatrixOrder ComplexOrder

namespace AtomArray.Transport.Rail

noncomputable section

open Cat.Timeline

variable {A B E Q U I : Type}
  [Fintype A] [Fintype B] [Fintype Q] [Fintype U] [Fintype E]
  [DecidableEq A] [DecidableEq B] [DecidableEq Q] [DecidableEq U] [DecidableEq E]

section Projection

def flag (Q : Type) (y : U → F2) (x : Q ⊕ U → F2) : ℂ :=
  if x ∘ Sum.inr = y then 1 else 0

omit [DecidableEq U] in
theorem read_diagonal (y : U → F2) :
    (select Q y)ᴴ * select Q y = diagonal (flag Q y) := by
  classical
  rw [select_projector]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  funext x
  rw [readoutLayer_mulVec, mulVec_diagonal]
  simp [auxiliary, flag, funext_iff]

/-- The partners are untouched at the detector. -/
def detector (Q B : Type) [Fintype Q] [Fintype B] [DecidableEq Q] [DecidableEq B]
    (y : U → F2) : Quantum.Op ((Q ⊕ U) ⊕ B) :=
  lift B ((select Q y)ᴴ * select Q y)

omit [DecidableEq U] in
theorem detector_diagonal (y : U → F2) :
    detector Q B y = diagonal (fun x => flag Q y (x ∘ Sum.inl)) := by
  classical
  rw [detector, read_diagonal, lift_diagonal]

theorem reading (y : U → F2) :
    detector Q B y =
      (readoutLayer ((auxiliary Q U).map (Sum.inl : Q ⊕ U → (Q ⊕ U) ⊕ B))).branchOp
        (bits _ (Sum.elim (Sum.elim 0 y) 0)) := by
  rw [detector_diagonal]
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply]
  funext x
  rw [readoutLayer_mulVec, mulVec_diagonal]
  simp [auxiliary, flag, funext_iff]

private theorem complete_diag {X Y : Type} [Fintype Y]
    (f : X → Y) [DecidableEq X] [DecidableEq Y] :
    (∑ y, diagonal (fun x => if f x = y then (1 : ℂ) else 0)) = 1 := by
  ext x z
  by_cases h : x = z
  · subst z
    simp [Matrix.sum_apply]
  · simp [Matrix.sum_apply, h, diagonal_apply_ne]

omit [Fintype E] in
private theorem with_bath {X Y : Type} [Fintype Y] [DecidableEq X]
    (M : Y → Matrix X X ℂ) (h : ∑ y, M y = 1) :
    (∑ y, M y ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
  rw [← one_kronecker_one]
  conv => rhs; lhs; rw [← h]
  ext
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem detector_complete :
    (∑ y : U → F2, (detector Q B y ⊗ₖ (1 : Matrix E E ℂ))ᴴ *
      (detector Q B y ⊗ₖ 1)) = 1 := by
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, Matrix.mul_one]
  apply with_bath
  have he (y : U → F2) : (detector Q B y)ᴴ * detector Q B y = detector Q B y := by
    rw [detector_diagonal, diagonal_conjTranspose, diagonal_mul_diagonal]
    congr 1
    funext x
    simp [flag]
  simp_rw [he, detector_diagonal]
  exact complete_diag (fun x : (Q ⊕ U) ⊕ B → F2 => x ∘ Sum.inl ∘ Sum.inr)

theorem detector_mass (v : ((Q ⊕ U) ⊕ B → F2) × E → ℂ) :
    mass (fun y : U → F2 => (detector Q B y ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v) =
      star v ⬝ᵥ v := by
  simp only [mass, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, ← dotProduct_sum,
    ← sum_mulVec, detector_complete, one_mulVec]

theorem select_complete :
    (∑ y : B → F2, ((select A y)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) *
      (select A y ⊗ₖ (1 : Matrix E E ℂ))) = 1 := by
  simp only [← mul_kronecker_mul, Matrix.mul_one, read_diagonal]
  exact with_bath _ (complete_diag (fun x : A ⊕ B → F2 => x ∘ Sum.inr))

theorem tailBlock_mul (R L : Joint (A ⊕ B) E) (x z : B → F2) :
    tailBlock (R * L) x z = ∑ w, tailBlock R w z * tailBlock L x w := by
  simp only [tailBlock, Matrix.mul_assoc]
  rw [← Matrix.mul_sum, ← Matrix.mul_sum]
  congr 2
  conv =>
    lhs
    rw [← Matrix.one_mul (L * _), ← select_complete (B := B) (A := A), Matrix.sum_mul]
  simp only [Matrix.mul_assoc]

theorem tailBlock_lift (R : Joint (A ⊕ B) E) (G : Quantum.Op A) (x z : B → F2) :
    tailBlock (R * (lift B G ⊗ₖ 1)) x z = tailBlock R x z * (G ⊗ₖ 1) := by
  simp only [tailBlock, Matrix.mul_assoc, ← mul_kronecker_mul, select_lift]

end Projection

section Return

/-- Actual detector word, discarded partner word, discarded
computational state of the measured atoms at home. -/
abbrev Reading (U B : Type) := (U → F2) × (B → F2) × (U → F2)

variable (F : Joint ((Q ⊕ U) ⊕ B) E) (R : (U → F2) → Joint ((Q ⊕ U) ⊕ B) E)

variable (fresh : B → F2)

def resolve (x : Reading U B) : Matrix ((Q → F2) × E) ((Q ⊕ U → F2) × E) ℂ :=
  (select Q x.2.2 ⊗ₖ 1) * tailBlock (R x.1 * (detector Q B x.1 ⊗ₖ 1) * F) fresh x.2.1

theorem resolve_bound {p : Prop} (hf : Fᴴ * F ≤ 1) (hf' : p → Fᴴ * F = 1)
    (hr : ∀ y, (R y)ᴴ * R y ≤ 1) (hr' : ∀ y, p → (R y)ᴴ * R y = 1)
    (v : (Q ⊕ U → F2) × E → ℂ) :
    MassBound p (mass fun x => resolve F R fresh x *ᵥ v) (star v ⬝ᵥ v) := by
  rw [mass, Fintype.sum_prod_type]
  simp only [Fintype.sum_prod_type, resolve, tailBlock, ← mulVec_mulVec]
  have hs := @select_mass
  unfold mass at hs
  simp_rw [hs]
  refine (MassBound.sum fun y => MassBound.gram (hr y) (hr' y) _).trans ?_
  rw [← mass, detector_mass]
  refine (MassBound.gram hf hf' _).trans (MassBound.of_eq ?_)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_conjTranspose, conjTranspose_one, ← mul_kronecker_mul, select_iso,
    Matrix.one_mul, one_kronecker_one, one_mulVec]

def finish (x : Reading U B) : Joint Q E :=
  resolve F R fresh x * Cat.Bath.prepare Q 1

/-- Insert a virtual resolution at the end of the ideal return.
No extra measurement occurs in the device. -/
theorem resolve_split (x : Reading U B) :
    finish F R fresh x = ∑ w, returning (tailBlock F fresh w) (tailBlock (R x.1) w x.2.1)
      (x.1, x.2.2) := by
  rw [finish, resolve, tailBlock_mul]
  simp only [detector, tailBlock_lift, Matrix.mul_sum, Matrix.sum_mul]
  refine sum_congr rfl fun w _ => ?_
  rw [show ((select Q x.1)ᴴ * select Q x.1) ⊗ₖ (1 : Matrix E E ℂ) =
      ((select Q x.1)ᴴ ⊗ₖ (1 : Matrix E E ℂ)) * (select Q x.1 ⊗ₖ (1 : Matrix E E ℂ))
    by rw [← mul_kronecker_mul, Matrix.one_mul]]
  simp only [returning, tailBlock, shot, PersistentEnv.sandwich, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_assoc]

/-- Place the fault-free return control before the measurement in a
support calculation. The returned perturbation is on the full register. -/
theorem extract (G : Quantum.Op ((Q ⊕ U) ⊕ B)) (hg : Gᴴ * G = 1)
    (hc : ∀ y, Commute G (detector Q B y)) (x : Reading U B) :
    finish F R fresh x =
      finish ((G ⊗ₖ 1) * F) (fun y => R y * (Gᴴ ⊗ₖ 1)) fresh x := by
  have he : Gᴴ * detector Q B x.1 * G = detector Q B x.1 := by
    rw [Matrix.mul_assoc, ← (hc x.1).eq, ← Matrix.mul_assoc, hg, Matrix.one_mul]
  have hh : R x.1 * (Gᴴ ⊗ₖ 1) * (detector Q B x.1 ⊗ₖ 1) * ((G ⊗ₖ 1) * F) =
      R x.1 * (detector Q B x.1 ⊗ₖ 1) * F := by
    simp only [← Matrix.mul_assoc]
    rw [Matrix.mul_assoc (R x.1), ← mul_kronecker_mul, Matrix.mul_assoc (R x.1),
      ← mul_kronecker_mul, he, Matrix.one_mul, Matrix.one_mul]
  rw [finish, finish, resolve, resolve, hh]

def beforeLM (x : Reading U B) (N : Joint ((Q ⊕ U) ⊕ B) E) :
    Joint ((Q ⊕ U) ⊕ B) E →ₗ[ℂ] Joint Q E where
  toFun H := finish H (fun _ => N) fresh x
  map_add' H G := by simp only [finish, resolve, tailBlock, Matrix.mul_add, Matrix.add_mul]
  map_smul' r H := by
    simp only [finish, resolve, tailBlock, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

def afterLM (x : Reading U B) : Joint ((Q ⊕ U) ⊕ B) E →ₗ[ℂ] Joint Q E where
  toFun N := finish F (fun _ => N) fresh x
  map_add' H G := by simp only [finish, resolve, tailBlock, Matrix.mul_add, Matrix.add_mul]
  map_smul' r H := by
    simp only [finish, resolve, tailBlock, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

end Return

section Support

variable {L M : List (Quantum.Op (A ⊕ B))} {P : Joint (A ⊕ B) E}
  {S : Finset A} {T : Finset B}

theorem residual_support (h : FollowedBy (S.disjSum T) M P)
    (hc : Clean M) (w z : B → F2) (i j : E) :
    (envBlock (tailBlock (P * ((total M)ᴴ ⊗ₖ 1)) w z) i j).IsSupportedOn S := by
  obtain ⟨H, hh, he⟩ := h i j
  rw [tailBlock_entry, Cat.Bath.envBlock_right, he, Matrix.mul_assoc H,
    mul_eq_one_comm.mp hc.gram, Matrix.mul_one]
  exact select_support (hh.mono (disjSum_mono (Subset.refl _) (subset_univ _))) _ _

theorem outgoing_support (h : FollowedBy (S.disjSum T) L P)
    (hc : Preserves (S.disjSum T) M) :
    FollowedBy (S.disjSum T) (L ++ M) ((total M ⊗ₖ 1) * P) := by
  intro i j
  obtain ⟨H, hh, he⟩ := h i j
  have hk : Keeps (S.disjSum T) (total M) := by
    rw [total_get]
    exact Keeps.all fun t => hc _ (List.get_mem M t)
  obtain ⟨N, hn, hn'⟩ := hk hh
  refine ⟨N, hn, ?_⟩
  rw [envBlock_kronecker_one_mul, he, ← Matrix.mul_assoc (total M),
    hn', Matrix.mul_assoc N, total_append]

end Support

section Accepted

open Cat.Cells (damaged)

variable {J K V : Type} [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq V] {r : ℕ}
  {A : Matrix J Q F2} {Z : Matrix K Q F2} {p : Fin r → Perm V}
  {a : Syndrome.Ports A V} {b : Syndrome.Ports Z V} {c : Quantum.Round J K Q V r}
  {M : List (Quantum.Op ((Q ⊕ U) ⊕ B))}
  {S : Finset (Q ⊕ U)} {T : Finset B}

/-- The support test for the last interval with an intervening
measurement. `x.1` is the only word that matters to the decoder. -/
theorem accepted (F R : Joint ((Q ⊕ U) ⊕ B) E) (fresh : B → F2)
    (hr : FollowedBy (S.disjSum T) M R) (hu : Clean M)
    (hd : ∀ y, Commute (total M) (detector Q B y))
    (hs : S ⊆ (damaged c.ok).disjSum univ)
    (x : Reading U B) (h : ∀ w i j, c.allows p a b
      (envBlock (shot x.1 (tailBlock ((total M ⊗ₖ 1) * F) fresh w)) i j)) (i j : E) :
    c.allows p a b (envBlock (finish F (fun _ => R) fresh x) i j) := by
  rw [extract _ _ _ _ hu.gram hd, resolve_split]
  change PersistentEnv.envBlockLM i j _ ∈ Submodule.span ℂ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun w _ => returning_allowed x.1 x.2.2 (h w) ?_ _ _
  exact fun u v => (residual_support hr hu w x.2.1 u v).mono hs

end Accepted

end

end AtomArray.Transport.Rail
