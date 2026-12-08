/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FifthAcceptance
import FTQCLean.FT.Threshold.StarCorrect

/-!
# Native probe arithmetic for the five-block polynomial factory

A uniform code ket, including a translated code ket, is invariant
under additions from that code. This gives the exact block 1-to-2
and block 3-to-4 SUM amplitudes and the fourth-probe shift case.
-/

open Matrix Finset FTQCLean.ReversibleArithmetic
open scoped Kronecker

namespace FTQCLean.AharonovBenOr.FactoryProbes

variable {I : Type} [Fintype I] [DecidableEq I]
variable (p : ℕ) [Fact p.Prime]

abbrev Word (I : Type) (p : ℕ) := I → ZMod p

/-- A reference-stable tensor embedding for an actual rectangular gate. -/
noncomputable def lift {A B S X Y : Type} [DecidableEq S]
    (M : Matrix B A ℂ) (src : X ≃ A × S) (dst : Y ≃ B × S) : Matrix Y X ℂ :=
  (M ⊗ₖ (1 : Matrix S S ℂ)).submatrix dst src

theorem lift_mulVec {A B S X Y : Type} [DecidableEq S] [Fintype X] [Fintype A] [Finite S]
    (M : Matrix B A ℂ) (src : X ≃ A × S) (dst : Y ≃ B × S) (u : A → ℂ) (v : S → ℂ) :
    (lift M src dst) *ᵥ (fun x => u (src x).1 * v (src x).2) =
      fun y => (M *ᵥ u) (dst y).1 * v (dst y).2 := by
  let : Fintype S := Fintype.ofFinite S
  rw [lift, Matrix.submatrix_mulVec_equiv]
  have h : (fun x => u (src x).1 * v (src x).2) ∘ src.symm =
      fun z => u z.1 * v z.2 := by
    funext z
    simp
  rw [h, show (fun z : A × S => u z.1 * v z.2) = Matrix.vecKronecker u v from rfl,
    Matrix.kronecker_mulVec_vecKronecker, Matrix.one_mulVec]
  rfl

/-- Multiplication of gates embedded in the same basis keeps the untouched register fixed. -/
theorem lift_mul {A S X : Type} [Fintype A] [Finite S] [Fintype X] [DecidableEq S]
    (M N : Matrix A A ℂ) (e : X ≃ A × S) :
    lift (M * N) e e = lift M e e * lift N e e := by
  let : Fintype S := Fintype.ofFinite S
  simp only [lift, Matrix.submatrix_mul_equiv _ _ e e e, ← Matrix.mul_kronecker_mul,
    Matrix.one_mul]

/-- A fixed spectator record can be sliced before applying an embedded gate. -/
theorem lift_mulVec_fiber {A B S X Y : Type}
    [Fintype A] [Finite S] [Fintype X] [DecidableEq S]
    (M : Matrix B A ℂ) (src : X ≃ A × S) (dst : Y ≃ B × S) (φ : X → ℂ) (y : Y) :
    (lift M src dst *ᵥ φ) y =
      (M *ᵥ fun a => φ (src.symm (a, (dst y).2))) (dst y).1 := by
  let : Fintype S := Fintype.ofFinite S
  rw [lift, Matrix.submatrix_mulVec_equiv]
  change ((M ⊗ₖ (1 : Matrix S S ℂ)) *ᵥ (φ ∘ src.symm)) (dst y) = _
  simp only [Matrix.mulVec, dotProduct]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.sum_eq_single (dst y).2]
  · rw [Matrix.kronecker_apply, Matrix.one_apply_eq, mul_one]
    rfl
  · intro z _ hz
    rw [Matrix.kronecker_apply, Matrix.one_apply_ne' hz, mul_zero, zero_mul]
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The uniform ket in the coset reached by a dit shift. -/
noncomputable def shifted (C : AddSubgroup (Word I p)) (u : Word I p) (x : Word I p) : ℂ :=
  syndromeTarget C (x - u)

omit [Fintype I] [DecidableEq I] in
theorem labelZero_eq (α : Word I p) (h₀ : ∀ i, α i ≠ 0) (d : ℕ) :
    polynomialLabelKet α h₀ d 0 = syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  funext x
  rw [polynomialLabelKet, show (fun _ : I => (0 : ZMod p)) = (0 : Word I p) from rfl, sub_zero]

omit [Fintype I] [DecidableEq I] in
theorem shifted_zero (C : AddSubgroup (Word I p)) : shifted p C 0 = syndromeTarget C := by
  funext x
  rw [shifted, sub_zero]

omit [Fintype I] [DecidableEq I] in
theorem shifted_eq_zero_of_notMem (C : AddSubgroup (Word I p)) (u x : Word I p)
    (hx : x - u ∉ C) : shifted p C u x = 0 := by
  classical
  unfold shifted syndromeTarget
  exact ite_eq_right hx

omit [Fintype I] [DecidableEq I] in
theorem shifted_sub (C : AddSubgroup (Word I p)) (u x s : Word I p) (hs : s ∈ C) :
    shifted p C u (x - s) = shifted p C u x := by
  classical
  unfold shifted syndromeTarget
  have h : (x - s) - u ∈ C ↔ x - u ∈ C := by
    rw [show (x - s) - u = (x - u) - s by abel]
    constructor
    · intro he
      simpa only [sub_add_cancel] using C.add_mem he hs
    · intro he
      exact C.sub_mem he hs
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

/-- Native transversal SUM in the actual data/target product basis. -/
noncomputable def pairSUM : Matrix (Word I p × Word I p) (Word I p × Word I p) ℂ :=
  (syndromeSumCircuit p).op.submatrix (syndromeWordBasis p).symm (syndromeWordBasis p).symm

theorem pairSUM_eq :
    pairSUM (I := I) p = forwardMatrix (controlledAdd (id : Word I p → Word I p)) := by
  ext y x
  rw [pairSUM, Matrix.submatrix_apply, syndromeSumCircuit_op]
  simp only [Equiv.apply_symm_apply, forwardMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply,
    Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, Equiv.symm_apply_eq,
    controlledAdd_apply, id_eq]

/-- The native SUM leaves a uniform target coset unchanged when the
source amplitudes are supported on the underlying subgroup. -/
theorem pairSUM_product (C : AddSubgroup (Word I p)) (e : Word I p)
    (u : Word I p → ℂ) (hu : ∀ x ∉ C, u x = 0) :
    pairSUM p *ᵥ (fun z => u z.1 * shifted p C e z.2) =
      fun z => u z.1 * shifted p C e z.2 := by
  rw [pairSUM_eq, forwardMatrix_mulVec]
  funext ⟨x, y⟩
  change u x * shifted p C e (y - x) = _
  by_cases hx : x ∈ C
  · rw [shifted_sub p C e y x hx]
  · rw [hu x hx, zero_mul, zero_mul]

theorem reject_translate (C : AddSubgroup (Word I p)) (w e : Word I p) (hw : w ∈ C) :
    PrivateRejectionFlags.reject p (C : Set (Word I p)) (w + e) =
      PrivateRejectionFlags.reject p (C : Set (Word I p)) e := by
  classical
  unfold PrivateRejectionFlags.reject
  have hdist (x y z : Word I p) : hammingDist (x + z) (y + z) = hammingDist x y := by
    unfold hammingDist
    congr 1
    ext i
    simp only [mem_filter, mem_univ, true_and, Pi.add_apply]
    exact not_congr ⟨add_right_cancel, fun h => congrArg (fun t => t + z i) h⟩
  have h : (∃ x ∈ C, hammingDist x (w + e) ≤ 1) ↔ ∃ x ∈ C, hammingDist x e ≤ 1 := by
    constructor
    · rintro ⟨x, hx, hd⟩
      have hd' := hdist (x - w) e w
      rw [sub_add_cancel, add_comm e w] at hd'
      exact ⟨x - w, C.sub_mem hx hw, hd' ▸ hd⟩
    · rintro ⟨x, hx, hd⟩
      have hd' := hdist x e w
      rw [add_comm e w] at hd'
      exact ⟨x + w, C.add_mem hx hw, hd'.symm ▸ hd⟩
  exact ite_congr (propext h) (fun _ => rfl) (fun _ => rfl)

theorem reject_binary (C : Set (Word I p)) (w : Word I p) :
    PrivateRejectionFlags.reject p C w = 0 ∨ PrivateRejectionFlags.reject p C w = 1 := by
  classical
  unfold PrivateRejectionFlags.reject
  split_ifs <;> simp

/-- The coherent, retained fourth probe and its complete compiler bank. -/
noncomputable def probeProfile (C : AddSubgroup (Word I p)) (e : Word I p)
    (w : Word I p) (b : PrivateRejectionFlags.Bank I p) : ℂ :=
  if b = fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) w
    then shifted p C e w else 0

theorem profile_flags (C : AddSubgroup (Word I p)) (e w : Word I p)
    (b : PrivateRejectionFlags.Bank I p) (h : probeProfile p C e w b ≠ 0) :
    PrivateRejectionFlags.flags p b =
      fun _ => PrivateRejectionFlags.reject p (C : Set (Word I p)) e := by
  classical
  have hb : b = fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) w := by
    by_contra hn
    exact h (ite_eq_right hn)
  have hw : w - e ∈ C := by
    by_contra hn
    exact h (by rw [probeProfile, ite_eq_left hb, shifted_eq_zero_of_notMem p C e w hn])
  subst b
  funext i
  rw [show PrivateRejectionFlags.flags p
      (fun _ => PrivateRejectionFlags.finishedLane p (C : Set (Word I p)) w) i =
      PrivateRejectionFlags.reject p (C : Set (Word I p)) w from rfl,
    ← sub_add_cancel w e, reject_translate p C _ e hw]

end FTQCLean.AharonovBenOr.FactoryProbes
