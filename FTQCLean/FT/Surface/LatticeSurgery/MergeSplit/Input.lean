/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.LogicalExpectation

/-!
# Inputs of the joint measurement exist

The theorem on the logical state after merge and split (`traceDistance_decodedOutput_le`) has two
conditions on the input state: the checks of both bases of the two patches fix it. Here such a state
is constructed, so the theorem is not empty: the product state of `|0⟩` or `|+⟩`, projected onto the
common eigenspace of the checks of the other basis.

* `form_patchCheck`: the checks of the two bases of the two patches commute.
* `exists_input`: there is a state that satisfies both conditions.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT
open scoped ComplexOrder

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

open Classical in
/-- The form of two operators of different bases, in terms of the roles of the basis `b`. -/
theorem form_startOp_transpose {r r' : Qubit m T → F2} (hr : ∀ t X Y, r (.xa t X Y) = 0)
    (hr' : ∀ t X Y, r' (.xa t X Y) = 0) :
    Symp.form (startOp b r).toSymp (startOp b.other r').toSymp =
      ∑ q : Qubit m T, if IsData q then r q * r' q.transpose else 0 := by
  rw [form_startOp_other hr hr']
  let e : Qubit m T ≃ Qubit m T :=
    ⟨Qubit.role b, Qubit.role b, Qubit.role_role b, Qubit.role_role b⟩
  refine Fintype.sum_equiv e _ _ fun q => ?_
  cases b <;> cases q <;> rfl

/-- **The checks of the two bases of the two patches commute.** -/
theorem form_patchCheck (i i' : Fin m) (Y Y' : Fin (m + 1)) (hi : i'.val ≠ k) :
    Symp.form (startOp b (patchCheck k i Y : Qubit m T → F2)).toSymp
      (startOp b.other (checkSupport i' Y')).toSymp = 0 := by
  classical
  rw [form_startOp_transpose (fun _ _ _ => rfl) fun _ _ _ => rfl]
  rw [Fintype.sum_eq_add (Qubit.h Y' Y) (Qubit.v i i') (by rintro ⟨⟩)]
  · have e1 : (if IsData (Qubit.h Y' Y : Qubit m T) then
        patchCheck k i Y (Qubit.h Y' Y : Qubit m T) *
          checkSupport i' Y' (Qubit.h Y' Y : Qubit m T).transpose else 0) =
        if (Y'.val = i ∨ Y'.val = i + 1) ∧ (Y.val = i' ∨ Y.val = i' + 1) then 1 else 0 := by
      refine (ite_eq_left trivial).trans ?_
      simp only [patchCheck, checkSupport, Qubit.transpose, and_true]
      by_cases h1 : Y'.val = i ∨ Y'.val = i + 1 <;> by_cases h2 : Y.val = i' ∨ Y.val = i' + 1 <;>
        simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, mul_one, mul_zero]
    have e2 : (if IsData (Qubit.v i i' : Qubit m T) then
        patchCheck k i Y (Qubit.v i i' : Qubit m T) *
          checkSupport i' Y' (Qubit.v i i' : Qubit m T).transpose else 0) =
        if (Y'.val = i ∨ Y'.val = i + 1) ∧ (Y.val = i' ∨ Y.val = i' + 1) then 1 else 0 := by
      refine (ite_eq_left trivial).trans ?_
      simp only [patchCheck, checkSupport, Qubit.transpose, hi, true_and, ite_false]
      by_cases h1 : Y'.val = i ∨ Y'.val = i + 1 <;> by_cases h2 : Y.val = i' ∨ Y.val = i' + 1 <;>
        simp only [h1, h2, and_self, and_true, and_false, ite_true, ite_false, mul_one, mul_zero]
    rw [e1, e2, CharTwo.add_self_eq_zero]
  · rintro q ⟨h1, h2⟩
    cases q with
    | h X Z =>
      refine (ite_eq_left trivial).trans ?_
      simp only [patchCheck, checkSupport, Qubit.transpose]
      by_cases h3 : Z = Y
      · have h4 : ¬ X = Y' := fun h4 => h1 (by rw [h3, h4])
        exact mul_eq_zero_of_right _ (ite_eq_right fun h => h4 h.2)
      · rw [ite_eq_right fun h => h3 h.2, zero_mul]
    | v c d =>
      refine (ite_eq_left trivial).trans ?_
      simp only [patchCheck, checkSupport, Qubit.transpose]
      by_cases h3 : c = i
      · have h4 : ¬ d = i' := fun h4 => h2 (by rw [h3, h4])
        exact mul_eq_zero_of_right _ (ite_eq_right fun h => h4 h.1)
      · rw [ite_eq_right fun h : c = i ∧ _ => h3 h.1, ite_self, zero_mul]
    | _ => exact ite_eq_right fun h => h

theorem commute_of_form {A B : Pauli (Qubit m T)} (h : Symp.form A.toSymp B.toSymp = 0) :
    Pauli.toMatrix A * Pauli.toMatrix B = Pauli.toMatrix B * Pauli.toMatrix A :=
  ((Pauli.commute_iff.2 h).map Pauli.toMatrix).eq

/-- An operator on the ancillas of the basis `b` commutes with the checks of the other basis. -/
theorem form_ancilla (r : Fin (T + 1)) (i : Fin m) (Y : Fin (m + 1)) {r' : Qubit m T → F2}
    (hr' : ∀ t X Y, r' (.xa t X Y) = 0) :
    Symp.form (startOp b (Pi.single (Qubit.za r i Y) 1 : Qubit m T → F2)).toSymp
      (startOp b.other r').toSymp = 0 := by
  classical
  rw [form_startOp_transpose (fun _ _ _ => rfl) hr']
  refine sum_eq_zero fun q _ => ?_
  cases q with
  | h X Y' =>
    exact (ite_eq_left trivial).trans
      (mul_eq_zero_of_left (Pi.single_eq_of_ne (by rintro ⟨⟩) _) _)
  | v X Y' =>
    exact (ite_eq_left trivial).trans
      (mul_eq_zero_of_left (Pi.single_eq_of_ne (by rintro ⟨⟩) _) _)
  | _ => exact ite_eq_right fun h => h

/-- A qubit of the seam commutes with the checks of the measured basis of the two patches. -/
theorem form_seam_check (i i' Y : Fin m) (Y' : Fin (m + 1)) (hY : Y.val = k) (hi : i'.val ≠ k) :
    Symp.form (startOp b (Pi.single (Qubit.v i Y) 1 : Qubit m T → F2)).toSymp
      (startOp b.other (checkSupport i' Y')).toSymp = 0 := by
  classical
  rw [form_startOp_transpose (fun _ _ _ => rfl) fun _ _ _ => rfl]
  refine sum_eq_zero fun q _ => ?_
  by_cases hq : q = .v i Y
  · subst hq
    refine (ite_eq_left trivial).trans (mul_eq_zero_of_right _ (ite_eq_right fun h => hi ?_))
    rw [← h.1, hY]
  · split_ifs
    · exact mul_eq_zero_of_left (Pi.single_eq_of_ne hq _) _
    · rfl

/-- The product state is an input for the ancillas of the other basis, too. -/
theorem fixes_ancilla_productKet (r : Fin (T + 1)) (i : Fin m) (Y : Fin (m + 1)) :
    Fixes b.other (productKet (measBasis b)) (Pi.single (Qubit.za r i Y : Qubit m T) 1) :=
  toMatrix_framed_mulVec_productKet fun q hq => by
    cases b <;> cases q <;> first | rfl | exact (hq (by simp [Qubit.role, Qubit.transpose,
      CheckBasis.other])).elim

/-- The expectation in the product state of an operator of the other basis on the data qubits. -/
theorem expect_productKet {r : Qubit m T → F2} (hr : ∀ q, ¬ IsData q → r q = 0) :
    star (productKet (measBasis b)) ⬝ᵥ
      (Pauli.toMatrix (startOp b.other r) *ᵥ productKet (measBasis b)) =
        if r = 0 then 1 else 0 := by
  classical
  split_ifs with h0
  · rw [h0, startOp_zero, map_one, one_mulVec, star_productKet_dotProduct]
  · obtain ⟨q, hq⟩ := Function.ne_iff.1 h0
    have hd : IsData q := by
      by_contra hd
      exact hq (hr q hd)
    -- the operator of the basis `b` on this qubit fixes the state and anticommutes
    set s : Qubit m T → F2 := Pi.single q.transpose 1 with hs
    have hxa : ∀ t X Y, s (.xa t X Y) = 0 := fun t X Y => Pi.single_eq_of_ne (by
      cases q <;> first | exact hd.elim | rintro ⟨⟩) _
    have hfix : Fixes b (productKet (measBasis b)) s :=
      toMatrix_framed_mulVec_productKet fun q' hq' => by
        have h1 : q'.role b = q.transpose := by
          by_contra h1
          exact hq' (Pi.single_eq_of_ne h1 _)
        have h2 : IsData q' := by
          rw [← isData_role b, h1]
          cases q <;> first | exact hd.elim | trivial
        cases b <;> cases q' <;> first | rfl | exact h2.elim
    have hform : Symp.form (startOp b s).toSymp (startOp b.other r).toSymp = 1 := by
      rw [form_startOp_transpose hxa fun _ _ _ => hr _ fun h => h, sum_eq_single q.transpose]
      · have h1 : IsData q.transpose := by cases q <;> first | exact hd.elim | trivial
        rw [ite_eq_left h1, hs, Pi.single_eq_same, one_mul, Qubit.transpose_transpose]
        exact (F2.eq_zero_or_eq_one _).resolve_left hq
      · intro q' _ hne
        rw [hs, Pi.single_eq_of_ne hne, zero_mul, ite_self]
      · exact fun h => absurd (mem_univ _) h
    set ψ₀ := productKet (measBasis b : Qubit m T → CheckBasis) with hψ₀
    have hanti := FlatCircuit.toMatrix_mul_comm_sign (startOp b.other r) (startOp b s)
    rw [hform] at hanti
    have h1 : star ψ₀ ⬝ᵥ (Pauli.toMatrix (startOp b.other r) *ᵥ ψ₀) =
        -(star ψ₀ ⬝ᵥ (Pauli.toMatrix (startOp b.other r) *ᵥ ψ₀)) := by
      have h2 : star ψ₀ ᵥ* Pauli.toMatrix (startOp b s) = star ψ₀ := by
        have h3 := congrArg star (show _ *ᵥ ψ₀ = ψ₀ from hfix)
        rwa [star_mulVec, conjTranspose_startOp] at h3
      have h3 : Pauli.toMatrix (startOp b.other r) *ᵥ ψ₀ =
          (Pauli.toMatrix (startOp b.other r) * Pauli.toMatrix (startOp b s)) *ᵥ ψ₀ := by
        rw [← mulVec_mulVec]
        exact congrArg _ (show _ *ᵥ ψ₀ = ψ₀ from hfix).symm
      have h4 : (-1 : ℂ) ^ (1 : F2).val = -1 := pow_one _
      refine (congrArg _ h3).trans ?_
      rw [hanti, h4, neg_one_smul, neg_mulVec, dotProduct_neg, ← mulVec_mulVec,
        dotProduct_mulVec, h2]
    exact self_eq_neg.1 h1

/-- An input for both sectors in which the qubits of the seam are in the state `|0⟩` of the
basis `b`. -/
theorem exists_input_seam (b : CheckBasis) (m T k : ℕ) :
    ∃ ψ : (Qubit m T → F2) → ℂ, IsPreservedInput b m T k ψ ∧ IsSurgeryInput b.other m T k ψ ∧
      ∀ i Y : Fin m, Y.val = k → Fixes b ψ (Pi.single (Qubit.v i Y) 1) := by
  classical
  set ψ₀ := productKet (measBasis b : Qubit m T → CheckBasis) with hψ₀
  have hin : IsPreservedInput b m T k ψ₀ := isPreservedInput_productKet
  -- the products of the checks of the other basis
  let ι := {x : Fin m × Fin (m + 1) // x.1.val ≠ k}
  let R : ι → Qubit m T → F2 := fun x => checkSupport x.val.1 x.val.2
  let g : (ι → F2) → Qubit m T → F2 := fun c => ∑ x, c x • R x
  let G : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
    ∑ c, Pauli.toMatrix (startOp b.other (g c))
  have hgd : ∀ c q, ¬ IsData q → g c q = 0 := by
    intro c q hq
    refine (Finset.sum_apply _ _ _).trans (sum_eq_zero fun x _ => ?_)
    rw [Pi.smul_apply, smul_eq_mul]
    refine mul_eq_zero_of_right _ ?_
    cases q <;> first | rfl | exact (hq trivial).elim
  have hgG : ∀ x, Pauli.toMatrix (startOp b.other (R x)) * G = G := by
    intro x
    rw [Matrix.mul_sum]
    refine Fintype.sum_equiv (Equiv.addRight (Pi.single x 1)) _ _ fun c => ?_
    rw [← map_mul, ← startOp_add]
    refine congrArg (fun r => Pauli.toMatrix (startOp b.other r)) ?_
    change R x + ∑ y, c y • R y = ∑ y, (c y + (Pi.single x 1 : ι → F2) y) • R y
    simp only [add_smul, sum_add_distrib]
    have h1 : ∑ y, (Pi.single x 1 : ι → F2) y • R y = R x := by
      rw [sum_eq_single x (fun y _ hy => by rw [Pi.single_eq_of_ne hy, zero_smul])
        fun h => absurd (mem_univ _) h, Pi.single_eq_same, one_smul]
    rw [h1, add_comm]
  have hcomm : ∀ P : Pauli (Qubit m T), (∀ c, Pauli.toMatrix P *
      Pauli.toMatrix (startOp b.other (g c)) = Pauli.toMatrix (startOp b.other (g c)) *
        Pauli.toMatrix P) → Pauli.toMatrix P *ᵥ ψ₀ = ψ₀ →
          Pauli.toMatrix P *ᵥ (G *ᵥ ψ₀) = G *ᵥ ψ₀ := by
    intro P hP h
    rw [mulVec_mulVec, Matrix.mul_sum, sum_congr rfl fun c _ => hP c, ← Matrix.sum_mul,
      ← mulVec_mulVec, h]
  -- the projection is not zero
  have hpos : star ψ₀ ⬝ᵥ (G *ᵥ ψ₀) ≠ 0 := by
    have h1 : star ψ₀ ⬝ᵥ (G *ᵥ ψ₀) = ((#{c | g c = 0} : ℕ) : ℂ) := by
      rw [sum_mulVec, dotProduct_sum, sum_congr rfl fun c _ => expect_productKet (hgd c),
        sum_boole]
    rw [h1, Nat.cast_ne_zero]
    refine (card_pos.2 ⟨0, mem_filter.2 ⟨mem_univ _, ?_⟩⟩).ne'
    exact sum_eq_zero fun x _ => zero_smul _ _
  have hne : G *ᵥ ψ₀ ≠ 0 := fun h => hpos (by rw [h, dotProduct_zero])
  -- normalization
  set v := G *ᵥ ψ₀ with hv
  have hN := dotProduct_star_self_pos_iff.2 hne
  obtain ⟨hN0, hN1⟩ := Complex.pos_iff.1 hN
  set N := star v ⬝ᵥ v with hNdef
  set s : ℂ := (((√N.re)⁻¹ : ℝ) : ℂ) with hs
  have hnorm : star (s • v) ⬝ᵥ (s • v) = 1 := by
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_smul, smul_eq_mul, ← hNdef, hs,
      RCLike.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hN0.le]
    apply Complex.ext
    · rw [Complex.re_ofReal_mul, inv_mul_cancel₀ hN0.ne', Complex.one_re]
    · rw [Complex.im_ofReal_mul, ← hN1, mul_zero, Complex.one_im]
  have hsmul : ∀ P : Pauli (Qubit m T), Pauli.toMatrix P *ᵥ v = v →
      Pauli.toMatrix P *ᵥ (s • v) = s • v := fun P h => by rw [mulVec_smul, h]
  have hg0 : ∀ c t X Y, g c (.xa t X Y) = 0 := fun c t X Y => hgd c _ fun h => h
  -- the checks of the basis `b` commute with those of the other basis
  have hform : ∀ (r : Qubit m T → F2), (∀ x, Symp.form (startOp b r).toSymp
      (startOp b.other (R x)).toSymp = 0) → ∀ c,
        Symp.form (startOp b r).toSymp (startOp b.other (g c)).toSymp = 0 := by
    intro r hr c
    refine sum_induction (fun x => c x • R x) (fun r' => Symp.form (startOp b r).toSymp
      (startOp b.other r').toSymp = 0) (fun r₁ r₂ h₁ h₂ => ?_) ?_ fun x _ => ?_
    · rw [startOp_add, GenPauli.toSymp_mul, map_add, h₁, h₂, add_zero]
    · rw [startOp_zero, GenPauli.toSymp_one, map_zero]
    · rcases F2.eq_zero_or_eq_one (c x) with h | h
      · simp only [h, zero_smul]
        rw [startOp_zero, GenPauli.toSymp_one, map_zero]
      · simp only [h, one_smul]
        exact hr x
  refine ⟨s • v, ⟨hnorm, fun i Y => ?_, fun r i Y => ?_⟩,
    ⟨hnorm, fun i Y hi => ?_, fun r i Y => ?_⟩, fun i Y hY => ?_⟩
  · exact hsmul _ (hcomm _ (fun c => commute_of_form (hform _ (fun x =>
      form_patchCheck i x.val.1 Y x.val.2 x.property) c)) (hin.check i Y))
  · exact hsmul _ (hcomm _ (fun c => commute_of_form (form_ancilla r i Y (hg0 c)))
      (hin.ancilla r i Y))
  · refine hsmul _ ?_
    rw [hv, mulVec_mulVec]
    exact congrArg (· *ᵥ ψ₀) (hgG ⟨(i, Y), hi⟩)
  · exact hsmul _ (hcomm _ (fun c => startOp_mul_comm _ _ _) (fixes_ancilla_productKet r i Y))
  · refine hsmul _ (hcomm _ (fun c => commute_of_form (hform _ (fun x =>
      form_seam_check i x.val.1 Y x.val.2 hY x.property) c)) ?_)
    exact toMatrix_framed_mulVec_productKet fun q hq => by
      cases b <;> cases q <;> first | rfl | exact (hq (by simp [Qubit.role, Qubit.transpose])).elim

/-- **There is an input for both sectors**: the checks of both bases of the two patches fix it, and
all ancillas are in `|0⟩`. -/
theorem exists_input (b : CheckBasis) (m T k : ℕ) :
    ∃ ψ : (Qubit m T → F2) → ℂ, IsPreservedInput b m T k ψ ∧ IsSurgeryInput b.other m T k ψ :=
  (exists_input_seam b m T k).imp fun _ h => ⟨h.1, h.2.1⟩

end FowlerCircuit
