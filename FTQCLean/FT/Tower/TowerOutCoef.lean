/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSInputPauli
import FTQCLean.FT.Tower.TowerOutState

/-!
# The phase-point coefficients of the output of a faulted tower

A tower whose tracking rule prepares a state `ρ` (`FTQCLean.Tower.OutCirc.Prepares`) leaves on
its output qubits, at the noisy record `s'`, the probability of the ideal record `s' + flip F`
times `ρ` conjugated by a Pauli operator: the frame `fr s'` read from the noisy record, plus the
residual error (`FTQCLean.Tower.OutCirc.towerOut_of_prepares`; Gottesman `arXiv:1310.2984v3`,
Section 6, lines 449–502). Fed to a CSS circuit, a Pauli operator on the input is a shift of
the phase-point coefficients (`CSSInput.ppCoef_pmat_conj`). This file states the coefficients of
the faulted output in that form (`FTQCLean.Tower.OutCirc.ppCoef_towerOut`), and collects the
facts on programs and on the law of a uniform tape that the junction of the towers with a CSS
circuit uses.

## Main statements

* `CSSInput.ppCoef_pauli_conj`: the coefficients of a Pauli conjugate, for the Pauli operator of a
  symplectic vector.
* `FTQCLean.Tower.OutCirc.ppCoef_towerOut`: the coefficients of the faulted output of a tower
  whose tracking rule prepares `ρ`.
* `CSSInput.sum_sum_add_right`: a double sum over bit vectors is invariant under translation.
* `CSSInput.recDistI_outExt`: the record distribution on a state of the unprepared qubits.
* `CSSInput.recDistI_outExt_cssRho`: the record distribution on shifted CSS states, as the
  average over the tapes of their encoding networks of the record laws from shifted points.
* `CSSTower.prepFirst_filter`: deleting locations that act on a set `S'` of qubits keeps
  preparation before use, relative to `S'`.
* `CSSTower.sum_ite_lawOf`, `CSSTower.lawOf_comp_embedding`, `CSSTower.lawOf_sumElim`: the law
  of a function of a function of the tape, of a restriction of the tape, and of a tape on a sum
  of label sets.
-/

open Matrix Finset CSSTower FTQCLean.Tower

namespace CSSInput

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The matrix of the Pauli operator of a symplectic vector is `X^x Z^z`. -/
theorem toMatrix_ofSymp (v : Symp Q F2) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) = pmat (Symp.x v) (Symp.z v) :=
  rfl

/-- **Pauli covariance of the coefficients, for a symplectic vector**: conjugating by the Pauli
operator of `v` shifts the coefficients by the bits of `v`. -/
theorem ppCoef_pauli_conj (v : Symp Q F2) (ρ : Matrix (Q → F2) (Q → F2) ℂ) (x z : Q → Bool) :
    ppCoef (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q) * ρ *
        (Pauli.toMatrix (GenPauli.ofSymp v : Pauli Q))ᴴ) x z =
      ppCoef ρ (x + ofF (Symp.x v)) (z + ofF (Symp.z v)) := by
  have h := ppCoef_pmat_conj ρ (ofF (Symp.x v)) (ofF (Symp.z v)) x z
  simpa only [toF_ofF, toMatrix_ofSymp] using h

omit [Fintype Q] [DecidableEq Q] in
theorem ofF_add (u v : Q → F2) : ofF (u + v) = ofF u + ofF v :=
  toF_injective (by rw [toF_add, toF_ofF, toF_ofF, toF_ofF])

omit [Fintype Q] [DecidableEq Q] in
theorem add_add_cancel_bool (x w : Q → Bool) : x + w + w = x := by
  funext q
  simp only [Pi.add_apply]
  cases x q <;> cases w q <;> rfl

/-- Translating both points of a double sum over bit vectors does not change it. -/
theorem sum_sum_add_right {M : Type} [AddCommMonoid M] (K : (Q → Bool) → (Q → Bool) → M)
    (u v : Q → Bool) : ∑ a, ∑ b, K (a + u) (b + v) = ∑ a, ∑ b, K a b :=
  calc ∑ a, ∑ b, K (a + u) (b + v) = ∑ a, ∑ b, K a (b + v) :=
        Equiv.sum_comp (Equiv.addRight u) fun a => ∑ b, K a (b + v)
    _ = _ := Finset.sum_congr rfl fun a _ => Equiv.sum_comp (Equiv.addRight v) (K a)

/-- **The record distribution on a state of the unprepared qubits**: if every qubit outside the
image of `out` is prepared before it is used, the record distribution on `σ ⊗ |0…0⟩⟨0…0|` is the
combination, with the coefficients of `σ`, of the record laws of the two-bit model from the
points extended by zero. -/
theorem recDistI_outExt {Out I : Type} (C : Circuit Out) [Fintype I] [DecidableEq I]
    (out : I ↪ C.Q) (hP : PrepFirst (Set.range out) C.prog) (σ : Matrix (I → F2) (I → F2) ℂ)
    (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (outExt out σ) F r = (∑ a, ∑ b, ppCoef σ a b *
      (lawOf (fun ω => grecord C (Function.extend out a 0) (Function.extend out b 0) F ω) r :
        ℂ)).re := by
  rw [recDistI_eq_outTrace C out hP, outTrace_outExt]

section SigmaCSS

open SingleShotBlocks.BlockCSS

variable {ι : Type} [Fintype ι] [DecidableEq ι] {B : ι → Type} [∀ i, Fintype (B i)]
  [∀ i, DecidableEq (B i)] {V : ∀ i, LinearCode F2 (B i)} (D : ∀ i, PivotBasis (V i))

/-- **The record distribution on shifted CSS states**: if every qubit outside the image of `out`
is prepared before it is used, and the coefficients of `σ` are `c` times those of the tensor
product of the states `cssRho (V i)` shifted by `(u₁ + u₂, v₁ + v₂)`, then the record
distribution on `σ ⊗ |0…0⟩⟨0…0|` at `r` is `c` times the average, over the bits `t` of the
preparations of the encoding networks of the `D i`, of the record law from the prepared points
shifted by `(u₁, v₁)`, at `r` shifted by the ideal record of the points `(u₂, v₂)`. -/
theorem recDistI_outExt_cssRho {Out : Type} (C : Circuit Out) (out : (Σ i, B i) ↪ C.Q)
    (hP : PrepFirst (Set.range out) C.prog) (σ : Matrix ((Σ i, B i) → F2) ((Σ i, B i) → F2) ℂ)
    (c : ℝ) (u₁ u₂ v₁ v₂ : (Σ i, B i) → Bool)
    (hσ : ∀ a b, ppCoef σ a b =
      c * ppCoef (sigmaTensor fun i => cssRho (V i)) (a + (u₁ + u₂)) (b + (v₁ + v₂)))
    (F : C.L → Fault) (r : C.L → Bool) :
    recDistI C (outExt out σ) F r = c * (((2 : ℝ) ^ Fintype.card (Σ i, B i))⁻¹ *
      ∑ t : (Σ i, B i) → Bool, lawOf (fun ω => grecord C
        (Function.extend out ((fun q => ofF (Symp.x (encPoint (D q.1)
          (toF fun b => t ⟨q.1, b⟩))) q.2) + u₁) 0)
        (Function.extend out ((fun q => ofF (Symp.z (encPoint (D q.1)
          (toF fun b => t ⟨q.1, b⟩))) q.2) + v₁) 0) F ω)
        (r + grecord C (Function.extend out u₂ 0) (Function.extend out v₂ 0) 0 0)) := by
  set L : ((Σ i, B i) → Bool) → ((Σ i, B i) → Bool) → ℝ := fun a b =>
    lawOf (fun ω => grecord C (Function.extend out a 0) (Function.extend out b 0) F ω) r
    with hL
  have hext : ∀ (e w₁ w₂ : (Σ i, B i) → Bool),
      Function.extend out (e + (w₁ + w₂)) 0 =
        Function.extend out (e + w₁) 0 + Function.extend out w₂ 0 := by
    intro e w₁ w₂
    rw [← add_assoc]
    funext y
    by_cases hy : ∃ p, out p = y
    · obtain ⟨p, rfl⟩ := hy
      simp only [Pi.add_apply, out.injective.extend_apply]
    · simp only [Pi.add_apply, Function.extend_apply' _ _ _ hy, Pi.zero_apply, add_zero]
  have hshift : ∀ e e', L (e + (u₁ + u₂)) (e' + (v₁ + v₂)) =
      lawOf (fun ω => grecord C (Function.extend out (e + u₁) 0)
        (Function.extend out (e' + v₁) 0) F ω)
        (r + grecord C (Function.extend out u₂ 0) (Function.extend out v₂ 0) 0 0) := by
    intro e e'
    simp only [hL, hext, grecord_add]
    exact lawOf_add_const C _ _ r
  rw [recDistI_outExt C out hP]
  simp only [hσ]
  have e1 : ∀ a b, (c : ℂ) * ppCoef (sigmaTensor fun i => cssRho (V i)) (a + (u₁ + u₂))
      (b + (v₁ + v₂)) * (L a b : ℂ) =
      (fun a b => ppCoef (sigmaTensor fun i => cssRho (V i)) a b *
        ((c : ℂ) * (L (a + (u₁ + u₂)) (b + (v₁ + v₂)) : ℂ))) (a + (u₁ + u₂)) (b + (v₁ + v₂)) := by
    intro a b
    simp only [add_add_cancel_bool]
    ring
  refine (congrArg Complex.re (Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b _ => e1 a b)).trans ?_
  rw [sum_sum_add_right (fun a b => ppCoef (sigmaTensor fun i => cssRho (V i)) a b *
    ((c : ℂ) * (L (a + (u₁ + u₂)) (b + (v₁ + v₂)) : ℂ))), sum_ppCoef_sigmaTensor_cssRho_mul D]
  simp only [hshift]
  rw [← Complex.ofReal_re (c * _)]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun t _ => ?_
  ring

end SigmaCSS

end CSSInput

namespace FTQCLean.Tower.OutCirc

open CSSInput

variable {Out O : Type} [Fintype O] [DecidableEq O] (X : OutCirc Out O)

/-- **The coefficients of the faulted output of a tower that prepares `ρ`** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502): with faults `F`, the phase-point coefficients of
the output at the noisy record `s'` are the probability of the ideal record `s' + flip F` times
the coefficients of `ρ` shifted by the bits of the frame `fr s'` plus the residual error at the
ideal record. -/
theorem ppCoef_towerOut {fr : (X.circ.Loc → F2) → Symp O F2} {ρ : Matrix (O → F2) (O → F2) ℂ}
    (h : X.Prepares fr ρ) (F : X.circ.Loc → Symp X.circ.Q F2) (s' : X.circ.Loc → F2)
    (x z : O → Bool) :
    ppCoef (X.towerOut F s') x z = (X.circ.frag.recLaw (s' + X.circ.frag.flip F) : ℂ) *
      ppCoef ρ (x + ofF (Symp.x (fr s' + X.residual fr F (s' + X.circ.frag.flip F))))
        (z + ofF (Symp.z (fr s' + X.residual fr F (s' + X.circ.frag.flip F)))) := by
  set P : Pauli O := GenPauli.ofSymp (fr s')
  have hP : (P * P).toSymp = (1 : Pauli O).toSymp := by
    simp only [P, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_one]
    exact ZModModule.add_self _
  have e1 : X.towerOut F s' = Pauli.toMatrix P * (Pauli.toMatrix P * X.towerOut F s' *
      (Pauli.toMatrix P)ᴴ) * (Pauli.toMatrix P)ᴴ := by
    rw [pauli_conj_conj, pauli_conj_eq_of_toSymp_eq hP, map_one, conjTranspose_one,
      Matrix.one_mul, Matrix.mul_one]
  have hs : ((GenPauli.ofSymp (fr s') : Pauli O) *
      GenPauli.ofSymp (X.residual fr F (s' + X.circ.frag.flip F))).toSymp =
      (GenPauli.ofSymp (fr s' + X.residual fr F (s' + X.circ.frag.flip F)) : Pauli O).toSymp := by
    simp only [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp]
  rw [e1, towerOut_of_prepares X h F s', Matrix.mul_smul, Matrix.smul_mul, pauli_conj_conj,
    ppCoef_smul, pauli_conj_eq_of_toSymp_eq hs, ppCoef_pauli_conj]

end FTQCLean.Tower.OutCirc

namespace CSSTower

/-! ### Deleting locations on a set of qubits -/

/-- **Deleting locations that act on `S'` keeps preparation before use relative to `S'`**: if
every `CNOT` and measurement of `P` acts on qubits of `S` or prepared earlier, and every location
of `D` acts on qubits of `S'`, then in `P` without the locations of `D` every `CNOT` and
measurement acts on qubits of `S ∪ S'` or prepared earlier. -/
theorem prepFirst_filter {Q L : Type} (D : L → Bool) {S S' : Set Q} {P : List (L × Op Q)}
    (hP : PrepFirst S P) (hD : ∀ x ∈ P, D x.1 = true → ∀ q ∈ x.2.supp, q ∈ S') :
    PrepFirst (S ∪ S') (P.filter fun x => !D x.1) := by
  induction P generalizing S with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    have hD' : ∀ x ∈ P, D x.1 = true → ∀ q ∈ x.2.supp, q ∈ S' :=
      fun x hx => hD x (List.mem_cons_of_mem _ hx)
    rw [List.filter_cons]
    by_cases hl : D l = true
    · simp only [hl, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      cases op with
      | prep q =>
        have hq : q ∈ S' := hD _ List.mem_cons_self hl q (by simp [Op.supp])
        have h := ih hP hD'
        rwa [Set.insert_union, Set.insert_eq_of_mem (Set.mem_union_right _ hq)] at h
      | cnot a b _ => exact ih hP.2.2 hD'
      | meas q => exact ih hP.2 hD'
      | wait q => exact ih hP hD'
    · simp only [hl, Bool.not_false, ↓reduceIte]
      cases op with
      | prep q =>
        have h := ih hP hD'
        rwa [Set.insert_union] at h
      | cnot a b _ =>
        exact ⟨Set.mem_union_left _ hP.1, Set.mem_union_left _ hP.2.1, ih hP.2.2 hD'⟩
      | meas q => exact ⟨Set.mem_union_left _ hP.1, ih hP.2 hD'⟩
      | wait q => exact ih hP hD'

/-! ### The law of a function of the tape -/

section Law

variable {α Out : Type} [Fintype α] [DecidableEq α] [DecidableEq Out]

/-- The law of a function of the tape is the average of its indicator. -/
theorem lawOf_eq_sum_div (g : (α → Bool) → Out) (o : Out) :
    lawOf g o = (∑ ω, if g ω = o then (1 : ℝ) else 0) / 2 ^ Fintype.card α := by
  rw [lawOf, Finset.sum_boole]

/-- **The law of a function of a function of the tape**: summing the law of `f` over the values
`r` with `h r = o` gives the law of `h ∘ f` at `o`. -/
theorem sum_ite_lawOf {β : Type} [Fintype β] [DecidableEq β] (f : (α → Bool) → β) (h : β → Out)
    (o : Out) : ∑ r, (if h r = o then lawOf f r else 0) = lawOf (fun ω => h (f ω)) o := by
  have e : ∀ r, (if h r = o then lawOf f r else 0) =
      (if h r = o then ∑ ω, if f ω = r then (1 : ℝ) else 0 else 0) / 2 ^ Fintype.card α :=
    fun r => by split_ifs <;> simp [lawOf_eq_sum_div]
  rw [Finset.sum_congr rfl fun r _ => e r, ← Finset.sum_div, lawOf_eq_sum_div]
  congr 1
  have e2 : ∀ r, (if h r = o then ∑ ω, if f ω = r then (1 : ℝ) else 0 else 0) =
      ∑ ω, if f ω = r ∧ h r = o then 1 else 0 := by
    intro r
    split_ifs with hr <;> simp [hr]
  rw [Finset.sum_congr rfl fun r _ => e2 r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (f ω) (fun r _ hr => by simp [Ne.symm hr]) (by simp)]
  simp

/-- **The law of a function of a restriction of the tape**: restricting a uniform tape along an
embedding gives a uniform tape. -/
theorem lawOf_comp_embedding {β : Type} [Fintype β] [DecidableEq β] (j : β ↪ α)
    (g : (β → Bool) → Out) : lawOf (fun ω : α → Bool => g (ω ∘ j)) = lawOf g := by
  let π : (α → Bool) →+ (β → Bool) :=
    { toFun := fun ω => ω ∘ j
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have hπ : Function.Surjective π := fun τ =>
    ⟨Function.extend j τ fun _ => false, funext fun b => by
      simp only [π, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Function.comp_apply]
      exact j.injective.extend_apply _ _ b⟩
  have h := lawOf_comp_add π hπ 0 g
  simp only [add_zero] at h
  exact h

/-- **The law of a function of a tape on a sum of label sets**: the average over the tape on the
first set of the law of the function under the tape on the second. -/
theorem lawOf_sumElim {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (g : (A ⊕ B → Bool) → Out) (o : Out) :
    lawOf g o = ((2 : ℝ) ^ Fintype.card A)⁻¹ *
      ∑ t : A → Bool, lawOf (fun τ : B → Bool => g (Sum.elim t τ)) o := by
  simp only [lawOf_eq_sum_div, ← Finset.sum_div, Fintype.card_sum, pow_add]
  rw [← (Equiv.sumArrowEquivProdArrow A B Bool).symm.sum_comp, Fintype.sum_prod_type]
  have hs : ∀ (t : A → Bool) (τ : B → Bool),
      (Equiv.sumArrowEquivProdArrow A B Bool).symm (t, τ) = Sum.elim t τ := fun _ _ => rfl
  simp only [hs]
  field_simp

end Law

end CSSTower
