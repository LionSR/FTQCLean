/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.MultiQubit

/-!
# Bound magic on every number `n ≥ 3` of qubits (odd and even)

Kitzinger, Eisert and Kunjwal (*Bound magic in multi-qubit systems*, arXiv:2611.34872, Corollary
*Bound magic for every `n ≥ 3`*) prove that bound magic exists on every `n ≥ 3` qubits: for odd
`n ≥ 3`, `ρ_B ∈ B_n \ STAB_n`, and for even `n ≥ 4`, appending a qubit in `|0⟩` to the
`(n - 1)`-qubit state yields `ρ_B^{(n-1)} ⊗ |0⟩⟨0| ∈ B_n \ STAB_n`.

This module removes the `Odd (Fintype.card ι)` parity restriction from
`FTQCLean.Quantum.BoundMagic.Main` and `FTQCLean.Quantum.BoundMagic.MultiQubit`:

* `BoundMagic.relabel_mem_stabSet`: relabelling qubits preserves the stabilizer polytope `STAB`.
* `BoundMagic.tensorOp_rhoB_zeroState_not_mem_stabSet`: `ρ_B^{(m)} ⊗ |0⟩⟨0| ∉ STAB_{m+1}` for
  every odd `m ≥ 3` (by projecting the appended qubit onto `|0⟩`, preserving Gaussian-integer
  entries of `2^{m+1} s` for pure stabilizer states `s` and applying irrationality of `√(2^m)`).
* `BoundMagic.rhoBAll`: explicit bound magic state on every finite register `ι` with `|ι| ≥ 3`.
* `BoundMagic.rhoBAll_mem_boundSet`, `BoundMagic.rhoBAll_not_mem_stabSet`:
  `ρ_B^{all} ∈ B_n \ STAB_n` for every `n ≥ 3` (odd and even).
* `BoundMagic.bound_magic_every_n`, `BoundMagic.bound_magic_exact_every_n`: full multi-qubit
  asymptotic and exact bound magic for **every `n ≥ 3`**, **every finite target register `κ`**,
  and **every pure non-stabilizer target state `ψ` on `κ`**.
-/

open Finset Matrix
open scoped ComplexOrder

namespace BoundMagic

/-! ### Relabelling preserves `pureStab` and `stabSet` -/

section RelabelStab

variable {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']

private theorem relabel_conj_mul (e : κ ≃ κ') (A B : Op κ) :
    (relabelMat e * A * (relabelMat e)ᴴ) * (relabelMat e * B * (relabelMat e)ᴴ) =
      relabelMat e * (A * B) * (relabelMat e)ᴴ := by
  have h1 : (relabelMat e * A * (relabelMat e)ᴴ) * (relabelMat e * B * (relabelMat e)ᴴ) =
      relabelMat e * A * ((relabelMat e)ᴴ * relabelMat e) * B * (relabelMat e)ᴴ := by
    simp only [Matrix.mul_assoc]
  rw [h1, conjTranspose_relabelMat_mul, Matrix.mul_one]
  simp only [Matrix.mul_assoc]

omit [Fintype κ'] [DecidableEq κ'] in
private theorem relabel_conj_conjTranspose (e : κ ≃ κ') (A : Op κ) :
    (relabelMat e * A * (relabelMat e)ᴴ)ᴴ = relabelMat e * Aᴴ * (relabelMat e)ᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

/-- Conjugating a Clifford unitary by a qubit relabelling gives a Clifford unitary on the target
register. -/
theorem isClifford_relabel_conj (e : κ ≃ κ') {U : Op κ} (hU : IsClifford U) :
    IsClifford (relabelMat e * U * (relabelMat e)ᴴ) where
  conjTranspose_mul_self := by
    rw [relabel_conj_conjTranspose, relabel_conj_mul, hU.conjTranspose_mul_self, Matrix.mul_one,
      relabelMat_mul_conjTranspose]
  mul_conjTranspose_self := by
    rw [relabel_conj_conjTranspose, relabel_conj_mul, hU.mul_conjTranspose_self, Matrix.mul_one,
      relabelMat_mul_conjTranspose]
  conj_pauli w := by
    let v : Symp κ F2 := relabelSymp e.symm w
    have hpw : pauli w = relabelMat e * pauli v * (relabelMat e)ᴴ := by
      have h1 := relabelMat_mul_pauli e v
      rw [relabelSymp_symm'] at h1
      exact h1.symm
    obtain ⟨u, hu⟩ := hU.conj_pauli v
    refine ⟨relabelSymp e u, ?_⟩
    rw [hpw, relabel_conj_conjTranspose, relabel_conj_mul, relabel_conj_mul]
    rcases hu with hu | hu
    · left; rw [hu, relabelMat_mul_pauli]
    · right; rw [hu, Matrix.mul_neg, Matrix.neg_mul, relabelMat_mul_pauli]

theorem relabelMat_mul_zeroState (e : κ ≃ κ') :
    relabelMat e * zeroState κ * (relabelMat e)ᴴ = zeroState κ' := by
  ext t t'
  rw [relabelMat_mul_mul_conjTranspose_apply, zeroState, zeroState,
    Matrix.single_apply, Matrix.single_apply]
  have hz : ∀ x : κ' → F2, 0 = x ∘ e ↔ 0 = x := fun x =>
    ⟨fun h => funext fun i => by simpa using congrFun h (e.symm i),
     fun h => by rw [← h]; rfl⟩
  simp only [hz]

theorem relabel_mem_pureStab (e : κ ≃ κ') {s : Op κ} (hs : s ∈ pureStab κ) :
    relabelMat e * s * (relabelMat e)ᴴ ∈ pureStab κ' := by
  obtain ⟨U, hU, rfl⟩ := hs
  refine ⟨relabelMat e * U * (relabelMat e)ᴴ, isClifford_relabel_conj e hU, ?_⟩
  rw [← relabelMat_mul_zeroState e, relabel_conj_conjTranspose, relabel_conj_mul, relabel_conj_mul]

/-- Relabelling qubits preserves the stabilizer polytope `STAB`. -/
theorem relabel_mem_stabSet (e : κ ≃ κ') {ρ : Op κ} (hρ : ρ ∈ stabSet κ) :
    relabelMat e * ρ * (relabelMat e)ᴴ ∈ stabSet κ' := by
  let f : Op κ →ₗ[ℝ] Op κ' :=
    { toFun := fun X => relabelMat e * X * (relabelMat e)ᴴ
      map_add' := fun X Y => by rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := fun c X => by
        simp only [RingHom.id_apply, ← Complex.coe_smul, Matrix.mul_smul, Matrix.smul_mul] }
  change f ρ ∈ stabSet κ'
  have hmem : f ρ ∈ f '' stabSet κ := ⟨ρ, hρ, rfl⟩
  rw [stabSet, LinearMap.image_convexHull] at hmem
  refine convexHull_mono ?_ hmem
  rintro _ ⟨s, hs, rfl⟩
  exact relabel_mem_pureStab e hs

theorem relabel_symm_relabel (e : κ ≃ κ') (X : Op κ) :
    relabelMat e.symm * (relabelMat e * X * (relabelMat e)ᴴ) * (relabelMat e.symm)ᴴ = X := by
  ext a b
  rw [relabelMat_mul_mul_conjTranspose_apply, relabelMat_mul_mul_conjTranspose_apply]
  have ha : (a ∘ e.symm) ∘ e = a := by funext i; simp
  have hb : (b ∘ e.symm) ∘ e = b := by funext i; simp
  rw [ha, hb]

end RelabelStab

/-! ### `ρ_B^{(m)} ⊗ |0⟩⟨0| ∉ STAB_{m+1}` for every odd `m ≥ 3` -/

section AppendZero

/-- Embed a state vector on `ι` into `ι ⊕ Unit` by tensoring with `|0⟩`. -/
private def liftZeroVec {ι : Type*} (φ : (ι → F2) → ℂ) : (ι ⊕ Unit → F2) → ℂ :=
  fun c => if c (Sum.inr ()) = 0 then φ (c ∘ Sum.inl) else 0

/-- The `|0⟩⟨0|`-projected block of an operator on `ι ⊕ Unit`. -/
private def sliceZero {ι : Type*} (X : Op (ι ⊕ Unit)) : Op ι :=
  Matrix.of fun a b => X (Sum.elim a 0) (Sum.elim b 0)

private theorem braket_liftZeroVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (φ : (ι → F2) → ℂ) (X : Op (ι ⊕ Unit)) :
    braket (liftZeroVec φ) X (liftZeroVec φ) = braket φ (sliceZero X) φ := by
  simp only [braket, dotProduct, mulVec, Pi.star_apply, liftZeroVec, sliceZero, Matrix.of_apply]
  let e : (ι ⊕ Unit → F2) ≃ (ι → F2) × F2 :=
    { toFun := fun c => (c ∘ Sum.inl, c (Sum.inr ()))
      invFun := fun p => Sum.elim p.1 (fun _ => p.2)
      left_inv := fun c => by
        funext x; cases x with
        | inl i => rfl
        | inr u => cases u; rfl
      right_inv := fun ⟨a, b⟩ => rfl }
  rw [Fintype.sum_equiv e _
    (fun p : (ι → F2) × F2 =>
      star (if p.2 = 0 then φ p.1 else 0) *
        ∑ c : ι ⊕ Unit → F2, X (e.symm p) c *
          if c (Sum.inr ()) = 0 then φ (c ∘ Sum.inl) else 0)
    (fun c => by rw [e.symm_apply_apply]; rfl)]
  rw [Fintype.sum_prod_type_right]
  rw [Finset.sum_eq_single (0 : F2)]
  · refine Finset.sum_congr rfl fun a _ => ?_
    simp only [↓reduceIte]
    congr 1
    rw [Fintype.sum_equiv e _
      (fun p : (ι → F2) × F2 =>
        X (e.symm (a, 0)) (e.symm p) * if p.2 = 0 then φ p.1 else 0)
      (fun c => by rw [e.symm_apply_apply]; rfl)]
    rw [Fintype.sum_prod_type_right]
    rw [Finset.sum_eq_single (0 : F2)]
    · refine Finset.sum_congr rfl fun b _ => ?_
      simp [e, Pi.zero_def]
    · intro r _ hr; simp [hr]
    · simp
  · intro r _ hr; simp [hr]
  · simp

private theorem sliceZero_tensorOp_zeroState {ι : Type*} (A : Op ι) :
    sliceZero (tensorOp A (zeroState Unit)) = A := by
  ext a b
  simp [sliceZero, tensorOp_apply, zeroState]

/-- For every odd `m ≥ 3`, `ρ_B^{(m)} ⊗ |0⟩⟨0|` lies in `B_{m+1}` but outside `STAB_{m+1}`. -/
theorem tensorOp_rhoB_zeroState_not_mem_stabSet {ι : Type*} [Fintype ι] [DecidableEq ι]
    (hn : 3 ≤ Fintype.card ι) (hodd : Odd (Fintype.card ι)) :
    tensorOp (rhoB ι) (zeroState Unit) ∉ stabSet (ι ⊕ Unit) := by
  intro hmem
  rw [stabSet, _root_.convexHull_eq] at hmem
  obtain ⟨κ, T, w, z, hw0, hw1, hz, hc⟩ := hmem
  have hsum : tensorOp (rhoB ι) (zeroState Unit) = ∑ i ∈ T, (w i : ℂ) • z i := by
    rw [← hc, Finset.centerMass, hw1, inv_one, one_smul]
    exact Finset.sum_congr rfl fun i _ => (Complex.coe_smul _ _).symm
  have hb : ∀ φ : (ι → F2) → ℂ,
      braket φ (rhoB ι) φ = ∑ i ∈ T, (w i : ℂ) * braket φ (sliceZero (z i)) φ := fun φ => by
    have h1 := congrArg (fun M => braket (liftZeroVec φ) M (liftZeroVec φ)) hsum
    rw [braket_liftZeroVec, sliceZero_tensorOp_zeroState, braket_sum] at h1
    refine h1.trans (Finset.sum_congr rfl fun i _ => ?_)
    rw [braket_smul, braket_liftZeroVec]
  have hpsd : ∀ i ∈ T, ∀ φ : (ι → F2) → ℂ, 0 ≤ braket φ (sliceZero (z i)) φ := fun i hi φ => by
    rw [← braket_liftZeroVec]
    obtain ⟨U, _, he⟩ := hz i hi
    rw [he]
    exact (isState_zeroState.1.mul_mul_conjTranspose_same U).dotProduct_mulVec_nonneg _
  have hzero : ∀ i ∈ T, (w i : ℂ) * braket (psiPlus ι) (sliceZero (z i)) (psiPlus ι) = 0 := by
    have h0 := braket_psiMinus_rhoB (ι := ι)
    rw [hb] at h0
    have hre := congrArg Complex.re h0
    simp only [Complex.re_sum, Complex.re_ofReal_mul, Complex.zero_re] at hre
    have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun i hi =>
      mul_nonneg (hw0 i hi) (Complex.nonneg_iff.1 (hpsd i hi _)).1).1 hre
    intro i hi
    rcases mul_eq_zero.1 (hterm i hi) with hw | hre'
    · simp [hw]
    · have hzi : braket (psiMinus ι) (sliceZero (z i)) (psiMinus ι) = 0 :=
        Complex.ext hre' (Complex.nonneg_iff.1 (hpsd i hi _)).2.symm
      have hgi : ∀ a b : ι → F2,
          IsGI ((((2 : ℂ) ^ Fintype.card ι) • ((2 : ℂ) • sliceZero (z i))) a b) := fun a b => by
        have hgi0 := isGI_of_mem_pureStab (hz i hi) (Sum.elim a 0) (Sum.elim b 0)
        have hcard : Fintype.card (ι ⊕ Unit) = Fintype.card ι + 1 := by simp
        rw [hcard, pow_succ] at hgi0
        simpa [sliceZero, Matrix.smul_apply, smul_eq_mul, mul_assoc] using hgi0
      have h2m : braket (psiMinus ι) ((2 : ℂ) • sliceZero (z i)) (psiMinus ι) = 0 := by
        rw [braket_smul, hzi, mul_zero]
      have h2p := braket_psiPlus_eq_zero (irrational_sqrtDim hodd) hgi h2m
      rw [braket_smul] at h2p
      have hp0 : braket (psiPlus ι) (sliceZero (z i)) (psiPlus ι) = 0 :=
        (mul_eq_zero.1 h2p).resolve_left two_ne_zero
      rw [hp0, mul_zero]
  have hpos := re_braket_psiPlus_rhoB (ι := ι) (by omega)
  rw [hb, Finset.sum_eq_zero hzero] at hpos
  simp at hpos

end AppendZero

/-! ### Explicit bound magic state and full multi-qubit theorems for every `n ≥ 3` -/

private noncomputable def evenSplitEquiv (ι : Type*) [Fintype ι] (hn : 3 ≤ Fintype.card ι) :
    Fin (Fintype.card ι - 1) ⊕ Unit ≃ ι :=
  Fintype.equivOfCardEq (by simp; omega)

/-- Explicit bound magic state on any finite register `ι` of `n ≥ 3` qubits (odd or even):
`ρ_B` when `n` is odd, and `ρ_B^{(n-1)} ⊗ |0⟩⟨0|` (relabelled to `ι`) when `n` is even. -/
noncomputable def rhoBAll (ι : Type*) [Fintype ι] [DecidableEq ι] : Op ι :=
  if Odd (Fintype.card ι) then
    rhoB ι
  else if h : 3 ≤ Fintype.card ι then
    let e := evenSplitEquiv ι h
    relabelMat e * tensorOp (rhoB (Fin (Fintype.card ι - 1))) (zeroState Unit) * (relabelMat e)ᴴ
  else
    zeroState ι

/-- `rhoBAll ι ∈ B_n` for every finite register `ι` of `n ≥ 3` qubits (odd or even). -/
theorem rhoBAll_mem_boundSet {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι) :
    rhoBAll ι ∈ boundSet ι := by
  unfold rhoBAll
  split_ifs with hodd
  · exact rhoB_mem_boundSet (by omega)
  · exact relabel_mem_boundSet (evenSplitEquiv ι hn)
      (tensorOp_mem_boundSet (rhoB_mem_boundSet (by simp; omega))
        (subset_boundSet zeroState_mem_pptOutputs))

/-- `rhoBAll ι ∉ STAB_n` for every finite register `ι` of `n ≥ 3` qubits (odd or even). -/
theorem rhoBAll_not_mem_stabSet {ι : Type*} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι) :
    rhoBAll ι ∉ stabSet ι := by
  unfold rhoBAll
  split_ifs with hodd
  · exact rhoB_not_mem_stabSet hn hodd
  · intro hmem
    have heven : Even (Fintype.card ι) := Nat.not_odd_iff_even.1 hodd
    have h4 : 4 ≤ Fintype.card ι := by
      obtain ⟨k, hk⟩ := heven; omega
    have hodd_pred : Odd (Fintype.card (Fin (Fintype.card ι - 1))) := by
      rw [Fintype.card_fin]
      obtain ⟨k, hk⟩ := heven
      exact ⟨k - 1, by omega⟩
    have hback := relabel_mem_stabSet (evenSplitEquiv ι hn).symm hmem
    rw [relabel_symm_relabel] at hback
    exact tensorOp_rhoB_zeroState_not_mem_stabSet (by rw [Fintype.card_fin]; omega) hodd_pred hback

/-- **Bound magic exists for every `n ≥ 3` (odd and even) and every multi-qubit pure magic
target** (Kitzinger–Eisert–Kunjwal, arXiv:2611.34872, Corollary *Bound magic for every `n ≥ 3`*,
combined with Reichardt's multi-qubit reduction, quant-ph/0411036 & quant-ph/0608085): on any
register `ι` with `|ι| ≥ 3`, `rhoBAll ι ∉ STAB_n`, while for **every** finite register `κ` and
**every** pure non-stabilizer target `ψ` on `κ`, there is `ε > 0` such that every operator `X`
produced by stabilizer operations from copies of `rhoBAll ι` (with arbitrary postselection)
satisfies `Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X`. -/
theorem bound_magic_every_n {ι : Type} [Fintype ι] [DecidableEq ι] (hn : 3 ≤ Fintype.card ι) :
    rhoBAll ι ∉ stabSet ι ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (ψ : (κ → F2) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab κ →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op κ, Reach (rhoBAll ι) κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re :=
  ⟨rhoBAll_not_mem_stabSet hn, fun _ _ _ _ hψ hns =>
    Reach.exists_fidelity_gap_of_not_pureStab (rhoBAll_mem_boundSet hn) hψ hns⟩

/-- **Exact multi-qubit bound magic for every `n ≥ 3` (odd and even)**: `rhoBAll ι ∉ STAB_n`,
and no stabilizer protocol from copies of `rhoBAll ι` produces a positive multiple of any
multi-qubit pure non-stabilizer state `|ψ⟩⟨ψ|`. -/
theorem bound_magic_exact_every_n {ι : Type} [Fintype ι] [DecidableEq ι]
    (hn : 3 ≤ Fintype.card ι) :
    rhoBAll ι ∉ stabSet ι ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] (X : Op κ), Reach (rhoBAll ι) κ X →
        ∀ ψ : (κ → F2) → ℂ, star ψ ⬝ᵥ ψ = 1 → proj ψ ∉ pureStab κ →
          ∀ c : ℝ, 0 < c → X ≠ (c : ℂ) • proj ψ := by
  obtain ⟨hns, hall⟩ := bound_magic_every_n hn
  refine ⟨hns, fun κ _ _ X hX ψ hψ hψns c hc hEq => ?_⟩
  obtain ⟨ε, hε, hgap⟩ := hall κ ψ hψ hψns
  have hle := hgap X hX
  rw [hEq, smul_mulVec, dotProduct_smul, proj_mulVec, hψ, one_smul, smul_eq_mul, hψ, mul_one,
    Complex.ofReal_re, trace_smul, trace_proj, hψ, smul_eq_mul, mul_one, Complex.ofReal_re] at hle
  nlinarith

end BoundMagic
