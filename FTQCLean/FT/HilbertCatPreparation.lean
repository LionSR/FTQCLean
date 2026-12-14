/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCatMeasurement
import FTQCLean.FT.CatPreparation

/-!
# Verification of cat states as a Hilbert-space circuit

This file builds the verification of cat states of Gottesman's Section 12.1.3 as Hilbert-space
circuits: the parity check of two cat qubits through an ancilla (Figure 12.4) as a concrete
circuit with locations, whose Pauli branches realize the frame-model check
`PauliFrame.parityCheck` of `FTQCLean.FT.CatPreparation`, and the verified preparation (an encoder
followed by `t` rounds of parity checks of the adjacent pairs, post-selected on even parity),
whose Pauli branches realize the frame-model verified preparation `PauliFrame.detectPrep`. It
derives eq. (12.6) for the cat part in Hilbert space under arbitrary faults: with `s ≤ t` faulty
locations the post-selected state is `F (|0…0⟩ + |1…1⟩)` with `wt F ≤ s`.

## The model

* **`CNOT` gates** on any register are basis permutations (`CatPrepCircuit.cnotM`), conjugating
  Pauli operators as the frame-model `PauliFrame.cnot` (`CatPrepCircuit.cnotM_mulVec_toMatrix`).
* **The parity check** (`CatPrepCircuit.parityCircuit`) on the register `κ ⊕ Unit` (the ancilla is
  `inr ()`): the ancilla in `|0⟩`, `CNOT (i → anc)`, `CNOT (j → anc)` and the `Z` measurement of the
  ancilla with record `b`; four locations (preparation, two gates, measurement), each with an
  arbitrary fault operator on its qubits. The value is the Kraus operator on the cat qubits. The
  fault-free check is the projector of the ideal measurement of `Z_i Z_j`
  (`CatPrepCircuit.parity_ideal`).
* **The verification** (`CatPrepCircuit.allApply`): `t` rounds, each applying the checks of the
  adjacent pairs `(j, j + 1)` in turn, every check post-selected on the record `0`, applied to the
  output of an encoder circuit (any circuit whose Pauli branches realize a frame encoder exact
  when fault-free).
* **Arbitrary faults** are reduced to Pauli branches factor by factor
  (`CatPrepCircuit.allApply_mem_span`, Corollary 10.2).

## Main statements

* `PauliFrame.CatPrepCircuit.parityCircuit_realizesStep`: the Pauli branches of the parity check
  realize the frame check of Figure 12.4 (Claim 12.4 for the check: a bit flip and a propagated
  phase on two cat qubits are degenerate with a single `Y`) as a measurement step of `Z_i Z_j`.
* `PauliFrame.CatPrepCircuit.allApply_realizesPrep`: the Pauli branches of the verification
  realize `PauliFrame.detectPrep`; a rejected branch has amplitude zero.
* `PauliFrame.CatPrepCircuit.verifiedCat_hilbert_mem_errorSpace` (**eq. (12.6) in Hilbert space**,
  arbitrary faults in the encoder and the checks) and
  `PauliFrame.CatPrepCircuit.verifiedCat_ideal_hilbert_mem_errorSpace` (with the ideal encoder).

The non-fault-tolerant encoder of Figure 12.3a is treated in the frame model
(`PauliFrame.chainEnc`); here the encoder is any circuit realizing a frame encoder that is exact
when fault-free.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Corollary 10.2, Section 12.1.3 (Figures 12.3 and 12.4, eq. (12.6)), Claim 12.4.
-/

open Finset Matrix

namespace PauliFrame

namespace CatPrepCircuit

open ECCircuit MeasCircuit CatMeasCircuit

/-! ### `CNOT` gates on any register -/

section Cnot

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The basis map of a `CNOT` with control `c` and target `g`: the bit `g` is increased by the
bit `c`. -/
def cnotQ (c g : Q) (t : Q → F2) : Q → F2 := t + Pi.single g (t c)

/-- The map of `Z` parts under a `CNOT`: `Z` propagates from the target back to the control. -/
def cnotAdjQ (c g : Q) (z : Q → F2) : Q → F2 := z + Pi.single c (z g)

omit [Fintype Q] in
theorem cnotQ_add (c g : Q) (s t : Q → F2) : cnotQ c g (s + t) = cnotQ c g s + cnotQ c g t := by
  funext q
  simp only [cnotQ, Pi.add_apply, Pi.single_add]
  ring

omit [Fintype Q] in
theorem cnotQ_cnotQ {c g : Q} (h : c ≠ g) (t : Q → F2) : cnotQ c g (cnotQ c g t) = t := by
  funext q
  have hc : (Pi.single g (t c) : Q → F2) c = 0 := Pi.single_eq_of_ne h _
  simp only [cnotQ, Pi.add_apply, hc, add_zero]
  rw [add_assoc, f2_add_self, add_zero]

theorem cnotAdjQ_dotProduct (c g : Q) (z u : Q → F2) :
    cnotAdjQ c g z ⬝ᵥ u = z ⬝ᵥ cnotQ c g u := by
  simp only [cnotAdjQ, cnotQ, add_dotProduct, dotProduct_add, single_dotProduct,
    dotProduct_single]

/-- The matrix of a `CNOT` gate on the register `Q`. -/
noncomputable def cnotM (c g : Q) : Matrix (Q → F2) (Q → F2) ℂ := permMat (cnotQ c g)

/-- The conjugate of a Pauli operator by a `CNOT` (Gottesman, Table 6.1). -/
def cnotConjQ (c g : Q) (P : Pauli Q) : Pauli Q := ⟨cnotQ c g P.x, cnotAdjQ c g P.z, P.phase⟩

theorem cnotM_mulVec_toMatrix {c g : Q} (h : c ≠ g) (P : Pauli Q) (f : (Q → F2) → ℂ) :
    cnotM c g *ᵥ (Pauli.toMatrix P *ᵥ f) =
      Pauli.toMatrix (cnotConjQ c g P) *ᵥ (cnotM c g *ᵥ f) :=
  permMat_mulVec_toMatrix (cnotQ_add c g) (cnotQ_cnotQ h) (cnotAdjQ_dotProduct c g) P f

end Cnot

/-! ### Figure 12.4: the parity check of two cat qubits as a circuit -/

section Parity

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The locations of the parity check: the preparation of the ancilla, the two `CNOT`s and the
measurement of the ancilla. -/
abbrev ParLoc := Unit ⊕ (Unit ⊕ (Unit ⊕ Unit))

/-- The qubits of the locations of the parity check of the cat qubits `i`, `j`, on the register
`κ ⊕ Unit` (the ancilla is `inr ()`). -/
def parSupp (i j : κ) : ParLoc → Finset (κ ⊕ Unit)
  | Sum.inl _ => {Sum.inr ()}
  | Sum.inr (Sum.inl _) => {Sum.inl i, Sum.inr ()}
  | Sum.inr (Sum.inr (Sum.inl _)) => {Sum.inl j, Sum.inr ()}
  | Sum.inr (Sum.inr (Sum.inr _)) => {Sum.inr ()}

/-- One location after the matrix `F`: `N ↦ N () F`. -/
noncomputable def slayer {Q : Type*} [Fintype Q] [DecidableEq Q]
    (F : Matrix (Q → F2) (Q → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : Unit => Matrix (Q → F2) (Q → F2) ℂ)
      (Matrix (Q → F2) (Q → F2) ℂ) :=
  MultilinearMap.ofSubsingleton (RingHom.id ℂ) _ _ () (LinearMap.mulRight ℂ F)

theorem slayer_apply {Q : Type*} [Fintype Q] [DecidableEq Q] (F : Matrix (Q → F2) (Q → F2) ℂ)
    (N : Unit → Matrix (Q → F2) (Q → F2) ℂ) : slayer F N = N () * F :=
  rfl

/-- The operator of the parity check between the preparation of the ancilla `|0⟩` and its
measurement: the fault of the preparation, `CNOT (i → anc)` and its fault, `CNOT (j → anc)` and
its fault, and the fault of the measurement. -/
noncomputable def parBody (i j : κ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : ParLoc => Matrix (κ ⊕ Unit → F2) (κ ⊕ Unit → F2) ℂ)
      (Matrix (κ ⊕ Unit → F2) (κ ⊕ Unit → F2) ℂ) :=
  mlSumElim seqBilQ (slayer 1)
    (mlSumElim seqBilQ (slayer (cnotM (Sum.inl i) (Sum.inr ())))
      (mlSumElim seqBilQ (slayer (cnotM (Sum.inl j) (Sum.inr ()))) (slayer 1)))

/-- The ancilla state `|0⟩`. -/
noncomputable def ancZero : (Unit → F2) → ℂ := Pi.single 0 1

/-- `M ↦ (I ⊗ ⟨b|) M (· ⊗ |0⟩)`. -/
noncomputable def parOut (b : F2) :
    Matrix (κ ⊕ Unit → F2) (κ ⊕ Unit → F2) ℂ →ₗ[ℂ] Matrix (κ → F2) (κ → F2) ℂ where
  toFun M := measZ (fun _ : Unit => b) * M * embed2 ancZero
  map_add' M M' := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' c M := by rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

/-- **The parity check of Figure 12.4 as a circuit** for the measurement record `b`: an ancilla
in `|0⟩`, `CNOT`s from the cat qubits `i` and `j` to the ancilla and the `Z` measurement of the
ancilla with record `b`; every preparation, gate and measurement is a location. The value is the
Kraus operator on the cat qubits. -/
noncomputable def parityCircuit (i j : κ) (b : F2) :
    LocGadget (κ ⊕ Unit) ParLoc (Matrix (κ → F2) (κ → F2) ℂ) where
  supp := parSupp i j
  eval := (parOut b).compMultilinearMap (parBody i j)

/-- The measured operator `Z_i Z_j`. -/
def zzPauli (i j : κ) : Pauli κ := Pauli.Z i * Pauli.Z j

theorem zzPauli_isHermitian (i j : κ) : (zzPauli i j).IsHermitian :=
  (Pauli.isHermitian_Z i).mul (Pauli.isHermitian_Z j) (Pauli.commute_iff.2 (by
    rw [Symp.form_eq_add]
    simp))

theorem toSymp_zzPauli (i j : κ) : (zzPauli i j).toSymp = zz i j := by
  apply Symp.ext_xz <;> funext k <;> simp [zzPauli, zz, GenPauli.toSymp]

/-- **The ideal parity check**: the record `b` keeps the part of the cat state of parity `b` on
the qubits `i`, `j`, that is the projection onto the eigenvalue `(-1)^b` of `Z_i Z_j`. -/
theorem parity_ideal (i j : κ) (b : F2) (χ : (κ → F2) → ℂ) :
    measZ (fun _ : Unit => b) *ᵥ (cnotM (Sum.inl j) (Sum.inr ()) *ᵥ
      (cnotM (Sum.inl i) (Sum.inr ()) *ᵥ tensor (Equiv.refl (κ ⊕ Unit)) χ ancZero)) =
      pauliProj (zzPauli i j) b *ᵥ χ := by
  funext d
  rw [measZ_mulVec, cnotM, cnotM, permMat_mulVec, permMat_mulVec, Function.comp_apply,
    Function.comp_apply, pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec,
    Matrix.smul_mulVec, Pi.smul_apply, Pi.add_apply, Pi.smul_apply, toMatrix_mulVec_apply]
  simp only [tensor, Equiv.refl_apply, cnotQ, Pi.add_apply, Sum.elim_inl, Pi.single_apply,
    reduceCtorEq, ↓reduceIte, add_zero, ancZero, zzPauli, GenPauli.mul_phase, GenPauli.mul_x,
    GenPauli.mul_z, GenPauli.Z_x, GenPauli.Z_z, GenPauli.Z_phase, smul_eq_mul, Sum.elim_inr,
    dotProduct_zero, map_zero, AddChar.map_zero_eq_one, one_mul, add_dotProduct,
    single_dotProduct]
  have hsg : sgn b * sgn (d i + d j) = sgn (b + d j + d i) := by
    rw [← sgn_add]
    congr 1
    ring
  rw [← mul_assoc, hsg]
  by_cases hz : b + d j + d i = 0
  · have hf : (fun _ : Unit => b + d j + d i) = 0 := funext fun _ => hz
    rw [ite_eq_left_of_eq_true _ _ (eq_true hf), hz, sgn_zero]
    ring
  · have h1 : b + d j + d i = 1 := F2.eq_one_of_ne_zero hz
    have hf : ¬ (fun _ : Unit => b + d j + d i) = 0 := fun h => hz (congrFun h ())
    rw [ite_eq_right_of_eq_false _ _ (eq_false hf), h1, sgn_one]
    ring

omit [Fintype κ] in
theorem card_parLoc (Φ : Finset ParLoc) :
    Φ.card = (if Sum.inl () ∈ Φ then 1 else 0) + (if Sum.inr (Sum.inl ()) ∈ Φ then 1 else 0) +
      (if Sum.inr (Sum.inr (Sum.inl ())) ∈ Φ then 1 else 0) +
        (if Sum.inr (Sum.inr (Sum.inr ())) ∈ Φ then 1 else 0) := by
  have h : Φ.card = ∑ l : ParLoc, if l ∈ Φ then 1 else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.card_eq_sum_ones]
  rw [h]
  simp only [Fintype.sum_sum_type, Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit,
    add_assoc]

/-- **The Pauli branches of the parity-check circuit realize the frame parity check**
`PauliFrame.parityCheck` (Figure 12.4) with as many faults as faulty locations, for the projectors
of the ideal measurement of `Z_i Z_j` and the measurement record `b`. -/
theorem parityCircuit_realizesStep (i j : κ) (b : F2) {Φ : Finset ParLoc}
    {Pf : ParLoc → Pauli (κ ⊕ Unit)} (hPf : (parityCircuit i j b).IsPauliFault Φ Pf) :
    RealizesStep (parityCheck i j) (pauliProj (zzPauli i j)) Φ.card b
      ((parityCircuit i j b).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  have hzero : ∀ (l : ParLoc) (q : κ ⊕ Unit), q ∉ parSupp i j l →
      (Pf l).x q = 0 ∧ (Pf l).z q = 0 := by
    intro l q hq
    by_cases hl : l ∈ Φ
    · by_contra hne
      exact hq (hPf1 l hl (by rw [GenPauli.mem_support]; tauto))
    · rw [hPf2 l hl]
      exact ⟨rfl, rfl⟩
  set P0 := Pf (Sum.inl ())
  set G1 := Pf (Sum.inr (Sum.inl ()))
  set G2 := Pf (Sum.inr (Sum.inr (Sum.inl ())))
  set M3 := Pf (Sum.inr (Sum.inr (Sum.inr ())))
  have hP0 : ∀ k, P0.x (Sum.inl k) = 0 ∧ P0.z (Sum.inl k) = 0 := fun k =>
    hzero _ _ (by simp [parSupp])
  have hG1 : ∀ k, k ≠ i → G1.x (Sum.inl k) = 0 ∧ G1.z (Sum.inl k) = 0 := fun k hk =>
    hzero _ _ (by simp [parSupp, hk])
  have hG2 : ∀ k, k ≠ j → G2.x (Sum.inl k) = 0 ∧ G2.z (Sum.inl k) = 0 := fun k hk =>
    hzero _ _ (by simp [parSupp, hk])
  have hM3 : ∀ k, M3.x (Sum.inl k) = 0 ∧ M3.z (Sum.inl k) = 0 := fun k =>
    hzero _ _ (by simp [parSupp])
  -- the frame branch and its number of faults
  set ψ : ParityFaults := ⟨(P0.x (Sum.inr ()), P0.z (Sum.inr ())),
    (G1.x (Sum.inl i), G1.z (Sum.inl i)), (G1.x (Sum.inr ()), G1.z (Sum.inr ())),
    (G2.x (Sum.inl j), G2.z (Sum.inl j)), (G2.x (Sum.inr ()), G2.z (Sum.inr ())),
    M3.x (Sum.inr ())⟩ with hψdef
  have hone : ∀ l, l ∉ Φ → ∀ q, (Pf l).x q = 0 ∧ (Pf l).z q = 0 := fun l hl q => by
    rw [hPf2 l hl]
    exact ⟨rfl, rfl⟩
  have hcount : (parityCheck i j).faults ψ ≤ Φ.card := by
    rw [card_parLoc]
    change ParityFaults.count ψ ≤ _
    unfold ParityFaults.count
    have e0 : (if ψ.prep = 0 then 0 else 1) ≤ if Sum.inl () ∈ Φ then 1 else 0 := by
      by_cases h : Sum.inl () ∈ Φ
      · simp only [h, ↓reduceIte]
        split_ifs <;> omega
      · have := hone _ h (Sum.inr ())
        simp only [h, ↓reduceIte, hψdef, Prod.mk_eq_zero]
        exact le_of_eq (ite_eq_left_of_eq_true _ _ (eq_true this))
    have e1 : (if ψ.cnot₁Cat = 0 ∧ ψ.cnot₁Anc = 0 then 0 else 1) ≤
        if Sum.inr (Sum.inl ()) ∈ Φ then 1 else 0 := by
      by_cases h : Sum.inr (Sum.inl ()) ∈ Φ
      · simp only [h, ↓reduceIte]
        split_ifs <;> omega
      · have h1 := hone _ h (Sum.inl i)
        have h2 := hone _ h (Sum.inr ())
        simp only [h, ↓reduceIte, hψdef, Prod.mk_eq_zero]
        exact le_of_eq (ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩))
    have e2 : (if ψ.cnot₂Cat = 0 ∧ ψ.cnot₂Anc = 0 then 0 else 1) ≤
        if Sum.inr (Sum.inr (Sum.inl ())) ∈ Φ then 1 else 0 := by
      by_cases h : Sum.inr (Sum.inr (Sum.inl ())) ∈ Φ
      · simp only [h, ↓reduceIte]
        split_ifs <;> omega
      · have h1 := hone _ h (Sum.inl j)
        have h2 := hone _ h (Sum.inr ())
        simp only [h, ↓reduceIte, hψdef, Prod.mk_eq_zero]
        exact le_of_eq (ite_eq_left_of_eq_true _ _ (eq_true ⟨h1, h2⟩))
    have e3 : (if ψ.meas = 0 then 0 else 1) ≤
        if Sum.inr (Sum.inr (Sum.inr ())) ∈ Φ then 1 else 0 := by
      by_cases h : Sum.inr (Sum.inr (Sum.inr ())) ∈ Φ
      · simp only [h, ↓reduceIte]
        split_ifs <;> omega
      · have := hone _ h (Sum.inr ())
        simp only [h, ↓reduceIte, hψdef]
        exact le_of_eq (ite_eq_left_of_eq_true _ _ (eq_true this.1))
    omega
  -- the value of the branch
  have hval : (parityCircuit i j b).pauliBranch Pf =
      measZ (fun _ : Unit => b) * (Pauli.toMatrix M3 * 1 * (Pauli.toMatrix G2 *
        cnotM (Sum.inl j) (Sum.inr ())) * (Pauli.toMatrix G1 * cnotM (Sum.inl i) (Sum.inr ())) *
          (Pauli.toMatrix P0 * 1)) * embed2 ancZero := by
    simp only [LocGadget.pauliBranch, parityCircuit, parOut, LinearMap.compMultilinearMap_apply,
      LinearMap.coe_mk, AddHom.coe_mk, parBody, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
      LinearMap.mul_apply', slayer_apply]
    rfl
  have hij : (Sum.inl i : κ ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  have hjj : (Sum.inl j : κ ⊕ Unit) ≠ Sum.inr () := Sum.inl_ne_inr
  intro E
  set T := M3 * (G2 * cnotConjQ (Sum.inl j) (Sum.inr ()) (G1 * cnotConjQ (Sum.inl i) (Sum.inr ())
    (P0 * glueP (Equiv.refl (κ ⊕ Unit)) E (1 : Pauli Unit)))) with hTdef
  refine ⟨ψ, hcount, Pauli.phaseChar T.phase *
    sgn ((fun u => T.z (Sum.inr u)) ⬝ᵥ ((fun _ : Unit => b) + fun u => T.x (Sum.inr u))),
    fun χ => ?_⟩
  have hg := toMatrix_glueP_mulVec_tensor (Equiv.refl (κ ⊕ Unit)) E (P₂ := (1 : Pauli Unit)) rfl
    χ ancZero
  rw [map_one, Matrix.one_mulVec] at hg
  have hrec : ((fun _ : Unit => b) + fun u => T.x (Sum.inr u)) =
      fun _ : Unit => b + T.x (Sum.inr ()) := by
    funext u
    cases u
    rfl
  rw [hval, ← Matrix.mulVec_mulVec, embed2_mulVec, hg]
  simp only [Matrix.mul_one, ← Matrix.mulVec_mulVec]
  rw [toMatrix_mulVec_toMatrix P0, cnotM_mulVec_toMatrix hij, toMatrix_mulVec_toMatrix G1,
    cnotM_mulVec_toMatrix hjj, toMatrix_mulVec_toMatrix G2, toMatrix_mulVec_toMatrix M3,
    measZ_mulVec_toMatrix, ← hTdef, hrec, parity_ideal]
  have hframe : pullP0 Sum.inl T = GenPauli.ofSymp ((parityCheck i j).out E.toSymp ψ) := by
    rw [parityCheck_out]
    ext k
    · simp only [pullP0_x, Function.comp_apply, hTdef, GenPauli.mul_x, Pi.add_apply, cnotConjQ,
        cnotQ, glueP, Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Pi.single_apply,
        reduceCtorEq, ↓reduceIte, add_zero, GenPauli.ofSymp_x, map_add, map_smul,
        GenPauli.x_toSymp, x_pt, hψdef, (hM3 k).1, (hP0 k).1, zero_add, zz,
        Symp.x_mk, smul_zero, Prod.fst_add]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj; simp only [↓reduceIte]; ring
      · subst hki; simp only [hkj, ↓reduceIte, (hG2 k hkj).1]; ring
      · subst hkj; simp only [hki, ↓reduceIte, (hG1 k hki).1]; ring
      · simp only [hki, hkj, ↓reduceIte, (hG1 k hki).1, (hG2 k hkj).1]; ring
    · simp only [pullP0_z, Function.comp_apply, hTdef, GenPauli.mul_z, Pi.add_apply, cnotConjQ,
        cnotAdjQ, glueP, Equiv.refl_symm, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr,
        Pi.single_apply, Sum.inl.injEq, reduceCtorEq, ↓reduceIte, add_zero, GenPauli.ofSymp_z,
        map_add, map_smul, GenPauli.z_toSymp, z_pt, hψdef, (hM3 k).2, (hP0 k).2, zero_add, zz,
        Symp.z_mk, Prod.snd_add, Pi.smul_apply, smul_eq_mul, GenPauli.one_z, Pi.zero_apply]
      by_cases hki : k = i <;> by_cases hkj : k = j
      · subst hki; subst hkj; simp only [↓reduceIte]; f2_ring
      · subst hki; simp only [hkj, ↓reduceIte, (hG2 k hkj).2]; f2_ring
      · subst hkj; simp only [hki, ↓reduceIte, (hG1 k hki).2]; f2_ring
      · simp only [hki, hkj, ↓reduceIte, (hG1 k hki).2, (hG2 k hkj).2]; f2_ring
    · rfl
  have hbit : T.x (Sum.inr ()) = (parityCheck i j).bit E.toSymp ψ := by
    rw [parityCheck_bit]
    simp only [hTdef, GenPauli.mul_x, Pi.add_apply, cnotConjQ, cnotQ, glueP, Equiv.refl_symm,
      Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr, Pi.single_apply, reduceCtorEq, ↓reduceIte,
      add_zero, GenPauli.one_x, Pi.zero_apply, GenPauli.x_toSymp, hψdef, (hP0 i).1, (hP0 j).1,
      zero_add]
    by_cases hji : j = i
    · subst hji; simp only [↓reduceIte]; f2_ring
    · simp only [hji, ↓reduceIte, (hG1 j hji).1]; f2_ring
  rw [hframe, hbit]
  rfl

end Parity

/-! ### Section 12.1.3: verification by repeated parity checks, in Hilbert space -/

section Verify

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The cat state is fixed by every `Z_a Z_c`. -/
theorem toMatrix_zzPauli_catVec (a c : κ) :
    Pauli.toMatrix (zzPauli a c) *ᵥ catVec κ = catVec κ := by
  funext s
  rw [toMatrix_mulVec_apply]
  simp only [zzPauli, GenPauli.mul_phase, GenPauli.mul_x, GenPauli.mul_z, GenPauli.Z_x,
    GenPauli.Z_z, GenPauli.Z_phase, add_zero, dotProduct_zero, map_zero, AddChar.map_zero_eq_one,
    one_mul, add_dotProduct, single_dotProduct, catVec, Pi.add_apply, Pi.single_apply]
  by_cases h0 : s = 0
  · simp [h0]
  · by_cases h1 : s = 1
    · subst h1
      simp only [Pi.one_apply, f2_add_self, sgn_zero, one_mul]
    · simp [h0, h1]

/-- The projector of the ideal measurement of `Z_a Z_c` keeps the cat state for the outcome `0`
and annihilates it for the outcome `1`. -/
theorem pauliProj_zzPauli_catVec (a c : κ) (β : F2) :
    pauliProj (zzPauli a c) β *ᵥ catVec κ = if β = 0 then catVec κ else 0 := by
  rw [pauliProj, Matrix.smul_mulVec, Matrix.add_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec,
    toMatrix_zzPauli_catVec]
  rcases F2.eq_zero_or_eq_one β with rfl | rfl
  · rw [sgn_zero, one_smul, ← two_smul ℂ, smul_smul]
    norm_num
  · rw [sgn_one, neg_one_smul, add_neg_cancel, smul_zero]
    rfl

/-- The checks of one round applied in turn to a state. -/
def roundApply (K : ℕ → Matrix (κ → F2) (κ → F2) ℂ) (w : (κ → F2) → ℂ) :
    ℕ → (κ → F2) → ℂ
  | 0 => w
  | j + 1 => K j *ᵥ roundApply K w j

/-- `t` rounds of `m` checks applied in turn to a state. -/
def allApply (m : ℕ) (K : ℕ → ℕ → Matrix (κ → F2) (κ → F2) ℂ) (w : (κ → F2) → ℂ) :
    ℕ → (κ → F2) → ℂ
  | 0 => w
  | i + 1 => roundApply (K i) (allApply m K w i) m

theorem roundApply_smul (K : ℕ → Matrix (κ → F2) (κ → F2) ℂ) (c : ℂ) (w : (κ → F2) → ℂ)
    (j : ℕ) : roundApply K (c • w) j = c • roundApply K w j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change K j *ᵥ roundApply K (c • w) j = c • (K j *ᵥ roundApply K w j)
    rw [ih, Matrix.mulVec_smul]

theorem roundTraj_congr {ι : Type*} [Fintype ι] {Ψ : ℕ → Type*}
    {G : (j : ℕ) → StepGadget ι (Ψ j)} {e : Symp ι F2} {ψ ψ' : (j : ℕ) → Ψ j} (j : ℕ)
    (h : ∀ i < j, ψ i = ψ' i) : roundTraj G e ψ j = roundTraj G e ψ' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    change (G j).out (roundTraj G e ψ j) (ψ j) = (G j).out (roundTraj G e ψ' j) (ψ' j)
    rw [ih fun i hi => h i (by omega), h j (by omega)]

theorem shorTraj_congr {ι : Type*} [Fintype ι] {Ψ : ℕ → Type*}
    {G : (j : ℕ) → StepGadget ι (Ψ j)} {m : ℕ} {e : Symp ι F2} {ψ ψ' : ℕ → (j : ℕ) → Ψ j}
    (i : ℕ) (h : ∀ i' < i, ψ i' = ψ' i') : shorTraj G m e ψ i = shorTraj G m e ψ' i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change roundTraj G (shorTraj G m e ψ i) (ψ i) m = roundTraj G (shorTraj G m e ψ' i) (ψ' i) m
    rw [ih fun i' hi' => h i' (by omega), h i (by omega)]

end Verify

section VerifyFin

variable {n : ℕ}

/-- **One round of parity checks on a Pauli branch.** If the `j`-th check realizes the frame check
`chainChecks n j` with record `0`, the round maps the frame state `v · cat` to an amplitude times
the frame state of the round trajectory, and the amplitude vanishes unless every check of the
round reports `0` in the frame model. -/
theorem roundApply_frame {K : ℕ → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ}
    {s : ℕ → ℕ}
    (hK : ∀ j < n, RealizesStep (chainChecks n j)
      (pauliProj (zzPauli (chainLo n j) (chainHi n j))) (s j) 0 (K j))
    (v : Symp (Fin (n + 1)) F2) (j : ℕ) (hj : j ≤ n) :
    ∃ ρ : ℕ → ParityFaults, (∀ j' < j, (ρ j').count ≤ s j') ∧ ∃ c : ℂ,
      (c ≠ 0 → ∀ j' < j, (chainChecks n j').bit (roundTraj (chainChecks n) v ρ j') (ρ j') = 0) ∧
        roundApply K (frameState v (catVec (Fin (n + 1)))) j =
          c • frameState (roundTraj (chainChecks n) v ρ j) (catVec (Fin (n + 1))) := by
  induction j with
  | zero => exact ⟨fun _ => ParityFaults.none, fun j' hj' => absurd hj' (Nat.not_lt_zero _), 1,
      fun _ j' hj' => absurd hj' (Nat.not_lt_zero _), by rw [one_smul]; rfl⟩
  | succ j ih =>
    obtain ⟨ρ, hρ, c, hc, hval⟩ := ih (by omega)
    set w := roundTraj (chainChecks n) v ρ j
    obtain ⟨ψ, hψ, c', hc'⟩ := hK j (by omega) (GenPauli.ofSymp w)
    rw [GenPauli.toSymp_ofSymp] at hc'
    set ρ' := Function.update ρ j ψ
    have hT : ∀ i ≤ j, roundTraj (chainChecks n) v ρ' i = roundTraj (chainChecks n) v ρ i :=
      fun i hi => roundTraj_congr i fun i' hi' => Function.update_of_ne (by omega) _ _
    have hρ'j : ρ' j = ψ := Function.update_self _ _ _
    set β := (chainChecks n j).bit w ψ
    refine ⟨ρ', fun j' hj' => ?_, c * c' * (if β = 0 then 1 else 0), fun hc0 j' hj' => ?_, ?_⟩
    · rcases Nat.lt_or_ge j' j with h | h
      · rw [show ρ' j' = ρ j' from Function.update_of_ne (by omega) _ _]
        exact hρ j' h
      · rw [show j' = j by omega, hρ'j]
        exact hψ
    · have hc1 : c ≠ 0 := fun h0 => hc0 (by rw [h0]; ring)
      have hβ : β = 0 := by
        by_contra h
        exact hc0 (by rw [ite_eq_right_of_eq_false _ _ (eq_false h), mul_zero])
      rcases Nat.lt_or_ge j' j with h | h
      · rw [hT j' h.le, show ρ' j' = ρ j' from Function.update_of_ne (by omega) _ _]
        exact hc hc1 j' h
      · rw [show j' = j by omega, hT j le_rfl, hρ'j]
        exact hβ
    · change K j *ᵥ roundApply K _ j = _
      have hT' : roundTraj (chainChecks n) v ρ' (j + 1) = (chainChecks n j).out w ψ := by
        change (chainChecks n j).out (roundTraj (chainChecks n) v ρ' j) (ρ' j) = _
        rw [hT j le_rfl, hρ'j]
      rw [hval, Matrix.mulVec_smul, frameState, hc', zero_add, pauliProj_zzPauli_catVec, hT',
        smul_smul]
      split_ifs with h
      · rw [mul_one]
      · simp [frameState]

/-- **`t` rounds of parity checks on a Pauli branch.** -/
theorem allApply_frame {K : ℕ → ℕ → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ}
    {s : ℕ → ℕ → ℕ} (e : Symp (Fin (n + 1)) F2) (i : ℕ)
    (hK : ∀ i' < i, ∀ j < n, RealizesStep (chainChecks n j)
      (pauliProj (zzPauli (chainLo n j) (chainHi n j))) (s i' j) 0 (K i' j)) :
    ∃ ρ : ℕ → ℕ → ParityFaults,
      (∀ i' < i, roundFaults (chainChecks n) n (ρ i') ≤ ∑ j ∈ range n, s i' j) ∧ ∃ c : ℂ,
      (c ≠ 0 → ∀ i' < i, shorSynd (chainChecks n) n e ρ i' = 0) ∧
        allApply n K (frameState e (catVec (Fin (n + 1)))) i =
          c • frameState (shorTraj (chainChecks n) n e ρ i) (catVec (Fin (n + 1))) := by
  induction i with
  | zero => exact ⟨fun _ _ => ParityFaults.none, fun i' hi' => absurd hi' (Nat.not_lt_zero _), 1,
      fun _ i' hi' => absurd hi' (Nat.not_lt_zero _), by rw [one_smul]; rfl⟩
  | succ i ih =>
    obtain ⟨ρ, hρ, c, hc, hval⟩ := ih fun i' hi' => hK i' (by omega)
    set w := shorTraj (chainChecks n) n e ρ i
    obtain ⟨σ, hσ, c', hc', hval'⟩ := roundApply_frame (hK i (by omega)) w n le_rfl
    set ρ' := Function.update ρ i σ
    have hT : ∀ i'' ≤ i, shorTraj (chainChecks n) n e ρ' i'' = shorTraj (chainChecks n) n e ρ i'' :=
      fun i'' hi'' => shorTraj_congr i'' fun i' hi' => Function.update_of_ne (by omega) _ _
    have hρ'i : ρ' i = σ := Function.update_self _ _ _
    refine ⟨ρ', fun i' hi' => ?_, c * c', fun hc0 i' hi' => ?_, ?_⟩
    · rcases Nat.lt_or_ge i' i with h | h
      · rw [show ρ' i' = ρ i' from Function.update_of_ne (by omega) _ _]
        exact hρ i' h
      · rw [show i' = i by omega, hρ'i, roundFaults]
        exact Finset.sum_le_sum fun j hj => hσ j (Finset.mem_range.1 hj)
    · rcases Nat.lt_or_ge i' i with h | h
      · rw [shorSynd, hT i' h.le, show ρ' i' = ρ i' from Function.update_of_ne (by omega) _ _]
        exact hc (fun h0 => hc0 (by rw [h0, zero_mul])) i' h
      · rw [show i' = i by omega, shorSynd, hT i le_rfl, hρ'i]
        funext j
        exact hc' (fun h0 => hc0 (by rw [h0, mul_zero])) j j.isLt
    · change roundApply (K i) (allApply n K _ i) n = _
      have hT' : shorTraj (chainChecks n) n e ρ' (i + 1) = roundTraj (chainChecks n) w σ n := by
        change roundTraj (chainChecks n) (shorTraj (chainChecks n) n e ρ' i) (ρ' i) n = _
        rw [hT i le_rfl, hρ'i]
      rw [hval, roundApply_smul, hval', hT', smul_smul]

theorem allApply_smul (K : ℕ → ℕ → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ) (c : ℂ)
    (w : (Fin (n + 1) → F2) → ℂ) (i : ℕ) : allApply n K (c • w) i = c • allApply n K w i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change roundApply (K i) (allApply n K (c • w) i) n = c • roundApply (K i) (allApply n K w i) n
    rw [ih, roundApply_smul]

/-- The fault-free branch of the verification of an encoder whose fault-free output is exact
stays exact and is accepted. -/
theorem noneAccepted {Φe : Type*} {E : PrepGadget (Fin (n + 1)) Φe} {φ0 : Φe}
    (h0 : E.out φ0 = 0) (t : ℕ) :
    (⟨φ0, fun _ _ => ParityFaults.none⟩ : DetectFaults Φe (fun _ => ParityFaults)).Accepted E
      (chainChecks n) n t := by
  have hround : ∀ k, roundTraj (chainChecks n) 0 (fun _ => ParityFaults.none) k = 0 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      change (chainChecks n k).out (roundTraj (chainChecks n) 0 _ k) ParityFaults.none = 0
      rw [ih, chainChecks, parityCheck_out_none]
  have hshor : ∀ i, shorTraj (chainChecks n) n (E.out φ0) (fun _ _ => ParityFaults.none) i = 0 := by
    intro i
    induction i with
    | zero => exact h0
    | succ i ih =>
      change roundTraj (chainChecks n) (shorTraj _ _ _ _ i) _ n = 0
      rw [ih]
      exact hround n
  intro i _
  funext j
  change (chainChecks n j).bit (roundTraj (chainChecks n) _ _ j) ParityFaults.none = 0
  have hr : ∀ k, roundTraj (chainChecks n)
      (shorTraj (chainChecks n) n (E.out φ0) (fun _ _ => ParityFaults.none) i)
        (fun _ => ParityFaults.none) k = 0 := by
    intro k
    rw [hshor i]
    exact hround k
  rw [hr, chainChecks, parityCheck_bit_none]
  simp

/-- **The verified preparation on a Pauli branch realizes the frame verified preparation**
(`PauliFrame.detectPrep` with the parity checks of Figure 12.4). Let the encoder output be a
multiple of the frame state `E.out φe · cat` and let the `j`-th check of every round realize the
frame check `chainChecks n j` with record `0` (accepted). Then the post-selected state realizes the
frame verified preparation with the faults of the encoder branch and of the checks. -/
theorem allApply_realizesPrep {Φe : Type*} {E : PrepGadget (Fin (n + 1)) Φe}
    {K : ℕ → ℕ → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ} {s : ℕ → ℕ → ℕ}
    {φ0 : Φe} (h00 : E.faults φ0 = 0) (h0 : E.out φ0 = 0) (φe : Φe) (cE : ℂ) (t : ℕ)
    (hK : ∀ i < t, ∀ j < n, RealizesStep (chainChecks n j)
      (pauliProj (zzPauli (chainLo n j) (chainHi n j))) (s i j) 0 (K i j)) :
    RealizesPrep (detectPrep E (chainChecks n) n t)
      (E.faults φe + ∑ i ∈ range t, ∑ j ∈ range n, s i j) (catVec (Fin (n + 1)))
      (allApply n K (cE • frameState (E.out φe) (catVec (Fin (n + 1)))) t) := by
  obtain ⟨ρ, hρ, c, hc, hval⟩ := allApply_frame (E.out φe) t hK
  by_cases hc0 : c = 0
  · refine ⟨⟨⟨φ0, fun _ _ => ParityFaults.none⟩, noneAccepted h0 t⟩, ?_, 0, ?_⟩
    · change E.faults φ0 + ∑ i ∈ range t, roundFaults (chainChecks n) n _ ≤ _
      rw [h00, zero_add]
      refine (Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_).le.trans
        (Nat.zero_le _)
      change ParityFaults.count ParityFaults.none = 0
      simp [ParityFaults.count, ParityFaults.none]
    · rw [allApply_smul, hval, hc0, zero_smul, smul_zero, zero_smul]
  · refine ⟨⟨⟨φe, ρ⟩, fun i hi => hc hc0 i hi⟩, ?_, cE * c, ?_⟩
    · change E.faults φe + ∑ i ∈ range t, roundFaults (chainChecks n) n (ρ i) ≤ _
      exact Nat.add_le_add_left (Finset.sum_le_sum fun i hi => hρ i (Finset.mem_range.1 hi)) _
    · rw [allApply_smul, hval, smul_smul]
      rfl

/-- The cat state lies in the code space of the stabilizer of the cat state. -/
theorem catVec_mem_codeSpace : catVec (Fin (n + 1)) ∈ (Gadget.catStab (n + 1)).codeSpace := by
  have h : catVec (Fin (n + 1)) = ((Real.sqrt 2 : ℝ) : ℂ) • Gadget.catState (n + 1) := by
    funext x
    have hs : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)).ne'
    rw [Pi.smul_apply, smul_eq_mul, Gadget.catState_apply, ← mul_assoc, mul_inv_cancel₀ hs,
      one_mul]
    simp only [catVec, Pi.add_apply, Pi.single_apply]
    rfl
  rw [h]
  exact Submodule.smul_mem _ _ (Gadget.catState_mem_codeSpace _)

/-- **Equation (12.6) for a Pauli branch, in Hilbert space.** A state realizing the frame verified
preparation with `s ≤ t` faults, for an encoder that is exact when fault-free, is `F (|0…0⟩ +
|1…1⟩)` up to the cat stabilizer with `wt F ≤ s`: it lies in the `s`-filter space of the cat
code. -/
theorem realizesPrep_mem_errorSpace {Φe : Type*} {E : PrepGadget (Fin (n + 1)) Φe} {t s : ℕ}
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ catHat (Fin (n + 1))) (hst : s ≤ t)
    {ψ : (Fin (n + 1) → F2) → ℂ}
    (h : RealizesPrep (detectPrep E (chainChecks n) n t) s (catVec (Fin (n + 1))) ψ) :
    ψ ∈ (Gadget.catStab (n + 1)).errorSpace s := by
  obtain ⟨φ, hφ, c, rfl⟩ := h
  have hd := catDetect_decodes (G := chainChecks n) (fun _ => parityCheck_isMeasStep _ _ t) hE φ
    (hφ.trans hst)
  have hP := hd.passesFilter catHat_le_dual (Submodule.zero_mem _)
  rw [← hat_catStab,
    ← GenPauli.toSymp_ofSymp (φ := F2.toPhase) ((detectPrep E (chainChecks n) n t).out φ)] at hP
  exact Submodule.smul_mem _ c ((Gadget.catStab (n + 1)).errorSpace_mono hφ
    (passesFilter_toMatrix_mulVec_mem_errorSpace hP catVec_mem_codeSpace))

/-- `(M, v) ↦ M v`, bilinear. -/
noncomputable def mulVecBil {X : Type*} [Fintype X] :
    Matrix X X ℂ →ₗ[ℂ] (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  LinearMap.mk₂ ℂ (fun M v => M *ᵥ v) (fun _ _ _ => Matrix.add_mulVec _ _ _)
    (fun _ _ _ => Matrix.smul_mulVec _ _ _) (fun _ _ _ => Matrix.mulVec_add _ _ _)
    (fun _ _ _ => Matrix.mulVec_smul _ _ _)

theorem roundApply_congr {κ : Type*} [Fintype κ] [DecidableEq κ]
    {K K' : ℕ → Matrix (κ → F2) (κ → F2) ℂ} (w : (κ → F2) → ℂ) (m : ℕ)
    (h : ∀ j < m, K j = K' j) : roundApply K w m = roundApply K' w m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change K m *ᵥ roundApply K w m = K' m *ᵥ roundApply K' w m
    rw [ih fun j hj => h j (by omega), h m (by omega)]

/-- **Corollary 10.2 for a round of checks**: if every check lies in the span of a set of branches
and the input in the span of a set of states, the output lies in the span of the outputs of the
branches. -/
theorem roundApply_mem_span {κ : Type*} [Fintype κ] [DecidableEq κ]
    (S : ℕ → Set (Matrix (κ → F2) (κ → F2) ℂ)) (W : Set ((κ → F2) → ℂ))
    {K : ℕ → Matrix (κ → F2) (κ → F2) ℂ} (hK : ∀ j, K j ∈ Submodule.span ℂ (S j))
    {w : (κ → F2) → ℂ} (hw : w ∈ Submodule.span ℂ W) (m : ℕ) :
    roundApply K w m ∈ Submodule.span ℂ {x | ∃ (K' : ℕ → Matrix (κ → F2) (κ → F2) ℂ) (w' : _),
      (∀ j < m, K' j ∈ S j) ∧ w' ∈ W ∧ x = roundApply K' w' m} := by
  induction m with
  | zero =>
    refine Submodule.span_mono (fun x hx => ?_) hw
    exact ⟨K, x, fun j hj => absurd hj (Nat.not_lt_zero _), hx, rfl⟩
  | succ m ih =>
    have h1 := Submodule.apply_mem_map₂ mulVecBil (hK m) ih
    rw [Submodule.map₂_span_span] at h1
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨M, hM, _, ⟨K', w', hK', hw', rfl⟩, rfl⟩
    refine ⟨Function.update K' m M, w', fun j hj => ?_, hw', ?_⟩
    · rcases Nat.lt_or_ge j m with h | h
      · rw [Function.update_of_ne (by omega)]
        exact hK' j h
      · rw [show j = m by omega, Function.update_self]
        exact hM
    · change M *ᵥ roundApply K' w' m = Function.update K' m M m *ᵥ
        roundApply (Function.update K' m M) w' m
      rw [Function.update_self, roundApply_congr (K := Function.update K' m M) (K' := K') w' m
        fun j hj => Function.update_of_ne (by omega) _ _]

theorem allApply_congr {K K' : ℕ → ℕ → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ}
    (ψ : (Fin (n + 1) → F2) → ℂ) (t : ℕ) (h : ∀ i < t, K i = K' i) :
    allApply n K ψ t = allApply n K' ψ t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change roundApply (K t) (allApply n K ψ t) n = roundApply (K' t) (allApply n K' ψ t) n
    rw [ih fun i hi => h i (by omega), h t (by omega)]

/-- **Corollary 10.2 for all the rounds of checks.** -/
theorem allApply_mem_span (S : ℕ → ℕ → Set (Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ))
    (T : Set ((Fin (n + 1) → F2) → ℂ))
    {K : ℕ → ℕ → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ}
    (hK : ∀ i j, K i j ∈ Submodule.span ℂ (S i j)) {ψ : (Fin (n + 1) → F2) → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ T) (t : ℕ) :
    allApply n K ψ t ∈ Submodule.span ℂ {x | ∃ (K' : ℕ → ℕ → Matrix _ _ ℂ) (ψ' : _),
      (∀ i < t, ∀ j < n, K' i j ∈ S i j) ∧ ψ' ∈ T ∧ x = allApply n K' ψ' t} := by
  induction t with
  | zero =>
    refine Submodule.span_mono (fun x hx => ?_) hψ
    exact ⟨K, x, fun i hi => absurd hi (Nat.not_lt_zero _), hx, rfl⟩
  | succ t ih =>
    have h1 := roundApply_mem_span (S t) _ (hK t) ih n
    refine Submodule.span_mono ?_ h1
    rintro _ ⟨K'', w', hK'', ⟨K', ψ', hK', hψ', rfl⟩, rfl⟩
    refine ⟨Function.update K' t K'', ψ', fun i hi j hj => ?_, hψ', ?_⟩
    · rcases Nat.lt_or_ge i t with h | h
      · rw [Function.update_of_ne (by omega)]
        exact hK' i h j hj
      · rw [show i = t by omega, Function.update_self]
        exact hK'' j hj
    · change roundApply K'' (allApply n K' ψ' t) n = roundApply (Function.update K' t K'' t)
        (allApply n (Function.update K' t K'') ψ' t) n
      have hA : allApply n K' ψ' t = allApply n (Function.update K' t K'') ψ' t :=
        (allApply_congr ψ' t fun i hi => Function.update_of_ne (by omega) _ _).symm
      rw [Function.update_self, hA]

/-- **Equation (12.6) in Hilbert space: the verified cat state, arbitrary faults** (Gottesman,
Section 12.1.3). Let `Pe` be an encoder circuit for the `(n + 1)`-qubit cat state whose Pauli
branches realize a frame encoder that is exact when fault-free (e.g. Figure 12.3a or the ideal
preparation), followed by `t` rounds of the parity checks of Figure 12.4 on the adjacent pairs,
each check post-selected on the record `0`. For every family of fault operators of the encoder
and of the checks (arbitrary operators on the qubits of the faulty locations) with `s ≤ t` faulty
locations in total, the post-selected state lies in the `s`-filter space of the cat code: it is
`F (|0…0⟩ + |1…1⟩)` with `wt F ≤ s`, up to superposition. -/
theorem verifiedCat_hilbert_mem_errorSpace {Le Φe : Type*} [Finite Le]
    {E : PrepGadget (Fin (n + 1)) Φe} (Pe : LocGadget (Fin (n + 1)) Le ((Fin (n + 1) → F2) → ℂ))
    (hPe : ∀ (Ψ : Finset Le) (Pf : Le → Pauli (Fin (n + 1))), Pe.IsPauliFault Ψ Pf →
      RealizesPrep E Ψ.card (catVec (Fin (n + 1))) (Pe.pauliBranch Pf))
    (hE : ∀ φ, E.faults φ = 0 → E.out φ ∈ catHat (Fin (n + 1))) {φ0 : Φe}
    (h00 : E.faults φ0 = 0) (h0 : E.out φ0 = 0) (t : ℕ) (Ψe : Finset Le)
    (Ne : Le → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ) (hNe : Pe.IsFaultFamily Ψe Ne)
    (Φ : ℕ → ℕ → Finset ParLoc)
    (N : ℕ → ℕ → ParLoc → Matrix (Fin (n + 1) ⊕ Unit → F2) (Fin (n + 1) ⊕ Unit → F2) ℂ)
    (hN : ∀ i j, (parityCircuit (chainLo n j) (chainHi n j) 0).IsFaultFamily (Φ i j) (N i j))
    (hs : Ψe.card + ∑ i ∈ range t, ∑ j ∈ range n, (Φ i j).card ≤ t) :
    allApply n (fun i j => (parityCircuit (chainLo n j) (chainHi n j) 0).eval (N i j))
      (Pe.eval Ne) t ∈
      (Gadget.catStab (n + 1)).errorSpace
        (Ψe.card + ∑ i ∈ range t, ∑ j ∈ range n, (Φ i j).card) := by
  set S : ℕ → ℕ → Set (Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ) := fun i j =>
    {K | ∃ Pf, (parityCircuit (chainLo n j) (chainHi n j) 0).IsPauliFault (Φ i j) Pf ∧
      K = (parityCircuit (chainLo n j) (chainHi n j) 0).pauliBranch Pf}
  set T : Set ((Fin (n + 1) → F2) → ℂ) :=
    {ψ | ∃ Pf, Pe.IsPauliFault Ψe Pf ∧ ψ = Pe.pauliBranch Pf}
  have hK : ∀ i j, (parityCircuit (chainLo n j) (chainHi n j) 0).eval (N i j) ∈
      Submodule.span ℂ (S i j) := fun i j =>
    (parityCircuit (chainLo n j) (chainHi n j) 0).mem_of_forall_pauli
      (fun Pf hPf => Submodule.subset_span (show _ ∈ S i j from ⟨Pf, hPf, rfl⟩)) (hN i j)
  have hψ : Pe.eval Ne ∈ Submodule.span ℂ T :=
    Pe.mem_of_forall_pauli (fun Pf hPf => Submodule.subset_span (show _ ∈ T from ⟨Pf, hPf, rfl⟩))
      hNe
  refine Submodule.span_le.2 ?_ (allApply_mem_span S T hK hψ t)
  rintro _ ⟨K', ψ', hK', ⟨Pfe, hPfe, rfl⟩, rfl⟩
  obtain ⟨φe, hφe, cE, hcE⟩ := hPe _ _ hPfe
  rw [SetLike.mem_coe, hcE]
  have hreal := allApply_realizesPrep (K := K') (s := fun i j => (Φ i j).card) h00 h0 φe cE t
    (fun i hi j hj => by
      obtain ⟨Pf, hPf, hK⟩ := hK' i hi j hj
      rw [hK]
      exact parityCircuit_realizesStep _ _ 0 hPf)
  obtain ⟨φ, hφ, c, hc⟩ := hreal
  exact realizesPrep_mem_errorSpace hE hs ⟨φ, hφ.trans (by omega), c, hc⟩

/-- **Equation (12.6) in Hilbert space with the ideal encoder**: the ideal preparation of the cat
state followed by a fault location on each qubit, then `t` rounds of the parity checks of
Figure 12.4, arbitrary faults everywhere. -/
theorem verifiedCat_ideal_hilbert_mem_errorSpace (t : ℕ) (Ψe : Finset (Fin (n + 1)))
    (Ne : Fin (n + 1) → Matrix (Fin (n + 1) → F2) (Fin (n + 1) → F2) ℂ)
    (hNe : (idealPrep (catVec (Fin (n + 1)))).IsFaultFamily Ψe Ne)
    (Φ : ℕ → ℕ → Finset ParLoc)
    (N : ℕ → ℕ → ParLoc → Matrix (Fin (n + 1) ⊕ Unit → F2) (Fin (n + 1) ⊕ Unit → F2) ℂ)
    (hN : ∀ i j, (parityCircuit (chainLo n j) (chainHi n j) 0).IsFaultFamily (Φ i j) (N i j))
    (hs : Ψe.card + ∑ i ∈ range t, ∑ j ∈ range n, (Φ i j).card ≤ t) :
    allApply n (fun i j => (parityCircuit (chainLo n j) (chainHi n j) 0).eval (N i j))
      ((idealPrep (catVec (Fin (n + 1)))).eval Ne) t ∈
      (Gadget.catStab (n + 1)).errorSpace
        (Ψe.card + ∑ i ∈ range t, ∑ j ∈ range n, (Φ i j).card) :=
  verifiedCat_hilbert_mem_errorSpace (n := n) (E := PrepGadget.idealWithError (Fin (n + 1))) _
    (fun _ _ hPf => idealPrep_realizesPrep _ hPf)
    (fun φ hφ => by
      change φ ∈ catHat (Fin (n + 1))
      rw [Symp.weight_eq_zero.1 (show Symp.weight φ = 0 from hφ)]
      exact Submodule.zero_mem _)
    (φ0 := 0) (show Symp.weight (0 : Symp (Fin (n + 1)) F2) = 0 from Symp.weight_zero) rfl t Ψe
    Ne hNe Φ N hN hs

end VerifyFin

end CatPrepCircuit

end PauliFrame
