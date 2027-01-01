/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSS.States.PairGateState
import FTQCLean.FT.Gadget.LogicalCircuits.PhaseTeleportChain

/-!
# The logical ancilla of a CSS code as a vectorization state

Gottesman (`arXiv:1310.2984v3`, Section 6, l.441) teleports a logical gate `U` through the
ancilla `(1 ⊗ U) |Φ⟩` on two code blocks, with `|Φ⟩` the logical Bell pairs. In
`FTQCLean.FT.Tower.CSS.States.PairGateState` its logical state is `Ũ |Φ⟩⟨Φ| Ũ†` on the pair register
`pairReg L`, with `Ũ` the matrix of the gates `gs` moved to the second block (`cssPairRho_eq`).
This file identifies that state with the vectorization state `PhaseTeleport.teleState U` of
`U = CliffordCircuit.toMatrix (gs.map toCliff)` on `L ⊕ L`.

Conventions: the first block is `Sum.inl`, the second `Sum.inr`, and `U` acts on the second; the
matrix of a gate list has its first gate rightmost; the Bell pairs are normalized by `2^{-|L|}`,
as in `teleState`. No transpose and no reversal of the gate order is needed.

## Main statements

* `pairRegEquiv`, `pairBits`: the pair register `pairReg L` is `L ⊕ L`, and so are its bit strings.
* `toMatrix_map_toSnd_submatrix`, `toMatrix_map_toSnd_apply`: the matrix of gates moved to the
  second block is `1 ⊗ U`.
* `cssPairLogical_submatrix_eq_teleState`: the logical ancilla state, relabelled to `L ⊕ L`, is
  `teleState U`.
* `ppCoef_cssPairLogical`: its phase-point coefficients are those of `teleState U` at the
  relabelled point.
-/

open Matrix Finset CSSInput PhaseTeleport

namespace FTQCLean.Tower

open EncGate

variable {Q : Type} [DecidableEq Q]

omit [DecidableEq Q] in
/-- **The pair register is `L ⊕ L`**: the first block on the left summand, the second on the
right. -/
def pairRegEquiv (L : Finset Q) : L ⊕ L ≃ pairReg L where
  toFun := Sum.elim logFst logSnd
  invFun q := match q with
    | ⟨Sum.inl a, h⟩ => Sum.inl ⟨a, Finset.inl_mem_disjSum.1 h⟩
    | ⟨Sum.inr a, h⟩ => Sum.inr ⟨a, Finset.inr_mem_disjSum.1 h⟩
  left_inv s := by rcases s with p | p <;> rfl
  right_inv q := by rcases q with ⟨a | a, h⟩ <;> rfl

omit [DecidableEq Q] in
/-- **Bit strings on the pair register** are bit strings on `L ⊕ L`. -/
def pairBits (L : Finset Q) : (L ⊕ L → F2) ≃ (pairReg L → F2) :=
  (pairRegEquiv L).arrowCongr (Equiv.refl F2)

/-- **A one-qubit gate on the second block** is `1 ⊗ M` on `L ⊕ L`. -/
theorem onSite_logSnd_submatrix {L : Finset Q} (p : L) (M : Matrix F2 F2 ℂ) :
    (Qubit.onSite (logSnd p) M).submatrix (pairBits L) (pairBits L) =
      sumTensor 1 (Qubit.onSite p M) := by
  ext u v
  simp only [submatrix_apply, Qubit.onSite_apply, sumTensor, of_apply, Matrix.one_apply]
  have hiff : (∀ i ≠ logSnd p, (pairBits L) u i = (pairBits L) v i) ↔
      (fun q => u (Sum.inl q)) = (fun q => v (Sum.inl q)) ∧
        ∀ i ≠ p, u (Sum.inr i) = v (Sum.inr i) := by
    constructor
    · intro h
      exact ⟨funext fun q => h (logFst q) (logFst_ne_logSnd q p),
        fun i hi => h (logSnd i) fun e => hi (logSnd_injective L e)⟩
    · rintro ⟨h1, h2⟩ ⟨a | a, ha⟩ hne
      · exact congrFun h1 ⟨a, Finset.inl_mem_disjSum.1 ha⟩
      · exact h2 ⟨a, Finset.inr_mem_disjSum.1 ha⟩ fun e => hne (by subst e; rfl)
  rw [if_congr hiff rfl rfl]
  by_cases h1 : (fun q => u (Sum.inl q)) = (fun q => v (Sum.inl q)) <;>
    by_cases h2 : ∀ i ≠ p, u (Sum.inr i) = v (Sum.inr i) <;>
    simp only [h1, h2, and_self, and_false, true_and, ite_true, ite_false, one_mul,
      zero_mul] <;> rfl

/-- **A CNOT on the second block** is `1 ⊗ CNOT` on `L ⊕ L`. -/
theorem cnot_logSnd_submatrix {L : Finset Q} (c t : L) :
    (Clifford.cnot (logSnd c) (logSnd t)).submatrix (pairBits L) (pairBits L) =
      sumTensor 1 (Clifford.cnot c t) := by
  ext u v
  simp only [submatrix_apply, Clifford.cnot, sumTensor, of_apply, Matrix.one_apply]
  have hiff : (pairBits L) u = Function.update ((pairBits L) v) (logSnd t)
      ((pairBits L) v (logSnd t) + (pairBits L) v (logSnd c)) ↔
      (fun q => u (Sum.inl q)) = (fun q => v (Sum.inl q)) ∧
        (fun q => u (Sum.inr q)) = Function.update (fun q => v (Sum.inr q)) t
          (v (Sum.inr t) + v (Sum.inr c)) := by
    rw [funext_iff]
    refine (pairRegEquiv L).forall_congr_right.symm.trans ?_
    rw [Sum.forall, funext_iff, funext_iff]
    refine and_congr (forall_congr' fun q => ?_) (forall_congr' fun q => ?_)
    · have e : pairRegEquiv L (Sum.inl q) = logFst q := rfl
      rw [e, Function.update_of_ne (logFst_ne_logSnd q t)]
      exact Iff.rfl
    · have e : pairRegEquiv L (Sum.inr q) = logSnd q := rfl
      rw [e, Function.update_apply, Function.update_apply]
      simp only [(logSnd_injective L).eq_iff]
      split_ifs <;> exact Iff.rfl
  rw [if_congr hiff rfl rfl]
  by_cases h1 : (fun q => u (Sum.inl q)) = (fun q => v (Sum.inl q)) <;>
    simp [h1]

/-- **A logical gate on the second block** is `1 ⊗ g` on `L ⊕ L`. -/
theorem toMatrix_toSnd_submatrix {L : Finset Q} (g : EncGate L) :
    (toCliff (toSnd g)).toMatrix.submatrix (pairBits L) (pairBits L) =
      sumTensor 1 (toCliff g).toMatrix := by
  cases g with
  | H p => exact onSite_logSnd_submatrix p _
  | S p => exact onSite_logSnd_submatrix p _
  | CX c t h => exact cnot_logSnd_submatrix c t

/-- **Logical gates on the second block** (Gottesman, `arXiv:1310.2984v3`, Section 6, l.441):
relabelled to `L ⊕ L`, the matrix of the gates `gs` moved to the second block is `1 ⊗ U`, with
`U` the matrix of `gs`. -/
theorem toMatrix_map_toSnd_submatrix {L : Finset Q} (gs : List (EncGate L)) :
    (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff)).submatrix (pairBits L)
        (pairBits L) = sumTensor 1 (CliffordCircuit.toMatrix (gs.map toCliff)) := by
  induction gs with
  | nil =>
    ext u v
    simp only [List.map_nil, CliffordCircuit.toMatrix, submatrix_one_equiv, sumTensor, of_apply,
      Matrix.one_apply]
    split_ifs <;> simp_all [funext_iff]
  | cons g gs ih =>
    simp only [List.map_cons, CliffordCircuit.toMatrix]
    rw [← submatrix_mul_equiv _ _ _ (pairBits L), ih, toMatrix_toSnd_submatrix, sumTensor_mul,
      Matrix.one_mul]

/-- **The entries of logical gates on the second block**: the matrix of `gs` moved to the second
block is the identity on the first-block bits times the matrix of `gs` on the second-block bits.
-/
theorem toMatrix_map_toSnd_apply {L : Finset Q} (gs : List (EncGate L))
    (u v : pairReg L → F2) :
    CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff) u v =
      if (fun p => u (logFst p)) = (fun p => v (logFst p)) then
        CliffordCircuit.toMatrix (gs.map toCliff) (fun p => u (logSnd p))
          (fun p => v (logSnd p)) else 0 := by
  have h := congrFun (congrFun (toMatrix_map_toSnd_submatrix gs)
    ((pairBits L).symm u)) ((pairBits L).symm v)
  simp only [submatrix_apply, Equiv.apply_symm_apply, sumTensor, of_apply, Matrix.one_apply] at h
  rw [h, ite_mul, one_mul, zero_mul]
  rfl

omit [DecidableEq Q] in
/-- **The logical Bell code has `2^{|L|}` words**: a word is its first block. -/
theorem natCard_bellLogCode (L : Finset Q) :
    Nat.card (bellLogCode L) = 2 ^ Fintype.card L := by
  classical
  have e : bellLogCode L ≃ (L → F2) :=
    { toFun a := fun p => (a : pairReg L → F2) (logFst p)
      invFun f := ⟨fun q => Sum.elim f f ((pairRegEquiv L).symm q), fun p => rfl⟩
      left_inv a := by
        refine Subtype.ext (funext fun q => ?_)
        obtain ⟨s, rfl⟩ := (pairRegEquiv L).surjective q
        rcases s with p | p
        · rfl
        · exact a.property p
      right_inv f := rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_fun, ZMod.card]

/-- **The logical ancilla is the vectorization state of `U`** (Gottesman, `arXiv:1310.2984v3`,
Section 6, l.441): relabelled to `L ⊕ L`, the logical state `Ũ |Φ⟩⟨Φ| Ũ†` of `cssPairRho_eq`,
with `Ũ` the gates `gs` on the second block, is `teleState U` for `U` the matrix of `gs`. -/
theorem cssPairLogical_submatrix_eq_teleState {L : Finset Q} (gs : List (EncGate L)) :
    (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff) * cssRho (bellLogCode L) *
        (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff))ᴴ).submatrix (pairBits L)
        (pairBits L) = teleState (CliffordCircuit.toMatrix (gs.map toCliff)) := by
  set U := CliffordCircuit.toMatrix (gs.map toCliff)
  set φ : (L ⊕ L → F2) → ℂ := fun a =>
    if (fun q => a (Sum.inl q)) = (fun q => a (Sum.inr q)) then 1 else 0
  have hρ : (cssRho (bellLogCode L)).submatrix (pairBits L) (pairBits L) =
      ((2 : ℂ) ^ Fintype.card L)⁻¹ • vecMulVec φ (star φ) := by
    ext a b
    have hmem : ∀ c : L ⊕ L → F2, (pairBits L) c ∈ bellLogCode L ↔
        (fun q => c (Sum.inl q)) = (fun q => c (Sum.inr q)) := fun c => funext_iff.symm
    classical
    rw [submatrix_apply, cssRho_apply, Matrix.smul_apply, vecMulVec_apply, natCard_bellLogCode,
      Nat.cast_pow, Nat.cast_ofNat]
    simp only [hmem, φ, Pi.star_apply]
    split_ifs <;> simp_all
  have hφ : sumTensor 1 U *ᵥ φ = fun u => U (fun q => u (Sum.inr q)) (fun q => u (Sum.inl q)) := by
    funext u
    simp only [mulVec, dotProduct, sumTensor, of_apply, Matrix.one_apply, φ]
    rw [sum_sumArrow]
    simp [eq_comm]
  rw [← submatrix_mul_equiv _ _ _ (pairBits L), ← submatrix_mul_equiv _ _ _ (pairBits L),
    ← conjTranspose_submatrix, toMatrix_map_toSnd_submatrix, hρ, Matrix.mul_smul,
    Matrix.smul_mul, mul_vecMulVec, vecMulVec_mul, ← star_mulVec, hφ]
  ext u v
  rw [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, teleState, of_apply, Pi.star_apply]

/-- **The phase-point coefficients of the logical ancilla** (Gottesman, `arXiv:1310.2984v3`,
Section 6, l.441): the coefficient of `Ũ |Φ⟩⟨Φ| Ũ†` at `(x, z)` is that of `teleState U` at the
point relabelled to `L ⊕ L`. -/
theorem ppCoef_cssPairLogical {L : Finset Q} (gs : List (EncGate L)) (x z : pairReg L → Bool) :
    ppCoef (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff) * cssRho (bellLogCode L) *
        (CliffordCircuit.toMatrix ((gs.map toSnd).map toCliff))ᴴ) x z =
      ppCoef (teleState (CliffordCircuit.toMatrix (gs.map toCliff))) (x ∘ pairRegEquiv L)
        (z ∘ pairRegEquiv L) := by
  rw [← cssPairLogical_submatrix_eq_teleState, pairBits, ppCoef_submatrix]
  simp only [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]

end FTQCLean.Tower
