/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CSS
import FTQCLean.Clifford.Gate
import FTQCLean.Clifford.Encoding
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Clifford.Matrix.Stabilizer
import FTQCLean.Clifford.Hierarchy
import FTQCLean.Quantum.Register.Support
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.NoncommProd

/-!
# Transversal gates and fault-tolerant logical operations on CSS codes

A *transversal* gate acts independently on each qubit (for a single-block gate) or independently
on corresponding pairs of qubits across blocks (for a two-block gate such as transversal CNOT).
Such gates are automatically fault-tolerant in Gottesman's sense (Definition 10.4): a single-block
transversal unitary preserves the exact support and weight of every error operator, and a
transversal CNOT between two blocks can copy an error at site `i` from one block to site `i` of
the other block, but never propagates errors between distinct qubit indices within a block.

This file formalizes both the error-propagation guarantees of transversal unitaries and the
logical actions of the four canonical transversal gates on CSS codes:

1. **Non-error-spreading (fault tolerance)**: single-block transversal unitaries `FT.transversal1`
   preserve operator supports and weights exactly; two-block `Clifford.transversalCNOT` maps an
   error supported on `S` to an error supported on at most
   `S.image (false, ·.2) ∪ S.image (true, ·.2)`, so each block inherits at most
   `|S.image Prod.snd| ≤ |S|` faulty sites.
2. **Transversal CNOT on any CSS code**: on two copies `C.twoBlock` of an arbitrary CSS code `C`,
   transversal CNOT preserves the stabilizer and the code space, and acts on CSS coset states by
   `|u + C_X⟩ ⊗ |v + C_X⟩ ↦ |u + C_X⟩ ⊗ |v + u + C_X⟩`, implementing logical CNOT simultaneously on
   all encoded qubits.
3. **Transversal Hadamard on CSS codes**: `H^⊗n` maps `C.toStabCode` to `C.dual.toStabCode` and
   exchanges `X^u` with `Z^u`. For any self-dual CSS code (`C.IsSelfDual`), it preserves the
   stabilizer and the code space.
4. **Transversal Phase gate `S = R_{π/4}` on doubly-even self-dual CSS codes**: `S^⊗n` fixes `Z^z`
   and maps `X^x ↦ i^{|x|} X^x Z^x`. On any doubly-even self-dual CSS code it preserves the
   stabilizer and the code space, and acts on a logical `X̄ = X^u` of weight `1 mod 4` as logical
   `S` (`X̄ ↦ i X̄ Z̄`) and of weight `3 mod 4` (as in the `[[7, 1, 3]]` Steane code) as logical
   `S†` (`X̄ ↦ -i X̄ Z̄`).
5. **Transversal non-Clifford `T = R_{π/8}` gate on triorthogonal CSS codes**: `T^⊗n` is diagonal
   in the computational basis with phase depending only on the Hamming weight modulo `8`, and lies
   in the third level `C_3` of the Clifford hierarchy. Whenever `|u + x| ≡ |u| (mod 8)` for all
   `x ∈ C.C_X`, `T^⊗n` acts as a scalar on the coset state `|u + C_X⟩`. For a `k = 1`
   triorthogonal code (`|x| ≡ 0 (mod 8)` and `|u + x| ≡ 7 (mod 8)` for `x ∈ C_X`, as in the
   `[[15, 1, 3]]` Reed-Muller code), `T^⊗n` preserves the code space and acts diagonally on
   `|0̄⟩` and `|1̄⟩` with relative phase `e^{-iπ/4}` (logical `T†`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapter 10 (Definition 10.4), Chapter 12 (Section 12.1, transversal Clifford gates on CSS
codes), and Chapter 13 (transversal non-Clifford `T` gates and triorthogonal codes); Bravyi–Haah
(2012); Bluvstein et al. (2023/2025); Zhou et al. (algorithmic fault tolerance).

## Main definitions

* `FT.transversal1`: single-block transversal operator `⨂ i, U i`.
* `CSSCode.twoBlock`: two independent copies of a CSS code on `Bool × ι`.
* `PauliAut.transversalCNOT`, `Clifford.transversalCNOT`: transversal CNOT across two blocks.
* `PauliAut.transversalH`, `Clifford.transversalH`: transversal Hadamard `H^⊗n`.
* `PauliAut.transversalS`, `Clifford.transversalS`: transversal phase gate `(R_{π/4})^⊗n`.
* `Clifford.transversalT`: transversal non-Clifford `T` gate `(R_{π/8})^⊗n`.

## Main statements

* `FT.transversal1_mem_unitaryGroup`, `FT.isSupportedOn_conj_transversal1`,
  `FT.opWeight_conj_transversal1`: single-block transversal unitaries preserve error support and
  error weight exactly (zero error spread).
* `FT.isSupportedOn_conj_cnot_block`: transversal CNOT never spreads errors between distinct qubit
  indices within a block.
* `CSSCode.mapAut_transversalCNOT`, `CSSCode.transversalCNOT_mulVec_cosetState`,
  `CSSCode.map_codeSpace_transversalCNOT`: transversal logical CNOT on any CSS code.
* `CSSCode.mapAut_transversalH`, `CSSCode.IsSelfDual.mapAut_transversalH`,
  `CSSCode.IsSelfDual.map_codeSpace_transversalH`: transversal Hadamard on (self-dual) CSS codes.
* `CSSCode.IsSelfDual.mapAut_transversalS`, `CSSCode.IsSelfDual.map_codeSpace_transversalS`,
  `PauliAut.transversalS_ofX_of_mod_four_eq_one`,
  `PauliAut.transversalS_ofX_of_mod_four_eq_three`: transversal phase gate on doubly-even
  self-dual CSS codes.
* `Clifford.transversalT_eq_diagonal`, `Clifford.transversalT_mem_hierarchy_three`,
  `CSSCode.transversalT_mulVec_cosetState`, `CSSCode.map_codeSpace_transversalT`,
  `CSSCode.map_codeSpace_transversalT_of_numLogical_eq_one`: transversal `T` gate on triorthogonal
  CSS codes.
-/

open Finset Matrix

/-! ### Helper lemmas for commuting products and Hamming weight -/

section Helpers

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of single-site operators over a finite set `s` equals the Kronecker product placing
`U i` on `s` and `1` outside `s`. -/
private theorem noncommProd_onSite_eq_piKron (U : ι → Matrix F2 F2 ℂ) (s : Finset ι)
    (hcomm : (s : Set ι).Pairwise fun i j =>
      Commute (Qubit.onSite i (U i)) (Qubit.onSite j (U j))) :
    s.noncommProd (fun i => Qubit.onSite i (U i)) hcomm =
      Matrix.piKron fun i => if i ∈ s then U i else 1 := by
  induction s using Finset.induction with
  | empty =>
    simp [Matrix.piKron_one]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, ih]
    unfold Qubit.onSite
    rw [Matrix.piKron_mul]
    congr 1
    funext i
    by_cases hia : i = a
    · subst hia
      simp [ha]
    · simp [hia]

/-- Single-site matrices on distinct sites commute. -/
private theorem pairwise_commute_onSite (U : ι → Matrix F2 F2 ℂ) :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (Qubit.onSite i (U i)) (Qubit.onSite j (U j)) := by
  intro i _ j _ hij
  change Qubit.onSite i (U i) * Qubit.onSite j (U j) = Qubit.onSite j (U j) * Qubit.onSite i (U i)
  unfold Qubit.onSite
  rw [Matrix.piKron_mul, Matrix.piKron_mul]
  congr 1
  funext k
  by_cases hki : k = i
  · subst hki; simp [hij]
  · by_cases hkj : k = j
    · subst hkj; simp [hij.symm]
    · simp [hki, hkj]

/-- The full Kronecker product `Matrix.piKron U` is the commuting product of `Qubit.onSite i (U i)`
over all sites `i : ι`. -/
private theorem piKron_eq_noncommProd_onSite (U : ι → Matrix F2 F2 ℂ) :
    Matrix.piKron U =
      Finset.univ.noncommProd (fun i => Qubit.onSite i (U i)) (pairwise_commute_onSite U) := by
  rw [noncommProd_onSite_eq_piKron]
  congr 1
  funext i
  simp

omit [Fintype ι] [DecidableEq ι] in
/-- A commuting product of unitaries is unitary. -/
private theorem noncommProd_mem_unitaryGroup {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (f : ι → Matrix (κ → F2) (κ → F2) ℂ)
    (hcomm : (s : Set ι).Pairwise fun i j => Commute (f i) (f j))
    (hU : ∀ i ∈ s, f i ∈ Matrix.unitaryGroup (κ → F2) ℂ) :
    s.noncommProd f hcomm ∈ Matrix.unitaryGroup (κ → F2) ℂ := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    exact one_mem _
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha]
    exact mul_mem (hU a (Finset.mem_insert_self a s))
      (ih _ fun i hi => hU i (Finset.mem_insert_of_mem hi))

omit [Fintype ι] [DecidableEq ι] in
/-- If each factor `f i` intertwines Pauli matrices via `φ i`, then the commuting product of `f i`
intertwines Pauli matrices via the commuting product of `φ i`. -/
private theorem noncommProd_mul_toMatrix {κ : Type*} [Fintype κ] [DecidableEq κ]
    (s : Finset ι) (f : ι → Matrix (κ → F2) (κ → F2) ℂ) (φ : ι → PauliAut κ)
    (hf : (s : Set ι).Pairwise fun i j => Commute (f i) (f j))
    (hφ : (s : Set ι).Pairwise fun i j => Commute (φ i) (φ j))
    (h : ∀ i ∈ s, ∀ P : Pauli κ, f i * Pauli.toMatrix P = Pauli.toMatrix (φ i P) * f i)
    (P : Pauli κ) :
    s.noncommProd f hf * Pauli.toMatrix P =
      Pauli.toMatrix ((s.noncommProd φ hφ) P) * s.noncommProd f hf := by
  classical
  induction s using Finset.induction generalizing P with
  | empty =>
    simp
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem s a _ _ ha,
      Finset.noncommProd_insert_of_notMem s a _ _ ha, PauliAut.mul_apply,
      Matrix.mul_assoc, ih _ _ (fun i hi => h i (Finset.mem_insert_of_mem hi)),
      ← Matrix.mul_assoc, h a (Finset.mem_insert_self a s), Matrix.mul_assoc]

/-- The Hamming weight of a binary vector is the sum of its `0`/`1` integer values. -/
private theorem hammingNorm_eq_sum_val {κ : Type*} [Fintype κ] (x : κ → F2) :
    hammingNorm x = ∑ i : κ, (x i).val := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases F2.eq_zero_or_eq_one (x i) with h | h
  · simp [h]
  · simp [h, show (1 : F2).val = 1 from rfl]

/-- Addition law for Hamming weight modulo `4`:
`|x + y| ≡ |x| + |y| + 2 (x · y) (mod 4)`. -/
private theorem hammingNorm_add_zmod4 {κ : Type*} [Fintype κ] (x y : κ → F2) :
    (hammingNorm (x + y) : ZMod 4) =
      (hammingNorm x : ZMod 4) + (hammingNorm y : ZMod 4) + F2.toPhase (x ⬝ᵥ y) := by
  simp only [hammingNorm_eq_sum_val, Nat.cast_sum, dotProduct, map_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  change ((x i + y i).val : ZMod 4) =
    ((x i).val : ZMod 4) + ((y i).val : ZMod 4) + F2.toPhase (x i * y i)
  generalize x i = a
  generalize y i = b
  revert a b
  decide

end Helpers

/-! ### Part 1: Fault tolerance (non-error-spreading) of single-block transversal unitaries -/

namespace FT

variable {ι : Type*} [Fintype ι]

/-- A single-block transversal operator `⨂ i, U i` applying a one-qubit matrix `U i` independently
to each qubit `i` of the register (Gottesman, Definition 10.4). -/
def transversal1 (U : ι → Matrix F2 F2 ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron U

/-- A single-block transversal operator is unitary whenever each single-qubit factor is unitary. -/
theorem transversal1_mem_unitaryGroup [DecidableEq ι] {U : ι → Matrix F2 F2 ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) :
    transversal1 U ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, transversal1,
    Matrix.piKron_conjTranspose, Matrix.piKron_mul]
  have h1 : (fun i => (U i)ᴴ * U i) = fun _ => (1 : Matrix F2 F2 ℂ) :=
    funext fun i => Unitary.star_mul_self_of_mem (hU i)
  rw [h1, Matrix.piKron_one]

/-- **Zero error spread of single-block transversal unitaries** (Gottesman, Chapter 10,
Definition 10.4): conjugating an operator `E` supported on `T` by a transversal unitary
`⨂ i, U i` yields an operator still supported on `T`. -/
theorem isSupportedOn_conj_transversal1 [DecidableEq ι] {U : ι → Matrix F2 F2 ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) {E : Matrix (ι → F2) (ι → F2) ℂ}
    {T : Finset ι} (hE : E.IsSupportedOn T) :
    (transversal1 U * E * (transversal1 U)ᴴ).IsSupportedOn T := by
  have hmem : E ∈ Submodule.span ℂ (Set.range fun B : (ι → Matrix F2 F2 ℂ) =>
      Matrix.piKron fun i => if i ∈ T then B i else 1) := by
    rw [← supportedOperators_eq_span_piKron (X := fun _ => F2) T]
    exact hE
  clear hE
  induction hmem using Submodule.span_induction with
  | mem A hA =>
    obtain ⟨B, rfl⟩ := hA
    rw [transversal1, Matrix.piKron_conjTranspose, Matrix.piKron_mul, Matrix.piKron_mul]
    have heq : (fun i => U i * (if i ∈ T then B i else 1) * (U i)ᴴ) =
        fun i => if i ∈ T then U i * B i * (U i)ᴴ else 1 := by
      funext i
      by_cases hi : i ∈ T
      · simp [hi]
      · simp only [hi, ↓reduceIte, Matrix.mul_one]
        exact Unitary.mul_star_self_of_mem (hU i)
    rw [heq]
    exact Matrix.isSupportedOn_piKron_ite T fun i => U i * B i * (U i)ᴴ
  | zero =>
    simp only [Matrix.mul_zero, Matrix.zero_mul]
    exact Matrix.IsSupportedOn.zero T
  | add A B _ _ hA hB =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact hA.add hB
  | smul c A _ hA =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact hA.smul c

/-- A single-block transversal unitary preserves the least support of every operator exactly. -/
theorem opSupport_conj_transversal1 [DecidableEq ι] {U : ι → Matrix F2 F2 ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) (E : Matrix (ι → F2) (ι → F2) ℂ) :
    (transversal1 U * E * (transversal1 U)ᴴ).opSupport = E.opSupport := by
  refine Finset.Subset.antisymm ?_ ?_
  · exact Matrix.opSupport_subset_iff.2
      (isSupportedOn_conj_transversal1 hU (Matrix.isSupportedOn_opSupport E))
  · have hU' : ∀ i, (U i)ᴴ ∈ Matrix.unitaryGroup F2 ℂ := fun i => by
      rw [← Matrix.star_eq_conjTranspose]
      exact Unitary.star_mem (hU i)
    have hback := isSupportedOn_conj_transversal1 hU'
      (Matrix.isSupportedOn_opSupport (transversal1 U * E * (transversal1 U)ᴴ))
    have htr : transversal1 (fun i => (U i)ᴴ) = (transversal1 U)ᴴ := by
      rw [transversal1, transversal1, Matrix.piKron_conjTranspose]
    have hunit1 : (transversal1 U)ᴴ * transversal1 U = 1 :=
      Unitary.star_mul_self_of_mem (transversal1_mem_unitaryGroup hU)
    have hcancel : transversal1 (fun i => (U i)ᴴ) * (transversal1 U * E * (transversal1 U)ᴴ) *
        (transversal1 (fun i => (U i)ᴴ))ᴴ = E := by
      rw [htr, Matrix.conjTranspose_conjTranspose]
      calc (transversal1 U)ᴴ * (transversal1 U * E * (transversal1 U)ᴴ) * transversal1 U
          = ((transversal1 U)ᴴ * transversal1 U) * E * ((transversal1 U)ᴴ * transversal1 U) := by
            simp only [Matrix.mul_assoc]
        _ = E := by rw [hunit1, Matrix.one_mul, Matrix.mul_one]
    rw [hcancel] at hback
    exact Matrix.opSupport_subset_iff.2 hback

/-- **Weight preservation of single-block transversal unitaries** (Gottesman, Chapter 10,
Definition 10.4): conjugating any error operator `E` by a single-block transversal unitary leaves
its operator weight unchanged (`0` error spread). -/
theorem opWeight_conj_transversal1 [DecidableEq ι] {U : ι → Matrix F2 F2 ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) (E : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix.opWeight (transversal1 U * E * (transversal1 U)ᴴ) = Matrix.opWeight E := by
  rw [Matrix.opWeight, Matrix.opWeight, opSupport_conj_transversal1 hU E]

/-- Conjugation by a single-block transversal unitary preserves the space of `t`-qubit errors. -/
theorem conj_transversal1_mem_siteErrors [DecidableEq ι] {U : ι → Matrix F2 F2 ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup F2 ℂ) {E : Matrix (ι → F2) (ι → F2) ℂ} {t : ℕ}
    (hE : E ∈ siteErrors (fun _ : ι => F2) t) :
    transversal1 U * E * (transversal1 U)ᴴ ∈ siteErrors (fun _ : ι => F2) t := by
  rw [siteErrors_eq_span] at hE ⊢
  induction hE using Submodule.span_induction with
  | mem A hA =>
    exact Submodule.subset_span (by simpa [opWeight_conj_transversal1 hU] using hA)
  | zero => simp
  | add A B _ _ hA hB =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact add_mem hA hB
  | smul c A _ hA =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact Submodule.smul_mem _ _ hA

end FT

/-! ### Part 2: Transversal CNOT on any CSS code -/

namespace CSSCode

variable {ι : Type*} [Fintype ι]

/-- Two independent copies of a CSS code `C` on two blocks indexed by `Bool × ι` (with block
`false` as the control block and block `true` as the target block). -/
def twoBlock (C : CSSCode ι) : CSSCode (Bool × ι) where
  C_X :=
    { carrier := {x | (fun i => x (false, i)) ∈ C.C_X ∧ (fun i => x (true, i)) ∈ C.C_X}
      add_mem' := fun hx hy => ⟨C.C_X.add_mem hx.1 hy.1, C.C_X.add_mem hx.2 hy.2⟩
      zero_mem' := ⟨C.C_X.zero_mem, C.C_X.zero_mem⟩
      smul_mem' := fun c _ hx => ⟨C.C_X.smul_mem c hx.1, C.C_X.smul_mem c hx.2⟩ }
  C_Z :=
    { carrier := {z | (fun i => z (false, i)) ∈ C.C_Z ∧ (fun i => z (true, i)) ∈ C.C_Z}
      add_mem' := fun hz hw => ⟨C.C_Z.add_mem hz.1 hw.1, C.C_Z.add_mem hz.2 hw.2⟩
      zero_mem' := ⟨C.C_Z.zero_mem, C.C_Z.zero_mem⟩
      smul_mem' := fun c _ hz => ⟨C.C_Z.smul_mem c hz.1, C.C_Z.smul_mem c hz.2⟩ }
  orth := by
    intro x hx
    rw [LinearCode.mem_dual]
    intro z hz
    rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : (fun i => z (false, i)) ⬝ᵥ (fun i => x (false, i)) = 0 :=
      C.dotProduct_eq_zero' hx.1 hz.1
    have htrue : (fun i => z (true, i)) ⬝ᵥ (fun i => x (true, i)) = 0 :=
      C.dotProduct_eq_zero' hx.2 hz.2
    change (fun i => z (true, i)) ⬝ᵥ (fun i => x (true, i)) +
      (fun i => z (false, i)) ⬝ᵥ (fun i => x (false, i)) = 0
    rw [htrue, hfalse, add_zero]

@[simp] theorem mem_twoBlock_C_X {C : CSSCode ι} {x : Bool × ι → F2} :
    x ∈ C.twoBlock.C_X ↔
      (fun i => x (false, i)) ∈ C.C_X ∧ (fun i => x (true, i)) ∈ C.C_X :=
  Iff.rfl

@[simp] theorem mem_twoBlock_C_Z {C : CSSCode ι} {z : Bool × ι → F2} :
    z ∈ C.twoBlock.C_Z ↔
      (fun i => z (false, i)) ∈ C.C_Z ∧ (fun i => z (true, i)) ∈ C.C_Z :=
  Iff.rfl

end CSSCode

namespace Pauli

variable {ι : Type*}

/-- The action of transversal CNOT (control block `false`, target block `true`) on a Pauli operator
in normal form: `x_true ↦ x_true + x_false` and `z_false ↦ z_false + z_true`. -/
def transversalCNOTFun (P : Pauli (Bool × ι)) : Pauli (Bool × ι) :=
  ⟨fun p => if p.1 then P.x (true, p.2) + P.x (false, p.2) else P.x (false, p.2),
   fun p => if p.1 then P.z (true, p.2) else P.z (false, p.2) + P.z (true, p.2),
   P.phase⟩

theorem transversalCNOTFun_invol (P : Pauli (Bool × ι)) :
    transversalCNOTFun (transversalCNOTFun P) = P := by
  ext p
  · cases p with
    | mk b i =>
      cases b <;> simp [transversalCNOTFun, add_assoc, CharTwo.add_self_eq_zero]
  · cases p with
    | mk b i =>
      cases b <;> simp [transversalCNOTFun, add_assoc, CharTwo.add_self_eq_zero]
  · rfl

theorem transversalCNOTFun_scalar (k : ZMod 4) :
    transversalCNOTFun (scalar k : Pauli (Bool × ι)) = scalar k := by
  ext p
  · cases p with
    | mk b i => cases b <;> simp [transversalCNOTFun]
  · cases p with
    | mk b i => cases b <;> simp [transversalCNOTFun]
  · rfl

theorem transversalCNOTFun_mul [Fintype ι] (P Q : Pauli (Bool × ι)) :
    transversalCNOTFun (P * Q) = transversalCNOTFun P * transversalCNOTFun Q := by
  ext p
  · cases p with
    | mk b i =>
      cases b
      · simp [transversalCNOTFun]
      · simp only [transversalCNOTFun, GenPauli.mul_x, Pi.add_apply, ↓reduceIte]
        ring
  · cases p with
    | mk b i =>
      cases b
      · simp only [transversalCNOTFun, GenPauli.mul_z, Pi.add_apply, Bool.false_eq_true, ↓reduceIte]
        ring
      · simp [transversalCNOTFun]
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) =
      P.phase + Q.phase +
        F2.toPhase ((transversalCNOTFun P).z ⬝ᵥ (transversalCNOTFun Q).x)
    congr 2
    rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transversalCNOTFun, ↓reduceIte, Bool.false_eq_true]
    generalize P.z (true, i) = a
    generalize P.z (false, i) = b
    generalize Q.x (true, i) = c
    generalize Q.x (false, i) = d
    revert a b c d
    decide

end Pauli

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal CNOT across two blocks (`false` as control, `true` as target), as a phase-fixing
automorphism of the Pauli group (Gottesman, Section 12.1). It equals the commuting product of
`PauliAut.cnot (false, i) (true, i) _` over `i : ι` (`PauliAut.transversalCNOT_eq_noncommProd`). -/
def transversalCNOT (ι : Type*) [Fintype ι] [DecidableEq ι] : PauliAut (Bool × ι) :=
  mk { toFun := transversalCNOTFun
       invFun := transversalCNOTFun
       left_inv := transversalCNOTFun_invol
       right_inv := transversalCNOTFun_invol
       map_mul' := transversalCNOTFun_mul }
    transversalCNOTFun_scalar

@[simp] theorem transversalCNOT_apply (P : Pauli (Bool × ι)) :
    transversalCNOT ι P = transversalCNOTFun P :=
  rfl

/-- Transversal CNOT is an involution on the Pauli group. -/
theorem transversalCNOT_mul_transversalCNOT :
    transversalCNOT ι * transversalCNOT ι = 1 :=
  ext transversalCNOTFun_invol

/-- Transversal CNOT is its own inverse. -/
@[simp] theorem inv_transversalCNOT : (transversalCNOT ι)⁻¹ = transversalCNOT ι :=
  inv_eq_of_mul_eq_one_right transversalCNOT_mul_transversalCNOT

omit [Fintype ι] [DecidableEq ι] in
private theorem cnot_block_ne (i : ι) : (false, i) ≠ (true, i) := by
  simp

private theorem pairwise_commute_cnot_block :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (cnot (false, i) (true, i) (cnot_block_ne i))
        (cnot (false, j) (true, j) (cnot_block_ne j)) := by
  intro i _ j _ hij
  refine ext fun P => ?_
  ext p
  · by_cases h1 : p = (true, i) <;> by_cases h2 : p = (true, j) <;>
      simp [cnotFun, h1, h2, hij, hij.symm]
  · by_cases h1 : p = (false, i) <;> by_cases h2 : p = (false, j) <;>
      simp [cnotFun, h1, h2, hij, hij.symm]
  · rfl

/-- Transversal CNOT equals the commuting product of `cnot (false, i) (true, i)` over `i : ι`. -/
theorem transversalCNOT_eq_noncommProd :
    transversalCNOT ι =
      Finset.univ.noncommProd (fun i => cnot (false, i) (true, i) (cnot_block_ne i))
        pairwise_commute_cnot_block := by
  have hX_false : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => cnot (false, i) (true, i) (cnot_block_ne i)) hs) (X (false, j)) =
        if j ∈ s then X (false, j) * X (true, j) else X (false, j) := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja
        simp only [Finset.mem_insert, true_or, ↓reduceIte, ha]
        exact cnot_X_control (false, j) (true, j) (cnot_block_ne j)
      · simp only [Finset.mem_insert, hja, false_or]
        split_ifs with hjs
        · rw [map_mul, cnot_apply_of_eq_zero _ _ _ (by simp [hja]) (by simp),
            cnot_apply_of_eq_zero _ _ _ (by simp) (by simp)]
        · exact cnot_apply_of_eq_zero _ _ _ (by simp [hja]) (by simp)
  have hX_true : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => cnot (false, i) (true, i) (cnot_block_ne i)) hs) (X (true, j)) =
        X (true, j) := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      exact cnot_apply_of_eq_zero _ _ _ (by simp) (by simp)
  have hZ_false : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => cnot (false, i) (true, i) (cnot_block_ne i)) hs) (Z (false, j)) =
        Z (false, j) := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      exact cnot_apply_of_eq_zero _ _ _ (by simp) (by simp)
  have hZ_true : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => cnot (false, i) (true, i) (cnot_block_ne i)) hs) (Z (true, j)) =
        if j ∈ s then Z (false, j) * Z (true, j) else Z (true, j) := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja
        simp only [Finset.mem_insert, true_or, ↓reduceIte, ha]
        exact cnot_Z_target (false, j) (true, j) (cnot_block_ne j)
      · simp only [Finset.mem_insert, hja, false_or]
        split_ifs with hjs
        · rw [map_mul, cnot_apply_of_eq_zero _ _ _ (by simp) (by simp),
            cnot_apply_of_eq_zero _ _ _ (by simp) (by simp [hja])]
        · exact cnot_apply_of_eq_zero _ _ _ (by simp) (by simp [hja])
  refine ext_gen (fun p => ?_) (fun p => ?_)
  · cases p with
    | mk b j =>
      cases b
      · rw [hX_false, ite_eq_left (Finset.mem_univ j)]
        ext q
        · cases q with
          | mk b' k =>
            cases b' <;> by_cases hkj : k = j <;> simp [transversalCNOTFun, hkj]
        · cases q with
          | mk b' k => cases b' <;> simp [transversalCNOTFun]
        · simp [transversalCNOTFun]
      · rw [hX_true]
        ext q
        · cases q with
          | mk b' k =>
            cases b' <;> by_cases hkj : k = j <;> simp [transversalCNOTFun, hkj]
        · cases q with
          | mk b' k => cases b' <;> simp [transversalCNOTFun]
        · simp [transversalCNOTFun]
  · cases p with
    | mk b j =>
      cases b
      · rw [hZ_false]
        ext q
        · cases q with
          | mk b' k => cases b' <;> simp [transversalCNOTFun]
        · cases q with
          | mk b' k =>
            cases b' <;> by_cases hkj : k = j <;> simp [transversalCNOTFun, hkj]
        · simp [transversalCNOTFun]
      · rw [hZ_true, ite_eq_left (Finset.mem_univ j)]
        ext q
        · cases q with
          | mk b' k => cases b' <;> simp [transversalCNOTFun]
        · cases q with
          | mk b' k =>
            cases b' <;> by_cases hkj : k = j <;> simp [transversalCNOTFun, hkj]
        · simp [transversalCNOTFun]

end PauliAut

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The transversal CNOT matrix on two blocks `Bool × ι` (block `false` as control, block `true`
as target): it maps `|s⟩` to the basis vector with `s (false, i)` added to `s (true, i)` for every
qubit `i : ι` (Gottesman, Section 12.1). -/
def transversalCNOT (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ :=
  Matrix.of fun s' s =>
    if s' = fun p => if p.1 then s (true, p.2) + s (false, p.2) else s (false, p.2) then 1 else 0

/-- The underlying permutation on bit strings of `Bool × ι` induced by transversal CNOT. -/
private def tcnotMap (s : Bool × ι → F2) : Bool × ι → F2 :=
  fun p => if p.1 then s (true, p.2) + s (false, p.2) else s (false, p.2)

omit [Fintype ι] [DecidableEq ι] in
private theorem tcnotMap_invol (s : Bool × ι → F2) : tcnotMap (tcnotMap s) = s := by
  ext p
  cases p with
  | mk b i => cases b <;> simp [tcnotMap, add_assoc, CharTwo.add_self_eq_zero]

omit [Fintype ι] [DecidableEq ι] in
private theorem tcnotMap_add (u v : Bool × ι → F2) :
    tcnotMap (u + v) = tcnotMap u + tcnotMap v := by
  ext p
  cases p with
  | mk b i =>
    cases b
    · simp [tcnotMap]
    · simp only [tcnotMap, Pi.add_apply, ↓reduceIte]
      ring

omit [Fintype ι] [DecidableEq ι] in
private theorem tcnotMap_sub (u v : Bool × ι → F2) :
    tcnotMap (u - v) = tcnotMap u - tcnotMap v := by
  ext p
  cases p with
  | mk b i =>
    cases b
    · simp [tcnotMap]
    · simp only [tcnotMap, Pi.sub_apply, ↓reduceIte]
      ring

private theorem transversalCNOT_apply (s' s : Bool × ι → F2) :
    transversalCNOT ι s' s = if s' = tcnotMap s then 1 else 0 :=
  rfl

private theorem mul_transversalCNOT_apply (M : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ)
    (t' s : Bool × ι → F2) : (M * transversalCNOT ι) t' s = M t' (tcnotMap s) := by
  simp only [Matrix.mul_apply, transversalCNOT_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem transversalCNOT_mul_apply (M : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ)
    (t' s : Bool × ι → F2) : (transversalCNOT ι * M) t' s = M (tcnotMap t') s := by
  simp only [Matrix.mul_apply, transversalCNOT_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (tcnotMap t')]
  · simp [tcnotMap_invol]
  · intro u _ hu
    have hne : t' ≠ tcnotMap u := fun heq => hu (by rw [heq, tcnotMap_invol])
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Transversal CNOT is Hermitian (a self-inverse permutation matrix). -/
theorem transversalCNOT_conjTranspose : (transversalCNOT ι)ᴴ = transversalCNOT ι := by
  ext t' s
  rw [Matrix.conjTranspose_apply, transversalCNOT_apply, transversalCNOT_apply]
  have hiff : s = tcnotMap t' ↔ t' = tcnotMap s :=
    ⟨fun hs => by rw [hs, tcnotMap_invol], fun ht => by rw [ht, tcnotMap_invol]⟩
  simp only [hiff]
  split_ifs <;> simp

/-- Transversal CNOT squares to the identity. -/
theorem transversalCNOT_mul_self : transversalCNOT ι * transversalCNOT ι = 1 := by
  ext t' s
  rw [transversalCNOT_mul_apply, transversalCNOT_apply, Matrix.one_apply]
  have hiff : tcnotMap t' = tcnotMap s ↔ t' = s :=
    ⟨fun heq => by rw [← tcnotMap_invol t', heq, tcnotMap_invol], fun heq => heq ▸ rfl⟩
  simp only [hiff]

/-- Transversal CNOT is unitary. -/
theorem transversalCNOT_mem_unitaryGroup :
    transversalCNOT ι ∈ Matrix.unitaryGroup (Bool × ι → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, transversalCNOT_conjTranspose,
    transversalCNOT_mul_self]

/-- Conjugating a two-block operator `E` by `transversalCNOT ι` permutes its indices by
`tcnotMap`. -/
private theorem conj_transversalCNOT_apply (E : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ)
    (σ τ : Bool × ι → F2) :
    (transversalCNOT ι * E * (transversalCNOT ι)ᴴ) σ τ = E (tcnotMap σ) (tcnotMap τ) := by
  rw [transversalCNOT_conjTranspose, mul_transversalCNOT_apply, transversalCNOT_mul_apply]

/-- Transversal CNOT acts on a state vector by permuting basis labels via `tcnotMap`. -/
private theorem transversalCNOT_mulVec_apply (ψ : (Bool × ι → F2) → ℂ) (t : Bool × ι → F2) :
    (transversalCNOT ι *ᵥ ψ) t = ψ (tcnotMap t) := by
  simp only [Matrix.mulVec, dotProduct, transversalCNOT_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (tcnotMap t)]
  · simp [tcnotMap_invol]
  · intro s _ hs
    have hne : t ≠ tcnotMap s := fun heq => hs (by rw [heq, tcnotMap_invol])
    simp [hne]
  · intro habs
    exact absurd (Finset.mem_univ _) habs

/-- Transversal CNOT conjugates every two-block Pauli matrix according to
`PauliAut.transversalCNOT ι`. -/
theorem transversalCNOT_mul_toMatrix (P : Pauli (Bool × ι)) :
    transversalCNOT ι * toMatrix P =
      toMatrix (PauliAut.transversalCNOT ι P) * transversalCNOT ι := by
  ext t' s
  rw [transversalCNOT_mul_apply, mul_transversalCNOT_apply, PauliAut.transversalCNOT_apply,
    toMatrix_apply, toMatrix_apply]
  have hcond : tcnotMap t' = s + P.x ↔ t' = tcnotMap s + (transversalCNOTFun P).x := by
    change tcnotMap t' = s + P.x ↔ t' = tcnotMap s + tcnotMap P.x
    rw [← tcnotMap_add]
    exact ⟨fun heq => by rw [← tcnotMap_invol t', heq],
      fun heq => by rw [heq, tcnotMap_invol]⟩
  have hdot : (transversalCNOTFun P).z ⬝ᵥ tcnotMap s = P.z ⬝ᵥ s := by
    rw [dotProduct, dotProduct, Fintype.sum_prod_type, Fintype.sum_prod_type,
      Fintype.sum_bool, Fintype.sum_bool, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [transversalCNOTFun, tcnotMap, ↓reduceIte, Bool.false_eq_true]
    generalize P.z (true, i) = a
    generalize P.z (false, i) = b
    generalize s (true, i) = c
    generalize s (false, i) = d
    revert a b c d
    decide
  simp only [hcond, hdot]
  rfl

/-- Transversal CNOT lies in the Clifford group on `Bool × ι`. -/
theorem transversalCNOT_mem_clifford :
    (⟨transversalCNOT ι, transversalCNOT_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (Bool × ι → F2) ℂ) ∈ Clifford (Bool × ι) :=
  (exists_conjAut_eq_of_forall_mul_eq transversalCNOT_mem_unitaryGroup
    (PauliAut.transversalCNOT ι) transversalCNOT_mul_toMatrix).1

end Clifford

namespace FT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Fault tolerance (blockwise non-error-spreading) of transversal CNOT** (Gottesman, Chapter 10,
Definition 10.4): if an operator `E` on two blocks `Bool × ι` is supported on `S`, then after
conjugation by `Clifford.transversalCNOT ι` it is supported on
`S.image (fun p => (false, p.2)) ∪ S.image (fun p => (true, p.2))`. Consequently, within each
block errors remain confined to `S.image Prod.snd` (of size `≤ #S`) and never spread between
distinct qubit indices within a block. -/
theorem isSupportedOn_conj_cnot_block {E : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ}
    {S : Finset (Bool × ι)} (hE : E.IsSupportedOn S) :
    (Clifford.transversalCNOT ι * E * (Clifford.transversalCNOT ι)ᴴ).IsSupportedOn
      (S.image (fun p => (false, p.2)) ∪ S.image (fun p => (true, p.2))) := by
  set T : Finset (Bool × ι) := S.image (fun p => (false, p.2)) ∪ S.image (fun p => (true, p.2))
  have hmem_T_iff : ∀ (b : Bool) (i : ι), (b, i) ∈ T ↔ ∃ c : Bool, (c, i) ∈ S := by
    intro b i
    cases b <;> simp [T]
  have hS_sub : S ⊆ T := by
    rintro ⟨b, i⟩ hp
    exact (hmem_T_iff b i).2 ⟨b, hp⟩
  have hT_false : ∀ {p : Bool × ι}, p ∈ T → (false, p.2) ∈ T := by
    rintro ⟨b, i⟩ hp
    exact (hmem_T_iff false i).2 ((hmem_T_iff b i).1 hp)
  have hT_true : ∀ {p : Bool × ι}, p ∈ T → (true, p.2) ∈ T := by
    rintro ⟨b, i⟩ hp
    exact (hmem_T_iff true i).2 ((hmem_T_iff b i).1 hp)
  have hnotT_false : ∀ {p : Bool × ι}, p ∉ T → (false, p.2) ∉ T := fun {p} hp h =>
    hp ((hmem_T_iff p.1 p.2).2 ((hmem_T_iff false p.2).1 h))
  have hnotT_true : ∀ {p : Bool × ι}, p ∉ T → (true, p.2) ∉ T := fun {p} hp h =>
    hp ((hmem_T_iff p.1 p.2).2 ((hmem_T_iff true p.2).1 h))
  have htcnot_eq : ∀ {σ σ' : Bool × ι → F2} {p : Bool × ι},
      σ (false, p.2) = σ' (false, p.2) → σ (true, p.2) = σ' (true, p.2) →
      Clifford.tcnotMap σ p = Clifford.tcnotMap σ' p := by
    intro σ σ' p hf ht
    cases p with
    | mk b i => cases b <;> simp [Clifford.tcnotMap, hf, ht]
  refine ⟨fun σ τ ⟨p, hpT, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [Clifford.conj_transversalCNOT_apply]
    have hfnot : (false, p.2) ∉ S := fun h => hnotT_false hpT (hS_sub h)
    have htnot : (true, p.2) ∉ S := fun h => hnotT_true hpT (hS_sub h)
    by_cases hfeq : σ (false, p.2) = τ (false, p.2)
    · have hteq : σ (true, p.2) ≠ τ (true, p.2) := by
        cases p with
        | mk b i =>
          cases b
          · exact absurd hfeq hne
          · exact hne
      refine hE.1 _ _ ⟨(true, p.2), htnot, ?_⟩
      simp only [Clifford.tcnotMap, ↓reduceIte, hfeq]
      intro hadd
      exact hteq (add_right_cancel hadd)
    · exact hE.1 _ _ ⟨(false, p.2), hfnot, hfeq⟩
  · rw [Clifford.conj_transversalCNOT_apply, Clifford.conj_transversalCNOT_apply]
    refine hE.apply_eq
      (fun p hpS => htcnot_eq (h1 _ (hT_false (hS_sub hpS))) (h1 _ (hT_true (hS_sub hpS))))
      (fun p hpS => htcnot_eq (h2 _ (hT_false (hS_sub hpS))) (h2 _ (hT_true (hS_sub hpS))))
      (fun p _ => ?_)
    by_cases hpT : p ∈ T
    · rw [htcnot_eq (h1 _ (hT_false hpT)) (h1 _ (hT_true hpT)),
        htcnot_eq (h2 _ (hT_false hpT)) (h2 _ (hT_true hpT))]
    · exact iff_of_true
        (htcnot_eq (h3 _ (hnotT_false hpT)) (h3 _ (hnotT_true hpT)))
        (htcnot_eq (h4 _ (hnotT_false hpT)) (h4 _ (hnotT_true hpT)))

/-- The number of sites in each block touched by an error after transversal CNOT is at most the
number of distinct qubit indices in the initial error support (hence at most `#S`). -/
theorem card_filter_block_conj_cnot_le {E : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ}
    {S : Finset (Bool × ι)} (hE : E.IsSupportedOn S) (b : Bool) :
    ((Clifford.transversalCNOT ι * E * (Clifford.transversalCNOT ι)ᴴ).opSupport.filter
      (fun p => p.1 = b)).card ≤ (S.image Prod.snd).card := by
  have hsub := Matrix.opSupport_subset_iff.2 (isSupportedOn_conj_cnot_block hE)
  have hfilt : ((Clifford.transversalCNOT ι * E * (Clifford.transversalCNOT ι)ᴴ).opSupport.filter
      (fun p => p.1 = b)) ⊆ (S.image Prod.snd).image (fun i => (b, i)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    have hpT := hsub hp.1
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hpT
    rw [Finset.mem_image]
    rcases hpT with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
    · exact ⟨q.2, Finset.mem_image.2 ⟨q, hq, rfl⟩, by simpa using hp.2.symm⟩
    · exact ⟨q.2, Finset.mem_image.2 ⟨q, hq, rfl⟩, by simpa using hp.2.symm⟩
  exact (Finset.card_le_card hfilt).trans Finset.card_image_le

end FT

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal CNOT preserves the stabilizer of any CSS code** (Gottesman, Section 12.1):
applying `CNOT^⊗n` between two copies of an arbitrary CSS code `C` maps `C.twoBlock.toStabCode`
onto itself. -/
theorem mapAut_transversalCNOT (C : CSSCode ι) :
    C.twoBlock.toStabCode.mapAut (PauliAut.transversalCNOT ι) = C.twoBlock.toStabCode := by
  ext P
  rw [StabCode.mem_mapAut, PauliAut.inv_transversalCNOT, mem_toStabCode, mem_toStabCode,
    mem_twoBlock_C_X, mem_twoBlock_C_Z, mem_twoBlock_C_X, mem_twoBlock_C_Z]
  simp only [PauliAut.transversalCNOT_apply, Pauli.transversalCNOTFun, ↓reduceIte,
    Bool.false_eq_true]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, ⟨hz0, hz1⟩, hp⟩
    refine ⟨⟨hx0, ?_⟩, ⟨?_, hz1⟩, hp⟩
    · have h : (fun i => P.x (true, i)) =
          (fun i => P.x (true, i) + P.x (false, i)) + (fun i => P.x (false, i)) := by
        funext i; simp [add_assoc, CharTwo.add_self_eq_zero]
      rw [h]
      exact C.C_X.add_mem hx1 hx0
    · have h : (fun i => P.z (false, i)) =
          (fun i => P.z (false, i) + P.z (true, i)) + (fun i => P.z (true, i)) := by
        funext i; simp [add_assoc, CharTwo.add_self_eq_zero]
      rw [h]
      exact C.C_Z.add_mem hz0 hz1
  · rintro ⟨⟨hx0, hx1⟩, ⟨hz0, hz1⟩, hp⟩
    exact ⟨⟨hx0, C.C_X.add_mem hx1 hx0⟩, ⟨C.C_Z.add_mem hz0 hz1, hz1⟩, hp⟩

/-- **Exact logical CNOT on CSS coset states** (Gottesman, Section 12.1; Zhou et al., AFT):
for ANY CSS code `C` and any coset representatives `u, v : ι → F2`, transversal CNOT maps
`|u + C_X⟩ ⊗ |v + C_X⟩` to `|u + C_X⟩ ⊗ |v + u + C_X⟩`. -/
theorem transversalCNOT_mulVec_cosetState (C : CSSCode ι) (u v : ι → F2) :
    Clifford.transversalCNOT ι *ᵥ
        C.twoBlock.cosetState (fun p => if p.1 then v p.2 else u p.2) =
      C.twoBlock.cosetState (fun p => if p.1 then v p.2 + u p.2 else u p.2) := by
  classical
  ext t
  rw [Clifford.transversalCNOT_mulVec_apply]
  set w : Bool × ι → F2 := fun p => if p.1 then v p.2 else u p.2
  have hw' : (fun p : Bool × ι => if p.1 then v p.2 + u p.2 else u p.2) = Clifford.tcnotMap w := by
    ext p
    cases p with
    | mk b i => cases b <;> simp [w, Clifford.tcnotMap]
  rw [hw']
  simp only [cosetState]
  have hiff : Clifford.tcnotMap t - w ∈ C.twoBlock.C_X ↔
      t - Clifford.tcnotMap w ∈ C.twoBlock.C_X := by
    have heq : Clifford.tcnotMap t - w = Clifford.tcnotMap (t - Clifford.tcnotMap w) := by
      rw [Clifford.tcnotMap_sub, Clifford.tcnotMap_invol]
    rw [heq]
    set y := t - Clifford.tcnotMap w
    simp only [mem_twoBlock_C_X, Clifford.tcnotMap, ↓reduceIte, Bool.false_eq_true]
    constructor
    · rintro ⟨hy0, hy1⟩
      refine ⟨hy0, ?_⟩
      have h : (fun i => y (true, i)) =
          (fun i => y (true, i) + y (false, i)) + (fun i => y (false, i)) := by
        funext i; simp [add_assoc, CharTwo.add_self_eq_zero]
      rw [h]
      exact C.C_X.add_mem hy1 hy0
    · rintro ⟨hy0, hy1⟩
      exact ⟨hy0, C.C_X.add_mem hy1 hy0⟩
  simp [hiff]

/-- Transversal CNOT preserves the code space of two copies of any CSS code. -/
theorem map_codeSpace_transversalCNOT (C : CSSCode ι) :
    C.twoBlock.toStabCode.codeSpace.map (Clifford.transversalCNOT ι).mulVecLin =
      C.twoBlock.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq
    Clifford.transversalCNOT_mem_unitaryGroup (PauliAut.transversalCNOT ι)
    Clifford.transversalCNOT_mul_toMatrix]
  change (C.twoBlock.toStabCode.mapAut (PauliAut.transversalCNOT ι)).codeSpace = _
  rw [C.mapAut_transversalCNOT]

end CSSCode

/-! ### Part 3: Transversal Hadamard on CSS codes -/

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- The action of transversal Hadamard `H^⊗n` on a Pauli operator in normal form: it swaps the `x`
and `z` vectors and multiplies by `(-1)^(x · z)`. -/
def transversalHFun (P : Pauli ι) : Pauli ι :=
  ⟨P.z, P.x, P.phase + F2.toPhase (P.x ⬝ᵥ P.z)⟩

theorem transversalHFun_invol (P : Pauli ι) : transversalHFun (transversalHFun P) = P := by
  ext1
  · rfl
  · rfl
  · simp only [transversalHFun, dotProduct_comm P.z P.x, add_assoc]
    generalize P.x ⬝ᵥ P.z = a
    generalize P.phase = k
    revert a k
    decide

theorem transversalHFun_scalar (k : ZMod 4) :
    transversalHFun (scalar k : Pauli ι) = scalar k := by
  ext1 <;> simp [transversalHFun]

theorem transversalHFun_mul (P Q : Pauli ι) :
    transversalHFun (P * Q) = transversalHFun P * transversalHFun Q := by
  ext1
  · rfl
  · rfl
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) +
        F2.toPhase ((P.x + Q.x) ⬝ᵥ (P.z + Q.z)) =
      P.phase + F2.toPhase (P.x ⬝ᵥ P.z) + (Q.phase + F2.toPhase (Q.x ⬝ᵥ Q.z)) +
        F2.toPhase (P.x ⬝ᵥ Q.z)
    rw [add_dotProduct, dotProduct_add, dotProduct_add, dotProduct_comm Q.x P.z]
    simp only [map_add]
    generalize P.z ⬝ᵥ Q.x = a
    generalize P.x ⬝ᵥ P.z = b
    generalize P.x ⬝ᵥ Q.z = c
    generalize Q.x ⬝ᵥ Q.z = d
    generalize P.phase = k
    generalize Q.phase = k'
    revert a b c d k k'
    decide

end Pauli

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal Hadamard `H^⊗n`, as a phase-fixing automorphism of the Pauli group (Gottesman,
Section 12.1). It equals the commuting product of `PauliAut.hadamard i` over `i : ι`
(`PauliAut.transversalH_eq_noncommProd`). -/
def transversalH (ι : Type*) [Fintype ι] [DecidableEq ι] : PauliAut ι :=
  mk { toFun := transversalHFun
       invFun := transversalHFun
       left_inv := transversalHFun_invol
       right_inv := transversalHFun_invol
       map_mul' := transversalHFun_mul }
    transversalHFun_scalar

@[simp] theorem transversalH_apply (P : Pauli ι) : transversalH ι P = transversalHFun P :=
  rfl

/-- Transversal Hadamard is an involution on the Pauli group. -/
theorem transversalH_mul_transversalH : transversalH ι * transversalH ι = 1 :=
  ext transversalHFun_invol

/-- Transversal Hadamard is its own inverse. -/
@[simp] theorem inv_transversalH : (transversalH ι)⁻¹ = transversalH ι :=
  inv_eq_of_mul_eq_one_right transversalH_mul_transversalH

/-- Transversal Hadamard sends every purely `X`-type Pauli operator `X^u` to `Z^u`. -/
@[simp] theorem transversalH_ofX (u : ι → F2) :
    transversalH ι (Pauli.ofX u) = Pauli.ofZ u := by
  ext1 <;> simp [transversalHFun]

/-- Transversal Hadamard sends every purely `Z`-type Pauli operator `Z^u` to `X^u`. -/
@[simp] theorem transversalH_ofZ (u : ι → F2) :
    transversalH ι (Pauli.ofZ u) = Pauli.ofX u := by
  ext1 <;> simp [transversalHFun]

private theorem pairwise_commute_hadamard :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j => Commute (hadamard i) (hadamard j) := by
  intro i _ j _ hij
  refine ext fun P => ?_
  ext k
  · simp only [mul_apply, hadamard_apply, hadamardFun, Function.update_of_ne hij,
      Function.update_of_ne hij.symm]
    exact congrFun (Function.update_comm hij.symm (P.z j) (P.z i) P.x) k
  · simp only [mul_apply, hadamard_apply, hadamardFun, Function.update_of_ne hij,
      Function.update_of_ne hij.symm]
    exact congrFun (Function.update_comm hij.symm (P.x j) (P.x i) P.z) k
  · simp only [mul_apply, hadamard_apply, hadamardFun, Function.update_of_ne hij,
      Function.update_of_ne hij.symm]
    abel

/-- Transversal Hadamard equals the commuting product of `PauliAut.hadamard i` over `i : ι`. -/
theorem transversalH_eq_noncommProd :
    transversalH ι = Finset.univ.noncommProd (fun i => hadamard i) pairwise_commute_hadamard := by
  have hX : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => hadamard i) hs) (X j) = if j ∈ s then Z j else X j := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja
        simp only [Finset.mem_insert, true_or, ↓reduceIte, ha]
        exact hadamard_X j
      · simp only [Finset.mem_insert, hja, false_or]
        split_ifs
        · exact hadamard_apply_of_eq_zero a (by simp) (by simp [hja])
        · exact hadamard_apply_of_eq_zero a (by simp [hja]) (by simp)
  have hZ : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => hadamard i) hs) (Z j) = if j ∈ s then X j else Z j := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja
        simp only [Finset.mem_insert, true_or, ↓reduceIte, ha]
        exact hadamard_Z j
      · simp only [Finset.mem_insert, hja, false_or]
        split_ifs
        · exact hadamard_apply_of_eq_zero a (by simp [hja]) (by simp)
        · exact hadamard_apply_of_eq_zero a (by simp) (by simp [hja])
  refine ext_gen (fun j => ?_) (fun j => ?_)
  · rw [hX, ite_eq_left (Finset.mem_univ j), GenPauli.X_def, GenPauli.Z_def, transversalH_ofX]
  · rw [hZ, ite_eq_left (Finset.mem_univ j), GenPauli.X_def, GenPauli.Z_def, transversalH_ofZ]

end PauliAut

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal Hadamard `H^⊗n` on the qubit register `ι` (Gottesman, Section 12.1). -/
noncomputable def transversalH (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun _ => Qubit.hadamard

/-- Transversal Hadamard is unitary. -/
theorem transversalH_mem_unitaryGroup :
    transversalH ι ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [transversalH, piKron_eq_noncommProd_onSite]
  exact noncommProd_mem_unitaryGroup Finset.univ _ _ fun i _ => hadamard_mem_unitaryGroup i

/-- Transversal Hadamard conjugates every Pauli matrix according to `PauliAut.transversalH ι`. -/
theorem transversalH_mul_toMatrix (P : Pauli ι) :
    transversalH ι * toMatrix P = toMatrix (PauliAut.transversalH ι P) * transversalH ι := by
  rw [transversalH, piKron_eq_noncommProd_onSite, PauliAut.transversalH_eq_noncommProd]
  exact noncommProd_mul_toMatrix Finset.univ _ _ _ _
    (fun i _ Q => hadamard_mul_toMatrix i Q) P

/-- Transversal Hadamard lies in the Clifford group. -/
theorem transversalH_mem_clifford :
    (⟨transversalH ι, transversalH_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq transversalH_mem_unitaryGroup
    (PauliAut.transversalH ι) transversalH_mul_toMatrix).1

end Clifford

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal Hadamard exchanges a CSS code with its dual** (Gottesman, Section 12.1):
for any CSS code `C`, `H^⊗n` maps `C.toStabCode` to `C.dual.toStabCode`. -/
theorem mapAut_transversalH (C : CSSCode ι) :
    C.toStabCode.mapAut (PauliAut.transversalH ι) = C.dual.toStabCode := by
  ext P
  rw [StabCode.mem_mapAut, PauliAut.inv_transversalH, mem_toStabCode, mem_toStabCode,
    PauliAut.transversalH_apply, Pauli.transversalHFun, dual_C_X, dual_C_Z]
  dsimp only
  constructor
  · rintro ⟨hz, hx, hp⟩
    have hdot : P.x ⬝ᵥ P.z = 0 := C.dotProduct_eq_zero' hz hx
    rw [hdot, F2.toPhase_zero, add_zero] at hp
    exact ⟨hx, hz, hp⟩
  · rintro ⟨hx, hz, hp⟩
    have hdot : P.x ⬝ᵥ P.z = 0 := C.dotProduct_eq_zero' hz hx
    exact ⟨hz, hx, by rw [hp, hdot, F2.toPhase_zero, add_zero]⟩

/-- For any self-dual CSS code `C`, transversal Hadamard preserves the stabilizer. -/
theorem IsSelfDual.mapAut_transversalH {C : CSSCode ι} (h : C.IsSelfDual) :
    C.toStabCode.mapAut (PauliAut.transversalH ι) = C.toStabCode := by
  rw [CSSCode.mapAut_transversalH, (isSelfDual_iff_dual_eq C).1 h]

/-- For any self-dual CSS code `C`, transversal Hadamard preserves the code space. -/
theorem IsSelfDual.map_codeSpace_transversalH {C : CSSCode ι} (h : C.IsSelfDual) :
    C.toStabCode.codeSpace.map (Clifford.transversalH ι).mulVecLin = C.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq
    Clifford.transversalH_mem_unitaryGroup (PauliAut.transversalH ι)
    Clifford.transversalH_mul_toMatrix]
  change (C.toStabCode.mapAut (PauliAut.transversalH ι)).codeSpace = _
  rw [h.mapAut_transversalH]

end CSSCode

/-! ### Part 4: Transversal Phase gate `S = R_{π/4}` on doubly-even self-dual CSS codes -/

namespace Pauli

variable {ι : Type*} [Fintype ι]

/-- The action of transversal phase gate `(R_{π/4})^⊗n` on a Pauli operator in normal form:
it adds `x` to `z` and adds `|x| mod 4` to the phase (`X^x ↦ i^{|x|} X^x Z^x`, `Z^z ↦ Z^z`). -/
def transversalSFun (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.z + P.x, P.phase + (hammingNorm P.x : ZMod 4)⟩

/-- The inverse action of transversal phase gate on a Pauli operator in normal form. -/
def transversalSInvFun (P : Pauli ι) : Pauli ι :=
  ⟨P.x, P.z + P.x, P.phase - (hammingNorm P.x : ZMod 4)⟩

theorem transversalSInvFun_transversalSFun (P : Pauli ι) :
    transversalSInvFun (transversalSFun P) = P := by
  ext1
  · rfl
  · simp [transversalSInvFun, transversalSFun, add_assoc, F2.vec_add_self]
  · simp [transversalSInvFun, transversalSFun]

theorem transversalSFun_transversalSInvFun (P : Pauli ι) :
    transversalSFun (transversalSInvFun P) = P := by
  ext1
  · rfl
  · simp [transversalSInvFun, transversalSFun, add_assoc, F2.vec_add_self]
  · simp [transversalSInvFun, transversalSFun]

theorem transversalSFun_scalar (k : ZMod 4) :
    transversalSFun (scalar k : Pauli ι) = scalar k := by
  ext1 <;> simp [transversalSFun]

theorem transversalSFun_mul (P Q : Pauli ι) :
    transversalSFun (P * Q) = transversalSFun P * transversalSFun Q := by
  ext1
  · rfl
  · change P.z + Q.z + (P.x + Q.x) = P.z + P.x + (Q.z + Q.x)
    abel
  · change P.phase + Q.phase + F2.toPhase (P.z ⬝ᵥ Q.x) + (hammingNorm (P.x + Q.x) : ZMod 4) =
      P.phase + (hammingNorm P.x : ZMod 4) + (Q.phase + (hammingNorm Q.x : ZMod 4)) +
        F2.toPhase ((P.z + P.x) ⬝ᵥ Q.x)
    rw [hammingNorm_add_zmod4, add_dotProduct, map_add]
    abel

end Pauli

namespace PauliAut

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal phase gate `(R_{π/4})^⊗n`, as a phase-fixing automorphism of the Pauli group
(Gottesman, Section 12.1). It equals the commuting product of `PauliAut.phaseGate i` over `i : ι`
(`PauliAut.transversalS_eq_noncommProd`). -/
def transversalS (ι : Type*) [Fintype ι] [DecidableEq ι] : PauliAut ι :=
  mk { toFun := transversalSFun
       invFun := transversalSInvFun
       left_inv := transversalSInvFun_transversalSFun
       right_inv := transversalSFun_transversalSInvFun
       map_mul' := transversalSFun_mul }
    transversalSFun_scalar

@[simp] theorem transversalS_apply (P : Pauli ι) : transversalS ι P = transversalSFun P :=
  rfl

@[simp] theorem inv_transversalS_apply (P : Pauli ι) :
    (transversalS ι)⁻¹ P = transversalSInvFun P :=
  rfl

/-- Transversal phase gate maps `X^x` to `i^{|x|} X^x Z^x`. -/
theorem transversalS_ofX (x : ι → F2) :
    transversalS ι (Pauli.ofX x) = ⟨x, x, (hammingNorm x : ZMod 4)⟩ := by
  ext1 <;> simp [transversalSFun]

/-- Transversal phase gate fixes every purely `Z`-type Pauli operator `Z^z`. -/
@[simp] theorem transversalS_ofZ (z : ι → F2) :
    transversalS ι (Pauli.ofZ z) = Pauli.ofZ z := by
  ext1 <;> simp [transversalSFun]

/-- When a logical `X̄ = X^u` has Hamming weight `1 (mod 4)`, transversal `S` maps `X̄ ↦ i X̄ Z̄`
(i.e. `X̄ ↦ Ȳ`), acting as logical `S`. -/
theorem transversalS_ofX_of_mod_four_eq_one {u : ι → F2} (hu : hammingNorm u % 4 = 1) :
    transversalS ι (Pauli.ofX u) = Pauli.scalar 1 * Pauli.ofX u * Pauli.ofZ u := by
  rw [transversalS_ofX]
  ext1
  · simp
  · simp
  · simp only [GenPauli.mul_phase, GenPauli.scalar_phase, GenPauli.ofX_phase, GenPauli.ofZ_phase,
      GenPauli.scalar_z, GenPauli.ofZ_x, dotProduct_zero, zero_dotProduct, F2.toPhase_zero,
      add_zero]
    have h4 : (hammingNorm u : ZMod 4) = ((hammingNorm u % 4 : ℕ) : ZMod 4) := by
      conv_lhs => rw [← Nat.div_add_mod (hammingNorm u) 4]
      push_cast
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    rw [h4, hu]
    rfl

/-- When a logical `X̄ = X^u` has Hamming weight `3 (mod 4)` (as in the `[[7, 1, 3]]` Steane code),
transversal `S` maps `X̄ ↦ -i X̄ Z̄ = -Ȳ`, acting as logical `S†`. -/
theorem transversalS_ofX_of_mod_four_eq_three {u : ι → F2} (hu : hammingNorm u % 4 = 3) :
    transversalS ι (Pauli.ofX u) = -(Pauli.scalar 1 * Pauli.ofX u * Pauli.ofZ u) := by
  rw [transversalS_ofX]
  ext1
  · simp
  · simp
  · simp only [GenPauli.neg_phase, GenPauli.mul_phase, GenPauli.scalar_phase, GenPauli.ofX_phase,
      GenPauli.ofZ_phase, GenPauli.scalar_z, GenPauli.ofZ_x, dotProduct_zero, zero_dotProduct,
      F2.toPhase_zero, add_zero]
    have h4 : (hammingNorm u : ZMod 4) = ((hammingNorm u % 4 : ℕ) : ZMod 4) := by
      conv_lhs => rw [← Nat.div_add_mod (hammingNorm u) 4]
      push_cast
      rw [show (4 : ZMod 4) = 0 by decide, zero_mul, zero_add]
    rw [h4, hu]
    decide

private theorem pairwise_commute_phaseGate :
    ((Finset.univ : Finset ι) : Set ι).Pairwise fun i j =>
      Commute (phaseGate i) (phaseGate j) := by
  intro i _ j _ hij
  refine ext fun P => ?_
  ext k
  · rfl
  · simp only [mul_apply, phaseGate_apply, phaseFun, Function.update_of_ne hij,
      Function.update_of_ne hij.symm]
    exact congrFun (Function.update_comm hij.symm (P.z j + P.x j) (P.z i + P.x i) P.z) k
  · simp only [mul_apply, phaseGate_apply, phaseFun]
    abel

/-- Transversal phase gate equals the commuting product of `PauliAut.phaseGate i` over `i : ι`. -/
theorem transversalS_eq_noncommProd :
    transversalS ι = Finset.univ.noncommProd (fun i => phaseGate i) pairwise_commute_phaseGate := by
  have hX : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => phaseGate i) hs) (X j) = if j ∈ s then Y j else X j := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      by_cases hja : j = a
      · subst hja
        simp only [Finset.mem_insert, true_or, ↓reduceIte, ha]
        exact phaseGate_X j
      · simp only [Finset.mem_insert, hja, false_or]
        split_ifs
        · exact phaseGate_apply_of_eq_zero a (by simp [hja])
        · exact phaseGate_apply_of_eq_zero a (by simp [hja])
  have hZ : ∀ (s : Finset ι) (hs) (j : ι),
      (s.noncommProd (fun i => phaseGate i) hs) (Z j) = Z j := by
    intro s hs j
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, mul_apply, ih]
      exact phaseGate_apply_of_eq_zero a (by simp)
  refine ext_gen (fun j => ?_) (fun j => ?_)
  · rw [hX, ite_eq_left (Finset.mem_univ j), GenPauli.X_def, transversalS_ofX]
    ext1
    · rfl
    · rfl
    · simp only [Y_phase, hammingNorm_eq_sum_val]
      rw [Finset.sum_eq_single j]
      · simp [show (1 : F2).val = 1 from rfl]
      · intro i _ hij
        simp [hij]
      · intro habs
        exact absurd (Finset.mem_univ j) habs
  · rw [hZ, GenPauli.Z_def, transversalS_ofZ]

end PauliAut

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal phase gate `(R_{π/4})^⊗n` on the qubit register `ι` (Gottesman, Section 12.1). -/
noncomputable def transversalS (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun _ => Qubit.rot (Real.pi / 4)

/-- Transversal phase gate is unitary. -/
theorem transversalS_mem_unitaryGroup :
    transversalS ι ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [transversalS, piKron_eq_noncommProd_onSite]
  exact noncommProd_mem_unitaryGroup Finset.univ _ _ fun i _ => rot_mem_unitaryGroup (Real.pi / 4) i

/-- Transversal phase gate conjugates every Pauli matrix according to `PauliAut.transversalS ι`. -/
theorem transversalS_mul_toMatrix (P : Pauli ι) :
    transversalS ι * toMatrix P = toMatrix (PauliAut.transversalS ι P) * transversalS ι := by
  rw [transversalS, piKron_eq_noncommProd_onSite, PauliAut.transversalS_eq_noncommProd]
  exact noncommProd_mul_toMatrix Finset.univ _ _ _ _
    (fun i _ Q => phaseGate_mul_toMatrix i Q) P

/-- Transversal phase gate lies in the Clifford group. -/
theorem transversalS_mem_clifford :
    (⟨transversalS ι, transversalS_mem_unitaryGroup⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι :=
  (exists_conjAut_eq_of_forall_mul_eq transversalS_mem_unitaryGroup
    (PauliAut.transversalS ι) transversalS_mul_toMatrix).1

end Clifford

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Transversal phase gate preserves the stabilizer of any doubly-even self-dual CSS code**
(Gottesman, Section 12.1): if `C.IsSelfDual` and `C.IsDoublyEven`, then `S^⊗n` maps `C.toStabCode`
onto itself. -/
theorem IsSelfDual.mapAut_transversalS {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hDE : C.IsDoublyEven) :
    C.toStabCode.mapAut (PauliAut.transversalS ι) = C.toStabCode := by
  ext P
  rw [StabCode.mem_mapAut, mem_toStabCode, mem_toStabCode, PauliAut.inv_transversalS_apply,
    Pauli.transversalSInvFun]
  dsimp only
  constructor
  · rintro ⟨hx, hzx, hp⟩
    have hxZ : P.x ∈ C.C_Z := hSD ▸ hx
    have h4 : (hammingNorm P.x : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hDE P.x hx)
    rw [h4, sub_zero] at hp
    refine ⟨hx, ?_, hp⟩
    have hz : P.z = (P.z + P.x) + P.x := by rw [add_assoc, F2.vec_add_self, add_zero]
    rw [hz]
    exact C.C_Z.add_mem hzx hxZ
  · rintro ⟨hx, hz, hp⟩
    have hxZ : P.x ∈ C.C_Z := hSD ▸ hx
    have h4 : (hammingNorm P.x : ZMod 4) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (hDE P.x hx)
    exact ⟨hx, C.C_Z.add_mem hz hxZ, by rw [hp, h4, sub_zero]⟩

/-- For any doubly-even self-dual CSS code `C`, transversal phase gate preserves the code space. -/
theorem IsSelfDual.map_codeSpace_transversalS {C : CSSCode ι} (hSD : C.IsSelfDual)
    (hDE : C.IsDoublyEven) :
    C.toStabCode.codeSpace.map (Clifford.transversalS ι).mulVecLin = C.toStabCode.codeSpace := by
  conv_lhs => rw [StabCode.codeSpace]
  rw [Pauli.map_fixedSpace_of_forall_mul_eq
    Clifford.transversalS_mem_unitaryGroup (PauliAut.transversalS ι)
    Clifford.transversalS_mul_toMatrix]
  change (C.toStabCode.mapAut (PauliAut.transversalS ι)).codeSpace = _
  rw [hSD.mapAut_transversalS hDE]

end CSSCode

/-! ### Part 5: Transversal non-Clifford `T` gate on triorthogonal CSS codes -/

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Transversal non-Clifford `T = R_{π/8}` gate `(R_{π/8})^⊗n` on the qubit register `ι`
(Gottesman, Chapter 13; Bravyi–Haah; Bluvstein et al.). -/
noncomputable def transversalT (ι : Type*) [Fintype ι] [DecidableEq ι] :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKron fun _ => Qubit.rot (Real.pi / 8)

/-- Transversal `T` gate is unitary. -/
theorem transversalT_mem_unitaryGroup :
    transversalT ι ∈ Matrix.unitaryGroup (ι → F2) ℂ := by
  rw [transversalT, piKron_eq_noncommProd_onSite]
  exact noncommProd_mem_unitaryGroup Finset.univ _ _ fun i _ => rot_mem_unitaryGroup (Real.pi / 8) i

/-- Explicit diagonal form of transversal `T`: on a computational basis state `|s⟩`, `T^⊗n` acts
as the phase `e^{-i n π/8} e^{i |s| π/4}`, depending only on the Hamming weight `|s|` of `s`. -/
theorem transversalT_eq_diagonal :
    transversalT ι = Matrix.diagonal fun s =>
      Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp ((hammingNorm s : ℂ) * (Real.pi / 4) * Complex.I) := by
  ext t s
  rw [transversalT, Matrix.piKron_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts
    simp only [↓reduceIte, Qubit.rot, Matrix.diagonal_apply_eq]
    have hfac : ∀ i : ι,
        Complex.exp ((-1 : ℂ) ^ ((t i).val + 1) * (Real.pi / 8 : ℝ) * Complex.I) =
          Complex.exp (-((Real.pi : ℂ) / 8) * Complex.I +
            ((t i).val : ℂ) * ((Real.pi : ℂ) / 4) * Complex.I) := by
      intro i
      congr 1
      rcases F2.eq_zero_or_eq_one (t i) with h | h <;> rw [h]
      · simp only [show (0 : F2).val = 0 from rfl, zero_add, pow_one, Nat.cast_zero, zero_mul]
        push_cast
        ring
      · simp only [show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num,
          Nat.cast_one, one_mul]
        push_cast
        ring
    simp_rw [hfac, ← Complex.exp_sum, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.sum_mul, ← Complex.exp_add]
    congr 1
    rw [hammingNorm_eq_sum_val, Nat.cast_sum]
    ring
  · simp only [hts, ↓reduceIte]
    have hex : ∃ i : ι, t i ≠ s i := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Qubit.rot, hi])

/-- Transversal `T` gate commutes with every Pauli `Z` operator. -/
theorem transversalT_mul_toMatrix_Z (j : ι) :
    transversalT ι * toMatrix (Z j) = toMatrix (Z j) * transversalT ι := by
  ext t s
  rw [transversalT_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal, toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

/-- Conjugating `X j` by transversal `T` yields `phaseGate j * X j` (exactly, with no global
phase). -/
theorem transversalT_mul_toMatrix_X (j : ι) :
    transversalT ι * toMatrix (X j) = (phaseGate j * toMatrix (X j)) * transversalT ι := by
  let rest : Matrix (ι → F2) (ι → F2) ℂ :=
    ({j}ᶜ : Finset ι).noncommProd (fun i => Qubit.onSite i (Qubit.rot (Real.pi / 8)))
      ((pairwise_commute_onSite (fun _ => Qubit.rot (Real.pi / 8))).mono (by simp))
  have hprod : transversalT ι = tGate j * rest := by
    dsimp only [rest]
    rw [transversalT, noncommProd_onSite_eq_piKron, tGate, rot, Qubit.onSite, Matrix.piKron_mul]
    congr 1
    funext i
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  have hcomm_rest : rest * toMatrix (X j) = toMatrix (X j) * rest := by
    have hstep : ∀ (s : Finset ι) (hs) (_ : j ∉ s),
        s.noncommProd (fun i => Qubit.onSite i (Qubit.rot (Real.pi / 8))) hs * toMatrix (X j) =
          toMatrix (X j) *
            s.noncommProd (fun i => Qubit.onSite i (Qubit.rot (Real.pi / 8))) hs := by
      intro s hs hj
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        have hja : j ≠ a := fun h => hj (h ▸ Finset.mem_insert_self a s)
        have hjs : j ∉ s := fun h => hj (Finset.mem_insert_of_mem h)
        rw [Finset.noncommProd_insert_of_notMem s a _ _ ha, Matrix.mul_assoc,
          ih _ hjs, ← Matrix.mul_assoc]
        change (tGate a * toMatrix (X j)) * _ = _
        rw [tGate_mul_toMatrix_X_of_ne hja, Matrix.mul_assoc]
        rfl
    exact hstep ({j}ᶜ) _ (by simp)
  rw [hprod, Matrix.mul_assoc, hcomm_rest, ← Matrix.mul_assoc, tGate_mul_toMatrix_X,
    Matrix.mul_assoc]

/-- Transversal `T` gate lies in the third level `C_3` of the Clifford hierarchy. -/
theorem transversalT_mem_hierarchy_three :
    (⟨transversalT ι, transversalT_mem_unitaryGroup⟩ : Matrix.unitaryGroup (ι → F2) ℂ) ∈
      hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff_generators]
  let T : Matrix.unitaryGroup (ι → F2) ℂ := ⟨transversalT ι, transversalT_mem_unitaryGroup⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · let S : Matrix.unitaryGroup (ι → F2) ℂ :=
      ⟨phaseGate j, rot_mem_unitaryGroup (Real.pi / 4) j⟩
    have hconj : T * Pauli.toUnitary (X j) * T⁻¹ = S * Pauli.toUnitary (X j) := by
      apply Subtype.ext
      change transversalT ι * toMatrix (X j) * (transversalT ι)ᴴ = phaseGate j * toMatrix (X j)
      rw [transversalT_mul_toMatrix_X, Matrix.mul_assoc, mul_conjTranspose_self T, Matrix.mul_one]
    rw [hconj]
    exact mul_mem (phaseGate_mem_clifford j) (ofPauli (X j)).property
  · have hconj : T * Pauli.toUnitary (Z j) * T⁻¹ = Pauli.toUnitary (Z j) := by
      apply Subtype.ext
      change transversalT ι * toMatrix (Z j) * (transversalT ι)ᴴ = toMatrix (Z j)
      rw [transversalT_mul_toMatrix_Z, Matrix.mul_assoc, mul_conjTranspose_self T, Matrix.mul_one]
    rw [hconj]
    exact (ofPauli (Z j)).property

end Clifford

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The eighth root of unity `e^{i k π/4}` depends only on `k mod 8`. -/
private theorem exp_nat_mul_pi_div_four_I (k : ℕ) :
    Complex.exp ((k : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp (((k % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) := by
  have hsplit : (k : ℂ) * (Real.pi / 4) * Complex.I =
      ((k / 8 : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        ((k % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I := by
    have hnat : (k : ℂ) = 8 * ((k / 8 : ℕ) : ℂ) + ((k % 8 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod k 8).symm
    rw [hnat]
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow, one_mul]

/-- **Transversal `T` gate action on CSS coset states** (Gottesman, Chapter 13; Bravyi–Haah):
whenever all strings in the coset `u + C_X` have the same Hamming weight modulo `8`, `T^⊗n` acts on
the coset state `|u + C_X⟩` as multiplication by the phase
`e^{-i n π/8} e^{i (|u| mod 8) π/4}`. -/
theorem transversalT_mulVec_cosetState (C : CSSCode ι) (u : ι → F2)
    (h : ∀ x ∈ C.C_X, hammingNorm (u + x) % 8 = hammingNorm u % 8) :
    Clifford.transversalT ι *ᵥ C.cosetState u =
      (Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (((hammingNorm u % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I)) •
        C.cosetState u := by
  classical
  rw [Clifford.transversalT_eq_diagonal]
  ext t
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [cosetState]
  by_cases ht : t - u ∈ C.C_X
  · simp only [ht, ↓reduceIte, mul_one]
    have hmod : hammingNorm t % 8 = hammingNorm u % 8 := by
      have heq : t = u + (t - u) := by abel
      rw [heq]
      exact h (t - u) ht
    rw [exp_nat_mul_pi_div_four_I (hammingNorm t), hmod]
  · simp [ht]

/-- General code-space preservation for transversal `T`: if every coset `v + C_X` with
`v ∈ C_Z.dual` has constant Hamming weight modulo `8`, then `T^⊗n` preserves the code space of
`C`. -/
theorem map_codeSpace_transversalT (C : CSSCode ι)
    (h : ∀ v ∈ C.C_Z.dual, ∀ x ∈ C.C_X, hammingNorm (v + x) % 8 = hammingNorm v % 8) :
    C.toStabCode.codeSpace.map (Clifford.transversalT ι).mulVecLin = C.toStabCode.codeSpace := by
  rw [← span_cosetState_eq_codeSpace, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨v, hv, rfl⟩, rfl⟩
    change Clifford.transversalT ι *ᵥ C.cosetState v ∈ _
    rw [transversalT_mulVec_cosetState C v (h v hv)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, hv, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨v, hv, rfl⟩
    set c : ℂ := Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
      Complex.exp (((hammingNorm v % 8 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I)
    have hc : c ≠ 0 := mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
    have heig : (Clifford.transversalT ι).mulVecLin (C.cosetState v) = c • C.cosetState v :=
      transversalT_mulVec_cosetState C v (h v hv)
    have hmem : c • C.cosetState v ∈
        Submodule.span ℂ ((Clifford.transversalT ι).mulVecLin ''
          (C.cosetState '' (C.C_Z.dual : Set (ι → F2)))) :=
      heig ▸ Submodule.subset_span ⟨C.cosetState v, ⟨v, hv, rfl⟩, rfl⟩
    have hsmul := Submodule.smul_mem _ c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul

/-- On `|0̄⟩ = C.cosetState 0`, if every `X`-stabilizer has Hamming weight divisible by `8`, then
transversal `T` acts as the global phase `e^{-i n π/8}`. -/
theorem transversalT_mulVec_cosetState_zero (C : CSSCode ι)
    (h0 : ∀ x ∈ C.C_X, hammingNorm x % 8 = 0) :
    Clifford.transversalT ι *ᵥ C.cosetState 0 =
      Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) • C.cosetState 0 := by
  have h := transversalT_mulVec_cosetState C 0 fun x hx => by
    simpa [hammingNorm_zero] using h0 x hx
  simpa [hammingNorm_zero] using h

/-- On `|1̄⟩ = C.cosetState u`, if every vector in `u + C_X` has Hamming weight `7 (mod 8)`, then
transversal `T` acts as `e^{-i n π/8} e^{-i π/4}` (relative phase `e^{-i π/4}` with respect to
`|0̄⟩`, i.e., logical `T†`). -/
theorem transversalT_mulVec_cosetState_of_mod_eight_eq_seven (C : CSSCode ι) (u : ι → F2)
    (h1 : ∀ x ∈ C.C_X, hammingNorm (u + x) % 8 = 7) :
    Clifford.transversalT ι *ᵥ C.cosetState u =
      (Complex.exp (-(Fintype.card ι : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (-(Real.pi / 4) * Complex.I)) • C.cosetState u := by
  have hu7 : hammingNorm u % 8 = 7 := by
    simpa using h1 0 C.C_X.zero_mem
  have h := transversalT_mulVec_cosetState C u fun x hx => (h1 x hx).trans hu7.symm
  rw [hu7] at h
  have hphase : Complex.exp (((7 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp (-(Real.pi / 4) * Complex.I) := by
    have hsplit : ((7 : ℕ) : ℂ) * (Real.pi / 4) * Complex.I =
        -(Real.pi / 4) * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
  rwa [hphase] at h

/-- **Triorthogonal `k = 1` transversal `T` theorem** (Gottesman, Chapter 13; Bravyi–Haah;
Bluvstein et al.): for a `k = 1` CSS code with logical representative `u ∈ C_Z.dual` satisfying
`|x| ≡ 0 (mod 8)` and `|u + x| ≡ 7 (mod 8)` for all `x ∈ C_X`, transversal `T` acts diagonally on
`|0̄⟩ = C.cosetState 0` and `|1̄⟩ = C.cosetState u` with relative phase `e^{-iπ/4}` (logical `T†`)
and preserves the code space `C.toStabCode.codeSpace`. -/
theorem map_codeSpace_transversalT_of_numLogical_eq_one (C : CSSCode ι) (u : ι → F2)
    (hk : C.toStabCode.numLogical = 1) (hu : u ∈ C.C_Z.dual)
    (h0 : ∀ x ∈ C.C_X, hammingNorm x % 8 = 0)
    (h1 : ∀ x ∈ C.C_X, hammingNorm (u + x) % 8 = 7) :
    C.toStabCode.codeSpace.map (Clifford.transversalT ι).mulVecLin = C.toStabCode.codeSpace := by
  have hu7 : hammingNorm u % 8 = 7 := by
    simpa using h1 0 C.C_X.zero_mem
  have hu_not : u ∉ C.C_X := fun hmem => by
    have := h0 u hmem
    omega
  have hu_ne : u ≠ 0 := fun hzero => hu_not (hzero ▸ C.C_X.zero_mem)
  have hle : C.C_X ⊔ Submodule.span F2 {u} ≤ C.C_Z.dual :=
    sup_le C.orth ((Submodule.span_singleton_le_iff_mem u C.C_Z.dual).2 hu)
  have hinf : C.C_X ⊓ Submodule.span F2 {u} = ⊥ := by
    refine eq_bot_iff.2 fun v hv => ?_
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv.2
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp
    · rw [one_smul] at hv
      exact absurd hv.1 hu_not
  have hfr_dual : Module.finrank F2 C.C_Z.dual = Module.finrank F2 C.C_X + 1 := by
    have hadd1 := C.numLogical_toStabCode_add
    have hadd2 := LinearCode.finrank_dual_add_finrank C.C_Z
    omega
  have hfr_sup : Module.finrank F2 ↥(C.C_X ⊔ Submodule.span F2 {u}) =
      Module.finrank F2 C.C_Z.dual := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq C.C_X (Submodule.span F2 {u})
    rw [hinf, finrank_bot, add_zero, finrank_span_singleton hu_ne] at h
    omega
  have hsup_eq : C.C_X ⊔ Submodule.span F2 {u} = C.C_Z.dual :=
    Submodule.eq_of_le_of_finrank_eq hle hfr_sup
  refine map_codeSpace_transversalT C fun v hv x hx => ?_
  rw [← hsup_eq, Submodule.mem_sup] at hv
  obtain ⟨y, hy, z, hz, rfl⟩ := hv
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one c with rfl | rfl
  · simp only [zero_smul, add_zero]
    rw [h0 (y + x) (C.C_X.add_mem hy hx), h0 y hy]
  · simp only [one_smul]
    have h1' : y + u + x = u + (y + x) := by abel
    have h2' : y + u = u + y := add_comm y u
    rw [h1', h2', h1 (y + x) (C.C_X.add_mem hy hx), h1 y hy]

end CSSCode
