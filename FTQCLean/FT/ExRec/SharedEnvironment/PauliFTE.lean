/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Base
import FTQCLean.FT.ExRec.Hilbert.Memory.PauliLift
import FTQCLean.FT.ExRec.Hilbert.PerBlockCode

/-!
# Fault-tolerant gadgets with environment blocks from their Pauli branches

For a level compiled from gadgets on qubits (`HilbertMB.SegLevel`), the hypothesis of Theorem 14.6
with environment blocks, `SegLevel.IsFTE` (Definition 10.5 with Definitions 10.10–10.18 inside
every realization of the noise of Definition 14.1 that reaches the environment blocks through
their environments only), follows from the same properties of the Pauli branches of the gadgets
alone, in decoded coordinates and without environments (`SegLevel.IsFTPauli`). A Pauli branch is
the operator of a path of the gadget in which each faulty location applies a Pauli operator on
the qubits of its blocks outside the environment blocks, after any outcome of its instrument,
and each other location is ideal.

The reduction is Corollary 10.2 and Theorem 10.3 (Pauli operators span the operators on the
qubits of a location), applied path by path inside a realization with a persistent environment
(`HilbertStrip.CMCircuit.ViewRealization.exists_kron_of_pauliBranch`). The environments of the
physical systems pass through the \*-decoder unchanged (`Compile.dconj_kronecker`).

## Main definitions and statements

* `Compile.dsE`, `Compile.wd_eq_gd_kronecker`, `Compile.dconj_kronecker`: the decoder of the
  register with the environments is that of the register, times the identity on the environments.
* `SegLevel.regDec`: the decoded operator of an operator on the physical qubits.
* `SegLevel.envSys_empty`: without environment blocks, no physical system belongs to one.
* `SegLevel.IsFTPauli`: **the gadgets are fault tolerant on their Pauli branches.**
* `SegLevel.ecMeets_of_isFTPauli`, `SegLevel.chanIdeal_of_isFTPauli`: the EC and gadget
  hypotheses of `SegLevel.IsFTE`, realization by realization.
* `SegLevel.isFTE_of_isFTPauli`: **Pauli branches suffice for `SegLevel.IsFTE`.**
* `SegLevel.IsFTPauliF`: the same property in the frames of the level, the inputs of a location
  with fresh blocks passing their logical filter; `SegLevel.IsFTPauli.isFTPauliF`: for the
  trivial frame it follows from `SegLevel.IsFTPauli`.
* `SegLevel.ecMeetsF_of_isFTPauliF`, `SegLevel.chanIdealL_of_isFTPauliF`: the EC and gadget
  hypotheses of `SegLevel.IsFTEFr`, realization by realization.
* `SegLevel.isFTEFr_of_isFTPauliF`: **Pauli branches in frames suffice for
  `SegLevel.IsFTEFr`**, when the locations receiving fresh blocks respect their logical filter.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Corollary 10.2, Theorem 10.3, Definitions 10.5, 10.10–10.18, 14.1,
Sections 12.5.2, 14.3.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit.ViewRealization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The paths of a realization confined to `F` are paths of the realization**: a path of
`r.ofMeets hr` has the operator and the outcomes of a path of `r`. -/
theorem exists_pIdx_ofMeets (r : C.ViewRealization R univ) {Q : C.LocCond R}
    (hr : r.Meets F (C.idealCond R) Q) :
    ∀ (l : List (Fin (n + 2))) (m : M) (p : (r.ofMeets hr).PIdx l), ∃ p' : r.PIdx l,
      (r.ofMeets hr).pOp l m p = r.pOp l m p' ∧ (r.ofMeets hr).pOut l m p = r.pOut l m p'
  | [], _, _ => ⟨(), rfl, rfl⟩
  | x :: l, m, p => by
    obtain ⟨p', h1, h2⟩ :=
      exists_pIdx_ofMeets r hr l (C.upd x m (r.outc x (C.gate x m) p.1)) p.2
    exact ⟨(p.1, p'), congrArg (· * r.op x (C.gate x m) p.1) h1, Prod.ext rfl h2⟩

end CMCircuit.ViewRealization

namespace CMCircuit.EnvRealization

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : HilbertStrip.CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B} {En : Finset B}
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset (Fin (n + 2))}

/-- **A realization of the class acts on the registers of the blocks of a location outside the
environment blocks**: the condition of the Pauli lift (`HilbertStrip.CMCircuit.regCondM`) with the
blocks `blk j \ En`. -/
theorem meets_regCondM (r : C.EnvRealization blk En Eb F) :
    r.val.Meets F (C.idealCond _) (C.regCondM (fun j _ => blk j \ En) (B → Eb)) := by
  refine ⟨r.property.1, fun j m k u u' => ?_⟩
  have h := ((r.property.2 j m k).1.isSupportedOn_slice u u').inter ((r.property.2 j m k).2 u u')
  rwa [← Finset.sdiff_eq_inter_compl] at h

end CMCircuit.EnvRealization

end HilbertStrip

namespace HilbertMB

open HilbertStrip

namespace Compile

section DecKron

variable {B B' W Lb Lb' Rb Eb : Type}

/-- The decoded register of the blocks with their environments, as the decoded register without
environments and the environments of the physical systems. -/
def dsE (eb : B' ≃ B × W) (Lb Rb Eb : Type) :
    (B → Lb) × (B → Rb × (W → Eb)) ≃ ((B → Lb) × (B → Rb)) × (B' → Eb) :=
  (Equiv.prodCongr (Equiv.refl _) (synE eb Rb Eb)).trans (Equiv.prodAssoc _ _ _).symm

/-- The identity read through an equivalence. -/
private theorem one_apply_equiv' {a b : Type} [DecidableEq a] [DecidableEq b] (e : a ≃ b)
    (x y : a) : (1 : Matrix b b ℂ) (e x) (e y) = (1 : Matrix a a ℂ) x y := by
  rw [← submatrix_apply (1 : Matrix b b ℂ) e e, submatrix_one_equiv]

/-- **The decoder of the register with environments** is the decoder of the register times the
identity on the environments of the physical systems, regrouped. -/
theorem wd_eq_gd_kronecker [Fintype B] [Fintype B'] [Fintype W] [DecidableEq W]
    [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
    [Fintype Eb] [DecidableEq Eb]
    (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb) :
    wd Q eb e₀ = (gd Q eb ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix
      (dsE eb Lb Rb Eb) id := by
  classical
  ext ⟨l, s⟩ ⟨σ, ε⟩
  have hL : wd Q eb e₀ (l, s) (σ, ε) =
      (∏ v, Q.D (l v, (s v).1) fun w => σ (eb.symm (v, w))) *
        (1 : Matrix (B' → Eb) (B' → Eb) ℂ) (cur eb Eb fun v => (s v).2) ε := by
    rw [← one_apply_equiv' (cur eb Eb).symm, Equiv.symm_apply_apply, EnvCode.one_apply_pi,
      ← Finset.prod_mul_distrib]
    rfl
  rw [hL]
  rfl

/-- **The decoded operator of an operator on the register times one on the environments** is
the decoded operator of the register times the same operator on the environments, regrouped. -/
theorem dconj_kronecker [Fintype B] [Fintype B'] [DecidableEq B'] [Fintype W] [DecidableEq W]
    [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb] [DecidableEq Rb]
    [Fintype Eb] [DecidableEq Eb]
    (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (e₀ : W → Eb)
    (T : Matrix (B' → Lb') (B' → Lb') ℂ) (E : Matrix (B' → Eb) (B' → Eb) ℂ) :
    dconj Q eb e₀ (T ⊗ₖ E) =
      ((gd Q eb * T * (gd Q eb)ᴴ) ⊗ₖ E).submatrix (dsE eb Lb Rb Eb) (dsE eb Lb Rb Eb) := by
  rw [dconj, wd_eq_gd_kronecker, conjTranspose_submatrix, conjTranspose_kronecker,
    conjTranspose_one, ← submatrix_id_id (T ⊗ₖ E),
    ← submatrix_mul _ _ _ _ _ Function.bijective_id,
    ← submatrix_mul _ _ _ _ _ Function.bijective_id, ← mul_kronecker_mul, ← mul_kronecker_mul,
    Matrix.one_mul, Matrix.mul_one]

/-- An operator on the decoded register times the identity on the environments of the blocks,
regrouped through the environments of the physical systems. -/
theorem kronecker_one_submatrix_eD [Fintype B] [Fintype B'] [Fintype W] [DecidableEq Eb]
    (eb : B' ≃ B × W) (X : Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ) :
    (X ⊗ₖ (1 : Matrix (B → W → Eb) (B → W → Eb) ℂ)).submatrix (EnvCode.eD B (W → Eb) Lb Rb)
        (EnvCode.eD B (W → Eb) Lb Rb) =
      (X ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE eb Lb Rb Eb)
        (dsE eb Lb Rb Eb) := by
  classical
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply]
  rw [← one_apply_equiv' (cur eb Eb)]
  rfl

/-- An operator on the logical register times one on the syndromes and the environments,
regrouped. -/
theorem kronecker_assoc_dsE (eb : B' ≃ B × W) (X : Matrix (B → Lb) (B → Lb) ℂ)
    (A : Matrix (B → Rb) (B → Rb) ℂ) (E : Matrix (B' → Eb) (B' → Eb) ℂ) :
    ((X ⊗ₖ A) ⊗ₖ E).submatrix (dsE eb Lb Rb Eb) (dsE eb Lb Rb Eb) =
      X ⊗ₖ (A ⊗ₖ E).submatrix (synE eb Rb Eb) (synE eb Rb Eb) := by
  ext x y
  simp only [submatrix_apply, kroneckerMap_apply]
  exact mul_assoc _ _ _

/-- **The filters of the code with environments**, regrouped through the environments of the
physical systems. -/
theorem one_kronecker_gFilt_envExt_dsE [Fintype B] [DecidableEq B] [Fintype B'] [Fintype W]
    [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb]
    [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb] (Q : BlockCode (W → Lb') Lb Rb)
    (eb : B' ≃ B × W) (e₀ : W → Eb) (S : Finset B) (ρ : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (Q.envExt (W → Eb) e₀).gFilt S ρ =
      (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt S ρ) ⊗ₖ
        (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE eb Lb Rb Eb) (dsE eb Lb Rb Eb) := by
  rw [Q.one_kronecker_gFilt_envExt e₀ S ρ, kronecker_one_submatrix_eD (Eb := Eb) eb]

/-- The decoded operator `wd X wdᴴ`, as a linear map. -/
noncomputable def dconjLM [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W]
    [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb]
    [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb] (Q : BlockCode (W → Lb') Lb Rb)
    (eb : B' ≃ B × W) (e₀ : W → Eb) :
    Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ →ₗ[ℂ]
      Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ where
  toFun X := dconj Q eb e₀ X
  map_add' X Y := by simp only [dconj, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [dconj, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp]
theorem dconjLM_apply [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B'] [Fintype W]
    [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb]
    [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb] (Q : BlockCode (W → Lb') Lb Rb)
    (eb : B' ≃ B × W) (e₀ : W → Eb)
    (X : Matrix ((B' → Lb') × (B' → Eb)) ((B' → Lb') × (B' → Eb)) ℂ) :
    dconjLM Q eb e₀ X = dconj Q eb e₀ X :=
  rfl

/-- **The filter of one block of the code with environments**, regrouped through the environments
of the physical systems. -/
theorem one_kronecker_place1_envExt_dsE [Fintype B] [DecidableEq B] [Fintype B'] [Fintype W]
    [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb'] [Fintype Rb]
    [DecidableEq Rb] [Fintype Eb] [DecidableEq Eb] (Q : BlockCode (W → Lb') Lb Rb)
    (eb : B' ≃ B × W) (e₀ : W → Eb) (b : B) (r : ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b ((Q.envExt (W → Eb) e₀).filt r) =
      (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 b (Q.filt r)) ⊗ₖ
        (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE eb Lb Rb Eb) (dsE eb Lb Rb Eb) := by
  have h1 : (Q.envExt (W → Eb) e₀).gFilt {b} (fun _ => r) =
      BlockCode.place1 b ((Q.envExt (W → Eb) e₀).filt r) :=
    BlockCode.gFilt_singleton b _
  have h2 : Q.gFilt {b} (fun _ => r) = BlockCode.place1 b (Q.filt r) :=
    BlockCode.gFilt_singleton b _
  rw [← h1, one_kronecker_gFilt_envExt_dsE Q eb e₀, h2]

end DecKron

end Compile

namespace SegLevel

open Compile

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' M' : Type} [Fintype B'] [DecidableEq B']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → F2) M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

/-- Without environment blocks there are no physical systems of environment blocks. -/
@[simp]
theorem envSys_empty : H.envSys ∅ = ∅ := by
  simp [envSys]

/-- **The Pauli branches of the locations of `l`** (Corollary 10.2, Section 14.3.3), the faulty
locations being those of `F'`: a faulty location applies a Pauli operator on the qubits of its
blocks outside the environment blocks `En`, after any outcome of its instrument; the other
locations are ideal. -/
noncomputable abbrev pauliBr (En : Finset B) (F' : Finset (Fin (n' + 2)))
    (l : List (Fin (n' + 2))) (m : M') (o : C'.OPath l) : Set (Matrix (B' → F2) (B' → F2) ℂ) :=
  C'.branchSet F' (fun x _ => PauliLift.pauliMats (blk' x \ H.envSys En)) l m o

/-- **The gadgets of the level are fault tolerant on their Pauli branches in the frames of the
level**, the blocks of `En` being environment blocks (`SegLevel.IsFTPauli` with the decoder of
the frames, Section 12.5.2; Definition 10.5 with Definitions 10.10–10.18 for the Pauli
branches, in the decoded coordinates of the register without environments). A branch along the
locations of `l` with outcomes `o` from the memory `m` is decoded with the frames of `m` before
it and those of the memory after it (`SegLevel.regDecP`).

* `ec` (ECRP and ECCP, Definitions 10.17, 10.18): as in `SegLevel.IsFTPauli`.
* `gad` (GPP and GCP, PPP and PCP, MCP): for filters `ρ` vanishing on the fresh blocks of `j`,
  every Pauli branch of the gadget of `j` with `s` faults, reporting the outcomes `o`, on the
  inputs passing the logical filter `H.inF j` of the fresh blocks and the filters `ρ b` of the
  blocks of `j` outside `En` whose input is filtered (`SegLevel.inBlk`: all but the fresh blocks
  with a raw input) with `∑ b, ρ b + s ≤ t`, acts as the Kraus operator of `j` of the
  outcome decoded in the frames before the gadget times an operator on the syndromes, with
  outputs passing the `(∑ b, ρ b + s)`-filters of the blocks outside `En` leaving `j` through a
  link. A preparation gadget takes no input (Definitions 10.12–10.14): its fresh blocks are in
  the state in which the input of the circuit leaves them. -/
structure IsFTPauliF (t : ℕ) (En : Finset B) : Prop where
  ec : ∀ (F' : Finset (Fin (n' + 2))) (k : Lk), Λ.lblk k ∉ En → ∀ (m : M')
    (o : C'.OPath (ecList H.e k)), ∀ T ∈ H.pauliBr En F' (ecList H.e k) m o,
    (nFaults F' (ecList H.e k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          BlockCode.place1 (Λ.lblk k) (H.code.filt (nFaults F' (ecList H.e k)))) *
        H.regDecP (ecList H.e k) m o T =
        H.regDecP (ecList H.e k) m o T) ∧
    ∀ r₀, r₀ + nFaults F' (ecList H.e k) ≤ t → ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      H.regDecP (ecList H.e k) m o T * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          BlockCode.place1 (Λ.lblk k) (H.code.filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A
  gad : ∀ (F' : Finset (Fin (n' + 2))) (j : Fin (n + 2)) (m : M') (ρ : B → ℕ),
    (∀ b ∈ Λ.blk j, Λ.Fresh j b → ρ b = 0) →
    ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j) ≤ t →
    ∀ (o : C'.OPath (gadList H.e j)), ∀ T ∈ H.pauliBr En F' (gadList H.e j) m o,
    (∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      H.regDecP (gadList H.e j) m o T * (H.inF j ⊗ₖ H.code.gFilt (H.inBlk j \ En) ρ) =
        (C.gate j (H.mdec m) (H.dlabF j (H.fr m) o) * H.inF j) ⊗ₖ A) ∧
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.outBlk j \ En)
        (fun _ => ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j))) *
      (H.regDecP (gadList H.e j) m o T * (H.inF j ⊗ₖ H.code.gFilt (H.inBlk j \ En) ρ)) =
    H.regDecP (gadList H.e j) m o T * (H.inF j ⊗ₖ H.code.gFilt (H.inBlk j \ En) ρ)

end SegLevel

namespace SegLevel

open Compile

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' M' : Type} [Fintype B'] [DecidableEq B']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → F2) M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

/-- **The decoded operator of an operator on the physical qubits** (Section 14.4.2): conjugation
by the \*-decoder of the blocks, without environments. -/
noncomputable def regDec (T : Matrix (B' → F2) (B' → F2) ℂ) :
    Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ :=
  gd H.code H.eb * T * (gd H.code H.eb)ᴴ

/-- With the trivial frame, the decoded operator in the frames is `SegLevel.regDec`. -/
theorem regDecP_unit (l : List (Fin (n' + 2))) (m : M') (o : C'.OPath l)
    (T : Matrix (B' → F2) (B' → F2) ℂ) : H.regDecP l m o T = H.regDec T := by
  rw [regDecP, regDecF, Subsingleton.elim (H.fr (C'.runMem l m o)) fun _ => default,
    Subsingleton.elim (H.fr m) fun _ => default, gdF, frameOp_default, Matrix.mul_one]
  rfl

/-- **The gadgets of the level are fault tolerant on their Pauli branches**, the blocks of `En`
being environment blocks (Gottesman, Definition 10.5 with Definitions 10.10–10.18 for the Pauli
branches, in the decoded coordinates of the register without environments).

* `ec` (ECRP and ECCP, Definitions 10.17, 10.18): every Pauli branch of the EC gadget of a link
  on a block outside `En`, with `s ≤ t` faults, outputs states passing the `s`-filter of its
  block, and on the inputs passing the `r₀`-filter, `r₀ + s ≤ t`, it is the logical identity
  times an operator on the syndromes.
* `gad` (GPP and GCP, PPP and PCP, MCP): every Pauli branch of the gadget of `j` with `s`
  faults, reporting the outcomes `o`, on the inputs passing the filters `ρ b` of the blocks of
  `j` outside `En` with `∑ b, ρ b + s ≤ t`, acts as the Kraus operator of `j` of the decoded
  outcome times an operator on the syndromes, with outputs passing the `(∑ b, ρ b + s)`-filters
  of the blocks outside `En` leaving `j` through a link. -/
structure IsFTPauli (t : ℕ) (En : Finset B) : Prop where
  ec : ∀ (F' : Finset (Fin (n' + 2))) (k : Lk), Λ.lblk k ∉ En → ∀ (m : M')
    (o : C'.OPath (ecList H.e k)), ∀ T ∈ H.pauliBr En F' (ecList H.e k) m o,
    (nFaults F' (ecList H.e k) ≤ t →
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          BlockCode.place1 (Λ.lblk k) (H.code.filt (nFaults F' (ecList H.e k)))) * H.regDec T =
        H.regDec T) ∧
    ∀ r₀, r₀ + nFaults F' (ecList H.e k) ≤ t → ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      H.regDec T * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
          BlockCode.place1 (Λ.lblk k) (H.code.filt r₀)) =
        (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ A
  gad : ∀ (F' : Finset (Fin (n' + 2))) (j : Fin (n + 2)) (m : M') (ρ : B → ℕ),
    ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j) ≤ t →
    ∀ (o : C'.OPath (gadList H.e j)), ∀ T ∈ H.pauliBr En F' (gadList H.e j) m o,
    (∃ A : Matrix (B → Rb) (B → Rb) ℂ,
      H.regDec T * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.blk j \ En) ρ) =
        C.gate j (H.mdec m) (H.dlab j o) ⊗ₖ A) ∧
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.outBlk j \ En)
        (fun _ => ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j))) *
      (H.regDec T * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.blk j \ En) ρ)) =
    H.regDec T * ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.blk j \ En) ρ)

variable {H} {En : Finset B} {t : ℕ} {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  {F' : Finset (Fin (n' + 2))}

/-- The decoded operator of a Pauli branch times an operator on the environments. -/
theorem dconj_kronecker_regDec (e₀ : W → Eb) (T : Matrix (B' → F2) (B' → F2) ℂ)
    (E : Matrix (B' → Eb) (B' → Eb) ℂ) :
    dconj H.code H.eb e₀ (T ⊗ₖ E) =
      (H.regDec T ⊗ₖ E).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb) :=
  dconj_kronecker H.code H.eb e₀ T E

/-- **The EC hypothesis of `SegLevel.IsFTE` from the Pauli branches** (Corollary 10.2,
Theorem 10.3, Definitions 10.17, 10.18): in every realization of the class, the EC gadget of a
link on a block outside `En` satisfies the ECRP and the ECCP. -/
theorem ecMeets_of_isFTPauli (hgate : C'.GateLocal fun x => blk' x \ H.envSys En)
    (h : H.IsFTPauli t En) (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb)
    (k : Lk) (hk : Λ.lblk k ∉ En) : H.ECMeets r.toViewLocalRealization e₀ t k := by
  have hr := r.meets_regCondM
  have hg : C'.GateLocalM fun x (_ : M') => blk' x \ H.envSys En := fun x _ o => hgate x _ o
  intro m p
  obtain ⟨p', hp, -⟩ := r.val.exists_pIdx_ofMeets r.property _ m p
  rw [show r.toViewLocalRealization.toViewRealization.pOp (ecList H.e k) m p =
    r.val.pOp (ecList H.e k) m p' from hp]
  refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
  · have h0 := r.val.map_pOp_eq_zero_of_pauliBranch hr hg (m := m)
      ((LinearMap.mulLeft ℂ ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
          ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k)))) -
        LinearMap.id).comp (dconjLM H.code H.eb e₀)) (fun o T hT E => ?_) p'
    · simpa [sub_eq_zero] using h0
    · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
        LinearMap.id_apply, dconjLM_apply]
      rw [dconj_kronecker_regDec, one_kronecker_place1_envExt_dsE H.code H.eb e₀,
        submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul, (h.ec F' k hk m o T hT).1 hs,
        sub_self]
  · refine r.val.exists_kron_of_pauliBranch hr hg (m := m)
      ((LinearMap.mulRight ℂ ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ
        BlockCode.place1 (Λ.lblk k) ((H.code.envExt (W → Eb) e₀).filt r₀))).comp
          (dconjLM H.code H.eb e₀)) (fun _ => 1) (fun o T hT E => ?_) p'
    obtain ⟨A, hA⟩ := (h.ec F' k hk m o T hT).2 r₀ hr₀
    refine ⟨(A ⊗ₖ E).submatrix (synE H.eb Rb Eb) (synE H.eb Rb Eb), ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, dconjLM_apply]
    rw [dconj_kronecker_regDec, one_kronecker_place1_envExt_dsE H.code H.eb e₀,
      submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one, hA, kronecker_assoc_dsE]

open scoped Classical in
/-- **The gadget hypothesis of `SegLevel.IsFTE` from the Pauli branches** (Corollary 10.2,
Theorem 10.3, Definitions 10.10–10.16): in every realization of the class, the gadget of `j`
acts as an ideal location on the inputs passing the filters of its blocks outside `En`. -/
theorem chanIdeal_of_isFTPauli (hgate : C'.GateLocal fun x => blk' x \ H.envSys En)
    (h : H.IsFTPauli t En) (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb)
    (j : Fin (n + 2)) (m : M') (ρ : B → ℕ)
    (hs : ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j) ≤ t) :
    ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j \ En) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j \ En)
        fun _ => ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j))
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j) := by
  have hr := r.meets_regCondM
  have hg : C'.GateLocalM fun x (_ : M') => blk' x \ H.envSys En := fun x _ o => hgate x _ o
  set Φ := H.code.envExt (W → Eb) e₀
  set N := ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j)
  set Pi := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.blk j \ En) ρ
  set Po := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.outBlk j \ En) fun _ => N
  have hPi : Pi = (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.blk j \ En) ρ) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb) :=
    one_kronecker_gFilt_envExt_dsE H.code H.eb e₀ _ _
  have hPo : Po = (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.outBlk j \ En)
      fun _ => N) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE H.eb Lb Rb Eb)
        (dsE H.eb Lb Rb Eb) :=
    one_kronecker_gFilt_envExt_dsE H.code H.eb e₀ _ _
  have hA : ∀ p : r.toViewRealization.PIdx (gadList H.e j), ∃ A,
      dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p) * Pi =
        C.gate j (H.mdec m) (H.dlab j (r.toViewRealization.pOut (gadList H.e j) m p)) ⊗ₖ A := by
    intro p
    obtain ⟨p', hp, hpo⟩ := r.val.exists_pIdx_ofMeets r.property _ m p
    rw [show r.toViewRealization.pOp (gadList H.e j) m p = r.val.pOp (gadList H.e j) m p' from hp,
      show r.toViewRealization.pOut (gadList H.e j) m p = r.val.pOut (gadList H.e j) m p'
        from hpo]
    refine r.val.exists_kron_of_pauliBranch hr hg (m := m)
      ((LinearMap.mulRight ℂ Pi).comp (dconjLM H.code H.eb e₀))
      (fun o => C.gate j (H.mdec m) (H.dlab j o)) (fun o T hT E => ?_) p'
    obtain ⟨A, hA⟩ := (h.gad F' j m ρ hs o T hT).1
    refine ⟨(A ⊗ₖ E).submatrix (synE H.eb Rb Eb) (synE H.eb Rb Eb), ?_⟩
    simp only [LinearMap.comp_apply, LinearMap.mulRight_apply, dconjLM_apply]
    rw [dconj_kronecker_regDec, hPi, submatrix_mul_equiv, ← mul_kronecker_mul,
      Matrix.mul_one, hA, kronecker_assoc_dsE]
  choose A hA using hA
  refine chanIdeal_of_kraus H.gateLocal (Φ.gFilt_isHermitian _ _) (Φ.gFilt_mul_self _ _)
    ((Matrix.isSupportedOn_piKron_ite (Λ.blk j \ En) fun b => Φ.filt (ρ b)).mono
      Finset.sdiff_subset)
    (sum_dconj_conjTranspose_mul H.code H.eb e₀ _
      (r.toViewRealization.sum_pOp_conjTranspose_mul _ _))
    (H.isBlockLocal_dconj_gad r.toViewLocalRealization e₀ j m) A hA fun p => ?_
  obtain ⟨p', hp, -⟩ := r.val.exists_pIdx_ofMeets r.property _ m p
  rw [show r.toViewRealization.pOp (gadList H.e j) m p = r.val.pOp (gadList H.e j) m p' from hp]
  have h0 := r.val.map_pOp_eq_zero_of_pauliBranch hr hg (m := m)
    ((LinearMap.mulLeft ℂ Po - LinearMap.id).comp
      ((LinearMap.mulRight ℂ Pi).comp (dconjLM H.code H.eb e₀))) (fun o T hT E => ?_) p'
  · simpa [sub_eq_zero] using h0
  · simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.id_apply, dconjLM_apply]
    rw [dconj_kronecker_regDec, hPi, hPo, submatrix_mul_equiv, ← mul_kronecker_mul,
      Matrix.mul_one, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul,
      (h.gad F' j m ρ hs o T hT).2, sub_self]

/-- **Pauli branches suffice for the hypothesis of Theorem 14.6 with environment blocks**
(Gottesman, Corollary 10.2 and Theorem 10.3 with Definitions 10.5, 10.10–10.18 and 14.1): if
the ideal instruments of the compiled circuit do not act on the physical systems of the
environment blocks and the gadgets are fault tolerant on their Pauli branches
(`SegLevel.IsFTPauli`), they are fault tolerant inside every realization of the class
(`SegLevel.IsFTE`). -/
theorem isFTE_of_isFTPauli (hgate : C'.GateLocal fun x => blk' x \ H.envSys En)
    (h : H.IsFTPauli t En) : H.IsFTE t En where
  ec r e₀ k hk := ecMeets_of_isFTPauli hgate h r e₀ k hk
  gad r e₀ j m ρ _ hs := chanIdeal_of_isFTPauli hgate h r e₀ j m ρ hs

/-- **With the trivial frame, `SegLevel.IsFTPauli` gives `SegLevel.IsFTPauliF`**: the logical
filter of the fresh blocks only shrinks the inputs asked of the gadgets. -/
theorem IsFTPauli.isFTPauliF (h : H.IsFTPauli t En) : H.IsFTPauliF t En where
  ec F' k hk m o T hT := by
    simp only [regDecP_unit]
    exact h.ec F' k hk m o T hT
  gad F' j m ρ _ hs o T hT := by
    rw [H.inBlk_unit] at hs ⊢
    have hsplit : H.inF j ⊗ₖ H.code.gFilt (Λ.blk j \ En) ρ =
        ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.blk j \ En) ρ) *
          (H.inF j ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) := by
      rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    obtain ⟨⟨A, hA⟩, hout⟩ := h.gad F' j m ρ hs o T hT
    simp only [regDecP_unit, dlabF_fr_unit, hsplit, ← Matrix.mul_assoc]
    refine ⟨⟨A, ?_⟩, ?_⟩
    · rw [hA, ← mul_kronecker_mul, Matrix.mul_one]
    · rw [Matrix.mul_assoc _ (H.regDec T), hout]

end SegLevel

namespace SegLevel

open Compile

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' M' : Type} [Fintype B'] [DecidableEq B']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → F2) M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- Decoding in the frames `f` before and `f'` after, as a linear map. -/
noncomputable def dconjFLM (e₀ : W → Eb) (f' f : B → Fr) :
    Matrix ((B' → F2) × (B' → Eb)) ((B' → F2) × (B' → Eb)) ℂ →ₗ[ℂ]
      Matrix ((B → Lb) × (B → Rb × (W → Eb))) ((B → Lb) × (B → Rb × (W → Eb))) ℂ where
  toFun X := H.dconjF e₀ f' f X
  map_add' X Y := by simp only [dconjF, Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp only [dconjF, Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]

@[simp]
theorem dconjFLM_apply (e₀ : W → Eb) (f' f : B → Fr)
    (X : Matrix ((B' → F2) × (B' → Eb)) ((B' → F2) × (B' → Eb)) ℂ) :
    H.dconjFLM e₀ f' f X = H.dconjF e₀ f' f X :=
  rfl

/-- The decoded operator in frames of a Pauli branch times an operator on the environments. -/
theorem dconjF_kronecker_regDecF (e₀ : W → Eb) (f' f : B → Fr)
    (T : Matrix (B' → F2) (B' → F2) ℂ) (E : Matrix (B' → Eb) (B' → Eb) ℂ) :
    H.dconjF e₀ f' f (T ⊗ₖ E) =
      (H.regDecF f' f T ⊗ₖ E).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb) := by
  rw [H.dconjF_eq_dconj, ← mul_kronecker_mul, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, dconj_kronecker, regDecF, gdF, gdF,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- **A logical filter times the filters of the code with environments**, regrouped through the
environments of the physical systems. -/
theorem kronecker_gFilt_envExt_dsE (e₀ : W → Eb) (L : Matrix (B → Lb) (B → Lb) ℂ)
    (T : Finset B) (ρ : B → ℕ) :
    L ⊗ₖ (H.code.envExt (W → Eb) e₀).gFilt T ρ =
      ((L ⊗ₖ H.code.gFilt T ρ) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix
        (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb) := by
  have h1 : L ⊗ₖ (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ) =
      ((L ⊗ₖ (1 : Matrix (B → Rb) (B → Rb) ℂ)) ⊗ₖ
        (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb) := by
    rw [kronecker_assoc_dsE, one_kronecker_one, submatrix_one_equiv]
  calc L ⊗ₖ (H.code.envExt (W → Eb) e₀).gFilt T ρ
      = (L ⊗ₖ (1 : Matrix (B → Rb × (W → Eb)) (B → Rb × (W → Eb)) ℂ)) *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ (H.code.envExt (W → Eb) e₀).gFilt T ρ) := by
        rw [← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
    _ = _ := by
      rw [h1, one_kronecker_gFilt_envExt_dsE H.code H.eb e₀ T ρ, submatrix_mul_equiv,
        ← mul_kronecker_mul,
        ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

variable {H} {En : Finset B} {t : ℕ} {F' : Finset (Fin (n' + 2))}

/-- The path operators of a realization of the class are the path operators of the underlying
realization, with the same outcomes, decoded in the frames before and after them. -/
theorem exists_dPath_eq (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb)
    (l : List (Fin (n' + 2))) (m : M') (p : r.toViewRealization.PIdx l) :
    ∃ p' : r.val.PIdx l, H.dPath r.toViewRealization e₀ l m p =
        H.dconjFLM e₀ (H.fr (C'.runMem l m (r.val.pOut l m p'))) (H.fr m) (r.val.pOp l m p') ∧
      r.toViewRealization.pOut l m p = r.val.pOut l m p' := by
  obtain ⟨p', hp, hpo⟩ := r.val.exists_pIdx_ofMeets r.property l m p
  refine ⟨p', ?_, hpo⟩
  rw [dconjFLM_apply, dPath, CMCircuit.ViewRealization.pNxt]
  exact congrArg₂ (fun o X => H.dconjF e₀ (H.fr (C'.runMem l m o)) (H.fr m) X) hpo hp

/-- **The EC hypothesis of `SegLevel.IsFTEFr` from the Pauli branches in frames** (Corollary 10.2,
Theorem 10.3, Definitions 10.17, 10.18, Section 12.5.2). -/
theorem ecMeetsF_of_isFTPauliF (hgate : C'.GateLocal fun x => blk' x \ H.envSys En)
    (h : H.IsFTPauliF t En) (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb)
    (k : Lk) (hk : Λ.lblk k ∉ En) : H.ECMeetsF r.toViewLocalRealization e₀ t k := by
  have hr := r.meets_regCondM
  have hg : C'.GateLocalM fun x (_ : M') => blk' x \ H.envSys En := fun x _ o => hgate x _ o
  intro m p
  obtain ⟨p', hp, hpo⟩ := exists_dPath_eq r e₀ (ecList H.e k) m p
  change H.dPath r.toViewRealization e₀ (ecList H.e k) m p = _ at hp
  rw [show H.dPath r.toViewLocalRealization.toViewRealization e₀ (ecList H.e k) m p =
    H.dPath r.toViewRealization e₀ (ecList H.e k) m p from rfl, hp]
  refine ⟨fun hs => ?_, fun r₀ hr₀ => ?_⟩
  · set Pf := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
      ((H.code.envExt (W → Eb) e₀).filt (nFaults F' (ecList H.e k))) with hPf
    have h0 := r.val.pOp_mem_of_branch hr hg (fun _ _ _ hX => PauliLift.mem_span_pauliMats hX)
      (m := m) (fun o => LinearMap.ker ((LinearMap.mulLeft ℂ Pf - LinearMap.id).comp
        (H.dconjFLM e₀ (H.fr (C'.runMem (ecList H.e k) m o)) (H.fr m)))) LinearMap.id
      (fun o T hT E => ?_) p'
    · simpa [sub_eq_zero] using h0
    · simp only [LinearMap.id_apply, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.mulLeft_apply, dconjFLM_apply]
      rw [dconjF_kronecker_regDecF, hPf, one_kronecker_place1_envExt_dsE H.code H.eb e₀,
        submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
      exact sub_eq_zero.2 (congrArg (fun X => (X ⊗ₖ E).submatrix (dsE H.eb Lb Rb Eb)
        (dsE H.eb Lb Rb Eb)) ((h.ec F' k hk m o T hT).1 hs))
  · set Pin := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.place1 (Λ.lblk k)
      ((H.code.envExt (W → Eb) e₀).filt r₀) with hPin
    refine r.val.pOp_mem_of_branch hr hg (fun _ _ _ hX => PauliLift.mem_span_pauliMats hX)
      (m := m) (fun o => PauliLift.kronForm ((LinearMap.mulRight ℂ Pin).comp
        (H.dconjFLM e₀ (H.fr (C'.runMem (ecList H.e k) m o)) (H.fr m))) 1) LinearMap.id
      (fun o T hT E => ?_) p'
    obtain ⟨A, hA⟩ := (h.ec F' k hk m o T hT).2 r₀ hr₀
    refine ⟨(A ⊗ₖ E).submatrix (synE H.eb Rb Eb) (synE H.eb Rb Eb), ?_⟩
    simp only [LinearMap.id_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      dconjFLM_apply]
    rw [dconjF_kronecker_regDecF, hPin, one_kronecker_place1_envExt_dsE H.code H.eb e₀,
      submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
    exact (congrArg (fun X => (X ⊗ₖ E).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb))
      hA).trans (kronecker_assoc_dsE _ _ _ _)

open scoped Classical in
/-- **The gadget hypothesis of `SegLevel.IsFTEFr` from the Pauli branches in frames**
(Corollary 10.2, Theorem 10.3, Definitions 10.10–10.16, Section 12.5.2): in every realization of
the class, the gadget of `j` acts as an ideal location on the inputs passing the logical filter of
its fresh blocks and the filters of its blocks outside `En` whose input is filtered
(`SegLevel.inBlk`), provided the locations receiving
fresh blocks respect their logical filter (`SegLevel.FreshOK`). -/
theorem chanIdealL_of_isFTPauliF (hgate : C'.GateLocal fun x => blk' x \ H.envSys En)
    (hfr : H.FreshOK) (h : H.IsFTPauliF t En) (r : C'.EnvRealization blk' (H.envSys En) Eb F')
    (e₀ : W → Eb) (j : Fin (n + 2)) (m : M') (ρ : B → ℕ)
    (hρ : ∀ b ∈ Λ.blk j, Λ.Fresh j b → ρ b = 0)
    (hs : ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j) ≤ t) :
    ChanIdealL C Λ j (H.mdec m) (H.inF j)
      ((H.code.envExt (W → Eb) e₀).gFilt (H.inBlk j \ En) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j \ En)
        fun _ => ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j))
      (fun p => H.dPath r.toViewRealization e₀ (gadList H.e j) m p)
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlabF j (H.fr m)) := by
  have hr := r.meets_regCondM
  have hg : C'.GateLocalM fun x (_ : M') => blk' x \ H.envSys En := fun x _ o => hgate x _ o
  set Φ := H.code.envExt (W → Eb) e₀
  set N := ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j)
  set Pi := H.inF j ⊗ₖ Φ.gFilt (H.inBlk j \ En) ρ
  set Po := (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Φ.gFilt (Λ.outBlk j \ En) fun _ => N
  have hPi : Pi = ((H.inF j ⊗ₖ H.code.gFilt (H.inBlk j \ En) ρ) ⊗ₖ
      (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb) :=
    H.kronecker_gFilt_envExt_dsE e₀ _ _ _
  have hPo : Po = (((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ H.code.gFilt (Λ.outBlk j \ En)
      fun _ => N) ⊗ₖ (1 : Matrix (B' → Eb) (B' → Eb) ℂ)).submatrix (dsE H.eb Lb Rb Eb)
        (dsE H.eb Lb Rb Eb) :=
    one_kronecker_gFilt_envExt_dsE H.code H.eb e₀ _ _
  have hA : ∀ p : r.toViewRealization.PIdx (gadList H.e j), ∃ A,
      H.dPath r.toViewRealization e₀ (gadList H.e j) m p * Pi =
        (C.gate j (H.mdec m) (H.dlabF j (H.fr m) (r.toViewRealization.pOut (gadList H.e j) m p)) *
          H.inF j) ⊗ₖ A := by
    intro p
    obtain ⟨p', hp, hpo⟩ := exists_dPath_eq r e₀ (gadList H.e j) m p
    rw [hp, hpo]
    refine r.val.pOp_mem_of_branch hr hg (fun _ _ _ hX => PauliLift.mem_span_pauliMats hX)
      (m := m) (fun o => PauliLift.kronForm ((LinearMap.mulRight ℂ Pi).comp
        (H.dconjFLM e₀ (H.fr (C'.runMem (gadList H.e j) m o)) (H.fr m)))
          (C.gate j (H.mdec m) (H.dlabF j (H.fr m) o) * H.inF j)) LinearMap.id
      (fun o T hT E => ?_) p'
    obtain ⟨A, hA⟩ := (h.gad F' j m ρ hρ hs o T hT).1
    refine ⟨(A ⊗ₖ E).submatrix (synE H.eb Rb Eb) (synE H.eb Rb Eb), ?_⟩
    simp only [LinearMap.id_apply, LinearMap.comp_apply, LinearMap.mulRight_apply,
      dconjFLM_apply]
    rw [dconjF_kronecker_regDecF, hPi, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.mul_one]
    exact (congrArg (fun X => (X ⊗ₖ E).submatrix (dsE H.eb Lb Rb Eb) (dsE H.eb Lb Rb Eb))
      hA).trans (kronecker_assoc_dsE _ _ _ _)
  choose A hA using hA
  refine chanIdealL_of_kraus H.gateLocal (H.inF_isHermitian j) (H.inF_mul_self j)
    (H.isSupportedOn_inF j) (Φ.gFilt_isHermitian _ _) (Φ.gFilt_mul_self _ _)
    ((Matrix.isSupportedOn_piKron_ite (H.inBlk j \ En) fun b => Φ.filt (ρ b)).mono
      (Finset.sdiff_subset.trans (H.inBlk_subset j))) ?_
      (fun p => H.isBlockLocal_dPath r.toViewLocalRealization e₀ (gadList H.e j)
        (fun x hx => H.fb_rectList_subset ∅ j x
          (List.mem_append_left _ (List.mem_append_right _ hx))) m p) A hA (fun p => ?_) ?_
  · simp only [dPath, dconjF_conjTranspose, dconjF_mul]
    rw [← dconjF_sum, CMCircuit.ViewRealization.sum_pOp_conjTranspose_mul, dconjF_one]
  · obtain ⟨p', hp, -⟩ := exists_dPath_eq r e₀ (gadList H.e j) m p
    rw [hp]
    have h0 := r.val.pOp_mem_of_branch hr hg (fun _ _ _ hX => PauliLift.mem_span_pauliMats hX)
      (m := m) (fun o => LinearMap.ker ((LinearMap.mulLeft ℂ Po - LinearMap.id).comp
        ((LinearMap.mulRight ℂ Pi).comp
          (H.dconjFLM e₀ (H.fr (C'.runMem (gadList H.e j) m o)) (H.fr m))))) LinearMap.id
      (fun o T hT E => ?_) p'
    · simpa [sub_eq_zero] using h0
    · simp only [LinearMap.id_apply, LinearMap.mem_ker, LinearMap.comp_apply,
        LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply, dconjFLM_apply]
      rw [dconjF_kronecker_regDecF, hPi, hPo, submatrix_mul_equiv, ← mul_kronecker_mul,
        Matrix.mul_one, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]
      exact sub_eq_zero.2 (congrArg (fun X => (X ⊗ₖ E).submatrix (dsE H.eb Lb Rb Eb)
        (dsE H.eb Lb Rb Eb)) (h.gad F' j m ρ hρ hs o T hT).2)
  · rcases hfr j (H.mdec m) with hc | ⟨hP, -⟩
    · exact Or.inl hc
    by_cases hc : ∀ a, Commute (H.inF j) ((C.gate j (H.mdec m) a)ᴴ * C.gate j (H.mdec m) a)
    · exact Or.inl hc
    refine Or.inr ⟨hP, fun d₂ hd₂ => ?_⟩
    rcases hfr j d₂ with hc' | ⟨-, hu⟩
    · rw [hd₂] at hc'
      exact absurd hc' hc
    · exact hu

/-- **Pauli branches in frames suffice for the hypothesis of Theorem 14.6 with frames and
environment blocks** (Gottesman, Corollary 10.2 and Theorem 10.3 with Definitions 10.5,
10.10–10.18, 14.1 and Section 12.5.2): if the ideal instruments of the compiled circuit do not act
on the physical systems of the environment blocks, the locations receiving fresh blocks respect
their logical filter (`SegLevel.FreshOK`) and the gadgets are fault tolerant on their Pauli
branches in the frames of the level (`SegLevel.IsFTPauliF`), they are fault tolerant in these
frames inside every realization of the class (`SegLevel.IsFTEFr`). -/
theorem isFTEFr_of_isFTPauliF (hgate : C'.GateLocal fun x => blk' x \ H.envSys En)
    (hfr : H.FreshOK) (h : H.IsFTPauliF t En) : H.IsFTEFr t En where
  ec r e₀ k hk := ecMeetsF_of_isFTPauliF hgate h r e₀ k hk
  gad r e₀ j m ρ hρ _ hs := chanIdealL_of_isFTPauliF hgate hfr h r e₀ j m ρ hρ hs

end SegLevel

end HilbertMB
