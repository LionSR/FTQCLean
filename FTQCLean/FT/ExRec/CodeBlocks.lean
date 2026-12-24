/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.BlockOperators
import FTQCLean.FT.ExRec.LayoutFaults

/-!
# Codes on the blocks of a register, and the filters of an exRec

A block code (`BlockCode`) is a unitary \*-decoder of one block with its error filters, in decoded
coordinates (Gottesman, Section 14.4.2, Definition 10.7). For a register of blocks with the codes
`Q b`, which may differ from block to block, this file gives the \*-decoder `fDec Q` and the
filters `fFilt Q S r`, and the steps of the proof of Theorem 14.1 (eqs. (14.9)–(14.14)) that do not
depend on the kind of gadget:

* `physFilt Q b P m`: the filter `P ⊗ filt m` of the block `b` in physical coordinates. The filter
  of a leading EC gadget absorbs its Kraus operators (`physFilt_lead`, the ECRP); the filter of a
  fresh block fixes the encoded input (`physFilt_fresh`); the states passing the filters of the
  blocks of a location decode into the filter of the location (`kronecker_fFilt_mul_eq`).
* `ecLayerF_correct`: a layer of EC gadgets on distinct blocks is ideal on filtered inputs (the
  ECCP).
* `MBSim.Realization.rectK_op_eq`: a Kraus operator of the rectangle of a location with few faults
  is the one of its gadget followed by such a layer.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.7, 10.10, 10.11, 10.17, 10.18, Section 14.4.2, Theorem 14.1,
eqs. (14.9)–(14.14).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

/-- **A code on one block with a unitary \*-decoder and error filters** (Gottesman, Section 14.4.2
and Definition 10.7, in decoded coordinates). The physical register of a block is `Y`; the
\*-decoder `D` is a unitary from `Y` to the logical register `Lb` times the syndrome register
`Rb`; `filt r` is the `r`-filter in decoded coordinates (for a stabilizer code: the projector
onto the syndromes of the errors of weight at most `r`), a family of increasing Hermitian
projectors passing the trivial syndrome `zero`. -/
structure BlockCode (Y Lb Rb : Type) [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb]
    [Fintype Rb] [DecidableEq Rb] where
  /-- The \*-decoder of one block. -/
  D : Matrix (Lb × Rb) Y ℂ
  D_isometry : Dᴴ * D = 1
  D_unitary : D * Dᴴ = 1
  /-- The `r`-filter on the syndrome register. -/
  filt : ℕ → Matrix Rb Rb ℂ
  filt_isHermitian : ∀ r, (filt r).IsHermitian
  /-- The filters increase with `r`: `filt r' * filt r = filt r` for `r ≤ r'`. -/
  filt_mono : ∀ r r', r ≤ r' → filt r' * filt r = filt r
  /-- The trivial syndrome. -/
  zero : Rb
  filt_zero : ∀ r, filt r *ᵥ Pi.single zero 1 = Pi.single zero 1

namespace BlockCode

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

/-- The filters of a code are idempotent. -/
theorem filt_mul_self (r : ℕ) : Q.filt r * Q.filt r = Q.filt r :=
  Q.filt_mono r r le_rfl

/-! ### Gadget properties on one block, in decoded coordinates -/

section OneBlock

variable (t : ℕ)

/-- **GPP and GCP of a gate gadget on one block** (Gottesman, Definitions 10.10 and 10.11), in
decoded coordinates: a Kraus operator `N` with `s` faults, for every input filter `r` with
`r + s ≤ t`, maps the `r`-filtered states into the `(r + s)`-filtered states and acts on them as
the logical gate `U` times an operator on the syndrome register. -/
structure IsGab (U : Matrix Lb Lb ℂ) (N : Matrix Y Y ℂ) (s : ℕ) : Prop where
  prop : ∀ r, r + s ≤ t → ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (r + s)) * (Q.D * N * Q.Dᴴ) *
    ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r)
  correct : ∀ r, r + s ≤ t → ∃ A : Matrix Rb Rb ℂ,
    Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = U ⊗ₖ A

/-- **ECRP and ECCP of an EC gadget on one block** (Gottesman, Definitions 10.17 and 10.18), in
decoded coordinates: a Kraus operator `N` with `s ≤ t` faults outputs `s`-filtered states, and on
`r`-filtered inputs with `r + s ≤ t` it acts as the logical identity times an operator on the
syndrome register. -/
structure IsECb (N : Matrix Y Y ℂ) (s : ℕ) : Prop where
  ecrp : s ≤ t → ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt s) * (Q.D * N * Q.Dᴴ) = Q.D * N * Q.Dᴴ
  eccp : ∀ r, r + s ≤ t → ∃ A : Matrix Rb Rb ℂ,
    Q.D * N * Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt r) = 1 ⊗ₖ A

variable {Q t}

/-- The properties of an EC gadget with `s` faults hold with more faults. -/
theorem IsECb.mono {N : Matrix Y Y ℂ} {s s' : ℕ} (h : Q.IsECb t N s) (hs : s ≤ s') :
    Q.IsECb t N s' := by
  refine ⟨fun hs' => ?_, fun r hr => h.eccp r (by omega)⟩
  rw [← h.ecrp (hs.trans hs'), ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul,
    Q.filt_mono s s' hs]

/-- The properties of an EC gadget hold for multiples of its Kraus operator. -/
theorem IsECb.smul {N : Matrix Y Y ℂ} {s : ℕ} (h : Q.IsECb t N s) (c : ℂ) :
    Q.IsECb t (c • N) s := by
  refine ⟨fun hs => ?_, fun r hr => ?_⟩
  · rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, h.ecrp hs]
  · obtain ⟨A, hA⟩ := h.eccp r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

/-- The properties of a gadget hold for multiples of its Kraus operator. -/
theorem IsGab.smul {U : Matrix Lb Lb ℂ} {N : Matrix Y Y ℂ} {s : ℕ} (h : Q.IsGab t U N s)
    (c : ℂ) : Q.IsGab t U (c • N) s := by
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_smul, Matrix.smul_mul]
    rw [h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨c • A, ?_⟩
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul, hA, kronecker_smul]

end OneBlock

end BlockCode

namespace BlockCode

variable {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y] [Fintype Lb]
  [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : B → BlockCode Y Lb Rb)

/-! ### The decoder and the filters of blocks with different codes -/

/-- **The \*-decoder of blocks with the codes `Q b`**: the product of the decoders of the
blocks, regrouped as the logical register `B → Lb` and the syndrome register `B → Rb`. -/
def fDec : Matrix ((B → Lb) × (B → Rb)) (B → Y) ℂ :=
  (piKron fun b => (Q b).D).submatrix (pairEquiv B Lb Rb).symm id

/-- An operator in decoded coordinates, as a relabelled product conjugation. -/
theorem fDec_conj (M : Matrix (B → Y) (B → Y) ℂ) :
    fDec Q * M * (fDec Q)ᴴ =
      (piKron (fun b => (Q b).D) * M * (piKron fun b => (Q b).D)ᴴ).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm := by
  ext x y
  simp only [fDec, Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]

/-- The \*-decoder of the blocks is an isometry. -/
theorem fDec_isometry : (fDec Q)ᴴ * fDec Q = 1 := by
  have h : (piKron fun b => (Q b).D)ᴴ * piKron (fun b => (Q b).D) = 1 := by
    rw [piKron_conjTranspose, piKron_mul]
    simp only [(Q _).D_isometry, piKron_one]
  rw [fDec, conjTranspose_submatrix, submatrix_mul_equiv, h, submatrix_id_id]

/-- The \*-decoder of the blocks is onto. -/
theorem fDec_unitary : fDec Q * (fDec Q)ᴴ = 1 := by
  have h := fDec_conj Q 1
  rw [Matrix.mul_one, Matrix.mul_one, piKron_conjTranspose, piKron_mul] at h
  rw [h]
  simp only [(Q _).D_unitary, piKron_one, submatrix_one_equiv]

/-- Conjugation by the decoder is multiplicative. -/
theorem fDec_conj_mul (M N : Matrix (B → Y) (B → Y) ℂ) :
    fDec Q * (M * N) * (fDec Q)ᴴ = (fDec Q * M * (fDec Q)ᴴ) * (fDec Q * N * (fDec Q)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (fDec Q)ᴴ (fDec Q), fDec_isometry, Matrix.one_mul]

/-- **The filters of several blocks with the codes `Q b`**: the `r b`-filter of its code on
each block `b ∈ S`, no filter on the other blocks. -/
def fFilt (S : Finset B) (r : B → ℕ) : Matrix (B → Rb) (B → Rb) ℂ :=
  piKron fun b => if b ∈ S then (Q b).filt (r b) else 1

/-- The filters of the blocks are Hermitian. -/
theorem fFilt_isHermitian (S : Finset B) (r : B → ℕ) : (fFilt Q S r).IsHermitian := by
  rw [IsHermitian, fFilt, piKron_conjTranspose]
  congr 1
  funext b
  split_ifs
  · exact ((Q b).filt_isHermitian _).eq
  · exact conjTranspose_one

/-- A filter of the blocks is contained in the filters of higher weights. -/
theorem fFilt_mono {S : Finset B} {r r' : B → ℕ} (h : ∀ b ∈ S, r b ≤ r' b) :
    fFilt Q S r' * fFilt Q S r = fFilt Q S r := by
  rw [fFilt, fFilt, piKron_mul]
  congr 1
  funext b
  split_ifs with hb
  · exact (Q b).filt_mono _ _ (h b hb)
  · exact Matrix.one_mul 1

/-- The filters of the blocks are idempotent. -/
theorem fFilt_mul_self (S : Finset B) (r : B → ℕ) : fFilt Q S r * fFilt Q S r = fFilt Q S r :=
  fFilt_mono Q fun _ _ => le_rfl

/-- The filters of the blocks of `S` act on the syndromes of the blocks of `S`. -/
theorem fFilt_supp (S : Finset B) (r : B → ℕ) :
    Matrix.IsSupportedOn (X := fun _ : B => Rb) (fFilt Q S r) S :=
  Matrix.isSupportedOn_piKron_ite S fun b => (Q b).filt (r b)

/-- The identity on the logical register times the filters, block by block. -/
theorem one_kronecker_fFilt (S : Finset B) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      (piKron fun b => (1 : Matrix Lb Lb ℂ) ⊗ₖ (if b ∈ S then (Q b).filt (r b) else 1)).submatrix
        (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm :=
  one_kronecker_piKron _

/-- **An operator with filtered outputs passes every larger filter.** -/
theorem one_kronecker_fFilt_absorb {Z : Type} {S : Finset B} {r r' : B → ℕ}
    (h : ∀ b ∈ S, r b ≤ r' b) {X : Matrix ((B → Lb) × (B → Rb)) Z ℂ}
    (hX : ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r) * X = X) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r') * X = X := by
  rw [← hX, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, fFilt_mono Q h]

/-! ### Operators on a set of blocks -/

/-- **An operator on the decoded registers of the blocks of `S`**, the identity on the logical and
syndrome registers of the other blocks. -/
def placeDec (S : Finset B) (Z : Matrix (({c // c ∈ S} → Lb) × ({c // c ∈ S} → Rb))
    (({c // c ∈ S} → Lb) × ({c // c ∈ S} → Rb)) ℂ) :
    Matrix ((B → Lb) × (B → Rb)) ((B → Lb) × (B → Rb)) ℂ :=
  (placeOn (X := fun _ => Lb × Rb) S (Z.submatrix (pairEquiv _ Lb Rb)
    (pairEquiv _ Lb Rb))).submatrix (pairEquiv B Lb Rb).symm (pairEquiv B Lb Rb).symm

/-- The product of two decoded operators on the blocks `S`. -/
theorem placeDec_mul (S : Finset B) (Z Z' : Matrix (({c // c ∈ S} → Lb) × ({c // c ∈ S} → Rb))
    (({c // c ∈ S} → Lb) × ({c // c ∈ S} → Rb)) ℂ) :
    placeDec S (Z * Z') = placeDec S Z * placeDec S Z' := by
  rw [placeDec, placeDec, placeDec, submatrix_mul_equiv, ← placeOn_mul, submatrix_mul_equiv]

omit [Fintype Lb] [Fintype Rb] in
theorem placeDec_kronecker (S : Finset B) (U : Matrix ({c // c ∈ S} → Lb) ({c // c ∈ S} → Lb) ℂ)
    (A : Matrix ({c // c ∈ S} → Rb) ({c // c ∈ S} → Rb) ℂ) :
    placeDec S (U ⊗ₖ A) = placeOn (X := fun _ => Lb) S U ⊗ₖ placeOn (X := fun _ => Rb) S A :=
  placeOn_submatrix_kronecker S U A

/-- **The decoder acts block by block**: an operator on the blocks of `S`, in decoded
coordinates of all blocks, is the operator in decoded coordinates of the blocks of `S`. -/
theorem fDec_conj_placeOn (S : Finset B)
    (M : Matrix ({c // c ∈ S} → Y) ({c // c ∈ S} → Y) ℂ) :
    fDec Q * placeOn (X := fun _ => Y) S M * (fDec Q)ᴴ = placeDec S
      (fDec (fun c : {c // c ∈ S} => Q c) * M * (fDec fun c : {c // c ∈ S} => Q c)ᴴ) := by
  rw [fDec_conj, piKron_placeOn_conj fun c => (Q c).D_unitary, placeDec, fDec_conj,
    submatrix_submatrix, Equiv.symm_comp_self, submatrix_id_id]

/-- The filters of the blocks of `S` are the filters on the register of `S`. -/
theorem one_kronecker_fFilt_eq_placeDec (S : Finset B) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S r =
      placeDec S (1 ⊗ₖ fFilt (fun c : {c // c ∈ S} => Q c) univ fun c => r c) := by
  rw [placeDec_kronecker, placeOn_one]
  congr 1
  rw [fFilt, fFilt, placeOn_piKron]
  congr 1
  funext b
  by_cases hb : b ∈ S
  · simp [hb]
  · simp [hb]

/-! ### The filters of a location in physical coordinates -/

/-- **The filter `P ⊗ filt m` of the block `b` in physical coordinates**: a logical operator `P`
and the `m`-filter of its code. -/
def physFilt (b : B) (P : Matrix Lb Lb ℂ) (m : ℕ) : Matrix (B → Y) (B → Y) ℂ :=
  place1 b ((Q b).Dᴴ * (P ⊗ₖ (Q b).filt m) * (Q b).D)

/-- The physical filter of one block is Hermitian. -/
theorem physFilt_isHermitian (b : B) {P : Matrix Lb Lb ℂ} (hP : P.IsHermitian) (m : ℕ) :
    (physFilt Q b P m).IsHermitian := by
  rw [IsHermitian, physFilt, place1_conjTranspose, conjTranspose_mul, conjTranspose_mul,
    conjTranspose_conjTranspose, conjTranspose_kronecker, hP.eq, ((Q b).filt_isHermitian _).eq,
    Matrix.mul_assoc]

/-- **The filter of one block in decoded coordinates of all blocks.** -/
theorem fDec_conj_physFilt (b : B) (P : Matrix Lb Lb ℂ) (m : ℕ) :
    fDec Q * physFilt Q b P m * (fDec Q)ᴴ = place1 b P ⊗ₖ place1 b ((Q b).filt m) := by
  rw [fDec_conj, physFilt, piKron_place1_conj fun c => (Q c).D_unitary, place1_kronecker_place1]
  congr 2
  simp only [← Matrix.mul_assoc, (Q b).D_unitary, Matrix.one_mul]
  rw [Matrix.mul_assoc, (Q b).D_unitary, Matrix.mul_one]

/-- **The filter of a block absorbs the operators of the block with filtered outputs** (the
ECRP). -/
theorem physFilt_mul_place1 {b : B} {m : ℕ} {N : Matrix Y Y ℂ}
    (h : ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m) * ((Q b).D * N * (Q b).Dᴴ) =
      (Q b).D * N * (Q b).Dᴴ) : physFilt Q b 1 m * place1 b N = place1 b N := by
  rw [physFilt, place1_mul]
  congr 1
  calc (Q b).Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m) * (Q b).D * N
      = (Q b).Dᴴ * (((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m) * ((Q b).D * N * (Q b).Dᴴ)) *
          (Q b).D := by
        simp only [Matrix.mul_assoc, (Q b).D_isometry, Matrix.mul_one]
    _ = N := by
        rw [h]
        simp only [← Matrix.mul_assoc, (Q b).D_isometry, Matrix.one_mul]
        rw [Matrix.mul_assoc, (Q b).D_isometry, Matrix.mul_one]

/-- **The filter of a leading EC gadget**: if every Kraus operator of the EC gadget `K` acts on the
block `b` and outputs `m`-filtered states (the ECRP), it is absorbed by the `m`-filter of `b`. -/
theorem physFilt_lead {b : B} {m : ℕ} {K : HilbertStrip.KFam (B → Y)}
    (hK : ∀ a, ∃ N, K.op a = place1 b N ∧ ((1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m) *
      ((Q b).D * N * (Q b).Dᴴ) = (Q b).D * N * (Q b).Dᴴ) :
    (physFilt Q b 1 m).IsHermitian ∧
      Matrix.IsSupportedOn (X := fun _ : B => Y) (physFilt Q b 1 m) {b} ∧
        ∀ a, physFilt Q b 1 m * K.op a = K.op a :=
  ⟨physFilt_isHermitian Q b isHermitian_one m, isSupportedOn_place1 _ _, fun a => by
    obtain ⟨N, hN, h⟩ := hK a
    rw [hN, physFilt_mul_place1 Q h]⟩

/-- **The filter of a fresh block** fixes the encoded logical state `ρ` with the syndromes `σ0`,
if `P` fixes `ρ` and the filter fixes `σ0`. -/
theorem physFilt_fresh {b : B} {P : Matrix Lb Lb ℂ} (hP : P.IsHermitian) {m : ℕ}
    {ρ : Matrix (B → Lb) (B → Lb) ℂ} (hρ : place1 b P * ρ = ρ) {σ0 : Matrix (B → Rb) (B → Rb) ℂ}
    (hσ : place1 b ((Q b).filt m) * σ0 = σ0) :
    (physFilt Q b P m).IsHermitian ∧
      Matrix.IsSupportedOn (X := fun _ : B => Y) (physFilt Q b P m) {b} ∧
        physFilt Q b P m * ((fDec Q)ᴴ * (ρ ⊗ₖ σ0) * fDec Q) = (fDec Q)ᴴ * (ρ ⊗ₖ σ0) * fDec Q := by
  refine ⟨physFilt_isHermitian Q b hP m, isSupportedOn_place1 _ _, ?_⟩
  have h : physFilt Q b P m * (fDec Q)ᴴ =
      (fDec Q)ᴴ * (place1 b P ⊗ₖ place1 b ((Q b).filt m)) := by
    rw [← fDec_conj_physFilt, ← Matrix.mul_assoc, ← Matrix.mul_assoc, fDec_isometry,
      Matrix.one_mul]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, h, Matrix.mul_assoc (fDec Q)ᴴ, ← mul_kronecker_mul,
    hρ, hσ]

/-- **The states passing the filters of the blocks of `S` decode into the product of the
filters**, with a logical operator `φ b` on every block. -/
theorem kronecker_fFilt_mul_eq {S : Finset B} {φ : B → Matrix Lb Lb ℂ} {r : B → ℕ}
    {σ : Matrix (B → Y) (B → Y) ℂ} (h : ∀ b ∈ S, physFilt Q b (φ b) (r b) * σ = σ) :
    ((piKron fun b => if b ∈ S then φ b else 1) ⊗ₖ fFilt Q S r) * (fDec Q * σ * (fDec Q)ᴴ) =
      fDec Q * σ * (fDec Q)ᴴ :=
  piKron_ite_kronecker_mul_eq φ (fun b => (Q b).filt (r b)) fun b hb => by
    rw [← fDec_conj_physFilt, ← fDec_conj_mul, h b hb]

/-- **The filters of the blocks of a location**: if every block of `j` is brought by a link or
fresh, the states passing the filters of the leading EC gadgets, at their numbers of faults, and
the filters `pin b ⊗ filt 0` of the fresh blocks decode into the filter of `j`, with the logical
operator `pin b` on the fresh blocks. -/
theorem location_fFilt_mul_eq {n : ℕ} {Lk Le Lg : Type} [Fintype Lk] [DecidableEq Lk]
    [Fintype Le] [DecidableEq Le] [DecidableEq Lg] {Λ : Layout n B Lk}
    {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)} {σ : Matrix (B → Y) (B → Y) ℂ}
    (hff : ∀ b ∈ Λ.blk j, (∃ k, Λ.W.cons k = j ∧ Λ.lblk k = b) ∨ Λ.Fresh j b)
    (pin : B → Matrix Lb Lb ℂ)
    (hσ : ∀ k, Λ.W.cons k = j → physFilt Q (Λ.lblk k) 1 (ecFaults Φ k).card * σ = σ)
    (hσi : ∀ b ∈ Λ.blk j, Λ.Fresh j b → physFilt Q b (pin b) 0 * σ = σ) :
    ((piKron fun b => if b ∈ Λ.blk j then (if Λ.Fresh j b then pin b else 1) else 1) ⊗ₖ
      fFilt Q (Λ.blk j) (Λ.leadFaults Φ j)) * (fDec Q * σ * (fDec Q)ᴴ) =
        fDec Q * σ * (fDec Q)ᴴ := by
  refine kronecker_fFilt_mul_eq Q (φ := fun b => if Λ.Fresh j b then pin b else 1) fun b hb => ?_
  rcases hff b hb with ⟨k, hk, rfl⟩ | hfr
  · rw [ite_eq_right (Λ.not_fresh_lblk hk), Λ.leadFaults_lblk Φ hk]
    exact hσ k hk
  · rw [ite_eq_left hfr, Λ.leadFaults_of_fresh Φ hfr]
    exact hσi b hb hfr

/-- The filters of the blocks of a location, without logical operators. -/
theorem location_one_kronecker_fFilt_mul_eq {n : ℕ} {Lk Le Lg : Type} [Fintype Lk]
    [DecidableEq Lk] [Fintype Le] [DecidableEq Le] [DecidableEq Lg] {Λ : Layout n B Lk}
    {Φ : Finset (Site n Lk Le Lg)} {j : Fin (n + 2)} {σ : Matrix (B → Y) (B → Y) ℂ}
    (hff : ∀ b ∈ Λ.blk j, (∃ k, Λ.W.cons k = j ∧ Λ.lblk k = b) ∨ Λ.Fresh j b)
    (hσ : ∀ k, Λ.W.cons k = j → physFilt Q (Λ.lblk k) 1 (ecFaults Φ k).card * σ = σ)
    (hσi : ∀ b ∈ Λ.blk j, Λ.Fresh j b → physFilt Q b 1 0 * σ = σ) :
    ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q (Λ.blk j) (Λ.leadFaults Φ j)) *
      (fDec Q * σ * (fDec Q)ᴴ) = fDec Q * σ * (fDec Q)ᴴ := by
  simpa only [ite_self, piKron_one] using location_fFilt_mul_eq Q hff (fun _ => 1) hσ hσi

/-! ### Trailing EC gadgets -/

/-- **A layer of EC gadgets on distinct blocks with different codes is ideal on filtered
inputs** (Definition 10.18 for several blocks): if every factor of `⨂ c, K c` is the identity
or an EC gadget of the code of a block of `S` with `s'` faults and `m + s' ≤ t`, then on the
states passing the filter `m` on every block of `S` the layer acts as the logical identity
times an operator on the syndrome register. -/
theorem ecLayerF_correct {t : ℕ} {S : Finset B} {m : ℕ} (K : B → Matrix Y Y ℂ)
    (hK : ∀ c, K c = 1 ∨ (c ∈ S ∧ ∃ s', m + s' ≤ t ∧ (Q c).IsECb t (K c) s')) :
    ∃ A : Matrix (B → Rb) (B → Rb) ℂ, fDec Q * piKron K * (fDec Q)ᴴ *
      ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ fFilt Q S fun _ => m) = 1 ⊗ₖ A := by
  have hc : ∀ c, ∃ A : Matrix Rb Rb ℂ, (Q c).D * K c * (Q c).Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ
      (if c ∈ S then (Q c).filt m else 1)) = 1 ⊗ₖ A := by
    intro c
    rcases hK c with h1 | ⟨hcS, s', hs', hEC⟩
    · refine ⟨if c ∈ S then (Q c).filt m else 1, ?_⟩
      rw [h1, Matrix.mul_one, (Q c).D_unitary, Matrix.one_mul]
    · rw [ite_eq_left hcS]
      exact hEC.eccp m hs'
  choose A hA using hc
  refine ⟨piKron A, ?_⟩
  rw [fDec_conj, one_kronecker_fFilt, submatrix_mul_equiv, piKron_conjTranspose, piKron_mul,
    piKron_mul, piKron_mul]
  simp only [hA]
  rw [piKron_kronecker_submatrix, piKron_one]

end BlockCode

namespace MBSim

open BlockCode

/-- **The rectangle of a location with few faults**: its Kraus operators are those of the gadget
followed by a product operator `⨂ c, K c`, every factor being the identity or an EC gadget operator
on a block `c` of the location, whose faults together with the leading faults and those of the
gadget number at most `t`. The property `p c N s` is the one of the Kraus operators `N` of an EC
gadget of the block `c` with `s` faults. -/
theorem Realization.rectK_op_eq {n : ℕ} {L Out B Lk Y R Le Lg : Type} [Fintype L] [DecidableEq L]
    {C : HilbertStrip.StripCircuit n L Out} {Λ : Layout n B Lk} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype R] [DecidableEq R] [Fintype Lk] [DecidableEq Lk]
    [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]
    {P : MBSim C Λ (fun _ : B => Y) R Le Lg} {Φ : Finset (Site n Lk Le Lg)}
    (r : P.Realization Φ) {p : B → Matrix Y Y ℂ → ℕ → Prop}
    (h : ∀ k a, ∃ N, (r.ec k).op a = place1 (Λ.lblk k) N ∧ p (Λ.lblk k) N (ecFaults Φ k).card)
    {t : ℕ} {j : Fin (n + 2)} {cut : Lk → Bool} (hc : Λ.FewFaults Φ t j cut)
    (a : (r.rectK j cut).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.rectK j cut).op a = piKron K * (r.gad j).op a.1 ∧
      ∀ c, K c = 1 ∨ (c ∈ Λ.blk j ∧ ∃ s', ∑ b ∈ Λ.blk j, Λ.leadFaults Φ j b +
        (gadFaults Φ j).card + s' ≤ t ∧ p c (K c) s') := by
  obtain ⟨K, hK, hKc⟩ := listComp_op_eq_piKron (MonoidHom.id _) (K := r.ec)
    (lb := fun k => some (Λ.lblk k)) (p := fun k N => p (Λ.lblk k) N (ecFaults Φ k).card)
    (fun k a => Or.inr (by
      obtain ⟨N, hN, hp⟩ := h k a
      exact ⟨_, N, rfl, hN, hp⟩))
    (s := univ.filter fun k => Λ.W.prod k = j ∧ cut k = false)
    (fun k hk k' hk' hkk' => Λ.lblk_inj k k' ((Finset.mem_filter.1 hk).2.1.trans
      (Finset.mem_filter.1 hk').2.1.symm) (Option.some_injective _ hkk')) a.2
  refine ⟨K, congrArg (· * (r.gad j).op a.1) hK, fun c => (hKc c).imp_right ?_⟩
  rintro ⟨k, hk, hkc, hp⟩
  obtain ⟨-, hkj, hkcut⟩ := Finset.mem_filter.1 hk
  obtain rfl := Option.some_injective _ hkc
  exact ⟨hkj ▸ Λ.lblk_prod k, _, hc.2 k hkj hkcut, hp⟩

end MBSim

end HilbertMB
