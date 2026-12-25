/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamSplit

/-!
# Ideal merge-then-split instrument on the outgoing patches

Each corrected physical branch is a scalar multiple of the logical ZZ
projector. Its scalar carries both the bridge normalization and the
record-dependent sign. Summing the unnormalized density operators at
fixed parity yields the logical Lüders instrument.
-/

open Finset Matrix QuantumCircuit
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Split

variable {m : ℕ}

noncomputable abbrev parityProj (m : ℕ) (b : F2) :=
  Pauli.measProj (zzOp (surfaceLogicalBlock m) (surfaceLogicalBlockLeft m)) b

def globalSign (s : Row m → F2) (t : Fin m → F2) := bitSign (prefixParity t ⬝ᵥ s)

noncomputable def scalar (s : Row m → F2) (t : Fin m → F2) : ℂ :=
  globalSign s t * (2 : ℂ)⁻¹ ^ m

private theorem sign_sq (a : F2) : bitSign a * bitSign a = 1 := by
  rw [← sign_add,F2.add_self]
  rfl

private theorem involution (t : Fin m → F2) :
    Pauli.toMatrix (frame t) * Pauli.toMatrix (frame t) = 1 := by
  rw [frame_diagonal,diagonal_mul_diagonal]
  simp [sign_sq]

private theorem read_phase (s : Row m → F2) (t : Fin m → F2) (y : Data m → F2)
    (fit : syndrome y = s) :
    bitSign (t ⬝ᵥ (y ∘ Sum.inr)) = globalSign s t * bitSign (frameMask t ⬝ᵥ (y ∘ Sum.inl)) := by
  have pack : Sum.elim (y ∘ Sum.inl) (y ∘ Sum.inr) = y := by funext q; cases q <;> rfl
  have h := record_dot t (y ∘ Sum.inl) (y ∘ Sum.inr)
  rw [pack,fit] at h
  rw [globalSign,h,sign_add,mul_comm (bitSign (frameMask t ⬝ᵥ _)),mul_assoc,sign_sq,mul_one]

/-- Before applying the Z frame the branch has a definite physical Pauli
byproduct, in addition to its scalar. The normalization is an amplitude. -/
theorem raw_branch (p : (Seam.round m).Index) (q : (measure m).Index) :
    readOp q * branch p = scalar (record p) (word q) •
      (Pauli.toMatrix (frame (word q)) * parityProj m (∑ r, record p r)) := by
  let t := word q
  let s := record p
  have term (v : Data m → F2) (y x : Patches m → F2) :
      readOp q y v * branch p v x =
        (globalSign s t * bitSign (frameMask t ⬝ᵥ y)) *
          (star (branch p v y) * branch p v x) := by
    by_cases fit : syndrome v = s
    · by_cases copy : v ∘ Sum.inl = y
      · subst y
        rw [readOp_apply,ite_eq_left rfl,branch_apply p v (v ∘ Sum.inl),
          ite_eq_left ⟨fit,rfl⟩,read_phase s (word q) v fit]
        have realAmp : star (plusAmp ^ m) = plusAmp ^ m := by simp [plusAmp]
        rw [realAmp]
        ring
      · rw [readOp_apply,ite_eq_right (Ne.symm copy),branch_apply p v y,
          ite_eq_right (fun h => copy h.2)]
        simp
    · rw [branch_apply p v x,ite_eq_right (fun h => fit h.1)]
      simp
  calc
    _ = globalSign s t • (Pauli.toMatrix (frame t) * ((branch p)ᴴ * branch p)) := by
      ext y x
      rw [frame_diagonal,Matrix.smul_apply,diagonal_mul,Matrix.mul_apply,Matrix.mul_apply]
      simp only [smul_eq_mul,Matrix.conjTranspose_apply,← mul_assoc,mul_sum]
      exact sum_congr rfl fun v _ => (term v y x).trans (mul_assoc ..).symm
    _ = _ := by rw [branch_effect,Matrix.mul_smul,smul_smul]; rfl

/-- Fixed-branch matrix of the actual outcome-dependent circuit. This
identity holds on the entire input Hilbert space, including the two
encoded patch blocks. -/
theorem protocol_branch (j : (protocol m).Index) :
    protocolBranch j = scalar (seamBits j) (bridgeBits j) •
      parityProj m (∑ r, seamBits j r) := by
  rw [protocol_components,raw_branch,Matrix.mul_smul]
  change _ • (Pauli.toMatrix (frame (bridgeBits j)) *
    (Pauli.toMatrix (frame (bridgeBits j)) * _)) = _
  rw [← Matrix.mul_assoc,involution,Matrix.one_mul]
  rfl

/-- All columns of an arbitrary patch/reference input transform together
on each physical branch, with the same recorded global phase. -/
theorem protocol_reference {R : Type} (j : (protocol m).Index) (Ψ : Matrix (Patches m → F2) R ℂ) :
    protocolBranch j * Ψ = scalar (seamBits j) (bridgeBits j) •
      (parityProj m (∑ r, seamBits j r) * Ψ) := by rw [protocol_branch,Matrix.smul_mul]

/-- Exactly 2^m seam words have each given ZZ parity, and each one is
paired with all 2^m bridge words, including the empty word when m = 0. -/
theorem count_records (m : ℕ) (b : F2) :
    (univ.filter (fun j : (protocol m).Index => ∑ r, seamBits j r = b)).card = 2^m * 2^m := by
  classical
  let e := (recordsEquiv m).subtypeEquiv (p := fun j => ∑ r, seamBits j r = b)
    (q := fun v => ∑ r, v.1 r = b) (fun _ => Iff.rfl)
  let f := Equiv.prodSubtypeFstEquivSubtypeProd
    (p := fun s : Row m → F2 => ∑ r, s r = b) (β := Fin m → F2)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_congr f,Fintype.card_prod,
    ← Fintype.card_congr (gaugeEquiv m b)]
  simp [F2]

theorem scalar_norm (s : Row m → F2) (t : Fin m → F2) :
    scalar s t * star (scalar s t) = ((2 : ℂ)⁻¹ ^ m) * ((2 : ℂ)⁻¹ ^ m) := by
  have realSign : star (globalSign s t) = globalSign s t := by simp [globalSign,bitSign]
  have realPower : star ((2 : ℂ)⁻¹ ^ m) = (2 : ℂ)⁻¹ ^ m := by simp
  simp only [scalar,star_mul',realSign,realPower]
  calc
    _ = (globalSign s t * globalSign s t) * ((2 : ℂ)⁻¹ ^ m * (2 : ℂ)⁻¹ ^ m) := by ring
    _ = _ := by rw [globalSign,sign_sq,one_mul]

open scoped Kronecker in
/-- The parity-resolved channel of the actual corrected circuit, tensored
with the identity on any finite reference. It applies to arbitrary joint
density matrices, with no conditioning or division by the Born mass. -/
theorem parity_channel {R : Type} [Fintype R] [DecidableEq R] (b : F2)
    (ρ : Matrix ((Patches m → F2) × R) ((Patches m → F2) × R) ℂ) :
    (∑ j : (protocol m).Index with ∑ r, seamBits j r = b,
      (protocolBranch j ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (protocolBranch j ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (parityProj m b ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (parityProj m b ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  classical
  let A := parityProj m b ⊗ₖ (1 : Matrix R R ℂ)
  let c := ((2 : ℂ)⁻¹ ^ m) * ((2 : ℂ)⁻¹ ^ m)
  have term (j : (protocol m).Index) (h : ∑ r, seamBits j r = b) :
      (protocolBranch j ⊗ₖ (1 : Matrix R R ℂ)) * ρ * (protocolBranch j ⊗ₖ (1 : Matrix R R ℂ))ᴴ =
        c • (A * ρ * Aᴴ) := by
    rw [protocol_branch,h,smul_kronecker,Matrix.conjTranspose_smul,Matrix.smul_mul,
      Matrix.smul_mul,Matrix.mul_smul,smul_smul,scalar_norm]
  calc
    _ = ∑ _j ∈ univ.filter (fun j : (protocol m).Index => ∑ r, seamBits j r = b),
        c • (A * ρ * Aᴴ) := sum_congr rfl fun j hj => term j (mem_filter.mp hj).2
    _ = _ := by
      rw [sum_const,count_records,← Nat.cast_smul_eq_nsmul ℂ,smul_smul]
      simp [c,A,← mul_assoc]

theorem projected_mem (b : F2) {ψ : (Patches m → F2) → ℂ} (h : ψ ∈ (incoming m).codeSpace) :
    parityProj m b *ᵥ ψ ∈ (incoming m).codeSpace := by
  let A := surfaceLogicalBlock m
  let B := surfaceLogicalBlockLeft m
  exact mergeStab_codeSpace_le_sumBlock A.code B.code (zzOp A B) (zzOp_isHermitian ..)
    (zzOp_mem_normalizer A B) (zzOp_toSymp_notMem_hat A B) b
    (measProj_maps_to_mergeStab _ _ _ _ _ _ b h)

/-- After the actual feedback layer the two original patches are in their
original joint code space. -/
theorem corrected_mem (j : (protocol m).Index) {ψ : (Patches m → F2) → ℂ}
    (h : ψ ∈ (incoming m).codeSpace) : protocolBranch j *ᵥ ψ ∈ (incoming m).codeSpace := by
  rw [protocol_branch,Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (projected_mem _ h)

private theorem raw_state (p : (Seam.round m).Index) (q : (measure m).Index)
    (ψ : (Patches m → F2) → ℂ) (y : Patches m → F2) :
    ((readOp q * branch p) *ᵥ ψ) y = scalar (record p) (word q) *
      bitSign (frameMask (word q) ⬝ᵥ y) * (parityProj m (∑ r, record p r) *ᵥ ψ) y := by
  rw [raw_branch,Matrix.smul_mulVec,Pi.smul_apply,smul_eq_mul,← Matrix.mulVec_mulVec,
    frame_diagonal,Matrix.mulVec_diagonal,mul_assoc]

/-- Before feedback, precisely the two former boundary X checks incident
to bridge i acquire its read sign; all other patch X checks stay positive. -/
theorem raw_X (p : (Seam.round m).Index) (q : (measure m).Index) (r : SurfaceMergeXCheck m)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Pauli.toMatrix (Pauli.ofX ((surfaceMergeHX m).row r ∘ Sum.inl)) *ᵥ
      ((readOp q * branch p) *ᵥ ψ) =
      bitSign (xSign (word q) r) • ((readOp q * branch p) *ᵥ ψ) := by
  let u := (surfaceMergeHX m).row r ∘ Sum.inl
  let φ := parityProj m (∑ i, record p i) *ᵥ ψ
  have fixed : Pauli.toMatrix (Pauli.ofX u) *ᵥ φ = φ :=
    StabCode.mem_codeSpace.mp (projected_mem _ enc) _ (restrict_x r)
  funext y
  have eq := congrFun fixed y
  rw [translate] at eq
  rw [translate,Pi.smul_apply,smul_eq_mul,raw_state,raw_state,dotProduct_sub,
    sub_eq_add_neg,F2.neg_eq,frame_X,sign_add]
  change _ * _ * φ (y-u) = _ * (_ * _ * φ y)
  rw [eq]
  ring

/-- All original patch Z checks retain their positive signs even on the
raw split branch. -/
theorem raw_Z (p : (Seam.round m).Index) (q : (measure m).Index) (r : OldZ m)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Pauli.toMatrix (Pauli.ofZ ((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl)) *ᵥ
      ((readOp q * branch p) *ᵥ ψ) = (readOp q * branch p) *ᵥ ψ := by
  let u := (surfaceMergeHZ m).row (.inl r) ∘ Sum.inl
  let φ := parityProj m (∑ i, record p i) *ᵥ ψ
  have fixed : Pauli.toMatrix (Pauli.ofZ u) *ᵥ φ = φ :=
    StabCode.mem_codeSpace.mp (projected_mem _ enc) _ (restrict_z r)
  funext y
  have eq := congrFun fixed y
  rw [Pauli.toMatrix_ofZ_mulVec_apply] at eq
  rw [Pauli.toMatrix_ofZ_mulVec_apply,raw_state,mul_left_comm]
  exact congrArg (_ * ·) eq

end LatticeSurgery.Seam.Split
