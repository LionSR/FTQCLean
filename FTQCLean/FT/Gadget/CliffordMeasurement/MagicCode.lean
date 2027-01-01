/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PreparedAncillaProtocol

/-!
# The code of the magic ancilla of the `T` gate

The magic ancilla of the logical gate `T_j` of a stabilizer code is the two-block state
`Γ₀ = (I ⊗ T̄_j)|Φ̄⟩` (Gottesman, Section 13.2, Protocol 13.1). It is not a stabilizer state. To
prepare it by the gadget of Lemma 13.5 it is placed in a stabilizer code with one logical qubit
on the two blocks, in which it is singled out by one Clifford operator of order two.

* `magicAnc₁`: the second state `Γ₁ = (I ⊗ Z̄_j) Γ₀`.
* `magicCode`: the stabilizer code of the Pauli operators fixing both `Γ₀` and `Γ₁`. Its code
  space is spanned by `Γ₀` and `Γ₁` (`codeSpace_magicCode`), it has one logical qubit
  (`numLogical_magicCode`) and the distance of the code (`distGE_magicCode`).
* `magicW`: the one-qubit factors of the measured operator, the factors of `X̄_j` on the first
  block and a transversal implementation `⨂ W` of `T̄_j X̄_j T̄_j†` on the second. The states
  `Γ₀` and `Γ₁` are eigenvectors of it with opposite signs
  (`piKron_magicW_mulVec_magicAnc`, `piKron_magicW_mulVec_magicAnc₁`): this is the description
  of `Γ₀` as the eigenstate of a Clifford operator, of the form `V P V†` with `V ∈ C₃`, that
  Lemma 13.5 asks for.
* `corrW`: the factors of the correction `I ⊗ Z̄_j`, which exchanges `Γ₀` and `Γ₁`.

The first block of `Γ₀` lies in the complex conjugate of the code; this is why the code of the
two blocks is defined through the states it contains and not as a product code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 13.2 (Proposition 13.4, Lemma 13.5, Protocol 13.1), Section 13.1.3.
-/

open Matrix

namespace StabProtocol.Multi

namespace MagicPrep

open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla ShorPrepared

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ} {κ : Type}

/-- The single-qubit factors of the logical `X̄_j` of a frame. -/
noncomputable def xWj (F : S.Frame (Fin k) κ) (j : Fin k) : ι → Matrix F2 F2 ℂ :=
  fun i => siteHerm (Symp.x (F.xbar j).toSymp i) (Symp.z (F.xbar j).toSymp i)

/-- **The factors of the operator measured to prepare the magic ancilla**: the factors of
`X̄_j` on the first block and the one-qubit operators `W` on the second. -/
noncomputable def magicW (F : S.Frame (Fin k) κ) (W : ι → Matrix F2 F2 ℂ) (j : Fin k) :
    Fin 2 × ι → Matrix F2 F2 ℂ :=
  fun p => if p.1 = 0 then xWj F j p.2 else W p.2

/-- **The factors of the correction** `I ⊗ Z̄_j` (up to sign): the identity on the first block
and the factors of `Z̄_j` on the second. -/
noncomputable def corrW (F : S.Frame (Fin k) κ) (j : Fin k) : Fin 2 × ι → Matrix F2 F2 ℂ :=
  fun p => if p.1 = 0 then 1 else zWj F j p.2

/-- The logical Clifford operator `T_j X_j T_j†`. -/
noncomputable def tConjX (j : Fin k) : Matrix (Fin k → F2) (Fin k → F2) ℂ :=
  Clifford.tGate j * Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * (Clifford.tGate j)ᴴ

omit [DecidableEq ι] in
theorem magicW_mul_self (F : S.Frame (Fin k) κ) {W : ι → Matrix F2 F2 ℂ}
    (hW : ∀ i, W i * W i = 1) (j : Fin k) (p : Fin 2 × ι) :
    magicW F W j p * magicW F W j p = 1 := by
  unfold magicW
  split_ifs
  · exact siteHerm_mul_self _ _
  · exact hW _

omit [DecidableEq ι] in
theorem corrW_mul_self (F : S.Frame (Fin k) κ) (j : Fin k) (p : Fin 2 × ι) :
    corrW F j p * corrW F j p = 1 := by
  unfold corrW
  split_ifs
  · exact Matrix.one_mul 1
  · exact siteHerm_mul_self _ _

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState) (j : Fin k)

/-- The magic ancilla `(I ⊗ T̄_j)|Φ̄⟩` is not zero. -/
theorem magicAnc_ne_zero : magicAnc F z j ≠ 0 :=
  cliffordAncState_encodedGate_ne_zero F z (Clifford.tGate_mem_unitaryGroup j)

/-- **The second state of the code of the magic ancilla**: `(I ⊗ Z̄_j)(I ⊗ T̄_j)|Φ̄⟩`, up to
sign. -/
noncomputable def magicAnc₁ : (Fin 2 × ι → F2) → ℂ :=
  Matrix.piKron (corrW F j) *ᵥ magicAnc F z j

/-- The correction `I ⊗ Z̄_j` maps the second state back to the magic ancilla. -/
theorem piKron_corrW_mulVec_magicAnc₁ :
    Matrix.piKron (corrW F j) *ᵥ magicAnc₁ F z j = magicAnc F z j := by
  rw [magicAnc₁, Matrix.mulVec_mulVec, Matrix.piKron_mul]
  simp only [corrW_mul_self]
  rw [Matrix.piKron_one, Matrix.one_mulVec]

theorem magicAnc₁_ne_zero : magicAnc₁ F z j ≠ 0 := fun h =>
  magicAnc_ne_zero F z j (by rw [← piKron_corrW_mulVec_magicAnc₁ F z j, h, Matrix.mulVec_zero])

/-- **The code of the magic ancilla**: the stabilizer code of the Pauli operators of the two
blocks fixing both `(I ⊗ T̄_j)|Φ̄⟩` and `(I ⊗ Z̄_j T̄_j)|Φ̄⟩`. -/
noncomputable def magicCode : StabCode (Fin 2 × ι) :=
  StabCode.ofSubgroup (fixer (magicAnc F z j) ⊓ fixer (magicAnc₁ F z j))
    fun h => neg_one_notMem_fixer (magicAnc_ne_zero F z j) h.1

theorem magicAnc_mem_codeSpace : magicAnc F z j ∈ (magicCode F z j).codeSpace :=
  StabCode.mem_codeSpace.2 fun _ hP => mem_fixer.1 (StabCode.mem_ofSubgroup.1 hP).1

theorem magicAnc₁_mem_codeSpace : magicAnc₁ F z j ∈ (magicCode F z j).codeSpace :=
  StabCode.mem_codeSpace.2 fun _ hP => mem_fixer.1 (StabCode.mem_ofSubgroup.1 hP).2

/-- **A product operator on two blocks acts on a vectorized operator** by
`Γ_M ↦ Γ_{B M Aᵀ}`, where `A` is the product of the factors on block `0` and `B` that of the
factors on block `1`. -/
theorem piKron_blocks_mulVec_vecState (a b : ι → Matrix F2 F2 ℂ)
    (M : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix.piKron (fun p : Fin 2 × ι => if p.1 = 0 then a p.2 else b p.2) *ᵥ vecState M =
      vecState (Matrix.piKron b * M * (Matrix.piKron a)ᵀ) := by
  funext u
  let e : (ι → F2) × (ι → F2) ≃ (Fin 2 × ι → F2) :=
    { toFun := fun x p => if p.1 = 0 then x.1 p.2 else x.2 p.2
      invFun := fun v => (fun i => v (0, i), fun i => v (1, i))
      left_inv := fun x => by ext i <;> simp
      right_inv := fun v => by
        funext p
        obtain ⟨q, i⟩ := p
        fin_cases q <;> simp }
  simp only [Matrix.mulVec, dotProduct, vecState, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.piKron_apply]
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  simp only [e, Equiv.coe_fn_mk, Fintype.prod_prod_type, Fin.prod_univ_two, Fin.isValue,
    ↓reduceIte, one_ne_zero]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- Vectorization is linear. -/
theorem vecState_smul (c : ℂ) (A : Matrix (ι → F2) (ι → F2) ℂ) :
    vecState (c • A) = c • vecState A :=
  rfl

/-- The matrix of a Pauli operator without phase has real entries: its adjoint is its
transpose. -/
theorem conjTranspose_toMatrix_ofSymp (v : Symp ι F2) :
    (Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι))ᴴ =
      (Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι))ᵀ := by
  ext t s
  rw [Matrix.conjTranspose_apply, Matrix.transpose_apply, Pauli.toMatrix_apply]
  split_ifs <;> simp

/-- A matrix commuting with `Z_j` commutes with the gate `T_j`: both are diagonal in the bit
`j`, and the matrix does not change that bit. -/
theorem mul_tGate_of_mul_toMatrix_Z {M : Matrix (Fin k → F2) (Fin k → F2) ℂ}
    (hM : M * Pauli.toMatrix (Pauli.Z j) = Pauli.toMatrix (Pauli.Z j) * M) :
    M * Clifford.tGate j = Clifford.tGate j * M := by
  ext t s
  rw [Clifford.tGate, Clifford.rot_eq_diagonal, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases h : t j = s j
  · rw [h, mul_comm]
  · have h1 := congrFun₂ hM t s
    simp only [Matrix.mul_apply, Pauli.toMatrix_Z_apply, mul_ite, ite_mul, mul_zero, zero_mul,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at h1
    have h0 : M t s = 0 := by
      rcases F2.eq_zero_or_eq_one (t j) with ht | ht <;>
        rcases F2.eq_zero_or_eq_one (s j) with hs | hs
      · exact absurd (ht.trans hs.symm) h
      · rw [ht, hs] at h1
        simp [show (1 : F2).val = 1 from rfl] at h1
        linear_combination -h1 / 2
      · rw [ht, hs] at h1
        simp [show (1 : F2).val = 1 from rfl] at h1
        linear_combination h1 / 2
      · exact absurd (ht.trans hs.symm) h
    rw [h0, zero_mul, mul_zero]

/-- The adjoint of the encoder is unchanged by the code projector: `enc† Π = enc†`. -/
theorem conjTranspose_encoderMatrix_mul_projector :
    (F.encoderMatrix z)ᴴ * S.projector = (F.encoderMatrix z)ᴴ := by
  have hP : S.projector * F.encoderMatrix z = F.encoderMatrix z :=
    Matrix.mulVec_injective <| funext <| fun v => by
      rw [← Matrix.mulVec_mulVec, StabCode.projector_eq_projMatrix]
      exact Submodule.projMatrix_mulVec_of_mem _ (F.encoderMatrix_mulVec_mem_codeSpace z v)
  have hH : S.projectorᴴ = S.projector := by
    rw [StabCode.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix]
  calc (F.encoderMatrix z)ᴴ * S.projector = (S.projectorᴴ * F.encoderMatrix z)ᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    _ = (F.encoderMatrix z)ᴴ := by rw [hH, hP]

/-- The magic ancilla is the vectorized encoded gate `enc T_j enc†`. -/
theorem magicAnc_eq :
    magicAnc F z j =
      vecState (F.encoderMatrix z * Clifford.tGate j * (F.encoderMatrix z)ᴴ) := by
  rw [magicAnc, cliffordAncState, encodedGate, Matrix.mul_assoc _ _ S.projector,
    conjTranspose_encoderMatrix_mul_projector]

/-- The transversal operator `⨂ zWj` acts on the encoder as the logical `± Z_j`. -/
theorem exists_piKron_zWj_mul_encoderMatrix :
    ∃ f : F2, Matrix.piKron (zWj F j) * F.encoderMatrix z =
      sgn f • (F.encoderMatrix z * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k))) := by
  obtain ⟨f, hf⟩ := exists_toMatrix_eq_sgn_smul_piKron (F.toLogicalFrame.isHermitian_zbar j)
  have h := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.Z j)
  rw [StabCode.LogicalFrame.toHom_Z, hf, Matrix.smul_mul] at h
  refine ⟨f, ?_⟩
  rw [← h, smul_smul, sgn_mul_self, one_smul]
  rfl

/-- The second state is, up to sign, the vectorized encoded operator `enc Z_j T_j enc†`. -/
theorem exists_magicAnc₁_eq :
    ∃ f : F2, magicAnc₁ F z j = sgn f • vecState (F.encoderMatrix z *
      (Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) * Clifford.tGate j) * (F.encoderMatrix z)ᴴ) := by
  obtain ⟨f, hf⟩ := exists_piKron_zWj_mul_encoderMatrix F z j
  refine ⟨f, ?_⟩
  rw [magicAnc₁, magicAnc_eq, show corrW F j = fun p => if p.1 = 0 then
      (fun _ : ι => (1 : Matrix F2 F2 ℂ)) p.2 else zWj F j p.2 from rfl,
    piKron_blocks_mulVec_vecState (fun _ : ι => (1 : Matrix F2 F2 ℂ)) (zWj F j),
    Matrix.piKron_one, Matrix.transpose_one, Matrix.mul_one,
    ← vecState_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hf]
  simp only [Matrix.smul_mul, Matrix.mul_assoc]

/-- The second state is not a multiple of the magic ancilla: otherwise `Z_j` would be a
scalar. -/
theorem smul_magicAnc_ne_magicAnc₁ (a : ℂ) : a • magicAnc F z j ≠ magicAnc₁ F z j := by
  intro ha
  obtain ⟨f, hf⟩ := exists_magicAnc₁_eq F z j
  rw [magicAnc_eq, hf, ← vecState_smul, ← vecState_smul] at ha
  have hEE := F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z
  have red : ∀ D : Matrix (Fin k → F2) (Fin k → F2) ℂ,
      (F.encoderMatrix z)ᴴ * (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) *
        F.encoderMatrix z = D := fun D => by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hEE, Matrix.one_mul, Matrix.mul_assoc, hEE,
      Matrix.mul_one]
  have h1 := congrArg (fun M => (F.encoderMatrix z)ᴴ * M * F.encoderMatrix z)
    (vecState_injective ha)
  simp only [Matrix.mul_smul, Matrix.smul_mul, red] at h1
  have hT : Clifford.tGate j * (Clifford.tGate j)ᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.1 (Clifford.tGate_mem_unitaryGroup j)
  have h2 := congrArg (· * (Clifford.tGate j)ᴴ) h1
  simp only [Matrix.smul_mul, Matrix.mul_assoc, hT, Matrix.mul_one] at h2
  have e0 := congrFun₂ h2 0 0
  have e1 := congrFun₂ h2 (Pi.single j 1) (Pi.single j 1)
  simp only [Matrix.smul_apply, one_apply_eq, smul_eq_mul, mul_one, Pauli.toMatrix_Z_apply,
    ↓reduceIte, Pi.zero_apply, ZMod.val_zero, pow_zero, Pi.single_eq_same,
    show (1 : F2).val = 1 from rfl, pow_one, mul_neg] at e0 e1
  have := sgn_mul_self f
  have h0 : sgn f = 0 := by linear_combination (e1 - e0) / 2
  rw [h0, zero_mul] at this
  exact zero_ne_one this

/-- A Pauli operator of the two blocks fixing the vectorized `enc T_j enc†` and
`enc Z_j T_j enc†` lies in the code of the magic ancilla. -/
theorem mem_magicCode_of_mulVec {P : Pauli (Fin 2 × ι)}
    (hT : Pauli.toMatrix P *ᵥ vecState (F.encoderMatrix z * Clifford.tGate j *
      (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * Clifford.tGate j * (F.encoderMatrix z)ᴴ))
    (hZT : Pauli.toMatrix P *ᵥ vecState (F.encoderMatrix z *
      (Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) * Clifford.tGate j) * (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * (Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) *
        Clifford.tGate j) * (F.encoderMatrix z)ᴴ)) :
    P ∈ magicCode F z j := by
  obtain ⟨f, hf⟩ := exists_magicAnc₁_eq F z j
  refine StabCode.mem_ofSubgroup.2 ⟨mem_fixer.2 ?_, mem_fixer.2 ?_⟩
  · rw [magicAnc_eq]
    exact hT
  · rw [hf, Matrix.mulVec_smul, hZT]

/-- **The diagonal classes of the code of the magic ancilla.** If `p` lies in the normalizer of
the code and commutes with `Z̄_j`, the Pauli operator of `p` on both blocks fixes the vectorized
`enc D enc†` for every `D` commuting with the logical operators that commute with `Z_j`. -/
theorem toMatrix_pairSymp_self_mulVec_vecState {p : Symp ι F2} (hp : p ∈ Symp.dual S.hat)
    (hpz : Symp.form (F.zbar j).toSymp p = 0) {D : Matrix (Fin k → F2) (Fin k → F2) ℂ}
    (hD : ∀ M : Matrix (Fin k → F2) (Fin k → F2) ℂ,
      M * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) = Pauli.toMatrix (Pauli.Z j) * M →
        M * D = D * M) :
    Pauli.toMatrix (GenPauli.ofSymp (pairSymp (p, p))) *ᵥ
        vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) := by
  have hN : (GenPauli.ofSymp p : Pauli ι) ∈ S.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
    exact hp
  set L := Pauli.toMatrix (F.toLogicalFrame.logicalHom ⟨GenPauli.ofSymp p, hN⟩)
  have hPE : Pauli.toMatrix (GenPauli.ofSymp p : Pauli ι) * F.encoderMatrix z =
      F.encoderMatrix z * L :=
    F.toLogicalFrame.toMatrix_mul_encoderMatrix z ⟨_, hN⟩
  have hZP : Pauli.toMatrix (F.zbar j) * Pauli.toMatrix (GenPauli.ofSymp p : Pauli ι) =
      Pauli.toMatrix (GenPauli.ofSymp p) * Pauli.toMatrix (F.zbar j) :=
    Pauli.toMatrix_mul_eq_iff.2 (by rwa [GenPauli.toSymp_ofSymp])
  have hZe : Pauli.toMatrix (F.zbar j) * F.encoderMatrix z =
      F.encoderMatrix z * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) := by
    have h := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.Z j)
    rwa [StabCode.LogicalFrame.toHom_Z] at h
  have hEE := F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z
  have hLZ : L * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) =
      Pauli.toMatrix (Pauli.Z j) * L := by
    have h : F.encoderMatrix z * (L * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k))) =
        F.encoderMatrix z * (Pauli.toMatrix (Pauli.Z j) * L) := by
      rw [← Matrix.mul_assoc, ← hPE, Matrix.mul_assoc, ← hZe, ← Matrix.mul_assoc, ← hZP,
        Matrix.mul_assoc, hPE, ← Matrix.mul_assoc, hZe, Matrix.mul_assoc]
    have h2 := congrArg (fun M => (F.encoderMatrix z)ᴴ * M) h
    simpa only [← Matrix.mul_assoc, hEE, Matrix.one_mul] using h2
  have hLL : L * Lᴴ = 1 := Matrix.mem_unitaryGroup_iff.1 (Pauli.toMatrix_mem_unitaryGroup _)
  rw [toMatrix_pairSymp_mulVec_vecState]
  refine congrArg _ ?_
  calc Pauli.toMatrix (GenPauli.ofSymp p : Pauli ι) *
        (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) *
        (Pauli.toMatrix (GenPauli.ofSymp p : Pauli ι))ᵀ =
      Pauli.toMatrix (GenPauli.ofSymp p : Pauli ι) * F.encoderMatrix z * D *
        (Pauli.toMatrix (GenPauli.ofSymp p : Pauli ι) * F.encoderMatrix z)ᴴ := by
        rw [← conjTranspose_toMatrix_ofSymp, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = F.encoderMatrix z * (L * D) * Lᴴ * (F.encoderMatrix z)ᴴ := by
        rw [hPE, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
    _ = F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ := by
        rw [hD L hLZ]
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc L, hLL, Matrix.one_mul]

/-- For `p` in the normalizer of the code commuting with `Z̄_j`, the vector `(p, p)` of the two
blocks is a class of the code of the magic ancilla. -/
theorem pairSymp_self_mem_hat {p : Symp ι F2} (hp : p ∈ Symp.dual S.hat)
    (hpz : Symp.form (F.zbar j).toSymp p = 0) : pairSymp (p, p) ∈ (magicCode F z j).hat :=
  StabCode.mem_hat.2 ⟨_, mem_magicCode_of_mulVec F z j
    (toMatrix_pairSymp_self_mulVec_vecState F z j hp hpz fun _ hM =>
      mul_tGate_of_mul_toMatrix_Z j hM)
    (toMatrix_pairSymp_self_mulVec_vecState F z j hp hpz fun M hM => by
      rw [← Matrix.mul_assoc, hM, Matrix.mul_assoc, mul_tGate_of_mul_toMatrix_Z j hM,
        Matrix.mul_assoc]),
    GenPauli.toSymp_ofSymp _⟩

/-- For `h` a class of the code, the vector `(0, h)` of the two blocks is a class of the code of
the magic ancilla: an element of the stabilizer on block `1` fixes every encoded state. -/
theorem pairSymp_zero_mem_hat {h : Symp ι F2} (hh : h ∈ S.hat) :
    pairSymp (0, h) ∈ (magicCode F z j).hat := by
  obtain ⟨a, ha⟩ := StabCode.toSymp_mem_hat_iff.1
    (show (GenPauli.ofSymp h : Pauli ι).toSymp ∈ S.hat by rwa [GenPauli.toSymp_ofSymp])
  have hgE : Pauli.toMatrix (GenPauli.scalar a * GenPauli.ofSymp h : Pauli ι) *
      F.encoderMatrix z = F.encoderMatrix z :=
    Matrix.mulVec_injective <| funext <| fun v => by
      rw [← Matrix.mulVec_mulVec]
      exact StabCode.mem_codeSpace.1 (F.encoderMatrix_mulVec_mem_codeSpace z v) _ ha
  have h0 : (GenPauli.ofSymp (0 : Symp ι F2) : Pauli ι) = 1 := by
    ext1 <;> simp [GenPauli.ofSymp]
  have hfix : ∀ D : Matrix (Fin k → F2) (Fin k → F2) ℂ,
      Pauli.toMatrix (GenPauli.scalar a * GenPauli.ofSymp (pairSymp (0, h))) *ᵥ
        vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) =
      vecState (F.encoderMatrix z * D * (F.encoderMatrix z)ᴴ) := by
    intro D
    have hs : Complex.I ^ a.val • Pauli.toMatrix (GenPauli.ofSymp h : Pauli ι) =
        Pauli.toMatrix (GenPauli.scalar a * GenPauli.ofSymp h : Pauli ι) := by
      rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]
    rw [map_mul, ← Matrix.mulVec_mulVec, toMatrix_pairSymp_mulVec_vecState]
    simp only [h0, map_one, Matrix.transpose_one, Matrix.mul_one]
    rw [Pauli.toMatrix_scalar, Matrix.smul_mulVec, Matrix.one_mulVec, ← vecState_smul,
      ← Matrix.smul_mul, hs, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hgE]
  refine StabCode.mem_hat.2 ⟨_, mem_magicCode_of_mulVec F z j (hfix _) (hfix _), ?_⟩
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_scalar, zero_add, GenPauli.toSymp_ofSymp]

omit [DecidableEq ι] in
/-- The symplectic form of two vectors on two blocks is the sum of the forms block by block. -/
theorem form_pairSymp (a b c d : Symp ι F2) :
    Symp.form (pairSymp (a, b)) (pairSymp (c, d)) = Symp.form a c + Symp.form b d := by
  simp only [Symp.form_apply, dotProduct, pairSymp, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk,
    Symp.z_mk, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte, one_ne_zero]
  ring

omit [Fintype ι] [DecidableEq ι] in
/-- A symplectic vector on two blocks is the pair of its parts on block `0` and block `1`. -/
theorem pairSymp_block (v : Symp (Fin 2 × ι) F2) :
    pairSymp (Symp.mk (fun i => Symp.x v (0, i)) (fun i => Symp.z v (0, i)),
      Symp.mk (fun i => Symp.x v (1, i)) (fun i => Symp.z v (1, i))) = v := by
  refine Symp.ext_xz ?_ ?_ <;> funext ⟨q, i⟩ <;> fin_cases q <;> simp [pairSymp]

omit [DecidableEq ι] in
/-- The part of a symplectic vector on one block has weight at most that of the vector. -/
theorem weight_block_le (q : Fin 2) (v : Symp (Fin 2 × ι) F2) :
    Symp.weight (Symp.mk (fun i => Symp.x v (q, i)) (fun i => Symp.z v (q, i))) ≤
      Symp.weight v := by
  refine Finset.card_le_card_of_injOn (fun i => (q, i)) (fun i hi => ?_)
    (fun a _ b _ h => (Prod.mk.inj h).2)
  simp only [Finset.mem_coe, Symp.mem_support] at hi ⊢
  simpa using hi

/-- **The code of the magic ancilla has one logical qubit**: its code space is spanned by
`(I ⊗ T̄_j)|Φ̄⟩` and `(I ⊗ Z̄_j T̄_j)|Φ̄⟩`. -/
theorem codeSpace_magicCode :
    (magicCode F z j).codeSpace = Submodule.span ℂ {magicAnc F z j, magicAnc₁ F z j} := by
  set H := (magicCode F z j).hat
  set V : Submodule F2 (Symp ι F2) :=
    Symp.dual S.hat ⊓ LinearMap.ker (Symp.form (F.zbar j).toSymp)
  let φ : V × S.hat →ₗ[F2] Symp (Fin 2 × ι) F2 :=
    pairSymp ∘ₗ LinearMap.prod (V.subtype ∘ₗ LinearMap.fst _ _ _)
      (V.subtype ∘ₗ LinearMap.fst _ _ _ + S.hat.subtype ∘ₗ LinearMap.snd _ _ _)
  have hφ : Function.Injective φ := by
    intro x y hxy
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (pairSymp_injective hxy)
    have h1' : (x.1 : Symp ι F2) = y.1 := h1
    have h2' : (x.1 : Symp ι F2) + x.2 = y.1 + y.2 := h2
    rw [h1', add_right_inj] at h2'
    exact Prod.ext (Subtype.ext h1') (Subtype.ext h2')
  have hle : LinearMap.range φ ≤ H := by
    rintro _ ⟨x, rfl⟩
    have hx : φ x = pairSymp ((x.1 : Symp ι F2), (x.1 : Symp ι F2)) +
        pairSymp (0, (x.2 : Symp ι F2)) := by
      rw [← map_add, Prod.mk_add_mk, add_zero]
      rfl
    obtain ⟨hp, hpz⟩ := Submodule.mem_inf.1 x.1.property
    rw [hx]
    exact H.add_mem (pairSymp_self_mem_hat F z j hp (LinearMap.mem_ker.1 hpz))
      (pairSymp_zero_mem_hat F z j x.2.property)
  have hV : Module.finrank F2 (Symp.dual S.hat) ≤ Module.finrank F2 V + 1 := by
    have h1 := Submodule.finrank_sup_add_finrank_inf_eq (Symp.dual S.hat)
      (LinearMap.ker (Symp.form (F.zbar j).toSymp))
    have h2 := LinearMap.finrank_range_add_finrank_ker (Symp.form (F.zbar j).toSymp)
    have h3 : Module.finrank F2 (LinearMap.range (Symp.form (F.zbar j).toSymp)) ≤ 1 :=
      (Submodule.finrank_le _).trans (Module.finrank_self F2).le
    have h4 := Submodule.finrank_le
      (Symp.dual S.hat ⊔ LinearMap.ker (Symp.form (F.zbar j).toSymp))
    have h5 : Module.finrank F2 V = Module.finrank F2 ↥(Symp.dual S.hat ⊓
      LinearMap.ker (Symp.form (F.zbar j).toSymp)) := rfl
    omega
  have hS := Symp.finrank_add_finrank_dual S.hat
  have hdim : 2 * Fintype.card ι ≤ Module.finrank F2 H + 1 := by
    have h1 := LinearMap.finrank_range_of_inj hφ
    rw [Module.finrank_prod] at h1
    have h3 := Submodule.finrank_mono hle
    rw [h1] at h3
    omega
  have hrank : Module.finrank F2 H + (magicCode F z j).numLogical = 2 * Fintype.card ι := by
    have h := (magicCode F z j).rank_add_numLogical
    rwa [StabCode.rank, Fintype.card_prod, Fintype.card_fin] at h
  have hk : (magicCode F z j).numLogical ≤ 1 := by omega
  have hli : LinearIndependent ℂ ![magicAnc F z j, magicAnc₁ F z j] :=
    (LinearIndependent.pair_iff' (magicAnc_ne_zero F z j)).2 fun a ha =>
      smul_magicAnc_ne_magicAnc₁ F z j a ha
  have h2 := finrank_span_eq_card hli
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at h2
  refine (Submodule.eq_of_le_of_finrank_le ?_ ?_).symm
  · exact Submodule.span_le.2 (Set.insert_subset_iff.2 ⟨magicAnc_mem_codeSpace F z j,
      Set.singleton_subset_iff.2 (magicAnc₁_mem_codeSpace F z j)⟩)
  · rw [StabCode.finrank_codeSpace, h2]
    calc 2 ^ (magicCode F z j).numLogical ≤ 2 ^ 1 := Nat.pow_le_pow_right two_pos hk
      _ = 2 := pow_one 2

/-- The two states spanning the code of the magic ancilla are linearly independent. -/
theorem magicAnc₁_notMem_span : magicAnc₁ F z j ∉ Submodule.span ℂ {magicAnc F z j} := by
  intro h
  obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h
  exact smul_magicAnc_ne_magicAnc₁ F z j a ha

/-- **The code of the magic ancilla has one logical qubit.** -/
theorem numLogical_magicCode : (magicCode F z j).numLogical = 1 := by
  have h := (magicCode F z j).finrank_codeSpace
  rw [codeSpace_magicCode] at h
  have hli : LinearIndependent ℂ ![magicAnc F z j, magicAnc₁ F z j] :=
    (LinearIndependent.pair_iff' (magicAnc_ne_zero F z j)).2 fun a ha =>
      magicAnc₁_notMem_span F z j (Submodule.mem_span_singleton.2 ⟨a, ha⟩)
  have h2 := finrank_span_eq_card hli
  rw [Matrix.range_cons, Matrix.range_cons, Matrix.range_empty, Set.union_empty,
    Set.singleton_union, Fintype.card_fin] at h2
  rw [h2] at h
  exact Nat.pow_right_injective le_rfl (h.symm.trans (pow_one 2).symm)

/-- **The code of the magic ancilla has the distance of the code**: an operator of its normalizer
of weight less than `d` acts on each block as an element of the normalizer of the code of weight
less than `d`. -/
theorem distGE_magicCode {d : ℕ} (hd : S.DistGE d) : (magicCode F z j).DistGE d := by
  intro P hP hw
  have hv := StabCode.mem_normalizer_iff_toSymp.1 hP
  set u : Fin 2 → Symp ι F2 := fun q =>
    Symp.mk (fun i => Symp.x P.toSymp (q, i)) (fun i => Symp.z P.toSymp (q, i))
  have hv' : pairSymp (u 0, u 1) = P.toSymp := pairSymp_block _
  have hzbar : ∀ h ∈ S.hat, Symp.form (F.zbar j).toSymp h = 0 := fun h hh =>
    Symp.form_eq_zero_comm.1 (Symp.mem_dual.1
      (StabCode.mem_normalizer_iff_toSymp.1 (F.toLogicalFrame.zbar_mem j)) h hh)
  have hleft : ∀ h ∈ S.hat, pairSymp (h, 0) ∈ (magicCode F z j).hat := fun h hh => by
    have := add_mem (pairSymp_self_mem_hat F z j (S.hat_le_dual hh) (hzbar h hh))
      (pairSymp_zero_mem_hat F z j hh)
    rwa [← map_add, Prod.mk_add_mk, add_zero, ZModModule.add_self] at this
  have hmem : ∀ q, u q ∈ S.hat := by
    intro q
    have hdual : u q ∈ Symp.dual S.hat := Symp.mem_dual.2 fun h hh => by
      have h0 := Symp.mem_dual.1 hv _ (hleft h hh)
      have h1 := Symp.mem_dual.1 hv _ (pairSymp_zero_mem_hat F z j hh)
      rw [← hv', form_pairSymp] at h0 h1
      simp only [map_zero, LinearMap.zero_apply, add_zero, zero_add] at h0 h1
      fin_cases q
      exacts [h0, h1]
    have h := hd (GenPauli.ofSymp (u q))
      (StabCode.mem_normalizer_iff_toSymp.2 (by rwa [GenPauli.toSymp_ofSymp]))
      (by
        rw [GenPauli.weight_def, GenPauli.toSymp_ofSymp]
        exact (weight_block_le q _).trans_lt hw)
    rwa [GenPauli.toSymp_ofSymp] at h
  have hsplit : pairSymp (u 0, u 1) = pairSymp (u 0, 0) + pairSymp (0, u 1) := by
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  rw [← hv', hsplit]
  exact add_mem (hleft _ (hmem 0)) (pairSymp_zero_mem_hat F z j (hmem 1))

open Classical in
/-- **The sign of the magic ancilla under the measured operator**: `0` if `⨂ magicW` fixes
`(I ⊗ T̄_j)|Φ̄⟩` and `1` otherwise (it then negates it, `piKron_magicW_mulVec_magicAnc`). It
depends only on the signs of `X̄_j` and of its transpose as products of one-qubit operators. -/
noncomputable def magicSign (W : ι → Matrix F2 F2 ℂ) : F2 :=
  if Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j = magicAnc F z j then 0 else 1

variable {F z j}

omit [Fintype ι] [DecidableEq ι] in
/-- Vectorization commutes with negation. -/
theorem vecState_neg (A : Matrix (ι → F2) (ι → F2) ℂ) : vecState (-A) = -vecState A :=
  rfl

/-- The logical operator `T_j X_j T_j†` undoes `X_j` on `T_j`: `(T X T†) T X = T`. -/
theorem tConjX_mul_tGate_mul_X :
    tConjX j * Clifford.tGate j * Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) =
      Clifford.tGate j := by
  have hT : (Clifford.tGate j)ᴴ * Clifford.tGate j = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Clifford.tGate_mem_unitaryGroup j)
  have hX := Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_X (ι := Fin k) j)
  rw [tConjX, Matrix.mul_assoc _ (Clifford.tGate j)ᴴ, hT, Matrix.mul_one, Matrix.mul_assoc, hX,
    Matrix.mul_one]

/-- The logical operator `T_j X_j T_j†` anticommutes with `Z_j` in the form
`(T X T†) Z T X = - Z T`. -/
theorem tConjX_mul_Z_mul_tGate_mul_X :
    tConjX j * (Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) * Clifford.tGate j) *
        Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) =
      -(Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) * Clifford.tGate j) := by
  have hT : (Clifford.tGate j)ᴴ * Clifford.tGate j = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 (Clifford.tGate_mem_unitaryGroup j)
  have hX := Pauli.toMatrix_mul_self_of_isHermitian (Pauli.isHermitian_X (ι := Fin k) j)
  have hZH : (Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)))ᴴ = Pauli.toMatrix (Pauli.Z j) :=
    (Pauli.isHermitian_toMatrix_iff.2 (Pauli.isHermitian_Z j)).eq
  have hTZ : (Clifford.tGate j)ᴴ * Pauli.toMatrix (Pauli.Z j : Pauli (Fin k)) =
      Pauli.toMatrix (Pauli.Z j) * (Clifford.tGate j)ᴴ := by
    have h := congrArg Matrix.conjTranspose (Clifford.tGate_mul_toMatrix_Z j)
    rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hZH, eq_comm] at h
  have hXZ : Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * Pauli.toMatrix (Pauli.Z j) =
      -(Pauli.toMatrix (Pauli.Z j) * Pauli.toMatrix (Pauli.X j)) := by
    rw [← map_mul, ← map_mul, Pauli.X_mul_Z, Pauli.toMatrix_neg]
  rw [tConjX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Clifford.tGate j)ᴴ, hTZ, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Clifford.tGate j)ᴴ, hT, Matrix.one_mul, ← Matrix.mul_assoc _ _
      (Pauli.toMatrix (Pauli.X j)), hXZ, Matrix.neg_mul, Matrix.mul_assoc, hX, Matrix.mul_one,
    Matrix.mul_neg, (Clifford.tGate_mul_toMatrix_Z j)]

/-- **The measured operator on vectorized encoded operators**: if `⨂ W` implements
`T_j X_j T_j†`, then `⨂ magicW` maps the vectorized `enc C enc†` to `ε` times the vectorized
`enc (T X T†) C X enc†`, with one sign `ε = ± 1` for every `C`. -/
theorem exists_piKron_magicW_mulVec_vecState {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) :
    ∃ ε : ℂ, ε * ε = 1 ∧ ∀ C : Matrix (Fin k → F2) (Fin k → F2) ℂ,
      Matrix.piKron (magicW F W j) *ᵥ vecState (F.encoderMatrix z * C * (F.encoderMatrix z)ᴴ) =
        ε • vecState (F.encoderMatrix z *
          (tConjX j * C * Pauli.toMatrix (Pauli.X j : Pauli (Fin k))) *
            (F.encoderMatrix z)ᴴ) := by
  obtain ⟨g, hg⟩ := exists_toMatrix_eq_sgn_smul_piKron (F.toLogicalFrame.isHermitian_xbar j)
  obtain ⟨c, hc⟩ := exists_transpose_toMatrix_ofSymp (F.xbar j).toSymp
  have hX : Matrix.piKron (xWj F j) = Pauli.toMatrix (Pauli.herm (F.xbar j).toSymp) :=
    piKron_siteHerm _
  have hTr : (Matrix.piKron (xWj F j))ᵀ = c • Matrix.piKron (xWj F j) := by
    rw [hX, Pauli.toMatrix_herm, Matrix.transpose_smul, hc, smul_comm]
  have hsq : Matrix.piKron (xWj F j) * Matrix.piKron (xWj F j) = 1 := by
    rw [Matrix.piKron_mul]
    simp only [xWj, siteHerm_mul_self]
    exact Matrix.piKron_one
  have hc2 : c * c = 1 := by
    have h := congrArg Matrix.transpose hsq
    rw [Matrix.transpose_mul, hTr, Matrix.smul_mul, Matrix.mul_smul, hsq, smul_smul,
      Matrix.transpose_one] at h
    simpa using congrFun₂ h 0 0
  have hXbar : Matrix.piKron (xWj F j) = sgn g • Pauli.toMatrix (F.xbar j) := by
    rw [hg, smul_smul, sgn_mul_self, one_smul]
    rfl
  have hXe : Pauli.toMatrix (F.xbar j) * F.encoderMatrix z =
      F.encoderMatrix z * Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) := by
    have h := F.toLogicalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.X j)
    rwa [StabCode.LogicalFrame.toHom_X] at h
  have hH : (Pauli.toMatrix (F.xbar j))ᴴ = Pauli.toMatrix (F.xbar j) :=
    (Pauli.isHermitian_toMatrix_iff.2 (F.toLogicalFrame.isHermitian_xbar j)).eq
  have hXH : (Pauli.toMatrix (Pauli.X j : Pauli (Fin k)))ᴴ = Pauli.toMatrix (Pauli.X j) :=
    (Pauli.isHermitian_toMatrix_iff.2 (Pauli.isHermitian_X j)).eq
  have key : (F.encoderMatrix z)ᴴ * (Matrix.piKron (xWj F j))ᵀ =
      (c * sgn g) • (Pauli.toMatrix (Pauli.X j : Pauli (Fin k)) * (F.encoderMatrix z)ᴴ) := by
    rw [hTr, hXbar, smul_smul, Matrix.mul_smul, ← hH, ← Matrix.conjTranspose_mul, hXe,
      Matrix.conjTranspose_mul, hXH]
  refine ⟨c * sgn g, by rw [mul_mul_mul_comm, hc2, sgn_mul_self, one_mul], fun C => ?_⟩
  rw [show magicW F W j = fun p => if p.1 = 0 then xWj F j p.2 else W p.2 from rfl,
    piKron_blocks_mulVec_vecState (xWj F j) W, ← vecState_smul]
  congr 1
  calc Matrix.piKron W * (F.encoderMatrix z * C * (F.encoderMatrix z)ᴴ) *
        (Matrix.piKron (xWj F j))ᵀ =
      Matrix.piKron W * F.encoderMatrix z * C *
        ((F.encoderMatrix z)ᴴ * (Matrix.piKron (xWj F j))ᵀ) := by
        simp only [Matrix.mul_assoc]
    _ = _ := by
        rw [hWU, key]
        simp only [Matrix.mul_smul, Matrix.mul_assoc]

/-- The sign `magicSign` is the eigenvalue `ε = ± 1` of the magic ancilla. -/
theorem sgn_magicSign_eq {W : ι → Matrix F2 F2 ℂ} {ε : ℂ} (hε : ε * ε = 1)
    (h0 : Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j = ε • magicAnc F z j) :
    sgn (magicSign F z j W) = ε := by
  unfold magicSign
  split_ifs with h
  · rw [h0] at h
    rw [sgn_zero, smul_left_injective ℂ (magicAnc_ne_zero F z j)
      (h.trans (one_smul ℂ _).symm)]
  · rcases mul_self_eq_one_iff.1 hε with h1 | h1
    · exact absurd (by rw [h0, h1, one_smul]) h
    · rw [sgn_one, h1]

/-- **The magic ancilla is an eigenvector of the measured operator.** If `⨂ W` implements the
logical `T_j X_j T_j†`, the product of the factors of `X̄_j` on the first block and `W` on the
second maps `(I ⊗ T̄_j)|Φ̄⟩` to itself up to the sign `magicSign`: on the vectorized operator it
is `M ↦ ± W̄ M X̄_j`, and `(T X T†) T X = T`. -/
theorem piKron_magicW_mulVec_magicAnc {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) :
    Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j =
      sgn (magicSign F z j W) • magicAnc F z j := by
  obtain ⟨ε, hε, hC⟩ := exists_piKron_magicW_mulVec_vecState hWU
  have h0 : Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j = ε • magicAnc F z j := by
    rw [magicAnc_eq, hC, tConjX_mul_tGate_mul_X]
  rw [sgn_magicSign_eq hε h0, h0]

/-- **The second state is an eigenvector of the measured operator with the opposite sign**:
`(T X T†) Z T X = - Z T`. -/
theorem piKron_magicW_mulVec_magicAnc₁ {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) :
    Matrix.piKron (magicW F W j) *ᵥ magicAnc₁ F z j =
      -(sgn (magicSign F z j W) • magicAnc₁ F z j) := by
  obtain ⟨ε, hε, hC⟩ := exists_piKron_magicW_mulVec_vecState hWU
  have h0 : Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j = ε • magicAnc F z j := by
    rw [magicAnc_eq, hC, tConjX_mul_tGate_mul_X]
  obtain ⟨f, hf⟩ := exists_magicAnc₁_eq F z j
  rw [sgn_magicSign_eq hε h0, hf, Matrix.mulVec_smul, hC, tConjX_mul_Z_mul_tGate_mul_X,
    Matrix.mul_neg, Matrix.neg_mul, vecState_neg, smul_neg, smul_neg, smul_comm]

end MagicPrep

end StabProtocol.Multi
