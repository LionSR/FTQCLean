/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Ancilla.PreparedProtocol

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

-- SKEL unit=g13.magic_code size=L route=classes (p, h + p), p in N(S) orthogonal to z̄_j
/-- **The code of the magic ancilla has one logical qubit**: its code space is spanned by
`(I ⊗ T̄_j)|Φ̄⟩` and `(I ⊗ Z̄_j T̄_j)|Φ̄⟩`. -/
theorem codeSpace_magicCode :
    (magicCode F z j).codeSpace = Submodule.span ℂ {magicAnc F z j, magicAnc₁ F z j} := by
  sorry

-- SKEL unit=g13.magic_code size=S route=vecState_injective; Z_j is not a scalar
/-- The two states spanning the code of the magic ancilla are linearly independent. -/
theorem magicAnc₁_notMem_span : magicAnc₁ F z j ∉ Submodule.span ℂ {magicAnc F z j} := by
  sorry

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

-- SKEL unit=g13.magic_code size=M route=hat contains S.hat on each block; split P
/-- **The code of the magic ancilla has the distance of the code**: an operator of its normalizer
of weight less than `d` acts on each block as an element of the normalizer of the code of weight
less than `d`. -/
theorem distGE_magicCode {d : ℕ} (hd : S.DistGE d) : (magicCode F z j).DistGE d := by
  sorry

open Classical in
/-- **The sign of the magic ancilla under the measured operator**: `0` if `⨂ magicW` fixes
`(I ⊗ T̄_j)|Φ̄⟩` and `1` otherwise (it then negates it, `piKron_magicW_mulVec_magicAnc`). It
depends only on the signs of `X̄_j` and of its transpose as products of one-qubit operators. -/
noncomputable def magicSign (W : ι → Matrix F2 F2 ℂ) : F2 :=
  if Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j = magicAnc F z j then 0 else 1

variable {F z j}

-- SKEL unit=g13.magic_code size=M route=(A ⊗ B) vec M = vec (B M Aᵀ), X̄ᵀ = ± X̄
/-- **The magic ancilla is an eigenvector of the measured operator.** If `⨂ W` implements the
logical `T_j X_j T_j†`, the product of the factors of `X̄_j` on the first block and `W` on the
second maps `(I ⊗ T̄_j)|Φ̄⟩` to itself up to the sign `magicSign`: on the vectorized operator it
is `M ↦ ± W̄ M X̄_j`, and `(T X T†) T X = T`. -/
theorem piKron_magicW_mulVec_magicAnc {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) :
    Matrix.piKron (magicW F W j) *ᵥ magicAnc F z j =
      sgn (magicSign F z j W) • magicAnc F z j := by
  sorry

-- SKEL unit=g13.magic_code size=S route=I ⊗ Z̄_j anticommutes with the measured operator
/-- **The second state is an eigenvector of the measured operator with the opposite sign**:
`(T X T†) Z T X = - Z T`. -/
theorem piKron_magicW_mulVec_magicAnc₁ {W : ι → Matrix F2 F2 ℂ}
    (hWU : Matrix.piKron W * F.encoderMatrix z = F.encoderMatrix z * tConjX j) :
    Matrix.piKron (magicW F W j) *ᵥ magicAnc₁ F z j =
      -(sgn (magicSign F z j W) • magicAnc₁ F z j) := by
  sorry

end MagicPrep

end StabProtocol.Multi
