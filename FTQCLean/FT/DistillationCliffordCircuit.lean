/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Encoder
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Clifford.LogicalEncoder
import FTQCLean.FT.MagicStateUniversality
import FTQCLean.FT.MagicStateUniversalityT

/-!
# Gate-level post-selected Clifford circuits for Bravyi–Kitaev distillation

Bravyi–Kitaev (quant-ph/0403025v2, Theorems 1 and 2, §§IV and VI) distill magic states by
recursively applying the five-to-one (`T`-type) or fifteen-to-one (`H`-type) protocol on `5^r` or
`15^r` noisy copies of a one-qubit state `ρ`. `FTQCLean.FT.RecursiveDistillation` composes these
rounds as linear maps on `ρ^{⊗ k^r}`, and `MagicStateUniversality` / `MagicStateUniversalityT`
prove universality from the resulting distilled states.

This file discharges the remaining packaging restriction recorded in
`docs/paper-gaps/bk05_thresholds_assembly.tex` (Item 1) by compiling every `r`-level distillation
protocol into an explicit **gate-level adaptive post-selected Clifford circuit**
(`DistillationCircuit.PostSelClifford`), built solely from:

* elementary Clifford gates `CliffordGate` (`H`, `S`, `CNOT`, `CZ`, Pauli),
* fresh `|0⟩` ancilla preparation (`prepZero`),
* computational-basis `Z` measurement with post-selection on `|0⟩` (`postSelZero`),
* computational-basis `Z` measurement with adaptive classical branching (`measBranch`),
* uniform classical randomness (`rand`), qubit relabelling (`reindex`), and sequential composition
  (`seq`).

No black-box tensor-power primitive is assumed: parallel execution on `k` disjoint blocks is
compiled sequentially by structural recursion (`liftLeft`, `iterTensor`, `tensorCircuit`).

## Main results

* `DistillationCircuit.exists_cliffordCircuit_eq_smul`: every Clifford unitary equals a unit scalar
  multiple of the matrix of a `CliffordCircuit` (`H`, `S`, `CNOT` gates).
* `DistillationCircuit.exists_cliffordCircuit_encoder_one`: every 1-logical-qubit stabilizer code
  isometry intertwining logical `X` and `Z` factors (up to a unit phase) as a `CliffordCircuit`
  applied to `|0…0⟩ ⊗ |ψ⟩`, and its adjoint as a `CliffordCircuit` followed by `Z`-basis
  post-selection on `|0…0⟩`.
* `DistillationCircuit.circuitRoundT`, `DistillationCircuit.eval_circuitRoundT`: gate-level
  Clifford circuit for one round of the 5-to-1 protocol (`roundT`).
* `DistillationCircuit.circuitRoundH`, `DistillationCircuit.eval_circuitRoundH`: gate-level
  Clifford circuit for one round of the 15-to-1 protocol (`roundH`).
* `DistillationCircuit.circuitProtocolT`, `DistillationCircuit.circuitProtocolH`: `r`-level
  gate-level Clifford circuits on `5^r` (`Fin r → Fin 5`) and `15^r` (`Fin r → Q15`) qubits.
* `DistillationCircuit.bk_theorem1_cliffordCircuit`,
  `DistillationCircuit.bk_theorem1_cliffordCircuit_universal`: Bravyi–Kitaev Theorem 1 with an
  explicit gate-level post-selected Clifford circuit on `5^r` qubits.
* `DistillationCircuit.bk_theorem2_cliffordCircuit`,
  `DistillationCircuit.bk_theorem2_cliffordCircuit_universal`: Bravyi–Kitaev Theorem 2 with an
  explicit gate-level post-selected Clifford circuit on `15^r` qubits.
-/

open Matrix Filter Topology Finset

namespace DistillationCircuit

/-! ### Part 1: Clifford unitaries and stabilizer encoders as gate circuits -/

section CliffordToCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every Clifford unitary `U : Clifford ι` equals a unit scalar multiple of the matrix of a
`CliffordCircuit ι` (Gottesman, Theorem 6.8). -/
theorem exists_cliffordCircuit_eq_smul (U : Clifford ι) :
    ∃ (C : CliffordCircuit ι) (c : ℂ), star c * c = 1 ∧
      C.toMatrix = c • ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) := by
  obtain ⟨C, hC⟩ := CliffordCircuit.exists_toPauliAut_eq (Clifford.conjAut U)
  have hmem := Clifford.exists_conjAut_eq_of_forall_mul_eq C.toMatrix_mem_unitaryGroup C.toPauliAut
    fun P => by rw [CliffordCircuit.toPauliAut_apply]; exact C.toMatrix_mul_toMatrix P
  let UC : Clifford ι := ⟨⟨C.toMatrix, C.toMatrix_mem_unitaryGroup⟩, hmem.1⟩
  have hker : UC * U⁻¹ ∈ (Clifford.conjAut (ι := ι)).ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hmem.2, hC, mul_inv_cancel]
  obtain ⟨c, hc⟩ := Clifford.mem_ker_conjAut.1 hker
  have hCEq : C.toMatrix =
      c • ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) := by
    have hmul : ((UC * U⁻¹ : Clifford ι) : Matrix (ι → F2) (ι → F2) ℂ) *
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = C.toMatrix := by
      have h1 : (UC * U⁻¹ : Clifford ι) * U = UC := inv_mul_cancel_right UC U
      exact congrArg (fun V : Clifford ι =>
        ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)) h1
    rw [← hmul, hc, Matrix.smul_mul, Matrix.one_mul]
  have hc_unit : star c * c = 1 := by
    have h1 : C.toMatrixᴴ * C.toMatrix = 1 :=
      Unitary.star_mul_self_of_mem C.toMatrix_mem_unitaryGroup
    have h2 : ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)ᴴ *
        ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) = 1 :=
      Unitary.star_mul_self_of_mem U.val.property
    rw [hCEq, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, h2, smul_smul] at h1
    have h0 := congrFun (congrFun h1 0) 0
    simpa [Matrix.one_apply] using h0
  exact ⟨C, c, hc_unit, hCEq⟩

/-- Conjugation by a scalar multiple of unit norm equals conjugation by the matrix itself. -/
theorem smul_conj_eq {α β : Type*} [Fintype α] {c : ℂ} (hc : star c * c = 1)
    (A : Matrix β α ℂ) (ρ : Matrix α α ℂ) :
    (c • A) * ρ * (c • A)ᴴ = A * ρ * Aᴴ := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
    hc, one_smul]

/-- Any `2 × 2` matrix on `Fin 1 → F2` commuting with both `X 0` and `Z 0` is scalar. -/
private theorem eq_smul_one_of_comm_XZ {W : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    (hX : W * Pauli.toMatrix (Pauli.X (0 : Fin 1)) = Pauli.toMatrix (Pauli.X (0 : Fin 1)) * W)
    (hZ : W * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) = Pauli.toMatrix (Pauli.Z (0 : Fin 1)) * W) :
    ∃ c : ℂ, W = c • 1 := by
  let z0 : Fin 1 → F2 := fun _ => 0
  let z1 : Fin 1 → F2 := fun _ => 1
  have hall : ∀ v : Fin 1 → F2, v = z0 ∨ v = z1 := fun v => by
    rcases F2.eq_zero_or_eq_one (v 0) with h | h
    · left; funext i; rw [Subsingleton.elim i 0, h]
    · right; funext i; rw [Subsingleton.elim i 0, h]
  have hne : z0 ≠ z1 := fun h => zero_ne_one (congrFun h 0)
  have hZ01 : W z0 z1 = 0 := by
    have h := congrFun (congrFun hZ z0) z1
    simp only [Matrix.mul_apply, Pauli.toMatrix_Z_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have h0 : (z0 0).val = 0 := rfl
    have h1 : (z1 0).val = 1 := rfl
    rw [h0, h1] at h
    norm_num at h
    exact CharZero.eq_neg_self_iff.mp h.symm
  have hZ10 : W z1 z0 = 0 := by
    have h := congrFun (congrFun hZ z1) z0
    simp only [Matrix.mul_apply, Pauli.toMatrix_Z_apply, mul_ite, mul_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at h
    have h0 : (z0 0).val = 0 := rfl
    have h1 : (z1 0).val = 1 := rfl
    rw [h0, h1] at h
    norm_num at h
    exact CharZero.eq_neg_self_iff.mp h
  have hadd0 : z0 + Pi.single (0 : Fin 1) (1 : F2) = z1 := by
    funext i; rw [Subsingleton.elim i 0]; simp [z0, z1]
  have hadd1 : z1 + Pi.single (0 : Fin 1) (1 : F2) = z0 := by
    funext i; rw [Subsingleton.elim i 0]
    change (1 : F2) + 1 = 0; decide
  have hXdiag : W z0 z0 = W z1 z1 := by
    have h := congrFun (congrFun hX z0) z1
    simp only [Matrix.mul_apply, Pauli.toMatrix_X_apply, mul_ite, mul_one, mul_zero,
      ite_mul, one_mul, zero_mul] at h
    have hL : ∑ x : Fin 1 → F2, (if x = z1 + Pi.single 0 1 then W z0 x else 0) = W z0 z0 := by
      rw [hadd1, Finset.sum_ite_eq']; simp
    have hR : ∑ x : Fin 1 → F2, (if z0 = x + Pi.single 0 1 then W x z1 else 0) = W z1 z1 := by
      have hiff : ∀ x : Fin 1 → F2, z0 = x + Pi.single 0 1 ↔ x = z1 := fun x => by
        constructor
        · intro hx
          calc x = (x + Pi.single 0 1) + Pi.single 0 1 := by
                funext i; rw [Subsingleton.elim i 0]
                change x 0 = x 0 + 1 + 1
                rcases F2.eq_zero_or_eq_one (x 0) with h0 | h0 <;> rw [h0] <;> decide
            _ = z0 + Pi.single 0 1 := by rw [← hx]
            _ = z1 := hadd0
        · rintro rfl; exact hadd1.symm
      simp_rw [hiff, Finset.sum_ite_eq']; simp
    rw [hL, hR] at h
    exact h
  refine ⟨W z0 z0, ?_⟩
  ext s t
  rcases hall s with rfl | rfl <;> rcases hall t with rfl | rfl
  · simp
  · simp [hne, hZ01]
  · simp [hne.symm, hZ10]
  · simp [hXdiag]

/-- **Every 1-logical-qubit stabilizer encoder and decoder is realized by a gate-level
`CliffordCircuit`.** Given a stabilizer code `S` with `S.numLogical = 1`, Hermitian logical
operators `Lx, Lz ∈ S.normalizer` with `Symp.form Lx.toSymp Lz.toSymp = 1`, and an isometry
`E : Matrix (ι → F2) (Fin 1 → F2) ℂ` onto `S.codeSpace` intertwining `X 0, Z 0` with `Lx, Lz`,
there exist a qubit splitting `e : Fin S.rank ⊕ Fin 1 ≃ ι`, gate-level Clifford circuits
`C_enc, C_dec : CliffordCircuit ι`, and unit scalars `c₁, c₂` such that
`E = c₁ • (C_enc.toMatrix * Clifford.ancillaEmbed e)` and
`Eᴴ = c₂ • ((Clifford.ancillaEmbed e)ᴴ * C_dec.toMatrix)`. -/
theorem exists_cliffordCircuit_encoder_one (S : StabCode ι) (hlog : S.numLogical = 1)
    {Lx Lz : Pauli ι} (hLxH : Lx.IsHermitian) (hLzH : Lz.IsHermitian)
    (hLxN : Lx ∈ S.normalizer) (hLzN : Lz ∈ S.normalizer)
    (hanti : Symp.form Lx.toSymp Lz.toSymp = 1)
    {E : Matrix (ι → F2) (Fin 1 → F2) ℂ}
    (hiso : Eᴴ * E = 1)
    (hrange : LinearMap.range E.mulVecLin = S.codeSpace)
    (hEX : E * Pauli.toMatrix (Pauli.X (0 : Fin 1)) = Pauli.toMatrix Lx * E)
    (hEZ : E * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) = Pauli.toMatrix Lz * E) :
    ∃ (e : Fin S.rank ⊕ Fin 1 ≃ ι) (C_enc C_dec : CliffordCircuit ι) (c₁ c₂ : ℂ),
      star c₁ * c₁ = 1 ∧ star c₂ * c₂ = 1 ∧
      E = c₁ • (C_enc.toMatrix * Clifford.ancillaEmbed e) ∧
      Eᴴ = c₂ • ((Clifford.ancillaEmbed e)ᴴ * C_dec.toMatrix) := by
  obtain ⟨g, hg⟩ := S.exists_isBasis
  let F : StabFrame ι (Fin S.rank) (Fin 1) := ⟨g, fun _ => Lx, fun _ => Lz⟩
  have hF_stab : F.stabilizer = S.toSubgroup := hg.isGeneratedBy
  have hF_valid : F.IsValid :=
    { isHermitian_gen := fun i => S.isHermitian (hg.isGeneratedBy.mem i)
      isHermitian_logX := fun _ => hLxH
      isHermitian_logZ := fun _ => hLzH
      commute_gen_gen := fun i i' => S.commute (hg.isGeneratedBy.mem i) (hg.isGeneratedBy.mem i')
      commute_gen_logX := fun i _ =>
        Subgroup.mem_centralizer_iff.1 hLxN (g i) (hg.isGeneratedBy.mem i)
      commute_gen_logZ := fun i _ =>
        Subgroup.mem_centralizer_iff.1 hLzN (g i) (hg.isGeneratedBy.mem i)
      isSymplecticFamily_log :=
        ⟨fun _ _ => Symp.form_self Lx.toSymp,
         fun _ _ => Symp.form_self Lz.toSymp,
         fun _ => by
           have hsub : ∀ a b : F2, a - b = b - a := by decide
           rw [← hanti]
           simp only [Symp.form_apply, dotProduct_comm]
           exact hsub _ _,
         fun i j h => absurd (Subsingleton.elim i j) h⟩
      linearIndependent_gen := hg.isIndependent }
  have hcard : Fintype.card (Fin S.rank ⊕ Fin 1) = Fintype.card ι := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    have h := S.rank_add_numLogical
    omega
  let e : Fin S.rank ⊕ Fin 1 ≃ ι := Fintype.equivOfCardEq hcard
  obtain ⟨U, E', hE'_eq, hE'X, hE'Z⟩ := hF_valid.exists_encoder e
  have hE'_range : LinearMap.range E'.toMatrix.mulVecLin = S.codeSpace :=
    E'.range_eq.trans (congrArg (fun T : Subgroup (Pauli ι) =>
      Pauli.fixedSpace (T : Set (Pauli ι))) hF_stab)
  -- Show `E' * E'ᴴ * E = E` since every column of `E` lies in `S.codeSpace = range E'`.
  have hprojE : E'.toMatrix * E'.toMatrixᴴ * E = E := by
    ext s b
    have hmem : E *ᵥ Pi.single b 1 ∈ LinearMap.range E'.toMatrix.mulVecLin := by
      rw [hE'_range, ← hrange]
      exact ⟨Pi.single b 1, rfl⟩
    obtain ⟨w, hw⟩ := hmem
    simp only [Matrix.mulVecLin_apply] at hw
    have hvec : (E'.toMatrix * E'.toMatrixᴴ * E) *ᵥ Pi.single b 1 = E *ᵥ Pi.single b 1 := by
      calc (E'.toMatrix * E'.toMatrixᴴ * E) *ᵥ Pi.single b 1
          = (E'.toMatrix * E'.toMatrixᴴ) *ᵥ (E *ᵥ Pi.single b 1) :=
              (Matrix.mulVec_mulVec ..).symm
        _ = (E'.toMatrix * E'.toMatrixᴴ) *ᵥ (E'.toMatrix *ᵥ w) := by rw [← hw]
        _ = E'.toMatrix *ᵥ ((E'.toMatrixᴴ * E'.toMatrix) *ᵥ w) := by
              rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
        _ = E'.toMatrix *ᵥ w := by rw [E'.isometry, Matrix.one_mulVec]
        _ = E *ᵥ Pi.single b 1 := hw
    simpa [Matrix.mulVec_single, Matrix.col_apply] using congrFun hvec s
  let W : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ := E'.toMatrixᴴ * E
  have hEW : E = E'.toMatrix * W := by
    dsimp only [W]; rw [← Matrix.mul_assoc, hprojE]
  have hWX : W * Pauli.toMatrix (Pauli.X (0 : Fin 1)) =
      Pauli.toMatrix (Pauli.X (0 : Fin 1)) * W := by
    have h1 : E'.toMatrix * (W * Pauli.toMatrix (Pauli.X (0 : Fin 1))) =
        E'.toMatrix * (Pauli.toMatrix (Pauli.X (0 : Fin 1)) * W) := by
      calc E'.toMatrix * (W * Pauli.toMatrix (Pauli.X (0 : Fin 1)))
          = E * Pauli.toMatrix (Pauli.X (0 : Fin 1)) := by rw [← Matrix.mul_assoc, ← hEW]
        _ = Pauli.toMatrix Lx * E := hEX
        _ = Pauli.toMatrix Lx * (E'.toMatrix * W) := by rw [hEW]
        _ = (Pauli.toMatrix Lx * E'.toMatrix) * W := by rw [Matrix.mul_assoc]
        _ = (E'.toMatrix * Pauli.toMatrix (Pauli.X (0 : Fin 1))) * W := by rw [hE'X 0]
        _ = E'.toMatrix * (Pauli.toMatrix (Pauli.X (0 : Fin 1)) * W) := by rw [Matrix.mul_assoc]
    have h2 := congrArg (E'.toMatrixᴴ * ·) h1
    simpa only [← Matrix.mul_assoc, E'.isometry, Matrix.one_mul] using h2
  have hWZ : W * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) =
      Pauli.toMatrix (Pauli.Z (0 : Fin 1)) * W := by
    have h1 : E'.toMatrix * (W * Pauli.toMatrix (Pauli.Z (0 : Fin 1))) =
        E'.toMatrix * (Pauli.toMatrix (Pauli.Z (0 : Fin 1)) * W) := by
      calc E'.toMatrix * (W * Pauli.toMatrix (Pauli.Z (0 : Fin 1)))
          = E * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) := by rw [← Matrix.mul_assoc, ← hEW]
        _ = Pauli.toMatrix Lz * E := hEZ
        _ = Pauli.toMatrix Lz * (E'.toMatrix * W) := by rw [hEW]
        _ = (Pauli.toMatrix Lz * E'.toMatrix) * W := by rw [Matrix.mul_assoc]
        _ = (E'.toMatrix * Pauli.toMatrix (Pauli.Z (0 : Fin 1))) * W := by rw [hE'Z 0]
        _ = E'.toMatrix * (Pauli.toMatrix (Pauli.Z (0 : Fin 1)) * W) := by rw [Matrix.mul_assoc]
    have h2 := congrArg (E'.toMatrixᴴ * ·) h1
    simpa only [← Matrix.mul_assoc, E'.isometry, Matrix.one_mul] using h2
  obtain ⟨c0, hW⟩ := eq_smul_one_of_comm_XZ hWX hWZ
  have hc0_unit : star c0 * c0 = 1 := by
    have hWhW : Wᴴ * W = 1 := by
      dsimp only [W]
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc,
        ← Matrix.mul_assoc E'.toMatrix, hprojE, hiso]
    rw [hW, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, smul_smul] at hWhW
    simpa using congrFun (congrFun hWhW 0) 0
  obtain ⟨C_enc, ca, hca, hC_enc⟩ := exists_cliffordCircuit_eq_smul U
  obtain ⟨C_dec, cb, hcb, hC_dec⟩ := exists_cliffordCircuit_eq_smul U⁻¹
  have hUinv_val : (((U⁻¹ : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) =
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := rfl
  rw [hUinv_val] at hC_dec
  refine ⟨e, C_enc, C_dec, c0 * star ca, star c0 * star cb, ?_, ?_, ?_, ?_⟩
  · calc star (c0 * star ca) * (c0 * star ca)
        = (star c0 * c0) * (star ca * ca) := by rw [star_mul, star_star]; ring
      _ = 1 := by rw [hc0_unit, hca, mul_one]
  · calc star (star c0 * star cb) * (star c0 * star cb)
        = (star c0 * c0) * (star cb * cb) := by rw [star_mul, star_star, star_star]; ring
      _ = 1 := by rw [hc0_unit, hcb, mul_one]
  · rw [hEW, hW, Matrix.mul_smul, Matrix.mul_one, hE'_eq, hC_enc, Matrix.smul_mul, smul_smul]
    congr 1
    calc c0 = c0 * (star ca * ca) := by rw [hca, mul_one]
      _ = c0 * star ca * ca := by ring
  · rw [hEW, hW, Matrix.mul_smul, Matrix.mul_one, hE'_eq, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_mul, hC_dec, Matrix.mul_smul, smul_smul]
    congr 1
    calc star c0 = star c0 * (star cb * cb) := by rw [hcb, mul_one]
      _ = star c0 * star cb * cb := by ring

end CliffordToCircuit

/-! ### Part 2: Gate-level adaptive post-selected Clifford circuits -/

/-- Qubit relabelling matrix along an equivalence `e : α ≃ β`: `|t⟩ ↦ |t ∘ e⁻¹⟩`. -/
def reindexMat {α β : Type*} [Fintype β] (e : α ≃ β) :
    Matrix (β → F2) (α → F2) ℂ :=
  Matrix.of fun s t => if s = t ∘ e.symm then 1 else 0

/-- Computational-basis `Z`-measurement Kraus operator `⟨b|_ρ ⊗ I_γ` for outcome `b : ρ → F2`
on the qubits `ρ` of `e : ρ ⊕ γ ≃ α`. -/
def measKraus {ρ γ α : Type*} [Fintype α] (e : ρ ⊕ γ ≃ α) (b : ρ → F2) :
    Matrix (γ → F2) (α → F2) ℂ :=
  Matrix.of fun t s => if s = Sum.elim b t ∘ e.symm then 1 else 0

theorem measKraus_zero_eq_conjTranspose_ancillaEmbed {ρ γ α : Type*} [Fintype α]
    (e : ρ ⊕ γ ≃ α) :
    measKraus e 0 = (Clifford.ancillaEmbed e)ᴴ := by
  ext t s
  simp only [measKraus, Clifford.ancillaEmbed, Matrix.conjTranspose_apply, Matrix.of_apply]
  split_ifs <;> simp

/-- **Gate-level adaptive Clifford circuits with `|0⟩`-ancilla preparation, computational-basis
`Z`-measurements, post-selection on `|0⟩`, and uniform classical randomness.** -/
inductive PostSelClifford : Type → Type → Type 1 where
  | id {α : Type} : PostSelClifford α α
  | gate {α : Type} (g : CliffordGate α) : PostSelClifford α α
  | reindex {α β : Type} (e : α ≃ β) : PostSelClifford α β
  | prepZero {ρ α β : Type} [Fintype ρ] [DecidableEq ρ] (e : ρ ⊕ α ≃ β) : PostSelClifford α β
  | postSelZero {ρ α β : Type} [Fintype ρ] [DecidableEq ρ] (e : ρ ⊕ β ≃ α) : PostSelClifford α β
  | measBranch {ρ γ α β : Type} [Fintype ρ] [DecidableEq ρ] [Fintype γ] [DecidableEq γ]
      (e : ρ ⊕ γ ≃ α) (cont : (ρ → F2) → PostSelClifford γ β) : PostSelClifford α β
  | rand {J α β : Type} [Fintype J] [Nonempty J] (branch : J → PostSelClifford α β) :
      PostSelClifford α β
  | seq {α γ β : Type} [Fintype γ] [DecidableEq γ]
      (p : PostSelClifford α γ) (q : PostSelClifford γ β) : PostSelClifford α β

namespace PostSelClifford

/-- Conjugation by a Kraus matrix `K : Matrix (β → F2) (α → F2) ℂ` as a linear map. -/
def conjLin {α β : Type} [Fintype α] [DecidableEq α] (K : Matrix (β → F2) (α → F2) ℂ) :
    Matrix (α → F2) (α → F2) ℂ →ₗ[ℂ] Matrix (β → F2) (β → F2) ℂ where
  toFun σ := K * σ * Kᴴ
  map_add' σ τ := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c σ := by simp [Matrix.mul_smul, Matrix.smul_mul]

/-- Exact density-matrix semantics of a gate-level adaptive post-selected Clifford circuit. -/
noncomputable def eval : {α β : Type} → PostSelClifford α β →
    [Fintype α] → [DecidableEq α] → [Fintype β] → [DecidableEq β] →
    Matrix (α → F2) (α → F2) ℂ →ₗ[ℂ] Matrix (β → F2) (β → F2) ℂ
  | _, _, .id, _, _, _, _ => LinearMap.id
  | _, _, .gate g, _, _, _, _ => conjLin g.toMatrix
  | _, _, .reindex e, _, _, _, _ => conjLin (reindexMat e)
  | _, _, @PostSelClifford.prepZero _ _ _ iρ dρ e, _, _, _, _ =>
      letI := iρ; letI := dρ
      conjLin (Clifford.ancillaEmbed e)
  | _, _, @PostSelClifford.postSelZero _ _ _ iρ dρ e, _, _, _, _ =>
      letI := iρ; letI := dρ
      conjLin (Clifford.ancillaEmbed e)ᴴ
  | _, _, @PostSelClifford.measBranch ρ _ _ _ iρ dρ iγ dγ e cont, _, _, _, _ =>
      letI := iρ; letI := dρ; letI := iγ; letI := dγ
      ∑ b : ρ → F2, (eval (cont b)).comp (conjLin (measKraus e b))
  | _, _, @PostSelClifford.rand J _ _ iJ nJ branch, _, _, _, _ =>
      letI := iJ; letI := nJ
      ((Fintype.card J : ℂ)⁻¹) • ∑ j : J, eval (branch j)
  | _, _, @PostSelClifford.seq _ _ _ iγ dγ p q, _, _, _, _ =>
      letI := iγ; letI := dγ
      (eval q).comp (eval p)

/-- Sequential compilation of a `CliffordCircuit` (`List (CliffordGate α)`) into `PostSelClifford`.
Note `CliffordCircuit.toMatrix (g :: C) = C.toMatrix * g.toMatrix` (first gate applied first). -/
def ofCircuit {α : Type} [Fintype α] [DecidableEq α] : CliffordCircuit α → PostSelClifford α α
  | [] => .id
  | g :: C => .seq (.gate g) (ofCircuit C)

theorem eval_ofCircuit {α : Type} [Fintype α] [DecidableEq α] (C : CliffordCircuit α)
    (σ : Matrix (α → F2) (α → F2) ℂ) :
    (ofCircuit C).eval σ = C.toMatrix * σ * C.toMatrixᴴ := by
  induction C generalizing σ with
  | nil => simp [ofCircuit, eval, CliffordCircuit.toMatrix]
  | cons g C ih =>
    simp only [ofCircuit, eval, LinearMap.comp_apply, conjLin, LinearMap.coe_mk, AddHom.coe_mk,
      ih, CliffordCircuit.toMatrix, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-! ### Block lifting and sequential tensor-power compilation -/

/-- Tensor product of density matrices on a disjoint sum of qubit registers `α ⊕ δ`. -/
def sumKron {α δ : Type*} (σ : Matrix (α → F2) (α → F2) ℂ)
    (τ : Matrix (δ → F2) (δ → F2) ℂ) : Matrix (α ⊕ δ → F2) (α ⊕ δ → F2) ℂ :=
  Matrix.of fun s t => σ (s ∘ Sum.inl) (t ∘ Sum.inl) * τ (s ∘ Sum.inr) (t ∘ Sum.inr)

/-- Lifting an operator `A` from `α → β` to act on the left summand of `α ⊕ δ → β ⊕ δ`. -/
def liftLeftMat {α β δ : Type*} [Fintype δ]
    (A : Matrix (β → F2) (α → F2) ℂ) : Matrix (β ⊕ δ → F2) (α ⊕ δ → F2) ℂ :=
  Matrix.of fun s t => if s ∘ Sum.inr = t ∘ Sum.inr then A (s ∘ Sum.inl) (t ∘ Sum.inl) else 0

private theorem sum_sumFun {α δ : Type*} [Fintype α] [DecidableEq α] [Fintype δ] [DecidableEq δ]
    (f : (α ⊕ δ → F2) → ℂ) :
    ∑ s : α ⊕ δ → F2, f s = ∑ a : α → F2, ∑ d : δ → F2, f (Sum.elim a d) := by
  let e : (α → F2) × (δ → F2) ≃ (α ⊕ δ → F2) :=
    (Equiv.sumArrowEquivProdArrow α δ F2).symm
  rw [← Fintype.sum_equiv e (fun p => f (Sum.elim p.1 p.2)) f (fun _ => rfl),
    Fintype.sum_prod_type]

theorem liftLeftMat_conj_sumKron {α β δ : Type} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ]
    (A : Matrix (β → F2) (α → F2) ℂ)
    (σ : Matrix (α → F2) (α → F2) ℂ) (τ : Matrix (δ → F2) (δ → F2) ℂ) :
    liftLeftMat (δ := δ) A * sumKron σ τ * (liftLeftMat (δ := δ) A)ᴴ =
      sumKron (A * σ * Aᴴ) τ := by
  ext s t
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftLeftMat, sumKron, Matrix.of_apply]
  have hstar : ∀ (u : α ⊕ δ → F2),
      star (if t ∘ Sum.inr = u ∘ Sum.inr then A (t ∘ Sum.inl) (u ∘ Sum.inl) else 0) =
        if u ∘ Sum.inr = t ∘ Sum.inr then star (A (t ∘ Sum.inl) (u ∘ Sum.inl)) else 0 := fun u => by
    by_cases h : u ∘ Sum.inr = t ∘ Sum.inr
    · simp [h]
    · simp [h, Ne.symm h]
  simp_rw [hstar]
  rw [sum_sumFun]
  have hinner : ∀ a2 : α → F2, ∀ d2 : δ → F2,
      (∑ x : α ⊕ δ → F2,
        (if s ∘ Sum.inr = x ∘ Sum.inr then A (s ∘ Sum.inl) (x ∘ Sum.inl) else 0) *
          (σ (x ∘ Sum.inl) a2 * τ (x ∘ Sum.inr) d2)) =
        (∑ a1 : α → F2, A (s ∘ Sum.inl) a1 * σ a1 a2) * τ (s ∘ Sum.inr) d2 := fun a2 d2 => by
    rw [sum_sumFun]
    have hcomp : ∀ a1 : α → F2,
        ∑ d1 : δ → F2,
          (if s ∘ Sum.inr = d1 then A (s ∘ Sum.inl) a1 else 0) * (σ a1 a2 * τ d1 d2) =
          A (s ∘ Sum.inl) a1 * σ a1 a2 * τ (s ∘ Sum.inr) d2 := fun a1 => by
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_assoc]
    simp_rw [show ∀ (a1 : α → F2) (d1 : δ → F2),
        Sum.elim a1 d1 ∘ Sum.inl = a1 ∧ Sum.elim a1 d1 ∘ Sum.inr = d1 from
      fun _ _ => ⟨rfl, rfl⟩]
    simp only [hcomp, ← Finset.sum_mul]
  simp_rw [show ∀ (a2 : α → F2) (d2 : δ → F2),
      Sum.elim a2 d2 ∘ Sum.inl = a2 ∧ Sum.elim a2 d2 ∘ Sum.inr = d2 from
    fun _ _ => ⟨rfl, rfl⟩]
  simp_rw [hinner]
  have houter : ∀ a2 : α → F2,
      ∑ d2 : δ → F2,
        (∑ a1 : α → F2, A (s ∘ Sum.inl) a1 * σ a1 a2) * τ (s ∘ Sum.inr) d2 *
          (if d2 = t ∘ Sum.inr then star (A (t ∘ Sum.inl) a2) else 0) =
        (∑ a1 : α → F2, A (s ∘ Sum.inl) a1 * σ a1 a2) * star (A (t ∘ Sum.inl) a2) *
          τ (s ∘ Sum.inr) (t ∘ Sum.inr) := fun a2 => by
    simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    ring
  simp_rw [houter, ← Finset.sum_mul]

private theorem mapGate_inl_toMatrix {α δ : Type} [Fintype α] [DecidableEq α]
    [Fintype δ] [DecidableEq δ] (g : CliffordGate α) :
    (CliffordRelabel.mapGate (Function.Embedding.inl (β := δ)) g).toMatrix =
      liftLeftMat (δ := δ) g.toMatrix := by
  cases g with
  | H j =>
    ext s t
    simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.hadamard,
      Qubit.onSite_apply, liftLeftMat, Matrix.of_apply, Function.Embedding.inl_apply]
    have hiff : (∀ i : α ⊕ δ, i ≠ Sum.inl j → s i = t i) ↔
        (s ∘ Sum.inr = t ∘ Sum.inr ∧ ∀ a : α, a ≠ j → s (Sum.inl a) = t (Sum.inl a)) := by
      constructor
      · intro h
        exact ⟨funext fun d => h (Sum.inr d) (Sum.inr_ne_inl),
          fun a ha => h (Sum.inl a) (fun h' => ha (Sum.inl.inj h'))⟩
      · rintro ⟨hr, hl⟩ i hi
        cases i with
        | inl a => exact hl a (fun h' => hi (congrArg Sum.inl h'))
        | inr d => exact congrFun hr d
    by_cases hr : s ∘ Sum.inr = t ∘ Sum.inr
    · simp only [hiff, hr, true_and, ↓reduceIte, Function.comp_apply]
    · simp only [hiff, hr, false_and, ↓reduceIte]
  | S j =>
    ext s t
    simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.phaseGate, Clifford.rot,
      Qubit.onSite_apply, liftLeftMat, Matrix.of_apply, Function.Embedding.inl_apply]
    have hiff : (∀ i : α ⊕ δ, i ≠ Sum.inl j → s i = t i) ↔
        (s ∘ Sum.inr = t ∘ Sum.inr ∧ ∀ a : α, a ≠ j → s (Sum.inl a) = t (Sum.inl a)) := by
      constructor
      · intro h
        exact ⟨funext fun d => h (Sum.inr d) (Sum.inr_ne_inl),
          fun a ha => h (Sum.inl a) (fun h' => ha (Sum.inl.inj h'))⟩
      · rintro ⟨hr, hl⟩ i hi
        cases i with
        | inl a => exact hl a (fun h' => hi (congrArg Sum.inl h'))
        | inr d => exact congrFun hr d
    by_cases hr : s ∘ Sum.inr = t ∘ Sum.inr
    · simp only [hiff, hr, true_and, ↓reduceIte, Function.comp_apply]
    · simp only [hiff, hr, false_and, ↓reduceIte]
  | CNOT c t' hct =>
    ext s u
    simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.cnot, liftLeftMat,
      Matrix.of_apply, Function.Embedding.inl_apply]
    have hiff : s = Function.update u (Sum.inl t') (u (Sum.inl t') + u (Sum.inl c)) ↔
        (s ∘ Sum.inr = u ∘ Sum.inr ∧
          s ∘ Sum.inl = Function.update (u ∘ Sum.inl) t' (u (Sum.inl t') + u (Sum.inl c))) := by
      constructor
      · intro h
        refine ⟨funext fun d => ?_, funext fun a => ?_⟩
        · simpa using congrFun h (Sum.inr d)
        · by_cases ha : a = t'
          · subst ha; simpa using congrFun h (Sum.inl a)
          · have hne : (Sum.inl a : α ⊕ δ) ≠ Sum.inl t' := fun h' => ha (Sum.inl.inj h')
            simpa [Function.update_of_ne ha, Function.update_of_ne hne] using
              congrFun h (Sum.inl a)
      · rintro ⟨hr, hl⟩
        funext i
        cases i with
        | inr d => simpa using congrFun hr d
        | inl a =>
          by_cases ha : a = t'
          · subst ha; simpa using congrFun hl a
          · have hne : (Sum.inl a : α ⊕ δ) ≠ Sum.inl t' := fun h' => ha (Sum.inl.inj h')
            simpa [Function.update_of_ne ha, Function.update_of_ne hne] using congrFun hl a
    by_cases hr : s ∘ Sum.inr = u ∘ Sum.inr
    · simp only [hiff, hr, true_and, ↓reduceIte, Function.comp_apply]
    · simp [hiff, hr]
  | CZ a b hab =>
    ext s u
    simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.cz, Matrix.diagonal_apply,
      liftLeftMat, Matrix.of_apply, Function.Embedding.inl_apply]
    have hiff : s = u ↔ (s ∘ Sum.inr = u ∘ Sum.inr ∧ s ∘ Sum.inl = u ∘ Sum.inl) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hr, hl⟩; funext i; cases i with
        | inl x => exact congrFun hl x
        | inr d => exact congrFun hr d
    by_cases hr : s ∘ Sum.inr = u ∘ Sum.inr
    · simp only [hiff, hr, true_and, ↓reduceIte, Function.comp_apply]
    · simp [hiff, hr]
  | pauli Q =>
    ext s u
    simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, liftLeftMat, Matrix.of_apply,
      Pauli.toMatrix_apply, CliffordRelabel.extP]
    have hxz : ∀ (v : α → F2) (d : δ),
        Function.extend (Function.Embedding.inl (β := δ)) v 0 (Sum.inr d) = 0 := fun v d =>
      CliffordRelabel.extend_apply_of_not _ fun a => Sum.inl_ne_inr
    have hxl : ∀ (v : α → F2) (a : α),
        Function.extend (Function.Embedding.inl (β := δ)) v 0 (Sum.inl a) = v a := fun v a =>
      CliffordRelabel.extend_apply_emb _ v a
    have hiff : s = u + Function.extend (Function.Embedding.inl (β := δ)) Q.x 0 ↔
        (s ∘ Sum.inr = u ∘ Sum.inr ∧ s ∘ Sum.inl = u ∘ Sum.inl + Q.x) := by
      constructor
      · intro h
        refine ⟨funext fun d => ?_, funext fun a => ?_⟩
        · have := congrFun h (Sum.inr d)
          simpa [Pi.add_apply, hxz] using this
        · have := congrFun h (Sum.inl a)
          simpa [Pi.add_apply, hxl] using this
      · rintro ⟨hr, hl⟩
        funext i
        cases i with
        | inl a => simpa [Pi.add_apply, hxl] using congrFun hl a
        | inr d => simpa [Pi.add_apply, hxz] using congrFun hr d
    have hdot : Function.extend (Function.Embedding.inl (β := δ)) Q.z 0 ⬝ᵥ u =
        Q.z ⬝ᵥ (u ∘ Sum.inl) := by
      simp only [dotProduct, Fintype.sum_sum_type, hxl, hxz, zero_mul, Finset.sum_const_zero,
        add_zero, Function.comp_apply]
    by_cases hr : s ∘ Sum.inr = u ∘ Sum.inr
    · simp only [hiff, hr, true_and, ↓reduceIte, hdot]
    · simp [hiff, hr]

/-- Lift a gate-level circuit `α → β` to act on the left summand of `α ⊕ δ → β ⊕ δ`. -/
noncomputable def liftLeft (δ : Type) [Fintype δ] [DecidableEq δ] :
    {α β : Type} → PostSelClifford α β → PostSelClifford (α ⊕ δ) (β ⊕ δ)
  | _, _, .id => .id
  | _, _, .gate g => .gate (CliffordRelabel.mapGate (Function.Embedding.inl (β := δ)) g)
  | _, _, .reindex e => .reindex (e.sumCongr (Equiv.refl δ))
  | _, _, @PostSelClifford.prepZero ρ _ _ iρ dρ e =>
      letI := iρ; letI := dρ
      .prepZero ((Equiv.sumAssoc ρ _ δ).symm.trans (e.sumCongr (Equiv.refl δ)))
  | _, _, @PostSelClifford.postSelZero ρ _ _ iρ dρ e =>
      letI := iρ; letI := dρ
      .postSelZero ((Equiv.sumAssoc ρ _ δ).symm.trans (e.sumCongr (Equiv.refl δ)))
  | _, _, @PostSelClifford.measBranch ρ γ _ _ iρ dρ iγ dγ e cont =>
      letI := iρ; letI := dρ; letI := iγ; letI := dγ
      .measBranch ((Equiv.sumAssoc ρ γ δ).symm.trans (e.sumCongr (Equiv.refl δ)))
        (fun b => liftLeft δ (cont b))
  | _, _, @PostSelClifford.rand _ _ _ iJ nJ branch =>
      letI := iJ; letI := nJ
      .rand (fun j => liftLeft δ (branch j))
  | _, _, @PostSelClifford.seq _ _ _ iγ dγ p q =>
      letI := iγ; letI := dγ
      .seq (liftLeft δ p) (liftLeft δ q)

private theorem reindexMat_sumCongr {α β δ : Type} [Fintype β] [Fintype δ] (e : α ≃ β) :
    reindexMat (e.sumCongr (Equiv.refl δ)) = liftLeftMat (δ := δ) (reindexMat e) := by
  ext s t
  simp only [reindexMat, liftLeftMat, Matrix.of_apply]
  have hiff : s = t ∘ (e.sumCongr (Equiv.refl δ)).symm ↔
      (s ∘ Sum.inr = t ∘ Sum.inr ∧ s ∘ Sum.inl = (t ∘ Sum.inl) ∘ e.symm) := by
    constructor
    · intro h
      refine ⟨funext fun d => ?_, funext fun b => ?_⟩
      · simpa using congrFun h (Sum.inr d)
      · simpa using congrFun h (Sum.inl b)
    · rintro ⟨hr, hl⟩
      funext i
      cases i with
      | inl b => simpa using congrFun hl b
      | inr d => simpa using congrFun hr d
  by_cases hr : s ∘ Sum.inr = t ∘ Sum.inr
  · simp only [hiff, hr, true_and, ↓reduceIte]
  · simp only [hiff, hr, false_and, ↓reduceIte]

private theorem ancillaEmbed_liftLeft {ρ α β δ : Type} [Fintype β] [Fintype δ] (e : ρ ⊕ α ≃ β) :
    Clifford.ancillaEmbed ((Equiv.sumAssoc ρ α δ).symm.trans (e.sumCongr (Equiv.refl δ))) =
      liftLeftMat (δ := δ) (Clifford.ancillaEmbed e) := by
  ext s t
  simp only [Clifford.ancillaEmbed, liftLeftMat, Matrix.of_apply]
  let e' := (Equiv.sumAssoc ρ α δ).symm.trans (e.sumCongr (Equiv.refl δ))
  have he'_inr : ∀ d : δ, e'.symm (Sum.inr d) = Sum.inr (Sum.inr d) := fun _ => rfl
  have he'_inl : ∀ b : β, e'.symm (Sum.inl b) =
      match e.symm b with
      | Sum.inl r => Sum.inl r
      | Sum.inr a => Sum.inr (Sum.inl a) := fun b => by
    simp only [e', Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Sum.map_inl]
    cases e.symm b <;> rfl
  have hiff : s = Sum.elim (0 : ρ → F2) t ∘ e'.symm ↔
      (s ∘ Sum.inr = t ∘ Sum.inr ∧
        s ∘ Sum.inl = Sum.elim (0 : ρ → F2) (t ∘ Sum.inl) ∘ e.symm) := by
    constructor
    · intro h
      refine ⟨funext fun d => ?_, funext fun b => ?_⟩
      · have := congrFun h (Sum.inr d)
        simpa [he'_inr] using this
      · have := congrFun h (Sum.inl b)
        simp only [Function.comp_apply, he'_inl] at this ⊢
        cases hb : e.symm b <;> simpa [hb] using this
    · rintro ⟨hr, hl⟩
      funext i
      cases i with
      | inr d => simpa [he'_inr] using congrFun hr d
      | inl b =>
        have := congrFun hl b
        simp only [Function.comp_apply, he'_inl] at this ⊢
        cases hb : e.symm b <;> simpa [hb] using this
  change (if s = Sum.elim (0 : ρ → F2) t ∘ e'.symm then (1 : ℂ) else 0) = _
  by_cases hr : s ∘ Sum.inr = t ∘ Sum.inr
  · simp only [hiff, hr, true_and, ↓reduceIte]
  · simp only [hiff, hr, false_and, ↓reduceIte]

private theorem measKraus_liftLeft {ρ γ α δ : Type} [Fintype α] [Fintype δ]
    (e : ρ ⊕ γ ≃ α) (b : ρ → F2) :
    measKraus ((Equiv.sumAssoc ρ γ δ).symm.trans (e.sumCongr (Equiv.refl δ))) b =
      liftLeftMat (δ := δ) (measKraus e b) := by
  ext t s
  simp only [measKraus, liftLeftMat, Matrix.of_apply]
  let e' := (Equiv.sumAssoc ρ γ δ).symm.trans (e.sumCongr (Equiv.refl δ))
  have he'_inr : ∀ d : δ, e'.symm (Sum.inr d) = Sum.inr (Sum.inr d) := fun _ => rfl
  have he'_inl : ∀ a : α, e'.symm (Sum.inl a) =
      match e.symm a with
      | Sum.inl r => Sum.inl r
      | Sum.inr c => Sum.inr (Sum.inl c) := fun a => by
    simp only [e', Equiv.symm_trans_apply, Equiv.symm_symm, Equiv.sumCongr_symm,
      Equiv.sumCongr_apply, Sum.map_inl]
    cases e.symm a <;> rfl
  have hiff : s = Sum.elim b t ∘ e'.symm ↔
      (t ∘ Sum.inr = s ∘ Sum.inr ∧
        s ∘ Sum.inl = Sum.elim b (t ∘ Sum.inl) ∘ e.symm) := by
    constructor
    · intro h
      refine ⟨funext fun d => ?_, funext fun a => ?_⟩
      · have := congrFun h (Sum.inr d)
        simpa [he'_inr] using this.symm
      · have := congrFun h (Sum.inl a)
        simp only [Function.comp_apply, he'_inl] at this ⊢
        cases ha : e.symm a <;> simpa [ha] using this
    · rintro ⟨hr, hl⟩
      funext i
      cases i with
      | inr d => simpa [he'_inr] using (congrFun hr d).symm
      | inl a =>
        have := congrFun hl a
        simp only [Function.comp_apply, he'_inl] at this ⊢
        cases ha : e.symm a <;> simpa [ha] using this
  change (if s = Sum.elim b t ∘ e'.symm then (1 : ℂ) else 0) = _
  by_cases hr : t ∘ Sum.inr = s ∘ Sum.inr
  · simp only [hiff, hr, true_and, ↓reduceIte]
  · simp only [hiff, hr, false_and, ↓reduceIte]

private theorem conjTranspose_liftLeftMat {α β δ : Type} [Fintype δ]
    (A : Matrix (β → F2) (α → F2) ℂ) :
    (liftLeftMat (δ := δ) A)ᴴ = liftLeftMat (δ := δ) Aᴴ := by
  ext s t
  simp only [liftLeftMat, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : s ∘ Sum.inr = t ∘ Sum.inr
  · simp [h]
  · simp [h, Ne.symm h]

/-- Evaluating a block-lifted circuit on `σ ⊗ τ` applies the circuit to `σ` and leaves `τ` fixed. -/
theorem eval_liftLeft_sumKron {δ : Type} [Fintype δ] [DecidableEq δ] :
    {α β : Type} → (p : PostSelClifford α β) →
    [Fintype α] → [DecidableEq α] → [Fintype β] → [DecidableEq β] →
    (σ : Matrix (α → F2) (α → F2) ℂ) → (τ : Matrix (δ → F2) (δ → F2) ℂ) →
    (p.liftLeft δ).eval (sumKron σ τ) = sumKron (p.eval σ) τ
  | _, _, .id, _, _, _, _, _, _ => rfl
  | _, _, .gate g, _, _, _, _, σ, τ => by
    simp only [liftLeft, eval, conjLin, LinearMap.coe_mk, AddHom.coe_mk, mapGate_inl_toMatrix,
      liftLeftMat_conj_sumKron]
  | _, _, .reindex e, _, _, _, _, σ, τ => by
    simp only [liftLeft, eval, conjLin, LinearMap.coe_mk, AddHom.coe_mk, reindexMat_sumCongr,
      liftLeftMat_conj_sumKron]
  | _, _, @PostSelClifford.prepZero _ _ _ iρ dρ e, _, _, _, _, σ, τ => by
    let _ := iρ; let _ := dρ
    simp only [liftLeft, eval, conjLin, LinearMap.coe_mk, AddHom.coe_mk, ancillaEmbed_liftLeft,
      liftLeftMat_conj_sumKron]
  | _, _, @PostSelClifford.postSelZero _ _ _ iρ dρ e, _, _, _, _, σ, τ => by
    let _ := iρ; let _ := dρ
    simp only [liftLeft, eval, conjLin, LinearMap.coe_mk, AddHom.coe_mk, ancillaEmbed_liftLeft]
    rw [conjTranspose_liftLeftMat, liftLeftMat_conj_sumKron]
  | _, _, @PostSelClifford.measBranch _ _ _ _ iρ dρ iγ dγ e cont, _, _, _, _, σ, τ => by
    let _ := iρ; let _ := dρ; let _ := iγ; let _ := dγ
    simp only [liftLeft, eval, LinearMap.sum_apply, LinearMap.comp_apply,
      conjLin, LinearMap.coe_mk, AddHom.coe_mk, measKraus_liftLeft, liftLeftMat_conj_sumKron]
    have hih : ∀ b, (liftLeft δ (cont b)).eval (sumKron (measKraus e b * σ * (measKraus e b)ᴴ) τ) =
        sumKron ((cont b).eval (measKraus e b * σ * (measKraus e b)ᴴ)) τ :=
      fun b => eval_liftLeft_sumKron (cont b) _ τ
    simp_rw [hih]
    ext s t
    simp [sumKron, Matrix.sum_apply, Finset.sum_mul]
  | _, _, @PostSelClifford.rand _ _ _ iJ nJ branch, _, _, _, _, σ, τ => by
    let _ := iJ; let _ := nJ
    simp only [liftLeft, eval, LinearMap.smul_apply, LinearMap.sum_apply]
    have hih : ∀ j, (liftLeft δ (branch j)).eval (sumKron σ τ) = sumKron ((branch j).eval σ) τ :=
      fun j => eval_liftLeft_sumKron (branch j) σ τ
    simp_rw [hih]
    ext s t
    simp [sumKron, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul,
      Finset.mul_sum, mul_assoc]
  | _, _, @PostSelClifford.seq _ _ _ iγ dγ p q, _, _, _, _, σ, τ => by
    let _ := iγ; let _ := dγ
    simp only [liftLeft, eval, LinearMap.comp_apply]
    rw [eval_liftLeft_sumKron p σ τ, eval_liftLeft_sumKron q (p.eval σ) τ]

/-- Lift a circuit to act on the right summand of `δ ⊕ α → δ ⊕ β` by swapping, applying `liftLeft`,
and swapping back. -/
noncomputable def liftRight (δ : Type) [Fintype δ] [DecidableEq δ] {α β : Type} [Fintype α]
    [DecidableEq α] [Fintype β] [DecidableEq β] (p : PostSelClifford α β) :
    PostSelClifford (δ ⊕ α) (δ ⊕ β) :=
  .seq (.reindex (Equiv.sumComm δ α)) (.seq (p.liftLeft δ) (.reindex (Equiv.sumComm β δ)))

private theorem reindexMat_conj_apply {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    (e : α ≃ β) (σ : Matrix (α → F2) (α → F2) ℂ) (s t : β → F2) :
    (reindexMat e * σ * (reindexMat e)ᴴ) s t = σ (s ∘ e) (t ∘ e) := by
  have h1 : ∀ u : α → F2, (reindexMat e * σ) s u = σ (s ∘ e) u := fun u => by
    simp only [Matrix.mul_apply, reindexMat, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    have hiff : ∀ v : α → F2, s = v ∘ e.symm ↔ v = s ∘ e := fun v => by
      constructor
      · intro h; funext a; simpa using (congrFun h (e a)).symm
      · rintro rfl; funext b; simp
    simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Matrix.mul_apply]
  simp_rw [h1]
  simp only [Matrix.conjTranspose_apply, reindexMat, Matrix.of_apply]
  have hiff : ∀ u : α → F2, t = u ∘ e.symm ↔ u = t ∘ e := fun u => by
    constructor
    · intro h; funext a; simpa using (congrFun h (e a)).symm
    · rintro rfl; funext b; simp
  have hstar : ∀ u : α → F2,
      star (if t = u ∘ e.symm then (1 : ℂ) else 0) = if u = t ∘ e then 1 else 0 := fun u => by
    simp only [hiff]; split_ifs <;> simp
  simp_rw [hstar, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']
  simp

theorem eval_liftRight_sumKron {α β δ : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype δ] [DecidableEq δ] (p : PostSelClifford α β)
    (τ : Matrix (δ → F2) (δ → F2) ℂ) (σ : Matrix (α → F2) (α → F2) ℂ) :
    (p.liftRight δ).eval (sumKron τ σ) = sumKron τ (p.eval σ) := by
  have hswap1 : (PostSelClifford.reindex (Equiv.sumComm δ α)).eval
      (sumKron τ σ) = sumKron σ τ := by
    ext s t
    change (reindexMat (Equiv.sumComm δ α) * sumKron τ σ *
      (reindexMat (Equiv.sumComm δ α))ᴴ) s t = _
    rw [reindexMat_conj_apply]
    simp [sumKron, mul_comm, Function.comp_def]
  simp only [liftRight, eval, LinearMap.comp_apply]
  change (conjLin (reindexMat (Equiv.sumComm β δ)))
    ((p.liftLeft δ).eval ((PostSelClifford.reindex (Equiv.sumComm δ α)).eval (sumKron τ σ))) = _
  rw [hswap1, eval_liftLeft_sumKron]
  ext s t
  change (reindexMat (Equiv.sumComm β δ) * sumKron (p.eval σ) τ *
    (reindexMat (Equiv.sumComm β δ))ᴴ) s t = _
  rw [reindexMat_conj_apply]
  simp [sumKron, mul_comm, Function.comp_def]

/-- Equivalence splitting `Fin (n + 1) × α` into block `0` and the remaining `n` blocks. -/
private def prodFinSuccEquiv (n : ℕ) (α : Type) : (Fin (n + 1) × α) ≃ α ⊕ (Fin n × α) where
  toFun p := Fin.cases (Sum.inl p.2) (fun i => Sum.inr (i, p.2)) p.1
  invFun := Sum.elim (fun a => (0, a)) (fun q => (q.1.succ, q.2))
  left_inv p := by
    rcases p with ⟨i, a⟩
    refine Fin.cases rfl (fun _ => rfl) i
  right_inv s := by
    cases s with
    | inl a => rfl
    | inr q => rfl

/-- Sequential compilation of `n` independent copies of `p : PostSelClifford α β` on `Fin n × α`. -/
noncomputable def iterTensor {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (p : PostSelClifford α β) : (n : ℕ) → PostSelClifford (Fin n × α) (Fin n × β)
  | 0 => .reindex (Equiv.equivOfIsEmpty (Fin 0 × α) (Fin 0 × β))
  | n + 1 =>
      .seq (.reindex (prodFinSuccEquiv n α))
        (.seq (p.liftLeft (Fin n × α))
          (.seq ((iterTensor p n).liftRight β)
            (.reindex (prodFinSuccEquiv n β).symm)))

/-- Uncurry a tensor-product state `⊗_i σ_i` from `ν → (α → F2)` to `(ν × α) → F2`. -/
def flatPiKron {ν α : Type*} [Fintype ν] (σ : ν → Matrix (α → F2) (α → F2) ℂ) :
    Matrix (ν × α → F2) (ν × α → F2) ℂ :=
  Matrix.of fun s t => ∏ i : ν, σ i (fun a => s (i, a)) (fun a => t (i, a))

theorem eval_iterTensor_flatPiKron {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (p : PostSelClifford α β) (n : ℕ)
    (σ : Fin n → Matrix (α → F2) (α → F2) ℂ) :
    (iterTensor p n).eval (flatPiKron σ) = flatPiKron (fun i => p.eval (σ i)) := by
  induction n with
  | zero =>
    ext s t
    simp only [iterTensor, eval, conjLin, LinearMap.coe_mk, AddHom.coe_mk, reindexMat_conj_apply,
      flatPiKron, Matrix.of_apply, Finset.univ_eq_empty, Finset.prod_empty]
  | succ n ih =>
    have hsplit : (conjLin (reindexMat (prodFinSuccEquiv n α))) (flatPiKron σ) =
        sumKron (σ 0) (flatPiKron (fun i : Fin n => σ i.succ)) := by
      ext s t
      change (reindexMat (prodFinSuccEquiv n α) * flatPiKron σ *
        (reindexMat (prodFinSuccEquiv n α))ᴴ) s t = _
      rw [reindexMat_conj_apply]
      simp only [flatPiKron, sumKron, Matrix.of_apply, Fin.prod_univ_succ]
      rfl
    have hjoin : (conjLin (reindexMat (prodFinSuccEquiv n β).symm))
        (sumKron (p.eval (σ 0)) (flatPiKron (fun i : Fin n => p.eval (σ i.succ)))) =
        flatPiKron (fun i => p.eval (σ i)) := by
      ext s t
      change (reindexMat (prodFinSuccEquiv n β).symm *
        sumKron (p.eval (σ 0)) (flatPiKron (fun i : Fin n => p.eval (σ i.succ))) *
        (reindexMat (prodFinSuccEquiv n β).symm)ᴴ) s t = _
      rw [reindexMat_conj_apply]
      simp only [flatPiKron, sumKron, Matrix.of_apply, Fin.prod_univ_succ]
      rfl
    simp only [iterTensor, eval, LinearMap.comp_apply]
    rw [hsplit, eval_liftLeft_sumKron, eval_liftRight_sumKron, ih, hjoin]

/-- Compile `|ν|` parallel copies of `p : PostSelClifford α β` into a sequential gate-level
circuit on `ν × α → ν × β`. -/
noncomputable def tensorCircuit {α β : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] (p : PostSelClifford α β) (ν : Type) [Fintype ν] [DecidableEq ν] :
    PostSelClifford (ν × α) (ν × β) :=
  let e := Fintype.equivFin ν
  .seq (.reindex (e.prodCongr (Equiv.refl α)))
    (.seq (iterTensor p (Fintype.card ν))
      (.reindex (e.symm.prodCongr (Equiv.refl β))))

theorem eval_tensorCircuit_flatPiKron {α β ν : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [Fintype ν] [DecidableEq ν] (p : PostSelClifford α β)
    (σ : ν → Matrix (α → F2) (α → F2) ℂ) :
    (tensorCircuit p ν).eval (flatPiKron σ) = flatPiKron (fun i => p.eval (σ i)) := by
  let e := Fintype.equivFin ν
  have h1 : (conjLin (reindexMat (e.prodCongr (Equiv.refl α)))) (flatPiKron σ) =
      flatPiKron (fun k => σ (e.symm k)) := by
    ext s t
    change (reindexMat (e.prodCongr (Equiv.refl α)) * flatPiKron σ *
      (reindexMat (e.prodCongr (Equiv.refl α)))ᴴ) s t = _
    rw [reindexMat_conj_apply]
    simp only [flatPiKron, Matrix.of_apply]
    rw [← Fintype.prod_equiv e.symm (fun k => σ (e.symm k) _ _) (fun i => σ i _ _)]
    intro k
    simp
  have h2 : (conjLin (reindexMat (e.symm.prodCongr (Equiv.refl β))))
      (flatPiKron (fun k => p.eval (σ (e.symm k)))) =
      flatPiKron (fun i => p.eval (σ i)) := by
    ext s t
    change (reindexMat (e.symm.prodCongr (Equiv.refl β)) *
      flatPiKron (fun k => p.eval (σ (e.symm k))) *
      (reindexMat (e.symm.prodCongr (Equiv.refl β)))ᴴ) s t = _
    rw [reindexMat_conj_apply]
    simp only [flatPiKron, Matrix.of_apply]
    rw [← Fintype.prod_equiv e (fun i => p.eval (σ i) _ _)
      (fun k => p.eval (σ (e.symm k)) _ _)]
    intro i
    simp
  simp only [tensorCircuit, eval, LinearMap.comp_apply]
  rw [h1, eval_iterTensor_flatPiKron, h2]

/-- Single-qubit relabelling equivalence `(Fin 1 → F2) ≃ F2`. -/
def fin1Equiv : (Fin 1 → F2) ≃ F2 := Equiv.funUnique (Fin 1) F2

/-- Lift a `2 × 2` matrix on `F2` to `Fin 1 → F2`. -/
def fromQubit (M : Matrix F2 F2 ℂ) : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ :=
  M.submatrix (fun v => v 0) (fun v => v 0)

theorem toQubit_fromQubit (M : Matrix F2 F2 ℂ) : FaceDistillation.toQubit (fromQubit M) = M := by
  ext a b; rfl

theorem fromQubit_toQubit (M : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) :
    fromQubit (FaceDistillation.toQubit M) = M := by
  ext s t
  simp only [fromQubit, FaceDistillation.toQubit, Matrix.submatrix_apply]
  congr 1 <;> (funext i; rw [Subsingleton.elim i 0]; rfl)

theorem fromQubit_mul (M N : Matrix F2 F2 ℂ) :
    fromQubit (M * N) = fromQubit M * fromQubit N := by
  ext s t
  simp only [fromQubit, Matrix.submatrix_apply, Matrix.mul_apply]
  rw [← Fintype.sum_equiv fin1Equiv (fun v => M (s 0) (v 0) * N (v 0) (t 0))
    (fun a => M (s 0) a * N a (t 0)) (fun _ => rfl)]

theorem fromQubit_conjTranspose (M : Matrix F2 F2 ℂ) :
    fromQubit Mᴴ = (fromQubit M)ᴴ := by
  ext s t; rfl

theorem fromQubit_one : fromQubit (1 : Matrix F2 F2 ℂ) = 1 := by
  ext s t
  simp only [fromQubit, Matrix.submatrix_apply, Matrix.one_apply]
  have hiff : s 0 = t 0 ↔ s = t :=
    ⟨fun h => funext fun i => by rw [Subsingleton.elim i 0, h], fun h => congrFun h 0⟩
  simp [hiff]

theorem trace_fromQubit (M : Matrix F2 F2 ℂ) : (fromQubit M).trace = M.trace := by
  rw [← FaceDistillation.trace_toQubit, toQubit_fromQubit]

/-- Apply a one-qubit circuit `p : PostSelClifford (Fin 1) (Fin 1)` independently to every qubit
of `ν`. -/
noncomputable def tensorOneQubit (p : PostSelClifford (Fin 1) (Fin 1))
    (ν : Type) [Fintype ν] [DecidableEq ν] : PostSelClifford ν ν :=
  .seq (.reindex (Equiv.prodUnique ν (Fin 1)).symm)
    (.seq (tensorCircuit p ν)
      (.reindex (Equiv.prodUnique ν (Fin 1))))

theorem eval_tensorOneQubit_eq_tensorMap (p : PostSelClifford (Fin 1) (Fin 1))
    (ν : Type) [Fintype ν] [DecidableEq ν] (L : Matrix F2 F2 ℂ →ₗ[ℂ] Matrix F2 F2 ℂ)
    (hp : ∀ σ, p.eval (fromQubit σ) = fromQubit (L σ))
    (τ : Matrix (ν → F2) (ν → F2) ℂ) :
    (tensorOneQubit p ν).eval τ = RecursiveDistillation.tensorMap L ν τ := by
  -- Both sides are linear maps; verify equality on every product state `piKron σ`, hence on all
  -- matrix units `single x y 1`, hence on every `τ`.
  have hpi : ∀ σ : ν → Matrix F2 F2 ℂ,
      (tensorOneQubit p ν).eval (piKron σ) = piKron (fun i => L (σ i)) := fun σ => by
    let e := Equiv.prodUnique ν (Fin 1)
    have h1 : (conjLin (reindexMat e.symm)) (piKron σ) =
        flatPiKron (fun i => fromQubit (σ i)) := by
      ext s t
      change (reindexMat e.symm * piKron σ * (reindexMat e.symm)ᴴ) s t = _
      rw [reindexMat_conj_apply]
      simp [piKron_apply, flatPiKron, fromQubit, e]
    have h2 : (conjLin (reindexMat e)) (flatPiKron (fun i => fromQubit (L (σ i)))) =
        piKron (fun i => L (σ i)) := by
      ext s t
      change (reindexMat e * flatPiKron (fun i => fromQubit (L (σ i))) *
        (reindexMat e)ᴴ) s t = _
      rw [reindexMat_conj_apply]
      simp [piKron_apply, flatPiKron, fromQubit, e]
    simp only [tensorOneQubit, eval, LinearMap.comp_apply]
    rw [h1, eval_tensorCircuit_flatPiKron]
    have hfn : (fun i => p.eval (fromQubit (σ i))) = (fun i => fromQubit (L (σ i))) :=
      funext fun i => hp (σ i)
    rw [hfn, h2]
  have hsingle : ∀ x y : ν → F2,
      (tensorOneQubit p ν).eval (single x y 1) =
        RecursiveDistillation.tensorMap L ν (single x y 1) := fun x y => by
    have hsp : single x y (1 : ℂ) = piKron (fun i => single (x i) (y i) (1 : ℂ)) := by
      ext s t
      rw [Matrix.single_apply, piKron_apply]
      by_cases h : x = s ∧ y = t
      · rcases h with ⟨rfl, rfl⟩
        simp
      · rw [ite_eq_right h]
        have hex : ∃ i, ¬ (x i = s i ∧ y i = t i) := by
          by_contra hall
          push Not at hall
          exact h ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
        obtain ⟨i, hi⟩ := hex
        symm
        refine Finset.prod_eq_zero (i := i)
          (f := fun k => (Matrix.single (x k) (y k) (1 : ℂ)) (s k) (t k))
          (Finset.mem_univ i) ?_
        simp [hi]
    rw [hsp, hpi, RecursiveDistillation.tensorMap_piKron]
  conv_lhs => rw [matrix_eq_sum_single τ]
  conv_rhs => rw [matrix_eq_sum_single τ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  have hsm : (Matrix.single x y (τ x y) : Matrix (ν → F2) (ν → F2) ℂ) =
      τ x y • (Matrix.single x y (1 : ℂ) : Matrix (ν → F2) (ν → F2) ℂ) := by
    ext a b
    simp only [Matrix.single_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> simp
  rw [hsm, LinearMap.map_smul, LinearMap.map_smul, hsingle]

end PostSelClifford

/-! ### Part 3: Gate-level 1-qubit Clifford circuits for twirls and corrections -/

section SingleQubitGates

open MagicTwirl FaceDistillation PostSelClifford

private theorem toQubit_X_fromQubit :
    fromQubit sigmaX = Pauli.toMatrix (Pauli.X (0 : Fin 1)) := by
  rw [← FaceDistillation.toQubit_X, PostSelClifford.fromQubit_toQubit]

private theorem toQubit_Y_fromQubit :
    fromQubit sigmaY = Pauli.toMatrix (Pauli.Y (0 : Fin 1)) := by
  rw [← FaceDistillation.toQubit_Y, PostSelClifford.fromQubit_toQubit]

private theorem hadamard_on_fin1 :
    Clifford.hadamard (0 : Fin 1) = fromQubit Qubit.hadamard := by
  ext s t
  simp only [Clifford.hadamard, Qubit.onSite_apply, fromQubit, Matrix.submatrix_apply]
  have hall : ∀ j : Fin 1, j ≠ 0 → s j = t j := fun j hj => absurd (Subsingleton.elim j 0) hj
  rw [ite_eq_left hall]

private theorem phaseGate_on_fin1 :
    Clifford.phaseGate (0 : Fin 1) = fromQubit (Qubit.rot (Real.pi / 4)) := by
  ext s t
  simp only [Clifford.phaseGate, Clifford.rot, Qubit.onSite_apply, fromQubit,
    Matrix.submatrix_apply]
  have hall : ∀ j : Fin 1, j ≠ 0 → s j = t j := fun j hj => absurd (Subsingleton.elim j 0) hj
  rw [ite_eq_left hall]

private theorem rot_pi_div_four_cube :
    Qubit.rot (Real.pi / 4) * Qubit.rot (Real.pi / 4) * Qubit.rot (Real.pi / 4) =
      (-1 : ℂ) • Qubit.rot (-(Real.pi / 4)) := by
  rw [DistillationHilbert.rot_mul_rot, DistillationHilbert.rot_mul_rot]
  ext a b
  simp only [Qubit.rot, Matrix.smul_apply, Matrix.diagonal_apply, smul_eq_mul]
  split_ifs with hab
  · subst hab
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · have h1 : (-1 : ℂ) ^ ((0 : F2).val + 1) * ↑(Real.pi / 4 + Real.pi / 4 + Real.pi / 4) *
          Complex.I =
          (-1 : ℂ) ^ ((0 : F2).val + 1) * ↑(-(Real.pi / 4)) * Complex.I -
            (Real.pi : ℂ) * Complex.I := by
        change (-1 : ℂ) ^ 1 * _ * _ = (-1 : ℂ) ^ 1 * _ * _ - _; push_cast; ring
      rw [h1, Complex.exp_sub, Complex.exp_pi_mul_I]; ring
    · have h1 : (-1 : ℂ) ^ ((1 : F2).val + 1) * ↑(Real.pi / 4 + Real.pi / 4 + Real.pi / 4) *
          Complex.I =
          (-1 : ℂ) ^ ((1 : F2).val + 1) * ↑(-(Real.pi / 4)) * Complex.I +
            (Real.pi : ℂ) * Complex.I := by
        change (-1 : ℂ) ^ 2 * _ * _ = (-1 : ℂ) ^ 2 * _ * _ + _; push_cast; ring
      rw [h1, Complex.exp_add, Complex.exp_pi_mul_I]; ring
  · simp

theorem exists_cliffordCircuit_rGate :
    ∃ (C : CliffordCircuit (Fin 1)) (c : ℂ), star c * c = 1 ∧
      C.toMatrix = c • PostSelClifford.fromQubit rGate := by
  refine ⟨[.H 0, .S 0], -Complex.I, by simp, ?_⟩
  simp only [CliffordCircuit.toMatrix, CliffordGate.toMatrix, Matrix.one_mul,
    hadamard_on_fin1, phaseGate_on_fin1, ← fromQubit_mul]
  have ht2 : tPhase ^ 2 = (1 + Complex.I) * invSqrt2 := by
    rw [tPhase, ← Complex.exp_natCast_mul]
    have harg : ((2 : ℕ) : ℂ) * ((Real.pi / 8 : ℝ) * Complex.I) =
        ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [harg, Complex.exp_mul_I]
    norm_cast
    rw [Real.cos_pi_div_four, Real.sin_pi_div_four, invSqrt2]
    have h2 : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num)
    have hsq2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
      exact_mod_cast Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    field_simp [h2]
    push_cast
    calc (Real.sqrt 2 : ℂ) / 2 * (1 + Complex.I) * (Real.sqrt 2 : ℂ)
        = ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) / 2 * (1 + Complex.I) := by ring
      _ = 1 + Complex.I := by rw [hsq2]; ring
  have hti2 : tPhase⁻¹ ^ 2 = (1 - Complex.I) * invSqrt2 := by
    have hconj := congrArg (starRingEnd ℂ) ht2
    simp only [map_pow, star_tPhase, map_mul, map_add, map_one, Complex.conj_I,
      star_invSqrt2] at hconj
    simpa [sub_eq_add_neg] using hconj
  have hmat : Qubit.rot (Real.pi / 4) * Qubit.hadamard = (-Complex.I) • rGate := by
    have h01 : (0 : F2) + 1 = 1 := by decide
    have h11 : (1 : F2) + 1 = 0 := by decide
    have hne01 : (0 : F2) ≠ 1 := by decide
    have hne10 : (1 : F2) ≠ 0 := by decide
    ext a b
    simp only [Matrix.mul_apply, F2.sum_eq, rot_pi_div_four_apply, Qubit.hadamard,
      Matrix.smul_apply, Matrix.of_apply, rGate, sigmaSum, sigmaX, sigmaY, sigmaZ, xzMat_apply,
      Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
      show ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = invSqrt2 from rfl]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      simp only [h01, h11, hne01, hne10, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
        mul_one, ZMod.val_zero, ZMod.val_one, pow_zero, pow_one, ht2, hti2] <;>
      · ring_nf
        simp only [invSqrt2_sq, show Complex.I ^ 3 = -Complex.I by
          rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]
        ring
  rw [hmat]
  ext s t
  simp [fromQubit]

theorem exists_cliffordCircuit_corrYH :
    ∃ (C : CliffordCircuit (Fin 1)) (c : ℂ), star c * c = 1 ∧
      C.toMatrix = c • PostSelClifford.fromQubit corrYH := by
  refine ⟨[.H 0, .pauli (Pauli.Y 0)], 1, by simp, ?_⟩
  simp only [CliffordCircuit.toMatrix, CliffordGate.toMatrix, Matrix.one_mul,
    hadamard_on_fin1, ← toQubit_Y_fromQubit, ← fromQubit_mul, one_smul, corrYH]

theorem exists_cliffordCircuit_uT :
    ∃ (C : CliffordCircuit (Fin 1)) (c : ℂ), star c * c = 1 ∧
      C.toMatrix = c • PostSelClifford.fromQubit uT := by
  refine ⟨[.S 0, .S 0, .S 0, .pauli (Pauli.X 0)], -1, by simp, ?_⟩
  simp only [CliffordCircuit.toMatrix, CliffordGate.toMatrix, Matrix.one_mul,
    phaseGate_on_fin1, ← toQubit_X_fromQubit, ← fromQubit_mul]
  rw [Matrix.mul_assoc sigmaX, Matrix.mul_assoc sigmaX,
    rot_pi_div_four_cube, Matrix.mul_smul, ← DistillationHilbert.rot_conjTranspose, ← uT]
  ext s t
  simp [fromQubit]

/-- Repeat a Clifford circuit `k` times sequentially. -/
def repeatCircuit {α : Type} (C : CliffordCircuit α) : ℕ → CliffordCircuit α
  | 0 => []
  | k + 1 => C ++ repeatCircuit C k

theorem toMatrix_append {α : Type} [Fintype α] [DecidableEq α]
    (C₁ C₂ : CliffordCircuit α) : (C₁ ++ C₂).toMatrix = C₂.toMatrix * C₁.toMatrix := by
  induction C₁ with
  | nil => simp [CliffordCircuit.toMatrix]
  | cons g C₁ ih =>
    simp [CliffordCircuit.toMatrix, ih, Matrix.mul_assoc]

theorem toMatrix_repeatCircuit {α : Type} [Fintype α] [DecidableEq α]
    (C : CliffordCircuit α) (k : ℕ) : (repeatCircuit C k).toMatrix = C.toMatrix ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [repeatCircuit, toMatrix_append, ih, pow_succ]

/-- One-qubit Clifford twirl `ρ ↦ (1/m) ∑_{j < m} U^j ρ U^{j†}` as a gate-level randomized
Clifford circuit. -/
noncomputable def twirlCircuit (C : CliffordCircuit (Fin 1)) (m : ℕ) [NeZero m] :
    PostSelClifford (Fin 1) (Fin 1) :=
  .rand (J := Fin m) fun j => PostSelClifford.ofCircuit (repeatCircuit C j.val)

theorem eval_twirlCircuit {U : Matrix F2 F2 ℂ} {C : CliffordCircuit (Fin 1)} {c : ℂ}
    (hc : star c * c = 1) (hC : C.toMatrix = c • PostSelClifford.fromQubit U)
    (m : ℕ) [NeZero m] (σ : Matrix F2 F2 ℂ) :
    (twirlCircuit C m).eval (PostSelClifford.fromQubit σ) =
      PostSelClifford.fromQubit (RecursiveDistillation.powAvgLin U m σ) := by
  have hpow : ∀ k : ℕ, C.toMatrix ^ k = (c ^ k) • PostSelClifford.fromQubit (U ^ k) := fun k => by
    induction k with
    | zero => simp [PostSelClifford.fromQubit_one]
    | succ k ih =>
      rw [pow_succ, ih, hC, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        ← PostSelClifford.fromQubit_mul, ← pow_succ, ← pow_succ]
  have hpow_unit : ∀ k : ℕ, star (c ^ k) * c ^ k = 1 := fun k => by
    rw [star_pow, ← mul_pow, hc, one_pow]
  simp only [twirlCircuit, PostSelClifford.eval, LinearMap.smul_apply, LinearMap.sum_apply,
    PostSelClifford.eval_ofCircuit, toMatrix_repeatCircuit, Fintype.card_fin]
  have hterm : ∀ j : Fin m,
      C.toMatrix ^ j.val * PostSelClifford.fromQubit σ * (C.toMatrix ^ j.val)ᴴ =
        PostSelClifford.fromQubit (U ^ j.val * σ * (U ^ j.val)ᴴ) := fun j => by
    rw [hpow j.val, smul_conj_eq (hpow_unit j.val), ← PostSelClifford.fromQubit_conjTranspose,
      ← PostSelClifford.fromQubit_mul, ← PostSelClifford.fromQubit_mul]
  simp_rw [hterm]
  ext s t
  change ((m : ℂ)⁻¹ • ∑ j : Fin m,
      PostSelClifford.fromQubit (U ^ j.val * σ * (U ^ j.val)ᴴ)) s t =
    PostSelClifford.fromQubit (MagicTwirl.powAvg U m σ) s t
  simp only [MagicTwirl.powAvg, PostSelClifford.fromQubit, Matrix.smul_apply, Matrix.sum_apply,
    Matrix.submatrix_apply, smul_eq_mul]
  rw [Fin.sum_univ_eq_sum_range (fun k => (U ^ k * σ * (U ^ k)ᴴ) (s 0) (t 0))]

end SingleQubitGates

/-! ### Part 4: Gate-level 5-to-1 and 15-to-1 distillation rounds -/

section Rounds

open FaceDistillation MagicTwirl FiveQubit513 DistillationHilbert QRM15 GateTeleportation

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

private theorem encoderMatrix_exists_circuit (z : cyclicTransversalFrame.ZeroState) :
    ∃ (e : Fin cyclic.rank ⊕ Fin 1 ≃ Fin 5) (C_enc C_dec : CliffordCircuit (Fin 5)) (c₁ c₂ : ℂ),
      star c₁ * c₁ = 1 ∧ star c₂ * c₂ = 1 ∧
      cyclicTransversalFrame.encoderMatrix z =
        c₁ • (C_enc.toMatrix * Clifford.ancillaEmbed e) ∧
      (cyclicTransversalFrame.encoderMatrix z)ᴴ =
        c₂ • ((Clifford.ancillaEmbed e)ᴴ * C_dec.toMatrix) := by
  have hlog : cyclic.numLogical = 1 := by
    simpa using cyclicTransversalFrame.card_eq.symm
  have hLxH : (cyclicTransversalFrame.xbar 0).IsHermitian :=
    cyclicTransversalFrame.isHermitian_xbar 0
  have hLzH : (cyclicTransversalFrame.zbar 0).IsHermitian :=
    cyclicTransversalFrame.isHermitian_zbar 0
  have hLxN : cyclicTransversalFrame.xbar 0 ∈ cyclic.normalizer :=
    cyclicTransversalFrame.xbar_mem 0
  have hLzN : cyclicTransversalFrame.zbar 0 ∈ cyclic.normalizer :=
    cyclicTransversalFrame.zbar_mem 0
  have hanti : Symp.form (cyclicTransversalFrame.xbar 0).toSymp
      (cyclicTransversalFrame.zbar 0).toSymp = 1 := by
    have h := cyclicTransversalFrame.isSymplecticFamily.apply_z_x_self 0
    rw [Symp.form_apply] at h ⊢
    have hneg : -(1 : F2) = 1 := by decide
    rw [dotProduct_comm (cyclicTransversalFrame.xbar 0).toSymp.x,
      dotProduct_comm (cyclicTransversalFrame.xbar 0).toSymp.z, ← neg_sub, h, hneg]
  have hiso : (cyclicTransversalFrame.encoderMatrix z)ᴴ *
      cyclicTransversalFrame.encoderMatrix z = 1 :=
    cyclicTransversalFrame.conjTranspose_encoderMatrix_mul_self z
  have hrange : LinearMap.range (cyclicTransversalFrame.encoderMatrix z).mulVecLin =
      cyclic.codeSpace :=
    (cyclicTransversalFrame.encoder z).range_eq
  have hEX : cyclicTransversalFrame.encoderMatrix z * Pauli.toMatrix (Pauli.X (0 : Fin 1)) =
      Pauli.toMatrix (cyclicTransversalFrame.xbar 0) * cyclicTransversalFrame.encoderMatrix z := by
    have h := cyclicTransversalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.X 0)
    rw [cyclicTransversalFrame.toHom_X 0] at h
    exact h.symm
  have hEZ : cyclicTransversalFrame.encoderMatrix z * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) =
      Pauli.toMatrix (cyclicTransversalFrame.zbar 0) * cyclicTransversalFrame.encoderMatrix z := by
    have h := cyclicTransversalFrame.toMatrix_toHom_mul_encoderMatrix z (Pauli.Z 0)
    rw [cyclicTransversalFrame.toHom_Z 0] at h
    exact h.symm
  exact exists_cliffordCircuit_encoder_one cyclic hlog hLxH hLzH hLxN hLzN hanti hiso hrange
    hEX hEZ

/-- **Gate-level Clifford circuit for one 5-to-1 (`T`-type) distillation round**
(Bravyi–Kitaev §IV, Gottesman Protocol 13.5): uniform single-qubit `R`-twirls on all 5 qubits,
inverse Clifford encoder of `[[5, 1, 3]]`, `Z`-basis measurement and post-selection on `|0000⟩`
for the 4 syndrome qubits, and final Clifford correction `Y H`. -/
noncomputable def circuitRoundT (z : cyclicTransversalFrame.ZeroState) :
    PostSelClifford (Fin 5) (Fin 1) :=
  let C_R := Classical.choose exists_cliffordCircuit_rGate
  let C_YH := Classical.choose exists_cliffordCircuit_corrYH
  let e5 := Classical.choose (encoderMatrix_exists_circuit z)
  let C_dec5 := Classical.choose (Classical.choose_spec
    (Classical.choose_spec (encoderMatrix_exists_circuit z)))
  .seq (PostSelClifford.tensorOneQubit (twirlCircuit C_R 3) (Fin 5))
    (.seq (PostSelClifford.ofCircuit C_dec5)
      (.seq (.postSelZero e5)
        (PostSelClifford.ofCircuit C_YH)))

theorem eval_circuitRoundT (z : cyclicTransversalFrame.ZeroState)
    (σ : Matrix (Fin 5 → F2) (Fin 5 → F2) ℂ) :
    (circuitRoundT z).eval σ = PostSelClifford.fromQubit (RecursiveDistillation.roundT z σ) := by
  have hR := Classical.choose_spec exists_cliffordCircuit_rGate
  obtain ⟨cR, hcR_u, hC_R⟩ := hR
  have hYH := Classical.choose_spec exists_cliffordCircuit_corrYH
  obtain ⟨cYH, hcYH_u, hC_YH⟩ := hYH
  have hEnc := encoderMatrix_exists_circuit z
  set e5 := Classical.choose hEnc
  have hEnc1 := Classical.choose_spec hEnc
  set C_enc5 := Classical.choose hEnc1
  have hEnc2 := Classical.choose_spec hEnc1
  set C_dec5 := Classical.choose hEnc2
  obtain ⟨c₁, c₂, -, hc₂_u, -, hdec5⟩ := Classical.choose_spec hEnc2
  have htwirl : (PostSelClifford.tensorOneQubit
      (twirlCircuit (Classical.choose exists_cliffordCircuit_rGate) 3) (Fin 5)).eval σ =
      RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin rGate 3) (Fin 5) σ :=
    PostSelClifford.eval_tensorOneQubit_eq_tensorMap _ _ _
      (fun τ => eval_twirlCircuit hcR_u hC_R 3 τ) σ
  simp only [circuitRoundT, PostSelClifford.eval, LinearMap.comp_apply,
    PostSelClifford.eval_ofCircuit, PostSelClifford.conjLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [htwirl]
  set τ := RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin rGate 3) (Fin 5) σ
  have hmid : (Clifford.ancillaEmbed e5)ᴴ * (C_dec5.toMatrix * τ * C_dec5.toMatrixᴴ) *
      Clifford.ancillaEmbed e5 =
      (cyclicTransversalFrame.encoderMatrix z)ᴴ * τ * cyclicTransversalFrame.encoderMatrix z := by
    have h1 : (Clifford.ancillaEmbed e5)ᴴ * (C_dec5.toMatrix * τ * C_dec5.toMatrixᴴ) *
        Clifford.ancillaEmbed e5 =
        ((Clifford.ancillaEmbed e5)ᴴ * C_dec5.toMatrix) * τ *
          ((Clifford.ancillaEmbed e5)ᴴ * C_dec5.toMatrix)ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, ← smul_conj_eq hc₂_u ((Clifford.ancillaEmbed e5)ᴴ * C_dec5.toMatrix) τ, ← hdec5,
      Matrix.conjTranspose_conjTranspose]
  have hproj : (cyclicTransversalFrame.encoderMatrix z)ᴴ *
      (cyclic.projector * τ * cyclic.projector) * cyclicTransversalFrame.encoderMatrix z =
      (cyclicTransversalFrame.encoderMatrix z)ᴴ * τ * cyclicTransversalFrame.encoderMatrix z := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc,
      FaceDistillation.conjTranspose_encoderMatrix_mul_projector, Matrix.mul_assoc,
      FaceDistillation.projector_mul_encoderMatrix]
  rw [Matrix.conjTranspose_conjTranspose, hmid, hC_YH, smul_conj_eq hcYH_u,
    RecursiveDistillation.roundT_apply, PostSelClifford.fromQubit_mul,
    PostSelClifford.fromQubit_mul, PostSelClifford.fromQubit_conjTranspose,
    PostSelClifford.fromQubit_toQubit]
  change PostSelClifford.fromQubit corrYH *
      ((cyclicTransversalFrame.encoderMatrix z)ᴴ * τ * cyclicTransversalFrame.encoderMatrix z) *
      (PostSelClifford.fromQubit corrYH)ᴴ =
    PostSelClifford.fromQubit corrYH *
      ((cyclicTransversalFrame.encoderMatrix z)ᴴ * (cyclic.projector * τ * cyclic.projector) *
        cyclicTransversalFrame.encoderMatrix z) *
      (PostSelClifford.fromQubit corrYH)ᴴ
  rw [hproj]

/-- Lift `QRM15.encoder : Matrix (Q15 → F2) F2 ℂ` to `Matrix (Q15 → F2) (Fin 1 → F2) ℂ`. -/
private noncomputable def qrm15Encoder1 : Matrix (Q15 → F2) (Fin 1 → F2) ℂ :=
  QRM15.encoder.submatrix id (fun v => v 0)

private theorem qrm15Encoder1_exists_circuit :
    ∃ (e : Fin QRM15.toStabCode.rank ⊕ Fin 1 ≃ Q15)
      (C_enc C_dec : CliffordCircuit Q15) (c₁ c₂ : ℂ),
      star c₁ * c₁ = 1 ∧ star c₂ * c₂ = 1 ∧
      qrm15Encoder1 = c₁ • (C_enc.toMatrix * Clifford.ancillaEmbed e) ∧
      qrm15Encoder1ᴴ = c₂ • ((Clifford.ancillaEmbed e)ᴴ * C_dec.toMatrix) := by
  have hcard15 : Fintype.card Q15 = 15 := by
    have : Fintype.card (Fin 4 → ZMod 2) = 16 := by simp
    have hsub := Fintype.card_subtype_compl (fun x : Fin 4 → ZMod 2 => x = 0)
    simp only [Fintype.card_unique, this] at hsub
    exact hsub
  have hlog : QRM15.toStabCode.numLogical = 1 := by
    have h := QRM15.toStabCode.rank_add_numLogical
    rw [QRM15.rank_eq, hcard15] at h
    omega
  have hLxH : (Pauli.ofX (1 : Q15 → F2) : Pauli Q15).IsHermitian := by
    rw [GenPauli.isHermitian_iff_mul_self]
    ext1
    · funext i; simp only [GenPauli.mul_x, GenPauli.ofX_x, Pi.add_apply, Pi.one_apply,
        GenPauli.one_x, Pi.zero_apply]; decide
    · simp only [GenPauli.mul_z, GenPauli.ofX_z, add_zero, GenPauli.one_z]
    · simp only [GenPauli.mul_phase, GenPauli.ofX_phase, GenPauli.ofX_z, GenPauli.one_phase]
      rfl
  have hLzH : (Pauli.ofZ (1 : Q15 → F2) : Pauli Q15).IsHermitian := by
    rw [GenPauli.isHermitian_iff_mul_self]
    ext1
    · simp only [GenPauli.mul_x, GenPauli.ofZ_x, add_zero, GenPauli.one_x]
    · funext i; simp only [GenPauli.mul_z, GenPauli.ofZ_z, Pi.add_apply, Pi.one_apply,
        GenPauli.one_z, Pi.zero_apply]; decide
    · simp only [GenPauli.mul_phase, GenPauli.ofZ_phase, GenPauli.ofZ_x, GenPauli.one_phase]
      rfl
  have hLxN : Pauli.ofX (1 : Q15 → F2) ∈ QRM15.toStabCode.normalizer :=
    CSSCode.ofX_mem_normalizer_toStabCode_iff.2 QRM15.one_mem_dual_C_Z
  have hLzN : Pauli.ofZ (1 : Q15 → F2) ∈ QRM15.toStabCode.normalizer :=
    CSSCode.ofZ_mem_normalizer_toStabCode_iff.2 QRM15.one_mem_dual_C_X
  have hanti : Symp.form (Pauli.ofX (1 : Q15 → F2) : Pauli Q15).toSymp
      (Pauli.ofZ (1 : Q15 → F2) : Pauli Q15).toSymp = 1 := by
    simp only [Symp.form_apply, GenPauli.x_toSymp, GenPauli.z_toSymp, GenPauli.ofX_x,
      GenPauli.ofX_z, GenPauli.ofZ_x, GenPauli.ofZ_z, dotProduct_zero]
    simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, hcard15,
      nsmul_eq_mul]
    decide
  have hiso : qrm15Encoder1ᴴ * qrm15Encoder1 = 1 := by
    ext s t
    have h := congrFun (congrFun QRM15.decoder_mul_encoder (s 0)) (t 0)
    simp only [qrm15Encoder1, QRM15.decoder, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.submatrix_apply, id_eq, Matrix.one_apply] at h ⊢
    have hiff : s 0 = t 0 ↔ s = t :=
      ⟨fun h0 => funext fun i => by rw [Subsingleton.elim i 0, h0], fun h0 => congrFun h0 0⟩
    simpa [hiff] using h
  have hrange : LinearMap.range qrm15Encoder1.mulVecLin = QRM15.toStabCode.codeSpace := by
    have hle : LinearMap.range qrm15Encoder1.mulVecLin ≤ QRM15.toStabCode.codeSpace := by
      rintro _ ⟨v, rfl⟩
      have heq : qrm15Encoder1 *ᵥ v = QRM15.encoder *ᵥ (fun a => v (fun _ => a)) := by
        funext y
        simp only [Matrix.mulVec, dotProduct, qrm15Encoder1, Matrix.submatrix_apply, id_eq]
        rw [← Fintype.sum_equiv PostSelClifford.fin1Equiv.symm
          (fun a => QRM15.encoder y a * v (fun _ => a))
          (fun u => QRM15.encoder y (u 0) * v u)
          (fun _ => rfl)]
      rw [Matrix.mulVecLin_apply, heq]
      exact QRM15.encoder_mulVec_mem_codeSpace _
    have hinj : Function.Injective qrm15Encoder1.mulVecLin := by
      intro u v huv
      have := congrArg (qrm15Encoder1ᴴ *ᵥ ·) huv
      simpa [Matrix.mulVec_mulVec, hiso] using this
    have hdim1 : Module.finrank ℂ (LinearMap.range qrm15Encoder1.mulVecLin) = 2 := by
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_pi_fintype,
        Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card]
      simp
    have hdim2 : Module.finrank ℂ QRM15.toStabCode.codeSpace = 2 := by
      rw [QRM15.toStabCode.finrank_codeSpace, hlog, pow_one]
    exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
  have hEX : qrm15Encoder1 * Pauli.toMatrix (Pauli.X (0 : Fin 1)) =
      Pauli.toMatrix (Pauli.ofX (1 : Q15 → F2) : Pauli Q15) * qrm15Encoder1 := by
    ext y t
    have hcol := congrFun (QRM15.toMatrix_ofX_one_mulVec_logicalKet (t 0)) y
    have hL : (qrm15Encoder1 * Pauli.toMatrix (Pauli.X (0 : Fin 1))) y t =
        QRM15.logicalKet (t 0 + 1) y := by
      simp only [Matrix.mul_apply, Pauli.toMatrix_X_apply, mul_ite, mul_one, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, qrm15Encoder1, Matrix.submatrix_apply,
        id_eq, QRM15.encoder, Matrix.of_apply, Pi.add_apply, Pi.single_eq_same]
    have hR : (Pauli.toMatrix (Pauli.ofX (1 : Q15 → F2) : Pauli Q15) * qrm15Encoder1) y t =
        (Pauli.toMatrix (Pauli.ofX (1 : Q15 → F2) : Pauli Q15) *ᵥ QRM15.logicalKet (t 0)) y := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, qrm15Encoder1, QRM15.encoder]
    rw [hL, hR, hcol]
  have hEZ : qrm15Encoder1 * Pauli.toMatrix (Pauli.Z (0 : Fin 1)) =
      Pauli.toMatrix (Pauli.ofZ (1 : Q15 → F2) : Pauli Q15) * qrm15Encoder1 := by
    ext y t
    have hcol := congrFun (QRM15.toMatrix_ofZ_mulVec_logicalKet QRM15.one_mem_dual_C_X (t 0)) y
    have h11 : (1 : Q15 → F2) ⬝ᵥ 1 = 1 := by
      simp only [dotProduct, Pi.one_apply, mul_one, Finset.sum_const, Finset.card_univ, hcard15,
        nsmul_eq_mul]
      decide
    rw [h11, one_mul] at hcol
    have hL : (qrm15Encoder1 * Pauli.toMatrix (Pauli.Z (0 : Fin 1))) y t =
        ((-1 : ℂ) ^ (t 0).val) * QRM15.logicalKet (t 0) y := by
      simp only [Matrix.mul_apply, Pauli.toMatrix_Z_apply, mul_ite, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte, qrm15Encoder1, Matrix.submatrix_apply, id_eq, QRM15.encoder,
        Matrix.of_apply]
      ring
    have hR : (Pauli.toMatrix (Pauli.ofZ (1 : Q15 → F2) : Pauli Q15) * qrm15Encoder1) y t =
        (Pauli.toMatrix (Pauli.ofZ (1 : Q15 → F2) : Pauli Q15) *ᵥ QRM15.logicalKet (t 0)) y := by
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, qrm15Encoder1, QRM15.encoder]
    rw [hL, hR, hcol, Pi.smul_apply, smul_eq_mul]
  exact exists_cliffordCircuit_encoder_one QRM15.toStabCode hlog hLxH hLzH hLxN hLzN hanti
    hiso hrange hEX hEZ

/-- `transversalSdg ι` is a Clifford unitary, hence realized by a `CliffordCircuit ι`. -/
private theorem exists_cliffordCircuit_transversalSdg {ι : Type} [Fintype ι] [DecidableEq ι] :
    ∃ (C : CliffordCircuit ι) (c : ℂ), star c * c = 1 ∧
      C.toMatrix = c • transversalSdg ι := by
  -- `R_{-π/4} = - (R_{π/4})^3`, so `transversalSdg ι` is a product of `S^3` on every site.
  have hfold : ∀ (l : List ι), l.Nodup →
      CliffordCircuit.toMatrix (l.flatMap fun i => [CliffordGate.S i, .S i, .S i]) =
        ((-1 : ℂ) ^ l.length) •
          Matrix.piKron fun i : ι => if i ∈ l then Qubit.rot (-(Real.pi / 4)) else 1 := by
    intro l
    induction l with
    | nil =>
      intro _
      simp [CliffordCircuit.toMatrix, Matrix.piKron_one]
    | cons a l ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, CliffordCircuit.toMatrix,
        ih hnd.2, CliffordGate.toMatrix, Clifford.phaseGate, Clifford.rot, List.length_cons,
        pow_succ]
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_assoc, Matrix.mul_assoc,
        Qubit.onSite_mul, Qubit.onSite_mul, ← Matrix.mul_assoc (Qubit.rot _), rot_pi_div_four_cube,
        show Qubit.onSite a ((-1 : ℂ) • Qubit.rot (-(Real.pi / 4))) =
          (-1 : ℂ) • Qubit.onSite a (Qubit.rot (-(Real.pi / 4))) by
            ext s t; simp [Qubit.onSite_apply],
        Matrix.mul_smul, smul_smul, Qubit.onSite, Matrix.piKron_mul]
      congr 1
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia
        simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1, Function.update_self,
          Matrix.one_mul]
      · simp only [List.mem_cons, hia, false_or, Function.update_of_ne hia, Matrix.mul_one]
  refine ⟨(Finset.univ : Finset ι).toList.flatMap fun i => [.S i, .S i, .S i],
    (-1 : ℂ) ^ (Finset.univ : Finset ι).toList.length, ?_, ?_⟩
  · simp [star_pow, ← mul_pow]
  · rw [hfold _ (Finset.nodup_toList _)]
    congr 1
    unfold transversalSdg
    congr 1
    funext i
    simp only [Finset.mem_toList, Finset.mem_univ, ↓reduceIte]

/-- Exact gate-level circuit for `diagCorr (Clifford.transversalT ι) b`: literally `S` on each
qubit `i` where `b i = 1`, with no global phase. -/
private theorem diagCorr_transversalT_eq_circuit {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : ι → F2) :
    ∃ C : CliffordCircuit ι, C.toMatrix = diagCorr (Clifford.transversalT ι) b := by
  let l : List ι := (Finset.univ.filter fun i : ι => b i = 1).toList
  have hS_t : Qubit.rot (Real.pi / 8) * sigmaX * (Qubit.rot (Real.pi / 8))ᴴ * sigmaX =
      Qubit.rot (Real.pi / 4) := by
    have hconjX : sigmaX * (Qubit.rot (Real.pi / 8))ᴴ * sigmaX = Qubit.rot (Real.pi / 8) := by
      rw [DistillationHilbert.rot_conjTranspose]
      have h01 : (0 : F2) + 1 = 1 := by decide
      have h11 : (1 : F2) + 1 = 0 := by decide
      have hne01 : (0 : F2) ≠ 1 := by decide
      have hne10 : (1 : F2) ≠ 0 := by decide
      ext x y
      simp only [Matrix.mul_apply, F2.sum_eq, Qubit.rot, Matrix.diagonal_apply, sigmaX, xzMat_apply]
      rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
        rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
        simp only [h01, h11, hne01, hne10, ↓reduceIte, zero_mul, mul_zero, add_zero, zero_add,
          mul_one, one_mul, pow_zero, ZMod.val_zero, ZMod.val_one]
      · congr 1; push_cast; ring
      · congr 1; push_cast; ring
    calc Qubit.rot (Real.pi / 8) * sigmaX * (Qubit.rot (Real.pi / 8))ᴴ * sigmaX
        = Qubit.rot (Real.pi / 8) * (sigmaX * (Qubit.rot (Real.pi / 8))ᴴ * sigmaX) := by
            simp [Matrix.mul_assoc]
      _ = Qubit.rot (Real.pi / 8) * Qubit.rot (Real.pi / 8) := by rw [hconjX]
      _ = Qubit.rot (Real.pi / 4) := by
            rw [DistillationHilbert.rot_mul_rot]; congr 1; ring
  have hofX : Pauli.toMatrix (Pauli.ofX b) =
      Matrix.piKron fun i : ι => if b i = 1 then sigmaX else 1 := by
    ext s t
    simp only [Pauli.toMatrix_apply, GenPauli.ofX_x, GenPauli.ofX_z, GenPauli.ofX_phase,
      zero_dotProduct, ZMod.val_zero, pow_zero, one_mul, Matrix.piKron_apply]
    by_cases h : s = t + b
    · subst h
      rw [ite_eq_left rfl]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      rcases F2.eq_zero_or_eq_one (b i) with hi | hi <;>
        simp [hi, sigmaX, xzMat_apply, Matrix.one_apply]
    · rw [ite_eq_right h]
      have hex : ∃ i, s i ≠ t i + b i := by
        by_contra hall
        push Not at hall
        exact h (funext hall)
      obtain ⟨i, hi⟩ := hex
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rcases F2.eq_zero_or_eq_one (b i) with hbi | hbi
      · simp only [hbi, add_zero] at hi
        simp [hbi, hi]
      · simp only [hbi, ↓reduceIte, sigmaX, xzMat_apply, zero_mul, ZMod.val_zero, pow_zero]
        rw [hbi] at hi
        exact ite_eq_right hi
  have hdiag : diagCorr (Clifford.transversalT ι) b =
      Matrix.piKron fun i : ι => if b i = 1 then Qubit.rot (Real.pi / 4) else 1 := by
    rw [diagCorr, Clifford.transversalT, hofX,
      Matrix.piKron_conjTranspose, Matrix.piKron_mul, Matrix.piKron_mul, Matrix.piKron_mul]
    congr 1
    funext i
    rcases F2.eq_zero_or_eq_one (b i) with hi | hi
    · simp only [hi, show (0 : F2) ≠ 1 by decide, ↓reduceIte, Matrix.mul_one,
        DistillationHilbert.rot_conjTranspose, DistillationHilbert.rot_mul_rot_neg]
    · simp only [hi, ↓reduceIte, hS_t]
  have hfold : ∀ (m : List ι), m.Nodup →
      CliffordCircuit.toMatrix (m.map CliffordGate.S) =
        Matrix.piKron fun i : ι => if i ∈ m then Qubit.rot (Real.pi / 4) else 1 := by
    intro m
    induction m with
    | nil => intro _; simp [CliffordCircuit.toMatrix, Matrix.piKron_one]
    | cons a m ih =>
      intro hnd
      rw [List.nodup_cons] at hnd
      simp only [List.map_cons, CliffordCircuit.toMatrix, ih hnd.2, CliffordGate.toMatrix,
        Clifford.phaseGate, Clifford.rot, Qubit.onSite, Matrix.piKron_mul]
      congr 1
      funext i
      by_cases hia : i = a
      · subst hia; simp only [List.mem_cons, true_or, ↓reduceIte, hnd.1, Function.update_self,
          Matrix.one_mul]
      · simp only [List.mem_cons, hia, false_or, Function.update_of_ne hia, Matrix.mul_one]
  refine ⟨l.map CliffordGate.S, ?_⟩
  rw [hfold l (Finset.nodup_toList _), hdiag]
  congr 1
  funext i
  simp only [l, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and]

/-- `blockCNOT Q15` is realized by a `CliffordCircuit (Bool × Q15)`. -/
private theorem exists_cliffordCircuit_blockCNOT :
    ∃ (C : CliffordCircuit (Bool × Q15)) (c : ℂ), star c * c = 1 ∧
      C.toMatrix = c • blockCNOT Q15 :=
  exists_cliffordCircuit_eq_smul
    ⟨⟨blockCNOT Q15, blockCNOT_mem_unitaryGroup⟩, blockCNOT_mem_clifford⟩

private def eDataGen (ι : Type) : ι ⊕ ι ≃ Bool × ι where
  toFun := Sum.elim (fun i => (false, i)) (fun i => (true, i))
  invFun p := if p.1 then Sum.inr p.2 else Sum.inl p.2
  left_inv s := by cases s <;> rfl
  right_inv := fun ⟨b, i⟩ => by cases b <;> rfl

private def eMeasGen (ι : Type) : ι ⊕ ι ≃ Bool × ι where
  toFun := Sum.elim (fun i => (true, i)) (fun i => (false, i))
  invFun p := if p.1 then Sum.inl p.2 else Sum.inr p.2
  left_inv s := by cases s <;> rfl
  right_inv := fun ⟨b, i⟩ => by cases b <;> rfl

private def embFalseGen (ι : Type) : ι ↪ Bool × ι :=
  ⟨fun i => (false, i), fun _ _ h => (Prod.mk.inj h).2⟩

private theorem mapCirc_embFalseGen_eq_onData {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : CliffordCircuit ι) :
    (CliffordRelabel.mapCirc (embFalseGen ι) C).toMatrix = onData C.toMatrix := by
  induction C with
  | nil =>
    ext s t
    simp [CliffordRelabel.mapCirc, CliffordCircuit.toMatrix, onData, Matrix.one_apply]
    have hiff : s = t ↔
        (fun i => s (true, i)) = (fun i => t (true, i)) ∧
        (fun i => s (false, i)) = (fun i => t (false, i)) := by
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨ht, hf⟩; funext ⟨b, i⟩; cases b
        · exact congrFun hf i
        · exact congrFun ht i
    by_cases ht : (fun i => s (true, i)) = (fun i => t (true, i))
    · simp [hiff, ht]
    · simp [hiff, ht]
  | cons g C ih =>
    rw [show CliffordRelabel.mapCirc (embFalseGen ι) (g :: C) =
      CliffordRelabel.mapGate (embFalseGen ι) g :: CliffordRelabel.mapCirc (embFalseGen ι) C from
        rfl,
      CliffordCircuit.toMatrix, CliffordCircuit.toMatrix, ih, onData_mul]
    congr 1
    ext s t
    have hemb : ∀ i : ι, embFalseGen ι i = (false, i) := fun _ => rfl
    cases g with
    | H j =>
      simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.hadamard,
        Qubit.onSite_apply, onData, Matrix.of_apply, hemb]
      have hiff : (∀ p : Bool × ι, p ≠ (false, j) → s p = t p) ↔
          ((fun i => s (true, i)) = (fun i => t (true, i)) ∧
            ∀ i : ι, i ≠ j → s (false, i) = t (false, i)) := by
        constructor
        · intro h
          exact ⟨funext fun i => h (true, i) (by simp),
            fun i hi => h (false, i) (fun he => hi (Prod.mk.inj he).2)⟩
        · rintro ⟨ht, hf⟩ ⟨b, i⟩ hbi
          cases b
          · exact hf i (fun hi => hbi (by subst hi; rfl))
          · exact congrFun ht i
      by_cases ht : (fun i => s (true, i)) = (fun i => t (true, i))
      · simp only [hiff, ht, true_and, ↓reduceIte]
      · simp only [hiff, ht, false_and, ↓reduceIte]
    | S j =>
      simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.phaseGate,
        Clifford.rot, Qubit.onSite_apply, onData, Matrix.of_apply, hemb]
      have hiff : (∀ p : Bool × ι, p ≠ (false, j) → s p = t p) ↔
          ((fun i => s (true, i)) = (fun i => t (true, i)) ∧
            ∀ i : ι, i ≠ j → s (false, i) = t (false, i)) := by
        constructor
        · intro h
          exact ⟨funext fun i => h (true, i) (by simp),
            fun i hi => h (false, i) (fun he => hi (Prod.mk.inj he).2)⟩
        · rintro ⟨ht, hf⟩ ⟨b, i⟩ hbi
          cases b
          · exact hf i (fun hi => hbi (by subst hi; rfl))
          · exact congrFun ht i
      by_cases ht : (fun i => s (true, i)) = (fun i => t (true, i))
      · simp only [hiff, ht, true_and, ↓reduceIte]
      · simp only [hiff, ht, false_and, ↓reduceIte]
    | CNOT c t' hct =>
      simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.cnot,
        onData, Matrix.of_apply, hemb]
      have hiff : s = Function.update t (false, t') (t (false, t') + t (false, c)) ↔
          ((fun i => s (true, i)) = (fun i => t (true, i)) ∧
            (fun i => s (false, i)) =
              Function.update (fun i => t (false, i)) t' (t (false, t') + t (false, c))) := by
        constructor
        · intro h
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · simpa [Function.update_of_ne] using congrFun h (true, i)
          · by_cases hi : i = t'
            · subst hi; simpa using congrFun h (false, i)
            · have hne : (false, i) ≠ (false, t') := fun he => hi (Prod.mk.inj he).2
              simpa [Function.update_of_ne hi, Function.update_of_ne hne] using
                congrFun h (false, i)
        · rintro ⟨ht, hf⟩
          funext ⟨b, i⟩
          cases b
          · by_cases hi : i = t'
            · subst hi; simpa using congrFun hf i
            · have hne : (false, i) ≠ (false, t') := fun he => hi (Prod.mk.inj he).2
              simpa [Function.update_of_ne hi, Function.update_of_ne hne] using congrFun hf i
          · simpa [Function.update_of_ne] using congrFun ht i
      by_cases ht : (fun i => s (true, i)) = (fun i => t (true, i))
      · simp only [hiff, ht, true_and, ↓reduceIte]
      · simp only [hiff, ht, false_and, ↓reduceIte]
    | CZ a b hab =>
      simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Clifford.cz,
        Matrix.diagonal_apply, onData, Matrix.of_apply, hemb]
      have hiff : s = t ↔
          ((fun i => s (true, i)) = (fun i => t (true, i)) ∧
            (fun i => s (false, i)) = (fun i => t (false, i))) := by
        constructor
        · rintro rfl; exact ⟨rfl, rfl⟩
        · rintro ⟨ht, hf⟩; funext ⟨flag, i⟩; cases flag
          · exact congrFun hf i
          · exact congrFun ht i
      by_cases ht : (fun i => s (true, i)) = (fun i => t (true, i))
      · simp only [hiff, ht, true_and, ↓reduceIte]
      · simp only [hiff, ht, false_and, ↓reduceIte]
    | pauli Q =>
      simp only [CliffordRelabel.mapGate, CliffordGate.toMatrix, Pauli.toMatrix_apply,
        CliffordRelabel.extP, onData, Matrix.of_apply]
      have hxf : ∀ (v : ι → F2) (i : ι), Function.extend (embFalseGen ι) v 0 (false, i) = v i :=
        fun v i => CliffordRelabel.extend_apply_emb (embFalseGen ι) v i
      have hxt : ∀ (v : ι → F2) (i : ι), Function.extend (embFalseGen ι) v 0 (true, i) = 0 :=
        fun v i => CliffordRelabel.extend_apply_of_not (embFalseGen ι)
          (fun _ h => Bool.false_ne_true (Prod.mk.inj h).1)
      have hiff : s = t + Function.extend (embFalseGen ι) Q.x 0 ↔
          ((fun i => s (true, i)) = (fun i => t (true, i)) ∧
            (fun i => s (false, i)) = (fun i => t (false, i)) + Q.x) := by
        constructor
        · intro h
          refine ⟨funext fun i => ?_, funext fun i => ?_⟩
          · simpa [Pi.add_apply, hxt] using congrFun h (true, i)
          · simpa [Pi.add_apply, hxf] using congrFun h (false, i)
        · rintro ⟨ht, hf⟩
          funext ⟨flag, i⟩; cases flag
          · simpa [Pi.add_apply, hxf] using congrFun hf i
          · simpa [Pi.add_apply, hxt] using congrFun ht i
      have hdot : Function.extend (embFalseGen ι) Q.z 0 ⬝ᵥ t =
          Q.z ⬝ᵥ (fun i => t (false, i)) := by
        simp only [dotProduct, Fintype.sum_prod_type, Fintype.sum_bool, hxf, hxt,
          zero_mul, Finset.sum_const_zero, zero_add]
      by_cases ht : (fun i => s (true, i)) = (fun i => t (true, i))
      · simp only [hiff, ht, true_and, ↓reduceIte, hdot]
      · simp only [hiff, ht, false_and, ↓reduceIte]

private theorem measKraus_eMeasGen {ι : Type} [Fintype ι] (b : ι → F2) :
    measKraus (eMeasGen ι) b = extractData b := by
  ext x s
  simp only [measKraus, extractData, Matrix.of_apply]
  have hiff : Sum.elim b x ∘ (eMeasGen ι).symm = CSSCode.pair x b := by
    funext ⟨flag, i⟩; cases flag <;> rfl
  rw [hiff]

private theorem extractData_comm_onDataGen {ι : Type} [Fintype ι] [DecidableEq ι]
    (D : Matrix (ι → F2) (ι → F2) ℂ) (b : ι → F2) :
    D * extractData b = extractData b * onData D * ancProj b := by
  ext x s
  rw [ancProj_eq_diagonal, Matrix.mul_diagonal]
  simp only [Matrix.mul_apply, extractData, onData, Matrix.of_apply, mul_ite, mul_one,
    mul_zero, ite_mul, one_mul, zero_mul]
  have hL : ∑ y : ι → F2, (if s = CSSCode.pair y b then D x y else 0) =
      if (fun i => s (true, i)) = b then D x (fun i => s (false, i)) else 0 := by
    by_cases hb : (fun i => s (true, i)) = b
    · rw [ite_eq_left hb]
      have hiff : ∀ y : ι → F2, s = CSSCode.pair y b ↔ y = fun i => s (false, i) := fun y => by
        constructor
        · intro h; funext i; simpa [CSSCode.pair] using (congrFun h (false, i)).symm
        · rintro rfl; funext ⟨flag, i⟩; cases flag
          · rfl
          · simpa [CSSCode.pair] using congrFun hb i
      simp only [hiff, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    · rw [ite_eq_right hb]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hne : s ≠ CSSCode.pair y b := fun h => hb (funext fun i => congrFun h (true, i))
      simp [hne]
  rw [hL]
  by_cases hb : (fun i => s (true, i)) = b
  · rw [ite_eq_left hb, ite_eq_left hb]
    symm
    rw [Finset.sum_eq_single (CSSCode.pair x b)]
    · simp [CSSCode.pair, hb]
    · intro j _ hj
      simp [hj]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp [hb]

/-- Polymorphic gate-level circuit template for a 15-to-1 (`H`-type) round on any qubit index type
`ι`. Proving its semantics polymorphically avoids kernel reduction of concrete `Fintype`s. -/
private noncomputable def roundHCircuitGen {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (C_uT : CliffordCircuit (Fin 1)) (e15 : Fin r ⊕ Fin 1 ≃ ι)
    (C_enc15 C_dec15 C_sdg : CliffordCircuit ι) (C_cnot : CliffordCircuit (Bool × ι))
    (C_corr : (ι → F2) → CliffordCircuit ι) : PostSelClifford ι (Fin 1) :=
  let prepPlusBar : CliffordCircuit (Bool × ι) :=
    CliffordRelabel.mapCirc (embFalseGen ι) (.H (e15 (Sum.inr 0)) :: C_enc15)
  .seq (PostSelClifford.tensorOneQubit (twirlCircuit C_uT 2) ι)
    (.seq (.prepZero (eDataGen ι))
      (.seq (PostSelClifford.ofCircuit prepPlusBar)
        (.seq (PostSelClifford.ofCircuit C_cnot)
          (.measBranch (eMeasGen ι) fun b =>
            .seq (PostSelClifford.ofCircuit (C_corr b))
              (.seq (PostSelClifford.ofCircuit C_sdg)
                (.seq (PostSelClifford.ofCircuit C_dec15)
                  (.postSelZero e15)))))))

private theorem roundHCircuitGen_prep_eq {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (e15 : Fin r ⊕ Fin 1 ≃ ι) (C_enc15 : CliffordCircuit ι)
    (enc : Matrix (ι → F2) F2 ℂ) (c₁ : ℂ) (hc₁_u : star c₁ * c₁ = 1)
    (henc15 : enc.submatrix id (fun v : Fin 1 → F2 => v 0) =
      c₁ • (C_enc15.toMatrix * Clifford.ancillaEmbed e15)) :
    (CliffordRelabel.mapCirc (embFalseGen ι) (.H (e15 (Sum.inr 0)) :: C_enc15)).toMatrix *
        Clifford.ancillaEmbed (eDataGen ι) =
      star c₁ • attachData (enc *ᵥ ketPlus) := by
  have h1 : (Clifford.hadamard (e15 (Sum.inr 0)) *ᵥ (Pi.single (0 : ι → F2) (1 : ℂ))) =
      Clifford.ancillaEmbed e15 *ᵥ (fun v : Fin 1 → F2 => ketPlus (v 0)) := by
    funext y
    simp only [Matrix.mulVec, dotProduct, Clifford.hadamard, Qubit.onSite_apply,
      Pi.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Clifford.ancillaEmbed, Matrix.of_apply, Pi.zero_apply]
    by_cases hy : ∀ i : ι, i ≠ e15 (Sum.inr 0) → y i = 0
    · rw [ite_eq_left hy]
      have hy_eq : y = Sum.elim (0 : Fin r → F2)
          (fun _ : Fin 1 => y (e15 (Sum.inr 0))) ∘ e15.symm := by
        funext k
        cases hk : e15.symm k with
        | inl r' =>
          have hk' : k = e15 (Sum.inl r') := e15.symm_apply_eq.1 hk
          have hne : k ≠ e15 (Sum.inr 0) := by
            rw [hk']; exact fun h => Sum.inl_ne_inr (e15.injective h)
          simp [hy k hne, hk]
        | inr j =>
          have hk' : k = e15 (Sum.inr j) := e15.symm_apply_eq.1 hk
          rw [Subsingleton.elim j 0] at hk'
          simp [hk']
      have hsum : ∑ t : Fin 1 → F2,
          (if y = Sum.elim (0 : Fin r → F2) t ∘ e15.symm then (1 : ℂ) else 0) *
            ketPlus (t 0) = ketPlus (y (e15 (Sum.inr 0))) := by
        have hiff : ∀ t : Fin 1 → F2,
            y = Sum.elim (0 : Fin r → F2) t ∘ e15.symm ↔
              t = fun _ => y (e15 (Sum.inr 0)) := fun t => by
          constructor
          · intro h; funext j; rw [Subsingleton.elim j 0]
            have := congrFun h (e15 (Sum.inr 0))
            simpa using this.symm
          · rintro rfl; exact hy_eq
        simp only [hiff, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
          ↓reduceIte]
      rw [hsum]
      rcases F2.eq_zero_or_eq_one (y (e15 (Sum.inr 0))) with h0 | h0 <;>
        simp [h0, Qubit.hadamard, ketPlus]
    · rw [ite_eq_right hy]
      symm
      refine Finset.sum_eq_zero fun t _ => ?_
      have hne : y ≠ Sum.elim (0 : Fin r → F2) t ∘ e15.symm := fun he => by
        apply hy
        intro i hi
        rw [he, Function.comp_apply]
        cases hsi : e15.symm i with
        | inl r' => rfl
        | inr j =>
          rw [Subsingleton.elim j 0] at hsi
          exact absurd (e15.symm_apply_eq.1 hsi) hi
      simp [hne]
  have hvec : C_enc15.toMatrix *ᵥ (Clifford.hadamard (e15 (Sum.inr 0)) *ᵥ
      Pi.single (0 : ι → F2) (1 : ℂ)) =
      star c₁ • (enc *ᵥ ketPlus) := by
    rw [h1, Matrix.mulVec_mulVec]
    have hsc : C_enc15.toMatrix * Clifford.ancillaEmbed e15 =
        star c₁ • enc.submatrix id (fun v : Fin 1 → F2 => v 0) := by
      rw [henc15, smul_smul, hc₁_u, one_smul]
    rw [hsc, Matrix.smul_mulVec]
    refine congrArg (star c₁ • ·) ?_
    funext y
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply, id_eq]
    rw [← Fintype.sum_equiv PostSelClifford.fin1Equiv.symm
      (fun a => enc y a * ketPlus a)
      (fun v => enc y (v 0) * ketPlus (v 0)) (fun _ => rfl)]
  rw [mapCirc_embFalseGen_eq_onData, CliffordCircuit.toMatrix, CliffordGate.toMatrix]
  ext s y
  rw [Matrix.mul_apply]
  simp only [onData, Clifford.ancillaEmbed, Matrix.of_apply, Matrix.smul_apply,
    attachData, smul_eq_mul]
  have hanc : ∀ t : Bool × ι → F2,
      t = Sum.elim (0 : ι → F2) y ∘ (eDataGen ι).symm ↔
        (fun i => t (false, i)) = 0 ∧ (fun i => t (true, i)) = y := fun t => by
    constructor
    · intro h
      exact ⟨funext fun i => by simpa [eDataGen] using congrFun h (false, i),
        funext fun i => by simpa [eDataGen] using congrFun h (true, i)⟩
    · rintro ⟨hf, ht⟩
      funext ⟨b, i⟩; cases b
      · simpa [eDataGen] using congrFun hf i
      · simpa [eDataGen] using congrFun ht i
  simp_rw [hanc, mul_ite, mul_one, mul_zero]
  have huniq : ∑ t : Bool × ι → F2,
      (if (fun i => t (false, i)) = 0 ∧ (fun i => t (true, i)) = y then
        (if (fun i => s (true, i)) = (fun i => t (true, i)) then
          (C_enc15.toMatrix * Clifford.hadamard (e15 (Sum.inr 0)))
            (fun i => s (false, i)) (fun i => t (false, i))
        else 0)
      else 0) =
      if (fun i => s (true, i)) = y then
        (C_enc15.toMatrix * Clifford.hadamard (e15 (Sum.inr 0))) (fun i => s (false, i)) 0
      else 0 := by
    let t0 : Bool × ι → F2 := fun p => if p.1 then y p.2 else 0
    have hiff : ∀ t : Bool × ι → F2,
        ((fun i => t (false, i)) = 0 ∧ (fun i => t (true, i)) = y) ↔ t = t0 := fun t => by
      constructor
      · rintro ⟨hf, ht⟩; funext ⟨b, i⟩; cases b
        · simpa [t0] using congrFun hf i
        · simpa [t0] using congrFun ht i
      · rintro rfl; exact ⟨rfl, rfl⟩
    simp_rw [hiff]
    rw [Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    rfl
  rw [huniq]
  have hv : (C_enc15.toMatrix * Clifford.hadamard (e15 (Sum.inr 0))) (fun i => s (false, i)) 0 =
      star c₁ * (enc *ᵥ ketPlus) (fun i => s (false, i)) := by
    rw [Matrix.mulVec_mulVec] at hvec
    have h2 := congrFun hvec (fun i => s (false, i))
    simpa [Matrix.mulVec, dotProduct, Pi.single_apply] using h2
  rw [hv]

private theorem roundHCircuitGen_branch_eq {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (e15 : Fin r ⊕ Fin 1 ≃ ι)
    (C_dec15 C_sdg C_corr : CliffordCircuit ι)
    (enc : Matrix (ι → F2) F2 ℂ) (proj : Matrix (ι → F2) (ι → F2) ℂ)
    (hdec_proj : encᴴ * proj = encᴴ)
    (c₂ cSdg : ℂ) (hc₂_u : star c₂ * c₂ = 1) (hcSdg_u : star cSdg * cSdg = 1)
    (hdec15 : (enc.submatrix id (fun v : Fin 1 → F2 => v 0))ᴴ =
      c₂ • ((Clifford.ancillaEmbed e15)ᴴ * C_dec15.toMatrix))
    (hC_sdg : C_sdg.toMatrix = cSdg • transversalSdg ι)
    (b : ι → F2) (hC_corr : C_corr.toMatrix = diagCorr (Clifford.transversalT ι) b)
    (τ : Matrix (ι → F2) (ι → F2) ℂ) :
    (Clifford.ancillaEmbed e15)ᴴ *
      (C_dec15.toMatrix *
        (C_sdg.toMatrix *
          (C_corr.toMatrix *
            (measKraus (eMeasGen ι) b *
              ((blockCNOT ι * attachData (enc *ᵥ ketPlus)) * τ *
                (blockCNOT ι * attachData (enc *ᵥ ketPlus))ᴴ) *
              (measKraus (eMeasGen ι) b)ᴴ) *
            C_corr.toMatrixᴴ) *
          C_sdg.toMatrixᴴ) *
        C_dec15.toMatrixᴴ) *
      (Clifford.ancillaEmbed e15)ᴴᴴ =
    PostSelClifford.fromQubit
      ((encᴴ * proj * transversalSdg ι * extractData b *
          onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
          blockCNOT ι * attachData (enc *ᵥ ketPlus)) * τ *
        (encᴴ * proj * transversalSdg ι * extractData b *
          onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
          blockCNOT ι * attachData (enc *ᵥ ketPlus))ᴴ) := by
  have hsub_mul : ∀ {α β γ δ : Type} [Fintype β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
      (f : δ → α), A.submatrix f id * B = (A * B).submatrix f id := fun A B f => by
    ext i j; rfl
  rw [Matrix.conjTranspose_conjTranspose]
  let K_lhs : Matrix (Fin 1 → F2) (ι → F2) ℂ :=
    (Clifford.ancillaEmbed e15)ᴴ * C_dec15.toMatrix * C_sdg.toMatrix * C_corr.toMatrix *
      measKraus (eMeasGen ι) b * blockCNOT ι * attachData (enc *ᵥ ketPlus)
  let K_base : Matrix F2 (ι → F2) ℂ :=
    encᴴ * proj * transversalSdg ι * extractData b *
      onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
      blockCNOT ι * attachData (enc *ᵥ ketPlus)
  have hK_unit : star (c₂ * star cSdg) * (c₂ * star cSdg) = 1 := by
    calc star (c₂ * star cSdg) * (c₂ * star cSdg)
        = (star c₂ * c₂) * (star cSdg * cSdg) := by simp [mul_comm, mul_left_comm]
      _ = 1 := by rw [hc₂_u, hcSdg_u, mul_one]
  have hK_eq : (c₂ * star cSdg) • K_lhs = K_base.submatrix (fun v : Fin 1 → F2 => v 0) id := by
    dsimp only [K_lhs, K_base]
    rw [hC_sdg, hC_corr, measKraus_eMeasGen b]
    have hmul_sc : (c₂ * star cSdg) •
        ((Clifford.ancillaEmbed e15)ᴴ * C_dec15.toMatrix * (cSdg • transversalSdg ι) *
          diagCorr (Clifford.transversalT ι) b * extractData b * blockCNOT ι *
          attachData (enc *ᵥ ketPlus)) =
        (c₂ • ((Clifford.ancillaEmbed e15)ᴴ * C_dec15.toMatrix)) * transversalSdg ι *
          (diagCorr (Clifford.transversalT ι) b * extractData b) * blockCNOT ι *
          attachData (enc *ᵥ ketPlus) := by
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      congr 1
      calc c₂ * star cSdg * cSdg = c₂ * (star cSdg * cSdg) := by ring
        _ = c₂ := by rw [hcSdg_u, mul_one]
    have hsub : (enc.submatrix id (fun v : Fin 1 → F2 => v 0))ᴴ =
        encᴴ.submatrix (fun v : Fin 1 → F2 => v 0) id := rfl
    rw [hmul_sc, ← hdec15, hsub, extractData_comm_onDataGen]
    simp only [Matrix.mul_assoc]
    rw [hsub_mul]
    refine congrArg
      (fun M : Matrix F2 (ι → F2) ℂ => M.submatrix (fun v : Fin 1 → F2 => v 0) id) ?_
    rw [← Matrix.mul_assoc encᴴ proj, hdec_proj]
  have hfold : (Clifford.ancillaEmbed e15)ᴴ *
      (C_dec15.toMatrix *
        (C_sdg.toMatrix *
          (C_corr.toMatrix *
            (measKraus (eMeasGen ι) b *
              ((blockCNOT ι * attachData (enc *ᵥ ketPlus)) * τ *
                (blockCNOT ι * attachData (enc *ᵥ ketPlus))ᴴ) *
              (measKraus (eMeasGen ι) b)ᴴ) *
            C_corr.toMatrixᴴ) *
          C_sdg.toMatrixᴴ) *
        C_dec15.toMatrixᴴ) *
      Clifford.ancillaEmbed e15 = K_lhs * τ * K_lhsᴴ := by
    dsimp only [K_lhs]
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
  rw [hfold, ← smul_conj_eq hK_unit K_lhs τ, hK_eq]
  have hmul_sub : ∀ {α β γ δ : Type} [Fintype β] (A : Matrix α β ℂ) (B : Matrix β γ ℂ)
      (f : δ → α) (g : δ → γ),
      A.submatrix f id * B.submatrix id g = (A * B).submatrix f g := fun A B f g => by
    ext i j; rfl
  rw [Matrix.conjTranspose_submatrix, hsub_mul, hmul_sub]
  rfl

private theorem eval_roundHCircuitGen {ι : Type} [Fintype ι] [DecidableEq ι] {r : ℕ}
    (C_uT : CliffordCircuit (Fin 1)) (cuT : ℂ) (hcuT_u : star cuT * cuT = 1)
    (hC_uT : C_uT.toMatrix = cuT • PostSelClifford.fromQubit uT)
    (e15 : Fin r ⊕ Fin 1 ≃ ι)
    (C_enc15 C_dec15 C_sdg : CliffordCircuit ι) (C_cnot : CliffordCircuit (Bool × ι))
    (C_corr : (ι → F2) → CliffordCircuit ι)
    (enc : Matrix (ι → F2) F2 ℂ) (proj : Matrix (ι → F2) (ι → F2) ℂ)
    (hdec_proj : encᴴ * proj = encᴴ)
    (c₁ c₂ cCNOT cSdg : ℂ)
    (hc₁_u : star c₁ * c₁ = 1) (hc₂_u : star c₂ * c₂ = 1)
    (hcCNOT_u : star cCNOT * cCNOT = 1) (hcSdg_u : star cSdg * cSdg = 1)
    (henc15 : enc.submatrix id (fun v : Fin 1 → F2 => v 0) =
      c₁ • (C_enc15.toMatrix * Clifford.ancillaEmbed e15))
    (hdec15 : (enc.submatrix id (fun v : Fin 1 → F2 => v 0))ᴴ =
      c₂ • ((Clifford.ancillaEmbed e15)ᴴ * C_dec15.toMatrix))
    (hC_cnot : C_cnot.toMatrix = cCNOT • blockCNOT ι)
    (hC_sdg : C_sdg.toMatrix = cSdg • transversalSdg ι)
    (hC_corr : ∀ b, (C_corr b).toMatrix = diagCorr (Clifford.transversalT ι) b)
    (σ : Matrix (ι → F2) (ι → F2) ℂ) :
    (roundHCircuitGen C_uT e15 C_enc15 C_dec15 C_sdg C_cnot C_corr).eval σ =
      PostSelClifford.fromQubit
        (∑ b : ι → F2,
          let K := encᴴ * proj * transversalSdg ι * extractData b *
            onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
            blockCNOT ι * attachData (enc *ᵥ ketPlus)
          K * RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin uT 2) ι σ * Kᴴ) := by
  let prepPlusBar : CliffordCircuit (Bool × ι) :=
    CliffordRelabel.mapCirc (embFalseGen ι) (.H (e15 (Sum.inr 0)) :: C_enc15)
  have htwirl : (PostSelClifford.tensorOneQubit (twirlCircuit C_uT 2) ι).eval σ =
      RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin uT 2) ι σ :=
    PostSelClifford.eval_tensorOneQubit_eq_tensorMap _ _ _
      (fun τ => eval_twirlCircuit hcuT_u hC_uT 2 τ) σ
  have hprep_eq : prepPlusBar.toMatrix * Clifford.ancillaEmbed (eDataGen ι) =
      star c₁ • attachData (enc *ᵥ ketPlus) :=
    roundHCircuitGen_prep_eq e15 C_enc15 enc c₁ hc₁_u henc15
  simp only [roundHCircuitGen, PostSelClifford.eval, LinearMap.comp_apply, LinearMap.sum_apply,
    PostSelClifford.eval_ofCircuit, PostSelClifford.conjLin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [htwirl]
  set τ := RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin uT 2) ι σ
  have hpref : C_cnot.toMatrix *
      (prepPlusBar.toMatrix * (Clifford.ancillaEmbed (eDataGen ι) * τ *
        (Clifford.ancillaEmbed (eDataGen ι))ᴴ) * prepPlusBar.toMatrixᴴ) *
      C_cnot.toMatrixᴴ =
      (blockCNOT ι * attachData (enc *ᵥ ketPlus)) * τ *
        (blockCNOT ι * attachData (enc *ᵥ ketPlus))ᴴ := by
    have h1 : prepPlusBar.toMatrix * (Clifford.ancillaEmbed (eDataGen ι) * τ *
        (Clifford.ancillaEmbed (eDataGen ι))ᴴ) * prepPlusBar.toMatrixᴴ =
        (prepPlusBar.toMatrix * Clifford.ancillaEmbed (eDataGen ι)) * τ *
          (prepPlusBar.toMatrix * Clifford.ancillaEmbed (eDataGen ι))ᴴ := by
      simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [h1, hprep_eq, smul_conj_eq (by rw [star_star, mul_comm, hc₁_u]),
      hC_cnot, smul_conj_eq hcCNOT_u]
    simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hpref]
  trans (∑ b : ι → F2,
      PostSelClifford.fromQubit
        ((encᴴ * proj * transversalSdg ι * extractData b *
            onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
            blockCNOT ι * attachData (enc *ᵥ ketPlus)) * τ *
          (encᴴ * proj * transversalSdg ι * extractData b *
            onData (diagCorr (Clifford.transversalT ι) b) * ancProj b *
            blockCNOT ι * attachData (enc *ᵥ ketPlus))ᴴ))
  · exact Finset.sum_congr rfl fun b _ =>
      roundHCircuitGen_branch_eq e15 C_dec15 C_sdg (C_corr b) enc proj hdec_proj c₂ cSdg
        hc₂_u hcSdg_u hdec15 hC_sdg b (hC_corr b) τ
  ext u v
  simp only [PostSelClifford.fromQubit, Matrix.sum_apply, Matrix.submatrix_apply]

/-- Bundled gate-level witnesses for `circuitRoundH`, kept opaque to the kernel's unfolding in
`eval_circuitRoundH`. -/
private structure RoundHWitness where
  C_uT : CliffordCircuit (Fin 1)
  cuT : ℂ
  hcuT_u : star cuT * cuT = 1
  hC_uT : C_uT.toMatrix = cuT • PostSelClifford.fromQubit uT
  e15 : Fin QRM15.toStabCode.rank ⊕ Fin 1 ≃ Q15
  C_enc15 : CliffordCircuit Q15
  C_dec15 : CliffordCircuit Q15
  c₁ : ℂ
  c₂ : ℂ
  hc₁_u : star c₁ * c₁ = 1
  hc₂_u : star c₂ * c₂ = 1
  henc15 : QRM15.encoder.submatrix id (fun v : Fin 1 → F2 => v 0) =
    c₁ • (C_enc15.toMatrix * Clifford.ancillaEmbed e15)
  hdec15 : (QRM15.encoder.submatrix id (fun v : Fin 1 → F2 => v 0))ᴴ =
    c₂ • ((Clifford.ancillaEmbed e15)ᴴ * C_dec15.toMatrix)
  C_cnot : CliffordCircuit (Bool × Q15)
  cCNOT : ℂ
  hcCNOT_u : star cCNOT * cCNOT = 1
  hC_cnot : C_cnot.toMatrix = cCNOT • blockCNOT Q15
  C_sdg : CliffordCircuit Q15
  cSdg : ℂ
  hcSdg_u : star cSdg * cSdg = 1
  hC_sdg : C_sdg.toMatrix = cSdg • transversalSdg Q15
  C_corr : (Q15 → F2) → CliffordCircuit Q15
  hC_corr : ∀ b, (C_corr b).toMatrix = diagCorr (Clifford.transversalT Q15) b

private theorem exists_roundHWitness : Nonempty RoundHWitness := by
  obtain ⟨C_uT, cuT, hcuT_u, hC_uT⟩ := exists_cliffordCircuit_uT
  obtain ⟨e15, C_enc15, C_dec15, c₁, c₂, hc₁_u, hc₂_u, henc15, hdec15⟩ :=
    qrm15Encoder1_exists_circuit
  obtain ⟨C_cnot, cCNOT, hcCNOT_u, hC_cnot⟩ := exists_cliffordCircuit_blockCNOT
  obtain ⟨C_sdg, cSdg, hcSdg_u, hC_sdg⟩ := exists_cliffordCircuit_transversalSdg (ι := Q15)
  choose C_corr hC_corr using fun b => diagCorr_transversalT_eq_circuit (ι := Q15) b
  exact ⟨⟨C_uT, cuT, hcuT_u, hC_uT, e15, C_enc15, C_dec15, c₁, c₂, hc₁_u, hc₂_u, henc15, hdec15,
    C_cnot, cCNOT, hcCNOT_u, hC_cnot, C_sdg, cSdg, hcSdg_u, hC_sdg, C_corr, hC_corr⟩⟩

private noncomputable def roundHWitness : RoundHWitness :=
  Classical.choice exists_roundHWitness

/-- **Gate-level Clifford circuit for one 15-to-1 (`H`-type) distillation round**
(Bravyi–Kitaev §VI, Gottesman Protocol 13.2): uniform single-qubit `U_T`-twirls on all 15 inputs,
15 fresh `|0⟩` data ancillas initialized to `|+̄⟩` by `H` and the 15-qubit Clifford encoder,
transversal `CNOT`s into the 15 input magic states, computational-basis `Z` measurement of the 15
input qubits yielding classical outcome `b`, adaptive Clifford correction `S` on `{i | b i = 1}`,
transversal `S†`, inverse 15-qubit Clifford encoder, and `Z`-basis post-selection on `|0^{14}⟩`. -/
noncomputable def circuitRoundH : PostSelClifford Q15 (Fin 1) :=
  roundHCircuitGen roundHWitness.C_uT roundHWitness.e15 roundHWitness.C_enc15
    roundHWitness.C_dec15 roundHWitness.C_sdg roundHWitness.C_cnot roundHWitness.C_corr

private theorem qrm15_encoder_conjTranspose_mul_projector :
    QRM15.encoderᴴ * QRM15.toStabCode.projector = QRM15.encoderᴴ := by
  have hpe : QRM15.toStabCode.projector * QRM15.encoder = QRM15.encoder := by
    apply Matrix.ext_col; intro a
    change QRM15.toStabCode.projector *ᵥ QRM15.logicalKet a = QRM15.logicalKet a
    rw [QRM15.toStabCode.projector_eq_projMatrix]
    exact QRM15.toStabCode.codeSpace.projMatrix_mulVec_of_mem
      (QRM15.logicalKet_mem_codeSpace a)
  rw [QRM15.toStabCode.projector_eq_projMatrix,
    ← QRM15.toStabCode.codeSpace.conjTranspose_projMatrix,
    ← Matrix.conjTranspose_mul, ← QRM15.toStabCode.projector_eq_projMatrix, hpe]

private theorem eval_circuitRoundH_step1 (σ : Matrix (Q15 → F2) (Q15 → F2) ℂ) :
    circuitRoundH.eval σ =
      PostSelClifford.fromQubit
        (∑ b : Q15 → F2,
          let K := QRM15.encoderᴴ * QRM15.toStabCode.projector * transversalSdg Q15 *
            extractData b * onData (diagCorr (Clifford.transversalT Q15) b) * ancProj b *
            blockCNOT Q15 * attachData (QRM15.encoder *ᵥ ketPlus)
          K * RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin uT 2) Q15 σ *
            Kᴴ) := by
  have hdef : circuitRoundH = roundHCircuitGen roundHWitness.C_uT roundHWitness.e15
      roundHWitness.C_enc15 roundHWitness.C_dec15 roundHWitness.C_sdg
      roundHWitness.C_cnot roundHWitness.C_corr := rfl
  rw [hdef]
  exact eval_roundHCircuitGen roundHWitness.C_uT roundHWitness.cuT roundHWitness.hcuT_u
    roundHWitness.hC_uT roundHWitness.e15 roundHWitness.C_enc15 roundHWitness.C_dec15
    roundHWitness.C_sdg roundHWitness.C_cnot roundHWitness.C_corr
    QRM15.encoder QRM15.toStabCode.projector qrm15_encoder_conjTranspose_mul_projector
    roundHWitness.c₁ roundHWitness.c₂ roundHWitness.cCNOT roundHWitness.cSdg
    roundHWitness.hc₁_u roundHWitness.hc₂_u roundHWitness.hcCNOT_u roundHWitness.hcSdg_u
    roundHWitness.henc15 roundHWitness.hdec15 roundHWitness.hC_cnot roundHWitness.hC_sdg
    roundHWitness.hC_corr σ

theorem eval_circuitRoundH (σ : Matrix (Q15 → F2) (Q15 → F2) ℂ) :
    circuitRoundH.eval σ = PostSelClifford.fromQubit (RecursiveDistillation.roundH σ) := by
  rw [eval_circuitRoundH_step1 σ]
  refine congrArg PostSelClifford.fromQubit ?_
  have hround : RecursiveDistillation.roundH σ =
      ∑ b : Q15 → F2, protocol132Kraus b *
        RecursiveDistillation.tensorMap (RecursiveDistillation.powAvgLin uT 2) Q15 σ *
        (protocol132Kraus b)ᴴ := by
    unfold RecursiveDistillation.roundH
    simp only [LinearMap.coe_mk, AddHom.coe_mk]
  rw [hround]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hK : QRM15.encoderᴴ * QRM15.toStabCode.projector * transversalSdg Q15 * extractData b *
      onData (diagCorr (Clifford.transversalT Q15) b) * ancProj b * blockCNOT Q15 *
      attachData (QRM15.encoder *ᵥ ketPlus) = protocol132Kraus b := by
    rw [protocol132Kraus, QRM15.decoder]
  dsimp only
  rw [hK]

end Rounds

/-! ### Part 5: Recursive `r`-level gate-level Clifford circuits and Bravyi–Kitaev Theorems 1 & 2 -/

section RecursiveCircuits

open RecursiveDistillation MagicUniversality FaceDistillation MagicTwirl FiveQubit513
  DistillationHilbert QRM15 BravyiKitaevThresholds Universality
open scoped Matrix.Norms.L2Operator

/-- Splitting `(Fin (r + 1) → ν)` into the leading index `ν` and the remaining `Fin r → ν`. -/
private def funFinSuccEquiv (ν : Type) (r : ℕ) : (Fin (r + 1) → ν) ≃ ν × (Fin r → ν) where
  toFun f := (f 0, fun i => f i.succ)
  invFun p := Fin.cons p.1 p.2
  left_inv f := by
    funext i
    refine Fin.cases ?_ ?_ i <;> simp
  right_inv p := by
    ext
    · simp
    · simp

/-- **Recursive `r`-level gate-level Clifford circuit** on `|ν|^r` input qubits (`Fin r → ν`),
built from a single-round gate-level circuit `p : PostSelClifford ν (Fin 1)` by sequential
block compilation (`tensorCircuit`). -/
noncomputable def recursiveCircuit {ν : Type} [Fintype ν] [DecidableEq ν]
    (p : PostSelClifford ν (Fin 1)) : (r : ℕ) → PostSelClifford (Fin r → ν) (Fin 1)
  | 0 => .reindex
      { toFun := fun _ => 0
        invFun := fun _ => Fin.elim0
        left_inv := fun _ => Subsingleton.elim _ _
        right_inv := fun _ => Subsingleton.elim _ _ }
  | r + 1 =>
      .seq (.reindex (funFinSuccEquiv ν r))
        (.seq (PostSelClifford.tensorCircuit (recursiveCircuit p r) ν)
          (.seq (.reindex (Equiv.prodUnique ν (Fin 1)))
            p))

/-- The `r`-level gate-level Clifford circuit applied to `ρ^{⊗ |ν|^r}` equals `protocol Φ r`
applied to `inputPow ρ r` (under the 1-qubit identification `fromQubit`). -/
theorem eval_recursiveCircuit_piKron {ν : Type} [Fintype ν] [DecidableEq ν]
    (p : PostSelClifford ν (Fin 1)) (Φ : Matrix (ν → F2) (ν → F2) ℂ →ₗ[ℂ] Matrix F2 F2 ℂ)
    (hp : ∀ σ, p.eval σ = PostSelClifford.fromQubit (Φ σ))
    (ρ : Matrix F2 F2 ℂ) (r : ℕ) :
    (recursiveCircuit p r).eval (Matrix.piKron fun _ : Fin r → ν => ρ) =
      PostSelClifford.fromQubit (protocol Φ r (inputPow ρ r)) := by
  induction r with
  | zero =>
    ext s t
    simp only [recursiveCircuit, PostSelClifford.eval, PostSelClifford.conjLin, LinearMap.coe_mk,
      AddHom.coe_mk, PostSelClifford.reindexMat_conj_apply, piKron_apply,
      PostSelClifford.fromQubit, Matrix.submatrix_apply, protocol, inputPow]
    rw [Finset.prod_eq_single (Fin.elim0 : Fin 0 → ν)]
    · rfl
    · intro x _ hx; exact absurd (Subsingleton.elim x _) hx
    · intro h; exact absurd (Finset.mem_univ _) h
  | succ r ih =>
    have hsplit : (PostSelClifford.conjLin (reindexMat (funFinSuccEquiv ν r)))
        (Matrix.piKron fun _ : Fin (r + 1) → ν => ρ) =
        PostSelClifford.flatPiKron
          (fun _ : ν => Matrix.piKron fun _ : Fin r → ν => ρ) := by
      ext s t
      change (reindexMat (funFinSuccEquiv ν r) * (Matrix.piKron fun _ : Fin (r + 1) → ν => ρ) *
        (reindexMat (funFinSuccEquiv ν r))ᴴ) s t = _
      rw [PostSelClifford.reindexMat_conj_apply]
      simp only [piKron_apply, PostSelClifford.flatPiKron, Matrix.of_apply, Function.comp_apply]
      rw [← Fintype.prod_equiv (funFinSuccEquiv ν r).symm
        (fun q : ν × (Fin r → ν) => ρ (s q) (t q))
        (fun f : Fin (r + 1) → ν => ρ (s (funFinSuccEquiv ν r f)) (t (funFinSuccEquiv ν r f)))
        (fun q => by simp),
        Fintype.prod_prod_type]
    have hjoin : (PostSelClifford.conjLin (reindexMat (Equiv.prodUnique ν (Fin 1))))
        (PostSelClifford.flatPiKron
          (fun _ : ν => PostSelClifford.fromQubit (protocol Φ r (inputPow ρ r)))) =
        Matrix.piKron (fun _ : ν => protocol Φ r (inputPow ρ r)) := by
      ext s t
      change (reindexMat (Equiv.prodUnique ν (Fin 1)) *
        PostSelClifford.flatPiKron
          (fun _ : ν => PostSelClifford.fromQubit (protocol Φ r (inputPow ρ r))) *
        (reindexMat (Equiv.prodUnique ν (Fin 1)))ᴴ) s t = _
      rw [PostSelClifford.reindexMat_conj_apply]
      simp [PostSelClifford.flatPiKron, PostSelClifford.fromQubit, piKron_apply]
    simp only [recursiveCircuit, PostSelClifford.eval, LinearMap.comp_apply]
    rw [hsplit, PostSelClifford.eval_tensorCircuit_flatPiKron]
    have hfn : (fun _ : ν => (recursiveCircuit p r).eval (Matrix.piKron fun _ : Fin r → ν => ρ)) =
        (fun _ : ν => PostSelClifford.fromQubit (protocol Φ r (inputPow ρ r))) :=
      funext fun _ => ih
    rw [hfn, hjoin, hp]
    change PostSelClifford.fromQubit (Φ (Matrix.piKron fun _ : ν => protocol Φ r (inputPow ρ r))) =
      PostSelClifford.fromQubit
        (Φ (tensorMap (protocol Φ r) ν (Matrix.piKron fun _ : ν => inputPow ρ r)))
    rw [tensorMap_piKron]

/-- The `r`-level gate-level post-selected Clifford circuit for Bravyi–Kitaev `T`-type
five-to-one distillation on `5^r` qubits (`Fin r → Fin 5`). -/
noncomputable def circuitProtocolT (z : cyclicTransversalFrame.ZeroState) (r : ℕ) :
    PostSelClifford (Fin r → Fin 5) (Fin 1) :=
  recursiveCircuit (circuitRoundT z) r

/-- The `r`-level gate-level post-selected Clifford circuit for Bravyi–Kitaev `H`-type
fifteen-to-one distillation on `15^r` qubits (`Fin r → Q15`). -/
noncomputable def circuitProtocolH (r : ℕ) :
    PostSelClifford (Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0}) (Fin 1) :=
  recursiveCircuit circuitRoundH r

theorem eval_circuitProtocolT (z : cyclicTransversalFrame.ZeroState)
    (ρ : Matrix F2 F2 ℂ) (r : ℕ) :
    (circuitProtocolT z r).eval (Matrix.piKron fun _ : Fin r → Fin 5 => ρ) =
      PostSelClifford.fromQubit (protocol (roundT z) r (inputPow ρ r)) :=
  eval_recursiveCircuit_piKron (circuitRoundT z) (roundT z) (eval_circuitRoundT z) ρ r

theorem eval_circuitProtocolH (ρ : Matrix F2 F2 ℂ) (r : ℕ) :
    (circuitProtocolH r).eval
        (Matrix.piKron fun _ : Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0} => ρ) =
      PostSelClifford.fromQubit (protocol roundH r (inputPow ρ r)) :=
  eval_recursiveCircuit_piKron circuitRoundH roundH eval_circuitRoundH ρ r

/-- **Bravyi–Kitaev Theorem 1 as an explicit gate-level post-selected Clifford circuit on `5^r`
qubits** (quant-ph/0403025v2, Theorem 1 and §IV): for any one-qubit state `ρ` of trace `1` with
`F_T(ρ)² = ⟨T₀|ρ|T₀⟩ > (1 + √(3/7)) / 2`, the `r`-level gate-level Clifford circuit
`circuitProtocolT z r` on `ρ^{⊗ 5^r}` accepts with positive probability for every `r`, and its
normalized accepted output tends to `|T₀⟩⟨T₀|`. -/
theorem bk_theorem1_cliffordCircuit (z : cyclicTransversalFrame.ZeroState)
    {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε)
    (h0 : 0 ≤ ε) (hF : (1 + Real.sqrt (3 / 7)) / 2 < 1 - ε) :
    (∀ r, ∃ a : ℝ, 0 < a ∧
        ((circuitProtocolT z r).eval (Matrix.piKron fun _ : Fin r → Fin 5 => ρ)).trace = a) ∧
      Tendsto (fun r =>
        let out := FaceDistillation.toQubit
          ((circuitProtocolT z r).eval (Matrix.piKron fun _ : Fin r → Fin 5 => ρ))
        out.trace⁻¹ • out) atTop (𝓝 projRPlus) := by
  obtain ⟨hpos, hlim⟩ := bk_theorem1_protocol z hρ hε h0 hF
  refine ⟨fun r => ?_, ?_⟩
  · obtain ⟨a, ha, htr⟩ := hpos r
    exact ⟨a, ha, by rw [eval_circuitProtocolT, PostSelClifford.trace_fromQubit, htr]⟩
  · refine hlim.congr fun r => ?_
    simp only [eval_circuitProtocolT, PostSelClifford.toQubit_fromQubit]

/-- **Bravyi–Kitaev Theorem 1 end-to-end universality from the gate-level Clifford circuit on `5^r`
qubits** (quant-ph/0403025v2, Theorem 1, §§III–IV): for every register `ι`, unitary `U`, and
`δ > 0`, there exist a Clifford-plus-walk gate list `gs`, walk budget `K`, and level `R` such that
for every `r ≥ R`, the gate-level post-selected Clifford circuit `circuitProtocolT z r` on
`ρ^{⊗ 5^r}` accepts with positive probability and the channel implemented with its converted
normalized accepted output approximates `X ↦ U X U†` within `δ ‖X‖`. -/
theorem bk_theorem1_cliffordCircuit_universal {ι : Type} [Fintype ι] [DecidableEq ι]
    (z : cyclicTransversalFrame.ZeroState) {ρ : Matrix F2 F2 ℂ}
    (hρ : ρ.trace = 1) {ε : ℝ} (hε : (projRPlus * ρ).trace = 1 - ε) (h0 : 0 ≤ ε)
    (hF : (1 + Real.sqrt (3 / 7)) / 2 < 1 - ε) (U : Matrix.unitaryGroup (ι → F2) ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (gs : List (GateW ι)) (K R : ℕ), ∀ r ≥ R,
      let out := FaceDistillation.toQubit
        ((circuitProtocolT z r).eval (Matrix.piKron fun _ : Fin r → Fin 5 => ρ))
      (∃ a : ℝ, 0 < a ∧ out.trace = a) ∧
      ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
        ‖runW (resource (out.trace⁻¹ • out)) K gs X - U.val * X * U.valᴴ‖ ≤ δ * ‖X‖ := by
  obtain ⟨gs, K, R, h⟩ := bk_theorem1_universal z hρ hε h0 hF U hδ
  refine ⟨gs, K, R, fun r hr => ?_⟩
  have h1 := h r hr
  simpa only [eval_circuitProtocolT, PostSelClifford.toQubit_fromQubit, distilledT] using h1

/-- **Bravyi–Kitaev Theorem 2 as an explicit gate-level post-selected Clifford circuit on `15^r`
qubits** (quant-ph/0403025v2, Theorem 2 and §VI): for any one-qubit state `ρ` of trace `1` with
`⟨T|ρ|T⟩ = 1 - ε` and `0 ≤ ε < bk15Threshold`, the `r`-level gate-level Clifford circuit
`circuitProtocolH r` on `ρ^{⊗ 15^r}` accepts with positive probability for every `r`, and its
normalized accepted output tends to `|T⟩⟨T|`. -/
theorem bk_theorem2_cliffordCircuit {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star GateTeleportation.magicStateT ⬝ᵥ (ρ *ᵥ GateTeleportation.magicStateT) = 1 - ε)
    (h0 : 0 ≤ ε) (hth : ε < bk15Threshold) :
    (∀ r, ∃ a : ℝ, 0 < a ∧
        ((circuitProtocolH r).eval
          (Matrix.piKron fun _ : Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0} => ρ)).trace = a) ∧
      Tendsto (fun r =>
        let out := FaceDistillation.toQubit
          ((circuitProtocolH r).eval
            (Matrix.piKron fun _ : Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0} => ρ))
        out.trace⁻¹ • out) atTop (𝓝 (ketBra GateTeleportation.magicStateT)) := by
  obtain ⟨hpos, hlim⟩ := bk_theorem2_protocol hρ hε h0 hth
  refine ⟨fun r => ?_, ?_⟩
  · obtain ⟨a, ha, htr⟩ := hpos r
    exact ⟨a, ha, by rw [eval_circuitProtocolH, PostSelClifford.trace_fromQubit, htr]⟩
  · refine hlim.congr fun r => ?_
    simp only [eval_circuitProtocolH, PostSelClifford.toQubit_fromQubit]

/-- **Bravyi–Kitaev Theorem 2 end-to-end universality from the gate-level Clifford circuit on
`15^r` qubits** (quant-ph/0403025v2, Theorem 2, §§III and VI): for every register `ι`, unitary `U`,
and `δ > 0`, there exist a Clifford+`T` gate list `gs` and level `R` such that for every `r ≥ R`,
the gate-level post-selected Clifford circuit `circuitProtocolH r` on `ρ^{⊗ 15^r}` accepts with
positive probability and the channel implemented with its normalized accepted output approximates
`X ↦ U X U†` within `δ ‖X‖`. -/
theorem bk_theorem2_cliffordCircuit_universal {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star GateTeleportation.magicStateT ⬝ᵥ (ρ *ᵥ GateTeleportation.magicStateT) = 1 - ε)
    (h0 : 0 ≤ ε) (hth : ε < bk15Threshold) (U : Matrix.unitaryGroup (ι → F2) ℂ) {δ : ℝ}
    (hδ : 0 < δ) :
    ∃ (gs : List (CliffordTGate ι)) (R : ℕ), ∀ r ≥ R,
      let out := FaceDistillation.toQubit
        ((circuitProtocolH r).eval
          (Matrix.piKron fun _ : Fin r → {x : Fin 4 → ZMod 2 // x ≠ 0} => ρ))
      (∃ a : ℝ, 0 < a ∧ out.trace = a) ∧
      ∀ X : Matrix (ι → F2) (ι → F2) ℂ,
        ‖run (out.trace⁻¹ • out) gs X - U.val * X * U.valᴴ‖ ≤ δ * ‖X‖ := by
  obtain ⟨gs, R, h⟩ := bk_theorem2_universal hρ hε h0 hth U hδ
  refine ⟨gs, R, fun r hr => ?_⟩
  have h1 := h r hr
  simpa only [eval_circuitProtocolH, PostSelClifford.toQubit_fromQubit, distilledH] using h1

end RecursiveCircuits

end DistillationCircuit
