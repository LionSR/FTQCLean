/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCliffordTeleport
import FTQCLean.FT.HilbertCliffordMeasurement

/-!
# From the product code to the blocks: Theorem 13.2 and Figure 13.5 with per-block filters

`FTQCLean.FT.HilbertCliffordTeleport` proves Theorem 13.2 across `m` blocks of a stabilizer code
`S` (`PauliFrame.ECCircuit.teleCircuit_blocks_isFTGate`) by viewing the blocks as one block of the
product code `S.blockPower (Fin m)` on the qubits `Fin m × ι`: its filters count the errors on
all blocks together, and its ideal decoder is that of the product code. Definition 10.5
(`QCode.FTProtocol`) asks for the multi-block gate properties of eqs. (10.12) and (10.14)
(`QCode.IdealDecoder.IsFTBlockGate`): a separate filter `Π_{r a}` and a separate ideal decoder
on every block `a`. This file proves that the product-code properties imply the per-block ones,
and deduces Theorem 13.2 across blocks and the logical `CNOT` between two blocks of every
stabilizer code in the form required by Definition 10.5.

## The bridge

Regroup the qubits `B × ι` into `B` blocks of the qubits `ι` (`QCode.qubitBlocks`). Let `D` be
an ideal decoder of a code `C` on `ι`, and `Dp` an ideal decoder of a code on `B × ι` whose
encoder is, up to a nonzero scalar, the product `⨂_a enc` of the encoders of `D` on the blocks
(`henc`). Then (`QCode.IdealDecoder.isFTBlockGate_of_isFTGate`): every branch satisfying the
product-code GPP and GCP for a unitary logical gate `U` with `s` faults satisfies the per-block
GPP and GCP (`IsFTBlockGate`) with `s` faults. The proof:
* an error on at most `r a` qubits of every block `a` is an error on at most `∑ a, r a` qubits
  (`QCode.submatrix_mem_siteErrors_of_mem_blockErrors`), and an error on at most `R` qubits is an
  error on at most `R` qubits of every block (`QCode.submatrix_symm_mem_blockErrors`); so the
  per-block filtered states pass the product filter of `∑ a, r a`, and the product filtered
  states of `R` pass the per-block filters `R`;
* by the product GCP, the output of a corrupted encoder `op E enc` has decoder amplitudes
  proportional to `U`; by `QCode.IdealDecoder.exists_eq_mul_enc` it is then `G enc U` for an
  error `G` on at most `∑ a, r a + s` qubits, and the per-block decoders map `G enc U` to a
  multiple of `U` (eqs. (11.4)–(11.7)).

## The encoder of `m` blocks

For a logical frame `L` of `S` with encoded zero state `z`, the product encoder
`(⨂_b enc_L)` (`StabCode.LogicalFrame.blockPowerEnc`) intertwines every Pauli operator of the
logical qubits `B × lam` with its image under any logical frame of `S.blockPower B` whose logical
operators are those of `L` placed in the blocks, such as `StabCode.LogicalFrame.blockPower`
(`toMatrix_toHom_mul_blockPowerEnc`). It is the encoder of such a frame for the encoded zero
state `blockPowerZeroState` (`encoderMatrix_blockPowerZeroState`), and the encoder for any other
encoded zero state differs by a phase (`exists_encoderMatrix_eq_smul_blockPowerEnc`).

## Main statements

* `QCode.IdealDecoder.isFTBlockGate_of_isFTGate`: **the bridge** from the product-code
  `IsFTGate` to the per-block `IsFTBlockGate`.
* `StabCode.LogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc`: the encoder of every frame
  of `m` blocks built from a single-block frame is the product encoder up to a phase.
* `StabCode.Frame.exists_blockPower_frame`: such frames of least weight exist.
* `PauliFrame.ECCircuit.teleCircuit_blocks_isFTBlockGate` (**Theorem 13.2 across blocks, per
  block**): the teleportation gadget of every logical Clifford unitary on `m` blocks of every
  stabilizer code is a fault-tolerant `m`-block gate gadget in the sense of
  `QCode.IdealDecoder.IsFTBlockGate`, under arbitrary CP faults at the locations of a fault path.
* `PauliFrame.ECCircuit.teleCircuit_crossCNOT_isFTBlockGate` (**Figure 13.5, per block**): the
  logical `CNOT` from the logical qubit `j` of block `0` to the logical qubit `j'` of block `1`.

## Restrictions

The ancilla of the teleportation gadget is the ideal encoded state followed by a fault location
on each qubit, as in `FTQCLean.FT.HilbertCliffordTeleport`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.10 and 10.11 (eqs. (10.12), (10.14)), Theorem 13.2 and Figure 13.5,
Proposition 11.1 (eqs. (11.1), (11.4)–(11.7)), Section 11.2.2.
-/

open Matrix

namespace QCode

/-! ### Regrouping the qubits into blocks -/

section Reindex

/-- The regrouping of the configurations of the qubits `B × ι` into the configurations of `B`
blocks of the qubits `ι`. -/
abbrev qubitBlocks (B ι : Type) : (B × ι → F2) ≃ (B → ι → F2) :=
  ManyBody.prodBlockConfigEquiv fun _ : B × ι => F2

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

/-- **An error on at most `r a` qubits of every block `a` is an error on at most `∑ a, r a`
qubits** (eq. (11.1)). -/
theorem submatrix_mem_siteErrors_of_mem_blockErrors {r : B → ℕ}
    {E : Matrix (B → ι → F2) (B → ι → F2) ℂ} (hE : E ∈ blockErrors (fun _ : ι => F2) r) :
    E.submatrix (qubitBlocks B ι) (qubitBlocks B ι) ∈
      ManyBody.weightAtMostOperators (fun _ : B × ι => F2) (∑ a, r a) := by
  classical
  let φ : Matrix (B → ι → F2) (B → ι → F2) ℂ →ₗ[ℂ] Matrix (B × ι → F2) (B × ι → F2) ℂ :=
    { toFun := fun M => M.submatrix (qubitBlocks B ι) (qubitBlocks B ι)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h : blockErrors (B := B) (fun _ : ι => F2) r ≤
      (ManyBody.weightAtMostOperators (fun _ : B × ι => F2) (∑ a, r a)).comap φ := by
    refine blockErrors_le_of_forall fun S hS e he => ?_
    let T : Finset (B × ι) :=
      Finset.univ.biUnion fun a => (S a).map ⟨fun i => (a, i), Prod.mk_right_injective a⟩
    have hT : ∀ p, p ∈ T ↔ p.2 ∈ S p.1 := by
      rintro ⟨a, i⟩
      simp [T]
    have hcard : T.card ≤ ∑ a, r a :=
      (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun a _ => by
        rw [Finset.card_map]; exact hS a)
    change (Matrix.piKronecker fun a => Matrix.piKronecker (e a)).submatrix (qubitBlocks B ι)
      (qubitBlocks B ι) ∈ ManyBody.weightAtMostOperators (fun _ : B × ι => F2) (∑ a, r a)
    have heq : (Matrix.piKronecker fun a => Matrix.piKronecker (e a)).submatrix (qubitBlocks B ι)
        (qubitBlocks B ι) = Matrix.piKronecker fun p : B × ι => if p ∈ T then e p.1 p.2 else 1 := by
      rw [Matrix.piKronecker_prod (fun p : B × ι => if p ∈ T then e p.1 p.2 else 1)]
      congr 2
      funext a
      congr 1
      funext i
      split_ifs with h
      · rfl
      · exact he a i fun hi => h ((hT _).2 hi)
    rw [heq]
    exact ((show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ T then _ else 1) T from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right
            hi)).mem_weightAtMostOperators
            hcard
  exact h hE

/-- **An error on at most `R` qubits is an error on at most `R` qubits of every block.** -/
theorem submatrix_symm_mem_blockErrors {R : ℕ} {E : Matrix (B × ι → F2) (B × ι → F2) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators (fun _ : B × ι => F2) R) :
    E.submatrix (qubitBlocks B ι).symm (qubitBlocks B ι).symm ∈
      blockErrors (B := B) (fun _ : ι => F2) (fun _ => R) := by
  classical
  let φ : Matrix (B × ι → F2) (B × ι → F2) ℂ →ₗ[ℂ] Matrix (B → ι → F2) (B → ι → F2) ℂ :=
    { toFun := fun M => M.submatrix (qubitBlocks B ι).symm (qubitBlocks B ι).symm
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have h := mem_span_piKron_of_mem_siteErrors hE
  refine (Submodule.span_le (p := (blockErrors (B := B) (fun _ : ι => F2)
    (fun _ => R)).comap φ)).mpr ?_ h
  rintro _ ⟨S, hS, b, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap]
  change (Matrix.piKronecker fun p : B × ι => if p ∈ S then b p else 1).submatrix
    (qubitBlocks B ι).symm (qubitBlocks B ι).symm ∈
      blockErrors (B := B) (fun _ : ι => F2) (fun _ => R)
  rw [Matrix.piKronecker_prod, Matrix.submatrix_submatrix]
  simp only [Equiv.self_comp_symm, Matrix.submatrix_id_id]
  refine piKron_mem_blockErrors fun a => ?_
  let Sa : Finset ι := Finset.univ.filter fun i => (a, i) ∈ S
  have hSa : Sa.card ≤ R := by
    refine le_trans ?_ hS
    rw [← Finset.card_map ⟨fun i => (a, i), Prod.mk_right_injective a⟩]
    refine Finset.card_le_card fun p hp => ?_
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Sa,
      Function.Embedding.coeFn_mk] at hp
    obtain ⟨i, hi, rfl⟩ := hp
    exact hi
  have heq : (Matrix.piKronecker fun i : ι => if (a, i) ∈ S then b (a, i) else 1) =
      Matrix.piKronecker fun i : ι => if i ∈ Sa then b (a, i) else 1 := by
    congr 1
    funext i
    simp [Sa]
  rw [heq]
  exact ((show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ Sa then _ else 1) Sa from
      ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right
          hi)).mem_weightAtMostOperators
          hSa

end Reindex

/-! ### The bridge: product-code gate properties imply the per-block gate properties -/

namespace IdealDecoder

variable {B ι lam : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype lam]
  [DecidableEq lam] {C : QCode (ι → F2)} {Cp : QCode (B × ι → F2)} {t : ℕ}

/-- **The product filters and the per-block filters** (eqs. (10.12), (11.1)): with an encoder of
the product code equal to a nonzero multiple of the product of the block encoders, a state
passing the filters `r a` on the blocks `a` passes the product filter `∑ a, r a`. -/
theorem comp_mem_filterSpace_of_mem_blockFilterSpace (D : IdealDecoder (X := fun _ : ι => F2) C t
    (lam → F2)) (Dp : IdealDecoder (X := fun _ : B × ι => F2) Cp t (B × lam → F2)) {c : ℂ}
    (hc : c ≠ 0) (henc : Dp.enc.toMatrix =
      c • (blockEnc D.enc B).submatrix (qubitBlocks B ι) (qubitBlocks B lam))
    {r : B → ℕ} {ψ : (B → ι → F2) → ℂ} (hψ : ψ ∈ blockFilterSpace C r) :
    ψ ∘ qubitBlocks B ι ∈ filterSpace (X := fun _ : B × ι => F2) Cp (∑ a, r a) := by
  rw [blockFilterSpace_eq_errorRange D.enc] at hψ
  have h : errorRange (blockEnc D.enc B) (blockErrors (fun _ : ι => F2) r) ≤
      (filterSpace (X := fun _ : B × ι => F2) Cp (∑ a, r a)).comap
        (LinearMap.funLeft ℂ ℂ (qubitBlocks B ι)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, x, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, show ∀ w : (B → ι → F2) → ℂ,
      LinearMap.funLeft ℂ ℂ (qubitBlocks B ι) w = w ∘ qubitBlocks B ι from fun _ => rfl]
    have h1 : (E *ᵥ (blockEnc D.enc B *ᵥ x)) ∘ qubitBlocks B ι =
        E.submatrix (qubitBlocks B ι) (qubitBlocks B ι) *ᵥ
          (Dp.enc.toMatrix *ᵥ (c⁻¹ • (x ∘ qubitBlocks B lam))) := by
      rw [henc, Matrix.mulVec_smul, Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hc, one_smul,
        Matrix.submatrix_mulVec_equiv, Matrix.submatrix_mulVec_equiv]
      rfl
    rw [h1]
    exact mulVec_mem_filterSpace (submatrix_mem_siteErrors_of_mem_blockErrors hE)
      (Dp.enc.mulVec_mem _)
  exact h hψ

/-- **The product filters and the per-block filters**, converse direction: a state passing the
product filter `R` passes the filter `R` on every block. -/
theorem comp_symm_mem_blockFilterSpace (D : IdealDecoder (X := fun _ : ι => F2) C t (lam → F2))
    (Dp : IdealDecoder (X := fun _ : B × ι => F2) Cp t (B × lam → F2)) {c : ℂ}
    (henc : Dp.enc.toMatrix =
      c • (blockEnc D.enc B).submatrix (qubitBlocks B ι) (qubitBlocks B lam))
    {R : ℕ} {ψ : (B × ι → F2) → ℂ} (hψ : ψ ∈ filterSpace (X := fun _ : B × ι => F2) Cp R) :
    ψ ∘ (qubitBlocks B ι).symm ∈ blockFilterSpace C (fun _ : B => R) := by
  rw [filterSpace_eq_errorRange Dp.enc] at hψ
  have h : errorRange Dp.enc.toMatrix (ManyBody.weightAtMostOperators (fun _ : B × ι => F2) R) ≤
      (blockFilterSpace C (fun _ : B => R)).comap
        (LinearMap.funLeft ℂ ℂ (qubitBlocks B ι).symm) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨E, hE, x, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap, show ∀ w : (B × ι → F2) → ℂ,
      LinearMap.funLeft ℂ ℂ (qubitBlocks B ι).symm w = w ∘ (qubitBlocks B ι).symm from
        fun _ => rfl]
    have h1 : (E *ᵥ (Dp.enc.toMatrix *ᵥ x)) ∘ (qubitBlocks B ι).symm =
        E.submatrix (qubitBlocks B ι).symm (qubitBlocks B ι).symm *ᵥ
          (blockEnc D.enc B *ᵥ (c • (x ∘ (qubitBlocks B lam).symm))) := by
      have hv : Dp.enc.toMatrix *ᵥ x = (blockEnc D.enc B *ᵥ
          (c • (x ∘ (qubitBlocks B lam).symm))) ∘ qubitBlocks B ι := by
        rw [henc, Matrix.smul_mulVec, Matrix.submatrix_mulVec_equiv, Matrix.mulVec_smul]
        rfl
      rw [hv, Matrix.submatrix_mulVec_equiv, Equiv.symm_symm]
    rw [h1, blockFilterSpace_eq_errorRange D.enc]
    exact mulVec_mem_errorRange (submatrix_symm_mem_blockErrors hE) _
  exact h hψ

/-- **The bridge from the product code to the blocks** (Definitions 10.10 and 10.11 for several
blocks, eqs. (10.12) and (10.14)). Let `D` be an ideal decoder of a code on the qubits `ι` and
`Dp` an ideal decoder of a code on the qubits `B × ι` whose encoder is a nonzero multiple of the
product `⨂_a enc_D` of the encoders of `D` on the blocks. If the operator `op` on the qubits
`B × ι` satisfies the GPP and the GCP of a gate gadget with `s` faults for the unitary logical
gate `U` with the product-code filters and decoder (`Dp.IsFTGate`), then it satisfies the
multi-block GPP and GCP with `s` faults for `U` with separate filters and separate ideal
decoders on the blocks (`D.IsFTBlockGate`), both read on the blocks `B`. -/
theorem isFTBlockGate_of_isFTGate (D : IdealDecoder (X := fun _ : ι => F2) C t (lam → F2))
    (Dp : IdealDecoder (X := fun _ : B × ι => F2) Cp t (B × lam → F2)) {c : ℂ} (hc : c ≠ 0)
    (henc : Dp.enc.toMatrix =
      c • (blockEnc D.enc B).submatrix (qubitBlocks B ι) (qubitBlocks B lam))
    {U : Matrix (B × lam → F2) (B × lam → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup _ ℂ)
    {op : Matrix (B × ι → F2) (B × ι → F2) ℂ} {s : ℕ} (h : Dp.IsFTGate U op s) :
    D.IsFTBlockGate (U.submatrix (qubitBlocks B lam).symm (qubitBlocks B lam).symm)
      (op.submatrix (qubitBlocks B ι).symm (qubitBlocks B ι).symm) s := by
  set eR := qubitBlocks B ι
  set eL := qubitBlocks B lam
  have hmv : ∀ ψ : (B → ι → F2) → ℂ,
      op.submatrix eR.symm eR.symm *ᵥ ψ = (op *ᵥ (ψ ∘ eR)) ∘ eR.symm := fun ψ => by
    rw [Matrix.submatrix_mulVec_equiv]
    rfl
  refine ⟨fun r hr ψ hψ => ?_, fun r hr => ?_⟩
  · -- GPP
    rw [hmv]
    exact comp_symm_mem_blockFilterSpace D Dp henc
      (h.gpp _ hr _ (comp_mem_filterSpace_of_mem_blockFilterSpace D Dp hc henc hψ))
  · -- GCP
    have hr' : ∀ a, r a ≤ t := fun a =>
      le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a))
        (by omega)
    refine D.blockDecodeCorrect_of_forall hr' fun E hE k => ?_
    set R := ∑ a, r a
    have hEp := submatrix_mem_siteErrors_of_mem_blockErrors hE
    set Ep := E.submatrix eR eR
    obtain ⟨A, hA⟩ := h.gcp R hr
    have hfix : filterProj (X := fun _ : B × ι => F2) Cp R * (Ep * Dp.enc.toMatrix) =
        Ep * Dp.enc.toMatrix := by
      refine PauliFrame.matrix_eq_of_forall_mulVec fun v => ?_
      rw [← Matrix.mulVec_mulVec, filterProj_mulVec_eq_self_iff.mpr]
      rw [← Matrix.mulVec_mulVec]
      exact mulVec_mem_filterSpace hEp (Dp.enc.mulVec_mem _)
    choose a ha using fun j => Dp.exists_scalar_of_le (by omega) hEp j
    -- the decoder amplitudes of the output are multiples of `U`
    have hY : ∀ k, ∃ b : ℂ, Dp.dec.op k * (op * Ep * Dp.enc.toMatrix) = b • U := by
      intro k
      refine ⟨∑ j, A k j * a j, ?_⟩
      calc Dp.dec.op k * (op * Ep * Dp.enc.toMatrix)
          = Dp.dec.op k * op * filterProj (X := fun _ : B × ι => F2) Cp R *
              (Ep * Dp.enc.toMatrix) := by
            rw [Matrix.mul_assoc (Dp.dec.op k * op), hfix]
            simp only [Matrix.mul_assoc]
        _ = ∑ j, A k j • (U * (Dp.dec.op j * Ep * Dp.enc.toMatrix)) := by
            rw [hA k, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Matrix.smul_mul]
            simp only [Matrix.mul_assoc, hfix]
        _ = (∑ j, A k j * a j) • U := by
            simp only [ha, Matrix.mul_smul, Matrix.mul_one, smul_smul, Finset.sum_smul]
    have hUU : U * Uᴴ = 1 := by
      have := Matrix.mem_unitaryGroup_iff.mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    have hUU' : Uᴴ * U = 1 := by
      have := Matrix.mem_unitaryGroup_iff'.mp hU
      rwa [Matrix.star_eq_conjTranspose] at this
    -- the output is a corrupted encoder followed by `U`
    obtain ⟨G, hG, hVG⟩ := Dp.exists_eq_mul_enc (f := R + s) hr
      (V := op * Ep * Dp.enc.toMatrix * Uᴴ) (fun x => by
        rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
        exact h.gpp R hr _ (mulVec_mem_filterSpace hEp (Dp.enc.mulVec_mem _)))
      (fun k => by
        obtain ⟨b, hb⟩ := hY k
        exact ⟨b, by rw [← Matrix.mul_assoc, hb, Matrix.smul_mul, hUU]⟩)
    have hYG : op * Ep * Dp.enc.toMatrix = G * Dp.enc.toMatrix * U := by
      rw [← hVG, Matrix.mul_assoc _ Uᴴ U, hUU', Matrix.mul_one]
    -- back to the blocks
    have hblk : blockEnc D.enc B = c⁻¹ • Dp.enc.toMatrix.submatrix eR.symm eL.symm := by
      rw [henc]
      ext x y
      simp only [Matrix.smul_apply, Matrix.submatrix_apply, Equiv.apply_symm_apply, smul_eq_mul]
      rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    have hE' : E = Ep.submatrix eR.symm eR.symm := by
      simp only [Ep, Matrix.submatrix_submatrix, Equiv.self_comp_symm, Matrix.submatrix_id_id]
    have hkey : op.submatrix eR.symm eR.symm * E * blockEnc D.enc B =
        G.submatrix eR.symm eR.symm * blockEnc D.enc B * U.submatrix eL.symm eL.symm := by
      have h1 : op.submatrix eR.symm eR.symm * E * blockEnc D.enc B =
          c⁻¹ • (op * Ep * Dp.enc.toMatrix).submatrix eR.symm eL.symm := by
        rw [hblk, hE', Matrix.mul_smul, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv]
      have h2 : G.submatrix eR.symm eR.symm * blockEnc D.enc B * U.submatrix eL.symm eL.symm =
          c⁻¹ • (G * Dp.enc.toMatrix * U).submatrix eR.symm eL.symm := by
        rw [hblk, Matrix.mul_smul, Matrix.smul_mul, Matrix.submatrix_mul_equiv,
          Matrix.submatrix_mul_equiv]
      rw [h1, h2, hYG]
    obtain ⟨b, hb⟩ := D.blockDec_exists_scalar (B := B) (r := fun _ => R + s)
      (fun _ => hr) (submatrix_symm_mem_blockErrors hG) k
    refine ⟨b, ?_⟩
    calc (D.blockDec B).op k * op.submatrix eR.symm eR.symm * E * blockEnc D.enc B
        = (D.blockDec B).op k * (op.submatrix eR.symm eR.symm * E * blockEnc D.enc B) := by
          simp only [Matrix.mul_assoc]
      _ = ((D.blockDec B).op k * G.submatrix eR.symm eR.symm * blockEnc D.enc B) *
            U.submatrix eL.symm eL.symm := by
          rw [hkey]
          simp only [Matrix.mul_assoc]
      _ = b • U.submatrix eL.symm eL.symm := by rw [hb, Matrix.smul_mul, Matrix.one_mul]

end IdealDecoder

end QCode

/-! ### The encoder of several blocks of a stabilizer code -/

namespace Pauli

variable {B ι : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- An operator placed in block `b` is the block product with the identity on the other
blocks. -/
theorem embedBlock_eq_blockProd (b : B) (P : Pauli ι) :
    embedBlock b P = blockProd (Pi.mulSingle b P) := by
  refine GenPauli.ext ?_ ?_ ?_
  · funext p
    by_cases h : p.1 = b
    · simp [h]
    · simp [h]
  · funext p
    by_cases h : p.1 = b
    · simp [h]
    · simp [h]
  · rw [embedBlock_phase, blockProd_phase, Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [hc]
    · simp

/-- The `X` operator of the qubit `j` of block `b` is `X j` placed in block `b`. -/
theorem X_eq_embedBlock (b : B) (j : ι) : (X (b, j) : Pauli (B × ι)) = embedBlock b (X j) := by
  rw [GenPauli.X_def, GenPauli.X_def]
  refine GenPauli.ext ?_ ?_ ?_
  · funext p
    obtain ⟨c, i⟩ := p
    by_cases h : c = b
    · subst h
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    · simp [h]
  · funext p
    simp
  · simp

/-- The `Z` operator of the qubit `j` of block `b` is `Z j` placed in block `b`. -/
theorem Z_eq_embedBlock (b : B) (j : ι) : (Z (b, j) : Pauli (B × ι)) = embedBlock b (Z j) := by
  rw [GenPauli.Z_def, GenPauli.Z_def]
  refine GenPauli.ext ?_ ?_ ?_
  · funext p
    simp
  · funext p
    obtain ⟨c, i⟩ := p
    by_cases h : c = b
    · subst h
      by_cases hi : i = j
      · subst hi
        simp
      · simp [hi]
    · simp [h]
  · simp

/-- `X^x` maps the basis state `|0⟩` to `|x⟩`. -/
theorem toMatrix_ofX_mulVec_single_zero (x : ι → F2) :
    toMatrix (ofX x : Pauli ι) *ᵥ Pi.single 0 1 = Pi.single x 1 := by
  funext t
  rw [Matrix.mulVec_single_one, Matrix.col_apply, toMatrix_apply]
  simp [Pi.single_apply]

/-- `Z j` fixes the basis state `|0⟩`. -/
theorem toMatrix_Z_mulVec_single_zero (j : ι) :
    toMatrix (Z j : Pauli ι) *ᵥ Pi.single 0 1 = Pi.single 0 1 := by
  funext t
  rw [Matrix.mulVec_single_one, Matrix.col_apply, toMatrix_Z_apply]
  by_cases h : t = 0 <;> simp [h]

end Pauli

namespace StabCode.LogicalFrame

open Pauli QCode

variable {B ι lam : Type} [Fintype B] [DecidableEq B] [Fintype ι] [DecidableEq ι] [Fintype lam]
  [DecidableEq lam] {S : StabCode ι} (L : S.LogicalFrame lam) (z : L.ZeroState)

/-- **The product encoder of the blocks `B`** (Section 11.2.2): the encoder of `L` on every block,
on the qubits `B × ι` and the logical qubits `B × lam`. -/
noncomputable def blockPowerEnc (B : Type) [Fintype B] :
    Matrix (B × ι → F2) (B × lam → F2) ℂ :=
  (Matrix.piKronecker fun _ : B => L.encoderMatrix z).submatrix (qubitBlocks B ι) (qubitBlocks B
      lam)

/-- The product encoder is an isometry. -/
theorem blockPowerEnc_isometry : (L.blockPowerEnc z B)ᴴ * L.blockPowerEnc z B = 1 := by
  rw [blockPowerEnc, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv,
    Matrix.conjTranspose_piKronecker, Matrix.piKronecker_mul]
  simp only [L.conjTranspose_encoderMatrix_mul_self z, Matrix.piKronecker_one]
  ext x y
  simp [Matrix.one_apply]

/-- **The product encoder intertwines block products**: if `M b` acts on the encoder as `N b`
for every block `b`, the block product of the `M b` acts on the product encoder as the block
product of the `N b`. -/
theorem toMatrix_blockProd_mul_blockPowerEnc {M : B → Pauli ι} {N : B → Pauli lam}
    (h : ∀ b, toMatrix (M b) * L.encoderMatrix z = L.encoderMatrix z * toMatrix (N b)) :
    toMatrix (blockProd M) * L.blockPowerEnc z B =
      L.blockPowerEnc z B * toMatrix (blockProd N) := by
  rw [toMatrix_blockProd, toMatrix_blockProd, blockPowerEnc, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv, Matrix.piKronecker_mul, Matrix.piKronecker_mul]
  simp_rw [h]

/-- An operator placed in a block acts on the product encoder as its logical operator placed in
that block. -/
theorem toMatrix_embedBlock_mul_blockPowerEnc {P : Pauli ι} {Q : Pauli lam}
    (h : toMatrix P * L.encoderMatrix z = L.encoderMatrix z * toMatrix Q) (b : B) :
    toMatrix (embedBlock b P) * L.blockPowerEnc z B =
      L.blockPowerEnc z B * toMatrix (embedBlock b Q) := by
  rw [embedBlock_eq_blockProd, embedBlock_eq_blockProd]
  refine L.toMatrix_blockProd_mul_blockPowerEnc z fun c => ?_
  by_cases hc : c = b
  · subst hc
    simpa using h
  · simp [hc]

variable {L}

/-- **The product encoder intertwines the logical operators of `m` blocks**: for a logical frame
`L'` of `S.blockPower B` whose logical operators are those of `L` placed in the blocks (such as
`L.blockPower B`), every Pauli operator `P` of the logical qubits `B × lam` satisfies
`L'(P) (⨂ enc) = (⨂ enc) P`. -/
theorem toMatrix_toHom_mul_blockPowerEnc (L' : (S.blockPower B).LogicalFrame (B × lam))
    (hx : ∀ p, L'.xbar p = embedBlock p.1 (L.xbar p.2))
    (hz : ∀ p, L'.zbar p = embedBlock p.1 (L.zbar p.2)) (P : Pauli (B × lam)) :
    toMatrix (L'.toHom P) * L.blockPowerEnc z B = L.blockPowerEnc z B * toMatrix P := by
  let U := L.blockPowerEnc z B
  let H : Subgroup (Pauli (B × lam)) :=
    { carrier := {Q | toMatrix (L'.toHom Q) * U = U * toMatrix Q}
      one_mem' := by simp
      mul_mem' := by
        intro Q R hQ hR
        change toMatrix (L'.toHom (Q * R)) * U = U * toMatrix (Q * R)
        rw [map_mul, map_mul, map_mul, Matrix.mul_assoc, hR, ← Matrix.mul_assoc, hQ,
          Matrix.mul_assoc]
      inv_mem' := by
        intro Q hQ
        change toMatrix (L'.toHom Q⁻¹) * U = U * toMatrix Q⁻¹
        have h1 : toMatrix (L'.toHom Q⁻¹) * (toMatrix (L'.toHom Q) * U) * toMatrix Q⁻¹ =
            toMatrix (L'.toHom Q⁻¹) * (U * toMatrix Q) * toMatrix Q⁻¹ := by rw [hQ]
        rw [← Matrix.mul_assoc, ← map_mul, ← map_mul, inv_mul_cancel, map_one, map_one,
          Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_assoc, ← map_mul, mul_inv_cancel, map_one,
          Matrix.mul_one] at h1
        exact h1.symm }
  have htop : (⊤ : Subgroup (Pauli (B × lam))) ≤ H := by
    rw [← Pauli.closure_generators, Subgroup.closure_le]
    rintro Q ((rfl | ⟨p, rfl⟩) | ⟨p, rfl⟩)
    · change toMatrix (L'.toHom (scalar 1)) * U = U * toMatrix (scalar 1)
      rw [L'.toHom_scalar_one, Pauli.toMatrix_scalar, Pauli.toMatrix_scalar, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one]
    · change toMatrix (L'.toHom (X p)) * U = U * toMatrix (X p)
      rw [L'.toHom_X, hx, X_eq_embedBlock]
      refine L.toMatrix_embedBlock_mul_blockPowerEnc z ?_ p.1
      rw [← L.toHom_X, L.toMatrix_toHom_mul_encoderMatrix]
    · change toMatrix (L'.toHom (Z p)) * U = U * toMatrix (Z p)
      rw [L'.toHom_Z, hz, Z_eq_embedBlock]
      refine L.toMatrix_embedBlock_mul_blockPowerEnc z ?_ p.1
      rw [← L.toHom_Z, L.toMatrix_toHom_mul_encoderMatrix]
  exact htop (Subgroup.mem_top P)

/-- **The encoded zero state of `m` blocks**: the product of the encoded zero states, as an
encoded zero state of any logical frame of `S.blockPower B` whose logical operators are those of
`L` placed in the blocks. -/
noncomputable def blockPowerZeroState (L' : (S.blockPower B).LogicalFrame (B × lam))
    (hx : ∀ p, L'.xbar p = embedBlock p.1 (L.xbar p.2))
    (hz : ∀ p, L'.zbar p = embedBlock p.1 (L.zbar p.2)) : L'.ZeroState where
  vec := L.blockPowerEnc z B *ᵥ Pi.single 0 1
  mem_codeSpace := by
    rw [StabCode.mem_codeSpace]
    intro P hP
    obtain ⟨M, hM, rfl⟩ := StabCode.mem_blockPower.1 hP
    have h : ∀ b, toMatrix (M b) * L.encoderMatrix z =
        L.encoderMatrix z * toMatrix ((fun _ : B => (1 : Pauli lam)) b) := fun b => by
      have h1 := L.toMatrix_mul_encoderMatrix z ⟨M b, S.mem_normalizer_of_mem (hM b)⟩
      rw [L.logicalHom_eq_one_iff.2 (hM b)] at h1
      exact h1
    rw [Matrix.mulVec_mulVec, L.toMatrix_blockProd_mul_blockPowerEnc z h, blockProd_const_one,
      map_one, Matrix.mul_one]
  zbar_mulVec p := by
    rw [Matrix.mulVec_mulVec, ← L'.toHom_Z, toMatrix_toHom_mul_blockPowerEnc z L' hx hz,
      ← Matrix.mulVec_mulVec, toMatrix_Z_mulVec_single_zero]
  norm_eq := by
    rw [Matrix.star_mulVec_dotProduct_mulVec_of_isometry (L.blockPowerEnc_isometry z)]
    simp

/-- **The encoder of `m` blocks is the product encoder** for the product zero state. -/
theorem encoderMatrix_blockPowerZeroState (L' : (S.blockPower B).LogicalFrame (B × lam))
    (hx : ∀ p, L'.xbar p = embedBlock p.1 (L.xbar p.2))
    (hz : ∀ p, L'.zbar p = embedBlock p.1 (L.zbar p.2)) :
    L'.encoderMatrix (blockPowerZeroState z L' hx hz) = L.blockPowerEnc z B := by
  ext c x
  have hcol : L'.encoderMatrix (blockPowerZeroState z L' hx hz) *ᵥ Pi.single x 1 =
      L.blockPowerEnc z B *ᵥ Pi.single x 1 := by
    rw [encoderMatrix_mulVec_single]
    change toMatrix (L'.toHom (ofX x)) *ᵥ (L.blockPowerEnc z B *ᵥ Pi.single 0 1) = _
    rw [Matrix.mulVec_mulVec, toMatrix_toHom_mul_blockPowerEnc z L' hx hz,
      ← Matrix.mulVec_mulVec, toMatrix_ofX_mulVec_single_zero]
  have hentry := congrFun hcol c
  simpa [Matrix.mulVec_single_one] using hentry

/-- **The encoder of every frame of `m` blocks built from `L` is the product encoder up to a
phase**: for every logical frame `L'` of `S.blockPower B` whose logical operators are those of
`L` placed in the blocks and every encoded zero state `z'` of `L'`, `enc_{L'} = c (⨂ enc_L)` with
`|c| = 1`. -/
theorem exists_encoderMatrix_eq_smul_blockPowerEnc
    (L' : (S.blockPower B).LogicalFrame (B × lam))
    (hx : ∀ p, L'.xbar p = embedBlock p.1 (L.xbar p.2))
    (hz : ∀ p, L'.zbar p = embedBlock p.1 (L.zbar p.2)) (z' : L'.ZeroState) :
    ∃ c : ℂ, c ≠ 0 ∧ L'.encoderMatrix z' = c • L.blockPowerEnc z B := by
  obtain ⟨c, hc, hz'⟩ := ZeroState.exists_smul_eq (blockPowerZeroState z L' hx hz) z'
  refine ⟨c, fun h0 => by simp [h0] at hc, ?_⟩
  rw [← encoderMatrix_blockPowerZeroState z L' hx hz]
  ext a x
  simp [encoderMatrix, hz', Matrix.mulVec_smul]

end StabCode.LogicalFrame

/-- **Frames of least weight of `m` blocks**: for every logical frame `L` of a stabilizer code,
the stabilizer of the blocks `B` has a frame of least weight whose logical frame is
`L.blockPower B`. -/
theorem StabCode.Frame.exists_blockPower_frame {ι lam : Type} [Fintype ι] [Fintype lam]
    {S : StabCode ι} (L : S.LogicalFrame lam) (B : Type) [Fintype B] [DecidableEq B] :
    ∃ F : (S.blockPower B).Frame (B × lam) (Fin (S.blockPower B).rank),
      F.toLogicalFrame = L.blockPower B ∧ F.IsMinWeight := by
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis (S.blockPower B)
  obtain ⟨F, hF, -, hmin⟩ := StabCode.exists_frame hM (L.blockPower B)
  exact ⟨F, hF, hmin⟩

/-! ### Theorem 13.2 across blocks and Figure 13.5, per block -/

namespace PauliFrame.ECCircuit

open QCode

variable {ι lam κ κ' : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Finite κ']

/-- **Theorem 13.2 across `m` blocks, with per-block filters and decoders** (Gottesman,
Theorem 13.2 and Figure 13.5, with the multi-block properties of Definitions 10.10–10.11,
eqs. (10.12) and (10.14)). Let `S` be a stabilizer code of distance at least `2 t + 1`, `F₀` a
frame of least weight of `S` with encoded zero state `z₀`, and `F` a frame of least weight of
`m` blocks (`S.blockPower (Fin m)`) whose logical frame is `F₀.toLogicalFrame.blockPower`, with
any encoded zero state `z`. For every logical Clifford unitary `C` of the logical qubits
`Fin m × lam` of the `m` blocks, every Bell record, every fault path `Φ` and arbitrary Kraus
operators at its locations, the Kraus operator of the teleportation circuit of
`teleCircuit_blocks_isFTGate`, read on the `m` blocks, satisfies the multi-block GPP and GCP
(`IsFTBlockGate`) with `#Φ` faults for `C` read on the `m` blocks, relative to the ideal decoder
of `F₀` on every block. -/
theorem teleCircuit_blocks_isFTBlockGate (S : StabCode ι) {t : ℕ} (hd : S.DistGE (2 * t + 1))
    (m : ℕ) (F₀ : S.Frame lam κ) (z₀ : F₀.toLogicalFrame.ZeroState) (hMin₀ : F₀.IsMinWeight)
    (F : (S.blockPower (Fin m)).Frame (Fin m × lam) κ') (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) (hF : F.toLogicalFrame = F₀.toLogicalFrame.blockPower (Fin m))
    (C : Clifford (Fin m × lam)) (mx mz : Fin m × ι → F2)
    {Φ : Finset (KnillLoc (Fin m × ι) (Fin 2 × (Fin m × ι)))}
    {A : KnillLoc (Fin m × ι) (Fin 2 × (Fin m × ι)) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × (Fin m × ι) → F2) (Fin 3 × (Fin m × ι) → F2) ℂ}
    (hK : (teleCircuit (Subtype.val : (S.blockPower (Fin m)).hat → Symp (Fin m × ι) F2)
      (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame C)
      (idealPrep (cliffordAncState (S.blockPower (Fin m)) (encodedGate F z
        ((C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ) :
          Matrix (Fin m × lam → F2) (Fin m × lam → F2) ℂ)))) mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    (F₀.toIdealDecoder z₀ hMin₀ hd).IsFTBlockGate (B := Fin m)
      (((C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ) :
          Matrix (Fin m × lam → F2) (Fin m × lam → F2) ℂ).submatrix
        (qubitBlocks (Fin m) lam).symm (qubitBlocks (Fin m) lam).symm)
      (((teleCircuit (Subtype.val : (S.blockPower (Fin m)).hat → Symp (Fin m × ι) F2)
        (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame C)
        (idealPrep (cliffordAncState (S.blockPower (Fin m)) (encodedGate F z
          ((C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ) :
            Matrix (Fin m × lam → F2) (Fin m × lam → F2) ℂ)))) mx mz).krausOp K a).submatrix
        (qubitBlocks (Fin m) ι).symm (qubitBlocks (Fin m) ι).symm) Φ.card := by
  cases nonempty_fintype κ'
  classical
  obtain ⟨c, hc, henc⟩ := StabCode.LogicalFrame.exists_encoderMatrix_eq_smul_blockPowerEnc z₀
    F.toLogicalFrame (fun p => by rw [hF]; rfl) (fun p => by rw [hF]; rfl) z
  exact (F₀.toIdealDecoder z₀ hMin₀ hd).isFTBlockGate_of_isFTGate
    (F.toIdealDecoder z hMin (distGE_blockPower hd m)) hc henc
    (C : Matrix.unitaryGroup (Fin m × lam → F2) ℂ).property
    (teleCircuit_blocks_isFTGate S hd m F z hMin C mx mz hK a)

/-- The logical `CNOT` from the logical qubit `j` of block `0` to the logical qubit `j'` of
block `1`, as a Clifford operator of the logical qubits of two blocks. -/
noncomputable def crossCNOT (j j' : lam) : Clifford (Fin 2 × lam) :=
  ⟨⟨Clifford.cnot ((0 : Fin 2), j) ((1 : Fin 2), j'),
    Clifford.cnot_mem_unitaryGroup (by simp)⟩, GateTeleportation.cnot_mem_clifford (by simp)⟩

/-- **Figure 13.5 in Hilbert space, per block: the logical `CNOT` between two blocks of every
stabilizer code by teleportation** is a fault-tolerant two-block gate gadget in the sense of
Definitions 10.10–10.11 (`IsFTBlockGate`, eqs. (10.12) and (10.14)), for the logical `CNOT` from
the logical qubit `j` of block `0` to the logical qubit `j'` of block `1`, under arbitrary CP
faults at the locations of a fault path. -/
theorem teleCircuit_crossCNOT_isFTBlockGate (S : StabCode ι) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) (F₀ : S.Frame lam κ) (z₀ : F₀.toLogicalFrame.ZeroState)
    (hMin₀ : F₀.IsMinWeight) (F : (S.blockPower (Fin 2)).Frame (Fin 2 × lam) κ')
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hF : F.toLogicalFrame = F₀.toLogicalFrame.blockPower (Fin 2)) (j j' : lam)
    (mx mz : Fin 2 × ι → F2) {Φ : Finset (KnillLoc (Fin 2 × ι) (Fin 2 × (Fin 2 × ι)))}
    {A : KnillLoc (Fin 2 × ι) (Fin 2 × (Fin 2 × ι)) → Type*}
    {K : ∀ l, A l → Matrix (Fin 3 × (Fin 2 × ι) → F2) (Fin 3 × (Fin 2 × ι) → F2) ℂ}
    (hK : (teleCircuit (Subtype.val : (S.blockPower (Fin 2)).hat → Symp (Fin 2 × ι) F2)
      (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame (crossCNOT j j'))
      (idealPrep (cliffordAncState (S.blockPower (Fin 2)) (encodedGate F z
        (Clifford.cnot ((0 : Fin 2), j) ((1 : Fin 2), j'))))) mx mz).IsKrausFault Φ K)
    (a : ∀ l, A l) :
    (F₀.toIdealDecoder z₀ hMin₀ hd).IsFTBlockGate (B := Fin 2)
      ((Clifford.cnot ((0 : Fin 2), j) ((1 : Fin 2), j')).submatrix
        (qubitBlocks (Fin 2) lam).symm (qubitBlocks (Fin 2) lam).symm)
      (((teleCircuit (Subtype.val : (S.blockPower (Fin 2)).hat → Symp (Fin 2 × ι) F2)
        (minWeightSympDecoder Subtype.val) (cliffordAction F.toLogicalFrame (crossCNOT j j'))
        (idealPrep (cliffordAncState (S.blockPower (Fin 2)) (encodedGate F z
          (Clifford.cnot ((0 : Fin 2), j) ((1 : Fin 2), j'))))) mx mz).krausOp K a).submatrix
        (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm) Φ.card :=
  teleCircuit_blocks_isFTBlockGate S hd 2 F₀ z₀ hMin₀ F z hMin hF (crossCNOT j j') mx mz hK a

end PauliFrame.ECCircuit
