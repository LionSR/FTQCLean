/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.ErasedSymmetries
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting

/-!
# Entanglement fidelity after a fixed stabilizer erasure

A region supporting `g` independent logical Pauli bits supports `2^g` distinct logical
actions. They are pairwise orthogonal in the Hilbert–Schmidt inner product and have the
same output after tracing out the region. Consequently any trace-preserving quantum
decoder, including one tailored to the erasure pattern, has entanglement fidelity at
most `2^(-g)` for an isometric encoder onto the stabilizer space.
-/

open Matrix Finset Module Pauli Capacity

namespace StabCode

section Representatives

variable {ι : Type*} [Fintype ι] (S : StabCode ι)

/-- Representatives of the distinct logical Pauli classes supported on a region.
A linear complement removes stabilizer degeneracy before the representatives are lifted. -/
theorem exists_supported_logical_family (E : Finset ι) :
    ∃ P : Fin (2 ^ S.logicalCount E) → Pauli ι,
      (∀ i, P i ∈ S.normalizer) ∧ (∀ i, (P i).support ⊆ E) ∧
      ∀ i j, i ≠ j → ((P i)⁻¹ * P j).toSymp ∉ S.hat := by
  classical
  let W := S.hat ⊓ Symp.supported (E : Set ι)
  let N := Symp.dual S.hat ⊓ Symp.supported (E : Set ι)
  obtain ⟨C, hC⟩ := Submodule.exists_isCompl W
  let B := C ⊓ N
  have hsup : W ⊔ B = N := by
    rw [show B = C ⊓ N from rfl, ← sup_inf_assoc_of_le C (show W ≤ N from
      S.hat_inf_le_dual_inf E), hC.sup_eq_top, top_inf_eq]
  have hinf : W ⊓ B = ⊥ := by
    rw [show B = C ⊓ N from rfl, ← inf_assoc, hC.inf_eq_bot, bot_inf_eq]
  have hd := Submodule.finrank_sup_add_finrank_inf_eq W B
  rw [hsup, hinf, finrank_bot, add_zero] at hd
  have hcard : Fintype.card B = 2 ^ S.logicalCount E := by
    have hdim : finrank F2 B = S.logicalCount E := by
      change _ = finrank F2 N - finrank F2 W
      omega
    rw [Module.card_eq_pow_finrank (K := F2), hdim, ZMod.card]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let P (i : Fin (2 ^ S.logicalCount E)) : Pauli ι := GenPauli.ofSymp (e i).val
  refine ⟨P, fun i => mem_normalizer_iff_toSymp.2 ?_, fun i => ?_, fun i j hij he => ?_⟩
  · simp only [P, GenPauli.toSymp_ofSymp]
    exact (e i).property.2.1
  · simp only [GenPauli.support, P, GenPauli.toSymp_ofSymp]
    exact Symp.mem_supported_iff.1 (e i).property.2.2
  · simp only [P, GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp] at he
    have hb : -(e i).val + (e j).val ∈ B := B.add_mem (B.neg_mem (e i).property) (e j).property
    have hx : -(e i).val + (e j).val ∈ W := ⟨he, hb.2.2⟩
    have hz := Submodule.disjoint_def.1 hC.disjoint _ hx hb.1
    exact hij (e.injective (Subtype.ext (neg_add_eq_zero.mp hz)))

variable {k : Type*} [Fintype k] [DecidableEq k] [DecidableEq ι] {S : StabCode ι}

/-- The action of a physical Pauli in the logical coordinates of an encoder. -/
noncomputable def compressedPauli (U : Encoder S.codeSpace k) (P : Pauli ι) : Matrix k k ℂ :=
  U.toMatrixᴴ * toMatrix P * U.toMatrix

/-- A Pauli in the normalizer intertwines the encoder with its logical action. -/
theorem mul_compressedPauli (U : Encoder S.codeSpace k) {P : Pauli ι} (hp : P ∈ S.normalizer) :
    U.toMatrix * compressedPauli U P = toMatrix P * U.toMatrix := by
  rw [compressedPauli, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← U.projMatrix_eq, Matrix.mul_assoc]
  refine Matrix.mulVecLin_injective (LinearMap.ext fun ψ => ?_)
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec]
  exact S.codeSpace.projMatrix_mulVec_of_mem
    (toMatrix_mulVec_mem_codeSpace hp (U.mulVec_mem ψ))

/-- Logical representatives in different stabilizer cosets are trace orthogonal. -/
theorem compressedPauli_orthogonal (U : Encoder S.codeSpace k) {τ : Type*} [DecidableEq τ]
    (P : τ → Pauli ι) (hp : ∀ i, P i ∈ S.normalizer)
    (hd : ∀ i j, i ≠ j → ((P i)⁻¹ * P j).toSymp ∉ S.hat) (i j : τ) :
    ((compressedPauli U (P i))ᴴ * compressedPauli U (P j)).trace =
      if i = j then (Fintype.card k : ℂ) else 0 := by
  have h (A B : Matrix k k ℂ) :
      Aᴴ * B = (U.toMatrix * A)ᴴ * (U.toMatrix * B) := by
    rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc U.toMatrixᴴ, U.isometry,
      Matrix.one_mul]
  rw [h, mul_compressedPauli U (hp i), mul_compressedPauli U (hp j), conjTranspose_mul,
    conjTranspose_toMatrix, Matrix.mul_assoc, ← Matrix.mul_assoc (toMatrix (P i)⁻¹),
    ← map_mul]
  by_cases hij : i = j
  · subst j
    rw [inv_mul_cancel, map_one, Matrix.one_mul, U.isometry, trace_one, ite_eq_left rfl]
  · rw [ite_eq_right hij, trace_mul_comm, Matrix.mul_assoc, ← U.projMatrix_eq,
      ← S.projector_eq_projMatrix]
    have hne := hd i j hij
    have hn : ((P i)⁻¹ * P j).toSymp ≠ 0 := fun hz => hne (hz ▸ zero_mem _)
    have ht := trace_toMatrix_mul_projector (S := S) (P := (P i)⁻¹ * P j)
      (fun h => (hne h).elim)
    rw [trace_toMatrix, ite_eq_right hn, mul_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_left (by positivity)

end Representatives

variable {ι k : Type} [Fintype ι] [DecidableEq ι] [Fintype k] [DecidableEq k]
  {S : StabCode ι}

/-- **A fixed erasure pattern.** An arbitrary quantum decoder acting on the surviving
register has fidelity at most one over the number of erased logical Pauli classes. -/
theorem entFidelity_traceOut_le (U : Encoder S.codeSpace k) (E : Finset ι)
    {D : KrausFamily ({i // i ∉ E} → F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (KrausFamily.traceOut (X := fun _ : ι => F2) E).map ∘ₗ
      (KrausFamily.single U.toMatrix).map) ≤ ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  obtain ⟨P, hp, he, hd⟩ := S.exists_supported_logical_family E
  let L (i : Fin (2 ^ S.logicalCount E)) := compressedPauli U (P i)
  let T := KrausFamily.traceOut (X := fun _ : ι => F2) E
  let enc := KrausFamily.single U.toMatrix
  let K := D.comp (T.comp enc)
  have henc : enc.IsTP := by
    unfold enc
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, U.isometry]
  have hK : K.IsTP := hD.comp ((KrausFamily.isTP_traceOut E).comp henc)
  have hsym (i : Fin (2 ^ S.logicalCount E)) (ρ : Matrix k k ℂ) :
      K.map (L i * ρ * (L i)ᴴ) = K.map ρ := by
    have hU : U.toMatrix * L i = toMatrix (P i) * U.toMatrix := mul_compressedPauli U (hp i)
    have hV : (L i)ᴴ * U.toMatrixᴴ = U.toMatrixᴴ * (toMatrix (P i))ᴴ := by
      rw [← conjTranspose_mul, hU, conjTranspose_mul]
    have hunit : (toMatrix (P i))ᴴ * toMatrix (P i) = 1 := by
      rw [conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]
    have hu : (toMatrix (P i)).IsSupportedOn E :=
      (isSupportedOn_toMatrix (P i)).mono (he i)
    simp only [K, T, enc, KrausFamily.map_comp, KrausFamily.map_single]
    rw [← Matrix.mul_assoc U.toMatrix, ← Matrix.mul_assoc U.toMatrix, hU,
      Matrix.mul_assoc _ (L i)ᴴ, hV, ← Matrix.mul_assoc _ U.toMatrixᴴ,
      Matrix.mul_assoc (toMatrix (P i)), Matrix.mul_assoc (toMatrix (P i)),
      KrausFamily.traceOut_conj hu hunit]
  have hk : 0 < Fintype.card k := by
    rw [← U.finrank_eq, S.finrank_codeSpace]
    positivity
  let _ : Nonempty k := Fintype.card_pos_iff.1 hk
  have h := card_mul_entFidelity_le_one hK L (compressedPauli_orthogonal U P hp hd) hsym
  have hmap : K.map = D.map ∘ₗ T.map ∘ₗ enc.map := by
    exact LinearMap.ext fun ρ => by simp [K, KrausFamily.map_comp]
  rw [hmap, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat] at h
  rw [← one_div, le_div_iff₀ (by positivity), mul_comm]
  exact h

/-- The same bound with the erased sites explicitly flagged in the physical output. -/
theorem entFidelity_flaggedErasure_le (U : Encoder S.codeSpace k) (E : Finset ι)
    {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    entFidelity (D.map ∘ₗ (flaggedErasure E).map ∘ₗ (KrausFamily.single U.toMatrix).map) ≤
      ((2 : ℝ) ^ S.logicalCount E)⁻¹ := by
  let V := KrausFamily.single (flagEmbed (α := F2) E)
  have hv : V.IsTP := by
    unfold V
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
      conjTranspose_flagEmbed_mul_self]
  have h := entFidelity_traceOut_le U E (hD.comp hv)
  have hmap : D.map ∘ₗ (flaggedErasure (α := F2) E).map =
      (D.comp V).map ∘ₗ (KrausFamily.traceOut (X := fun _ : ι => F2) E).map := by
    exact LinearMap.ext fun ρ => by
      simp only [LinearMap.comp_apply, V, flaggedErasure, KrausFamily.map_comp]
  rw [← LinearMap.comp_assoc, hmap, LinearMap.comp_assoc]
  exact h

end StabCode
