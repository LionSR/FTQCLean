/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.TransversalGate

/-!
# Transversal measurement with classical decoding

The logical qubits of a code are measured by measuring every qubit of the block in the
computational basis and decoding the outcome string `x` classically to a logical outcome
`cdec x` (Trivedi, NAT3045 (2026), Part 3, §2.3: "measure each qubit and classically decode").

**The gadget** (`FT.transversalMeasGadget`). A fault at a single-qubit measurement is a Pauli
operator on its qubit before the measurement (a flipped outcome is an `X` before it), so that with
`s` faults the gadget has the Kraus operators `⟨x| G`, grouped by the logical outcome `cdec x`, for
a Pauli operator `G` of weight at most `s`.

**The classical decoder.** The condition on `cdec` (`FT.IsMeasDecoder`) is that an encoded basis
state `|m⟩` with an error of weight at most one is only ever observed as strings decoded to `m`.
For a CSS code with transversal logical `Z̄`, this is the correction of one bit flip of the
classical code of the `X`-type logical words, followed by the parities `Z̄_j`.

**Fault tolerance** (`FT.isFTMeas_transversalMeasGadget`). For a code of distance at least three
with a table of least weight and such a decoder, the gadget satisfies `IsFTMeas 1`: the faults are
absorbed into the input (`FT.decodeOut_toMatrix_mul_eq`), and on the encoded states with the
errors of the table, the outcome distribution of the measurement and of the ideal decoder followed
by the logical measurement agree: both are `φ m φ' m*` on equal syndromes, and both vanish on
distinct syndromes, the syndrome spaces being orthogonal.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §1.2 (the condition for measurement)
and §2.3 (transversal measurement); D. Gottesman, *Surviving as a Quantum Computer in a Classical
World*, Section 12.3.

## Main definitions

* `FT.braOf`: the row of a basis state.
* `FT.transversalMeasGadget`: transversal measurement with classical decoding.
* `FT.IsMeasDecoder`: a classical decoder correcting one error on encoded basis states.

## Main statements

* `FT.sum_conjTranspose_mul_self_of_mem_transversalMeasGadget`: the gadget is a measurement.
* `FT.isFTMeas_transversalMeasGadget`: it satisfies `IsFTMeas 1`.
-/

open Finset Pauli Matrix

namespace FT

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The row `⟨x|` of the basis state `x`. -/
def braOf (x : ι → F2) : Matrix Unit (ι → F2) ℂ := Matrix.of fun _ y ↦ if y = x then 1 else 0

theorem braOf_mulVec (x : ι → F2) (v : (ι → F2) → ℂ) : (braOf x *ᵥ v) () = v x := by
  simp [braOf, mulVec, dotProduct]

/-- **Transversal measurement with classical decoding and Pauli faults** (Trivedi, NAT3045
(2026), Part 3, §2.3): with `s` faults, the Kraus operators `⟨x| G` with `G` a Pauli operator of
weight at most `s`, the outcome `x` being reported as the logical outcome `cdec x`. -/
def transversalMeasGadget {Λ : Type*} [DecidableEq Λ] (cdec : (ι → F2) → Λ) :
    Gadget ℕ (ι → F2) Unit (Λ × (ι → F2)) :=
  fun s ↦ {W | ∃ G : Pauli ι, G.weight ≤ s ∧
    W = fun p ↦ if cdec p.2 = p.1 then braOf p.2 * toMatrix G else 0}

/-- The Kraus operators of the transversal measurement form a measurement: `∑ W_cᴴ W_c = 1`. -/
theorem sum_conjTranspose_mul_self_of_mem_transversalMeasGadget {Λ : Type*} [Fintype Λ]
    [DecidableEq Λ] {cdec : (ι → F2) → Λ} {s : ℕ} {W : Λ × (ι → F2) → Matrix Unit (ι → F2) ℂ}
    (hW : W ∈ transversalMeasGadget cdec s) : ∑ c, (W c)ᴴ * W c = 1 := by
  obtain ⟨G, -, rfl⟩ := hW
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have h : ∀ x : ι → F2, ∑ m : Λ, (if cdec x = m then braOf x * toMatrix G else 0)ᴴ *
      (if cdec x = m then braOf x * toMatrix G else 0) =
        (toMatrix G)ᴴ * ((braOf x)ᴴ * braOf x) * toMatrix G := fun x ↦ by
    rw [Finset.sum_eq_single (cdec x) (fun m _ hm ↦ by simp [Ne.symm hm]) (by simp)]
    simp [conjTranspose_mul, Matrix.mul_assoc]
  simp_rw [h]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum]
  have hsum : ∑ x : ι → F2, (braOf x)ᴴ * braOf x = 1 := by
    ext y y'
    simp [braOf, Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply, eq_comm]
  rw [hsum, Matrix.mul_one, ShorEC.conjTranspose_toMatrix_mul_self]

variable {lam κ : Type*} [Fintype lam] [DecidableEq lam] [Fintype κ] [DecidableEq κ]
  {S : StabCode ι} (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- **A classical decoder for the transversal measurement** (Trivedi, NAT3045 (2026), Part 3,
§2.3): an encoded basis state `|m⟩` with a Pauli error of weight at most one is only observed in
strings `x` decoded to `m`. -/
def IsMeasDecoder (cdec : (ι → F2) → (lam → F2)) : Prop :=
  ∀ E : Pauli ι, E.weight ≤ 1 → ∀ (m : lam → F2) (x : ι → F2),
    (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ Pi.single m 1)) x ≠ 0 → cdec x = m

omit [Fintype κ] [DecidableEq κ] in
/-- Only the logical component `m` of an encoded state with one error is seen in a string decoded
to `m`. -/
theorem toMatrix_mulVec_encoderMatrix_apply {cdec : (ι → F2) → (lam → F2)}
    (hdec : IsMeasDecoder F z cdec) {E : Pauli ι} (hE : E.weight ≤ 1) (φ : (lam → F2) → ℂ)
    {x : ι → F2} :
    (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ φ)) x =
      φ (cdec x) * (toMatrix E *ᵥ (F.encoderMatrix z *ᵥ Pi.single (cdec x) 1)) x := by
  conv_lhs => rw [← Finset.univ_sum_single φ]
  have hs : ∀ m, (Pi.single m (φ m) : (lam → F2) → ℂ) = φ m • Pi.single m 1 := fun m ↦ by
    rw [← Pi.single_smul', smul_eq_mul, mul_one]
  simp only [hs, mulVec_sum, mulVec_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (cdec x) (fun m _ hm ↦ ?_) (by simp)]
  by_contra h
  exact hm (hdec E hE m x (right_ne_zero_of_mul h)).symm

/-- **The transversal measurement is fault tolerant** (Trivedi, NAT3045 (2026), Part 3, §1.2,
the condition for measurement, and §2.3). For a stabilizer code of distance at least three with a
table of least weight, transversal measurement followed by a classical decoder `cdec` correcting
one error on encoded basis states satisfies `IsFTMeas 1` on the register of the code. -/
theorem isFTMeas_transversalMeasGadget (hmin : F.IsMinWeight) (hd : S.DistGE 3)
    {cdec : (ι → F2) → (lam → F2)} (hdec : IsMeasDecoder F z cdec) :
    IsFTMeas 1 (F.codeReg z) (transversalMeasGadget cdec) where
  correct s r hrs W hW u hu v hv m := by
    obtain ⟨G, hG, rfl⟩ := hW
    rw [StabCode.Frame.codeReg_err] at hu hv
    rw [StabCode.Frame.codeReg_dec]
    simp only [Fintype.sum_unique, show r default = r () from rfl] at hrs
    rw [← decodeOut_toMatrix_mul_eq F z hmin hd hrs hG hu hv]
    -- the faulty inputs have at most one error
    have hmem : ∀ w ∈ S.errorSpace (r ()), toMatrix G *ᵥ w ∈ S.errorSpace 1 := by
      have hle : S.errorSpace (r ()) ≤ (S.errorSpace 1).comap (toMatrix G).mulVecLin := by
        rw [StabCode.errorSpace, Submodule.span_le]
        rintro _ ⟨E, hE, ψ, hψ, rfl⟩
        rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, mulVec_mulVec,
          ← map_mul]
        refine StabCode.toMatrix_mulVec_mem_errorSpace ?_ hψ
        have := GenPauli.weight_mul_le G E
        change E.weight ≤ r () at hE
        omega
      exact fun w hw ↦ hle hw
    have hLHS : ∀ w w' : (ι → F2) → ℂ,
        ∑ c : ι → F2, ((if cdec c = m then braOf c * toMatrix G else 0) *ᵥ w) () *
            star (((if cdec c = m then braOf c * toMatrix G else 0) *ᵥ w') ()) =
          ∑ x, if cdec x = m then (toMatrix G *ᵥ w) x * star ((toMatrix G *ᵥ w') x) else 0 := by
      intro w w'
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      split_ifs
      · rw [← mulVec_mulVec, ← mulVec_mulVec, braOf_mulVec, braOf_mulVec]
      · simp
    rw [hLHS]
    -- both sides are sesquilinear in the faulty inputs
    let f : ((ι → F2) → ℂ) → ((ι → F2) → ℂ) → ℂ := fun w w' ↦
      ∑ x, if cdec x = m then w x * star (w' x) else 0
    have hf : IsSesq f :=
      { add_left := fun w₁ w₂ w' ↦ by
          simp only [f, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp [add_mul]
        smul_left := fun a w w' ↦ by
          simp only [f, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp [mul_assoc]
        add_right := fun w w₁ w₂ ↦ by
          simp only [f, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp [mul_add]
        smul_right := fun a w w' ↦ by
          simp only [f, Finset.smul_sum]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          split_ifs <;> simp [mul_left_comm] }
    change f (toMatrix G *ᵥ u) (toMatrix G *ᵥ v) =
      diagLM m (decodeOut (F.decodeKraus z) (idK (ι → F2)) (toMatrix G *ᵥ u) (toMatrix G *ᵥ v))
    have hu' := ShorEC.errorSpace_le_span F z hmin hd le_rfl (hmem u hu)
    have hv' := ShorEC.errorSpace_le_span F z hmin hd le_rfl (hmem v hv)
    refine hf.eq_of_mem_span ((isSesq_decodeOut _ _).comp (diagLM m)) ?_ hu' hv'
    rintro _ ⟨s₁, φ, hs₁, rfl⟩ _ ⟨s₂, φ', hs₂, rfl⟩
    -- the measurement sees only the logical component `m`
    have hf' : f (toMatrix (F.dec s₁) *ᵥ (F.encoderMatrix z *ᵥ φ))
        (toMatrix (F.dec s₂) *ᵥ (F.encoderMatrix z *ᵥ φ')) =
        φ m * star (φ' m) * (star (toMatrix (F.dec s₂) *ᵥ (F.encoderMatrix z *ᵥ Pi.single m 1)) ⬝ᵥ
          (toMatrix (F.dec s₁) *ᵥ (F.encoderMatrix z *ᵥ Pi.single m 1))) := by
      simp only [f, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [toMatrix_mulVec_encoderMatrix_apply F z hdec hs₁,
        toMatrix_mulVec_encoderMatrix_apply F z hdec hs₂]
      split_ifs with hx
      · rw [hx, Pi.star_apply, star_mul']
        ring
      · have h0 : (toMatrix (F.dec s₁) *ᵥ (F.encoderMatrix z *ᵥ Pi.single m 1)) x = 0 := by
          by_contra h
          exact hx (hdec _ hs₁ m x h)
        rw [h0, mul_zero, mul_zero]
    rw [hf']
    change _ = decodeOut (F.decodeKraus z) (idK (ι → F2)) _ _ m m
    by_cases hs : s₁ = s₂
    · subst hs
      rw [ShorEC.decodeOut_toMatrix_encoder_of_weight_le_one F z hmin hd hs₁,
        star_mulVec_dotProduct_mulVec, conjTranspose_toMatrix, ← map_mul,
        inv_mul_cancel, map_one, one_mulVec, star_mulVec_dotProduct_mulVec,
        F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mulVec]
      simp [vecMulVec_apply, dotProduct, Pi.single_apply]
    · have hH := F.isBasis.isGeneratedBy.isHermitian
      have hmem₁ := ShorEC.toMatrix_mulVec_mem_syndromeSpace_syndrome F (F.dec s₁)
        (ShorEC.encoderMatrix_mulVec_mem_codeSpace F z (Pi.single m 1))
      have hmem₂ := ShorEC.toMatrix_mulVec_mem_syndromeSpace_syndrome F (F.dec s₂)
        (ShorEC.encoderMatrix_mulVec_mem_codeSpace F z (Pi.single m 1))
      rw [StabCode.Frame.syndrome, F.syndrome_dec] at hmem₁ hmem₂
      rw [star_dotProduct_eq_zero_of_mem_syndromeSpace hH (Ne.symm hs) hmem₂ hmem₁, mul_zero,
        decodeOut_idK_eq_zero_of_syndrome_ne F z (by simpa [F.syndrome_dec] using hs)]
      rfl

end FT
