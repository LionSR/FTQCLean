/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LatticeSurgery.SplitDecodedOutcome
import FTQCLean.FT.Surface.LatticeSurgery.RoughStep

/-!
# Physical `X̄ X̄` (rough) split and its decoded outcome

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.3 and §8.3; Horsman–Fowler–Devitt–
Van Meter, arXiv:1111.4022, §3–§4; Gottesman §17.3.3.

`FTQCLean.FT.Counting.LatticeSurgery.SplitDecodedOutcome` derives the decoded outcome of the
physical `Z̄ Z̄` (smooth) split (`LatticeSurgery.Seam.Split`), noting as an open restriction that no
physical `X̄ X̄` (rough) split was present in the library
(`docs/paper-gaps/dklp02_surgery_seams.tex`, item 6). Here we construct the physical `X̄ X̄`
merge-then-split protocol on two `surfaceCode m` patches by conjugating the smooth split by the
code-space involution `SurfaceDual.dual m` (transversal Hadamard after coordinate transposition on
each patch, `FTQCLean.FT.Surface.LatticeSurgery.RoughStep`), which carries the smooth seam geometry
to the rough seam geometry, the `X`-basis bridge readout to a `Z`-basis bridge readout, and the
`Z`-type Pauli frame to an onsite `X`-type Pauli frame along the two facing rough rows:

* `LatticeSurgery.Seam.SplitXX.frameMaskXX`, `frameMaskXX_geometry`, `frameX`: the physical
  `X`-type Pauli frame acting strictly on the two facing rough rows (`p.1 = Fin.last m` of the
  first patch and `p.1 = 0` of the second patch) with the bridge prefix parity.
* `LatticeSurgery.Seam.SplitXX.protocolBranchXX_eq_smul`: each physical branch is a scalar
  multiple of the logical `X̄₁ X̄₂` parity projector
  `parityProjXX m (∑ r, seamBits j r)`.
* `LatticeSurgery.Seam.SplitXX.parity_channel_XX`: the parity-resolved channel of the `X̄ X̄`
  protocol, tensored with the identity on any finite reference, is the exact logical `X̄₁ X̄₂`
  Lüders instrument.
* `LatticeSurgery.Seam.SplitXX.decoded_branch`, `decoded_branch_eq_smul`: **decoded outcome of
  the physical `X̄ X̄` split** — correcting the raw `X̄ X̄` split with a decoded bridge word
  `t + δ` yields the ideal corrected branch followed by the physical `X`-type Pauli `frameX δ`.
* `LatticeSurgery.Seam.SplitXX.decoded_Z`, `decoded_X`, `exists_zSign_eq_one`: on the incoming
  two-patch code space, a wrongly decoded bridge word `t + δ` (`δ ≠ 0`) flips the former
  rough-boundary `Z`-checks incident to bridges with `δ i = 1` (at least one `Z`-check flips to
  `-1`) while leaving every old `X`-check positive. Thus a rough-split decoding error is an
  `X`-type data error with nonzero syndrome on the outgoing patches, not a logical Pauli.
-/

open Finset Matrix
open Toric.Extraction (sign_add)
open LatticeSurgery LatticeSurgery.Seam LatticeSurgery.Seam.Split SurfaceDual

namespace LatticeSurgery.Seam.SplitXX

variable {m : ℕ}

/-- The binary mask of the physical `X`-type Pauli frame on the two facing rough rows of the
outgoing `surfaceCode m` patches (Gottesman §17.3.3; dual of `Split.frameMask`). -/
def frameMaskXX (t : Fin m → F2) : Patches m → F2 := frameMask t ∘ trP m

/-- The `X`-frame acts strictly on the bottom row (`p.1 = Fin.last m`) of the first patch and the
top row (`p.1 = 0`) of the second patch, leaving dual qubits and all other rows untouched. -/
theorem frameMaskXX_geometry (t : Fin m → F2) : frameMaskXX t =
    Sum.elim
      (Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) =>
        if p.1 = Fin.last m then prefixParity t p.2 else 0) (fun _ => 0))
      (Sum.elim (fun p : Fin (m + 1) × Fin (m + 1) =>
        if p.1 = 0 then prefixParity t p.2 else 0) (fun _ => 0)) := by
  rw [frameMaskXX, frame_geometry]
  funext q
  rcases q with (⟨r, c⟩ | u) | (⟨r, c⟩ | u) <;> rfl

/-- The physical `X`-type Pauli frame for the rough (`X̄ X̄`) split (DKLP §6.3, §8.3). -/
def frameX (t : Fin m → F2) : Pauli (Patches m) := Pauli.ofX (frameMaskXX t)

theorem frameX_toMatrix_eq_dual_conj (t : Fin m → F2) :
    Pauli.toMatrix (frameX t) = dual m * Pauli.toMatrix (frame t) * dual m :=
  (dual_conj_ofZ (frameMask t)).symm

/-- The rough-split `X`-frames compose additively in the bridge word (DKLP §6.3). -/
theorem frameX_toMatrix_add (t δ : Fin m → F2) :
    Pauli.toMatrix (frameX (t + δ)) = Pauli.toMatrix (frameX δ) * Pauli.toMatrix (frameX t) := by
  rw [frameX_toMatrix_eq_dual_conj, frame_toMatrix_add, frameX_toMatrix_eq_dual_conj,
    frameX_toMatrix_eq_dual_conj]
  have h : dual m * (Pauli.toMatrix (frame δ) * Pauli.toMatrix (frame t)) * dual m =
      (dual m * Pauli.toMatrix (frame δ) * dual m) *
        (dual m * Pauli.toMatrix (frame t) * dual m) := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (dual m) (dual m), dual_mul_self, Matrix.one_mul]
  exact h

/-- Logical `X̄₁ X̄₂` parity projector on the two `surfaceCode m` patches (Gottesman §17.3.3). -/
noncomputable abbrev parityProjXX (m : ℕ) (b : F2) :=
  Pauli.measProj (Pauli.ofX (dualMask m)) b

/-- The raw (pre-feedback) physical `X̄ X̄` merge-and-bridge-readout branch on the two
`surfaceCode m` patches (dual of `readOp q * branch p`). -/
noncomputable def rawBranchXX (p : (Seam.round m).Index) (q : (Split.measure m).Index) :
    Matrix (Patches m → F2) (Patches m → F2) ℂ :=
  dual m * (readOp q * branch p) * dual m

/-- The corrected physical branch of the `X̄ X̄` merge-then-split protocol on the two
`surfaceCode m` patches (dual of `Split.protocolBranch`). -/
noncomputable def protocolBranchXX (j : (protocol m).Index) :
    Matrix (Patches m → F2) (Patches m → F2) ℂ :=
  dual m * protocolBranch j * dual m

/-- Factorization of the corrected physical `X̄ X̄` branch into the raw bridge-readout branch
followed by the physical `X`-frame `frameX (bridgeBits j)`. -/
theorem protocolBranchXX_components (j : (protocol m).Index) :
    protocolBranchXX j =
      Pauli.toMatrix (frameX (bridgeBits j)) * rawBranchXX (parts j).1 (parts j).2.1 := by
  rw [protocolBranchXX, protocol_components, frameX_toMatrix_eq_dual_conj, rawBranchXX]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (dual m) (dual m), dual_mul_self, Matrix.one_mul]

/-- **Exact logical action of each physical `X̄ X̄` branch** (Gottesman §17.3.3): every branch is a
scalar multiple of the logical `X̄₁ X̄₂` parity projector of the recorded seam parity. -/
theorem protocolBranchXX_eq_smul (j : (protocol m).Index) :
    protocolBranchXX j =
      scalar (seamBits j) (bridgeBits j) • parityProjXX m (∑ r, seamBits j r) := by
  rw [protocolBranchXX, protocol_branch, Matrix.mul_smul, Matrix.smul_mul, dual_parityProj]

/-- After the physical `X`-frame feedback, the two outgoing patches lie in their joint code
space `(incoming m).codeSpace`. -/
theorem corrected_mem_XX (j : (protocol m).Index) {ψ : (Patches m → F2) → ℂ}
    (h : ψ ∈ (incoming m).codeSpace) : protocolBranchXX j *ᵥ ψ ∈ (incoming m).codeSpace := by
  rw [protocolBranchXX, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  exact dual_mem_codeSpace (corrected_mem j (dual_mem_codeSpace h))

open scoped Kronecker in
/-- **Parity-resolved Lüders instrument of the physical `X̄ X̄` split** (Gottesman §17.3.3,
Horsman et al. §3): summed over all seam and bridge records of parity `b`, the corrected physical
`X̄ X̄` protocol implements the exact logical `X̄₁ X̄₂` projector channel on any joint state with an
arbitrary finite reference `R`. -/
theorem parity_channel_XX {R : Type} [Fintype R] [DecidableEq R] (b : F2)
    (ρ : Matrix ((Patches m → F2) × R) ((Patches m → F2) × R) ℂ) :
    (∑ j : (protocol m).Index with ∑ r, seamBits j r = b,
      (protocolBranchXX j ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (protocolBranchXX j ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
      (parityProjXX m b ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
        (parityProjXX m b ⊗ₖ (1 : Matrix R R ℂ))ᴴ := by
  classical
  let A := parityProjXX m b ⊗ₖ (1 : Matrix R R ℂ)
  let c := ((2 : ℂ)⁻¹ ^ m) * ((2 : ℂ)⁻¹ ^ m)
  have term (j : (protocol m).Index) (h : ∑ r, seamBits j r = b) :
      (protocolBranchXX j ⊗ₖ (1 : Matrix R R ℂ)) * ρ *
          (protocolBranchXX j ⊗ₖ (1 : Matrix R R ℂ))ᴴ = c • (A * ρ * Aᴴ) := by
    rw [protocolBranchXX_eq_smul, h, smul_kronecker, Matrix.conjTranspose_smul, Matrix.smul_mul,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, scalar_norm]
  calc
    _ = ∑ _j ∈ univ.filter (fun j : (protocol m).Index => ∑ r, seamBits j r = b),
        c • (A * ρ * Aᴴ) := sum_congr rfl fun j hj => term j (mem_filter.mp hj).2
    _ = _ := by
      rw [sum_const, count_records, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
      simp [c, A, ← mul_assoc]

/-- **Decoded outcome of the physical `X̄ X̄` split** (DKLP §6.3, Horsman et al. §3–§4):
correcting the raw `X̄ X̄` split with a decoded bridge word `t + δ`, where `t` is the read bridge
word, yields the actual corrected branch followed by the physical `X`-type Pauli `frameX δ`. -/
theorem decoded_branch (j : (protocol m).Index) (δ : Fin m → F2) :
    Pauli.toMatrix (frameX (bridgeBits j + δ)) * rawBranchXX (parts j).1 (parts j).2.1 =
      Pauli.toMatrix (frameX δ) * protocolBranchXX j := by
  rw [frameX_toMatrix_add, Matrix.mul_assoc, ← protocolBranchXX_components]

/-- **Decoded outcome of the physical `X̄ X̄` split, explicit form** (DKLP §6.3): the decoded
branch is the logical `X̄₁ X̄₂` projector of the recorded seam parity, with the branch scalar,
followed by the physical `X`-type Pauli `frameX δ`. -/
theorem decoded_branch_eq_smul (j : (protocol m).Index) (δ : Fin m → F2) :
    Pauli.toMatrix (frameX (bridgeBits j + δ)) * rawBranchXX (parts j).1 (parts j).2.1 =
      scalar (seamBits j) (bridgeBits j) •
        (Pauli.toMatrix (frameX δ) * parityProjXX m (∑ r, seamBits j r)) := by
  rw [decoded_branch, protocolBranchXX_eq_smul, Matrix.mul_smul]

/-- The outgoing patch `Z`-checks corresponding to the rough-seam former boundary and bulk checks
(images of the smooth-split `X`-checks under patch transposition `trP m`). -/
def roughZCheck (r : SurfaceMergeXCheck m) : Patches m → F2 :=
  ((surfaceMergeHX m).row r ∘ Sum.inl) ∘ trP m

/-- Each `roughZCheck r` is an actual `Z`-check stabilizer of the two outgoing `surfaceCode m`
patches (`incoming m`). -/
theorem roughZCheck_mem_incoming (r : SurfaceMergeXCheck m) :
    Pauli.ofZ (roughZCheck r) ∈ incoming m := by
  have h1 := restrict_x r
  obtain ⟨g₁, hg₁, g₂, hg₂, heq⟩ := StabCode.mem_sumBlock.mp h1
  have h1' := CSSCode.mem_toStabCode.mp hg₁
  have h2' := CSSCode.mem_toStabCode.mp hg₂
  have hmem : GenPauli.tensor (swapPauli g₁, swapPauli g₂) ∈ incoming m :=
    StabCode.tensor_mem_sumBlock (swapPauli_mem _ hg₁) (swapPauli_mem _ hg₂)
  suffices h : Pauli.ofZ (roughZCheck r) = GenPauli.tensor (swapPauli g₁, swapPauli g₂) by
    rw [h]; exact hmem
  have hx : (GenPauli.tensor (g₁, g₂)).x = (surfaceMergeHX m).row r ∘ Sum.inl := by
    rw [heq]; rfl
  have hz : (GenPauli.tensor (g₁, g₂)).z = 0 := by
    rw [heq]; rfl
  ext1
  · funext q
    rcases q with q | q
    · have := congrFun hz (.inl (trq q)); simpa [GenPauli.tensor_z, swapPauli] using this.symm
    · have := congrFun hz (.inr (trq q)); simpa [GenPauli.tensor_z, swapPauli] using this.symm
  · funext q
    rcases q with q | q
    · have := congrFun hx (.inl (trq q))
      simpa [roughZCheck, trP, GenPauli.tensor_x, swapPauli] using this.symm
    · have := congrFun hx (.inr (trq q))
      simpa [roughZCheck, trP, GenPauli.tensor_x, swapPauli] using this.symm
  · rfl

/-- The outgoing patch `X`-checks corresponding to the old bulk/boundary `X`-checks (images of
the smooth-split `OldZ` checks under patch transposition `trP m`). -/
def roughOldXCheck (r : OldZ m) : Patches m → F2 :=
  ((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl) ∘ trP m

/-- Each `roughOldXCheck r` is an actual `X`-check stabilizer of the two outgoing `surfaceCode m`
patches (`incoming m`). -/
theorem roughOldXCheck_mem_incoming (r : OldZ m) :
    Pauli.ofX (roughOldXCheck r) ∈ incoming m := by
  have h1 := restrict_z r
  obtain ⟨g₁, hg₁, g₂, hg₂, heq⟩ := StabCode.mem_sumBlock.mp h1
  have hmem : GenPauli.tensor (swapPauli g₁, swapPauli g₂) ∈ incoming m :=
    StabCode.tensor_mem_sumBlock (swapPauli_mem _ hg₁) (swapPauli_mem _ hg₂)
  suffices h : Pauli.ofX (roughOldXCheck r) = GenPauli.tensor (swapPauli g₁, swapPauli g₂) by
    rw [h]; exact hmem
  have hx : (GenPauli.tensor (g₁, g₂)).x = 0 := by rw [heq]; rfl
  have hz : (GenPauli.tensor (g₁, g₂)).z = (surfaceMergeHZ m).row (.inl r) ∘ Sum.inl := by
    rw [heq]; rfl
  ext1
  · funext q
    rcases q with q | q
    · have := congrFun hz (.inl (trq q))
      simpa [roughOldXCheck, trP, GenPauli.tensor_z, swapPauli] using this.symm
    · have := congrFun hz (.inr (trq q))
      simpa [roughOldXCheck, trP, GenPauli.tensor_z, swapPauli] using this.symm
  · funext q
    rcases q with q | q
    · have := congrFun hx (.inl (trq q)); simpa [GenPauli.tensor_x, swapPauli] using this.symm
    · have := congrFun hx (.inr (trq q)); simpa [GenPauli.tensor_x, swapPauli] using this.symm
  · rfl

/-- The `Z`-check sign flip induced by a bridge decoding discrepancy `δ` at check `r` (dual of
`Split.xSign`). -/
abbrev zSign (δ : Fin m → F2) (r : SurfaceMergeXCheck m) : F2 := xSign δ r

private theorem dual_conj_ofX (v : Patches m → F2) :
    dual m * Pauli.toMatrix (Pauli.ofX v) * dual m = Pauli.toMatrix (Pauli.ofZ (v ∘ trP m)) := by
  have h := dual_conj_ofZ (v ∘ trP m)
  rw [Function.comp_assoc, (trP_involutive m).comp_self, Function.comp_id] at h
  calc
    dual m * Pauli.toMatrix (Pauli.ofX v) * dual m
        = dual m * (dual m * Pauli.toMatrix (Pauli.ofZ (v ∘ trP m)) * dual m) * dual m := by
            rw [h]
    _ = Pauli.toMatrix (Pauli.ofZ (v ∘ trP m)) := by
            simp only [Matrix.mul_assoc]
            rw [← Matrix.mul_assoc (dual m) (dual m), dual_mul_self, Matrix.one_mul,
              Matrix.mul_one]

private theorem dual_mul_ofX (v : Patches m → F2) :
    dual m * Pauli.toMatrix (Pauli.ofX v) = Pauli.toMatrix (Pauli.ofZ (v ∘ trP m)) * dual m := by
  rw [← dual_conj_ofX, Matrix.mul_assoc, dual_mul_self, Matrix.mul_one]

private theorem dual_mul_ofZ (v : Patches m → F2) :
    dual m * Pauli.toMatrix (Pauli.ofZ v) = Pauli.toMatrix (Pauli.ofX (v ∘ trP m)) * dual m := by
  rw [← dual_conj_ofZ, Matrix.mul_assoc, dual_mul_self, Matrix.mul_one]

private theorem dual_frame_protocol (j : (protocol m).Index) (δ : Fin m → F2)
    (ψ : (Patches m → F2) → ℂ) :
    dual m *ᵥ (Pauli.toMatrix (frame δ) *ᵥ (protocolBranch j *ᵥ (dual m *ᵥ ψ))) =
      Pauli.toMatrix (frameX δ) *ᵥ (protocolBranchXX j *ᵥ ψ) := by
  have hM : dual m * Pauli.toMatrix (frame δ) * protocolBranch j * dual m =
      Pauli.toMatrix (frameX δ) * protocolBranchXX j := by
    rw [frameX_toMatrix_eq_dual_conj, protocolBranchXX]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (dual m) (dual m), dual_mul_self, Matrix.one_mul]
  calc
    dual m *ᵥ (Pauli.toMatrix (frame δ) *ᵥ (protocolBranch j *ᵥ (dual m *ᵥ ψ)))
        = (dual m * Pauli.toMatrix (frame δ) * protocolBranch j * dual m) *ᵥ ψ := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    _ = (Pauli.toMatrix (frameX δ) * protocolBranchXX j) *ᵥ ψ := congrArg (· *ᵥ ψ) hM
    _ = Pauli.toMatrix (frameX δ) *ᵥ (protocolBranchXX j *ᵥ ψ) := by rw [Matrix.mulVec_mulVec]

/-- **The `Z`-check signs after a wrongly decoded `X̄ X̄` split** (DKLP §6.3): on the incoming
two-patch code space, the output of a decoded rough-split branch has sign `F2.sign ℂ (zSign δ r)`
at the outgoing `Z`-check `roughZCheck r`. -/
theorem decoded_Z (j : (protocol m).Index) (δ : Fin m → F2) (r : SurfaceMergeXCheck m)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Pauli.toMatrix (Pauli.ofZ (roughZCheck r)) *ᵥ
      (Pauli.toMatrix (frameX δ) *ᵥ (protocolBranchXX j *ᵥ ψ)) =
      F2.sign ℂ (zSign δ r) • (Pauli.toMatrix (frameX δ) *ᵥ (protocolBranchXX j *ᵥ ψ)) := by
  have hsmooth := Split.decoded_X j δ r (dual_mem_codeSpace enc)
  have hmul := congrArg (dual m *ᵥ ·) hsmooth
  rw [Matrix.mulVec_smul, dual_frame_protocol, Matrix.mulVec_mulVec, dual_mul_ofX,
    ← Matrix.mulVec_mulVec, dual_frame_protocol] at hmul
  exact hmul

/-- **The old `X`-checks after a wrongly decoded `X̄ X̄` split** (DKLP §6.3): every old patch
`X`-check keeps sign `+1` on the output of a decoded rough-split branch. -/
theorem decoded_X (j : (protocol m).Index) (δ : Fin m → F2) (r : OldZ m)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Pauli.toMatrix (Pauli.ofX (roughOldXCheck r)) *ᵥ
      (Pauli.toMatrix (frameX δ) *ᵥ (protocolBranchXX j *ᵥ ψ)) =
      Pauli.toMatrix (frameX δ) *ᵥ (protocolBranchXX j *ᵥ ψ) := by
  have hsmooth := Split.decoded_Z j δ r (dual_mem_codeSpace enc)
  have hmul := congrArg (dual m *ᵥ ·) hsmooth
  rw [dual_frame_protocol, Matrix.mulVec_mulVec, dual_mul_ofZ, ← Matrix.mulVec_mulVec,
    dual_frame_protocol] at hmul
  exact hmul

/-- **A wrong bridge word in the `X̄ X̄` split is detected** (DKLP §6.3): for every `δ ≠ 0`, some
former rough-boundary `Z`-check of the outgoing patches has sign `-1` after the decoded split. -/
theorem exists_zSign_eq_one {δ : Fin m → F2} (hδ : δ ≠ 0) :
    ∃ r : SurfaceMergeXCheck m, zSign δ r = 1 :=
  Split.exists_xSign_eq_one hδ

end LatticeSurgery.Seam.SplitXX
