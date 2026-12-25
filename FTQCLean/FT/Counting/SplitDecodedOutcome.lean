/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.SurfaceSeamSplitChannel

/-!
# Decoded outcome of the physical `Z̄Z̄` split

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.3 and §8.3 (lattice surgery by code
deformation, Horsman–Fowler–Devitt–Van Meter for the split); the library's physical split
`LatticeSurgery.Seam.Split.protocol` reads the bridge qubits in the `X` basis (outcome word `t`)
and applies the Pauli frame `frame t` on the two facing patch columns. Here the frame is applied
with a **decoded** word `t + δ` instead of the read word `t`.

* `LatticeSurgery.Seam.Split.frame_toMatrix_add`: the frames compose additively.
* `LatticeSurgery.Seam.Split.decoded_branch`: **the split corrected with the decoded word
  `t + δ` is the ideal split branch followed by the physical Pauli `frame δ`**, i.e. by
  `scalar • (frame δ · P_b)` with `P_b` the logical `Z̄Z̄` projector of the recorded parity.
* `LatticeSurgery.Seam.Split.decoded_X`, `decoded_Z`: on the incoming two-patch code space the
  output of a decoded branch has `X`-check signs `xSign δ` (exactly the former boundary checks
  incident to the bridges with `δ i = 1` are flipped) and every old `Z`-check positive.
* `LatticeSurgery.Seam.Split.exists_xSign_eq_one`: a nonzero `δ` flips some `X`-check.

**Scope restriction (split decoding error is a data error):** a wrong bridge word is therefore
not a logical Pauli but a `Z`-type data error with nonzero syndrome left on the outgoing
patches, to be corrected by their next memory rounds. The Pauli-frame class of
`FTQCLean/FT/Counting/SurgeryFrameSoundness.lean` still charges a split bit as a logical
injection (`cnotInject`); the identity here is not fed into that class, and it covers the
`Z̄Z̄` split of `SurfaceSeamSplit` only (no physical `X̄X̄` split was found in the library).
Note `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset Matrix
open Toric.Extraction (bitSign sign_add)

namespace LatticeSurgery.Seam.Split

variable {m : ℕ}

/-- The prefix parity of the bridge word is additive (DKLP §6.3, the split's Pauli frame). -/
theorem prefixParity_add (t δ : Fin m → F2) :
    prefixParity (t + δ) = prefixParity t + prefixParity δ := by
  funext r
  simp only [prefixParity, Pi.add_apply, sum_add_distrib]

/-- The frame mask of the split is additive in the bridge word (DKLP §6.3). -/
theorem frameMask_add (t δ : Fin m → F2) :
    frameMask (t + δ) = frameMask t + frameMask δ := by
  rw [frame_geometry, frame_geometry, frame_geometry, prefixParity_add]
  funext q
  rcases q with (⟨r, c⟩ | u) | (⟨r, c⟩ | u) <;> simp only [Sum.elim_inl, Sum.elim_inr,
    Pi.add_apply, add_zero] <;> split_ifs <;> simp

/-- The split frames compose: the frame of `t + δ` is the frame of `t` followed by the frame of
`δ` (DKLP §6.3). -/
theorem frame_toMatrix_add (t δ : Fin m → F2) :
    Pauli.toMatrix (frame (t + δ)) = Pauli.toMatrix (frame δ) * Pauli.toMatrix (frame t) := by
  rw [frame_diagonal, frame_diagonal, frame_diagonal, diagonal_mul_diagonal]
  congr 1
  funext x
  rw [frameMask_add, add_dotProduct, sign_add, mul_comm]

/-- **Decoded outcome of the split** (DKLP §6.3): correcting the physical split with the
decoded bridge word `t + δ`, where `t` is the read word, gives the actual corrected branch
followed by the physical Pauli `frame δ`. -/
theorem decoded_branch (j : (protocol m).Index) (δ : Fin m → F2) :
    Pauli.toMatrix (frame (bridgeBits j + δ)) * (readOp (parts j).2.1 * branch (parts j).1) =
      Pauli.toMatrix (frame δ) * protocolBranch j := by
  rw [frame_toMatrix_add, Matrix.mul_assoc, ← protocol_components]

/-- **Decoded outcome of the split, explicit form** (DKLP §6.3): the decoded branch is the
logical `Z̄Z̄` projector of the recorded seam parity, with the branch scalar, followed by the
physical Pauli `frame δ`. -/
theorem decoded_branch_eq_smul (j : (protocol m).Index) (δ : Fin m → F2) :
    Pauli.toMatrix (frame (bridgeBits j + δ)) * (readOp (parts j).2.1 * branch (parts j).1) =
      scalar (seamBits j) (bridgeBits j) •
        (Pauli.toMatrix (frame δ) * parityProj m (∑ r, seamBits j r)) := by
  rw [decoded_branch, protocol_branch, Matrix.mul_smul]

/-- **The `X`-check signs after a wrongly decoded split** (DKLP §6.3): on the incoming
two-patch code space, the output of a decoded branch has the sign `xSign δ r` at the former
boundary `X`-check `r`. -/
theorem decoded_X (j : (protocol m).Index) (δ : Fin m → F2) (r : SurfaceMergeXCheck m)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Pauli.toMatrix (Pauli.ofX ((surfaceMergeHX m).row r ∘ Sum.inl)) *ᵥ
      (Pauli.toMatrix (frame δ) *ᵥ (protocolBranch j *ᵥ ψ)) =
      bitSign (xSign δ r) • (Pauli.toMatrix (frame δ) *ᵥ (protocolBranch j *ᵥ ψ)) := by
  let u := (surfaceMergeHX m).row r ∘ Sum.inl
  let φ := protocolBranch j *ᵥ ψ
  have fixed : Pauli.toMatrix (Pauli.ofX u) *ᵥ φ = φ :=
    StabCode.mem_codeSpace.mp (corrected_mem j enc) _ (restrict_x r)
  funext y
  have eq := congrFun fixed y
  rw [translate] at eq
  rw [translate, Pi.smul_apply, smul_eq_mul, frame_diagonal, mulVec_diagonal, mulVec_diagonal,
    dotProduct_sub, sub_eq_add_neg, CharTwo.neg_eq, frame_X, sign_add]
  change _ * _ * φ (y - u) = _ * (_ * φ y)
  rw [eq]
  ring

/-- **The old `Z`-checks after a wrongly decoded split** (DKLP §6.3): every old patch
`Z`-check keeps the sign `+1` on the output of a decoded branch. -/
theorem decoded_Z (j : (protocol m).Index) (δ : Fin m → F2) (r : OldZ m)
    {ψ : (Patches m → F2) → ℂ} (enc : ψ ∈ (incoming m).codeSpace) :
    Pauli.toMatrix (Pauli.ofZ ((surfaceMergeHZ m).row (.inl r) ∘ Sum.inl)) *ᵥ
      (Pauli.toMatrix (frame δ) *ᵥ (protocolBranch j *ᵥ ψ)) =
      Pauli.toMatrix (frame δ) *ᵥ (protocolBranch j *ᵥ ψ) := by
  let u := (surfaceMergeHZ m).row (.inl r) ∘ Sum.inl
  let φ := protocolBranch j *ᵥ ψ
  have fixed : Pauli.toMatrix (Pauli.ofZ u) *ᵥ φ = φ :=
    StabCode.mem_codeSpace.mp (corrected_mem j enc) _ (restrict_z r)
  funext y
  have eq := congrFun fixed y
  rw [Pauli.toMatrix_ofZ_mulVec_apply] at eq
  rw [Pauli.toMatrix_ofZ_mulVec_apply, frame_diagonal, mulVec_diagonal]
  change _ * (_ * φ y) = _ * φ y
  rw [mul_left_comm, eq]

/-- **A wrong bridge word is detected** (DKLP §6.3): for `δ ≠ 0` some former boundary
`X`-check has sign `-1` after the decoded split. -/
theorem exists_xSign_eq_one {δ : Fin m → F2} (hδ : δ ≠ 0) :
    ∃ r : SurfaceMergeXCheck m, xSign δ r = 1 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hδ
  refine ⟨.inl (i, Fin.last m), ?_⟩
  simp only [xSign, ite_true]
  generalize δ i = a at hi
  fin_cases a
  · exact absurd rfl hi
  · rfl

end LatticeSurgery.Seam.Split
