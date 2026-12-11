/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversalLogic

/-!
# The Hadamard gadget with a noisy patch rotation in place of the relabelling

Gottesman, *Surviving as a Quantum Computer in a Classical World*, §17.3.4 (Hadamard by a
transversal gate and a rotation of the patch, Fig. 17.24) and §17.3.5.
`SurfaceComputation.hadamardStep` realizes the logical Hadamard by `SurfaceUniversal.hadT`, the
transversal Hadamard followed by the transposition of the lattice, a relabelling that is not a
physical operation. Physically the transposition is the rotation of the patch, a sequence of
noisy merges and splits. The rotation is described in the library in the stabilizer formalism
(`PatchRotation.hadamard_allL`, `PatchRotation.noisy_rotation_allL`): the output lies in the
code, and the logical operators of the output act as the exchanged logical operators of the
input. This file makes that description sufficient for a step of the register.

## Main definitions and statements

* `RotatedHadamard`: a noisy gadget on one patch (transversal Hadamard, rotation, decoders and
  frame correction) given by its Kraus operators `op ω`, a failure event with a cluster
  witness, and, off the failure event, the stabilizer description: `op ω` preserves the code
  space and exchanges `X̄` and `Z̄`.
* `eq_smul_hadT_of_logical`: an operator that preserves the code space of a patch and exchanges
  `X̄` and `Z̄` on it is a multiple of `hadT` there (the code encodes one qubit).
* `RotatedHadamard.law`, `RotatedHadamard.step`: the gadget as a two-patch step with ideal
  operation `onL (hadT m)` and no requirement; `RotatedHadamard.witnessed_step`.
* `RotatedHadamard.ofRelabel`: the relabelling itself is an instance (with no failure).

## Restrictions

The instance of `RotatedHadamard` for the rotation of Fig. 17.24 is not constructed here: it
needs the rotation with repeated noisy rounds as an operator (the library has the single-round
operator `noisyBranch (rotProto L)` and, separately, the sixteen repeated-round decoding
problems `PatchRotation.RegionCode.trProblem`), and the identification of the data patch
`patchD L` and of the rotated patch `patchDRot L` with `surfaceCode (L - 1)`.
-/

open Finset Matrix

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.Seam SurfaceUniversal PatchRegister

variable {m : ℕ} {Ω Loc : Type*}

/-- The indicator of the `X` stabilizer space `C_X` of `surfaceCode m`, the unnormalized
encoded `|0̄⟩`. -/
private noncomputable def stabInd (m : ℕ) : (SurfaceQubit m → F2) → ℂ :=
  nX m • (surfaceLogicalBlock m).ket 0

open scoped Classical in
/-- The values of the indicator of `C_X`. -/
private theorem stabInd_apply (x : SurfaceQubit m → F2) :
    stabInd m x = if x ∈ (surfaceCode m).C_X then 1 else 0 := by
  rw [stabInd, Pi.smul_apply, ket_eq_coset, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
    ← mul_assoc, mul_inv_cancel₀ (nX_ne_zero m), one_mul, zero_smul, CSSCode.cosetState,
    sub_zero]

/-- The indicator of `C_X` is a code state. -/
private theorem stabInd_mem : stabInd m ∈ (surfaceCode m).toStabCode.codeSpace :=
  Submodule.smul_mem _ _ ((surfaceLogicalBlock m).ket_mem_codeSpace 0)

/-- The conditions `x + X̄ ∈ C_X` and `x ∈ C_X` exclude each other. -/
private theorem not_mem_of_add_surfaceXLog {x : SurfaceQubit m → F2}
    (h : x + surfaceXLog m ∈ (surfaceCode m).C_X) : x ∉ (surfaceCode m).C_X := fun hx =>
  surfaceXLog_not_mem m (by
    have := (surfaceCode m).C_X.sub_mem h hx
    rwa [add_sub_cancel_left] at this)

/-- **A code state of `surfaceCode m` is determined by its values at `0` and `X̄`**:
`ψ = ψ(0) E + ψ(X̄) X̄ E` with `E` the indicator of `C_X`. -/
private theorem eq_of_mem_codeSpace {ψ : (SurfaceQubit m → F2) → ℂ}
    (hψ : ψ ∈ (surfaceCode m).toStabCode.codeSpace) :
    ψ = ψ 0 • stabInd m +
      ψ (surfaceXLog m) • (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ stabInd m) := by
  classical
  funext x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, toMatrix_ofX_mulVec_apply,
    stabInd_apply]
  have hsub : x - surfaceXLog m = x + surfaceXLog m := by
    funext q
    simp only [Pi.sub_apply, Pi.add_apply]
    generalize x q = a
    generalize surfaceXLog m q = b
    revert a b
    decide
  have hc := coset_ind_add x
  rw [hsub] at hc
  by_cases h1 : x ∈ (surfaceCode m).C_X
  · have h2 : x + surfaceXLog m ∉ (surfaceCode m).C_X := fun h => not_mem_of_add_surfaceXLog h h1
    simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, add_zero]
    simpa using apply_add_of_mem hψ 0 h1
  · by_cases h2 : x + surfaceXLog m ∈ (surfaceCode m).C_X
    · simp only [h1, h2, ↓reduceIte, mul_one, mul_zero, zero_add]
      have e : surfaceXLog m + (x + surfaceXLog m) = x := by
        rw [add_comm x, ← add_assoc, F2.vec_add_self, zero_add]
      rw [← apply_add_of_mem hψ (surfaceXLog m) h2, e]
    · simp only [h1, h2, ↓reduceIte, add_zero] at hc ⊢
      have h3 : x ∉ (surfaceCode m).C_Z.dual := fun h => by simp [h] at hc
      simp [apply_eq_zero_of_not_mem hψ h3]

/-- The indicator of `C_X` is fixed by `Z̄`. -/
private theorem logZ_mulVec_stabInd :
    Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ stabInd m = stabInd m := by
  classical
  funext x
  rw [toMatrix_ofZ_mulVec_apply, stabInd_apply]
  split_ifs with h
  · rw [dotProduct_comm, LinearCode.mem_dual.1 (surfaceZLogRight_mem_dual_C_X m) x h,
      CodeDeformation.sgn_zero, mul_one]
  · rw [mul_zero]

/-- A code state fixed by `Z̄` is a multiple of the indicator of `C_X`. -/
private theorem eq_smul_stabInd {f : (SurfaceQubit m → F2) → ℂ}
    (hf : f ∈ (surfaceCode m).toStabCode.codeSpace)
    (hz : Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ f = f) : f = f 0 • stabInd m := by
  have h1 : f (surfaceXLog m) = 0 := by
    have h := congrFun hz (surfaceXLog m)
    rw [toMatrix_ofZ_mulVec_apply, dotProduct_comm, surfaceXLog_dotProduct_surfaceZLogRight,
      CodeDeformation.sgn_one, neg_one_mul] at h
    exact CharZero.neg_eq_self_iff.1 h
  conv_lhs => rw [eq_of_mem_codeSpace hf, h1, zero_smul, add_zero]

/-- **An operator that exchanges the logical operators is the logical Hadamard.** If `G` maps
the code space of a patch into itself and satisfies `G X̄ = Z̄ G` and `G Z̄ = X̄ G` on it, then
`G` is a multiple of `hadT m` on the code space. -/
theorem eq_smul_hadT_of_logical {G : Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ}
    (hmem : ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace,
      G *ᵥ ψ ∈ (surfaceCode m).toStabCode.codeSpace)
    (hX : ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace,
      G *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ ψ) =
        Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ (G *ᵥ ψ))
    (hZ : ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace,
      G *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ ψ) =
        Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ (G *ᵥ ψ)) :
    ∃ κ : ℂ, ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace, G *ᵥ ψ = κ • (hadT m *ᵥ ψ) := by
  set X := Pauli.toMatrix (Pauli.ofX (surfaceXLog m))
  set Z := Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m))
  set M : Matrix _ _ ℂ := hadT m * G
  have hM : ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace, M *ᵥ ψ ∈
      (surfaceCode m).toStabCode.codeSpace := fun ψ hψ => by
    rw [← mulVec_mulVec]
    exact hadT_mem (hmem ψ hψ)
  have hMX : ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace, M *ᵥ (X *ᵥ ψ) = X *ᵥ (M *ᵥ ψ) :=
    fun ψ hψ => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hX ψ hψ, hadT_mulVec_logZ (hmem ψ hψ)]
  have hMZ : ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace, M *ᵥ (Z *ᵥ ψ) = Z *ᵥ (M *ᵥ ψ) :=
    fun ψ hψ => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, hZ ψ hψ, hadT_mulVec_logX (hmem ψ hψ)]
  set κ := (M *ᵥ stabInd m) 0
  have hE : M *ᵥ stabInd m = κ • stabInd m :=
    eq_smul_stabInd (hM _ stabInd_mem) (by rw [← hMZ _ stabInd_mem, logZ_mulVec_stabInd])
  refine ⟨κ, fun ψ hψ => ?_⟩
  have hMψ : M *ᵥ ψ = κ • ψ := by
    conv_lhs => rw [eq_of_mem_codeSpace hψ]
    conv_rhs => rw [eq_of_mem_codeSpace hψ]
    rw [mulVec_add, mulVec_smul, mulVec_smul, hMX _ stabInd_mem, hE, mulVec_smul, smul_add,
      smul_comm κ, smul_comm κ]
  calc G *ᵥ ψ = hadT m *ᵥ (M *ᵥ ψ) := by
        rw [mulVec_mulVec, ← Matrix.mul_assoc, hadT_mul_self, Matrix.one_mul]
    _ = κ • (hadT m *ᵥ ψ) := by rw [hMψ, mulVec_smul]

/-- **A noisy Hadamard gadget of one patch in the stabilizer description**: the Kraus operator
`op ω` of the transversal Hadamard followed by the rotation of the patch with its decoders and
frame correction; a failure event `fails` with a cluster witness of weight `β` on `region`;
and, on every run without failure, `op ω` preserves the code space and exchanges the logical
operators `X̄` and `Z̄`. -/
structure RotatedHadamard (Ω Loc : Type*) (path : Ω → Finset Loc) (m : ℕ) (p β : ℝ) where
  /-- The Kraus operator of the run. -/
  op : Ω → Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ
  /-- The failure event. -/
  fails : Ω → Prop
  /-- The fault locations of the gadget. -/
  region : Finset Loc
  mem : ∀ ω, ¬ fails ω → ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace,
    op ω *ᵥ ψ ∈ (surfaceCode m).toStabCode.codeSpace
  logX : ∀ ω, ¬ fails ω → ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace,
    op ω *ᵥ (Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ (op ω *ᵥ ψ)
  logZ : ∀ ω, ¬ fails ω → ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace,
    op ω *ᵥ (Pauli.toMatrix (Pauli.ofZ (surfaceZLogRight m)) *ᵥ ψ) =
      Pauli.toMatrix (Pauli.ofX (surfaceXLog m)) *ᵥ (op ω *ᵥ ψ)
  witnessed : Witnessed path (fun _ => p) region fails β

namespace RotatedHadamard

variable {path : Ω → Finset Loc} {p β : ℝ}

/-- **The law of the gadget**: off its failure event it acts on the code space as a multiple of
the logical Hadamard `hadT m`. -/
theorem law (R : RotatedHadamard Ω Loc path m p β) (ω : Ω) (hf : ¬ R.fails ω) :
    ∃ κ : ℂ, ∀ ψ ∈ (surfaceCode m).toStabCode.codeSpace, R.op ω *ᵥ ψ = κ • (hadT m *ᵥ ψ) :=
  eq_smul_hadT_of_logical (R.mem ω hf) (R.logX ω hf) (R.logZ ω hf)

/-- The law on the left patch of a pair. -/
theorem onL_law (R : RotatedHadamard Ω Loc path m p β) (ω : Ω) (hf : ¬ R.fails ω) :
    ∃ κ : ℂ, ∀ ψ ∈ (incoming m).codeSpace,
      onL (R.op ω) *ᵥ ψ = κ • (onL (hadT m) *ᵥ ψ) := by
  obtain ⟨κ, hκ⟩ := R.law ω hf
  refine ⟨κ, fun ψ hψ => ?_⟩
  funext u
  rw [Pi.smul_apply, onL_mulVec, onL_mulVec, hκ _ ((mem_sumBlock_iff.1 hψ).1 _)]
  rfl

/-- **The Hadamard gadget with rotation as a two-patch step**: `op ω` on the left patch, with
ideal operation the logical Hadamard of the left patch and no requirement. -/
noncomputable def step (R : RotatedHadamard Ω Loc path m p β) :
    Step Ω (Early.Word m) (incoming m).codeSpace where
  op ω := onL (R.op ω)
  ideal _ := onL (hadT m)
  fails := R.fails
  needs _ := True
  law ω hf _ := R.onL_law ω hf
  maps _ _ hψ := onL_mem (fun _ hφ => hadT_mem hφ) hψ

/-- The gadget is witnessed on its region with its weight. -/
theorem witnessed_step (R : RotatedHadamard Ω Loc path m p β) :
    Witnessed path (fun _ => p) R.region R.step.fails β :=
  R.witnessed

/-- The relabelling `hadT m` is a gadget that never fails: the structure is inhabited, and
`hadamardStep` is `RotatedHadamard.step` of it followed by memory. -/
noncomputable def ofRelabel (path : Ω → Finset Loc) (m : ℕ) (p : ℝ) :
    RotatedHadamard Ω Loc path m p 0 where
  op _ := hadT m
  fails _ := False
  region := ∅
  mem _ _ _ hψ := hadT_mem hψ
  logX _ _ _ hψ := hadT_mulVec_logX hψ
  logZ _ _ _ hψ := hadT_mulVec_logZ hψ
  witnessed := Witnessed.bot ∅

end RotatedHadamard

end SurfaceComputation
