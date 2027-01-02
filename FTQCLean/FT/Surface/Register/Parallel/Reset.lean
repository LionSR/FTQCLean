/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Register
import FTQCLean.FT.Surface.Register.CNOT
import FTQCLean.FT.Counting.Peierls

/-!
# Normalized destructive readout and reset on a register

The ideal instrument measures every qubit of the patch, returns the
logical Z value and resets the patch. The internal raw word is summed.
The representative used in `readStep` gives the same branch on the code,
but summing just its two representatives would lose normalization.
For a good readout, translating the full word by the physical error is
a bijection which preserves the visible logical bit on the code support.
-/

open Matrix Finset SurfaceComputation SurfaceUniversal PatchRegister LatticeSurgery

namespace PatchRegister

variable {α I : Type} {n : ℕ}

theorem onPatch_adjoint (k : Fin n) (A : Matrix (α → F2) (α → F2) ℂ) :
    (onPatch k A)ᴴ = onPatch k Aᴴ := by
  classical
  ext x y
  have rev : OffP k y x ↔ OffP k x y := by
    constructor <;> intro h l hl <;> exact (h l hl).symm
  by_cases h : OffP k x y <;> simp [onPatch, rev, h]

theorem onPatch_tp [Fintype α] [DecidableEq α] [Fintype I] (k : Fin n)
    {A : I → Matrix (α → F2) (α → F2) ℂ} (tp : Kraus.IsTP A) :
    Kraus.IsTP (fun r => onPatch k (A r)) := by
  unfold Kraus.IsTP at *
  simp_rw [onPatch_adjoint, onPatch_mul]
  refine Eq.trans ?_ (onPatch_one (α := α) k)
  rw [← tp]
  ext x y
  simp only [onPatch, Matrix.sum_apply, Finset.sum_mul]

theorem local_mem [Fintype α] [DecidableEq α] {S : StabCode α} {ψ : Reg n α → ℂ}
    (enc : ψ ∈ regCode n S) (k : Fin n) (x : Reg n α) :
    (fun y => ψ (setP k x y)) ∈ S.codeSpace := by
  rw [StabCode.mem_codeSpace]
  intro g hg
  funext y
  have h := congrFun (enc k g hg) (setP k x y)
  rw [onPatch_mulVec, getP_setP] at h
  simpa only [setP_setP, Matrix.mulVec, dotProduct] using h

end PatchRegister

namespace LatticeSurgery.Seam.Parallel

variable {n m : ℕ}

abbrev PatchWord (m : ℕ) := SurfaceQubit m → F2

namespace Readout

/-- On the full Hilbert space the operation is a computational-basis
measurement followed by preparation of the supplied vector. -/
noncomputable def replace {X : Type} [DecidableEq X] (φ : X → ℂ) (y : X) :=
  vecMulVec φ (Pi.single y 1)

theorem tp_replace {X : Type} [Fintype X] [DecidableEq X] {φ : X → ℂ}
    (norm : mass φ = 1) : Kraus.IsTP (replace φ) := by
  have h := (mass_complex φ).symm.trans (congrArg Complex.ofReal norm)
  rw [Complex.ofReal_one] at h
  unfold Kraus.IsTP
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, replace, vecMulVec_apply,
    Pi.single_apply, mul_ite, mul_one, mul_zero, apply_ite star, star_zero, ite_mul, zero_mul]
  rw [sum_comm]
  by_cases eq : x = y
  · subst y
    simpa [dotProduct] using h
  · simp [eq]

noncomputable def rawBit (z : PatchWord m) : F2 := surfaceZLogRight m ⬝ᵥ z

noncomputable def decoded (y : PatchWord m) := readOutcome (readProblem m).minWeightDecoder y

def Fails (e : PatchWord m) : Prop :=
  (readProblem m).L *ᵥ (e + (readProblem m).minWeightDecoder.decode
    ((readProblem m).H *ᵥ e)) ≠ 0

theorem decoded_eq {e : PatchWord m} (good : ¬ Fails e) {z : PatchWord m}
    (hz : z ∈ (surfaceCode m).C_Z.dual) : decoded (z + e) = rawBit z := by
  have hs : (readProblem m).H *ᵥ z = 0 := (mem_surfaceCode_C_Z_dual_iff _).mp hz
  have hf := not_not.mp good
  have hx : e + (readProblem m).minWeightDecoder.decode ((readProblem m).H *ᵥ e) ∈
      (surfaceCode m).C_X := by
    rwa [← CSSCode.xDistProblem_L_mulVec_eq_zero_iff (surfaceCode m)
      (hgpHZ (openRepCheck m) (openRepCheck m))]
  have orth := LinearCode.mem_dual.1 (surfaceZLogRight_mem_dual_C_X m) _ hx
  rw [decoded, readOutcome, Matrix.mulVec_add, hs, zero_add, add_assoc, dotProduct_add,
    dotProduct_comm _ (e + _), orth, add_zero]
  rfl

noncomputable def ideal (i : Fin n) (φ : PatchWord m → ℂ) (z : PatchWord m) :=
  onPatch i (replace φ z)

noncomputable def actual (i : Fin n) (out : PatchWord m → ℂ) (e y : PatchWord m) :=
  onPatch i (replace out y * Pauli.toMatrix (Pauli.ofX e))

theorem tp_ideal (i : Fin n) {φ : PatchWord m → ℂ} (norm : mass φ = 1) :
    Kraus.IsTP (ideal i φ) := onPatch_tp i (tp_replace norm)

theorem tp_actual (i : Fin n) {out : PatchWord m → ℂ} (norm : mass out = 1)
    (e : PatchWord m) : Kraus.IsTP (actual i out e) :=
  onPatch_tp i (tp_after (tp_replace norm) ((Matrix.conjTranspose_mul_of_mem_unitaryGroup
    (Pauli.toMatrix_mem_unitaryGroup _))))

theorem actual_eq (i : Fin n) (out : PatchWord m → ℂ) (e z : PatchWord m) :
    actual i out e (z + e) = ideal i out z := by
  unfold actual ideal
  congr 1
  apply Matrix.mulVec_injective
  funext χ
  rw [← Matrix.mulVec_mulVec, replace, replace, vecMulVec_single_mulVec,
    vecMulVec_single_mulVec, Pauli.toMatrix_ofX_mulVec_apply, add_assoc, F2.vec_add_self, add_zero]

theorem ideal_apply (i : Fin n) (φ : PatchWord m → ℂ) (z : PatchWord m)
    (ψ : SurfReg n m → ℂ) (x : SurfReg n m) :
    (ideal i φ z *ᵥ ψ) x = ψ (setP i x z) * φ (getP i x) := by
  rw [ideal, onPatch_mulVec]
  exact congrFun (vecMulVec_single_mulVec φ z (fun y => ψ (setP i x y))) (getP i x)

theorem ideal_smul (i : Fin n) (a : ℂ) (φ : PatchWord m → ℂ) (z : PatchWord m) :
    ideal i (a • φ) z = a • ideal i φ z := by
  rw [ideal, replace, Matrix.smul_vecMulVec, onPatch_smul]
  rfl

theorem maps (i : Fin n) {φ : PatchWord m → ℂ} (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (z : PatchWord m) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ideal i φ z *ᵥ ψ ∈ surfRegCode n m := by
  apply SurfaceCNOT.onPatch_mem _ enc
  intro g hg
  refine ⟨1, one_mem _, ?_⟩
  rw [map_one, Matrix.mul_one, replace, Matrix.mul_vecMulVec,
    StabCode.mem_codeSpace.mp hφ g hg]

theorem off_support (i : Fin n) (φ : PatchWord m → ℂ) {z : PatchWord m}
    (hz : z ∉ (surfaceCode m).C_Z.dual) {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ideal i φ z *ᵥ ψ = 0 := by
  funext x
  rw [ideal_apply, show ψ (setP i x z) = 0 from
    CSSCode.apply_eq_zero_of_mem_codeSpace _ (local_mem enc i x) hz, zero_mul]
  rfl

/-- The decoded bit selects the same subsequent operation, including
when the reset itself depends on a noisy supply. -/
theorem continuation (i : Fin n) {out φ : PatchWord m → ℂ}
    (ho : mass out = 1) (hφ : mass φ = 1) (delivered : ∃ a : ℂ, out = a • φ)
    {e : PatchWord m} (good : ¬ Fails e)
    (C : F2 → (SurfReg n m → ℂ) → ℝ)
    (scales : ∀ b (a : ℂ) (ψ : SurfReg n m → ℂ), C b (a • ψ) = Complex.normSq a * C b ψ)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ y, C (decoded y) (actual i out e y *ᵥ ψ) =
      ∑ z, C (rawBit z) (ideal i φ z *ᵥ ψ) := by
  obtain ⟨a, rfl⟩ := delivered
  rw [mass_smul, hφ, mul_one] at ho
  rw [← Equiv.sum_comp (Equiv.addRight e)]
  refine sum_congr rfl fun z _ => ?_
  rw [show (Equiv.addRight e) z = z + e from rfl, actual_eq, ideal_smul, Matrix.smul_mulVec,
    scales, ho, one_mul]
  by_cases hz : z ∈ (surfaceCode m).C_Z.dual
  · rw [decoded_eq good hz]
  · have h0 (b : F2) : C b 0 = 0 := by simpa using scales b 0 0
    rw [off_support _ _ hz enc, h0, h0]

/-- A code vector has a constant value on each measured logical coset. -/
theorem representative {χ : PatchWord m → ℂ} (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace)
    {z : PatchWord m} (hz : z ∈ (surfaceCode m).C_Z.dual) :
    χ z = χ (rawBit z • surfaceXLog m) := by
  have hx : z + rawBit z • surfaceXLog m ∈ (surfaceCode m).C_X := by
    refine mem_C_X_of_numLogical_one (surfaceCode m) (numLogical_surfaceCode m)
      (surfaceXLog_mem_dual_C_Z m) (surfaceZLogRight_mem_dual_C_X m)
      (surfaceXLog_dotProduct_surfaceZLogRight m)
      (add_mem hz (Submodule.smul_mem _ _ (surfaceXLog_mem_dual_C_Z m))) ?_
    rw [add_dotProduct, smul_dotProduct, surfaceXLog_dotProduct_surfaceZLogRight, smul_eq_mul,
      mul_one, dotProduct_comm, rawBit]
    exact CharTwo.add_self_eq_zero _
  have h := Gadget.apply_add_of_mem_codeSpace hχ (rawBit z • surfaceXLog m) hx
  rwa [add_comm z, ← add_assoc, F2.vec_add_self, zero_add] at h

theorem ideal_representative {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (i : Fin n) (φ : PatchWord m → ℂ) {z : PatchWord m} (hz : z ∈ (surfaceCode m).C_Z.dual) :
    ideal i φ z *ᵥ ψ = ideal i φ (rawBit z • surfaceXLog m) *ᵥ ψ := by
  funext x
  rw [ideal_apply, ideal_apply]
  exact congrArg (· * φ (getP i x)) (representative (local_mem enc i x) hz)

/-- The physical fine-word branch is the existing register read and reset. -/
theorem actual_step {Ω : Type} {i j : Fin n} (hij : i ≠ j)
    (φ : PatchWord m → ℂ) (hφ : φ ∈ (surfaceCode m).toStabCode.codeSpace)
    (loc : Ω → Finset (SurfaceQubit m)) (y : Ω → PatchWord m) (out : Ω → PatchWord m → ℂ)
    (ω : Ω) :
    actual i (out ω) (F2.indicator (loc ω)) (y ω) =
      PatchRegister.lift i j ((readStep (readProblem m).minWeightDecoder
        (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving.1 φ hφ loc y out).op ω) :=
  onPatch_left hij _

end Readout

end LatticeSurgery.Seam.Parallel
