/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.ErrorSpan
import FTQCLean.Quantum.Register.Support

/-!
# Protected dimension against local errors

The commutant of compressed local operators contains all joint logical
actions compatible with the error budget. The minimum dimension of its
nonzero invariant subspaces in the code is an intrinsic protected
dimension. A witness using a smaller set of actions suffices to lower
bound it.
-/

open Matrix

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {q K : ℕ}

/-- Operators commuting with the compression of every error of weight
at most `q`. The identity error enforces preservation of the code. -/
def localCommutant (Q : QCode (ι → X)) (q : ℕ) : Set (Matrix (ι → X) (ι → X) ℂ) :=
  {B | ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ q →
    Commute B (Q.projMatrix * E * Q.projMatrix)}

theorem commute_of_mem_localCommutant {B : Matrix (ι → X) (ι → X) ℂ}
    (h : B ∈ Q.localCommutant q) : Commute B Q.projMatrix := by
  simpa only [Matrix.mul_one, Submodule.projMatrix_mul_self] using h 1 (by simp)

/-- Every nonzero code subspace invariant under the local commutant
has dimension at least `K`. Empty codes satisfy this vacuously. -/
abbrev Protects (Q : QCode (ι → X)) (q K : ℕ) : Prop :=
  Q.LogicalDimensionGE (Q.localCommutant q) K

theorem protects_iff :
    Q.Protects q K ↔ ∃ L, Q.LogicalDimensionGE L K ∧
      ∀ E : Matrix (ι → X) (ι → X) ℂ, E.opWeight ≤ q → ∀ B ∈ L,
        Commute B (Q.projMatrix * E * Q.projMatrix) := by
  constructor
  · exact fun h => ⟨_, h, fun E hE _ hB => hB E hE⟩
  · rintro ⟨L, hL, hc⟩
    exact ⟨fun _ h => commute_of_mem_localCommutant h,
      fun V hV hn hi => hL.dim V hV hn fun B hB => hi B fun E hE => hc E hE B hB⟩

variable {B E : Matrix (ι → X) (ι → X) ℂ} {v : (ι → X) → ℂ}

theorem mulVec_mem_of_mem_localCommutant (hB : B ∈ Q.localCommutant q) (hv : v ∈ Q) :
    B *ᵥ v ∈ Q :=
  mulVec_mem_of_commute_projMatrix (commute_of_mem_localCommutant hB) hv

theorem conjTranspose_mem_localCommutant (hB : B ∈ Q.localCommutant q) :
    Bᴴ ∈ Q.localCommutant q := by
  intro F hF
  have h := congrArg Matrix.conjTranspose (hB Fᴴ (by rwa [opWeight_conjTranspose])).eq.symm
  simpa only [Commute, SemiconjBy, conjTranspose_mul, Submodule.conjTranspose_projMatrix,
    conjTranspose_conjTranspose, Matrix.mul_assoc] using h

/-- The whole linear span of the allowed errors commutes after compression. -/
theorem commute_siteErrors (hB : B ∈ Q.localCommutant q)
    (he : E ∈ siteErrors (fun _ : ι => X) q) :
    Commute B (Q.projMatrix * E * Q.projMatrix) := by
  rw [siteErrors_eq_span] at he
  induction he using Submodule.span_induction with
  | mem _ hm => exact hB _ hm
  | zero => simp
  | add _ _ _ _ hx hy =>
    rw [Matrix.mul_add, Matrix.add_mul]
    exact hx.add_right hy
  | smul c _ _ hx =>
    rw [Matrix.mul_smul, Matrix.smul_mul]
    exact hx.smul_right c

/-- Commutation with the compressed errors gives exact commutation
on every allowed transition. Whenever a local operator takes `v` into
the code, it does the same for the whole orbit of `v`. This follows
by testing the leakage with the compression of `Eᴴ * E`. -/
theorem commute_on_transition (hB : B ∈ Q.localCommutant q) (hE : E.opWeight ≤ q)
    (hv : v ∈ Q) (he : E *ᵥ v ∈ Q) :
    B *ᵥ (E *ᵥ v) = E *ᵥ (B *ᵥ v) := by
  have hb := commute_of_mem_localCommutant hB
  have hp := commute_on_compression hb (hB E hE) hv
  rw [Q.projMatrix_mulVec_of_mem he] at hp
  have hf := commute_on_compression hb (hB Eᴴ (by rwa [opWeight_conjTranspose])) he
  have hs := isSupportedOn_opSupport E
  have ht := commute_on_compression hb
    (hB (Eᴴ * E) ((hs.conjTranspose.mul hs).opWeight_le.trans hE)) hv
  rw [show Eᴴ *ᵥ (E *ᵥ v) = (Eᴴ * E) *ᵥ v from mulVec_mulVec _ _ _] at hf
  have hw := mulVec_mem_of_mem_localCommutant hB hv
  have hy := mulVec_mem_of_mem_localCommutant hB he
  symm
  rw [← sub_eq_zero, ← star_dotProduct_self_eq_zero, star_sub, sub_dotProduct,
    dotProduct_sub, dotProduct_sub, star_mulVec_dotProduct_mulVec,
    ← star_dotProduct_conjTranspose_mulVec E,
    ← Q.star_dotProduct_projMatrix_mulVec hw ((Eᴴ * E) *ᵥ (B *ᵥ v)), ← ht, hf,
    Q.star_dotProduct_projMatrix_mulVec hw, ← Q.star_dotProduct_projMatrix_mulVec hy
      (E *ᵥ (B *ᵥ v)), ← hp, sub_self, sub_self, sub_self]

/-- A protected dimension is bounded by the size of the orbit of any
nonzero codeword. The containing subspace need not be invariant. -/
theorem Protects.le_finrank_of_orbit (h : Q.Protects q K) (hv : v ∈ Q) (hn : v ≠ 0)
    {W : QCode (ι → X)} (hw : ∀ B ∈ Q.localCommutant q, B *ᵥ v ∈ W) :
    K ≤ Module.finrank ℂ W := by
  let V : QCode (ι → X) := {
    carrier := {x | x ∈ Q ∧ ∀ B ∈ Q.localCommutant q, B *ᵥ x ∈ W}
    zero_mem' := ⟨Q.zero_mem, fun _ _ => by rw [mulVec_zero]; exact W.zero_mem⟩
    add_mem' := fun hx hy => ⟨Q.add_mem hx.1 hy.1, fun B hb => by
      rw [mulVec_add]; exact W.add_mem (hx.2 B hb) (hy.2 B hb)⟩
    smul_mem' := fun c _ hx => ⟨Q.smul_mem c hx.1, fun B hb => by
      rw [mulVec_smul]; exact W.smul_mem c (hx.2 B hb)⟩ }
  have hne : V ≠ ⊥ := by
    intro hz
    have hh : v ∈ V := ⟨hv, hw⟩
    rw [hz, Submodule.mem_bot] at hh
    exact hn hh
  have hle : V ≤ W := by
    intro x hx
    simpa only [one_mulVec] using hx.2 1 (fun _ _ => Commute.one_left _)
  refine (h.dim V (fun _ hx => hx.1) hne ?_).trans (Submodule.finrank_mono hle)
  intro B hb x hx
  refine ⟨mulVec_mem_of_mem_localCommutant hb hx.1, fun C hc => ?_⟩
  rw [mulVec_mulVec]
  exact hx.2 (C * B) fun E he => (hc E he).mul_left (hb E he)

end QCode
