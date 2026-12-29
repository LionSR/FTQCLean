/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.NoiseBall

/-!
# Exact loss of local protection under a coherent error ball

Suppose a code is the kernel of a positive operator in the linear
span of `(2*e + q)`-site terms, with `q ≥ 1`. Its protected dimension
at weight `2*e + q` equals that of its radius-`e` error ball at weight
`q`. The local terms need neither commute nor have a common ground
state. Only the full Hamiltonian after shifting the ground energy
must be positive semidefinite.

To see the converse, insert a local error of weight `q` between two
errors of weight `e`. The commutant of the ball intertwines all these
matrix elements on the original code. Positivity then forces every
such action to preserve the ground space.
-/

open Matrix Module
open scoped ComplexOrder

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {e q K : ℕ} {u v : (ι → X) → ℂ}
    {B C H : Matrix (ι → X) (ι → X) ℂ}

/-- A local commutant action passes through the matrix elements of any
linear combination of allowed errors between codewords. -/
theorem move_local (hB : B ∈ Q.localCommutant q)
    (hu : u ∈ Q) (hv : v ∈ Q) (hh : H ∈ siteErrors (fun _ : ι => X) q) :
    star u ⬝ᵥ (H *ᵥ (B *ᵥ v)) = star (Bᴴ *ᵥ u) ⬝ᵥ (H *ᵥ v) := by
  have hw := mulVec_mem_of_mem_localCommutant hB hv
  have hz := mulVec_mem_of_mem_localCommutant (conjTranspose_mem_localCommutant hB) hu
  calc
    _ = star u ⬝ᵥ ((Q.projMatrix * H * Q.projMatrix) *ᵥ (B *ᵥ v)) := by
      rw [star_dotProduct_projMatrix_mul_mul_mulVec, Q.projMatrix_mulVec_of_mem hu,
        Q.projMatrix_mulVec_of_mem hw]
    _ = _ := by
      rw [mulVec_mulVec, ← (commute_siteErrors hB hh).eq, ← mulVec_mulVec,
        Matrix.star_dotProduct_mulVec B, star_dotProduct_projMatrix_mul_mul_mulVec,
        Q.projMatrix_mulVec_of_mem hz, Q.projMatrix_mulVec_of_mem hv]

/-- **Matrix elements on the orbit of the code.** An action commuting with
weight-`q` compressions on the error ball can cross a `(2*e + q)`-site
observable between codewords, including after another such action. -/
theorem move_noiseBall (hB : B ∈ (Q.noiseBall e).localCommutant q)
    (hC : C ∈ (Q.noiseBall e).localCommutant q) (hq : 0 < q)
    (hu : u ∈ Q) (hv : v ∈ Q) (hh : H ∈ siteErrors (fun _ : ι => X) (2 * e + q)) :
    star u ⬝ᵥ (H *ᵥ (B *ᵥ (C *ᵥ v))) = star (Bᴴ *ᵥ u) ⬝ᵥ (H *ᵥ (C *ᵥ v)) := by
  have hbc : B * C ∈ (Q.noiseBall e).localCommutant q :=
    fun F hf => (hB F hf).mul_left (hC F hf)
  rw [show 2 * e + q = e + (q + e) by omega] at hh
  have h₁ := siteErrors_add_le_span_mul e (q + e) hh
  clear hh
  induction h₁ using Submodule.span_induction with
  | zero => simp
  | add _ _ _ _ hx hy => simp only [add_mulVec, dotProduct_add, hx, hy]
  | smul _ _ _ hx => simp only [smul_mulVec, dotProduct_smul, hx]
  | mem _ hm =>
    obtain ⟨E, he, F, hf, rfl⟩ := hm
    have h₂ := siteErrors_add_le_span_mul q e hf
    clear hf
    induction h₂ using Submodule.span_induction with
    | zero => simp
    | add _ _ _ _ hx hy => simp only [Matrix.mul_add, add_mulVec, dotProduct_add, hx, hy]
    | smul _ _ _ hx => simp only [Matrix.mul_smul, smul_mulVec, dotProduct_smul, hx]
    | mem _ hm =>
      obtain ⟨M, hm, R, hr, rfl⟩ := hm
      have hp := commute_on_noiseBall hbc hq hv hr
      rw [← mulVec_mulVec, ← mulVec_mulVec] at hp
      simp only [← mulVec_mulVec]
      rw [star_dotProduct_conjTranspose_mulVec E, star_dotProduct_conjTranspose_mulVec E,
        ← hp, ← commute_on_noiseBall hC hq hv hr,
        ← commute_on_noiseBall (conjTranspose_mem_localCommutant hB) hq hu he]
      exact move_local (H := Mᴴ) hB (mem_noiseBall he hu)
        (mulVec_mem_of_mem_localCommutant hC (mem_noiseBall hr hv))
        (conjTranspose_mem_siteErrors hm)

/-- The ground space of a shifted local Hamiltonian. Locality refers to
a sum of terms, and the individual terms can be arbitrary matrices. -/
def LocalGroundSpace (Q : QCode (ι → X)) (m : ℕ) : Prop :=
  ∃ H ∈ siteErrors (fun _ : ι => X) m, H.PosSemidef ∧ ∀ v, v ∈ Q ↔ H *ᵥ v = 0

/-- The action on the ball must preserve the original ground space. -/
theorem LocalGroundSpace.preserve (h : Q.LocalGroundSpace (2 * e + q)) (hq : 0 < q)
    (hB : B ∈ (Q.noiseBall e).localCommutant q) (hv : v ∈ Q) :
    B *ᵥ v ∈ Q := by
  obtain ⟨H, hh, hp, hk⟩ := h
  have he := move_noiseBall (conjTranspose_mem_localCommutant hB) hB hq hv hv hh
  rw [conjTranspose_conjTranspose, Matrix.star_dotProduct_mulVec H, hp.isHermitian.eq,
    (hk _).1 hv, star_zero, zero_dotProduct] at he
  exact (hk _).2 (hp.dotProduct_mulVec_zero_iff.1 he.symm)

theorem LocalGroundSpace.localCommutant_noiseBall_le (h : Q.LocalGroundSpace (2 * e + q))
    (hq : 0 < q) : (Q.noiseBall e).localCommutant q ⊆ Q.localCommutant (2 * e + q) := by
  intro B hb
  have hbt := conjTranspose_mem_localCommutant hb
  have hc {C : Matrix (ι → X) (ι → X) ℂ} (hC : C ∈ (Q.noiseBall e).localCommutant q)
      (v : (ι → X) → ℂ) : Q.projMatrix *ᵥ (C *ᵥ v) = C *ᵥ (Q.projMatrix *ᵥ v) := by
    refine eq_of_forall_star_dotProduct_eq (Q.projMatrix_mulVec_mem _)
      (h.preserve hq hC (Q.projMatrix_mulVec_mem v)) fun u hu => ?_
    rw [Q.star_dotProduct_projMatrix_mulVec hu, Matrix.star_dotProduct_mulVec C,
      Matrix.star_dotProduct_mulVec C _ (Q.projMatrix *ᵥ v),
      Q.star_dotProduct_projMatrix_mulVec (h.preserve hq (conjTranspose_mem_localCommutant hC) hu)]
  intro H hh
  apply Matrix.ext_of_star_dotProduct_mulVec
  intro u v
  have h1 : (1 : Matrix (ι → X) (ι → X) ℂ) ∈ (Q.noiseBall e).localCommutant q :=
    fun _ _ => Commute.one_left _
  have he := move_noiseBall hb h1 hq (Q.projMatrix_mulVec_mem u) (Q.projMatrix_mulVec_mem v)
    (mem_siteErrors_of_opWeight_le hh)
  simp only [one_mulVec] at he
  rw [← mulVec_mulVec, Matrix.star_dotProduct_mulVec B, star_dotProduct_projMatrix_mul_mul_mulVec,
    ← mulVec_mulVec, star_dotProduct_projMatrix_mul_mul_mulVec, hc hb, hc hbt]
  exact he.symm

/-- **Exact transfer theorem.** At positive residual weight, adding the
whole radius-`e` error ball costs precisely a shift by `2*e` in the
protected-dimension profile of a local ground space. -/
theorem LocalGroundSpace.protects_noiseBall_iff (h : Q.LocalGroundSpace (2 * e + q)) (hq : 0 < q) :
    (Q.noiseBall e).Protects q K ↔ Q.Protects (2 * e + q) K := by
  refine ⟨fun hn => ⟨fun _ hb => commute_of_mem_localCommutant hb, ?_⟩, Protects.noiseBall⟩
  intro V hv hne hi
  exact hn.dim V (hv.trans (Q.le_noiseBall e)) hne
    fun B hb => hi B (h.localCommutant_noiseBall_le hq hb)

end QCode
