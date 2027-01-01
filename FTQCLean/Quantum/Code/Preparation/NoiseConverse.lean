/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.NoiseBall

/-!
# Exact loss of local protection under a coherent error ball

Any protected space gains `2*e` units of local protection on its
radius-`e` interior. Conversely, taking a ball of the interior of
an error ball recovers the same ball. Thus the shifted profile of
this interior computes the exact protected dimension of *any* ball.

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
    {Q N : QCode (ι → X)} {e q K : ℕ} {u v : (ι → X) → ℂ}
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

/-- **Matrix elements in the interior.** An action commuting with
weight-`q` compressions can cross a `(2*e + q)`-site observable
between words of the radius-`e` interior. -/
theorem move_noiseInterior (hB : B ∈ Q.localCommutant q) (hq : 0 < q)
    (hu : u ∈ Q.noiseInterior e) (hv : v ∈ Q.noiseInterior e)
    (hh : H ∈ siteErrors (fun _ : ι => X) (2 * e + q)) :
    star u ⬝ᵥ (H *ᵥ (B *ᵥ v)) = star (Bᴴ *ᵥ u) ⬝ᵥ (H *ᵥ v) := by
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
      simp only [← mulVec_mulVec]
      rw [star_dotProduct_conjTranspose_mulVec E, star_dotProduct_conjTranspose_mulVec E,
        ← commute_on_noiseInterior hB hq hv hr,
        ← commute_on_noiseInterior (conjTranspose_mem_localCommutant hB) hq hu he]
      exact move_local (H := Mᴴ) hB (hu E he) (hv R hr) (conjTranspose_mem_siteErrors hm)

/-- The ground space of a shifted local Hamiltonian. Locality refers to
a sum of terms, and the individual terms can be arbitrary matrices. -/
def LocalGroundSpace (Q : QCode (ι → X)) (m : ℕ) : Prop :=
  ∃ H ∈ siteErrors (fun _ : ι => X) m, H.PosSemidef ∧ ∀ v, v ∈ Q ↔ H *ᵥ v = 0

/-- Inside the protected interior, every invariant subspace inherits
the action against errors of weight `2*e+q`. -/
theorem localCommutant_le_of_interior (hq : 0 < q) (hle : Q ≤ N.noiseInterior e)
    (hp : ∀ C ∈ N.localCommutant q, ∀ v ∈ Q, C *ᵥ v ∈ Q) :
    N.localCommutant q ⊆ Q.localCommutant (2 * e + q) := by
  intro B hb
  have hbt := conjTranspose_mem_localCommutant hb
  have hc {C : Matrix (ι → X) (ι → X) ℂ} (hC : C ∈ N.localCommutant q)
      (v : (ι → X) → ℂ) : Q.projMatrix *ᵥ (C *ᵥ v) = C *ᵥ (Q.projMatrix *ᵥ v) := by
    refine eq_of_forall_star_dotProduct_eq (Q.projMatrix_mulVec_mem _)
      (hp C hC _ (Q.projMatrix_mulVec_mem v)) fun u hu => ?_
    rw [Q.star_dotProduct_projMatrix_mulVec hu, Matrix.star_dotProduct_mulVec C,
      Matrix.star_dotProduct_mulVec C _ (Q.projMatrix *ᵥ v),
      Q.star_dotProduct_projMatrix_mulVec (hp _ (conjTranspose_mem_localCommutant hC) _ hu)]
  intro H hh
  apply Matrix.ext_of_star_dotProduct_mulVec
  intro u v
  have he := move_noiseInterior hb hq (hle (Q.projMatrix_mulVec_mem u))
    (hle (Q.projMatrix_mulVec_mem v)) (mem_siteErrors_of_opWeight_le hh)
  rw [← mulVec_mulVec, Matrix.star_dotProduct_mulVec B, star_dotProduct_projMatrix_mul_mul_mulVec,
    ← mulVec_mulVec, star_dotProduct_projMatrix_mul_mul_mulVec, hc hb, hc hbt]
  exact he.symm

theorem Protects.of_interior (h : N.Protects q K) (hq : 0 < q) (hle : Q ≤ N.noiseInterior e)
    (hp : ∀ C ∈ N.localCommutant q, ∀ v ∈ Q, C *ᵥ v ∈ Q) :
    Q.Protects (2 * e + q) K := by
  refine ⟨fun _ hb => commute_of_mem_localCommutant hb, ?_⟩
  intro V hv hne hi
  exact h.dim V (hv.trans (hle.trans (N.noiseInterior_le e))) hne
    fun B hb => hi B (localCommutant_le_of_interior hq hle hp hb)

/-- **Interior gain.** A space protected at any positive weight gains
twice the radius on its interior, with no Hamiltonian hypothesis. -/
theorem Protects.noiseInterior (h : N.Protects q K) (hq : 0 < q) :
    (N.noiseInterior e).Protects (2 * e + q) K :=
  h.of_interior hq le_rfl fun _ hb _ hv => preserve_noiseInterior hb hq hv

/-- **Exact profile for arbitrary error balls.** The operation on the
right can enlarge the seed code. Its error ball remains unchanged. -/
theorem protects_noiseBall_iff_interior (hq : 0 < q) :
    (Q.noiseBall e).Protects q K ↔
      ((Q.noiseBall e).noiseInterior e).Protects (2 * e + q) K := by
  refine ⟨fun h => h.noiseInterior hq, fun h => ?_⟩
  have hball : ((Q.noiseBall e).noiseInterior e).noiseBall e = Q.noiseBall e :=
    (noiseBall_gc e).l_u_l_eq_l Q
  exact hball ▸ h.noiseBall

/-- Every local ground space contained in the interior is invariant. -/
theorem LocalGroundSpace.preserve_of_le (h : Q.LocalGroundSpace (2 * e + q)) (hq : 0 < q)
    (hle : Q ≤ N.noiseInterior e) (hB : B ∈ N.localCommutant q) (hv : v ∈ Q) :
    B *ᵥ v ∈ Q := by
  obtain ⟨H, hh, hp, hk⟩ := h
  have he := move_noiseInterior (conjTranspose_mem_localCommutant hB) hq
    (hle hv) (preserve_noiseInterior hB hq (hle hv)) hh
  rw [conjTranspose_conjTranspose, Matrix.star_dotProduct_mulVec H, hp.isHermitian.eq,
    (hk _).1 hv, star_zero, zero_dotProduct] at he
  exact (hk _).2 (hp.dotProduct_mulVec_zero_iff.1 he.symm)

/-- **Exact transfer theorem.** At positive residual weight, adding the
whole radius-`e` error ball costs precisely a shift by `2*e` in the
protected-dimension profile of a local ground space. -/
theorem LocalGroundSpace.protects_noiseBall_iff (h : Q.LocalGroundSpace (2 * e + q)) (hq : 0 < q) :
    (Q.noiseBall e).Protects q K ↔ Q.Protects (2 * e + q) K :=
  ⟨fun hn => hn.of_interior hq (Q.le_noiseInterior_noiseBall e)
    (fun _ hb _ => h.preserve_of_le hq (Q.le_noiseInterior_noiseBall e) hb), Protects.noiseBall⟩

end QCode
