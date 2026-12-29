/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.LocalTests

/-!
# Entanglement from local dependence in commuting-projector codes

If two tests do not disturb any common check, their matrix element in the
code factors through a projection back into the code. In particular a test
detectable by the code is independent of all such remote tests together,
uniformly over the code. Compare Lemma 2(i) of Bravyi, Lee, Li and Yoshida,
*How much entanglement is needed for quantum error correction?*,
arXiv:2405.01332. We use the conflict graph directly. It need not come
from geometric locality or Pauli checks.
-/

open Finset Matrix Module

namespace QCode

variable {n κ ι : Type*} [Fintype n]

/-- A code is the common fixed space of commuting orthogonal projections. -/
structure CheckedBy (Q : QCode n) (C : κ → Matrix n n ℂ) : Prop where
  hermitian : ∀ a, (C a).IsHermitian
  idem : ∀ a, C a * C a = C a
  commute : ∀ a b, Commute (C a) (C b)
  mem : ∀ x, x ∈ Q ↔ ∀ a, C a *ᵥ x = x

/-- The range of the full test is cut out by its individual checks. -/
theorem JointTests.checkedBy [Fintype ι] [DecidableEq ι] [DecidableEq n] (P : JointTests ι n) :
    CheckedBy (LinearMap.range (P.joint univ).mulVecLin) (fun i => P.joint {i}) where
  hermitian i := P.hermitian _
  idem i := by rw [P.union, union_self]
  commute i j := by
    change P.joint {i} * P.joint {j} = _
    rw [P.union, union_comm, P.union]
  mem v := by
    constructor
    · rintro ⟨w, rfl⟩ i
      rw [mulVecLin_apply, mulVec_mulVec, P.union, union_eq_right.2 (subset_univ _)]
    · intro hv
      have he (S : Finset ι) : P.joint S *ᵥ v = v := by
        induction S using Finset.induction_on with
        | empty => rw [P.empty, one_mulVec]
        | insert i S _ ih => rw [← singleton_union, ← P.union, ← mulVec_mulVec, ih, hv i]
      exact ⟨v, he univ⟩

namespace CheckedBy

variable {Q : QCode n} {C : κ → Matrix n n ℂ} [Finite κ]

/-- If each check fixes at least one endpoint, project the second endpoint
back to the code without changing the inner product. -/
private theorem project_between (h : Q.CheckedBy C) (v w : n → ℂ)
    (hs : ∀ a, C a *ᵥ v = v ∨ C a *ᵥ w = w) :
    ∃ y ∈ Q, star v ⬝ᵥ y = star v ⬝ᵥ w ∧ ∀ z ∈ Q, star z ⬝ᵥ y = star z ⬝ᵥ w := by
  classical
  let := Fintype.ofFinite κ
  have aux (S : Finset κ) : ∃ y, (∀ a ∈ S, C a *ᵥ y = y) ∧
      (∀ a, C a *ᵥ v = v ∨ C a *ᵥ y = y) ∧
      star v ⬝ᵥ y = star v ⬝ᵥ w ∧ ∀ z ∈ Q, star z ⬝ᵥ y = star z ⬝ᵥ w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨w, by simp, hs, rfl, fun _ _ => rfl⟩
    | insert a S _ ih =>
      obtain ⟨y, hy, hs', hv, hz⟩ := ih
      have fix (b : κ) (hb : C b *ᵥ y = y) : C b *ᵥ (C a *ᵥ y) = C a *ᵥ y := by
        rw [mulVec_mulVec, (h.commute b a).eq, ← mulVec_mulVec, hb]
      refine ⟨C a *ᵥ y, ?_, fun b => (hs' b).imp_right (fix b), ?_, ?_⟩
      · intro b hb
        rcases mem_insert.1 hb with rfl | hb
        · rw [mulVec_mulVec, h.idem]
        · exact fix b (hy b hb)
      · rcases hs' a with ha | ha
        · rw [star_dotProduct_mulVec, (h.hermitian a).eq, ha, hv]
        · rw [ha, hv]
      · intro z hZ
        rw [star_dotProduct_mulVec, (h.hermitian a).eq, (h.mem z).1 hZ a, hz z hZ]
  obtain ⟨y, hy, _, h'⟩ := aux univ
  exact ⟨y, (h.mem _).2 fun a => hy a (mem_univ _), h'⟩

variable [DecidableEq ι] [DecidableEq n] {P : JointTests ι n} {N : ι → Finset ι}

omit [Finite κ] in
private theorem commute_joint {A : Matrix n n ℂ} (S : Finset ι)
    (h : ∀ j ∈ S, Commute A (P.joint {j})) : Commute A (P.joint S) := by
  induction S using Finset.induction_on with
  | empty => rw [P.empty]; exact Commute.one_right _
  | insert i S _ ih =>
    rw [← singleton_union, ← P.union]
    exact (h i (mem_insert_self _ _)).mul_right (ih fun j hj => h j (mem_insert_of_mem hj))

/-- **Local dependence of detectable tests.** A neighborhood only has to
cover pairs of tests that both fail to commute with the same check. -/
theorem localAvoidance (h : Q.CheckedBy C)
    (hdet : ∀ i, P.joint {i} ∈ Q.detectable)
    (hsep : ∀ i j, j ∉ N i → ∀ a,
      Commute (C a) (P.joint {i}) ∨ Commute (C a) (P.joint {j})) :
    ∃ p : ι → ℝ, ∀ ψ ∈ Q, Finset.LocalAvoidance (P.mass ψ) N p := by
  choose c hc using fun i => mem_detectable_iff.1 (hdet i)
  refine ⟨fun i => (c i).re, fun ψ hψ => P.localAvoidance ψ ?_⟩
  intro i S hs
  let v := P.joint {i} *ᵥ ψ
  let w := P.joint S *ᵥ ψ
  have hfix : ∀ a, C a *ᵥ v = v ∨ C a *ᵥ w = w := by
    intro a
    have fix (A : Matrix n n ℂ) (ha : Commute (C a) A) : C a *ᵥ (A *ᵥ ψ) = A *ᵥ ψ := by
      rw [mulVec_mulVec, ha.eq, ← mulVec_mulVec, (h.mem _).1 hψ a]
    by_cases ha : Commute (C a) (P.joint {i})
    · exact Or.inl (fix _ ha)
    · exact Or.inr (fix _ (commute_joint S fun j hj =>
        (hsep i j (disjoint_left.1 hs hj) a).resolve_left ha))
  obtain ⟨y, hy, hv, hw⟩ := h.project_between v w hfix
  have he : (P.mass ψ (insert i S) : ℂ) = c i * (P.mass ψ S : ℂ) := by
    rw [P.ofReal_mass, P.ofReal_mass, ← singleton_union, ← P.union, ← mulVec_mulVec,
      star_dotProduct_mulVec, (P.hermitian _).eq]
    change star v ⬝ᵥ w = c i * (star ψ ⬝ᵥ w)
    rw [← hv, ← hw ψ hψ]
    unfold v
    rw [← star_dotProduct_conjTranspose_mulVec, (P.hermitian _).eq, hc i ψ hψ y hy]
  simpa using congrArg Complex.re he

/-- **Rate-dependent overlap bound for commuting checks.** Under the stated
rank and conflict conditions the squared overlap of a state passing all
tests with the entire code is at most `dim(Q)^(-1/(4 D² b))`, for unit input.
Only detectability of each individual test is required. -/
theorem finrank_mul_projector_pow_le [Fintype ι] (h : Q.CheckedBy C)
    (hdet : ∀ i, P.joint {i} ∈ Q.detectable)
    (hsep : ∀ i j, j ∉ N i → ∀ a,
      Commute (C a) (P.joint {i}) ∨ Commute (C a) (P.joint {j}))
    {D : ℕ} (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    {b : ℕ} (hb : 0 < b) (hr : ∀ S : Finset ι, (P.joint S).rank ≤ 2 ^ (b * Sᶜ.card))
    (φ : EuclideanSpace ℂ n) (hφ : P.joint univ *ᵥ φ.ofLp = φ.ofLp) :
    (finrank ℂ Q : ℝ) * (‖toEuclideanLin Q.projMatrix φ‖ ^ 2) ^ (4 * D * D * b) ≤
      (‖φ‖ ^ 2) ^ (4 * D * D * b) := by
  obtain ⟨_, hloc⟩ := h.localAvoidance hdet hsep
  exact JointTests.finrank_mul_projector_pow_le hloc hd hn hi hb hr φ hφ

end CheckedBy
end QCode
