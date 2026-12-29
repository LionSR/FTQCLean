/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.LocalAvoidance
import FTQCLean.Quantum.Code.Conditions
import Mathlib.Data.Finset.NoncommProd

/-!
# Local tests on a quantum code

Suppose the probability of each test on a codeword is fixed, and a test is
independent of the outcomes outside a small neighborhood. Then jointly
projecting onto all sufficiently likely outcomes is **injective on the code**.
Thus the dimension of the remaining output space bounds the code dimension.
This use of the local lemma needs no lower bound on the smallest nonzero
singular value of the projected encoding.

For the use of local dependence in code entanglement bounds compare Bravyi,
Lee, Li and Yoshida, arXiv:2405.01332, Lemma 2.
-/

open Finset Matrix Module
open scoped InnerProductSpace

namespace QCode

/-- The simultaneous success projections of commuting binary tests. -/
structure JointTests (ι n : Type*) [DecidableEq ι] [Fintype n] [DecidableEq n] where
  joint : Finset ι → Matrix n n ℂ
  empty : joint ∅ = 1
  union : ∀ S T, joint S * joint T = joint (S ∪ T)
  hermitian : ∀ S, (joint S).IsHermitian

namespace JointTests

variable {ι n : Type*} [DecidableEq ι] [Fintype n] [DecidableEq n]
  (P : JointTests ι n)

/-- A commuting family of orthogonal projectors defines simultaneous
tests on arbitrary subfamilies, with the given single-test projections. -/
theorem exists_of_commute {C : ι → Matrix n n ℂ}
    (hh : ∀ i, (C i).IsHermitian) (hi : ∀ i, C i * C i = C i)
    (hc : ∀ i j, Commute (C i) (C j)) :
    ∃ P : JointTests ι n, ∀ i, P.joint {i} = C i := by
  let A (S : Finset ι) := S.noncommProd C fun i _ j _ _ => hc i j
  have hi' (i : ι) (S : Finset ι) (h : i ∉ S) : A (insert i S) = C i * A S :=
    noncommProd_insert_of_notMem _ _ _ _ h
  have hmul (i : ι) (S : Finset ι) : C i * A S = A (insert i S) := by
    by_cases h : i ∈ S
    · rw [insert_eq_of_mem h, ← insert_erase h, hi' i _ (notMem_erase _ _),
        ← Matrix.mul_assoc, hi]
    · exact (hi' i S h).symm
  have h0 : A ∅ = 1 := noncommProd_empty _ _
  refine ⟨⟨A, h0, ?_, ?_⟩, fun i => noncommProd_singleton i C⟩
  · intro S T
    induction S using Finset.induction_on with
    | empty => rw [h0, Matrix.one_mul, empty_union]
    | insert i S his ih => rw [hi' i S his, Matrix.mul_assoc, ih, hmul, insert_union]
  · intro S
    induction S using Finset.induction_on with
    | empty => rw [h0, IsHermitian, conjTranspose_one]
    | insert i S his ih =>
      have hr : A (insert i S) = A S * C i :=
        noncommProd_insert_of_notMem' _ _ _ _ his
      rw [IsHermitian, hi' i S his, conjTranspose_mul, ih.eq, (hh i).eq,
        ← hr, hi' i S his]

/-- Joint success mass, including the squared norm of the input. -/
noncomputable def mass (ψ : n → ℂ) (S : Finset ι) : ℝ :=
  ‖WithLp.toLp 2 (P.joint S *ᵥ ψ)‖ ^ 2

theorem mass_empty (ψ : n → ℂ) : P.mass ψ ∅ = ‖WithLp.toLp 2 ψ‖ ^ 2 := by
  rw [mass, P.empty, one_mulVec]

theorem ofReal_mass (ψ : n → ℂ) (S : Finset ι) :
    (P.mass ψ S : ℂ) = star ψ ⬝ᵥ (P.joint S *ᵥ ψ) := by
  have he (v : EuclideanSpace ℂ n) : ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := by
    rw [Complex.ofReal_pow, dotProduct_comm, ← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K]
    rfl
  rw [mass, he, WithLp.ofLp_toLp, star_mulVec_dotProduct_mulVec, (P.hermitian S).eq,
    P.union, union_self]

private theorem mass_sub (ψ : n → ℂ) (S T : Finset ι) :
    P.mass ψ S - P.mass ψ (S ∪ T) = P.mass (ψ - P.joint T *ᵥ ψ) S := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sub, P.ofReal_mass, P.ofReal_mass, P.ofReal_mass, star_sub, sub_dotProduct,
    ← star_dotProduct_conjTranspose_mulVec, (P.hermitian T).eq, mulVec_mulVec, P.union,
    mulVec_sub, mulVec_sub, mulVec_mulVec, mulVec_mulVec, P.union, P.union, union_assoc,
    union_comm S T, ← union_assoc, union_self]
  simp [dotProduct_sub]

theorem mass_antitone (ψ : n → ℂ) : Antitone (P.mass ψ) := by
  intro S T h
  rw [← sub_nonneg, ← union_eq_right.2 h, P.mass_sub]
  exact sq_nonneg _

/-- To verify local dependence it suffices to factor the simultaneous success
mass whenever the other tests lie outside a single test's neighborhood. -/
theorem localAvoidance (ψ : n → ℂ) {N : ι → Finset ι} {p : ι → ℝ}
    (h : ∀ i S, Disjoint S (N i) → P.mass ψ (insert i S) = p i * P.mass ψ S) :
    LocalAvoidance (P.mass ψ) N p where
  nonneg _ := sq_nonneg _
  antitone := P.mass_antitone ψ
  failure i := by
    simp only [← union_singleton, P.mass_sub]
    exact P.mass_antitone _
  remote := h

variable {P} {Q : QCode n} {N : ι → Finset ι} {p : ι → ℝ} {D : ℕ}

/-- **Dimension after postselection.** On any subset of tests whose failure
probabilities are at most `1/(4D)`, the joint success projection has trivial
kernel on the code, so its rank is at least the code dimension. -/
theorem finrank_le_rank_of_likely
    (hloc : ∀ ψ ∈ Q, LocalAvoidance (P.mass ψ) N p)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (L : Finset ι)
    (hl : ∀ i ∈ L, 4 * (D : ℝ) * (1 - p i) ≤ 1) :
    finrank ℂ Q ≤ (P.joint L).rank := by
  let f := (P.joint L).mulVecLin.rangeRestrict.comp Q.subtype
  rw [← finrank_range_mulVecLin]
  apply LinearMap.finrank_le_finrank_of_injective (f := f)
  rw [← LinearMap.ker_eq_bot]
  refine eq_bot_iff.2 fun ψ hψ => ?_
  rw [Submodule.mem_bot]
  by_contra hne
  have h0 : 0 < P.mass ψ.val ∅ := by
    rw [P.mass_empty]
    have hψ' : ψ.val ≠ 0 := fun h => hne (Subtype.ext h)
    have hne' : WithLp.toLp 2 ψ.val ≠ 0 := by simpa using hψ'
    positivity
  have hpos := (hloc ψ.val ψ.property).pos h0 hd hn L hl
  have hz : P.joint L *ᵥ ψ.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.1 hψ)
  simp [mass, hz] at hpos

/-- A test fixing the input preserves the amplitude of its code
projection along the input, even if the operators do not commute. -/
theorem inner_joint_projection (Q : QCode n) (φ : EuclideanSpace ℂ n)
    {I : Finset ι} (hφ : P.joint I *ᵥ φ.ofLp = φ.ofLp) :
    let ψ := toEuclideanLin Q.projMatrix φ
    ⟪WithLp.toLp 2 (P.joint I *ᵥ ψ.ofLp), φ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
  intro ψ
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct,
    dotProduct_comm, dotProduct_comm (WithLp.ofLp ψ)]
  change star (P.joint I *ᵥ ψ.ofLp) ⬝ᵥ φ.ofLp = _
  rw [← star_dotProduct_conjTranspose_mulVec, (P.hermitian I).eq, hφ]
  exact (Q.star_dotProduct_projMatrix_mulVec (Q.projMatrix_mulVec_mem φ.ofLp) φ.ofLp).symm

variable [Fintype ι]

/-- Suppose each untested input can carry at most `b` qubits. At least
`log₂(dim Q) / b` tests must be unreliable. Packing disjoint neighborhoods
among these tests bounds the success mass on every codeword. -/
theorem finrank_mul_mass_pow_le
    (hloc : ∀ ψ ∈ Q, LocalAvoidance (P.mass ψ) N p)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    {b : ℕ} (hr : ∀ S : Finset ι, (P.joint S).rank ≤ 2 ^ (b * Sᶜ.card))
    {ψ : n → ℂ} (hψ : ψ ∈ Q) :
    (finrank ℂ Q : ℝ) * P.mass ψ univ ^ (4 * D * D * b) ≤
      (‖WithLp.toLp 2 ψ‖ ^ 2) ^ (4 * D * D * b) := by
  let L := univ.filter fun i => 4 * (D : ℝ) * (1 - p i) ≤ 1
  have hdim := (finrank_le_rank_of_likely hloc hd hn L (fun i hi => (mem_filter.1 hi).2)).trans
    (hr L)
  have hd' : (finrank ℂ Q : ℝ) ≤ (2 ^ Lᶜ.card : ℝ) ^ b := by
    rw [← pow_mul, Nat.mul_comm]
    exact_mod_cast hdim
  have h := hloc ψ hψ
  have hpow := h.pow_le hd hn hi Lᶜ (by
    intro i hi'
    exact le_of_not_ge fun h' => mem_compl.1 hi' (mem_filter.2 ⟨mem_univ _, h'⟩))
  calc
    _ ≤ (2 ^ Lᶜ.card : ℝ) ^ b * P.mass ψ Lᶜ ^ (4 * D * D * b) :=
      mul_le_mul hd' (pow_le_pow_left₀ (h.nonneg _) (h.antitone (subset_univ _)) _)
        (pow_nonneg (h.nonneg _) _) (by positivity)
    _ = (2 ^ Lᶜ.card * P.mass ψ Lᶜ ^ (4 * D * D)) ^ b := by rw [pow_mul, mul_pow]
    _ ≤ _ := by
      rw [← P.mass_empty, pow_mul (P.mass ψ ∅) (4 * D * D)]
      exact pow_le_pow_left₀ (mul_nonneg (by positivity) (pow_nonneg (h.nonneg _) _)) hpow _

/-- The code projection of a state passing every test has a large component
in the successful subspace, by Cauchy–Schwarz. -/
theorem normSq_projector_le_mass_mul_normSq (Q : QCode n) (φ : EuclideanSpace ℂ n)
    (hφ : P.joint univ *ᵥ φ.ofLp = φ.ofLp) :
    let ψ := toEuclideanLin Q.projMatrix φ
    (‖ψ‖ ^ 2) ^ 2 ≤ P.mass ψ.ofLp univ * ‖φ‖ ^ 2 := by
  let ψ := toEuclideanLin Q.projMatrix φ
  let u := WithLp.toLp 2 (P.joint univ *ᵥ ψ.ofLp)
  have he : ⟪u, φ⟫_ℂ = ⟪ψ, ψ⟫_ℂ := inner_joint_projection Q φ hφ
  have h := pow_le_pow_left₀ (norm_nonneg _) (norm_inner_le_norm (𝕜 := ℂ) u φ) 2
  rw [he, inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
    abs_of_nonneg (norm_nonneg _), mul_pow] at h
  exact h

/-- **Strong converse for simultaneous success.** Any vector passing all the
tests has squared overlap with the whole code exponentially small in the
log-dimension of the code, for fixed neighborhood size and block size. -/
theorem finrank_mul_projector_pow_le
    (hloc : ∀ ψ ∈ Q, LocalAvoidance (P.mass ψ) N p)
    (hd : 0 < D) (hn : ∀ i, (N i).card ≤ D) (hi : ∀ i, i ∈ N i)
    {b : ℕ} (hb : 0 < b) (hr : ∀ S : Finset ι, (P.joint S).rank ≤ 2 ^ (b * Sᶜ.card))
    (φ : EuclideanSpace ℂ n) (hφ : P.joint univ *ᵥ φ.ofLp = φ.ofLp) :
    (finrank ℂ Q : ℝ) * (‖toEuclideanLin Q.projMatrix φ‖ ^ 2) ^ (4 * D * D * b) ≤
      (‖φ‖ ^ 2) ^ (4 * D * D * b) := by
  let ψ := toEuclideanLin Q.projMatrix φ
  let m := 4 * D * D * b
  change (finrank ℂ Q : ℝ) * (‖ψ‖ ^ 2) ^ m ≤ (‖φ‖ ^ 2) ^ m
  by_cases hz : ψ = 0
  · have hm : m ≠ 0 := by unfold m; positivity
    simp [hz, zero_pow hm]
  have hψ : ψ.ofLp ∈ Q := Q.projMatrix_mulVec_mem _
  have ht : (finrank ℂ Q : ℝ) * P.mass ψ.ofLp univ ^ m ≤ (‖ψ‖ ^ 2) ^ m :=
    finrank_mul_mass_pow_le hloc hd hn hi hr hψ
  have hp := normSq_projector_le_mass_mul_normSq Q φ hφ
  apply (mul_le_mul_iff_left₀ (by positivity : 0 < (‖ψ‖ ^ 2) ^ m)).mp
  calc
    _ = (finrank ℂ Q : ℝ) * ((‖ψ‖ ^ 2) ^ 2) ^ m := by rw [sq (‖ψ‖ ^ 2), mul_pow, mul_assoc]
    _ ≤ (finrank ℂ Q : ℝ) * (P.mass ψ.ofLp univ * ‖φ‖ ^ 2) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _) hp m) (by positivity)
    _ ≤ _ := by
      rw [mul_pow, ← mul_assoc, mul_comm ((‖φ‖ ^ 2) ^ m)]
      exact mul_le_mul_of_nonneg_right ht (by positivity)

end JointTests
end QCode
