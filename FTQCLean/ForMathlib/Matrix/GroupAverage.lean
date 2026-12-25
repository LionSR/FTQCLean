/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Matrix.EuclideanBridge

/-!
# The average of a finite group of unitary matrices

Let `ρ` be a representation of a finite group on `n → ℂ` with `(ρ g)ᴴ = ρ g⁻¹`, and let `S` be a
subgroup. The average of the matrices of `S` is the orthogonal projection onto the vectors that
`S` fixes. If moreover every element of `S` other than `1` has trace zero, the space of fixed
vectors has dimension `|n| / |S|`. Applied to the Pauli groups over `F₂`, `ℤ/p`, `GF(q)` and
`GF(2 ^ m)`, these are the formulas for the projector and for the dimension of a stabilizer code
(Gottesman, eq. (3.10) and Proposition 3.3, p. 48; Proposition 8.5, p. 132).

## Main statements

* `Submodule.eq_projMatrix_of_isHermitian`: a Hermitian matrix that maps into `Q` and fixes `Q`
  is the orthogonal projection onto `Q`.
* `Matrix.groupAverage_eq_projMatrix`: the average is the projection onto the fixed vectors.
* `Matrix.finrank_mul_card_of_trace_eq_zero`: the dimension of the space of fixed vectors.
* `Matrix.exists_trace_ne_zero_of_compression_eq_smul`: if `ρ g` commutes with `S` and acts on the
  fixed vectors as a scalar, some product `g * s` with `s ∈ S` has nonzero trace.
* `Matrix.star_dotProduct_mulVec_eq_zero_of_phase`: a matrix that commutes up to a nontrivial
  phase with a matrix `A` has no matrix elements between vectors that `A` fixes.
-/

open Matrix

/-- A Hermitian matrix that maps every vector into `Q` and fixes the vectors of `Q` is the
orthogonal projection onto `Q`. -/
theorem Submodule.eq_projMatrix_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {Q : Submodule ℂ (n → ℂ)} {P : Matrix n n ℂ} (hH : P.IsHermitian)
    (hmem : ∀ ψ, P *ᵥ ψ ∈ Q) (hfix : ∀ ψ ∈ Q, P *ᵥ ψ = ψ) :
    P = Q.projMatrix := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun φ => ?_
  simp only [Matrix.mulVecLin_apply]
  refine Matrix.eq_of_forall_star_dotProduct_eq (hmem φ) (Q.projMatrix_mulVec_mem φ) fun ψ hψ => ?_
  rw [Matrix.star_dotProduct_mulVec, hH.eq, hfix ψ hψ, Q.star_dotProduct_projMatrix_mulVec hψ]

namespace Matrix

variable {G n : Type*} [Group G] [Fintype G] [Fintype n] [DecidableEq n]
  {ρ : G →* Matrix n n ℂ} {S : Subgroup G} [DecidablePred (· ∈ S)] {Q : Submodule ℂ (n → ℂ)}

omit [Fintype n] [DecidableEq n] in
/-- A sum over a subgroup does not change when the summation variable is multiplied by an element
of the subgroup. -/
theorem _root_.Subgroup.sum_filter_mem_mul_left {M : Type*} [AddCommMonoid M] (f : G → M) {g : G}
    (hg : g ∈ S) :
    ∑ h ∈ Finset.univ.filter (· ∈ S), f (g * h) = ∑ h ∈ Finset.univ.filter (· ∈ S), f h := by
  simp only [Finset.sum_filter]
  rw [← Equiv.sum_comp (Equiv.mulLeft g) fun h => if h ∈ S then f h else 0]
  simp [S.mul_mem_cancel_left hg]

/-- The average of the matrices of a subgroup of a finite group of unitary matrices is the
orthogonal projection onto the space of the vectors that the subgroup fixes. -/
theorem groupAverage_eq_projMatrix (hρ : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hQ : ∀ ψ, ψ ∈ Q ↔ ∀ g ∈ S, ρ g *ᵥ ψ = ψ) :
    (Nat.card S : ℂ)⁻¹ • ∑ g ∈ Finset.univ.filter (· ∈ S), ρ g = Q.projMatrix := by
  have hcard : ((Finset.univ.filter (· ∈ S)).card : ℂ) = Nat.card S := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Submodule.eq_projMatrix_of_isHermitian ?_ (fun ψ => (hQ _).2 fun g hg => ?_) ?_
  · rw [IsHermitian, conjTranspose_smul, conjTranspose_sum]
    simp only [hρ, star_inv₀, star_natCast, Finset.sum_filter]
    rw [← Equiv.sum_comp (Equiv.inv G)]
    simp
  · rw [mulVec_mulVec, Matrix.mul_smul, Finset.mul_sum]
    simp only [← map_mul]
    rw [Subgroup.sum_filter_mem_mul_left (fun h => ρ h) hg]
  · intro ψ hψ
    rw [smul_mulVec, sum_mulVec, Finset.sum_congr rfl fun g hg =>
      (hQ ψ).1 hψ g (Finset.mem_filter.1 hg).2, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      hcard, inv_smul_smul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]

/-- If every element of the subgroup other than `1` has trace zero, the dimension of the space of
fixed vectors times the order of the subgroup is the dimension of the whole space. -/
theorem finrank_mul_card_of_trace_eq_zero {G : Type*} [Group G] [Finite G] {ρ : G →* Matrix n n ℂ}
    {S : Subgroup G} (hρ : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hQ : ∀ ψ, ψ ∈ Q ↔ ∀ g ∈ S, ρ g *ᵥ ψ = ψ) (htr : ∀ g ∈ S, g ≠ 1 → (ρ g).trace = 0) :
    Module.finrank ℂ Q * Nat.card S = Fintype.card n := by
  classical
  have := Fintype.ofFinite G
  have h := congrArg trace (groupAverage_eq_projMatrix hρ hQ)
  rw [Submodule.trace_projMatrix, trace_smul, trace_sum, Finset.sum_eq_single 1
    (fun g hg hg1 => htr g (Finset.mem_filter.1 hg).2 hg1) (by simp [S.one_mem]),
    map_one, trace_one, smul_eq_mul, inv_mul_eq_iff_eq_mul₀ (Nat.cast_ne_zero.2 Nat.card_pos.ne')]
    at h
  rw [mul_comm]
  exact_mod_cast h.symm

/-- Let `ρ g` commute with the matrices of `S`, and let its matrix elements between fixed vectors
of `S` be those of a scalar. If `S` fixes a nonzero vector, then some `g * s` with `s ∈ S` has
nonzero trace: otherwise `ρ g` times the projection onto the fixed vectors, a nonzero multiple of
that projection, would have trace zero. -/
theorem exists_trace_ne_zero_of_compression_eq_smul {G : Type*} [Group G] [Finite G]
    {ρ : G →* Matrix n n ℂ} {S : Subgroup G} (hρ : ∀ g, (ρ g)ᴴ = ρ g⁻¹)
    (hQ : ∀ ψ, ψ ∈ Q ↔ ∀ g ∈ S, ρ g *ᵥ ψ = ψ) (hQ0 : Q ≠ ⊥) {g : G}
    (hg : ∀ s ∈ S, ρ s * ρ g = ρ g * ρ s) {c : ℂ}
    (hc : ∀ ψ ∈ Q, ∀ φ ∈ Q, star ψ ⬝ᵥ (ρ g *ᵥ φ) = c * (star ψ ⬝ᵥ φ)) :
    ∃ s ∈ S, (ρ (g * s)).trace ≠ 0 := by
  classical
  have := Fintype.ofFinite G
  have hact : ∀ φ ∈ Q, ρ g *ᵥ φ = c • φ := fun φ hφ =>
    eq_of_forall_star_dotProduct_eq
      ((hQ _).2 fun s hs => by rw [mulVec_mulVec, hg s hs, ← mulVec_mulVec, (hQ φ).1 hφ s hs])
      (Q.smul_mem c hφ) fun ψ hψ => by rw [hc ψ hψ φ hφ, dotProduct_smul, smul_eq_mul]
  have hc0 : c ≠ 0 := by
    rintro rfl
    obtain ⟨ψ, hψ, hψ0⟩ := Q.exists_mem_ne_zero_of_ne_bot hQ0
    refine hψ0 ?_
    rw [← one_mulVec ψ, ← map_one ρ, ← inv_mul_cancel g, map_mul, ← mulVec_mulVec, hact ψ hψ,
      zero_smul, mulVec_zero]
  have hmul : ρ g * Q.projMatrix = c • Q.projMatrix := by
    refine mulVecLin_injective (LinearMap.ext fun ψ => ?_)
    simpa only [mulVecLin_apply, ← mulVec_mulVec, smul_mulVec] using
      hact _ (Q.projMatrix_mulVec_mem ψ)
  by_contra! h0
  have htr := congrArg trace hmul
  rw [trace_smul, Submodule.trace_projMatrix, ← groupAverage_eq_projMatrix hρ hQ, Matrix.mul_smul,
    Finset.mul_sum, trace_smul, trace_sum, Finset.sum_eq_zero fun s hs => by
      rw [← map_mul, h0 s (Finset.mem_filter.1 hs).2], smul_zero] at htr
  exact smul_ne_zero hc0 (Nat.cast_ne_zero.2 (mt Submodule.finrank_eq_zero.1 hQ0)) htr.symm

omit [DecidableEq n] in
/-- If `A B = ω B A` with `ω ≠ 1`, then `B` has no matrix element between a vector fixed by `Aᴴ`
and a vector fixed by `A`. -/
theorem star_dotProduct_mulVec_eq_zero_of_phase {A B : Matrix n n ℂ} {ω : ℂ} (hω : ω ≠ 1)
    (hAB : A * B = ω • (B * A)) {ψ φ : n → ℂ} (hψ : Aᴴ *ᵥ ψ = ψ) (hφ : A *ᵥ φ = φ) :
    star ψ ⬝ᵥ (B *ᵥ φ) = 0 := by
  have h : star ψ ⬝ᵥ (B *ᵥ φ) = ω * (star ψ ⬝ᵥ (B *ᵥ φ)) := by
    conv_lhs => rw [← hψ, ← star_dotProduct_mulVec, mulVec_mulVec, hAB, smul_mulVec,
      ← mulVec_mulVec, hφ, dotProduct_smul, smul_eq_mul]
  by_contra h0
  exact hω (mul_right_cancel₀ h0 (h.symm.trans (one_mul _).symm))

end Matrix
