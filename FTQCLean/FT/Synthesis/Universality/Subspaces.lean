/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.Criterion
import Mathlib.LinearAlgebra.Lagrange

/-!
# The unitary groups of two subspaces that are not orthogonal

For a subspace `A` of `ℂ^N` let `unitaryOn A` be the group of unitaries that fix every vector
orthogonal to `A`. If `A` and `B` are not orthogonal, dense subsets of `unitaryOn A` and
`unitaryOn B` generate a dense subgroup of `unitaryOn (A ⊔ B)` (`lemma4`). As a consequence, the
stabilizer of a vector in dimension at least three, together with one unitary that moves the line
of the vector, generates a dense subgroup of the unitary group (`lemma2`).

Source: Aharonov and Ben-Or, SIAM J. Comput. 38 (2008), Section 6, Lemmas 2 and 4. The paper
rotates vectors step by step. Here the Lie algebra of the closed subgroup is computed: the
commutators of `i aa†` and `i bb†` give all skew-Hermitian matrices on `A ⊔ B`. The printed Lemma 2
only asks that the unitary is not in the stabilizer; see
`docs/paper-gaps/abo08_dense_subgroups.tex`.
-/

open Matrix Finset ClosedSubgroupTangent
open scoped ComplexOrder

namespace FTQCLean.SubspaceDensity

noncomputable section

variable {N : Type} [Fintype N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

/-!
## Orthogonality of a vector to a subspace
-/

section

def Perp (A : Submodule ℂ (N → ℂ)) (v : N → ℂ) : Prop := ∀ a ∈ A, star a ⬝ᵥ v = 0

theorem dot_star (v w : N → ℂ) : star (star v ⬝ᵥ w) = star w ⬝ᵥ v := by
  rw [star_dotProduct, star_star, dotProduct_comm]

theorem dot_self_ne {v : N → ℂ} (h : v ≠ 0) : star v ⬝ᵥ v ≠ 0 :=
  fun he => h (dotProduct_star_self_eq_zero.mp he)

/-- A subspace contains every vector orthogonal to all vectors that are orthogonal to it. -/
theorem mem_of_perp {A : Submodule ℂ (N → ℂ)} {w : N → ℂ}
    (h : ∀ v, Perp A v → star v ⬝ᵥ w = 0) : w ∈ A := by
  let e := (WithLp.linearEquiv 2 ℂ (N → ℂ)).symm
  let A' : Submodule ℂ (EuclideanSpace ℂ N) := A.map e.toLinearMap
  have hi (x y : EuclideanSpace ℂ N) : inner ℂ x y = star x.ofLp ⬝ᵥ y.ofLp :=
    (EuclideanSpace.inner_eq_star_dotProduct x y).trans (dotProduct_comm _ _)
  have hw : e w ∈ A'ᗮᗮ := by
    refine (Submodule.mem_orthogonal _ _).mpr fun v hv => ?_
    rw [hi]
    refine h _ fun a ha => ?_
    have := (Submodule.mem_orthogonal _ _).mp hv (e a) (Submodule.mem_map_of_mem ha)
    rwa [hi] at this
  rw [Submodule.orthogonal_orthogonal] at hw
  obtain ⟨a, ha, he⟩ := hw
  exact e.injective he ▸ ha

end

/-!
## The commutators of two rank-one directions
-/

section

/-- The matrix `z ab† - z̄ ba†`. -/
def link (a b : N → ℂ) (z : ℂ) : Mat := z • vecMulVec a (star b) - star z • vecMulVec b (star a)

/-- The matrix `i aa†`. -/
def ray (a : N → ℂ) : Mat := Complex.I • vecMulVec a (star a)

theorem outer_mul (a b c d : N → ℂ) :
    vecMulVec a (star b) * vecMulVec c (star d) = (star b ⬝ᵥ c) • vecMulVec a (star d) := by
  rw [vecMulVec_mul_vecMulVec, vecMulVec_smul]

theorem ray_link (a b : N → ℂ) :
    ray b * ray a - ray a * ray b = link a b (star a ⬝ᵥ b) := by
  rw [ray, ray, link, smul_mul_smul_comm, smul_mul_smul_comm, outer_mul, outer_mul, dot_star,
    Complex.I_mul_I]
  module

theorem ray_twice (a b : N → ℂ) :
    ray a * link a b (star a ⬝ᵥ b) - link a b (star a ⬝ᵥ b) * ray a =
      (star a ⬝ᵥ a) • link a b (Complex.I * (star a ⬝ᵥ b)) -
        (2 * ((star a ⬝ᵥ b) * star (star a ⬝ᵥ b))) • ray a := by
  have h₁ : star (Complex.I * (star a ⬝ᵥ b)) = -Complex.I * star (star a ⬝ᵥ b) := by simp
  rw [link, link, h₁, ray]
  simp only [mul_sub, sub_mul, smul_mul_smul_comm, outer_mul, ← dot_star a b]
  module

omit [Fintype N] in
theorem link_add (a a' b : N → ℂ) (z : ℂ) : link (a + a') b z = link a b z + link a' b z := by
  rw [link, link, link, add_vecMulVec, star_add, vecMulVec_add]
  module

omit [Fintype N] in
theorem link_add_right (a b b' : N → ℂ) (z : ℂ) :
    link a (b + b') z = link a b z + link a b' z := by
  rw [link, link, link, add_vecMulVec, star_add, vecMulVec_add]
  module

omit [Fintype N] in
theorem ray_add (a b : N → ℂ) : ray (a + b) = ray a + ray b + link a b Complex.I := by
  have h : star Complex.I = -Complex.I := Complex.conj_I
  rw [ray, ray, ray, link, h, add_vecMulVec, star_add, vecMulVec_add, vecMulVec_add]
  module

/-- A real space of matrices that contains the commutators of its elements. -/
def Bracket (L : Submodule ℝ Mat) : Prop := ∀ X ∈ L, ∀ Y ∈ L, X * Y - Y * X ∈ L

variable {L : Submodule ℝ (Matrix N N ℂ)} {a b : N → ℂ}

theorem Bracket.linked (hL : Bracket L) (ha : ray a ∈ L) (hb : ray b ∈ L)
    (h : star a ⬝ᵥ b ≠ 0) (z : ℂ) : link a b z ∈ L := by
  have h₀ : a ≠ 0 := by
    rintro rfl
    exact h (by rw [star_zero, zero_dotProduct])
  set c := star a ⬝ᵥ b with hc
  have h₁ : link a b c ∈ L := ray_link a b ▸ hL _ hb _ ha
  have h₂ : link a b (Complex.I * c) ∈ L := by
    have ht := hL _ ha _ h₁
    rw [hc, ray_twice, ← hc] at ht
    have hr : (star a ⬝ᵥ a) = ((star a ⬝ᵥ a).re : ℂ) := by
      refine (Complex.conj_eq_iff_re.mp ?_).symm
      exact dot_star a a
    have hs : (2 * (c * star c)) = ((2 * Complex.normSq c : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj]
      push_cast
      ring
    rw [hr, hs, Complex.coe_smul, Complex.coe_smul] at ht
    have := L.add_mem ht (L.smul_mem (2 * Complex.normSq c) ha)
    rw [sub_add_cancel] at this
    have hn : (star a ⬝ᵥ a).re ≠ 0 := fun h₂ => dot_self_ne h₀ (by rw [hr, h₂, Complex.ofReal_zero])
    have hq := L.smul_mem (star a ⬝ᵥ a).re⁻¹ this
    rwa [smul_smul, inv_mul_cancel₀ hn, one_smul] at hq
  obtain ⟨x, y, rfl⟩ : ∃ x y : ℝ, z = (x : ℂ) * c + (y : ℂ) * (Complex.I * c) := by
    refine ⟨(z / c).re, (z / c).im, ?_⟩
    conv_lhs => rw [← div_mul_cancel₀ z h, ← Complex.re_add_im (z / c)]
    ring
  have he : link a b ((x : ℂ) * c + (y : ℂ) * (Complex.I * c)) =
      x • link a b c + y • link a b (Complex.I * c) := by
    have hz : star ((x : ℂ) * c + (y : ℂ) * (Complex.I * c)) =
        (x : ℂ) * star c + (y : ℂ) * star (Complex.I * c) := by simp
    rw [← Complex.coe_smul, ← Complex.coe_smul, link, link, link, hz]
    module
  rw [he]
  exact L.add_mem (L.smul_mem _ h₁) (L.smul_mem _ h₂)

variable {A B : Submodule ℂ (N → ℂ)}

/-- Two subspaces that are not orthogonal: every pair of vectors is linked. -/
theorem Bracket.links (hL : Bracket L) (hA : ∀ a ∈ A, ray a ∈ L) (hB : ∀ b ∈ B, ray b ∈ L)
    {a₀ b₀ : N → ℂ} (ha₀ : a₀ ∈ A) (hb₀ : b₀ ∈ B) (h₀ : star a₀ ⬝ᵥ b₀ ≠ 0)
    (ha : a ∈ A) (hb : b ∈ B) (z : ℂ) : link a b z ∈ L := by
  -- one of the two vectors has an overlap with the other subspace
  have left {a b a₁ : N → ℂ} (ha : a ∈ A) (hb : b ∈ B) (ha₁ : a₁ ∈ A) (h : star a₁ ⬝ᵥ b ≠ 0) :
      link a b z ∈ L := by
    by_cases he : star a ⬝ᵥ b = 0
    · have h₁ := hL.linked (hA _ (A.add_mem ha ha₁)) (hB _ hb)
        (by rwa [star_add, add_dotProduct, he, zero_add]) z
      have h₂ := hL.linked (hA _ ha₁) (hB _ hb) h z
      rw [link_add] at h₁
      simpa using L.sub_mem h₁ h₂
    · exact hL.linked (hA _ ha) (hB _ hb) he z
  by_cases h₁ : star a₀ ⬝ᵥ b = 0
  · have h₂ := left ha (B.add_mem hb hb₀) ha₀ (by rwa [dotProduct_add, h₁, zero_add])
    have h₃ := left ha hb₀ ha₀ h₀
    rw [link_add_right] at h₂
    simpa using L.sub_mem h₂ h₃
  · exact left ha hb ha₀ h₁

theorem Bracket.rays (hL : Bracket L) (hA : ∀ a ∈ A, ray a ∈ L) (hB : ∀ b ∈ B, ray b ∈ L)
    (h : ∃ a ∈ A, ∃ b ∈ B, star a ⬝ᵥ b ≠ 0) : ∀ v ∈ A ⊔ B, ray v ∈ L := by
  obtain ⟨a₀, ha₀, b₀, hb₀, h₀⟩ := h
  intro v hv
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hv
  rw [ray_add]
  exact L.add_mem (L.add_mem (hA a ha) (hB b hb)) (hL.links hA hB ha₀ hb₀ h₀ ha hb _)

end

/-!
## Skew-Hermitian matrices on a subspace
-/

section

variable [DecidableEq N]

theorem hermitian_sum {H : Mat} (h : H.IsHermitian) :
    H = ∑ j, ((h.eigenvalues j : ℝ) : ℂ) •
      vecMulVec (h.eigenvectorBasis j).ofLp (star (h.eigenvectorBasis j).ofLp) := by
  ext x y
  conv_lhs => rw [h.spectral_theorem]
  rw [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.sum_apply]
  refine sum_congr rfl fun j _ => ?_
  rw [Matrix.mul_diagonal, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]
  simp [Matrix.star_apply, IsHermitian.eigenvectorUnitary_apply]
  ring

omit [DecidableEq N] in
/-- A skew-Hermitian matrix that annihilates the complement of `A` is a real combination of the
matrices `i aa†` with `a` in `A`. -/
theorem skew_mem {L : Submodule ℝ Mat} {A : Submodule ℂ (N → ℂ)} (hA : ∀ a ∈ A, ray a ∈ L)
    {X : Mat} (hs : Xᴴ = -X) (hx : ∀ v, Perp A v → X *ᵥ v = 0) : X ∈ L := by
  classical
  let H : Mat := -Complex.I • X
  have hh : H.IsHermitian := by
    change (-Complex.I • X)ᴴ = -Complex.I • X
    rw [conjTranspose_smul, hs]
    simp
  have he : X = Complex.I • H := by
    change X = Complex.I • (-Complex.I • X)
    rw [smul_smul]
    simp
  rw [he, hermitian_sum hh, smul_sum]
  refine Submodule.sum_mem _ fun j _ => ?_
  set e := (hh.eigenvectorBasis j).ofLp
  by_cases h₀ : hh.eigenvalues j = 0
  · rw [h₀, Complex.ofReal_zero, zero_smul, smul_zero]
    exact L.zero_mem
  have hm : e ∈ A := mem_of_perp fun v hv => by
    have h₁ : H *ᵥ e = hh.eigenvalues j • e := hh.mulVec_eigenvectorBasis j
    have h₂ : H *ᵥ v = 0 := by rw [smul_mulVec, hx v hv, smul_zero]
    have h₃ : star v ⬝ᵥ (H *ᵥ e) = 0 := by
      rw [dotProduct_mulVec, ← star_star (star v ᵥ* H), star_vecMul, star_star, hh.eq, h₂,
        star_zero, zero_dotProduct]
    rw [h₁, dotProduct_smul] at h₃
    exact (smul_eq_zero.mp h₃).resolve_left h₀
  rw [smul_comm]
  exact L.smul_mem (hh.eigenvalues j) (hA e hm)

end

/-!
## The unitary group of a subspace
-/

section

variable [DecidableEq N]

/-- The unitaries that fix every vector orthogonal to `A`: the group `U(A)` of the paper, extended
by the identity. -/
def unitaryOn (A : Submodule ℂ (N → ℂ)) : Subgroup Un where
  carrier := {g | ∀ v, Perp A v → (g : Mat) *ᵥ v = v}
  one_mem' v _ := one_mulVec v
  mul_mem' {g h} hg hh v hv := by
    rw [Submonoid.coe_mul, ← mulVec_mulVec, hh v hv, hg v hv]
  inv_mem' {g} hg v hv := by
    conv_lhs => rw [← hg v hv]
    rw [mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel, Submonoid.coe_one, one_mulVec]

theorem mem_unitaryOn {A : Submodule ℂ (N → ℂ)} {g : Un} :
    g ∈ unitaryOn A ↔ ∀ v, Perp A v → (g : Mat) *ᵥ v = v := Iff.rfl

theorem unitaryOn_mono {A B : Submodule ℂ (N → ℂ)} (h : A ≤ B) : unitaryOn A ≤ unitaryOn B :=
  fun _ hg v hv => hg v fun a ha => hv a (h ha)

theorem unitaryOn_top : unitaryOn (⊤ : Submodule ℂ (N → ℂ)) = ⊤ := by
  refine eq_top_iff.mpr fun g _ v hv => ?_
  have h₀ : v = 0 := by_contra fun h => dot_self_ne h (hv v trivial)
  rw [h₀, mulVec_zero]

theorem unitaryOn_closed (A : Submodule ℂ (N → ℂ)) : IsClosed (unitaryOn A : Set Un) := by
  have he : (unitaryOn A : Set Un) = ⋂ v, ⋂ _ : Perp A v, {g : Un | (g : Mat) *ᵥ v = v} := by
    ext g
    simp [mem_unitaryOn]
  rw [he]
  exact isClosed_iInter fun v => isClosed_iInter fun _ =>
    isClosed_eq (continuous_subtypeVal.matrix_mulVec continuous_const) continuous_const

theorem exp_fixes {X : Mat} {v : N → ℂ} (h : X *ᵥ v = 0) : NormedSpace.exp X *ᵥ v = v := by
  open scoped Matrix.Norms.L2Operator in
  have hs := NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) X
  let f : Mat →ₗ[ℂ] (N → ℂ) := (Matrix.mulVecBilin ℂ ℂ).flip v
  have hf : Continuous f := f.continuous_of_finiteDimensional
  have ht := hs.map f.toAddMonoidHom hf
  refine ht.unique ?_
  have h₀ : (⇑f.toAddMonoidHom ∘ fun n : ℕ => (n.factorial : ℂ)⁻¹ • X ^ n) 0 = v := by
    change ((Nat.factorial 0 : ℂ)⁻¹ • X ^ 0) *ᵥ v = v
    simp
  refine (congrArg (HasSum _) h₀).mp (hasSum_single 0 fun n hn => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
  change (_ • X ^ (k + 1)) *ᵥ v = 0
  rw [pow_succ, smul_mulVec, ← mulVec_mulVec, h, mulVec_zero, smul_zero]

/-- A unitary of `U(A)` is the exponential of a skew-Hermitian matrix on `A`. -/
theorem logarithm_on {A : Submodule ℂ (N → ℂ)} {g : Un} (hg : g ∈ unitaryOn A) :
    ∃ X : Mat, Xᴴ = -X ∧ (∀ v, Perp A v → X *ᵥ v = 0) ∧ NormedSpace.exp X = (g : Mat) := by
  open scoped Matrix.Norms.L2Operator in
  have hs : (spectrum ℂ (g : Mat)).Finite := Matrix.finite_spectrum _
  let P := Lagrange.interpolate hs.toFinset id fun z : ℂ => ((Complex.arg z : ℝ) : ℂ)
  have hp (z : ℂ) (hz : z ∈ spectrum ℂ (g : Mat)) : P.eval z = Complex.arg z :=
    Lagrange.eval_interpolate_at_node _ (Function.injective_id.injOn) (hs.mem_toFinset.mpr hz)
  let _ : IsStarNormal (g : Mat) := by
    refine ⟨?_⟩
    rw [Commute, SemiconjBy, star_eq_conjTranspose,
      Matrix.conjTranspose_mul_of_mem_unitaryGroup g.property,
      Matrix.mul_conjTranspose_of_mem_unitaryGroup g.property]
  have hc : cfc (fun z : ℂ => (Complex.arg z : ℂ)) (g : Mat) = Polynomial.aeval (g : Mat) P := by
    rw [← cfc_polynomial P (g : Mat)]
    exact cfc_congr fun z hz => (hp z hz).symm
  refine ⟨Complex.I • cfc (fun z : ℂ => (Complex.arg z : ℂ)) (g : Mat), ?_, fun v hv => ?_,
    GateDensity.finite_spectrum_exp (R := Mat) g hs⟩
  · have he : (cfc (fun z : ℂ => (Complex.arg z : ℂ)) (g : Mat))ᴴ = _ :=
      IsSelfAdjoint.cfc_arg (g : Mat)
    rw [conjTranspose_smul, he]
    simp
  by_cases h₀ : v = 0
  · rw [h₀, mulVec_zero]
  have h₁ : (g : Mat) *ᵥ v = v := hg v hv
  have hn (n : ℕ) : (g : Mat) ^ n *ᵥ v = v := by
    induction n with
    | zero => rw [pow_zero, one_mulVec]
    | succ n ih => rw [pow_succ, ← mulVec_mulVec, h₁, ih]
  have he : Polynomial.aeval (g : Mat) P *ᵥ v = P.eval 1 • v := by
    rw [Polynomial.aeval_eq_sum_range, Matrix.sum_mulVec, Polynomial.eval_eq_sum_range, sum_smul]
    exact sum_congr rfl fun n _ => by rw [smul_mulVec, hn, one_pow, mul_one]
  have ho : (1 : ℂ) ∈ spectrum ℂ (g : Mat) := by
    rw [← Matrix.spectrum_mulVecLin, ← Module.End.hasEigenvalue_iff_mem_spectrum]
    refine Module.End.hasEigenvalue_of_hasEigenvector (x := v)
      (Module.End.hasEigenvector_iff.mpr ⟨Module.End.mem_eigenspace_iff.mpr ?_, h₀⟩)
    simpa using h₁
  rw [hc, smul_mulVec, he, hp 1 ho, Complex.arg_one, Complex.ofReal_zero, zero_smul, smul_zero]

theorem ray_tangent {K : Subgroup Un} {A : Submodule ℂ (N → ℂ)}
    (h : unitaryOn A ≤ K.topologicalClosure) : ∀ a ∈ A, ray a ∈ lieAlgebra K := by
  intro a ha
  have hs : (ray a : Mat)ᴴ = -ray a := by
    rw [ray, conjTranspose_smul, conjTranspose_vecMulVec, star_star]
    simp
  refine mem_lieAlgebra_iff.mpr ⟨hs, fun t => ?_⟩
  refine ⟨⟨NormedSpace.exp (t • ray a), EastinKnill.exp_smul_mem_unitaryGroup hs t⟩, h ?_, rfl⟩
  refine fun v hv => exp_fixes ?_
  rw [smul_mulVec, ray, smul_mulVec, vecMulVec_mulVec, hv a ha]
  simp

theorem unitaryOn_le {K : Subgroup Un} {A : Submodule ℂ (N → ℂ)}
    (h : ∀ a ∈ A, ray a ∈ lieAlgebra K) : unitaryOn A ≤ K.topologicalClosure := by
  intro g hg
  obtain ⟨X, hs, hx, he⟩ := logarithm_on hg
  obtain ⟨u, hu, h₁⟩ := (mem_lieAlgebra_iff.mp (skew_mem h hs hx)).2 1
  rw [one_smul, he] at h₁
  rwa [← Subtype.ext h₁]

end

/-!
## Lemma 4
-/

section

variable [DecidableEq N] {A B : Submodule ℂ (N → ℂ)}

theorem bridge {K : Subgroup (Matrix.unitaryGroup N ℂ)}
    (h : ∃ a ∈ A, ∃ b ∈ B, star a ⬝ᵥ b ≠ 0)
    (hA : unitaryOn A ≤ K.topologicalClosure) (hB : unitaryOn B ≤ K.topologicalClosure) :
    unitaryOn (A ⊔ B) ≤ K.topologicalClosure :=
  unitaryOn_le ((show Bracket (lieAlgebra K) from fun _ hx _ hy =>
    GateDensity.tangent_bracket hx hy).rays (ray_tangent hA) (ray_tangent hB) h)

/-- Lemma 4 of Aharonov and Ben-Or. Let `A` and `B` be two subspaces that are not orthogonal, `S`
a dense subset of `U(A)` and `T` a dense subset of `U(B)`. The group generated by `S ∪ T` is dense
in `U(A ⊔ B)`. The paper writes `A ⊕ B` for the span of both. -/
theorem lemma4 {S T : Set (Matrix.unitaryGroup N ℂ)}
    (h : ∃ a ∈ A, ∃ b ∈ B, star a ⬝ᵥ b ≠ 0)
    (hS : closure S = unitaryOn A) (hT : closure T = unitaryOn B) :
    closure (Subgroup.closure (S ∪ T) : Set (Matrix.unitaryGroup N ℂ)) = unitaryOn (A ⊔ B) := by
  apply Set.Subset.antisymm
  · refine closure_minimal ?_ (unitaryOn_closed _)
    refine (Subgroup.closure_le _).mpr (Set.union_subset ?_ ?_)
    · exact (subset_closure.trans hS.subset).trans (unitaryOn_mono le_sup_left)
    · exact (subset_closure.trans hT.subset).trans (unitaryOn_mono le_sup_right)
  · refine bridge h ?_ ?_
    · exact hS.superset.trans (closure_mono (Set.subset_union_left.trans Subgroup.subset_closure))
    · exact hT.superset.trans (closure_mono (Set.subset_union_right.trans Subgroup.subset_closure))

end

/-!
## Lemma 2
-/

section

/-- The vectors orthogonal to `α`. -/
def perpTo (α : N → ℂ) : Submodule ℂ (N → ℂ) := LinearMap.ker (dotProductBilin ℂ ℂ (star α))

theorem mem_perpTo {α v : N → ℂ} : v ∈ perpTo α ↔ star α ⬝ᵥ v = 0 := Iff.rfl

theorem perp_perpTo {α v : N → ℂ} (h : Perp (perpTo α) v) : v ∈ Submodule.span ℂ {α} :=
  mem_of_perp fun w hw => h w (hw α (Submodule.mem_span_singleton_self α))

variable [DecidableEq N]

/-- The stabilizer of a vector is the unitary group of its orthogonal complement. -/
theorem mem_unitaryOn_perpTo {α : N → ℂ} {g : Matrix.unitaryGroup N ℂ} :
    g ∈ unitaryOn (perpTo α) ↔ (g : Mat) *ᵥ α = α := by
  constructor
  · refine fun h => h α fun v hv => ?_
    rw [← dot_star, mem_perpTo.mp hv, star_zero]
  · intro h v hv
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp (perp_perpTo hv)
    rw [mulVec_smul, h]

/-- Lemma 2 of Aharonov and Ben-Or. In dimension at least three, the stabilizer of a vector `α` and
one more unitary `V` generate a dense subgroup of the unitary group.

**Local fix (the line of `α`):** the paper only asks that `V` does not fix `α`. A phase gate on `α`
satisfies this and generates nothing new, so here `V` moves the line of `α`; see
`docs/paper-gaps/abo08_dense_subgroups.tex`. -/
theorem lemma2 (hn : 3 ≤ Fintype.card N) {α : N → ℂ} {V : Matrix.unitaryGroup N ℂ}
    (hV : (V : Mat) *ᵥ α ∉ Submodule.span ℂ {α}) :
    Dense (Subgroup.closure ({g : Un | (g : Mat) *ᵥ α = α} ∪ {V}) :
      Set (Matrix.unitaryGroup N ℂ)) := by
  set K := Subgroup.closure ({g : Un | (g : Mat) *ᵥ α = α} ∪ {V})
  let β := (V : Mat) *ᵥ α
  have hA : unitaryOn (perpTo α) ≤ K := fun g hg =>
    Subgroup.subset_closure (.inl (mem_unitaryOn_perpTo.mp hg))
  have hm : V ∈ K := Subgroup.subset_closure (.inr rfl)
  have hB : unitaryOn (perpTo β) ≤ K := by
    intro g hg
    have h₁ : (V⁻¹ * g * V : Un) ∈ K := by
      refine hA (mem_unitaryOn_perpTo.mpr ?_)
      rw [Submonoid.coe_mul, Submonoid.coe_mul, ← mulVec_mulVec, ← mulVec_mulVec,
        mem_unitaryOn_perpTo.mp hg, mulVec_mulVec, ← Submonoid.coe_mul, inv_mul_cancel,
        Submonoid.coe_one, one_mulVec]
    have h₂ := K.mul_mem (K.mul_mem hm h₁) (K.inv_mem hm)
    rwa [show V * (V⁻¹ * g * V) * V⁻¹ = g by group] at h₂
  -- a vector orthogonal to both
  obtain ⟨w, hw, h₀⟩ : ∃ w, w ∈ perpTo α ⊓ perpTo β ∧ w ≠ 0 := by
    let f : (N → ℂ) →ₗ[ℂ] ℂ × ℂ :=
      (dotProductBilin ℂ ℂ (star α)).prod (dotProductBilin ℂ ℂ (star β))
    have hf : LinearMap.ker f ≠ ⊥ := LinearMap.ker_ne_bot_of_finrank_lt (by
      rw [Module.finrank_prod, Module.finrank_self, Module.finrank_fintype_fun_eq_card]
      omega)
    obtain ⟨w, hw, h₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hf
    rw [LinearMap.ker_prod] at hw
    exact ⟨w, hw, h₀⟩
  have ht : perpTo α ⊔ perpTo β = ⊤ := by
    refine eq_top_iff.mpr fun v _ => mem_of_perp fun u hu => ?_
    have h₁ := perp_perpTo fun a ha => hu a (Submodule.mem_sup_left ha)
    have h₂ := perp_perpTo fun a ha => hu a (Submodule.mem_sup_right ha)
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h₁
    obtain ⟨d, hd⟩ := Submodule.mem_span_singleton.mp h₂
    by_cases hc : c = 0
    · rw [hc, zero_smul, star_zero, zero_dotProduct]
    by_cases h₃ : d = 0
    · rw [← hd, h₃, zero_smul, star_zero, zero_dotProduct]
    refine absurd (Submodule.mem_span_singleton.mpr ⟨d⁻¹ * c, ?_⟩) hV
    rw [mul_smul, ← hd, smul_smul, inv_mul_cancel₀ h₃, one_smul]
  have hb := bridge ⟨w, hw.1, w, hw.2, dot_self_ne h₀⟩ (hA.trans K.le_topologicalClosure)
    (hB.trans K.le_topologicalClosure)
  rw [ht, unitaryOn_top] at hb
  exact fun g => hb (Subgroup.mem_top g)

end

end

end FTQCLean.SubspaceDensity
