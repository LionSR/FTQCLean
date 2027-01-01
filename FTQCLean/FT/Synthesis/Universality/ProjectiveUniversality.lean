/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Synthesis.Universality.Criterion
import FTQCLean.FT.Synthesis.SolovayKitaev.SpecialUnitary

/-!
# Projective universality and Solovay–Kitaev

A set of gates is projectively universal if it is closed under inverses and generates, with the
scalar phases, a dense subgroup (`Universal`; Definition 19 of Aharonov and Ben-Or). Its lifts of
determinant one generate a dense subgroup of the special unitary group (`Universal.lift_dense`), so
the Solovay–Kitaev theorem holds in the original gates up to a phase (`Universal.words`). The phase
cannot be dropped (`phase_gap`).
-/

open scoped Kronecker
open Matrix Finset ClosedSubgroupTangent

namespace FTQCLean.GateDensity

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {a b i j : N}

/-!
## Projectively universal sets
-/

section

def ScalarSet (N : Type) [Fintype N] [DecidableEq N] : Set (Matrix.unitaryGroup N ℂ) :=
  {g | ∃ z : ℂ, (g : Matrix N N ℂ) = z • 1}

structure Universal (S : Set Un) : Prop where
  inverse : ∀ g ∈ S, g⁻¹ ∈ S
  projective : Dense (Subgroup.closure (S ∪ ScalarSet N) : Set Un)

end

section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

local notation "Special" => Matrix.specialUnitaryGroup N ℂ

variable {S : Set (Matrix.unitaryGroup N ℂ)}
    {H : Subgroup (Matrix.specialUnitaryGroup N ℂ)}

/-!
## Saturating a special unitary subgroup by global phase

Compactness makes the saturation closed in the full unitary group.
-/

def saturation (H : Subgroup Special) : Subgroup Un where
  carrier := {g | ∃ z : ℂ, ‖z‖ = 1 ∧ ∃ u ∈ H, (g : Mat) = z • (u : Mat)}
  one_mem' := ⟨1, norm_one, 1, H.one_mem, by simp⟩
  mul_mem' := by
    rintro a b ⟨z, hz, u, hu, he⟩ ⟨w, hw, v, hv, hf⟩
    refine ⟨z * w, by rw [norm_mul, hz, hw, one_mul], u * v, H.mul_mem hu hv, ?_⟩
    rw [Submonoid.coe_mul, he, hf, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Submonoid.coe_mul]
  inv_mem' := by
    rintro a ⟨z, hz, u, hu, he⟩
    refine ⟨star z, by simpa using hz, u⁻¹, H.inv_mem hu, ?_⟩
    rw [coe_inv', he, Matrix.conjTranspose_smul]
    rfl

theorem saturated_closed (hh : IsClosed (H : Set Special)) :
    IsClosed (saturation H : Set Un) := by
  let f : ℂ × Special → Mat := fun p => p.1 • (p.2 : Mat)
  have hf : Continuous f := by unfold f; fun_prop
  have hc := ((isCompact_sphere (0 : ℂ) 1).prod hh.isCompact).image hf
  have he : (saturation H : Set Un) =
      (fun g : Un => (g : Mat)) ⁻¹' (f '' (Metric.sphere (0 : ℂ) 1 ×ˢ (H : Set Special))) := by
    ext g
    constructor
    · rintro ⟨z, hz, u, hu, he⟩
      exact ⟨(z, u), ⟨mem_sphere_zero_iff_norm.mpr hz, hu⟩, he.symm⟩
    rintro ⟨⟨z, u⟩, ⟨hz, hu⟩, he⟩
    exact ⟨z, mem_sphere_zero_iff_norm.mp hz, u, hu, he.symm⟩
  rw [he]
  exact hc.isClosed.preimage continuous_subtypeVal

/-!
## Projective density gives dense special unitary words

Allow all phase choices in the special unitary group. Identity
lifts absorb the residual scalar after compact saturation.
-/

section

def lifts (S : Set Un) : Set Special :=
  {g | ∃ u ∈ insert 1 S, ∃ z : ℂ, ‖z‖ = 1 ∧ (g : Mat) = z • (u : Mat)}

theorem Universal.lift_inverse (hs : Universal S) : IsInvClosed (lifts S) := by
  rintro g ⟨u, hu, z, hz, he⟩
  refine ⟨u⁻¹, ?_, star z, by simpa using hz, ?_⟩
  · rcases hu with rfl | hu
    · simp
    exact .inr (hs.inverse u hu)
  change (g : Mat)ᴴ = _
  rw [he, Matrix.conjTranspose_smul, coe_inv']

variable [Nonempty N]

theorem covered (h : lifts S ⊆ H) :
    (S ∪ ScalarSet N) ⊆ (saturation H : Set Un) := by
  rintro g (hg | ⟨z, he⟩)
  · obtain ⟨μ, hμ, hu⟩ := Matrix.exists_phase_mem_specialUnitaryGroup g
    have hμ0 : μ ≠ 0 := fun h => by simp [h] at hμ
    refine ⟨μ, hμ, ⟨_, hu⟩, h ⟨g, .inr hg, μ⁻¹, by simp [hμ], rfl⟩, ?_⟩
    change (g : Mat) = μ • μ⁻¹ • (g : Mat)
    rw [smul_smul, mul_inv_cancel₀ hμ0, one_smul]
  refine ⟨z, ?_, 1, H.one_mem, he⟩
  have hn : ‖(g : Mat)‖ = 1 := CStarRing.norm_coe_unitary g
  rwa [he, norm_smul, norm_one, mul_one] at hn

theorem Universal.lift_dense (hs : Universal S) :
    Dense (Subgroup.closure (lifts S) : Set Special) := by
  let L := Subgroup.closure (lifts S)
  have h : lifts S ⊆ L.topologicalClosure :=
    fun _ hg => L.le_topologicalClosure (Subgroup.subset_closure hg)
  have hs' : Subgroup.closure (S ∪ ScalarSet N) ≤ saturation L.topologicalClosure :=
    (Subgroup.closure_le _).mpr (covered h)
  intro v
  let u : Un := ⟨v, (Matrix.mem_specialUnitaryGroup_iff.mp v.property).1⟩
  obtain ⟨z, hz, g, hg, he⟩ :=
    closure_minimal hs' (saturated_closed L.isClosed_topologicalClosure) (hs.projective u)
  change (v : Mat) = z • (g : Mat) at he
  have hm : v * g⁻¹ ∈ lifts S := by
    refine ⟨1, Set.mem_insert _ _, z, hz, ?_⟩
    rw [Submonoid.coe_mul, he, Matrix.smul_mul, ← Submonoid.coe_mul, mul_inv_cancel]
    rfl
  have ht := L.topologicalClosure.mul_mem (h hm) hg
  rwa [inv_mul_cancel_right] at ht

end

/-!
## Solovay–Kitaev with the original generators

Identity lifts disappear and phase choices accumulate in one
scalar. No determinant or arbitrary phase gate is charged as an
available physical operation.
-/

theorem unlift {l : List Special} (hl : IsWord (lifts S) l) :
    ∃ (u : List Un) (z : ℂ), (∀ g ∈ u, g ∈ S) ∧ ‖z‖ = 1 ∧
      (l.prod : Mat) = z • (u.prod : Mat) ∧ u.length ≤ l.length := by
  induction l with
  | nil => exact ⟨[], 1, by simp, norm_one, by simp, le_rfl⟩
  | cons v l ih =>
    obtain ⟨u, z, hu, hz, he, hb⟩ := ih fun _ h => hl _ (List.mem_cons_of_mem _ h)
    obtain ⟨g, hg, w, hw, hf⟩ := hl v List.mem_cons_self
    have hn : ‖w * z‖ = 1 := by rw [norm_mul, hw, hz, one_mul]
    rw [List.prod_cons, Submonoid.coe_mul, hf, he, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul]
    rcases hg with rfl | hg
    · exact ⟨u, w * z, hu, hn, by simp, hb.trans (Nat.le_succ _)⟩
    refine ⟨g :: u, w * z, ?_, hn, by rw [List.prod_cons, Submonoid.coe_mul],
      Nat.succ_le_succ hb⟩
    simpa using And.intro hg hu

theorem Universal.words [Nonempty N] (hs : Universal S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ (V : Un) (ε : ℝ), 0 < ε → ε ≤ 1 / 2 →
      ∃ (u : List Un) (z : ℂ), (∀ g ∈ u, g ∈ S) ∧ ‖z‖ = 1 ∧
        ‖z • (u.prod : Mat) - (V : Mat)‖ < ε ∧
        (u.length : ℝ) ≤ K * Real.log (1 / ε) ^ skExponentM (Fintype.card N - 1) := by
  obtain ⟨K, hK⟩ := solovayKitaev_specialUnitary hs.lift_inverse hs.lift_dense
  refine ⟨max 1 K, le_max_left _ _, fun V ε hp hb => ?_⟩
  obtain ⟨μ, hμ, hV⟩ := Matrix.exists_phase_mem_specialUnitaryGroup V
  obtain ⟨l, hl, hdist, hlen⟩ := hK ⟨_, hV⟩ ε hp hb
  obtain ⟨u, z, hu, hz, he, hsize⟩ := unlift hl
  refine ⟨u, μ * z, hu, by rw [norm_mul, hμ, hz, one_mul], ?_, ?_⟩
  · have hm : μ ≠ 0 := fun h => by simp [h] at hμ
    have ha : (μ * z) • (u.prod : Mat) - (V : Mat) =
        μ • ((l.prod : Mat) - μ⁻¹ • (V : Mat)) := by
      rw [smul_sub, he, smul_smul, smul_smul, mul_inv_cancel₀ hm, one_smul]
    rw [ha, norm_smul, hμ, one_mul]
    exact hdist
  have hh : 0 ≤ Real.log (1 / ε) :=
    Real.log_nonneg ((le_div_iff₀ hp).mpr (by linarith))
  exact (Nat.cast_le.mpr hsize).trans (hlen.trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hh _)))

end

section

open SolovayKitaev
open scoped Matrix.Norms.L2Operator

variable [Nonempty N] {S : Set (Matrix.unitaryGroup N ℂ)}

/-!
## Finite universal sets with determinant one

Normalize each letter once and include its actual inverse. The
finite set is universal in the sense of Definition 19 even though
all words have the same determinant.
-/

theorem normalize_letter (g : Un) :
    ∃ v : Un, (v : Mat).det = 1 ∧ ∃ z : ℂ, (g : Mat) = z • (v : Mat) := by
  obtain ⟨z, hz, h⟩ := Matrix.exists_phase_mem_specialUnitaryGroup g
  obtain ⟨hu, hd⟩ := Matrix.mem_specialUnitaryGroup_iff.mp h
  have hn : z ≠ 0 := fun hc => by simp [hc] at hz
  refine ⟨⟨_, hu⟩, hd, z, ?_⟩
  change (g : Mat) = z • z⁻¹ • (g : Mat)
  rw [smul_smul, mul_inv_cancel₀ hn, one_smul]

def representatives (S : Set Un) : Set Un :=
  let f := fun g : Un => (normalize_letter g).choose
  f '' S ∪ (fun g => (f g)⁻¹) '' S

theorem representatives_finite (h : S.Finite) : (representatives S).Finite :=
  (h.image _).union (h.image _)

theorem representatives_det (g : Un) (hg : g ∈ representatives S) :
    (g : Mat).det = 1 := by
  rcases hg with (⟨v, _, rfl⟩ | ⟨v, _, rfl⟩)
  · exact (normalize_letter v).choose_spec.1
  rw [coe_inv', Matrix.det_conjTranspose, (normalize_letter v).choose_spec.1, star_one]

theorem Universal.representatives (h : Universal S) :
    Universal (GateDensity.representatives S) := by
  constructor
  · rintro g (⟨v, hv, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact .inr ⟨v, hv, rfl⟩
    exact .inl ⟨v, hv, (inv_inv _).symm⟩
  apply h.projective.mono
  let L := Subgroup.closure (GateDensity.representatives S ∪ ScalarSet N)
  change Subgroup.closure _ ≤ L
  apply (Subgroup.closure_le _).mpr
  rintro g (hg | hg)
  · let f := (normalize_letter g).choose
    have hf : f ∈ L := Subgroup.subset_closure (.inl (.inl ⟨g, hg, rfl⟩))
    have hr : g * f⁻¹ ∈ L := by
      obtain ⟨z, hz⟩ := (normalize_letter g).choose_spec.2
      change (g : Mat) = z • (f : Mat) at hz
      refine Subgroup.subset_closure (.inr ⟨z, ?_⟩)
      rw [Submonoid.coe_mul, hz, Matrix.smul_mul, ← Submonoid.coe_mul, mul_inv_cancel]
      rfl
    simpa using L.mul_mem hr hf
  exact Subgroup.subset_closure (.inr hg)

/-!
## Why the phase in the approximation statement matters

The literal operator-norm conclusion of Theorem 8 does not follow
from Definition 19. This test retains finite inverse-closed letters
and the same field dimension as the positive construction.
-/

theorem determinant_word {l : List Un}
    (h : ∀ g ∈ l, g ∈ representatives S) : (l.prod : Mat).det = 1 := by
  induction l with
  | nil => simp
  | cons g l ih =>
    rw [List.prod_cons, Submonoid.coe_mul, Matrix.det_mul,
      representatives_det g (h g List.mem_cons_self), one_mul]
    exact ih fun _ hv => h _ (List.mem_cons_of_mem _ hv)

theorem phase_gap (S : Set Un) :
    ∃ (V : Un) (ε : ℝ), 0 < ε ∧ ∀ l : List Un,
      (∀ g ∈ l, g ∈ representatives S) → ε ≤ ‖(l.prod : Mat) - (V : Mat)‖ := by
  let i : N := Classical.arbitrary N
  let V : Un := axis i (-1) (by simp)
  have hv : (V : Mat).det = -1 := by
    change (diagonal (mark i (-1))).det = _
    rw [Matrix.det_diagonal, Finset.prod_eq_single i]
    · simp [mark]
    · intro j _ hj
      simp [mark, hj]
    simp
  have hc : IsClosed {A : Mat | A.det = 1} :=
    isClosed_eq (continuous_id.matrix_det) continuous_const
  have hn : (V : Mat) ∈ {A : Mat | A.det = 1}ᶜ := by
    change ¬ (V : Mat).det = 1
    rw [hv]
    norm_num
  obtain ⟨ε, hp, hε⟩ := Metric.isOpen_iff.mp hc.isOpen_compl _ hn
  refine ⟨V, ε, hp, fun l hl => le_of_not_gt fun he => ?_⟩
  have hm := hε (show (l.prod : Mat) ∈ Metric.ball (V : Mat) ε by
    rwa [Metric.mem_ball, dist_eq_norm])
  exact hm (determinant_word hl)

end

end

end FTQCLean.GateDensity
