/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.Stabilizer.PrimePower
import FTQCLean.Stabilizer.EvenField

/-!
# The Hermitian construction of stabilizer codes

Let `L / K` be a quadratic extension with involution `σ` (for finite fields, `x ↦ x ^ q`), and fix
`β ∈ L` with `σ β ≠ β`. The `K`-linear map `Ψ (x | z) = x + β z` identifies `K^n × K^n` with
`L^n`, sends the symplectic weight to the Hamming weight, and satisfies

  `h(Ψ v, Ψ w) - σ (h(Ψ v, Ψ w)) = (σ β - β) · ⟨v, w⟩`,   `h(u, u') = ∑ σ(u_i) u'_i`,

so the symplectic form is, up to a nonzero scalar, the trace-alternating form of the Hermitian
form. Consequently (Ashikhmin–Knill; Ketkar, Klappenecker, Kumar and Sarvepalli, *Nonbinary
stabilizer codes over finite fields*, IEEE Trans. Inf. Theory 52 (2006), Corollary 19), an
`L`-linear `[n, k]` code `C ⊆ C^{⊥h}` gives the `K`-isotropic subspace `W = Ψ⁻¹ C` of dimension
`2k`, whose symplectic dual is `Ψ⁻¹ C^{⊥h}`. Hence an `[[n, n - 2k, d]]_q` stabilizer code, where
`d` bounds the weights of `C^{⊥h} \ C`.

## Main statements

* `Hermitian.herm_sub_sigma`: the identity above.
* `Hermitian.exists_isotropic`: the isotropic subspace with its dimension and distance.
* `Hermitian.exists_fieldStabCode`, `Hermitian.exists_evenFieldStabCode`: the `GF(q)`
  stabilizer codes, for odd and even characteristic.
-/

open Finset Module

namespace Hermitian

variable {K L ι : Type*} [Field K] [Field L] [Algebra K L]

/-- `Ψ (x | z) = x + β z`. -/
def embed (β : L) : Symp ι K →ₗ[K] (ι → L) where
  toFun v i := algebraMap K L (Symp.x v i) + β * algebraMap K L (Symp.z v i)
  map_add' v w := by
    funext i
    simp only [map_add, Pi.add_apply]
    ring
  map_smul' c v := by
    funext i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, map_mul, RingHom.id_apply]
    rw [Algebra.smul_def]
    ring

theorem embed_apply (β : L) (v : Symp ι K) (i : ι) :
    embed β v i = algebraMap K L (Symp.x v i) + β * algebraMap K L (Symp.z v i) :=
  rfl

variable (σ : L →ₐ[K] L) {β : L}

variable (β) in
theorem coord_eq_zero (hβ : σ β ≠ β) {a b : K}
    (h : algebraMap K L a + β * algebraMap K L b = 0) : a = 0 ∧ b = 0 := by
  by_cases hb : b = 0
  · subst hb
    simpa using h
  · refine absurd ?_ hβ
    have hb' : algebraMap K L b ≠ 0 := by simpa using hb
    have : β = algebraMap K L (-a * b⁻¹) := by
      rw [map_mul, map_neg, map_inv₀]
      field_simp
      linear_combination h
    rw [this, AlgHom.commutes]

theorem embed_injective (hβ : σ β ≠ β) : Function.Injective (embed (ι := ι) (K := K) β) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro v hv
  refine Symp.eq_zero_iff.2 ⟨funext fun i => ?_, funext fun i => ?_⟩
  · exact (coord_eq_zero σ β hβ (congrFun hv i)).1
  · exact (coord_eq_zero σ β hβ (congrFun hv i)).2

variable [Fintype ι]

/-- The Hermitian form `h(u, u') = ∑ σ(u_i) u'_i`. -/
def herm (σ : L →ₐ[K] L) (u u' : ι → L) : L := ∑ i, σ (u i) * u' i

theorem herm_smul_left (c : L) (u u' : ι → L) : herm σ (c • u) u' = σ c * herm σ u u' := by
  simp only [herm, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum, mul_assoc]

/-- **The symplectic form is the trace-alternating form of the Hermitian form.** -/
theorem herm_sub_sigma (hσ : ∀ x, σ (σ x) = x) (v w : Symp ι K) :
    herm σ (embed β v) (embed β w) - σ (herm σ (embed β v) (embed β w)) =
      (σ β - β) * algebraMap K L (Symp.form v w) := by
  simp only [herm, map_sum, map_mul, hσ, ← Finset.sum_sub_distrib, Symp.form_apply,
    dotProduct, map_sub, Finset.mul_sum, mul_sub]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [embed_apply, map_add, map_mul, AlgHom.commutes]
  ring

omit [Fintype ι] in
theorem embed_bijective [Finite ι] (hβ : σ β ≠ β) (hL : finrank K L = 2) :
    Function.Bijective (embed (ι := ι) (K := K) β) := by
  cases nonempty_fintype ι
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
  refine ⟨embed_injective σ hβ, ?_⟩
  refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).1 (embed_injective σ hβ)
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_sum, Module.finrank_pi_fintype]
  simp [hL]
  omega

theorem weight_eq (hβ : σ β ≠ β) [DecidableEq K] [DecidableEq L] (v : Symp ι K) :
    Symp.weight v = hammingNorm (embed β v) := by
  rw [Symp.weight, hammingNorm]
  refine congrArg Finset.card (Finset.ext fun i => ?_)
  rw [Symp.mem_support, Finset.mem_filter]
  simp only [Finset.mem_univ, true_and, ne_eq]
  constructor
  · intro h h0
    have := coord_eq_zero σ β hβ (a := Symp.x v i) (b := Symp.z v i) h0
    rw [Symp.x_apply, Symp.z_apply] at this
    tauto
  · intro h
    by_contra hc
    push Not at hc
    apply h
    rw [embed_apply, Symp.x_apply, Symp.z_apply, hc.1, hc.2, map_zero, mul_zero, add_zero]

variable [DecidableEq K] [DecidableEq L]

/-- **The Hermitian construction.** An `L`-linear code `C ⊆ C^{⊥h}` gives a `K`-isotropic
subspace of dimension `2 dim C` whose symplectic dual consists of the preimages of `C^{⊥h}`; in
particular, if every word of `C^{⊥h} \ C` has weight at least `d`, every vector of the dual of
weight less than `d` lies in the subspace. -/
theorem exists_isotropic (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2)
    (C : LinearCode L ι) (hC : C ≤ C.hermitianDual (σ : L →+* L)) {d : ℕ}
    (hd : ∀ y ∈ C.hermitianDual (σ : L →+* L), y ∉ C → d ≤ hammingNorm y) :
    ∃ W : Submodule K (Symp ι K), Symp.IsIsotropic W ∧ finrank K W = 2 * finrank L C ∧
      ∀ v ∈ Symp.dual W, Symp.weight v < d → v ∈ W := by
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
  have hbij := embed_bijective (ι := ι) σ hβ hL
  have hβ' : σ β - β ≠ 0 := sub_ne_zero.2 hβ
  set W := (C.restrictScalars K).comap (embed β)
  have hherm : ∀ {u u'}, u ∈ C → u' ∈ C → herm σ u u' = 0 := fun hu hu' => hC hu' _ hu
  refine ⟨W, ?_, ?_, ?_⟩
  · rw [Symp.isIsotropic_iff]
    intro v hv w hw
    have h := herm_sub_sigma σ hσ (β := β) v w
    rw [hherm hv hw, map_zero, sub_zero, eq_comm, mul_eq_zero] at h
    rcases h with h | h
    · exact absurd h hβ'
    · exact (map_eq_zero_iff _ (algebraMap K L).injective).1 h
  · have hmap : W.map (embed β) = C.restrictScalars K :=
      Submodule.map_comap_eq_of_surjective hbij.2 _
    have e1 := (Submodule.equivMapOfInjective _ hbij.1 W).finrank_eq
    rw [hmap] at e1
    let e : (C.restrictScalars K) ≃ₗ[K] C := { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
    rw [e1, e.finrank_eq, ← Module.finrank_mul_finrank K L C, hL]
  · intro v hv hw
    have hmem : embed β v ∈ C.hermitianDual (σ : L →+* L) := by
      rw [LinearCode.mem_hermitianDual]
      intro c hc
      change herm σ c (embed β v) = 0
      by_contra ht
      set t := herm σ c (embed β v)
      obtain ⟨w, hw'⟩ := hbij.2 (σ (β / t) • c)
      have hwW : w ∈ W := by
        change embed β w ∈ C
        rw [hw']
        exact C.smul_mem _ hc
      have h := herm_sub_sigma σ hσ (β := β) w v
      rw [Symp.mem_dual.1 hv w hwW, map_zero, mul_zero, hw', herm_smul_left, hσ,
        div_mul_cancel₀ _ ht, sub_eq_zero] at h
      exact hβ h.symm
    by_contra hn
    have := hd _ hmem hn
    rw [← weight_eq σ hβ] at this
    omega

section Stab

variable [Finite K]

/-- **Hermitian construction, odd characteristic.** An `L`-linear `[n, k]` code `C ⊆ C^{⊥h}` over
the quadratic extension gives a true `GF(q)` stabilizer code with `n - 2k` logical registers whose
distance is at least any bound on the weights of `C^{⊥h} \ C`. -/
theorem exists_fieldStabCode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K] (hp : Odd p)
    (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2)
    (C : LinearCode L ι) (hC : C ≤ C.hermitianDual (σ : L →+* L)) {d : ℕ}
    (hd : ∀ y ∈ C.hermitianDual (σ : L →+* L), y ∉ C → d ≤ hammingNorm y) :
    ∃ (S : FieldStabCode p K ι) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * finrank L C = Fintype.card ι ∧ S.DistGE d := by
  obtain ⟨W, hW, hdim, hdist⟩ := exists_isotropic σ hσ hβ hL C hC hd
  have hT := FieldStabCode.isTrue_ofIsotropicF hp W hW
  refine ⟨FieldStabCode.ofIsotropicF hp W hW, hT, ?_, ?_⟩
  · have h1 := (FieldStabCode.ofIsotropicF hp W hW).rankF_add_numLogicalF hT
    rw [FieldStabCode.rankF_ofIsotropicF, hdim] at h1
    omega
  · rw [FieldStabCode.distGE_iff_symp, FieldStabCode.traceDual_hat_of_isTrue _ hT,
      FieldStabCode.hatF_ofIsotropicF, FieldStabCode.hat_ofIsotropicF]
    exact hdist

/-- **Hermitian construction, even characteristic.** -/
theorem exists_evenFieldStabCode [Algebra (ZMod 2) K]
    (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2)
    (C : LinearCode L ι) (hC : C ≤ C.hermitianDual (σ : L →+* L)) {d : ℕ}
    (hd : ∀ y ∈ C.hermitianDual (σ : L →+* L), y ∉ C → d ≤ hammingNorm y) :
    ∃ (S : EvenFieldStabCode K ι) (hS : S.IsTrue),
      S.numLogicalF hS + 2 * finrank L C = Fintype.card ι ∧ S.DistGE d := by
  obtain ⟨W, hW, hdim, hdist⟩ := exists_isotropic σ hσ hβ hL C hC hd
  have hT := EvenFieldStabCode.isTrue_ofIsotropicF W hW
  refine ⟨EvenFieldStabCode.ofIsotropicF W hW, hT, ?_, ?_⟩
  · have h1 := (EvenFieldStabCode.ofIsotropicF W hW).rankF_add_numLogicalF hT
    rw [EvenFieldStabCode.rankF_ofIsotropicF, hdim] at h1
    omega
  · rw [EvenFieldStabCode.distGE_iff_symp, EvenFieldStabCode.traceDual_hat_of_isTrue _ hT,
      EvenFieldStabCode.hatF_ofIsotropicF, EvenFieldStabCode.hat_ofIsotropicF]
    exact hdist

end Stab

end Hermitian
