/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Dual
import FTQCLean.Stabilizer.Qudit.PrimePower
import FTQCLean.Stabilizer.Qudit.EvenField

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
* `Hermitian.isIsotropic_comap_iff`: for an `L`-linear code `C`, the preimage `Ψ⁻¹ C` is isotropic
  exactly when `C ⊆ C^{⊥h}`; for `L`-linear codes, self-orthogonality under the symplectic form
  and under the Hermitian form agree.
* `Hermitian.exists_linearCode_iff`: a `K`-subspace `W` is `Ψ⁻¹ C` for an `L`-linear code `C`
  exactly when it has the extra symmetry `β · Ψ(W) ⊆ Ψ(W)`.
* `Hermitian.isIsotropic_and_symm_iff`, `Hermitian.exists_hermitian_of_fieldStabCode`,
  `Hermitian.exists_hermitian_of_evenFieldStabCode`: the converse of the construction
  (Gottesman, Section 8.3, p. 132): the true `GF(q)` stabilizer codes with the extra symmetry are
  exactly the `GF(q²)`-linear codes that are self-orthogonal, with `n - 2k` logical registers.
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

/-- For an `L`-linear code `C ⊆ C^{⊥h}` the preimage `Ψ⁻¹ C` is isotropic. -/
theorem isIsotropic_comap_of_le (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (C : LinearCode L ι)
    (hC : C ≤ C.hermitianDual (σ : L →+* L)) :
    Symp.IsIsotropic ((C.restrictScalars K).comap (embed β)) := by
  have hβ' : σ β - β ≠ 0 := sub_ne_zero.2 hβ
  rw [Symp.isIsotropic_iff]
  intro v hv w hw
  have h := herm_sub_sigma σ hσ (β := β) v w
  rw [show herm σ (embed β v) (embed β w) = 0 from hC hw _ hv, map_zero, sub_zero, eq_comm,
    mul_eq_zero] at h
  rcases h with h | h
  · exact absurd h hβ'
  · exact (map_eq_zero_iff _ (algebraMap K L).injective).1 h

omit [Fintype ι] in
/-- The preimage `Ψ⁻¹ C` of an `L`-linear code has `K`-dimension `2 dim_L C`. -/
theorem finrank_comap_embed [Finite ι] (hβ : σ β ≠ β) (hL : finrank K L = 2) (C : LinearCode L ι) :
    finrank K ((C.restrictScalars K).comap (embed β)) = 2 * finrank L C := by
  have : FiniteDimensional K L := Module.finite_of_finrank_eq_succ hL
  have hbij := embed_bijective (ι := ι) σ hβ hL
  have hmap : ((C.restrictScalars K).comap (embed β)).map (embed β) = C.restrictScalars K :=
    Submodule.map_comap_eq_of_surjective hbij.2 _
  have e1 := (Submodule.equivMapOfInjective _ hbij.1
    ((C.restrictScalars K).comap (embed β))).finrank_eq
  rw [hmap] at e1
  let e : (C.restrictScalars K) ≃ₗ[K] C := { AddEquiv.refl _ with map_smul' := fun _ _ => rfl }
  rw [e1, e.finrank_eq, ← Module.finrank_mul_finrank K L C, hL]

/-- **The converse of the isotropy.** If the preimage `Ψ⁻¹ C` of an `L`-linear code is isotropic
for the symplectic form, then `C ⊆ C^{⊥h}`. The symplectic form vanishing makes every Hermitian
inner product `h(u, u')` of words of `C` fixed by `σ`; so is `h(σ(β) u, u') = β h(u, u')`, and
`σ β ≠ β` forces `h(u, u') = 0`. -/
theorem le_hermitianDual_of_isIsotropic (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β)
    (hL : finrank K L = 2) (C : LinearCode L ι)
    (hW : Symp.IsIsotropic ((C.restrictScalars K).comap (embed β))) :
    C ≤ C.hermitianDual (σ : L →+* L) := by
  have hbij := embed_bijective (ι := ι) σ hβ hL
  have hiso : ∀ v w : Symp ι K, embed β v ∈ C → embed β w ∈ C → Symp.form v w = 0 :=
    fun v w hv hw => Symp.isIsotropic_iff.1 hW v hv w hw
  intro u' hu'
  rw [LinearCode.mem_hermitianDual]
  intro u hu
  change herm σ u u' = 0
  obtain ⟨v, rfl⟩ := hbij.2 u
  obtain ⟨w, rfl⟩ := hbij.2 u'
  have h1 := herm_sub_sigma σ hσ (β := β) v w
  rw [hiso v w hu hu', map_zero, mul_zero, sub_eq_zero] at h1
  obtain ⟨v', hv'⟩ := hbij.2 (σ β • embed β v)
  have hv'C : embed β v' ∈ C := hv' ▸ C.smul_mem _ hu
  have h2 := herm_sub_sigma σ hσ (β := β) v' w
  rw [hiso v' w hv'C hu', map_zero, mul_zero, sub_eq_zero, hv', herm_smul_left, hσ, map_mul,
    ← h1] at h2
  by_contra h0
  exact hβ (mul_right_cancel₀ h0 h2).symm

/-- **Self-orthogonality under the symplectic form is Hermitian self-orthogonality** for
`L`-linear codes: `Ψ⁻¹ C` is isotropic exactly when `C ⊆ C^{⊥h}`. -/
theorem isIsotropic_comap_iff (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2)
    (C : LinearCode L ι) :
    Symp.IsIsotropic ((C.restrictScalars K).comap (embed β)) ↔
      C ≤ C.hermitianDual (σ : L →+* L) :=
  ⟨le_hermitianDual_of_isIsotropic σ hσ hβ hL C, isIsotropic_comap_of_le σ hσ hβ C⟩

omit [Fintype ι] in
/-- Every element of `L` is `a + β b` with `a, b ∈ K`. -/
theorem exists_eq_add_mul (hβ : σ β ≠ β) (hL : finrank K L = 2) (c : L) :
    ∃ a b : K, c = algebraMap K L a + β * algebraMap K L b := by
  obtain ⟨v, hv⟩ := (embed_bijective (ι := Unit) σ hβ hL).2 (fun _ => c)
  exact ⟨Symp.x v (), Symp.z v (), (congrFun hv ()).symm⟩

omit [Fintype ι] in
/-- **The extra symmetry.** A `K`-subspace `W` of `K^n × K^n` is the preimage `Ψ⁻¹ C` of an
`L`-linear code exactly when multiplication by `β` maps `Ψ(W)` into itself; for `L = GF(4)` and
`β = ω` this is the invariance under the transversal Clifford gate cycling `X`, `Y`, `Z`. -/
theorem exists_linearCode_iff [Finite ι] (hβ : σ β ≠ β) (hL : finrank K L = 2)
    (W : Submodule K (Symp ι K)) :
    (∃ C : LinearCode L ι, W = (C.restrictScalars K).comap (embed β)) ↔
      ∀ v ∈ W, ∃ w ∈ W, embed β w = β • embed β v := by
  have hbij := embed_bijective (ι := ι) σ hβ hL
  constructor
  · rintro ⟨C, rfl⟩ v hv
    obtain ⟨w, hw⟩ := hbij.2 (β • embed β v)
    refine ⟨w, ?_, hw⟩
    change embed β w ∈ C
    rw [hw]
    exact C.smul_mem β hv
  · intro h
    let C : LinearCode L ι :=
      { carrier := W.map (embed β)
        add_mem' := fun ha hb => (W.map (embed β)).add_mem ha hb
        zero_mem' := (W.map (embed β)).zero_mem
        smul_mem' := by
          rintro c _ ⟨v, hv, rfl⟩
          obtain ⟨a, b, rfl⟩ := exists_eq_add_mul σ hβ hL c
          obtain ⟨w, hw, hw'⟩ := h v hv
          refine ⟨a • v + b • w, W.add_mem (W.smul_mem a hv) (W.smul_mem b hw), ?_⟩
          rw [map_add, map_smul, map_smul, hw']
          funext i
          simp only [Pi.add_apply, Pi.smul_apply]
          simp only [Algebra.smul_def, Algebra.algebraMap_self, RingHom.id_apply]
          ring }
    refine ⟨C, Submodule.ext fun v => ⟨fun hv => ⟨v, hv, rfl⟩, ?_⟩⟩
    rintro ⟨v', hv', he⟩
    rwa [← hbij.1 he]

/-- **Self-orthogonal `GF(q²)`-linear codes are the `GF(q)` stabilizer codes with an extra
symmetry** (Gottesman, Section 8.3, p. 132): a `K`-subspace `W` of `K^n × K^n` is isotropic (the
symplectic image of a true `GF(q)` stabilizer code) and satisfies `β · Ψ(W) ⊆ Ψ(W)` exactly when
`W = Ψ⁻¹ C` for an `L`-linear code `C ⊆ C^{⊥h}`. -/
theorem isIsotropic_and_symm_iff (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2)
    (W : Submodule K (Symp ι K)) :
    (Symp.IsIsotropic W ∧ ∀ v ∈ W, ∃ w ∈ W, embed β w = β • embed β v) ↔
      ∃ C : LinearCode L ι, C ≤ C.hermitianDual (σ : L →+* L) ∧
        W = (C.restrictScalars K).comap (embed β) := by
  constructor
  · rintro ⟨hW, hs⟩
    obtain ⟨C, rfl⟩ := (exists_linearCode_iff σ hβ hL W).2 hs
    exact ⟨C, le_hermitianDual_of_isIsotropic σ hσ hβ hL C hW, rfl⟩
  · rintro ⟨C, hC, rfl⟩
    exact ⟨isIsotropic_comap_of_le σ hσ hβ C hC, (exists_linearCode_iff σ hβ hL _).1 ⟨C, rfl⟩⟩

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
  have hbij := embed_bijective (ι := ι) σ hβ hL
  set W := (C.restrictScalars K).comap (embed β)
  refine ⟨W, isIsotropic_comap_of_le σ hσ hβ C hC, finrank_comap_embed σ hβ hL C, ?_⟩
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

omit [DecidableEq K] [DecidableEq L] in
/-- **The converse of the Hermitian construction, odd characteristic** (Gottesman, Section 8.3,
p. 132). A true `GF(q)` stabilizer code whose symplectic image `W` satisfies `β · Ψ(W) ⊆ Ψ(W)`
comes from an `L`-linear code `C ⊆ C^{⊥h}`, and it has `n - 2 dim C` logical registers. -/
theorem exists_hermitian_of_fieldStabCode {p : ℕ} [Fact p.Prime] [Algebra (ZMod p) K]
    (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2) (S : FieldStabCode p K ι)
    (hS : S.IsTrue) (hsym : ∀ v ∈ S.hatF hS, ∃ w ∈ S.hatF hS, embed β w = β • embed β v) :
    ∃ C : LinearCode L ι, C ≤ C.hermitianDual (σ : L →+* L) ∧
      S.hatF hS = (C.restrictScalars K).comap (embed β) ∧
      S.numLogicalF hS + 2 * finrank L C = Fintype.card ι := by
  obtain ⟨C, hC, hW⟩ :=
    (isIsotropic_and_symm_iff σ hσ hβ hL _).1 ⟨S.isIsotropic_hatF hS, hsym⟩
  refine ⟨C, hC, hW, ?_⟩
  have h1 := S.rankF_add_numLogicalF hS
  rw [FieldStabCode.rankF, hW, finrank_comap_embed σ hβ hL] at h1
  omega

omit [DecidableEq K] [DecidableEq L] in
/-- **The converse of the Hermitian construction, even characteristic.** -/
theorem exists_hermitian_of_evenFieldStabCode [Algebra (ZMod 2) K]
    (hσ : ∀ x, σ (σ x) = x) (hβ : σ β ≠ β) (hL : finrank K L = 2) (S : EvenFieldStabCode K ι)
    (hS : S.IsTrue) (hsym : ∀ v ∈ S.hatF hS, ∃ w ∈ S.hatF hS, embed β w = β • embed β v) :
    ∃ C : LinearCode L ι, C ≤ C.hermitianDual (σ : L →+* L) ∧
      S.hatF hS = (C.restrictScalars K).comap (embed β) ∧
      S.numLogicalF hS + 2 * finrank L C = Fintype.card ι := by
  obtain ⟨C, hC, hW⟩ :=
    (isIsotropic_and_symm_iff σ hσ hβ hL _).1 ⟨S.isIsotropic_hatF hS, hsym⟩
  refine ⟨C, hC, hW, ?_⟩
  have h1 := S.rankF_add_numLogicalF hS
  rw [EvenFieldStabCode.rankF, hW, finrank_comap_embed σ hβ hL] at h1
  omega

end Stab

end Hermitian
