/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.GKPLattice
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Displacement operators

The displacement operator of a vector `v = (x, z)` of phase space acts on wave functions by
`(D(v) ψ)(t) = e^(2πi (z · t - x · z/2)) ψ(t - x)`. In these units, `t = q/√(2π)`, the commutator of
two displacements is `e^(2πi ω(v, w))` with the form `ω` of `Symp.form` (Conrad, Eisert and Arzani,
arXiv:2109.14645v3, §2; Gottesman, Kitaev and Preskill, arXiv:quant-ph/0008040v3, §§IV, VI). So the
displacements by a lattice commute if and only if the form is integral on it.

A displacement by a nonzero vector has no eigenvector in `L²`. The states of an ideal GKP code are
therefore not wave functions, but distributions.

## Main statements

* `GKP.displace_displace`: the composition law.
* `GKP.displace_comm`, `GKP.displace_commute_iff`: the commutation relation.
* `GKP.eq_zero_of_displace_eq_smul`: no eigenvectors.
* `GKP.eq_zero_of_forall_displace_eq_smul`: a GKP code has no normalizable state.
-/

open MeasureTheory Complex
open scoped ENNReal

namespace GKP

variable {ι : Type*} [Fintype ι]

/-- Square-integrable wave functions of oscillators with one position coordinate for each `i : ι`.
-/
abbrev WaveFunction (ι : Type*) [Fintype ι] : Type _ := Lp ℂ 2 (volume : Measure (ι → ℝ))

/-- The phase `e^(2πi θ)`. -/
noncomputable def phase (θ : ℝ) : ℂ := exp (2 * Real.pi * θ * I)

theorem phase_add (θ θ' : ℝ) : phase (θ + θ') = phase θ * phase θ' := by
  rw [phase, phase, phase, ← Complex.exp_add]
  push_cast
  ring_nf

@[simp] theorem norm_phase (θ : ℝ) : ‖phase θ‖ = 1 := by
  rw [phase, show (2 * Real.pi * θ * I : ℂ) = ((2 * Real.pi * θ : ℝ) : ℂ) * I by push_cast; ring,
    norm_exp_ofReal_mul_I]

theorem phase_ne_zero (θ : ℝ) : phase θ ≠ 0 := Complex.exp_ne_zero _

theorem phase_eq_one_iff (θ : ℝ) : phase θ = 1 ↔ ∃ k : ℤ, θ = k := by
  rw [phase, Complex.exp_eq_one_iff]
  have h : (2 * Real.pi * I : ℂ) ≠ 0 := Complex.two_pi_I_ne_zero
  refine exists_congr fun k => ?_
  rw [show (2 * Real.pi * θ * I : ℂ) = θ * (2 * Real.pi * I) by ring, mul_left_inj' h]
  exact_mod_cast Iff.rfl

theorem continuous_phase : Continuous phase := by
  unfold phase
  fun_prop

/-- The factor of the displacement by `v` at the position `t`. -/
noncomputable def displacementFactor (v : Symp ι ℝ) (t : ι → ℝ) : ℂ :=
  phase (Symp.z v ⬝ᵥ t - (Symp.x v ⬝ᵥ Symp.z v) / 2)

theorem continuous_displacementFactor (v : Symp ι ℝ) : Continuous (displacementFactor v) := by
  refine continuous_phase.comp (Continuous.sub ?_ continuous_const)
  exact continuous_finsetSum _ fun i _ => continuous_const.mul (continuous_apply i)

theorem norm_displacementFactor (v : Symp ι ℝ) (t : ι → ℝ) : ‖displacementFactor v t‖ = 1 :=
  norm_phase _

theorem measurePreserving_shift (a : ι → ℝ) :
    MeasurePreserving (fun t : ι → ℝ => t - a) volume volume := measurePreserving_sub_right _ a

theorem memLp_displace (v : Symp ι ℝ) (ψ : WaveFunction ι) :
    MemLp (fun t => displacementFactor v t * ψ (t - Symp.x v)) 2 volume := by
  have h := (Lp.memLp ψ).comp_measurePreserving (measurePreserving_shift (Symp.x v))
  refine h.of_le
    ((continuous_displacementFactor v).aestronglyMeasurable.mul h.aestronglyMeasurable) ?_
  exact Filter.Eventually.of_forall fun t => by
    rw [norm_mul, norm_displacementFactor, one_mul]; rfl

/-- **The displacement operator** by `v = (x, z)` on wave functions:
`(D(v) ψ)(t) = e^(2πi (z · t - x · z/2)) ψ(t - x)`. -/
noncomputable def displace (v : Symp ι ℝ) : WaveFunction ι →ₗᵢ[ℂ] WaveFunction ι where
  toFun ψ := (memLp_displace v ψ).toLp _
  map_add' ψ φ := by
    refine Lp.ext ?_
    have h := (measurePreserving_shift (Symp.x v)).quasiMeasurePreserving.ae (Lp.coeFn_add ψ φ)
    filter_upwards [(memLp_displace v (ψ + φ)).coeFn_toLp, (memLp_displace v ψ).coeFn_toLp,
      (memLp_displace v φ).coeFn_toLp, Lp.coeFn_add ((memLp_displace v ψ).toLp _)
        ((memLp_displace v φ).toLp _), h] with t h1 h2 h3 h4 h5
    rw [h1, h4, Pi.add_apply, h2, h3, h5, Pi.add_apply, mul_add]
  map_smul' c ψ := by
    refine Lp.ext ?_
    have h := (measurePreserving_shift (Symp.x v)).quasiMeasurePreserving.ae (Lp.coeFn_smul c ψ)
    filter_upwards [(memLp_displace v (c • ψ)).coeFn_toLp, (memLp_displace v ψ).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_displace v ψ).toLp _), h] with t h1 h2 h3 h4
    rw [h1, RingHom.id_apply, h3, Pi.smul_apply, h2, h4, Pi.smul_apply, smul_eq_mul, smul_eq_mul]
    ring
  norm_map' ψ := by
    change ‖(memLp_displace v ψ).toLp _‖ = ‖ψ‖
    rw [Lp.norm_toLp, Lp.norm_def]
    congr 1
    rw [← eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ)
      (measurePreserving_shift (Symp.x v))]
    refine eLpNorm_congr_norm_ae (memLp_displace v ψ).aestronglyMeasurable
      ((Lp.memLp ψ).comp_measurePreserving
        (measurePreserving_shift (Symp.x v))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun t => ?_)
    rw [norm_mul, norm_displacementFactor, one_mul]; rfl

theorem coeFn_displace (v : Symp ι ℝ) (ψ : WaveFunction ι) :
    displace v ψ =ᵐ[volume] fun t => displacementFactor v t * ψ (t - Symp.x v) :=
  (memLp_displace v ψ).coeFn_toLp

/-- **Composition of displacements**: `D(v) D(w) = e^(πi ω(v, w)) D(v + w)`. -/
theorem displace_displace (v w : Symp ι ℝ) (ψ : WaveFunction ι) :
    displace v (displace w ψ) = phase (Symp.form v w / 2) • displace (v + w) ψ := by
  refine Lp.ext ?_
  have h := (measurePreserving_shift (Symp.x v)).quasiMeasurePreserving.ae (coeFn_displace w ψ)
  filter_upwards [coeFn_displace v (displace w ψ), h, coeFn_displace (v + w) ψ,
    Lp.coeFn_smul (phase (Symp.form v w / 2)) (displace (v + w) ψ)] with t h1 h2 h3 h4
  rw [h1, h2, h4, Pi.smul_apply, h3, smul_eq_mul, ← mul_assoc, ← mul_assoc, displacementFactor,
    displacementFactor, displacementFactor, ← phase_add, ← phase_add]
  congr 2
  · rw [Symp.form_apply, map_add, map_add]
    simp only [dotProduct_sub, add_dotProduct, dotProduct_add]
    rw [dotProduct_comm (Symp.x w) (Symp.z v), dotProduct_comm (Symp.z w) (Symp.x v)]
    ring
  · rw [map_add, sub_sub]

@[simp] theorem displace_zero (ψ : WaveFunction ι) : displace 0 ψ = ψ := by
  refine Lp.ext ?_
  filter_upwards [coeFn_displace 0 ψ] with t h
  rw [h, displacementFactor]
  simp [phase]

/-- Displacements are unitary: `D(-v)` is the inverse of `D(v)`. -/
theorem displace_neg_displace (v : Symp ι ℝ) (ψ : WaveFunction ι) :
    displace (-v) (displace v ψ) = ψ := by
  rw [displace_displace, neg_add_cancel, displace_zero, map_neg, LinearMap.neg_apply,
    Symp.form_self]
  simp [phase]

/-- The displacement operator as a unitary operator. -/
noncomputable def displaceEquiv (v : Symp ι ℝ) : WaveFunction ι ≃ₗᵢ[ℂ] WaveFunction ι :=
  LinearIsometryEquiv.ofSurjective (displace v) fun ψ => ⟨displace (-v) ψ, by
    simpa using displace_neg_displace (-v) ψ⟩

/-- **Commutation of displacements**: `D(v) D(w) = e^(2πi ω(v, w)) D(w) D(v)`. -/
theorem displace_comm (v w : Symp ι ℝ) (ψ : WaveFunction ι) :
    displace v (displace w ψ) = phase (Symp.form v w) • displace w (displace v ψ) := by
  rw [displace_displace, displace_displace, smul_smul, ← phase_add, add_comm w v,
    Symp.form_swap w v]
  congr 2
  ring

theorem exists_waveFunction_ne_zero : ∃ ψ : WaveFunction ι, ψ ≠ 0 := by
  have hv : volume (Metric.ball (0 : ι → ℝ) 1) ≠ ∞ := measure_ball_lt_top.ne
  refine ⟨indicatorConstLp 2 measurableSet_ball hv 1, fun h => ?_⟩
  have h1 := congrArg norm h
  rw [norm_indicatorConstLp (by norm_num) (by norm_num), norm_zero, norm_one, one_mul] at h1
  have h2 : 0 < volume.real (Metric.ball (0 : ι → ℝ) 1) :=
    ENNReal.toReal_pos (Metric.measure_ball_pos _ _ one_pos).ne' hv
  exact (Real.rpow_pos_of_pos h2 _).ne' h1

/-- Two displacements commute if and only if the symplectic form of their vectors is an integer. -/
theorem displace_commute_iff (v w : Symp ι ℝ) :
    (∀ ψ : WaveFunction ι, displace v (displace w ψ) = displace w (displace v ψ)) ↔
      ∃ k : ℤ, Symp.form v w = k := by
  rw [← phase_eq_one_iff]
  constructor
  · intro h
    obtain ⟨ψ, hψ⟩ := exists_waveFunction_ne_zero (ι := ι)
    have h1 := h ψ
    rw [displace_comm] at h1
    have h2 : displace w (displace v ψ) ≠ 0 := by
      rw [← norm_ne_zero_iff, LinearIsometry.norm_map, LinearIsometry.norm_map, norm_ne_zero_iff]
      exact hψ
    exact smul_left_injective ℂ h2 (h1.trans (one_smul ℂ _).symm)
  · intro h ψ
    rw [displace_comm, h, one_smul]

/-! ### There are no normalizable eigenstates -/

/-- A square-integrable function whose modulus is invariant under a nonzero translation is zero. -/
theorem eq_zero_of_norm_shift {a : ι → ℝ} (ha : a ≠ 0) {ψ : WaveFunction ι}
    (h : ∀ᵐ t, ‖ψ (t - a)‖ = ‖ψ t‖) : ψ = 0 := by
  -- the measure with density `|ψ|²` is finite and invariant
  set ρ : (ι → ℝ) → ℝ≥0∞ := fun t => ENNReal.ofReal (‖ψ t‖ ^ 2) with hρ
  set ν : Measure (ι → ℝ) := volume.withDensity ρ with hν
  have hρm : AEMeasurable ρ volume :=
    ((Lp.aestronglyMeasurable ψ).norm.aemeasurable.pow_const 2).ennreal_ofReal
  have hfin : IsFiniteMeasure ν := isFiniteMeasure_withDensity
    (((memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable ψ)).1
      (Lp.memLp ψ)).lintegral_lt_top).ne
  have hm : Measurable fun t : ι → ℝ => t - a := measurable_sub_const a
  have hinv : MeasurePreserving (fun t : ι → ℝ => t - a) ν ν := by
    refine ⟨hm, Measure.ext fun s hs => ?_⟩
    rw [Measure.map_apply hm hs, hν, withDensity_apply _ hs, withDensity_apply _ (hm hs)]
    refine Eq.trans ?_ ((measurePreserving_shift a).setLIntegral_comp_preimage_emb
      (MeasurableEquiv.subRight a).measurableEmbedding ρ s)
    refine lintegral_congr_ae (ae_restrict_of_ae ?_)
    filter_upwards [h] with t ht
    simp only [hρ, ht]
  obtain ⟨i, hi⟩ := Function.ne_iff.1 ha
  -- the strips `k ≤ t i / a i < k + 1` are disjoint translates of each other
  have hstrip : ∀ k : ℤ, ν {t | ⌊t i / a i⌋ = k} = 0 := by
    intro k
    by_contra h0
    have hf : Measurable fun t : ι → ℝ => ⌊t i / a i⌋ :=
      Measurable.floor (((continuous_apply i).measurable (α := ι → ℝ)).div_const (a i))
    have hs : MeasurableSet {t : ι → ℝ | ⌊t i / a i⌋ = k} := hf (measurableSet_singleton k)
    obtain ⟨t, ht, m, hm0, htm⟩ := hinv.exists_mem_iterate_mem hs.nullMeasurableSet h0
    have hit : ∀ m : ℕ, (fun t : ι → ℝ => t - a)^[m] t = t - (m : ℝ) • a := by
      intro m
      induction m with
      | zero => simp
      | succ m ih => rw [Function.iterate_succ_apply', ih]; push_cast; module
    rw [hit, Set.mem_ofPred_eq, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, sub_div,
      mul_div_cancel_right₀ _ hi, Int.floor_sub_natCast, show ⌊t i / a i⌋ = k from ht] at htm
    omega
  have huniv : ν Set.univ = 0 := by
    have : (Set.univ : Set (ι → ℝ)) = ⋃ k : ℤ, {t | ⌊t i / a i⌋ = k} := by
      ext t; simp
    rw [this]
    exact measure_iUnion_null hstrip
  rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    lintegral_eq_zero_iff' hρm] at huniv
  refine Lp.ext ?_
  filter_upwards [huniv, Lp.coeFn_zero ℂ 2 (volume : Measure (ι → ℝ))] with t h1 h2
  rw [h2]
  have h3 : ‖ψ t‖ ^ 2 ≤ 0 := ENNReal.ofReal_eq_zero.1 h1
  simpa using le_antisymm h3 (sq_nonneg _)

theorem volume_hyperplane {z : ι → ℝ} (hz : z ≠ 0) (s : ℝ) :
    volume {t : ι → ℝ | z ⬝ᵥ t = s} = 0 := by
  rcases Set.eq_empty_or_nonempty {t : ι → ℝ | z ⬝ᵥ t = s} with h | ⟨t₀, ht₀⟩
  · rw [h, measure_empty]
  · let K : Submodule ℝ (ι → ℝ) := LinearMap.ker (dotProductBilin ℝ ℝ z)
    have hK : K ≠ ⊤ := by
      intro hK
      have h1 : z ∈ K := hK ▸ Submodule.mem_top
      exact hz (dotProduct_self_eq_zero.1 h1)
    have h1 : {t : ι → ℝ | z ⬝ᵥ t = s} = (fun t => t - t₀) ⁻¹' (K : Set (ι → ℝ)) := by
      ext t
      change z ⬝ᵥ t = s ↔ z ⬝ᵥ (t - t₀) = 0
      rw [dotProduct_sub, sub_eq_zero, show z ⬝ᵥ t₀ = s from ht₀]
    rw [h1, (measurePreserving_shift t₀).measure_preimage
      K.isClosed_of_finiteDimensional.measurableSet.nullMeasurableSet]
    exact Measure.addHaar_submodule _ K hK

/-- **A displacement by `v ≠ 0` has no eigenvector in `L²`.** -/
theorem eq_zero_of_displace_eq_smul {v : Symp ι ℝ} (hv : v ≠ 0) {c : ℂ} {ψ : WaveFunction ι}
    (h : displace v ψ = c • ψ) : ψ = 0 := by
  by_contra hψ
  have hc : ‖c‖ = 1 := by
    have h1 := congrArg norm h
    rw [LinearIsometry.norm_map, norm_smul] at h1
    exact mul_right_cancel₀ (norm_ne_zero_iff.2 hψ) (h1.symm.trans (one_mul _).symm)
  have h1 : ∀ᵐ t, displacementFactor v t * ψ (t - Symp.x v) = c * ψ t := by
    filter_upwards [coeFn_displace v ψ, Lp.coeFn_smul c ψ] with t h1 h2
    rw [← h1, h, h2, Pi.smul_apply, smul_eq_mul]
  by_cases hx : Symp.x v = 0
  · have hz : Symp.z v ≠ 0 := by
      intro hz
      refine hv (funext fun i => ?_)
      rcases i with i | i
      · exact congrFun hx i
      · exact congrFun hz i
    -- the factor takes the value `c` only on a countable union of hyperplanes
    have hN : volume {t : ι → ℝ | displacementFactor v t = c} = 0 := by
      rcases Set.eq_empty_or_nonempty {t : ι → ℝ | displacementFactor v t = c} with h2 | ⟨t₀, ht₀⟩
      · rw [h2, measure_empty]
      · refine measure_mono_null (t := ⋃ k : ℤ, {t : ι → ℝ | Symp.z v ⬝ᵥ t = Symp.z v ⬝ᵥ t₀ + k})
          ?_ (measure_iUnion_null fun k => volume_hyperplane hz _)
        intro t ht
        have h3 : phase (Symp.z v ⬝ᵥ t - Symp.z v ⬝ᵥ t₀) = 1 := by
          have h4 : displacementFactor v t = displacementFactor v t₀ := ht.trans ht₀.symm
          have h5 : displacementFactor v t =
              phase (Symp.z v ⬝ᵥ t - Symp.z v ⬝ᵥ t₀) * displacementFactor v t₀ := by
            rw [displacementFactor, displacementFactor, ← phase_add]
            congr 1
            ring
          exact mul_right_cancel₀ (phase_ne_zero _) (h5.symm.trans (h4.trans (one_mul _).symm))
        obtain ⟨k, hk⟩ := (phase_eq_one_iff _).1 h3
        exact Set.mem_iUnion.2 ⟨k, by rw [Set.mem_ofPred_eq, ← hk]; ring⟩
    refine hψ (Lp.ext ?_)
    filter_upwards [h1, measure_eq_zero_iff_ae_notMem.1 hN,
      Lp.coeFn_zero ℂ 2 (volume : Measure (ι → ℝ))] with t h2 h3 h4
    rw [h4]
    rw [hx, sub_zero] at h2
    by_contra h5
    exact h3 (mul_right_cancel₀ h5 h2)
  · refine hψ (eq_zero_of_norm_shift hx ?_)
    filter_upwards [h1] with t h2
    have h3 := congrArg norm h2
    rwa [norm_mul, norm_mul, norm_displacementFactor, hc, one_mul, one_mul] at h3

/-- **The ideal GKP code has no normalizable state**: a wave function fixed up to phases by the
displacements of a lattice, or of any set with a nonzero vector, is zero
(arXiv:quant-ph/0008040v3, §IV). -/
theorem eq_zero_of_forall_displace_eq_smul [DecidableEq ι] [Nonempty ι] (C : Code ι)
    {χ : Symp ι ℝ → ℂ} {ψ : WaveFunction ι} (h : ∀ v ∈ C.carrier, displace v ψ = χ v • ψ) :
    ψ = 0 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  have hne : (C.gen (Sum.inl i) : Symp ι ℝ) ≠ 0 := fun h0 =>
    C.det_ne_zero (Matrix.det_eq_zero_of_row_eq_zero (Sum.inl i) fun j => congrFun h0 j)
  exact eq_zero_of_displace_eq_smul hne (h _ (Submodule.subset_span ⟨Sum.inl i, rfl⟩))

end GKP
