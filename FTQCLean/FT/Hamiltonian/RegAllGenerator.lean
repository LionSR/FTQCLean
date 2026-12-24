/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.CellLocal
import FTQCLean.FT.Hamiltonian.RegularityTimeOrdered
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Isometric
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Range
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-!
# Continuous generators with the evolution of an integrable one

Definition 15.2 (p. 308) lets every term of the Hamiltonian vary in time and states no regularity.
A term of the system Hamiltonian that is only integrable during its time step is approximated in
`L¹` by terms continuous during the step **with exactly the same evolution over the step**: the
averages of the term over short windows are continuous and converge in `L¹`, their evolutions
converge to that of the term, and the remaining unitary factor, close to the identity, is the
evolution of a small continuous self-adjoint generator, which is absorbed by a conjugation.

## Main statements

* `NonMarkovianModel.dysonExp_mem_unitary_of_nonneg`: the evolution of an integrable self-adjoint
  generator is unitary at every time.
* `NonMarkovianModel.dysonExp_add_conj`: the evolution of `h + P G P⋆`, `P` the evolution of `h`.
* `NonMarkovianModel.exists_generator_of_norm_sub_one_le`: a unitary near the identity is the
  evolution of a small continuous self-adjoint generator.
* `QHam.integrableOn_cellMat`: the operator of a matrix with integrable entries is integrable.
* `QHam.exists_continuous_generator_tendsto`: the approximation of an integrable term of the
  system Hamiltonian by continuous terms with the same evolution.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), the proof of Lemma 15.6 (p. 309, eq. (15.43) and the
remark on terms that do not vary smoothly).
-/

open MeasureTheory Set Filter Topology

open scoped Matrix

namespace NonMarkovianModel

section ProductRule

/-- A function whose increments are bounded by a combination of the increments of two absolutely
continuous functions is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_of_dist_le {X Y₁ Y₂ : Type*} [PseudoMetricSpace X]
    [PseudoMetricSpace Y₁] [PseudoMetricSpace Y₂] {f : ℝ → X} {g₁ : ℝ → Y₁} {g₂ : ℝ → Y₂}
    {a b C₁ C₂ : ℝ} (h₁ : AbsolutelyContinuousOnInterval g₁ a b)
    (h₂ : AbsolutelyContinuousOnInterval g₂ a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b,
      dist (f x) (f y) ≤ C₁ * dist (g₁ x) (g₁ y) + C₂ * dist (g₂ x) (g₂ y)) :
    AbsolutelyContinuousOnInterval f a b := by
  unfold AbsolutelyContinuousOnInterval at *
  have hlim := (h₁.const_mul C₁).add (h₂.const_mul C₂)
  rw [mul_zero, mul_zero, add_zero] at hlim
  refine squeeze_zero' (.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) ?_ hlim
  rw [eventually_inf_principal]
  filter_upwards with E hE
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i hi => h _ (hE.1 i hi).1 _ (hE.1 i hi).2

/-- A constant plus the primitive of an integrable function is absolutely continuous. -/
theorem absolutelyContinuousOnInterval_add_integral {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (e : E) {p : ℝ → E} {a b c : ℝ} (hp : IntervalIntegrable p volume a b)
    (hc : c ∈ uIcc a b) :
    AbsolutelyContinuousOnInterval (fun x => e + ∫ s in c..x, p s) a b := by
  have hφ := hp.norm.absolutelyContinuousOnInterval_intervalIntegral hc
  refine absolutelyContinuousOnInterval_of_dist_le (C₁ := 1) (C₂ := 0) hφ hφ fun x hx y hy => ?_
  have hcx : IntervalIntegrable p volume c x := hp.mono_set (uIcc_subset_uIcc hc hx)
  have hcy : IntervalIntegrable p volume c y := hp.mono_set (uIcc_subset_uIcc hc hy)
  rw [dist_add_left, dist_eq_norm, Real.dist_eq,
    intervalIntegral.integral_interval_sub_left hcx hcy,
    intervalIntegral.integral_interval_sub_left hcx.norm hcy.norm, one_mul, zero_mul, add_zero]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

/-- The product of two absolutely continuous functions with values in a normed ring is absolutely
continuous. -/
theorem absolutelyContinuousOnInterval_mul {R : Type*} [NormedRing R] {f g : ℝ → R} {a b : ℝ}
    (hf : AbsolutelyContinuousOnInterval f a b) (hg : AbsolutelyContinuousOnInterval g a b) :
    AbsolutelyContinuousOnInterval (fun x => f x * g x) a b := by
  obtain ⟨C, hC⟩ := hf.exists_bound
  obtain ⟨D, hD⟩ := hg.exists_bound
  refine absolutelyContinuousOnInterval_of_dist_le (C₁ := D) (C₂ := C) hf hg fun x hx y hy => ?_
  rw [dist_eq_norm, dist_eq_norm, dist_eq_norm,
    show f x * g x - f y * g y = (f x - f y) * g x + f y * (g x - g y) by
      rw [sub_mul, mul_sub]; abel]
  calc ‖(f x - f y) * g x + f y * (g x - g y)‖ ≤ ‖f x - f y‖ * ‖g x‖ + ‖f y‖ * ‖g x - g y‖ :=
        (norm_add_le _ _).trans (add_le_add (norm_mul_le _ _) (norm_mul_le _ _))
    _ ≤ D * ‖f x - f y‖ + C * ‖g x - g y‖ := by
        rw [mul_comm D]
        exact add_le_add (mul_le_mul_of_nonneg_left (hD x hx) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (hC y hy) (norm_nonneg _))

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]

/-- **The product rule for primitives of integrable functions**: with `P = a + ∫₀ p` and
`Q = b + ∫₀ q`, `P(t) Q(t) = a b + ∫₀ᵗ (p Q + P q)`. -/
theorem add_integral_mul_add_integral {p q : ℝ → A} {T : ℝ}
    (hp : IntervalIntegrable p volume 0 T) (hq : IntervalIntegrable q volume 0 T) (a b : A)
    {t : ℝ} (ht : t ∈ uIcc 0 T) :
    (a + ∫ s in (0 : ℝ)..t, p s) * (b + ∫ s in (0 : ℝ)..t, q s) =
      a * b + ∫ s in (0 : ℝ)..t,
        (p s * (b + ∫ r in (0 : ℝ)..s, q r) + (a + ∫ r in (0 : ℝ)..s, p r) * q s) := by
  set P : ℝ → A := fun x => a + ∫ s in (0 : ℝ)..x, p s with hP
  set Q : ℝ → A := fun x => b + ∫ s in (0 : ℝ)..x, q s with hQ
  have hPc : AbsolutelyContinuousOnInterval P 0 T :=
    absolutelyContinuousOnInterval_add_integral a hp left_mem_uIcc
  have hQc : AbsolutelyContinuousOnInterval Q 0 T :=
    absolutelyContinuousOnInterval_add_integral b hq left_mem_uIcc
  set r : ℝ → A := fun s => p s * Q s + P s * q s with hr_def
  have hr : IntervalIntegrable r volume 0 T :=
    (hp.mul_continuousOn hQc.continuousOn).add (hq.continuousOn_mul hPc.continuousOn)
  have hF : AbsolutelyContinuousOnInterval (fun x => P x * Q x - (0 + ∫ s in (0 : ℝ)..x, r s))
      0 T :=
    (absolutelyContinuousOnInterval_mul hPc hQc).sub
      (absolutelyContinuousOnInterval_add_integral 0 hr left_mem_uIcc)
  have hd : ∀ᵐ x, x ∈ uIcc 0 T →
      HasDerivAt (fun x => P x * Q x - (0 + ∫ s in (0 : ℝ)..x, r s)) 0 x := by
    filter_upwards [hp.ae_hasDerivAt_integral, hq.ae_hasDerivAt_integral,
      hr.ae_hasDerivAt_integral] with x hpx hqx hrx hx
    have h := (((hpx hx 0 left_mem_uIcc).const_add a).mul
      ((hqx hx 0 left_mem_uIcc).const_add b)).sub ((hrx hx 0 left_mem_uIcc).const_add 0)
    convert h using 1
    exact (sub_self _).symm
  obtain ⟨K, hK⟩ := hF.const_of_ae_hasDerivAt_zero hd
  have h0 := hK 0 left_mem_uIcc
  have h1 := hK t ht
  simp only [intervalIntegral.integral_same, add_zero, zero_add, sub_zero, P, Q] at h0 h1
  rw [← h0] at h1
  exact sub_eq_iff_eq_add.1 h1

end ProductRule

variable {A : Type*} [CStarAlgebra A]

/-- **An integrable self-adjoint generator gives a unitary evolution** at every time `T ≥ 0`. -/
theorem dysonExp_mem_unitary_of_nonneg {X : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hX : IntervalIntegrable X volume 0 T) (hsa : ∀ s ∈ Ico (0 : ℝ) T, IsSelfAdjoint (X s)) :
    dysonExp X T ∈ unitary A := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · rw [Subsingleton.elim (dysonExp X T) 1]
    exact (unitary A).one_mem
  set D : ℕ := ⌈T⌉₊
  have hTD : 0 ≤ (D : ℝ) - T := sub_nonneg.2 (Nat.le_ceil T)
  set Y := (Ico (0 : ℝ) T).indicator X
  have hYi : Integrable Y := (integrable_indicator_iff measurableSet_Ico).2
    ((intervalIntegrable_iff_integrableOn_Ico_of_le hT).1 hX)
  have hYD : IntervalIntegrable Y volume 0 (T + (D - T)) := hYi.intervalIntegrable
  have hshift := dysonExp_add_time hT hTD hYD
  rw [add_sub_cancel, dysonExp_congr_Ico hTD (G := fun _ => 0) fun u hu =>
    indicator_of_notMem (fun h => by linarith [h.2, hu.1]) X, dysonExp_const _ hTD] at hshift
  have hXY : dysonExp X T = dysonExp Y T :=
    dysonExp_congr_Ico hT fun s hs => (indicator_of_mem hs X).symm
  have h1 : stepExp (0 : A) ((D : ℝ) - T) = 1 := by simp [stepExp]
  rw [h1, one_mul] at hshift
  rw [hXY, ← hshift]
  refine dysonExp_mem_unitary D hYi.intervalIntegrable fun s _ => ?_
  by_cases h : s ∈ Ico 0 T
  · simpa only [Y, indicator_of_mem h] using hsa s h
  · simpa only [Y, indicator_of_notMem h] using IsSelfAdjoint.zero A

/-- **The evolution of a generator conjugated by another evolution**: if `P t` is the evolution
of the self-adjoint generator `h`, the generator `h + P G P⋆` has the evolution `P · U_G`. -/
theorem dysonExp_add_conj {h G : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hh : IntervalIntegrable h volume 0 T) (hsa : ∀ s ∈ Ico (0 : ℝ) T, IsSelfAdjoint (h s))
    (hG : IntervalIntegrable G volume 0 T) :
    dysonExp (fun s => h s + dysonExp h s * G s * star (dysonExp h s)) T =
      dysonExp h T * dysonExp G T := by
  rcases subsingleton_or_nontrivial A with hA | hA
  · exact Subsingleton.elim _ _
  have hIcc : uIcc 0 T = Icc 0 T := uIcc_of_le hT
  have hPc : ContinuousOn (dysonExp h) (uIcc 0 T) := hIcc ▸ continuousOn_dysonExp hh
  have hQc : ContinuousOn (dysonExp G) (uIcc 0 T) := hIcc ▸ continuousOn_dysonExp hG
  have hK : IntervalIntegrable (fun s => h s + dysonExp h s * G s * star (dysonExp h s))
      volume 0 T :=
    hh.add ((hG.continuousOn_mul hPc).mul_continuousOn (continuous_star.comp_continuousOn hPc))
  have hsub : ∀ {t}, t ∈ Icc 0 T → uIcc 0 t ⊆ uIcc 0 T := fun ht =>
    uIcc_subset_uIcc left_mem_uIcc (Icc_subset_uIcc ht)
  have hp : IntervalIntegrable (fun s => (-Complex.I) • (h s * dysonExp h s)) volume 0 T :=
    (hh.mul_continuousOn hPc).smul (-Complex.I)
  have hq : IntervalIntegrable (fun s => (-Complex.I) • (G s * dysonExp G s)) volume 0 T :=
    (hG.mul_continuousOn hQc).smul (-Complex.I)
  have key := eq_dysonExp_mul_of_integral_eq hK (U := fun t => dysonExp h t * dysonExp G t)
    (c := 1) (hIcc ▸ hPc.mul hQc) (fun t ht => ?_) ⟨hT, le_rfl⟩
  · rw [mul_one] at key
    exact key.symm
  have hprod := add_integral_mul_add_integral hp hq 1 1 (hsub ht right_mem_uIcc)
  rw [← dysonExp_eq_one_add_integral hh ht, ← dysonExp_eq_one_add_integral hG ht,
    one_mul] at hprod
  rw [hprod]
  congr 1
  refine intervalIntegral.integral_congr fun s hs => ?_
  have hsT : s ∈ Icc 0 T := by
    rw [← hIcc]
    exact hsub ht hs
  have hu : star (dysonExp h s) * dysonExp h s = 1 :=
    Unitary.star_mul_self_of_mem (dysonExp_mem_unitary_of_nonneg hsT.1
      (hh.mono_set (hsub hsT)) fun u hu => hsa u ⟨hu.1, hu.2.trans_le hsT.2⟩)
  rw [← dysonExp_eq_one_add_integral hh hsT, ← dysonExp_eq_one_add_integral hG hsT, add_mul,
    smul_add, smul_mul_assoc, mul_smul_comm, mul_assoc, mul_assoc (dysonExp h s * G s),
    ← mul_assoc (star _), hu, one_mul, mul_assoc]

/-- **A unitary near the identity is the evolution of a small continuous self-adjoint
generator** with values in every closed `*`-subalgebra that contains the unitary: the constant
generator `-arg C`, defined by the continuous functional calculus, of norm at most
`3 / 2 ‖C - 1‖`. -/
theorem exists_generator_of_norm_sub_one_le {S : StarSubalgebra ℂ A} (hS : IsClosed (S : Set A))
    {C : A} (hC : C ∈ unitary A) (hCS : C ∈ S) (hC1 : ‖C - 1‖ ≤ 1 / 2) :
    ∃ h : ℝ → A, Continuous h ∧ (∀ s, IsSelfAdjoint (h s)) ∧ (∀ s, h s ∈ S) ∧
      (∀ s, ‖h s‖ ≤ 4 * ‖C - 1‖) ∧ dysonExp h 1 = C := by
  have hN : IsStarNormal C := isStarNormal_of_mem_unitary hC
  have hspec : ∀ z ∈ spectrum ℂ C, ‖z‖ = 1 ∧ ‖z - 1‖ ≤ ‖C - 1‖ := by
    intro z hz
    refine ⟨spectrum.norm_eq_one_of_unitary hC hz, spectrum.norm_le_norm_of_mem ?_⟩
    have hC' : C - 1 = C - algebraMap ℂ A 1 := by rw [map_one]
    rw [hC', ← spectrum.sub_singleton_eq]
    exact Set.sub_mem_sub hz rfl
  have hlog : ∀ z ∈ spectrum ℂ C, Complex.log z = Complex.arg z * Complex.I := by
    intro z hz
    rw [Complex.log, (hspec z hz).1, Real.log_one, Complex.ofReal_zero, zero_add]
  have hslit : ∀ z ∈ spectrum ℂ C, z ∈ Complex.slitPlane := by
    intro z hz
    refine Or.inl ?_
    have h1 := (hspec z hz).2
    have h2 : |(z - 1).re| ≤ ‖z - 1‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.one_re] at h2
    linarith [(abs_le.1 h2).1]
  set f : ℂ → ℂ := fun z => -(Complex.arg z : ℂ)
  have hf : ContinuousOn f (spectrum ℂ C) := fun z hz =>
    (Complex.continuous_ofReal.continuousAt.comp
      (Complex.continuousAt_arg (hslit z hz))).neg.continuousWithinAt
  refine ⟨fun _ => cfc f C, continuous_const, fun _ => ?_, fun _ => cfc_mem (hs := hS) f hCS,
    fun _ => ?_, ?_⟩
  · rw [IsSelfAdjoint, ← cfc_star]
    simp [f]
  · refine norm_cfc_le (by positivity) fun z hz => ?_
    have h := Complex.norm_log_one_add_half_le_self ((hspec z hz).2.trans hC1)
    rw [add_sub_cancel, hlog z hz, norm_mul, Complex.norm_I, mul_one] at h
    simp only [f, norm_neg]
    nlinarith [(hspec z hz).2, norm_nonneg (C - 1)]
  · rw [dysonExp_const _ zero_le_one, stepExp, ← cfc_const_mul _ f C hf,
      ← CFC.complex_exp_eq_normedSpace_exp, ← cfc_comp' Complex.exp _ C]
    conv_rhs => rw [← cfc_id' ℂ C]
    refine cfc_congr fun z hz => ?_
    have := Complex.norm_mul_exp_arg_mul_I z
    rw [(hspec z hz).1, Complex.ofReal_one, one_mul] at this
    refine Eq.trans ?_ this
    simp only [f]
    congr 1
    push_cast
    ring

end NonMarkovianModel

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [CompleteSpace H] in
/-- The operator of a matrix is the combination of the operators of the matrix units, with the
entries of the matrix as coefficients. -/
theorem cellMat_eq_sum_single (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l k = ∑ c, ∑ c', k c c' • cellMat (H := H) l (Matrix.single c c' 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single k]
  simp only [cellMat_sum, ← cellMat_smul, Matrix.smul_single, smul_eq_mul, mul_one]

/-- **The operator of a matrix with integrable entries is integrable.** -/
theorem integrableOn_cellMat (l : L) {k : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    {s : Set ℝ} (hk : ∀ a b, IntegrableOn (fun t => k t a b) s) :
    IntegrableOn (fun t => (cellMat l (k t) : CoherentTower.Op (Cfg L Q) H)) s := by
  have h : (fun t => (cellMat l (k t) : CoherentTower.Op (Cfg L Q) H)) =
      fun t => ∑ c, ∑ c', k t c c' • cellMat (H := H) l (Matrix.single c c' 1) :=
    funext fun t => cellMat_eq_sum_single l (k t)
  rw [h]
  exact integrable_finsetSum _ fun c _ => integrable_finsetSum _ fun c' _ =>
    (hk c c').smul_const _

omit [Fintype L] [DecidableEq L] in
/-- The blocks of a product: `(k k')_{b b'} = ∑_{b''} k_{b b''} k'_{b'' b'}`. -/
theorem cellBlock_mul (k k' : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) (b b' : Bool) :
    cellBlock (k * k') b b' = ∑ b'', cellBlock k b b'' * cellBlock k' b'' b' := by
  ext u v
  simp [cellBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.sum_apply]

omit [Fintype L] [DecidableEq L] [DecidableEq Q] in
/-- The blocks of the identity: the identity on the diagonal, `0` off it. -/
theorem cellBlock_one (b b' : Bool) :
    cellBlock (1 : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) b b' =
      if b = b' then 1 else 0 := by
  ext u v
  by_cases h : b = b' <;> by_cases h' : u = v <;> simp [cellBlock, Matrix.one_apply, h, h']

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- The blocks of the conjugate transpose. -/
theorem cellBlock_conjTranspose (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ)
    (b b' : Bool) : cellBlock kᴴ b b' = (cellBlock k b' b)ᴴ := by
  ext u v
  simp [cellBlock]

omit [Fintype L] [DecidableEq L] in
/-- **The matrices on a cell and the qubits whose blocks act on the qubits of `S` only** form a
`*`-subalgebra. -/
def localCellMat (S : Finset Q) :
    StarSubalgebra ℂ (Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) where
  carrier := {k | ∀ b b', IsLocalMat S (cellBlock k b b')}
  mul_mem' {k k'} hk hk' b b' := by
    rw [cellBlock_mul]
    exact isLocalMat_sum _ fun b'' _ => (hk b b'').mul (hk' b'' b')
  add_mem' {k k'} hk hk' b b' := (hk b b').add (hk' b b')
  algebraMap_mem' c b b' := by
    rw [Algebra.algebraMap_eq_smul_one]
    have h : cellBlock (c • (1 : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ)) b b' =
        c • cellBlock 1 b b' := by
      ext u v
      simp [cellBlock]
    rw [h, cellBlock_one]
    split_ifs
    · exact (isLocalMat_one S).smul c
    · exact (isLocalMat_zero S).smul c
  star_mem' {k} hk b b' := by
    rw [Matrix.star_eq_conjTranspose, cellBlock_conjTranspose]
    exact (hk b' b).conjTranspose

omit [Fintype L] [DecidableEq L] in
/-- Membership in the local matrices: every block acts on the qubits of `S` only. -/
theorem mem_localCellMat {S : Finset Q} {k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} :
    k ∈ localCellMat S ↔ ∀ b b', IsLocalMat S (cellBlock k b b') := Iff.rfl

/-- The operator of the conjugate transpose is the adjoint. -/
theorem cellMat_conjTranspose (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l kᴴ = star (cellMat l k) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ Φ
  simp only [PiLp.inner_apply, cellMat_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply, Matrix.conjTranspose_apply, star_star]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp
    (Function.Involutive.toPerm (cellSwap l) (cellSwap_involutive l))
    (fun x : Cfg L Q × (Bool × (Q → F2)) =>
      k (x.1.1 l, x.1.2) x.2 * inner ℂ (Ψ x.1) (Φ (Function.update x.1.1 l x.2.1, x.2.2))))
  refine Fintype.sum_congr _ _ fun x => ?_
  simp [cellSwap]

/-- The operator of a matrix on the cell `l` and the qubits, as a `*`-homomorphism of algebras. -/
noncomputable def cellMatHom (l : L) :
    Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ →⋆ₐ[ℂ] CoherentTower.Op (Cfg L Q) H where
  toFun := cellMat l
  map_one' := cellMat_one l
  map_mul' := cellMat_mul l
  map_zero' := cellMat_zero l
  map_add' := cellMat_add l
  commutes' c := by
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, cellMat_smul, cellMat_one]
  map_star' k := cellMat_conjTranspose l k

/-- **The operators of the matrices on the cell `l` whose blocks act on the qubits of `S` only**:
a `*`-subalgebra of the operators. -/
noncomputable def localCellOps (l : L) (S : Finset Q) :
    StarSubalgebra ℂ (CoherentTower.Op (Cfg L Q) H) :=
  (localCellMat S).map (cellMatHom l)

/-- Membership in the local operators: the operator of a local matrix. -/
theorem mem_localCellOps {l : L} {S : Finset Q} {O : CoherentTower.Op (Cfg L Q) H} :
    O ∈ localCellOps (H := H) l S ↔ ∃ k ∈ localCellMat S, cellMat l k = O :=
  StarSubalgebra.mem_map

/-- The operators of the local matrices form a closed set: a finite-dimensional subspace. -/
theorem isClosed_localCellOps (l : L) (S : Finset Q) :
    IsClosed (localCellOps (H := H) l S : Set (CoherentTower.Op (Cfg L Q) H)) := by
  have h : (localCellOps (H := H) l S : Set (CoherentTower.Op (Cfg L Q) H)) =
      ((localCellMat S).toSubalgebra.toSubmodule.map
        (cellMatHom (H := H) l).toLinearMap : Set (CoherentTower.Op (Cfg L Q) H)) := by
    ext O
    simp [mem_localCellOps, cellMatHom]
  rw [h]
  exact Submodule.isClosed_of_finiteDimensional _

omit [CompleteSpace H] in
/-- The norm of the operator of a matrix is at most the sum of the norms of its entries times
the norms of the operators of the matrix units. -/
theorem norm_cellMat_le_sum (l : L) (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    ‖cellMat (H := H) l k‖ ≤
      ∑ c, ∑ c', ‖k c c'‖ * ‖cellMat (H := H) l (Matrix.single c c' 1)‖ := by
  rw [cellMat_eq_sum_single l k]
  refine (norm_sum_le Finset.univ
    (fun c => ∑ c', k c c' • cellMat (H := H) l (Matrix.single c c' 1))).trans ?_
  refine Finset.sum_le_sum fun c _ => (norm_sum_le Finset.univ
    (fun c' => k c c' • cellMat (H := H) l (Matrix.single c c' 1))).trans ?_
  exact Finset.sum_le_sum fun c' _ => ContinuousLinearMap.opNorm_smul_le _ _

omit [CompleteSpace H] in
/-- **A continuous left inverse of the operator of a matrix** on a cell and the qubits, for a
nontrivial bath: the matrix is read off the entries of the operator against a unit vector of the
bath. -/
theorem exists_continuous_leftInverse_cellMat [Nontrivial H] (l : L) :
    ∃ R : CoherentTower.Op (Cfg L Q) H → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ,
      Continuous R ∧ ∀ k, R (cellMat l k) = k := by
  obtain ⟨v, hv⟩ := exists_norm_eq H zero_le_one
  let p : Bool × (Q → F2) → Cfg L Q := fun c => (Function.update (fun _ => false) l c.1, c.2)
  refine ⟨fun O => Matrix.of fun c c' => inner ℂ v (ent O (p c) (p c') v), ?_, fun k => ?_⟩
  · exact continuous_pi fun c => continuous_pi fun c' => continuous_const.inner
      ((continuous_ent (p c) (p c')).clm_apply continuous_const)
  · ext c c'
    simp [ent_cellMat, p, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]

/-- **An integrable term of the system Hamiltonian is a limit in `L¹` of continuous terms with
the same evolution.** Let `k s` be Hermitian matrices on the cell `l` and the qubits, acting on
the qubits of `S` only, with entries integrable on `[0, 1]`. There are Hermitian matrices
`kn n s`, continuous in `s` on `[0, 1]`, acting on the qubits of `S` only, whose evolution over
the step is that of `k`, with `∫₀¹ ‖kn n s - k s‖ ds → 0` (norms of the operators). -/
theorem exists_continuous_generator_tendsto (l : L) (S : Finset Q)
    {k : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hk : ∀ s, (k s).IsHermitian)
    (hint : ∀ a b, IntegrableOn (fun s => k s a b) (Icc 0 1))
    (hloc : ∀ s b b', IsLocalMat S (cellBlock (k s) b b')) :
    ∃ kn : ℕ → ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ,
      (∀ n s, (kn n s).IsHermitian) ∧ (∀ n, ContinuousOn (kn n) (Icc 0 1)) ∧
      (∀ n s b b', IsLocalMat S (cellBlock (kn n s) b b')) ∧
      (∀ n, timeOrderedExp (fun s => (cellMat l (kn n s) : CoherentTower.Op (Cfg L Q) H)) 1 =
        dysonExp (fun s => (cellMat l (k s) : CoherentTower.Op (Cfg L Q) H)) 1) ∧
      Tendsto (fun n => ∫ s in (0 : ℝ)..1,
        ‖(cellMat l (kn n s) : CoherentTower.Op (Cfg L Q) H) - cellMat l (k s)‖) atTop (𝓝 0) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hsub : ∀ O O' : CoherentTower.Op (Cfg L Q) H, O = O' := fun O O' =>
      ContinuousLinearMap.ext fun Ψ => PiLp.ext fun p => Subsingleton.elim _ _
    refine ⟨fun _ _ => 0, fun _ _ => Matrix.isHermitian_zero, fun _ => continuousOn_const,
      fun _ _ b b' => ?_, fun _ => hsub _ _, ?_⟩
    · have h0 : cellBlock (0 : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) b b' = 0 := by
        ext u v
        rfl
      rw [h0]
      exact isLocalMat_zero S
    · simp [hsub _ 0]
  classical
  let K : Submodule ℝ (Bool × (Q → F2) → Bool × (Q → F2) → ℂ) :=
    (selfAdjoint.submodule ℝ _ ⊓ (localCellMat S).toSubalgebra.toSubmodule.restrictScalars ℝ).comap
      (Matrix.ofLinearEquiv ℝ).toLinearMap
  have hKc : IsClosed (K : Set (Bool × (Q → F2) → Bool × (Q → F2) → ℂ)) :=
    Submodule.isClosed_of_finiteDimensional K
  let kE : ℝ → Bool × (Q → F2) → Bool × (Q → F2) → ℂ := fun s => Matrix.of.symm (k s)
  have hkK : ∀ s, kE s ∈ K := fun s => ⟨hk s, hloc s⟩
  set G : ℝ → Bool × (Q → F2) → Bool × (Q → F2) → ℂ := (Icc (0 : ℝ) 1).indicator kE with hG
  have hGi : Integrable G := by
    rw [hG, integrable_indicator_iff measurableSet_Icc]
    exact integrable_pi_iff.2 fun a => integrable_pi_iff.2 fun b => hint a b
  have hGK : ∀ s, G s ∈ K := fun s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [hG, indicator_of_mem hs]
      exact hkK s
    · rw [hG, indicator_of_notMem hs]
      exact K.zero_mem
  let kw : ℕ → ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ := fun n t =>
    Matrix.of (windowAverage G n t)
  have hkwc : ∀ n, Continuous (kw n) := fun n => continuous_matrix fun i j =>
    (continuous_apply j).comp ((continuous_apply i).comp (continuous_windowAverage hGi n))
  have hkwK : ∀ n t, (kw n t).IsHermitian ∧ kw n t ∈ localCellMat S := fun n t =>
    K.smul_mem _ (intervalIntegral_mem hKc hGK _ _)
  -- the operators
  set S' := localCellOps (H := H) l S
  have hS'c : IsClosed (S' : Set (CoherentTower.Op (Cfg L Q) H)) := isClosed_localCellOps l S
  have hmemS' : ∀ m, m ∈ localCellMat S → cellMat (H := H) l m ∈ S' :=
    fun m hm => mem_localCellOps.2 ⟨m, hm, rfl⟩
  set X : ℝ → CoherentTower.Op (Cfg L Q) H := fun s => cellMat l (k s)
  set Xn : ℕ → ℝ → CoherentTower.Op (Cfg L Q) H := fun n s => cellMat l (kw n s)
  have hXi : IntervalIntegrable X volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2 (integrableOn_cellMat l hint)
  have hXnc : ∀ n, Continuous (Xn n) := fun n => (continuous_cellMat l).comp (hkwc n)
  have hXni : ∀ n a b, IntervalIntegrable (Xn n) volume a b :=
    fun n a b => (hXnc n).intervalIntegrable a b
  have hXsa : ∀ s, IsSelfAdjoint (X s) := fun s => isSelfAdjoint_cellMat l (hk s)
  have hXnsa : ∀ n s, IsSelfAdjoint (Xn n s) := fun n s => isSelfAdjoint_cellMat l (hkwK n s).1
  -- convergence in `L¹` of the window averages
  set c : ℝ := ∑ a, ∑ b, ‖cellMat (H := H) (Q := Q) l (Matrix.single a b 1)‖ with hcdef
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => norm_nonneg _
  have hcb : ∀ f : Bool × (Q → F2) → Bool × (Q → F2) → ℂ,
      ‖cellMat (H := H) l (Matrix.of f)‖ ≤ c * ‖f‖ := fun f => by
    refine (norm_cellMat_le_sum l _).trans ?_
    rw [hcdef, Finset.sum_mul]
    refine Finset.sum_le_sum fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm (f a) b).trans (norm_le_pi_norm f a))
      (norm_nonneg _)
  have hXeq : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1,
      Xn n s - X s = cellMat l (Matrix.of (windowAverage G n s - G s)) := fun n s hs => by
    have hGs : G s = kE s := by rw [hG, indicator_of_mem hs]
    rw [← Matrix.of_sub_of, hGs]
    exact (map_sub (cellMatHom (H := H) l) _ _).symm
  have hL1 : Tendsto (fun n => ∫ s in (0 : ℝ)..1, ‖Xn n s - X s‖) atTop (𝓝 0) := by
    have hbound : ∀ n, ∫ s in (0 : ℝ)..1, ‖Xn n s - X s‖ ≤
        c * ∫ t, ‖windowAverage G n t - G t‖ := fun n => by
      have hi : Integrable fun t => ‖windowAverage G n t - G t‖ :=
        ((integrable_windowAverage hGi n).sub hGi).norm
      calc ∫ s in (0 : ℝ)..1, ‖Xn n s - X s‖
          ≤ ∫ s in (0 : ℝ)..1, c * ‖windowAverage G n s - G s‖ := by
            refine intervalIntegral.integral_mono_on zero_le_one ((hXni n 0 1).sub hXi).norm
              (hi.const_mul c).intervalIntegrable fun s hs => ?_
            rw [hXeq n s hs]
            exact hcb _
        _ = c * ∫ s in Icc (0 : ℝ) 1, ‖windowAverage G n s - G s‖ := by
            rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_of_le zero_le_one,
              integral_Icc_eq_integral_Ioc]
        _ ≤ c * ∫ t, ‖windowAverage G n t - G t‖ :=
            mul_le_mul_of_nonneg_left (setIntegral_le_integral hi
              (Eventually.of_forall fun _ => norm_nonneg _)) hc0
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => norm_nonneg _) hbound ?_
    simpa using (tendsto_integral_norm_windowAverage_sub hGi).const_mul c
  -- the remaining unitary factor tends to the identity
  have hU : dysonExp X 1 ∈ unitary (CoherentTower.Op (Cfg L Q) H) :=
    dysonExp_mem_unitary_of_nonneg zero_le_one hXi fun s _ => hXsa s
  have hUn : ∀ n, ∀ t, 0 ≤ t → dysonExp (Xn n) t ∈ unitary (CoherentTower.Op (Cfg L Q) H) :=
    fun n t ht => dysonExp_mem_unitary_of_nonneg ht (hXni n 0 t) fun s _ => hXnsa n s
  have hUS : dysonExp X 1 ∈ S' :=
    dysonExp_mem (S := S'.toSubalgebra) hS'c zero_le_one hXi fun s _ => hmemS' _ (hloc s)
  have hUnS : ∀ n, ∀ t, 0 ≤ t → dysonExp (Xn n) t ∈ S' := fun n t ht =>
    dysonExp_mem (S := S'.toSubalgebra) hS'c ht (hXni n 0 t) fun s _ => hmemS' _ (hkwK n s).2
  set C : ℕ → CoherentTower.Op (Cfg L Q) H := fun n => star (dysonExp (Xn n) 1) * dysonExp X 1
  have hCn : Tendsto (fun n => ‖C n - 1‖) atTop (𝓝 0) := by
    refine (tendsto_iff_norm_sub_tendsto_zero.1 (tendsto_dysonExp_of_tendsto_integral_norm_sub
      zero_le_one (Eventually.of_forall fun n => hXni n 0 1) hXi hL1)).congr fun n => ?_
    have hu := hUn n 1 zero_le_one
    change _ = ‖star (dysonExp (Xn n) 1) * dysonExp X 1 - 1‖
    rw [norm_sub_rev, ← CStarRing.norm_mem_unitary_mul _ (Unitary.star_mem hu), mul_sub,
      Unitary.star_mul_self_of_mem hu]
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.1
    (hCn.eventually (eventually_le_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  have hCU : ∀ n, C n ∈ unitary (CoherentTower.Op (Cfg L Q) H) := fun n =>
    mul_mem (Unitary.star_mem (hUn n 1 zero_le_one)) hU
  have hCS : ∀ n, C n ∈ S' := fun n => mul_mem (star_mem (hUnS n 1 zero_le_one)) hUS
  choose g hgc hgsa hgS hgn hgU using fun n => exists_generator_of_norm_sub_one_le hS'c
    (hCU (n + N₀)) (hCS (n + N₀)) (hN₀ (n + N₀) (Nat.le_add_left _ _))
  -- back to matrices
  obtain ⟨R, hRc, hR⟩ := exists_continuous_leftInverse_cellMat (H := H) (Q := Q) l
  have hpull : ∀ O ∈ S', IsSelfAdjoint O →
      (R O).IsHermitian ∧ R O ∈ localCellMat S ∧ cellMat (H := H) l (R O) = O := by
    intro O hO hsa
    obtain ⟨m, hm, rfl⟩ := mem_localCellOps.1 hO
    have hRm : R (cellMat l m) = m := hR m
    have h1 : cellMat (H := H) l mᴴ = cellMat l m := (cellMat_conjTranspose l m).trans hsa
    have h2 := congrArg R h1
    rw [hR, hR] at h2
    rw [hRm]
    exact ⟨h2, hm, rfl⟩
  -- the correction, conjugated by the evolution of the window average
  have hcs : ContinuousStar (CoherentTower.Op (Cfg L Q) H) := by
    let _ : CStarAlgebra (CoherentTower.Op (Cfg L Q) H) := inferInstance
    exact inferInstance
  set P : ℕ → ℝ → CoherentTower.Op (Cfg L Q) H := fun n => dysonExp (Xn (n + N₀))
  set F : ℕ → ℝ → CoherentTower.Op (Cfg L Q) H := fun n s => P n s * g n s * star (P n s)
  have hFp : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, (R (F n s)).IsHermitian ∧ R (F n s) ∈ localCellMat S ∧
      cellMat (H := H) l (R (F n s)) = F n s := fun n s hs =>
    hpull _ (mul_mem (mul_mem (hUnS _ s hs.1) (hgS n s)) (star_mem (hUnS _ s hs.1)))
      ((hgsa n s).conjugate (P n s))
  have hFn : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, ‖F n s‖ = ‖g n s‖ := fun n s hs => by
    have hu := hUn (n + N₀) s hs.1
    exact (CStarRing.norm_mul_mem_unitary _ (Unitary.star_mem hu)).trans
      (CStarRing.norm_mem_unitary_mul _ hu)
  have hFc : ∀ n, ContinuousOn (F n) (Icc 0 1) := fun n => by
    have hPc : ContinuousOn (P n) (Icc 0 1) := continuousOn_dysonExp (hXni _ 0 1)
    exact (hPc.mul (hgc n).continuousOn).mul hPc.star
  set Z : ℕ → ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ :=
    fun n => (Icc (0 : ℝ) 1).indicator fun s => R (F n s)
  have hZin : ∀ n, ∀ s ∈ Icc (0 : ℝ) 1, Z n s = R (F n s) := fun n s hs => indicator_of_mem hs _
  have hZ : ∀ n s, (Z n s).IsHermitian ∧ Z n s ∈ localCellMat S := fun n s => by
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · rw [hZin n s hs]
      exact ⟨(hFp n s hs).1, (hFp n s hs).2.1⟩
    · have h0 : Z n s = 0 := indicator_of_notMem hs _
      rw [h0]
      exact ⟨Matrix.isHermitian_zero, (localCellMat S).zero_mem⟩
  have hknc : ∀ n, ContinuousOn (fun s => kw (n + N₀) s + Z n s) (Icc 0 1) := fun n =>
    (hkwc _).continuousOn.add ((hRc.comp_continuousOn (hFc n)).congr fun s hs => hZin n s hs)
  refine ⟨fun n s => kw (n + N₀) s + Z n s, fun n s => (hkwK _ s).1.add (hZ n s).1, hknc,
    fun n s => mem_localCellMat.1 ((localCellMat S).add_mem (hkwK _ s).2 (hZ n s).2),
    fun n => ?_, ?_⟩
  · have hcont : ContinuousOn
        (fun s => (cellMat l (kw (n + N₀) s + Z n s) : CoherentTower.Op (Cfg L Q) H))
        (Icc 0 1) := (continuous_cellMat l).comp_continuousOn (hknc n)
    refine (dysonExp_eq_timeOrderedExp zero_le_one hcont).symm.trans ?_
    have heq : EqOn (fun s => (cellMat l (kw (n + N₀) s + Z n s) : CoherentTower.Op (Cfg L Q) H))
        (fun s => Xn (n + N₀) s + dysonExp (Xn (n + N₀)) s * g n s *
          star (dysonExp (Xn (n + N₀)) s)) (Ico 0 1) := fun s hs => by
      have hs' := Ico_subset_Icc_self hs
      beta_reduce
      rw [cellMat_add, hZin n s hs', (hFp n s hs').2.2]
    rw [dysonExp_congr_Ico zero_le_one heq, dysonExp_add_conj zero_le_one (hXni _ 0 1)
      (fun s _ => hXnsa _ s) ((hgc n).intervalIntegrable 0 1), hgU n]
    change dysonExp (Xn (n + N₀)) 1 * (star (dysonExp (Xn (n + N₀)) 1) * dysonExp X 1) =
      dysonExp X 1
    rw [← mul_assoc, Unitary.mul_star_self_of_mem (hUn _ 1 zero_le_one), one_mul]
  · have hT := (hL1.comp (tendsto_add_atTop_nat N₀)).add
      ((hCn.comp (tendsto_add_atTop_nat N₀)).const_mul 4)
    rw [mul_zero, add_zero] at hT
    refine squeeze_zero (fun n => intervalIntegral.integral_nonneg zero_le_one
      fun _ _ => norm_nonneg _) (fun n => ?_) hT
    change _ ≤ (∫ s in (0 : ℝ)..1, ‖Xn (n + N₀) s - X s‖) + 4 * ‖C (n + N₀) - 1‖
    have hD : IntervalIntegrable (fun s => ‖Xn (n + N₀) s - X s‖) volume 0 1 :=
      ((hXni _ 0 1).sub hXi).norm
    calc ∫ s in (0 : ℝ)..1, ‖cellMat l (kw (n + N₀) s + Z n s) - cellMat l (k s)‖
        ≤ ∫ s in (0 : ℝ)..1, (‖Xn (n + N₀) s - X s‖ + 4 * ‖C (n + N₀) - 1‖) := by
          refine intervalIntegral.integral_mono_on zero_le_one ?_ (hD.add intervalIntegrable_const)
            fun s hs => ?_
          · exact ((((continuous_cellMat l).comp_continuousOn (hknc n)).intervalIntegrable_of_Icc
              zero_le_one).sub hXi).norm
          · rw [cellMat_add, hZin n s hs, (hFp n s hs).2.2, add_sub_right_comm]
            refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
            rw [hFn n s hs]
            exact hgn n s
      _ = (∫ s in (0 : ℝ)..1, ‖Xn (n + N₀) s - X s‖) + 4 * ‖C (n + N₀) - 1‖ := by
          rw [intervalIntegral.integral_add hD intervalIntegrable_const,
            intervalIntegral.integral_const]
          simp

end QHam
