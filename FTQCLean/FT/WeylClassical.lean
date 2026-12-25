/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.WeylDephasing

/-!
# A commuting Gaussian bath is a classical Gaussian field

Let the qubits of a whole circuit couple to a bosonic bath through vectors `f_l` (`l` a location)
whose mutual inner products are real. Then all the Weyl operators `W(∑ a_l f_l)`, `a` real,
commute, and the quasi-free state on them is the mean over a classical Gaussian field: this is the
classical content of the exact solutions of pure dephasing (see `WeylDephasing.lean`). The
statement is made for any matrix whose entries are polynomials in these Weyl operators, for
example the operator of a circuit for given measurement records: the entries are elements of the
group algebra `ℂ[V]`, `V = Loc → ℝ`, which are sent to the bath by `toBath` and to the classical
field `x` by `toField x`.

* `toBath`, `toField`: the two evaluations of `ℂ[V]`; `W(∑ a_l f_l)` and `exp(-i ∑ a_l φ_l(x))`
  for the basis element `a`.
* `omega_star_mul`: **`ω(toBath(p)^* toBath(q)) = E_x[conj(toField x p) · toField x q]`**, if the
  covariance of the field is `Re⟨f_l, T f_m⟩ / 2` and the mutual inner products are real.
* `reducedState_eq_mean`: **for every matrix `T` over `ℂ[V]`, the state of the system obtained by
  tracing out the bath equals the mean over the field of `T(x) ρ T(x)^*`**, with `T(x)` the matrix
  evaluated at the field.

The hypothesis that all the inner products `⟨f_l, f_m⟩` are real, for locations at all times, says
that the commutators of the couplings of different locations vanish. It excludes the genuinely
quantum part of the bath (the retarded commutators across time), which is the core of the
question of E. Novais, E. Mucciolo and H. Baranger (arXiv:0710.1624).
-/

open Finset Matrix MeasureTheory ProbabilityTheory Complex
open scoped InnerProductSpace

namespace WeylDephasing

variable {𝒜 : Type*} [Ring 𝒜] [Algebra ℂ 𝒜] [StarRing 𝒜] [StarModule ℂ 𝒜]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {Loc : Type*} [Fintype Loc] {κ : Type*} [Fintype κ]

/-- The vector of the bath for the coefficients `a`: `∑_l a_l f_l`. -/
def comb (f : Loc → H) (a : Loc → ℝ) : H := ∑ l, ((a l : ℝ) : ℂ) • f l

theorem comb_add (f : Loc → H) (a b : Loc → ℝ) : comb f (a + b) = comb f a + comb f b := by
  simp only [comb, Pi.add_apply, Complex.ofReal_add, add_smul, sum_add_distrib]

theorem comb_neg (f : Loc → H) (a : Loc → ℝ) : comb f (-a) = -comb f a := by
  simp only [comb, Pi.neg_apply, Complex.ofReal_neg, neg_smul, sum_neg_distrib]

theorem comb_zero (f : Loc → H) : comb f 0 = 0 := by simp [comb]

theorem im_inner_comb (f : Loc → H) (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) (a b : Loc → ℝ) :
    (⟪comb f a, comb f b⟫_ℂ).im = 0 := by
  simp only [comb, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.im_sum, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, hf, mul_zero, zero_mul, add_zero, sum_const_zero]

/-- The Weyl operators of the circuit, a homomorphism when the inner products are real. -/
noncomputable def weylHom (S : WeylSystem 𝒜 H) (f : Loc → H)
    (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) : Multiplicative (Loc → ℝ) →* 𝒜 where
  toFun a := S.W (comb f (Multiplicative.toAdd a))
  map_one' := by simp [comb_zero, S.W_zero]
  map_mul' a b := by
    simp only [toAdd_mul, comb_add, S.mul_W, im_inner_comb f hf, Complex.ofReal_zero, zero_mul,
      neg_zero, zero_div, Complex.exp_zero, one_smul]

/-- The evaluation in the bath. -/
noncomputable def toBath (S : WeylSystem 𝒜 H) (f : Loc → H)
    (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) : AddMonoidAlgebra ℂ (Loc → ℝ) →ₐ[ℂ] 𝒜 :=
  AddMonoidAlgebra.lift ℂ 𝒜 (Loc → ℝ) (weylHom S f hf)

/-- The classical field `φ_l(x) = ∑_c w_{lc} x_c` at the location `l`. -/
def field (w : Loc → κ → ℝ) (x : κ → ℝ) (l : Loc) : ℝ := ∑ c, w l c * x c

/-- The character of the field `x`: `a ↦ exp(-i ∑ a_l φ_l(x))`. -/
noncomputable def fieldChar (w : Loc → κ → ℝ) (x : κ → ℝ) : Multiplicative (Loc → ℝ) →* ℂ where
  toFun a := cexp (-((∑ l, Multiplicative.toAdd a l * field w x l : ℝ) : ℂ) * I)
  map_one' := by simp
  map_mul' a b := by
    rw [← Complex.exp_add]
    congr 1
    simp only [toAdd_mul, Pi.add_apply, add_mul, sum_add_distrib]
    push_cast; ring

/-- The evaluation at the field `x`. -/
noncomputable def toField (w : Loc → κ → ℝ) (x : κ → ℝ) :
    AddMonoidAlgebra ℂ (Loc → ℝ) →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ (Loc → ℝ) (fieldChar w x)

variable {ν : κ → Measure ℝ} [∀ c, IsProbabilityMeasure (ν c)]

/-- The variables with a weight are standard Gaussian; the others may have any law. -/
def GaussianWhereUsed (w : Loc → κ → ℝ) (ν : κ → Measure ℝ) : Prop :=
  ∀ c, (∃ l, w l c ≠ 0) → ν c = gaussianReal 0 1

theorem norm_fieldChar (w : Loc → κ → ℝ) (x : κ → ℝ) (a : Multiplicative (Loc → ℝ)) :
    ‖fieldChar w x a‖ = 1 := by
  change ‖cexp (-((_ : ℝ) : ℂ) * I)‖ = 1
  rw [← Complex.ofReal_neg, Complex.norm_exp_ofReal_mul_I]

theorem continuous_fieldChar (w : Loc → κ → ℝ) (a : Multiplicative (Loc → ℝ)) :
    Continuous fun x => fieldChar w x a := by
  have e : (fun x => fieldChar w x a) = fun x =>
      cexp (-((∑ l, Multiplicative.toAdd a l * ∑ c, w l c * x c : ℝ) : ℂ) * I) := rfl
  rw [e]
  fun_prop

theorem integrable_fieldChar (w : Loc → κ → ℝ) (a : Multiplicative (Loc → ℝ)) :
    Integrable (fun x => fieldChar w x a) (Measure.pi ν) :=
  Integrable.of_bound (continuous_fieldChar w a).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun x => (norm_fieldChar w x a).le)

theorem integrable_toField (w : Loc → κ → ℝ) (p : AddMonoidAlgebra ℂ (Loc → ℝ)) :
    Integrable (fun x => toField w x p) (Measure.pi ν) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p q hp hq =>
    rw [show (fun x => toField w x (p + q)) = (fun x => toField w x p) + fun x => toField w x q
      from funext fun x => map_add _ _ _]
    exact hp.add hq
  | single a c =>
    simp only [toField, AddMonoidAlgebra.lift_single, smul_eq_mul]
    exact (integrable_fieldChar w _).const_mul c

omit [StarModule ℂ 𝒜] in
/-- **The quasi-free state of one Weyl operator is the mean of the character of the field.** -/
theorem omega_weyl {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Loc → H) (w : Loc → κ → ℝ)
    (hw : ∀ l m, ∑ c, w l c * w m c = (⟪f l, Q.T (f m)⟫_ℂ).re / 2) (hν : GaussianWhereUsed w ν)
    (a : Loc → ℝ) :
    Q.ω (S.W (comb f a)) = ∫ x, fieldChar w x (Multiplicative.ofAdd a) ∂(Measure.pi ν) := by
  have hq : (⟪comb f a, Q.T (comb f a)⟫_ℂ).re =
      ∑ l, ∑ m, a l * a m * (⟪f l, Q.T (f m)⟫_ℂ).re := by
    simp only [comb, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal, Complex.re_sum, Complex.re_ofReal_mul]
    rw [sum_comm]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  have hchar : ∀ x : κ → ℝ, fieldChar w x (Multiplicative.ofAdd a) =
      cexp (((∑ c, (-∑ l, a l * w l c) * x c : ℝ) : ℂ) * I) := fun x => by
    change cexp (-((∑ l, a l * field w x l : ℝ) : ℂ) * I) = _
    congr 1
    rw [← Complex.ofReal_neg]
    congr 2
    simp only [field, mul_sum, neg_mul, sum_neg_distrib, sum_mul, neg_inj]
    rw [sum_comm]
    exact sum_congr rfl fun l _ => sum_congr rfl fun c _ => by ring
  simp only [hchar]
  rw [GaussianCharFun.integral_cexp_sum_mul_I _ fun c hc => hν c (by
    by_contra h
    push Not at h
    exact hc (by simp [h])), Q.apply_W, hq]
  have h2 : ∑ c, (-∑ l, a l * w l c) ^ 2 = ∑ l, ∑ m, a l * a m * ((⟪f l, Q.T (f m)⟫_ℂ).re / 2) := by
    simp only [neg_sq, sum_sq_kick, hw]
  have key : (-(∑ c, (-∑ l, a l * w l c) ^ 2) / 2 : ℝ) =
      -(∑ l, ∑ m, a l * a m * (⟪f l, Q.T (f m)⟫_ℂ).re) / 4 := by
    rw [h2, neg_div, neg_div]
    congr 1
    rw [sum_div, sum_div]
    refine sum_congr rfl fun l _ => ?_
    rw [sum_div, sum_div]
    exact sum_congr rfl fun m _ => by ring
  congr 1
  have h3 := congrArg (fun r : ℝ => (r : ℂ)) key
  push_cast at h3 ⊢
  linear_combination -h3

theorem fieldChar_neg_mul (w : Loc → κ → ℝ) (x : κ → ℝ) (a b : Loc → ℝ) :
    starRingEnd ℂ (fieldChar w x (Multiplicative.ofAdd a)) *
        fieldChar w x (Multiplicative.ofAdd b) =
      fieldChar w x (Multiplicative.ofAdd (-a + b)) := by
  rw [ofAdd_add, map_mul]
  congr 1
  change starRingEnd ℂ (cexp (-((∑ l, a l * field w x l : ℝ) : ℂ) * I)) =
    cexp (-((∑ l, (-a) l * field w x l : ℝ) : ℂ) * I)
  rw [← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_ofReal, Complex.conj_I, Pi.neg_apply, neg_mul,
    sum_neg_distrib, Complex.ofReal_neg]
  ring

theorem integrable_conj_mul (w : Loc → κ → ℝ) (p q : AddMonoidAlgebra ℂ (Loc → ℝ)) :
    Integrable (fun x => starRingEnd ℂ (toField w x p) * toField w x q) (Measure.pi ν) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p p' hp hp' =>
    rw [show (fun x => starRingEnd ℂ (toField w x (p + p')) * toField w x q) =
      (fun x => starRingEnd ℂ (toField w x p) * toField w x q) +
        fun x => starRingEnd ℂ (toField w x p') * toField w x q from
      funext fun x => by simp only [map_add, add_mul, Pi.add_apply]]
    exact hp.add hp'
  | single a c =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add q q' hq hq' =>
      rw [show (fun x => starRingEnd ℂ (toField w x (AddMonoidAlgebra.single a c)) *
          toField w x (q + q')) =
        (fun x => starRingEnd ℂ (toField w x (AddMonoidAlgebra.single a c)) * toField w x q) +
          fun x => starRingEnd ℂ (toField w x (AddMonoidAlgebra.single a c)) * toField w x q' from
        funext fun x => by simp only [map_add, mul_add, Pi.add_apply]]
      exact hq.add hq'
    | single b d =>
      simp only [toField, AddMonoidAlgebra.lift_single, smul_eq_mul, map_mul]
      have h := (integrable_fieldChar (ν := ν) w (Multiplicative.ofAdd (-a + b))).const_mul
        (starRingEnd ℂ c * d)
      refine h.congr (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [← fieldChar_neg_mul]
      ring

/-- **The quasi-free state of products of the Weyl operators is the mean over the field.** -/
theorem omega_star_mul {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Loc → H)
    (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) (w : Loc → κ → ℝ)
    (hw : ∀ l m, ∑ c, w l c * w m c = (⟪f l, Q.T (f m)⟫_ℂ).re / 2) (hν : GaussianWhereUsed w ν)
    (p q : AddMonoidAlgebra ℂ (Loc → ℝ)) :
    Q.ω (star (toBath S f hf p) * toBath S f hf q) =
      ∫ x, starRingEnd ℂ (toField w x p) * toField w x q ∂(Measure.pi ν) := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => simp
  | add p p' hp hp' =>
    rw [map_add, star_add, add_mul, map_add, hp, hp', ← integral_add (integrable_conj_mul w p q)
      (integrable_conj_mul w p' q)]
    exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
      simp only [map_add, add_mul])
  | single a c =>
    induction q using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add q q' hq hq' =>
      rw [map_add, mul_add, map_add, hq, hq', ← integral_add (integrable_conj_mul w _ q)
        (integrable_conj_mul w _ q')]
      exact integral_congr_ae (Filter.Eventually.of_forall fun x => by
        simp only [map_add, mul_add])
    | single b d =>
      simp only [toBath, toField, AddMonoidAlgebra.lift_single, smul_eq_mul, map_mul]
      change Q.ω (star (c • S.W (comb f a)) * (d • S.W (comb f b))) = _
      rw [star_smul, smul_mul_smul_comm, S.star_W, ← comb_neg, S.mul_W, im_inner_comb f hf,
        ← comb_add]
      simp only [Complex.ofReal_zero, zero_mul, neg_zero, zero_div, Complex.exp_zero, one_smul]
      rw [map_smul, omega_weyl Q f w hw hν, smul_eq_mul]
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
      simp only
      rw [← fieldChar_neg_mul, Complex.star_def]
      ring

/-- The state of the system after the bath is traced out, for the operator `T` with entries that
are polynomials in the Weyl operators: the entry `(y, y')` is
`∑_{x,x'} ρ_{x x'} ω(T_{y'x'}^* T_{yx})`. -/
noncomputable def reducedState {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Loc → H)
    (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) {m n : Type*} [Fintype n]
    (T : Matrix m n (AddMonoidAlgebra ℂ (Loc → ℝ))) (ρ : Matrix n n ℂ) : Matrix m m ℂ :=
  Matrix.of fun y y' => ∑ x, ∑ x', ρ x x' *
    Q.ω (star (toBath S f hf (T y' x')) * toBath S f hf (T y x))

/-- **Tracing out a commuting Gaussian bath is the mean over a classical Gaussian field.** -/
theorem reducedState_eq_mean {S : WeylSystem 𝒜 H} (Q : QuasiFree S) (f : Loc → H)
    (hf : ∀ l m, (⟪f l, f m⟫_ℂ).im = 0) (w : Loc → κ → ℝ)
    (hw : ∀ l m, ∑ c, w l c * w m c = (⟪f l, Q.T (f m)⟫_ℂ).re / 2) (hν : GaussianWhereUsed w ν)
    {m n : Type*} [Fintype n]
    (T : Matrix m n (AddMonoidAlgebra ℂ (Loc → ℝ)))
    (ρ : Matrix n n ℂ) :
    reducedState Q f hf T ρ = Matrix.meanMatrix (Measure.pi ν)
      fun x => T.map (toField w x) * ρ * (T.map (toField w x))ᴴ := by
  ext y y'
  have hent : ∀ z, (T.map (toField w z) * ρ * (T.map (toField w z))ᴴ) y y' =
      ∑ x, ∑ x', ρ x x' * (starRingEnd ℂ (toField w z (T y' x')) * toField w z (T y x)) := by
    intro z
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, map_apply, sum_mul, Complex.star_def]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring
  have hint : ∀ x x', Integrable (fun z => ρ x x' *
      (starRingEnd ℂ (toField w z (T y' x')) * toField w z (T y x))) (Measure.pi ν) := fun x x' =>
    (integrable_conj_mul (ν := ν) w (T y' x') (T y x)).const_mul (ρ x x')
  simp only [reducedState, Matrix.meanMatrix, of_apply, omega_star_mul Q f hf w hw hν, hent]
  rw [integral_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ => hint x x']
  refine sum_congr rfl fun x _ => ?_
  rw [integral_finsetSum _ fun x' _ => hint x x']
  exact sum_congr rfl fun x' _ => (integral_const_mul _ _).symm

/-- The entries of `T(x) ρ T(x)^*` are integrable functions of the field. -/
theorem integrable_entry (w : Loc → κ → ℝ) {m n : Type*} [Fintype n]
    (T : Matrix m n (AddMonoidAlgebra ℂ (Loc → ℝ))) (ρ : Matrix n n ℂ) (y y' : m) :
    Integrable (fun x => (T.map (toField w x) * ρ * (T.map (toField w x))ᴴ) y y')
      (Measure.pi ν) := by
  have hent : (fun x => (T.map (toField w x) * ρ * (T.map (toField w x))ᴴ) y y') = fun z =>
      ∑ x, ∑ x', ρ x x' * (starRingEnd ℂ (toField w z (T y' x')) * toField w z (T y x)) := by
    funext z
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, conjTranspose_apply, map_apply, sum_mul, Complex.star_def]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun x' _ => by ring
  rw [hent]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun x' _ =>
    (integrable_conj_mul (ν := ν) w (T y' x') (T y x)).const_mul (ρ x x')

end WeylDephasing
