/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.ErrorModels
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.LinearAlgebra.Lagrange

/-!
# Error mitigation

Error mitigation (Gottesman, Chapter 18, Section 18.6) estimates the noiseless expectation value
of an observable from runs of noisy circuits, without encoding, at the price of more samples. This
file formalizes the three standard techniques.

**Probabilistic error cancellation** (Temme–Bravyi–Gambetta; Endo–Benjamin–Li). If the ideal
expectation value is a *quasi-probability* combination `t = ∑_i c_i E_i` of expectation values
`E_i` of implementable circuits, with real `c_i` of total weight `γ = ∑_i |c_i|`, then sampling
circuit `i` with probability `|c_i| / γ` and recording `γ sign(c_i)` times the measured outcome
gives an unbiased estimator of `t` bounded by `γ`; its variance is at most `γ²`, and the mean of
`N` independent samples deviates from `t` by `ε` with probability at most `γ² / (N ε²)`. The
inverse of a Pauli channel with nonzero eigenvalues is such a combination of Pauli conjugations;
for the depolarizing channel `D_p` the cost is `γ = (3 + 2p)/(3 - 4p) = 1 + 2p + O(p²)`.

**Zero-noise (Richardson) extrapolation** (Temme–Bravyi–Gambetta; Li–Benjamin). If the
expectation value is measured at noise scales `c_0 λ, …, c_{m-1} λ`, the combination
`∑_j w_j E(c_j λ)` with the Lagrange weights `w_j = ∏_{k ≠ j} c_k / (c_k - c_j)` is exact on
polynomials of degree `< m`, and for an `m` times differentiable dependence its error is
`O(λ^m)`.

**Symmetry verification** (Bonet-Monroig–Sagastizabal–Singh–O'Brien; McArdle–Yuan–Benjamin).
Projecting onto a symmetry of the ideal state removes every error branch that breaks the symmetry.

## Main definitions

* `ErrorMitigation.mean`, `ErrorMitigation.variance`: for a finite weighting.
* `ErrorMitigation.pecWeight`, `ErrorMitigation.pecEstimator`: the PEC sampling distribution and
  estimator; `ErrorMitigation.gamma c = ∑ |c_i|`.
* `ErrorMitigation.pauliMap F q`: the map `ρ ↦ ∑_v q_v σ_v ρ σ_v` for complex weights;
  `ErrorMitigation.invCoeff F lam`: the quasi-probabilities of the inverse Pauli channel.
* `ErrorMitigation.IsQuasiProbRep L N c`: `L = ∑_i c_i N_i` with channels `N_i`.
* `ErrorMitigation.depolInverse p`: the inverse of the depolarizing channel.
* `ErrorMitigation.prodWeight`, `ErrorMitigation.sampleMean`: `N` independent draws.
* `ErrorMitigation.richardsonWeight c`: the extrapolation weights.

## Main statements

* `ErrorMitigation.mean_pecEstimator`: PEC is unbiased; `variance_pecEstimator_le`: variance
  `≤ γ² B²`; `pec_chebyshev`: the `N`-sample failure probability is at most
  `γ² B² / (N ε²)`.
* `ErrorMitigation.variance_sampleMean`: the variance of the mean of `N` independent samples.
* `ErrorMitigation.trace_mul_eq_sum_of_rep`, `ErrorMitigation.pec_identity`,
  `ErrorMitigation.IsQuasiProbRep.comp`, `ErrorMitigation.gamma_mul`: quasi-probability
  representations of maps and of their compositions (costs multiply).
* `ErrorMitigation.pauliMap_invCoeff_comp`, `ErrorMitigation.comp_pauliMap_invCoeff`: exact
  inversion of a Pauli channel; `sum_invCoeff`, `one_le_gamma_invCoeff`: the coefficients sum
  to `1` and the cost is at least `1`.
* `ErrorMitigation.depolInverse_map`, `ErrorMitigation.map_depolInverse`,
  `ErrorMitigation.isQuasiProbRep_depolInverse`, `ErrorMitigation.gamma_depolInverse`,
  `ErrorMitigation.gamma_depolInverse_pow_le`: the depolarizing case.
* `ErrorMitigation.richardson_exact`, `ErrorMitigation.sum_richardsonWeight`,
  `ErrorMitigation.sum_richardsonWeight_mul_pow`, `ErrorMitigation.richardsonWeight_smul`,
  `ErrorMitigation.richardson_error_le`, `ErrorMitigation.richardson_taylor_error_le`,
  `ErrorMitigation.richardson_exact_depolarizing`, `ErrorMitigation.richardson_two_point`:
  Richardson extrapolation.
* `ErrorMitigation.symmetry_postselect`, `ErrorMitigation.symmetry_expectation`: symmetry
  verification.

## References

* K. Temme, S. Bravyi, J. M. Gambetta, *Error mitigation for short-depth quantum circuits*, Phys.
  Rev. Lett. 119, 180509 (2017).
* S. Endo, S. C. Benjamin, Y. Li, *Practical quantum error mitigation for near-future
  applications*, Phys. Rev. X 8, 031027 (2018).
* Y. Li, S. C. Benjamin, *Efficient variational quantum simulator incorporating active error
  minimization*, Phys. Rev. X 7, 021050 (2017).
* X. Bonet-Monroig, R. Sagastizabal, M. Singh, T. E. O'Brien, *Low-cost error mitigation by
  symmetry verification*, Phys. Rev. A 98, 062339 (2018).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, Chapter 18, Section 18.6.
-/

open Matrix
open scoped Nat

namespace ErrorMitigation

/-! ### Finite statistics -/

section Statistics

variable {Ω : Type*} [Fintype Ω]

/-- The mean `∑_x w_x g_x` of a function under a finite weighting. -/
def mean (w : Ω → ℝ) (g : Ω → ℝ) : ℝ :=
  ∑ x, w x * g x

/-- The variance `∑_x w_x (g_x - mean)²`. -/
def variance (w : Ω → ℝ) (g : Ω → ℝ) : ℝ :=
  ∑ x, w x * (g x - mean w g) ^ 2

/-- For a probability distribution, `Var = E[g²] - E[g]²`. -/
theorem variance_eq (w : Ω → ℝ) (hsum : ∑ x, w x = 1) (g : Ω → ℝ) :
    variance w g = ∑ x, w x * g x ^ 2 - mean w g ^ 2 := by
  have h : ∀ x, w x * (g x - mean w g) ^ 2 =
      w x * g x ^ 2 - 2 * mean w g * (w x * g x) + mean w g ^ 2 * w x := fun x ↦ by ring
  rw [variance, Finset.sum_congr rfl fun x _ ↦ h x, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, hsum]
  simp only [mean]
  ring

/-- A function bounded by `B` has variance at most `B²` under a probability distribution. -/
theorem variance_le_sq {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (hsum : ∑ x, w x = 1) {g : Ω → ℝ}
    {B : ℝ} (hg : ∀ x, |g x| ≤ B) : variance w g ≤ B ^ 2 := by
  rw [variance_eq w hsum]
  have h1 : ∑ x, w x * g x ^ 2 ≤ ∑ x, w x * B ^ 2 := Finset.sum_le_sum fun x _ ↦
    mul_le_mul_of_nonneg_left (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hg x) 2)
      (hw x)
  rw [← Finset.sum_mul, hsum, one_mul] at h1
  nlinarith [sq_nonneg (mean w g)]

/-- **Chebyshev's inequality** for a finite weighting: the weight of the outcomes deviating from
the mean by at least `ε` is at most `Var / ε²`. -/
theorem chebyshev {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (g : Ω → ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∑ x ∈ Finset.univ.filter (fun x ↦ ε ≤ |g x - mean w g|), w x ≤ variance w g / ε ^ 2 := by
  classical
  rw [le_div_iff₀ (by positivity), Finset.sum_mul, variance]
  calc ∑ x ∈ Finset.univ.filter (fun x ↦ ε ≤ |g x - mean w g|), w x * ε ^ 2
      ≤ ∑ x ∈ Finset.univ.filter (fun x ↦ ε ≤ |g x - mean w g|), w x * (g x - mean w g) ^ 2 :=
        Finset.sum_le_sum fun x hx ↦ by
          refine mul_le_mul_of_nonneg_left ?_ (hw x)
          calc ε ^ 2 ≤ |g x - mean w g| ^ 2 := pow_le_pow_left₀ hε.le (Finset.mem_filter.mp hx).2 2
            _ = (g x - mean w g) ^ 2 := sq_abs _
    _ ≤ ∑ x, w x * (g x - mean w g) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          fun x _ _ ↦ mul_nonneg (hw x) (sq_nonneg _)

/-- The product weighting of `N` independent draws. -/
def prodWeight (w : Ω → ℝ) (N : ℕ) : (Fin N → Ω) → ℝ :=
  fun xs ↦ ∏ j, w (xs j)

/-- The sample mean of `N` draws. -/
noncomputable def sampleMean (g : Ω → ℝ) (N : ℕ) : (Fin N → Ω) → ℝ :=
  fun xs ↦ (∑ j, g (xs j)) / N

/-- Integrating a product function against the product weighting factorizes. -/
theorem sum_prodWeight_mul_prod (w : Ω → ℝ) {N : ℕ} (F : Fin N → Ω → ℝ) :
    ∑ xs, prodWeight w N xs * ∏ j, F j (xs j) = ∏ j, ∑ x, w x * F j x := by
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun xs _ ↦ ?_
  rw [prodWeight, ← Finset.prod_mul_distrib]

theorem sum_prodWeight {w : Ω → ℝ} (hsum : ∑ x, w x = 1) (N : ℕ) :
    ∑ xs, prodWeight w N xs = 1 := by
  have := sum_prodWeight_mul_prod w (N := N) fun _ _ ↦ 1
  simpa [hsum] using this

omit [Fintype Ω] in
theorem prodWeight_nonneg {w : Ω → ℝ} (hw : ∀ x, 0 ≤ w x) (N : ℕ) (xs : Fin N → Ω) :
    0 ≤ prodWeight w N xs :=
  Finset.prod_nonneg fun j _ ↦ hw (xs j)

/-- The marginal of one draw: `E[h(x_j)] = E[h]`. -/
theorem sum_prodWeight_mul_single {w : Ω → ℝ} (hsum : ∑ x, w x = 1) {N : ℕ} (j : Fin N)
    (h : Ω → ℝ) : ∑ xs, prodWeight w N xs * h (xs j) = ∑ x, w x * h x := by
  have := sum_prodWeight_mul_prod w fun l x ↦ if l = j then h x else 1
  simp only [Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at this
  rw [this, Finset.prod_eq_single j (fun l _ hl ↦ by simp [hl, hsum]) (by simp)]
  simp

/-- Two different draws are independent: `E[h(x_j) h(x_k)] = E[h]²` for `j ≠ k`, and
`E[h(x_j)²] = E[h²]`. -/
theorem sum_prodWeight_mul_pair {w : Ω → ℝ} (hsum : ∑ x, w x = 1) {N : ℕ} (j k : Fin N)
    (h : Ω → ℝ) : ∑ xs, prodWeight w N xs * (h (xs j) * h (xs k)) =
      if j = k then ∑ x, w x * h x ^ 2 else (∑ x, w x * h x) ^ 2 := by
  split_ifs with hjk
  · subst hjk
    have := sum_prodWeight_mul_single hsum j fun x ↦ h x ^ 2
    simpa [sq] using this
  · have := sum_prodWeight_mul_prod w fun l x ↦ (if l = j then h x else 1) *
      (if l = k then h x else 1)
    simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte] at this
    rw [this, ← Finset.prod_erase_mul _ _ (Finset.mem_univ k),
      ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hjk, Finset.mem_univ j⟩),
      Finset.prod_eq_one]
    · simp [hjk, Ne.symm hjk, sq]
    · intro l hl
      have hlk : l ≠ k := (Finset.mem_erase.mp (Finset.mem_erase.mp hl).2).1
      have hlj : l ≠ j := (Finset.mem_erase.mp hl).1
      simp [hlk, hlj, hsum]

/-- The sample mean is an unbiased estimator of the mean. -/
theorem mean_sampleMean {w : Ω → ℝ} (hsum : ∑ x, w x = 1) {N : ℕ} (hN : 0 < N) (g : Ω → ℝ) :
    mean (prodWeight w N) (sampleMean g N) = mean w g := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  simp only [mean, sampleMean, mul_div_assoc', Finset.mul_sum, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp only [sum_prodWeight_mul_single hsum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  field_simp

/-- **The variance of the mean of `N` independent draws is `Var / N`.** -/
theorem variance_sampleMean {w : Ω → ℝ} (hsum : ∑ x, w x = 1) {N : ℕ} (hN : 0 < N)
    (g : Ω → ℝ) : variance (prodWeight w N) (sampleMean g N) = variance w g / N := by
  have hN' : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [variance, mean_sampleMean hsum hN]
  set μ := mean w g with hμ
  set h : Ω → ℝ := fun x ↦ g x - μ with hh
  have hV : variance w g = ∑ x, w x * h x ^ 2 := rfl
  have hmean0 : ∑ x, w x * h x = 0 := by
    simp only [h, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, one_mul, μ, mean]
    ring
  have hdev : ∀ xs : Fin N → Ω, sampleMean g N xs - μ = (∑ j, h (xs j)) / N := fun xs ↦ by
    simp only [sampleMean, h, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have key : ∀ xs : Fin N → Ω, prodWeight w N xs * (sampleMean g N xs - μ) ^ 2 =
      (∑ j, ∑ k, prodWeight w N xs * (h (xs j) * h (xs k))) / (N : ℝ) ^ 2 := fun xs ↦ by
    rw [hdev, div_pow, mul_div_assoc', sq, Finset.sum_mul_sum, Finset.mul_sum]
    simp only [Finset.mul_sum]
  have hswap : ∑ xs : Fin N → Ω, ∑ j, ∑ k, prodWeight w N xs * (h (xs j) * h (xs k)) =
      ∑ j, ∑ k, ∑ xs, prodWeight w N xs * (h (xs j) * h (xs k)) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm
  rw [Finset.sum_congr rfl fun xs _ ↦ key xs, ← Finset.sum_div, hswap]
  simp only [sum_prodWeight_mul_pair hsum, hmean0, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hV]
  field_simp

end Statistics

/-! ### Probabilistic error cancellation: the estimator -/

section PEC

variable {ι Ω : Type*} [Fintype ι] [Fintype Ω]

/-- The cost `γ = ∑_i |c_i|` of a quasi-probability decomposition with coefficients `c`. -/
def gamma (c : ι → ℝ) : ℝ :=
  ∑ i, |c i|

theorem gamma_nonneg (c : ι → ℝ) : 0 ≤ gamma c :=
  Finset.sum_nonneg fun i _ ↦ abs_nonneg (c i)

/-- The cost is at least the absolute value of the total weight; in particular `γ ≥ 1` when the
coefficients sum to `1` (a trace-preserving decomposition). -/
theorem abs_sum_le_gamma (c : ι → ℝ) : |∑ i, c i| ≤ gamma c :=
  Finset.abs_sum_le_sum_abs _ _

/-- The PEC sampling distribution on (circuit, outcome) pairs: circuit `i` is chosen with
probability `|c_i| / γ` and then outputs `ω` with probability `p_i(ω)`. -/
noncomputable def pecWeight (c : ι → ℝ) (p : ι → Ω → ℝ) : ι × Ω → ℝ :=
  fun x ↦ |c x.1| / gamma c * p x.1 x.2

/-- The PEC estimator: `γ sign(c_i) f(ω)`. -/
noncomputable def pecEstimator (c : ι → ℝ) (f : Ω → ℝ) : ι × Ω → ℝ :=
  fun x ↦ gamma c * (SignType.sign (c x.1) : ℝ) * f x.2

omit [Fintype Ω] in
theorem pecWeight_nonneg (c : ι → ℝ) {p : ι → Ω → ℝ} (hp : ∀ i ω, 0 ≤ p i ω) (x : ι × Ω) :
    0 ≤ pecWeight c p x :=
  mul_nonneg (div_nonneg (abs_nonneg _) (gamma_nonneg c)) (hp _ _)

/-- The PEC sampling weights form a probability distribution. -/
theorem sum_pecWeight {c : ι → ℝ} (hγ : 0 < gamma c) {p : ι → Ω → ℝ}
    (hp1 : ∀ i, ∑ ω, p i ω = 1) : ∑ x, pecWeight c p x = 1 := by
  simp only [pecWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hp1, mul_one, ← Finset.sum_div]
  exact div_self hγ.ne'

/-- **Probabilistic error cancellation is unbiased** (Temme–Bravyi–Gambetta): the mean of the
estimator is the quasi-probability combination `∑_i c_i E_i` of the expectation values
`E_i = ∑_ω p_i(ω) f(ω)` of the implementable circuits. -/
theorem mean_pecEstimator {c : ι → ℝ} (hγ : 0 < gamma c) (p : ι → Ω → ℝ) (f : Ω → ℝ) :
    mean (pecWeight c p) (pecEstimator c f) = ∑ i, c i * mean (p i) f := by
  simp only [mean, pecWeight, pecEstimator, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ω _ ↦ ?_
  have h := sign_mul_abs (c i)
  rw [show |c i| / gamma c * p i ω * (gamma c * (SignType.sign (c i) : ℝ) * f ω) =
      ((SignType.sign (c i) : ℝ) * |c i|) * (p i ω * f ω) by field_simp, h]

omit [Fintype Ω] in
/-- The estimator is bounded by `γ B` when the observable is bounded by `B`. -/
theorem abs_pecEstimator_le (c : ι → ℝ) {f : Ω → ℝ} {B : ℝ} (hf : ∀ ω, |f ω| ≤ B)
    (x : ι × Ω) : |pecEstimator c f x| ≤ gamma c * B := by
  have hs : |(SignType.sign (c x.1) : ℝ)| ≤ 1 := by
    rcases lt_trichotomy (c x.1) 0 with h | h | h <;> simp [h]
  rw [pecEstimator, abs_mul, abs_mul, abs_of_nonneg (gamma_nonneg c)]
  have hB : 0 ≤ B := (abs_nonneg _).trans (hf x.2)
  calc gamma c * |(SignType.sign (c x.1) : ℝ)| * |f x.2| ≤ gamma c * 1 * B :=
        mul_le_mul (mul_le_mul_of_nonneg_left hs (gamma_nonneg c)) (hf x.2) (abs_nonneg _)
          (mul_nonneg (gamma_nonneg c) zero_le_one)
    _ = gamma c * B := by ring

/-- **The sampling cost of PEC**: the variance of the estimator is at most `γ² B²`, a factor
`γ²` above the bound `B²` for direct sampling. -/
theorem variance_pecEstimator_le {c : ι → ℝ} (hγ : 0 < gamma c) {p : ι → Ω → ℝ}
    (hp : ∀ i ω, 0 ≤ p i ω) (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ} {B : ℝ}
    (hf : ∀ ω, |f ω| ≤ B) : variance (pecWeight c p) (pecEstimator c f) ≤ (gamma c * B) ^ 2 :=
  variance_le_sq (pecWeight_nonneg c hp) (sum_pecWeight hγ hp1) (abs_pecEstimator_le c hf)

/-- **Sample complexity of PEC.** The mean of `N` independent PEC samples deviates from the ideal
value `∑_i c_i E_i` by at least `ε` with probability at most `γ² B² / (N ε²)`; so
`N ≥ γ² B² / (ε² δ)` samples suffice for accuracy `ε` with confidence `1 - δ`. -/
theorem pec_chebyshev {c : ι → ℝ} (hγ : 0 < gamma c) {p : ι → Ω → ℝ} (hp : ∀ i ω, 0 ≤ p i ω)
    (hp1 : ∀ i, ∑ ω, p i ω = 1) {f : Ω → ℝ} {B : ℝ} (hf : ∀ ω, |f ω| ≤ B) {N : ℕ} (hN : 0 < N)
    {ε : ℝ} (hε : 0 < ε) :
    ∑ xs ∈ Finset.univ.filter (fun xs ↦
        ε ≤ |sampleMean (pecEstimator c f) N xs - ∑ i, c i * mean (p i) f|),
      prodWeight (pecWeight c p) N xs ≤ (gamma c * B) ^ 2 / (N * ε ^ 2) := by
  have hsum := sum_pecWeight hγ hp1 (p := p)
  have h := chebyshev (prodWeight_nonneg (pecWeight_nonneg c hp) N)
    (sampleMean (pecEstimator c f) N) hε
  rw [mean_sampleMean hsum hN, mean_pecEstimator hγ, variance_sampleMean hsum hN] at h
  refine h.trans ?_
  have hv := variance_pecEstimator_le hγ hp hp1 hf
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  rw [div_div]
  gcongr

end PEC

/-! ### Quasi-probability representations of maps -/

section QuasiProbability

variable {n : Type} [Fintype n] {ι κ : Type} [Fintype ι] [Fintype κ]

/-- The map `L` on operators has the quasi-probability representation `∑_i c_i N_i` by the
channels `N_i` with real coefficients `c_i` (Temme–Bravyi–Gambetta). -/
def IsQuasiProbRep (L : Matrix n n ℂ → Matrix n n ℂ) (N : ι → KrausFamily n n)
    (c : ι → ℝ) : Prop :=
  ∀ ρ, L ρ = ∑ i, (c i : ℂ) • (N i).map ρ

/-- Expectation values of a represented map are the quasi-probability combinations of the
expectation values of the channels. -/
theorem trace_mul_eq_sum_of_rep {L : Matrix n n ℂ → Matrix n n ℂ} {N : ι → KrausFamily n n}
    {c : ι → ℝ} (h : IsQuasiProbRep L N c) (O ρ : Matrix n n ℂ) :
    (O * L ρ).trace = ∑ i, (c i : ℂ) * (O * (N i).map ρ).trace := by
  rw [h ρ, Matrix.mul_sum, Matrix.trace_sum]
  simp [Matrix.trace_smul]

/-- **The PEC identity.** If the noise channel `𝒩` of a gate has a left inverse `L` with the
quasi-probability representation `∑_i c_i N_i`, then for every ideal output `τ` of the gate,
`tr(O τ) = ∑_i c_i tr(O N_i(𝒩(τ)))`: the ideal expectation value is a quasi-probability
combination of expectation values of the noisy gate followed by the implementable channels
`N_i`. -/
theorem pec_identity {L : Matrix n n ℂ → Matrix n n ℂ} {N : ι → KrausFamily n n} {c : ι → ℝ}
    (h : IsQuasiProbRep L N c) {𝒩 : KrausFamily n n} (hL : ∀ σ, L (𝒩.map σ) = σ)
    (O τ : Matrix n n ℂ) :
    (O * τ).trace = ∑ i, (c i : ℂ) * (O * (N i).map (𝒩.map τ)).trace := by
  rw [← trace_mul_eq_sum_of_rep h, hL]

/-- **Quasi-probability representations compose, and their costs multiply**: if
`L₁ = ∑_i c_i N_i` and `L₂ = ∑_j d_j M_j` then `L₂ ∘ L₁ = ∑_{j,i} d_j c_i (M_j ∘ N_i)`, with
cost `γ(d) γ(c)`. Mitigating `L` gates each of cost `γ` costs `γ^L`, and the sample count grows
as `γ^{2L}`. -/
theorem IsQuasiProbRep.comp {L₁ L₂ : Matrix n n ℂ → Matrix n n ℂ} {N : ι → KrausFamily n n}
    {M : κ → KrausFamily n n} {c : ι → ℝ} {d : κ → ℝ} (h₁ : IsQuasiProbRep L₁ N c)
    (h₂ : IsQuasiProbRep L₂ M d) :
    IsQuasiProbRep (L₂ ∘ L₁) (fun x : κ × ι ↦ (M x.1).comp (N x.2)) fun x ↦ d x.1 * c x.2 := by
  intro ρ
  rw [Function.comp_apply, h₂ (L₁ ρ), h₁ ρ]
  simp only [map_sum, map_smul, Finset.smul_sum, smul_smul, Fintype.sum_prod_type,
    KrausFamily.map_comp]
  push_cast
  rfl

theorem gamma_mul (c : ι → ℝ) (d : κ → ℝ) :
    gamma (fun x : κ × ι ↦ d x.1 * c x.2) = gamma d * gamma c := by
  simp only [gamma, abs_mul, Fintype.sum_prod_type, Finset.sum_mul_sum]

end QuasiProbability

/-! ### Inverting a Pauli channel -/

section PauliInverse

variable {V n : Type} [Fintype V] [DecidableEq V] [Fintype n] [DecidableEq n]
  (F : HermitianErrorBasis V n)

/-- The map `ρ ↦ ∑_v q_v σ_v ρ σ_v` for arbitrary complex weights `q`: a Pauli channel when `q`
is a probability distribution, a quasi-probability combination of Pauli conjugations in
general. -/
noncomputable def pauliMap (q : V → ℂ) : Matrix n n ℂ →ₗ[ℂ] Matrix n n ℂ where
  toFun ρ := ∑ v, q v • (F.op v * ρ * F.op v)
  map_add' ρ σ := by
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]
    exact Finset.sum_congr rfl fun v _ ↦ smul_comm _ _ _

theorem pauliMap_apply (q : V → ℂ) (ρ : Matrix n n ℂ) :
    pauliMap F q ρ = ∑ v, q v • (F.op v * ρ * F.op v) :=
  rfl

/-- The eigenvalue `∑_v q_v s(v, w)` of `pauliMap F q` on `σ_w`. -/
def pauliEigen (q : V → ℂ) (w : V) : ℂ :=
  ∑ v, q v * F.sign v w

/-- `pauliMap F q` is diagonal on the basis: `σ_w ↦ (∑_v q_v s(v, w)) σ_w`. -/
theorem pauliMap_op (q : V → ℂ) (w : V) :
    pauliMap F q (F.op w) = pauliEigen F q w • F.op w := by
  simp only [pauliMap_apply, F.op_mul_op_mul_op, smul_smul, pauliEigen, Finset.sum_smul]

/-- A Pauli channel is the `pauliMap` of its probabilities. -/
theorem map_pauliMixture_eq {p : V → ℝ} (hp : ∀ v, 0 ≤ p v) (ρ : Matrix n n ℂ) :
    (F.pauliMixture p).map ρ = pauliMap F (fun v ↦ (p v : ℂ)) ρ :=
  F.map_pauliMixture hp ρ

/-- The quasi-probabilities of the inverse of a Pauli channel with eigenvalues `λ`:
`q_v = |V|⁻¹ ∑_w λ_w⁻¹ conj(s(v, w))`. -/
noncomputable def invCoeff (lam : V → ℂ) (v : V) : ℂ :=
  (Fintype.card V : ℂ)⁻¹ * ∑ w, (lam w)⁻¹ * star (F.sign v w)

/-- The eigenvalues of the map with the inverse coefficients are the inverse eigenvalues. -/
theorem pauliEigen_invCoeff [Nonempty n] (lam : V → ℂ) (w : V) :
    pauliEigen F (invCoeff F lam) w = (lam w)⁻¹ := by
  have hV : (Fintype.card V : ℂ) ≠ 0 := F.cardV_ne_zero
  simp only [pauliEigen, invCoeff, Finset.sum_mul, mul_assoc]
  rw [← Finset.mul_sum, Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have h : ∀ x, ∑ v, star (F.sign v x) * F.sign v w =
      if w = x then (Fintype.card V : ℂ) else 0 := fun x ↦ by
    rw [← F.sum_sign_mul_star w x]
    exact Finset.sum_congr rfl fun v _ ↦ mul_comm _ _
  simp only [h, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  field_simp

/-- **Exact inversion of a Pauli channel** (Temme–Bravyi–Gambetta). If all eigenvalues `λ_w` of
the Pauli channel `E_p` are nonzero, the quasi-probability map with coefficients
`q = invCoeff F λ` undoes it: `∑_v q_v σ_v E_p(ρ) σ_v = ρ` for every `ρ`. -/
theorem pauliMap_invCoeff_comp [Nonempty n] {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hlam : ∀ w, F.eigenvalue p w ≠ 0) :
    pauliMap F (invCoeff F (F.eigenvalue p)) ∘ₗ (F.pauliMixture p).map = LinearMap.id := by
  refine LinearMap.ext_on_range F.span_range_op fun w ↦ ?_
  rw [LinearMap.comp_apply, F.map_pauliMixture_op hp, map_smul, pauliMap_op, pauliEigen_invCoeff,
    smul_smul, mul_inv_cancel₀ (hlam w), one_smul, LinearMap.id_apply]

/-- The inverse also works on the other side: `E_p(∑_v q_v σ_v ρ σ_v) = ρ`. -/
theorem comp_pauliMap_invCoeff [Nonempty n] {p : V → ℝ} (hp : ∀ v, 0 ≤ p v)
    (hlam : ∀ w, F.eigenvalue p w ≠ 0) :
    (F.pauliMixture p).map ∘ₗ pauliMap F (invCoeff F (F.eigenvalue p)) = LinearMap.id := by
  refine LinearMap.ext_on_range F.span_range_op fun w ↦ ?_
  rw [LinearMap.comp_apply, pauliMap_op, pauliEigen_invCoeff, map_smul,
    F.map_pauliMixture_op hp, smul_smul, inv_mul_cancel₀ (hlam w), one_smul, LinearMap.id_apply]

/-- The `pauliMap` is a combination of the unitary channels `ρ ↦ σ_v ρ σ_v`. -/
theorem pauliMap_eq_sum_single (q : V → ℂ) (ρ : Matrix n n ℂ) :
    pauliMap F q ρ = ∑ v, q v • (KrausFamily.single (F.op v)).map ρ := by
  simp only [pauliMap_apply, KrausFamily.map_single, F.conjTranspose_op]

/-- The sign of conjugating the identity element of the basis is `1`. -/
private theorem sign_eq_one [Nonempty n] {v₀ : V} (h₀ : F.op v₀ = 1) (u : V) :
    F.sign u v₀ = 1 := by
  have h := F.op_mul_op_mul_op u v₀
  rw [h₀, Matrix.mul_one, F.op_mul_self] at h
  obtain ⟨i⟩ := ‹Nonempty n›
  have := congr_fun (congr_fun h i) i
  simpa using this.symm

/-- **The cost of inverting a Pauli channel is at least `1`**: the inverse coefficients of a
Pauli channel with a probability distribution sum to `1`, so `∑_v |q_v| ≥ 1`, with equality
only for a quasi-probability that is a true probability. -/
theorem sum_invCoeff [Nonempty n] {v₀ : V} (h₀ : F.op v₀ = 1) {p : V → ℝ}
    (hsum : ∑ v, p v = 1) : ∑ v, invCoeff F (F.eigenvalue p) v = 1 := by
  have h1 : F.eigenvalue p v₀ = 1 := by
    simp only [HermitianErrorBasis.eigenvalue, sign_eq_one F h₀, mul_one]
    exact_mod_cast hsum
  have h2 := pauliEigen_invCoeff F (F.eigenvalue p) v₀
  simp only [pauliEigen, sign_eq_one F h₀, mul_one, h1, inv_one] at h2
  exact h2

theorem one_le_gamma_invCoeff [Nonempty n] {v₀ : V} (h₀ : F.op v₀ = 1) {p : V → ℝ}
    (hsum : ∑ v, p v = 1) : 1 ≤ ∑ v, ‖invCoeff F (F.eigenvalue p) v‖ := by
  have := norm_sum_le Finset.univ (invCoeff F (F.eigenvalue p))
  rwa [sum_invCoeff F h₀ hsum, norm_one] at this

end PauliInverse

/-! ### The depolarizing channel -/

section Depolarizing

/-- The shrinking factor `λ = 1 - 4p/3` of the depolarizing channel `D_p`. -/
noncomputable def depolLam (p : ℝ) : ℝ :=
  1 - 4 * p / 3

/-- The weight of the identity in the inverse of `D_p`: `a = (1 + 3/λ)/4`. -/
noncomputable def depolA (p : ℝ) : ℝ :=
  (1 + 3 / depolLam p) / 4

/-- The weight of each of `X`, `Y`, `Z` in the inverse of `D_p`: `b = (1 - 1/λ)/4`, negative for
`0 < p < 3/4`. -/
noncomputable def depolB (p : ℝ) : ℝ :=
  (1 - 1 / depolLam p) / 4

/-- The inverse of the depolarizing channel as a quasi-probability combination of Pauli
conjugations: `D_p⁻¹(ρ) = a ρ + b (X ρ X + Y ρ Y + Z ρ Z)`. -/
noncomputable def depolInverse (p : ℝ) (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    Matrix (ZMod 2) (ZMod 2) ℂ :=
  (depolA p : ℂ) • ρ +
    (depolB p : ℂ) • (pauliX * ρ * pauliX + pauliY * ρ * pauliY + pauliZ * ρ * pauliZ)

/-- `D_p⁻¹(σ) = λ⁻¹ σ + ((1 - λ⁻¹)/2) tr(σ) I`. -/
theorem depolInverse_eq {p : ℝ} (hlam : depolLam p ≠ 0) (σ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    depolInverse p σ = ((depolLam p)⁻¹ : ℂ) • σ +
      (((1 - (depolLam p)⁻¹) / 2 : ℂ) * σ.trace) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  rw [depolInverse, pauli_twirl_sum, depolA, depolB]
  have hlam' : (depolLam p : ℂ) ≠ 0 := by exact_mod_cast hlam
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

theorem map_depolarizingChannel_eq {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) :
    (depolarizingChannel p).map ρ = (depolLam p : ℂ) • ρ +
      (((1 - depolLam p) / 2 : ℂ) * ρ.trace) • (1 : Matrix (ZMod 2) (ZMod 2) ℂ) := by
  rw [map_depolarizingChannel' hp hp1, depolLam]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  ring

/-- **Exact inverse of the depolarizing channel** (Temme–Bravyi–Gambetta), for `p ≠ 3/4`:
`D_p⁻¹(D_p(ρ)) = ρ`. -/
theorem depolInverse_map {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hlam : depolLam p ≠ 0)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) : depolInverse p ((depolarizingChannel p).map ρ) = ρ := by
  have htr : ((depolarizingChannel p).map ρ).trace = ρ.trace :=
    KrausFamily.trace_map (isTP_depolarizingChannel hp hp1) ρ
  have hlam' : (depolLam p : ℂ) ≠ 0 := by exact_mod_cast hlam
  rw [depolInverse_eq hlam, htr, map_depolarizingChannel_eq hp hp1]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- And `D_p(D_p⁻¹(ρ)) = ρ`. -/
theorem map_depolInverse {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1) (hlam : depolLam p ≠ 0)
    (ρ : Matrix (ZMod 2) (ZMod 2) ℂ) : (depolarizingChannel p).map (depolInverse p ρ) = ρ := by
  have hlam' : (depolLam p : ℂ) ≠ 0 := by exact_mod_cast hlam
  have htr : (depolInverse p ρ).trace = ρ.trace := by
    rw [depolInverse_eq hlam, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.trace_one]
    simp only [ZMod.card, smul_eq_mul]
    push_cast
    field_simp
    ring
  rw [map_depolarizingChannel_eq hp hp1, htr, depolInverse_eq hlam]
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  push_cast
  field_simp
  ring

/-- The inverse of `D_p` has the quasi-probability representation with the unitary channels
`I, X, Y, Z` and coefficients `(a, b, b, b)`. -/
theorem isQuasiProbRep_depolInverse (p : ℝ) :
    IsQuasiProbRep (depolInverse p) (fun v ↦ KrausFamily.single (qubitPauli v))
      ![depolA p, depolB p, depolB p, depolB p] := by
  intro ρ
  simp only [Fin.sum_univ_four, KrausFamily.map_single, depolInverse, qubitPauli]
  simp [pauliX_conjTranspose, pauliY_conjTranspose, pauliZ_conjTranspose, smul_add, add_assoc]

/-- The coefficients sum to `1` (the inverse is trace preserving). -/
theorem depolA_add_three_depolB (p : ℝ) : depolA p + 3 * depolB p = 1 := by
  rw [depolA, depolB]
  ring

/-- **The PEC cost of the depolarizing channel**: for `0 ≤ p < 3/4`,
`γ = |a| + 3|b| = (3 + 2p)/(3 - 4p) = 1 + 6p/(3 - 4p)`, which is `1 + 2p + O(p²)`. With the
parametrization `ρ ↦ (1 - p') ρ + p' I/2` (`p' = 4p/3`) this is `(1 + p'/2)/(1 - p')`. -/
theorem gamma_depolInverse {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) :
    gamma ![depolA p, depolB p, depolB p, depolB p] = (3 + 2 * p) / (3 - 4 * p) := by
  have hlam : 0 < depolLam p := by rw [depolLam]; linarith
  have hlam1 : depolLam p ≤ 1 := by rw [depolLam]; linarith
  have ha : 0 ≤ depolA p := by rw [depolA]; positivity
  have hb : depolB p ≤ 0 := by
    rw [depolB]
    have : 1 ≤ 1 / depolLam p := by rw [le_div_iff₀ hlam]; linarith
    linarith
  simp only [gamma, Fin.sum_univ_four, Matrix.cons_val, abs_of_nonneg ha, abs_of_nonpos hb]
  rw [depolA, depolB, depolLam] at *
  have h3 : (3 : ℝ) - 4 * p ≠ 0 := by linarith
  field_simp
  ring

/-- The cost of mitigating `L` depolarizing gates grows at most exponentially in the expected
number of errors: `γ^L ≤ e^{6pL/(3 - 4p)}`. -/
theorem gamma_depolInverse_pow_le {p : ℝ} (hp : 0 ≤ p) (hp34 : p < 3 / 4) (L : ℕ) :
    gamma ![depolA p, depolB p, depolB p, depolB p] ^ L ≤
      Real.exp (6 * p * L / (3 - 4 * p)) := by
  rw [gamma_depolInverse hp hp34]
  have h3 : 0 < 3 - 4 * p := by linarith
  have h1 : (3 + 2 * p) / (3 - 4 * p) = 1 + 6 * p / (3 - 4 * p) := by
    have h3' : (3 : ℝ) - 4 * p ≠ 0 := ne_of_gt h3
    rw [one_add_div h3']
    congr 1
    ring
  have h0 : 0 ≤ (3 + 2 * p) / (3 - 4 * p) := by positivity
  calc ((3 + 2 * p) / (3 - 4 * p)) ^ L ≤ Real.exp (6 * p / (3 - 4 * p)) ^ L := by
        gcongr
        rw [h1]
        linarith [Real.add_one_le_exp (6 * p / (3 - 4 * p))]
    _ = Real.exp (6 * p * L / (3 - 4 * p)) := by
        rw [← Real.exp_nat_mul]
        congr 1
        ring

end Depolarizing

/-! ### Zero-noise (Richardson) extrapolation -/

section Richardson

open Polynomial

variable {m : ℕ}

/-- The Richardson extrapolation weights for the noise scales `c_0, …, c_{m-1}`:
`w_j = ∏_{k ≠ j} c_k / (c_k - c_j)`, the values at `0` of the Lagrange basis polynomials. -/
noncomputable def richardsonWeight (c : Fin m → ℝ) (j : Fin m) : ℝ :=
  ∏ k ∈ Finset.univ.erase j, c k / (c k - c j)

/-- The Richardson weights are the values at `0` of the Lagrange basis polynomials. -/
theorem eval_zero_lagrangeBasis (c : Fin m → ℝ) (j : Fin m) :
    (Lagrange.basis Finset.univ c j).eval 0 = richardsonWeight c j := by
  rw [Lagrange.basis, Polynomial.eval_prod]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Lagrange.basisDivisor, eval_mul, eval_C, eval_sub, eval_X, eval_C, ← neg_sub (c k) (c j),
    inv_neg]
  ring

/-- **Richardson extrapolation is exact on polynomials** (Temme–Bravyi–Gambetta; Li–Benjamin):
if the expectation value depends polynomially on the noise scale with degree `< m`, the
combination `∑_j w_j E(c_j)` of its values at `m` distinct scales is its zero-noise value. -/
theorem richardson_exact {c : Fin m → ℝ} (hc : Function.Injective c) {P : ℝ[X]}
    (hP : P.degree < m) : ∑ j, richardsonWeight c j * P.eval (c j) = P.eval 0 := by
  have h := Lagrange.eq_interpolate (s := Finset.univ) (v := c) (fun _ _ _ _ h ↦ hc h)
    (f := P) (by simpa using hP)
  conv_rhs => rw [h]
  rw [Lagrange.interpolate_apply, eval_finsetSum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, eval_zero_lagrangeBasis, mul_comm]

/-- The Richardson weights sum to `1`. -/
theorem sum_richardsonWeight (hm : 0 < m) {c : Fin m → ℝ} (hc : Function.Injective c) :
    ∑ j, richardsonWeight c j = 1 := by
  have h := richardson_exact hc (P := 1)
    (by rw [degree_one]; exact_mod_cast hm)
  simpa using h

/-- The Richardson weights kill the powers `c^k` for `1 ≤ k < m`: the terms of order
`λ, …, λ^{m-1}` of the noise dependence cancel. -/
theorem sum_richardsonWeight_mul_pow {c : Fin m → ℝ} (hc : Function.Injective c) {k : ℕ}
    (hk : 1 ≤ k) (hkm : k < m) : ∑ j, richardsonWeight c j * c j ^ k = 0 := by
  have h := richardson_exact hc (P := X ^ k)
    (by rw [degree_X_pow]; exact_mod_cast hkm)
  simpa [zero_pow (Nat.one_le_iff_ne_zero.mp hk)] using h

/-- The Richardson weights depend only on the ratios of the noise scales. -/
theorem richardsonWeight_smul (c : Fin m → ℝ) {t : ℝ} (ht : t ≠ 0) :
    richardsonWeight (fun j ↦ t * c j) = richardsonWeight c := by
  funext j
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [← mul_sub, mul_div_mul_left _ _ ht]

/-- **The error of Richardson extrapolation.** If the expectation value `f` differs from a
polynomial `P` of degree `< m` with the same zero-noise value by at most `M |x|^m` at the
nodes, the extrapolation error is at most `M ∑_j |w_j| |c_j|^m`. -/
theorem richardson_error_le {c : Fin m → ℝ} (hc : Function.Injective c) {f : ℝ → ℝ} {P : ℝ[X]}
    (hP : P.degree < m) (hf0 : f 0 = P.eval 0) {M : ℝ}
    (hM : ∀ j, |f (c j) - P.eval (c j)| ≤ M * |c j| ^ m) :
    |∑ j, richardsonWeight c j * f (c j) - f 0| ≤
      M * ∑ j, |richardsonWeight c j| * |c j| ^ m := by
  have h : ∑ j, richardsonWeight c j * f (c j) - f 0 =
      ∑ j, richardsonWeight c j * (f (c j) - P.eval (c j)) := by
    rw [hf0, ← richardson_exact hc hP, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [abs_mul]
  calc |richardsonWeight c j| * |f (c j) - P.eval (c j)| ≤
      |richardsonWeight c j| * (M * |c j| ^ m) :=
        mul_le_mul_of_nonneg_left (hM j) (abs_nonneg _)
    _ = M * (|richardsonWeight c j| * |c j| ^ m) := by ring

/-- The Taylor polynomial `∑_{k ≤ n} f^{(k)}(0) x^k / k!` of `f` within `s` at `0`. -/
noncomputable def taylorPoly (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) : ℝ[X] :=
  ∑ k ∈ Finset.range (n + 1), C (iteratedDerivWithin k f s 0 / k !) * X ^ k

theorem eval_taylorPoly (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) (x : ℝ) :
    (taylorPoly f s n).eval x = taylorWithinEval f n s 0 x := by
  rw [taylorPoly, eval_finsetSum, taylor_within_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [eval_mul, eval_C, eval_pow, eval_X, smul_eq_mul, sub_zero]
  ring

theorem degree_taylorPoly_lt (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) :
    (taylorPoly f s n).degree < (n + 1 : ℕ) := by
  rw [taylorPoly, ← mem_degreeLT]
  refine Submodule.sum_mem _ fun k hk ↦ mem_degreeLT.mpr ?_
  exact (degree_C_mul_X_pow_le k _).trans_lt (Nat.cast_lt.mpr (Finset.mem_range.mp hk))

theorem eval_zero_taylorPoly (f : ℝ → ℝ) (s : Set ℝ) (n : ℕ) :
    (taylorPoly f s n).eval 0 = f 0 := by
  rw [taylorPoly, eval_finsetSum, Finset.sum_range_succ']
  simp

/-- **Richardson extrapolation for a smooth noise dependence.** If `f` is `n + 1` times
continuously differentiable on `[0, Λ]` with `|f^{(n+1)}| ≤ C` there, then extrapolating from
`n + 1` distinct noise scales `c_j ∈ [0, Λ]` has error at most
`(C / n!) ∑_j |w_j| c_j^{n+1}`. For scales `c_j = λ r_j` this is `O(λ^{n+1})`, since the weights
depend only on the `r_j` (`richardsonWeight_smul`). -/
theorem richardson_taylor_error_le {n : ℕ} {c : Fin (n + 1) → ℝ} (hc : Function.Injective c)
    {Λ : ℝ} (hΛ : 0 ≤ Λ) (hnode : ∀ j, c j ∈ Set.Icc 0 Λ) {f : ℝ → ℝ}
    (hf : ContDiffOn ℝ (n + 1) f (Set.Icc 0 Λ)) {C : ℝ}
    (hC : ∀ y ∈ Set.Icc 0 Λ, ‖iteratedDerivWithin (n + 1) f (Set.Icc 0 Λ) y‖ ≤ C) :
    |∑ j, richardsonWeight c j * f (c j) - f 0| ≤
      C / n ! * ∑ j, |richardsonWeight c j| * |c j| ^ (n + 1) := by
  refine richardson_error_le hc (degree_taylorPoly_lt f (Set.Icc 0 Λ) n)
    (eval_zero_taylorPoly f _ n).symm fun j ↦ ?_
  have h := taylor_mean_remainder_bound hΛ hf (hnode j) hC
  rw [eval_taylorPoly, ← Real.norm_eq_abs]
  rw [sub_zero] at h
  refine h.trans (le_of_eq ?_)
  rw [abs_of_nonneg (hnode j).1]
  ring

/-- **Exact zero-noise extrapolation for global depolarizing noise.** If each of `L` gates is
followed by depolarizing noise of strength `t`, the expectation value is `(1 - t)^L E`, a
polynomial of degree `L` in `t`; Richardson extrapolation from any `L + 1` distinct noise
strengths recovers the ideal value `E` exactly. -/
theorem richardson_exact_depolarizing {L : ℕ} {c : Fin (L + 1) → ℝ} (hc : Function.Injective c)
    (E : ℝ) : ∑ j, richardsonWeight c j * ((1 - c j) ^ L * E) = E := by
  have hdeg : (C E * (1 - X) ^ L : ℝ[X]).degree < (L + 1 : ℕ) := by
    refine (degree_le_of_natDegree_le ?_).trans_lt (by exact_mod_cast Nat.lt_succ_self L)
    refine (natDegree_C_mul_le _ _).trans ((natDegree_pow_le).trans ?_)
    have : (1 - X : ℝ[X]).natDegree ≤ 1 :=
      (natDegree_sub_le _ _).trans (by simp)
    calc L * (1 - X : ℝ[X]).natDegree ≤ L * 1 := Nat.mul_le_mul_left L this
      _ = L := mul_one L
  have h := richardson_exact hc hdeg
  simpa [mul_comm] using h

/-- **The two-point (linear) extrapolation** from the noise scales `t` and `r t`:
`(r E(t) - E(r t)) / (r - 1) = E(0)` when `E` is affine in the noise. -/
theorem richardson_two_point {P : ℝ[X]} (hP : P.degree ≤ 1) {r t : ℝ} (hr : r ≠ 1) :
    (r * P.eval t - P.eval (r * t)) / (r - 1) = P.eval 0 := by
  rw [eq_X_add_C_of_degree_le_one hP]
  simp only [eval_add, eval_mul, eval_C, eval_X]
  have hr' : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  field_simp
  ring

end Richardson

/-! ### Symmetry verification -/

section Symmetry

variable {n : Type} [Fintype n]

/-- **Symmetry verification** (Bonet-Monroig–Sagastizabal–Singh–O'Brien; McArdle–Yuan–Benjamin).
Let `Π` be the (Hermitian) projector onto a symmetry sector containing the ideal state `ψ`, and
let the noise have Kraus operators `E_i` with `Π E_i ψ = c_i ψ`; errors that break the symmetry
have `c_i = 0`. Then postselecting on the symmetry gives
`Π E(|ψ⟩⟨ψ|) Π = (∑_i |c_i|²) |ψ⟩⟨ψ|`: after renormalization the ideal state exactly, with
acceptance probability `∑_i |c_i|² ‖ψ‖²`. -/
theorem symmetry_postselect {Pi : Matrix n n ℂ} (hPi : Piᴴ = Pi) {ψ : n → ℂ}
    {K : KrausFamily n n} (c : K.Index → ℂ) (hK : ∀ i, Pi *ᵥ (K.op i *ᵥ ψ) = c i • ψ) :
    Pi * K.map (vecMulVec ψ (star ψ)) * Pi = (∑ i, c i * star (c i)) • vecMulVec ψ (star ψ) := by
  rw [KrausFamily.map_apply, Matrix.mul_sum, Matrix.sum_mul, Finset.sum_smul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hstar : star (K.op i *ᵥ ψ) ᵥ* Pi = star (c i • ψ) := by
    calc star (K.op i *ᵥ ψ) ᵥ* Pi = star (K.op i *ᵥ ψ) ᵥ* Piᴴ := by rw [hPi]
      _ = star (Pi *ᵥ (K.op i *ᵥ ψ)) := (star_mulVec _ _).symm
      _ = star (c i • ψ) := by rw [hK i]
  have h1 : K.op i * vecMulVec ψ (star ψ) * (K.op i)ᴴ =
      vecMulVec (K.op i *ᵥ ψ) (star (K.op i *ᵥ ψ)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, star_mulVec]
  rw [h1, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hK i, hstar, star_smul, smul_vecMulVec,
    vecMulVec_smul, smul_smul]

/-- After postselection, the mitigated expectation value of any observable is the ideal one. -/
theorem symmetry_expectation {Pi : Matrix n n ℂ} (hPi : Piᴴ = Pi) {ψ : n → ℂ}
    {K : KrausFamily n n} (c : K.Index → ℂ) (hK : ∀ i, Pi *ᵥ (K.op i *ᵥ ψ) = c i • ψ)
    (hacc : ∑ i, c i * star (c i) ≠ 0) (O : Matrix n n ℂ) :
    (O * (Pi * K.map (vecMulVec ψ (star ψ)) * Pi)).trace /
        (Pi * K.map (vecMulVec ψ (star ψ)) * Pi).trace =
      (O * vecMulVec ψ (star ψ)).trace / (vecMulVec ψ (star ψ)).trace := by
  rw [symmetry_postselect hPi c hK, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, mul_div_mul_left _ _ hacc]

end Symmetry

end ErrorMitigation
