/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagicQudit.Main
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive

/-!
# A fidelity gap: Wigner-negative states that cannot be distilled

The converse of Veitch–Ferrie–Gross–Emerson (New J. Phys. 14, 113011 (2012), arXiv:1201.1256)
conjectures (Section V) that every qudit state with a negative discrete Wigner function is
distillable by stabilizer operations. Luo (arXiv:2611.41046, unrefereed) claims a
counterexample for odd `d ≥ 5`. This file verifies that claim in Lean. The Wigner-negative
state `σ` of `FTQCLean.Quantum.BoundMagicQudit.Example` is not distillable: for every
target `ψ` that is not an eigenvector of a nontrivial Weyl operator there is `ε > 0` such
that every operator `X` produced from copies of `σ` by stabilizer operations has
`Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X` (`wigner_negative_fidelity_gap`), with distillation in the
asymptotic sense of VFGE. The `d = 3` case is out of scope.

The proof gives an explicit bound and needs no compactness. With `μ = max_{u ≠ 0} |⟨ψ|W_u|ψ⟩|`:

* a PPT Weyl channel puts weight at most `1/2` on each label (`IsPPTWeyl.le_half`, from the Choi
  functional on the test matrix `witness`);
* two unit vectors satisfy `|⟨a,x⟩|² + |⟨b,x⟩|² ≤ (1 + |⟨a,b⟩|) ‖x‖²` (`two_vector_bound`);
* a probability vector with weights at most `1/2` averages pairwise-bounded values to at most
  half the pair bound (`sum_mul_le_half`);
* hence `Re ⟨ψ|ρ|ψ⟩ ≤ (1 + μ)/2` on `B_n` (`re_fidelity_le_of_mem_boundSet`), and on the cone
  of reachable operators (`Reach.re_fidelity_le`); `μ < 1` when `ψ` is not a Weyl eigenvector
  (`exists_overlap_lt_one`).

## What is not proved

* Targets that are Weyl eigenvectors but not stabilizer states (possible for composite `d` or
  several qudits) are not covered; arXiv:2611.41046 reduces general targets to one qudit, and
  that reduction is not formalized.
* For a PPT Weyl channel the weight of each label is in fact at most `1/d^n`; only `1/2` is
  proved, which is what the gap needs.
-/

open Matrix
open scoped ComplexOrder InnerProductSpace
open BoundMagic

namespace BoundMagicQudit

section InnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Two unit vectors**: `|⟨a,x⟩|² + |⟨b,x⟩|² ≤ (1 + |⟨a,b⟩|) ‖x‖²`. -/
theorem two_vector_bound {a b : E} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (x : E) :
    ‖⟪a, x⟫_ℂ‖ ^ 2 + ‖⟪b, x⟫_ℂ‖ ^ 2 ≤ (1 + ‖⟪a, b⟫_ℂ‖) * ‖x‖ ^ 2 := by
  set α := ⟪a, x⟫_ℂ
  set β := ⟪b, x⟫_ℂ
  set S := ‖α‖ ^ 2 + ‖β‖ ^ 2
  set z : E := α • a + β • b
  have hzx : ⟪z, x⟫_ℂ = (S : ℂ) := by
    simp only [z, inner_add_left, inner_smul_left, S]
    change (starRingEnd ℂ) α * α + (starRingEnd ℂ) β * β = _
    rw [Complex.conj_mul', Complex.conj_mul']
    push_cast; ring
  set m := ‖⟪a, b⟫_ℂ‖
  have hS0 : 0 ≤ S := by positivity
  have hαβ : 2 * (‖α‖ * ‖β‖) ≤ S := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
  have hz : ‖z‖ ^ 2 ≤ S * (1 + m) := by
    have h1 : ‖z‖ ^ 2 = ‖α • a‖ ^ 2 + 2 * (⟪α • a, β • b⟫_ℂ).re + ‖β • b‖ ^ 2 :=
      @norm_add_sq ℂ _ _ _ _ _ _
    have h2 : (⟪α • a, β • b⟫_ℂ).re ≤ ‖α‖ * ‖β‖ * m := by
      refine (Complex.re_le_norm _).trans ?_
      rw [inner_smul_left, inner_smul_right, norm_mul, norm_mul, Complex.norm_conj]
      ring_nf; rfl
    rw [h1, norm_smul, norm_smul, ha, hb]
    have hm : 0 ≤ m := norm_nonneg _
    nlinarith
  have hcs : S ≤ ‖z‖ * ‖x‖ := by
    have := norm_inner_le_norm (𝕜 := ℂ) z x
    rwa [hzx, Complex.norm_real, Real.norm_of_nonneg hS0] at this
  have hS2 : S ^ 2 ≤ S * (1 + m) * ‖x‖ ^ 2 := by
    calc S ^ 2 ≤ (‖z‖ * ‖x‖) ^ 2 := pow_le_pow_left₀ hS0 hcs 2
      _ = ‖z‖ ^ 2 * ‖x‖ ^ 2 := by ring
      _ ≤ S * (1 + m) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right hz (by positivity)
  rcases hS0.eq_or_lt with h | h
  · rw [← h]; positivity
  · nlinarith

end InnerProduct

/-- **A weighted average with weights at most one half**: if `p` is a probability vector with
`p v ≤ 1/2` and `f v + f w ≤ B` for `v ≠ w`, then `∑ p v f v ≤ B/2`. -/
theorem sum_mul_le_half {α : Type*} [Fintype α] {p f : α → ℝ}
    (hp0 : ∀ v, 0 ≤ p v) (hp1 : ∑ v, p v = 1) (hph : ∀ v, p v ≤ 1 / 2)
    {B : ℝ} (hf : ∀ v w, v ≠ w → f v + f w ≤ B) : ∑ v, p v * f v ≤ B / 2 := by
  classical
  have hne : (Finset.univ : Finset α).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    rw [h, Finset.sum_empty] at hp1
    norm_num at hp1
  obtain ⟨v, -, hv⟩ := Finset.exists_max_image Finset.univ f hne
  have hsplit : ∑ w, p w * f w = p v * f v + ∑ w ∈ Finset.univ.erase v, p w * f w :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  have hsplit' : ∑ w, p w = p v + ∑ w ∈ Finset.univ.erase v, p w :=
    (Finset.add_sum_erase _ _ (Finset.mem_univ v)).symm
  by_cases hB : f v ≤ B / 2
  · calc ∑ w, p w * f w ≤ ∑ w, p w * (B / 2) :=
          Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left ((hv w (by simp)).trans hB)
            (hp0 w)
      _ = B / 2 := by rw [← Finset.sum_mul, hp1, one_mul]
  · push Not at hB
    have hrest : ∑ w ∈ Finset.univ.erase v, p w * f w ≤
        (∑ w ∈ Finset.univ.erase v, p w) * (B - f v) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun w hw => mul_le_mul_of_nonneg_left ?_ (hp0 w)
      have := hf v w (Finset.ne_of_mem_erase hw).symm
      linarith
    rw [hsplit]
    have hpv := hph v
    have hrest' : ∑ w ∈ Finset.univ.erase v, p w = 1 - p v := by linarith
    rw [hrest'] at hrest
    nlinarith

/-! ### PPT Weyl channels put weight at most one half on each label -/

variable {d : ℕ} [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem choiFun_weylChannel (p : Lab d ι → ℝ) (A : Op d ι) :
    choiFun (fun X : Op d ι => (weylChannel p X)ᵀ) A =
      ∑ w, (p w : ℂ) * choiFun (fun X : Op d ι => (weyl w * X * (weyl w)ᴴ)ᵀ) A := by
  simp only [choiFun, weylChannel, transpose_sum, transpose_smul,
    Matrix.sum_mul, Matrix.sum_apply, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  rw [eq_comm, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

/-- The squared Frobenius norm. -/
noncomputable def fro (A : Op d ι) : ℝ := ∑ x, ∑ y, ‖A x y‖ ^ 2

theorem sum_sq_shift (A : Op d ι) (a : ι → ZMod d) :
    ∑ s, ∑ t, ‖A (s + a) t‖ ^ 2 = fro A :=
  Fintype.sum_equiv (Equiv.addRight a) _ _ fun _ => rfl

/-- `Re ⟨vec A| J |vec A⟩ ≤ ‖A‖²` for the Choi matrix `J` of `X ↦ (W_w X W_w†)ᵀ`. -/
theorem re_choiFun_weyl_le (w : Lab d ι) (A : Op d ι) :
    (choiFun (fun X : Op d ι => (weyl w * X * (weyl w)ᴴ)ᵀ) A).re ≤ fro A := by
  simp only [choiFun, choiFun_entry, Complex.re_sum]
  calc ∑ s, ∑ t, (star (A (t + w.1) s) * chi (w.2 ⬝ᵥ (s - t)) * A (s + w.1) t).re
      ≤ ∑ s, ∑ t, (‖A (t + w.1) s‖ ^ 2 + ‖A (s + w.1) t‖ ^ 2) / 2 := by
        refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun t _ => ?_
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, norm_mul, norm_star, norm_chi, mul_one]
        nlinarith [sq_nonneg (‖A (t + w.1) s‖ - ‖A (s + w.1) t‖)]
    _ = fro A := by
        have h2 : ∑ s, ∑ t, ‖A (t + w.1) s‖ ^ 2 = fro A := by
          rw [Finset.sum_comm]; exact sum_sq_shift A w.1
        simp only [add_div, Finset.sum_add_distrib, ← Finset.sum_div, h2,
          sum_sq_shift]
        ring

theorem fro_witness (v : Lab d ι) {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀) :
    fro (witness v s₀ t₀) = 2 := by
  have hne : s₀ + v.1 ≠ t₀ + v.1 := fun h => hst (add_right_cancel h)
  have e : ∀ x y, ‖witness v s₀ t₀ x y‖ ^ 2 =
      (if x = s₀ + v.1 then if y = t₀ then 1 else 0 else 0) +
        (if x = t₀ + v.1 then if y = s₀ then 1 else 0 else 0) := by
    intro x y
    simp only [witness, Matrix.add_apply, Matrix.single_apply]
    by_cases h1 : x = s₀ + v.1 <;> by_cases h2 : y = t₀ <;>
      by_cases h3 : x = t₀ + v.1 <;> by_cases h4 : y = s₀ <;>
      simp_all [norm_chi, eq_comm]
  simp only [fro, e, Finset.sum_add_distrib]
  norm_num

/-- **A PPT Weyl channel puts weight at most one half on each label** (the Bell-diagonal Choi
state of a PPT channel has fidelity at most `1/d^n` with each maximally entangled state; the
bound `1/2` proved here is what the fidelity gap needs). -/
theorem IsPPTWeyl.le_half {p : Lab d ι → ℝ} (hp : IsPPTWeyl p) {s₀ t₀ : ι → ZMod d}
    (hst : s₀ ≠ t₀) (v : Lab d ι) : p v ≤ 1 / 2 := by
  have h0 := (choiFun_nonneg hp.ppt (witness v s₀ t₀))
  rw [choiFun_weylChannel] at h0
  have hre : 0 ≤ (∑ w, (p w : ℂ) *
      choiFun (fun X : Op d ι => (weyl w * X * (weyl w)ᴴ)ᵀ) (witness v s₀ t₀)).re :=
    (Complex.nonneg_iff.1 h0).1
  rw [Complex.re_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ v), choiFun_witness v hst]
    at hre
  have hrest : ∑ w ∈ Finset.univ.erase v, ((p w : ℂ) *
      choiFun (fun X : Op d ι => (weyl w * X * (weyl w)ᴴ)ᵀ) (witness v s₀ t₀)).re ≤
      ∑ w ∈ Finset.univ.erase v, p w * 2 := by
    refine Finset.sum_le_sum fun w _ => ?_
    rw [Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left ((re_choiFun_weyl_le w _).trans (fro_witness v hst).le)
      (hp.nonneg w)
  have hsum : ∑ w ∈ Finset.univ.erase v, p w = 1 - p v := by
    rw [← hp.sum_eq_one, ← Finset.add_sum_erase _ _ (Finset.mem_univ v)]; ring
  rw [← Finset.sum_mul, hsum] at hrest
  have hv : ((p v : ℂ) * -2).re = -2 * p v := by
    rw [Complex.re_ofReal_mul]; norm_num; ring
  rw [hv] at hre
  linarith

/-! ### The fidelity bound on `B_n` -/

section Vec

variable {n : Type*} [Fintype n]

theorem dot_eq_inner (a b : n → ℂ) :
    star a ⬝ᵥ b = ⟪WithLp.toLp 2 a, WithLp.toLp 2 b⟫_ℂ := by
  rw [EuclideanSpace.inner_toLp_toLp, dotProduct_comm]

theorem norm_toLp_sq (x : n → ℂ) : ‖WithLp.toLp 2 x‖ ^ 2 = (star x ⬝ᵥ x).re := by
  rw [dot_eq_inner, ← inner_self_eq_norm_sq (𝕜 := ℂ)]; rfl

theorem norm_toLp_of_unit {x : n → ℂ} (hx : star x ⬝ᵥ x = 1) : ‖WithLp.toLp 2 x‖ = 1 := by
  have h := norm_toLp_sq x
  rw [hx, Complex.one_re] at h
  have h0 := norm_nonneg (WithLp.toLp 2 x)
  nlinarith

theorem fidelity_vecMulVec (φ x : n → ℂ) :
    star φ ⬝ᵥ vecMulVec x (star x) *ᵥ φ = ((‖star φ ⬝ᵥ x‖ ^ 2 : ℝ) : ℂ) := by
  have h : star φ ⬝ᵥ vecMulVec x (star x) *ᵥ φ = (star φ ⬝ᵥ x) * star (star φ ⬝ᵥ x) := by
    simp only [dotProduct, mulVec, vecMulVec_apply, Finset.mul_sum, Finset.sum_mul, star_sum,
      star_mul', star_star, Pi.star_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [h, Complex.star_def, Complex.mul_conj']
  push_cast; rfl

end Vec

/-- **The fidelity bound on PPT Weyl outputs**: if `|⟨ψ|W_u|ψ⟩| ≤ μ` for every `u ≠ 0`, then
`Re ⟨ψ|E_p(ω)|ψ⟩ ≤ (1 + μ)/2` for every PPT Weyl channel `E_p` and every state `ω`. -/
theorem re_fidelity_le_of_mem_pptOutputs {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀)
    {ψ : (ι → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {μ : ℝ}
    (hμ : ∀ u : Lab d ι, u ≠ 0 → ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖ ≤ μ) {ρ : Op d ι}
    (hρ : ρ ∈ pptOutputs d ι) : (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ (1 + μ) / 2 := by
  obtain ⟨p, ω, hp, hω, rfl⟩ := hρ
  obtain ⟨m, x, hx⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.1 hω.1
  set φ : Lab d ι → (ι → ZMod d) → ℂ := fun v => (weyl v)ᴴ *ᵥ ψ
  have hφ1 : ∀ v, ‖WithLp.toLp 2 (φ v)‖ = 1 := fun v =>
    norm_toLp_of_unit (unit_conjTranspose_weyl_mulVec v hψ)
  have hpair : ∀ v w, v ≠ w → ‖star (φ v) ⬝ᵥ φ w‖ ≤ μ := by
    intro v w hvw
    have e : star (φ v) ⬝ᵥ φ w = chi (-((v.2 - w.2) ⬝ᵥ w.1)) * (star ψ ⬝ᵥ weyl (v - w) *ᵥ ψ) := by
      simp only [φ]
      rw [star_mulVec, conjTranspose_conjTranspose, ← dotProduct_mulVec, mulVec_mulVec,
        weyl_mul_conjTranspose_weyl, smul_mulVec, dotProduct_smul, smul_eq_mul]
    rw [e, norm_mul, norm_chi, one_mul]
    exact hμ _ (sub_ne_zero.2 hvw)
  have hinner : ∀ y : (ι → ZMod d) → ℂ,
      ∑ v, p v * ‖star (φ v) ⬝ᵥ y‖ ^ 2 ≤ (1 + μ) * (star y ⬝ᵥ y).re / 2 := by
    intro y
    refine sum_mul_le_half hp.nonneg hp.sum_eq_one (hp.le_half hst) fun v w hvw => ?_
    have := two_vector_bound (hφ1 v) (hφ1 w) (WithLp.toLp 2 y)
    rw [← dot_eq_inner, ← dot_eq_inner, ← dot_eq_inner, norm_toLp_sq] at this
    have hy : 0 ≤ (star y ⬝ᵥ y).re := by rw [← norm_toLp_sq]; positivity
    nlinarith [hpair v w hvw]
  have hF : ∀ v, star (φ v) ⬝ᵥ ω *ᵥ φ v = ∑ i, ((‖star (φ v) ⬝ᵥ x i‖ ^ 2 : ℝ) : ℂ) := by
    intro v
    rw [hx, Matrix.sum_mulVec, dotProduct_sum]
    exact Finset.sum_congr rfl fun i _ => fidelity_vecMulVec _ _
  have htr : ∑ i, (star (x i) ⬝ᵥ x i).re = 1 := by
    have := hω.2
    rw [hx, trace_sum] at this
    simp only [trace_vecMulVec, dotProduct_comm (x _)] at this
    rw [← Complex.re_sum, this, Complex.one_re]
  rw [fidelity_weylChannel, Complex.re_sum]
  calc ∑ v, ((p v : ℂ) * (star (φ v) ⬝ᵥ ω *ᵥ φ v)).re
      = ∑ i, ∑ v, p v * ‖star (φ v) ⬝ᵥ x i‖ ^ 2 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [hF, Complex.re_ofReal_mul, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.mul_sum]
    _ ≤ ∑ i, (1 + μ) * (star (x i) ⬝ᵥ x i).re / 2 :=
        Finset.sum_le_sum fun i _ => hinner (x i)
    _ = (1 + μ) / 2 := by
        rw [← Finset.sum_div, ← Finset.mul_sum, htr, mul_one]

/-- The fidelity bound extends to `B_n`. -/
theorem re_fidelity_le_of_mem_boundSet {s₀ t₀ : ι → ZMod d} (hst : s₀ ≠ t₀)
    {ψ : (ι → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {μ : ℝ}
    (hμ : ∀ u : Lab d ι, u ≠ 0 → ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖ ≤ μ) {ρ : Op d ι}
    (hρ : ρ ∈ boundSet d ι) : (star ψ ⬝ᵥ ρ *ᵥ ψ).re ≤ (1 + μ) / 2 := by
  have hlin : IsLinearMap ℝ fun ρ : Op d ι => (star ψ ⬝ᵥ ρ *ᵥ ψ).re := by
    constructor
    · intro X Y; simp [add_mulVec, dotProduct_add]
    · intro c X
      rw [← Complex.coe_smul, smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul,
        smul_eq_mul]
  exact convexHull_min (fun ρ hρ => re_fidelity_le_of_mem_pptOutputs hst hψ hμ hρ)
    (convex_halfSpace_le hlin _) hρ

/-- **Fidelity gap for stabilizer protocols**: every operator `X` reachable by stabilizer
operations from an input in `B` satisfies `Re ⟨ψ|X|ψ⟩ ≤ (1 + μ)/2 · Tr X`. -/
theorem Reach.re_fidelity_le {ι₀ : Type} [Fintype ι₀] [DecidableEq ι₀] {ρ₀ : Op d ι₀}
    (h₀ : ρ₀ ∈ boundSet d ι₀) {κ : Type} [Fintype κ] [DecidableEq κ] {X : Op d κ}
    (hX : Reach ρ₀ κ X) {s₀ t₀ : κ → ZMod d} (hst : s₀ ≠ t₀)
    {ψ : (κ → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) {μ : ℝ}
    (hμ : ∀ u : Lab d κ, u ≠ 0 → ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖ ≤ μ) :
    (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 + μ) / 2 * X.trace.re := by
  obtain ⟨c, hc, ρ, hρ, rfl⟩ := hX.isInCone h₀
  rw [trace_smul, trace_of_mem_boundSet hρ, smul_mulVec, dotProduct_smul, smul_eq_mul,
    smul_eq_mul, mul_one, Complex.re_ofReal_mul, Complex.ofReal_re, mul_comm _ c]
  exact mul_le_mul_of_nonneg_left (re_fidelity_le_of_mem_boundSet hst hψ hμ hρ) hc

/-- For a unit vector `ψ` that is not an eigenvector of a nontrivial Weyl operator, the overlaps
`|⟨ψ|W_u|ψ⟩|`, `u ≠ 0`, are bounded by some `μ < 1`. -/
theorem exists_overlap_lt_one {ψ : (ι → ZMod d) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1)
    (hmagic : ∀ u : Lab d ι, u ≠ 0 → ∀ c : ℂ, weyl u *ᵥ ψ ≠ c • ψ) :
    ∃ μ : ℝ, μ < 1 ∧ ∀ u : Lab d ι, u ≠ 0 → ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖ ≤ μ := by
  have hlt : ∀ u : Lab d ι, u ≠ 0 → ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖ < 1 := by
    intro u hu
    have hψ1 := norm_toLp_of_unit hψ
    have hW1 : ‖WithLp.toLp 2 (weyl u *ᵥ ψ)‖ = 1 := by
      apply norm_toLp_of_unit
      rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_mul_weyl, one_mulVec,
        hψ]
    have hle := norm_inner_le_norm (𝕜 := ℂ) (WithLp.toLp 2 ψ) (WithLp.toLp 2 (weyl u *ᵥ ψ))
    rw [hψ1, hW1, mul_one, ← dot_eq_inner] at hle
    refine lt_of_le_of_ne hle fun heq => ?_
    have h0 : WithLp.toLp 2 ψ ≠ 0 := fun h => by
      rw [h, norm_zero] at hψ1; exact zero_ne_one hψ1
    have h0' : WithLp.toLp 2 (weyl u *ᵥ ψ) ≠ 0 := fun h => by
      rw [h, norm_zero] at hW1; exact zero_ne_one hW1
    obtain ⟨r, -, hr⟩ := (norm_inner_eq_norm_iff (𝕜 := ℂ) h0 h0').1 (by
      rw [hψ1, hW1, mul_one, ← dot_eq_inner]; exact heq)
    rw [← WithLp.toLp_smul] at hr
    exact hmagic u hu r (WithLp.toLp_injective _ hr)
  classical
  by_cases hS : (Finset.univ.filter fun u : Lab d ι => u ≠ 0).Nonempty
  · refine ⟨(Finset.univ.filter fun u : Lab d ι => u ≠ 0).sup' hS
      fun u => ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖, ?_, fun u hu => ?_⟩
    · rw [Finset.sup'_lt_iff]
      intro u hu
      exact hlt u (Finset.mem_filter.1 hu).2
    · exact Finset.le_sup' (fun u => ‖star ψ ⬝ᵥ weyl u *ᵥ ψ‖)
        (Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩)
  · refine ⟨0, zero_lt_one, fun u hu => absurd ⟨u, ?_⟩ hS⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ u, hu⟩

/-- **A Wigner-negative state that cannot be distilled**: a Lean verification of Luo's claim
(arXiv:2611.41046, Section 4), for one-qudit targets that are not Weyl eigenvectors.

Veitch–Ferrie–Gross–Emerson (New J. Phys. 14, 113011 (2012), arXiv:1201.1256v4, Section V)
write: "it is not yet known whether every negatively represented state is distillable", and
"we conjecture this to be the case." Here "distillable" is their Section I.2 notion: some
stabilizer protocol reaches arbitrarily high fidelity with a non-stabilizer pure state.

Statement: for every odd `d ≥ 5` there is a single-qudit state `σ` with
`W_σ(0) = -1/(4d)` such that for every nonempty register `κ` and every unit vector `ψ` on it
that is not an eigenvector of a nontrivial Weyl operator, there is `ε > 0` with
`Re ⟨ψ|X|ψ⟩ ≤ (1 - ε) Tr X` for every operator `X` that stabilizer operations produce from any
number of copies of `σ`. So the fidelity of any (postselected, normalized) output with `ψ` stays
below `1 - ε`, whatever the protocol and the number of copies. -/
theorem wigner_negative_fidelity_gap (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∀ (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ] (ψ : (κ → ZMod d) → ℂ),
        star ψ ⬝ᵥ ψ = 1 → (∀ u : Lab d κ, u ≠ 0 → ∀ c : ℂ, weyl u *ᵥ ψ ≠ c • ψ) →
        ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d κ, Reach σ κ X →
          (star ψ ⬝ᵥ X *ᵥ ψ).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨σ, hσB, hσ, hW⟩ := exists_wigner_neg_mem_boundSet hodd h5
  have h1 : (1 : ZMod d) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_lt (N := d) (n := 1) one_pos (by omega)
  refine ⟨σ, hσ, hW, fun κ _ _ _ ψ hψ hmagic => ?_⟩
  obtain ⟨μ, hμ1, hμ⟩ := exists_overlap_lt_one hψ hmagic
  obtain ⟨i⟩ := ‹Nonempty κ›
  have hst : (0 : κ → ZMod d) ≠ Pi.single i 1 := fun h => h1 (by
    have := congrFun h i; simpa using this.symm)
  refine ⟨(1 - μ) / 2, by linarith, fun X hX => ?_⟩
  have := hX.re_fidelity_le hσB hst hψ hμ
  convert this using 2
  ring

/-- **The same with the explicit target `(|0⟩ + |1⟩)/√2`** (a magic state for prime `d`). -/
theorem wigner_negative_fidelity_gap_plus01 (hodd : Odd d) (h5 : 5 ≤ d) :
    ∃ σ : Op d Unit, IsState σ ∧ wigner σ 0 = -1 / (4 * d) ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ X : Op d Unit, Reach σ Unit X →
        (star plus01 ⬝ᵥ X *ᵥ plus01).re ≤ (1 - ε) * X.trace.re := by
  obtain ⟨σ, hσ, hW, h⟩ := wigner_negative_fidelity_gap hodd h5
  have h1 : (1 : ZMod d) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_lt (N := d) (n := 1) one_pos (by omega)
  have h2 : (2 : ZMod d) ≠ 0 := by
    simpa using ZMod.natCast_ne_zero_of_lt (N := d) (n := 2) two_pos (by omega)
  exact ⟨σ, hσ, hW, h Unit plus01 (unit_plus01 h1) (plus01_not_eigen h2)⟩

end BoundMagicQudit
