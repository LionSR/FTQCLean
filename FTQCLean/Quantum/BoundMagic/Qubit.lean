/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.BoundMagic.Flag

/-!
# PPT Pauli channels on one qubit land in the stabilizer octahedron

Theorem 1 (vi) of Kitzinger–Eisert–Kunjwal (arXiv:2611.34872), the inclusion `B_1 ⊆ STAB_1`
in Bloch form: every `ρ ∈ B_1` satisfies `|r_X| + |r_Y| + |r_Z| ≤ 1`, where
`r_P = tr(σ_P ρ)` are its Bloch coordinates. The set of such states is the stabilizer
octahedron (the paper's Preliminaries).

The paper's proof uses that a single-qubit PPT Pauli channel has eigenvalues with
`|λ_X| + |λ_Y| + |λ_Z| ≤ 1`, from the criterion of its Proposition 1. We prove the part of
Proposition 1 that is needed, without the Choi matrix: for a completely positive map `M` and
any matrix `A`, `∑_{s,t} (A† M(|s⟩⟨t|) A)_{st} = ∑_k |tr(A† K_k)|² ≥ 0`. With `M = T ∘ E_p`
and `A = σ_c` the left side is `2^n θ_c ∑_v p_v θ_v (-1)^{[v, c]}`, which is `4^n q_c` for the
error rates `q` of `T ∘ E_p` in the paper's Proposition 1.

## Main statements

* `BoundMagic.IsKraus.choiFunctional_nonneg`: the positivity of the functional above.
* `BoundMagic.IsPPTPauli.theta_mul_sum_nonneg`: `θ_c ∑_v p_v θ_v (-1)^{[v,c]} ≥ 0`
  (Proposition 1, "only if" direction).
* `BoundMagic.blochSum_le_one_of_mem_boundSet`: `ρ ∈ B_1` implies `∑_P |r_P| ≤ 1`.
-/

open Matrix
open scoped ComplexOrder

namespace BoundMagic

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ### A positivity functional for completely positive maps -/

/-- `∑_{s,t} (A† M(|s⟩⟨t|) A)_{st}`, which is `⟨vec A| J(M) |vec A⟩` for the Choi matrix
`J(M)`. -/
noncomputable def choiFunctional (M : QubitOp ι → QubitOp ι) (A : QubitOp ι) : ℂ :=
  ∑ s, ∑ t, (Aᴴ * M (Matrix.single s t 1) * A) s t

theorem IsKraus.choiFunctional_nonneg {M : QubitOp ι → QubitOp ι} (hM : IsKraus M) (A : QubitOp ι) :
    0 ≤ choiFunctional M A := by
  obtain ⟨r, K, hK⟩ := hM
  have key : ∀ i s t, (Aᴴ * (K i * Matrix.single s t 1 * (K i)ᴴ) * A : QubitOp ι) s t =
      (Aᴴ * K i : QubitOp ι) s s * star ((Aᴴ * K i : QubitOp ι) t t) := by
    intro i s t
    rw [show Aᴴ * (K i * Matrix.single s t 1 * (K i)ᴴ) * A =
      (Aᴴ * K i) * Matrix.single s t 1 * ((K i)ᴴ * A) by simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp [Matrix.mul_apply, conjTranspose_apply, star_sum, mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  have h : choiFunctional M A = ∑ i, (Aᴴ * K i).trace * star ((Aᴴ * K i).trace) := by
    calc choiFunctional M A
        = ∑ s, ∑ t, ∑ i, (Aᴴ * K i : QubitOp ι) s s * star ((Aᴴ * K i : QubitOp ι) t t) := by
          simp only [choiFunctional, hK, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply, key]
      _ = ∑ s, ∑ i, ∑ t, (Aᴴ * K i : QubitOp ι) s s * star ((Aᴴ * K i : QubitOp ι) t t) :=
          Finset.sum_congr rfl fun s _ => Finset.sum_comm
      _ = ∑ i, ∑ s, ∑ t, (Aᴴ * K i : QubitOp ι) s s * star ((Aᴴ * K i : QubitOp ι) t t) :=
          Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun i _ => by
          simp only [Matrix.trace, Matrix.diag, star_sum, Finset.sum_mul_sum]
  rw [h]
  exact Finset.sum_nonneg fun i _ => by
    rw [Complex.star_def, Complex.mul_conj]; exact_mod_cast Complex.normSq_nonneg _

theorem sum_mul_single_mul_apply (P Q : QubitOp ι) :
    ∑ s, ∑ t, (P * Matrix.single t s (1 : ℂ) * Q : QubitOp ι) s t = (P * Qᵀ).trace := by
  have e : ∀ s t, (P * Matrix.single t s (1 : ℂ) * Q : QubitOp ι) s t = P s t * Q s t := by
    intro s t
    rw [Matrix.mul_apply, Finset.sum_eq_single s]
    · rw [Matrix.mul_apply, Finset.sum_eq_single t]
      · simp
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  simp only [e, Matrix.trace, Matrix.diag, Matrix.mul_apply, transpose_apply]

/-- The positivity functional of `T ∘ E_p` at `A = σ_c`. -/
theorem choiFunctional_ppt (p : Symp ι F2 → ℝ) (c : Symp ι F2) :
    choiFunctional (fun X : QubitOp ι => (pauliChannel p X)ᵀ) (pauli c) =
      (2 : ℂ) ^ Fintype.card ι * theta c * ∑ v, (p v : ℂ) * theta v * chi c v := by
  have h1 : ∀ s t : ι → F2,
      ((pauli c)ᴴ * (pauliChannel p (Matrix.single s t 1))ᵀ * pauli c : QubitOp ι) s t =
      ∑ v, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
        (pauli v * pauli c) : QubitOp ι) s t := by
    intro s t
    rw [conjTranspose_pauli, transpose_pauliChannel, transpose_single, pauliChannel,
      Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]
    simp only [Matrix.mul_assoc]
  have h2 : ∀ v, ∑ s, ∑ t, ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
      (pauli v * pauli c) : QubitOp ι) s t =
      (2 : ℂ) ^ Fintype.card ι * theta c * (theta v * chi c v) := by
    intro v
    rw [sum_mul_single_mul_apply, transpose_mul, transpose_pauli, transpose_pauli]
    simp only [Matrix.smul_mul, Matrix.mul_smul, trace_smul, smul_eq_mul]
    rw [show pauli c * pauli v * (pauli c * pauli v) = (pauli c * pauli v * pauli c) * pauli v by
        simp only [Matrix.mul_assoc],
      pauli_mul_pauli_mul_pauli, Matrix.smul_mul, pauli_mul_self, trace_smul, trace_one,
      smul_eq_mul]
    simp only [Fintype.card_fun, ZMod.card]
    push_cast
    ring
  calc choiFunctional (fun X : QubitOp ι => (pauliChannel p X)ᵀ) (pauli c)
      = ∑ s, ∑ t, ∑ v, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
          (pauli v * pauli c) : QubitOp ι) s t := by
        simp only [choiFunctional]
        exact Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun t _ => h1 s t
    _ = ∑ s, ∑ v, ∑ t, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
          (pauli v * pauli c) : QubitOp ι) s t :=
        Finset.sum_congr rfl fun s _ => Finset.sum_comm
    _ = ∑ v, ∑ s, ∑ t, (p v : ℂ) * ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
          (pauli v * pauli c) : QubitOp ι) s t := Finset.sum_comm
    _ = ∑ v, (2 : ℂ) ^ Fintype.card ι * theta c * ((p v : ℂ) * theta v * chi c v) := by
        refine Finset.sum_congr rfl fun v _ => ?_
        have e : ∀ s : ι → F2, ∑ t, (p v : ℂ) * ((pauli c * pauli v) *
            Matrix.single t s (1 : ℂ) * (pauli v * pauli c) : QubitOp ι) s t =
            (p v : ℂ) * ∑ t, ((pauli c * pauli v) * Matrix.single t s (1 : ℂ) *
              (pauli v * pauli c) : QubitOp ι) s t := fun s => (Finset.mul_sum _ _ _).symm
        rw [Finset.sum_congr rfl fun s _ => e s, ← Finset.mul_sum, h2]; ring
    _ = _ := by rw [Finset.mul_sum]

omit [DecidableEq ι] in
theorem theta_re_im (v : Symp ι F2) :
    (theta v).im = 0 ∧ ((theta v).re = 1 ∨ (theta v).re = -1) := by
  unfold theta
  rcases F2.eq_zero_or_eq_one (Symp.z v ⬝ᵥ Symp.x v) with h | h <;> rw [h] <;>
    simp [show (1 : F2).val = 1 from rfl]

/-- **Proposition 1** of arXiv:2611.34872, the direction used for `B_1 = STAB_1`: if `E_p` is
PPT, then `θ_c ∑_v p_v θ_v (-1)^{[c, v]} ≥ 0` for every Pauli label `c` (these numbers are
`2^n` times the error rates of `T ∘ E_p`). -/
theorem IsPPTPauli.theta_mul_sum_nonneg {p : Symp ι F2 → ℝ} (hp : IsPPTPauli p)
    (c : Symp ι F2) : 0 ≤ theta c * ∑ v, (p v : ℂ) * theta v * chi c v := by
  have h := hp.ppt.choiFunctional_nonneg (pauli c)
  rw [choiFunctional_ppt, mul_assoc] at h
  have hD : (2 : ℂ) ^ Fintype.card ι = (((2 : ℝ) ^ Fintype.card ι : ℝ) : ℂ) := by push_cast; rfl
  have hpos : (0 : ℝ) < 2 ^ Fintype.card ι := by positivity
  rw [hD, Complex.nonneg_iff, Complex.re_ofReal_mul, Complex.im_ofReal_mul] at h
  rw [Complex.nonneg_iff]
  refine ⟨(mul_nonneg_iff_of_pos_left hpos).1 h.1, ?_⟩
  rcases mul_eq_zero.1 h.2.symm with h' | h'
  · exact absurd h' hpos.ne'
  · exact h'.symm

/-! ### One qubit -/

/-- The Pauli label `X^a Z^b` of one qubit. -/
def lab (a b : F2) : Symp Unit F2 := Symp.mk (fun _ => a) (fun _ => b)

theorem sum_unit_F2 {M : Type*} [AddCommMonoid M] (g : (Unit → F2) → M) :
    ∑ x, g x = g (fun _ => 0) + g (fun _ => 1) := by
  rw [← (Equiv.funUnique Unit F2).symm.sum_comp g]
  exact Fin.sum_univ_two _

theorem sum_symp_unit {M : Type*} [AddCommMonoid M] (f : Symp Unit F2 → M) :
    ∑ v, f v = f (lab 0 0) + f (lab 0 1) + (f (lab 1 0) + f (lab 1 1)) := by
  rw [sum_symp, sum_unit_F2, sum_unit_F2, sum_unit_F2]
  rfl

theorem theta_lab (a b : F2) : theta (lab a b) = (-1) ^ (b * a).val := by
  simp [theta, lab, dotProduct]

theorem chi_lab (a b a' b' : F2) :
    chi (lab a b) (lab a' b') = (-1) ^ (b * a' - a * b').val := by
  simp [chi, Symp.form_apply, lab, dotProduct]

theorem IsPPTPauli.qubit_ineq {p : Symp Unit F2 → ℝ} (hp : IsPPTPauli p) :
    p (lab 1 1) ≤ p (lab 0 0) + p (lab 1 0) + p (lab 0 1) ∧
    p (lab 0 0) ≤ p (lab 1 0) + p (lab 1 1) + p (lab 0 1) ∧
    p (lab 0 1) ≤ p (lab 0 0) + p (lab 1 0) + p (lab 1 1) ∧
    p (lab 1 0) ≤ p (lab 0 0) + p (lab 1 1) + p (lab 0 1) := by
  have h1 : (1 : F2).val = 1 := rfl
  have hI := hp.theta_mul_sum_nonneg (lab 0 0)
  have hY := hp.theta_mul_sum_nonneg (lab 1 1)
  have hX := hp.theta_mul_sum_nonneg (lab 1 0)
  have hZ := hp.theta_mul_sum_nonneg (lab 0 1)
  simp only [sum_symp_unit, theta_lab, chi_lab] at hI hY hX hZ
  norm_num [h1] at hI hY hX hZ
  norm_cast at hI hY hX hZ
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

/-! ### Bloch coordinates -/

/-- The Bloch coordinate `r_a = tr(σ_a ρ)` (real part). -/
noncomputable def blochCoord (a : Symp ι F2) (ρ : QubitOp ι) : ℝ := ((pauli a * ρ).trace).re

/-- `tr(σ_a E_p(ω)) = λ_a tr(σ_a ω)`. -/
theorem trace_pauli_mul_pauliChannel (p : Symp ι F2 → ℝ) (a : Symp ι F2) (ω : QubitOp ι) :
    (pauli a * pauliChannel p ω).trace = eigenvalue p a * (pauli a * ω).trace := by
  simp only [pauliChannel, Matrix.mul_sum, trace_sum, Matrix.mul_smul, trace_smul, smul_eq_mul,
    eigenvalue, Finset.sum_mul]
  refine Finset.sum_congr rfl fun v _ => ?_
  have : (pauli a * (pauli v * ω * pauli v)).trace = (pauli v * pauli a * pauli v * ω).trace := by
    rw [show pauli a * (pauli v * ω * pauli v) = (pauli a * pauli v * ω) * pauli v by
      simp only [Matrix.mul_assoc], Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [this, pauli_mul_pauli_mul_pauli, Matrix.smul_mul, trace_smul, smul_eq_mul]
  ring

/-- The Bloch coordinates of a state lie in `[-1, 1]`. -/
theorem abs_blochCoord_le_one {ω : QubitOp ι} (hω : IsState ω) (a : Symp ι F2) :
    |blochCoord a ω| ≤ 1 := by
  have key : ∀ c : ℂ, c * c = 1 → (star c = c) →
      0 ≤ ((1 + c • pauli a) * ω).trace.re * 2 := by
    intro c hc hs
    have h := (hω.1.conjTranspose_mul_mul_same (1 + c • pauli a)).trace_nonneg
    have e : ((1 + c • pauli a)ᴴ * ω * (1 + c • pauli a)).trace =
        ((1 + c • pauli a) * ω).trace * 2 := by
      rw [conjTranspose_add, conjTranspose_one, conjTranspose_smul, conjTranspose_pauli, hs,
        Matrix.trace_mul_comm, ← Matrix.mul_assoc,
        show (1 + c • pauli a) * (1 + c • pauli a) = (2 : ℂ) • (1 + c • pauli a) by
          rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul,
            Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauli_mul_self, hc, one_smul]
          rw [two_smul]; abel,
        Matrix.smul_mul, trace_smul, smul_eq_mul, mul_comm, Matrix.trace_mul_comm]
    rw [e] at h
    have := (Complex.nonneg_iff.1 h).1
    simpa using this
  have h1 := key 1 (by simp) (by simp)
  have h2 := key (-1) (by simp) (by simp)
  simp only [Matrix.add_mul, trace_add, hω.2, Complex.add_re, Complex.one_re,
    Matrix.smul_mul, trace_smul, smul_eq_mul, one_mul, neg_mul, Complex.neg_re] at h1 h2
  rw [abs_le]
  constructor <;> unfold blochCoord <;> linarith

theorem IsPPTPauli.qubit_eigenvalue_sum {p : Symp Unit F2 → ℝ} (hp : IsPPTPauli p) :
    |(eigenvalue p (lab 1 0)).re| + |(eigenvalue p (lab 1 1)).re| +
      |(eigenvalue p (lab 0 1)).re| ≤ 1 := by
  obtain ⟨h1, h2, h3, h4⟩ := hp.qubit_ineq
  have hs := hp.sum_eq_one
  rw [sum_symp_unit] at hs
  have hn := hp.nonneg
  have hv : (1 : F2).val = 1 := rfl
  have eX : (eigenvalue p (lab 1 0)).re =
      p (lab 0 0) + p (lab 1 0) - p (lab 1 1) - p (lab 0 1) := by
    simp only [eigenvalue, sum_symp_unit, chi_lab]; norm_num [hv]; ring
  have eY : (eigenvalue p (lab 1 1)).re =
      p (lab 0 0) - p (lab 1 0) + p (lab 1 1) - p (lab 0 1) := by
    simp only [eigenvalue, sum_symp_unit, chi_lab]; norm_num [hv]; ring
  have eZ : (eigenvalue p (lab 0 1)).re =
      p (lab 0 0) - p (lab 1 0) - p (lab 1 1) + p (lab 0 1) := by
    simp only [eigenvalue, sum_symp_unit, chi_lab]; norm_num [hv]; ring
  rw [eX, eY, eZ]
  have := hn (lab 0 0); have := hn (lab 1 0); have := hn (lab 1 1); have := hn (lab 0 1)
  set a := p (lab 0 0)
  set b := p (lab 1 0)
  set c := p (lab 1 1)
  set d := p (lab 0 1)
  rcases abs_cases (a + b - c - d) with ⟨ha, _⟩ | ⟨ha, _⟩ <;>
  rcases abs_cases (a - b + c - d) with ⟨hb, _⟩ | ⟨hb, _⟩ <;>
  rcases abs_cases (a - b - c + d) with ⟨hc, _⟩ | ⟨hc, _⟩ <;>
  · rw [ha, hb, hc]; linarith

theorem eigenvalue_im (p : Symp ι F2 → ℝ) (a : Symp ι F2) : (eigenvalue p a).im = 0 := by
  simp only [eigenvalue, chi, Complex.im_sum]
  refine Finset.sum_eq_zero fun v _ => ?_
  rw [show ((-1 : ℂ) ^ (Symp.form v a).val) = (((-1 : ℝ) ^ (Symp.form v a).val : ℝ) : ℂ) by
    push_cast; rfl, ← Complex.ofReal_mul, Complex.ofReal_im]

theorem blochCoord_pauliChannel (p : Symp ι F2 → ℝ) (a : Symp ι F2) (ω : QubitOp ι) :
    blochCoord a (pauliChannel p ω) = (eigenvalue p a).re * blochCoord a ω := by
  rw [blochCoord, trace_pauli_mul_pauliChannel, Complex.mul_re, eigenvalue_im, zero_mul,
    sub_zero, blochCoord]

theorem blochCoord_add_smul (a : Symp ι F2) (X Y : QubitOp ι) (s t : ℝ) :
    blochCoord a (s • X + t • Y) = s * blochCoord a X + t * blochCoord a Y := by
  simp only [blochCoord, Matrix.mul_add, trace_add, Complex.add_re, ← Complex.coe_smul,
    Matrix.mul_smul, trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- `|r_X| + |r_Y| + |r_Z|` for one qubit; the stabilizer octahedron is `blochSum ρ ≤ 1`. -/
noncomputable def blochSum (ρ : QubitOp Unit) : ℝ :=
  |blochCoord (lab 1 0) ρ| + |blochCoord (lab 1 1) ρ| + |blochCoord (lab 0 1) ρ|

/-- **Theorem 1 (vi)** of arXiv:2611.34872, `B_1 ⊆ STAB_1` in Bloch form: every element of
`B_1` lies in the stabilizer octahedron `|r_X| + |r_Y| + |r_Z| ≤ 1`. -/
theorem blochSum_le_one_of_mem_boundSet {ρ : QubitOp Unit} (hρ : ρ ∈ boundSet Unit) :
    blochSum ρ ≤ 1 := by
  have hconv : Convex ℝ {X : QubitOp Unit | blochSum X ≤ 1} := by
    intro X hX Y hY s t hs ht hst
    change blochSum X ≤ 1 at hX
    change blochSum Y ≤ 1 at hY
    change blochSum (s • X + t • Y) ≤ 1
    simp only [blochSum, blochCoord_add_smul] at hX hY ⊢
    have e : ∀ x y : ℝ, |s * x + t * y| ≤ s * |x| + t * |y| := fun x y =>
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg hs, abs_of_nonneg ht])
    nlinarith [e (blochCoord (lab 1 0) X) (blochCoord (lab 1 0) Y),
      e (blochCoord (lab 1 1) X) (blochCoord (lab 1 1) Y),
      e (blochCoord (lab 0 1) X) (blochCoord (lab 0 1) Y)]
  refine convexHull_min ?_ hconv hρ
  rintro _ ⟨p, ω, hp, hω, rfl⟩
  change blochSum _ ≤ 1
  have hb := hp.qubit_eigenvalue_sum
  simp only [blochSum, blochCoord_pauliChannel, abs_mul]
  have hX := abs_blochCoord_le_one hω (lab 1 0)
  have hY := abs_blochCoord_le_one hω (lab 1 1)
  have hZ := abs_blochCoord_le_one hω (lab 0 1)
  have := abs_nonneg (eigenvalue p (lab 1 0)).re
  have := abs_nonneg (eigenvalue p (lab 1 1)).re
  have := abs_nonneg (eigenvalue p (lab 0 1)).re
  nlinarith

end BoundMagic
