/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Matrix.Group
import FTQCLean.Quantum.BoundMagic.Qubit

/-!
# Worst-case noise that makes a one-qubit gate a mixture of Clifford gates

Buhrman, Cleve, Laurent, Linden, Schrijver and Unger, "New limits on fault-tolerant quantum
computation" (arXiv:quant-ph/0604141v2, Section 5, paragraph "Worst case noise") define:

> what is the value θ̃ = sup_{U∈SU(2)} p_U, where p_U is the infimum of all p such that there
> is a completely positive trace-preserving 1-qubit quantum operation E_U with the property that
> the noisy implementation of U
> U′ : ρ ↦ (1 − p)UρU* + pE_U(ρ)
> becomes a probabilistic mixture of Clifford operation.

A probabilistic mixture of Clifford operations is, as in their Lemma 2, a map
`ρ ↦ ∑_C p_C U_C ρ U_C*` for a probability distribution `{p_C}` and Clifford unitaries `U_C`
("The (n-qubit) Clifford group contains all unitary operations that can be written as a product
of tensor products of S, H and CNOT", Section 2.3). They prove
`21% ≈ (1 - 1/√3)/2 ≤ θ̃ ≤ (3/4) θ̂ ≈ 34%` and write: "We leave it as an interesting open question
to determine the precise value of θ̂." From the context the question is about `θ̃`: `θ̂` is
`(6 - 2√2)/7` exactly, by their Lemma 2 (`docs/paper-gaps/bcllsu06_theta_tilde.md`).

## Main results

* `Clifford.WorstCaseNoise.le_thetaTilde`: `θ̃ ≥ (5 - 2√2)/8 ≈ 27.1%`.
* `Clifford.WorstCaseNoise.le_pU_U₀`: the bound is attained by one explicit gate: the rotation
  `U₀ = 1/2 - (i/√2) X + (i/2) Z` of the Bloch sphere by `2π/3` about `(√2, 0, -1)/√3`.
* `Clifford.WorstCaseNoise.le_of_isCliffordMixture`: the underlying inequality. If
  `ρ ↦ (1 - p) U₀ ρ U₀† + p E(ρ)` is a mixture of Clifford operations, with `p ≥ 0` and `E`
  completely positive (trace preservation is not used), then `p ≥ (5 - 2√2)/8`.

The proof applies the functional `L(Φ) = ⟨Ω| (U₀† ⊗ 1) J(Φ) (U₀ ⊗ 1) |Ω⟩` of the Choi matrix
(`BoundMagic.choiFunctional`). It is nonnegative on completely positive maps, it is `4` on
`ρ ↦ U₀ ρ U₀†`, and it is `|tr (U₀† V)|² ≤ 3/2 + √2` on `ρ ↦ V ρ V†` for every Clifford unitary
`V` (`normSq_trace_le`). The last bound holds because `V` permutes `X`, `Y`, `Z` up to signs
(`exists_conj_sig`), and `|tr (U₀† V)|² = 1 + ∑_a ± R_{π(a) a}` for the Bloch matrix `R` of `U₀`.

## Scope

* "Clifford operation" is read as in the source: a Clifford unitary. The bound covers every
  unitary in the normalizer of the Pauli group (`Clifford (Fin 1)`), which contains the products
  of `S`, `H` and the phases. Mixtures of non-unitary stabilizer operations (preparations,
  measurements, adaptive operations) are not covered.
* The noise level `p` ranges over `[0, 1]` in `admissible`.
* Not proved: the matching upper bound `θ̃ ≤ (5 - 2√2)/8`. A numerical search over `SU(2)`
  (`docs/research/bcllsu06-worst-case-noise.md`) finds the maximum of `p_U` at `U₀`, equal to
  `(5 - 2√2)/8` to about seven digits; that is numerical evidence only.
-/

open Matrix

namespace Clifford

namespace WorstCaseNoise

open Pauli

/-- One-qubit matrices. -/
abbrev Q1 := Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ

/-- The basis state `|0⟩`. -/
def b0 : Fin 1 → F2 := fun _ => 0
/-- The basis state `|1⟩`. -/
def b1 : Fin 1 → F2 := fun _ => 1

theorem b0_ne_b1 : b0 ≠ b1 := by decide

theorem bit_cases (t : Fin 1 → F2) : t = b0 ∨ t = b1 := by
  have : ∀ a : F2, a = 0 ∨ a = 1 := by decide
  rcases this (t 0) with h | h
  · left; funext i; fin_cases i; exact h
  · right; funext i; fin_cases i; exact h

theorem sum_bits {M : Type*} [AddCommMonoid M] (f : (Fin 1 → F2) → M) :
    ∑ x, f x = f b0 + f b1 := by
  have : (Finset.univ : Finset (Fin 1 → F2)) = {b0, b1} := by
    ext x; rcases bit_cases x with rfl | rfl <;> simp
  rw [this, Finset.sum_pair b0_ne_b1]

/-- The Pauli matrices `X`, `Y`, `Z`. -/
noncomputable def σX : Q1 := toMatrix (Pauli.X 0)
noncomputable def σY : Q1 := toMatrix (Pauli.Y 0)
noncomputable def σZ : Q1 := toMatrix (Pauli.Z 0)

@[simp] theorem e00 : (b0 = b0 + Pi.single 0 1) ↔ False := by decide
@[simp] theorem e01 : (b0 = b1 + Pi.single 0 1) ↔ True := by decide
@[simp] theorem e10 : (b1 = b0 + Pi.single 0 1) ↔ True := by decide
@[simp] theorem e11 : (b1 = b1 + Pi.single 0 1) ↔ False := by decide
@[simp] theorem b0_eq_b1 : (b0 = b1) ↔ False := by decide
@[simp] theorem b1_eq_b0 : (b1 = b0) ↔ False := by decide
@[simp] theorem b0_apply (i : Fin 1) : b0 i = 0 := rfl
@[simp] theorem b1_apply (i : Fin 1) : b1 i = 1 := rfl
@[simp] theorem val_one_F2 : (1 : F2).val = 1 := rfl

@[simp] theorem σX_00 : σX b0 b0 = 0 := by
  simp [σX, toMatrix_X_apply]

@[simp] theorem σX_01 : σX b0 b1 = 1 := by
  simp [σX, toMatrix_X_apply]

@[simp] theorem σX_10 : σX b1 b0 = 1 := by
  simp [σX, toMatrix_X_apply]

@[simp] theorem σX_11 : σX b1 b1 = 0 := by
  simp [σX, toMatrix_X_apply]

@[simp] theorem σY_00 : σY b0 b0 = 0 := by
  simp [σY, toMatrix_Y_apply]

@[simp] theorem σY_01 : σY b0 b1 = -Complex.I := by
  simp [σY, toMatrix_Y_apply]

@[simp] theorem σY_10 : σY b1 b0 = Complex.I := by
  simp [σY, toMatrix_Y_apply]

@[simp] theorem σY_11 : σY b1 b1 = 0 := by
  simp [σY, toMatrix_Y_apply]

@[simp] theorem σZ_00 : σZ b0 b0 = 1 := by
  simp [σZ, toMatrix_Z_apply]

@[simp] theorem σZ_01 : σZ b0 b1 = 0 := by
  simp [σZ, toMatrix_Z_apply]

@[simp] theorem σZ_10 : σZ b1 b0 = 0 := by
  simp [σZ, toMatrix_Z_apply]

@[simp] theorem σZ_11 : σZ b1 b1 = -1 := by
  simp [σZ, toMatrix_Z_apply]

/-- `√2` as a complex number. -/
noncomputable def r2 : ℂ := (Real.sqrt 2 : ℂ)

theorem r2_mul_r2 : r2 * r2 = 2 := by
  rw [r2, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num

theorem r2_sq : r2 ^ 2 = 2 := by rw [sq, r2_mul_r2]

@[simp] theorem star_r2 : star r2 = r2 := by simp [r2]

/-- The worst gate: the rotation of the Bloch sphere by `2π/3` about the axis
`(√2, 0, -1)/√3`, `U₀ = 1/2 - (i/√2) X + (i/2) Z`. -/
noncomputable def U₀ : Q1 :=
  (1 / 2 : ℂ) • 1 - (Complex.I * r2 / 2) • σX + (Complex.I / 2) • σZ

@[simp] theorem U₀_00 : U₀ b0 b0 = 1 / 2 + Complex.I / 2 := by simp [U₀]
@[simp] theorem U₀_01 : U₀ b0 b1 = -(Complex.I * r2 / 2) := by simp [U₀]
@[simp] theorem U₀_10 : U₀ b1 b0 = -(Complex.I * r2 / 2) := by simp [U₀]
@[simp] theorem U₀_11 : U₀ b1 b1 = 1 / 2 - Complex.I / 2 := by simp [U₀]; ring

/-- Two one-qubit matrices are equal when their four entries are. -/
theorem ext_bits {M N : Q1} (h00 : M b0 b0 = N b0 b0) (h01 : M b0 b1 = N b0 b1)
    (h10 : M b1 b0 = N b1 b0) (h11 : M b1 b1 = N b1 b1) : M = N := by
  ext t s
  rcases bit_cases t with rfl | rfl <;> rcases bit_cases s with rfl | rfl <;> assumption

theorem mul_apply_bits (M N : Q1) (t s : Fin 1 → F2) :
    (M * N) t s = M t b0 * N b0 s + M t b1 * N b1 s := by
  rw [Matrix.mul_apply, sum_bits]

theorem trace_bits (M : Q1) : M.trace = M b0 b0 + M b1 b1 := by
  rw [Matrix.trace, sum_bits]; rfl

theorem U₀_mul_conjTranspose : U₀ * U₀ᴴ = 1 := by
  apply ext_bits <;> simp only [mul_apply_bits, conjTranspose_apply, U₀_00, U₀_01, U₀_10,
    U₀_11, Matrix.one_apply, star_add, star_sub, star_div₀, star_neg, star_mul', star_one,
    star_r2, Complex.star_def, Complex.conj_I, map_ofNat, b0_eq_b1, b1_eq_b0, ↓reduceIte] <;>
    ring_nf <;> simp only [Complex.I_sq, r2_sq] <;> ring

theorem U₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  exact U₀_mul_conjTranspose

/-- The twirl identity `M + X M X + Y M Y + Z M Z = 2 tr(M)`. -/
theorem twirl (M : Q1) :
    M + σX * M * σX + σY * M * σY + σZ * M * σZ = (2 * M.trace) • (1 : Q1) := by
  apply ext_bits <;> simp only [Matrix.add_apply, mul_apply_bits, σX_00, σX_01, σX_10, σX_11,
    σY_00, σY_01, σY_10, σY_11, σZ_00, σZ_01, σZ_10, σZ_11, trace_bits, Matrix.smul_apply,
    Matrix.one_apply, b0_eq_b1, b1_eq_b0, ↓reduceIte, smul_eq_mul] <;> ring_nf <;>
    simp [Complex.I_sq] <;> ring


/-- The Pauli matrices `X`, `Y`, `Z` as a family. -/
noncomputable def sig : Fin 3 → Q1
  | 0 => σX
  | 1 => σY
  | 2 => σZ

@[simp] theorem sig_zero : sig 0 = σX := rfl
@[simp] theorem sig_one : sig 1 = σY := rfl
@[simp] theorem sig_two : sig 2 = σZ := rfl

/-- The Bloch matrix of `U₀`: `U₀ σ_a U₀† = ∑_b cU a b σ_b`. -/
noncomputable def cU : Fin 3 → Fin 3 → ℝ
  | 0, 0 => 1 / 2
  | 0, 1 => -(1 / 2)
  | 0, 2 => -(Real.sqrt 2 / 2)
  | 1, 0 => 1 / 2
  | 1, 1 => -(1 / 2)
  | 1, 2 => Real.sqrt 2 / 2
  | 2, 0 => -(Real.sqrt 2 / 2)
  | 2, 1 => -(Real.sqrt 2 / 2)
  | 2, 2 => 0

theorem ofReal_sqrt_two : ((Real.sqrt 2 : ℝ) : ℂ) = r2 := rfl

theorem trace_U₀_sig (a b : Fin 3) :
    (U₀ * sig a * U₀ᴴ * sig b).trace = 2 * (cU a b : ℂ) := by
  fin_cases a <;> fin_cases b <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sig_zero, sig_one, sig_two, cU,
      trace_bits, mul_apply_bits, conjTranspose_apply, U₀_00, U₀_01, U₀_10, U₀_11,
      σX_00, σX_01, σX_10, σX_11, σY_00, σY_01, σY_10, σY_11, σZ_00, σZ_01, σZ_10, σZ_11,
      star_add, star_sub, star_div₀, star_neg, star_mul', star_one, star_r2, Complex.star_def,
      Complex.conj_I, map_ofNat, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_one,
      Complex.ofReal_ofNat, Complex.ofReal_zero, ofReal_sqrt_two] <;>
    ring_nf <;> simp only [Complex.I_sq, r2_sq, Complex.I_pow_four] <;> ring_nf

/-- The Hermitian elements of the one-qubit Pauli group that are not phases are `±X`, `±Y`,
`±Z`. -/
theorem pauli_cases (Q : Pauli (Fin 1)) (hH : Q⁻¹ = Q) (h0 : ¬ (Q.x = b0 ∧ Q.z = b0)) :
    Q = X 0 ∨ Q = -X 0 ∨ Q = Y 0 ∨ Q = -Y 0 ∨ Q = Z 0 ∨ Q = -Z 0 := by
  obtain ⟨x, z, k⟩ := Q
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases z with rfl | rfl <;> revert k <;>
    decide

theorem sig_ne_smul_one (a : Fin 3) (c : ℂ) : sig a ≠ c • (1 : Q1) := by
  intro h
  fin_cases a
  · have := congrFun (congrFun h b0) b1; simp at this
  · have := congrFun (congrFun h b0) b1; simp at this
  · have h1 := congrFun (congrFun h b0) b0
    have h2 := congrFun (congrFun h b1) b1
    simp only [Fin.reduceFinMk, sig_two, σZ_00, Matrix.smul_apply, one_apply_eq, smul_eq_mul,
      mul_one, σZ_11] at h1 h2
    rw [← h1] at h2; norm_num at h2

theorem sig_eq_toMatrix (a : Fin 3) : ∃ P : Pauli (Fin 1), sig a = toMatrix P := by
  fin_cases a
  · exact ⟨X 0, rfl⟩
  · exact ⟨Y 0, rfl⟩
  · exact ⟨Z 0, rfl⟩

theorem isHermitian_sig (a : Fin 3) : (sig a).IsHermitian := by
  fin_cases a <;> apply ext_bits <;> simp [conjTranspose_apply]

/-- **A Clifford unitary permutes `X`, `Y`, `Z` up to signs.** -/
theorem exists_conj_sig {V : Matrix.unitaryGroup (Fin 1 → F2) ℂ} (hV : V ∈ Clifford (Fin 1))
    (a : Fin 3) : ∃ b : Fin 3, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧
      (V : Q1) * sig a * (V : Q1)ᴴ = ε • sig b := by
  obtain ⟨P, hP⟩ := sig_eq_toMatrix a
  obtain ⟨Q, hQ⟩ := Clifford.mem_iff.1 hV P
  have hVV : (V : Q1)ᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 V.property
  have hH : Q⁻¹ = Q := by
    have h : (toMatrix Q).IsHermitian := by
      rw [← hQ, ← hP, Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, (isHermitian_sig a).eq, Matrix.mul_assoc]
    exact isHermitian_toMatrix_iff.1 h
  have h0 : ¬ (Q.x = b0 ∧ Q.z = b0) := by
    rintro ⟨hx, hz⟩
    have hQs : Q = Pauli.scalar Q.phase := by
      cases Q; simp only at hx hz; subst hx hz; rfl
    rw [hQs, toMatrix_scalar] at hQ
    apply sig_ne_smul_one a (Complex.I ^ Q.phase.val)
    calc sig a = (V : Q1)ᴴ * ((V : Q1) * sig a * (V : Q1)ᴴ) * V := by
          simp only [← Matrix.mul_assoc, hVV, Matrix.one_mul]
          rw [Matrix.mul_assoc, hVV, Matrix.mul_one]
      _ = _ := by
          rw [hP, hQ, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hVV]
  rw [hP]
  rcases pauli_cases Q hH h0 with h | h | h | h | h | h <;> subst h
  · exact ⟨0, 1, Or.inl rfl, by rw [hQ, one_smul]; rfl⟩
  · exact ⟨0, -1, Or.inr rfl, by rw [hQ, toMatrix_neg, neg_one_smul]; rfl⟩
  · exact ⟨1, 1, Or.inl rfl, by rw [hQ, one_smul]; rfl⟩
  · exact ⟨1, -1, Or.inr rfl, by rw [hQ, toMatrix_neg, neg_one_smul]; rfl⟩
  · exact ⟨2, 1, Or.inl rfl, by rw [hQ, one_smul]; rfl⟩
  · exact ⟨2, -1, Or.inr rfl, by rw [hQ, toMatrix_neg, neg_one_smul]; rfl⟩

theorem sig_ne_smul_sig {a a' : Fin 3} (h : a ≠ a') (c : ℂ) : sig a ≠ c • sig a' := by
  intro e
  have e00 := congrFun (congrFun e b0) b0
  have e01 := congrFun (congrFun e b0) b1
  have e10 := congrFun (congrFun e b1) b0
  have e11 := congrFun (congrFun e b1) b1
  fin_cases a <;> fin_cases a' <;> simp only [Fin.zero_eta, Fin.isValue, Fin.mk_one,
    Fin.reduceFinMk, ne_eq, Fin.reduceEq, not_true_eq_false, zero_ne_one, one_ne_zero,
    not_false_eq_true, sig_zero, sig_one, sig_two, Matrix.smul_apply, smul_eq_mul, mul_zero,
    mul_one, mul_neg, neg_eq_zero, Complex.I_ne_zero, σX_00, σX_01, σX_10, σX_11, σY_00, σY_01,
    σY_10, σY_11, σZ_00, σZ_01] at h e00 e01 e10 e11
  · have h2 : (2 : ℂ) = 0 := by linear_combination e01 + e10
    norm_num at h2
  · rw [← e10] at e01; simp [Complex.ext_iff] at e01; norm_num at e01

/-- The identity `2 |tr W|² = tr (W W†) + ∑_a tr (σ_a W σ_a W†)`. -/
theorem two_mul_normSq_trace (W : Q1) :
    2 * (W.trace * star W.trace) = (W * Wᴴ).trace + ∑ a, (sig a * W * sig a * Wᴴ).trace := by
  have h := congrArg (fun M => (M * Wᴴ).trace) (twirl W)
  simp only [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_smul, smul_eq_mul, Matrix.trace_conjTranspose] at h
  rw [Fin.sum_univ_three, sig_zero, sig_one, sig_two]
  linear_combination -h

/-- The Bloch-sum bound: for a permutation `b` of the axes and signs `ε`,
`∑_a ε_a cU a (b a) ≤ 1/2 + √2`. -/
theorem sum_cU_le (b : Fin 3 → Fin 3) (hb : Function.Injective b) (ε : Fin 3 → ℝ)
    (hε : ∀ a, ε a = 1 ∨ ε a = -1) : ∑ a, ε a * cU a (b a) ≤ 1 / 2 + Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 ≤ Real.sqrt 2 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by norm_num)
  have hterm : ∀ a, ε a * cU a (b a) ≤ |cU a (b a)| := fun a => by
    rcases hε a with h | h <;> rw [h]
    · simpa using le_abs_self _
    · simpa using neg_le_abs _
  refine (Finset.sum_le_sum fun a _ => hterm a).trans ?_
  rw [Fin.sum_univ_three]
  have h01 := hb.ne (show (0 : Fin 3) ≠ 1 by decide)
  have h02 := hb.ne (show (0 : Fin 3) ≠ 2 by decide)
  have h12 := hb.ne (show (1 : Fin 3) ≠ 2 by decide)
  have hr : |Real.sqrt 2 / 2| = Real.sqrt 2 / 2 := abs_of_nonneg (by positivity)
  clear hterm hε
  generalize b 0 = x at h01 h02
  generalize b 1 = y at h01 h12
  generalize b 2 = z at h02 h12
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    first
    | exact absurd rfl h01
    | exact absurd rfl h02
    | exact absurd rfl h12
    | (simp only [cU, abs_neg, hr]
       norm_num
       nlinarith [hs1, hs])

/-- **Clifford unitaries are far from `U₀`**: `|tr (U₀† V)|² ≤ 3/2 + √2` for every Clifford
unitary `V`. -/
theorem normSq_trace_le {V : Matrix.unitaryGroup (Fin 1 → F2) ℂ} (hV : V ∈ Clifford (Fin 1)) :
    Complex.normSq ((U₀ᴴ * (V : Q1)).trace) ≤ 3 / 2 + Real.sqrt 2 := by
  choose b ε hε hb using exists_conj_sig hV
  have hVV : (V : Q1) * (V : Q1)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 V.property
  have hVV' : (V : Q1)ᴴ * V = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 V.property
  have hUU : U₀ᴴ * U₀ = 1 := by
    have := U₀_mem
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this; exact this
  -- injectivity of the permutation
  have hbinj : Function.Injective b := by
    intro a a' h
    by_contra hne
    apply sig_ne_smul_sig hne (ε a * ε a')
    have e1 : sig a = (V : Q1)ᴴ * (ε a • sig (b a)) * V := by
      rw [← hb a]; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    have e2 : sig a' = (V : Q1)ᴴ * (ε a' • sig (b a')) * V := by
      rw [← hb a']; simp only [← Matrix.mul_assoc, hVV', Matrix.one_mul]
      rw [Matrix.mul_assoc, hVV', Matrix.mul_one]
    have hsq : ε a' * ε a' = 1 := by rcases hε a' with h | h <;> rw [h] <;> norm_num
    rw [e1, e2, h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul,
      mul_assoc (ε a), hsq, mul_one]
  -- the terms of the identity
  have hterm : ∀ a, (sig a * (U₀ᴴ * (V : Q1)) * sig a * (U₀ᴴ * (V : Q1))ᴴ).trace =
      ε a * (2 * (cU a (b a) : ℂ)) := by
    intro a
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have e : sig a * (U₀ᴴ * (V : Q1)) * sig a * ((V : Q1)ᴴ * U₀) =
        (sig a * U₀ᴴ * ((V : Q1) * sig a * (V : Q1)ᴴ)) * U₀ := by
      simp only [Matrix.mul_assoc]
    rw [e, Matrix.trace_mul_comm, hb a, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul, ← trace_U₀_sig]
    simp only [Matrix.mul_assoc]
  -- real signs
  have hεr : ∀ a, ∃ e : ℝ, (e = 1 ∨ e = -1) ∧ (e : ℂ) = ε a := fun a => by
    rcases hε a with h | h
    · exact ⟨1, Or.inl rfl, by rw [h]; norm_num⟩
    · exact ⟨-1, Or.inr rfl, by rw [h]; norm_num⟩
  choose εr hεr1 hεr2 using hεr
  have hWW : ((U₀ᴴ * (V : Q1)) * (U₀ᴴ * (V : Q1))ᴴ).trace = 2 := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    rw [show U₀ᴴ * (V : Q1) * ((V : Q1)ᴴ * U₀) = U₀ᴴ * ((V : Q1) * (V : Q1)ᴴ) * U₀ by
      simp only [Matrix.mul_assoc], hVV, Matrix.mul_one, hUU, trace_bits]
    simp only [Matrix.one_apply_eq]
    norm_num
  have key := two_mul_normSq_trace (U₀ᴴ * (V : Q1))
  rw [hWW, Finset.sum_congr rfl fun a _ => hterm a, Complex.star_def, Complex.mul_conj] at key
  have key' : 2 * Complex.normSq ((U₀ᴴ * (V : Q1)).trace) =
      2 + ∑ a, εr a * (2 * cU a (b a)) := by
    have h := congrArg Complex.re key
    simp only [← hεr2] at h
    simpa [Complex.mul_re] using h
  have hsum := sum_cU_le b hbinj εr hεr1
  have : ∑ a, εr a * (2 * cU a (b a)) = 2 * ∑ a, εr a * cU a (b a) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  linarith

/-! ### Mixtures of Clifford operations and the worst-case noise -/

/-- A probabilistic mixture of Clifford operations, `ρ ↦ ∑_C p_C U_C ρ U_C†` with Clifford
unitaries `U_C` (Buhrman et al., Lemma 2 and Section "Worst case noise"). -/
def IsCliffordMixture (Φ : Q1 → Q1) : Prop :=
  ∃ (r : ℕ) (q : Fin r → ℝ) (V : Fin r → Matrix.unitaryGroup (Fin 1 → F2) ℂ),
    (∀ j, V j ∈ Clifford (Fin 1)) ∧ (∀ j, 0 ≤ q j) ∧ ∑ j, q j = 1 ∧
      ∀ ρ, Φ ρ = ∑ j, (q j : ℂ) • ((V j : Q1) * ρ * (V j : Q1)ᴴ)

/-- A completely positive trace-preserving one-qubit operation: a Kraus map
(`BoundMagic.IsKraus`, the library's notion of complete positivity) that preserves the trace. -/
def IsCPTP (E : Q1 → Q1) : Prop :=
  BoundMagic.IsKraus E ∧ ∀ ρ, (E ρ).trace = ρ.trace

/-- The noisy implementation `U′ : ρ ↦ (1 - p) U ρ U† + p E(ρ)`. -/
noncomputable def noisy (U : Q1) (p : ℝ) (E : Q1 → Q1) (ρ : Q1) : Q1 :=
  ((1 - p : ℝ) : ℂ) • (U * ρ * Uᴴ) + (p : ℂ) • E ρ

/-- The noise levels `p ∈ [0, 1]` at which some operation `E` makes the noisy implementation of
`U` a mixture of Clifford operations. -/
def admissible (U : Q1) : Set ℝ :=
  {p | 0 ≤ p ∧ p ≤ 1 ∧ ∃ E, IsCPTP E ∧ IsCliffordMixture (noisy U p E)}

/-- `p_U`: the infimum of the admissible noise levels. -/
noncomputable def pU (U : Q1) : ℝ := sInf (admissible U)

/-- `θ̃ = sup_{U ∈ SU(2)} p_U`. -/
noncomputable def thetaTilde : ℝ :=
  sSup (pU '' {U : Q1 | U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ})

theorem choiFunctional_ad (W A : Q1) :
    BoundMagic.choiFunctional (fun ρ => W * ρ * Wᴴ) A =
      (Aᴴ * W).trace * star ((Aᴴ * W).trace) := by
  have key : ∀ s t, (Aᴴ * (W * Matrix.single s t 1 * Wᴴ) * A : Q1) s t =
      (Aᴴ * W : Q1) s s * star ((Aᴴ * W : Q1) t t) := by
    intro s t
    rw [show Aᴴ * (W * Matrix.single s t 1 * Wᴴ) * A =
      (Aᴴ * W) * Matrix.single s t 1 * (Wᴴ * A) by simp only [Matrix.mul_assoc]]
    rw [Matrix.mul_apply, Finset.sum_eq_single t]
    · rw [Matrix.mul_apply, Finset.sum_eq_single s]
      · simp [Matrix.mul_apply, conjTranspose_apply, star_sum, mul_comm]
      · intro b _ hb; simp [Ne.symm hb]
      · simp
    · intro b _ hb; simp [Matrix.mul_apply, Ne.symm hb]
    · simp
  simp only [BoundMagic.choiFunctional, key, Matrix.trace, Matrix.diag, star_sum,
    Finset.sum_mul_sum]

theorem choiFunctional_add_smul (a b : ℂ) (F G : Q1 → Q1) (A : Q1) :
    BoundMagic.choiFunctional (fun ρ => a • F ρ + b • G ρ) A =
      a * BoundMagic.choiFunctional F A + b * BoundMagic.choiFunctional G A := by
  simp only [BoundMagic.choiFunctional, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    Finset.mul_sum]

theorem choiFunctional_sum_smul {r : ℕ} (q : Fin r → ℂ) (F : Fin r → Q1 → Q1) (A : Q1) :
    BoundMagic.choiFunctional (fun ρ => ∑ j, q j • F j ρ) A =
      ∑ j, q j * BoundMagic.choiFunctional (F j) A := by
  simp only [BoundMagic.choiFunctional, Matrix.sum_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine (Finset.sum_congr rfl fun s _ => Finset.sum_comm).trans ?_
  exact Finset.sum_comm

/-- **The noisy `U₀` is not a mixture of Clifford operations below `(5 - 2√2)/8`.** For every
completely positive `E` (trace preservation is not needed) and `p ≥ 0`, if
`ρ ↦ (1 - p) U₀ ρ U₀† + p E(ρ)` is a mixture of Clifford operations, then
`p ≥ (5 - 2√2)/8`. -/
theorem le_of_isCliffordMixture {p : ℝ} (hp : 0 ≤ p) {E : Q1 → Q1} (hE : BoundMagic.IsKraus E)
    (hΦ : IsCliffordMixture (noisy U₀ p E)) : (5 - 2 * Real.sqrt 2) / 8 ≤ p := by
  obtain ⟨r, q, V, hV, hq, hq1, hmix⟩ := hΦ
  have hfun : noisy U₀ p E = fun ρ => ∑ j, (q j : ℂ) • ((V j : Q1) * ρ * (V j : Q1)ᴴ) :=
    funext hmix
  have h := congrArg (fun F => BoundMagic.choiFunctional F U₀) hfun
  rw [show noisy U₀ p E = fun ρ => ((1 - p : ℝ) : ℂ) • (U₀ * ρ * U₀ᴴ) + (p : ℂ) • E ρ from rfl,
    choiFunctional_add_smul, choiFunctional_ad, choiFunctional_sum_smul] at h
  simp only [choiFunctional_ad] at h
  have hUU : U₀ᴴ * U₀ = 1 := by
    have := U₀_mem
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this; exact this
  have htr : (U₀ᴴ * U₀).trace = 2 := by
    rw [hUU, trace_bits]; simp only [Matrix.one_apply_eq]; norm_num
  rw [htr] at h
  have hL := BoundMagic.IsKraus.choiFunctional_nonneg hE U₀
  rw [Complex.nonneg_iff] at hL
  have hre := congrArg Complex.re h
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, Complex.re_sum] at hre
  have hbound : ∑ j, q j * Complex.normSq ((U₀ᴴ * (V j : Q1)).trace) ≤ 3 / 2 + Real.sqrt 2 := by
    calc ∑ j, q j * Complex.normSq ((U₀ᴴ * (V j : Q1)).trace)
        ≤ ∑ j, q j * (3 / 2 + Real.sqrt 2) :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (normSq_trace_le (hV j)) (hq j)
      _ = 3 / 2 + Real.sqrt 2 := by rw [← Finset.sum_mul, hq1, one_mul]
  simp only [Complex.star_def, Complex.conj_re, Complex.conj_im, mul_neg, sub_neg_eq_add,
    Complex.re_ofNat, Complex.im_ofNat, mul_zero, add_zero] at hre
  simp only [Complex.normSq_apply] at hbound
  have hpL : 0 ≤ p * (BoundMagic.choiFunctional E U₀).re := mul_nonneg hp hL.1
  linarith

theorem det_U₀ : U₀.det = 1 := by
  let e : (Fin 1 → F2) ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp)
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hne : e.symm 0 ≠ e.symm 1 := by simp
  rcases bit_cases (e.symm 0) with h0 | h0 <;> rcases bit_cases (e.symm 1) with h1 | h1 <;>
    rw [h0, h1] at hne ⊢
  · exact absurd rfl hne
  · simp only [U₀_00, U₀_01, U₀_10, U₀_11]; ring_nf; simp only [Complex.I_sq, r2_sq]; ring
  · simp only [U₀_00, U₀_01, U₀_10, U₀_11]; ring_nf; simp only [Complex.I_sq, r2_sq]; ring
  · exact absurd rfl hne

theorem U₀_mem_specialUnitaryGroup : U₀ ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ :=
  Matrix.mem_specialUnitaryGroup_iff.2 ⟨U₀_mem, det_U₀⟩

/-- Full noise `p = 1` with `E` the identity is admissible for every gate. -/
theorem one_mem_admissible (U : Q1) : (1 : ℝ) ∈ admissible U := by
  refine ⟨zero_le_one, le_rfl, id, ⟨⟨1, fun _ => 1, fun X => by simp⟩, fun _ => rfl⟩,
    1, fun _ => 1, fun _ => 1, fun _ => one_mem _, fun _ => zero_le_one, by simp, fun ρ => ?_⟩
  simp [noisy]

theorem pU_le_one (U : Q1) : pU U ≤ 1 :=
  csInf_le ⟨0, fun _ hp => hp.1⟩ (one_mem_admissible U)

/-- `p_{U₀} ≥ (5 - 2√2)/8 ≈ 27.1%`. -/
theorem le_pU_U₀ : (5 - 2 * Real.sqrt 2) / 8 ≤ pU U₀ :=
  le_csInf ⟨1, one_mem_admissible U₀⟩ fun _ ⟨hp0, _, _, hE, hΦ⟩ =>
    le_of_isCliffordMixture hp0 hE.1 hΦ

/-- **`θ̃ ≥ (5 - 2√2)/8 ≈ 27.1%`**, improving the lower bound `θ̃ ≥ (1 - 1/√3)/2 ≈ 21%` of
Buhrman, Cleve, Laurent, Linden, Schrijver and Unger. -/
theorem le_thetaTilde : (5 - 2 * Real.sqrt 2) / 8 ≤ thetaTilde :=
  le_pU_U₀.trans (le_csSup ⟨1, by rintro _ ⟨U, _, rfl⟩; exact pU_le_one U⟩
    ⟨U₀, U₀_mem_specialUnitaryGroup, rfl⟩)

end WorstCaseNoise

end Clifford
