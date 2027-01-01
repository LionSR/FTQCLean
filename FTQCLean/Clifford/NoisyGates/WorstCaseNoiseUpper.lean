/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.NoisyGates.WorstCaseNoise

/-!
# The worst-case noise of Buhrman et al. is `(5 - 2√2)/8`

Buhrman, Cleve, Laurent, Linden, Schrijver and Unger (arXiv:quant-ph/0604141v2, Section 5,
paragraph "Worst case noise") define `θ̃ = sup_{U∈SU(2)} p_U`, where `p_U` is the least noise `p`
for which some completely positive trace-preserving `E_U` makes
`ρ ↦ (1 - p) U ρ U* + p E_U(ρ)` a probabilistic mixture of Clifford operations. They prove
`21% ≈ (1 - 1/√3)/2 ≤ θ̃ ≤ (3/4) θ̂ ≈ 34%` and write: "We leave it as an interesting open
question to determine the precise value of θ̂." The question is about `θ̃`
(`docs/paper-gaps/bcllsu06_theta_tilde.tex`). The definitions `admissible`, `pU` and `thetaTilde`
are those of `FTQCLean.Clifford.NoisyGates.WorstCaseNoise`, which also proves the lower bound
`Clifford.WorstCaseNoise.le_thetaTilde`.

## Main results

* `Clifford.WorstCaseNoise.thetaTilde_eq`: `θ̃ = (5 - 2√2)/8 ≈ 27.1%`.
* `Clifford.WorstCaseNoise.pStar_mem_admissible`: for every `U ∈ SU(2)`, noise `(5 - 2√2)/8` is
  admissible. The noise operation `E` is an explicit mixture of six unitaries.
* `Clifford.WorstCaseNoise.cover`: for every unit quaternion `u`, `h u` with `h = (2 + √2)/4` is
  a convex combination of the 48 Clifford quaternions `±e_i`, `(±1, ±1, ±1, ±1)/2` and
  `(±e_i ± e_j)/√2` (`IsV`).

## Proof

Write `U = U_q = ∑_j q_j τ_j` with `τ = (1, -iX, -iY, -iZ)` and `q` a real unit vector
(`exists_Uq_of_mem`). The unitary of a Clifford quaternion is a Clifford unitary
(`Uv_mem_clifford`).

1. **Covering** (`cover`). After a signed permutation of the coordinates, which preserves the
   Clifford quaternions (`IsV.signedPerm`), `u₀ ≥ u₁ ≥ u₂ ≥ u₃ ≥ 0`. Two cells, split by the
   sign of `u₀ - u₁ - u₂ + u₃`, each give `u` as a nonnegative combination of four Clifford
   quaternions with coefficients linear in `u` (`cover_sorted`). The sum of the coefficients is
   `n · u` with `|n|² = 1/h²`, at most `1/h` by Cauchy–Schwarz.
2. **Decomposition.** Given `∑ μ_k v_k = h q`, put `d_k = v_k - h q` and
   `E(ρ) = ∑ (μ_k / p*) U_{d_k} ρ U_{d_k}†` with `p* = 1 - h²`. The Gram identity
   `h² qqᵀ + ∑ μ_k d_k d_kᵀ = ∑ μ_k v_k v_kᵀ` gives
   `(1 - p*) U ρ U† + p* E(ρ) = ∑ μ_k U_{v_k} ρ U_{v_k}†`, and
   `∑ μ_k |d_k|² = p*` makes `E` trace preserving.

The numerical evidence for the value is in `docs/research/noisy-gates/bcllsu06-worst-case-noise.md`
and the paper proof in `docs/research/noisy-gates/bcllsu06-upper-bound.md`.

## Scope

"Clifford operation" is read as a Clifford unitary, as in the source. With non-unitary or
adaptive stabilizer operations the value may change; this is not treated.
-/

open Matrix

namespace Clifford

namespace WorstCaseNoise

open Pauli

/-! ### Quaternions and one-qubit unitaries -/

/-- The quaternion units as one-qubit matrices: `1, -iX, -iY, -iZ`. -/
noncomputable def τ : Fin 4 → Q1
  | 0 => 1
  | 1 => (-Complex.I) • σX
  | 2 => (-Complex.I) • σY
  | 3 => (-Complex.I) • σZ

/-- The matrix `U_q = ∑_j q_j τ_j` of a real quaternion `q`. -/
noncomputable def Uq (q : Fin 4 → ℝ) : Q1 := ∑ j, ((q j : ℝ) : ℂ) • τ j

theorem Uq_entries (q : Fin 4 → ℝ) :
    Uq q b0 b0 = q 0 - Complex.I * q 3 ∧ Uq q b0 b1 = -q 2 - Complex.I * q 1 ∧
      Uq q b1 b0 = q 2 - Complex.I * q 1 ∧ Uq q b1 b1 = q 0 + Complex.I * q 3 := by
  simp only [Uq, Fin.sum_univ_four, Matrix.add_apply, Matrix.smul_apply, τ, smul_eq_mul,
    Matrix.one_apply, b0_eq_b1, b1_eq_b0, ↓reduceIte, σX_00, σX_01, σX_10, σX_11, σY_00, σY_01,
    σY_10, σY_11, σZ_00, σZ_01, σZ_10, σZ_11]
  refine ⟨by ring, by ring_nf; rw [Complex.I_sq]; ring, by ring_nf; rw [Complex.I_sq]; ring,
    by ring⟩

@[simp] theorem Uq_00 (q : Fin 4 → ℝ) : Uq q b0 b0 = q 0 - Complex.I * q 3 := (Uq_entries q).1
@[simp] theorem Uq_01 (q : Fin 4 → ℝ) : Uq q b0 b1 = -q 2 - Complex.I * q 1 :=
  (Uq_entries q).2.1
@[simp] theorem Uq_10 (q : Fin 4 → ℝ) : Uq q b1 b0 = q 2 - Complex.I * q 1 :=
  (Uq_entries q).2.2.1
@[simp] theorem Uq_11 (q : Fin 4 → ℝ) : Uq q b1 b1 = q 0 + Complex.I * q 3 :=
  (Uq_entries q).2.2.2

theorem Uq_mul_conjTranspose (q : Fin 4 → ℝ) :
    Uq q * (Uq q)ᴴ = ((∑ j, q j ^ 2 : ℝ) : ℂ) • (1 : Q1) := by
  apply ext_bits <;> simp only [mul_apply_bits, conjTranspose_apply, Uq_00, Uq_01, Uq_10, Uq_11,
    Matrix.smul_apply, Matrix.one_apply, b0_eq_b1, b1_eq_b0, ↓reduceIte, smul_eq_mul, star_sub,
    star_add, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Fin.sum_univ_four, Complex.ofReal_add, Complex.ofReal_pow, mul_one, mul_zero] <;>
    ring_nf <;> simp only [Complex.I_sq] <;> ring

theorem Uq_mem {q : Fin 4 → ℝ} (hq : ∑ j, q j ^ 2 = 1) :
    Uq q ∈ Matrix.unitaryGroup (Fin 1 → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Uq_mul_conjTranspose, hq]
  simp

/-- The rotation matrix of a quaternion: `U_q σ_a U_q† = ∑_b rot q b a σ_b`. -/
def rot {R : Type*} [CommRing R] (q : Fin 4 → R) : Fin 3 → Fin 3 → R
  | 0, 0 => q 0 * q 0 + q 1 * q 1 - q 2 * q 2 - q 3 * q 3
  | 0, 1 => 2 * (q 1 * q 2 - q 0 * q 3)
  | 0, 2 => 2 * (q 1 * q 3 + q 0 * q 2)
  | 1, 0 => 2 * (q 1 * q 2 + q 0 * q 3)
  | 1, 1 => q 0 * q 0 - q 1 * q 1 + q 2 * q 2 - q 3 * q 3
  | 1, 2 => 2 * (q 2 * q 3 - q 0 * q 1)
  | 2, 0 => 2 * (q 1 * q 3 - q 0 * q 2)
  | 2, 1 => 2 * (q 2 * q 3 + q 0 * q 1)
  | 2, 2 => q 0 * q 0 - q 1 * q 1 - q 2 * q 2 + q 3 * q 3

theorem Uq_conj_sig (q : Fin 4 → ℝ) (a : Fin 3) :
    Uq q * sig a * (Uq q)ᴴ = ∑ b, ((rot q b a : ℝ) : ℂ) • sig b := by
  fin_cases a <;> apply ext_bits <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, sig_zero, sig_one, sig_two,
      mul_apply_bits, conjTranspose_apply, Uq_00, Uq_01, Uq_10, Uq_11, Fin.sum_univ_three,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, rot, σX_00, σX_01, σX_10, σX_11, σY_00,
      σY_01, σY_10, σY_11, σZ_00, σZ_01, σZ_10, σZ_11, star_sub, star_add, star_neg, star_mul',
      Complex.star_def, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> ring

theorem det_bits (M : Q1) : M.det = M b0 b0 * M b1 b1 - M b0 b1 * M b1 b0 := by
  let e : (Fin 1 → F2) ≃ Fin 2 := Fintype.equivFinOfCardEq (by simp)
  rw [← Matrix.det_reindex_self e, Matrix.det_fin_two]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply]
  have hne : e.symm 0 ≠ e.symm 1 := by simp
  rcases bit_cases (e.symm 0) with h0 | h0 <;> rcases bit_cases (e.symm 1) with h1 | h1 <;>
    rw [h0, h1] at hne ⊢ <;>
    first | exact absurd rfl hne | ring

/-- The quaternion of the matrix `[[a, -b̄], [b, ā]]`. -/
def qOf (a b : ℂ) : Fin 4 → ℝ
  | 0 => a.re
  | 1 => -b.im
  | 2 => b.re
  | 3 => -a.im

/-- **Every matrix of `SU(2)` is `U_q` for a real unit quaternion `q`.** -/
theorem exists_Uq_of_mem {U : Q1} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) :
    ∃ q : Fin 4 → ℝ, ∑ j, q j ^ 2 = 1 ∧ U = Uq q := by
  rw [Matrix.mem_specialUnitaryGroup_iff] at hU
  obtain ⟨hu, hdet⟩ := hU
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at hu
  have e1 := congrFun (congrFun hu b0) b0
  have e2 := congrFun (congrFun hu b0) b1
  simp only [mul_apply_bits, conjTranspose_apply, Matrix.one_apply, b0_eq_b1, ↓reduceIte] at e1 e2
  rw [det_bits] at hdet
  set a := U b0 b0
  set b := U b1 b0
  set c := U b0 b1
  set d := U b1 b1
  have hd : d = star a := by linear_combination (-d) * e1 + star a * hdet + b * e2
  have hc : c = -star b := by linear_combination (-c) * e1 + a * e2 - star b * hdet
  refine ⟨qOf a b, ?_, ?_⟩
  · have := congrArg Complex.re e1
    simp only [Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
      Complex.conj_im, Complex.one_re] at this
    simp only [Fin.sum_univ_four, qOf]
    linear_combination this
  · apply ext_bits <;> simp only [Uq_00, Uq_01, Uq_10, Uq_11, qOf, Complex.ofReal_neg]
    · apply Complex.ext <;> simp [a]
    · change c = _; rw [hc]; apply Complex.ext <;> simp
    · apply Complex.ext <;> simp [b]
    · change d = _; rw [hd]; apply Complex.ext <;> simp

/-! ### A criterion for Clifford unitaries on one qubit -/

theorem exists_pauli_eq_smul_sig (b : Fin 3) {ε : ℂ} (hε : ε = 1 ∨ ε = -1) :
    ∃ R : Pauli (Fin 1), toMatrix R = ε • sig b := by
  rcases hε with rfl | rfl <;> fin_cases b
  · exact ⟨X 0, by simp [σX]⟩
  · exact ⟨Y 0, by simp [σY]⟩
  · exact ⟨Z 0, by simp [σZ]⟩
  · exact ⟨-X 0, by simp [σX, toMatrix_neg]⟩
  · exact ⟨-Y 0, by simp [σY, toMatrix_neg]⟩
  · exact ⟨-Z 0, by simp [σZ, toMatrix_neg]⟩

/-- A one-qubit unitary that sends `X` and `Z` to `±X`, `±Y` or `±Z` is a Clifford unitary. -/
theorem mem_clifford_of_conj {U : Matrix.unitaryGroup (Fin 1 → F2) ℂ}
    (hX : ∃ b : Fin 3, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (U : Q1) * σX * (U : Q1)ᴴ = ε • sig b)
    (hZ : ∃ b : Fin 3, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ (U : Q1) * σZ * (U : Q1)ᴴ = ε • sig b) :
    U ∈ Clifford (Fin 1) := by
  obtain ⟨bx, εx, hεx, hx⟩ := hX
  obtain ⟨bz, εz, hεz, hz⟩ := hZ
  obtain ⟨RX, hRX⟩ := exists_pauli_eq_smul_sig bx hεx
  obtain ⟨RZ, hRZ⟩ := exists_pauli_eq_smul_sig bz hεz
  have hUU : (U : Q1)ᴴ * U = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff'.1 U.property
  have hUU' : (U : Q1) * (U : Q1)ᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]; exact Matrix.mem_unitaryGroup_iff.1 U.property
  have hmul : ∀ A B : Q1, (U : Q1) * (A * B) * (U : Q1)ᴴ =
      ((U : Q1) * A * (U : Q1)ᴴ) * ((U : Q1) * B * (U : Q1)ᴴ) := by
    intro A B
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc ((U : Q1)ᴴ), hUU, Matrix.one_mul]
  have hsc : ∀ k : ZMod 4, (U : Q1) * toMatrix (Pauli.scalar k : Pauli (Fin 1)) * (U : Q1)ᴴ =
      toMatrix (Pauli.scalar k : Pauli (Fin 1)) := by
    intro k
    rw [toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUU']
  have hXm : (U : Q1) * toMatrix (X 0 : Pauli (Fin 1)) * (U : Q1)ᴴ = toMatrix RX := by
    rw [hRX, ← hx]; rfl
  have hZm : (U : Q1) * toMatrix (Z 0 : Pauli (Fin 1)) * (U : Q1)ᴴ = toMatrix RZ := by
    rw [hRZ, ← hz]; rfl
  rw [Clifford.mem_iff]
  rintro ⟨x, z, k⟩
  rcases bit_cases x with rfl | rfl <;> rcases bit_cases z with rfl | rfl
  · exact ⟨Pauli.scalar k, hsc k⟩
  · have e : (⟨b0, b1, k⟩ : Pauli (Fin 1)) = Pauli.scalar k * Z 0 := by revert k; decide
    exact ⟨Pauli.scalar k * RZ, by rw [e, map_mul, hmul, hsc, hZm, map_mul]⟩
  · have e : (⟨b1, b0, k⟩ : Pauli (Fin 1)) = Pauli.scalar k * X 0 := by revert k; decide
    exact ⟨Pauli.scalar k * RX, by rw [e, map_mul, hmul, hsc, hXm, map_mul]⟩
  · have e : ∃ k' : ZMod 4, (⟨b1, b1, k⟩ : Pauli (Fin 1)) = Pauli.scalar k' * (X 0 * Z 0) := by
      revert k; decide
    obtain ⟨k', e⟩ := e
    exact ⟨Pauli.scalar k' * (RX * RZ), by
      rw [e, map_mul, hmul, hsc, map_mul, hmul, hXm, hZm, map_mul, map_mul]⟩

/-! ### The 48 Clifford quaternions -/

/-- Codes `0, 1, -1` for the coordinates. -/
def dec : Fin 3 → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => -1

/-- The code of `-x`. -/
def flip : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 1

theorem dec_flip (x : Fin 3) : dec (flip x) = -dec x := by fin_cases x <;> rfl

theorem flip_ne_zero_iff (x : Fin 3) : flip x ≠ 0 ↔ x ≠ 0 := by fin_cases x <;> decide

/-- The number of nonzero coordinates of a code. -/
def nnz (n : Fin 4 → Fin 3) : ℕ := (Finset.univ.filter fun i => n i ≠ 0).card

/-- The three kinds of Clifford quaternions: `±e_i`, `(±1, ±1, ±1, ±1)/2`, `(±e_i ± e_j)/√2`. -/
def needT : Fin 3 → ℕ
  | 0 => 1
  | 1 => 4
  | 2 => 2

/-- The scale of each kind. -/
noncomputable def cT : Fin 3 → ℝ
  | 0 => 1
  | 1 => 1 / 2
  | 2 => Real.sqrt 2 / 2

/-- `1 / cT t ^ 2`. -/
def Dt : Fin 3 → ℤ
  | 0 => 1
  | 1 => 4
  | 2 => 2

theorem cT_sq_mul_Dt (t : Fin 3) : cT t ^ 2 * (Dt t : ℝ) = 1 := by
  fin_cases t <;> norm_num [cT, Dt, div_pow]

/-- The Clifford quaternions: `cT t` times a code with `needT t` nonzero coordinates. -/
def IsV (v : Fin 4 → ℝ) : Prop :=
  ∃ t : Fin 3, ∃ n : Fin 4 → Fin 3, nnz n = needT t ∧ v = fun i => cT t * dec (n i)

/-- **The 48 Clifford quaternions are invariant under signed permutations.** -/
theorem IsV.signedPerm {v : Fin 4 → ℝ} (hv : IsV v) (π : Equiv.Perm (Fin 4)) (s : Fin 4 → ℝ)
    (hs : ∀ i, s i = 1 ∨ s i = -1) : IsV fun i => s i * v (π i) := by
  obtain ⟨t, n, hn, rfl⟩ := hv
  refine ⟨t, fun i => if s i = 1 then n (π i) else flip (n (π i)), ?_, ?_⟩
  · rw [← hn, nnz, nnz]
    have : (Finset.univ.filter fun i =>
        (if s i = 1 then n (π i) else flip (n (π i))) ≠ 0) =
        (Finset.univ.filter fun i => n i ≠ 0).map π.symm.toEmbedding := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map_equiv,
        Equiv.symm_symm]
      split_ifs
      · rfl
      · exact flip_ne_zero_iff _
    rw [this, Finset.card_map]
  · funext i
    rcases hs i with h | h
    · simp [h]
    · simp [h, dec_flip, show (-1 : ℝ) ≠ 1 by norm_num]

set_option maxRecDepth 10000 in
theorem rot_dec (t : Fin 3) (n : Fin 4 → Fin 3) (hn : nnz n = needT t) (a : Fin 3) :
    ∃ b : Fin 3, ∃ e : Bool, ∀ b', rot (fun i => dec (n i)) b' a =
      if b' = b then (if e then Dt t else -Dt t) else 0 := by
  revert t n a; decide

theorem rot_smul (c : ℝ) (m : Fin 4 → ℤ) (b a : Fin 3) :
    rot (fun i => c * (m i : ℝ)) b a = c ^ 2 * (rot m b a : ℤ) := by
  fin_cases b <;> fin_cases a <;> simp [rot] <;> ring

theorem sum_dec_sq (n : Fin 4 → Fin 3) : ∑ i, dec (n i) ^ 2 = (nnz n : ℤ) := by
  revert n; decide

theorem needT_eq_Dt (t : Fin 3) : (needT t : ℤ) = Dt t := by fin_cases t <;> rfl

theorem IsV.norm {v : Fin 4 → ℝ} (hv : IsV v) : ∑ i, v i ^ 2 = 1 := by
  obtain ⟨t, n, hn, rfl⟩ := hv
  simp only [mul_pow, ← Finset.mul_sum]
  have h := congrArg (fun z : ℤ => (z : ℝ)) (sum_dec_sq n)
  simp only [Int.cast_sum, Int.cast_pow, Int.cast_natCast] at h
  rw [h, hn, show ((needT t : ℕ) : ℝ) = ((needT t : ℤ) : ℝ) by simp, needT_eq_Dt,
    cT_sq_mul_Dt]

/-- The Clifford unitary of a Clifford quaternion. -/
noncomputable def Uv {v : Fin 4 → ℝ} (hv : IsV v) : Matrix.unitaryGroup (Fin 1 → F2) ℂ :=
  ⟨Uq v, Uq_mem hv.norm⟩

theorem IsV.conj_sig {v : Fin 4 → ℝ} (hv : IsV v) (a : Fin 3) :
    ∃ b : Fin 3, ∃ ε : ℂ, (ε = 1 ∨ ε = -1) ∧ Uq v * sig a * (Uq v)ᴴ = ε • sig b := by
  obtain ⟨t, n, hn, rfl⟩ := hv
  obtain ⟨b, e, hb⟩ := rot_dec t n hn a
  refine ⟨b, if e then 1 else -1, by cases e <;> simp, ?_⟩
  rw [Uq_conj_sig, Finset.sum_eq_single b]
  · rw [rot_smul, hb b]
    simp only [↓reduceIte]
    congr 1
    have := cT_sq_mul_Dt t
    cases e <;> simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg] <;> push_cast <;>
      rw [← Complex.ofReal_one, ← this] <;> push_cast <;> ring
  · intro b' _ hb'
    rw [rot_smul, hb b']
    simp [hb']
  · simp

/-- **The unitary of a Clifford quaternion is a Clifford unitary.** -/
theorem Uv_mem_clifford {v : Fin 4 → ℝ} (hv : IsV v) : Uv hv ∈ Clifford (Fin 1) :=
  mem_clifford_of_conj (hv.conj_sig 0) (hv.conj_sig 2)

/-! ### Every unit quaternion, scaled by `h`, is a mixture of Clifford quaternions -/

/-- `h = (2 + √2)/4`, the inradius of the convex hull of the Clifford quaternions. -/
noncomputable def hh : ℝ := (2 + Real.sqrt 2) / 4

theorem sqrt2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)

theorem hh_pos : 0 < hh := by unfold hh; positivity

theorem one_sub_hh_sq : 1 - hh ^ 2 = (5 - 2 * Real.sqrt 2) / 8 := by
  unfold hh; ring_nf; rw [sqrt2_sq]; ring

/-- `h u` is a convex combination of six Clifford quaternions. -/
def Cover (u : Fin 4 → ℝ) : Prop :=
  ∃ μ : Fin 6 → ℝ, ∃ v : Fin 6 → Fin 4 → ℝ, (∀ k, IsV (v k)) ∧ (∀ k, 0 ≤ μ k) ∧
    ∑ k, μ k = 1 ∧ ∀ i, ∑ k, μ k * v k i = hh * u i

theorem cover_of_cert {w : Fin 4 → ℝ} (b : Fin 4 → Fin 4 → ℝ) (c : Fin 4 → ℝ)
    (hb : ∀ k, IsV (b k)) (hc : ∀ k, 0 ≤ c k) (hsum : hh * ∑ k, c k ≤ 1)
    (heq : ∀ i, ∑ k, c k * b k i = w i) : Cover w := by
  set r := 1 - hh * ∑ k, c k
  have hneg : IsV fun i => (fun _ => (-1 : ℝ)) i * b 0 ((1 : Equiv.Perm (Fin 4)) i) :=
    (hb 0).signedPerm 1 _ fun _ => Or.inr rfl
  refine ⟨![hh * c 0, hh * c 1, hh * c 2, hh * c 3, r / 2, r / 2],
    ![b 0, b 1, b 2, b 3, b 0, fun i => -b 0 i], ?_, ?_, ?_, ?_⟩
  · intro k; fin_cases k
    · exact hb 0
    · exact hb 1
    · exact hb 2
    · exact hb 3
    · exact hb 0
    · simpa using hneg
  · intro k
    fin_cases k <;>
      simp only [Fin.isValue, Fin.zero_eta, cons_val_zero, Fin.mk_one, cons_val_one,
        Fin.reduceFinMk, cons_val] <;>
      first | exact mul_nonneg hh_pos.le (hc _) | linarith
  · simp only [Fin.sum_univ_six, Fin.sum_univ_four] at hsum ⊢
    simp only [r, Fin.sum_univ_four]
    simp; ring
  · intro i
    rw [← heq i]
    simp only [Fin.sum_univ_six, Fin.sum_univ_four]
    simp; ring

/-- Cauchy–Schwarz in `ℝ⁴`. -/
theorem sq_dot_le (n w : Fin 4 → ℝ) : (∑ i, n i * w i) ^ 2 ≤ (∑ i, n i ^ 2) * ∑ i, w i ^ 2 :=
  Finset.sum_mul_sq_le_sq_mul_sq _ _ _

theorem hh_mul_le_one {n w : Fin 4 → ℝ} (hn : ∑ i, n i ^ 2 = 24 - 16 * Real.sqrt 2)
    (hw : ∑ i, w i ^ 2 = 1) : hh * ∑ i, n i * w i ≤ 1 := by
  have h1 := sq_dot_le n w
  rw [hn, hw, mul_one] at h1
  have h2 : (hh * ∑ i, n i * w i) ^ 2 ≤ 1 := by
    rw [mul_pow]
    calc hh ^ 2 * (∑ i, n i * w i) ^ 2 ≤ hh ^ 2 * (24 - 16 * Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
      _ = 1 := by unfold hh; linear_combination (-Real.sqrt 2 - 5 / 2) * sqrt2_sq
  by_contra hc
  have hc' := not_le.1 hc
  nlinarith

/-- A Clifford quaternion given by its kind and code. -/
noncomputable def bv (t : Fin 3) (n : Fin 4 → Fin 3) : Fin 4 → ℝ := fun i => cT t * dec (n i)

theorem isV_bv (t : Fin 3) (n : Fin 4 → Fin 3) (h : nnz n = needT t) : IsV (bv t n) :=
  ⟨t, n, h, rfl⟩

/-- **The two-cell certificate** on the chamber `w₀ ≥ w₁ ≥ w₂ ≥ w₃ ≥ 0`. -/
theorem cover_sorted {w : Fin 4 → ℝ} (h01 : w 1 ≤ w 0) (h12 : w 2 ≤ w 1) (h23 : w 3 ≤ w 2)
    (h3 : 0 ≤ w 3) (hw : ∑ i, w i ^ 2 = 1) : Cover w := by
  have s0 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  rcases le_total (w 0 - w 1 - w 2 + w 3) 0 with hs | hs
  · -- the facet through `(1,1,1,±1)/2`, `(1,1,0,0)/√2`, `(1,0,1,0)/√2`
    refine cover_of_cert ![bv 1 ![1, 1, 1, 1], bv 1 ![1, 1, 1, 2], bv 2 ![1, 1, 0, 0],
      bv 2 ![1, 0, 1, 0]]
      ![(w 1 + w 2 - w 0) + w 3, (w 1 + w 2 - w 0) - w 3, Real.sqrt 2 * (w 0 - w 2),
        Real.sqrt 2 * (w 0 - w 1)] ?_ ?_ ?_ ?_
    · intro k; fin_cases k <;> exact isV_bv _ _ (by decide)
    · intro k; fin_cases k <;> simp <;> linarith
    · have e : ∑ k, (![(w 1 + w 2 - w 0) + w 3, (w 1 + w 2 - w 0) - w 3,
          Real.sqrt 2 * (w 0 - w 2), Real.sqrt 2 * (w 0 - w 1)] : Fin 4 → ℝ) k =
          ∑ i, (![2 * Real.sqrt 2 - 2, 2 - Real.sqrt 2, 2 - Real.sqrt 2, 0] : Fin 4 → ℝ) i *
            w i := by
        simp only [Fin.sum_univ_four]; simp; ring
      rw [e]
      refine hh_mul_le_one ?_ hw
      simp only [Fin.sum_univ_four]; simp; ring_nf; simp only [sqrt2_sq]; ring
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_four, bv, cT, dec] <;> ring_nf <;>
        simp only [sqrt2_sq] <;> ring
  · -- the facet through `e₀`, `(1,1,1,1)/2`, `(1,1,0,0)/√2`, `(1,0,1,0)/√2`
    refine cover_of_cert ![bv 0 ![1, 0, 0, 0], bv 1 ![1, 1, 1, 1], bv 2 ![1, 1, 0, 0],
      bv 2 ![1, 0, 1, 0]]
      ![w 0 - w 1 - w 2 + w 3, 2 * w 3, Real.sqrt 2 * (w 1 - w 3),
        Real.sqrt 2 * (w 2 - w 3)] ?_ ?_ ?_ ?_
    · intro k; fin_cases k <;> exact isV_bv _ _ (by decide)
    · intro k; fin_cases k <;> simp <;> linarith
    · have e : ∑ k, (![w 0 - w 1 - w 2 + w 3, 2 * w 3, Real.sqrt 2 * (w 1 - w 3),
          Real.sqrt 2 * (w 2 - w 3)] : Fin 4 → ℝ) k =
          ∑ i, (![1, Real.sqrt 2 - 1, Real.sqrt 2 - 1, 3 - 2 * Real.sqrt 2] : Fin 4 → ℝ) i *
            w i := by
        simp only [Fin.sum_univ_four]; simp; ring
      rw [e]
      refine hh_mul_le_one ?_ hw
      simp only [Fin.sum_univ_four]; simp; ring_nf; simp only [sqrt2_sq]; ring
    · intro i
      fin_cases i <;> simp [Fin.sum_univ_four, bv, cT, dec] <;> ring_nf <;>
        simp only [sqrt2_sq] <;> ring

/-- Transport of a certificate by a signed permutation. -/
theorem Cover.transport {w : Fin 4 → ℝ} (hw : Cover w) (σ : Equiv.Perm (Fin 4))
    (s : Fin 4 → ℝ) (hs : ∀ i, s i = 1 ∨ s i = -1) : Cover fun j => s j * w (σ.symm j) := by
  obtain ⟨μ, v, hv, hμ, hμ1, heq⟩ := hw
  refine ⟨μ, fun k j => s j * v k (σ.symm j), fun k => (hv k).signedPerm σ.symm s hs, hμ, hμ1,
    fun j => ?_⟩
  rw [show ∑ k, μ k * (s j * v k (σ.symm j)) = s j * ∑ k, μ k * v k (σ.symm j) by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ => by ring, heq]
  ring

/-- **Every unit quaternion, scaled by `h = (2 + √2)/4`, is a mixture of Clifford
quaternions.** -/
theorem cover {u : Fin 4 → ℝ} (hu : ∑ i, u i ^ 2 = 1) : Cover u := by
  set σ := Tuple.sort fun i => -|u i|
  have hmono := Tuple.monotone_sort fun i => -|u i|
  set w : Fin 4 → ℝ := fun i => |u (σ i)|
  have hanti : ∀ i j, i ≤ j → w j ≤ w i := fun i j hij => by
    have := hmono hij; simp only [Function.comp_apply, neg_le_neg_iff] at this; exact this
  have hw : ∑ i, w i ^ 2 = 1 := by
    simp only [w, sq_abs]
    rw [Equiv.sum_comp σ fun i => u i ^ 2]; exact hu
  have hc := cover_sorted (hanti 0 1 (by decide)) (hanti 1 2 (by decide))
    (hanti 2 3 (by decide)) (abs_nonneg _) hw
  have ht := hc.transport σ (fun j => if 0 ≤ u j then 1 else -1)
    (fun j => by split_ifs <;> simp)
  convert ht using 1
  funext j
  simp only [w, Equiv.apply_symm_apply]
  split_ifs with h
  · rw [abs_of_nonneg h, one_mul]
  · rw [abs_of_neg (not_le.1 h)]; ring

/-! ### From the covering to a mixture of Clifford operations -/

/-- The map `ρ ↦ ∑_{j,l} G_{jl} τ_j ρ τ_l†`. -/
noncomputable def Φ (G : Fin 4 → Fin 4 → ℝ) (ρ : Q1) : Q1 :=
  ∑ j, ∑ l, ((G j l : ℝ) : ℂ) • (τ j * ρ * (τ l)ᴴ)

theorem Uq_conj (w : Fin 4 → ℝ) (ρ : Q1) : Uq w * ρ * (Uq w)ᴴ = Φ (fun j l => w j * w l) ρ := by
  simp only [Uq, Φ, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
    Complex.conj_ofReal, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    Finset.smul_sum, smul_smul, Complex.ofReal_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by rw [mul_comm]

theorem Φ_add (G H : Fin 4 → Fin 4 → ℝ) (ρ : Q1) :
    Φ G ρ + Φ H ρ = Φ (fun j l => G j l + H j l) ρ := by
  simp only [Φ, ← Finset.sum_add_distrib, Complex.ofReal_add, add_smul]

theorem Φ_smul (c : ℝ) (G : Fin 4 → Fin 4 → ℝ) (ρ : Q1) :
    ((c : ℝ) : ℂ) • Φ G ρ = Φ (fun j l => c * G j l) ρ := by
  simp only [Φ, Finset.smul_sum, smul_smul, Complex.ofReal_mul]

theorem Φ_sum (G : Fin 6 → Fin 4 → Fin 4 → ℝ) (ρ : Q1) :
    ∑ k, Φ (G k) ρ = Φ (fun j l => ∑ k, G k j l) ρ := by
  simp only [Φ, Complex.ofReal_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_comm

theorem Uq_conjTranspose_mul (w : Fin 4 → ℝ) :
    (Uq w)ᴴ * Uq w = ((∑ j, w j ^ 2 : ℝ) : ℂ) • (1 : Q1) := by
  apply ext_bits <;> simp only [mul_apply_bits, conjTranspose_apply, Uq_00, Uq_01, Uq_10, Uq_11,
    Matrix.smul_apply, Matrix.one_apply, b0_eq_b1, b1_eq_b0, ↓reduceIte, smul_eq_mul, star_sub,
    star_add, star_neg, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
    Fin.sum_univ_four, mul_one, mul_zero] <;>
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, sq] <;> ring

theorem trace_Uq_conj (w : Fin 4 → ℝ) (ρ : Q1) :
    (Uq w * ρ * (Uq w)ᴴ).trace = ((∑ j, w j ^ 2 : ℝ) : ℂ) * ρ.trace := by
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, Uq_conjTranspose_mul, Matrix.smul_mul,
    Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

/-- `p* = 1 - h²`. -/
noncomputable def pStar : ℝ := 1 - hh ^ 2

theorem pStar_pos : 0 < pStar := by
  rw [pStar, one_sub_hh_sq]
  have : Real.sqrt 2 < 5 / 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  linarith

theorem pStar_le_one : pStar ≤ 1 := by
  rw [pStar]; nlinarith [hh_pos]

/-- **For every `U ∈ SU(2)`, noise `(5 - 2√2)/8` is admissible.** -/
theorem pStar_mem_admissible {U : Q1} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) :
    pStar ∈ admissible U := by
  obtain ⟨q, hq, rfl⟩ := exists_Uq_of_mem hU
  obtain ⟨μ, v, hv, hμ, hμ1, heq⟩ := cover hq
  have hp := pStar_pos
  set d : Fin 6 → Fin 4 → ℝ := fun k j => v k j - hh * q j
  -- `∑ μ_k |v_k - h q|² = p*`
  have hdd : ∑ k, μ k * ∑ j, d k j ^ 2 = pStar := by
    have e : ∀ k, ∑ j, d k j ^ 2 = 1 - 2 * hh * ∑ j, v k j * q j + hh ^ 2 := by
      intro k
      have := (hv k).norm
      simp only [d, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_pow,
        ← Finset.mul_sum, hq, this]
      rw [Finset.sum_congr rfl fun i _ =>
        show 2 * v k i * (hh * q i) = 2 * hh * (v k i * q i) by ring, ← Finset.mul_sum]
      ring
    have hm : ∑ k, μ k * (2 * hh * ∑ j, v k j * q j) = 2 * hh ^ 2 := by
      have e2 : ∀ k, μ k * (2 * hh * ∑ j, v k j * q j) =
          ∑ j, 2 * hh * q j * (μ k * v k j) := fun k => by
        rw [Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [Finset.sum_congr rfl fun k _ => e2 k, Finset.sum_comm]
      simp only [← Finset.mul_sum, heq]
      rw [show ∑ j, 2 * hh * q j * (hh * q j) = 2 * hh ^ 2 * ∑ j, q j ^ 2 by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring, hq, mul_one]
    rw [Finset.sum_congr rfl fun k _ => by rw [e k]]
    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_one,
      hμ1, hm, ← Finset.sum_mul, pStar]
    ring
  set E : Q1 → Q1 := fun ρ => ∑ k, ((μ k / pStar : ℝ) : ℂ) • (Uq (d k) * ρ * (Uq (d k))ᴴ)
  refine ⟨pStar_pos.le, pStar_le_one, E, ⟨?_, ?_⟩, ?_⟩
  · -- Kraus form
    refine ⟨6, fun k => ((Real.sqrt (μ k / pStar) : ℝ) : ℂ) • Uq (d k), fun X => ?_⟩
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Real.mul_self_sqrt (div_nonneg (hμ k) hp.le)]
  · -- trace preservation
    intro ρ
    simp only [E, Matrix.trace_sum, Matrix.trace_smul, trace_Uq_conj, smul_eq_mul]
    have h1 : ∑ k, μ k / pStar * ∑ j, d k j ^ 2 = 1 := by
      simp only [div_mul_eq_mul_div, ← Finset.sum_div, hdd, div_self hp.ne']
    calc ∑ k, ((μ k / pStar : ℝ) : ℂ) * (((∑ j, d k j ^ 2 : ℝ) : ℂ) * ρ.trace)
        = ((∑ k, μ k / pStar * ∑ j, d k j ^ 2 : ℝ) : ℂ) * ρ.trace := by
          push_cast; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = ρ.trace := by rw [h1]; simp
  · -- the mixture
    refine ⟨6, μ, fun k => Uv (hv k), fun k => Uv_mem_clifford (hv k), hμ, hμ1, fun ρ => ?_⟩
    have key : ∀ j l, (1 - pStar) * (q j * q l) +
        ∑ k, pStar * (μ k / pStar * (d k j * d k l)) = ∑ k, μ k * (v k j * v k l) := by
      intro j l
      have e1 : ∀ k, pStar * (μ k / pStar * (d k j * d k l)) = μ k * (v k j * v k l) -
          hh * q l * (μ k * v k j) - hh * q j * (μ k * v k l) + hh ^ 2 * q j * q l * μ k :=
        fun k => by simp only [d]; field_simp; ring
      rw [Finset.sum_congr rfl fun k _ => e1 k]
      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, heq, hμ1,
        pStar]
      ring
    change noisy (Uq q) pStar E ρ = ∑ k, ((μ k : ℝ) : ℂ) • (Uq (v k) * ρ * (Uq (v k))ᴴ)
    simp only [noisy, E, Uq_conj, Φ_smul, Finset.smul_sum]
    simp only [Φ_sum, Φ_add]
    congr 1
    funext j l
    exact key j l

theorem pU_le {U : Q1} (hU : U ∈ Matrix.specialUnitaryGroup (Fin 1 → F2) ℂ) :
    pU U ≤ (5 - 2 * Real.sqrt 2) / 8 := by
  rw [← one_sub_hh_sq]
  exact csInf_le ⟨0, fun _ hp => hp.1⟩ (pStar_mem_admissible hU)

/-- **`θ̃ ≤ (5 - 2√2)/8`.** -/
theorem thetaTilde_le : thetaTilde ≤ (5 - 2 * Real.sqrt 2) / 8 :=
  csSup_le ⟨_, U₀, U₀_mem_specialUnitaryGroup, rfl⟩ fun _ ⟨_, hU, h⟩ => h ▸ pU_le hU

/-- **`θ̃ = (5 - 2√2)/8`.** -/
theorem thetaTilde_eq : thetaTilde = (5 - 2 * Real.sqrt 2) / 8 :=
  le_antisymm thetaTilde_le le_thetaTilde

end WorstCaseNoise

end Clifford
