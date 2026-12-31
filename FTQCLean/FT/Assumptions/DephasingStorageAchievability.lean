/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DephasingStorageUnital

/-!
# Achievability (`Ω(n / (p log(n/ε)))`) and exponential storage with reset under dephasing

This file formalizes two results from `docs/new-results/bgh-dephasing.tex` complementing the
`O(n / p)` storage upper bound of `FTQCLean.FT.Assumptions.DephasingStorage` and
`FTQCLean.FT.Assumptions.DephasingStorageUnital`:

1. **Achievability without fresh qubits (Proposition `prop:ach` of `bgh-dephasing.tex`)**:
   Using a conjugate-basis repetition code `|0̄⟩ = |+⟩^{⊗ L}`, `|1̄⟩ = |-⟩^{⊗ L}` on `L = 2 m + 1`
   code qubits and `L - 1` fresh `|0⟩` ancillas per correction round (every `k = ⌊1/(8p)⌋` steps),
   within the exact unitary closed-system model `DephasingStorage.storageState`:
   * `storage_achievability_exact`: for `0 < p ≤ 1 / 16`, `k = ⌊1 / (8 p)⌋`, odd `L = 2 m + 1 ≥ 3`,
     and `L + (L - 1) * (T / k) ≤ n`, there exist an encoded EPR initial state `ρ₀`, unitaries
     `U t` on `Fin (2 ^ n)`, and a CPTP decoder `Dec` whose decoded state has entanglement fidelity
     at least `1 - ((T / k : ℕ) + 1) * (7 / 16) ^ ((L : ℝ) / 2)` to `|Φ⁺⟩`.
   * `storage_achievability_asymptotic`: for `0 < p ≤ 1 / 16`, `0 < ε < 1`, and any `n : ℕ` with
     `4 ≤ n` and `20 * Real.log (n / ε) ≤ n`, there is a protocol storing half an EPR pair with
     entanglement fidelity at least `1 - ε` for `T ≥ (1 / 480) * n / (p * Real.log (n / ε))` steps.

2. **Exponential storage time with reset (Proposition `prop:unital`(b) of `bgh-dephasing.tex`)**:
   Replacing the unitality restriction of `storage_bound_unital` by a single non-unital CPTP
   operation (reversible syndrome extraction followed by computational-basis reset of the `L - 1`
   ancilla qubits back to `|0⟩`, reusing the same `2 L - 1 ≤ n` qubits at every step):
   * `reset_exponential_storage`: for `0 ≤ p ≤ 1 / 8`, odd `L = 2 m + 1 ≥ 3`, `2 * L - 1 ≤ n`, and
     every `T : ℕ`, entanglement fidelity at least `1 - (T + 1) * (7 / 16) ^ ((L : ℝ) / 2)` is
     achieved in `storageStateUnital`.
   * `reset_exponential_storage_exp`: for `0 < p ≤ 1 / 8`, `0 < ε < 1`, and `5 ≤ n`, entanglement
     fidelity at least `1 - ε` is achieved for `T = exp(Ω(n))` steps
     (`ε * Real.exp (((n : ℝ) - 2) / 6) - 2 ≤ T`).
-/

open Matrix Finset
open scoped Matrix ComplexOrder Kronecker

namespace DephasingStorage

open EntropyFresh

/-! ### Bitstring indexing of `Fin (2 ^ n)` and Pauli expansion of `dephN` -/

section BitstringDephasing

/-- Equivalence between `n`-bit strings `Fin n → Fin 2` and `Fin (2 ^ n)`, recursively aligned
with `EntropyFresh.regEquiv 2`. -/
def bitsEquiv : (n : ℕ) → (Fin n → Fin 2) ≃ Fin (2 ^ n)
  | 0 =>
    { toFun := fun _ => ⟨0, by norm_num⟩
      invFun := fun _ i => Fin.elim0 i
      left_inv := fun f => by ext i; exact Fin.elim0 i
      right_inv := fun x => by ext; have := x.isLt; omega }
  | n + 1 =>
    { toFun := fun x => regEquiv 2 n (x 0, bitsEquiv n (fun i => x i.succ))
      invFun := fun u => Fin.cons ((regEquiv 2 n).symm u).1
        ((bitsEquiv n).symm ((regEquiv 2 n).symm u).2)
      left_inv := fun x => by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp
        · intro j; simp
      right_inv := fun u => by simp }

@[simp] theorem bitsEquiv_succ_apply (n : ℕ) (x : Fin (n + 1) → Fin 2) :
    bitsEquiv (n + 1) x = regEquiv 2 n (x 0, bitsEquiv n (fun i => x i.succ)) := rfl

@[simp] theorem bitsEquiv_symm_regEquiv (n : ℕ) (b : Fin 2) (u : Fin (2 ^ n)) :
    (bitsEquiv (n + 1)).symm (regEquiv 2 n (b, u)) 0 = b := by
  have h : regEquiv 2 n (b, u) =
      bitsEquiv (n + 1) (Fin.cons b ((bitsEquiv n).symm u)) := by
    simp [bitsEquiv_succ_apply]
  rw [h, Equiv.symm_apply_apply]
  rfl

@[simp] theorem bitsEquiv_symm_regEquiv_succ (n : ℕ) (b : Fin 2) (u : Fin (2 ^ n)) (i : Fin n) :
    (bitsEquiv (n + 1)).symm (regEquiv 2 n (b, u)) i.succ = (bitsEquiv n).symm u i := by
  have h : regEquiv 2 n (b, u) =
      bitsEquiv (n + 1) (Fin.cons b ((bitsEquiv n).symm u)) := by
    simp [bitsEquiv_succ_apply]
  rw [h, Equiv.symm_apply_apply]
  rfl

/-- `wt c n` on bitstrings is the product of single-qubit Schur weights `coef c (x i) (y i)`. -/
theorem wt_bitsEquiv (c : ℝ) : ∀ (n : ℕ) (x y : Fin n → Fin 2),
    wt c n (bitsEquiv n x) (bitsEquiv n y) = ∏ i : Fin n, coef c (x i) (y i)
  | 0, _, _ => by simp [wt]
  | n + 1, x, y => by
    rw [bitsEquiv_succ_apply, bitsEquiv_succ_apply, wt_succ_regEquiv,
      wt_bitsEquiv c n, Fin.prod_univ_succ]

theorem wt_mul (c₁ c₂ : ℝ) (n : ℕ) (u v : Fin (2 ^ n)) :
    wt c₁ n u v * wt c₂ n u v = wt (c₁ * c₂) n u v := by
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
  rw [wt_bitsEquiv, wt_bitsEquiv, wt_bitsEquiv, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : x i = y i <;> simp [coef, h]

/-- Composition of two dephasing layers multiplies the contraction factors:
`Φ_{c₁} ∘ Φ_{c₂} = Φ_{c₁ c₂}`. -/
theorem dephN_comp (c₁ c₂ : ℝ) (n : ℕ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    dephN c₁ n (dephN c₂ n X) = dephN (c₁ * c₂) n X := by
  rw [dephN, dephN, dephN, schur_schur]
  exact schur_congr (wt_mul c₁ c₂ n) X

/-- Probability of bitstring error `e : Fin n → Bool` under i.i.d. error rate `q`. -/
def errProb {n : ℕ} (q : ℝ) (e : Fin n → Bool) : ℝ :=
  ∏ i : Fin n, if e i then q else 1 - q

theorem errProb_nonneg {n : ℕ} {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (e : Fin n → Bool) :
    0 ≤ errProb q e :=
  Finset.prod_nonneg fun i _ => by cases e i <;> simp <;> linarith

theorem sum_errProb {n : ℕ} (q : ℝ) : ∑ e : Fin n → Bool, errProb q e = 1 := by
  have h := Fintype.prod_sum (fun (_ : Fin n) (b : Bool) => if b then q else 1 - q)
  simpa [errProb] using h.symm

/-- Sign `(-1)^{⟨e, x⟩}` of the multi-qubit Pauli `Z(e)` on computational basis string `x`. -/
def zSign {n : ℕ} (e : Fin n → Bool) (x : Fin n → Fin 2) : ℂ :=
  ∏ i : Fin n, if e i ∧ x i = 1 then -1 else 1

theorem zSign_mul_self {n : ℕ} (e : Fin n → Bool) (x : Fin n → Fin 2) :
    zSign e x * zSign e x = 1 := by
  rw [zSign, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

theorem star_zSign {n : ℕ} (e : Fin n → Bool) (x : Fin n → Fin 2) :
    star (zSign e x) = zSign e x := by
  rw [zSign, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  split_ifs <;> simp

/-- The multi-qubit Pauli `Z(e)` diagonal unitary matrix on `Fin (2 ^ n)`. -/
noncomputable def zErrorMat {n : ℕ} (e : Fin n → Bool) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun u => zSign e ((bitsEquiv n).symm u)

theorem zErrorMat_conjTranspose {n : ℕ} (e : Fin n → Bool) :
    (zErrorMat e)ᴴ = zErrorMat e := by
  ext u v
  by_cases huv : u = v
  · subst huv; simp [zErrorMat, star_zSign]
  · simp [zErrorMat, huv, Ne.symm huv]

theorem zErrorMat_unitary {n : ℕ} (e : Fin n → Bool) :
    (zErrorMat e)ᴴ * zErrorMat e = 1 := by
  rw [zErrorMat_conjTranspose, zErrorMat, Matrix.diagonal_mul_diagonal]
  ext u v
  by_cases huv : u = v
  · subst huv; simp [zSign_mul_self]
  · simp [huv]

/-- Exact Pauli-`Z` expansion of `dephN (1 - 2 q) n`: dephasing every qubit independently with
probability `q` equals `∑ e, errProb q e • Z(e) X Z(e)ᴴ`. -/
theorem dephN_eq_sum_zError (q : ℝ) (n : ℕ) (X : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    dephN (1 - 2 * q) n X =
      ∑ e : Fin n → Bool, (errProb q e : ℂ) • singleKrausMap (zErrorMat e) X := by
  ext u v
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
  simp only [dephN, schur_apply, wt_bitsEquiv, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, singleKrausMap_apply, zErrorMat_conjTranspose]
  simp only [zErrorMat, Matrix.diagonal_mul, Matrix.mul_diagonal, Equiv.symm_apply_apply]
  have hrearr : ∀ e : Fin n → Bool,
      (errProb q e : ℂ) * (zSign e x * X (bitsEquiv n x) (bitsEquiv n y) * zSign e y) =
        ((errProb q e : ℂ) * zSign e x * zSign e y) * X (bitsEquiv n x) (bitsEquiv n y) :=
    fun e => by ring
  simp_rw [hrearr]
  rw [← Finset.sum_mul]
  congr 1
  have hprod :
      (∏ i : Fin n, coef (1 - 2 * q) (x i) (y i)) =
        ∏ i : Fin n, ∑ b : Bool,
          ((if b then (q : ℂ) else ((1 - q : ℝ) : ℂ)) *
            (if b ∧ x i = 1 then -1 else 1) * (if b ∧ y i = 1 then -1 else 1)) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    generalize x i = a
    generalize y i = b
    fin_cases a <;> fin_cases b <;> simp [coef] <;> ring
  rw [hprod, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [errProb, Complex.ofReal_prod, zSign, zSign, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  cases e i <;> simp

end BitstringDephasing

/-! ### Binomial majority-vote tail bound and iterated dephasing rate -/

section BinomialTail

/-- Hamming weight of a Boolean error pattern `e : Fin L → Bool`. -/
def hammingWeight {L : ℕ} (e : Fin L → Bool) : ℕ :=
  (Finset.univ.filter fun i : Fin L => e i = true).card

theorem errProb_eq_pow {L : ℕ} (q : ℝ) (e : Fin L → Bool) :
    errProb q e = q ^ hammingWeight e * (1 - q) ^ (L - hammingWeight e) := by
  let S := Finset.univ.filter fun i : Fin L => e i = true
  have hS : S.card = hammingWeight e := rfl
  have hSc : Sᶜ.card = L - hammingWeight e := by
    rw [Finset.card_compl, Fintype.card_fin, hS]
  rw [errProb, ← Finset.prod_mul_prod_compl S]
  have h1 : ∏ i ∈ S, (if e i = true then q else 1 - q) = q ^ hammingWeight e := by
    calc ∏ i ∈ S, (if e i = true then q else 1 - q)
        = ∏ _i ∈ S, q := Finset.prod_congr rfl fun i hi => by
            simp [(Finset.mem_filter.1 hi).2]
      _ = q ^ hammingWeight e := by rw [Finset.prod_const, hS]
  have h2 : ∏ i ∈ Sᶜ, (if e i = true then q else 1 - q) = (1 - q) ^ (L - hammingWeight e) := by
    calc ∏ i ∈ Sᶜ, (if e i = true then q else 1 - q)
        = ∏ _i ∈ Sᶜ, (1 - q) := Finset.prod_congr rfl fun i hi => by
            have hne : e i ≠ true := by
              simpa [S, Finset.mem_compl, Finset.mem_filter] using hi
            simp [hne]
      _ = (1 - q) ^ (L - hammingWeight e) := by rw [Finset.prod_const, hSc]
  rw [h1, h2]

/-- Failure probability of an odd-length `L = 2 m + 1` repetition code under i.i.d. error rate `q`:
the probability that strictly more than `m` errors occur. -/
def failProb (m : ℕ) (q : ℝ) : ℝ :=
  ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e), errProb q e

theorem sum_good_errProb (m : ℕ) (q : ℝ) :
    ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => hammingWeight e ≤ m),
      errProb q e = 1 - failProb m q := by
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (2 * m + 1) → Bool)))
    (p := fun e => hammingWeight e ≤ m) (f := errProb q)
  rw [sum_errProb] at hsplit
  have hnot : (Finset.univ.filter fun e : Fin (2 * m + 1) → Bool => ¬hammingWeight e ≤ m) =
      Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e) := by
    ext e; simp
  rw [hnot] at hsplit
  change _ = 1 - ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e),
    errProb q e
  linarith

/-- Elementary majority-vote tail bound: for `L = 2 m + 1` and `0 ≤ q ≤ 1 / 2`,
`failProb m q ≤ (4 * q * (1 - q)) ^ ((2 * m + 1 : ℝ) / 2)`. -/
theorem failProb_le_rpow (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) :
    failProb m q ≤ (4 * q * (1 - q)) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  set L := 2 * m + 1
  have h4nonneg : 0 ≤ 4 * q * (1 - q) := by nlinarith
  have hsqrt_eq : Real.sqrt ((4 * q * (1 - q)) ^ L) = (4 * q * (1 - q)) ^ ((L : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul h4nonneg]
    congr 1; ring
  rw [← hsqrt_eq]
  rcases eq_or_lt_of_le hq0 with rfl | hqpos
  · have hzero : failProb m 0 = 0 := by
      refine Finset.sum_eq_zero fun e he => ?_
      have hgt : m < hammingWeight e := (Finset.mem_filter.1 he).2
      rw [errProb_eq_pow, zero_pow (by omega), zero_mul]
    rw [hzero]
    exact Real.sqrt_nonneg _
  · have h1q : 0 < 1 - q := by linarith
    have hterm : ∀ e ∈ Finset.univ.filter (fun e : Fin L → Bool => m < hammingWeight e),
        errProb q e ≤ Real.sqrt ((q * (1 - q)) ^ L) := by
      intro e he
      have hgt : m < hammingWeight e := (Finset.mem_filter.1 he).2
      have hwle : hammingWeight e ≤ L := by
        simpa [hammingWeight, L] using Finset.card_le_univ (Finset.univ.filter fun i : Fin L =>
          e i = true)
      have h2w : L ≤ 2 * hammingWeight e := by omega
      rw [errProb_eq_pow]
      have hlhs_nonneg : 0 ≤ q ^ hammingWeight e * (1 - q) ^ (L - hammingWeight e) := by positivity
      refine Real.le_sqrt_of_sq_le ?_
      have hratio : (q / (1 - q)) ^ (2 * hammingWeight e - L) ≤ 1 :=
        pow_le_one₀ (by positivity) ((div_le_one h1q).2 (by linarith))
      have hsq : (q ^ hammingWeight e * (1 - q) ^ (L - hammingWeight e)) ^ 2 =
          (q * (1 - q)) ^ L * (q / (1 - q)) ^ (2 * hammingWeight e - L) := by
        rw [mul_pow, mul_pow, div_pow, ← pow_mul, ← pow_mul]
        have hqpow : q ^ L * q ^ (2 * hammingWeight e - L) = q ^ (hammingWeight e * 2) := by
          rw [← pow_add]; congr 1; omega
        have h1qpow : (1 - q) ^ ((L - hammingWeight e) * 2) *
            (1 - q) ^ (2 * hammingWeight e - L) = (1 - q) ^ L := by
          rw [← pow_add]; congr 1; omega
        have hne : (1 - q) ^ (2 * hammingWeight e - L) ≠ 0 := pow_ne_zero _ h1q.ne'
        field_simp [hne]
        calc q ^ (hammingWeight e * 2) * (1 - q) ^ ((L - hammingWeight e) * 2) *
              (1 - q) ^ (2 * hammingWeight e - L)
            = q ^ (hammingWeight e * 2) * ((1 - q) ^ ((L - hammingWeight e) * 2) *
                (1 - q) ^ (2 * hammingWeight e - L)) := by ring
          _ = q ^ (hammingWeight e * 2) * (1 - q) ^ L := by rw [h1qpow]
          _ = (q ^ L * q ^ (2 * hammingWeight e - L)) * (1 - q) ^ L := by rw [hqpow]
          _ = q ^ L * (1 - q) ^ L * q ^ (2 * hammingWeight e - L) := by ring
      rw [hsq]
      nlinarith [pow_nonneg (mul_nonneg hq0 h1q.le) L]
    have hcard : ((Finset.univ.filter (fun e : Fin L → Bool => m < hammingWeight e)).card : ℝ) ≤
        (2 : ℝ) ^ L := by
      have hcl : (Finset.univ.filter fun e : Fin L → Bool => m < hammingWeight e).card ≤ 2 ^ L := by
        calc (Finset.univ.filter fun e : Fin L → Bool => m < hammingWeight e).card
            ≤ Fintype.card (Fin L → Bool) := Finset.card_le_univ _
          _ = 2 ^ L := by simp
      exact_mod_cast hcl
    calc failProb m q
        ≤ ∑ _e ∈ Finset.univ.filter (fun e : Fin L → Bool => m < hammingWeight e),
            Real.sqrt ((q * (1 - q)) ^ L) := Finset.sum_le_sum hterm
      _ = ((Finset.univ.filter (fun e : Fin L → Bool => m < hammingWeight e)).card : ℝ) *
            Real.sqrt ((q * (1 - q)) ^ L) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (2 : ℝ) ^ L * Real.sqrt ((q * (1 - q)) ^ L) :=
            mul_le_mul_of_nonneg_right hcard (Real.sqrt_nonneg _)
      _ = Real.sqrt ((4 * q * (1 - q)) ^ L) := by
            have h2sq : Real.sqrt ((4 : ℝ) ^ L) = (2 : ℝ) ^ L := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 L, pow_mul]
              exact Real.sqrt_sq (by positivity)
            rw [← h2sq, ← Real.sqrt_mul (by positivity), ← mul_pow]
            congr 2; ring

/-- For `0 ≤ q ≤ 1 / 8`, `failProb m q ≤ (7 / 16) ^ ((2 * m + 1 : ℝ) / 2)`. -/
theorem failProb_le_seven_sixteenths (m : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq8 : q ≤ 1 / 8) :
    failProb m q ≤ (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) := by
  refine (failProb_le_rpow m hq0 (by linarith)).trans ?_
  refine Real.rpow_le_rpow (by nlinarith) ?_ (by positivity)
  nlinarith

/-- Effective error probability of `d` consecutive dephasing layers at rate `p`:
`q = (1 - (1 - 2 p)^d) / 2` satisfies `0 ≤ q ≤ d * p` and `1 - 2 q = (1 - 2 p)^d`. -/
theorem iterated_deph_rate {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1 / 2) (d : ℕ) :
    let q := (1 - (1 - 2 * p) ^ d) / 2
    0 ≤ q ∧ q ≤ 1 / 2 ∧ q ≤ d * p ∧ 1 - 2 * q = (1 - 2 * p) ^ d := by
  intro q
  have hc0 : 0 ≤ 1 - 2 * p := by linarith
  have hc1 : 1 - 2 * p ≤ 1 := by linarith
  have hpow0 : 0 ≤ (1 - 2 * p) ^ d := pow_nonneg hc0 d
  have hpow1 : (1 - 2 * p) ^ d ≤ 1 := pow_le_one₀ hc0 hc1
  have hbern : 1 - d * (2 * p) ≤ (1 - 2 * p) ^ d := by
    have h := one_add_mul_le_pow (a := -(2 * p)) (by linarith : (-2 : ℝ) ≤ -(2 * p)) d
    simpa [sub_eq_add_neg, mul_neg] using h
  dsimp only [q]
  refine ⟨by linarith, by linarith, by linarith, by ring⟩

end BinomialTail

/-! ### Conjugate-basis repetition code, syndrome-extraction unitary, and decoder -/

section RepetitionCode

/-- Syndrome `s(c)_j = c 0 ⊕ c (j + 1)` of a length-`2 m + 1` repetition codeword. -/
def repSyn {m : ℕ} (c : Fin (2 * m + 1) → Bool) : Fin (2 * m) → Bool :=
  fun j => xor (c 0) (c ⟨j.val + 1, by omega⟩)

/-- Minimum-weight error `e*(s)` with syndrome `s` for length `2 m + 1`:
`(false, s)` if `wt(s) ≤ m`, else `(true, !s)`. -/
def repMinErr {m : ℕ} (s : Fin (2 * m) → Bool) : Fin (2 * m + 1) → Bool :=
  let flip := decide (m < hammingWeight s)
  fun i =>
    if h : i.val = 0 then flip
    else xor flip (s ⟨i.val - 1, by omega⟩)

theorem repSyn_repMinErr {m : ℕ} (s : Fin (2 * m) → Bool) :
    repSyn (repMinErr s) = s := by
  funext j
  simp only [repSyn, repMinErr, Fin.val_zero, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
    and_false, Nat.add_sub_cancel]
  cases decide (m < hammingWeight s) <;> cases s j <;> rfl

theorem repSyn_xor {m : ℕ} (c₁ c₂ : Fin (2 * m + 1) → Bool) :
    repSyn (fun i => xor (c₁ i) (c₂ i)) = fun j => xor (repSyn c₁ j) (repSyn c₂ j) := by
  funext j
  simp only [repSyn]
  cases c₁ 0 <;> cases c₂ 0 <;> cases c₁ ⟨j.val + 1, by omega⟩ <;>
    cases c₂ ⟨j.val + 1, by omega⟩ <;> rfl

theorem repSyn_not {m : ℕ} (c : Fin (2 * m + 1) → Bool) :
    repSyn (fun i => !c i) = repSyn c := by
  funext j
  simp only [repSyn]
  cases c 0 <;> cases c ⟨j.val + 1, by omega⟩ <;> rfl

theorem repMinErr_repSyn {m : ℕ} {e : Fin (2 * m + 1) → Bool} (he : hammingWeight e ≤ m) :
    repMinErr (repSyn e) = e := by
  have hwt_split : hammingWeight e =
      (if e 0 = true then 1 else 0) +
        (Finset.univ.filter fun j : Fin (2 * m) => e ⟨j.val + 1, by omega⟩ = true).card := by
    rw [hammingWeight]
    let f : Fin (2 * m) → Fin (2 * m + 1) := fun j => ⟨j.val + 1, by omega⟩
    have hf : Function.Injective f := fun a b h => Fin.ext (by
      have := congrArg Fin.val h; dsimp [f] at this; omega)
    have hU : (Finset.univ.filter fun i : Fin (2 * m + 1) => e i = true) =
        (if e 0 = true then {0} else ∅) ∪
          (Finset.univ.filter fun j : Fin (2 * m) => e (f j) = true).map ⟨f, hf⟩ := by
      ext i
      by_cases hi : i = 0
      · subst hi
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        have h0 : ¬∃ j : Fin (2 * m), e (f j) = true ∧ f j = 0 := by
          rintro ⟨j, -, hj⟩; have := congrArg Fin.val hj; simp [f] at this
        cases he0 : e 0 <;> simp [h0]
      · have hi' : 0 < i.val := Nat.pos_of_ne_zero (fun h => hi (Fin.ext h))
        let j : Fin (2 * m) := ⟨i.val - 1, by omega⟩
        have hfj : f j = i := Fin.ext (by simp [f, j]; omega)
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk]
        constructor
        · intro hei
          right; exact ⟨j, by rwa [hfj], hfj⟩
        · rintro (h0 | ⟨j', hj', rfl⟩)
          · split_ifs at h0
            · exact absurd (Finset.mem_singleton.1 h0) hi
            · exact False.elim (Finset.notMem_empty _ h0)
          · exact hj'
    rw [hU, Finset.card_union_of_disjoint, Finset.card_map]
    · congr 1; split_ifs <;> simp
    · rw [Finset.disjoint_left]
      intro i hi1 hi2
      obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi2
      split_ifs at hi1
      · have := congrArg Fin.val (Finset.mem_singleton.1 hi1); simp [f] at this
      · exact Finset.notMem_empty _ hi1
  cases he0 : e 0
  · have hsyn_wt : hammingWeight (repSyn e) ≤ m := by
      have hEq : hammingWeight (repSyn e) =
          (Finset.univ.filter fun j : Fin (2 * m) => e ⟨j.val + 1, by omega⟩ = true).card := by
        simp [hammingWeight, repSyn, he0]
      rw [he0] at hwt_split; simp at hwt_split; omega
    funext i
    simp only [repMinErr, decide_eq_false (by omega : ¬m < hammingWeight (repSyn e))]
    split_ifs with h0
    · have : i = 0 := Fin.ext h0; rw [this, he0]
    · simp only [repSyn, he0, Bool.false_xor]
      congr 1; ext; dsimp; omega
  · have hsyn_wt : m < hammingWeight (repSyn e) := by
      have hEq : hammingWeight (repSyn e) =
          2 * m - (Finset.univ.filter fun j : Fin (2 * m) =>
            e ⟨j.val + 1, by omega⟩ = true).card := by
        have hcompl : (Finset.univ.filter fun j : Fin (2 * m) => repSyn e j = true) =
            (Finset.univ.filter fun j : Fin (2 * m) => e ⟨j.val + 1, by omega⟩ = true)ᶜ := by
          ext j; simp [repSyn, he0]
        rw [hammingWeight, hcompl, Finset.card_compl, Fintype.card_fin]
      rw [he0] at hwt_split; simp at hwt_split; omega
    funext i
    simp only [repMinErr, decide_eq_true hsyn_wt]
    split_ifs with h0
    · have : i = 0 := Fin.ext h0; rw [this, he0]
    · simp only [repSyn, he0, Bool.true_xor, Bool.not_not]
      congr 1; ext; dsimp; omega

/-- Convert `Fin 2` to `Bool` (`0 ↦ false`, `1 ↦ true`). -/
def fin2ToBool (b : Fin 2) : Bool := b.val == 1

/-- Convert `Bool` to `Fin 2` (`false ↦ 0`, `true ↦ 1`). -/
def boolToFin2 (b : Bool) : Fin 2 := if b then 1 else 0

@[simp] theorem fin2ToBool_boolToFin2 (b : Bool) : fin2ToBool (boolToFin2 b) = b := by
  cases b <;> rfl

@[simp] theorem boolToFin2_fin2ToBool (b : Fin 2) : boolToFin2 (fin2ToBool b) = b := by
  fin_cases b <;> rfl

/-- Hadamard matrix `H^{⊗ L}` on the first `L` qubits of an `n`-qubit register (`L ≤ n`),
acting as the identity on the remaining `n - L` qubits. -/
noncomputable def hCodeMat (L n : ℕ) (hL : L ≤ n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun u v =>
    let x := (bitsEquiv n).symm u
    let y := (bitsEquiv n).symm v
    if ∀ i : Fin n, L ≤ i.val → x i = y i then
      ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
        ∏ i : Fin L, if x ⟨i.val, by omega⟩ = 1 ∧ y ⟨i.val, by omega⟩ = 1 then -1 else 1
    else 0

theorem hCodeMat_conjTranspose (L n : ℕ) (hL : L ≤ n) :
    (hCodeMat L n hL)ᴴ = hCodeMat L n hL := by
  ext u v
  simp only [Matrix.conjTranspose_apply, hCodeMat]
  by_cases h : ∀ i : Fin n, L ≤ i.val → (bitsEquiv n).symm u i = (bitsEquiv n).symm v i
  · have h' : ∀ i : Fin n, L ≤ i.val → (bitsEquiv n).symm v i = (bitsEquiv n).symm u i :=
      fun i hi => (h i hi).symm
    change star (if ∀ i : Fin n, L ≤ i.val → (bitsEquiv n).symm v i = (bitsEquiv n).symm u i then
        ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∏ i : Fin L, if (bitsEquiv n).symm v ⟨i.val, by omega⟩ = 1 ∧
            (bitsEquiv n).symm u ⟨i.val, by omega⟩ = 1 then -1 else 1
      else 0) = if ∀ i : Fin n, L ≤ i.val → (bitsEquiv n).symm u i = (bitsEquiv n).symm v i then
        ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          ∏ i : Fin L, if (bitsEquiv n).symm u ⟨i.val, by omega⟩ = 1 ∧
            (bitsEquiv n).symm v ⟨i.val, by omega⟩ = 1 then -1 else 1
      else 0
    rw [ite_eq_left h', ite_eq_left h]
    simp only [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_prod]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hu : (bitsEquiv n).symm u ⟨i.val, by omega⟩ = 1 <;>
      by_cases hv : (bitsEquiv n).symm v ⟨i.val, by omega⟩ = 1 <;> simp [hu, hv]
  · have h' : ¬∀ i : Fin n, L ≤ i.val → (bitsEquiv n).symm v i = (bitsEquiv n).symm u i :=
      fun h' => h fun i hi => (h' i hi).symm
    simp [h, h']

theorem hCodeMat_mul_self (L n : ℕ) (hL : L ≤ n) :
    hCodeMat L n hL * hCodeMat L n hL = 1 := by
  ext u v
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
  obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
  rw [Matrix.mul_apply, ← Equiv.sum_comp (bitsEquiv n)]
  simp only [hCodeMat, Equiv.symm_apply_apply]
  by_cases htail : ∀ i : Fin n, L ≤ i.val → x i = y i
  · let embed : (Fin L → Fin 2) → (Fin n → Fin 2) := fun z i =>
      if h : i.val < L then z ⟨i.val, h⟩ else x i
    have hembed_inj : Function.Injective embed := fun z₁ z₂ hz => by
      funext i
      have hi := congrFun hz ⟨i.val, by omega⟩
      simpa [embed, i.isLt] using hi
    have hsum :
        ∑ z : Fin n → Fin 2,
            (if ∀ i : Fin n, L ≤ i.val → x i = z i then
              ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
                ∏ i : Fin L, if x ⟨i.val, by omega⟩ = 1 ∧ z ⟨i.val, by omega⟩ = 1 then -1 else 1
            else 0) *
            (if ∀ i : Fin n, L ≤ i.val → z i = y i then
              ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
                ∏ i : Fin L, if z ⟨i.val, by omega⟩ = 1 ∧ y ⟨i.val, by omega⟩ = 1 then -1 else 1
            else 0) =
          ∑ z : Fin L → Fin 2,
            ((((2 ^ L : ℕ) : ℝ) : ℂ)⁻¹ *
              ∏ i : Fin L,
                (if x ⟨i.val, by omega⟩ = 1 ∧ z i = 1 then -1 else 1) *
                (if z i = 1 ∧ y ⟨i.val, by omega⟩ = 1 then -1 else 1)) := by
      have hsq : ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ *
          ((Real.sqrt ((2 ^ L : ℕ) : ℝ) : ℝ) : ℂ)⁻¹ = (((2 ^ L : ℕ) : ℝ) : ℂ)⁻¹ := by
        rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
      rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image embed))]
      · rw [Finset.sum_image (fun a _ b _ h => hembed_inj h)]
        refine Finset.sum_congr rfl fun z _ => ?_
        have hx : ∀ i : Fin n, L ≤ i.val → x i = embed z i := fun i hi => by
          simp [embed, Nat.not_lt.2 hi]
        have hy : ∀ i : Fin n, L ≤ i.val → embed z i = y i := fun i hi => by
          rw [← hx i hi]; exact htail i hi
        rw [ite_eq_left hx, ite_eq_left hy]
        simp only [embed, Fin.is_lt, ↓reduceDIte]
        rw [mul_mul_mul_comm, hsq, ← Finset.prod_mul_distrib]
      · intro z _ hz
        by_cases hxz : ∀ i : Fin n, L ≤ i.val → x i = z i
        · exfalso; apply hz
          refine Finset.mem_image.2 ⟨fun i => z ⟨i.val, by omega⟩, Finset.mem_univ _, ?_⟩
          funext i
          by_cases hi : i.val < L
          · simp [embed, hi]
          · simp [embed, hi, hxz i (Nat.not_lt.1 hi)]
        · simp [hxz]
    rw [hsum, ← Finset.mul_sum]
    have hprod_sum :
        (∑ z : Fin L → Fin 2, ∏ i : Fin L,
            ((if x ⟨i.val, by omega⟩ = 1 ∧ z i = 1 then (-1 : ℂ) else 1) *
             (if z i = 1 ∧ y ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1))) =
          ∏ i : Fin L, (if x ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩ then (2 : ℂ) else 0) := by
      rw [← Fintype.prod_sum (fun (i : Fin L) (b : Fin 2) =>
        (if x ⟨i.val, by omega⟩ = 1 ∧ b = 1 then (-1 : ℂ) else 1) *
          (if b = 1 ∧ y ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1))]
      refine Finset.prod_congr rfl fun i _ => ?_
      generalize x ⟨i.val, by omega⟩ = a
      generalize y ⟨i.val, by omega⟩ = b
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_two]
      norm_num
    rw [hprod_sum]
    by_cases hxy : bitsEquiv n x = bitsEquiv n y
    · have hEq : x = y := (bitsEquiv n).injective hxy
      subst hEq
      simp only [Matrix.one_apply_eq, ↓reduceIte, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin]
      simp
    · have hne_xy : x ≠ y := fun h => hxy (congrArg (bitsEquiv n) h)
      have hex : ∃ i : Fin L, x ⟨i.val, by omega⟩ ≠ y ⟨i.val, by omega⟩ := by
        by_contra hall
        push Not at hall
        apply hne_xy; funext i
        by_cases hi : i.val < L
        · exact hall ⟨i.val, hi⟩
        · exact htail i (Nat.not_lt.1 hi)
      obtain ⟨i₀, hi₀⟩ := hex
      have hzero : (∏ i : Fin L,
          if x ⟨i.val, by omega⟩ = y ⟨i.val, by omega⟩ then (2 : ℂ) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])
      rw [hzero, mul_zero, Matrix.one_apply_ne hxy]
  · have hxy : bitsEquiv n x ≠ bitsEquiv n y := by
      intro h; have := (bitsEquiv n).injective h; subst this; exact htail fun _ _ => rfl
    rw [Matrix.one_apply_ne hxy]
    refine Finset.sum_eq_zero fun z _ => ?_
    by_cases h1 : ∀ i : Fin n, L ≤ i.val → x i = z i
    · have h2 : ¬∀ i : Fin n, L ≤ i.val → z i = y i := fun h2 =>
        htail fun i hi => (h1 i hi).trans (h2 i hi)
      simp [h2]
    · simp [h1]

theorem hCodeMat_unitary (L n : ℕ) (hL : L ≤ n) :
    (hCodeMat L n hL)ᴴ * hCodeMat L n hL = 1 := by
  rw [hCodeMat_conjTranspose, hCodeMat_mul_self]

/-- Permutation unitary matrix on `Fin (2 ^ n)` induced by a bijection `σ` on `n`-bit strings:
`(permMat σ *ᵥ ket x) = ket (σ x)`. -/
def permMat {n : ℕ} (σ : (Fin n → Fin 2) ≃ (Fin n → Fin 2)) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun u v => if (bitsEquiv n).symm u = σ ((bitsEquiv n).symm v) then 1 else 0

theorem permMat_unitary {n : ℕ} (σ : (Fin n → Fin 2) ≃ (Fin n → Fin 2)) :
    (permMat σ)ᴴ * permMat σ = 1 := by
  ext u v
  rw [Matrix.mul_apply, ← Equiv.sum_comp (bitsEquiv n)]
  simp only [Matrix.conjTranspose_apply, permMat, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single (σ ((bitsEquiv n).symm u))]
  · by_cases huv : u = v
    · subst huv; simp
    · have hne : σ ((bitsEquiv n).symm u) ≠ σ ((bitsEquiv n).symm v) := fun h =>
        huv ((bitsEquiv n).symm.injective (σ.injective h))
      simp [hne, Matrix.one_apply_ne huv]
  · intro z _ hz; simp [hz]
  · simp

/-- Computational basis ket `|x⟩` on `Fin (2 ^ n)` indexed by a bitstring `x : Fin n → Fin 2`. -/
def basisKet {n : ℕ} (x : Fin n → Fin 2) : Fin (2 ^ n) → ℂ :=
  fun u => if (bitsEquiv n).symm u = x then 1 else 0

theorem permMat_mulVec_basisKet {n : ℕ} (σ : (Fin n → Fin 2) ≃ (Fin n → Fin 2))
    (x : Fin n → Fin 2) :
    permMat σ *ᵥ basisKet x = basisKet (σ x) := by
  ext u
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (bitsEquiv n)]
  simp only [permMat, basisKet, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

/-- Combine `L` code bits `v : Fin L → Bool` with tail ancilla bits `a : Fin n → Fin 2`. -/
def mergeCodeAnc {L n : ℕ} (v : Fin L → Bool) (a : Fin n → Fin 2) : Fin n → Fin 2 :=
  fun i => if h : i.val < L then boolToFin2 (v ⟨i.val, h⟩) else a i

/-- Tail sign `∏_{i ≥ L} (-1)^{e_i a_i}` of `zErrorMat e` on ancilla configuration `a`. -/
def zTailSign (L n : ℕ) (e : Fin n → Bool) (a : Fin n → Fin 2) : ℂ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin n => L ≤ i.val),
    if e i ∧ a i = 1 then -1 else 1

theorem zTailSign_mul_star (L n : ℕ) (e : Fin n → Bool) (a : Fin n → Fin 2) :
    zTailSign L n e a * star (zTailSign L n e a) = 1 := by
  rw [zTailSign, star_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun i _ => ?_
  split_ifs <;> norm_num

/-- Action of `zErrorMat e` on `hCodeMat *ᵥ basisKet (mergeCodeAnc v a)`: flips the code bits `v`
by `e|_L` and multiplies by the code-independent sign `zTailSign L n e a`. -/
theorem zErrorMat_mulVec_hCodeMat {L n : ℕ} (hL : L ≤ n) (e : Fin n → Bool)
    (v : Fin L → Bool) (a : Fin n → Fin 2) :
    zErrorMat e *ᵥ (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) =
      zTailSign L n e a • (hCodeMat L n hL *ᵥ
        basisKet (mergeCodeAnc (fun i : Fin L => xor (v i) (e ⟨i.val, by omega⟩)) a)) := by
  ext u
  obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
  have hmul_basis : ∀ y : Fin n → Fin 2,
      (hCodeMat L n hL *ᵥ basisKet y) (bitsEquiv n x) =
        hCodeMat L n hL (bitsEquiv n x) (bitsEquiv n y) := fun y => by
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (bitsEquiv n)]
    rw [Finset.sum_eq_single y]
    · simp [basisKet]
    · intro z _ hz; simp [basisKet, hz]
    · simp
  simp only [zErrorMat, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
    Equiv.symm_apply_apply, hmul_basis, hCodeMat]
  have htail_iff :
      (∀ i : Fin n, L ≤ i.val → x i = mergeCodeAnc v a i) ↔
        (∀ i : Fin n, L ≤ i.val → x i = a i) := by
    constructor <;> intro h i hi
    · simpa [mergeCodeAnc, Nat.not_lt.2 hi] using h i hi
    · simpa [mergeCodeAnc, Nat.not_lt.2 hi] using h i hi
  have htail_iff' :
      (∀ i : Fin n, L ≤ i.val →
          x i = mergeCodeAnc (fun j : Fin L => xor (v j) (e ⟨j.val, by omega⟩)) a i) ↔
        (∀ i : Fin n, L ≤ i.val → x i = a i) := by
    constructor <;> intro h i hi
    · simpa [mergeCodeAnc, Nat.not_lt.2 hi] using h i hi
    · simpa [mergeCodeAnc, Nat.not_lt.2 hi] using h i hi
  by_cases ht : ∀ i : Fin n, L ≤ i.val → x i = a i
  · rw [ite_eq_left (htail_iff.2 ht), ite_eq_left (htail_iff'.2 ht)]
    have hz_split : zSign e x = zTailSign L n e a * ∏ i : Fin L,
        if e ⟨i.val, by omega⟩ ∧ x ⟨i.val, by omega⟩ = 1 then -1 else 1 := by
      rw [zSign, zTailSign,
        ← Finset.prod_mul_prod_compl (Finset.univ.filter fun i : Fin n => L ≤ i.val)]
      congr 1
      · refine Finset.prod_congr rfl fun i hi => ?_
        rw [ht i (Finset.mem_filter.1 hi).2]
      · let emb : Fin L ↪ Fin n :=
          ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
        have hcompl : (Finset.univ.filter fun i : Fin n => L ≤ i.val)ᶜ =
            Finset.univ.map emb := by
          ext i
          simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_le,
            Finset.mem_map, emb]
          exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
        rw [hcompl, Finset.prod_map]
        rfl
    rw [hz_split]
    have hprod_eq :
        (∏ i : Fin L, if e ⟨i.val, by omega⟩ ∧ x ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1) *
          (∏ i : Fin L, if x ⟨i.val, by omega⟩ = 1 ∧
              mergeCodeAnc v a ⟨i.val, by omega⟩ = 1 then (-1 : ℂ) else 1) =
        ∏ i : Fin L, if x ⟨i.val, by omega⟩ = 1 ∧
            mergeCodeAnc (fun j : Fin L => xor (v j) (e ⟨j.val, by omega⟩)) a ⟨i.val, by omega⟩ = 1
          then (-1 : ℂ) else 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      simp only [mergeCodeAnc, i.isLt, ↓reduceDIte]
      generalize x ⟨i.val, by omega⟩ = xb
      cases e ⟨i.val, by omega⟩ <;> cases v i <;> fin_cases xb <;> simp [boolToFin2]
    rw [← hprod_eq]
    ring
  · rw [ite_eq_right (mt htail_iff.1 ht), ite_eq_right (mt htail_iff'.1 ht), mul_zero, mul_zero]

/-- Encoded EPR state vector with code-qubit `Z`-error `e : Fin L → Bool` and ancilla register
in computational basis state `a : Fin n → Fin 2`:
`(1 / √2) (|0⟩_R ⊗ H^{⊗ L} |e, a⟩ + |1⟩_R ⊗ H^{⊗ L} |¬e, a⟩)`. -/
noncomputable def codeErrVec {L n : ℕ} (hL : L ≤ n) (e : Fin L → Bool) (a : Fin n → Fin 2) :
    Fin 2 × Fin (2 ^ n) → ℂ :=
  fun p => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
    (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc (if p.1 = 0 then e else fun i => !e i) a)) p.2

/-- Density matrix `|Ψ(e, a)⟩⟨Ψ(e, a)|` of the encoded EPR state with `Z`-error `e` and ancillas
`a`. -/
noncomputable def codeErrMat {L n : ℕ} (hL : L ≤ n) (e : Fin L → Bool) (a : Fin n → Fin 2) :
    Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  Matrix.vecMulVec (codeErrVec hL e a) (star (codeErrVec hL e a))

/-- Error-free encoded EPR density matrix `codeErrMat hL (fun _ => false) a`. -/
noncomputable abbrev codeMat {L n : ℕ} (hL : L ≤ n) (a : Fin n → Fin 2) :
    Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ :=
  codeErrMat hL (fun _ => false) a

theorem codeErrMat_posSemidef {L n : ℕ} (hL : L ≤ n) (e : Fin L → Bool) (a : Fin n → Fin 2) :
    (codeErrMat hL e a).PosSemidef :=
  posSemidef_vecMulVec_self_star (codeErrVec hL e a)

theorem basisKet_dotProduct {n : ℕ} (x y : Fin n → Fin 2) :
    star (basisKet x) ⬝ᵥ basisKet y = if x = y then 1 else 0 := by
  rw [dotProduct, ← Equiv.sum_comp (bitsEquiv n)]
  simp only [Pi.star_apply, basisKet, Equiv.symm_apply_apply]
  rw [Finset.sum_eq_single y]
  · by_cases hxy : x = y
    · subst hxy; simp
    · simp [hxy, Ne.symm hxy]
  · intro z _ hz; simp [hz]
  · simp

theorem codeErrVec_norm {L n : ℕ} (hL : L ≤ n) (e : Fin L → Bool) (a : Fin n → Fin 2) :
    star (codeErrVec hL e a) ⬝ᵥ codeErrVec hL e a = 1 := by
  have hket_norm : ∀ v : Fin L → Bool,
      star (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) ⬝ᵥ
        (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) = 1 := fun v => by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hCodeMat_unitary, Matrix.one_mulVec, basisKet_dotProduct]
    simp
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Pi.star_apply, codeErrVec, Complex.star_def, map_mul, map_inv₀,
    Complex.conj_ofReal, ↓reduceIte, one_ne_zero]
  have hsplit : ∀ v : Fin L → Bool,
      ∑ u : Fin (2 ^ n),
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (starRingEnd ℂ) ((hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) u) *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) u) = (2 : ℂ)⁻¹ := fun v => by
    calc ∑ u : Fin (2 ^ n),
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ) ((hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) u) *
            (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
              (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) u)
        = (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) *
            (star (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a)) ⬝ᵥ
              (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v a))) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun u _ => by
              simp only [Pi.star_apply, Complex.star_def]; ring
      _ = (2 : ℂ)⁻¹ := by rw [hsq, hket_norm v, mul_one]
  rw [hsplit e, hsplit (fun i => !e i)]
  norm_num

theorem codeErrMat_trace {L n : ℕ} (hL : L ≤ n) (e : Fin L → Bool) (a : Fin n → Fin 2) :
    (codeErrMat hL e a).trace = 1 := by
  have h : (codeErrMat hL e a).trace = star (codeErrVec hL e a) ⬝ᵥ codeErrVec hL e a := by
    simp only [Matrix.trace, Matrix.diag, codeErrMat, Matrix.vecMulVec_apply, dotProduct,
      Pi.star_apply]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  rw [h, codeErrVec_norm]

theorem partialTraceRight_codeErrMat {L n : ℕ} (hL : L ≤ n) (hLpos : 0 < L)
    (e : Fin L → Bool) (a : Fin n → Fin 2) :
    partialTraceRight (codeErrMat hL e a) =
      ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = (2 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have hinner : ∀ v₁ v₂ : Fin L → Bool,
      ∑ u : Fin (2 ^ n),
        (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₁ a)) u *
          star ((hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₂ a)) u) =
        if v₁ = v₂ then 1 else 0 := fun v₁ v₂ => by
    have hcomm :
        ∑ u : Fin (2 ^ n),
          (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₁ a)) u *
            star ((hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₂ a)) u) =
        star (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₂ a)) ⬝ᵥ
          (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₁ a)) := by
      rw [dotProduct]
      refine Finset.sum_congr rfl fun u _ => by simp only [Pi.star_apply]; ring
    rw [hcomm, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hCodeMat_unitary, Matrix.one_mulVec, basisKet_dotProduct]
    by_cases h12 : v₁ = v₂
    · subst h12; simp
    · have hne : mergeCodeAnc v₂ a ≠ mergeCodeAnc v₁ a := fun h => h12 <| by
        funext i
        have hi := congrFun h ⟨i.val, by omega⟩
        simp only [mergeCodeAnc, i.isLt, ↓reduceDIte] at hi
        have hbi : v₂ i = v₁ i := by simpa using congrArg fin2ToBool hi
        exact hbi.symm
      simp [h12, hne]
  have hne : e ≠ fun i => !e i := fun h => by
    have h0 := congrFun h ⟨0, hLpos⟩
    cases he0 : e ⟨0, hLpos⟩ <;> simp [he0] at h0
  ext b₁ b₂
  rw [partialTraceRight_apply]
  simp only [codeErrMat, Matrix.vecMulVec_apply, Pi.star_apply, codeErrVec, Complex.star_def,
    map_mul, map_inv₀, Complex.conj_ofReal]
  have hfactor : ∀ v₁ v₂ : Fin L → Bool,
      ∑ u : Fin (2 ^ n),
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₁ a)) u *
          (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
            (starRingEnd ℂ) ((hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc v₂ a)) u)) =
        (2 : ℂ)⁻¹ * (if v₁ = v₂ then 1 else 0) := fun v₁ v₂ => by
    rw [← hinner v₁ v₂, ← hsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => by simp only [Complex.star_def]; ring
  fin_cases b₁ <;> fin_cases b₂
  · simpa using hfactor e e
  · simpa [hne] using hfactor e (fun i => !e i)
  · simpa [Ne.symm hne] using hfactor (fun i => !e i) e
  · simpa using hfactor (fun i => !e i) (fun i => !e i)

/-- `id ⊗ singleKrausMap (U)` on a rank-1 bipartite density matrix `vecMulVec ψ (star ψ)` equals
`vecMulVec ((id ⊗ U) ψ) (star ((id ⊗ U) ψ))`. -/
theorem idTensorMap_singleKrausMap_vecMulVec {α β : Type*} [Fintype β]
    (U : Matrix β β ℂ) (ψ : α × β → ℂ) :
    idTensorMap (singleKrausMap U) (Matrix.vecMulVec ψ (star ψ)) =
      Matrix.vecMulVec (fun p => (U *ᵥ fun b => ψ (p.1, b)) p.2)
        (star fun p => (U *ᵥ fun b => ψ (p.1, b)) p.2) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [idTensorMap_apply, singleKrausMap_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    bipartiteBlock_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mulVec, dotProduct,
    star_sum]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  simp only [star_mul']
  ring

/-- Action of `id ⊗ Z(e)` on `codeMat a`: produces `codeErrMat (e|_L) a` exactly. -/
theorem idTensorMap_zErrorMat_codeMat {L n : ℕ} (hL : L ≤ n) (e : Fin n → Bool)
    (a : Fin n → Fin 2) :
    idTensorMap (singleKrausMap (zErrorMat e)) (codeMat hL a) =
      codeErrMat hL (fun i : Fin L => e ⟨i.val, by omega⟩) a := by
  rw [codeMat, codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
  set s := zTailSign L n e a
  have hs : s * star s = 1 := zTailSign_mul_star L n e a
  have h0 := zErrorMat_mulVec_hCodeMat hL e (fun _ => false) a
  have h1 := zErrorMat_mulVec_hCodeMat hL e (fun _ => true) a
  have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
      (zErrorMat e *ᵥ fun b => codeErrVec hL (fun _ => false) a (p.1, b)) p.2) =
      s • codeErrVec hL (fun i : Fin L => e ⟨i.val, by omega⟩) a := by
    funext ⟨b, u⟩
    rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
    · have hfun : (fun x => codeErrVec hL (fun _ => false) a (0, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc (L := L) (fun _ => false) a)) := by
        funext x; simp [codeErrVec]
      change (zErrorMat e *ᵥ fun x => codeErrVec hL (fun _ => false) a (0, x)) u = _
      rw [hfun, Matrix.mulVec_smul, h0]
      simp only [Pi.smul_apply, smul_eq_mul, codeErrVec, ↓reduceIte, Bool.false_xor, s]
      ring
    · have hfun : (fun x => codeErrVec hL (fun _ => false) a (1, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat L n hL *ᵥ basisKet (mergeCodeAnc (L := L) (fun _ => true) a)) := by
        funext x; simp [codeErrVec]
      change (zErrorMat e *ᵥ fun x => codeErrVec hL (fun _ => false) a (1, x)) u = _
      rw [hfun, Matrix.mulVec_smul, h1]
      simp only [Pi.smul_apply, smul_eq_mul, codeErrVec, one_ne_zero, ↓reduceIte, Bool.true_xor, s]
      ring
  rw [hvec, codeErrMat]
  set ψ := codeErrVec hL (fun i : Fin L => e ⟨i.val, by omega⟩) a
  ext p q
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul']
  calc s * ψ p * (star s * star (ψ q)) = (s * star s) * (ψ p * star (ψ q)) := by ring
    _ = ψ p * star (ψ q) := by rw [hs, one_mul]

/-- Extract the `2 m + 1` code bits `0..2m` from an `n`-bit string. -/
def codeBits (m n : ℕ) (hL : 2 * m + 1 ≤ n) (y : Fin n → Fin 2) : Fin (2 * m + 1) → Bool :=
  fun j => fin2ToBool (y ⟨j.val, by omega⟩)

/-- Extract the `2 m` ancilla bits `[off, off + 2 m)` from an `n`-bit string. -/
def ancBits (m n off : ℕ) (hOff : off + 2 * m ≤ n) (y : Fin n → Fin 2) : Fin (2 * m) → Bool :=
  fun j => fin2ToBool (y ⟨off + j.val, by omega⟩)

/-- Forward map of `corrPerm`. -/
def corrFun (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n)
    (y : Fin n → Fin 2) : Fin n → Fin 2 :=
  let c := codeBits m n (by omega) y
  let a := ancBits m n off hOff y
  let s := repSyn c
  fun i =>
    if h1 : i.val < 2 * m + 1 then
      boolToFin2 (xor (c ⟨i.val, h1⟩) (repMinErr (fun j => xor (s j) (a j)) ⟨i.val, h1⟩))
    else if h2 : off ≤ i.val ∧ i.val < off + 2 * m then
      boolToFin2 (xor (a ⟨i.val - off, by omega⟩) (s ⟨i.val - off, by omega⟩))
    else y i

/-- Inverse map of `corrPerm`. -/
def corrInv (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n)
    (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  let c' := codeBits m n (by omega) z
  let b := ancBits m n off hOff z
  fun i =>
    if h1 : i.val < 2 * m + 1 then
      boolToFin2 (xor (c' ⟨i.val, h1⟩) (repMinErr b ⟨i.val, h1⟩))
    else if h2 : off ≤ i.val ∧ i.val < off + 2 * m then
      boolToFin2 (repSyn c' ⟨i.val - off, by omega⟩)
    else z i

/-- Reversible syndrome-correction bijection on `n`-bit strings using the `L = 2 m + 1` code
qubits (`0..L-1`) and the `2 m` ancilla qubits starting at `off` (`L ≤ off`, `off + 2 m ≤ n`). -/
def corrPerm (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n) :
    (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := corrFun m n off hL hOff
  invFun := corrInv m n off hL hOff
  left_inv y := by
    let c := codeBits m n (by omega) y
    let a := ancBits m n off hOff y
    let s := repSyn c
    let c' : Fin (2 * m + 1) → Bool :=
      fun j => xor (c j) (repMinErr (fun k => xor (s k) (a k)) j)
    let b : Fin (2 * m) → Bool := fun j => xor (a j) (s j)
    have hc' : codeBits m n (by omega) (corrFun m n off hL hOff y) = c' := by
      funext j
      simp only [codeBits, corrFun, j.isLt, ↓reduceDIte, fin2ToBool_boolToFin2]
      rfl
    have hb : ancBits m n off hOff (corrFun m n off hL hOff y) = b := by
      funext j
      have h1 : ¬(off + j.val < 2 * m + 1) := by omega
      have h2 : off ≤ off + j.val ∧ off + j.val < off + 2 * m := by omega
      change fin2ToBool (corrFun m n off hL hOff y ⟨off + j.val, by omega⟩) = b j
      simp only [corrFun, dite_eq_right h1, dite_eq_left h2, fin2ToBool_boolToFin2]
      have hsub : (⟨off + j.val - off, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
    have hb_eq : b = fun j => xor (s j) (a j) := by
      funext j; simp only [b]; cases a j <;> cases s j <;> rfl
    have hsync' : repSyn c' = a := by
      rw [show c' = fun j => xor (c j) (repMinErr (fun k => xor (s k) (a k)) j) from rfl,
        repSyn_xor, repSyn_repMinErr]
      funext j; simp only [s]; cases repSyn c j <;> cases a j <;> rfl
    funext i
    simp only [corrInv, hc', hb]
    by_cases h1 : i.val < 2 * m + 1
    · rw [dite_eq_left h1, hb_eq]
      have hxor : xor (c' ⟨i.val, h1⟩) (repMinErr (fun k => xor (s k) (a k)) ⟨i.val, h1⟩) =
          c ⟨i.val, h1⟩ := by
        simp only [c']
        cases c ⟨i.val, h1⟩ <;>
          cases repMinErr (fun k => xor (s k) (a k)) ⟨i.val, h1⟩ <;> rfl
      rw [hxor]; simp [c, codeBits]
    · by_cases h2 : off ≤ i.val ∧ i.val < off + 2 * m
      · rw [dite_eq_right h1, dite_eq_left h2, hsync']
        have hi : off + (i.val - off) = i.val := by omega
        simp [a, ancBits, hi]
      · rw [dite_eq_right h1, dite_eq_right h2]
        simp only [corrFun, dite_eq_right h1, dite_eq_right h2]
  right_inv z := by
    let c' := codeBits m n (by omega) z
    let b := ancBits m n off hOff z
    let c : Fin (2 * m + 1) → Bool := fun j => xor (c' j) (repMinErr b j)
    let a : Fin (2 * m) → Bool := repSyn c'
    have hc : codeBits m n (by omega) (corrInv m n off hL hOff z) = c := by
      funext j
      simp only [codeBits, corrInv, j.isLt, ↓reduceDIte, fin2ToBool_boolToFin2]
      rfl
    have ha : ancBits m n off hOff (corrInv m n off hL hOff z) = a := by
      funext j
      have h1 : ¬(off + j.val < 2 * m + 1) := by omega
      have h2 : off ≤ off + j.val ∧ off + j.val < off + 2 * m := by omega
      change fin2ToBool (corrInv m n off hL hOff z ⟨off + j.val, by omega⟩) = a j
      simp only [corrInv, dite_eq_right h1, dite_eq_left h2, fin2ToBool_boolToFin2]
      have hsub : (⟨off + j.val - off, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by dsimp; omega)
      rw [hsub]
    have hsync : repSyn c = fun j => xor (a j) (b j) := by
      rw [show c = fun j => xor (c' j) (repMinErr b j) from rfl, repSyn_xor, repSyn_repMinErr]
    have hxor_ab : (fun j => xor (repSyn c j) (a j)) = b := by
      funext j; rw [hsync]; dsimp only; cases a j <;> cases b j <;> rfl
    funext i
    simp only [corrFun, hc, ha]
    by_cases h1 : i.val < 2 * m + 1
    · rw [dite_eq_left h1, hxor_ab]
      have hxor : xor (c ⟨i.val, h1⟩) (repMinErr b ⟨i.val, h1⟩) = c' ⟨i.val, h1⟩ := by
        simp only [c]; cases c' ⟨i.val, h1⟩ <;> cases repMinErr b ⟨i.val, h1⟩ <;> rfl
      rw [hxor]; simp [c', codeBits]
    · by_cases h2 : off ≤ i.val ∧ i.val < off + 2 * m
      · rw [dite_eq_right h1, dite_eq_left h2, hsync]
        dsimp only
        have hxor : xor (a ⟨i.val - off, by omega⟩)
            (xor (a ⟨i.val - off, by omega⟩) (b ⟨i.val - off, by omega⟩)) =
            b ⟨i.val - off, by omega⟩ := by
          cases a ⟨i.val - off, by omega⟩ <;> cases b ⟨i.val - off, by omega⟩ <;> rfl
        rw [hxor]
        have hi : off + (i.val - off) = i.val := by omega
        simp [b, ancBits, hi]
      · rw [dite_eq_right h1, dite_eq_right h2]
        simp only [corrInv, dite_eq_right h1, dite_eq_right h2]

/-- Write syndrome `s : Fin (2 m) → Bool` into the `2 m` ancilla positions starting at `off`. -/
def writeSyn (m n off : ℕ) (a : Fin n → Fin 2) (s : Fin (2 * m) → Bool) : Fin n → Fin 2 :=
  fun i => if h : off ≤ i.val ∧ i.val < off + 2 * m then
    boolToFin2 (s ⟨i.val - off, by omega⟩)
  else a i

/-- Action of `corrPerm` on a weight-`≤ m` error `e` (or its complement `¬e`) with fresh zero
ancillas at `[off, off + 2 m)`: restores `0` (resp. `1`) on the code qubits and writes `repSyn e`
into the ancillas. -/
theorem corrPerm_mergeCodeAnc {m n off : ℕ} (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n)
    {e : Fin (2 * m + 1) → Bool} (he : hammingWeight e ≤ m)
    {a : Fin n → Fin 2} (ha : ∀ i : Fin n, off ≤ i.val → i.val < off + 2 * m → a i = 0)
    (b : Bool) :
    corrPerm m n off hL hOff (mergeCodeAnc (L := 2 * m + 1) (if b then fun i => !e i else e) a) =
      mergeCodeAnc (L := 2 * m + 1) (fun _ => b) (writeSyn m n off a (repSyn e)) := by
  let v : Fin (2 * m + 1) → Bool := if b then fun i => !e i else e
  have hcode : codeBits m n (by omega) (mergeCodeAnc (L := 2 * m + 1) v a) = v := by
    funext j; simp [codeBits, mergeCodeAnc, j.isLt]
  have hanc : ancBits m n off hOff (mergeCodeAnc (L := 2 * m + 1) v a) = fun _ => false := by
    funext j
    have hnot : ¬(off + j.val < 2 * m + 1) := by omega
    have h0 := ha ⟨off + j.val, by omega⟩ (by dsimp; omega) (by dsimp; omega)
    simp [ancBits, mergeCodeAnc, hnot, h0, fin2ToBool]
  have hsyn : repSyn v = repSyn e := by
    cases b
    · rfl
    · exact repSyn_not e
  have hmin : repMinErr (fun j => xor (repSyn v j) false) = e := by
    simp only [Bool.xor_false, hsyn]
    exact repMinErr_repSyn he
  funext i
  change corrFun m n off hL hOff (mergeCodeAnc (L := 2 * m + 1) v a) i = _
  simp only [corrFun, hcode, hanc]
  by_cases h1 : i.val < 2 * m + 1
  · rw [dite_eq_left h1, hmin]
    simp only [mergeCodeAnc, h1, ↓reduceDIte]
    congr 1
    cases b <;> simp only [v, ↓reduceIte, Bool.false_eq_true] <;> cases e ⟨i.val, h1⟩ <;> rfl
  · by_cases h2 : off ≤ i.val ∧ i.val < off + 2 * m
    · rw [dite_eq_right h1, dite_eq_left h2]
      simp only [mergeCodeAnc, dite_eq_right h1, writeSyn, dite_eq_left h2, hsyn, Bool.false_xor]
    · rw [dite_eq_right h1, dite_eq_right h2]
      simp only [mergeCodeAnc, dite_eq_right h1, writeSyn, dite_eq_right h2]

/-- Reversible syndrome-correction unitary `U_corr = H^{⊗ L} · permMat(corrPerm) · H^{⊗ L}` on
`Fin (2 ^ n)`. -/
noncomputable def corrUnitary (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  hCodeMat (2 * m + 1) n (by omega) * permMat (corrPerm m n off hL hOff) *
    hCodeMat (2 * m + 1) n (by omega)

theorem corrUnitary_unitary (m n off : ℕ) (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n) :
    (corrUnitary m n off hL hOff)ᴴ * corrUnitary m n off hL hOff = 1 := by
  set H := hCodeMat (2 * m + 1) n (by omega)
  set P := permMat (corrPerm m n off hL hOff)
  have hH : Hᴴ * H = 1 := hCodeMat_unitary (2 * m + 1) n (by omega)
  have hP : Pᴴ * P = 1 := permMat_unitary (corrPerm m n off hL hOff)
  calc (H * P * H)ᴴ * (H * P * H)
      = Hᴴ * (Pᴴ * ((Hᴴ * H) * (P * H))) := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = Hᴴ * ((Pᴴ * P) * H) := by rw [hH, Matrix.one_mul, Matrix.mul_assoc]
    _ = Hᴴ * H := by rw [hP, Matrix.one_mul]
    _ = 1 := hH

/-- On any encoded EPR state with error weight `≤ m` and zero ancillas at `[off, off + 2 m)`,
`corrUnitary` restores the error-free encoded EPR state and writes `repSyn e` into the ancillas. -/
theorem idTensorMap_corrUnitary_codeErrMat {m n off : ℕ} (hL : 2 * m + 1 ≤ off)
    (hOff : off + 2 * m ≤ n) {e : Fin (2 * m + 1) → Bool} (he : hammingWeight e ≤ m)
    {a : Fin n → Fin 2} (ha : ∀ i : Fin n, off ≤ i.val → i.val < off + 2 * m → a i = 0) :
    idTensorMap (singleKrausMap (corrUnitary m n off hL hOff))
        (codeErrMat (by omega : 2 * m + 1 ≤ n) e a) =
      codeMat (by omega : 2 * m + 1 ≤ n) (writeSyn m n off a (repSyn e)) := by
  rw [codeErrMat, codeMat, codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
  have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
      (corrUnitary m n off hL hOff *ᵥ fun b =>
        codeErrVec (by omega : 2 * m + 1 ≤ n) e a (p.1, b)) p.2) =
      codeErrVec (by omega : 2 * m + 1 ≤ n) (fun _ => false) (writeSyn m n off a (repSyn e)) := by
    funext ⟨b, u⟩
    have hact : ∀ v : Fin (2 * m + 1) → Bool,
        corrUnitary m n off hL hOff *ᵥ
          (hCodeMat (2 * m + 1) n (by omega) *ᵥ basisKet (mergeCodeAnc v a)) =
          hCodeMat (2 * m + 1) n (by omega) *ᵥ
            basisKet (corrPerm m n off hL hOff (mergeCodeAnc v a)) := fun v => by
      rw [corrUnitary, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
        hCodeMat_mul_self, Matrix.mul_one, ← Matrix.mulVec_mulVec, permMat_mulVec_basisKet]
    fin_cases b
    · have hfun : (fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (0, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat (2 * m + 1) n (by omega) *ᵥ basisKet (mergeCodeAnc e a)) := by
        funext x; simp [codeErrVec]
      change (corrUnitary m n off hL hOff *ᵥ
        fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (0, x)) u = _
      rw [hfun, Matrix.mulVec_smul, hact e]
      have h0 := corrPerm_mergeCodeAnc hL hOff he ha false
      simp only [Bool.false_eq_true, ↓reduceIte] at h0
      rw [h0]
      simp [codeErrVec]
    · have hfun : (fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (1, x)) =
          ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
            (hCodeMat (2 * m + 1) n (by omega) *ᵥ
              basisKet (mergeCodeAnc (fun i => !e i) a)) := by
        funext x; simp [codeErrVec]
      change (corrUnitary m n off hL hOff *ᵥ
        fun x => codeErrVec (by omega : 2 * m + 1 ≤ n) e a (1, x)) u = _
      rw [hfun, Matrix.mulVec_smul, hact (fun i => !e i)]
      have h1 := corrPerm_mergeCodeAnc hL hOff he ha true
      simp only [↓reduceIte] at h1
      rw [h1]
      simp [codeErrVec]
  rw [hvec]

/-- Forward map of `decPerm`. -/
def decFun (m n : ℕ) (hL : 2 * m + 1 ≤ n) (y : Fin n → Fin 2) : Fin n → Fin 2 :=
  let c := codeBits m n hL y
  let s := repSyn c
  fun i =>
    if h0 : i.val = 0 then boolToFin2 (xor (c 0) (repMinErr s 0))
    else if h1 : i.val < 2 * m + 1 then boolToFin2 (s ⟨i.val - 1, by omega⟩)
    else y i

/-- Inverse map of `decPerm`. -/
def decInv (m n : ℕ) (hL : 2 * m + 1 ≤ n) (z : Fin n → Fin 2) : Fin n → Fin 2 :=
  let b := fin2ToBool (z ⟨0, by omega⟩)
  let s : Fin (2 * m) → Bool := fun j => fin2ToBool (z ⟨j.val + 1, by omega⟩)
  let c0 := xor b (repMinErr s 0)
  fun i =>
    if h0 : i.val = 0 then boolToFin2 c0
    else if h1 : i.val < 2 * m + 1 then boolToFin2 (xor c0 (s ⟨i.val - 1, by omega⟩))
    else z i

/-- Ancilla-free decoding bijection on `n`-bit strings (`2 * m + 1 ≤ n`): extracts the majority
bit into position `0` and the syndrome into positions `1..2m`, leaving bits `≥ 2 m + 1` fixed. -/
def decPerm (m n : ℕ) (hL : 2 * m + 1 ≤ n) : (Fin n → Fin 2) ≃ (Fin n → Fin 2) where
  toFun := decFun m n hL
  invFun := decInv m n hL
  left_inv y := by
    let c := codeBits m n hL y
    let s := repSyn c
    have hb : fin2ToBool (decFun m n hL y ⟨0, by omega⟩) = xor (c 0) (repMinErr s 0) := by
      simp [decFun, c, s]
    have hs : (fun j : Fin (2 * m) => fin2ToBool (decFun m n hL y ⟨j.val + 1, by omega⟩)) = s := by
      funext j
      have h1 : j.val + 1 < 2 * m + 1 := by omega
      simp only [decFun, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceDIte, h1,
        fin2ToBool_boolToFin2, Nat.add_sub_cancel]
      rfl
    have hc0 : xor (xor (c 0) (repMinErr s 0)) (repMinErr s 0) = c 0 := by
      cases c 0 <;> cases repMinErr s 0 <;> rfl
    funext i
    simp only [decInv, hb, hs, hc0]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simp [c, codeBits, hi]
    · by_cases h1 : i.val < 2 * m + 1
      · rw [dite_eq_right h0, dite_eq_left h1]
        have hs' : fin2ToBool (decFun m n hL y ⟨i.val - 1 + 1, by omega⟩) =
            s ⟨i.val - 1, by omega⟩ := congrFun hs ⟨i.val - 1, by omega⟩
        rw [hs']
        have hi : (i.val - 1) + 1 = i.val := by omega
        have hxor : xor (c 0) (s ⟨i.val - 1, by omega⟩) = c ⟨i.val, h1⟩ := by
          simp only [s, repSyn]
          have hfin : (⟨i.val - 1 + 1, by omega⟩ : Fin (2 * m + 1)) = ⟨i.val, h1⟩ := Fin.ext hi
          rw [hfin]
          cases c 0 <;> cases c ⟨i.val, h1⟩ <;> rfl
        rw [hxor]; simp [c, codeBits]
      · rw [dite_eq_right h0, dite_eq_right h1]
        simp only [decFun, dite_eq_right h0, dite_eq_right h1]
  right_inv z := by
    let b := fin2ToBool (z ⟨0, by omega⟩)
    let s : Fin (2 * m) → Bool := fun j => fin2ToBool (z ⟨j.val + 1, by omega⟩)
    let c0 := xor b (repMinErr s 0)
    let c : Fin (2 * m + 1) → Bool := fun j =>
      if h : j.val = 0 then c0 else xor c0 (s ⟨j.val - 1, by omega⟩)
    have hc : codeBits m n hL (decInv m n hL z) = c := by
      funext j
      change fin2ToBool (decInv m n hL z ⟨j.val, by omega⟩) = c j
      by_cases hj : j.val = 0
      · simp only [decInv, c, dite_eq_left hj, fin2ToBool_boolToFin2]; rfl
      · simp only [decInv, c, dite_eq_right hj, dite_eq_left j.isLt, fin2ToBool_boolToFin2]; rfl
    have hsync : repSyn c = s := by
      funext j
      simp only [repSyn, c, Fin.val_zero, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, Nat.add_sub_cancel]
      cases c0 <;> cases s j <;> rfl
    funext i
    simp only [decFun, hc, hsync]
    by_cases h0 : i.val = 0
    · rw [dite_eq_left h0]
      have hxor : xor (c 0) (repMinErr s 0) = b := by
        simp only [c, Fin.val_zero, ↓reduceDIte, c0]
        cases b <;> cases repMinErr s 0 <;> rfl
      rw [hxor]
      have hi : i = ⟨0, by omega⟩ := Fin.ext h0
      simp [b, hi]
    · by_cases h1 : i.val < 2 * m + 1
      · rw [dite_eq_right h0, dite_eq_left h1]
        have hi : (i.val - 1) + 1 = i.val := by omega
        simp [s, hi]
      · rw [dite_eq_right h0, dite_eq_right h1]
        simp only [decInv, dite_eq_right h0, dite_eq_right h1]

theorem decPerm_mergeCodeAnc {m n : ℕ} (hL : 2 * m + 1 ≤ n)
    {e : Fin (2 * m + 1) → Bool} (he : hammingWeight e ≤ m)
    (a : Fin n → Fin 2) (b : Bool) :
    decPerm m n hL (mergeCodeAnc (L := 2 * m + 1) (if b then fun i => !e i else e) a) =
      fun i : Fin n =>
        if h0 : i.val = 0 then boolToFin2 b
        else if h1 : i.val < 2 * m + 1 then boolToFin2 (repSyn e ⟨i.val - 1, by omega⟩)
        else a i := by
  let v : Fin (2 * m + 1) → Bool := if b then fun i => !e i else e
  have hcode : codeBits m n hL (mergeCodeAnc (L := 2 * m + 1) v a) = v := by
    funext j; simp [codeBits, mergeCodeAnc, j.isLt]
  have hsyn : repSyn v = repSyn e := by
    cases b
    · rfl
    · exact repSyn_not e
  have hmin : repMinErr (repSyn v) = e := by rw [hsyn]; exact repMinErr_repSyn he
  funext i
  change decFun m n hL (mergeCodeAnc (L := 2 * m + 1) v a) i = _
  simp only [decFun, hcode, hmin]
  rw [hsyn]
  by_cases h0 : i.val = 0
  · rw [dite_eq_left h0, dite_eq_left h0]
    congr 1
    cases b <;> simp only [v, ↓reduceIte, Bool.false_eq_true] <;> cases e 0 <;> rfl
  · by_cases h1 : i.val < 2 * m + 1
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_left h1, dite_eq_left h1]
    · rw [dite_eq_right h0, dite_eq_right h0, dite_eq_right h1, dite_eq_right h1]
      simp only [mergeCodeAnc, dite_eq_right h1]

/-- `idTensorMap` of the identity linear map is the identity. -/
theorem idTensorMap_id {δ α : Type*} (X : Matrix (δ × α) (δ × α) ℂ) :
    idTensorMap (LinearMap.id : Matrix α α ℂ →ₗ[ℂ] Matrix α α ℂ) X = X := by
  ext ⟨a, i⟩ ⟨b, j⟩; rfl

/-- Composition rule for `idTensorMap`. -/
theorem idTensorMap_comp {δ α β γ : Type*}
    (T₂ : Matrix β β ℂ →ₗ[ℂ] Matrix γ γ ℂ) (T₁ : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ)
    (X : Matrix (δ × α) (δ × α) ℂ) :
    idTensorMap (T₂ ∘ₗ T₁) X = idTensorMap T₂ (idTensorMap T₁ X) := by
  ext ⟨r₁, c₁⟩ ⟨r₂, c₂⟩
  have hblk : bipartiteBlock (idTensorMap T₁ X) r₁ r₂ = T₁ (bipartiteBlock X r₁ r₂) := by
    ext i j; rfl
  simp only [idTensorMap_apply, LinearMap.comp_apply, hblk]

/-- CPTP decoder for the `L = 2 m + 1` repetition code on `n` qubits (`2 * m + 1 ≤ n`):
applies `H^{⊗ L}`, then `decPerm`, then traces out qubits `1..n-1`. -/
noncomputable def decChannel (m n : ℕ) (hL : 2 * m + 1 ≤ n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ :=
  have hn : n = (n - 1) + 1 := by omega
  partialTraceRightLM (Fin 2) (Fin (2 ^ (n - 1))) ∘ₗ
    equivReindexMap (regEquiv 2 (n - 1)).symm ∘ₗ
    equivReindexMap (finCongr (by rw [← hn])) ∘ₗ
    singleKrausMap (permMat (decPerm m n hL) * hCodeMat (2 * m + 1) n hL)

theorem isKrausCPTP_decChannel (m n : ℕ) (hL : 2 * m + 1 ≤ n) :
    IsKrausCPTP (decChannel m n hL) := by
  have hU : (permMat (decPerm m n hL) * hCodeMat (2 * m + 1) n hL)ᴴ *
      (permMat (decPerm m n hL) * hCodeMat (2 * m + 1) n hL) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc (permMat _)ᴴ,
      permMat_unitary, Matrix.one_mul, hCodeMat_unitary]
  exact isKrausCPTP_comp (isKrausCPTP_comp (isKrausCPTP_comp
    (singleKrausMap_isKrausCPTP _ hU)
    (equivReindexMap_isKrausCPTP _))
    (equivReindexMap_isKrausCPTP _))
    (isKrausCPTP_partialTraceRightLM _ _)

/-- The decoder maps every encoded EPR state with error weight `≤ m` (and arbitrary ancilla state
`a`) exactly to the maximally entangled EPR state `eprMat`. -/
theorem idTensorMap_decChannel_codeErrMat {m n : ℕ} (hL : 2 * m + 1 ≤ n)
    {e : Fin (2 * m + 1) → Bool} (he : hammingWeight e ≤ m) (a : Fin n → Fin 2) :
    idTensorMap (decChannel m n hL) (codeErrMat hL e a) = eprMat := by
  have hn : n = (n - 1) + 1 := by omega
  let eCongr : Fin (2 ^ n) ≃ Fin (2 ^ ((n - 1) + 1)) := finCongr (by rw [← hn])
  let tail : Fin (n - 1) → Fin 2 := fun j =>
    if h1 : j.val + 1 < 2 * m + 1 then boolToFin2 (repSyn e ⟨j.val, by omega⟩)
    else a ⟨j.val + 1, by omega⟩
  let uTail : Fin (2 ^ (n - 1)) := bitsEquiv (n - 1) tail
  let U := permMat (decPerm m n hL) * hCodeMat (2 * m + 1) n hL
  have hUvec : ∀ b : Fin 2, ∀ u : Fin (2 ^ n),
      (U *ᵥ fun x => codeErrVec hL e a (b, x)) u =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          (if eCongr u = regEquiv 2 (n - 1) (b, uTail) then 1 else 0) := by
    intro b u
    simp only [codeErrVec]
    rw [show (fun x => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        (hCodeMat (2 * m + 1) n hL *ᵥ
          basisKet (mergeCodeAnc (if b = 0 then e else fun i => !e i) a)) x) =
        ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (hCodeMat (2 * m + 1) n hL *ᵥ
          basisKet (mergeCodeAnc (if b = 0 then e else fun i => !e i) a)) from rfl,
      Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [show U = permMat (decPerm m n hL) * hCodeMat (2 * m + 1) n hL from rfl,
      Matrix.mulVec_mulVec, Matrix.mul_assoc, hCodeMat_mul_self, Matrix.mul_one,
      permMat_mulVec_basisKet]
    have hperm : decPerm m n hL (mergeCodeAnc (if b = 0 then e else fun i => !e i) a) =
        fun i : Fin n =>
          if h0 : i.val = 0 then b
          else if h1 : i.val < 2 * m + 1 then boolToFin2 (repSyn e ⟨i.val - 1, by omega⟩)
          else a i := by
      fin_cases b
      · simpa [boolToFin2] using decPerm_mergeCodeAnc hL he a false
      · simpa [boolToFin2] using decPerm_mergeCodeAnc hL he a true
    rw [hperm]
    simp only [basisKet]
    have hiff : ((bitsEquiv n).symm u = fun i : Fin n =>
          if h0 : i.val = 0 then b
          else if h1 : i.val < 2 * m + 1 then boolToFin2 (repSyn e ⟨i.val - 1, by omega⟩)
          else a i) ↔ eCongr u = regEquiv 2 (n - 1) (b, uTail) := by
      have hcast : eCongr.symm (regEquiv 2 (n - 1) (b, uTail)) =
          bitsEquiv n (fun i : Fin n =>
            if h0 : i.val = 0 then b
            else if h1 : i.val < 2 * m + 1 then boolToFin2 (repSyn e ⟨i.val - 1, by omega⟩)
            else a i) := by
        apply (finCongr (by rw [← hn] : 2 ^ n = 2 ^ ((n - 1) + 1))).injective
        rw [Equiv.apply_symm_apply]
        have hbits : ∀ (k₁ k₂ : ℕ) (hk : k₁ = k₂) (f : Fin k₁ → Fin 2),
            finCongr (by rw [hk] : 2 ^ k₁ = 2 ^ k₂) (bitsEquiv k₁ f) =
              bitsEquiv k₂ (fun i => f ⟨i.val, by omega⟩) := by
          intro k₁ k₂ hk f; subst hk; rfl
        rw [hbits n ((n - 1) + 1) hn, bitsEquiv_succ_apply]
        refine congrArg (regEquiv 2 (n - 1)) (Prod.ext (by simp) (congrArg (bitsEquiv (n - 1)) ?_))
        funext j
        simp [tail]
      rw [← Equiv.eq_symm_apply eCongr, hcast, Equiv.symm_apply_eq]
    simp only [hiff]
  have hstep1 : idTensorMap (singleKrausMap U) (codeErrMat hL e a) =
      Matrix.vecMulVec
        (fun p : Fin 2 × Fin (2 ^ n) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          if eCongr p.2 = regEquiv 2 (n - 1) (p.1, uTail) then 1 else 0)
        (star fun p : Fin 2 × Fin (2 ^ n) => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
          if eCongr p.2 = regEquiv 2 (n - 1) (p.1, uTail) then 1 else 0) := by
    rw [codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
    congr 1 <;> [funext ⟨b, u⟩; (congr 1; funext ⟨b, u⟩)] <;> exact hUvec b u
  have hcomp : idTensorMap (decChannel m n hL) (codeErrMat hL e a) =
      idTensorMap (partialTraceRightLM (Fin 2) (Fin (2 ^ (n - 1))))
        (idTensorMap (equivReindexMap (regEquiv 2 (n - 1)).symm)
          (idTensorMap (equivReindexMap eCongr)
            (idTensorMap (singleKrausMap U) (codeErrMat hL e a)))) := by
    simp only [decChannel, idTensorMap_comp]
    rfl
  rw [hcomp, hstep1]
  ext ⟨r₁, q₁⟩ ⟨r₂, q₂⟩
  simp only [idTensorMap_apply, partialTraceRightLM, LinearMap.coe_mk, AddHom.coe_mk,
    partialTraceRight_apply, bipartiteBlock_apply, equivReindexMap, LinearEquiv.coe_toLinearMap,
    Matrix.coe_reindexLinearEquiv, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.vecMulVec_apply, Pi.star_apply, Equiv.symm_symm, Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single uTail]
  · simp only [eprMat, Matrix.vecMulVec_apply, Pi.star_apply, eprVec, Complex.star_def,
      map_mul, map_inv₀, Complex.conj_ofReal]
    have hEq1 : (regEquiv 2 (n - 1) (q₁, uTail) = regEquiv 2 (n - 1) (r₁, uTail)) ↔ r₁ = q₁ := by
      simp [eq_comm]
    have hEq2 : (regEquiv 2 (n - 1) (q₂, uTail) = regEquiv 2 (n - 1) (r₂, uTail)) ↔ r₂ = q₂ := by
      simp [eq_comm]
    simp only [hEq1, hEq2]
    by_cases h1 : r₁ = q₁ <;> by_cases h2 : r₂ = q₂ <;> simp [h1, h2]
  · intro t _ ht
    have hne : regEquiv 2 (n - 1) (q₁, t) ≠ regEquiv 2 (n - 1) (r₁, uTail) := fun h =>
      ht (congrArg Prod.snd ((regEquiv 2 (n - 1)).injective h))
    simp [hne]
  · simp

end RepetitionCode

/-! ### Achievability in `storageState`: exact and asymptotic bounds (Proposition `prop:ach`) -/

section Achievability

/-- Sub-probability mixture of error-free encoded EPR states `codeMat` whose ancillas are zero at
every coordinate `≥ cut`, dominated by `ρ` in the Loewner order. -/
def DominatesCodeMix (m n cut : ℕ) (hL : 2 * m + 1 ≤ n) (w : ℝ)
    (ρ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ) : Prop :=
  ∃ μ : (Fin n → Fin 2) → ℝ,
    (∀ a, 0 ≤ μ a) ∧
    (∀ a, μ a ≠ 0 → ∀ i : Fin n, cut ≤ i.val → a i = 0) ∧
    w ≤ ∑ a, μ a ∧
    (ρ - ∑ a, (μ a : ℂ) • codeMat hL a).PosSemidef

/-- Total probability over all `n`-qubit error patterns whose restriction to the `2 m + 1` code
qubits has weight at most `m` equals `1 - failProb m q`. -/
private theorem sum_good_errProb_full (m n : ℕ) (hL : 2 * m + 1 ≤ n) (q : ℝ) :
    ∑ e ∈ Finset.univ.filter
        (fun e : Fin n → Bool =>
          hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m),
        errProb q e = 1 - failProb m q := by
  let split : (Fin n → Bool) ≃ (Fin (2 * m + 1) → Bool) × (Fin (n - (2 * m + 1)) → Bool) :=
    { toFun := fun e => (fun i => e ⟨i.val, by omega⟩, fun j => e ⟨2 * m + 1 + j.val, by omega⟩)
      invFun := fun p i =>
        if h : i.val < 2 * m + 1 then p.1 ⟨i.val, h⟩
        else p.2 ⟨i.val - (2 * m + 1), by omega⟩
      left_inv := fun e => by
        funext i
        by_cases h : i.val < 2 * m + 1
        · simp [h]
        · simp only [dite_eq_right h]
          congr 1; ext; dsimp; omega
      right_inv := fun ⟨e₁, e₂⟩ => Prod.ext
        (by funext i; simp only [i.isLt, ↓reduceDIte])
        (by
          funext j
          have hn : ¬(2 * m + 1 + j.val < 2 * m + 1) := by omega
          simp only [dite_eq_right hn]
          congr 1; ext; dsimp; omega) }
  have herr_split : ∀ p : (Fin (2 * m + 1) → Bool) × (Fin (n - (2 * m + 1)) → Bool),
      errProb q (split.symm p) = errProb q p.1 * errProb q p.2 := fun ⟨e₁, e₂⟩ => by
    rw [errProb, errProb, errProb, ← Finset.prod_mul_prod_compl
      (Finset.univ.filter fun i : Fin n => i.val < 2 * m + 1)]
    congr 1
    · let emb : Fin (2 * m + 1) ↪ Fin n :=
        ⟨fun i => ⟨i.val, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩
      have hS : Finset.univ.filter (fun i : Fin n => i.val < 2 * m + 1) =
          Finset.univ.map emb := by
        ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map, emb]
        exact ⟨fun h => ⟨⟨i.val, h⟩, rfl⟩, fun ⟨j, hj⟩ => hj ▸ j.isLt⟩
      rw [hS, Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => by
        change (if split.symm (e₁, e₂) ⟨i.val, by omega⟩ then q else 1 - q) = _
        simp only [split, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
    · let emb : Fin (n - (2 * m + 1)) ↪ Fin n :=
        ⟨fun j => ⟨2 * m + 1 + j.val, by omega⟩,
          fun a b h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega)⟩
      have hSc : (Finset.univ.filter fun i : Fin n => i.val < 2 * m + 1)ᶜ =
          Finset.univ.map emb := by
        ext i; simp only [Finset.mem_compl, Finset.mem_filter, Finset.mem_univ, true_and, not_lt,
          Finset.mem_map, emb]
        constructor
        · intro h
          refine ⟨⟨i.val - (2 * m + 1), by omega⟩, ?_⟩
          apply Fin.ext; change 2 * m + 1 + (i.val - (2 * m + 1)) = i.val; omega
        · rintro ⟨j, hj⟩
          have hval : 2 * m + 1 + j.val = i.val := congrArg Fin.val hj
          omega
      rw [hSc, Finset.prod_map]
      refine Finset.prod_congr rfl fun j _ => by
        have hn : ¬(2 * m + 1 + j.val < 2 * m + 1) := by omega
        change (if split.symm (e₁, e₂) ⟨2 * m + 1 + j.val, by omega⟩ then q else 1 - q) = _
        simp only [split, Equiv.coe_fn_symm_mk, dite_eq_right hn, Nat.add_sub_cancel_left]
  have hsum_eq :
      ∑ e ∈ Finset.univ.filter
          (fun e : Fin n → Bool =>
            hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m),
          errProb q e =
        ∑ p ∈ (Finset.univ.filter fun e₁ : Fin (2 * m + 1) → Bool => hammingWeight e₁ ≤ m) ×ˢ
          (Finset.univ : Finset (Fin (n - (2 * m + 1)) → Bool)), errProb q (split.symm p) := by
    refine Finset.sum_nbij' (fun e => split e) (fun p => split.symm p) ?_ ?_ ?_ ?_ ?_
    · intro e he
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      simp [split, he]
    · intro p hp
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hfun : (fun i : Fin (2 * m + 1) => split.symm p ⟨i.val, by omega⟩) = p.1 := by
        funext i; simp only [split, Equiv.coe_fn_symm_mk, i.isLt, ↓reduceDIte]
      rwa [hfun]
    · intro e _; exact split.symm_apply_apply e
    · intro p _; exact split.apply_symm_apply p
    · intro e _; rw [split.symm_apply_apply]
  rw [hsum_eq]
  simp_rw [herr_split]
  rw [Finset.sum_product]
  simp only [← Finset.mul_sum, sum_errProb, mul_one, sum_good_errProb]

/-- Action of `id ⊗ dephN (1 - 2 q) n` on `codeMat hL a`. -/
private theorem idTensorMap_dephN_codeMat {L n : ℕ} (hL : L ≤ n) (q : ℝ) (a : Fin n → Fin 2) :
    idTensorMap (dephN (1 - 2 * q) n) (codeMat hL a) =
      ∑ e : Fin n → Bool, (errProb q e : ℂ) •
        codeErrMat hL (fun i : Fin L => e ⟨i.val, by omega⟩) a := by
  have hlin : idTensorMap (dephN (1 - 2 * q) n) (codeMat hL a) =
      ∑ e : Fin n → Bool, (errProb q e : ℂ) •
        idTensorMap (singleKrausMap (zErrorMat e)) (codeMat hL a) := by
    ext ⟨r₁, u⟩ ⟨r₂, v⟩
    simp only [idTensorMap_apply, dephN_eq_sum_zError, Matrix.sum_apply, Matrix.smul_apply,
      smul_eq_mul]
  rw [hlin]
  refine Finset.sum_congr rfl fun e _ => by rw [idTensorMap_zErrorMat_codeMat]

/-- One noisy block of `d` dephasing layers (effective rate `q`) followed by `corrUnitary` on
fresh ancillas `[off, off + 2 m)` preserves `DominatesCodeMix`, multiplying the weight by
`1 - failProb m q` and advancing the clean-ancilla cutoff from `off` to `off + 2 m`. -/
theorem dominatesCodeMix_round {m n off : ℕ} (hL : 2 * m + 1 ≤ off) (hOff : off + 2 * m ≤ n)
    {q w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    {ρ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hρ : DominatesCodeMix m n off (by omega) w ρ) :
    DominatesCodeMix m n (off + 2 * m) (by omega) (w * (1 - failProb m q))
      (idTensorMap (singleKrausMap (corrUnitary m n off hL hOff))
        (idTensorMap (dephN (1 - 2 * q) n) ρ)) := by
  obtain ⟨μ, hμ0, hμsupp, hμw, hpsd⟩ := hρ
  have hLn : 2 * m + 1 ≤ n := by omega
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun e => hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m
  let f : (Fin n → Fin 2) × (Fin n → Bool) → (Fin n → Fin 2) := fun p =>
    writeSyn m n off p.1 (repSyn fun i : Fin (2 * m + 1) => p.2 ⟨i.val, by omega⟩)
  let μ' : (Fin n → Fin 2) → ℝ := fun a' =>
    ∑ p ∈ (Finset.univ ×ˢ good).filter (fun p => f p = a'), μ p.1 * errProb q p.2
  have hμ'0 : ∀ a', 0 ≤ μ' a' := fun a' =>
    Finset.sum_nonneg fun p _ => mul_nonneg (hμ0 p.1) (errProb_nonneg hq0 (by linarith) p.2)
  have hμ'supp : ∀ a', μ' a' ≠ 0 → ∀ i : Fin n, off + 2 * m ≤ i.val → a' i = 0 := by
    intro a' ha' i hi
    obtain ⟨p, hp, hpos⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha'
    have hfp : f p = a' := (Finset.mem_filter.1 hp).2
    have hμp : μ p.1 ≠ 0 := left_ne_zero_of_mul hpos
    rw [← hfp]
    have hnot : ¬(off ≤ i.val ∧ i.val < off + 2 * m) := by omega
    simp only [f, writeSyn, hnot, ↓reduceDIte]
    exact hμsupp p.1 hμp i (by omega)
  have hgood_sum : ∑ e ∈ good, errProb q e = 1 - failProb m q :=
    sum_good_errProb_full m n hLn q
  have hμ'w : w * (1 - failProb m q) ≤ ∑ a', μ' a' := by
    have htot : ∑ a', μ' a' = ∑ p ∈ Finset.univ ×ˢ good, μ p.1 * errProb q p.2 := by
      simp only [μ']
      rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
    rw [htot, Finset.sum_product]
    simp only [← Finset.mul_sum, hgood_sum, ← Finset.sum_mul]
    have hfail_le : failProb m q ≤ 1 := by
      rw [failProb]
      calc ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e),
              errProb q e
          ≤ ∑ e : Fin (2 * m + 1) → Bool, errProb q e :=
            Finset.sum_le_univ_sum_of_nonneg (fun e => errProb_nonneg hq0 (by linarith) e)
        _ = 1 := sum_errProb q
    exact mul_le_mul_of_nonneg_right hμw (by linarith)
  refine ⟨μ', hμ'0, hμ'supp, hμ'w, ?_⟩
  let U := singleKrausMap (corrUnitary m n off hL hOff)
  let T := U ∘ₗ dephN (1 - 2 * q) n
  have hT : IsKrausCPTP T :=
    isKrausCPTP_comp (isKrausCPTP_dephN (by linarith) (by linarith) n)
      (singleKrausMap_isKrausCPTP _ (corrUnitary_unitary m n off hL hOff))
  have h1 : (idTensorMap T (ρ - ∑ a, (μ a : ℂ) • codeMat hLn a)).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hT).map_posSemidef hpsd
  have hmap_sub : idTensorMap T (ρ - ∑ a, (μ a : ℂ) • codeMat hLn a) =
      idTensorMap U (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        ∑ a, (μ a : ℂ) • idTensorMap T (codeMat hLn a) := by
    change idTensorMapLM T (ρ - ∑ a, (μ a : ℂ) • codeMat hLn a) = _
    rw [map_sub, map_sum, idTensorMapLM_apply, idTensorMap_comp]
    congr 1
    refine Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
  rw [hmap_sub] at h1
  have hterm_expand : ∀ a, idTensorMap T (codeMat hLn a) =
      ∑ e : Fin n → Bool, (errProb q e : ℂ) •
        idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) :=
    fun a => by
      rw [idTensorMap_comp, idTensorMap_dephN_codeMat]
      change idTensorMapLM U _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun e _ => by rw [map_smul]; rfl
  have hbad_psd :
      (∑ a, (μ a : ℂ) • idTensorMap T (codeMat hLn a) -
        ∑ a', (μ' a' : ℂ) • codeMat hLn a').PosSemidef := by
    have hgood_eq : ∑ a', (μ' a' : ℂ) • codeMat hLn a' =
        ∑ a, ∑ e ∈ good, ((μ a * errProb q e : ℝ) : ℂ) •
          idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) := by
      have h1' : ∑ a', (μ' a' : ℂ) • codeMat hLn a' =
          ∑ p ∈ Finset.univ ×ˢ good, ((μ p.1 * errProb q p.2 : ℝ) : ℂ) • codeMat hLn (f p) := by
        simp only [μ', Complex.ofReal_sum, Finset.sum_smul]
        rw [← Finset.sum_fiberwise_of_maps_to (g := f) (fun _ _ => Finset.mem_univ _)]
        refine Finset.sum_congr rfl fun a' _ => Finset.sum_congr rfl fun p hp => ?_
        rw [(Finset.mem_filter.1 hp).2]
      rw [h1', Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun e he => ?_
      by_cases hμa : μ a = 0
      · simp [hμa]
      · have ha0 : ∀ i : Fin n, off ≤ i.val → i.val < off + 2 * m → a i = 0 := fun i h1' _ =>
          hμsupp a hμa i h1'
        have hge : hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m :=
          (Finset.mem_filter.1 he).2
        rw [show U = singleKrausMap (corrUnitary m n off hL hOff) from rfl,
          idTensorMap_corrUnitary_codeErrMat hL hOff hge ha0]
    rw [hgood_eq]
    have hdiff_eq :
        ∑ a, (μ a : ℂ) • idTensorMap T (codeMat hLn a) -
          ∑ a, ∑ e ∈ good, ((μ a * errProb q e : ℝ) : ℂ) •
            idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) =
        ∑ a, ∑ e ∈ goodᶜ, ((μ a * errProb q e : ℝ) : ℂ) •
          idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [hterm_expand a, Finset.smul_sum, ← Finset.sum_add_sum_compl good]
      have hEq1 : ∑ e ∈ good, (μ a : ℂ) • (errProb q e : ℂ) •
            idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) =
          ∑ e ∈ good, ((μ a * errProb q e : ℝ) : ℂ) •
            idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) :=
        Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
      rw [hEq1, add_sub_cancel_left]
      exact Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
    rw [hdiff_eq]
    refine Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun e _ => ?_
    have hcoeff : 0 ≤ μ a * errProb q e :=
      mul_nonneg (hμ0 a) (errProb_nonneg hq0 (by linarith) e)
    have hUcp := idTensorMapLM_isKrausCPTP (δ := Fin 2)
      (singleKrausMap_isKrausCPTP _ (corrUnitary_unitary m n off hL hOff))
    have hpsd_e := hUcp.map_posSemidef
      (codeErrMat_posSemidef hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a)
    have hsm : ((μ a * errProb q e : ℝ) : ℂ) •
          idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) =
        (μ a * errProb q e) •
          idTensorMap U (codeErrMat hLn (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) := by
      ext i j; simp [Complex.real_smul]
    rw [hsm]
    exact hpsd_e.smul hcoeff
  have htotal : idTensorMap U (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        ∑ a', (μ' a' : ℂ) • codeMat hLn a' =
      (idTensorMap U (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        ∑ a, (μ a : ℂ) • idTensorMap T (codeMat hLn a)) +
      (∑ a, (μ a : ℂ) • idTensorMap T (codeMat hLn a) - ∑ a', (μ' a' : ℂ) • codeMat hLn a') := by
    abel
  rw [htotal]
  exact h1.add hbad_psd

/-- Final decoding step from `DominatesCodeMix`: after one final noise layer `dephN (1 - 2 q) n`
and `decChannel`, the entanglement fidelity to `eprVec` is at least `w * (1 - failProb m q)`. -/
theorem fidelity_decChannel_dephN_ge {m n cut : ℕ} (hL : 2 * m + 1 ≤ n)
    {q w : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2)
    {ρ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ}
    (hρ : DominatesCodeMix m n cut hL w ρ) :
    w * (1 - failProb m q) ≤
      (star eprVec ⬝ᵥ
        (idTensorMap (decChannel m n hL) (idTensorMap (dephN (1 - 2 * q) n) ρ) *ᵥ eprVec)).re := by
  obtain ⟨μ, hμ0, -, hμw, hpsd⟩ := hρ
  let good : Finset (Fin n → Bool) :=
    Finset.univ.filter fun e => hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m
  let D := decChannel m n hL
  let T := D ∘ₗ dephN (1 - 2 * q) n
  have hT : IsKrausCPTP T :=
    isKrausCPTP_comp (isKrausCPTP_dephN (by linarith) (by linarith) n)
      (isKrausCPTP_decChannel m n hL)
  have h1 : (idTensorMap T (ρ - ∑ a, (μ a : ℂ) • codeMat hL a)).PosSemidef :=
    (idTensorMapLM_isKrausCPTP (δ := Fin 2) hT).map_posSemidef hpsd
  have hgood_sum : ∑ e ∈ good, errProb q e = 1 - failProb m q :=
    sum_good_errProb_full m n hL q
  have hdec_ge :
      (idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        (((∑ a, μ a) * (1 - failProb m q) : ℝ) : ℂ) • eprMat).PosSemidef := by
    have hmap_sub : idTensorMap T (ρ - ∑ a, (μ a : ℂ) • codeMat hL a) =
        idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
          ∑ a, (μ a : ℂ) • idTensorMap T (codeMat hL a) := by
      change idTensorMapLM T (ρ - ∑ a, (μ a : ℂ) • codeMat hL a) = _
      rw [map_sub, map_sum, idTensorMapLM_apply, idTensorMap_comp]
      congr 1
      refine Finset.sum_congr rfl fun a _ => by rw [map_smul]; rfl
    rw [hmap_sub] at h1
    have hT_expand : ∀ a, idTensorMap T (codeMat hL a) =
        ∑ e : Fin n → Bool, (errProb q e : ℂ) •
          idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) :=
      fun a => by
        rw [idTensorMap_comp, idTensorMap_dephN_codeMat]
        change idTensorMapLM D _ = _
        rw [map_sum]
        refine Finset.sum_congr rfl fun e _ => by rw [map_smul]; rfl
    have hbad :
        (∑ a, (μ a : ℂ) • idTensorMap T (codeMat hL a) -
          (((∑ a, μ a) * (1 - failProb m q) : ℝ) : ℂ) • eprMat).PosSemidef := by
      have hgood_eq :
          (((∑ a, μ a) * (1 - failProb m q) : ℝ) : ℂ) • eprMat =
            ∑ a, ∑ e ∈ good, ((μ a * errProb q e : ℝ) : ℂ) •
              idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) := by
        rw [← hgood_sum, Finset.sum_mul, Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum, Complex.ofReal_sum, Finset.sum_smul]
        refine Finset.sum_congr rfl fun e he => ?_
        have hge : hammingWeight (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) ≤ m :=
          (Finset.mem_filter.1 he).2
        rw [show D = decChannel m n hL from rfl, idTensorMap_decChannel_codeErrMat hL hge a]
      rw [hgood_eq]
      have hdiff :
          ∑ a, (μ a : ℂ) • idTensorMap T (codeMat hL a) -
            ∑ a, ∑ e ∈ good, ((μ a * errProb q e : ℝ) : ℂ) •
              idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) =
          ∑ a, ∑ e ∈ goodᶜ, ((μ a * errProb q e : ℝ) : ℂ) •
            idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hT_expand a, Finset.smul_sum, ← Finset.sum_add_sum_compl good]
        have hEq1 : ∑ e ∈ good, (μ a : ℂ) • (errProb q e : ℂ) •
              idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) =
            ∑ e ∈ good, ((μ a * errProb q e : ℝ) : ℂ) •
              idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) :=
          Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
        rw [hEq1, add_sub_cancel_left]
        exact Finset.sum_congr rfl fun e _ => by rw [smul_smul, Complex.ofReal_mul]
      rw [hdiff]
      refine Matrix.posSemidef_sum _ fun a _ => Matrix.posSemidef_sum _ fun e _ => ?_
      have hcoeff : 0 ≤ μ a * errProb q e :=
        mul_nonneg (hμ0 a) (errProb_nonneg hq0 (by linarith) e)
      have hDcp := idTensorMapLM_isKrausCPTP (δ := Fin 2) (isKrausCPTP_decChannel m n hL)
      have hpsd_e := hDcp.map_posSemidef
        (codeErrMat_posSemidef hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a)
      have hsm : ((μ a * errProb q e : ℝ) : ℂ) •
            idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) =
          (μ a * errProb q e) •
            idTensorMap D (codeErrMat hL (fun i : Fin (2 * m + 1) => e ⟨i.val, by omega⟩) a) := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact hpsd_e.smul hcoeff
    have htotal : idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
          (((∑ a, μ a) * (1 - failProb m q) : ℝ) : ℂ) • eprMat =
        (idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
          ∑ a, (μ a : ℂ) • idTensorMap T (codeMat hL a)) +
        (∑ a, (μ a : ℂ) • idTensorMap T (codeMat hL a) -
          (((∑ a, μ a) * (1 - failProb m q) : ℝ) : ℂ) • eprMat) := by
      abel
    rw [htotal]
    exact h1.add hbad
  have hquad : 0 ≤ (star eprVec ⬝ᵥ
      ((idTensorMap D (idTensorMap (dephN (1 - 2 * q) n) ρ) -
        (((∑ a, μ a) * (1 - failProb m q) : ℝ) : ℂ) • eprMat) *ᵥ eprVec)).re :=
    (RCLike.nonneg_iff.mp ((Matrix.posSemidef_iff_dotProduct_mulVec.1 hdec_ge).2 eprVec)).1
  have hepr_quad : star eprVec ⬝ᵥ (eprMat *ᵥ eprVec) = 1 := by
    have hmul : eprMat *ᵥ eprVec = eprVec := by
      ext i
      rw [eprMat, Matrix.mulVec, dotProduct]
      calc ∑ j : Fin 2 × Fin 2, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
          = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
            rw [dotProduct, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Matrix.vecMulVec_apply, mul_assoc]
        _ = eprVec i := by rw [eprVec_norm, mul_one]
    rw [hmul, eprVec_norm]
  rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
    hepr_quad, mul_one, Complex.sub_re, Complex.ofReal_re] at hquad
  have hfail_le : failProb m q ≤ 1 := by
    rw [failProb]
    calc ∑ e ∈ Finset.univ.filter (fun e : Fin (2 * m + 1) → Bool => m < hammingWeight e),
            errProb q e
        ≤ ∑ e : Fin (2 * m + 1) → Bool, errProb q e :=
          Finset.sum_le_univ_sum_of_nonneg (fun e => errProb_nonneg hq0 (by linarith) e)
      _ = 1 := sum_errProb q
  have hmul_le : w * (1 - failProb m q) ≤ (∑ a, μ a) * (1 - failProb m q) :=
    mul_le_mul_of_nonneg_right hμw (by linarith)
  linarith

/-- Self-fidelity of the EPR density matrix `eprMat` to `|Φ⁺⟩` is `1`. -/
/-- The maximally entangled pair has fidelity one with itself. -/
theorem eprMat_fidelity_self : (star eprVec ⬝ᵥ (eprMat *ᵥ eprVec)).re = 1 := by
  have hmul : eprMat *ᵥ eprVec = eprVec := by
    ext i; rw [eprMat, Matrix.mulVec, dotProduct]
    calc ∑ j, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
        = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
          rw [dotProduct, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by simp [Matrix.vecMulVec_apply, mul_assoc]
      _ = eprVec i := by rw [eprVec_norm, mul_one]
  rw [hmul, eprVec_norm, Complex.one_re]

/-- **Exact achievability bound under dephasing without fresh qubits** (Proposition `prop:ach` of
`docs/new-results/bgh-dephasing.tex`): for `0 < p ≤ 1 / 16`, `k = ⌊1 / (8 p)⌋`, odd length
`L = 2 m + 1` (`m ≥ 1`), and `T, n : ℕ` with `L + (L - 1) * (T / k) ≤ n`, there exist an encoded
EPR initial state `ρ₀`, unitaries `U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ`, and a CPTP
decoder `Dec` such that in `DephasingStorage.storageState`:
`1 - ((T / k : ℕ) + 1) * (7 / 16) ^ ((L : ℝ) / 2) ≤ ⟨Φ⁺, (id ⊗ Dec)(ρ_T) Φ⁺⟩`. -/
theorem storage_achievability_exact {p : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    {m n T : ℕ} (hm : 1 ≤ m)
    (hn : (2 * m + 1) + 2 * m * (T / Nat.floor (1 / (8 * p))) ≤ n) :
    let k := Nat.floor (1 / (8 * p))
    ∃ (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ t, (U t)ᴴ * U t = 1) ∧
      IsKrausCPTP Dec ∧
      1 - (((T / k : ℕ) : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤
        (star eprVec ⬝ᵥ
          (idTensorMap Dec (storageState (fun _ => 1 - 2 * p) U ρ₀ T) *ᵥ eprVec)).re := by
  intro k
  have hk_ge2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith
  have hk_pos : 0 < k := by omega
  have hkp : (k : ℝ) * p ≤ 1 / 8 := by
    have hfl : (k : ℝ) ≤ 1 / (8 * p) := Nat.floor_le (by positivity)
    have h1 := mul_le_mul_of_nonneg_right hfl hp0.le
    rw [div_mul_eq_mul_div, one_mul, div_eq_mul_inv, mul_inv, ← mul_assoc,
      mul_comm p (8 : ℝ)⁻¹, mul_assoc, mul_inv_cancel₀ hp0.ne', mul_one] at h1
    linarith
  have hLn : 2 * m + 1 ≤ n := by omega
  let R := T / k
  have hhn : (2 * m + 1) + 2 * m * R ≤ n := hn
  let ρ₀ := codeMat hLn (fun _ => 0)
  let U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun t =>
    if h : 0 < t ∧ t % k = 0 ∧ t / k - 1 < R then
      corrUnitary m n ((2 * m + 1) + 2 * m * (t / k - 1))
        (by omega) (by
          have hr : t / k - 1 + 1 ≤ R := by omega
          have hmul : 2 * m * (t / k - 1 + 1) ≤ 2 * m * R := Nat.mul_le_mul_left _ hr
          have hdist : 2 * m * (t / k - 1) + 2 * m = 2 * m * (t / k - 1 + 1) := by ring
          omega)
    else 1
  let Dec := decChannel m n hLn
  refine ⟨ρ₀, U, Dec, codeErrMat_posSemidef hLn _ _, codeErrMat_trace hLn _ _,
    partialTraceRight_codeErrMat hLn (by omega) _ _, ?_, isKrausCPTP_decChannel m n hLn, ?_⟩
  · intro t
    dsimp only [U]
    split_ifs
    · exact corrUnitary_unitary m n _ _ _
    · simp
  · set c := 1 - 2 * p
    set α := (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
    have hα0 : 0 ≤ α := by positivity
    have hα1 : α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
    rcases Nat.eq_zero_or_pos T with rfl | hTpos
    · -- `T = 0`: `storageState ... 0 = ρ₀`, decoder recovers `eprMat` with fidelity `1`
      have hdec0 : idTensorMap Dec ρ₀ = eprMat :=
        idTensorMap_decChannel_codeErrMat hLn (by simp [hammingWeight]) (fun _ => 0)
      simp only [storageState, hdec0, eprMat_fidelity_self, Nat.zero_div, Nat.cast_zero, zero_add,
        one_mul]
      linarith
    · -- `T ≥ 1`: define `preNoise r` recursively and relate to `storageState`
      let R_in := (T - 1) / k
      let rem := (T - 1) % k + 1
      have hR_in_le : R_in ≤ R := Nat.div_le_div_right (by omega)
      have hrem_pos : 1 ≤ rem := by omega
      have hrem_le : rem ≤ k := by have := Nat.mod_lt (T - 1) hk_pos; omega
      have hT_eq : T = R_in * k + rem := by
        have hdm := Nat.div_add_mod (T - 1) k
        have hmul : k * ((T - 1) / k) = R_in * k := mul_comm k ((T - 1) / k)
        change T = R_in * k + ((T - 1) % k + 1)
        omega
      -- Helper: `U` is `1` on all non-multiples of `k`, and `U 0 = 1`
      have hU0 : U 0 = 1 := by simp [U]
      have hU_mid : ∀ r d, 1 ≤ d → d < k → U (r * k + d) = 1 := fun r d hd1 hdk => by
        have hmod : (r * k + d) % k ≠ 0 := by
          rw [mul_comm r k, Nat.mul_add_mod, Nat.mod_eq_of_lt hdk]
          exact Nat.ne_of_gt hd1
        simp only [U, hmod, false_and, and_false, ↓reduceDIte]
      have hcorr_eq : ∀ off₁ off₂ (h1 : 2 * m + 1 ≤ off₁) (h2 : off₁ + 2 * m ≤ n)
          (h1' : 2 * m + 1 ≤ off₂) (h2' : off₂ + 2 * m ≤ n), off₁ = off₂ →
          corrUnitary m n off₁ h1 h2 = corrUnitary m n off₂ h1' h2' := by
        rintro off _ h1 h2 h1' h2' rfl; rfl
      have hU_step : ∀ r (hr : r < R),
          U ((r + 1) * k) = corrUnitary m n ((2 * m + 1) + 2 * m * r)
            (by omega) (by
              have hmul : 2 * m * (r + 1) ≤ 2 * m * R := Nat.mul_le_mul_left _ (by omega)
              have hdist : 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
              omega) := fun r hr => by
        have hpos : 0 < (r + 1) * k := Nat.mul_pos (by omega) hk_pos
        have hmod : ((r + 1) * k) % k = 0 := Nat.mul_mod_left (r + 1) k
        have hdiv : ((r + 1) * k) / k = r + 1 := Nat.mul_div_cancel (r + 1) hk_pos
        have hcond : 0 < (r + 1) * k ∧ ((r + 1) * k) % k = 0 ∧ ((r + 1) * k) / k - 1 < R := by
          refine ⟨hpos, hmod, ?_⟩; omega
        simp only [U, dite_eq_left hcond]
        exact hcorr_eq _ _ _ _ _ _ (by rw [hdiv]; simp)
      -- State after `d` (`1 ≤ d ≤ k`) steps starting from `r * k`
      have hblock_d : ∀ r d, 1 ≤ d → d ≤ k →
          storageState (fun _ => c) U ρ₀ (r * k + d) =
            idTensorMap (dephN (c ^ d) n)
              (idTensorMap (singleKrausMap (U (r * k)))
                (storageState (fun _ => c) U ρ₀ (r * k))) := by
        intro r d hd1 hdk
        induction d with
        | zero => omega
        | succ d ih =>
          rcases Nat.eq_zero_or_pos d with rfl | hdpos
          · simp [storageState, pow_one]
          · have hprev := ih hdpos (by omega)
            rw [show r * k + (d + 1) = (r * k + d) + 1 by omega, storageState, hU_mid r d hdpos
              (by omega), hprev]
            have h1 : singleKrausMap (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = LinearMap.id := by
              apply LinearMap.ext; intro X; simp [singleKrausMap_apply]
            rw [h1, idTensorMap_id, ← idTensorMap_comp]
            have hcomp : dephN c n ∘ₗ dephN (c ^ d) n = dephN (c ^ (d + 1)) n := by
              apply LinearMap.ext; intro X; rw [LinearMap.comp_apply, dephN_comp, pow_succ']
            rw [hcomp]
      -- Invariant by induction on `r ≤ R_in`: `preNoise r` dominates `(1 - α)^r`
      have hinv : ∀ r, r ≤ R_in →
          DominatesCodeMix m n ((2 * m + 1) + 2 * m * r) hLn ((1 - α) ^ r)
            (idTensorMap (singleKrausMap (U (r * k)))
              (storageState (fun _ => c) U ρ₀ (r * k))) := by
        intro r
        induction r with
        | zero =>
          intro _
          simp only [zero_mul, hU0, storageState, pow_zero, mul_zero, add_zero]
          have h1 : singleKrausMap (1 : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) = LinearMap.id := by
            apply LinearMap.ext; intro X; simp [singleKrausMap_apply]
          rw [h1, idTensorMap_id]
          refine ⟨fun a => if a = fun _ => 0 then 1 else 0,
            fun a => by dsimp only; split_ifs <;> norm_num,
            fun a ha i _ => by
              have h0 : a = fun _ => 0 := by by_contra hne; exact ha (ite_eq_right hne)
              rw [h0],
            by simp, ?_⟩
          have hsum : ∑ a : Fin n → Fin 2,
                (((if a = fun _ => 0 then 1 else 0) : ℝ) : ℂ) • codeMat hLn a = ρ₀ := by
            rw [Finset.sum_eq_single (fun _ => 0)]
            · simp [ρ₀]
            · intro a _ ha; simp [ha]
            · simp
          rw [hsum, sub_self]
          exact Matrix.PosSemidef.zero
        | succ r ih =>
          intro hr
          have hr_lt_R : r < R := by omega
          have hprev := ih (by omega)
          have hstep_eq : storageState (fun _ => c) U ρ₀ ((r + 1) * k) =
              idTensorMap (dephN (c ^ k) n)
                (idTensorMap (singleKrausMap (U (r * k)))
                  (storageState (fun _ => c) U ρ₀ (r * k))) := by
            rw [show (r + 1) * k = r * k + k by ring]
            exact hblock_d r k hk_pos le_rfl
          rw [hstep_eq, hU_step r hr_lt_R]
          obtain ⟨hq0, hq1, hqkp, hck⟩ := iterated_deph_rate hp0.le (by linarith) k
          set q := (1 - c ^ k) / 2
          have hq8 : q ≤ 1 / 8 := by linarith
          have hfail : failProb m q ≤ α := failProb_le_seven_sixteenths m hq0 hq8
          have hck' : c ^ k = 1 - 2 * q := by linarith
          rw [hck']
          have hround := dominatesCodeMix_round
            (off := (2 * m + 1) + 2 * m * r) (by omega)
            (by
              have hmul : 2 * m * (r + 1) ≤ 2 * m * R := Nat.mul_le_mul_left _ (by omega)
              have hdist : 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
              omega) hq0 hq1 hprev
          obtain ⟨μ, hμ0, hμsupp, hμw, hpsd⟩ := hround
          refine ⟨μ, hμ0, fun a ha i hi => hμsupp a ha i (by
            have hdist : 2 * m * r + 2 * m = 2 * m * (r + 1) := by ring
            omega), ?_, hpsd⟩
          have hle : (1 - α) ^ (r + 1) ≤ (1 - α) ^ r * (1 - failProb m q) := by
            rw [pow_succ]
            exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) r)
          exact hle.trans hμw
      -- Final block of `rem ≤ k` steps + `Dec`
      have hfinal := hinv R_in le_rfl
      change 1 - ((R : ℝ) + 1) * α ≤ (star eprVec ⬝ᵥ
        (idTensorMap Dec (storageState (fun _ => c) U ρ₀ T) *ᵥ eprVec)).re
      rw [hT_eq, hblock_d R_in rem hrem_pos hrem_le]
      obtain ⟨hq0, hq1, hqrp, hcr⟩ := iterated_deph_rate hp0.le (by linarith) rem
      set q_rem := (1 - c ^ rem) / 2
      have hqr8 : q_rem ≤ 1 / 8 := by
        have hremR : (rem : ℝ) ≤ k := by exact_mod_cast hrem_le
        have hmul : (rem : ℝ) * p ≤ (k : ℝ) * p := mul_le_mul_of_nonneg_right hremR hp0.le
        linarith
      have hfail_rem : failProb m q_rem ≤ α := failProb_le_seven_sixteenths m hq0 hqr8
      have hcr' : c ^ rem = 1 - 2 * q_rem := by linarith
      rw [hcr']
      have hfid := fidelity_decChannel_dephN_ge hLn hq0 hq1 hfinal
      have hpow_le : (1 - α) ^ (R + 1) ≤ (1 - α) ^ R_in * (1 - failProb m q_rem) := by
        have h1 : (1 - α) ^ (R + 1) ≤ (1 - α) ^ (R_in + 1) :=
          pow_le_pow_of_le_one (by linarith) (by linarith) (by omega)
        have h2 : (1 - α) ^ (R_in + 1) ≤ (1 - α) ^ R_in * (1 - failProb m q_rem) := by
          rw [pow_succ]
          exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) R_in)
        exact h1.trans h2
      have hbern : 1 - ((R : ℝ) + 1) * α ≤ (1 - α) ^ (R + 1) := by
        have h := one_add_mul_le_pow (a := -α) (by linarith : (-2 : ℝ) ≤ -α) (R + 1)
        rw [← sub_eq_add_neg] at h
        push_cast at h
        linarith
      exact hbern.trans (hpow_le.trans hfid)

/-- Helper bound `2 / 3 < Real.log (16 / 7)`. -/
/-- The numerical bound `2 / 3 < log (16 / 7)`. -/
theorem two_thirds_lt_log_sixteen_sevenths : (2 / 3 : ℝ) < Real.log (16 / 7) := by
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have h2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
    have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
    rw [hsq]; nlinarith
  have hlog2 := Real.log_lt_log (Real.exp_pos 2) h2
  rw [Real.log_exp, Real.log_pow] at hlog2
  norm_num at hlog2
  have hlt : Real.log 2 < Real.log (16 / 7) := Real.log_lt_log (by norm_num) (by norm_num)
  linarith

/-- **Asymptotic achievability under dephasing without fresh qubits** (Proposition `prop:ach` of
`docs/new-results/bgh-dephasing.tex`): for `0 < p ≤ 1 / 16`, `0 < ε < 1`, and every `n : ℕ` with
`4 ≤ n` and `20 * Real.log (n / ε) ≤ n`, there exists a closed-system unitary storage protocol
(`DephasingStorage.storageState`) storing half an EPR pair with entanglement fidelity at least
`1 - ε` for `T ≥ (1 / 480) * n / (p * Real.log (n / ε))` steps. -/
theorem storage_achievability_asymptotic {p ε : ℝ} (hp0 : 0 < p) (hp16 : p ≤ 1 / 16)
    (hε0 : 0 < ε) (hε1 : ε < 1) {n : ℕ} (hn4 : 4 ≤ n)
    (hnlog : 20 * Real.log ((n : ℝ) / ε) ≤ n) :
    ∃ (T : ℕ) (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (U : ℕ → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      (1 / 480 : ℝ) * n / (p * Real.log ((n : ℝ) / ε)) ≤ T ∧
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      (∀ t, (U t)ᴴ * U t = 1) ∧
      IsKrausCPTP Dec ∧
      1 - ε ≤ (star eprVec ⬝ᵥ
        (idTensorMap Dec (storageState (fun _ => 1 - 2 * p) U ρ₀ T) *ᵥ eprVec)).re := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn4
  have hlog_pos : 4 / 3 < Real.log ((n : ℝ) / ε) := by
    have h4lt : (4 : ℝ) < (n : ℝ) / ε := by
      rw [lt_div_iff₀ hε0]; nlinarith
    have hlog2 : (2 / 3 : ℝ) < Real.log 2 := by
      have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
      have he0 : 0 < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 < (2 : ℝ) ^ (3 : ℕ) := by
        have hsq : Real.exp 2 = Real.exp 1 ^ 2 := by rw [← Real.exp_natCast_mul]; norm_num
        rw [hsq]; nlinarith
      have hl := Real.log_lt_log (Real.exp_pos 2) h2
      rw [Real.log_exp, Real.log_pow] at hl
      norm_num at hl
      linarith
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    have hlt := Real.log_lt_log (by norm_num) h4lt
    linarith
  let m : ℕ := Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) + 1
  let L : ℕ := 2 * m + 1
  have hm1 : 1 ≤ m := by omega
  have hlog_n1 : Real.log (((n : ℝ) + 1) / ε) ≤ 2 * Real.log ((n : ℝ) / ε) := by
    have hle : ((n : ℝ) + 1) / ε ≤ 2 * ((n : ℝ) / ε) := by
      rw [div_le_iff₀ hε0, mul_div_assoc', div_mul_cancel₀ _ hε0.ne']; linarith
    have h1 := Real.log_le_log (by positivity) hle
    rw [Real.log_mul (by norm_num) (by positivity)] at h1
    have hlog2_lt : Real.log 2 < Real.log ((n : ℝ) / ε) := by
      refine Real.log_lt_log (by norm_num) ?_
      rw [lt_div_iff₀ hε0]; nlinarith
    linarith
  have hL_le : (L : ℝ) ≤ 10 * Real.log ((n : ℝ) / ε) := by
    have hceil : (Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) : ℝ) <
        3 * Real.log (((n : ℝ) + 1) / ε) / 2 + 1 :=
      Nat.ceil_lt_add_one (by
        have : 1 ≤ ((n : ℝ) + 1) / ε := by rw [one_le_div hε0]; linarith
        have := Real.log_nonneg this
        linarith)
    have hLm : (L : ℝ) = 2 * (Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) : ℝ) + 3 := by
      simp only [L, m]; push_cast; ring
    linarith
  have h2L_le_n : 2 * L ≤ n := by
    have : (2 * L : ℝ) ≤ n := by linarith
    exact_mod_cast this
  let k := Nat.floor (1 / (8 * p))
  have hk_ge2 : 2 ≤ k := by
    refine Nat.le_floor ?_
    rw [Nat.cast_ofNat, le_div_iff₀ (by positivity)]
    linarith
  have hk_pos : 0 < k := by omega
  let R := n / L - 1
  let T := k * R
  have hTR : T / k = R := Nat.mul_div_cancel_left R hk_pos
  have hq_ge2 : 2 ≤ n / L := (Nat.le_div_iff_mul_le (by omega)).2 (by linarith)
  have hn_req : (2 * m + 1) + 2 * m * (T / k) ≤ n := by
    rw [hTR]
    have h1 : (2 * m + 1) + 2 * m * R ≤ L * (R + 1) := by
      simp only [L]; nlinarith
    have h2 : L * (R + 1) = L * (n / L) := by congr 1; omega
    exact h1.trans (h2 ▸ Nat.mul_div_le n L)
  obtain ⟨ρ₀, U, Dec, hpsd, htr, hR0, hU, hDec, hfid⟩ :=
    storage_achievability_exact hp0 hp16 hm1 hn_req
  refine ⟨T, ρ₀, U, Dec, ?_, hpsd, htr, hR0, hU, hDec, ?_⟩
  · -- `T ≥ (1 / 480) * n / (p * log (n / ε))`
    have hk_lower : 1 / (16 * p) ≤ (k : ℝ) := by
      have hgt : 1 / (8 * p) - 1 < (k : ℝ) := Nat.sub_one_lt_floor _
      have h16 : 1 ≤ 1 / (16 * p) := by rw [one_le_div (by positivity)]; linarith
      have hhalf : 1 / (8 * p) - 1 / (16 * p) = 1 / (16 * p) := by field_simp; ring
      linarith
    have hR_lower : (n : ℝ) / (3 * (L : ℝ)) ≤ (R : ℝ) := by
      have hlt : n < L * (n / L + 1) := by
        have := Nat.lt_div_mul_add (a := n) (b := L) (by omega)
        linarith
      have h3 : n / L + 1 ≤ 3 * R := by omega
      have hle : n ≤ 3 * L * R := by nlinarith
      have hleR : (n : ℝ) ≤ 3 * (L : ℝ) * (R : ℝ) := by exact_mod_cast hle
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hT_eq : (T : ℝ) = (k : ℝ) * (R : ℝ) := by simp [T]
    rw [hT_eq]
    have hLpos : (0 : ℝ) < L := by positivity
    calc (1 / 480 : ℝ) * n / (p * Real.log ((n : ℝ) / ε))
        = (1 / (16 * p)) * ((n : ℝ) / (3 * (10 * Real.log ((n : ℝ) / ε)))) := by
            field_simp; ring
      _ ≤ (1 / (16 * p)) * ((n : ℝ) / (3 * (L : ℝ))) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) (by linarith)
      _ ≤ (k : ℝ) * (R : ℝ) :=
            mul_le_mul hk_lower hR_lower (by positivity) (by positivity)
  · -- `((T / k : ℕ) + 1) * (7 / 16) ^ (L / 2) ≤ ε`
    have hR1_le : ((T / k : ℕ) : ℝ) + 1 ≤ (n : ℝ) + 1 := by
      have : T / k ≤ n := by
        rw [hTR]; exact (Nat.sub_le _ _).trans (Nat.div_le_self n L)
      have : ((T / k : ℕ) : ℝ) ≤ n := by exact_mod_cast this
      linarith
    have hL_ge : 3 * Real.log (((n : ℝ) + 1) / ε) / 2 ≤ ((L : ℝ) / 2) := by
      have hceil := Nat.le_ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2)
      have hLm : (L : ℝ) = 2 * (Nat.ceil (3 * Real.log (((n : ℝ) + 1) / ε) / 2) : ℝ) + 3 := by
        simp only [L, m]; push_cast; ring
      linarith
    have hpow_le : (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ ε / ((n : ℝ) + 1) := by
      have hlog167 := two_thirds_lt_log_sixteen_sevenths
      have hlog_neg : Real.log (7 / 16) = -Real.log (16 / 7) := by
        rw [← Real.log_inv]; norm_num
      rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 7 / 16), hlog_neg]
      have hexp : Real.log (((n : ℝ) + 1) / ε) ≤
          Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2) := by
        have hln_nonneg : 0 ≤ Real.log (((n : ℝ) + 1) / ε) :=
          Real.log_nonneg ((one_le_div hε0).2 (by linarith))
        have h1 : (2 / 3 : ℝ) * (3 * Real.log (((n : ℝ) + 1) / ε) / 2) ≤
            Real.log (16 / 7) * ((L : ℝ) / 2) :=
          mul_le_mul hlog167.le hL_ge (by linarith) (by linarith)
        linarith
      calc Real.exp (-Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2))
          ≤ Real.exp (-Real.log (((n : ℝ) + 1) / ε)) := Real.exp_le_exp.2 (by linarith)
        _ = (((n : ℝ) + 1) / ε)⁻¹ := by rw [Real.exp_neg, Real.exp_log (by positivity)]
        _ = ε / ((n : ℝ) + 1) := by rw [inv_div]
    have hprod_le : (((T / k : ℕ) : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤ ε := by
      calc (((T / k : ℕ) : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
          ≤ ((n : ℝ) + 1) * (ε / ((n : ℝ) + 1)) :=
            mul_le_mul hR1_le hpow_le (by positivity) (by positivity)
        _ = ε := mul_div_cancel₀ ε (by positivity)
    linarith

end Achievability

/-! ### Computational-basis reset and exponential storage time (Proposition `prop:unital`(b)) -/

section ResetExponential

/-- Single-qubit computational-basis reset channel `ρ ↦ (tr ρ) |0⟩⟨0|` (CPTP, non-unital). -/
noncomputable def resetZeroMap : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ where
  toFun X := X.trace • Matrix.single 0 0 1
  map_add' X Y := by rw [Matrix.trace_add, add_smul]
  map_smul' c X := by simp [Matrix.trace_smul]

theorem isKrausCPTP_resetZeroMap : IsKrausCPTP resetZeroMap := by
  let K0 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 0 1
  let K1 : Matrix (Fin 2) (Fin 2) ℂ := Matrix.single 0 1 1
  refine ⟨2, ![K0, K1], fun X => ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K0, K1, resetZeroMap, Matrix.single, Fin.sum_univ_two, Matrix.mul_apply,
        Matrix.trace, Matrix.diag]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [K0, K1, Matrix.single, Fin.sum_univ_two, Matrix.mul_apply]

theorem resetZeroMap_not_unital : resetZeroMap 1 ≠ 1 := by
  intro h
  have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M 1 1) h
  simp [resetZeroMap, Matrix.single] at h11

/-- Kraus operator resetting the `2 m` ancilla qubits `[2 m + 1, 4 m + 1)` from computational basis
pattern `s : Fin (2 m) → Fin 2` back to `0`, leaving all other qubits untouched. -/
def resetAncKraus (m n : ℕ) (hN : 4 * m + 1 ≤ n) (s : Fin (2 * m) → Fin 2) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  fun u v =>
    let x := (bitsEquiv n).symm u
    let y := (bitsEquiv n).symm v
    if (∀ j : Fin (2 * m), y ⟨2 * m + 1 + j.val, by omega⟩ = s j) ∧
       (∀ i : Fin n, x i = if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else y i)
    then 1 else 0

/-- CPTP channel resetting the `2 m` ancilla qubits `[2 m + 1, 4 m + 1)` to `|0⟩^{⊗ 2m}` while
leaving the `2 m + 1` code qubits and any qubits `≥ 4 m + 1` untouched. -/
noncomputable def resetAncMap (m n : ℕ) (hN : 4 * m + 1 ≤ n) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ where
  toFun X := ∑ s : Fin (2 * m) → Fin 2,
    resetAncKraus m n hN s * X * (resetAncKraus m n hN s)ᴴ
  map_add' X Y := by
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum, RingHom.id_apply]

theorem isKrausCPTP_resetAncMap (m n : ℕ) (hN : 4 * m + 1 ≤ n) :
    IsKrausCPTP (resetAncMap m n hN) := by
  let e := Fintype.equivFin (Fin (2 * m) → Fin 2)
  refine ⟨Fintype.card (Fin (2 * m) → Fin 2), fun k => resetAncKraus m n hN (e.symm k), ?_, ?_⟩
  · intro X
    dsimp only
    rw [Equiv.sum_comp e.symm (fun s => resetAncKraus m n hN s * X * (resetAncKraus m n hN s)ᴴ)]
    rfl
  · dsimp only
    rw [Equiv.sum_comp e.symm (fun s => (resetAncKraus m n hN s)ᴴ * resetAncKraus m n hN s)]
    ext u v
    obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
    obtain ⟨y, rfl⟩ := (bitsEquiv n).surjective v
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    let sx : Fin (2 * m) → Fin 2 := fun j => x ⟨2 * m + 1 + j.val, by omega⟩
    let z0 : Fin n → Fin 2 := fun i =>
      if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else x i
    rw [Finset.sum_eq_single sx]
    · rw [← Equiv.sum_comp (bitsEquiv n), Finset.sum_eq_single z0]
      · by_cases hxy : x = y
        · subst hxy
          simp [resetAncKraus, sx, z0]
        · have hne : bitsEquiv n x ≠ bitsEquiv n y := fun h => hxy ((bitsEquiv n).injective h)
          rw [Matrix.one_apply_ne hne]
          have hbad : ¬((∀ j : Fin (2 * m), y ⟨2 * m + 1 + j.val, by omega⟩ = sx j) ∧
              (∀ i : Fin n, z0 i = if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else y i)) := by
            rintro ⟨h1, h2⟩
            apply hxy; funext i
            by_cases hi : 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1
            · have hj := h1 ⟨i.val - (2 * m + 1), by omega⟩
              have hidx : (⟨2 * m + 1 + (i.val - (2 * m + 1)), by omega⟩ : Fin n) = i :=
                Fin.ext (by dsimp; omega)
              rw [hidx] at hj
              simpa [sx, hidx] using hj.symm
            · have hi2 := h2 i
              simp only [z0, ite_eq_right hi] at hi2
              exact hi2
          simp only [resetAncKraus, Equiv.symm_apply_apply, ite_eq_right hbad, mul_zero]
      · intro z _ hz
        have hbad : ¬(∀ i : Fin n, z i =
            if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else x i) := fun h =>
          hz (funext fun i => h i)
        have hbad' : ¬((∀ j : Fin (2 * m), x ⟨2 * m + 1 + j.val, by omega⟩ = sx j) ∧
            (∀ i : Fin n, z i = if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else x i)) :=
          fun h => hbad h.2
        simp only [resetAncKraus, Equiv.symm_apply_apply, ite_eq_right hbad', star_zero, zero_mul]
      · simp
    · intro s _ hs
      refine Finset.sum_eq_zero fun w _ => ?_
      have hbad : ¬((∀ j : Fin (2 * m), x ⟨2 * m + 1 + j.val, by omega⟩ = s j) ∧
          (∀ i : Fin n, (bitsEquiv n).symm w i =
            if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else x i)) := fun h =>
        hs (funext fun j => (h.1 j).symm)
      simp only [resetAncKraus, Equiv.symm_apply_apply, ite_eq_right hbad, star_zero, zero_mul]
    · simp

/-- `resetAncMap` resets any ancilla configuration `a` supported inside `[2 m + 1, 4 m + 1)` back
to the all-zero ancilla state `codeMat hL 0`. -/
theorem idTensorMap_resetAncMap_codeMat {m n : ℕ} (hN : 4 * m + 1 ≤ n)
    {a : Fin n → Fin 2} (ha : ∀ i : Fin n, 4 * m + 1 ≤ i.val → a i = 0) :
    idTensorMap (resetAncMap m n hN) (codeMat (by omega : 2 * m + 1 ≤ n) a) =
      codeMat (by omega : 2 * m + 1 ≤ n) (fun _ => 0) := by
  have hL : 2 * m + 1 ≤ n := by omega
  let sa : Fin (2 * m) → Fin 2 := fun j => a ⟨2 * m + 1 + j.val, by omega⟩
  have hkraus : ∀ s : Fin (2 * m) → Fin 2, ∀ v : Fin (2 * m + 1) → Bool,
      resetAncKraus m n hN s *ᵥ (hCodeMat (2 * m + 1) n hL *ᵥ basisKet (mergeCodeAnc v a)) =
        if s = sa then hCodeMat (2 * m + 1) n hL *ᵥ basisKet (mergeCodeAnc v (fun _ => 0))
        else 0 := by
    intro s v
    ext u
    obtain ⟨x, rfl⟩ := (bitsEquiv n).surjective u
    rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (bitsEquiv n)]
    have hmul_basis : ∀ y a',
        (hCodeMat (2 * m + 1) n hL *ᵥ basisKet (mergeCodeAnc v a')) (bitsEquiv n y) =
          hCodeMat (2 * m + 1) n hL (bitsEquiv n y) (bitsEquiv n (mergeCodeAnc v a')) :=
      fun y a' => by
        rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp (bitsEquiv n)]
        rw [Finset.sum_eq_single (mergeCodeAnc v a')]
        · simp [basisKet]
        · intro z _ hz; simp [basisKet, hz]
        · simp
    simp_rw [hmul_basis]
    by_cases hs : s = sa
    · subst hs
      rw [ite_eq_left rfl, hmul_basis x (fun _ => 0)]
      by_cases hx : ∀ i : Fin n, 2 * m + 1 ≤ i.val → x i = 0
      · let y0 : Fin n → Fin 2 := fun i =>
          if i.val < 2 * m + 1 then x i else a i
        rw [Finset.sum_eq_single y0]
        · have hy0_1 : ∀ j : Fin (2 * m), y0 ⟨2 * m + 1 + j.val, by omega⟩ = sa j := fun j => by
            have hn : ¬(2 * m + 1 + j.val < 2 * m + 1) := by omega
            change (if 2 * m + 1 + j.val < 2 * m + 1 then x _ else a _) = sa j
            rw [ite_eq_right hn]
          have hy0_2 : ∀ i : Fin n, x i =
              if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else y0 i := fun i => by
            by_cases h1 : i.val < 2 * m + 1
            · have hn : ¬(2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1) := by omega
              rw [ite_eq_right hn]
              change x i = if i.val < 2 * m + 1 then x i else a i
              rw [ite_eq_left h1]
            · by_cases h2 : i.val < 4 * m + 1
              · have hin : 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 := by omega
                rw [ite_eq_left hin]
                exact hx i (by omega)
              · have hn : ¬(2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1) := by omega
                rw [ite_eq_right hn]
                change x i = if i.val < 2 * m + 1 then x i else a i
                rw [ite_eq_right h1, hx i (by omega), ha i (by omega)]
          have ht1 : ∀ i : Fin n, 2 * m + 1 ≤ i.val → y0 i = mergeCodeAnc v a i := fun i hi => by
            have hnot : ¬(i.val < 2 * m + 1) := by omega
            change (if i.val < 2 * m + 1 then x i else a i) = _
            rw [ite_eq_right hnot, mergeCodeAnc, dite_eq_right hnot]
          have ht2 : ∀ i : Fin n, 2 * m + 1 ≤ i.val → x i = mergeCodeAnc v (fun _ => 0) i :=
            fun i hi => by
              have hnot : ¬(i.val < 2 * m + 1) := by omega
              rw [mergeCodeAnc, dite_eq_right hnot, hx i hi]
          simp only [resetAncKraus, hCodeMat, Equiv.symm_apply_apply]
          rw [ite_eq_left ⟨hy0_1, hy0_2⟩, one_mul, ite_eq_left ht1, ite_eq_left ht2]
          congr 1
          refine Finset.prod_congr rfl fun i _ => by
            have hilt : i.val < 2 * m + 1 := i.isLt
            have hyi : y0 ⟨i.val, by omega⟩ = x ⟨i.val, by omega⟩ := by
              change (if i.val < 2 * m + 1 then x _ else a _) = _; rw [ite_eq_left hilt]
            simp only [hyi, mergeCodeAnc, dite_eq_left hilt]
        · intro y _ hy
          by_cases hcond : (∀ j : Fin (2 * m), y ⟨2 * m + 1 + j.val, by omega⟩ = sa j) ∧
              (∀ i : Fin n, x i = if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else y i)
          · by_cases ht : ∀ i : Fin n, 2 * m + 1 ≤ i.val → y i = mergeCodeAnc v a i
            · exfalso; apply hy; funext i
              by_cases h1 : i.val < 2 * m + 1
              · have hn : ¬(2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1) := by omega
                have hxi := hcond.2 i; rw [ite_eq_right hn] at hxi
                change y i = if i.val < 2 * m + 1 then x i else a i
                rw [ite_eq_left h1, hxi]
              · have hti := ht i (Nat.not_lt.1 h1)
                rw [mergeCodeAnc, dite_eq_right h1] at hti
                change y i = if i.val < 2 * m + 1 then x i else a i
                rw [ite_eq_right h1, hti]
            · simp only [hCodeMat, Equiv.symm_apply_apply, ite_eq_right ht, mul_zero]
          · simp only [resetAncKraus, Equiv.symm_apply_apply, ite_eq_right hcond, zero_mul]
        · simp
      · have hnot : ¬(∀ i : Fin n, 2 * m + 1 ≤ i.val → x i = mergeCodeAnc v (fun _ => 0) i) := by
          intro h; apply hx; intro i hi
          simpa [mergeCodeAnc, Nat.not_lt.2 hi] using h i hi
        simp only [hCodeMat, Equiv.symm_apply_apply, ite_eq_right hnot]
        refine Finset.sum_eq_zero fun y _ => ?_
        by_cases hcond : (∀ j : Fin (2 * m), y ⟨2 * m + 1 + j.val, by omega⟩ = sa j) ∧
            (∀ i : Fin n, x i = if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else y i)
        · by_cases ht : ∀ i : Fin n, 2 * m + 1 ≤ i.val → y i = mergeCodeAnc v a i
          · exfalso; apply hx; intro i hi
            rw [hcond.2 i]
            by_cases h2 : i.val < 4 * m + 1
            · rw [ite_eq_left ⟨hi, h2⟩]
            · have hnot1 : ¬(i.val < 2 * m + 1) := by omega
              have hnot2 : ¬(2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1) := by omega
              have hti := ht i hi
              rw [mergeCodeAnc, dite_eq_right hnot1] at hti
              rw [ite_eq_right hnot2, hti, ha i (by omega)]
          · simp only [ite_eq_right ht, mul_zero]
        · simp only [resetAncKraus, Equiv.symm_apply_apply, ite_eq_right hcond, zero_mul]
    · rw [ite_eq_right hs, Pi.zero_apply]
      refine Finset.sum_eq_zero fun y _ => ?_
      by_cases hcond : (∀ j : Fin (2 * m), y ⟨2 * m + 1 + j.val, by omega⟩ = s j) ∧
          (∀ i : Fin n, x i = if 2 * m + 1 ≤ i.val ∧ i.val < 4 * m + 1 then 0 else y i)
      · by_cases ht : ∀ i : Fin n, 2 * m + 1 ≤ i.val → y i = mergeCodeAnc v a i
        · exfalso; apply hs; funext j
          have hj1 := hcond.1 j
          have hj2 := ht ⟨2 * m + 1 + j.val, by omega⟩ (by dsimp; omega)
          have hnot : ¬(2 * m + 1 + j.val < 2 * m + 1) := by omega
          simp only [mergeCodeAnc, dite_eq_right hnot] at hj2
          rw [← hj1, hj2]
        · simp only [hCodeMat, Equiv.symm_apply_apply, ite_eq_right ht, mul_zero]
      · simp only [resetAncKraus, Equiv.symm_apply_apply, ite_eq_right hcond, zero_mul]
  have hsum_id : idTensorMap (resetAncMap m n hN) (codeMat hL a) =
      ∑ s : Fin (2 * m) → Fin 2,
        idTensorMap (singleKrausMap (resetAncKraus m n hN s)) (codeMat hL a) := by
    ext ⟨r₁, u⟩ ⟨r₂, v⟩
    simp only [idTensorMap_apply, resetAncMap, LinearMap.coe_mk, AddHom.coe_mk,
      singleKrausMap_apply, Matrix.sum_apply]
  rw [hsum_id, Finset.sum_eq_single sa]
  · rw [codeMat, codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
    have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
        (resetAncKraus m n hN sa *ᵥ fun b => codeErrVec hL (fun _ => false) a (p.1, b)) p.2) =
        codeErrVec hL (fun _ => false) (fun _ => 0) := by
      funext ⟨b, u⟩
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · have hfun : (fun x => codeErrVec hL (fun _ => false) a (0, x)) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (hCodeMat (2 * m + 1) n hL *ᵥ
              basisKet (mergeCodeAnc (L := 2 * m + 1) (fun _ => false) a)) := by
          funext x; simp [codeErrVec]
        change (resetAncKraus m n hN sa *ᵥ fun x => codeErrVec hL (fun _ => false) a (0, x)) u = _
        rw [hfun, Matrix.mulVec_smul, hkraus sa]
        simp [codeErrVec]
      · have hfun : (fun x => codeErrVec hL (fun _ => false) a (1, x)) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (hCodeMat (2 * m + 1) n hL *ᵥ
              basisKet (mergeCodeAnc (L := 2 * m + 1) (fun _ => true) a)) := by
          funext x; simp [codeErrVec]
        change (resetAncKraus m n hN sa *ᵥ fun x => codeErrVec hL (fun _ => false) a (1, x)) u = _
        rw [hfun, Matrix.mulVec_smul, hkraus sa]
        simp [codeErrVec]
    rw [hvec]; rfl
  · intro s _ hs
    rw [codeMat, codeErrMat, idTensorMap_singleKrausMap_vecMulVec]
    have hvec : (fun p : Fin 2 × Fin (2 ^ n) =>
        (resetAncKraus m n hN s *ᵥ
          fun b => codeErrVec hL (fun _ => false) a (p.1, b)) p.2) = 0 := by
      funext ⟨b, u⟩
      rcases (by fin_cases b <;> simp : b = 0 ∨ b = 1) with rfl | rfl
      · have hfun : (fun x => codeErrVec hL (fun _ => false) a (0, x)) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (hCodeMat (2 * m + 1) n hL *ᵥ
              basisKet (mergeCodeAnc (L := 2 * m + 1) (fun _ => false) a)) := by
          funext x; simp [codeErrVec]
        change (resetAncKraus m n hN s *ᵥ
          fun x => codeErrVec hL (fun _ => false) a (0, x)) u = 0
        rw [hfun, Matrix.mulVec_smul, hkraus s, ite_eq_right hs]
        simp
      · have hfun : (fun x => codeErrVec hL (fun _ => false) a (1, x)) =
            ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (hCodeMat (2 * m + 1) n hL *ᵥ
              basisKet (mergeCodeAnc (L := 2 * m + 1) (fun _ => true) a)) := by
          funext x; simp [codeErrVec]
        change (resetAncKraus m n hN s *ᵥ
          fun x => codeErrVec hL (fun _ => false) a (1, x)) u = 0
        rw [hfun, Matrix.mulVec_smul, hkraus s, ite_eq_right hs]
        simp
    rw [hvec]; ext i j; simp [Matrix.vecMulVec_apply]
  · simp

/-- **Storage with non-unital ancilla reset** (Proposition `prop:unital`(b) of
`docs/new-results/bgh-dephasing.tex`): with `n ≥ 4 m + 1` qubits (`L = 2 m + 1` code qubits plus
`2 m` resettable ancillas) and dephasing rate `0 ≤ p ≤ 1 / 8`, applying syndrome correction
followed by computational-basis reset at every step achieves entanglement fidelity at least
`1 - (T + 1) * (7 / 16) ^ ((2 * m + 1 : ℝ) / 2)` for **every** `T : ℕ` (exponentially long
storage in `n`, demonstrating that the unitality hypothesis in `storage_bound_unital` is
essential). -/
theorem reset_exponential_storage {p : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8)
    {m n : ℕ} (hN : 4 * m + 1 ≤ n) :
    ∃ (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (Φ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsKrausCPTP Φ ∧
      IsKrausCPTP Dec ∧
      idTensorMap Dec ρ₀ = eprMat ∧
      ∀ T : ℕ,
        1 - ((T : ℝ) + 1) * (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2) ≤
          (star eprVec ⬝ᵥ
            (idTensorMap Dec
              (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T) *ᵥ eprVec)).re := by
  have hL : 2 * m + 1 ≤ n := by omega
  have hN' : 2 * m + 1 + 2 * m ≤ n := by omega
  let ρ₀ := codeMat hL (fun _ => 0)
  let Φ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    resetAncMap m n hN ∘ₗ singleKrausMap (corrUnitary m n (2 * m + 1) le_rfl hN')
  let Dec := decChannel m n hL
  have hΦ : IsKrausCPTP Φ :=
    isKrausCPTP_comp (singleKrausMap_isKrausCPTP _ (corrUnitary_unitary m n (2 * m + 1) le_rfl hN'))
      (isKrausCPTP_resetAncMap m n hN)
  have hdec0 : idTensorMap Dec ρ₀ = eprMat :=
    idTensorMap_decChannel_codeErrMat hL (by simp [hammingWeight]) (fun _ => 0)
  refine ⟨ρ₀, Φ, Dec, codeErrMat_posSemidef hL _ _, codeErrMat_trace hL _ _,
    partialTraceRight_codeErrMat hL (by omega) _ _, hΦ, isKrausCPTP_decChannel m n hL, hdec0, ?_⟩
  set α := (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
  have hα0 : 0 ≤ α := by positivity
  have hα1 : α ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
  have hfail : failProb m p ≤ α := failProb_le_seven_sixteenths m hp0 hp8
  -- Step lemma: `id ⊗ (Φ ∘ dephN)` maps `codeMat 0` to a state dominating `(1 - α) • codeMat 0`
  have hstep_single :
      (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) -
        ((1 - α : ℝ) : ℂ) • ρ₀).PosSemidef := by
    have hdom0 : DominatesCodeMix m n (2 * m + 1) hL 1 ρ₀ := by
      refine ⟨fun a => if a = fun _ => 0 then 1 else 0,
        fun a => by dsimp only; split_ifs <;> norm_num,
        fun a ha i _ => by
          have h0 : a = fun _ => 0 := by by_contra hne; exact ha (ite_eq_right hne)
          rw [h0],
        by simp, by
          have hsum : ∑ a : Fin n → Fin 2,
                (((if a = fun _ => 0 then 1 else 0) : ℝ) : ℂ) • codeMat hL a = ρ₀ := by
            rw [Finset.sum_eq_single (fun _ => 0)]
            · simp [ρ₀]
            · intro a _ ha; simp [ha]
            · simp
          rw [hsum, sub_self]
          exact Matrix.PosSemidef.zero⟩
    obtain ⟨μ, hμ0, hμsupp, hμw, hpsd⟩ :=
      dominatesCodeMix_round (off := 2 * m + 1) le_rfl hN' hp0 (by linarith) hdom0
    have hcp := idTensorMapLM_isKrausCPTP (δ := Fin 2) (isKrausCPTP_resetAncMap m n hN)
    have h1 := hcp.map_posSemidef hpsd
    have hmap : idTensorMapLM (resetAncMap m n hN)
        (idTensorMap (singleKrausMap (corrUnitary m n (2 * m + 1) le_rfl hN'))
          (idTensorMap (dephN (1 - 2 * p) n) ρ₀) - ∑ a, (μ a : ℂ) • codeMat hL a) =
        idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) -
          (((∑ a, μ a : ℝ) : ℂ) • ρ₀) := by
      rw [map_sub, map_sum, idTensorMapLM_apply, ← idTensorMap_comp]
      congr 1
      rw [Complex.ofReal_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [map_smul]
      by_cases hμa : μ a = 0
      · simp [hμa]
      · change (μ a : ℂ) • idTensorMap (resetAncMap m n hN) (codeMat hL a) = (μ a : ℂ) • ρ₀
        rw [idTensorMap_resetAncMap_codeMat hN (fun i hi => hμsupp a hμa i (by omega))]
    rw [hmap] at h1
    have hgap : ((((∑ a, μ a) - (1 - α) : ℝ) : ℂ) • ρ₀).PosSemidef := by
      have hsm : ((((∑ a, μ a) - (1 - α) : ℝ) : ℂ) • ρ₀) = ((∑ a, μ a) - (1 - α)) • ρ₀ := by
        ext i j; simp [Complex.real_smul]
      rw [hsm]
      exact (codeErrMat_posSemidef hL _ _).smul (by linarith)
    have hadd : idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) -
        ((1 - α : ℝ) : ℂ) • ρ₀ =
        (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) - (((∑ a, μ a : ℝ) : ℂ) • ρ₀)) +
        ((((∑ a, μ a) - (1 - α) : ℝ) : ℂ) • ρ₀) := by
      conv_rhs => rw [Complex.ofReal_sub, sub_smul]
      rw [sub_add_sub_cancel]
    rw [hadd]
    exact h1.add hgap
  -- Notice `Φ ρ₀ = ρ₀` (since `corrUnitary` fixes `codeMat 0` and `resetAncMap` fixes `codeMat 0`)
  have hΦρ₀ : idTensorMap Φ ρ₀ = ρ₀ := by
    change idTensorMap (resetAncMap m n hN ∘ₗ
      singleKrausMap (corrUnitary m n (2 * m + 1) le_rfl hN')) ρ₀ = ρ₀
    rw [idTensorMap_comp]
    have hcorr : idTensorMap (singleKrausMap (corrUnitary m n (2 * m + 1) le_rfl hN')) ρ₀ = ρ₀ := by
      have h := idTensorMap_corrUnitary_codeErrMat (m := m) (n := n) (off := 2 * m + 1)
        le_rfl hN' (e := fun _ => false) (by simp [hammingWeight]) (a := fun _ => 0)
        (fun _ _ _ => rfl)
      have hws : writeSyn m n (2 * m + 1) (fun _ => 0) (repSyn fun _ : Fin (2 * m + 1) => false) =
          fun _ => 0 := by
        funext i; simp [writeSyn, repSyn, boolToFin2]
      rw [hws] at h
      exact h
    rw [hcorr]
    exact idTensorMap_resetAncMap_codeMat hN (fun _ _ => rfl)
  -- Induction on `T`: `idTensorMap Φ (ρ_T)` dominates `(1 - α)^T • ρ₀`
  have hinv : ∀ T : ℕ,
      (idTensorMap Φ (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T) -
        (((1 - α) ^ T : ℝ) : ℂ) • ρ₀).PosSemidef := by
    intro T
    induction T with
    | zero =>
      simp only [storageStateUnital, hΦρ₀, pow_zero, Complex.ofReal_one, one_smul, sub_self]
      exact Matrix.PosSemidef.zero
    | succ T ih =>
      simp only [storageStateUnital]
      let S := Φ ∘ₗ dephN (1 - 2 * p) n
      have hS : IsKrausCPTP S :=
        isKrausCPTP_comp (isKrausCPTP_dephN (by linarith) (by linarith) n) hΦ
      have h1 := (idTensorMapLM_isKrausCPTP (δ := Fin 2) hS).map_posSemidef ih
      have hS_app : ∀ X : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ,
          idTensorMapLM S X = idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) X) :=
        fun X => idTensorMap_comp Φ (dephN (1 - 2 * p) n) X
      have hmap : idTensorMapLM S
          (idTensorMap Φ (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T) -
            (((1 - α) ^ T : ℝ) : ℂ) • ρ₀) =
          idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n)
            (idTensorMap Φ (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T))) -
          (((1 - α) ^ T : ℝ) : ℂ) • idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) := by
        rw [map_sub, map_smul, hS_app, hS_app]
      rw [hmap] at h1
      have h2 : ((((1 - α) ^ T : ℝ) : ℂ) •
          (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) -
            ((1 - α : ℝ) : ℂ) • ρ₀)).PosSemidef := by
        have hsm : ((((1 - α) ^ T : ℝ) : ℂ) •
            (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) - ((1 - α : ℝ) : ℂ) • ρ₀)) =
            ((1 - α) ^ T) •
            (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) - ((1 - α : ℝ) : ℂ) • ρ₀) := by
          ext i j; simp [Complex.real_smul]
        rw [hsm]
        exact hstep_single.smul (pow_nonneg (by linarith) T)
      have hadd : idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n)
            (idTensorMap Φ (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T))) -
          (((1 - α) ^ (T + 1) : ℝ) : ℂ) • ρ₀ =
          (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n)
            (idTensorMap Φ (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T))) -
            (((1 - α) ^ T : ℝ) : ℂ) • idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀)) +
          ((((1 - α) ^ T : ℝ) : ℂ) •
            (idTensorMap Φ (idTensorMap (dephN (1 - 2 * p) n) ρ₀) - ((1 - α : ℝ) : ℂ) • ρ₀)) := by
        rw [smul_sub, smul_smul, ← Complex.ofReal_mul, ← pow_succ, sub_add_sub_cancel]
      rw [hadd]
      exact h1.add h2
  intro T
  rcases Nat.eq_zero_or_pos T with rfl | hTpos
  · have hepr_quad : (star eprVec ⬝ᵥ (eprMat *ᵥ eprVec)).re = 1 := by
      have hmul : eprMat *ᵥ eprVec = eprVec := by
        ext i; rw [eprMat, Matrix.mulVec, dotProduct]
        calc ∑ j, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
            = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
              rw [dotProduct, Finset.mul_sum]
              exact Finset.sum_congr rfl fun j _ => by simp [Matrix.vecMulVec_apply, mul_assoc]
          _ = eprVec i := by rw [eprVec_norm, mul_one]
      rw [hmul, eprVec_norm, Complex.one_re]
    simp only [storageStateUnital, hdec0, hepr_quad, Nat.cast_zero, zero_add, one_mul]
    linarith
  · obtain ⟨T', rfl⟩ := Nat.exists_eq_succ_of_ne_zero hTpos.ne'
    simp only [storageStateUnital]
    have hdom : DominatesCodeMix m n (2 * m + 1) hL ((1 - α) ^ T')
        (idTensorMap Φ (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T')) := by
      refine ⟨fun a => if a = fun _ => 0 then (1 - α) ^ T' else 0,
        fun a => by
          dsimp only; split_ifs
          · exact pow_nonneg (by linarith) T'
          · norm_num,
        fun a ha i _ => by
          have h0 : a = fun _ => 0 := by by_contra hne; exact ha (ite_eq_right hne)
          rw [h0],
        by simp, ?_⟩
      have hsum_eq : ∑ a : Fin n → Fin 2,
            (((if a = fun _ => 0 then (1 - α) ^ T' else 0) : ℝ) : ℂ) • codeMat hL a =
          (((1 - α) ^ T' : ℝ) : ℂ) • ρ₀ := by
        rw [Finset.sum_eq_single (fun _ => 0)]
        · simp [ρ₀]
        · intro a _ ha; simp [ha]
        · simp
      rw [hsum_eq]
      exact hinv T'
    have hfid := fidelity_decChannel_dephN_ge hL hp0 (by linarith) hdom
    have hpow : (1 - α) ^ (T' + 1) ≤ (1 - α) ^ T' * (1 - failProb m p) := by
      rw [pow_succ]
      exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg (by linarith) T')
    have hbern : 1 - (((T' + 1 : ℕ) : ℝ) + 1) * α ≤ (1 - α) ^ (T' + 1) := by
      have h := one_add_mul_le_pow (a := -α) (by linarith : (-2 : ℝ) ≤ -α) (T' + 1)
      rw [← sub_eq_add_neg] at h
      push_cast at h ⊢
      linarith
    exact hbern.trans (hpow.trans hfid)

/-- **Explicit `exp(Ω(n))` storage time with reset** (Proposition `prop:unital`(b) of
`docs/new-results/bgh-dephasing.tex`): for `0 ≤ p ≤ 1 / 8`, `0 < ε < 1`, and `5 ≤ n`,
there exist an initial state `ρ₀`, a single CPTP correction-and-reset operation `Φ`, and a CPTP
decoder `Dec` achieving entanglement fidelity at least `1 - ε` at step
`T ≥ ε * Real.exp (((n : ℝ) - 2) / 6) - 2`. -/
theorem reset_exponential_storage_exp {p ε : ℝ} (hp0 : 0 ≤ p) (hp8 : p ≤ 1 / 8)
    (hε0 : 0 < ε) {n : ℕ} (hn5 : 5 ≤ n) :
    ∃ (T : ℕ) (ρ₀ : Matrix (Fin 2 × Fin (2 ^ n)) (Fin 2 × Fin (2 ^ n)) ℂ)
      (Φ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
      (Dec : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ),
      ε * Real.exp (((n : ℝ) - 2) / 6) - 2 ≤ T ∧
      ρ₀.PosSemidef ∧ ρ₀.trace = 1 ∧
      partialTraceRight ρ₀ = ((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) ∧
      IsKrausCPTP Φ ∧
      IsKrausCPTP Dec ∧
      1 - ε ≤ (star eprVec ⬝ᵥ
        (idTensorMap Dec
          (storageStateUnital (fun _ => 1 - 2 * p) (fun _ => Φ) ρ₀ T) *ᵥ eprVec)).re := by
  let m : ℕ := (n - 1) / 4
  have hN : 4 * m + 1 ≤ n := by omega
  obtain ⟨ρ₀, Φ, Dec, hpsd, htr, hR0, hΦ, hDec, hdec0, hfid⟩ :=
    reset_exponential_storage hp0 hp8 hN
  set α := (7 / 16 : ℝ) ^ (((2 * m + 1 : ℕ) : ℝ) / 2)
  have hαpos : 0 < α := by positivity
  let T : ℕ := Nat.floor (ε / α) - 1
  refine ⟨T, ρ₀, Φ, Dec, ?_, hpsd, htr, hR0, hΦ, hDec, ?_⟩
  · -- `ε * exp ((n - 2) / 6) - 2 ≤ T`
    have hL_ge : ((n : ℝ) - 2) / 4 ≤ ((2 * m + 1 : ℕ) : ℝ) / 2 := by
      have hm_ge : n ≤ 4 * m + 4 := by omega
      have : (n : ℝ) ≤ 4 * (m : ℝ) + 4 := by exact_mod_cast hm_ge
      push_cast; linarith
    have hexp_le : Real.exp (((n : ℝ) - 2) / 6) ≤ α⁻¹ := by
      have hlog167 := two_thirds_lt_log_sixteen_sevenths
      have hαinv : α⁻¹ = Real.exp (Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2)) := by
        rw [show α = Real.exp (Real.log (7 / 16) * (((2 * m + 1 : ℕ) : ℝ) / 2)) from
            Real.rpow_def_of_pos (by norm_num) _, ← Real.exp_neg]
        congr 1
        have hneg : Real.log (7 / 16) = -Real.log (16 / 7) := by
          rw [← Real.log_inv]; norm_num
        rw [hneg]; ring
      rw [hαinv]
      refine Real.exp_le_exp.2 ?_
      have hn2 : (0 : ℝ) ≤ ((n : ℝ) - 2) / 4 := by
        have : (5 : ℝ) ≤ n := by exact_mod_cast hn5
        linarith
      have hmul : (2 / 3 : ℝ) * (((n : ℝ) - 2) / 4) ≤
          Real.log (16 / 7) * (((2 * m + 1 : ℕ) : ℝ) / 2) :=
        mul_le_mul hlog167.le hL_ge hn2 (by linarith)
      linarith
    have hT_ge : ε / α - 2 ≤ (T : ℝ) := by
      have hfl : ε / α - 1 < (Nat.floor (ε / α) : ℝ) := Nat.sub_one_lt_floor _
      by_cases h0 : Nat.floor (ε / α) = 0
      · simp only [T, h0, Nat.zero_sub, Nat.cast_zero]
        have : ε / α < 1 := by simpa [h0] using hfl
        linarith
      · have hcast : ((Nat.floor (ε / α) - 1 : ℕ) : ℝ) = (Nat.floor (ε / α) : ℝ) - 1 :=
          Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)
        simp only [T, hcast]
        linarith
    have hmul : ε * Real.exp (((n : ℝ) - 2) / 6) ≤ ε / α := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left hexp_le hε0.le
    linarith
  · -- `1 - ε ≤ fidelity`
    by_cases h0 : Nat.floor (ε / α) = 0
    · have hT0 : T = 0 := by simp [T, h0]
      rw [hT0, storageStateUnital, hdec0]
      have hepr_quad : (star eprVec ⬝ᵥ (eprMat *ᵥ eprVec)).re = 1 := by
        have hmul : eprMat *ᵥ eprVec = eprVec := by
          ext i; rw [eprMat, Matrix.mulVec, dotProduct]
          calc ∑ j, Matrix.vecMulVec eprVec (star eprVec) i j * eprVec j
              = eprVec i * (star eprVec ⬝ᵥ eprVec) := by
                rw [dotProduct, Finset.mul_sum]
                exact Finset.sum_congr rfl fun j _ => by simp [Matrix.vecMulVec_apply, mul_assoc]
            _ = eprVec i := by rw [eprVec_norm, mul_one]
        rw [hmul, eprVec_norm, Complex.one_re]
      rw [hepr_quad]
      linarith
    · have hT1 : ((T : ℝ) + 1) ≤ ε / α := by
        have hcast : ((Nat.floor (ε / α) - 1 : ℕ) : ℝ) = (Nat.floor (ε / α) : ℝ) - 1 :=
          Nat.cast_sub (Nat.one_le_iff_ne_zero.2 h0)
        have hfl : (Nat.floor (ε / α) : ℝ) ≤ ε / α := Nat.floor_le (by positivity)
        simp only [T, hcast]
        linarith
      have hprod : ((T : ℝ) + 1) * α ≤ ε := by
        calc ((T : ℝ) + 1) * α ≤ (ε / α) * α := mul_le_mul_of_nonneg_right hT1 hαpos.le
          _ = ε := div_mul_cancel₀ ε hαpos.ne'
      have h := hfid T
      linarith

end ResetExponential

end DephasingStorage
