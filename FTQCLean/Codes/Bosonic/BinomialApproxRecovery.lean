/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Bosonic.BinomialQudit
import FTQCLean.Codes.Bosonic.PhotonLossChannel
import FTQCLean.Codes.Bosonic.SpacedDephasing
import FTQCLean.Quantum.Code.ApproximateQEC

/-!
# Approximate photon-loss recovery for spaced and binomial codes

Michael, Silveri, Brierley, Albert, Salmilehto, Jiang, and Girvin (*New class of quantum
error-correcting codes for a bosonic mode*, arXiv:1602.00008v3, Phys. Rev. X 6, 031006 (2016),
Section III, eqs. (15)–(25)) show that a binomial code with parameters `S ≥ L`, `N ≥ L` recovers
from the continuous-time photon-loss channel `E_ℓ = √((1 - q)^ℓ / ℓ!) q^(n̂/2) a^ℓ`
(`q = exp (-κ δt)`) up to entanglement infidelity `O((κ δt)^(L + 1))`.

This module formalizes Section III completely, with explicit non-asymptotic constants and without
relying on the paper's imprecise `ℓ = 0` identity in eq. (22a):

* **Exact Kraus-overlap orthogonality and moment expansion**
  (`Fock.SpacedCode.star_lossKraus_word_dotProduct`, `Fock.SpacedCode.abs_lossWeight_sub_le`,
  `Fock.SpacedCode.sum_lossWeight_tail_le`): for any `SpacedCode q D S` with matching factorial
  moments up to order `L ≤ S`, the `q (L + 1)` vectors `E_ℓ |W_i⟩` (`0 ≤ ℓ ≤ L`) are pairwise
  orthogonal, their squared norms `c(ℓ, i) = ‖E_ℓ |W_i⟩‖²` agree across codewords up to
  `(1 - r)^(L + 1) C(L + 1, ℓ) max_j moment_j(L + 1) / (L + 1)!`, and the uncorrectable tail
  `∑_{ℓ > L} c(ℓ, i)` is at most `(1 - r)^(L + 1) moment_i(L + 1) / (L + 1)!`.
* **Approximate recovery to order `O((κ δt)^(L + 1))` (eq. (25))**
  (`Fock.SpacedCode.entFidelity_lossRecovery_ge`, `Fock.SpacedCode.exists_lossRecovery_exp`,
  `Fock.Binomial.exists_lossRecovery_exp`, `Fock.BinomialQudit.exists_lossRecovery_exp`): an
  explicit CPTP recovery channel `R` achieves
  `1 - F_e(R ∘ E(x) ∘ enc) ≤ x^(L + 1) (2^L + 1/2) (M / (L + 1)!)` for all `x = κ δt ≥ 0`
  (where `M = max_i moment_i(L + 1)`), covering every qubit and qudit binomial code with
  `L ≤ min(N, S)`.
* **Audit of eqs. (16)–(18) and eq. (22a)** (`docs/paper-gaps/binomial16_corrections.tex`, §2):
  - `Fock.Binomial.kitten_B0_word_zero`, `kitten_B0_word_one`, `kitten_eq22a_ne_at_zero`: for the
    kitten code (2) (`L = 1`) and `B_0 = 1 - (x/2) n̂`, `⟨W_0|B_0† B_0|W_0⟩ = 1 - 2x + 2x²` while
    `⟨W_1|B_0† B_0|W_1⟩ = 1 - 2x + x²`, so eq. (22a) fails as an exact equality at `ℓ = 0` for
    every `x ≠ 0` (differing at `O(x²)`).
  - `Fock.SpacedCode.eq22a_poly_exact`: for any polynomial `P(n̂)` of degree `k` with `ℓ + 2k ≤ L`,
    `⟨W_i|(P(n̂) a^ℓ)† (P(n̂) a^ℓ)|W_j⟩` is exactly proportional to `δ_{ij}` (confirming eq. (22a)
    for `ℓ ≥ 1` when `B_ℓ† B_ℓ` has degree at most `L`).
  - `Fock.Binomial.kitten_noJump_exact`, `kittenNoJumpUnitary_unitary`,
    `kittenNoJumpUnitary_mulVec_noJump_zero`, `kittenNoJumpUnitary_firstOrder_orth`: exact
    no-jump evolution (eq. (16)) and explicit unitary restoration (eq. (17)) for the kitten code.
-/

open Finset Matrix

namespace Fock

/-! ### Elementary binomial remainder and tail bounds -/

section BinomialBounds

/-- Alternating binomial remainder identity:
`E(m + 1, d) = (1 - p) E(m, d) + (-1)^(d + 1) C(m, d) p^(d + 1)`. -/
private theorem one_sub_pow_sub_sum_succ (p : ℝ) (m d : ℕ) :
    ((1 - p) ^ (m + 1) - ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) * p ^ k) =
      (1 - p) * ((1 - p) ^ m - ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k) +
        (-1 : ℝ) ^ (d + 1) * (m.choose d : ℝ) * p ^ (d + 1) := by
  have hsum :
      (1 - p) * ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k =
        (∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) * p ^ k) +
          (-1 : ℝ) ^ (d + 1) * (m.choose d : ℝ) * p ^ (d + 1) := by
    rw [sub_mul, one_mul, Finset.mul_sum]
    have hsplit :
        ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * ((m + 1).choose k : ℝ) * p ^ k =
          1 + ∑ k ∈ range d, (-1 : ℝ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]; simp
    have hsplit0 :
        ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k =
          1 + ∑ k ∈ range d, (-1 : ℝ) ^ (k + 1) * (m.choose (k + 1) : ℝ) * p ^ (k + 1) := by
      rw [Finset.sum_range_succ', add_comm]; simp
    have hsplitp :
        ∑ k ∈ range (d + 1), p * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k) =
          (∑ k ∈ range d, p * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k)) +
            p * ((-1 : ℝ) ^ d * (m.choose d : ℝ) * p ^ d) :=
      Finset.sum_range_succ _ d
    rw [hsplit, hsplit0, hsplitp]
    have hcomb :
        ∑ k ∈ range d, (-1 : ℝ) ^ (k + 1) * ((m + 1).choose (k + 1) : ℝ) * p ^ (k + 1) =
          (∑ k ∈ range d, (-1 : ℝ) ^ (k + 1) * (m.choose (k + 1) : ℝ) * p ^ (k + 1)) -
            ∑ k ∈ range d, p * ((-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Nat.choose_succ_succ, Nat.cast_add]
      ring
    rw [hcomb]
    ring
  rw [pow_succ', mul_sub, hsum]
  ring

/-- **Exact sign and magnitude of the alternating binomial remainder**: for `0 ≤ p ≤ 1`,
`0 ≤ (-1)^(d+1) ((1 - p)^m - ∑_{k ≤ d} (-1)^k C(m, k) p^k) ≤ C(m, d + 1) p^(d + 1)`. -/
theorem alternatingBinomialRem_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (m d : ℕ) :
    0 ≤ (-1 : ℝ) ^ (d + 1) *
        ((1 - p) ^ m - ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k) ∧
      (-1 : ℝ) ^ (d + 1) *
        ((1 - p) ^ m - ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k) ≤
        (m.choose (d + 1) : ℝ) * p ^ (d + 1) := by
  induction m with
  | zero =>
    have h0 : ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * ((0 : ℕ).choose k : ℝ) * p ^ k = 1 := by
      rw [Finset.sum_range_succ']
      simp
    rw [pow_zero, h0, sub_self, mul_zero, Nat.choose_zero_succ, Nat.cast_zero, zero_mul]
    exact ⟨le_rfl, le_rfl⟩
  | succ m ih =>
    rw [one_sub_pow_sub_sum_succ, mul_add]
    have hsign : (-1 : ℝ) ^ (d + 1) * ((-1 : ℝ) ^ (d + 1) * (m.choose d : ℝ) * p ^ (d + 1)) =
        (m.choose d : ℝ) * p ^ (d + 1) := by
      have hsq : ((-1 : ℝ) ^ (d + 1)) * ((-1 : ℝ) ^ (d + 1)) = 1 := by
        rw [← mul_pow]; norm_num
      calc _ = ((-1 : ℝ) ^ (d + 1) * (-1 : ℝ) ^ (d + 1)) * ((m.choose d : ℝ) * p ^ (d + 1)) := by
              ring
        _ = (m.choose d : ℝ) * p ^ (d + 1) := by rw [hsq, one_mul]
    have hcomm :
        (-1 : ℝ) ^ (d + 1) * ((1 - p) *
          ((1 - p) ^ m - ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k)) =
        (1 - p) * ((-1 : ℝ) ^ (d + 1) *
          ((1 - p) ^ m - ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * (m.choose k : ℝ) * p ^ k)) := by ring
    rw [hsign, hcomm]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
    have hterm : 0 ≤ (m.choose d : ℝ) * p ^ (d + 1) := by positivity
    constructor
    · exact add_nonneg (mul_nonneg h1p ih.1) hterm
    · calc _ ≤ (1 - p) * ((m.choose (d + 1) : ℝ) * p ^ (d + 1)) +
              (m.choose d : ℝ) * p ^ (d + 1) :=
            add_le_add (mul_le_mul_of_nonneg_left ih.2 h1p) le_rfl
        _ ≤ 1 * ((m.choose (d + 1) : ℝ) * p ^ (d + 1)) + (m.choose d : ℝ) * p ^ (d + 1) := by
            have : 0 ≤ (m.choose (d + 1) : ℝ) * p ^ (d + 1) := by positivity
            nlinarith
        _ = ((m + 1).choose (d + 1) : ℝ) * p ^ (d + 1) := by
            rw [Nat.choose_succ_succ, Nat.cast_add]; ring

/-- **Upper-tail bound for the binomial distribution**: for `0 ≤ p ≤ 1`,
`∑_{ℓ = k}^{n} C(n, ℓ) p^ℓ (1 - p)^(n - ℓ) ≤ C(n, k) p^k`. -/
theorem binomialTail_le {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n k : ℕ) :
    ∑ ℓ ∈ Ico k (n + 1), (n.choose ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (n - ℓ) ≤
      (n.choose k : ℝ) * p ^ k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ n ih =>
    cases k with
    | zero =>
      have h1 := add_pow p (1 - p) (n + 1)
      rw [add_sub_cancel, one_pow] at h1
      have h2 :
          ∑ ℓ ∈ Ico 0 (n + 2), ((n + 1).choose ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (n + 1 - ℓ) = 1 := by
        rw [Nat.Ico_zero_eq_range]
        refine Eq.trans ?_ h1.symm
        exact Finset.sum_congr rfl fun ℓ _ => by ring
      rw [h2]; simp
    | succ k =>
      have hshift :
          ∑ ℓ ∈ Ico (k + 1) (n + 2), ((n + 1).choose ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (n + 1 - ℓ) =
            ∑ j ∈ Ico k (n + 1),
              ((n + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) := by
        rw [← Finset.sum_Ico_add' (fun j => ((n + 1).choose j : ℝ) * p ^ j * (1 - p) ^ (n + 1 - j))
          k (n + 1) 1]
        refine Finset.sum_congr rfl fun j _ => by
          rw [show n + 1 - (j + 1) = n - j by omega]
      rw [hshift]
      have hsplit :
          ∑ j ∈ Ico k (n + 1),
            ((n + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) =
          (∑ j ∈ Ico k (n + 1), (n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j)) +
            p * ∑ j ∈ Ico k (n + 1), (n.choose j : ℝ) * p ^ j * (1 - p) ^ (n - j) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Nat.choose_succ_succ, Nat.cast_add]; ring
      rw [hsplit]
      have hfirst :
          ∑ j ∈ Ico k (n + 1), (n.choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (n - j) =
            (1 - p) * ∑ ℓ ∈ Ico (k + 1) (n + 1), (n.choose ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (n - ℓ) := by
        by_cases hkn : k ≤ n
        · rw [Finset.sum_Ico_succ_top hkn, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self n),
            Nat.cast_zero, zero_mul, zero_mul, add_zero, Finset.mul_sum]
          rw [← Finset.sum_Ico_add'
            (fun ℓ => (1 - p) * ((n.choose ℓ : ℝ) * p ^ ℓ * (1 - p) ^ (n - ℓ))) k n 1]
          refine Finset.sum_congr rfl fun j hj => ?_
          have hjn : j < n := (Finset.mem_Ico.mp hj).2
          rw [show n - j = (n - (j + 1)) + 1 by omega, pow_succ]
          ring
        · have h1 : Ico k (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          have h2 : Ico (k + 1) (n + 1) = ∅ := Finset.Ico_eq_empty (by omega)
          simp [h1, h2]
      rw [hfirst]
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hle1 := mul_le_mul_of_nonneg_left (ih (k + 1)) h1p
      have hle2 := mul_le_mul_of_nonneg_left (ih k) hp0
      have hnn : 0 ≤ (n.choose (k + 1) : ℝ) * p ^ (k + 1) := by positivity
      calc _ ≤ (1 - p) * ((n.choose (k + 1) : ℝ) * p ^ (k + 1)) + p * ((n.choose k : ℝ) * p ^ k) :=
            add_le_add hle1 hle2
        _ ≤ 1 * ((n.choose (k + 1) : ℝ) * p ^ (k + 1)) + p * ((n.choose k : ℝ) * p ^ k) := by
            nlinarith
        _ = ((n + 1).choose (k + 1) : ℝ) * p ^ (k + 1) := by
            rw [Nat.choose_succ_succ, Nat.cast_add]; ring

/-- Exact combinatorial identity `C(n, ℓ) C(n - ℓ, k) = desc(n, ℓ + k) / (ℓ! k!)`. -/
theorem choose_mul_choose_sub_eq (n ℓ k : ℕ) :
    (n.choose ℓ : ℝ) * ((n - ℓ).choose k : ℝ) =
      (n.descFactorial (ℓ + k) : ℝ) / ((ℓ.factorial : ℝ) * (k.factorial : ℝ)) := by
  have hdesc : n.descFactorial ℓ * (n - ℓ).descFactorial k = n.descFactorial (ℓ + k) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← add_assoc, Nat.descFactorial_succ, Nat.descFactorial_succ,
        show n - (ℓ + k) = n - ℓ - k by omega]
      calc n.descFactorial ℓ * ((n - ℓ - k) * (n - ℓ).descFactorial k)
          = (n - ℓ - k) * (n.descFactorial ℓ * (n - ℓ).descFactorial k) := by ring
        _ = (n - ℓ - k) * n.descFactorial (ℓ + k) := by rw [ih]
  have hℓ : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hk : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  rw [eq_div_iff (mul_ne_zero hℓ hk)]
  have hnat : n.choose ℓ * (n - ℓ).choose k * (ℓ.factorial * k.factorial) =
      n.descFactorial (ℓ + k) := by
    calc n.choose ℓ * (n - ℓ).choose k * (ℓ.factorial * k.factorial)
        = (ℓ.factorial * n.choose ℓ) * (k.factorial * (n - ℓ).choose k) := by ring
      _ = n.descFactorial ℓ * (n - ℓ).descFactorial k := by
          rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose]
      _ = n.descFactorial (ℓ + k) := hdesc
  exact_mod_cast hnat

end BinomialBounds

/-! ### Exact photon-loss channel and approximate recovery for `SpacedCode` -/

namespace SpacedCode

variable {q D S : ℕ} (C : SpacedCode q D S)

/-- Encoding isometry `V : Fin D × Fin q → ℂ` with columns `|W_i⟩`. -/
noncomputable def encMat : Matrix (Fin D) (Fin q) ℂ := fun m i => C.word i m

theorem encMat_mulVec_single (i : Fin q) :
    C.encMat *ᵥ Pi.single i (1 : ℂ) = C.word i := by
  ext m
  simp [encMat, Matrix.mulVec, dotProduct, Pi.single_apply]

theorem conjTranspose_encMat_mul_encMat : C.encMatᴴ * C.encMat = 1 := by
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have h : ∑ m : Fin D, C.encMatᴴ i m * C.encMat m j = star (C.word i) ⬝ᵥ C.word j := by
    simp [dotProduct, encMat, conjTranspose_apply]
  rw [h, C.word_orthonormal i j]

/-- The encoded photon-loss channel `ρ ↦ ∑_{ℓ < D} E_ℓ (V ρ Vᴴ) E_ℓ†` at survival parameter `r`
(for decay time `δt` and rate `κ`, `r = exp (-κ δt)`). -/
noncomputable def lossChannel (r : ℝ) : KrausFamily (Fin q) (Fin D) where
  Index := Fin D
  op ℓ := lossKraus D r ℓ * C.encMat

/-- The encoded photon-loss channel is trace-preserving for `0 ≤ r ≤ 1`. -/
theorem lossChannel_isTP {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) : (C.lossChannel r).IsTP := by
  change ∑ ℓ : Fin D, (lossKraus D r ℓ * C.encMat)ᴴ * (lossKraus D r ℓ * C.encMat) = 1
  have hsum :
      ∑ ℓ : Fin D, (lossKraus D r ℓ * C.encMat)ᴴ * (lossKraus D r ℓ * C.encMat) =
        C.encMatᴴ * (∑ ℓ ∈ range D, (lossKraus D r ℓ)ᴴ * lossKraus D r ℓ) * C.encMat := by
    rw [Matrix.mul_sum, Matrix.sum_mul, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun ℓ _ => ?_
    simp only [conjTranspose_mul, Matrix.mul_assoc]
  rw [hsum, sum_lossKraus D hr0 hr1, Matrix.mul_one, C.conjTranspose_encMat_mul_encMat]

/-- The squared norm `‖E_ℓ |W_i⟩‖² = ∑_n (1 - r)^ℓ r^(n - ℓ) C(n, ℓ) |⟨n|W_i⟩|²`. -/
noncomputable def lossWeight (r : ℝ) (ℓ : ℕ) (i : Fin q) : ℝ :=
  ∑ n ∈ range D, (1 - r) ^ ℓ * r ^ (n - ℓ) * (n.choose ℓ : ℝ) * Complex.normSq (C.ext i n)

theorem lossWeight_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (ℓ : ℕ) (i : Fin q) :
    0 ≤ C.lossWeight r ℓ i := by
  refine Finset.sum_nonneg fun n _ => ?_
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hns : 0 ≤ Complex.normSq (C.ext i n) := Complex.normSq_nonneg _
  positivity

private theorem lossKraus_mulVec_word_apply (r : ℝ) (ℓ : ℕ) (i : Fin q) (m : Fin D) :
    (lossKraus D r ℓ *ᵥ C.word i) m =
      ((Real.sqrt ((1 - r) ^ ℓ / ℓ.factorial) * (Real.sqrt r ^ (m : ℕ) *
        Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ)) : ℝ) : ℂ) * C.ext i ((m : ℕ) + ℓ) := by
  rw [lossKraus, Matrix.smul_mulVec, Pi.smul_apply, ← Matrix.mulVec_mulVec,
    annihilation_pow, C.word_eq i, noJump, Matrix.mulVec_diagonal, smul_eq_mul]
  rw [lossOp_mulVec_apply D ℓ (C.ext i) (fun n hn => C.ext_eq_zero_of_le i hn)]
  push_cast
  ring

/-- **Exact orthogonality of photon-loss error words**: for `0 ≤ r ≤ 1` and `ℓ, ℓ' ≤ S`,
`⟨W_i| E_ℓ† E_{ℓ'} |W_j⟩ = δ_{ℓ ℓ'} δ_{i j} · lossWeight r ℓ i`. -/
theorem star_lossKraus_word_dotProduct {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (i j : Fin q) :
    star (lossKraus D r ℓ *ᵥ C.word i) ⬝ᵥ (lossKraus D r ℓ' *ᵥ C.word j) =
      if ℓ = ℓ' ∧ i = j then (C.lossWeight r ℓ i : ℂ) else 0 := by
  have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hmul :
      star (lossKraus D r ℓ *ᵥ C.word i) ⬝ᵥ (lossKraus D r ℓ' *ᵥ C.word j) =
        ((Real.sqrt ((1 - r) ^ ℓ / ℓ.factorial) * Real.sqrt ((1 - r) ^ ℓ' / ℓ'.factorial) : ℝ) :
          ℂ) *
          ∑ m : Fin D, ((r ^ (m : ℕ) * (Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) *
            Real.sqrt (((m : ℕ) + ℓ').descFactorial ℓ')) : ℝ) : ℂ) *
            (star (C.ext i ((m : ℕ) + ℓ)) * C.ext j ((m : ℕ) + ℓ')) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hrm : Real.sqrt r ^ (m : ℕ) * Real.sqrt r ^ (m : ℕ) = r ^ (m : ℕ) := by
      rw [← mul_pow, Real.mul_self_sqrt hr0]
    have h1 := C.lossKraus_mulVec_word_apply r ℓ i m
    have h2 := C.lossKraus_mulVec_word_apply r ℓ' j m
    rw [Pi.star_apply, h1, h2, star_mul']
    have hstar_real : ∀ a : ℝ, star (a : ℂ) = (a : ℂ) := fun a => by
      rw [Complex.star_def, Complex.conj_ofReal]
    rw [hstar_real]
    calc _ = (((Real.sqrt ((1 - r) ^ ℓ / ℓ.factorial) * Real.sqrt ((1 - r) ^ ℓ' / ℓ'.factorial)) *
              ((Real.sqrt r ^ (m : ℕ) * Real.sqrt r ^ (m : ℕ)) *
                (Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) *
                  Real.sqrt (((m : ℕ) + ℓ').descFactorial ℓ'))) : ℝ) : ℂ) *
              (star (C.ext i ((m : ℕ) + ℓ)) * C.ext j ((m : ℕ) + ℓ')) := by
            push_cast; ring
      _ = _ := by rw [hrm]; push_cast; ring
  rw [hmul]
  by_cases hcond : ℓ = ℓ' ∧ i = j
  · rcases hcond with ⟨rfl, rfl⟩
    rw [ite_eq_left ⟨rfl, rfl⟩]
    have hpow :
        ∑ m : Fin D, ((r ^ (m : ℕ) * (Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) *
          Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ)) : ℝ) : ℂ) *
          (star (C.ext i ((m : ℕ) + ℓ)) * C.ext i ((m : ℕ) + ℓ)) =
        ((∑ n ∈ range D, r ^ (n - ℓ) * (n.descFactorial ℓ : ℝ) *
          Complex.normSq (C.ext i n) : ℝ) : ℂ) := by
      have hshift := Binomial.sum_range_shift D ℓ
        (fun n => r ^ (n - ℓ) * (n.descFactorial ℓ : ℝ) * Complex.normSq (C.ext i n))
        (fun n hn => by simp [Nat.descFactorial_eq_zero_iff_lt.2 hn])
        (fun n hn => by simp [C.ext_eq_zero_of_le i hn])
      rw [← hshift, Complex.ofReal_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun m _ => ?_
      have hsq := Real.mul_self_sqrt (Nat.cast_nonneg (α := ℝ) (((m : ℕ) + ℓ).descFactorial ℓ))
      rw [hsq, Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Nat.add_sub_cancel]
      push_cast; ring
    rw [hpow, ← Complex.ofReal_mul, lossWeight]
    congr 1
    rw [Real.mul_self_sqrt (by positivity), Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    have hdesc : (n.descFactorial ℓ : ℝ) = (ℓ.factorial : ℝ) * (n.choose ℓ : ℝ) := by
      exact_mod_cast Nat.descFactorial_eq_factorial_mul_choose n ℓ
    have hfac : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
    rw [hdesc]; field_simp
  · rw [ite_eq_right hcond]
    have hz :
        ∑ m : Fin D, ((r ^ (m : ℕ) * (Real.sqrt (((m : ℕ) + ℓ).descFactorial ℓ) *
          Real.sqrt (((m : ℕ) + ℓ').descFactorial ℓ')) : ℝ) : ℂ) *
          (star (C.ext i ((m : ℕ) + ℓ)) * C.ext j ((m : ℕ) + ℓ')) = 0 := by
      refine Finset.sum_eq_zero fun m _ => ?_
      by_cases heq : ℓ = ℓ'
      · subst heq
        have hij : i ≠ j := fun h => hcond ⟨rfl, h⟩
        rw [C.ext_mul_ext_eq_zero hij, mul_zero]
      · rw [C.ext_mul_ext_shift_eq_zero hℓ hℓ' heq, mul_zero]
    rw [hz, mul_zero]

/-- Completeness of the loss weights: `∑_{ℓ < D} lossWeight r ℓ i = 1`. -/
theorem sum_lossWeight (r : ℝ) (i : Fin q) :
    ∑ ℓ ∈ range D, C.lossWeight r ℓ i = 1 := by
  have h1 : ∀ n ∈ range D,
      ∑ ℓ ∈ range D, (1 - r) ^ ℓ * r ^ (n - ℓ) * (n.choose ℓ : ℝ) = 1 := by
    intro n hn
    have hlt : n < D := Finset.mem_range.mp hn
    have hb := add_pow (1 - r) r n
    rw [sub_add_cancel, one_pow] at hb
    refine Eq.trans ?_ hb.symm
    refine Eq.trans (Finset.sum_subset (Finset.range_subset_range.mpr hlt) ?_).symm ?_
    · intro ℓ _ hℓ
      rw [Nat.choose_eq_zero_of_lt (by rw [Finset.mem_range] at hℓ; omega), Nat.cast_zero, mul_zero]
    · refine Finset.sum_congr rfl fun ℓ _ => by ring
  unfold lossWeight
  rw [Finset.sum_comm]
  have h2 : ∑ n ∈ range D, Complex.normSq (C.ext i n) = 1 := by
    have h := C.moment_zero i
    simpa [moment] using h
  calc _ = ∑ n ∈ range D,
            (∑ ℓ ∈ range D, (1 - r) ^ ℓ * r ^ (n - ℓ) * (n.choose ℓ : ℝ)) *
              Complex.normSq (C.ext i n) := by
          refine Finset.sum_congr rfl fun n _ => by rw [Finset.sum_mul]
    _ = ∑ n ∈ range D, Complex.normSq (C.ext i n) := by
          refine Finset.sum_congr rfl fun n hn => by rw [h1 n hn, one_mul]
    _ = 1 := h2

/-- **Tail bound for uncorrectable losses `ℓ > L`**:
`∑_{L < ℓ < D} lossWeight r ℓ i ≤ (1 - r)^(L + 1) · moment_i(L + 1) / (L + 1)!`. -/
theorem sum_lossWeight_tail_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (L : ℕ) (i : Fin q) :
    ∑ ℓ ∈ Ico (L + 1) D, C.lossWeight r ℓ i ≤
      (1 - r) ^ (L + 1) * C.moment i (L + 1) / ((L + 1).factorial : ℝ) := by
  have hp0 : 0 ≤ 1 - r := sub_nonneg.mpr hr1
  have hp1 : 1 - r ≤ 1 := by linarith
  unfold lossWeight
  rw [Finset.sum_comm]
  have hterm : ∀ n ∈ range D,
      (∑ ℓ ∈ Ico (L + 1) D, (1 - r) ^ ℓ * r ^ (n - ℓ) * (n.choose ℓ : ℝ) *
        Complex.normSq (C.ext i n)) ≤
      (1 - r) ^ (L + 1) * ((n.descFactorial (L + 1) : ℝ) / ((L + 1).factorial : ℝ)) *
        Complex.normSq (C.ext i n) := by
    intro n hn
    have hlt : n < D := Finset.mem_range.mp hn
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    have hsub :
        ∑ ℓ ∈ Ico (L + 1) D, (1 - r) ^ ℓ * r ^ (n - ℓ) * (n.choose ℓ : ℝ) =
          ∑ ℓ ∈ Ico (L + 1) (n + 1),
            (n.choose ℓ : ℝ) * (1 - r) ^ ℓ * (1 - (1 - r)) ^ (n - ℓ) := by
      refine Eq.trans (Finset.sum_subset (Finset.Ico_subset_Ico_right hlt) ?_).symm ?_
      · intro ℓ hℓ1 hℓ2
        rw [Finset.mem_Ico] at hℓ1 hℓ2
        rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero, mul_zero]
      · refine Finset.sum_congr rfl fun ℓ _ => by rw [sub_sub_cancel]; ring
    rw [hsub]
    have htail := binomialTail_le hp0 hp1 n (L + 1)
    have hdesc : (n.descFactorial (L + 1) : ℝ) / ((L + 1).factorial : ℝ) =
        (n.choose (L + 1) : ℝ) := by
      have hfac : ((L + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [div_eq_iff hfac]
      exact_mod_cast (Nat.descFactorial_eq_factorial_mul_choose n (L + 1)).trans (mul_comm _ _)
    rw [hdesc, mul_comm]
    exact htail
  calc _ ≤ ∑ n ∈ range D,
            (1 - r) ^ (L + 1) * ((n.descFactorial (L + 1) : ℝ) / ((L + 1).factorial : ℝ)) *
              Complex.normSq (C.ext i n) :=
          Finset.sum_le_sum hterm
    _ = (1 - r) ^ (L + 1) * C.moment i (L + 1) / ((L + 1).factorial : ℝ) := by
          unfold moment
          rw [Finset.mul_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun n _ => by ring

/-- **Order-`O((1 - r)^(L + 1))` agreement of loss weights across codewords**: if all moments up to
order `L` match between `i` and `j`, then for every `ℓ ≤ L`,
`|lossWeight r ℓ i - lossWeight r ℓ j| ≤ (1 - r)^(L + 1) C(L + 1, ℓ) max(M_i, M_j) / (L + 1)!`. -/
theorem abs_lossWeight_sub_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) {L ℓ : ℕ} (hℓ : ℓ ≤ L)
    {i j : Fin q} (hmom : ∀ k ≤ L, C.moment i k = C.moment j k) :
    |C.lossWeight r ℓ i - C.lossWeight r ℓ j| ≤
      (1 - r) ^ (L + 1) * ((L + 1).choose ℓ : ℝ) *
        max (C.moment i (L + 1)) (C.moment j (L + 1)) / ((L + 1).factorial : ℝ) := by
  set p : ℝ := 1 - r
  have hp0 : 0 ≤ p := sub_nonneg.mpr hr1
  have hp1 : p ≤ 1 := by linarith
  set d : ℕ := L - ℓ
  have hd : ℓ + (d + 1) = L + 1 := by omega
  -- Common degree-≤ L polynomial part
  let poly (u : Fin q) : ℝ :=
    ∑ k ∈ range (d + 1),
      (-1 : ℝ) ^ k * p ^ (ℓ + k) * C.moment u (ℓ + k) / ((ℓ.factorial : ℝ) * (k.factorial : ℝ))
  have hpoly_eq : poly i = poly j := by
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : ℓ + k ≤ L := by rw [Finset.mem_range] at hk; omega
    rw [hmom (ℓ + k) hk']
  -- Signed remainder for each codeword u lies in [0, C(L+1, ℓ) p^(L+1) moment_u(L+1) / (L+1)!]
  have hrem : ∀ u : Fin q,
      0 ≤ (-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ u - poly u) ∧
        (-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ u - poly u) ≤
          p ^ (L + 1) * ((L + 1).choose ℓ : ℝ) * C.moment u (L + 1) / ((L + 1).factorial : ℝ) := by
    intro u
    have hpoly_n : poly u =
        ∑ n ∈ range D,
          (p ^ ℓ * (n.choose ℓ : ℝ) *
            ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * ((n - ℓ).choose k : ℝ) * p ^ k) *
            Complex.normSq (C.ext u n) := by
      simp only [poly, moment]
      calc ∑ k ∈ range (d + 1),
              (-1 : ℝ) ^ k * p ^ (ℓ + k) *
                (∑ n ∈ range D, (n.descFactorial (ℓ + k) : ℝ) * Complex.normSq (C.ext u n)) /
                ((ℓ.factorial : ℝ) * (k.factorial : ℝ))
          = ∑ k ∈ range (d + 1), ∑ n ∈ range D,
              (-1 : ℝ) ^ k * p ^ (ℓ + k) *
                ((n.descFactorial (ℓ + k) : ℝ) / ((ℓ.factorial : ℝ) * (k.factorial : ℝ))) *
                Complex.normSq (C.ext u n) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            rw [Finset.mul_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun n _ => by ring
        _ = ∑ n ∈ range D, ∑ k ∈ range (d + 1),
              (p ^ ℓ * (n.choose ℓ : ℝ) * ((-1 : ℝ) ^ k * ((n - ℓ).choose k : ℝ) * p ^ k)) *
                Complex.normSq (C.ext u n) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun k _ => ?_
            rw [← choose_mul_choose_sub_eq n ℓ k, pow_add]; ring
        _ = _ := by
            refine Finset.sum_congr rfl fun n _ => by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
    have hdiff :
        (-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ u - poly u) =
          ∑ n ∈ range D,
            p ^ ℓ * (n.choose ℓ : ℝ) *
              ((-1 : ℝ) ^ (d + 1) *
                ((1 - p) ^ (n - ℓ) -
                  ∑ k ∈ range (d + 1), (-1 : ℝ) ^ k * ((n - ℓ).choose k : ℝ) * p ^ k)) *
              Complex.normSq (C.ext u n) := by
      rw [lossWeight, hpoly_n, ← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      have hrp : r = 1 - p := by simp [p]
      rw [hrp]; ring
    rw [hdiff]
    constructor
    · refine Finset.sum_nonneg fun n _ => ?_
      have hb := (alternatingBinomialRem_bounds hp0 hp1 (n - ℓ) d).1
      have hns : 0 ≤ Complex.normSq (C.ext u n) := Complex.normSq_nonneg _
      have hch : 0 ≤ p ^ ℓ * (n.choose ℓ : ℝ) := by positivity
      exact mul_nonneg (mul_nonneg hch hb) hns
    · have hfac :
          ((L + 1).choose ℓ : ℝ) / ((L + 1).factorial : ℝ) =
            1 / ((ℓ.factorial : ℝ) * ((d + 1).factorial : ℝ)) := by
        have h1 : (ℓ.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
        have h2 : ((d + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        have h3 : ((L + 1).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [div_eq_div_iff h3 (mul_ne_zero h1 h2), one_mul]
        have hnat : (L + 1).choose ℓ * (ℓ.factorial * (d + 1).factorial) = (L + 1).factorial := by
          have := Nat.choose_mul_factorial_mul_factorial (show ℓ ≤ L + 1 by omega)
          rw [show L + 1 - ℓ = d + 1 by omega] at this
          linarith
        exact_mod_cast hnat
      calc _ ≤ ∑ n ∈ range D,
              p ^ ℓ * (n.choose ℓ : ℝ) * (((n - ℓ).choose (d + 1) : ℝ) * p ^ (d + 1)) *
                Complex.normSq (C.ext u n) := by
            refine Finset.sum_le_sum fun n _ => ?_
            have hb := (alternatingBinomialRem_bounds hp0 hp1 (n - ℓ) d).2
            have hns : 0 ≤ Complex.normSq (C.ext u n) := Complex.normSq_nonneg _
            have hch : 0 ≤ p ^ ℓ * (n.choose ℓ : ℝ) := by positivity
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb hch) hns
        _ = p ^ (L + 1) * ((L + 1).choose ℓ : ℝ) * C.moment u (L + 1) /
              ((L + 1).factorial : ℝ) := by
            unfold moment
            have hcoeff_eq :
                p ^ (L + 1) * ((L + 1).choose ℓ : ℝ) *
                    (∑ n ∈ range D, (n.descFactorial (L + 1) : ℝ) * Complex.normSq (C.ext u n)) /
                    ((L + 1).factorial : ℝ) =
                  ∑ n ∈ range D,
                    p ^ (L + 1) *
                      ((n.descFactorial (L + 1) : ℝ) /
                        ((ℓ.factorial : ℝ) * ((d + 1).factorial : ℝ))) *
                      Complex.normSq (C.ext u n) := by
              rw [show p ^ (L + 1) * ((L + 1).choose ℓ : ℝ) *
                  (∑ n ∈ range D,
                    (n.descFactorial (L + 1) : ℝ) * Complex.normSq (C.ext u n)) /
                  ((L + 1).factorial : ℝ) =
                  p ^ (L + 1) * (((L + 1).choose ℓ : ℝ) / ((L + 1).factorial : ℝ)) *
                  (∑ n ∈ range D,
                    (n.descFactorial (L + 1) : ℝ) * Complex.normSq (C.ext u n)) by ring]
              rw [hfac, Finset.mul_sum]
              refine Finset.sum_congr rfl fun n _ => by ring
            rw [hcoeff_eq]
            refine Finset.sum_congr rfl fun n _ => ?_
            have hc := choose_mul_choose_sub_eq n ℓ (d + 1)
            rw [hd] at hc
            calc p ^ ℓ * (n.choose ℓ : ℝ) * (((n - ℓ).choose (d + 1) : ℝ) * p ^ (d + 1)) *
                    Complex.normSq (C.ext u n)
                = p ^ (ℓ + (d + 1)) * ((n.choose ℓ : ℝ) * ((n - ℓ).choose (d + 1) : ℝ)) *
                    Complex.normSq (C.ext u n) := by rw [pow_add]; ring
              _ = p ^ (L + 1) * ((n.descFactorial (L + 1) : ℝ) /
                    ((ℓ.factorial : ℝ) * ((d + 1).factorial : ℝ))) *
                    Complex.normSq (C.ext u n) := by rw [hd, hc]
  obtain ⟨hi0, hi1⟩ := hrem i
  obtain ⟨hj0, hj1⟩ := hrem j
  have habs :
      |C.lossWeight r ℓ i - C.lossWeight r ℓ j| =
        |(-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ i - poly i) -
          (-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ j - poly j)| := by
    rw [← mul_sub, hpoly_eq, sub_sub_sub_cancel_right, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul]
  rw [habs]
  set c_fac : ℝ := p ^ (L + 1) * ((L + 1).choose ℓ : ℝ) / ((L + 1).factorial : ℝ)
  have hc_nn : 0 ≤ c_fac := by positivity
  have hM : max (c_fac * C.moment i (L + 1)) (c_fac * C.moment j (L + 1)) =
      c_fac * max (C.moment i (L + 1)) (C.moment j (L + 1)) :=
    (mul_max_of_nonneg _ _ hc_nn).symm
  have hi1' : (-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ i - poly i) ≤ c_fac * C.moment i (L + 1) := by
    simpa [c_fac, mul_div_right_comm] using hi1
  have hj1' : (-1 : ℝ) ^ (d + 1) * (C.lossWeight r ℓ j - poly j) ≤ c_fac * C.moment j (L + 1) := by
    simpa [c_fac, mul_div_right_comm] using hj1
  have hgoal_eq :
      p ^ (L + 1) * ((L + 1).choose ℓ : ℝ) * max (C.moment i (L + 1)) (C.moment j (L + 1)) /
        ((L + 1).factorial : ℝ) =
      c_fac * max (C.moment i (L + 1)) (C.moment j (L + 1)) := by
    simp only [c_fac]; ring
  rw [hgoal_eq, ← hM, abs_le]
  constructor
  · linarith [le_max_right (c_fac * C.moment i (L + 1)) (c_fac * C.moment j (L + 1))]
  · linarith [le_max_left (c_fac * C.moment i (L + 1)) (c_fac * C.moment j (L + 1))]

/-- Normalized error vector `E_ℓ |W_i⟩ / √(lossWeight r ℓ i)`, or `0` if `lossWeight = 0`. -/
private noncomputable def unitErrVec (r : ℝ) (ℓ : ℕ) (i : Fin q) : Fin D → ℂ :=
  if C.lossWeight r ℓ i = 0 then 0
  else ((Real.sqrt (C.lossWeight r ℓ i))⁻¹ : ℂ) • (lossKraus D r ℓ *ᵥ C.word i)

private theorem star_unitErrVec_dotProduct_lossKraus {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (i j : Fin q) :
    star (C.unitErrVec r ℓ i) ⬝ᵥ (lossKraus D r ℓ' *ᵥ C.word j) =
      if ℓ = ℓ' ∧ i = j then ((Real.sqrt (C.lossWeight r ℓ i) : ℝ) : ℂ) else 0 := by
  unfold unitErrVec
  by_cases hz : C.lossWeight r ℓ i = 0
  · rw [ite_eq_left hz, star_zero, zero_dotProduct]
    by_cases hcond : ℓ = ℓ' ∧ i = j
    · rw [ite_eq_left hcond, hz, Real.sqrt_zero, Complex.ofReal_zero]
    · rw [ite_eq_right hcond]
  · rw [ite_eq_right hz]
    simp only [star_smul, smul_dotProduct, smul_eq_mul,
      C.star_lossKraus_word_dotProduct hr0 hr1 hℓ hℓ' i j]
    by_cases hcond : ℓ = ℓ' ∧ i = j
    · rw [ite_eq_left hcond, ite_eq_left hcond]
      have hpos : 0 < C.lossWeight r ℓ i :=
        lt_of_le_of_ne (C.lossWeight_nonneg hr0 hr1 ℓ i) (Ne.symm hz)
      have hsqrt_ne : Real.sqrt (C.lossWeight r ℓ i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
      rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul]
      congr 1
      rw [inv_mul_eq_iff_eq_mul₀ hsqrt_ne, Real.mul_self_sqrt hpos.le]
    · rw [ite_eq_right hcond, ite_eq_right hcond, mul_zero]

private theorem star_unitErrVec_dotProduct {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {ℓ ℓ' : ℕ} (hℓ : ℓ ≤ S) (hℓ' : ℓ' ≤ S) (i j : Fin q) :
    star (C.unitErrVec r ℓ i) ⬝ᵥ C.unitErrVec r ℓ' j =
      if ℓ = ℓ' ∧ i = j ∧ C.lossWeight r ℓ i ≠ 0 then 1 else 0 := by
  unfold unitErrVec
  by_cases hz : C.lossWeight r ℓ i = 0
  · simp [hz]
  · by_cases hz' : C.lossWeight r ℓ' j = 0
    · by_cases hcond : ℓ = ℓ' ∧ i = j
      · rcases hcond with ⟨rfl, rfl⟩; exact absurd hz' hz
      · simp [hz, hz', hcond]
    · simp only [hz, hz', ↓reduceIte, ne_eq, not_false_eq_true, and_true, star_smul,
        smul_dotProduct, dotProduct_smul, smul_eq_mul,
        C.star_lossKraus_word_dotProduct hr0 hr1 hℓ hℓ' i j]
      split_ifs with hcond
      · rcases hcond with ⟨rfl, rfl⟩
        have hpos : 0 < C.lossWeight r ℓ i :=
          lt_of_le_of_ne (C.lossWeight_nonneg hr0 hr1 ℓ i) (Ne.symm hz)
        have hsqrt_ne : Real.sqrt (C.lossWeight r ℓ i) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
        rw [Complex.star_def, map_inv₀, Complex.conj_ofReal, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, ← Complex.ofReal_mul]
        have h1 : (Real.sqrt (C.lossWeight r ℓ i))⁻¹ *
            ((Real.sqrt (C.lossWeight r ℓ i))⁻¹ * C.lossWeight r ℓ i) = 1 := by
          rw [← mul_assoc, ← mul_inv, Real.mul_self_sqrt hpos.le, inv_mul_cancel₀ hz]
        rw [h1, Complex.ofReal_one]
      · simp

/-- Rank-`q` partial isometry recovering the `ℓ`-loss subspace back into `Fin q`. -/
private noncomputable def sectorRecOp (r : ℝ) (ℓ : ℕ) : Matrix (Fin q) (Fin D) ℂ :=
  fun i m => star (C.unitErrVec r ℓ i m)

/-- Orthogonal projector onto the union of the `0, …, L` loss subspaces. -/
private noncomputable def correctableProj (r : ℝ) (L : ℕ) : Matrix (Fin D) (Fin D) ℂ :=
  ∑ ℓ : Fin (L + 1), (C.sectorRecOp r ℓ)ᴴ * C.sectorRecOp r ℓ

private theorem isHermitian_correctableProj (r : ℝ) (L : ℕ) :
    (C.correctableProj r L)ᴴ = C.correctableProj r L := by
  unfold correctableProj
  rw [conjTranspose_sum]
  refine Finset.sum_congr rfl fun ℓ _ => by rw [conjTranspose_mul, conjTranspose_conjTranspose]

private theorem correctableProj_mul_self {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {L : ℕ} (hLS : L ≤ S) :
    C.correctableProj r L * C.correctableProj r L = C.correctableProj r L := by
  have hsec : ∀ ℓ ℓ' : Fin (L + 1),
      C.sectorRecOp r ℓ * (C.sectorRecOp r ℓ')ᴴ =
        if ℓ = ℓ' then diagonal (fun i : Fin q => if C.lossWeight r ℓ i ≠ 0 then (1 : ℂ) else 0)
        else 0 := by
    intro ℓ ℓ'
    ext i j
    have hmul : (C.sectorRecOp r ℓ * (C.sectorRecOp r ℓ')ᴴ) i j =
        star (C.unitErrVec r ℓ i) ⬝ᵥ C.unitErrVec r ℓ' j := by
      simp [Matrix.mul_apply, dotProduct, sectorRecOp, conjTranspose_apply]
    rw [hmul, C.star_unitErrVec_dotProduct hr0 hr1 (by omega) (by omega)]
    by_cases hll : ℓ = ℓ'
    · subst hll
      simp only [↓reduceIte, true_and, diagonal_apply]
      by_cases hij : i = j <;> simp [hij]
    · have hne : (ℓ : ℕ) ≠ (ℓ' : ℕ) := fun h => hll (Fin.ext h)
      simp [hll, hne]
  have hsq : ∀ ℓ : Fin (L + 1),
      (C.sectorRecOp r ℓ)ᴴ *
        diagonal (fun i : Fin q => if C.lossWeight r ℓ i ≠ 0 then (1 : ℂ) else 0) *
        C.sectorRecOp r ℓ =
      (C.sectorRecOp r ℓ)ᴴ * C.sectorRecOp r ℓ := by
    intro ℓ
    congr 1
    ext m i
    rw [Matrix.mul_diagonal]
    simp only [conjTranspose_apply, sectorRecOp, star_star]
    split_ifs with hz
    · rw [mul_one]
    · simp only [not_not] at hz
      simp [unitErrVec, hz]
  unfold correctableProj
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Finset.mul_sum, Finset.sum_eq_single ℓ]
  · calc (C.sectorRecOp r ℓ)ᴴ * C.sectorRecOp r ℓ * ((C.sectorRecOp r ℓ)ᴴ * C.sectorRecOp r ℓ)
        = (C.sectorRecOp r ℓ)ᴴ * (C.sectorRecOp r ℓ * (C.sectorRecOp r ℓ)ᴴ) *
            C.sectorRecOp r ℓ := by simp only [Matrix.mul_assoc]
      _ = (C.sectorRecOp r ℓ)ᴴ * C.sectorRecOp r ℓ := by rw [hsec ℓ ℓ, ite_eq_left rfl, hsq ℓ]
  · intro ℓ' _ hne
    calc (C.sectorRecOp r ℓ)ᴴ * C.sectorRecOp r ℓ * ((C.sectorRecOp r ℓ')ᴴ * C.sectorRecOp r ℓ')
        = (C.sectorRecOp r ℓ)ᴴ * (C.sectorRecOp r ℓ * (C.sectorRecOp r ℓ')ᴴ) *
            C.sectorRecOp r ℓ' := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hsec ℓ ℓ', ite_eq_right (Ne.symm hne), Matrix.mul_zero, Matrix.zero_mul]
  · intro h; exact absurd (Finset.mem_univ ℓ) h

/-- **Explicit CPTP approximate recovery channel** for losses up to order `L` on `SpacedCode`:
recovers each loss sector `0 ≤ ℓ ≤ L` by its polar partial isometry `sectorRecOp r ℓ`, and sends
the orthogonal complement `1 - P` to `|0⟩` so the channel is trace-preserving. -/
noncomputable def lossRecovery [NeZero q] (r : ℝ) (L : ℕ) : KrausFamily (Fin D) (Fin q) where
  Index := Fin (L + 1) ⊕ Fin D
  op
    | .inl ℓ => C.sectorRecOp r ℓ
    | .inr k => fun i m => if i = 0 then (1 - C.correctableProj r L) k m else 0

/-- The explicit recovery channel `lossRecovery` is trace-preserving for `0 ≤ r ≤ 1` and `L ≤ S`. -/
theorem lossRecovery_isTP [NeZero q] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {L : ℕ} (hLS : L ≤ S) : (C.lossRecovery r L).IsTP := by
  change ∑ a : Fin (L + 1) ⊕ Fin D, ((C.lossRecovery r L).op a)ᴴ * (C.lossRecovery r L).op a = 1
  rw [Fintype.sum_sum_type]
  set P := C.correctableProj r L
  have hP : Pᴴ = P := C.isHermitian_correctableProj r L
  have hP2 : P * P = P := C.correctableProj_mul_self hr0 hr1 hLS
  have hrest :
      ∑ k : Fin D, ((C.lossRecovery r L).op (.inr k))ᴴ * (C.lossRecovery r L).op (.inr k) =
        (1 - P)ᴴ * (1 - P) := by
    ext m n
    rw [Matrix.sum_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin q)]
    · change star ((C.lossRecovery r L).op (.inr k) 0 m) * (C.lossRecovery r L).op (.inr k) 0 n =
        star ((1 - P) k m) * (1 - P) k n
      simp [lossRecovery, P]
    · intro i _ hi; simp [lossRecovery, hi]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hrest]
  have hQ : (1 - P)ᴴ * (1 - P) = 1 - P := by
    simp only [conjTranspose_sub, conjTranspose_one, hP, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.one_mul, Matrix.mul_one, hP2]
    abel
  rw [hQ]
  change P + (1 - P) = 1
  abel

/-- Elementary bound `(√a - √b)² ≤ |a - b|` for `a, b ≥ 0`. -/
private theorem sq_sqrt_sub_sqrt_le_abs {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (Real.sqrt a - Real.sqrt b) ^ 2 ≤ |a - b| := by
  have h1 : (Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b) = a - b := by
    nlinarith [Real.mul_self_sqrt ha, Real.mul_self_sqrt hb]
  have h2 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
    rw [abs_le]
    constructor <;> linarith [Real.sqrt_nonneg a, Real.sqrt_nonneg b]
  calc (Real.sqrt a - Real.sqrt b) ^ 2
      = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a - Real.sqrt b| := by
          rw [← sq_abs, sq]
    _ ≤ |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) :=
          mul_le_mul_of_nonneg_left h2 (abs_nonneg _)
    _ = |Real.sqrt a - Real.sqrt b| * |Real.sqrt a + Real.sqrt b| := by
          rw [abs_of_nonneg (add_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b))]
    _ = |(Real.sqrt a - Real.sqrt b) * (Real.sqrt a + Real.sqrt b)| := (abs_mul _ _).symm
    _ = |a - b| := by rw [h1]

/-- **Approximate recovery theorem for spaced codes (Michael et al., §III, eq. (25))**: for any
`SpacedCode q D S` (`q ≥ 1`) with matching factorial moments up to order `L ≤ S`, `L < D`, and
`(L + 1)`-st moments bounded by `M`, the explicit CPTP recovery channel `lossRecovery r L` achieves
`1 - (1 - r)^(L + 1) (2^L + 1/2) (M / (L + 1)!) ≤ F_e(R ∘ E_r ∘ enc)` for every `0 ≤ r ≤ 1`. -/
theorem entFidelity_lossRecovery_ge [NeZero q] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    {L : ℕ} (hLS : L ≤ S) (hLD : L < D)
    (hmom : ∀ i j : Fin q, ∀ k ≤ L, C.moment i k = C.moment j k)
    {M : ℝ} (hM : ∀ i : Fin q, C.moment i (L + 1) ≤ M) :
    1 - (1 - r) ^ (L + 1) * ((2 : ℝ) ^ L + 1 / 2) * (M / ((L + 1).factorial : ℝ)) ≤
      Capacity.entFidelity ((C.lossRecovery r L).map ∘ₗ (C.lossChannel r).map) := by
  have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (NeZero.pos q)
  have hq2pos : (0 : ℝ) < (q : ℝ) ^ 2 := sq_pos_of_pos hqpos
  have hM0 : 0 ≤ M := by
    have h0 : 0 ≤ C.moment 0 (L + 1) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
    exact h0.trans (hM 0)
  rw [ApproxQEC.entFidelity_comp_eq, Fintype.card_fin]
  -- Drop all off-diagonal / remainder terms in the Kraus sum, keeping only (inl ℓ, ⟨ℓ, _⟩)
  have hdiag :
      ∑ ℓ : Fin (L + 1),
        Complex.normSq
          ((C.lossRecovery r L).op (.inl ℓ) * (C.lossChannel r).op ⟨ℓ, by omega⟩).trace ≤
      ∑ p : (Fin (L + 1) ⊕ Fin D) × Fin D,
        Complex.normSq ((C.lossRecovery r L).op p.1 * (C.lossChannel r).op p.2).trace := by
    let g : Fin (L + 1) → (Fin (L + 1) ⊕ Fin D) × Fin D := fun ℓ => (.inl ℓ, ⟨ℓ, by omega⟩)
    have hinj : Function.Injective g := fun a b h => Sum.inl.inj (Prod.mk.inj h).1
    rw [← Finset.sum_image (f := fun p : (Fin (L + 1) ⊕ Fin D) × Fin D =>
        Complex.normSq ((C.lossRecovery r L).op p.1 * (C.lossChannel r).op p.2).trace)
        (g := g) (fun a _ b _ h => hinj h)]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => Complex.normSq_nonneg _)
  -- Compute each diagonal trace: tr(R_ℓ E_ℓ V) = ∑_i √(lossWeight r ℓ i)
  have htr : ∀ ℓ : Fin (L + 1),
      ((C.lossRecovery r L).op (.inl ℓ) * (C.lossChannel r).op ⟨ℓ, by omega⟩).trace =
        ((∑ i : Fin q, Real.sqrt (C.lossWeight r ℓ i) : ℝ) : ℂ) := by
    intro ℓ
    rw [Matrix.trace, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hentry :
        ((C.lossRecovery r L).op (.inl ℓ) * (C.lossChannel r).op ⟨ℓ, by omega⟩) i i =
          star (C.unitErrVec r ℓ i) ⬝ᵥ (lossKraus D r ℓ *ᵥ C.word i) := by
      simp only [lossRecovery, lossChannel, sectorRecOp, Matrix.mul_apply, dotProduct,
        Matrix.mulVec, Pi.star_apply, encMat]
    rw [Matrix.diag_apply, hentry,
      C.star_unitErrVec_dotProduct_lossKraus hr0 hr1 (by omega) (by omega),
      ite_eq_left ⟨rfl, rfl⟩]
  -- Algebraic identity: (∑_i √c_i)² = q ∑_i c_i - (1/2) ∑_{i,j} (√c_i - √c_j)²
  have hsq_id : ∀ ℓ : Fin (L + 1),
      (∑ i : Fin q, Real.sqrt (C.lossWeight r ℓ i)) ^ 2 =
        (q : ℝ) * (∑ i : Fin q, C.lossWeight r ℓ i) -
          (1 / 2 : ℝ) * ∑ i : Fin q, ∑ j : Fin q,
            (Real.sqrt (C.lossWeight r ℓ i) - Real.sqrt (C.lossWeight r ℓ j)) ^ 2 := by
    intro ℓ
    have hdiff :
        ∑ i : Fin q, ∑ j : Fin q,
          (Real.sqrt (C.lossWeight r ℓ i) - Real.sqrt (C.lossWeight r ℓ j)) ^ 2 =
        2 * (q : ℝ) * (∑ i : Fin q, C.lossWeight r ℓ i) -
          2 * (∑ i : Fin q, Real.sqrt (C.lossWeight r ℓ i)) ^ 2 := by
      have hexp : ∀ i j : Fin q,
          (Real.sqrt (C.lossWeight r ℓ i) - Real.sqrt (C.lossWeight r ℓ j)) ^ 2 =
            C.lossWeight r ℓ i + C.lossWeight r ℓ j -
              2 * (Real.sqrt (C.lossWeight r ℓ i) * Real.sqrt (C.lossWeight r ℓ j)) := by
        intro i j
        have hi := Real.mul_self_sqrt (C.lossWeight_nonneg hr0 hr1 ℓ i)
        have hj := Real.mul_self_sqrt (C.lossWeight_nonneg hr0 hr1 ℓ j)
        nlinarith
      simp only [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul]
      ring
    linarith
  -- Bound the tail term and the pairwise-difference term
  have hsum_head : ∀ i : Fin q,
      1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)) ≤
        ∑ ℓ : Fin (L + 1), C.lossWeight r ℓ i := by
    intro i
    have htot := C.sum_lossWeight r i
    have hsplit : ∑ ℓ ∈ range D, C.lossWeight r ℓ i =
        (∑ ℓ ∈ range (L + 1), C.lossWeight r ℓ i) +
          ∑ ℓ ∈ Ico (L + 1) D, C.lossWeight r ℓ i :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    rw [hsplit] at htot
    rw [Fin.sum_univ_eq_sum_range (fun ℓ => C.lossWeight r ℓ i)]
    have htail := C.sum_lossWeight_tail_le hr0 hr1 L i
    have hM' : (1 - r) ^ (L + 1) * C.moment i (L + 1) / ((L + 1).factorial : ℝ) ≤
        (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (sub_nonneg.mpr hr1) _)
      exact div_le_div_of_nonneg_right (hM i) (Nat.cast_nonneg _)
    linarith
  have hsum_diff :
      ∑ ℓ : Fin (L + 1), ∑ i : Fin q, ∑ j : Fin q,
        (Real.sqrt (C.lossWeight r ℓ i) - Real.sqrt (C.lossWeight r ℓ j)) ^ 2 ≤
      (q : ℝ) ^ 2 * ((2 : ℝ) ^ (L + 1) - 1) *
        ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) := by
    have hch : ∑ ℓ ∈ range (L + 1), ((L + 1).choose ℓ : ℝ) = (2 : ℝ) ^ (L + 1) - 1 := by
      have hall : ∑ ℓ ∈ range (L + 2), ((L + 1).choose ℓ : ℝ) = (2 : ℝ) ^ (L + 1) := by
        exact_mod_cast Nat.sum_range_choose (L + 1)
      rw [Finset.sum_range_succ, Nat.choose_self, Nat.cast_one] at hall
      linarith
    have hstep : ∀ ℓ : Fin (L + 1),
        ∑ i : Fin q, ∑ j : Fin q,
          (Real.sqrt (C.lossWeight r ℓ i) - Real.sqrt (C.lossWeight r ℓ j)) ^ 2 ≤
        (q : ℝ) ^ 2 * (((L + 1).choose ℓ : ℝ) *
          ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))) := by
      intro ℓ
      have hterm : ∀ i j : Fin q,
          (Real.sqrt (C.lossWeight r ℓ i) - Real.sqrt (C.lossWeight r ℓ j)) ^ 2 ≤
            ((L + 1).choose ℓ : ℝ) * ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) := by
        intro i j
        refine (sq_sqrt_sub_sqrt_le_abs (C.lossWeight_nonneg hr0 hr1 ℓ i)
          (C.lossWeight_nonneg hr0 hr1 ℓ j)).trans ?_
        refine (C.abs_lossWeight_sub_le hr0 hr1 (by omega) (hmom i j)).trans ?_
        have hmax : max (C.moment i (L + 1)) (C.moment j (L + 1)) ≤ M := max_le (hM i) (hM j)
        have h1r : 0 ≤ 1 - r := sub_nonneg.mpr hr1
        have hfac : 0 ≤ ((L + 1).factorial : ℝ) := Nat.cast_nonneg _
        calc _ ≤ (1 - r) ^ (L + 1) * ((L + 1).choose ℓ : ℝ) * M / ((L + 1).factorial : ℝ) := by
              refine div_le_div_of_nonneg_right ?_ hfac
              exact mul_le_mul_of_nonneg_left hmax (by positivity)
          _ = _ := by ring
      calc _ ≤ ∑ _i : Fin q, ∑ _j : Fin q,
              ((L + 1).choose ℓ : ℝ) * ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) :=
            Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hterm i j
        _ = (q : ℝ) ^ 2 * (((L + 1).choose ℓ : ℝ) *
              ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))) := by
            simp [sq]; ring
    calc _ ≤ ∑ ℓ : Fin (L + 1),
            (q : ℝ) ^ 2 * (((L + 1).choose ℓ : ℝ) *
              ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))) :=
          Finset.sum_le_sum fun ℓ _ => hstep ℓ
      _ = (q : ℝ) ^ 2 * (∑ ℓ ∈ range (L + 1), ((L + 1).choose ℓ : ℝ)) *
            ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) := by
          rw [← Finset.mul_sum, ← Finset.sum_mul,
            Fin.sum_univ_eq_sum_range (fun ℓ => ((L + 1).choose ℓ : ℝ)), mul_assoc]
      _ = _ := by rw [hch]
  -- Assemble the lower bound on q² · F_e
  rw [le_div_iff₀ hq2pos]
  refine le_trans ?_ hdiag
  simp only [htr, Complex.normSq_ofReal, ← sq, hsq_id, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have h1 :
      (q : ℝ) ^ 2 * (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) ≤
        (q : ℝ) * ∑ ℓ : Fin (L + 1), ∑ i : Fin q, C.lossWeight r ℓ i := by
    rw [Finset.sum_comm]
    have hs :
        (q : ℝ) * (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) ≤
          ∑ i : Fin q, ∑ ℓ : Fin (L + 1), C.lossWeight r ℓ i := by
      calc (q : ℝ) * (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))
          = ∑ _i : Fin q, (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) := by
              simp [Fintype.card_fin]; ring
        _ ≤ _ := Finset.sum_le_sum fun i _ => hsum_head i
    calc (q : ℝ) ^ 2 * (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))
        = (q : ℝ) * ((q : ℝ) * (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hs hqpos.le
  have h2pow : (2 : ℝ) ^ (L + 1) = 2 * (2 : ℝ) ^ L := by rw [pow_succ']
  have hlhs :
      (1 - (1 - r) ^ (L + 1) * ((2 : ℝ) ^ L + 1 / 2) * (M / ((L + 1).factorial : ℝ))) *
          (q : ℝ) ^ 2 =
        (q : ℝ) ^ 2 * (1 - (1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ))) -
          (1 / 2 : ℝ) * ((q : ℝ) ^ 2 * ((2 : ℝ) ^ (L + 1) - 1) *
            ((1 - r) ^ (L + 1) * (M / ((L + 1).factorial : ℝ)))) := by
    rw [h2pow]; ring
  rw [hlhs]
  linarith

/-- **Continuous-time `O((κ δt)^(L + 1))` recovery for any moment-matched spaced code**
(Michael et al., §III, eq. (25)): for every `x = κ δt ≥ 0`, using `1 - exp (-x) ≤ x`. -/
theorem exists_lossRecovery_exp [NeZero q] {L : ℕ} (hLS : L ≤ S) (hLD : L < D)
    (hmom : ∀ i j : Fin q, ∀ k ≤ L, C.moment i k = C.moment j k)
    {M : ℝ} (hM : ∀ i : Fin q, C.moment i (L + 1) ≤ M) {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : KrausFamily (Fin D) (Fin q), R.IsTP ∧
      1 - x ^ (L + 1) * ((2 : ℝ) ^ L + 1 / 2) * (M / ((L + 1).factorial : ℝ)) ≤
        Capacity.entFidelity (R.map ∘ₗ (C.lossChannel (Real.exp (-x))).map) := by
  have hr0 : 0 ≤ Real.exp (-x) := (Real.exp_pos _).le
  have hr1 : Real.exp (-x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have h1r : 1 - Real.exp (-x) ≤ x := by linarith [Real.add_one_le_exp (-x)]
  have h1r0 : 0 ≤ 1 - Real.exp (-x) := sub_nonneg.mpr hr1
  have hM0 : 0 ≤ M := by
    have h0 : 0 ≤ C.moment 0 (L + 1) :=
      Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
    exact h0.trans (hM 0)
  refine ⟨C.lossRecovery (Real.exp (-x)) L, C.lossRecovery_isTP hr0 hr1 hLS, ?_⟩
  have hfid := C.entFidelity_lossRecovery_ge hr0 hr1 hLS hLD hmom hM
  have hpow : (1 - Real.exp (-x)) ^ (L + 1) ≤ x ^ (L + 1) :=
    pow_le_pow_left₀ h1r0 h1r (L + 1)
  have hcoeff : 0 ≤ ((2 : ℝ) ^ L + 1 / 2) * (M / ((L + 1).factorial : ℝ)) := by positivity
  nlinarith

/-- **Eq. (22a) holds exactly when `B_ℓ† B_ℓ` has degree at most `L` in `n̂`**
(`docs/paper-gaps/binomial16_corrections.tex`, §2, item 1): for any polynomial `P(n̂)` of degree
at most `k` with `ℓ + 2 k ≤ L`, if all codewords have matching power moments up to `L`, then
`⟨W_i| (P(n̂) a^ℓ)† (P(n̂) a^ℓ) |W_j⟩` is diagonal and codeword-independent. -/
theorem eq22a_poly_exact {L ℓ k : ℕ} (hℓ : ℓ ≤ S) (hdeg : ℓ + 2 * k ≤ L)
    (hpow : ∀ i j : Fin q, ∀ m ≤ L, C.powMoment i m = C.powMoment j m)
    (c : Fin (k + 1) → ℝ) :
    ∃ β : ℝ, ∀ i j : Fin q,
      let B : Matrix (Fin D) (Fin D) ℂ :=
        (∑ d : Fin (k + 1), (c d : ℂ) • numOp D ^ (d : ℕ)) * lossOp D ℓ
      star (B *ᵥ C.word i) ⬝ᵥ (B *ᵥ C.word j) = if i = j then (β : ℂ) else 0 := by
  by_cases hq : q = 0
  · subst hq; exact ⟨0, fun i => Fin.elim0 i⟩
  have : NeZero q := ⟨hq⟩
  have hwm : ∀ i j : Fin q, ∀ K ≤ 2 * k, C.wmoment i ℓ K = C.wmoment j ℓ K := by
    intro i j K hK
    have hcorr := C.corrects_loss_dephasing_of_powMoment (L := ℓ) (M := k) hℓ
      (fun m hm u v => hpow u v m (by omega))
    exact (C.corrects_loss_dephasing_iff hℓ).mp hcorr ℓ le_rfl K hK i j
  refine ⟨∑ d₁ : Fin (k + 1), ∑ d₂ : Fin (k + 1),
    c d₁ * c d₂ * C.wmoment 0 ℓ ((d₁ : ℕ) + (d₂ : ℕ)), fun i j => ?_⟩
  dsimp only
  have hmulVec : ∀ u : Fin q,
      ((∑ d : Fin (k + 1), (c d : ℂ) • numOp D ^ (d : ℕ)) * lossOp D ℓ) *ᵥ C.word u =
        ∑ d : Fin (k + 1), (c d : ℂ) • (lossDephOp D ℓ d *ᵥ C.word u) := by
    intro u
    rw [Finset.sum_mul, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun d _ => by
      rw [Matrix.smul_mul, Matrix.smul_mulVec, lossDephOp]
  rw [hmulVec i, hmulVec j, star_sum, sum_dotProduct]
  have hinner :
      ∑ d₁ : Fin (k + 1),
        star ((c d₁ : ℂ) • (lossDephOp D ℓ d₁ *ᵥ C.word i)) ⬝ᵥ
          ∑ d₂ : Fin (k + 1), (c d₂ : ℂ) • (lossDephOp D ℓ d₂ *ᵥ C.word j) =
      ∑ d₁ : Fin (k + 1), ∑ d₂ : Fin (k + 1),
        ((c d₁ * c d₂ : ℝ) : ℂ) *
          (star (lossDephOp D ℓ d₁ *ᵥ C.word i) ⬝ᵥ (lossDephOp D ℓ d₂ *ᵥ C.word j)) := by
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [dotProduct_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
    ring
  rw [hinner]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [C.star_lossDephOp_dotProduct hℓ hℓ, ite_eq_left ⟨rfl, rfl⟩,
      hwm i 0 ((d₁ : ℕ) + (d₂ : ℕ)) (by omega)]
    push_cast; ring
  · rw [ite_eq_right hij]
    refine Finset.sum_eq_zero fun d₁ _ => Finset.sum_eq_zero fun d₂ _ => ?_
    rw [C.star_lossDephOp_dotProduct hℓ hℓ, ite_eq_right (fun h => hij h.2), mul_zero]

end SpacedCode

/-! ### Qubit and qudit binomial code instances (Michael et al., §III, eq. (25)) -/

namespace Binomial

/-- **Approximate photon-loss recovery for every qubit binomial code** (Michael et al.,
arXiv:1602.00008v3, §III, eq. (25)): whenever `L ≤ N` and `L ≤ S`, there is an explicit CPTP
recovery channel `R` whose entanglement infidelity under the continuous-time photon-loss channel
with parameter `x = κ δt ≥ 0` is at most
`x^(L + 1) (2^L + 1/2) (max_i moment_i(L + 1) / (L + 1)!)`. -/
theorem exists_lossRecovery_exp (N S L : ℕ) (hLN : L ≤ N) (hLS : L ≤ S)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : KrausFamily (Fin (dim N S)) (Fin 2), R.IsTP ∧
      1 - x ^ (L + 1) * ((2 : ℝ) ^ L + 1 / 2) *
          (max ((spacedCode N S).moment 0 (L + 1)) ((spacedCode N S).moment 1 (L + 1)) /
            ((L + 1).factorial : ℝ)) ≤
        Capacity.entFidelity
          (R.map ∘ₗ ((spacedCode N S).lossChannel (Real.exp (-x))).map) := by
  have hLD : L < dim N S := by
    have : L + 1 ≤ (N + 1) * (S + 1) := by nlinarith
    change L < (N + 1) * (S + 1) + 1
    omega
  refine (spacedCode N S).exists_lossRecovery_exp hLS hLD ?_ ?_ hx
  · intro i j k hk
    fin_cases i <;> fin_cases j
    · rfl
    · exact spacedCode_moment_eq N S k (by omega) (by omega)
    · exact (spacedCode_moment_eq N S k (by omega) (by omega)).symm
    · rfl
  · intro i
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _

/-! ### Audit of the kitten code (eqs. (16)–(18) and eq. (22a) at `ℓ = 0`) -/

/-- The truncated no-jump operator `B_0(x) = 1 - (x/2) n̂` of Michael et al., eq. (20), for
`L = 1` on the kitten code (`N = S = 1`, `dim = 5`). -/
noncomputable def kittenNoJumpOp (x : ℝ) : Matrix (Fin (dim 1 1)) (Fin (dim 1 1)) ℂ :=
  1 - ((x / 2 : ℝ) : ℂ) • numOp (dim 1 1)

private theorem kitten_word_zero_apply (m : Fin (dim 1 1)) :
    word 1 1 0 m = if m.val = 0 ∨ m.val = 4 then ((Real.sqrt (1 / 2) : ℝ) : ℂ) else 0 := by
  fin_cases m <;> norm_num [word, amp, dim]

private theorem kitten_word_one_apply (m : Fin (dim 1 1)) :
    word 1 1 1 m = if m.val = 2 then 1 else 0 := by
  fin_cases m <;> norm_num [word, amp, dim]

/-- **`⟨W_0| B_0(x)† B_0(x) |W_0⟩ = 1 - 2x + 2x²`** for the kitten code (2) with `L = 1`
(`docs/paper-gaps/binomial16_corrections.tex`, §2, item 1). -/
theorem kitten_B0_word_zero (x : ℝ) :
    star (kittenNoJumpOp x *ᵥ word 1 1 0) ⬝ᵥ (kittenNoJumpOp x *ᵥ word 1 1 0) =
      ((1 - 2 * x + 2 * x ^ 2 : ℝ) : ℂ) := by
  have hmul : ∀ m : Fin (dim 1 1),
      (kittenNoJumpOp x *ᵥ word 1 1 0) m =
        ((1 - (x / 2) * (m : ℕ) : ℝ) : ℂ) * word 1 1 0 m := by
    intro m
    simp [kittenNoJumpOp, Matrix.sub_mulVec, Matrix.smul_mulVec, numOp,
      Matrix.mulVec_diagonal, sub_mul, mul_assoc]
  rw [dotProduct]
  change ∑ m : Fin 5,
      star (kittenNoJumpOp x *ᵥ word 1 1 0) m * (kittenNoJumpOp x *ᵥ word 1 1 0) m = _
  simp only [Pi.star_apply, hmul, Fin.sum_univ_five, kitten_word_zero_apply]
  norm_num [Complex.star_def, Complex.conj_ofReal]
  have hsq' : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast h2
    have hne : (Real.sqrt 2 : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]
    rw [sq, h2c]
  linear_combination (1 + (1 - 2 * (x : ℂ)) ^ 2) * hsq'

/-- **`⟨W_1| B_0(x)† B_0(x) |W_1⟩ = 1 - 2x + x²`** for the kitten code (2) with `L = 1`
(`docs/paper-gaps/binomial16_corrections.tex`, §2, item 1). -/
theorem kitten_B0_word_one (x : ℝ) :
    star (kittenNoJumpOp x *ᵥ word 1 1 1) ⬝ᵥ (kittenNoJumpOp x *ᵥ word 1 1 1) =
      ((1 - 2 * x + x ^ 2 : ℝ) : ℂ) := by
  have hmul : ∀ m : Fin (dim 1 1),
      (kittenNoJumpOp x *ᵥ word 1 1 1) m =
        ((1 - (x / 2) * (m : ℕ) : ℝ) : ℂ) * word 1 1 1 m := by
    intro m
    simp [kittenNoJumpOp, Matrix.sub_mulVec, Matrix.smul_mulVec, numOp,
      Matrix.mulVec_diagonal, sub_mul, mul_assoc]
  rw [dotProduct]
  change ∑ m : Fin 5,
      star (kittenNoJumpOp x *ᵥ word 1 1 1) m * (kittenNoJumpOp x *ᵥ word 1 1 1) m = _
  simp only [Pi.star_apply, hmul, Fin.sum_univ_five, kitten_word_one_apply]
  norm_num [Complex.star_def, Complex.conj_ofReal]
  ring

/-- **Refutation of exact eq. (22a) at `ℓ = 0`**
(`docs/paper-gaps/binomial16_corrections.tex`, §2, item 1): for every `x ≠ 0`,
`⟨W_0| B_0(x)† B_0(x) |W_0⟩ ≠ ⟨W_1| B_0(x)† B_0(x) |W_1⟩` on the kitten code (2), differing by
`x²`. -/
theorem kitten_eq22a_ne_at_zero {x : ℝ} (hx : x ≠ 0) :
    star (kittenNoJumpOp x *ᵥ word 1 1 0) ⬝ᵥ (kittenNoJumpOp x *ᵥ word 1 1 0) ≠
      star (kittenNoJumpOp x *ᵥ word 1 1 1) ⬝ᵥ (kittenNoJumpOp x *ᵥ word 1 1 1) := by
  rw [kitten_B0_word_zero, kitten_B0_word_one]
  intro h
  have hr : 1 - 2 * x + 2 * x ^ 2 = 1 - 2 * x + x ^ 2 := Complex.ofReal_injective h
  have : x ^ 2 = 0 := by linarith
  exact hx (sq_eq_zero_iff.mp this)

/-- The orthogonal companion `|E_0^⊥⟩ = (|0⟩ - |4⟩) / √2` in `span{|0⟩, |4⟩}`
(Michael et al., §III, eq. (16)). -/
noncomputable def kittenOrth : Fin (dim 1 1) → ℂ := fun m =>
  if m.val = 0 then ((Real.sqrt (1 / 2) : ℝ) : ℂ)
  else if m.val = 4 then -((Real.sqrt (1 / 2) : ℝ) : ℂ)
  else 0

/-- **Exact no-jump evolution of the kitten code (eq. (16))**:
`E_0 |W_0⟩ = e^(-x) cosh(x) |W_0⟩ + e^(-x) sinh(x) |E_0^⊥⟩` and `E_0 |W_1⟩ = e^(-x) |W_1⟩`. -/
theorem kitten_noJump_exact (x : ℝ) :
    lossKraus (dim 1 1) (Real.exp (-x)) 0 *ᵥ word 1 1 0 =
        ((Real.exp (-x) * Real.cosh x : ℝ) : ℂ) • word 1 1 0 +
          ((Real.exp (-x) * Real.sinh x : ℝ) : ℂ) • kittenOrth ∧
      lossKraus (dim 1 1) (Real.exp (-x)) 0 *ᵥ word 1 1 1 =
        ((Real.exp (-x) : ℝ) : ℂ) • word 1 1 1 := by
  have hE0 : lossKraus (dim 1 1) (Real.exp (-x)) 0 =
      diagonal fun m : Fin (dim 1 1) => ((Real.exp (-x * (m : ℕ) / 2) : ℝ) : ℂ) := by
    rw [lossKraus, pow_zero, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, Real.sqrt_one,
      Complex.ofReal_one, one_smul, Matrix.mul_one, noJump_exp]
  rw [hE0]
  constructor
  · ext m
    simp only [Matrix.mulVec_diagonal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      kitten_word_zero_apply, kittenOrth]
    fin_cases m
    · have hexp : Real.exp (-x) * Real.exp x = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hch : Real.exp (-x) * Real.cosh x + Real.exp (-x) * Real.sinh x = 1 := by
        rw [Real.cosh_eq, Real.sinh_eq]; linarith
      simp only [Nat.cast_zero, mul_zero, zero_div, Real.exp_zero,
        Complex.ofReal_one, one_mul, ↓reduceIte, true_or]
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; linear_combination -Real.sqrt (1 / 2) * hch
    · simp
    · simp
    · simp
    · have hch : Real.exp (-x) * Real.cosh x - Real.exp (-x) * Real.sinh x =
          Real.exp (-x * 4 / 2) := by
        rw [Real.cosh_eq, Real.sinh_eq, show -x * 4 / 2 = -x + -x by ring, Real.exp_add]
        ring
      change ((Real.exp (-x * (4 : ℕ) / 2) : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) =
        ((Real.exp (-x) * Real.cosh x : ℝ) : ℂ) * ((Real.sqrt (1 / 2) : ℝ) : ℂ) +
          ((Real.exp (-x) * Real.sinh x : ℝ) : ℂ) * -((Real.sqrt (1 / 2) : ℝ) : ℂ)
      rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_neg,
        ← Complex.ofReal_mul, ← Complex.ofReal_add]
      congr 1; push_cast; linear_combination -Real.sqrt (1 / 2) * hch
  · ext m
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, kitten_word_one_apply]
    fin_cases m
    · simp
    · simp
    · change ((Real.exp (-x * (2 : ℕ) / 2) : ℝ) : ℂ) * 1 = ((Real.exp (-x) : ℝ) : ℂ) * 1
      rw [Nat.cast_ofNat, show -x * 2 / 2 = -x by ring]
    · simp
    · simp

/-- Unitary rotation `U_0(c, s)` in the `(|W_0⟩, |E_0^⊥⟩)` plane (Michael et al., eq. (17)):
maps `|W_0⟩ ↦ c |W_0⟩ - s |E_0^⊥⟩` and `|E_0^⊥⟩ ↦ s |W_0⟩ + c |E_0^⊥⟩` while fixing `|1⟩, |2⟩, |3⟩`.
In the Fock basis `(|0⟩, |4⟩)` this is `c (|0⟩⟨0| + |4⟩⟨4|) + s (|4⟩⟨0| - |0⟩⟨4|)`. -/
noncomputable def kittenNoJumpUnitary (c s : ℝ) : Matrix (Fin (dim 1 1)) (Fin (dim 1 1)) ℂ :=
  fun m n =>
    if m.val = 0 ∧ n.val = 0 then (c : ℂ)
    else if m.val = 0 ∧ n.val = 4 then (-s : ℂ)
    else if m.val = 4 ∧ n.val = 0 then (s : ℂ)
    else if m.val = 4 ∧ n.val = 4 then (c : ℂ)
    else if m = n then 1
    else 0

/-- `kittenNoJumpUnitary c s` is unitary whenever `c² + s² = 1` (Michael et al., eq. (17)). -/
theorem kittenNoJumpUnitary_unitary {c s : ℝ} (hcs : c ^ 2 + s ^ 2 = 1) :
    (kittenNoJumpUnitary c s)ᴴ * kittenNoJumpUnitary c s = 1 ∧
      kittenNoJumpUnitary c s * (kittenNoJumpUnitary c s)ᴴ = 1 := by
  have h1 : (c : ℂ) * (c : ℂ) + (s : ℂ) * (s : ℂ) = 1 := by
    have : (c : ℂ) ^ 2 + (s : ℂ) ^ 2 = 1 := by exact_mod_cast hcs
    linear_combination this
  have h2 : (s : ℂ) * (s : ℂ) + (c : ℂ) * (c : ℂ) = 1 := by linear_combination h1
  constructor <;>
  · ext i j
    rw [Matrix.mul_apply]
    change ∑ k : Fin 5, _ = _
    fin_cases i <;> fin_cases j <;>
      simp [dim, Fin.sum_univ_five, kittenNoJumpUnitary, conjTranspose_apply,
        h1, h2, mul_comm (s : ℂ) (c : ℂ)]

/-- Action of `kittenNoJumpUnitary c s` on the exact no-jump states `E_0 |W_0⟩` and `E_0 |W_1⟩`
(Michael et al., eqs. (16)–(18)): fixes `E_0 |W_1⟩ = e^(-x) |W_1⟩` and maps `E_0 |W_0⟩` to
`e^(-x) (c cosh x + s sinh x) |W_0⟩ + e^(-x) (c sinh x - s cosh x) |E_0^⊥⟩`. -/
theorem kittenNoJumpUnitary_mulVec_noJump (c s x : ℝ) :
    kittenNoJumpUnitary c s *ᵥ (lossKraus (dim 1 1) (Real.exp (-x)) 0 *ᵥ word 1 1 0) =
        ((Real.exp (-x) * (c * Real.cosh x + s * Real.sinh x) : ℝ) : ℂ) • word 1 1 0 +
          ((Real.exp (-x) * (c * Real.sinh x - s * Real.cosh x) : ℝ) : ℂ) • kittenOrth ∧
      kittenNoJumpUnitary c s *ᵥ (lossKraus (dim 1 1) (Real.exp (-x)) 0 *ᵥ word 1 1 1) =
        ((Real.exp (-x) : ℝ) : ℂ) • word 1 1 1 := by
  obtain ⟨h0, h1⟩ := kitten_noJump_exact x
  rw [h0, h1]
  have hU0 : kittenNoJumpUnitary c s *ᵥ word 1 1 0 =
      (c : ℂ) • word 1 1 0 - (s : ℂ) • kittenOrth := by
    ext m
    rw [Matrix.mulVec, dotProduct]
    change ∑ k : Fin 5, _ = _
    fin_cases m <;>
      simp [dim, Fin.sum_univ_five, kittenNoJumpUnitary, kitten_word_zero_apply, kittenOrth] <;>
      ring
  have hUorth : kittenNoJumpUnitary c s *ᵥ kittenOrth =
      (s : ℂ) • word 1 1 0 + (c : ℂ) • kittenOrth := by
    ext m
    rw [Matrix.mulVec, dotProduct]
    change ∑ k : Fin 5, _ = _
    fin_cases m <;>
      simp [dim, Fin.sum_univ_five, kittenNoJumpUnitary, kitten_word_zero_apply, kittenOrth,
        mul_comm, add_comm]
  have hU1 : kittenNoJumpUnitary c s *ᵥ word 1 1 1 = word 1 1 1 := by
    ext m
    rw [Matrix.mulVec, dotProduct]
    change ∑ k : Fin 5, _ = _
    fin_cases m <;>
      simp [dim, Fin.sum_univ_five, kittenNoJumpUnitary, kitten_word_one_apply]
  constructor
  · rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hU0, hUorth]
    ext m
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    push_cast; ring
  · rw [Matrix.mulVec_smul, hU1]

/-- **Exact unitary restoration of the kitten code no-jump state (eq. (17))**: choosing
`c = cosh x / √(cosh (2 x))`, `s = sinh x / √(cosh (2 x))` yields a unitary `U_0` eliminating the
`|E_0^⊥⟩` component identically (`U_0 E_0 |W_0⟩ = e^(-x) √(cosh (2 x)) |W_0⟩`,
`U_0 E_0 |W_1⟩ = e^(-x) |W_1⟩`). -/
theorem kitten_noJump_exact_unitary_recovery (x : ℝ) :
    let d := Real.sqrt (Real.cosh (2 * x))
    let U := kittenNoJumpUnitary (Real.cosh x / d) (Real.sinh x / d)
    Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      U *ᵥ (lossKraus (dim 1 1) (Real.exp (-x)) 0 *ᵥ word 1 1 0) =
        ((Real.exp (-x) * d : ℝ) : ℂ) • word 1 1 0 ∧
      U *ᵥ (lossKraus (dim 1 1) (Real.exp (-x)) 0 *ᵥ word 1 1 1) =
        ((Real.exp (-x) : ℝ) : ℂ) • word 1 1 1 := by
  have hcosh2 : Real.cosh x ^ 2 + Real.sinh x ^ 2 = Real.cosh (2 * x) := by
    rw [Real.cosh_eq, Real.sinh_eq, Real.cosh_eq,
      show 2 * x = x + x by ring, show -(x + x) = -x + -x by ring, Real.exp_add, Real.exp_add]
    ring
  have hpos : 0 < Real.cosh (2 * x) := Real.cosh_pos _
  have hdpos : 0 < Real.sqrt (Real.cosh (2 * x)) := Real.sqrt_pos.mpr hpos
  have hdsq : Real.sqrt (Real.cosh (2 * x)) ^ 2 = Real.cosh (2 * x) := Real.sq_sqrt hpos.le
  have hcs : (Real.cosh x / Real.sqrt (Real.cosh (2 * x))) ^ 2 +
      (Real.sinh x / Real.sqrt (Real.cosh (2 * x))) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hcosh2, hdsq, div_self hpos.ne']
  obtain ⟨hU1, hU2⟩ := kittenNoJumpUnitary_unitary hcs
  obtain ⟨hm0, hm1⟩ := kittenNoJumpUnitary_mulVec_noJump
    (Real.cosh x / Real.sqrt (Real.cosh (2 * x)))
    (Real.sinh x / Real.sqrt (Real.cosh (2 * x))) x
  refine ⟨hU1, hU2, ?_, hm1⟩
  rw [hm0]
  have hzero : Real.cosh x / Real.sqrt (Real.cosh (2 * x)) * Real.sinh x -
      Real.sinh x / Real.sqrt (Real.cosh (2 * x)) * Real.cosh x = 0 := by ring
  have hmain : Real.cosh x / Real.sqrt (Real.cosh (2 * x)) * Real.cosh x +
      Real.sinh x / Real.sqrt (Real.cosh (2 * x)) * Real.sinh x =
      Real.sqrt (Real.cosh (2 * x)) := by
    have : Real.cosh x / Real.sqrt (Real.cosh (2 * x)) * Real.cosh x +
        Real.sinh x / Real.sqrt (Real.cosh (2 * x)) * Real.sinh x =
        (Real.cosh x ^ 2 + Real.sinh x ^ 2) / Real.sqrt (Real.cosh (2 * x)) := by ring
    rw [this, hcosh2]
    exact (div_eq_iff hdpos.ne').mpr (Real.mul_self_sqrt hpos.le).symm
  rw [hzero, hmain, mul_zero, Complex.ofReal_zero, zero_smul, add_zero]

/-! ### Exponential growth of the uncorrectable loss factor (eq. (26)) -/

/-- Elementary upper bound on `m!`: `m! · exp m ≤ exp 1 · m · m^m` for every `m ≥ 1`. -/
private theorem factorial_mul_exp_le {m : ℕ} (hm : 1 ≤ m) :
    (m.factorial : ℝ) * Real.exp m ≤ Real.exp 1 * m * (m : ℝ) ^ m := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hmpos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
    have hm1pos : (0 : ℝ) < (m + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
    -- Step inequality: `exp 1 ≤ ((m + 1) / m)^(m + 1)`, from `1 - 1/(m + 1) ≤ exp (-1/(m + 1))`.
    have hexp_step : Real.exp 1 ≤ (((m + 1 : ℕ) : ℝ) / m) ^ (m + 1) := by
      have h1 : (m : ℝ) / ((m + 1 : ℕ) : ℝ) ≤ Real.exp (-(1 / ((m + 1 : ℕ) : ℝ))) := by
        have h := Real.add_one_le_exp (-(1 / ((m + 1 : ℕ) : ℝ)))
        have heq : -(1 / ((m + 1 : ℕ) : ℝ)) + 1 = (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        linarith
      have h2 : Real.exp (1 / ((m + 1 : ℕ) : ℝ)) ≤ ((m + 1 : ℕ) : ℝ) / m := by
        rw [Real.exp_neg] at h1
        have hpos_frac : 0 < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := div_pos hmpos hm1pos
        have hinv := inv_anti₀ hpos_frac h1
        rw [inv_inv, inv_div] at hinv
        exact hinv
      have hpow := pow_le_pow_left₀ (Real.exp_pos _).le h2 (m + 1)
      rw [← Real.exp_natCast_mul] at hpow
      have hmul : ((m + 1 : ℕ) : ℝ) * (1 / ((m + 1 : ℕ) : ℝ)) = 1 := by
        field_simp
      rw [hmul] at hpow
      exact hpow
    have hkey : Real.exp 1 * m * (m : ℝ) ^ m ≤ ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by
      have hpow_pos : (0 : ℝ) < (m : ℝ) ^ (m + 1) := pow_pos hmpos _
      rw [div_pow] at hexp_step
      have h3 := mul_le_mul_of_nonneg_right hexp_step hpow_pos.le
      rw [div_mul_cancel₀ _ hpow_pos.ne'] at h3
      have h4 : Real.exp 1 * m * (m : ℝ) ^ m = Real.exp 1 * (m : ℝ) ^ (m + 1) := by
        rw [pow_succ']; ring
      linarith
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hexp : Real.exp ((m + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp m := by
      rw [Nat.cast_add, Nat.cast_one, add_comm, Real.exp_add]
    calc ((m + 1).factorial : ℝ) * Real.exp ((m + 1 : ℕ) : ℝ)
        = ((m + 1 : ℕ) : ℝ) * Real.exp 1 * ((m.factorial : ℝ) * Real.exp m) := by
            rw [hfac, hexp]; ring
      _ ≤ ((m + 1 : ℕ) : ℝ) * Real.exp 1 * (Real.exp 1 * m * (m : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_left ih (by positivity)
      _ ≤ ((m + 1 : ℕ) : ℝ) * Real.exp 1 * ((m + 1 : ℕ) : ℝ) ^ (m + 1) :=
            mul_le_mul_of_nonneg_left hkey (by positivity)
      _ = Real.exp 1 * ((m + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ) ^ (m + 1) := by ring

/-- The average uncorrectable `(L + 1)`-loss coefficient
`((moment_0(L + 1) + moment_1(L + 1)) / 2) / (L + 1)!` for the symmetric binomial code
`S = N = L` (Michael et al., eq. (26)). -/
noncomputable def lossTailCoeff (L : ℕ) : ℝ :=
  ((spacedCode L L).moment 0 (L + 1) + (spacedCode L L).moment 1 (L + 1)) /
    (2 * ((L + 1).factorial : ℝ))

/-- Exact value of the `(L + 1)`-loss coefficient at `L = 2`: `147 / 8 = (147 / 64) · 2^3`
(`≈ 2.297 · 2^3`, `docs/paper-gaps/binomial16_corrections.tex`, §3, item 9). -/
theorem lossTailCoeff_two : lossTailCoeff 2 = 147 / 64 * (2 : ℝ) ^ 3 := by
  have hsum : (spacedCode 2 2).moment 0 3 + (spacedCode 2 2).moment 1 3 = 147 / 4 * 6 := by
    have hsplit : ∀ i : Fin 2,
        (spacedCode 2 2).moment i 3 =
          ∑ p ∈ range 4, if p % 2 = (i : ℕ) then
            ((p * 3).descFactorial 3 : ℝ) * ((3 : ℕ).choose p : ℝ) / 2 ^ 2 else 0 := by
      intro i
      unfold SpacedCode.moment
      have hext : ∀ n ∈ range (dim 2 2),
          (n.descFactorial 3 : ℝ) * Complex.normSq ((spacedCode 2 2).ext i n) =
            if 3 ∣ n ∧ n / 3 ≤ 3 then
              (if (n / 3) % 2 = (i : ℕ) then
                (((n / 3) * 3).descFactorial 3 : ℝ) * ((3 : ℕ).choose (n / 3) : ℝ) / 2 ^ 2 else 0)
            else 0 := by
        intro n hn
        have hlt : n < dim 2 2 := Finset.mem_range.mp hn
        simp only [SpacedCode.ext, hlt, dite_true, spacedCode, word, Complex.normSq_ofReal, amp]
        by_cases h1 : 3 ∣ n ∧ n / 3 ≤ 3
        · rw [ite_eq_left h1]
          by_cases h2 : (n / 3) % 2 = (i : ℕ)
          · rw [ite_eq_left ⟨h1.1, h1.2, h2⟩, ite_eq_left h2,
              Real.mul_self_sqrt (by positivity), Nat.div_mul_cancel h1.1]
            ring
          · rw [ite_eq_right (fun h => h2 h.2.2), ite_eq_right h2, mul_zero, mul_zero]
        · rw [ite_eq_right (fun h => h1 ⟨h.1, h.2.1⟩), ite_eq_right h1, mul_zero, mul_zero]
      rw [Finset.sum_congr rfl hext]
      exact sum_range_dvd 2 2 (fun p => if p % 2 = (i : ℕ) then
        ((p * 3).descFactorial 3 : ℝ) * ((3 : ℕ).choose p : ℝ) / 2 ^ 2 else 0)
    rw [hsplit 0, hsplit 1]
    norm_num [Finset.sum_range_succ, Nat.descFactorial_succ, Nat.choose]
  unfold lossTailCoeff
  rw [hsum]
  norm_num [Nat.factorial]

/-- **Eq. (26) exponential growth beyond `L^(L + 1)`**
(`docs/paper-gaps/binomial16_corrections.tex`, §3, item 9): for every `L ≥ 1`, the average
`(L + 1)`-loss coefficient `lossTailCoeff L` satisfies
`lossTailCoeff L ≥ (e / 2)^(L + 1) / (2 e (L + 1)) · L^(L + 1)`.
Since `e / 2 > 1.35 > 1`, the ratio `lossTailCoeff L / L^(L + 1)` grows exponentially in `L`. -/
theorem lossTailCoeff_ge_exp {L : ℕ} (hL : 1 ≤ L) :
    (Real.exp 1 / 2) ^ (L + 1) / (2 * Real.exp 1 * (L + 1 : ℕ)) * (L : ℝ) ^ (L + 1) ≤
      lossTailCoeff L := by
  -- Both codewords contribute nonnegative terms; keep only the top Fock state `n = (L + 1)²`.
  set m : ℕ := L + 1
  have hm : 1 ≤ m := by omega
  have htop_le :
      ((m ^ 2).descFactorial m : ℝ) / (2 : ℝ) ^ m ≤
        (spacedCode L L).moment 0 m + (spacedCode L L).moment 1 m := by
    have hlt : m ^ 2 < dim L L := by
      change (L + 1) ^ 2 < (L + 1) * (L + 1) + 1
      rw [sq]; omega
    let idx : Fin 2 := ⟨m % 2, Nat.mod_lt m (by norm_num)⟩
    have hnn : ∀ i : Fin 2, 0 ≤ (spacedCode L L).moment i m := fun i =>
      Finset.sum_nonneg fun n _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)
    have hmem : m ^ 2 ∈ range (dim L L) := Finset.mem_range.mpr hlt
    have hsingle :
        ((m ^ 2).descFactorial m : ℝ) * Complex.normSq ((spacedCode L L).ext idx (m ^ 2)) ≤
          (spacedCode L L).moment idx m :=
      Finset.single_le_sum (f := fun n => (n.descFactorial m : ℝ) *
        Complex.normSq ((spacedCode L L).ext idx n))
        (fun n _ => mul_nonneg (Nat.cast_nonneg _) (Complex.normSq_nonneg _)) hmem
    have hnorm : Complex.normSq ((spacedCode L L).ext idx (m ^ 2)) = (1 : ℝ) / (2 : ℝ) ^ L := by
      simp only [SpacedCode.ext, hlt, dite_true, spacedCode, word, Complex.normSq_ofReal, amp]
      have hdvd : m ∣ m ^ 2 := ⟨m, sq m⟩
      have hdiv : m ^ 2 / m = m := by
        rw [sq, Nat.mul_div_cancel _ (by omega : 0 < m)]
      have hcond : m ∣ m ^ 2 ∧ m ^ 2 / m ≤ m ∧ (m ^ 2 / m) % 2 = (idx : ℕ) :=
        ⟨hdvd, by rw [hdiv], by rw [hdiv]⟩
      rw [ite_eq_left hcond, Real.mul_self_sqrt (by positivity), hdiv, Nat.choose_self,
        Nat.cast_one]
    have hstep : ((m ^ 2).descFactorial m : ℝ) / (2 : ℝ) ^ m ≤
        ((m ^ 2).descFactorial m : ℝ) * ((1 : ℝ) / (2 : ℝ) ^ L) := by
      have hpow : (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ L := by rw [pow_succ']
      rw [hpow, mul_one_div]
      have hnn_d : 0 ≤ ((m ^ 2).descFactorial m : ℝ) := Nat.cast_nonneg _
      have h2L : (0 : ℝ) < (2 : ℝ) ^ L := by positivity
      have : ((m ^ 2).descFactorial m : ℝ) / (2 * (2 : ℝ) ^ L) =
          (1 / 2) * (((m ^ 2).descFactorial m : ℝ) / (2 : ℝ) ^ L) := by ring
      rw [this]
      nlinarith [div_nonneg hnn_d h2L.le]
    have hidx_le : (spacedCode L L).moment idx m ≤
        (spacedCode L L).moment 0 m + (spacedCode L L).moment 1 m := by
      have h01 : idx = 0 ∨ idx = 1 := by
        rcases idx with ⟨v, hv⟩
        interval_cases v
        · left; rfl
        · right; rfl
      rcases h01 with h | h
      · rw [h]; linarith [hnn 1]
      · rw [h]; linarith [hnn 0]
    rw [hnorm] at hsingle
    exact hstep.trans (hsingle.trans hidx_le)
  -- Lower bound `desc(m², m) ≥ (m · L)^m` since every factor `m² - j ≥ m² - m = m · L`.
  have hdesc_ge : (m * L) ^ m ≤ (m ^ 2).descFactorial m := by
    have haux : ∀ k ≤ m, (m * L) ^ k ≤ (m ^ 2).descFactorial k := by
      intro k hk
      induction k with
      | zero => simp
      | succ k ih =>
        rw [pow_succ', Nat.descFactorial_succ]
        have hfac : m * L ≤ m ^ 2 - k := by
          have : m * L + m = m ^ 2 := by
            change (L + 1) * L + (L + 1) = (L + 1) ^ 2; ring
          omega
        exact Nat.mul_le_mul hfac (ih (by omega))
    exact haux m le_rfl
  have hdesc_real : (m : ℝ) ^ m * (L : ℝ) ^ m ≤ ((m ^ 2).descFactorial m : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hdesc_ge
    simpa [Nat.cast_pow, Nat.cast_mul, mul_pow] using h
  -- Divide by `2 · m!` and apply `factorial_mul_exp_le`.
  have hfac_bound := factorial_mul_exp_le hm
  have hfac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hexp_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hratio : Real.exp m / (Real.exp 1 * m) ≤ (m : ℝ) ^ m / (m.factorial : ℝ) := by
    rw [div_le_div_iff₀ (mul_pos hexp_pos hm_pos) hfac_pos]
    linarith
  have hexp_pow : (Real.exp 1) ^ m = Real.exp m := by
    rw [← Real.exp_natCast_mul, mul_one]
  unfold lossTailCoeff
  calc (Real.exp 1 / 2) ^ m / (2 * Real.exp 1 * m) * (L : ℝ) ^ m
      = (Real.exp m / (Real.exp 1 * m)) * ((L : ℝ) ^ m / (2 * (2 : ℝ) ^ m)) := by
          rw [div_pow, hexp_pow]; ring
    _ ≤ ((m : ℝ) ^ m / (m.factorial : ℝ)) * ((L : ℝ) ^ m / (2 * (2 : ℝ) ^ m)) :=
          mul_le_mul_of_nonneg_right hratio (by positivity)
    _ = ((m : ℝ) ^ m * (L : ℝ) ^ m) / (2 : ℝ) ^ m / (2 * (m.factorial : ℝ)) := by ring
    _ ≤ ((m ^ 2).descFactorial m : ℝ) / (2 : ℝ) ^ m / (2 * (m.factorial : ℝ)) := by
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact div_le_div_of_nonneg_right hdesc_real h2m_pos.le
    _ ≤ ((spacedCode L L).moment 0 m + (spacedCode L L).moment 1 m) / (2 * (m.factorial : ℝ)) :=
          div_le_div_of_nonneg_right htop_le (by positivity)

end Binomial

namespace BinomialQudit

/-- **Approximate photon-loss recovery for every qudit binomial code** (extending Michael et al.,
arXiv:1602.00008v3, §III, eq. (25) to arbitrary local dimension `d ≥ 2`): whenever `L ≤ N` and
`L ≤ S`, there is an explicit CPTP recovery channel `R` achieving entanglement infidelity at most
`x^(L + 1) (2^L + 1/2) (M / (L + 1)!)` for every `x = κ δt ≥ 0`. -/
theorem exists_lossRecovery_exp {d : ℕ} (hd : 2 ≤ d) (N S L : ℕ) (hLN : L ≤ N) (hLS : L ≤ S)
    {M : ℝ} (hM : ∀ μ : Fin d, (spacedCode (by omega : 1 ≤ d) N S).moment μ (L + 1) ≤ M)
    {x : ℝ} (hx : 0 ≤ x) :
    ∃ R : KrausFamily (Fin (dim d N S)) (Fin d), R.IsTP ∧
      1 - x ^ (L + 1) * ((2 : ℝ) ^ L + 1 / 2) * (M / ((L + 1).factorial : ℝ)) ≤
        Capacity.entFidelity
          (R.map ∘ₗ ((spacedCode (by omega : 1 ≤ d) N S).lossChannel (Real.exp (-x))).map) := by
  have : NeZero d := ⟨by omega⟩
  have hLD : L < dim d N S := by
    unfold dim
    have hd1 : 1 ≤ d - 1 := by omega
    have h1 : (N + 1) * 1 ≤ (N + 1) * (d - 1) := Nat.mul_le_mul_left _ hd1
    have h2 : (N + 1) * (S + 1) ≤ (N + 1) * (d - 1) * (S + 1) := by
      simpa [mul_one] using Nat.mul_le_mul_right (S + 1) h1
    have h3 : L + 1 ≤ (N + 1) * (S + 1) := by nlinarith
    omega
  refine (spacedCode (by omega : 1 ≤ d) N S).exists_lossRecovery_exp hLS hLD ?_ hM hx
  intro μ ν k hk
  exact moment_eq (by omega : 1 ≤ d) N S k (by omega) (by omega) μ ν

end BinomialQudit

end Fock
