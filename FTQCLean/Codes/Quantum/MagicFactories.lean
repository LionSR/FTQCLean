/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.TransversalInstances
import FTQCLean.ForMathlib.Probability.RateRecursion

/-!
# Magic State Distillation Factories and Triorthogonal Codes

This file formalizes the general theory of triorthogonal CSS codes and magic-state distillation
factories (Gottesman, Chapter 13; Bravyi and Haah, PRA 86, 052329 (2012); Bravyi and Kitaev,
PRA 71, 022316 (2005); neutral-atom magic-state factories, Sales Rodriguez–Zhou–Bluvstein et al.,
2024):

1. **Signed-weight algebra modulo `8` and transversal signed `T / T†` gates**:
   For any per-qubit sign assignment `sgn : ι → Bool`, the single-block transversal unitary
   `Clifford.transversalSignedT sgn = ⨂ q, R_{±π/8}` lies in the third level `C_3` of the
   Clifford hierarchy, preserves operator weight exactly (`0` error spread), and acts diagonally in
   the computational basis with phase determined by `signedWeight sgn x (mod 8)`. We prove the
   exact modulo-`8` weighted-sum expansion `weightedSum_sum_zmod8`, expressing `weightedSum s` of
   any binary sum `∑ i ∈ S, v i` in terms of single weights, `-2 ×` pairwise overlaps, and
   `+4 ×` triple overlaps (all quadruple and higher overlaps vanish modulo `8`).

2. **General `TriorthogonalMatrix` and the Bravyi–Haah transversal-`T` theorem**:
   A `TriorthogonalMatrix κ σ ι` consists of linearly independent logical rows `G₁` and stabilizer
   rows `G₀` over `F2` with even stabilizer weights, odd logical weights, even pairwise overlaps,
   and even triple overlaps. Its CSS code `C_X = rowSpace G₀`, `C_Z = (rowSpace G)⊥` encodes
   `k = |κ|` logical qubits with orthogonal code-space basis `|a⟩ = cosetState (a ᵥ* G₁)`.
   Whenever `sgn` balances the stabilizer shifts modulo `8` (`IsStabilizerBalanced sgn`), the
   triple-overlap terms vanish identically and `Clifford.transversalSignedT sgn` preserves the code
   space and implements exact logical `T^{⊗ k}` times a diagonal logical Clifford (`S`/`Z`/`CZ`)
   correction determined solely by `signedWeight sgn (G₁.row j) (mod 8)` and pairwise overlaps
   `signedWeight sgn (G₁.row j₁ * G₁.row j₂) (mod 4)`. Under `IsPureLogicalT sgn`, the Clifford
   correction vanishes identically, giving exact transversal logical `T^{⊗ k}`.

3. **Explicit infinite Bravyi–Haah `[[6m + 8, 2m, 2]]` magic-state distillation family**:
   For every `m ≥ 1` (`k = 2m`, `n = 3k + 8 = 6m + 8`), we construct the explicit triorthogonal
   matrix `bravyiHaahTriorthogonal m` on `BHQubit m = (Fin (2 * m) × Fin 3) ⊕ Fin 8` with `2m`
   logical rows and `3` stabilizer rows, and prove exact parameters `n = 6m + 8`, `k = 2m`,
   `d_Z = 2`, `d_X ≥ 4`, full quantum distance `d = 2`, and exact zero-correction transversal
   logical `T^{⊗ (2m)}` via `bravyiHaahTransversalT m` (which is uniform `(T†)^{⊗ (6m + 8)}` for
   all odd `m`, where every `X`-stabilizer has Hamming weight divisible by `8`).

4. **Recursive `15`-to-`1` distillation, Bravyi–Haah quadratic suppression, and overhead
   exponents**:
   - Building on `QRM15` (`FTQCLean.Codes.Quantum.TransversalInstances`), we define the recursive
     `r`-round `15`-to-`1` error rate `Distillation.distill15Err p r`, prove the one-round cubic
     bound `≤ 46 p^3 ≤ 64 p^3` for `0 ≤ p ≤ 1 / 100`, deduce base-`3` doubly-exponential
     suppression `distill15Err p r ≤ 8⁻¹ * (8 * p) ^ (3 ^ r)` (`distill15Err_le_triply_exp`),
     prove convergence to `0`, and bound the total magic-state cost to reach target error `ε` by
     `15 * (log (1 / ε) / log (1 / (8 * p))) ^ (log 15 / log 3)` (Bravyi–Kitaev exponent
     `γ_BK = log₃ 15 ≈ 2.465`).
   - For any CSS code with `d_Z ≥ 2` and in particular for every `bravyiHaah m`, we prove quadratic
     post-selected error suppression `O(p^2)` with zero linear term, strict improvement `< p` below
     threshold, and recursive doubly-exponential decay.
   - We prove that the Bravyi–Haah overhead exponent
     `bravyiHaahGamma m = log ((6m + 8) / (2m)) / log 2` converges to `log 3 / log 2 ≈ 1.585`,
     strictly beating Bravyi–Kitaev's `log 15 / log 3 ≈ 2.465` (`log₂ 3 < 2 < log₃ 15`) and
     already beating it for every `m ≥ 4`, while `log (6m + 8) / log (2m) → 1`.

5. **Certified concrete magic-state factory instances**:
   `BH14` (`[[14, 2, 2]]`), `BH20` (`[[20, 4, 2]]`), and `BH26` (`[[26, 6, 2]]`), with exact
   parameters, octic stabilizer weights for `BH14` and `BH26`, and exact zero-correction
   transversal logical `T^{⊗ k}`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 7 May
2024), Chapter 13; S. Bravyi and J. Haah, PRA 86, 052329 (2012), `arXiv:1209.2426`; S. Bravyi and
A. Kitaev, PRA 71, 022316 (2005), `quant-ph/0403025`; P. Sales Rodriguez, J. M. Robinson,
P. N. Jepsen, Z. He, C. Duckering, C. Zhao, K.-H. Wu, J. Campo, K. Bagnall, M. Kwon, T. Karolyshyn,
P. Weinberg, M. Cain, S. J. Evered, A. A. Geim, M. Kalinowski, S. H. Li, T. Manovitz,
J. Amato-Grill, J. I. Basham, L. Bernstein, B. Braverman, A. Chow, P. Fendley, D. Hayes,
N. Harle, A. Keesling, A. Lukin, S. Ma, N. Maskara, M. Miranda, D. Bluvstein, and M. D. Lukin,
`arXiv:2412.15165`.

## Main definitions

* `signOfBool`, `weightedSum`, `signedWeight`, `phase8`: signed Hamming weight algebra and
  eighth-root-of-unity phase character on `ZMod 8`.
* `Clifford.transversalSignedT`, `Clifford.signedTGlobalAngle`: single-block transversal signed
  `T / T†` diagonal unitary.
* `TriorthogonalMatrix`: general binary triorthogonal matrix `(G₁, G₀)` with linearly independent
  rows, even stabilizer weights, odd logical weights, and even pairwise and triple overlaps.
* `TriorthogonalMatrix.toCSSCode`, `TriorthogonalMatrix.logicalBasis`,
  `TriorthogonalMatrix.IsStabilizerBalanced`, `TriorthogonalMatrix.IsPureLogicalT`,
  `TriorthogonalMatrix.IsPureLogicalTDag`: CSS code, logical basis, and phase-balance criteria.
* `BHQubit`, `bhG₁`, `bhG₀`, `bravyiHaahTriorthogonal`, `bravyiHaah`, `bhSign`,
  `bravyiHaahTransversalT`: the explicit infinite Bravyi–Haah `[[6m + 8, 2m, 2]]` family.
* `CSSCode.faultVec`, `CSSCode.acceptProb`, `CSSCode.logicalZErrProb`: independent `Z`-noise
  post-selection acceptance and logical error probabilities on an arbitrary CSS code.
* `Distillation.distill15Step`, `Distillation.distill15Err`, `Distillation.distillBHStep`,
  `Distillation.distillBHErr`, `Distillation.bravyiHaahRatio`, `Distillation.bravyiHaahGamma`,
  `Distillation.bravyiKitaevGamma`: recursive distillation rates and asymptotic overhead exponents.

## Main statements

* `weightedSum_sum_zmod8`: exact modulo-`8` expansion of a weighted binary sum in terms of single,
  pairwise, and triple overlaps.
* `Clifford.transversalSignedT_mem_unitaryGroup`, `Clifford.transversalSignedT_eq_diagonal`,
  `Clifford.opWeight_conj_transversalSignedT`, `Clifford.transversalSignedT_mem_hierarchy_three`:
  unitarity, diagonal form, zero error spread, and `C_3` membership of transversal signed `T / T†`.
* `TriorthogonalMatrix.numLogical_eq`, `TriorthogonalMatrix.mul_mem_C_Z`,
  `TriorthogonalMatrix.star_logicalBasis_dotProduct_eq_zero`,
  `TriorthogonalMatrix.span_logicalBasis_eq_codeSpace`: code parameters and logical basis of a
  triorthogonal CSS code.
* `TriorthogonalMatrix.transversalSignedT_mulVec_logicalBasis`,
  `TriorthogonalMatrix.map_codeSpace_transversalSignedT`,
  `TriorthogonalMatrix.transversalT_logical`, `TriorthogonalMatrix.transversalTDag_logical`: the
  general Bravyi–Haah transversal-`T` theorem with explicit diagonal Clifford correction and pure
  zero-correction specializations.
* `bravyiHaah_card`, `bravyiHaah_numLogical`, `bravyiHaah_zDistance`,
  `bravyiHaah_xDistance_ge_four`, `bravyiHaah_distance`, `bravyiHaah_isPureLogicalT`,
  `bravyiHaah_transversalT_logical`, `bravyiHaah_map_codeSpace_transversalT`,
  `bravyiHaah_eight_dvd_C_X_of_odd`, `bravyiHaah_uniform_transversalT_logical_of_odd`: exact
  parameters and transversal logical `T^{⊗ (2m)}` for the infinite `[[6m + 8, 2m, 2]]` family.
* `Distillation.distill15Step_le_fortySix`, `Distillation.distill15Err_le_triply_exp`,
  `Distillation.tendsto_zero_distill15Err`, `Distillation.distill15_round_cost`: recursive
  `15`-to-`1` error suppression and polylogarithmic magic-state overhead.
* `Distillation.bravyiHaah_logicalZErr_le`, `Distillation.bravyiHaah_postSelectedErr_le`,
  `Distillation.bravyiHaah_distillation_improves`, `Distillation.distillBHErr_le_doubly_exp`,
  `Distillation.tendsto_zero_distillBHErr`: quadratic suppression and recursive convergence for
  `bravyiHaah m`.
* `Distillation.tendsto_bravyiHaahRatio`, `Distillation.tendsto_bravyiHaahGamma`,
  `Distillation.tendsto_bravyiHaah_gamma_one`,
  `Distillation.bravyiHaahGamma_limit_lt_bravyiKitaev`,
  `Distillation.bravyiHaahGamma_lt_bravyiKitaev`: Bravyi–Haah asymptotic overhead exponents and
  strict improvement over `15`-to-`1`.
* `BH14`, `BH20`, `BH26`: certified concrete `[[14, 2, 2]]`, `[[20, 4, 2]]`, and `[[26, 6, 2]]`
  magic-state distillation factories.
-/

open Finset Matrix Module

/-! ### Part 1: Signed-weight algebra modulo `8` and transversal signed `T / T†` gates -/

section SignedWeightAlgebra

/-- The integer sign `±1` associated to a Boolean (`true ↦ 1`, `false ↦ -1`). -/
def signOfBool (b : Bool) : ℤ :=
  if b then 1 else -1

@[simp] theorem signOfBool_true : signOfBool true = 1 := rfl

@[simp] theorem signOfBool_false : signOfBool false = -1 := rfl

/-- The `s`-weighted integer sum `∑ q, s q * (x q).val` of a binary vector `x : ι → F2`. -/
def weightedSum {ι : Type*} [Fintype ι] (s : ι → ℤ) (x : ι → F2) : ℤ :=
  ∑ q : ι, s q * ((x q).val : ℤ)

/-- The signed Hamming weight of `x : ι → F2` with respect to per-qubit signs `sgn : ι → Bool`. -/
def signedWeight {ι : Type*} [Fintype ι] (sgn : ι → Bool) (x : ι → F2) : ℤ :=
  weightedSum (fun q => signOfBool (sgn q)) x

private theorem hammingNorm_eq_sum_val' {ι : Type*} [Fintype ι] (x : ι → F2) :
    hammingNorm x = ∑ q : ι, (x q).val := by
  simp only [hammingNorm, Finset.card_filter]
  refine Finset.sum_congr rfl fun q _ => ?_
  rcases F2.eq_zero_or_eq_one (x q) with h | h <;> simp [h, show (1 : F2).val = 1 from rfl]

/-- For the all-`true` sign assignment, `signedWeight` is the ordinary Hamming weight. -/
theorem signedWeight_true {ι : Type*} [Fintype ι] (x : ι → F2) :
    signedWeight (fun _ => true) x = (hammingNorm x : ℤ) := by
  simp only [signedWeight, weightedSum, signOfBool_true, one_mul, hammingNorm_eq_sum_val',
    Nat.cast_sum]

/-- For the all-`false` sign assignment, `signedWeight` is the negated Hamming weight. -/
theorem signedWeight_false {ι : Type*} [Fintype ι] (x : ι → F2) :
    signedWeight (fun _ => false) x = -(hammingNorm x : ℤ) := by
  simp only [signedWeight, weightedSum, signOfBool_false, neg_one_mul, Finset.sum_neg_distrib,
    hammingNorm_eq_sum_val', Nat.cast_sum]

/-- Modulo `2`, `signedWeight sgn x` agrees with `hammingNorm x`, so multiplying by `4` in `ZMod 8`
ignores the signs `sgn`. -/
theorem four_mul_signedWeight_zmod8 {ι : Type*} [Fintype ι] (sgn : ι → Bool) (x : ι → F2) :
    (4 : ZMod 8) * (signedWeight sgn x : ZMod 8) = 4 * (hammingNorm x : ZMod 8) := by
  simp only [signedWeight, weightedSum, hammingNorm_eq_sum_val', Int.cast_sum, Int.cast_mul,
    Int.cast_natCast, Nat.cast_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [← mul_assoc]
  cases sgn q
  · rw [signOfBool_false, Int.cast_neg, Int.cast_one, show (4 : ZMod 8) * -1 = 4 by decide]
  · rw [signOfBool_true, Int.cast_one, mul_one]

private theorem two_mul_choose_two (c : ℕ) : 2 * c.choose 2 = c * (c - 1) := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
    cases c with
    | zero => simp
    | succ c =>
      simp only [Nat.add_sub_cancel]
      ring

private theorem mod_two_eq_choose_zmod8 (c : ℕ) :
    ((c % 2 : ℕ) : ZMod 8) =
      (c : ZMod 8) - 2 * (c.choose 2 : ZMod 8) + 4 * (c.choose 3 : ZMod 8) := by
  induction c with
  | zero => decide
  | succ c ih =>
    have hstep :
        (((c + 1) % 2 : ℕ) : ZMod 8) - ((c % 2 : ℕ) : ZMod 8) =
          1 - 2 * (c : ZMod 8) + 4 * (c.choose 2 : ZMod 8) := by
      have h4 : (4 : ZMod 8) * (c.choose 2 : ZMod 8) = 2 * ((c * (c - 1) : ℕ) : ZMod 8) := by
        have hnat : 4 * c.choose 2 = 2 * (c * (c - 1)) := by
          have h2 := two_mul_choose_two c
          omega
        exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) hnat
      rw [h4]
      rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have hmod1 : (k + k) % 2 = 0 := by omega
        have hmod2 : (k + k + 1) % 2 = 1 := by omega
        rw [hmod1, hmod2]
        cases k with
        | zero => simp
        | succ j =>
          have hmul : (j + 1 + (j + 1)) * (j + 1 + (j + 1) - 1) =
              4 * j * (j + 1) + 2 * (j + 1) := by
            have : j + 1 + (j + 1) - 1 = 2 * j + 1 := by omega
            rw [this]
            ring
          rw [hmul]
          push_cast
          have h8 : (8 : ZMod 8) = 0 := by decide
          calc (1 : ZMod 8) - 0 = 1 + 8 * ((j : ZMod 8) * ((j : ZMod 8) + 1)) := by
                  rw [h8, zero_mul, add_zero, sub_zero]
            _ = 1 - 2 * ((j : ZMod 8) + 1 + ((j : ZMod 8) + 1)) +
                  2 * (4 * (j : ZMod 8) * ((j : ZMod 8) + 1) + 2 * ((j : ZMod 8) + 1)) := by ring
      · have hmod1 : (2 * k + 1) % 2 = 1 := by omega
        have hmod2 : (2 * k + 1 + 1) % 2 = 0 := by omega
        rw [hmod1, hmod2]
        have hmul : (2 * k + 1) * (2 * k + 1 - 1) = 4 * k * k + 2 * k := by
          have : 2 * k + 1 - 1 = 2 * k := by omega
          rw [this]
          ring
        rw [hmul]
        push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc (0 : ZMod 8) - 1 = -1 + 8 * ((k : ZMod 8) * (k : ZMod 8)) := by
                rw [h8, zero_mul, add_zero, zero_sub]
          _ = 1 - 2 * (2 * (k : ZMod 8) + 1) +
                2 * (4 * (k : ZMod 8) * (k : ZMod 8) + 2 * (k : ZMod 8)) := by ring
    have hch2 : ((c + 1).choose 2 : ZMod 8) = (c : ZMod 8) + (c.choose 2 : ZMod 8) := by
      have : (c + 1).choose 2 = c + c.choose 2 := by
        simpa [Nat.choose_one_right] using Nat.choose_succ_succ c 1
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) this
    have hch3 : ((c + 1).choose 3 : ZMod 8) = (c.choose 2 : ZMod 8) + (c.choose 3 : ZMod 8) := by
      have : (c + 1).choose 3 = c.choose 2 + c.choose 3 := Nat.choose_succ_succ c 2
      exact_mod_cast congrArg (Nat.cast : ℕ → ZMod 8) this
    rw [hch2, hch3]
    push_cast
    linear_combination ih + hstep

private theorem sum_powersetCard_prod_val {α : Type*} (S : Finset α)
    (b : α → F2) (r : ℕ) :
    ∑ p ∈ S.powersetCard r, (∏ i ∈ p, b i).val =
      (#(S.filter fun i => b i = 1)).choose r := by
  classical
  let A : Finset α := S.filter fun i => b i = 1
  have hterm : ∀ p ∈ S.powersetCard r,
      (∏ i ∈ p, b i).val = if p ⊆ A then 1 else 0 := by
    intro p hp
    have hpS : p ⊆ S := (Finset.mem_powersetCard.1 hp).1
    by_cases hsub : p ⊆ A
    · have hprod : ∏ i ∈ p, b i = 1 :=
        Finset.prod_eq_one fun i hi => (Finset.mem_filter.1 (hsub hi)).2
      simp [hsub, hprod, show (1 : F2).val = 1 from rfl]
    · simp only [hsub, ↓reduceIte]
      rw [Finset.not_subset] at hsub
      obtain ⟨i, hip, hiA⟩ := hsub
      have hbi : b i = 0 := by
        have hiS : i ∈ S := hpS hip
        have hne1 : b i ≠ 1 := fun h1 => hiA (Finset.mem_filter.2 ⟨hiS, h1⟩)
        exact (F2.eq_zero_or_eq_one (b i)).resolve_right hne1
      rw [Finset.prod_eq_zero hip hbi]
      rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  have hfilt : (S.powersetCard r).filter (fun p => p ⊆ A) = A.powersetCard r := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_powersetCard]
    constructor
    · rintro ⟨⟨_, hcard⟩, hsub⟩
      exact ⟨hsub, hcard⟩
    · rintro ⟨hsub, hcard⟩
      exact ⟨⟨hsub.trans (Finset.filter_subset _ _), hcard⟩, hsub⟩
  rw [hfilt, Finset.card_powersetCard]

private theorem sum_f2_val_eq_zmod8 {α : Type*} (S : Finset α) (b : α → F2) :
    ((∑ i ∈ S, b i).val : ZMod 8) =
      (∑ i ∈ S, ((b i).val : ZMod 8)) -
      2 * (∑ p ∈ S.powersetCard 2, ((∏ i ∈ p, b i).val : ZMod 8)) +
      4 * (∑ t ∈ S.powersetCard 3, ((∏ i ∈ t, b i).val : ZMod 8)) := by
  classical
  let A : Finset α := S.filter fun i => b i = 1
  have hsum : ∑ i ∈ S, b i = (#A : F2) := by
    have hterm : ∀ i ∈ S, b i = if b i = 1 then (1 : F2) else 0 := by
      intro i _
      rcases F2.eq_zero_or_eq_one (b i) with h | h <;> simp [h]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole]
  have hval : (∑ i ∈ S, b i).val = #A % 2 := by
    rw [hsum, ZMod.val_natCast]
  have h1 : ∑ i ∈ S, (b i).val = #A := by
    have hterm : ∀ i ∈ S, (b i).val = if b i = 1 then 1 else 0 := by
      intro i _
      rcases F2.eq_zero_or_eq_one (b i) with h | h <;>
        simp [h, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl]
    rw [Finset.sum_congr rfl hterm, Finset.sum_boole, Nat.cast_id]
  have h2 := sum_powersetCard_prod_val S b 2
  have h3 := sum_powersetCard_prod_val S b 3
  rw [hval, mod_two_eq_choose_zmod8 (#A)]
  rw [← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, h1, h2, h3]

/-- **Master `ZMod 8` weighted-sum expansion**: for any integer weights `s : ι → ℤ` and any finite
sum of binary vectors `∑ i ∈ S, v i`, `weightedSum s` modulo `8` depends only on the single terms,
`-2 ×` the pairwise Hadamard products, and `+4 ×` the triple Hadamard products (all quadruple and
higher overlaps vanish identically modulo `8`). -/
theorem weightedSum_sum_zmod8 {α ι : Type*} [Fintype ι]
    (s : ι → ℤ) (S : Finset α) (v : α → ι → F2) :
    (weightedSum s (∑ i ∈ S, v i) : ZMod 8) =
      (∑ i ∈ S, (weightedSum s (v i) : ZMod 8)) -
      2 * (∑ p ∈ S.powersetCard 2, (weightedSum s (fun q => ∏ i ∈ p, v i q) : ZMod 8)) +
      4 * (∑ t ∈ S.powersetCard 3, (weightedSum s (fun q => ∏ i ∈ t, v i q) : ZMod 8)) := by
  have hpoint : ∀ q : ι,
      (s q : ZMod 8) * (((∑ i ∈ S, v i) q).val : ZMod 8) =
        (∑ i ∈ S, (s q : ZMod 8) * ((v i q).val : ZMod 8)) -
        2 * (∑ p ∈ S.powersetCard 2, (s q : ZMod 8) * ((∏ i ∈ p, v i q).val : ZMod 8)) +
        4 * (∑ t ∈ S.powersetCard 3, (s q : ZMod 8) * ((∏ i ∈ t, v i q).val : ZMod 8)) := by
    intro q
    rw [Finset.sum_apply, sum_f2_val_eq_zmod8 S (fun i => v i q)]
    simp only [mul_add, mul_sub, Finset.mul_sum]
    ring_nf
  simp only [weightedSum, Int.cast_sum, Int.cast_mul, Int.cast_natCast]
  rw [Finset.sum_congr rfl fun q _ => hpoint q,
    Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  congr 1
  · congr 1
    · exact Finset.sum_comm
    · congr 1; exact Finset.sum_comm
  · congr 1; exact Finset.sum_comm

/-- The eighth-root-of-unity phase character `z ↦ e^{i z π / 4}` on `ZMod 8`. -/
noncomputable def phase8 (z : ZMod 8) : ℂ :=
  Complex.exp (((z.val : ℕ) : ℂ) * (Real.pi / 4) * Complex.I)

private theorem exp_int_mul_pi_div_four_eq_of_zmod8 {a b : ℤ}
    (h : (a : ZMod 8) = (b : ZMod 8)) :
    Complex.exp ((a : ℂ) * (Real.pi / 4) * Complex.I) =
      Complex.exp ((b : ℂ) * (Real.pi / 4) * Complex.I) := by
  have hsub : ((a - b : ℤ) : ZMod 8) = 0 := by
    rw [Int.cast_sub, h, sub_self]
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (a - b) 8).1 hsub
  have hab : a = b + 8 * k := by omega
  have hsplit : (a : ℂ) * (Real.pi / 4) * Complex.I =
      (b : ℂ) * (Real.pi / 4) * Complex.I + (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hab]
    push_cast
    ring
  rw [hsplit, Complex.exp_add, Complex.exp_intCast_mul, Complex.exp_two_pi_mul_I, _root_.one_zpow,
    mul_one]

@[simp] theorem phase8_zero : phase8 0 = 1 := by
  simp [phase8]

/-- `phase8` converts addition in `ZMod 8` into multiplication of eighth roots of unity. -/
theorem phase8_add (a b : ZMod 8) : phase8 (a + b) = phase8 a * phase8 b := by
  rw [phase8, phase8, phase8, ← Complex.exp_add]
  have hcast : ((((a + b).val : ℕ) : ℤ) : ZMod 8) = (((a.val + b.val : ℕ) : ℤ) : ZMod 8) := by
    simp
  have hexp := exp_int_mul_pi_div_four_eq_of_zmod8 hcast
  push_cast at hexp ⊢
  rw [hexp]
  congr 1
  ring

/-- `phase8` converts finite sums in `ZMod 8` into finite products in `ℂ`. -/
theorem phase8_sum {α : Type*} (S : Finset α) (f : α → ZMod 8) :
    phase8 (∑ i ∈ S, f i) = ∏ i ∈ S, phase8 (f i) := by
  classical
  induction S using Finset.induction with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, phase8_add, ih]

/-- `phase8` evaluated on an integer cast `(k : ZMod 8)` is `e^{i k π / 4}`. -/
theorem phase8_intCast (k : ℤ) :
    phase8 (k : ZMod 8) = Complex.exp ((k : ℂ) * (Real.pi / 4) * Complex.I) := by
  rw [phase8]
  have hcast : (((((k : ZMod 8).val : ℕ) : ℤ)) : ZMod 8) = (k : ZMod 8) := by
    simp
  simpa using exp_int_mul_pi_div_four_eq_of_zmod8 hcast

/-- `phase8` evaluated on a natural cast `(n : ZMod 8)` is `e^{i n π / 4}`. -/
theorem phase8_natCast (n : ℕ) :
    phase8 (n : ZMod 8) = Complex.exp ((n : ℂ) * (Real.pi / 4) * Complex.I) := by
  simpa using phase8_intCast (n : ℤ)

/-- `phase8` of an even element of `ZMod 8` is a fourth root of unity (`S`/`Z`-type Clifford
phase). -/
theorem phase8_pow_four_of_even {z : ZMod 8} (hz : 2 ∣ z.val) : phase8 z ^ 4 = 1 := by
  obtain ⟨k, hk⟩ := hz
  rw [phase8, ← Complex.exp_natCast_mul]
  have harg : (4 : ℕ) * (((z.val : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk]
    push_cast
    ring
  rw [harg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- `phase8` of a multiple of `4` in `ZMod 8` is `±1` (`Z`/`CZ`-type Clifford phase). -/
theorem phase8_sq_of_four_dvd {z : ZMod 8} (hz : 4 ∣ z.val) : phase8 z ^ 2 = 1 := by
  obtain ⟨k, hk⟩ := hz
  rw [phase8, ← Complex.exp_natCast_mul]
  have harg : (2 : ℕ) * (((z.val : ℕ) : ℂ) * (Real.pi / 4) * Complex.I) =
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    rw [hk]
    push_cast
    ring
  rw [harg, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- `phase8` of `7 : ZMod 8` is `e^{-i π / 4}` (the `T†` phase). -/
theorem phase8_seven : phase8 7 = Complex.exp (-(Real.pi / 4) * Complex.I) := by
  have h := phase8_intCast (-1)
  have h7 : ((-1 : ℤ) : ZMod 8) = (7 : ZMod 8) := by decide
  rw [h7] at h
  simpa using h

end SignedWeightAlgebra

namespace Clifford

open Pauli

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem qubit_rot_mem_unitaryGroup (θ : ℝ) :
    Qubit.rot θ ∈ Matrix.unitaryGroup F2 ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, Qubit.rot,
    Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with a
  change star (Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I)) *
      Complex.exp ((-1 : ℂ) ^ (a.val + 1) * (θ : ℂ) * Complex.I) = 1
  rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
  simp [Complex.conj_ofReal, Complex.conj_I]

/-- Single-block transversal signed `T / T†` diagonal unitary `⨂ q, R_{±π/8}` applying `T`
(`R_{π/8}`) where `sgn q = true` and `T†` (`R_{-π/8}`) where `sgn q = false`. -/
noncomputable def transversalSignedT (sgn : ι → Bool) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.piKronecker fun q => Qubit.rot ((signOfBool (sgn q) : ℝ) * (Real.pi / 8))

/-- Global phase angle `-(∑ q, ±1) * (π / 8)` of `Clifford.transversalSignedT sgn`. -/
noncomputable def signedTGlobalAngle (sgn : ι → Bool) : ℝ :=
  -(∑ q : ι, (signOfBool (sgn q) : ℝ)) * (Real.pi / 8)

/-- For the all-`true` sign assignment, `transversalSignedT` is the uniform `transversalT`. -/
theorem transversalSignedT_true :
    transversalSignedT (fun _ : ι => true) = transversalT ι := by
  simp [transversalSignedT, transversalT]

/-- `Clifford.transversalSignedT sgn` is unitary. -/
theorem transversalSignedT_mem_unitaryGroup (sgn : ι → Bool) :
    transversalSignedT sgn ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
  FT.transversal1_mem_unitaryGroup fun _ => qubit_rot_mem_unitaryGroup _

/-- `Clifford.transversalSignedT sgn` is a single-block transversal unitary and therefore preserves
the operator weight of every error operator exactly (`0` error spread). -/
theorem opWeight_conj_transversalSignedT (sgn : ι → Bool)
    (E : Matrix (ι → F2) (ι → F2) ℂ) :
    Matrix.opWeight (transversalSignedT sgn * E * (transversalSignedT sgn)ᴴ) =
      Matrix.opWeight E :=
  FT.opWeight_conj_transversal1 (fun _ => qubit_rot_mem_unitaryGroup _) E

omit [DecidableEq ι] in
private theorem piKron_rot_eq_diagonal' (θ : ι → ℝ) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) =
      Matrix.diagonal fun s : ι → F2 =>
        ∏ i : ι, Complex.exp ((-1 : ℂ) ^ ((s i).val + 1) * (θ i : ℂ) * Complex.I) := by
  ext t s
  rw [Matrix.piKronecker_apply, Matrix.diagonal_apply]
  by_cases hts : t = s
  · subst hts; simp [Qubit.rot]
  · simp only [hts, ↓reduceIte]
    have hex : ∃ i : ι, t i ≠ s i := by
      by_contra h
      push Not at h
      exact hts (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [Qubit.rot, hi])

omit [DecidableEq ι] in
/-- Explicit diagonal form of `Clifford.transversalSignedT sgn`: on computational basis state
`|s⟩`, it acts by `e^{i signedTGlobalAngle(sgn)} * phase8(signedWeight sgn s)`. -/
theorem transversalSignedT_eq_diagonal (sgn : ι → Bool) :
    transversalSignedT sgn = Matrix.diagonal fun s =>
      Complex.exp ((signedTGlobalAngle sgn : ℂ) * Complex.I) *
        phase8 (signedWeight sgn s : ZMod 8) := by
  rw [transversalSignedT, piKron_rot_eq_diagonal']
  congr 1
  funext s
  rw [← Complex.exp_sum, phase8_intCast, ← Complex.exp_add]
  congr 1
  have hfac : ∀ q : ι,
      (-1 : ℂ) ^ ((s q).val + 1) *
          ((((signOfBool (sgn q) : ℤ) : ℝ) * (Real.pi / 8) : ℝ) : ℂ) * Complex.I =
        -((signOfBool (sgn q) : ℂ) * ((Real.pi : ℂ) / 8) * Complex.I) +
          (signOfBool (sgn q) : ℂ) * ((s q).val : ℂ) * ((Real.pi : ℂ) / 4) * Complex.I := by
    intro q
    rcases F2.eq_zero_or_eq_one (s q) with ht | ht <;>
      simp only [ht, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl] <;>
      push_cast <;> ring
  rw [Finset.sum_congr rfl fun q _ => hfac q, Finset.sum_add_distrib, Finset.sum_neg_distrib]
  simp only [signedTGlobalAngle, signedWeight, weightedSum]
  push_cast
  simp only [neg_mul, Finset.sum_mul]

private theorem piKron_rot_mul_toMatrix_Z' (θ : ι → ℝ) (j : ι) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) * Pauli.toMatrix (Pauli.Z j) =
      Pauli.toMatrix (Pauli.Z j) * Matrix.piKronecker (fun i => Qubit.rot (θ i)) := by
  ext t s
  rw [piKron_rot_eq_diagonal', Matrix.diagonal_mul, Matrix.mul_diagonal, Pauli.toMatrix_Z_apply]
  split_ifs with hts
  · subst hts; exact mul_comm _ _
  · simp

private theorem piKron_rot_mul_toMatrix_X' (θ : ι → ℝ) (j : ι) :
    Matrix.piKronecker (fun i => Qubit.rot (θ i)) * Pauli.toMatrix (Pauli.X j) =
      (Clifford.rot (2 * θ j) j * Pauli.toMatrix (Pauli.X j)) *
        Matrix.piKronecker (fun i => Qubit.rot (θ i)) := by
  ext t s
  rw [piKron_rot_eq_diagonal', Clifford.rot_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal,
    Matrix.diagonal_mul, Pauli.toMatrix_X_apply]
  split_ifs with hts
  · subst hts
    simp only [mul_one, Pi.add_apply, Pi.single_eq_same]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ j), ← mul_assoc]
    simp only [Pi.single_eq_same]
    have hrest :
        ∏ i ∈ Finset.univ.erase j,
            Complex.exp ((-1 : ℂ) ^ ((s i + (Pi.single j 1 : ι → F2) i).val + 1) *
              (θ i : ℂ) * Complex.I) =
          ∏ i ∈ Finset.univ.erase j,
            Complex.exp ((-1 : ℂ) ^ ((s i).val + 1) * (θ i : ℂ) * Complex.I) := by
      refine Finset.prod_congr rfl fun i hi => ?_
      simp [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi)]
    rw [hrest]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    rcases F2.eq_zero_or_eq_one (s j) with hs | hs <;> rw [hs]
    · simp only [zero_add, show (0 : F2).val = 0 from rfl, show (1 : F2).val = 1 from rfl,
        pow_one, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
      push_cast; ring
    · simp only [show (1 : F2) + 1 = 0 by decide, show (0 : F2).val = 0 from rfl,
        show (1 : F2).val = 1 from rfl, show (-1 : ℂ) ^ (1 + 1) = 1 by norm_num]
      push_cast; ring
  · simp

private theorem rot_neg_pi_div_four_mem_clifford' (j : ι) :
    (⟨Clifford.rot (-(Real.pi / 4)) j, Clifford.rot_mem_unitaryGroup (-(Real.pi / 4)) j⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ Clifford ι := by
  let S : Matrix.unitaryGroup (ι → F2) ℂ :=
    ⟨Clifford.phaseGate j, Clifford.rot_mem_unitaryGroup (Real.pi / 4) j⟩
  let Sinv : Matrix.unitaryGroup (ι → F2) ℂ :=
    ⟨Clifford.rot (-(Real.pi / 4)) j, Clifford.rot_mem_unitaryGroup (-(Real.pi / 4)) j⟩
  have hmul : Sinv * S = 1 := by
    apply Subtype.ext
    change Clifford.rot (-(Real.pi / 4)) j * Clifford.phaseGate j = 1
    rw [Clifford.phaseGate, Clifford.rot_mul_rot, neg_add_cancel, Clifford.rot_eq_diagonal]
    convert Matrix.diagonal_one with s
    simp
  have heq : Sinv = S⁻¹ := eq_inv_of_mul_eq_one_left hmul
  change Sinv ∈ Clifford ι
  rw [heq]
  exact inv_mem (Clifford.phaseGate_mem_clifford j)

/-- `Clifford.transversalSignedT sgn` lies in the third level `C_3` of the Clifford hierarchy. -/
theorem transversalSignedT_mem_hierarchy_three (sgn : ι → Bool) :
    (⟨transversalSignedT sgn, transversalSignedT_mem_unitaryGroup sgn⟩ :
      Matrix.unitaryGroup (ι → F2) ℂ) ∈ hierarchy ι 3 := by
  rw [mem_hierarchy_three_iff_generators]
  let θ : ι → ℝ := fun q => (signOfBool (sgn q) : ℝ) * (Real.pi / 8)
  let U : Matrix.unitaryGroup (ι → F2) ℂ :=
    ⟨transversalSignedT sgn, transversalSignedT_mem_unitaryGroup sgn⟩
  refine ⟨fun j => ?_, fun j => ?_⟩
  · let R : Matrix.unitaryGroup (ι → F2) ℂ :=
      ⟨Clifford.rot (2 * θ j) j, Clifford.rot_mem_unitaryGroup (2 * θ j) j⟩
    have hX : transversalSignedT sgn * Pauli.toMatrix (Pauli.X j) =
        (Clifford.rot (2 * θ j) j * Pauli.toMatrix (Pauli.X j)) * transversalSignedT sgn :=
      piKron_rot_mul_toMatrix_X' θ j
    have hconj : U * Pauli.toUnitary (Pauli.X j) * U⁻¹ = R * Pauli.toUnitary (Pauli.X j) := by
      apply Subtype.ext
      change transversalSignedT sgn * Pauli.toMatrix (Pauli.X j) * (transversalSignedT sgn)ᴴ =
        Clifford.rot (2 * θ j) j * Pauli.toMatrix (Pauli.X j)
      rw [hX, Matrix.mul_assoc, mul_conjTranspose_self U, Matrix.mul_one]
    change U * Pauli.toUnitary (Pauli.X j) * U⁻¹ ∈ Clifford ι
    rw [hconj]
    have hR : R ∈ Clifford ι := by
      have hθj : 2 * θ j = if sgn j then Real.pi / 4 else -(Real.pi / 4) := by
        simp only [θ]
        cases sgn j <;> simp only [signOfBool_false, signOfBool_true, Int.cast_neg,
          Int.cast_one, Bool.false_eq_true, ↓reduceIte] <;> ring
      have hR' : R = ⟨Clifford.rot (if sgn j then Real.pi / 4 else -(Real.pi / 4)) j,
          Clifford.rot_mem_unitaryGroup _ j⟩ := by
        apply Subtype.ext
        change Clifford.rot (2 * θ j) j = _
        rw [hθj]
      rw [hR']
      cases sgn j
      · exact rot_neg_pi_div_four_mem_clifford' j
      · exact phaseGate_mem_clifford j
    exact mul_mem hR (ofPauli (Pauli.X j)).property
  · have hZ : transversalSignedT sgn * Pauli.toMatrix (Pauli.Z j) =
        Pauli.toMatrix (Pauli.Z j) * transversalSignedT sgn :=
      piKron_rot_mul_toMatrix_Z' θ j
    have hconj : U * Pauli.toUnitary (Pauli.Z j) * U⁻¹ = Pauli.toUnitary (Pauli.Z j) := by
      apply Subtype.ext
      change transversalSignedT sgn * Pauli.toMatrix (Pauli.Z j) * (transversalSignedT sgn)ᴴ =
        Pauli.toMatrix (Pauli.Z j)
      rw [hZ, Matrix.mul_assoc, mul_conjTranspose_self U, Matrix.mul_one]
    change U * Pauli.toUnitary (Pauli.Z j) * U⁻¹ ∈ Clifford ι
    rw [hconj]
    exact (ofPauli (Pauli.Z j)).property

end Clifford

/-! ### Part 2: General `TriorthogonalMatrix` and the Bravyi–Haah Transversal-`T` Theorem -/

/-- A binary **triorthogonal matrix** `G` split into `|κ|` logical rows `G₁` and `|σ|` stabilizer
rows `G₀` on `|ι|` qubits (Bravyi and Haah, PRA 86, 052329 (2012), Definition 1; Gottesman,
Chapter 13):
1. All `|κ| + |σ|` rows are linearly independent over `F2`.
2. Every stabilizer row in `G₀` has even Hamming weight.
3. Every logical row in `G₁` has odd Hamming weight.
4. Any two distinct rows of `G` have even pairwise overlap.
5. Any three distinct rows of `G` have even triple overlap. -/
structure TriorthogonalMatrix (κ σ ι : Type*) [Fintype κ] [Fintype σ] [Fintype ι] where
  /-- Top logical rows `G₁`. -/
  G₁ : Matrix κ ι F2
  /-- Bottom stabilizer rows `G₀`. -/
  G₀ : Matrix σ ι F2
  /-- Linear independence of all rows of `G = (G₁ / G₀)`. -/
  linearIndependent : LinearIndependent F2 (Sum.elim G₁.row G₀.row)
  /-- Every stabilizer row has even Hamming weight. -/
  even_stabilizer_weight : ∀ i : σ, 2 ∣ hammingNorm (G₀.row i)
  /-- Every logical row has odd Hamming weight. -/
  odd_logical_weight : ∀ j : κ, hammingNorm (G₁.row j) % 2 = 1
  /-- Any two distinct rows of `G` have even overlap. -/
  even_pairwise_overlap : ∀ a b : κ ⊕ σ, a ≠ b →
    2 ∣ hammingNorm (fun q => Sum.elim G₁.row G₀.row a q * Sum.elim G₁.row G₀.row b q)
  /-- Any three distinct rows of `G` have even triple overlap. -/
  even_triple_overlap : ∀ a b c : κ ⊕ σ, a ≠ b → a ≠ c → b ≠ c →
    2 ∣ hammingNorm (fun q =>
      Sum.elim G₁.row G₀.row a q * Sum.elim G₁.row G₀.row b q * Sum.elim G₁.row G₀.row c q)

namespace TriorthogonalMatrix

variable {κ σ ι : Type*} [Fintype κ] [Fintype σ] [Fintype ι]

/-- The stacked matrix `G` with logical rows `G₁` on `Sum.inl` and stabilizer rows `G₀` on
`Sum.inr`. -/
def fullMatrix (T : TriorthogonalMatrix κ σ ι) : Matrix (κ ⊕ σ) ι F2 :=
  Matrix.of (Sum.elim T.G₁.row T.G₀.row)

@[simp] theorem fullMatrix_row_inl (T : TriorthogonalMatrix κ σ ι) (j : κ) :
    T.fullMatrix.row (Sum.inl j) = T.G₁.row j :=
  rfl

@[simp] theorem fullMatrix_row_inr (T : TriorthogonalMatrix κ σ ι) (i : σ) :
    T.fullMatrix.row (Sum.inr i) = T.G₀.row i :=
  rfl

/-- The CSS code associated to a triorthogonal matrix `T`: `C_X = rowSpace G₀` and
`C_Z = (rowSpace G)⊥`, so `C_Z⊥ = rowSpace G = rowSpace G₁ ⊕ rowSpace G₀` (Bravyi–Haah,
Section II).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/quantum_triorthogonal> -/
def toCSSCode (T : TriorthogonalMatrix κ σ ι) : CSSCode ι where
  C_X := LinearCode.ofGenerator T.G₀
  C_Z := (LinearCode.ofGenerator T.fullMatrix).dual
  orth := by
    rw [LinearCode.dual_dual, LinearCode.ofGenerator, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    exact LinearCode.row_mem_ofGenerator T.fullMatrix (Sum.inr i)

@[simp] theorem toCSSCode_C_X (T : TriorthogonalMatrix κ σ ι) :
    T.toCSSCode.C_X = LinearCode.ofGenerator T.G₀ :=
  rfl

@[simp] theorem toCSSCode_C_Z (T : TriorthogonalMatrix κ σ ι) :
    T.toCSSCode.C_Z = (LinearCode.ofGenerator T.fullMatrix).dual :=
  rfl

@[simp] theorem toCSSCode_dual_C_Z (T : TriorthogonalMatrix κ σ ι) :
    T.toCSSCode.C_Z.dual = LinearCode.ofGenerator T.fullMatrix :=
  LinearCode.dual_dual _

/-- The stabilizer rows `G₀.row` are linearly independent. -/
theorem linearIndependent_G₀ (T : TriorthogonalMatrix κ σ ι) :
    LinearIndependent F2 T.G₀.row :=
  T.linearIndependent.comp Sum.inr Sum.inr_injective

/-- The dimension of `C_X` is `|σ|`. -/
theorem finrank_C_X (T : TriorthogonalMatrix κ σ ι) :
    finrank F2 T.toCSSCode.C_X = Fintype.card σ :=
  (LinearCode.card_eq_finrank_of_ofGenerator_eq T.linearIndependent_G₀ rfl).symm

/-- The dimension of `C_Z⊥ = rowSpace G` is `|κ| + |σ|`. -/
theorem finrank_dual_C_Z (T : TriorthogonalMatrix κ σ ι) :
    finrank F2 T.toCSSCode.C_Z.dual = Fintype.card κ + Fintype.card σ := by
  have hli : LinearIndependent F2 T.fullMatrix.row := T.linearIndependent
  have hcard := (LinearCode.card_eq_finrank_of_ofGenerator_eq hli rfl).symm
  rw [toCSSCode_dual_C_Z, hcard, Fintype.card_sum]

/-- A triorthogonal matrix with `|κ|` logical rows encodes exactly `|κ|` logical qubits. -/
theorem numLogical_eq (T : TriorthogonalMatrix κ σ ι) :
    T.toCSSCode.toStabCode.numLogical = Fintype.card κ := by
  have h1 := T.toCSSCode.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank T.toCSSCode.C_Z
  rw [T.finrank_C_X] at h1
  rw [T.finrank_dual_C_Z] at h2
  omega

/-- Every entrywise product of two distinct rows of a triorthogonal matrix lies in `C_Z`. -/
theorem mul_mem_C_Z (T : TriorthogonalMatrix κ σ ι) {a b : κ ⊕ σ} (hab : a ≠ b) :
    (fun q => T.fullMatrix.row a q * T.fullMatrix.row b q) ∈ T.toCSSCode.C_Z := by
  rw [toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  ext c
  simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
  change ∑ q : ι, T.fullMatrix.row c q * (T.fullMatrix.row a q * T.fullMatrix.row b q) = 0
  have hsum_norm : ∀ w : ι → F2, (∑ q : ι, w q) = (hammingNorm w : F2) := fun w => by
    have h := hammingNorm_eq_sum_val' w
    rw [h, Nat.cast_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    exact (ZMod.natCast_zmod_val (w q)).symm
  by_cases hca : c = a
  · subst hca
    have heq : (fun q => T.fullMatrix.row c q * (T.fullMatrix.row c q * T.fullMatrix.row b q)) =
        fun q => T.fullMatrix.row c q * T.fullMatrix.row b q := by
      funext q
      rcases F2.eq_zero_or_eq_one (T.fullMatrix.row c q) with h | h <;> rw [h] <;> ring
    rw [heq, hsum_norm, ZMod.natCast_eq_zero_iff]
    exact T.even_pairwise_overlap c b hab
  · by_cases hcb : c = b
    · subst hcb
      have heq : (fun q => T.fullMatrix.row c q * (T.fullMatrix.row a q * T.fullMatrix.row c q)) =
          fun q => T.fullMatrix.row a q * T.fullMatrix.row c q := by
        funext q
        rcases F2.eq_zero_or_eq_one (T.fullMatrix.row c q) with h | h <;> rw [h] <;> ring
      rw [heq, hsum_norm, ZMod.natCast_eq_zero_iff]
      exact T.even_pairwise_overlap a c hab
    · have heq : (fun q => T.fullMatrix.row c q * (T.fullMatrix.row a q * T.fullMatrix.row b q)) =
          fun q => T.fullMatrix.row c q * T.fullMatrix.row a q * T.fullMatrix.row b q := by
        funext q; ring
      rw [heq, hsum_norm, ZMod.natCast_eq_zero_iff]
      exact T.even_triple_overlap c a b hca hcb hab

section Hilbert

variable [DecidableEq ι]

/-- The unnormalized logical computational basis state `|a⟩ = cosetState (a ᵥ* G₁)` of the
triorthogonal CSS code `T.toCSSCode` for `a : κ → F2`. -/
noncomputable def logicalBasis (T : TriorthogonalMatrix κ σ ι) (a : κ → F2) : (ι → F2) → ℂ :=
  T.toCSSCode.cosetState (a ᵥ* T.G₁)

omit [DecidableEq ι] in
/-- Every logical codeword `a ᵥ* G₁` belongs to `C_Z⊥ = rowSpace G`. -/
theorem vecMul_G₁_mem_dual_C_Z (T : TriorthogonalMatrix κ σ ι) (a : κ → F2) :
    a ᵥ* T.G₁ ∈ T.toCSSCode.C_Z.dual := by
  rw [toCSSCode_dual_C_Z, LinearCode.mem_ofGenerator]
  refine ⟨Sum.elim a 0, ?_⟩
  ext q
  simp [Matrix.vecMul, dotProduct, fullMatrix, Fintype.sum_sum_type]

/-- Every logical basis state belongs to the code space of `T.toCSSCode`. -/
theorem logicalBasis_mem_codeSpace (T : TriorthogonalMatrix κ σ ι) (a : κ → F2) :
    T.logicalBasis a ∈ T.toCSSCode.toStabCode.codeSpace :=
  CSSCode.cosetState_mem_codeSpace (T.vecMul_G₁_mem_dual_C_Z a)

/-- Distinct logical bitstrings `a ≠ b` yield orthogonal logical basis states. -/
theorem star_logicalBasis_dotProduct_eq_zero (T : TriorthogonalMatrix κ σ ι) {a b : κ → F2}
    (hab : a ≠ b) :
    star (T.logicalBasis a) ⬝ᵥ T.logicalBasis b = 0 := by
  refine CSSCode.star_cosetState_dotProduct_eq_zero fun hmem => hab ?_
  rw [toCSSCode_C_X, LinearCode.mem_ofGenerator] at hmem
  obtain ⟨c, hc⟩ := hmem
  have hzero : ∑ u : κ ⊕ σ, (Sum.elim (a - b) (-c) u) • Sum.elim T.G₁.row T.G₀.row u = 0 := by
    ext q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Pi.sub_apply, Pi.neg_apply]
    have h1 : ∑ j : κ, (a j - b j) * T.G₁.row j q = (a ᵥ* T.G₁ - b ᵥ* T.G₁) q := by
      simp [Matrix.vecMul, dotProduct, sub_mul, Finset.sum_sub_distrib, Matrix.row]
    have h2 : ∑ i : σ, (-c i) * T.G₀.row i q = -(c ᵥ* T.G₀) q := by
      simp [Matrix.vecMul, dotProduct, Matrix.row]
    rw [h1, h2, hc, add_neg_cancel]
  have hli := Fintype.linearIndependent_iff.1 T.linearIndependent (Sum.elim (a - b) (-c)) hzero
  ext j
  exact sub_eq_zero.1 (hli (Sum.inl j))

/-- The `2 ^ |κ|` logical basis states `T.logicalBasis a` span the entire code space. -/
theorem span_logicalBasis_eq_codeSpace (T : TriorthogonalMatrix κ σ ι) :
    Submodule.span ℂ (Set.range T.logicalBasis) = T.toCSSCode.toStabCode.codeSpace := by
  rw [← CSSCode.span_cosetState_eq_codeSpace]
  congr 1
  ext ψ
  simp only [Set.mem_range, Set.mem_image, SetLike.mem_coe]
  constructor
  · rintro ⟨a, rfl⟩
    exact ⟨a ᵥ* T.G₁, T.vecMul_G₁_mem_dual_C_Z a, rfl⟩
  · rintro ⟨u, hu, rfl⟩
    rw [toCSSCode_dual_C_Z, LinearCode.mem_ofGenerator] at hu
    obtain ⟨c, rfl⟩ := hu
    refine ⟨fun j => c (Sum.inl j), CSSCode.cosetState_eq_of_sub_mem ?_⟩
    rw [toCSSCode_C_X, LinearCode.mem_ofGenerator]
    refine ⟨fun i => -c (Sum.inr i), ?_⟩
    ext q
    simp only [Matrix.vecMul, dotProduct, Pi.sub_apply, Fintype.sum_sum_type, fullMatrix,
      Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, Matrix.row_apply]
    simp

/-- Stabilizer phase-balance predicate for a sign assignment `sgn : ι → Bool`: every stabilizer
row has signed weight `0 (mod 8)`, and every pairwise overlap involving a stabilizer row has
signed weight `0 (mod 4)`. Under this condition, `Clifford.transversalSignedT sgn` acts
diagonally on every logical coset state `T.logicalBasis a` and preserves the code space. -/
structure IsStabilizerBalanced (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool) : Prop where
  /-- Each stabilizer row has signed weight `0 (mod 8)`. -/
  stab_zero : ∀ i : σ, (signedWeight sgn (T.G₀.row i) : ZMod 8) = 0
  /-- Each pair of distinct stabilizer rows has `2 × signedWeight = 0 (mod 8)`. -/
  stab_pair_zero : ∀ i₁ i₂ : σ, i₁ ≠ i₂ →
    (2 : ZMod 8) * (signedWeight sgn (fun q => T.G₀.row i₁ q * T.G₀.row i₂ q) : ZMod 8) = 0
  /-- Each logical-stabilizer pair has `2 × signedWeight = 0 (mod 8)`. -/
  cross_pair_zero : ∀ (j : κ) (i : σ),
    (2 : ZMod 8) * (signedWeight sgn (fun q => T.G₁.row j q * T.G₀.row i q) : ZMod 8) = 0

/-- Pure transversal logical `T^{⊗ k}` predicate: `sgn` balances all stabilizer shifts, each
logical row has signed weight `1 (mod 8)`, and all logical pairwise overlaps have signed weight
`0 (mod 4)`, so the diagonal Clifford correction vanishes identically. -/
structure IsPureLogicalT (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool) : Prop
    extends T.IsStabilizerBalanced sgn where
  /-- Each logical row has signed weight `1 (mod 8)`. -/
  logical_one : ∀ j : κ, (signedWeight sgn (T.G₁.row j) : ZMod 8) = 1
  /-- Each pair of distinct logical rows has `2 × signedWeight = 0 (mod 8)`. -/
  logical_pair_zero : ∀ j₁ j₂ : κ, j₁ ≠ j₂ →
    (2 : ZMod 8) * (signedWeight sgn (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8) = 0

/-- Pure transversal logical `(T†)^{⊗ k}` predicate: `sgn` balances all stabilizer shifts, each
logical row has signed weight `7 (mod 8)`, and all logical pairwise overlaps have signed weight
`0 (mod 4)`. -/
structure IsPureLogicalTDag (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool) : Prop
    extends T.IsStabilizerBalanced sgn where
  /-- Each logical row has signed weight `7 (mod 8)`. -/
  logical_seven : ∀ j : κ, (signedWeight sgn (T.G₁.row j) : ZMod 8) = 7
  /-- Each pair of distinct logical rows has `2 × signedWeight = 0 (mod 8)`. -/
  logical_pair_zero : ∀ j₁ j₂ : κ, j₁ ≠ j₂ →
    (2 : ZMod 8) * (signedWeight sgn (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8) = 0

omit [DecidableEq ι] in
/-- Sufficient weight-divisibility condition for uniform `T^{⊗ n}` (`sgn = fun _ => true`) to be
stabilizer-balanced: `8 ∣ wt(g_i)`, `4 ∣ wt(g_{i₁} * g_{i₂})`, and `4 ∣ wt(f_j * g_i)`. -/
theorem isStabilizerBalanced_true_of_dvd (T : TriorthogonalMatrix κ σ ι)
    (h8 : ∀ i : σ, 8 ∣ hammingNorm (T.G₀.row i))
    (h4s : ∀ i₁ i₂ : σ, i₁ ≠ i₂ → 4 ∣ hammingNorm (fun q => T.G₀.row i₁ q * T.G₀.row i₂ q))
    (h4c : ∀ (j : κ) (i : σ), 4 ∣ hammingNorm (fun q => T.G₁.row j q * T.G₀.row i q)) :
    T.IsStabilizerBalanced (fun _ => true) where
  stab_zero i := by
    rw [signedWeight_true, Int.cast_natCast, ZMod.natCast_eq_zero_iff]
    exact h8 i
  stab_pair_zero i₁ i₂ hne := by
    rw [signedWeight_true, Int.cast_natCast]
    obtain ⟨d, hd⟩ := h4s i₁ i₂ hne
    rw [hd, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ZMod 8) * 4 = 0 by decide,
      zero_mul]
  cross_pair_zero j i := by
    rw [signedWeight_true, Int.cast_natCast]
    obtain ⟨d, hd⟩ := h4c j i
    rw [hd, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (2 : ZMod 8) * 4 = 0 by decide,
      zero_mul]

omit [DecidableEq ι] in
/-- **Master coset-weight formula for a stabilizer-balanced triorthogonal code**: for every logical
bitstring `a : κ → F2` and every `X`-stabilizer `x ∈ T.toCSSCode.C_X`, the signed weight of
`a ᵥ* G₁ + x` modulo `8` is independent of `x` and equals the sum of single logical signed weights
minus twice the sum of pairwise logical overlaps over `supp(a)`. -/
theorem signedWeight_add_zmod8 (T : TriorthogonalMatrix κ σ ι)
    {sgn : ι → Bool} (hbal : T.IsStabilizerBalanced sgn) (a : κ → F2) {x : ι → F2}
    (hx : x ∈ T.toCSSCode.C_X) :
    (signedWeight sgn (a ᵥ* T.G₁ + x) : ZMod 8) =
      (∑ j ∈ univ.filter fun j => a j = 1, (signedWeight sgn (T.G₁.row j) : ZMod 8)) -
      2 * (∑ p ∈ (univ.filter fun j => a j = 1).powersetCard 2,
        (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8)) := by
  classical
  rw [toCSSCode_C_X, LinearCode.mem_ofGenerator] at hx
  obtain ⟨b, rfl⟩ := hx
  let Sa : Finset κ := univ.filter fun j => a j = 1
  let Sb : Finset σ := univ.filter fun i => b i = 1
  let S₁ : Finset (κ ⊕ σ) := Sa.map ⟨Sum.inl, Sum.inl_injective⟩
  let S₀ : Finset (κ ⊕ σ) := Sb.map ⟨Sum.inr, Sum.inr_injective⟩
  let S : Finset (κ ⊕ σ) := S₁ ∪ S₀
  have hdisj : Disjoint S₁ S₀ := by
    rw [Finset.disjoint_left]
    intro u h1 h0
    obtain ⟨j, _, rfl⟩ := Finset.mem_map.1 h1
    obtain ⟨i, _, hi⟩ := Finset.mem_map.1 h0
    exact Sum.inl_ne_inr hi.symm
  have hvec : a ᵥ* T.G₁ + b ᵥ* T.G₀ = ∑ u ∈ S, Sum.elim T.G₁.row T.G₀.row u := by
    ext q
    rw [Finset.sum_apply, Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    simp only [Pi.add_apply, Matrix.vecMul, dotProduct, Function.Embedding.coeFn_mk,
      Sum.elim_inl, Sum.elim_inr, Matrix.row_apply]
    congr 1
    · rw [← Finset.sum_filter_add_sum_filter_not univ (fun j : κ => a j = 1)]
      have h1 : ∑ j ∈ Sa, a j * T.G₁ j q = ∑ j ∈ Sa, T.G₁ j q :=
        Finset.sum_congr rfl fun j hj => by rw [(Finset.mem_filter.1 hj).2, one_mul]
      have h0 : ∑ j ∈ univ.filter (fun j : κ => ¬ a j = 1), a j * T.G₁ j q = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have := (F2.eq_zero_or_eq_one (a j)).resolve_right (Finset.mem_filter.1 hj).2
          rw [this, zero_mul]
      rw [h1, h0, add_zero]
    · rw [← Finset.sum_filter_add_sum_filter_not univ (fun i : σ => b i = 1)]
      have h1 : ∑ i ∈ Sb, b i * T.G₀ i q = ∑ i ∈ Sb, T.G₀ i q :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.1 hi).2, one_mul]
      have h0 : ∑ i ∈ univ.filter (fun i : σ => ¬ b i = 1), b i * T.G₀ i q = 0 :=
        Finset.sum_eq_zero fun i hi => by
          have := (F2.eq_zero_or_eq_one (b i)).resolve_right (Finset.mem_filter.1 hi).2
          rw [this, zero_mul]
      rw [h1, h0, add_zero]
  rw [hvec, signedWeight, weightedSum_sum_zmod8]
  have htriple :
      (4 : ZMod 8) *
        (∑ t ∈ S.powersetCard 3,
          (weightedSum (fun q => signOfBool (sgn q))
            (fun q => ∏ u ∈ t, Sum.elim T.G₁.row T.G₀.row u q) : ZMod 8)) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    obtain ⟨u₁, u₂, u₃, h12, h13, h23, rfl⟩ :=
      Finset.card_eq_three.1 (Finset.mem_powersetCard.1 ht).2
    have hprod : (fun q => ∏ u ∈ ({u₁, u₂, u₃} : Finset (κ ⊕ σ)),
        Sum.elim T.G₁.row T.G₀.row u q) =
        fun q => Sum.elim T.G₁.row T.G₀.row u₁ q * Sum.elim T.G₁.row T.G₀.row u₂ q *
          Sum.elim T.G₁.row T.G₀.row u₃ q := by
      funext q
      rw [Finset.prod_insert (by simp [h12, h13]), Finset.prod_insert (by simp [h23]),
        Finset.prod_singleton, mul_assoc]
    change (4 : ZMod 8) * (signedWeight sgn _ : ZMod 8) = 0
    rw [hprod, four_mul_signedWeight_zmod8]
    obtain ⟨d, hd⟩ := T.even_triple_overlap u₁ u₂ u₃ h12 h13 h23
    rw [hd, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 8) * 2 = 0 by decide,
      zero_mul]
  rw [htriple, add_zero]
  have hsingle :
      (∑ u ∈ S, (weightedSum (fun q => signOfBool (sgn q)) (Sum.elim T.G₁.row T.G₀.row u) :
        ZMod 8)) =
        ∑ j ∈ Sa, (signedWeight sgn (T.G₁.row j) : ZMod 8) := by
    rw [Finset.sum_union hdisj, Finset.sum_map, Finset.sum_map]
    have h0 : ∑ i ∈ Sb,
        (weightedSum (fun q => signOfBool (sgn q)) (T.G₀.row i) : ZMod 8) = 0 :=
      Finset.sum_eq_zero fun i _ => hbal.stab_zero i
    simp only [Function.Embedding.coeFn_mk, Sum.elim_inl, Sum.elim_inr]
    rw [h0, add_zero]
    rfl
  have hpair :
      (2 : ZMod 8) *
        (∑ p ∈ S.powersetCard 2,
          (weightedSum (fun q => signOfBool (sgn q))
            (fun q => ∏ u ∈ p, Sum.elim T.G₁.row T.G₀.row u q) : ZMod 8)) =
      2 * (∑ p ∈ Sa.powersetCard 2,
        (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8)) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    have hsub : S₁.powersetCard 2 ⊆ S.powersetCard 2 :=
      Finset.powersetCard_mono Finset.subset_union_left
    rw [← Finset.sum_subset hsub]
    · rw [show S₁ = Sa.map ⟨Sum.inl, Sum.inl_injective⟩ from rfl, Finset.powersetCard_map,
        Finset.sum_map]
      refine Finset.sum_congr rfl fun p _ => ?_
      change (2 : ZMod 8) * (weightedSum (fun q => signOfBool (sgn q))
          (fun q => ∏ u ∈ p.map ⟨Sum.inl, Sum.inl_injective⟩,
            Sum.elim T.G₁.row T.G₀.row u q) : ZMod 8) =
        2 * (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8)
      simp only [signedWeight, Finset.prod_map, Function.Embedding.coeFn_mk, Sum.elim_inl]
    · intro p hpS hp1
      obtain ⟨u₁, u₂, h12, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hpS).2
      have hprod : (fun q => ∏ u ∈ ({u₁, u₂} : Finset (κ ⊕ σ)),
          Sum.elim T.G₁.row T.G₀.row u q) =
          fun q => Sum.elim T.G₁.row T.G₀.row u₁ q * Sum.elim T.G₁.row T.G₀.row u₂ q := by
        funext q
        rw [Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
      change (2 : ZMod 8) * (signedWeight sgn _ : ZMod 8) = 0
      rw [hprod]
      cases u₁ with
      | inl j₁ =>
        cases u₂ with
        | inl j₂ =>
          exfalso
          apply hp1
          rw [Finset.mem_powersetCard]
          refine ⟨?_, (Finset.mem_powersetCard.1 hpS).2⟩
          intro u hu
          have huS := (Finset.mem_powersetCard.1 hpS).1 hu
          rcases Finset.mem_union.1 huS with h1 | h0
          · exact h1
          · exfalso
            obtain ⟨i, _, hi⟩ := Finset.mem_map.1 h0
            simp only [Finset.mem_insert, Finset.mem_singleton] at hu
            rcases hu with rfl | rfl <;> exact Sum.inl_ne_inr hi.symm
        | inr i₂ => exact hbal.cross_pair_zero j₁ i₂
      | inr i₁ =>
        cases u₂ with
        | inl j₂ =>
          have hcomm : (fun q => T.G₀.row i₁ q * T.G₁.row j₂ q) =
              fun q => T.G₁.row j₂ q * T.G₀.row i₁ q := by
            funext q; exact mul_comm _ _
          have h := hbal.cross_pair_zero j₂ i₁
          rw [← hcomm] at h
          exact h
        | inr i₂ =>
          have hne : i₁ ≠ i₂ := fun h => h12 (congrArg Sum.inr h)
          exact hbal.stab_pair_zero i₁ i₂ hne
  rw [hsingle, hpair]

omit [DecidableEq ι] in
/-- Every logical row of a triorthogonal matrix has odd signed weight, so
`((signedWeight sgn (G₁.row j) : ZMod 8) - 1)` is even (`S`/`Z` Clifford phase). -/
theorem logicalS_factor_pow_four_eq_one (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool) (j : κ) :
    phase8 ((signedWeight sgn (T.G₁.row j) : ZMod 8) - 1) ^ 4 = 1 := by
  refine phase8_pow_four_of_even ?_
  have h4 := four_mul_signedWeight_zmod8 sgn (T.G₁.row j)
  have hodd : hammingNorm (T.G₁.row j) % 2 = 1 := T.odd_logical_weight j
  have h4w : (4 : ZMod 8) * (hammingNorm (T.G₁.row j) : ZMod 8) = 4 := by
    have hdiv : hammingNorm (T.G₁.row j) = 2 * (hammingNorm (T.G₁.row j) / 2) + 1 := by omega
    rw [hdiv]
    push_cast
    have h8 : (4 : ZMod 8) * 2 = 0 := by decide
    calc (4 : ZMod 8) * (2 * ((hammingNorm (T.G₁.row j) / 2 : ℕ) : ZMod 8) + 1)
        = (4 * 2) * ((hammingNorm (T.G₁.row j) / 2 : ℕ) : ZMod 8) + 4 := by ring
      _ = 4 := by rw [h8, zero_mul, zero_add]
  rw [h4w] at h4
  set z : ZMod 8 := (signedWeight sgn (T.G₁.row j) : ZMod 8) - 1
  have hz : (4 : ZMod 8) * z = 0 := by
    dsimp only [z]
    rw [mul_sub, mul_one, h4, sub_self]
  have hval : (4 * z.val) % 8 = 0 := by
    have : ((4 * z.val : ℕ) : ZMod 8) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hz]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 this)
  omega

omit [DecidableEq ι] in
/-- Every distinct pair of logical rows has even overlap, so
`-(2 * signedWeight sgn (G₁.row j₁ * G₁.row j₂))` is a multiple of `4` in `ZMod 8`
(`CZ` Clifford sign `±1`). -/
theorem logicalCZ_factor_sq_eq_one (T : TriorthogonalMatrix κ σ ι) (sgn : ι → Bool)
    {j₁ j₂ : κ} (hne : j₁ ≠ j₂) :
    phase8 (-(2 * (signedWeight sgn (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8))) ^ 2 =
      1 := by
  refine phase8_sq_of_four_dvd ?_
  have h2 : (2 : ZMod 8) * (-(2 * (signedWeight sgn
      (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8))) = 0 := by
    have heq : (2 : ZMod 8) * (-(2 * (signedWeight sgn
        (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8))) =
        -(4 * (signedWeight sgn (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8)) := by ring
    rw [heq, four_mul_signedWeight_zmod8]
    obtain ⟨d, hd⟩ := T.even_pairwise_overlap (Sum.inl j₁) (Sum.inl j₂)
      (fun h => hne (Sum.inl.inj h))
    have hd' : hammingNorm (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) = 2 * d := hd
    change -(4 * (hammingNorm (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8)) = 0
    rw [hd', Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, show (4 : ZMod 8) * 2 = 0 by decide,
      zero_mul, neg_zero]
  set z : ZMod 8 := -(2 * (signedWeight sgn (fun q => T.G₁.row j₁ q * T.G₁.row j₂ q) : ZMod 8))
  have hval : (2 * z.val) % 8 = 0 := by
    have : ((2 * z.val : ℕ) : ZMod 8) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, h2]
    exact Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).1 this)
  omega

/-- **General Bravyi–Haah transversal-`T` theorem** (Bravyi–Haah, PRA 86, 052329 (2012),
Theorem 1; Gottesman, Chapter 13): for ANY triorthogonal matrix `T` and stabilizer-balanced sign
assignment `sgn`, `Clifford.transversalSignedT sgn` acts diagonally on every logical basis state
`|a⟩ = T.logicalBasis a` as:
- global phase `e^{i signedTGlobalAngle(sgn)}`, times
- exact logical `T^{⊗ k}` phase `e^{i |a| π / 4}`, times
- single-qubit logical Clifford `S`/`Z` factors `∏_{a_j = 1} phase8 (Φ(f_j) - 1)`, times
- two-qubit logical Clifford `CZ` factors `∏_{a_{j₁} = a_{j₂} = 1} phase8 (-2 Φ(f_{j₁} * f_{j₂}))`.
-/
theorem transversalSignedT_mulVec_logicalBasis
    (T : TriorthogonalMatrix κ σ ι) {sgn : ι → Bool} (hbal : T.IsStabilizerBalanced sgn)
    (a : κ → F2) :
    Clifford.transversalSignedT sgn *ᵥ T.logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I) *
        (∏ j ∈ univ.filter fun j => a j = 1,
          phase8 ((signedWeight sgn (T.G₁.row j) : ZMod 8) - 1)) *
        (∏ p ∈ (univ.filter fun j => a j = 1).powersetCard 2,
          phase8 (-(2 * (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8))))) •
        T.logicalBasis a := by
  classical
  let Sa : Finset κ := univ.filter fun j => a j = 1
  have hcard : #Sa = hammingNorm a := by
    simp only [Sa, hammingNorm]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases F2.eq_zero_or_eq_one (a j) with h | h <;> simp [h]
  rw [Clifford.transversalSignedT_eq_diagonal]
  ext t
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [logicalBasis, CSSCode.cosetState]
  by_cases ht : t - a ᵥ* T.G₁ ∈ T.toCSSCode.C_X
  · simp only [ht, ↓reduceIte, mul_one]
    have hteq : t = a ᵥ* T.G₁ + (t - a ᵥ* T.G₁) := by abel
    rw [hteq, T.signedWeight_add_zmod8 hbal a ht]
    have hdecomp :
        (∑ j ∈ Sa, (signedWeight sgn (T.G₁.row j) : ZMod 8)) -
          2 * (∑ p ∈ Sa.powersetCard 2,
            (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8)) =
        (hammingNorm a : ZMod 8) +
          (∑ j ∈ Sa, ((signedWeight sgn (T.G₁.row j) : ZMod 8) - 1)) +
          (∑ p ∈ Sa.powersetCard 2,
            -(2 * (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8))) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hcard,
        Finset.sum_neg_distrib, ← Finset.mul_sum]
      ring
    rw [hdecomp, phase8_add, phase8_add, phase8_natCast, phase8_sum, phase8_sum]
    ring
  · rw [toCSSCode_C_X] at ht
    simp [ht]

/-- **Code-space preservation for stabilizer-balanced triorthogonal codes**:
`Clifford.transversalSignedT sgn` maps `T.toCSSCode.toStabCode.codeSpace` onto itself. -/
theorem map_codeSpace_transversalSignedT
    (T : TriorthogonalMatrix κ σ ι) {sgn : ι → Bool} (hbal : T.IsStabilizerBalanced sgn) :
    T.toCSSCode.toStabCode.codeSpace.map (Clifford.transversalSignedT sgn).mulVecLin =
      T.toCSSCode.toStabCode.codeSpace := by
  classical
  rw [← T.span_logicalBasis_eq_codeSpace, Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
    change Clifford.transversalSignedT sgn *ᵥ T.logicalBasis a ∈ _
    rw [T.transversalSignedT_mulVec_logicalBasis hbal a]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
  · rw [Submodule.span_le]
    rintro _ ⟨a, rfl⟩
    let c : ℂ :=
      Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I) *
        (∏ j ∈ univ.filter fun j => a j = 1,
          phase8 ((signedWeight sgn (T.G₁.row j) : ZMod 8) - 1)) *
        (∏ p ∈ (univ.filter fun j => a j = 1).powersetCard 2,
          phase8 (-(2 * (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8))))
    have hc : c ≠ 0 :=
      mul_ne_zero
        (mul_ne_zero (mul_ne_zero (Complex.exp_ne_zero _) (Complex.exp_ne_zero _))
          (Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _))
        (Finset.prod_ne_zero_iff.2 fun _ _ => Complex.exp_ne_zero _)
    have heig : (Clifford.transversalSignedT sgn).mulVecLin (T.logicalBasis a) =
        c • T.logicalBasis a :=
      T.transversalSignedT_mulVec_logicalBasis hbal a
    have hmem : c • T.logicalBasis a ∈
        Submodule.span ℂ ((Clifford.transversalSignedT sgn).mulVecLin ''
          Set.range T.logicalBasis) :=
      heig ▸ Submodule.subset_span ⟨T.logicalBasis a, ⟨a, rfl⟩, rfl⟩
    have hsmul := Submodule.smul_mem _ c⁻¹ hmem
    rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at hsmul

/-- **Pure transversal logical `T^{⊗ k}` theorem**: under `T.IsPureLogicalT sgn`, the diagonal
Clifford correction vanishes identically and `Clifford.transversalSignedT sgn` implements exact
transversal logical `T^{⊗ k}` (`e^{i |a| π / 4}`) on every logical basis state `|a⟩`. -/
theorem transversalT_logical (T : TriorthogonalMatrix κ σ ι)
    {sgn : ι → Bool} (hpure : T.IsPureLogicalT sgn) (a : κ → F2) :
    Clifford.transversalSignedT sgn *ᵥ T.logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        T.logicalBasis a := by
  classical
  rw [T.transversalSignedT_mulVec_logicalBasis hpure.toIsStabilizerBalanced a]
  have hS : ∏ j ∈ univ.filter fun j => a j = 1,
      phase8 ((signedWeight sgn (T.G₁.row j) : ZMod 8) - 1) = 1 :=
    Finset.prod_eq_one fun j _ => by rw [hpure.logical_one j, sub_self, phase8_zero]
  have hCZ : ∏ p ∈ (univ.filter fun j => a j = 1).powersetCard 2,
      phase8 (-(2 * (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8))) = 1 := by
    refine Finset.prod_eq_one fun p hp => ?_
    obtain ⟨j₁, j₂, h12, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hp).2
    have hprod : (fun q => ∏ j ∈ ({j₁, j₂} : Finset κ), T.G₁.row j q) =
        fun q => T.G₁.row j₁ q * T.G₁.row j₂ q := by
      funext q
      rw [Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
    rw [hprod, hpure.logical_pair_zero j₁ j₂ h12, neg_zero, phase8_zero]
  rw [hS, hCZ, mul_one, mul_one]

/-- **Pure transversal logical `(T†)^{⊗ k}` theorem**: under `T.IsPureLogicalTDag sgn`,
`Clifford.transversalSignedT sgn` implements exact transversal logical `(T†)^{⊗ k}`
(`e^{-i |a| π / 4}`) on every logical basis state `|a⟩`. -/
theorem transversalTDag_logical (T : TriorthogonalMatrix κ σ ι)
    {sgn : ι → Bool} (hpure : T.IsPureLogicalTDag sgn) (a : κ → F2) :
    Clifford.transversalSignedT sgn *ᵥ T.logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle sgn : ℂ) * Complex.I) *
        Complex.exp (-(hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        T.logicalBasis a := by
  classical
  let Sa : Finset κ := univ.filter fun j => a j = 1
  have hcard : #Sa = hammingNorm a := by
    simp only [Sa, hammingNorm]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rcases F2.eq_zero_or_eq_one (a j) with h | h <;> simp [h]
  rw [Clifford.transversalSignedT_eq_diagonal]
  ext t
  rw [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
  simp only [logicalBasis, CSSCode.cosetState]
  by_cases ht : t - a ᵥ* T.G₁ ∈ T.toCSSCode.C_X
  · simp only [ht, ↓reduceIte, mul_one]
    have hteq : t = a ᵥ* T.G₁ + (t - a ᵥ* T.G₁) := by abel
    rw [hteq, T.signedWeight_add_zmod8 hpure.toIsStabilizerBalanced a ht]
    have hpair0 : (2 : ZMod 8) * (∑ p ∈ Sa.powersetCard 2,
        (signedWeight sgn (fun q => ∏ j ∈ p, T.G₁.row j q) : ZMod 8)) = 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_eq_zero fun p hp => ?_
      obtain ⟨j₁, j₂, h12, rfl⟩ := Finset.card_eq_two.1 (Finset.mem_powersetCard.1 hp).2
      have hprod : (fun q => ∏ j ∈ ({j₁, j₂} : Finset κ), T.G₁.row j q) =
          fun q => T.G₁.row j₁ q * T.G₁.row j₂ q := by
        funext q
        rw [Finset.prod_insert (by simp [h12]), Finset.prod_singleton]
      rw [hprod, hpure.logical_pair_zero j₁ j₂ h12]
    have hsum7 : ∑ j ∈ Sa, (signedWeight sgn (T.G₁.row j) : ZMod 8) =
        (-(hammingNorm a : ℤ) : ZMod 8) := by
      rw [Finset.sum_congr rfl fun j _ => hpure.logical_seven j, Finset.sum_const, nsmul_eq_mul,
        hcard, show (7 : ZMod 8) = -1 by decide]
      push_cast
      ring
    rw [hpair0, sub_zero, hsum7, ← Int.cast_neg, phase8_intCast]
    congr 2
    push_cast
    ring
  · rw [toCSSCode_C_X] at ht
    simp [ht]

end Hilbert

end TriorthogonalMatrix

/-! ### Part 3: Explicit Infinite Bravyi–Haah `[[6m + 8, 2m, 2]]` Family -/

/-- The `6m + 8` physical qubits of the `m`-th Bravyi–Haah magic-state distillation code
`[[6m + 8, 2m, 2]]`: `2m` triples `(Fin (2 * m) × Fin 3)` plus `8` core qubits `Fin 8`. -/
abbrev BHQubit (m : ℕ) : Type := (Fin (2 * m) × Fin 3) ⊕ Fin 8

/-- The `2m` logical rows `G₁` of the Bravyi–Haah `[[6m + 8, 2m, 2]]` triorthogonal matrix:
row `i` equals `(1, 1, 1)` on triple `i`, `0` on all other triples, and `(1, 1, 1, 1, 0, 0, 0, 0)`
on the `8` core qubits (Bravyi–Haah, PRA 86, 052329 (2012), Section III). -/
def bhG₁ (m : ℕ) : Matrix (Fin (2 * m)) (BHQubit m) F2 :=
  Matrix.of fun i q =>
    match q with
    | Sum.inl (j, _) => if i = j then 1 else 0
    | Sum.inr d => if d.val < 4 then 1 else 0

/-- The `3` stabilizer rows `G₀` of the Bravyi–Haah `[[6m + 8, 2m, 2]]` triorthogonal matrix:
- row `0`: `(1, 1, 0)` on every triple and `(1, 1, 0, 0, 1, 1, 0, 0)` on `Fin 8`,
- row `1`: `(1, 0, 1)` on every triple and `(1, 0, 1, 0, 1, 0, 1, 0)` on `Fin 8`,
- row `2`: `(0, 0, 0)` on every triple and `(1, 1, 1, 1, 1, 1, 1, 1)` on `Fin 8`. -/
def bhG₀ (m : ℕ) : Matrix (Fin 3) (BHQubit m) F2 :=
  Matrix.of fun r q =>
    match r, q with
    | ⟨0, _⟩, Sum.inl (_, t) => if t = 2 then 0 else 1
    | ⟨0, _⟩, Sum.inr d => if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0
    | ⟨1, _⟩, Sum.inl (_, t) => if t = 1 then 0 else 1
    | ⟨1, _⟩, Sum.inr d => if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0
    | ⟨2, _⟩, Sum.inl _ => 0
    | ⟨2, _⟩, Sum.inr _ => 1

private theorem bhG₁_inl (m : ℕ) (i j : Fin (2 * m)) (t : Fin 3) :
    bhG₁ m i (Sum.inl (j, t)) = if i = j then 1 else 0 := rfl

private theorem bhG₁_inr (m : ℕ) (i : Fin (2 * m)) (d : Fin 8) :
    bhG₁ m i (Sum.inr d) = if d.val < 4 then 1 else 0 := rfl

private theorem bhG₀_zero_inr (m : ℕ) (d : Fin 8) :
    bhG₀ m 0 (Sum.inr d) = if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0 := rfl

private theorem bhG₀_one_inr (m : ℕ) (d : Fin 8) :
    bhG₀ m 1 (Sum.inr d) = if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0 := rfl

private theorem bhG₀_two_inr (m : ℕ) (d : Fin 8) : bhG₀ m 2 (Sum.inr d) = 1 := rfl

/-- Per-qubit `T / T†` sign assignment for `bravyiHaah m`: uniform `T†` (`false`) on all
`6m + 8` qubits when `m` is odd, and `T` (`true`) on core qubits `4, 5, 6, 7` (with `T†` on the
remaining `6m + 4` qubits) when `m` is even. -/
def bhSign (m : ℕ) : BHQubit m → Bool
  | Sum.inl _ => false
  | Sum.inr d => if m % 2 = 0 ∧ 4 ≤ d.val then true else false

/-- For odd `m`, `bhSign m` is identically `false` (uniform `(T†)^{⊗ (6m + 8)}`). -/
theorem bhSign_of_odd {m : ℕ} (hm : m % 2 = 1) : bhSign m = fun _ => false := by
  funext q
  cases q with
  | inl _ => rfl
  | inr d => simp [bhSign, hm]

private theorem hammingNorm_bh (m : ℕ) (v : BHQubit m → F2) :
    hammingNorm v =
      (∑ j : Fin (2 * m), ∑ t : Fin 3, (v (Sum.inl (j, t))).val) +
      ∑ d : Fin 8, (v (Sum.inr d)).val := by
  rw [hammingNorm_eq_sum_val', Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem signedWeight_bh (m : ℕ) (v : BHQubit m → F2) :
    signedWeight (bhSign m) v =
      (∑ j : Fin (2 * m), ∑ t : Fin 3,
        signOfBool (bhSign m (Sum.inl (j, t))) * ((v (Sum.inl (j, t))).val : ℤ)) +
      ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) * ((v (Sum.inr d)).val : ℤ) := by
  rw [signedWeight, weightedSum, Fintype.sum_sum_type, Fintype.sum_prod_type]

private theorem fin3_cases (r : Fin 3) : r = 0 ∨ r = 1 ∨ r = 2 := by
  revert r
  decide

private theorem bh_linearIndependent (m : ℕ) :
    LinearIndependent F2 (Sum.elim (bhG₁ m).row (bhG₀ m).row) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hpt : ∀ q : BHQubit m,
      (∑ j : Fin (2 * m), c (Sum.inl j) * bhG₁ m j q) +
      (c (Sum.inr 0) * bhG₀ m 0 q + c (Sum.inr 1) * bhG₀ m 1 q + c (Sum.inr 2) * bhG₀ m 2 q) =
        0 := by
    intro q
    have hq := congrFun hc q
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Matrix.row_apply, Fin.sum_univ_three] at hq
    exact hq
  have hb2 : c (Sum.inr 2) = 0 := by
    have h7 := hpt (Sum.inr 7)
    have hf : ∀ j : Fin (2 * m), bhG₁ m j (Sum.inr 7) = 0 := fun _ => rfl
    simp only [hf, mul_zero, Finset.sum_const_zero, zero_add] at h7
    have hg0 : bhG₀ m 0 (Sum.inr 7) = 0 := rfl
    have hg1 : bhG₀ m 1 (Sum.inr 7) = 0 := rfl
    have hg2 : bhG₀ m 2 (Sum.inr 7) = 1 := rfl
    rw [hg0, hg1, hg2] at h7
    simpa using h7
  have hb0 : c (Sum.inr 0) = 0 := by
    have h5 := hpt (Sum.inr 5)
    have hf : ∀ j : Fin (2 * m), bhG₁ m j (Sum.inr 5) = 0 := fun _ => rfl
    simp only [hf, mul_zero, Finset.sum_const_zero, zero_add, hb2, zero_mul, add_zero] at h5
    have hg0 : bhG₀ m 0 (Sum.inr 5) = 1 := rfl
    have hg1 : bhG₀ m 1 (Sum.inr 5) = 0 := rfl
    rw [hg0, hg1] at h5
    simpa using h5
  have hb1 : c (Sum.inr 1) = 0 := by
    have h6 := hpt (Sum.inr 6)
    have hf : ∀ j : Fin (2 * m), bhG₁ m j (Sum.inr 6) = 0 := fun _ => rfl
    simp only [hf, mul_zero, Finset.sum_const_zero, zero_add, hb2, hb0, zero_mul, add_zero] at h6
    have hg1 : bhG₀ m 1 (Sum.inr 6) = 1 := rfl
    rw [hg1] at h6
    simpa using h6
  intro u
  cases u with
  | inr r =>
    rcases fin3_cases r with rfl | rfl | rfl
    · exact hb0
    · exact hb1
    · exact hb2
  | inl j =>
    have hj := hpt (Sum.inl (j, 0))
    rw [hb0, hb1, hb2] at hj
    simp only [zero_mul, add_zero] at hj
    rw [Finset.sum_eq_single j] at hj
    · simpa [bhG₁] using hj
    · intro j' _ hne
      simp [bhG₁, hne]
    · intro habs
      exact absurd (Finset.mem_univ j) habs

private theorem bh_hammingNorm_G₁ (m : ℕ) (i : Fin (2 * m)) :
    hammingNorm ((bhG₁ m).row i) = 7 := by
  rw [hammingNorm_bh]
  have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3, ((bhG₁ m).row i (Sum.inl (j, t))).val = 3 := by
    rw [Finset.sum_eq_single i]
    · simp [bhG₁, show (1 : F2).val = 1 from rfl]
    · intro j _ hne
      simp [bhG₁, hne.symm]
    · intro habs; exact absurd (Finset.mem_univ i) habs
  have h2 : ∑ d : Fin 8, ((bhG₁ m).row i (Sum.inr d)).val = 4 := by
    change ∑ d : Fin 8, (if d.val < 4 then (1 : F2) else 0).val = 4
    decide
  rw [h1, h2]

private theorem bh_hammingNorm_G₀ (m : ℕ) (r : Fin 3) :
    hammingNorm ((bhG₀ m).row r) = if r = 2 then 8 else 4 * m + 4 := by
  rw [hammingNorm_bh]
  rcases fin3_cases r with rfl | rfl | rfl
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3, ((bhG₀ m).row 0 (Sum.inl (j, t))).val = 4 * m := by
      have hinner : ∀ j : Fin (2 * m),
          ∑ t : Fin 3, ((bhG₀ m).row 0 (Sum.inl (j, t))).val = 2 := fun _ => by
        change ∑ t : Fin 3, (if t = 2 then (0 : F2) else 1).val = 2
        decide
      rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h2 : ∑ d : Fin 8, ((bhG₀ m).row 0 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0).val = 4
      decide
    rw [h1, h2]
    simp
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3, ((bhG₀ m).row 1 (Sum.inl (j, t))).val = 4 * m := by
      have hinner : ∀ j : Fin (2 * m),
          ∑ t : Fin 3, ((bhG₀ m).row 1 (Sum.inl (j, t))).val = 2 := fun _ => by
        change ∑ t : Fin 3, (if t = 1 then (0 : F2) else 1).val = 2
        decide
      rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h2 : ∑ d : Fin 8, ((bhG₀ m).row 1 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0).val = 4
      decide
    rw [h1, h2]
    simp
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3, ((bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8, ((bhG₀ m).row 2 (Sum.inr d)).val = 8 := by
      change ∑ _d : Fin 8, (1 : F2).val = 8
      decide
    rw [h1, h2]
    simp

private theorem bh_pair_G₁_G₁ (m : ℕ) {i₁ i₂ : Fin (2 * m)} (hne : i₁ ≠ i₂) :
    hammingNorm (fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q) = 4 := by
  rw [hammingNorm_bh]
  have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
      ((bhG₁ m).row i₁ (Sum.inl (j, t)) * (bhG₁ m).row i₂ (Sum.inl (j, t))).val = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    simp only [Matrix.row_apply, bhG₁, Matrix.of_apply]
    by_cases h1 : i₁ = j
    · subst h1; simp [hne.symm]
    · simp [h1]
  have h2 : ∑ d : Fin 8,
      ((bhG₁ m).row i₁ (Sum.inr d) * (bhG₁ m).row i₂ (Sum.inr d)).val = 4 := by
    change ∑ d : Fin 8,
      ((if d.val < 4 then (1 : F2) else 0) * (if d.val < 4 then (1 : F2) else 0)).val = 4
    decide
  rw [h1, h2, zero_add]

private theorem bh_pair_G₁_G₀ (m : ℕ) (i : Fin (2 * m)) (r : Fin 3) :
    hammingNorm (fun q => (bhG₁ m).row i q * (bhG₀ m).row r q) = 4 := by
  rw [hammingNorm_bh]
  rcases fin3_cases r with rfl | rfl | rfl
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 0 (Sum.inl (j, t))).val = 2 := by
      rw [Finset.sum_eq_single i]
      · change ∑ t : Fin 3, ((if i = i then (1 : F2) else 0) * (if t = 2 then 0 else 1)).val = 2
        simp only [↓reduceIte, one_mul]
        decide
      · intro j _ hne; simp [bhG₁, hne.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 0 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0)).val = 2
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t))).val = 2 := by
      rw [Finset.sum_eq_single i]
      · change ∑ t : Fin 3, ((if i = i then (1 : F2) else 0) * (if t = 1 then 0 else 1)).val = 2
        simp only [↓reduceIte, one_mul]
        decide
      · intro j _ hne; simp [bhG₁, hne.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val = 2
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) * 1).val = 4
      decide
    rw [h1, h2, zero_add]

private theorem bh_pair_G₀_G₀ (m : ℕ) {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) :
    2 ∣ hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q) := by
  rw [hammingNorm_bh]
  rcases fin3_cases r₁ with rfl | rfl | rfl <;>
    rcases fin3_cases r₂ with rfl | rfl | rfl <;> try exact absurd rfl hne
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t))).val = 2 * m := by
      have hinner : ∀ j : Fin (2 * m), ∑ t : Fin 3,
          ((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t))).val = 1 := fun _ => by
        change ∑ t : Fin 3, ((if t = 2 then (0 : F2) else 1) * (if t = 1 then 0 else 1)).val = 1
        decide
      rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h2 : ∑ d : Fin 8,
        ((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val = 2
      decide
    rw [h1, h2]; exact ⟨m + 1, by omega⟩
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, ((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) * 1).val = 4
      decide
    rw [h1, h2]; decide
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₀ m).row 1 (Sum.inl (j, t)) * (bhG₀ m).row 0 (Sum.inl (j, t))).val = 2 * m := by
      have hinner : ∀ j : Fin (2 * m), ∑ t : Fin 3,
          ((bhG₀ m).row 1 (Sum.inl (j, t)) * (bhG₀ m).row 0 (Sum.inl (j, t))).val = 1 := fun _ => by
        change ∑ t : Fin 3, ((if t = 1 then (0 : F2) else 1) * (if t = 2 then 0 else 1)).val = 1
        decide
      rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring
    have h2 : ∑ d : Fin 8,
        ((bhG₀ m).row 1 (Sum.inr d) * (bhG₀ m).row 0 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0)).val = 2
      decide
    rw [h1, h2]; exact ⟨m + 1, by omega⟩
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₀ m).row 1 (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₀ m).row 1 (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, ((if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0) * 1).val = 4
      decide
    rw [h1, h2]; decide
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₀ m).row 2 (Sum.inl (j, t)) * (bhG₀ m).row 0 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₀ m).row 2 (Sum.inr d) * (bhG₀ m).row 0 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, (1 * (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0)).val = 4
      decide
    rw [h1, h2]; decide
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₀ m).row 2 (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₀ m).row 2 (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, (1 * (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0)).val = 4
      decide
    rw [h1, h2]; decide

private theorem bh_even_pairwise (m : ℕ) (a b : Fin (2 * m) ⊕ Fin 3) (hab : a ≠ b) :
    2 ∣ hammingNorm (fun q =>
      Sum.elim (bhG₁ m).row (bhG₀ m).row a q * Sum.elim (bhG₁ m).row (bhG₀ m).row b q) := by
  cases a with
  | inl i₁ =>
    cases b with
    | inl i₂ =>
      change 2 ∣ hammingNorm (fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q)
      rw [bh_pair_G₁_G₁ m (fun h => hab (congrArg Sum.inl h))]
      decide
    | inr r =>
      change 2 ∣ hammingNorm (fun q => (bhG₁ m).row i₁ q * (bhG₀ m).row r q)
      rw [bh_pair_G₁_G₀ m i₁ r]
      decide
  | inr r₁ =>
    cases b with
    | inl i₂ =>
      have hcomm : (fun q => (bhG₀ m).row r₁ q * (bhG₁ m).row i₂ q) =
          fun q => (bhG₁ m).row i₂ q * (bhG₀ m).row r₁ q := by
        funext q; exact mul_comm _ _
      change 2 ∣ hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₁ m).row i₂ q)
      rw [hcomm, bh_pair_G₁_G₀ m i₂ r₁]
      decide
    | inr r₂ =>
      exact bh_pair_G₀_G₀ m (fun h => hab (congrArg Sum.inr h))

private theorem bh_triple_G₁_G₀_G₀ (m : ℕ) (i : Fin (2 * m)) {r₁ r₂ : Fin 3} (hne : r₁ ≠ r₂) :
    hammingNorm (fun q => (bhG₁ m).row i q * (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q) = 2 := by
  rw [hammingNorm_bh]
  rcases fin3_cases r₁ with rfl | rfl | rfl <;>
    rcases fin3_cases r₂ with rfl | rfl | rfl <;> try exact absurd rfl hne
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 0 (Sum.inl (j, t)) *
          (bhG₀ m).row 1 (Sum.inl (j, t))).val = 1 := by
      rw [Finset.sum_eq_single i]
      · change ∑ t : Fin 3, ((if i = i then (1 : F2) else 0) * (if t = 2 then 0 else 1) *
          (if t = 1 then 0 else 1)).val = 1
        simp only [↓reduceIte, one_mul]
        decide
      · intro j _ h; simp [bhG₁, h.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 0 (Sum.inr d) *
          (bhG₀ m).row 1 (Sum.inr d)).val = 1 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0) *
        (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val = 1
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 0 (Sum.inl (j, t)) *
          (bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 0 (Sum.inr d) *
          (bhG₀ m).row 2 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0) * 1).val = 2
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t)) *
          (bhG₀ m).row 0 (Sum.inl (j, t))).val = 1 := by
      rw [Finset.sum_eq_single i]
      · change ∑ t : Fin 3, ((if i = i then (1 : F2) else 0) * (if t = 1 then 0 else 1) *
          (if t = 2 then 0 else 1)).val = 1
        simp only [↓reduceIte, one_mul]
        decide
      · intro j _ h; simp [bhG₁, h.symm]
      · intro habs; exact absurd (Finset.mem_univ i) habs
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d) *
          (bhG₀ m).row 0 (Sum.inr d)).val = 1 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0) *
        (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0)).val = 1
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t)) *
          (bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d) *
          (bhG₀ m).row 2 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0) * 1).val = 2
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t)) *
          (bhG₀ m).row 0 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d) *
          (bhG₀ m).row 0 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) * 1 *
        (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0)).val = 2
      decide
    rw [h1, h2]
  · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((bhG₁ m).row i (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t)) *
          (bhG₀ m).row 1 (Sum.inl (j, t))).val = 0 := by
      simp [bhG₀]
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d) *
          (bhG₀ m).row 1 (Sum.inr d)).val = 2 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) * 1 *
        (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val = 2
      decide
    rw [h1, h2]

private theorem bh_triple_G₁_G₁_any (m : ℕ) {i₁ i₂ : Fin (2 * m)} (h12 : i₁ ≠ i₂)
    (c : Fin (2 * m) ⊕ Fin 3) :
    2 ∣ hammingNorm (fun q =>
      (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q * Sum.elim (bhG₁ m).row (bhG₀ m).row c q) := by
  rw [hammingNorm_bh]
  have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
      ((bhG₁ m).row i₁ (Sum.inl (j, t)) * (bhG₁ m).row i₂ (Sum.inl (j, t)) *
        Sum.elim (bhG₁ m).row (bhG₀ m).row c (Sum.inl (j, t))).val = 0 := by
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun t _ => ?_
    simp only [Matrix.row_apply, bhG₁, Matrix.of_apply]
    by_cases h1 : i₁ = j
    · subst h1; simp [h12.symm]
    · simp [h1]
  rw [h1, zero_add]
  cases c with
  | inl i₃ =>
    have h2 : ∑ d : Fin 8,
        ((bhG₁ m).row i₁ (Sum.inr d) * (bhG₁ m).row i₂ (Sum.inr d) *
          Sum.elim (bhG₁ m).row (bhG₀ m).row (Sum.inl i₃) (Sum.inr d)).val = 4 := by
      change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
        (if d.val < 4 then (1 : F2) else 0) * (if d.val < 4 then (1 : F2) else 0)).val = 4
      decide
    rw [h2]; decide
  | inr r =>
    rcases fin3_cases r with rfl | rfl | rfl
    · have h2 : ∑ d : Fin 8,
          ((bhG₁ m).row i₁ (Sum.inr d) * (bhG₁ m).row i₂ (Sum.inr d) *
            Sum.elim (bhG₁ m).row (bhG₀ m).row (Sum.inr 0) (Sum.inr d)).val = 2 := by
        change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
          (if d.val < 4 then (1 : F2) else 0) *
          (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0)).val = 2
        decide
      rw [h2]
    · have h2 : ∑ d : Fin 8,
          ((bhG₁ m).row i₁ (Sum.inr d) * (bhG₁ m).row i₂ (Sum.inr d) *
            Sum.elim (bhG₁ m).row (bhG₀ m).row (Sum.inr 1) (Sum.inr d)).val = 2 := by
        change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
          (if d.val < 4 then (1 : F2) else 0) *
          (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val = 2
        decide
      rw [h2]
    · have h2 : ∑ d : Fin 8,
          ((bhG₁ m).row i₁ (Sum.inr d) * (bhG₁ m).row i₂ (Sum.inr d) *
            Sum.elim (bhG₁ m).row (bhG₀ m).row (Sum.inr 2) (Sum.inr d)).val = 4 := by
        change ∑ d : Fin 8, ((if d.val < 4 then (1 : F2) else 0) *
          (if d.val < 4 then (1 : F2) else 0) * 1).val = 4
        decide
      rw [h2]; decide

private theorem bh_triple_G₀_G₀_G₀ (m : ℕ) {r₁ r₂ r₃ : Fin 3}
    (h12 : r₁ ≠ r₂) (h13 : r₁ ≠ r₃) (h23 : r₂ ≠ r₃) :
    hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q * (bhG₀ m).row r₃ q) = 2 := by
  have hperm : ∀ q : BHQubit m,
      (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q * (bhG₀ m).row r₃ q =
        (bhG₀ m).row 0 q * (bhG₀ m).row 1 q * (bhG₀ m).row 2 q := by
    intro q
    rcases fin3_cases r₁ with rfl | rfl | rfl <;> rcases fin3_cases r₂ with rfl | rfl | rfl <;>
      rcases fin3_cases r₃ with rfl | rfl | rfl <;>
      first | exact absurd rfl h12 | exact absurd rfl h13 | exact absurd rfl h23 | ring
  simp_rw [hperm]
  rw [hammingNorm_bh]
  have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
      ((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t)) *
        (bhG₀ m).row 2 (Sum.inl (j, t))).val = 0 := by
    simp [bhG₀]
  have h2 : ∑ d : Fin 8,
      ((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d) *
        (bhG₀ m).row 2 (Sum.inr d)).val = 2 := by
    change ∑ d : Fin 8, ((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) *
      (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0) * 1).val = 2
    decide
  rw [h1, h2, zero_add]

private theorem bh_even_triple (m : ℕ) (a b c : Fin (2 * m) ⊕ Fin 3)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    2 ∣ hammingNorm (fun q =>
      Sum.elim (bhG₁ m).row (bhG₀ m).row a q *
      Sum.elim (bhG₁ m).row (bhG₀ m).row b q *
      Sum.elim (bhG₁ m).row (bhG₀ m).row c q) := by
  cases a with
  | inl i₁ =>
    cases b with
    | inl i₂ => exact bh_triple_G₁_G₁_any m (fun h => hab (congrArg Sum.inl h)) c
    | inr r₂ =>
      cases c with
      | inl i₃ =>
        have hcomm : (fun q => (bhG₁ m).row i₁ q * (bhG₀ m).row r₂ q * (bhG₁ m).row i₃ q) =
            fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₃ q * (bhG₀ m).row r₂ q := by
          funext q; ring
        change 2 ∣ hammingNorm (fun q => (bhG₁ m).row i₁ q * (bhG₀ m).row r₂ q *
          (bhG₁ m).row i₃ q)
        rw [hcomm]
        exact bh_triple_G₁_G₁_any m (fun h => hac (congrArg Sum.inl h)) (Sum.inr r₂)
      | inr r₃ =>
        change 2 ∣ hammingNorm (fun q => (bhG₁ m).row i₁ q * (bhG₀ m).row r₂ q *
          (bhG₀ m).row r₃ q)
        rw [bh_triple_G₁_G₀_G₀ m i₁ (fun h => hbc (congrArg Sum.inr h))]
  | inr r₁ =>
    cases b with
    | inl i₂ =>
      cases c with
      | inl i₃ =>
        have hcomm : (fun q => (bhG₀ m).row r₁ q * (bhG₁ m).row i₂ q * (bhG₁ m).row i₃ q) =
            fun q => (bhG₁ m).row i₂ q * (bhG₁ m).row i₃ q * (bhG₀ m).row r₁ q := by
          funext q; ring
        change 2 ∣ hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₁ m).row i₂ q *
          (bhG₁ m).row i₃ q)
        rw [hcomm]
        exact bh_triple_G₁_G₁_any m (fun h => hbc (congrArg Sum.inl h)) (Sum.inr r₁)
      | inr r₃ =>
        have hcomm : (fun q => (bhG₀ m).row r₁ q * (bhG₁ m).row i₂ q * (bhG₀ m).row r₃ q) =
            fun q => (bhG₁ m).row i₂ q * (bhG₀ m).row r₁ q * (bhG₀ m).row r₃ q := by
          funext q; ring
        change 2 ∣ hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₁ m).row i₂ q *
          (bhG₀ m).row r₃ q)
        rw [hcomm, bh_triple_G₁_G₀_G₀ m i₂ (fun h => hac (congrArg Sum.inr h))]
    | inr r₂ =>
      cases c with
      | inl i₃ =>
        have hcomm : (fun q => (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q * (bhG₁ m).row i₃ q) =
            fun q => (bhG₁ m).row i₃ q * (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q := by
          funext q; ring
        change 2 ∣ hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q *
          (bhG₁ m).row i₃ q)
        rw [hcomm, bh_triple_G₁_G₀_G₀ m i₃ (fun h => hab (congrArg Sum.inr h))]
      | inr r₃ =>
        change 2 ∣ hammingNorm (fun q => (bhG₀ m).row r₁ q * (bhG₀ m).row r₂ q *
          (bhG₀ m).row r₃ q)
        rw [bh_triple_G₀_G₀_G₀ m (fun h => hab (congrArg Sum.inr h))
          (fun h => hac (congrArg Sum.inr h)) (fun h => hbc (congrArg Sum.inr h))]

/-- The explicit Bravyi–Haah triorthogonal matrix for all `m : ℕ` (`k = 2m`, `n = 6m + 8`). -/
def bravyiHaahTriorthogonal (m : ℕ) :
    TriorthogonalMatrix (Fin (2 * m)) (Fin 3) (BHQubit m) where
  G₁ := bhG₁ m
  G₀ := bhG₀ m
  linearIndependent := bh_linearIndependent m
  even_stabilizer_weight r := by
    rw [bh_hammingNorm_G₀]
    split_ifs
    · decide
    · exact ⟨2 * m + 2, by omega⟩
  odd_logical_weight i := by
    rw [bh_hammingNorm_G₁]
  even_pairwise_overlap := bh_even_pairwise m
  even_triple_overlap := bh_even_triple m

@[simp] theorem bravyiHaahTriorthogonal_G₁ (m : ℕ) : (bravyiHaahTriorthogonal m).G₁ = bhG₁ m :=
  rfl

@[simp] theorem bravyiHaahTriorthogonal_G₀ (m : ℕ) : (bravyiHaahTriorthogonal m).G₀ = bhG₀ m :=
  rfl

/-- The explicit infinite Bravyi–Haah `[[6m + 8, 2m, 2]]` CSS magic-state distillation code
family (Bravyi–Haah, PRA 86, 052329 (2012), Section III).

Error Correction Zoo: <https://errorcorrectionzoo.org/c/small_triorthogonal> -/
def bravyiHaah (m : ℕ) : CSSCode (BHQubit m) :=
  (bravyiHaahTriorthogonal m).toCSSCode

/-- The transversal signed `T / T†` unitary implementing exact logical `T^{⊗ (2m)}` on
`bravyiHaah m` with zero Clifford correction. -/
noncomputable def bravyiHaahTransversalT (m : ℕ) :
    Matrix (BHQubit m → F2) (BHQubit m → F2) ℂ :=
  Clifford.transversalSignedT (bhSign m)

/-- `bravyiHaah m` lives on `6m + 8` physical qubits. -/
theorem bravyiHaah_card (m : ℕ) : Fintype.card (BHQubit m) = 6 * m + 8 := by
  simp only [BHQubit, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- `bravyiHaah m` encodes exactly `2m` logical qubits. -/
theorem bravyiHaah_numLogical (m : ℕ) : (bravyiHaah m).toStabCode.numLogical = 2 * m := by
  simpa [bravyiHaah] using (bravyiHaahTriorthogonal m).numLogical_eq

/-- Every single-qubit `Z` error is detected by the `X`-stabilizers of `bravyiHaah m`, so
`d_Z ≥ 2`. -/
theorem bravyiHaah_zDistGE_two (m : ℕ) : (bravyiHaah m).ZDistGE 2 := by
  intro z hz hlt
  have hle : hammingNorm z ≤ 1 := Nat.lt_succ_iff.1 hlt
  rcases eq_zero_or_exists_eq_single_of_hammingNorm_le_one hle with rfl | ⟨q, c, rfl⟩
  · exact (bravyiHaah m).C_Z.zero_mem
  · rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · simp [(bravyiHaah m).C_Z.zero_mem]
    · exfalso
      have hdot : ∀ r : Fin 3, (bhG₀ m).row r q = 0 := fun r => by
        have h := LinearCode.mem_dual.1 hz ((bhG₀ m).row r)
          (LinearCode.row_mem_ofGenerator (bhG₀ m) r)
        simpa [dotProduct, Pi.single_apply] using h
      cases q with
      | inl p =>
        obtain ⟨j, t⟩ := p
        rcases fin3_cases t with rfl | rfl | rfl
        · exact one_ne_zero (hdot 0)
        · exact one_ne_zero (hdot 0)
        · exact one_ne_zero (hdot 1)
      | inr d =>
        exact one_ne_zero (hdot 2)

/-- For every `m ≥ 1`, `bravyiHaah m` has exact `Z`-distance `2`. -/
theorem bravyiHaah_zDistance (m : ℕ) (hm : 1 ≤ m) : (bravyiHaah m).zDistance = 2 := by
  refine le_antisymm ?_ (CSSCode.le_zDistance_iff.2 (bravyiHaah_zDistGE_two m))
  let z₀ : BHQubit m → F2 := Pi.single (Sum.inr 0) 1 + Pi.single (Sum.inr 4) 1
  have hz₀_mem : z₀ ∈ (bravyiHaah m).C_X.dual := by
    rw [bravyiHaah, TriorthogonalMatrix.toCSSCode_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    ext r
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, z₀, Pi.add_apply, mul_add,
      Finset.sum_add_distrib, Pi.single_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rcases fin3_cases r with rfl | rfl | rfl <;>
      simp only [bravyiHaahTriorthogonal_G₀, bhG₀_zero_inr, bhG₀_one_inr, bhG₀_two_inr] <;>
      decide
  have hz₀_not : z₀ ∉ (bravyiHaah m).C_Z := by
    intro hmem
    have hf0 : (bhG₁ m).row ⟨0, by omega⟩ ∈ (bravyiHaah m).C_Z.dual := by
      rw [bravyiHaah, TriorthogonalMatrix.toCSSCode_dual_C_Z]
      exact LinearCode.row_mem_ofGenerator (bravyiHaahTriorthogonal m).fullMatrix
        (Sum.inl ⟨0, by omega⟩)
    have h0 := LinearCode.mem_dual.1 hf0 z₀ hmem
    have h1 : z₀ ⬝ᵥ (bhG₁ m).row ⟨0, by omega⟩ = 1 := by
      simp only [dotProduct, z₀, Pi.add_apply, add_mul, Finset.sum_add_distrib, Pi.single_apply,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rfl
    rw [h1] at h0
    exact one_ne_zero h0
  have hw : hammingNorm z₀ = 2 := by
    have hne : (Sum.inr 0 : BHQubit m) ≠ Sum.inr 4 := Sum.inr_injective.ne (by decide)
    have hsupp : (univ.filter fun q : BHQubit m => z₀ q ≠ 0) =
        {Sum.inr 0, Sum.inr 4} := by
      ext q
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, z₀, Pi.add_apply, Pi.single_apply]
      by_cases h0 : q = Sum.inr 0
      · subst h0; simp [hne]
      · by_cases h4 : q = Sum.inr 4
        · subst h4; simp [hne.symm]
        · simp [h0, h4]
    rw [hammingNorm, hsupp, Finset.card_pair hne]
  have hle : (bravyiHaah m).zDistance ≤ (hammingNorm z₀ : ℕ∞) :=
    iInf_le (fun z : {z : BHQubit m → F2 // z ∈ (bravyiHaah m).C_X.dual ∧ z ∉ (bravyiHaah m).C_Z} =>
      (hammingNorm z.val : ℕ∞)) ⟨z₀, hz₀_mem, hz₀_not⟩
  simpa [hw] using hle

private theorem rm13_core_weight_ge_four (cf c0 c1 c2 : F2)
    (hne : cf ≠ 0 ∨ c0 ≠ 0 ∨ c1 ≠ 0 ∨ c2 ≠ 0) :
    4 ≤ hammingNorm (fun d : Fin 8 =>
      cf * (if d.val < 4 then 1 else 0) +
      c0 * (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0) +
      c1 * (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0) +
      c2 * 1) := by
  revert cf c0 c1 c2 hne
  decide

/-- Every `bravyiHaah m` code has `X`-distance at least `4` (since its core `Fin 8` slice lies in
the first-order Reed-Muller code `R(1, 3)` of minimum distance `4`). -/
theorem bravyiHaah_xDistance_ge_four (m : ℕ) : (4 : ℕ∞) ≤ (bravyiHaah m).xDistance := by
  rw [show (4 : ℕ∞) = ((4 : ℕ) : ℕ∞) from rfl, CSSCode.le_xDistance_iff]
  intro u hu hlt
  rw [bravyiHaah, TriorthogonalMatrix.toCSSCode_dual_C_Z, LinearCode.mem_ofGenerator] at hu
  obtain ⟨c, rfl⟩ := hu
  have hvec : ∀ q : BHQubit m, (c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) q =
      ∑ j : Fin (2 * m), c (Sum.inl j) * bhG₁ m j q +
        (c (Sum.inr 0) * bhG₀ m 0 q + c (Sum.inr 1) * bhG₀ m 1 q +
          c (Sum.inr 2) * bhG₀ m 2 q) := by
    intro q
    simp only [Matrix.vecMul, dotProduct, Fintype.sum_sum_type, Fin.sum_univ_three,
      TriorthogonalMatrix.fullMatrix, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr,
      Matrix.row_apply, bravyiHaahTriorthogonal_G₁, bravyiHaahTriorthogonal_G₀]
  have htotal := hammingNorm_bh m (c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix)
  by_contra hnot
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin (2 * m), c (Sum.inl j₀) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hnot
    rw [bravyiHaah, TriorthogonalMatrix.toCSSCode_C_X, LinearCode.mem_ofGenerator]
    refine ⟨fun r => c (Sum.inr r), ?_⟩
    ext q
    rw [hvec q]
    simp only [hall, zero_mul, Finset.sum_const_zero, zero_add, Matrix.vecMul, dotProduct,
      Fin.sum_univ_three, bravyiHaahTriorthogonal_G₀]
  by_cases hcore : (∑ j : Fin (2 * m), c (Sum.inl j)) ≠ 0 ∨ c (Sum.inr 0) ≠ 0 ∨
      c (Sum.inr 1) ≠ 0 ∨ c (Sum.inr 2) ≠ 0
  · have h4 := rm13_core_weight_ge_four _ _ _ _ hcore
    have hcore_eq :
        (fun d : Fin 8 => (c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) (Sum.inr d)) =
          fun d : Fin 8 =>
            (∑ j : Fin (2 * m), c (Sum.inl j)) * (if d.val < 4 then 1 else 0) +
            c (Sum.inr 0) * (if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then 1 else 0) +
            c (Sum.inr 1) * (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0) +
            c (Sum.inr 2) * 1 := by
      funext d
      rw [hvec, Finset.sum_mul]
      simp only [bhG₁_inr, bhG₀_zero_inr, bhG₀_one_inr, bhG₀_two_inr]
      ring
    rw [← hcore_eq, hammingNorm_eq_sum_val'] at h4
    omega
  · push Not at hcore
    obtain ⟨hsum_a, hb0, hb1, hb2⟩ := hcore
    have hj₀_one : c (Sum.inl j₀) = 1 := F2.eq_one_of_ne_zero hj₀
    obtain ⟨j₁, hj₁_ne, hj₁_one⟩ : ∃ j₁ : Fin (2 * m), j₁ ≠ j₀ ∧ c (Sum.inl j₁) = 1 := by
      by_contra hnone
      push Not at hnone
      have hsum1 : ∑ j : Fin (2 * m), c (Sum.inl j) = 1 := by
        rw [Finset.sum_eq_single j₀]
        · exact hj₀_one
        · intro j _ hne
          exact (F2.eq_zero_or_eq_one _).resolve_right (hnone j hne)
        · intro habs; exact absurd (Finset.mem_univ j₀) habs
      exact one_ne_zero (hsum1.symm.trans hsum_a)
    have hval_inl : ∀ (j : Fin (2 * m)) (t : Fin 3),
        (c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) (Sum.inl (j, t)) = c (Sum.inl j) := by
      intro j t
      rw [hvec]
      simp only [hb0, hb1, hb2, zero_mul, add_zero]
      rw [Finset.sum_eq_single j]
      · simp [bhG₁_inl]
      · intro j' _ hne
        simp [bhG₁_inl, hne]
      · intro habs; exact absurd (Finset.mem_univ j) habs
    have hge6 : 6 ≤ ∑ j : Fin (2 * m), ∑ t : Fin 3,
        ((c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) (Sum.inl (j, t))).val := by
      have hle := Finset.sum_le_sum_of_subset (Finset.subset_univ {j₀, j₁})
        (f := fun j : Fin (2 * m) => ∑ t : Fin 3,
          ((c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) (Sum.inl (j, t))).val)
      rw [Finset.sum_pair hj₁_ne.symm] at hle
      have hj0_sum : ∑ t : Fin 3,
          ((c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) (Sum.inl (j₀, t))).val = 3 := by
        simp only [hval_inl, hj₀_one]
        rfl
      have hj1_sum : ∑ t : Fin 3,
          ((c ᵥ* (bravyiHaahTriorthogonal m).fullMatrix) (Sum.inl (j₁, t))).val = 3 := by
        simp only [hval_inl, hj₁_one]
        rfl
      omega
    omega

/-- For every `m ≥ 1`, `bravyiHaah m` has exact full quantum stabilizer distance `2`
(`[[6m + 8, 2m, 2]]`). -/
theorem bravyiHaah_distance (m : ℕ) (hm : 1 ≤ m) :
    (bravyiHaah m).toStabCode.distance = 2 := by
  rw [CSSCode.distance_toStabCode, bravyiHaah_zDistance m hm]
  have hx := bravyiHaah_xDistance_ge_four m
  exact min_eq_right (le_trans (by norm_num) hx)

set_option linter.longDeclaration false in
/-- `bhSign m` satisfies `IsPureLogicalT` on `bravyiHaahTriorthogonal m` for EVERY `m : ℕ`
(both odd and even `m`). -/
theorem bravyiHaah_isPureLogicalT (m : ℕ) :
    (bravyiHaahTriorthogonal m).IsPureLogicalT (bhSign m) := by
  have hmod2 : m % 2 = 0 ∨ m % 2 = 1 := Nat.mod_two_eq_zero_or_one m
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩ <;>
    simp only [bravyiHaahTriorthogonal_G₀, bravyiHaahTriorthogonal_G₁]
  · -- stab_zero
    intro r
    rw [signedWeight_bh]
    rcases fin3_cases r with rfl | rfl | rfl
    · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
          signOfBool (bhSign m (Sum.inl (j, t))) *
            (((bhG₀ m).row 0 (Sum.inl (j, t))).val : ℤ) = -(4 * (m : ℤ)) := by
        have hinner : ∀ j : Fin (2 * m), ∑ t : Fin 3,
            signOfBool (bhSign m (Sum.inl (j, t))) *
              (((bhG₀ m).row 0 (Sum.inl (j, t))).val : ℤ) = -2 := fun _ => by
          change ∑ t : Fin 3, (-1 : ℤ) * ((if t = 2 then (0 : F2) else 1).val : ℤ) = -2
          decide
        rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      rcases hmod2 with hm | hm
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 0 (Sum.inr d)).val : ℤ) = 0 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) =
              if 4 ≤ d.val then (1 : ℤ) else -1 := fun d => by simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (if 4 ≤ d.val then (1 : ℤ) else -1) *
            ((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0).val : ℤ) = 0
          decide
        rw [h2, add_zero]
        obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        rw [hq]; push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc -(4 * (2 * (q : ZMod 8))) = -(8 * (q : ZMod 8)) := by ring
          _ = 0 := by rw [h8, zero_mul, neg_zero]
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 0 (Sum.inr d)).val : ℤ) = -4 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) = (-1 : ℤ) := fun d => by
            simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (-1 : ℤ) *
            ((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0).val : ℤ) = -4
          decide
        rw [h2]
        obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        rw [hq]; push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc -(4 * (2 * (q : ZMod 8) + 1)) + (-4) = -(8 * ((q : ZMod 8) + 1)) := by ring
          _ = 0 := by rw [h8, zero_mul, neg_zero]
    · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
          signOfBool (bhSign m (Sum.inl (j, t))) *
            (((bhG₀ m).row 1 (Sum.inl (j, t))).val : ℤ) = -(4 * (m : ℤ)) := by
        have hinner : ∀ j : Fin (2 * m), ∑ t : Fin 3,
            signOfBool (bhSign m (Sum.inl (j, t))) *
              (((bhG₀ m).row 1 (Sum.inl (j, t))).val : ℤ) = -2 := fun _ => by
          change ∑ t : Fin 3, (-1 : ℤ) * ((if t = 1 then (0 : F2) else 1).val : ℤ) = -2
          decide
        rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      rcases hmod2 with hm | hm
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 1 (Sum.inr d)).val : ℤ) = 0 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) =
              if 4 ≤ d.val then (1 : ℤ) else -1 := fun d => by simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (if 4 ≤ d.val then (1 : ℤ) else -1) *
            ((if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0).val : ℤ) = 0
          decide
        rw [h2, add_zero]
        obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        rw [hq]; push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc -(4 * (2 * (q : ZMod 8))) = -(8 * (q : ZMod 8)) := by ring
          _ = 0 := by rw [h8, zero_mul, neg_zero]
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 1 (Sum.inr d)).val : ℤ) = -4 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) = (-1 : ℤ) := fun d => by
            simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (-1 : ℤ) *
            ((if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0).val : ℤ) = -4
          decide
        rw [h2]
        obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        rw [hq]; push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc -(4 * (2 * (q : ZMod 8) + 1)) + (-4) = -(8 * ((q : ZMod 8) + 1)) := by ring
          _ = 0 := by rw [h8, zero_mul, neg_zero]
    · have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
          signOfBool (bhSign m (Sum.inl (j, t))) *
            (((bhG₀ m).row 2 (Sum.inl (j, t))).val : ℤ) = 0 := by
        simp [bhG₀]
      rw [h1, zero_add]
      rcases hmod2 with hm | hm
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 2 (Sum.inr d)).val : ℤ) = 0 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) =
              if 4 ≤ d.val then (1 : ℤ) else -1 := fun d => by simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (if 4 ≤ d.val then (1 : ℤ) else -1) * ((1 : F2).val : ℤ) = 0
          decide
        rw [h2]; simp
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 2 (Sum.inr d)).val : ℤ) = -8 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) = (-1 : ℤ) := fun d => by
            simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ _d : Fin 8, (-1 : ℤ) * ((1 : F2).val : ℤ) = -8
          decide
        rw [h2]; decide
  · -- stab_pair_zero
    intro r₁ r₂ hne
    have hsym : ∀ (a b : Fin 3),
        (fun q => (bhG₀ m).row a q * (bhG₀ m).row b q) =
          fun q => (bhG₀ m).row b q * (bhG₀ m).row a q := fun _ _ => funext fun _ => mul_comm _ _
    have h01 : (2 : ZMod 8) *
        (signedWeight (bhSign m) (fun q => (bhG₀ m).row 0 q * (bhG₀ m).row 1 q) : ZMod 8) = 0 := by
      rw [signedWeight_bh]
      have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
          signOfBool (bhSign m (Sum.inl (j, t))) *
            (((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t))).val : ℤ) =
          -(2 * (m : ℤ)) := by
        have hinner : ∀ j : Fin (2 * m), ∑ t : Fin 3,
            signOfBool (bhSign m (Sum.inl (j, t))) *
              (((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 1 (Sum.inl (j, t))).val : ℤ) =
            -1 := fun _ => by
          change ∑ t : Fin 3, (-1 : ℤ) *
            (((if t = 2 then (0 : F2) else 1) * (if t = 1 then 0 else 1)).val : ℤ) = -1
          decide
        rw [Finset.sum_congr rfl fun j _ => hinner j, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        push_cast
        ring
      rw [h1]
      rcases hmod2 with hm | hm
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d)).val : ℤ) = 0 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) =
              if 4 ≤ d.val then (1 : ℤ) else -1 := fun d => by simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (if 4 ≤ d.val then (1 : ℤ) else -1) *
            (((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) *
              (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val : ℤ) = 0
          decide
        rw [h2, add_zero]
        obtain ⟨q, hq⟩ : ∃ q, m = 2 * q := ⟨m / 2, by omega⟩
        rw [hq]; push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc (2 : ZMod 8) * -(2 * (2 * (q : ZMod 8))) = -(8 * (q : ZMod 8)) := by ring
          _ = 0 := by rw [h8, zero_mul, neg_zero]
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 1 (Sum.inr d)).val : ℤ) = -2 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) = (-1 : ℤ) := fun d => by
            simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (-1 : ℤ) *
            (((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) *
              (if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then 1 else 0)).val : ℤ) = -2
          decide
        rw [h2]
        obtain ⟨q, hq⟩ : ∃ q, m = 2 * q + 1 := ⟨m / 2, by omega⟩
        rw [hq]; push_cast
        have h8 : (8 : ZMod 8) = 0 := by decide
        calc (2 : ZMod 8) * (-(2 * (2 * (q : ZMod 8) + 1)) + -2) =
              -(8 * ((q : ZMod 8) + 1)) := by ring
          _ = 0 := by rw [h8, zero_mul, neg_zero]
    have h02 : (2 : ZMod 8) *
        (signedWeight (bhSign m) (fun q => (bhG₀ m).row 0 q * (bhG₀ m).row 2 q) : ZMod 8) = 0 := by
      rw [signedWeight_bh]
      have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
          signOfBool (bhSign m (Sum.inl (j, t))) *
            (((bhG₀ m).row 0 (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t))).val : ℤ) = 0 := by
        simp [bhG₀]
      rw [h1, zero_add]
      rcases hmod2 with hm | hm
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val : ℤ) = 0 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) =
              if 4 ≤ d.val then (1 : ℤ) else -1 := fun d => by simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (if 4 ≤ d.val then (1 : ℤ) else -1) *
            (((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) * 1).val : ℤ) = 0
          decide
        rw [h2]; simp
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 0 (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val : ℤ) = -4 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) = (-1 : ℤ) := fun d => by
            simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (-1 : ℤ) *
            (((if d = 0 ∨ d = 1 ∨ d = 4 ∨ d = 5 then (1 : F2) else 0) * 1).val : ℤ) = -4
          decide
        rw [h2]; decide
    have h12 : (2 : ZMod 8) *
        (signedWeight (bhSign m) (fun q => (bhG₀ m).row 1 q * (bhG₀ m).row 2 q) : ZMod 8) = 0 := by
      rw [signedWeight_bh]
      have h1 : ∑ j : Fin (2 * m), ∑ t : Fin 3,
          signOfBool (bhSign m (Sum.inl (j, t))) *
            (((bhG₀ m).row 1 (Sum.inl (j, t)) * (bhG₀ m).row 2 (Sum.inl (j, t))).val : ℤ) = 0 := by
        simp [bhG₀]
      rw [h1, zero_add]
      rcases hmod2 with hm | hm
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 1 (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val : ℤ) = 0 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) =
              if 4 ≤ d.val then (1 : ℤ) else -1 := fun d => by simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (if 4 ≤ d.val then (1 : ℤ) else -1) *
            (((if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0) * 1).val : ℤ) = 0
          decide
        rw [h2]; simp
      · have h2 : ∑ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) *
            (((bhG₀ m).row 1 (Sum.inr d) * (bhG₀ m).row 2 (Sum.inr d)).val : ℤ) = -4 := by
          have : ∀ d : Fin 8, signOfBool (bhSign m (Sum.inr d)) = (-1 : ℤ) := fun d => by
            simp [bhSign, signOfBool, hm]
          simp_rw [this]
          change ∑ d : Fin 8, (-1 : ℤ) *
            (((if d = 0 ∨ d = 2 ∨ d = 4 ∨ d = 6 then (1 : F2) else 0) * 1).val : ℤ) = -4
          decide
        rw [h2]; decide
    rcases fin3_cases r₁ with rfl | rfl | rfl <;>
      rcases fin3_cases r₂ with rfl | rfl | rfl
    · exact absurd rfl hne
    · exact h01
    · exact h02
    · rw [hsym]; exact h01
    · exact absurd rfl hne
    · exact h12
    · rw [hsym]; exact h02
    · rw [hsym]; exact h12
    · exact absurd rfl hne
  · -- cross_pair_zero
    intro i r
    have hsw : signedWeight (bhSign m) (fun q => (bhG₁ m).row i q * (bhG₀ m).row r q) = -4 := by
      have hneg : signedWeight (bhSign m) (fun q => (bhG₁ m).row i q * (bhG₀ m).row r q) =
          -(hammingNorm (fun q => (bhG₁ m).row i q * (bhG₀ m).row r q) : ℤ) := by
        rw [← signedWeight_false]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases q with
        | inl _ => simp [bhSign]
        | inr d =>
          by_cases hd : d.val < 4
          · have hnot : ¬ 4 ≤ d.val := by omega
            simp [bhSign, hnot]
          · simp [bhG₁, hd]
      rw [hneg, bh_pair_G₁_G₀ m i r]
      norm_num
    change (2 : ZMod 8) *
      (signedWeight (bhSign m) (fun q => (bhG₁ m).row i q * (bhG₀ m).row r q) : ZMod 8) = 0
    rw [hsw]
    decide
  · -- logical_one
    intro i
    have hsw : signedWeight (bhSign m) ((bhG₁ m).row i) = -7 := by
      have hneg : signedWeight (bhSign m) ((bhG₁ m).row i) =
          -(hammingNorm ((bhG₁ m).row i) : ℤ) := by
        rw [← signedWeight_false]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases q with
        | inl _ => simp [bhSign]
        | inr d =>
          by_cases hd : d.val < 4
          · have hnot : ¬ 4 ≤ d.val := by omega
            simp [bhSign, hnot]
          · simp [bhG₁, hd]
      rw [hneg, bh_hammingNorm_G₁ m i]
      norm_num
    change (signedWeight (bhSign m) ((bhG₁ m).row i) : ZMod 8) = 1
    rw [hsw]
    decide
  · -- logical_pair_zero
    intro i₁ i₂ hne
    have hsw : signedWeight (bhSign m) (fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q) = -4 := by
      have hneg : signedWeight (bhSign m) (fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q) =
          -(hammingNorm (fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q) : ℤ) := by
        rw [← signedWeight_false]
        refine Finset.sum_congr rfl fun q _ => ?_
        cases q with
        | inl _ => simp [bhSign]
        | inr d =>
          by_cases hd : d.val < 4
          · have hnot : ¬ 4 ≤ d.val := by omega
            simp [bhSign, hnot]
          · simp [bhG₁, hd]
      rw [hneg, bh_pair_G₁_G₁ m hne]
      norm_num
    change (2 : ZMod 8) *
      (signedWeight (bhSign m) (fun q => (bhG₁ m).row i₁ q * (bhG₁ m).row i₂ q) : ZMod 8) = 0
    rw [hsw]
    decide

/-- **Exact transversal logical `T^{⊗ (2m)}` on `bravyiHaah m`** (for EVERY `m : ℕ`, with ZERO
Clifford correction): on every one of the `2 ^ (2m)` logical basis states `|a⟩`,
`bravyiHaahTransversalT m` acts with exact relative eigenphase `e^{i |a| π / 4}`. -/
theorem bravyiHaah_transversalT_logical (m : ℕ) (a : Fin (2 * m) → F2) :
    bravyiHaahTransversalT m *ᵥ (bravyiHaahTriorthogonal m).logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle (bhSign m) : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal m).logicalBasis a :=
  (bravyiHaahTriorthogonal m).transversalT_logical (bravyiHaah_isPureLogicalT m) a

/-- `bravyiHaahTransversalT m` preserves the code space of `bravyiHaah m` for every `m`. -/
theorem bravyiHaah_map_codeSpace_transversalT (m : ℕ) :
    (bravyiHaah m).toStabCode.codeSpace.map (bravyiHaahTransversalT m).mulVecLin =
      (bravyiHaah m).toStabCode.codeSpace :=
  (bravyiHaahTriorthogonal m).map_codeSpace_transversalSignedT
    (bravyiHaah_isPureLogicalT m).toIsStabilizerBalanced

/-- `bravyiHaahTransversalT m` lies in the third level `C_3` of the Clifford hierarchy. -/
theorem bravyiHaah_transversalT_mem_hierarchy_three (m : ℕ) :
    (⟨bravyiHaahTransversalT m, Clifford.transversalSignedT_mem_unitaryGroup (bhSign m)⟩ :
      Matrix.unitaryGroup (BHQubit m → F2) ℂ) ∈ Clifford.hierarchy (BHQubit m) 3 :=
  Clifford.transversalSignedT_mem_hierarchy_three (bhSign m)

/-- For every odd `m` (yielding `[[14, 2, 2]]`, `[[26, 6, 2]]`, `[[38, 10, 2]]`, ...), EVERY
`X`-stabilizer vector of `bravyiHaah m` has Hamming weight divisible by `8`. -/
theorem bravyiHaah_eight_dvd_C_X_of_odd {m : ℕ} (hm : m % 2 = 1) :
    ∀ x ∈ (bravyiHaah m).C_X, 8 ∣ hammingNorm x := by
  intro x hx
  have h0 := (bravyiHaahTriorthogonal m).signedWeight_add_zmod8
    (bravyiHaah_isPureLogicalT m).toIsStabilizerBalanced 0 hx
  have hE : (∅ : Finset (Fin (2 * m))).powersetCard 2 = ∅ :=
    Finset.powersetCard_eq_empty.2 (by simp)
  simp only [Matrix.zero_vecMul, zero_add, Pi.zero_apply, zero_ne_one, Finset.filter_false,
    Finset.sum_empty, hE, mul_zero, sub_zero] at h0
  rw [bhSign_of_odd hm, signedWeight_false, Int.cast_neg, Int.cast_natCast, neg_eq_zero,
    ZMod.natCast_eq_zero_iff] at h0
  exact h0

/-- For every odd `m`, the uniform all-`T` gate `Clifford.transversalT (BHQubit m)` satisfies
`IsPureLogicalTDag` on `bravyiHaahTriorthogonal m`. -/
theorem bravyiHaah_isPureLogicalTDag_true_of_odd {m : ℕ} (hm : m % 2 = 1) :
    (bravyiHaahTriorthogonal m).IsPureLogicalTDag (fun _ => true) := by
  have hp := bravyiHaah_isPureLogicalT m
  rw [bhSign_of_odd hm] at hp
  have hneg : ∀ v : BHQubit m → F2,
      (signedWeight (fun _ => true) v : ZMod 8) =
        -(signedWeight (fun _ => false) v : ZMod 8) := fun v => by
    rw [signedWeight_true, signedWeight_false]
    push_cast
    ring
  refine ⟨⟨fun i => ?_, fun i₁ i₂ hne => ?_, fun j i => ?_⟩, fun j => ?_, fun j₁ j₂ hne => ?_⟩
  · rw [hneg, hp.stab_zero i, neg_zero]
  · rw [hneg, mul_neg, hp.stab_pair_zero i₁ i₂ hne, neg_zero]
  · rw [hneg, mul_neg, hp.cross_pair_zero j i, neg_zero]
  · rw [hneg, hp.logical_one j]; decide
  · rw [hneg, mul_neg, hp.logical_pair_zero j₁ j₂ hne, neg_zero]

/-- For every odd `m`, uniform `T^{⊗ (6m + 8)}` (`Clifford.transversalT (BHQubit m)`) acts as
exact transversal logical `(T†)^{⊗ (2m)}` with zero Clifford correction. -/
theorem bravyiHaah_uniform_transversalT_logical_of_odd {m : ℕ} (hm : m % 2 = 1)
    (a : Fin (2 * m) → F2) :
    Clifford.transversalT (BHQubit m) *ᵥ (bravyiHaahTriorthogonal m).logicalBasis a =
      (Complex.exp (-(6 * m + 8 : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (-(hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal m).logicalBasis a := by
  have h := (bravyiHaahTriorthogonal m).transversalTDag_logical
    (bravyiHaah_isPureLogicalTDag_true_of_odd hm) a
  rw [Clifford.transversalSignedT_true] at h
  have hang : (Clifford.signedTGlobalAngle (fun _ : BHQubit m => true) : ℂ) * Complex.I =
      -(6 * m + 8 : ℂ) * (Real.pi / 8) * Complex.I := by
    simp only [Clifford.signedTGlobalAngle, signOfBool_true, Int.cast_one, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_one, bravyiHaah_card]
    push_cast
    ring
  rwa [hang] at h

/-- For every odd `m`, uniform `T^{⊗ (6m + 8)}` preserves the code space of `bravyiHaah m`. -/
theorem bravyiHaah_map_codeSpace_uniform_transversalT_of_odd {m : ℕ} (hm : m % 2 = 1) :
    (bravyiHaah m).toStabCode.codeSpace.map (Clifford.transversalT (BHQubit m)).mulVecLin =
      (bravyiHaah m).toStabCode.codeSpace := by
  have h := (bravyiHaahTriorthogonal m).map_codeSpace_transversalSignedT
    (bravyiHaah_isPureLogicalTDag_true_of_odd hm).toIsStabilizerBalanced
  rwa [Clifford.transversalSignedT_true] at h

/-! ### Part 4: Recursive `15`-to-`1` Distillation, Quadratic Suppression, and Overhead Exponents -/

namespace CSSCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Binary indicator vector of a faulty qubit set `Φ : Finset ι`. -/
def faultVec (Φ : Finset ι) : ι → F2 :=
  fun q => if q ∈ Φ then 1 else 0

omit [Fintype ι] in
@[simp] theorem faultVec_empty : faultVec (∅ : Finset ι) = 0 := by
  ext q
  simp [faultVec]

@[simp] theorem hammingNorm_faultVec (Φ : Finset ι) : hammingNorm (faultVec Φ) = #Φ := by
  rw [hammingNorm]
  have h : (univ.filter fun q : ι => faultVec Φ q ≠ 0) = Φ := by
    ext q
    simp [faultVec]
  rw [h]

open Classical in
/-- Post-selection acceptance probability of a CSS magic-state distillation block under independent
per-qubit `Z` error rate `p`: sum of `faultWeight` over fault paths with trivial `X`-syndrome. -/
noncomputable def acceptProb (C : CSSCode ι) (p : ℝ) : ℝ :=
  ∑ Φ with faultVec Φ ∈ C.C_X.dual, faultWeight (fun _ => p) Φ

open Classical in
/-- Unnormalized probability of an undetected logical `Z` error on a CSS code under independent
per-qubit `Z` error rate `p`. -/
noncomputable def logicalZErrProb (C : CSSCode ι) (p : ℝ) : ℝ :=
  ∑ Φ with faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z, faultWeight (fun _ => p) Φ

private theorem one_sub_mul_le_one_sub_pow' {p : ℝ} (hp1 : p ≤ 1) (n : ℕ) :
    1 - (n : ℝ) * p ≤ (1 - p) ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    have hmul : (1 - (n : ℝ) * p) * (1 - p) ≤ (1 - p) ^ n * (1 - p) :=
      mul_le_mul_of_nonneg_right ih (by linarith)
    have hsq : 0 ≤ (n : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)
    push_cast
    nlinarith

/-- For any CSS code on `|ι|` qubits and `0 ≤ p ≤ 1`, the acceptance probability is at least
`(1 - p) ^ |ι|`. -/
theorem acceptProb_ge (C : CSSCode ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (1 - p) ^ Fintype.card ι ≤ C.acceptProb p := by
  classical
  unfold acceptProb
  have h0 : (1 - p) ^ Fintype.card ι = faultWeight (fun _ => p) (∅ : Finset ι) := by
    simp [faultWeight]
  rw [h0]
  exact Finset.single_le_sum
    (fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ)
    (by simp [faultVec_empty])

/-- For any CSS code and `0 ≤ p ≤ 1`, the unnormalized logical `Z` error probability is
nonnegative. -/
theorem logicalZErrProb_nonneg (C : CSSCode ι) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 ≤ C.logicalZErrProb p := by
  classical
  exact Finset.sum_nonneg fun Φ _ => faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ

/-- **Quadratic error-suppression upper bound for any `d_Z ≥ 2` CSS code**: if `C.ZDistGE 2`, then
every undetected logical `Z` error has fault weight at least `2`, so under independent noise of
rate `0 ≤ p ≤ 1`, `C.logicalZErrProb p ≤ (|ι|.choose 2) * p ^ 2` (zero linear term). -/
theorem logicalZErrProb_le_choose_two_of_zDistGE_two (C : CSSCode ι) (hd : C.ZDistGE 2)
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    C.logicalZErrProb p ≤ ((Fintype.card ι).choose 2 : ℝ) * p ^ 2 := by
  classical
  have hls := isLocalStochastic_faultWeight (p := fun _ : ι => p) (fun _ => hp0) (fun _ => hp1)
  have hsub : (univ.filter fun Φ : Finset ι => faultVec Φ ∈ C.C_X.dual ∧ faultVec Φ ∉ C.C_Z) ⊆
      univ.filter fun Φ : Finset ι => 1 < #(Φ ∩ univ) := by
    intro Φ hΦ
    obtain ⟨hmem, hnot⟩ := (Finset.mem_filter.1 hΦ).2
    refine Finset.mem_filter.2 ⟨Finset.mem_univ Φ, ?_⟩
    rw [Finset.inter_univ]
    by_contra hle
    push Not at hle
    have hlt : hammingNorm (faultVec Φ) < 2 := by
      rw [hammingNorm_faultVec]; omega
    exact hnot (hd (faultVec Φ) hmem hlt)
  have h1 : C.logicalZErrProb p ≤
      ∑ Φ with 1 < #(Φ ∩ (univ : Finset ι)), faultWeight (fun _ => p) Φ :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ =>
      faultWeight_nonneg (fun _ => hp0) (fun _ => hp1) Φ
  have h2 := hls.sum_card_inter_le (univ : Finset ι) 1 (q := p) (fun _ _ => le_rfl)
  simpa using h1.trans h2

/-- Post-selected quadratic error bound for any `d_Z ≥ 2` CSS code: for
`0 ≤ p ≤ 1 / (2 * |ι|)`, `C.logicalZErrProb p / C.acceptProb p ≤ |ι| * (|ι| - 1) * p ^ 2`. -/
theorem postSelectedErr_le_of_zDistGE_two (C : CSSCode ι) (hd : C.ZDistGE 2)
    (hne : 0 < Fintype.card ι) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (2 * (Fintype.card ι : ℝ))) :
    C.logicalZErrProb p / C.acceptProb p ≤
      (Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * p ^ 2 := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.2 hne
  have hn_ge1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast hne
  have hp1 : p ≤ 1 := by
    have h2 : 1 / (2 * (Fintype.card ι : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    exact hp.trans h2
  have hnp : (Fintype.card ι : ℝ) * p ≤ 1 / 2 := by
    have := mul_le_mul_of_nonneg_left hp hn_pos.le
    calc (Fintype.card ι : ℝ) * p ≤ (Fintype.card ι : ℝ) * (1 / (2 * (Fintype.card ι : ℝ))) :=
          this
      _ = 1 / 2 := by field_simp
  have hacc : (1 / 2 : ℝ) ≤ C.acceptProb p :=
    calc (1 / 2 : ℝ) ≤ 1 - (Fintype.card ι : ℝ) * p := by linarith
      _ ≤ (1 - p) ^ Fintype.card ι := one_sub_mul_le_one_sub_pow' hp1 (Fintype.card ι)
      _ ≤ C.acceptProb p := C.acceptProb_ge hp0 hp1
  have hacc_pos : 0 < C.acceptProb p := by linarith
  have hnum := C.logicalZErrProb_le_choose_two_of_zDistGE_two hd hp0 hp1
  have hch : (2 : ℝ) * ((Fintype.card ι).choose 2 : ℝ) =
      (Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) := by
    exact_mod_cast two_mul_choose_two (Fintype.card ι)
  rw [div_le_iff₀ hacc_pos]
  calc C.logicalZErrProb p ≤ ((Fintype.card ι).choose 2 : ℝ) * p ^ 2 := hnum
    _ = ((Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * p ^ 2) * (1 / 2) := by
        rw [← hch]; ring
    _ ≤ ((Fintype.card ι : ℝ) * ((Fintype.card ι - 1 : ℕ) : ℝ) * p ^ 2) * C.acceptProb p :=
        mul_le_mul_of_nonneg_left hacc (by positivity)

end CSSCode

namespace Distillation

/-! #### Recursive `15`-to-`1` magic-state distillation (`QRM15`) -/

/-- One round of `15`-to-`1` Bravyi–Kitaev magic-state distillation on `QRM15`: the post-selected
logical `Z` error rate `QRM15.logicalZErrProb p / QRM15.acceptProb p`. -/
noncomputable def distill15Step (p : ℝ) : ℝ :=
  QRM15.logicalZErrProb p / QRM15.acceptProb p

/-- Recursive `r`-round `15`-to-`1` distilled logical `Z` error rate starting from input error
rate `p` (Gottesman, Chapter 13; Bravyi–Kitaev 2005). -/
noncomputable def distill15Err (p : ℝ) : ℕ → ℝ
  | 0 => p
  | r + 1 => distill15Step (distill15Err p r)

@[simp] theorem distill15Err_zero (p : ℝ) : distill15Err p 0 = p := rfl

@[simp] theorem distill15Err_succ (p : ℝ) (r : ℕ) :
    distill15Err p (r + 1) = distill15Step (distill15Err p r) := rfl

private theorem qrm15_acceptProb_ge_17_div_20 {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) :
    (17 : ℝ) / 20 ≤ QRM15.acceptProb p := by
  have hp1 : p ≤ 1 := by linarith
  have hbern : 1 - 15 * p ≤ (1 - p) ^ 15 := by
    have h : 1 - (15 : ℕ) * p ≤ (1 - p) ^ 15 := by
      clear hp
      induction (15 : ℕ) with
      | zero => simp
      | succ n ih =>
        rw [pow_succ]
        have hmul : (1 - (n : ℝ) * p) * (1 - p) ≤ (1 - p) ^ n * (1 - p) :=
          mul_le_mul_of_nonneg_right ih (by linarith)
        have hsq : 0 ≤ (n : ℝ) * p ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg p)
        push_cast; nlinarith
    simpa using h
  calc (17 : ℝ) / 20 ≤ 1 - 15 * p := by linarith
    _ ≤ (1 - p) ^ 15 := hbern
    _ ≤ QRM15.acceptProb p := QRM15.acceptProb_ge hp0 hp1

/-- One round of `15`-to-`1` distillation produces a nonnegative error rate for
`0 ≤ p ≤ 1 / 100`. -/
theorem distill15Step_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) :
    0 ≤ distill15Step p := by
  have hacc : 0 < QRM15.acceptProb p := by
    linarith [qrm15_acceptProb_ge_17_div_20 hp0 hp]
  have hnum : 0 ≤ QRM15.logicalZErrProb p := by
    classical
    exact Finset.sum_nonneg fun Φ _ =>
      faultWeight_nonneg (fun _ => hp0) (fun _ => by linarith) Φ
  exact div_nonneg hnum hacc.le

/-- Sharp one-round cubic upper bound for `15`-to-`1` distillation: for `0 ≤ p ≤ 1 / 100`,
`distill15Step p ≤ 46 * p ^ 3`. -/
theorem distill15Step_le_fortySix {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) :
    distill15Step p ≤ 46 * p ^ 3 := by
  have hp1 : p ≤ 1 := by linarith
  have hacc : (17 : ℝ) / 20 ≤ QRM15.acceptProb p := qrm15_acceptProb_ge_17_div_20 hp0 hp
  have hacc_pos : 0 < QRM15.acceptProb p := by linarith
  rw [distill15Step, div_le_iff₀ hacc_pos]
  have hp2 : p ^ 2 ≤ (1 / 100 : ℝ) ^ 2 := by nlinarith
  have hcoeff : 35 + 2 ^ 15 * p ^ 2 ≤ 46 * (17 / 20 : ℝ) := by
    have : (35 : ℝ) + 2 ^ 15 * (1 / 100) ^ 2 ≤ 46 * (17 / 20) := by norm_num
    nlinarith
  have hle := QRM15.logicalZErrProb_le hp0 hp1
  have hp3 : 0 ≤ p ^ 3 := pow_nonneg hp0 3
  calc QRM15.logicalZErrProb p ≤ 35 * p ^ 3 + 2 ^ 15 * p ^ 5 := hle
    _ = p ^ 3 * (35 + 2 ^ 15 * p ^ 2) := by ring
    _ ≤ p ^ 3 * (46 * (17 / 20)) := mul_le_mul_of_nonneg_left hcoeff hp3
    _ = (46 * p ^ 3) * (17 / 20) := by ring
    _ ≤ (46 * p ^ 3) * QRM15.acceptProb p := mul_le_mul_of_nonneg_left hacc (by positivity)

/-- Clean square-constant one-round cubic upper bound for `15`-to-`1` distillation: for
`0 ≤ p ≤ 1 / 100`, `distill15Step p ≤ 64 * p ^ 3` (where `64 = 8 ^ 2`). -/
theorem distill15Step_le_sixtyFour {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) :
    distill15Step p ≤ 64 * p ^ 3 :=
  (distill15Step_le_fortySix hp0 hp).trans (by nlinarith [pow_nonneg hp0 3])

private theorem distill15Err_bounds {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) (r : ℕ) :
    0 ≤ distill15Err p r ∧ distill15Err p r ≤ 1 / 100 ∧
      distill15Err p r ≤ (8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ r) := by
  induction r with
  | zero =>
    refine ⟨hp0, hp, ?_⟩
    simp only [distill15Err_zero, pow_zero, pow_one]
    linarith
  | succ r ih =>
    obtain ⟨hq0, hq100, hqbound⟩ := ih
    set q := distill15Err p r
    have hstep0 : 0 ≤ distill15Step q := distill15Step_nonneg hq0 hq100
    have hstep64 : distill15Step q ≤ 64 * q ^ 3 := distill15Step_le_sixtyFour hq0 hq100
    have hstep100 : distill15Step q ≤ 1 / 100 := by
      have hq3 : q ^ 3 ≤ (1 / 100 : ℝ) ^ 3 := pow_le_pow_left₀ hq0 hq100 3
      calc distill15Step q ≤ 64 * q ^ 3 := hstep64
        _ ≤ 64 * (1 / 100 : ℝ) ^ 3 := by linarith
        _ ≤ 1 / 100 := by norm_num
    have hstep_exp : distill15Step q ≤ (8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ (r + 1)) := by
      have hpow : q ^ 3 ≤ ((8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ r)) ^ 3 :=
        pow_le_pow_left₀ hq0 hqbound 3
      calc distill15Step q ≤ 64 * q ^ 3 := hstep64
        _ ≤ 64 * ((8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ r)) ^ 3 := by linarith
        _ = 64 * (8 : ℝ)⁻¹ ^ 3 * ((8 * p) ^ (3 ^ r)) ^ 3 := by ring
        _ = (8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ (r + 1)) := by
            rw [← pow_mul, ← pow_succ]
            ring
    exact ⟨hstep0, hstep100, hstep_exp⟩

/-- The `r`-round `15`-to-`1` distilled error rate is nonnegative for `0 ≤ p ≤ 1 / 100`. -/
theorem distill15Err_nonneg {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) (r : ℕ) :
    0 ≤ distill15Err p r :=
  (distill15Err_bounds hp0 hp r).1

/-- **Base-`3` doubly-exponential suppression of recursive `15`-to-`1` distillation** (Gottesman,
Chapter 13; Bravyi–Kitaev 2005): for every input error rate `0 ≤ p ≤ 1 / 100` and every round
count `r : ℕ`, `distill15Err p r ≤ 8⁻¹ * (8 * p) ^ (3 ^ r)` (decaying with exponent `3 ^ r`). -/
theorem distill15Err_le_triply_exp {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) (r : ℕ) :
    distill15Err p r ≤ (8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ r) :=
  (distill15Err_bounds hp0 hp r).2.2

/-- The recursive `15`-to-`1` distilled error rate converges to `0` as `r → ∞` for every
`0 ≤ p ≤ 1 / 100`. -/
theorem tendsto_zero_distill15Err {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 100) :
    Filter.Tendsto (distill15Err p) Filter.atTop (nhds 0) := by
  have h8p0 : 0 ≤ 8 * p := by linarith
  have h8p1 : 8 * p < 1 := by linarith
  have hpow :
      Filter.Tendsto (fun r : ℕ => (8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ r)) Filter.atTop (nhds 0) := by
    have h3 : Filter.Tendsto (fun r : ℕ => 3 ^ r) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun r => (Nat.lt_pow_self (by norm_num : 1 < 3)).le)
        Filter.tendsto_id
    have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one h8p0 h8p1).comp h3
    simpa using ht.const_mul (8 : ℝ)⁻¹
  exact squeeze_zero (distill15Err_nonneg hp0 hp) (distill15Err_le_triply_exp hp0 hp) hpow

/-- **Bravyi–Kitaev `15`-to-`1` magic-state distillation round count and polylogarithmic cost**
(Gottesman, Chapter 13; Bravyi–Kitaev 2005): for any input rate `0 < p ≤ 1 / 100` and target error
`0 < ε ≤ p`, there exists a round count `r` achieving `distill15Err p r ≤ ε` with total raw
magic-state cost `15 ^ r ≤ 15 * (log (1 / ε) / log (1 / (8 * p))) ^ (log 15 / log 3)`. -/
theorem distill15_round_cost {p ε : ℝ} (hε0 : 0 < ε) (hεp : ε ≤ p) (hp : p ≤ 1 / 100) :
    ∃ r : ℕ, distill15Err p r ≤ ε ∧
      (15 : ℝ) ^ r ≤
        15 * (Real.log (1 / ε) / Real.log (1 / (8 * p))) ^ (Real.log 15 / Real.log 3) := by
  have hp0 : 0 < p := lt_of_lt_of_le hε0 hεp
  have h8p0 : 0 < 8 * p := by linarith
  have h8p1 : 8 * p < 1 := by linarith
  have h8ε0 : 0 < 8 * ε := by linarith
  have h8ε_le : 8 * ε ≤ 8 * p := by linarith
  have hlog_p_neg : Real.log (8 * p) < 0 := Real.log_neg h8p0 h8p1
  have hlog_pos : 0 < Real.log (1 / (8 * p)) := by
    rw [one_div, Real.log_inv]
    linarith
  have hlog_eps_le : Real.log (8 * ε) ≤ Real.log (8 * p) := Real.log_le_log h8ε0 h8ε_le
  set X : ℝ := Real.log (8 * ε) / Real.log (8 * p)
  have hX_eq : X = Real.log (1 / (8 * ε)) / Real.log (1 / (8 * p)) := by
    simp only [X, one_div, Real.log_inv, neg_div_neg_eq]
  have hX_ge1 : 1 ≤ X := by
    rw [le_div_iff_of_neg hlog_p_neg, one_mul]
    exact hlog_eps_le
  set r : ℕ := ⌈Real.logb 3 X⌉₊
  refine ⟨r, ?_, ?_⟩
  · have h3r : X ≤ (3 ^ r : ℕ) := by
      have hceil : Real.logb 3 X ≤ (r : ℝ) := Nat.le_ceil _
      have hX_pos : 0 < X := lt_of_lt_of_le one_pos hX_ge1
      calc X = (3 : ℝ) ^ Real.logb 3 X := (Real.rpow_logb (by norm_num) (by norm_num) hX_pos).symm
        _ ≤ (3 : ℝ) ^ (r : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil
        _ = (3 : ℝ) ^ r := Real.rpow_natCast 3 r
        _ = ((3 ^ r : ℕ) : ℝ) := by norm_cast
    have hpow : (8 * p) ^ (3 ^ r) ≤ 8 * ε :=
      pow_le_of_log_div_log_le h8p0 h8p1 h8ε0 h3r
    calc distill15Err p r ≤ (8 : ℝ)⁻¹ * (8 * p) ^ (3 ^ r) :=
          distill15Err_le_triply_exp hp0.le hp r
      _ ≤ (8 : ℝ)⁻¹ * (8 * ε) := by linarith
      _ = ε := by ring
  · have hcost := pow_natCeil_logb_le (b := (3 : ℝ)) (B := (15 : ℝ)) (x := X)
      (by norm_num) (by norm_num) hX_ge1
    have hX_le : X ≤ Real.log (1 / ε) / Real.log (1 / (8 * p)) := by
      rw [hX_eq]
      refine div_le_div_of_nonneg_right ?_ hlog_pos.le
      refine Real.log_le_log (by positivity) ?_
      rw [one_div, one_div]
      exact inv_anti₀ hε0 (by linarith)
    have hexp_nonneg : 0 ≤ Real.log 15 / Real.log 3 :=
      div_nonneg (Real.log_nonneg (by norm_num)) (Real.log_nonneg (by norm_num))
    have hrpow : X ^ (Real.log 15 / Real.log 3) ≤
        (Real.log (1 / ε) / Real.log (1 / (8 * p))) ^ (Real.log 15 / Real.log 3) :=
      Real.rpow_le_rpow (by linarith) hX_le hexp_nonneg
    have hlogb : Real.logb 3 15 = Real.log 15 / Real.log 3 := rfl
    rw [hlogb] at hcost
    exact hcost.trans (mul_le_mul_of_nonneg_left hrpow (by norm_num))

/-! #### Bravyi–Haah `[[6m + 8, 2m, 2]]` quadratic suppression and asymptotic exponents -/

/-- Quadratic upper bound on the unnormalized logical `Z` error probability of `bravyiHaah m`
for every `m : ℕ` and `0 ≤ p ≤ 1` (zero linear term). -/
theorem bravyiHaah_logicalZErr_le (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (bravyiHaah m).logicalZErrProb p ≤ (((6 * m + 8).choose 2 : ℕ) : ℝ) * p ^ 2 := by
  have h := (bravyiHaah m).logicalZErrProb_le_choose_two_of_zDistGE_two
    (bravyiHaah_zDistGE_two m) hp0 hp1
  rwa [bravyiHaah_card] at h

/-- Post-selected quadratic upper bound for `bravyiHaah m`: for `0 ≤ p ≤ 1 / (2 * (6m + 8))`,
the post-selected logical `Z` error rate is at most `(6m + 8) * (6m + 7) * p ^ 2`. -/
theorem bravyiHaah_postSelectedErr_le (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ 1 / (2 * (6 * m + 8 : ℝ))) :
    (bravyiHaah m).logicalZErrProb p / (bravyiHaah m).acceptProb p ≤
      (6 * m + 8 : ℝ) * (6 * m + 7 : ℝ) * p ^ 2 := by
  have hcard : Fintype.card (BHQubit m) = 6 * m + 8 := bravyiHaah_card m
  have hp' : p ≤ 1 / (2 * (Fintype.card (BHQubit m) : ℝ)) := by
    rw [hcard]; push_cast; exact hp
  have h := (bravyiHaah m).postSelectedErr_le_of_zDistGE_two (bravyiHaah_zDistGE_two m)
    (by omega) hp0 hp'
  rw [hcard] at h
  have hsub : 6 * m + 8 - 1 = 6 * m + 7 := by omega
  rw [hsub] at h
  push_cast at h
  exact h

/-- **Strict error suppression of `bravyiHaah m`**: for every `0 < p < 1 / ((6m + 8) * (6m + 7))`,
one round of Bravyi–Haah distillation strictly reduces the logical `Z` error rate below `p`. -/
theorem bravyiHaah_distillation_improves (m : ℕ) {p : ℝ} (hp0 : 0 < p)
    (hp : p < 1 / ((6 * m + 8 : ℝ) * (6 * m + 7 : ℝ))) :
    (bravyiHaah m).logicalZErrProb p / (bravyiHaah m).acceptProb p < p := by
  have h67 : (2 : ℝ) ≤ (6 * m + 7 : ℝ) := by linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
  have h68 : (0 : ℝ) < (6 * m + 8 : ℝ) := by positivity
  have hp_half : p ≤ 1 / (2 * (6 * m + 8 : ℝ)) := by
    refine hp.le.trans ?_
    rw [one_div_le_one_div (by positivity) (by positivity)]
    nlinarith
  have hquad := bravyiHaah_postSelectedErr_le m hp0.le hp_half
  have hlt1 : (6 * m + 8 : ℝ) * (6 * m + 7 : ℝ) * p < 1 := by
    rwa [lt_div_iff₀ (by positivity), mul_comm] at hp
  calc (bravyiHaah m).logicalZErrProb p / (bravyiHaah m).acceptProb p
      ≤ (6 * m + 8 : ℝ) * (6 * m + 7 : ℝ) * p ^ 2 := hquad
    _ = ((6 * m + 8 : ℝ) * (6 * m + 7 : ℝ) * p) * p := by ring
    _ < 1 * p := mul_lt_mul_of_pos_right hlt1 hp0
    _ = p := one_mul p

/-- One round of Bravyi–Haah `[[6m + 8, 2m, 2]]` post-selected logical `Z` error rate. -/
noncomputable def distillBHStep (m : ℕ) (p : ℝ) : ℝ :=
  (bravyiHaah m).logicalZErrProb p / (bravyiHaah m).acceptProb p

/-- Recursive `r`-round Bravyi–Haah distilled error rate starting from input rate `p`. -/
noncomputable def distillBHErr (m : ℕ) (p : ℝ) : ℕ → ℝ
  | 0 => p
  | r + 1 => distillBHStep m (distillBHErr m p r)

/-- **Doubly-exponential suppression of recursive Bravyi–Haah distillation**: with quadratic
coefficient `C_m = (6m + 8)(6m + 7)`, for every `0 ≤ p ≤ C_m⁻¹` and every `r : ℕ`,
`distillBHErr m p r ≤ C_m⁻¹ * (C_m * p) ^ (2 ^ r)`. -/
theorem distillBHErr_le_doubly_exp (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ ((6 * m + 8 : ℝ) * (6 * m + 7 : ℝ))⁻¹) (r : ℕ) :
    0 ≤ distillBHErr m p r ∧
      distillBHErr m p r ≤
        ((6 * m + 8 : ℝ) * (6 * m + 7 : ℝ))⁻¹ *
          ((6 * m + 8 : ℝ) * (6 * m + 7 : ℝ) * p) ^ (2 ^ r) := by
  set C : ℝ := (6 * m + 8 : ℝ) * (6 * m + 7 : ℝ)
  have hC_pos : 0 < C := by positivity
  have hiter : ∀ k : ℕ, distillBHErr m p k = (distillBHStep m)^[k] p := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => rw [distillBHErr, Function.iterate_succ_apply', ih]
  rw [hiter r]
  have hθ : C * p ^ 1 ≤ 1 := by
    rw [pow_one]
    exact (mul_le_mul_of_nonneg_left hp hC_pos.le).trans_eq (mul_inv_cancel₀ hC_pos.ne')
  have hbound := iterate_le_mul_pow (f := distillBHStep m) (c := C) (t := 1) hC_pos.le r hp0 hθ
    (fun q hq0 hqp => by
      have hq_half : q ≤ 1 / (2 * (6 * m + 8 : ℝ)) := by
        refine hqp.trans (hp.trans ?_)
        rw [inv_eq_one_div, one_div_le_one_div hC_pos (by positivity)]
        dsimp only [C]
        nlinarith [show (2 : ℝ) ≤ (6 * m + 7 : ℝ) by
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]]
      have hq1 : q ≤ 1 := hq_half.trans (by
        rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)])
      have hacc : (1 / 2 : ℝ) ≤ (bravyiHaah m).acceptProb q := by
        have hnp : (6 * m + 8 : ℝ) * q ≤ 1 / 2 := by
          have := mul_le_mul_of_nonneg_left hq_half (by positivity : (0 : ℝ) ≤ 6 * m + 8)
          calc (6 * m + 8 : ℝ) * q ≤ (6 * m + 8 : ℝ) * (1 / (2 * (6 * m + 8 : ℝ))) := this
            _ = 1 / 2 := by field_simp
        have hcard : Fintype.card (BHQubit m) = 6 * m + 8 := bravyiHaah_card m
        have hbern : 1 - (Fintype.card (BHQubit m) : ℝ) * q ≤
            (1 - q) ^ Fintype.card (BHQubit m) := by
          have : ∀ n : ℕ, 1 - (n : ℝ) * q ≤ (1 - q) ^ n := fun n => by
            induction n with
            | zero => simp
            | succ n ih =>
              rw [pow_succ]
              have hmul : (1 - (n : ℝ) * q) * (1 - q) ≤ (1 - q) ^ n * (1 - q) :=
                mul_le_mul_of_nonneg_right ih (by linarith)
              have hsq : 0 ≤ (n : ℝ) * q ^ 2 := mul_nonneg (Nat.cast_nonneg n) (sq_nonneg q)
              push_cast; nlinarith
          exact this _
        have hge := (bravyiHaah m).acceptProb_ge hq0 hq1
        rw [hcard] at hbern hge
        push_cast at hbern
        linarith
      exact div_nonneg ((bravyiHaah m).logicalZErrProb_nonneg hq0 hq1) (by linarith))
    (fun q hq0 hqp => by
      have hq_half : q ≤ 1 / (2 * (6 * m + 8 : ℝ)) := by
        refine hqp.trans (hp.trans ?_)
        rw [inv_eq_one_div, one_div_le_one_div hC_pos (by positivity)]
        dsimp only [C]
        nlinarith [show (2 : ℝ) ≤ (6 * m + 7 : ℝ) by
          linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]]
      exact bravyiHaah_postSelectedErr_le m hq0 hq_half)
  refine ⟨hbound.1, hbound.2.trans_eq ?_⟩
  have hsum : ∑ j ∈ range r, (1 + 1 : ℕ) ^ j + 1 = 2 ^ r := by
    simpa using mul_sum_range_pow_add_one 1 r
  calc p * (C * p ^ 1) ^ ∑ j ∈ range r, (1 + 1) ^ j
      = C⁻¹ * ((C * p) * (C * p) ^ ∑ j ∈ range r, (1 + 1) ^ j) := by
          rw [pow_one, ← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hC_pos.ne', one_mul]
    _ = C⁻¹ * (C * p) ^ (∑ j ∈ range r, (1 + 1) ^ j + 1) := by rw [pow_succ']
    _ = C⁻¹ * (C * p) ^ (2 ^ r) := by rw [hsum]

/-- Below the quadratic threshold `p < ((6m + 8)(6m + 7))⁻¹`, recursive Bravyi–Haah distillation
converges to `0` as `r → ∞`. -/
theorem tendsto_zero_distillBHErr (m : ℕ) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((6 * m + 8 : ℝ) * (6 * m + 7 : ℝ))⁻¹) :
    Filter.Tendsto (distillBHErr m p) Filter.atTop (nhds 0) := by
  set C : ℝ := (6 * m + 8 : ℝ) * (6 * m + 7 : ℝ)
  have hC_pos : 0 < C := by positivity
  have hCp0 : 0 ≤ C * p := mul_nonneg hC_pos.le hp0
  have hCp1 : C * p < 1 := by
    calc C * p < C * C⁻¹ := mul_lt_mul_of_pos_left hp hC_pos
      _ = 1 := mul_inv_cancel₀ hC_pos.ne'
  have h2 : Filter.Tendsto (fun r : ℕ => 2 ^ r) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun r => (Nat.lt_pow_self (by norm_num : 1 < 2)).le)
      Filter.tendsto_id
  have hupper : Filter.Tendsto (fun r : ℕ => C⁻¹ * (C * p) ^ (2 ^ r)) Filter.atTop (nhds 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one hCp0 hCp1).comp h2).const_mul C⁻¹
  exact squeeze_zero (fun r => (distillBHErr_le_doubly_exp m hp0 hp.le r).1)
    (fun r => (distillBHErr_le_doubly_exp m hp0 hp.le r).2) hupper

/-- The per-output raw-to-distilled magic-state ratio `(6m + 8) / (2m) = 3 + 4 / m` of
`bravyiHaah m`. -/
noncomputable def bravyiHaahRatio (m : ℕ) : ℝ :=
  (6 * (m : ℝ) + 8) / (2 * (m : ℝ))

/-- The magic-state distillation overhead exponent `γ_m = log₂((6m + 8) / (2m))` of
`bravyiHaah m` (Bravyi–Haah, PRA 86, 052329 (2012)): overhead scales as `O((log (1 / ε))^{γ_m})`.
-/
noncomputable def bravyiHaahGamma (m : ℕ) : ℝ :=
  Real.log (bravyiHaahRatio m) / Real.log 2

/-- The Bravyi–Kitaev `15`-to-`1` magic-state distillation overhead exponent
`γ_BK = log₃ 15 ≈ 2.465`. -/
noncomputable def bravyiKitaevGamma : ℝ :=
  Real.log 15 / Real.log 3

/-- The Bravyi–Haah per-output input ratio `(6m + 8) / (2m)` converges to `3` as `m → ∞`. -/
theorem tendsto_bravyiHaahRatio :
    Filter.Tendsto bravyiHaahRatio Filter.atTop (nhds (3 : ℝ)) := by
  have hinv : Filter.Tendsto (fun m : ℕ => (3 : ℝ) + 4 * ((m : ℝ))⁻¹) Filter.atTop (nhds 3) := by
    have h0 : Filter.Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using (h0.const_mul (4 : ℝ)).const_add (3 : ℝ)
  refine hinv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [bravyiHaahRatio]
  field_simp
  ring

/-- **Bravyi–Haah asymptotic overhead exponent theorem**: `bravyiHaahGamma m → log₂ 3 ≈ 1.585`
as `m → ∞` (Bravyi–Haah, PRA 86, 052329 (2012)). -/
theorem tendsto_bravyiHaahGamma :
    Filter.Tendsto bravyiHaahGamma Filter.atTop (nhds (Real.log 3 / Real.log 2)) :=
  ((Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp
    tendsto_bravyiHaahRatio).div_const (Real.log 2)

/-- The logarithmic block-to-logical ratio `log (6m + 8) / log (2m)` of the Bravyi–Haah family
converges to `1` as `m → ∞`. -/
theorem tendsto_bravyiHaah_gamma_one :
    Filter.Tendsto (fun m : ℕ => Real.log (6 * (m : ℝ) + 8) / Real.log (2 * (m : ℝ)))
      Filter.atTop (nhds (1 : ℝ)) := by
  have hlog_ratio : Filter.Tendsto (fun m : ℕ => Real.log (bravyiHaahRatio m))
      Filter.atTop (nhds (Real.log 3)) :=
    (Real.continuousAt_log (by norm_num : (3 : ℝ) ≠ 0)).tendsto.comp tendsto_bravyiHaahRatio
  have hlog_2m : Filter.Tendsto (fun m : ℕ => Real.log (2 * (m : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp
      ((Filter.tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)).comp
        tendsto_natCast_atTop_atTop)
  have hdiv : Filter.Tendsto
      (fun m : ℕ => (1 : ℝ) + Real.log (bravyiHaahRatio m) / Real.log (2 * (m : ℝ)))
      Filter.atTop (nhds 1) := by
    simpa using (hlog_ratio.div_atTop hlog_2m).const_add (1 : ℝ)
  refine hdiv.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
  have h2m_gt1 : (1 : ℝ) < 2 * (m : ℝ) := by
    have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hlog_ne : Real.log (2 * (m : ℝ)) ≠ 0 := (Real.log_pos h2m_gt1).ne'
  have hmul : (6 * (m : ℝ) + 8) = (2 * (m : ℝ)) * bravyiHaahRatio m := by
    simp only [bravyiHaahRatio]
    field_simp
  have h2m_ne : 2 * (m : ℝ) ≠ 0 := (mul_pos two_pos hm_pos).ne'
  have hrat_ne : bravyiHaahRatio m ≠ 0 :=
    (div_pos (by positivity) (mul_pos two_pos hm_pos)).ne'
  rw [hmul, Real.log_mul (x := 2 * (m : ℝ)) (y := bravyiHaahRatio m) h2m_ne hrat_ne, add_div,
    div_self hlog_ne]

/-- **Bravyi–Haah strictly beats Bravyi–Kitaev `15`-to-`1`**:
`log₂ 3 < 2 < log₃ 15` (`1.585 < 2 < 2.465`). -/
theorem bravyiHaahGamma_limit_lt_bravyiKitaev :
    Real.log 3 / Real.log 2 < bravyiKitaevGamma := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have h1 : Real.log 3 / Real.log 2 < 2 := by
    rw [div_lt_iff₀ hlog2]
    have hpow : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hpow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  have h2 : 2 < bravyiKitaevGamma := by
    rw [bravyiKitaevGamma, lt_div_iff₀ hlog3]
    have hpow : (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hpow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact h1.trans h2

/-- For every `m ≥ 4` (starting at `[[32, 8, 2]]`), the Bravyi–Haah overhead exponent
`bravyiHaahGamma m` is already strictly smaller than the `15`-to-`1` exponent `log₃ 15`. -/
theorem bravyiHaahGamma_lt_bravyiKitaev (m : ℕ) (hm : 4 ≤ m) :
    bravyiHaahGamma m < bravyiKitaevGamma := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hrat_pos : 0 < bravyiHaahRatio m := by
    simp only [bravyiHaahRatio]; positivity
  have hrat_le4 : bravyiHaahRatio m ≤ 4 := by
    have hm4 : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    simp only [bravyiHaahRatio]
    rw [div_le_iff₀ (by positivity)]
    linarith
  have h1 : bravyiHaahGamma m ≤ 2 := by
    rw [bravyiHaahGamma, div_le_iff₀ hlog2]
    have hpow : (2 : ℝ) * Real.log 2 = Real.log 4 := by
      have : (2 : ℝ) * Real.log 2 = Real.log (2 ^ 2) := by rw [Real.log_pow]; norm_num
      rw [this]; norm_num
    rw [hpow]
    exact Real.log_le_log hrat_pos hrat_le4
  have h2 : 2 < bravyiKitaevGamma := by
    rw [bravyiKitaevGamma, lt_div_iff₀ hlog3]
    have hpow : (2 : ℝ) * Real.log 3 = Real.log (3 ^ 2) := by
      rw [Real.log_pow]; norm_num
    rw [hpow]
    exact Real.log_lt_log (by norm_num) (by norm_num)
  exact lt_of_le_of_lt h1 h2

end Distillation

/-! ### Part 5: Certified Concrete Magic-State Factory Instances (`[[14, 2, 2]]`, `[[20, 4, 2]]`,
`[[26, 6, 2]]`) -/

/-! The certified `[[14, 2, 2]]` Bravyi–Haah magic-state distillation factory (`bravyiHaah 1`). -/

namespace BH14

/-- The `[[14, 2, 2]]` Bravyi–Haah CSS code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/small_triorthogonal> -/
abbrev code : CSSCode (BHQubit 1) := bravyiHaah 1

/-- `BH14` lives on `14` physical qubits. -/
theorem card : Fintype.card (BHQubit 1) = 14 := bravyiHaah_card 1

/-- `BH14` encodes `2` logical qubits. -/
theorem numLogical_eq : code.toStabCode.numLogical = 2 := bravyiHaah_numLogical 1

/-- `BH14` has exact `Z`-distance `2`. -/
theorem zDistance_eq : code.zDistance = 2 := bravyiHaah_zDistance 1 le_rfl

/-- `BH14` has `X`-distance at least `4`. -/
theorem xDistance_ge_four : (4 : ℕ∞) ≤ code.xDistance := bravyiHaah_xDistance_ge_four 1

/-- `BH14` has exact full quantum distance `2`. -/
theorem distance_eq : code.toStabCode.distance = 2 := bravyiHaah_distance 1 le_rfl

/-- Every `X`-stabilizer of `BH14` has Hamming weight divisible by `8`. -/
theorem eight_dvd_C_X : ∀ x ∈ code.C_X, 8 ∣ hammingNorm x :=
  bravyiHaah_eight_dvd_C_X_of_odd (m := 1) rfl

/-- Uniform `(T†)^{⊗ 14}` acts on `BH14` as exact transversal logical `T^{⊗ 2}` with ZERO
Clifford correction. -/
theorem uniform_transversalTDag_logical (a : Fin 2 → F2) :
    Clifford.transversalSignedT (fun _ : BHQubit 1 => false) *ᵥ
        (bravyiHaahTriorthogonal 1).logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle (fun _ : BHQubit 1 => false) : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal 1).logicalBasis a := by
  have h := bravyiHaah_transversalT_logical 1 a
  rwa [bravyiHaahTransversalT, bhSign_of_odd (m := 1) rfl] at h

/-- Uniform `T^{⊗ 14}` acts on `BH14` as exact transversal logical `(T†)^{⊗ 2}` with ZERO
Clifford correction. -/
theorem uniform_transversalT_logical (a : Fin 2 → F2) :
    Clifford.transversalT (BHQubit 1) *ᵥ (bravyiHaahTriorthogonal 1).logicalBasis a =
      (Complex.exp (-(14 : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (-(hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal 1).logicalBasis a := by
  have h := bravyiHaah_uniform_transversalT_logical_of_odd (m := 1) rfl a
  rw [show (6 * ((1 : ℕ) : ℂ) + 8) = 14 by norm_num] at h
  exact h

/-- Uniform `T^{⊗ 14}` preserves the code space of `BH14`. -/
theorem map_codeSpace_transversalT :
    code.toStabCode.codeSpace.map (Clifford.transversalT (BHQubit 1)).mulVecLin =
      code.toStabCode.codeSpace :=
  bravyiHaah_map_codeSpace_uniform_transversalT_of_odd (m := 1) rfl

end BH14

/-! The certified `[[20, 4, 2]]` Bravyi–Haah magic-state distillation factory (`bravyiHaah 2`). -/

namespace BH20

/-- The `[[20, 4, 2]]` Bravyi–Haah CSS code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/small_triorthogonal> -/
abbrev code : CSSCode (BHQubit 2) := bravyiHaah 2

/-- `BH20` lives on `20` physical qubits. -/
theorem card : Fintype.card (BHQubit 2) = 20 := bravyiHaah_card 2

/-- `BH20` encodes `4` logical qubits. -/
theorem numLogical_eq : code.toStabCode.numLogical = 4 := bravyiHaah_numLogical 2

/-- `BH20` has exact `Z`-distance `2`. -/
theorem zDistance_eq : code.zDistance = 2 := bravyiHaah_zDistance 2 (by omega)

/-- `BH20` has `X`-distance at least `4`. -/
theorem xDistance_ge_four : (4 : ℕ∞) ≤ code.xDistance := bravyiHaah_xDistance_ge_four 2

/-- `BH20` has exact full quantum distance `2`. -/
theorem distance_eq : code.toStabCode.distance = 2 := bravyiHaah_distance 2 (by omega)

/-- `bravyiHaahTransversalT 2` implements exact transversal logical `T^{⊗ 4}` on `BH20` with ZERO
Clifford correction. -/
theorem transversalT_logical (a : Fin 4 → F2) :
    bravyiHaahTransversalT 2 *ᵥ (bravyiHaahTriorthogonal 2).logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle (bhSign 2) : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal 2).logicalBasis a :=
  bravyiHaah_transversalT_logical 2 a

/-- `bravyiHaahTransversalT 2` preserves the code space of `BH20`. -/
theorem map_codeSpace_transversalT :
    code.toStabCode.codeSpace.map (bravyiHaahTransversalT 2).mulVecLin =
      code.toStabCode.codeSpace :=
  bravyiHaah_map_codeSpace_transversalT 2

end BH20

/-! The certified `[[26, 6, 2]]` Bravyi–Haah magic-state distillation factory (`bravyiHaah 3`). -/

namespace BH26

/-- The `[[26, 6, 2]]` Bravyi–Haah CSS code.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/small_triorthogonal> -/
abbrev code : CSSCode (BHQubit 3) := bravyiHaah 3

/-- `BH26` lives on `26` physical qubits. -/
theorem card : Fintype.card (BHQubit 3) = 26 := bravyiHaah_card 3

/-- `BH26` encodes `6` logical qubits. -/
theorem numLogical_eq : code.toStabCode.numLogical = 6 := bravyiHaah_numLogical 3

/-- `BH26` has exact `Z`-distance `2`. -/
theorem zDistance_eq : code.zDistance = 2 := bravyiHaah_zDistance 3 (by omega)

/-- `BH26` has `X`-distance at least `4`. -/
theorem xDistance_ge_four : (4 : ℕ∞) ≤ code.xDistance := bravyiHaah_xDistance_ge_four 3

/-- `BH26` has exact full quantum distance `2`. -/
theorem distance_eq : code.toStabCode.distance = 2 := bravyiHaah_distance 3 (by omega)

/-- Every `X`-stabilizer of `BH26` has Hamming weight divisible by `8`. -/
theorem eight_dvd_C_X : ∀ x ∈ code.C_X, 8 ∣ hammingNorm x :=
  bravyiHaah_eight_dvd_C_X_of_odd (m := 3) rfl

/-- Uniform `(T†)^{⊗ 26}` acts on `BH26` as exact transversal logical `T^{⊗ 6}` with ZERO
Clifford correction. -/
theorem uniform_transversalTDag_logical (a : Fin 6 → F2) :
    Clifford.transversalSignedT (fun _ : BHQubit 3 => false) *ᵥ
        (bravyiHaahTriorthogonal 3).logicalBasis a =
      (Complex.exp ((Clifford.signedTGlobalAngle (fun _ : BHQubit 3 => false) : ℂ) * Complex.I) *
        Complex.exp ((hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal 3).logicalBasis a := by
  have h := bravyiHaah_transversalT_logical 3 a
  rwa [bravyiHaahTransversalT, bhSign_of_odd (m := 3) rfl] at h

/-- Uniform `T^{⊗ 26}` acts on `BH26` as exact transversal logical `(T†)^{⊗ 6}` with ZERO
Clifford correction. -/
theorem uniform_transversalT_logical (a : Fin 6 → F2) :
    Clifford.transversalT (BHQubit 3) *ᵥ (bravyiHaahTriorthogonal 3).logicalBasis a =
      (Complex.exp (-(26 : ℂ) * (Real.pi / 8) * Complex.I) *
        Complex.exp (-(hammingNorm a : ℂ) * (Real.pi / 4) * Complex.I)) •
        (bravyiHaahTriorthogonal 3).logicalBasis a := by
  have h := bravyiHaah_uniform_transversalT_logical_of_odd (m := 3) rfl a
  rw [show (6 * ((3 : ℕ) : ℂ) + 8) = 26 by norm_num] at h
  exact h

/-- Uniform `T^{⊗ 26}` preserves the code space of `BH26`. -/
theorem map_codeSpace_transversalT :
    code.toStabCode.codeSpace.map (Clifford.transversalT (BHQubit 3)).mulVecLin =
      code.toStabCode.codeSpace :=
  bravyiHaah_map_codeSpace_uniform_transversalT_of_odd (m := 3) rfl

end BH26
