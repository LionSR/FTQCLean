/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.EncodedNoise
import FTQCLean.FT.Threshold.Fibonacci.Recursion
import FTQCLean.FT.Threshold.Reduction.LevelReduction

/-!
# The Fibonacci scheme as a level reduction

Under adversarial local stochastic noise of rate `67 / 100000`, the circuit `D` encoded with Bell
pairs of level `14` (`FibonacciScheme.fibEncode`) behaves as `D` under adversarial local stochastic
noise of rate `24 / 10 ^ 8` (`FibonacciScheme.levelReduces_fibEncode`). The strengths of the
errors of the Bell pairs are evaluated by the kernel with the recursion of
`FibonacciScheme.pairUp`.

## Main definitions

* `FibonacciScheme.fibEncode`: the encoded circuit.

## Main statements

* `FibonacciScheme.sum_le_of_cov`: the probability of an event of the faults under adversarial local
  stochastic noise.
* `FibonacciScheme.levelReduces_encode`: the level reduction from the strengths of the errors.
* `FibonacciScheme.levelReduces_fibEncode`: the level reduction at the rate `67 / 100000`.
* `FibonacciScheme.card_encode`: the number of locations.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 13.1 and Theorem 14.6.
-/

open Finset WeightedCover CSSTower MeasureTheory
open scoped ENNReal

namespace FibonacciScheme

/-! ### Adversarial local stochastic noise -/

/-- **An event of the faults** of weight `v` has probability at most `v` under every adversarial
local stochastic noise of rate `q`. -/
theorem sum_le_of_cov {Out I : Type} [Fintype Out] [DecidableEq Out] [Fintype I]
    {S : SelectCircuit Out} (ν : AdvNoise S.noisy I) {q v : ℝ} (hq : 0 ≤ q) (hv : 0 ≤ v)
    (hν : ∀ l, ν.rate l ≤ q) {E : Set (S.L → Fault)} [DecidablePred (· ∈ E)]
    (h : Cov (ENNReal.ofReal q) E (ENNReal.ofReal v)) :
    ∑ i with (ν.real i).val ∈ E, ν.w i ≤ v := by
  classical
  let μ : OuterMeasure (S.L → Fault) :=
    ∑ i, ENNReal.ofReal (ν.w i) • OuterMeasure.dirac (ν.real i).val
  have hμ : ∀ A : Set (S.L → Fault), μ A =
      ENNReal.ofReal (∑ i with (ν.real i).val ∈ A, ν.w i) := fun A => by
    rw [ENNReal.ofReal_sum_of_nonneg fun i _ => ν.w_nonneg i, sum_filter]
    refine (congrFun (map_sum (FunLike.coeAddMonoidHom (OuterMeasure (S.L → Fault)) _ _)
      (fun i => ENNReal.ofReal (ν.w i) • OuterMeasure.dirac (ν.real i).val) univ) A).trans ?_
    rw [Finset.sum_apply]
    refine sum_congr rfl fun i _ => ?_
    change (ENNReal.ofReal (ν.w i) • OuterMeasure.dirac (ν.real i).val) A = _
    rw [smul_apply, OuterMeasure.dirac_apply, Set.indicator_apply, smul_eq_mul]
    split_ifs <;> simp
  have h1 := h μ 1 fun T => by
    change _ ≤ 1 * ENNReal.ofReal q ^ #T
    rw [hμ, one_mul, ← ENNReal.ofReal_pow hq]
    refine ENNReal.ofReal_le_ofReal ?_
    calc ∑ i with (ν.real i).val ∈ Sites (fun l => {F : S.L → Fault | F l ≠ 0}) T, ν.w i
        ≤ ∑ i with T ⊆ ν.path i, ν.w i := by
          refine sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) fun i _ _ => ν.w_nonneg i
          rw [mem_filter] at hi ⊢
          refine ⟨hi.1, fun l hl => ?_⟩
          by_contra hc
          exact hi.2 l hl ((ν.real i).property l hc)
      _ ≤ ∏ l ∈ T, ν.rate l := ν.sum_superset_le T
      _ ≤ ∏ _l ∈ T, q := prod_le_prod₀ (fun l _ => ν.rate_nonneg l) fun l _ => hν l
      _ = q ^ #T := prod_const q
  rw [hμ, one_mul] at h1
  convert (ENNReal.ofReal_le_ofReal_iff hv).mp h1

/-- **The level reduction of an encoded circuit**: if the simulated faults have the weights of local
stochastic noise of rate `q'`, noise of rate `q` on the encoded circuit has the outcome distribution
of noise of rate `q'` on `D`. -/
theorem levelReduces_encode {Out : Type} [Fintype Out] [DecidableEq Out] (D : Circuit Out)
    {j M : ℕ} {B : SelectCircuit (Bool × Frame j)} {out : Bool × Addr j → B.Q}
    {acc : (B.L → Fault) → Bool} {n : (B.L → Fault) → Bool → Bool → Noise j}
    {cb : (B.L → Fault) → (B.L → Bool) → Bool → Bool} (hB : IsBell B out acc n cb) {q q' : ℝ}
    (hq : 0 ≤ q) (hq' : 0 ≤ q')
    (h : ∀ S : Finset D.L, Cov (ENNReal.ofReal q) {F : EncL D B M → Fault | ∀ l ∈ S,
      trackF D (errAt D (fun i => n (partGot (fun _ => acc) F F i)) fun y => F (Sum.inr y)) l ≠ 0}
        (ENNReal.ofReal q' ^ #S)) (I : Type) [Fintype I] :
    LevelReduces I (encode D B out M).noisy (CSSTower.noisy D) q q' := by
  classical
  intro ν hν
  let f : (EncL D B M → Fault) → D.L → Fault := fun F =>
    trackF D (errAt D (fun i => n (partGot (fun _ => acc) F F i)) fun y => F (Sum.inr y))
  refine ⟨{
    w := ν.w
    w_nonneg := ν.w_nonneg
    w_sum := ν.w_sum
    path := fun i => {l | f (ν.real i).val l ≠ 0}
    real := fun i => ⟨f (ν.real i).val, fun l hl => by simpa using hl⟩
    rate := fun _ => q'
    sum_superset_le := fun S => ?_ }, ?_, fun _ => le_rfl⟩
  · have h1 := sum_le_of_cov ν hq (pow_nonneg hq' #S) hν (by
      rw [ENNReal.ofReal_pow hq']
      exact h S)
    rw [prod_const]
    refine le_trans (le_of_eq (sum_congr (filter_congr fun i _ => ?_) fun _ _ => rfl)) h1
    rw [subset_iff]
    simp only [mem_filter, mem_univ, true_and]
    rfl
  · funext x
    refine sum_congr rfl fun i _ => congrArg (ν.w i * ·) ?_
    exact (congrFun (lawOf_encode D hB (ν.real i).val) x).symm

/-! ### The strengths at the rate `67 / 100000` -/

/-- **The value of a fixed-point number** as a real number. -/
theorem up_eq_ofReal (a : ℕ) : up a = ENNReal.ofReal (a / 10 ^ 40) := by
  rw [up, ratHom, RingHom.comp_apply, ENNReal.ofReal]
  refine congrArg ENNReal.ofNNReal (NNReal.eq ?_)
  rw [Real.coe_toNNReal _ (by positivity)]
  norm_num [unit]

/-- The strengths of the errors of a test, for Bell pairs with the strengths `s`. -/
def testUp (s : PairStr) (m : Bool) (l : ℕ) : ℕ :=
  3 * mulUp (geoUp s.2) (s.1 m l) + 3 * leafStr rateUp l

theorem testStr_le_testUp (s : PairStr) (m : Bool) (l : ℕ) :
    testStr (up rateUp) (up (geoUp s.2)) (fun l => up (s.1 m l)) l ≤ up (testUp s m l) := by
  rw [testStr, testUp, up_add, up_mul, up_mul, leafStr_up]
  exact add_le_add (mul_le_mul_right (up_mul_up _ _) _) le_rfl

/-- **The strengths of the tests with the Bell pairs of level `14`**, evaluated by the kernel: a
test fails with probability at most `81 / 10 ^ 32`, and a Bell pair is rejected with probability at
most `3 / 10 ^ 8`. -/
theorem testUp_pairUp : (pairUp 13).2 ≤ 3 * 10 ^ 32 ∧ ∀ m,
    (decUp (testUp (pairUp 13) m) 14).2.1 + (decUp (testUp (pairUp 13) m) 14).2.2 ≤
      81 * 10 ^ 8 := by
  decide +kernel

section Fib

variable {Out : Type} (D : Circuit Out)

/-- **The Fibonacci scheme for the circuit `D`**: the encoded circuit with the Bell pairs of level
`14`, each prepared in four attempts. -/
noncomputable abbrev fibEncode : SelectCircuit Out :=
  encode D (pairCirc 13).1 (pairCirc 13).2 3

variable [Fintype Out] [DecidableEq Out]

/-- **The Fibonacci scheme as a level reduction**: adversarial local stochastic noise of rate
`67 / 100000` on the encoded circuit has the outcome distribution of adversarial local stochastic
noise of rate `24 / 10 ^ 8` on `D`. -/
theorem levelReduces_fibEncode (I : Type) [Fintype I] :
    LevelReduces I (fibEncode D).noisy (CSSTower.noisy D) (67 / 100000) (24 / 10 ^ 8) := by
  obtain ⟨acc, n, cb, hB, hG⟩ := good_pairCirc 13
  refine levelReduces_encode D hB (by norm_num) (by norm_num) (fun S => ?_) I
  have h1 : ENNReal.ofReal (67 / 100000) = up rateUp := by
    rw [up_eq_ofReal]
    norm_num [rateUp]
  have h2 : ENNReal.ofReal (24 / 10 ^ 8) = 8 * up (3 * 10 ^ 32) := by
    rw [up_eq_ofReal, ← ENNReal.ofReal_ofNat 8, ← ENNReal.ofReal_mul (by norm_num)]
    norm_num
  have h3 : up (81 * 10 ^ 8) = up (3 * 10 ^ 32) ^ 4 := by
    rw [up_eq_ofReal, up_eq_ofReal, ← ENNReal.ofReal_pow (by positivity)]
    norm_num
  rw [h1, h2]
  refine cov_track D hG (one_le_geoUp _) (sum_pow_le_geoUp _) (fun m => ?_)
    (pow_le_pow_left' (up_mono testUp_pairUp.1) 4) ?_ S
  · have h4 := decW_le_decUp (j := 14) fun l _ => testStr_le_testUp (pairUp 13) m l
    refine (add_le_add h4.2.1 h4.2.2).trans ?_
    rw [← up_add, ← h3]
    exact up_mono (testUp_pairUp.2 m)
  · rw [← up_unit]
    exact up_mono (by norm_num)

end Fib

section Card

variable {Out : Type}

/-- The number of locations of the encoded circuit for every location of `D`: `M + 1` attempts at
two Bell pairs, and seven transversal locations on blocks of level `j`. -/
def encFactor {j : ℕ} (B : SelectCircuit (Bool × Frame j)) (M : ℕ) : ℕ :=
  2 * ((M + 1) * Fintype.card B.L) + Fintype.card (Addr j) * 7

/-- **The overhead of the encoding**: a constant number of locations for every location of `D`. -/
theorem card_encode (D : Circuit Out) {j : ℕ} (B : SelectCircuit (Bool × Frame j))
    (out : Bool × Addr j → B.Q) (M : ℕ) :
    Fintype.card (encode D B out M).L = encFactor B M * Fintype.card D.L := by
  change Fintype.card ((Σ _ : D.L × Bool, Fin (M + 1) × B.L) ⊕ (Addr j × (D.L × Fin 7))) = _
  rw [Fintype.card_sum, Fintype.card_sigma, sum_const, card_univ]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, smul_eq_mul]
  rw [encFactor]
  ring

end Card

end FibonacciScheme
