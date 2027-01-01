/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTMeasurement
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.ForMathlib.Probability.CondorcetJury
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Phase errors in a large cat state

A single phase error on a cat state of `m` qubits flips the outcome of the measurement for which
it is used. If each cat qubit has a phase error with probability `p`, independently, the cat
state is free of phase errors with probability `(1 - p) ^ m`, and the reported bit is flipped
with probability `(1 - (1 - 2 p) ^ m) / 2`. For `m p` of order one this is close to `1/2`, and
the outcome is nearly independent of the measured syndrome bit. Repetition with a majority vote
still reduces the error exponentially in the number of repetitions, but every decision rule
needs at least `(e^{4 m p} - 1) log (1 / (4 δ))` repetitions to reach the error `δ`.

## Main definitions

* `PauliFrame.CatCircuit.ofSupport M`: the cat-state measurement of a Pauli operator `M` with one
  cat qubit for each qubit in the support of `M`.
* `CatPhase.flipProb p m`: the probability `(1 - (1 - 2 p) ^ m) / 2` that the bit is flipped.

## Main statements

* `CatPhase.bit_eq_add_card`: phase errors on a set `S` of cat qubits flip the reported bit
  exactly when `|S|` is odd.
* `CatPhase.faultWeight_empty`: the cat state has no phase error with probability `(1 - p) ^ m`.
* `CatPhase.sum_flip_eq`: the probability that the reported bit is wrong is `flipProb p m`.
* `CatPhase.half_sub_flipProb_le`: it differs from `1/2` by at most `e^{- 2 m p} / 2`.
* `CatPhase.one_sub_maj_flipProb_le`: with `2 n + 1` repetitions the majority is wrong with
  probability at most `2 (1 - (1 - 2 p) ^ (2 m)) ^ n`.
* `CatPhase.half_mul_pow_le_error`: every rule that decides from `r` repetitions has total error
  at least `(1 - (1 - 2 p) ^ (2 m)) ^ r / 2` on the two values of the bit.
* `CatPhase.repetitions_ge`: hence an error `δ` needs `(e^{4 m p} - 1) log (1 / (4 δ))`
  repetitions.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 12.5.1, pp. 221-222.
-/

open Finset

namespace PauliFrame

section OfSupport

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **The cat state for a generator is as large as the weight of the generator** (Gottesman,
Section 12.5.1, p. 222): the measurement of `M` with one cat qubit for each qubit on which `M`
acts, that is, with `Symp.weight M` cat qubits (`CatCircuit.card_ofSupport`), whatever the number
of qubits of the code. -/
def CatCircuit.ofSupport (M : Symp ι F2) : CatCircuit ι (Symp.support M) where
  pos := Subtype.val
  pos_injective := Subtype.val_injective
  ctrl := Symp.mk (fun k ↦ Symp.x M k) (fun k ↦ Symp.z M k)

omit [DecidableEq ι] in
theorem CatCircuit.card_ofSupport (M : Symp ι F2) :
    Fintype.card (Symp.support M) = Symp.weight M :=
  Fintype.card_coe _

/-- The circuit measures `M`. -/
theorem CatCircuit.ofSupport_pauli (M : Symp ι F2) : (CatCircuit.ofSupport M).pauli = M := by
  have key : ∀ (f : ι → F2), (∀ i ∉ Symp.support M, f i = 0) → ∀ i,
      ∑ k ∈ (univ : Finset (Symp.support M)).filter (fun k : Symp.support M ↦ (k : ι) = i),
        f (k : ι) = f i := by
    intro f hf i
    by_cases hi : i ∈ Symp.support M
    · rw [Finset.sum_eq_single (⟨i, hi⟩ : Symp.support M)]
      · intro k hk hne
        exact absurd (Subtype.ext (mem_filter.1 hk).2) hne
      · intro h
        exact (h (mem_filter.2 ⟨mem_univ _, rfl⟩)).elim
    · rw [hf i hi]
      refine Finset.sum_eq_zero fun k hk ↦ absurd ?_ hi
      rw [← (mem_filter.1 hk).2]
      exact k.property
  apply Symp.ext_xz <;> funext i
  · exact key (Symp.x M) (fun i hi ↦ (Symp.notMem_support.1 hi).1) i
  · exact key (Symp.z M) (fun i hi ↦ (Symp.notMem_support.1 hi).2) i

end OfSupport

end PauliFrame

namespace CatPhase

open PauliFrame

/-! ### The probability of a wrong outcome -/

section Flip

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Phase errors on the set `S` of cat qubits. -/
def zFrame (S : Finset κ) : Symp κ F2 := Symp.mk 0 fun k ↦ if k ∈ S then 1 else 0

/-- **Phase errors of the cat state flip the outcome** (Gottesman, Section 12.5.1, p. 221): if
the gates and measurements are perfect and the cat state has phase errors on the qubits of `S`,
the reported bit differs from the commutation bit of the data by the parity of `|S|`. In
particular a single phase error makes the outcome wrong. -/
theorem bit_eq_add_card (C : CatCircuit ι κ) (e : Symp ι F2) (S : Finset κ) :
    C.bit e (zFrame S) ⟨0, 0, 0⟩ = Symp.form e C.pauli + (#S : F2) := by
  rw [C.bit_eq]
  congr 1
  simp [zFrame]

/-- **A cat state of `m` qubits has no phase error with probability `(1 - p) ^ m`** (Gottesman,
Section 12.5.1, p. 222). -/
theorem faultWeight_empty (p : ℝ) :
    faultWeight (fun _ : κ ↦ p) ∅ = (1 - p) ^ Fintype.card κ := by
  simp [faultWeight, card_univ]

/-- The probability that an odd number of `m` cat qubits have a phase error. -/
noncomputable def flipProb (p : ℝ) (m : ℕ) : ℝ := (1 - (1 - 2 * p) ^ m) / 2

/-- The expectation of the sign `(-1) ^ |S|` over independent phase errors `S`. -/
theorem sum_neg_one_pow_mul_faultWeight (p : ℝ) :
    ∑ S : Finset κ, (-1) ^ #S * faultWeight (fun _ ↦ p) S = (1 - 2 * p) ^ Fintype.card κ := by
  have h := prod_add (fun _ : κ ↦ -p) (fun _ ↦ 1 - p) univ
  rw [prod_const, card_univ, powerset_univ] at h
  rw [show 1 - 2 * p = -p + (1 - p) by ring, h]
  refine sum_congr rfl fun S _ ↦ ?_
  rw [faultWeight, prod_const, prod_const, prod_const, prod_const, ← mul_assoc, ← mul_pow,
    neg_one_mul, compl_eq_univ_sdiff]

/-- **The probability of a wrong outcome** (Gottesman, Section 12.5.1, p. 222): with independent
phase errors of probability `p` on the `m` cat qubits, the reported bit differs from the
commutation bit of the data with probability `(1 - (1 - 2 p) ^ m) / 2`. -/
theorem sum_flip_eq (C : CatCircuit ι κ) (e : Symp ι F2) (p : ℝ) :
    ∑ S : Finset κ with C.bit e (zFrame S) ⟨0, 0, 0⟩ ≠ Symp.form e C.pauli,
      faultWeight (fun _ ↦ p) S = flipProb p (Fintype.card κ) := by
  have hodd : ∀ S : Finset κ, C.bit e (zFrame S) ⟨0, 0, 0⟩ ≠ Symp.form e C.pauli ↔ Odd #S := by
    intro S
    rw [bit_eq_add_card, ne_eq, add_eq_left, ZMod.natCast_eq_zero_iff_even, Nat.not_even_iff_odd]
  have h1 : ∀ S : Finset κ, (if Odd #S then faultWeight (fun _ : κ ↦ p) S else 0) =
      (faultWeight (fun _ ↦ p) S - (-1) ^ #S * faultWeight (fun _ ↦ p) S) / 2 := by
    intro S
    split_ifs with h
    · rw [h.neg_one_pow]
      ring
    · rw [(Nat.not_odd_iff_even.1 h).neg_one_pow]
      ring
  simp only [hodd, sum_filter, h1]
  rw [← sum_div, sum_sub_distrib, sum_faultWeight, sum_neg_one_pow_mul_faultWeight, flipProb]

end Flip

/-! ### The outcome is nearly random for large cat states -/

theorem one_sub_two_mul_pow_le {p : ℝ} (hp1 : p ≤ 1 / 2) (m : ℕ) :
    (1 - 2 * p) ^ m ≤ Real.exp (-(2 * (m * p))) := by
  have h : 1 - 2 * p ≤ Real.exp (-(2 * p)) := by
    have := Real.add_one_le_exp (-(2 * p))
    linarith
  calc (1 - 2 * p) ^ m ≤ Real.exp (-(2 * p)) ^ m := pow_le_pow_left₀ (by linarith) h m
    _ = Real.exp (-(2 * (m * p))) := by
      rw [← Real.exp_natCast_mul]
      congr 1
      ring

/-- **The outcome is nearly uniformly random when `m p` is large** (Gottesman, Section 12.5.1,
p. 222): the reported bit is wrong with probability at most `1/2` and at least
`1/2 - e^{-2 m p} / 2`. -/
theorem half_sub_flipProb_le {p : ℝ} (hp1 : p ≤ 1 / 2) (m : ℕ) :
    flipProb p m ≤ 1 / 2 ∧ 1 / 2 - Real.exp (-(2 * (m * p))) / 2 ≤ flipProb p m := by
  have h := one_sub_two_mul_pow_le hp1 m
  have h0 : 0 ≤ (1 - 2 * p) ^ m := pow_nonneg (by linarith) m
  unfold flipProb
  constructor <;> linarith

theorem flipProb_nonneg {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m : ℕ) : 0 ≤ flipProb p m := by
  have : (1 - 2 * p) ^ m ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  unfold flipProb
  linarith

theorem four_mul_flipProb (p : ℝ) (m : ℕ) :
    4 * (flipProb p m * (1 - flipProb p m)) = 1 - (1 - 2 * p) ^ (2 * m) := by
  rw [flipProb, mul_comm 2 m, pow_mul]
  ring

/-- **Repetition reduces the error exponentially** (Gottesman, Section 12.5.1, p. 222): the
majority of `2 n + 1` independent measurements, each wrong with probability `flipProb p m`, is
wrong with probability at most `2 (1 - (1 - 2 p) ^ (2 m)) ^ n`. The probability that the majority
is right is `CondorcetJury.maj (1 - flipProb p m) n`. -/
theorem one_sub_maj_flipProb_le {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m n : ℕ) :
    1 - CondorcetJury.maj (1 - flipProb p m) n ≤ 2 * (1 - (1 - 2 * p) ^ (2 * m)) ^ n := by
  have h := (half_sub_flipProb_le hp1 m).1
  have h0 := flipProb_nonneg hp hp1 m
  refine (CondorcetJury.one_sub_maj_le (by linarith) (by linarith) n).trans_eq ?_
  rw [← four_mul_flipProb]
  ring

/-! ### Many repetitions are needed -/

section Repetitions

variable {r : ℕ}

/-- The probability of the record `x` of `r` independent measurements of the bit `s`, each wrong
with probability `ε`. -/
def recordProb (ε : ℝ) (s : F2) (x : Fin r → F2) : ℝ := ∏ i, if x i = s then 1 - ε else ε

theorem recordProb_nonneg {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (s : F2) (x : Fin r → F2) :
    0 ≤ recordProb ε s x :=
  prod_nonneg fun i _ ↦ by split_ifs <;> linarith

theorem sum_recordProb (ε : ℝ) (s : F2) : ∑ x : Fin r → F2, recordProb ε s x = 1 := by
  have h := (prod_univ_sum (fun _ : Fin r ↦ (univ : Finset F2))
    fun _ y ↦ if y = s then 1 - ε else ε).symm
  rw [Fintype.piFinset_univ] at h
  simp only [recordProb]
  rw [h]
  have h1 : ∑ y : F2, (if y = s then 1 - ε else ε) = 1 := by
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
      rw [show (Finset.univ : Finset F2) = {0, 1} by decide, Finset.sum_pair (by decide)] <;> simp
  rw [h1, prod_const_one]

theorem recordProb_mul (ε : ℝ) (x : Fin r → F2) :
    recordProb ε 0 x * recordProb ε 1 x = (ε * (1 - ε)) ^ r := by
  rw [recordProb, recordProb, ← prod_mul_distrib]
  rw [prod_congr rfl fun i _ ↦ ?_, prod_const, card_univ, Fintype.card_fin]
  rcases F2.eq_zero_or_eq_one (x i) with h | h <;> rw [h] <;> simp
  ring

/-- **Every decision rule has a minimal error**: a rule `g` that decides the value of the bit
from the record of `r` independent measurements, each wrong with probability `ε`, has error
probabilities on the two values of the bit that add up to at least `(4 ε (1 - ε)) ^ r / 2`. -/
theorem half_mul_pow_le {ε : ℝ} (h0 : 0 ≤ ε) (h1 : ε ≤ 1) (g : (Fin r → F2) → F2) :
    (4 * (ε * (1 - ε))) ^ r / 2 ≤
      ∑ x with g x ≠ 0, recordProb ε 0 x + ∑ x with g x ≠ 1, recordProb ε 1 x := by
  set P := recordProb (r := r) ε 0
  set Q := recordProb (r := r) ε 1
  have hP : ∀ x, 0 ≤ P x := recordProb_nonneg h0 h1 0
  have hQ : ∀ x, 0 ≤ Q x := recordProb_nonneg h0 h1 1
  have hmin : ∑ x, min (P x) (Q x) ≤ ∑ x with g x ≠ 0, P x + ∑ x with g x ≠ 1, Q x := by
    rw [sum_filter, sum_filter, ← sum_add_distrib]
    refine sum_le_sum fun x _ ↦ ?_
    by_cases hg : g x = 0
    · simp [hg]
    · simp only [ne_eq, hg, not_false_eq_true, ↓reduceIte]
      refine (min_le_left _ _).trans (le_add_of_nonneg_right ?_)
      split_ifs <;> [exact le_rfl; exact hQ x]
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun x ↦ √(min (P x) (Q x)))
    (fun x ↦ √(max (P x) (Q x)))
  have e : ∀ x, √(min (P x) (Q x)) * √(max (P x) (Q x)) = √((ε * (1 - ε)) ^ r) := fun x ↦ by
    rw [← Real.sqrt_mul (le_min (hP x) (hQ x)), min_mul_max, recordProb_mul]
  have e1 : ∀ x, √(min (P x) (Q x)) ^ 2 = min (P x) (Q x) := fun x ↦
    Real.sq_sqrt (le_min (hP x) (hQ x))
  have e2 : ∀ x, √(max (P x) (Q x)) ^ 2 = max (P x) (Q x) := fun x ↦
    Real.sq_sqrt (le_max_of_le_left (hP x))
  have hmax : ∑ x, max (P x) (Q x) ≤ 2 := by
    calc ∑ x, max (P x) (Q x) ≤ ∑ x, (P x + Q x) :=
          sum_le_sum fun x _ ↦ max_le_add_of_nonneg (hP x) (hQ x)
      _ = 2 := by rw [sum_add_distrib, sum_recordProb, sum_recordProb]; norm_num
  have hε : 0 ≤ (ε * (1 - ε)) ^ r := pow_nonneg (mul_nonneg h0 (by linarith)) r
  simp only [e, e1, e2, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
    at hcs
  rw [mul_pow, Real.sq_sqrt hε, show Fintype.card F2 = 2 from rfl] at hcs
  have h4 : ((2 ^ r : ℕ) : ℝ) ^ 2 * (ε * (1 - ε)) ^ r = (4 * (ε * (1 - ε))) ^ r := by
    rw [mul_pow 4, show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_mul, mul_comm 2 r, pow_mul]
    push_cast
    rfl
  rw [h4] at hcs
  have hm0 : 0 ≤ ∑ x, min (P x) (Q x) := sum_nonneg fun x _ ↦ le_min (hP x) (hQ x)
  have := hcs.trans (mul_le_mul_of_nonneg_left hmax hm0)
  linarith

/-- **Every decision rule on `r` cat-state measurements errs** with total probability at least
`(1 - (1 - 2 p) ^ (2 m)) ^ r / 2` on the two values of the syndrome bit. -/
theorem half_mul_pow_le_error {p : ℝ} (hp : 0 ≤ p) (hp1 : p ≤ 1 / 2) (m : ℕ)
    (g : (Fin r → F2) → F2) :
    (1 - (1 - 2 * p) ^ (2 * m)) ^ r / 2 ≤
      ∑ x with g x ≠ 0, recordProb (flipProb p m) 0 x +
        ∑ x with g x ≠ 1, recordProb (flipProb p m) 1 x := by
  rw [← four_mul_flipProb]
  exact half_mul_pow_le (flipProb_nonneg hp hp1 m)
    ((half_sub_flipProb_le hp1 m).1.trans (by norm_num)) g

/-- **For `m p` of order one or larger, many repetitions are needed** (Gottesman, Section 12.5.1,
p. 222): if a rule decides the syndrome bit from `r` measurements with cat states of `m` qubits,
and errs with probability at most `δ` for each value of the bit, then
`r ≥ (e^{4 m p} - 1) log (1 / (4 δ))`. The number of repetitions grows exponentially in `m p`. -/
theorem repetitions_ge {p δ : ℝ} (hp : 0 < p) (hp1 : p ≤ 1 / 2) {m : ℕ} (hm : m ≠ 0)
    (g : (Fin r → F2) → F2)
    (h0 : ∑ x with g x ≠ 0, recordProb (flipProb p m) 0 x ≤ δ)
    (h1 : ∑ x with g x ≠ 1, recordProb (flipProb p m) 1 x ≤ δ) :
    (Real.exp (4 * (m * p)) - 1) * Real.log (1 / (4 * δ)) ≤ r := by
  have hmp : 0 < (m : ℝ) * p := mul_pos (by exact_mod_cast Nat.pos_of_ne_zero hm) hp
  have hE : 0 < Real.exp (4 * (m * p)) - 1 := by
    have := Real.add_one_lt_exp (x := 4 * (m * p)) (by positivity)
    linarith
  set b := (1 - 2 * p) ^ (2 * m) with hb
  have hb0 : 0 ≤ b := pow_nonneg (by linarith) _
  have hbE : b ≤ Real.exp (-(4 * (m * p))) := by
    refine (one_sub_two_mul_pow_le hp1 (2 * m)).trans_eq ?_
    congr 1
    push_cast
    ring
  have hE1 : Real.exp (-(4 * (m * p))) < 1 := Real.exp_lt_one_iff.2 (by linarith)
  have hb1 : 0 < 1 - b := by linarith
  have hle : (1 - b) ^ r ≤ 4 * δ := by
    have := half_mul_pow_le_error hp.le hp1 m g
    rw [← hb] at this
    linarith
  -- `log (1 / (4 δ)) ≤ r log (1 / (1 - b)) ≤ r b / (1 - b) ≤ r / (e^{4 m p} - 1)`
  have hlog : Real.log (1 / (4 * δ)) ≤ r * Real.log (1 / (1 - b)) := by
    rw [← Real.log_pow, one_div, one_div, inv_pow, Real.log_inv, Real.log_inv, neg_le_neg_iff]
    exact Real.log_le_log (pow_pos hb1 r) hle
  have hlog2 : Real.log (1 / (1 - b)) ≤ b / (1 - b) := by
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  have hfrac : (Real.exp (4 * (m * p)) - 1) * (b / (1 - b)) ≤ 1 := by
    rw [← mul_div_assoc, div_le_one hb1]
    have hee : Real.exp (4 * (m * p)) * Real.exp (-(4 * (m * p))) = 1 := by
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
    have := mul_le_mul_of_nonneg_left hbE (Real.exp_pos (4 * (m * p))).le
    linarith
  calc (Real.exp (4 * (m * p)) - 1) * Real.log (1 / (4 * δ))
      ≤ (Real.exp (4 * (m * p)) - 1) * (r * (b / (1 - b))) := by
        refine mul_le_mul_of_nonneg_left (hlog.trans ?_) hE.le
        exact mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg r)
    _ = r * ((Real.exp (4 * (m * p)) - 1) * (b / (1 - b))) := by ring
    _ ≤ r * 1 := mul_le_mul_of_nonneg_left hfrac (Nat.cast_nonneg r)
    _ = r := mul_one _

end Repetitions

end CatPhase
