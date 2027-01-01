/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedDirect.DirectThreshold
import FTQCLean.FT.Threshold.BiasedDirect.InjectReduce

/-!
# The rates of the encoded circuit with injection

The encoded circuit with injection has Bell pairs of level `20` on blocks of seven qubits, prepared
in four attempts each, and five rounds of every parity (`BiasedDirect.injSchemeNoisy`). If the
dephasing faults have rate at most `3.51 × 10⁻³` and the other faults at most `3.51 × 10⁻⁷`, then
the noise is simulated by causal faults on the level with the rate `577 / 10 ^ 4` at the first waits
of the register, which receive the magic states, and the rate `3 / 10 ^ 6` at the other locations
(`BiasedDirect.exists_reduce_injScheme`).

The kernel evaluates the recursion of the strengths (`BiasedDirect.injUp_dirStr`): an injection has
an error with probability at most `546 / 10 ^ 4`, and a test fails with probability at most
`10 ^ (-1200)`. The number of levels is large, since the interpolation between the two bounds takes
the `54`-th root of the second one.

## Main definitions

* `BiasedDirect.injUp`: the strength of an error of an injection, as a fixed-point number.
* `BiasedDirect.InjSchemeL`, `BiasedDirect.injSchemeNoisy`: the locations of the encoded circuit
  with injection, and the noisy circuit.

## Main statements

* `BiasedDirect.injUp_dirStr`: the strengths, evaluated by the kernel.
* `BiasedDirect.exists_reduce_injScheme`: **the reduction to the level.**

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Section V; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Section 15.5.
-/

open Finset CSSTower WeightedCover
open scoped ENNReal

namespace BiasedDirect

open FibonacciScheme BS5Tower BS5Inj BS5Causal

/-! ### The strength of an injection -/

/-- The weight of an error of a record beside the path. -/
def sideQUp (Q : Bool → ℕ) (s : RepStr) (m : Bool) : ℕ :=
  bif m then badUp Q 5 s.mk s.cst s.2.1.2.2 0 else 5 * 5 * 7 * Q true + voteFive Q 2

/-- The weight of an error of the record at the first address. -/
def orgQUp (Q : Bool → ℕ) (s : RepStr) (m : Bool) : ℕ :=
  bif m then badUp Q 5 s.mk s.cst s.2.1.2.2 1 + (5 * 5 * 7 * Q true + 6 * Q false)
  else 5 * 5 * 7 * Q true + voteFive Q 3

/-- The strengths of the errors beside the path. -/
def sideTest (Q : Bool → ℕ) (s : RepStr) (m : Bool) (l : ℕ) : ℕ :=
  mulUp (geoUp s.2.2) (s.1 m l) + leafStr (sideQUp Q s m) l

/-- **The strength of an error of an injection** in the picture `m`. -/
def injUp (Q : Bool → ℕ) (s : RepStr) (j : ℕ) (m : Bool) : ℕ :=
  powUp s.2.2 4 + ((bif m then Q false + Q true else Q true) +
    (∑ l ∈ range (j + 1), mulUp (geoUp s.2.2) (s.1 m l) + orgQUp Q s m +
      sideUp (sideTest Q s m) j))

theorem sideQ_le {Q : Bool → ℕ} (s : RepStr) (m : Bool) :
    sideQ 3 2 (rateE Q) (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1)
      (up s.2.1.2.2) m ≤ up (sideQUp Q s m) := by
  cases m
  · change ((5 * 5 * 7 : ℕ) : ℝ≥0∞) * rateE Q true + voteC 7 2 (rateE Q) 2 ≤
      up (5 * 5 * 7 * Q true + voteFive Q 2)
    rw [up_add, up_mul]
    exact add_le_add le_rfl (voteC_five 2)
  · exact badC_le (up_mul_up _ _) (up_mul_up _ _)

theorem orgQ_le {Q : Bool → ℕ} (s : RepStr) (m : Bool) :
    orgQ 3 2 (rateE Q) (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1)
      (up s.2.1.2.2) m ≤ up (orgQUp Q s m) := by
  cases m
  · change ((5 * 5 * 7 : ℕ) : ℝ≥0∞) * rateE Q true + voteC 7 2 (rateE Q) 3 ≤
      up (5 * 5 * 7 * Q true + voteFive Q 3)
    rw [up_add, up_mul]
    exact add_le_add le_rfl (voteC_five 3)
  · change badC 3 5 _ _ _ _ 1 + (((5 * 5 * 7 : ℕ) : ℝ≥0∞) * rateE Q true +
      ((6 : ℕ) : ℝ≥0∞) * rateE Q false) ≤
        up (badUp Q 5 s.mk s.cst s.2.1.2.2 1 + (5 * 5 * 7 * Q true + 6 * Q false))
    rw [up_add, up_add, up_mul, up_mul]
    exact add_le_add (badC_le (up_mul_up _ _) (up_mul_up _ _)) le_rfl

/-- **The strength of an injection** is at most the rounded one. -/
theorem injStr_le_injUp {Q : Bool → ℕ} (s : RepStr) (j : ℕ) (m : Bool) :
    injStr 3 2 3 (rateE Q) (fun l => up (geoUp s.2.2) * up (s.1 m l))
      (up (geoUp s.2.2) * up s.2.1.1) (up (geoUp s.2.2) * up s.2.1.2.1) (up s.2.1.2.2)
        (up s.2.2) j m ≤ up (injUp Q s j m) := by
  rw [injStr, injUp, pathStr, up_add, up_add, up_add, up_add, up_sum]
  refine add_le_add (up_pow _ 4) (add_le_add ?_ (add_le_add (add_le_add
    (sum_le_sum fun l _ => up_mul_up _ _) (orgQ_le s m)) (sideW_le_sideUp fun l _ => ?_)))
  · cases m
    · exact le_rfl
    · exact (up_add _ _).symm.le
  · rw [sideTest, up_add]
    exact add_le_add (up_mul_up _ _) (leafStr_le (sideQ_le s m) l)

/-! ### The strengths at the rates `3.51 × 10⁻³` and `3.51 × 10⁻⁷` -/

/-- **The rates as fixed-point numbers**: `3.51 × 10⁻³ + 3.51 × 10⁻⁷` for the dephasing faults and
`3.51 × 10⁻⁷` for the others. -/
def rateInj (k : Bool) : ℕ :=
  bif k then 351 * (unit / 10 ^ 9) else 351 * (unit / 10 ^ 5) + 351 * (unit / 10 ^ 9)

/-- **The strengths with the Bell pairs of level `20`**, evaluated by the kernel: a Bell pair is
rejected with probability at most `10 ^ (-300)`, a test fails with probability at most
`10 ^ (-1200)`, and an injection has an error with probability at most `546 / 10 ^ 4`. -/
theorem injUp_dirStr : (dirStr rateInj 19).2.2 ≤ unit / 10 ^ 300 ∧
    (∀ m, (decUp (cellTest rateInj (dirStr rateInj 19) m) 20).2.1 +
      (decUp (cellTest rateInj (dirStr rateInj 19) m) 20).2.2 ≤ unit / 10 ^ (300 * 4)) ∧
        injUp rateInj (dirStr rateInj 19) 20 false + injUp rateInj (dirStr rateInj 19) 20 true ≤
          546 * (unit / 10 ^ 4) := by
  decide +kernel

theorem kindRate_eq_rateInj : kindRate (351 / 10 ^ 5) (351 / 10 ^ 9) = rateE rateInj := by
  have h1 : up (351 * (unit / 10 ^ 9)) = ENNReal.ofReal (351 / 10 ^ 9) := by
    rw [up_frac 351 (by norm_num)]
    norm_num
  have h2 : up (351 * (unit / 10 ^ 5)) = ENNReal.ofReal (351 / 10 ^ 5) := by
    rw [up_frac 351 (by norm_num)]
    norm_num
  funext k
  cases k
  · refine Eq.trans ?_ (up_add _ _).symm
    rw [h1, h2]
    exact ENNReal.ofReal_add (by norm_num) (by norm_num)
  · exact h1.symm

/-- The value of a power of ten. -/
theorem up_unit_div {e : ℕ} (he : e ≤ 1500) : up (unit / 10 ^ e) = ENNReal.ofReal (1 / 10 ^ e) := by
  rw [← one_mul (unit / 10 ^ e), up_frac 1 he, Nat.cast_one]

theorem up_unit_div_mul {e k : ℕ} (he : e * k ≤ 1500) (hk : k ≠ 0) :
    up (unit / 10 ^ (e * k)) = up (unit / 10 ^ e) ^ k := by
  rw [up_unit_div he, up_unit_div ((Nat.le_mul_of_pos_right e (Nat.pos_of_ne_zero hk)).trans he),
    ← ENNReal.ofReal_pow (by positivity), one_div_pow, pow_mul]

/-! ### The scheme -/

section Scheme

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out}

/-- **The locations of the encoded circuit with injection for the level `X`**: Bell pairs of level
`20` on blocks of seven qubits, prepared in four attempts each, and five rounds of every parity. -/
abbrev InjSchemeL (X : JLevel A) : Type := DirInjL (injSet X) 20 3 3 2 (dirPair 19).1

theorem exists_isRepBell_dirPair (n : ℕ) :
    ∃ acc N cb e, IsRepBell (dirPair n).1 (dirPair n).2 acc N cb e := by
  obtain ⟨-, acc, N, cb, e, hB, -⟩ := repOk_dirPair (Q := rateInj) n
  exact ⟨acc, N, cb, e, hB⟩

/-- **The noisy circuit of the encoded level with injection** under biased noise. -/
noncomputable abbrev injSchemeNoisy {X : JLevel A} (hg : JGood X) :
    NoisyCircuit (InjSchemeL X ⊕ InjSchemeL X) Out :=
  injNoisy hg (exists_isRepBell_dirPair 19) 3 2 (dirFrame 19)

/-- **Biased noise on the encoded level is simulated by causal faults on the level** with the rate
`577 / 10 ^ 4` at the first waits of the register and `3 / 10 ^ 6` at the other locations, if the
dephasing faults have rate at most `3.51 × 10⁻³` and the other faults at most `3.51 × 10⁻⁷`. -/
theorem exists_reduce_injScheme {X : JLevel A} (hg : JGood X) {I : Type} [Fintype I]
    (ν : AdvNoise (injSchemeNoisy hg) I) (hν : ∀ l, ν.rate (.inl l) ≤ 351 / 10 ^ 5)
    (hν' : ∀ l, ν.rate (.inr l) ≤ 351 / 10 ^ 9) :
    ∃ ν' : AdvNoise (cnoisyJ X hg) I, ν'.out = ν.out ∧
      ∀ l, ν'.rate l = if l ∈ injSet X then 577 / 10 ^ 4 else 3 / 10 ^ 6 := by
  obtain ⟨hg1, acc, n, cb, e, hB, hG⟩ := repOk_dirPair (Q := rateInj) 19
  refine exists_reduce_injNoisy (η₀ := 546 / 10 ^ 4) (δ := 8 * (1 / 10 ^ 300)) (k := 53) hB
    (isPhase_dirPair 19).1 (isPhase_dirPair 19).2 (dirFrame_out 19) (by norm_num) (by norm_num)
    (by norm_num) (by positivity) (by norm_num) (by norm_num) (by norm_num) ?_ (fun S hS => ?_)
    (fun b S => ?_) ν hν hν'
  · have h1 : ((10 : ℝ) ^ 6) ^ (53 + 1) = 10 ^ 24 * 10 ^ 300 := by
      rw [← pow_mul, ← pow_add]
    rw [div_pow, h1, ← div_div, mul_one_div, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
  · rw [kindRate_eq_rateInj]
    refine covK_injected (X.lv.slice 0) hG hg1 (one_le_geoUp _) (sum_pow_le_geoUp _) ?_ hS
    refine (add_le_add (injStr_le_injUp _ 20 false) (injStr_le_injUp _ 20 true)).trans ?_
    rw [← up_add]
    refine (up_mono injUp_dirStr.2.2).trans (le_of_eq ?_)
    rw [up_frac 546 (by norm_num)]
    norm_num
  · rw [kindRate_eq_rateInj]
    have h2 : ENNReal.ofReal (8 * (1 / 10 ^ 300)) = 8 * up (unit / 10 ^ 300) := by
      rw [up_unit_div (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h2]
    refine covK_directTrack (reb X.lv.B b (X.lv.roK 0)) hG hg1 (one_le_geoUp _)
      (sum_pow_le_geoUp _) (fun m => ?_) (pow_le_pow_left' (up_mono injUp_dirStr.1) 4) ?_ S
    · have h4 := decW_le_decUp (j := 20) fun l _ => testStr_le_cellTest (Q := rateInj)
        (dirStr rateInj 19) m l
      refine (add_le_add h4.2.1 h4.2.2).trans ?_
      rw [← up_add]
      exact (up_mono (injUp_dirStr.2.1 m)).trans
        (up_unit_div_mul (e := 300) (k := 4) (by norm_num) (by norm_num)).le
    · rw [← up_unit]
      exact up_mono (Nat.div_le_self _ _)

end Scheme

end BiasedDirect
