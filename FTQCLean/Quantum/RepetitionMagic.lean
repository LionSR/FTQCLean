/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Combinatorics.BooleanCube.Bonami
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic

/-!
# Repetition codes do not distil `T`-type states below `√3 (√2 − 1)`

Bravyi and Kitaev (quant-ph/0403025) distil the `T`-type magic state, of Bloch vector
`r (1, 1, 1)/√3`, from every `r > √(3/7) ≈ 0.655`; the stabilizer octahedron meets that axis at
`r = 1/√3`; whether the states in between are distillable is open. Reichardt (quant-ph/0411036)
distils with the Steane code every state beyond an edge plane `|v_a| + |v_b| = 1` of the
octahedron, and remarks that the two-qubit code of `ZZ` takes a `T`-axis state off the axis.

Here we treat one round of the `n`-qubit repetition code, for every `n ≥ 1`: measure the parities
of all pairs of qubits (in the eigenbasis of the parities, so the code of `X X` or, after a
Hadamard gate on some qubits, the same on inputs `H ρ H`, of Bloch vector `(a, −a, a)`),
keep any syndrome, and read the logical qubit. Each input is the `T`-axis state with Bloch
components `a = r/√3`.
In the eigenbasis `|+⟩, |−⟩` of the measured operator its entries are `(1 + a)/2`, `(1 − a)/2` on
the diagonal and `a (1 ± i)/2` off it (`RepetitionMagic.ent`, `RepetitionMagic.ent_eq`); the sign
`±` is the pattern of Hadamard gates. A syndrome fixes the pattern `s` of the qubits up to a global
flip (`RepetitionMagic.mem_syn_iff`), and the logical output is the `2 × 2` matrix of the product
state on `|s⟩, |s̄⟩` (`RepetitionMagic.out`).

## Main statements

With `v` the Bloch vector of the output (`RepetitionMagic.bloch`), for every `n ≥ 1`, every
pattern of Hadamard gates and every syndrome:

* `RepetitionMagic.no_edge`: if `0 ≤ a ≤ √2 − 1`, then `|v_a| + |v_b| ≤ 1` for every two axes: the
  output is not beyond any edge plane, so Reichardt's `H`-type distillation does not apply.
* `RepetitionMagic.no_gain`: if `1/3 ≤ a ≤ √2 − 1`, then `|v_x| + |v_y| + |v_z| ≤ 3 a`: after the
  best Clifford correction and twirl the `T`-axis radius does not increase.
* `RepetitionMagic.edge_sharp`: for every even `n ≥ 2`, the all-equal syndrome with no Hadamard
  gates takes every `a ∈ (√2 − 1, 1)` beyond an edge plane. So `r₁ = √3 (√2 − 1) ≈ 0.7174` is
  sharp, for every even `n`.

In terms of `r`: one round of a repetition code with any pattern of Hadamard gates and any
syndrome neither crosses an edge plane nor improves `r` for `1/√3 ≤ r ≤ √3 (√2 − 1)`, uniformly in
`n`. For `n = 2` (Reichardt's `ZZ` code) the threshold is presumably known. Since `√3 (√2 − 1)` is
above `√(3/7)`, this says nothing new about the threshold of the `T` direction itself: it rules
out one infinite family of codes, used once.

## Not proved

Repeated rounds, other codes, several logical qubits, acceptance of several syndromes with
different corrections. The general framework of stabilizer operations of
`FTQCLean.Quantum.BoundMagic` is not used: the round is written out as matrices.
-/

open Finset

namespace RepetitionMagic

/-! ### Real inequalities -/

section Real

/-- `√2 a ≤ 1 − a` below `√2 − 1`. -/
theorem sqrt2_mul_le (a : ℝ) (ha : a ≤ √2 - 1) : √2 * a ≤ 1 - a := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs : 0 < √2 + 1 := by positivity
  have : a * (√2 + 1) ≤ (√2 - 1) * (√2 + 1) := mul_le_mul_of_nonneg_right ha hs.le
  nlinarith

/-- `2 a² ≤ (√2 − 1)(1 − a²)` on `[0, √2 − 1]`. -/
theorem two_sq_le (a : ℝ) (h0 : 0 ≤ a) (ha : a ≤ √2 - 1) : 2 * a ^ 2 ≤ (√2 - 1) * (1 - a ^ 2) := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsq : a ^ 2 ≤ (√2 - 1) ^ 2 := pow_le_pow_left₀ h0 ha 2
  nlinarith

theorem one_sub_pos (a : ℝ) (ha : a ≤ √2 - 1) : 0 < 1 - a := by
  have : √2 < 2 := by
    rw [show (2 : ℝ) = √4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- `4 √2 a² ≤ 2 a + 6 a³` for `a ≥ 0`: the discriminant of `3 a² − 2 √2 a + 1` is negative. -/
theorem four_sqrt2_le (a : ℝ) (h0 : 0 ≤ a) : 4 * √2 * a ^ 2 ≤ 2 * a + 6 * a ^ 3 := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have : 0 ≤ 3 * a ^ 2 - 2 * √2 * a + 1 := by nlinarith [sq_nonneg (3 * a - √2)]
  nlinarith [mul_nonneg h0 this]

variable {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ √2 - 1)
include h0 ha

/-- **The axis case of the edge planes.** With `P = (1 + a)^k (1 − a)^l`, `Q = (1 − a)^k (1 + a)^l`
and `W = (√2 a)^(k + l)`: `2 W + |P − Q| ≤ P + Q`. -/
theorem core_axis (k l : ℕ) :
    2 * (√2 * a) ^ (k + l) + |(1 + a) ^ k * (1 - a) ^ l - (1 - a) ^ k * (1 + a) ^ l| ≤
      (1 + a) ^ k * (1 - a) ^ l + (1 - a) ^ k * (1 + a) ^ l := by
  have h1 := one_sub_pos a ha
  have hb : 0 ≤ √2 * a := by positivity
  have hle := sqrt2_mul_le a ha
  have hle' : √2 * a ≤ 1 + a := by linarith
  have hP : (√2 * a) ^ (k + l) ≤ (1 + a) ^ k * (1 - a) ^ l := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hb hle' k) (pow_le_pow_left₀ hb hle l) (by positivity)
      (by positivity)
  have hQ : (√2 * a) ^ (k + l) ≤ (1 - a) ^ k * (1 + a) ^ l := by
    rw [pow_add]
    exact mul_le_mul (pow_le_pow_left₀ hb hle k) (pow_le_pow_left₀ hb hle' l) (by positivity)
      (by positivity)
  rcases le_total ((1 - a) ^ k * (1 + a) ^ l) ((1 + a) ^ k * (1 - a) ^ l) with h | h
  · rw [abs_of_nonneg (by linarith)]; linarith
  · rw [abs_of_nonpos (by linarith)]; linarith

/-- **The diagonal case of the edge planes.** `2 √2 W ≤ P + Q` for `k + l ≥ 1`. -/
theorem core_diag (k l : ℕ) (hn : 1 ≤ k + l) :
    2 * √2 * (√2 * a) ^ (k + l) ≤ (1 + a) ^ k * (1 - a) ^ l + (1 - a) ^ k * (1 + a) ^ l := by
  have h1 := one_sub_pos a ha
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs1 : √2 < 3 / 2 := by
    rw [show (3 / 2 : ℝ) = √(9 / 4) by
      rw [show (9 / 4 : ℝ) = (3 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs0 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  set n := k + l
  set P := (1 + a) ^ k * (1 - a) ^ l
  set Q := (1 - a) ^ k * (1 + a) ^ l
  have hPQ : P * Q = (1 - a ^ 2) ^ n := by
    simp only [P, Q, n, pow_add]
    rw [show (1 - a ^ 2) = (1 + a) * (1 - a) by ring, mul_pow, mul_pow]
    ring
  have hW : ((√2 * a) ^ n) ^ 2 = (2 * a ^ 2) ^ n := by
    rw [← pow_mul, mul_comm n 2, pow_mul, mul_pow, Real.sq_sqrt (by norm_num)]
  have hc := two_sq_le a h0 ha
  have hc0 : 0 ≤ √2 - 1 := by linarith
  have h1a : 0 ≤ 1 - a ^ 2 := by nlinarith
  have hpow : (2 * a ^ 2) ^ n ≤ (√2 - 1) * (1 - a ^ 2) ^ n := by
    calc (2 * a ^ 2) ^ n ≤ ((√2 - 1) * (1 - a ^ 2)) ^ n :=
          pow_le_pow_left₀ (by positivity) hc n
      _ = (√2 - 1) ^ n * (1 - a ^ 2) ^ n := mul_pow _ _ _
      _ ≤ (√2 - 1) * (1 - a ^ 2) ^ n := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact pow_le_of_le_one hc0 (by linarith) (by omega)
  have hP0 : 0 ≤ P := by positivity
  have hQ0 : 0 ≤ Q := by positivity
  have hsq : (2 * √2 * (√2 * a) ^ n) ^ 2 ≤ (P + Q) ^ 2 := by
    have e : (2 * √2 * (√2 * a) ^ n) ^ 2 = 8 * (2 * a ^ 2) ^ n := by
      rw [mul_pow, hW, mul_pow, Real.sq_sqrt (by norm_num)]; ring
    rw [e]
    nlinarith [sq_nonneg (P - Q), pow_nonneg h1a n]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 hsq

/-- **The `T` route, larger side first.** With `k = l + j`: `2 √2 W + P − Q ≤ 3 a (P + Q)`. -/
theorem core_T_ge (h3 : 1 / 3 ≤ a) (l j : ℕ) (hn : 1 ≤ 2 * l + j) :
    2 * √2 * (√2 * a) ^ (l + j + l) + ((1 + a) ^ (l + j) * (1 - a) ^ l -
      (1 - a) ^ (l + j) * (1 + a) ^ l) ≤
      3 * a * ((1 + a) ^ (l + j) * (1 - a) ^ l + (1 - a) ^ (l + j) * (1 + a) ^ l) := by
  have h1 := one_sub_pos a ha
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc := two_sq_le a h0 ha
  have hle := sqrt2_mul_le a ha
  set D := (1 - a ^ 2) ^ l with hD
  set E := (2 * a ^ 2) ^ l with hE
  have hD0 : 0 ≤ D := pow_nonneg (by nlinarith) l
  have hEle : E ≤ D := pow_le_pow_left₀ (by positivity) (by nlinarith) l
  have hP : (1 + a) ^ (l + j) * (1 - a) ^ l = D * (1 + a) ^ j := by
    rw [hD, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, mul_pow, pow_add]; ring
  have hQ : (1 - a) ^ (l + j) * (1 + a) ^ l = D * (1 - a) ^ j := by
    rw [hD, show 1 - a ^ 2 = (1 + a) * (1 - a) by ring, mul_pow, pow_add]; ring
  have hW : (√2 * a) ^ (l + j + l) = E * (√2 * a) ^ j := by
    rw [hE, show l + j + l = 2 * l + j by ring, pow_add, pow_mul, mul_pow,
      Real.sq_sqrt (by norm_num)]
  rw [hP, hQ, hW]
  rcases j with _ | _ | j
  · -- `j = 0`
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    have hF : (2 * a ^ 2) ^ m ≤ (1 - a ^ 2) ^ m := pow_le_pow_left₀ (by positivity) (by nlinarith) m
    have hF0 : 0 ≤ (1 - a ^ 2) ^ m := pow_nonneg (by nlinarith) m
    have key : 2 * √2 * (2 * a ^ 2) ≤ 6 * a * (1 - a ^ 2) := by nlinarith
    have hk : 2 * √2 * E ≤ 6 * a * D := by
      rw [hE, hD, pow_succ, pow_succ]
      calc 2 * √2 * ((2 * a ^ 2) ^ m * (2 * a ^ 2))
          = (2 * a ^ 2) ^ m * (2 * √2 * (2 * a ^ 2)) := by ring
        _ ≤ (1 - a ^ 2) ^ m * (6 * a * (1 - a ^ 2)) := mul_le_mul hF key (by positivity) hF0
        _ = 6 * a * ((1 - a ^ 2) ^ m * (1 - a ^ 2)) := by ring
    simp only [pow_zero, mul_one]
    linarith
  · -- `j = 1`
    simp only [zero_add, pow_one]
    have e : 2 * √2 * (E * (√2 * a)) = 4 * a * E := by linear_combination (2 * E * a) * h2
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left hEle (by positivity : (0 : ℝ) ≤ 4 * a)]
  · -- `j ≥ 2`
    have hG0 : 0 ≤ (1 - a) ^ j := pow_nonneg h1.le j
    have hGH : (1 - a) ^ j ≤ (1 + a) ^ j := pow_le_pow_left₀ h1.le (by linarith) j
    have hb : (√2 * a) ^ j ≤ (1 - a) ^ j := pow_le_pow_left₀ (by positivity) hle j
    have hsa : (√2 * a) ^ 2 = 2 * a ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]
    have key := four_sqrt2_le a h0
    rw [show j + 1 + 1 = 2 + j by ring, pow_add, pow_add, pow_add, hsa]
    have hX : 0 ≤ (√2 * a) ^ j := by positivity
    have hEX : E * (√2 * a) ^ j ≤ D * (1 - a) ^ j :=
      mul_le_mul hEle hb hX hD0
    have hR : D * (1 - a) ^ j * (2 * a + 6 * a ^ 3) ≤
        (3 * a - 1) * (D * ((1 + a) ^ 2 * (1 + a) ^ j)) +
          (3 * a + 1) * (D * ((1 - a) ^ 2 * (1 - a) ^ j)) := by
      have : (3 * a - 1) * (D * ((1 + a) ^ 2 * (1 - a) ^ j)) ≤
          (3 * a - 1) * (D * ((1 + a) ^ 2 * (1 + a) ^ j)) := by
        apply mul_le_mul_of_nonneg_left _ (by linarith)
        apply mul_le_mul_of_nonneg_left _ hD0
        exact mul_le_mul_of_nonneg_left hGH (by positivity)
      nlinarith
    have hL : 2 * √2 * (E * (2 * a ^ 2 * (√2 * a) ^ j)) ≤
        D * (1 - a) ^ j * (4 * √2 * a ^ 2) := by
      have := mul_le_mul_of_nonneg_left hEX (by positivity : (0 : ℝ) ≤ 4 * √2 * a ^ 2)
      nlinarith
    have hM : D * (1 - a) ^ j * (4 * √2 * a ^ 2) ≤ D * (1 - a) ^ j * (2 * a + 6 * a ^ 3) :=
      mul_le_mul_of_nonneg_left key (mul_nonneg hD0 hG0)
    nlinarith

/-- **The `T` route.** For `1/3 ≤ a ≤ √2 − 1` and `k + l ≥ 1`: `2 √2 W + |P − Q| ≤ 3 a (P + Q)`. -/
theorem core_T (h3 : 1 / 3 ≤ a) (k l : ℕ) (hn : 1 ≤ k + l) :
    2 * √2 * (√2 * a) ^ (k + l) + |(1 + a) ^ k * (1 - a) ^ l - (1 - a) ^ k * (1 + a) ^ l| ≤
      3 * a * ((1 + a) ^ k * (1 - a) ^ l + (1 - a) ^ k * (1 + a) ^ l) := by
  have h1 := one_sub_pos a ha
  rcases le_total l k with h | h
  · obtain ⟨j, rfl⟩ : ∃ j, k = l + j := ⟨k - l, by omega⟩
    have hge : (1 - a) ^ (l + j) * (1 + a) ^ l ≤ (1 + a) ^ (l + j) * (1 - a) ^ l := by
      rw [pow_add, pow_add]
      have : (1 - a) ^ j ≤ (1 + a) ^ j := pow_le_pow_left₀ h1.le (by linarith) j
      have h4 : 0 ≤ (1 - a) ^ l * (1 + a) ^ l := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h4]
    rw [abs_of_nonneg (by linarith), show l + j + l = l + j + l from rfl]
    have := core_T_ge h0 ha h3 l j (by omega)
    rwa [show l + j + l = (l + j) + l by ring] at this
  · obtain ⟨j, rfl⟩ : ∃ j, l = k + j := ⟨l - k, by omega⟩
    have hge : (1 + a) ^ k * (1 - a) ^ (k + j) ≤ (1 - a) ^ k * (1 + a) ^ (k + j) := by
      rw [pow_add, pow_add]
      have : (1 - a) ^ j ≤ (1 + a) ^ j := pow_le_pow_left₀ h1.le (by linarith) j
      have h4 : 0 ≤ (1 - a) ^ k * (1 + a) ^ k := by positivity
      nlinarith [mul_le_mul_of_nonneg_left this h4]
    rw [abs_of_nonpos (by linarith)]
    have := core_T_ge h0 ha h3 k j (by omega)
    rw [show k + (k + j) = k + j + k by ring]
    linarith

end Real

/-! ### One round of the repetition code -/

section Round

open Complex

/-- **The input in the eigenbasis of the measured operator** (`false` for `|+⟩`, `true` for
`|−⟩`): `(1 ± a)/2` on the diagonal and `a (1 ± i)/2` off it, the sign of `i` given by `e`. -/
noncomputable def ent (a : ℝ) (e : Bool) (x y : Bool) : ℂ :=
  if x = y then (if x then (1 - a) / 2 else (1 + a) / 2)
  else if x then a * (1 - F2.boolSign ℂ e * I) / 2 else a * (1 + F2.boolSign ℂ e * I) / 2

/-- The state with Bloch vector `(a, ±a, a)` in the computational basis (`false` for `|0⟩`); for
`e = false` it is the `T`-type state of radius `√3 a`, for `e = true` its image `H ρ H` under the
Hadamard gate, of Bloch vector `(a, −a, a)`, another `T`-type axis. -/
noncomputable def rhoAxis (a : ℝ) (e : Bool) : Matrix Bool Bool ℂ := Matrix.of fun x y =>
  if x = y then (if x then (1 - a) / 2 else (1 + a) / 2)
  else if x then (a + F2.boolSign ℂ e * a * I) / 2 else (a - F2.boolSign ℂ e * a * I) / 2

/-- The Hadamard gate. -/
noncomputable def had : Matrix Bool Bool ℂ := Matrix.of fun x y =>
  (if x && y then -1 else 1) / (√2 : ℂ)

/-- `ent` is the state `rhoAxis` written in the basis `|+⟩, |−⟩`. -/
theorem ent_eq (a : ℝ) (e : Bool) : Matrix.of (ent a e) = had * rhoAxis a e * had := by
  have h2 : (√2 : ℂ) * √2 = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]; norm_num
  have h0 : (√2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.2 (by norm_num)).ne'
  ext x y
  cases x <;> cases y <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, had, rhoAxis, ent, Matrix.of_apply] <;>
    simp <;> field_simp <;> rw [show (√2 : ℂ) ^ 2 = 2 by rw [sq, h2]] <;> ring

variable {n : ℕ}

/-- The product state of the `n` inputs, as a matrix in the eigenbasis of the parities. -/
noncomputable def rho (a : ℝ) (e : Fin n → Bool) (σ τ : Fin n → Bool) : ℂ :=
  ∏ i, ent a (e i) (σ i) (τ i)

/-- The basis vectors with the syndrome of `s`: every parity of two qubits as in `s`. -/
def Syn (s σ : Fin n → Bool) : Prop := ∀ i j, xor (σ i) (σ j) = xor (s i) (s j)

/-- **The syndrome space of `s` is spanned by `|s⟩` and `|s̄⟩`**: the logical qubit. -/
theorem mem_syn_iff (s σ : Fin n → Bool) : Syn s σ ↔ σ = s ∨ σ = fun i => !s i := by
  constructor
  · intro h
    by_cases hs : ∀ i, σ i = s i
    · exact Or.inl (funext hs)
    · simp only [not_forall] at hs
      obtain ⟨i, hi⟩ := hs
      refine Or.inr (funext fun j => ?_)
      have := h i j
      revert this hi
      cases σ i <;> cases s i <;> cases σ j <;> cases s j <;> simp
  · rintro (rfl | rfl) i j
    · rfl
    · change (!s i ^^ !s j) = (s i ^^ s j)
      cases s i <;> cases s j <;> rfl

/-- **The logical output** of the syndrome `s`: the matrix of the product state on the basis
`|s⟩, |s̄⟩` of the syndrome space, `α, β = false` for `|s⟩`. It is the state after the
measurement of the parities with outcome `s`, unnormalized, in the logical basis. -/
noncomputable def out (a : ℝ) (e s : Fin n → Bool) (α β : Bool) : ℂ :=
  rho a e (fun i => xor (s i) α) (fun i => xor (s i) β)

/-- The number of qubits with `s i = false` and `true`. -/
def kf (s : Fin n → Bool) : ℕ := (univ.filter fun i => s i = false).card

theorem kf_add_kt (s : Fin n → Bool) : kf s + Bonami.wt s = n := by
  rw [kf, Bonami.wt, Fintype.trueSet, ← Finset.card_union_of_disjoint]
  · convert Finset.card_univ (α := Fin n) using 2
    · ext i; cases s i <;> simp
    · simp
  · rw [Finset.disjoint_filter]; intro i _ h; simp [h]

theorem prod_bool (s : Fin n → Bool) (A B : ℂ) :
    ∏ i, (if s i then A else B) = B ^ kf s * A ^ Bonami.wt s := by
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const, mul_comm, kf, Bonami.wt,
      Fintype.trueSet]
  congr 2

theorem out_ff (a : ℝ) (e s : Fin n → Bool) :
    out a e s false false = (((1 + a) / 2) ^ kf s * ((1 - a) / 2) ^ Bonami.wt s : ℝ) := by
  simp only [out, rho, Bool.xor_false, ent, ↓reduceIte]
  rw [prod_bool]; push_cast; ring

theorem out_tt (a : ℝ) (e s : Fin n → Bool) :
    out a e s true true = (((1 - a) / 2) ^ kf s * ((1 + a) / 2) ^ Bonami.wt s : ℝ) := by
  simp only [out, rho, Bool.xor_true, ent, ↓reduceIte]
  have : ∀ i ∈ univ, (if (!s i) = true then ((1 : ℂ) - a) / 2 else (1 + a) / 2) =
      if s i then ((1 : ℂ) + a) / 2 else (1 - a) / 2 := fun i _ => by cases s i <;> simp
  rw [Finset.prod_congr rfl this, prod_bool]; push_cast; ring

theorem norm_out_ft (a : ℝ) (ha : 0 ≤ a) (e s : Fin n → Bool) :
    ‖out a e s false true‖ = (a / √2) ^ n := by
  simp only [out, rho, Bool.xor_false, Bool.xor_true, Complex.norm_prod]
  have h : ∀ i, ‖ent a (e i) (s i) (!s i)‖ = a / √2 := by
    intro i
    have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs : (0 : ℝ) < √2 := by positivity
    have hn : ∀ c : ℝ, c = 1 ∨ c = -1 → ‖(a : ℂ) * (1 + c * I) / 2‖ = a / √2 := by
      rintro c hc
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg ha, Complex.norm_two]
      have : ‖(1 : ℂ) + c * I‖ = √2 := by
        rw [Complex.norm_eq_sqrt_sq_add_sq]
        congr 1
        rcases hc with rfl | rfl <;> simp <;> norm_num
      rw [this]; field_simp; nlinarith
    cases hsi : s i <;> cases e i <;> simp only [ent, F2.boolSign, Bool.not_false, Bool.not_true,
      Bool.false_eq_true, ↓reduceIte, Bool.true_eq_false]
    · exact_mod_cast hn 1 (Or.inl rfl)
    · simpa using hn (-1) (Or.inr rfl)
    · simpa [sub_eq_add_neg] using hn (-1) (Or.inr rfl)
    · simpa [sub_eq_add_neg] using hn 1 (Or.inl rfl)
  simp only [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-! ### The Bloch vector of the output -/

/-- The trace of the output: the probability of the syndrome, times `1`. -/
noncomputable def tr (a : ℝ) (e s : Fin n → Bool) : ℝ :=
  (out a e s false false + out a e s true true).re

/-- The components of the Bloch vector of the normalized output (the sign of `y` is irrelevant
here). -/
noncomputable def bx (a : ℝ) (e s : Fin n → Bool) : ℝ := 2 * (out a e s false true).re / tr a e s
noncomputable def by' (a : ℝ) (e s : Fin n → Bool) : ℝ := 2 * (out a e s false true).im / tr a e s
noncomputable def bz (a : ℝ) (e s : Fin n → Bool) : ℝ :=
  (out a e s false false - out a e s true true).re / tr a e s

/-- `|Re z| + |Im z| ≤ √2 ‖z‖`. -/
theorem abs_re_add_abs_im (z : ℂ) : |z.re| + |z.im| ≤ √2 * ‖z‖ := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hz : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have : (|z.re| + |z.im|) ^ 2 ≤ (√2 * ‖z‖) ^ 2 := by
    rw [mul_pow, sq √2, h2, hz]
    nlinarith [sq_nonneg (|z.re| - |z.im|), sq_abs z.re, sq_abs z.im]
  exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 this

/-- The trace of the output: `(P + Q)/2^n`. -/
theorem tr_eq (a : ℝ) (e s : Fin n → Bool) :
    tr a e s = ((1 + a) ^ kf s * (1 - a) ^ Bonami.wt s + (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s) / 2
        ^ n := by
  have hk := kf_add_kt s
  rw [tr, out_ff, out_tt, ← Complex.ofReal_add, Complex.ofReal_re, div_pow, div_pow,
    div_pow, div_pow, show (2 : ℝ) ^ n = 2 ^ kf s * 2 ^ Bonami.wt s by rw [← pow_add, hk]]
  field_simp

/-- The off-diagonal entry of the output has norm `W/2^n`. -/
theorem norm_out_eq (a : ℝ) (h0 : 0 ≤ a) (e s : Fin n → Bool) :
    ‖out a e s false true‖ = (√2 * a) ^ n / 2 ^ n := by
  have h2 : √2 * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have e : a / √2 = √2 * a / 2 := by
    rw [div_eq_div_iff (by positivity) (by norm_num)]
    linear_combination (-a) * h2
  rw [norm_out_ft a h0, e, div_pow]

/-- **The Bloch vector in terms of `P`, `Q`, `W`.** With `P = (1 + a)^k (1 − a)^l`,
`Q = (1 − a)^k (1 + a)^l`, `W = (√2 a)^n` (`k`, `l` the numbers of `false` and `true` in `s`):
`|v_z| = |P − Q|/(P + Q)`, `|v_x|, |v_y| ≤ 2 W/(P + Q)` and `|v_x| + |v_y| ≤ 2 √2 W/(P + Q)`. -/
theorem bloch_bounds (a : ℝ) (h0 : 0 ≤ a) (h1 : a < 1) (e s : Fin n → Bool) :
    let P := (1 + a) ^ kf s * (1 - a) ^ Bonami.wt s
    let Q := (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s
    let W := (√2 * a) ^ n
    |bz a e s| = |P - Q| / (P + Q) ∧ |bx a e s| ≤ 2 * W / (P + Q) ∧
      |by' a e s| ≤ 2 * W / (P + Q) ∧ |bx a e s| + |by' a e s| ≤ 2 * √2 * W / (P + Q) := by
  intro P Q W
  have hk := kf_add_kt s
  have hP : 0 < P := by have : 0 < 1 - a := by linarith
                        positivity
  have hQ : 0 < Q := by have : 0 < 1 - a := by linarith
                        positivity
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hff : out a e s false false = ((P / 2 ^ n : ℝ) : ℂ) := by
    rw [out_ff]; congr 1; simp only [P, ← hk, div_pow, pow_add]; field_simp
  have htt : out a e s true true = ((Q / 2 ^ n : ℝ) : ℂ) := by
    rw [out_tt]; congr 1; simp only [Q, ← hk, div_pow, pow_add]; field_simp
  have hnorm : ‖out a e s false true‖ = W / 2 ^ n := norm_out_eq a h0 e s
  have htr : tr a e s = (P + Q) / 2 ^ n := tr_eq a e s
  have hN : 0 < P + Q := by linarith
  have hdiv : ∀ x : ℝ, x / tr a e s = x * 2 ^ n / (P + Q) := fun x => by
    rw [htr]; field_simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bz, hff, htt, ← Complex.ofReal_sub, Complex.ofReal_re, hdiv, abs_div,
      abs_of_pos hN]
    congr 1
    rw [show (P / 2 ^ n - Q / 2 ^ n) * 2 ^ n = P - Q by field_simp]
  · rw [bx, hdiv, abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le
    rw [abs_mul, abs_mul, abs_of_pos h2n, abs_two]
    have := Complex.abs_re_le_norm (out a e s false true)
    rw [hnorm] at this
    have e' : 2 * (W / 2 ^ n) * 2 ^ n = 2 * W := by field_simp
    nlinarith
  · rw [by', hdiv, abs_div, abs_of_pos hN]
    refine div_le_div_of_nonneg_right ?_ hN.le
    rw [abs_mul, abs_mul, abs_of_pos h2n, abs_two]
    have := Complex.abs_im_le_norm (out a e s false true)
    rw [hnorm] at this
    have e' : 2 * (W / 2 ^ n) * 2 ^ n = 2 * W := by field_simp
    nlinarith
  · rw [bx, by', hdiv, hdiv, abs_div, abs_div, abs_of_pos hN, ← add_div]
    refine div_le_div_of_nonneg_right ?_ hN.le
    simp only [abs_mul, abs_of_pos h2n, abs_two]
    have := abs_re_add_abs_im (out a e s false true)
    rw [hnorm] at this
    have e' : √2 * (W / 2 ^ n) * 2 ^ n = √2 * W := by field_simp
    nlinarith

/-- **No edge plane.** For `0 ≤ a ≤ √2 − 1`, every pattern of Hadamard gates and every syndrome of
the repetition code on `n ≥ 1` qubits: `|v_a| + |v_b| ≤ 1` for every two axes. -/
theorem no_edge (hn : 1 ≤ n) {a : ℝ} (h0 : 0 ≤ a) (ha : a ≤ √2 - 1) (e s : Fin n → Bool) :
    |bx a e s| + |bz a e s| ≤ 1 ∧ |by' a e s| + |bz a e s| ≤ 1 ∧
      |bx a e s| + |by' a e s| ≤ 1 := by
  have h1 := one_sub_pos a ha
  obtain ⟨hz, hx, hy, hxy⟩ := bloch_bounds a h0 (by linarith) e s
  have hk := kf_add_kt s
  have hN :
      0 < (1 + a) ^ kf s * (1 - a) ^ Bonami.wt s + (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s := by
    positivity
  have hax := core_axis h0 ha (kf s) (Bonami.wt s)
  have hdg := core_diag h0 ha (kf s) (Bonami.wt s) (by omega)
  rw [hk] at hax hdg
  set N := (1 + a) ^ kf s * (1 - a) ^ Bonami.wt s + (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s
  set D := |(1 + a) ^ kf s * (1 - a) ^ Bonami.wt s - (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s|
  have hsum : 2 * (√2 * a) ^ n / N + D / N ≤ 1 := by
    rw [← add_div]; exact (div_le_one hN).2 hax
  rw [hz]
  refine ⟨by linarith, by linarith, hxy.trans ((div_le_one hN).2 hdg)⟩

/-- **No gain on the `T` axis.** For `1/3 ≤ a ≤ √2 − 1` (that is `1/√3 ≤ r ≤ √3 (√2 − 1)`),
`|v_x| + |v_y| + |v_z| ≤ 3 a`: no Clifford correction followed by the `T` twirl gives a radius
above `r`. -/
theorem no_gain (hn : 1 ≤ n) {a : ℝ} (h3 : 1 / 3 ≤ a) (ha : a ≤ √2 - 1) (e s : Fin n → Bool) :
    |bx a e s| + |by' a e s| + |bz a e s| ≤ 3 * a := by
  have h0 : 0 ≤ a := by linarith
  have h1 := one_sub_pos a ha
  obtain ⟨hz, -, -, hxy⟩ := bloch_bounds a h0 (by linarith) e s
  have hk := kf_add_kt s
  have hN :
      0 < (1 + a) ^ kf s * (1 - a) ^ Bonami.wt s + (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s := by
    positivity
  have hT := core_T h0 ha h3 (kf s) (Bonami.wt s) (by omega)
  rw [hk] at hT
  set N := (1 + a) ^ kf s * (1 - a) ^ Bonami.wt s + (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s
  set D := |(1 + a) ^ kf s * (1 - a) ^ Bonami.wt s - (1 - a) ^ kf s * (1 + a) ^ Bonami.wt s|
  have hsum : 2 * √2 * (√2 * a) ^ n / N + D / N ≤ 3 * a := by
    rw [← add_div]; exact (div_le_iff₀ hN).2 hT
  rw [hz]
  linarith

/-- If `|Re z|` or `|Im z|` is `‖z‖`, the same holds for `z i`. -/
theorem re_or_im_mul_I (z : ℂ) (h : |z.re| = ‖z‖ ∨ |z.im| = ‖z‖) :
    |(z * I).re| = ‖z * I‖ ∨ |(z * I).im| = ‖z * I‖ := by
  simp only [mul_re, I_re, mul_zero, I_im, mul_one, zero_sub, abs_neg, mul_im, add_zero,
    norm_mul, norm_I]
  tauto

theorem re_or_im_I_pow (c : ℝ) (m : ℕ) :
    |((c : ℂ) * I ^ m).re| = ‖(c : ℂ) * I ^ m‖ ∨ |((c : ℂ) * I ^ m).im| = ‖(c : ℂ) * I ^ m‖ := by
  induction m with
  | zero => left; simp
  | succ m ih => rw [pow_succ, ← mul_assoc]; exact re_or_im_mul_I _ ih

/-- **The threshold `√2 − 1` is sharp.** For every even number `2 m ≥ 2` of qubits, no Hadamard
gate and the all-equal syndrome, every `a ∈ (√2 − 1, 1)` gives an output beyond an edge plane. -/
theorem edge_sharp (m : ℕ) (hm : 1 ≤ m) {a : ℝ} (ha : √2 - 1 < a) (h1 : a < 1) :
    1 < |bx a (fun _ : Fin (2 * m) => false) (fun _ => false)| +
        |bz a (fun _ : Fin (2 * m) => false) (fun _ => false)| ∨
      1 < |by' a (fun _ : Fin (2 * m) => false) (fun _ => false)| +
        |bz a (fun _ : Fin (2 * m) => false) (fun _ => false)| := by
  set f : Fin (2 * m) → Bool := fun _ => false
  have hs1 : 1 < √2 := by
    rw [show (1 : ℝ) = √1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have h0 : 0 ≤ a := by linarith
  have hkf : kf f = 2 * m := by simp [kf, f]
  have hkt : Bonami.wt f = 0 := by simp [Bonami.wt, Fintype.trueSet, f]
  obtain ⟨hz, -, -, -⟩ := bloch_bounds a h0 h1 f f
  simp only [hkf, hkt, pow_zero, mul_one] at hz
  have htr := tr_eq a f f
  simp only [hkf, hkt, pow_zero, mul_one] at htr
  have hnorm := norm_out_eq a h0 f f
  -- the off-diagonal entry is `c i^m` with `c` real
  have ho : out a f f false true = (((a / 2) ^ (2 * m) * 2 ^ m : ℝ) : ℂ) * I ^ m := by
    simp only [out, rho, f, Bool.false_xor, ent, F2.boolSign, Bool.false_eq_true, ↓reduceIte,
      one_mul,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [show (a : ℂ) * (1 + I) / 2 = (a / 2 : ℂ) * (1 + I) by ring, mul_pow, pow_mul (1 + I),
      show (1 + I) ^ 2 = 2 * I by ring_nf; rw [I_sq]; ring, mul_pow]
    push_cast; ring
  have hro := re_or_im_I_pow ((a / 2) ^ (2 * m) * 2 ^ m) m
  rw [← ho, hnorm] at hro
  have h2n : (0 : ℝ) < 2 ^ (2 * m) := by positivity
  have hPQ : 0 < (1 + a) ^ (2 * m) + (1 - a) ^ (2 * m) := by
    have : 0 < 1 - a := by linarith
    positivity
  have htr0 : 0 < tr a f f := by rw [htr]; positivity
  -- `(√2 a)^(2m) > (1 − a)^(2m)`
  have hW : (1 - a) ^ (2 * m) < (√2 * a) ^ (2 * m) :=
    pow_lt_pow_left₀ (by nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)])
      (by linarith) (by omega)
  have hle : (1 - a) ^ (2 * m) ≤ (1 + a) ^ (2 * m) :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  have hzv : |bz a f f| = ((1 + a) ^ (2 * m) - (1 - a) ^ (2 * m)) /
      ((1 + a) ^ (2 * m) + (1 - a) ^ (2 * m)) := by
    rw [hz, abs_of_nonneg (by linarith)]
  have key : ∀ t : ℝ, |t| = (√2 * a) ^ (2 * m) / 2 ^ (2 * m) →
      1 < |2 * t / tr a f f| + |bz a f f| := by
    intro t ht
    rw [abs_div, abs_mul, abs_two, ht, abs_of_pos htr0, htr, hzv]
    rw [show 2 * ((√2 * a) ^ (2 * m) / 2 ^ (2 * m)) /
        (((1 + a) ^ (2 * m) + (1 - a) ^ (2 * m)) / 2 ^ (2 * m)) =
        2 * (√2 * a) ^ (2 * m) / ((1 + a) ^ (2 * m) + (1 - a) ^ (2 * m)) by field_simp,
      ← add_div, one_lt_div hPQ]
    linarith
  rcases hro with h | h
  · exact Or.inl (key _ h)
  · exact Or.inr (key _ h)

end Round

end RepetitionMagic
