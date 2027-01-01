/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.NoiseThresholds.AdversarialClose
import FTQCLean.FT.Generic.Locality.PlaneTime
import FTQCLean.FT.Generic.Kit.Polylog
import FTQCLean.FT.Generic.Locality.TwoLines
import FTQCLean.FT.Generic.Kit.WordProgram
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Threshold
import FTQCLean.FT.Universal.Schedule.LinMeas

/-!
# The size of a fault-tolerant computer on two parallel lines

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 15.2.2 with Proposition 15.3, Theorems 10.4 and 15.5 and Section 14.7.2: the threshold
theorem on two parallel lines of qubits (`FTQCLean.FT.Generic.Locality.TwoLines`) with a bound on
the number of locations, for every stabilizer code with a logical qubit. The fault-tolerant circuit
for a circuit of `T` locations on `n` qubits has `O(n ^ 3 T polylog (n ^ 3 T / ε))` locations, wait
locations included, the size `O(n ^ 3 T)` of the circuit with gates between neighbours of
Proposition 15.3 with the overhead of Theorem 10.4.

The magic states of a gate are distilled just before the gate, on a number of ancillas that does not
depend on the circuit (`StabKit.exists_wordProgram`), so the program has `n + polylog` qubits and
`O(n + T polylog)` time steps. A time step of the program takes `O(N ^ 2)` steps on two lines with
`N` positions (`Kit.Strip`). The circuit of every further level has a constant factor more positions
and more time steps, and the number of levels is of the order of `log log (n ^ 3 T / ε)`.

Every qubit is at one position for the whole computation and is used again for all gates. The
circuit begins with the preparation of its qubits by the noisy gadgets, and the statements hold from
every initial state of the qubits, jointly with the bath. No ancilla is supplied without errors.

Measurements of the ideal circuit between its gates are deferred here, so that a record slot counts
as a qubit. The theorems without this, for coherent and block-local CP noise, are in
`FTQCLean.FT.Generic.Cuts.TwoLinesSize`.

## Main statements

* `StabKit.exists_twoLines_size_cliffordT`: the threshold theorem on two lines with the size bound
  for Clifford + `T` words; `StabKit.exists_twoLines_size_gateSet`: for circuits over a finite gate
  set.
* `StabKit.threshold_twoLines_size`: **the threshold theorem on two lines with the size bound**, for
  every stabilizer code with a logical qubit and ideal circuits with measurements and gates
  controlled by their outcomes.
* `StabKit.threshold_adversarial_twoLines_size`: **the same for block-local CP noise**, with
  adversarially chosen fault paths and environments that persist;
  `StabKit.threshold_hamiltonian_twoLines_size`: **the same for Hamiltonian noise.**
* `Kit.KSpec.OnTwoLines.onGridInTime`: a circuit on two lines is a circuit on the square grid.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.2.2, Proposition 15.3, Theorems 10.4 and 15.5, Sections 13.3-13.5,
14.7.2, 15.8.2 and 15.8.3.
-/

open Finset Matrix

namespace HilbertMB

universe w

namespace Kit

open HilbertStrip MemTower FProg

/-! ### The choice of the rounds and the level -/

/-- **The number of rounds of distillation** (Gottesman, Section 13.4): for `y ≥ 0` there is a
number `r` of rounds with `y / 2 ^ (2 ^ r) ≤ 1 / 32` and `15 ^ r` at most a constant times
`log (2 + y) ^ 4`. -/
theorem exists_rounds_size : ∃ b : ℝ, 0 ≤ b ∧ ∀ {y : ℝ}, 0 ≤ y → ∃ r : ℕ,
    y * (1 / 2) ^ 2 ^ r ≤ 1 / 32 ∧ (15 : ℝ) ^ r ≤ b * Real.log (2 + y) ^ 4 := by
  obtain ⟨B₁, hB₁, h₁⟩ := exists_level_pow_le (θ := 1 / 2) (by norm_num) (by norm_num) (G := 15)
    (a := 4) (by norm_num)
  have hl16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  refine ⟨B₁ * (2 * Real.log 16 + 1) ^ 4, by positivity, fun {y} hy => ?_⟩
  obtain ⟨r, hr, hr'⟩ := h₁ (16 * y) (by positivity)
  have hΛ := mul_nonneg hl16 (sub_nonneg.2 (half_le_log_two_add hy))
  refine ⟨r, ?_, ?_⟩
  · have h1 : (1 / 2 : ℝ) ^ 2 ^ r = (1 / 2) ^ (2 ^ r - 1) * (1 / 2) := by
      rw [← pow_succ, Nat.sub_add_cancel Nat.one_le_two_pow]
    rw [h1]
    linarith
  · have h2 : Real.log (2 + 16 * y) ≤ (2 * Real.log 16 + 1) * Real.log (2 + y) := by
      calc Real.log (2 + 16 * y) ≤ Real.log (16 * (2 + y)) :=
            Real.log_le_log (by positivity) (by linarith)
        _ = Real.log 16 + Real.log (2 + y) := Real.log_mul (by norm_num) (by positivity)
        _ ≤ (2 * Real.log 16 + 1) * Real.log (2 + y) := by linarith
    have h3 : 0 ≤ Real.log (2 + 16 * y) := Real.log_nonneg (by linarith)
    calc (15 : ℝ) ^ r ≤ B₁ * Real.log (2 + 16 * y) ^ 4 := by exact_mod_cast hr'
      _ ≤ B₁ * ((2 * Real.log 16 + 1) * Real.log (2 + y)) ^ 4 := by gcongr
      _ = _ := by ring

/-- **The level** (Gottesman, Section 14.7.2): the error of a circuit of `c ρ ^ 5 W ^ 2` locations
at the level `l + 1` is at most `ε / 32`, and the factor `Γ ^ (l + 1)` of the size is at most a
constant times `log (2 + W / ε) ^ Γ`, if `ρ` is at most a constant times `log (2 + W / ε) ^ 4`. -/
theorem exists_level_size {c b : ℝ} (hc : 0 ≤ c) (hb : 0 ≤ b) (Γ : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {W ε ρ : ℝ}, 0 ≤ W → 0 < ε → ε ≤ 1 → 0 ≤ ρ →
      ρ ≤ b * Real.log (2 + W / ε) ^ 4 → ∃ l : ℕ,
        c * ρ ^ 5 * W ^ 2 * (1 / 2) ^ 2 ^ (l + 1) ≤ ε / 32 ∧
          (Γ : ℝ) ^ (l + 1) ≤ B * Real.log (2 + W / ε) ^ Γ := by
  obtain ⟨B₂, hB₂, h₂⟩ := exists_level_pow_le (θ := 1 / 2) (by norm_num) (by norm_num) (G := Γ)
    (a := Γ) Nat.lt_two_pow_self.le
  obtain ⟨d, hd⟩ : ∃ d : ℝ, d = 2 + 32 * c * b ^ 5 := ⟨_, rfl⟩
  have hd1 : 1 ≤ d := by
    have : 0 ≤ 32 * c * b ^ 5 := by positivity
    linarith
  have hld : 0 ≤ Real.log d := Real.log_nonneg hd1
  refine ⟨B₂ * (2 * Real.log d + 22) ^ Γ * Γ, by positivity, fun {W ε ρ} hW hε hε1 hρ0 hρ => ?_⟩
  have hy : 0 ≤ W / ε := by positivity
  have hΛh := half_le_log_two_add hy
  obtain ⟨X, hX⟩ : ∃ X : ℝ, X = 2 + W / ε := ⟨_, rfl⟩
  rw [← hX] at hρ hΛh ⊢
  have hX2 : 2 ≤ X := by linarith
  have hΛX : Real.log X ≤ X := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hM0 : 0 ≤ 32 * (c * ρ ^ 5 * W ^ 2) / ε := by positivity
  obtain ⟨l, hl, hl'⟩ := h₂ (32 * (c * ρ ^ 5 * W ^ 2) / ε) hM0
  have h3 : 32 * (c * ρ ^ 5 * W ^ 2) / ε ≤ 32 * c * b ^ 5 * X ^ 22 := by
    have h1 : ρ ≤ b * X ^ 4 := hρ.trans (by gcongr)
    have h2 : W ^ 2 / ε ≤ X ^ 2 := by
      calc W ^ 2 / ε = (W / ε) ^ 2 * ε := by field_simp
        _ ≤ (W / ε) ^ 2 * 1 := by gcongr
        _ ≤ X ^ 2 := by
          rw [mul_one]
          exact pow_le_pow_left₀ hy (by linarith) 2
    calc 32 * (c * ρ ^ 5 * W ^ 2) / ε = 32 * c * ρ ^ 5 * (W ^ 2 / ε) := by ring
      _ ≤ 32 * c * (b * X ^ 4) ^ 5 * X ^ 2 := by gcongr
      _ = _ := by ring
  have hM : Real.log (2 + 32 * (c * ρ ^ 5 * W ^ 2) / ε) ≤
      (2 * Real.log d + 22) * Real.log X := by
    have h4 : 1 ≤ X ^ 22 := one_le_pow₀ (by linarith)
    have h5 := mul_nonneg hld (sub_nonneg.2 hΛh)
    calc Real.log (2 + 32 * (c * ρ ^ 5 * W ^ 2) / ε) ≤ Real.log (d * X ^ 22) := by
          refine Real.log_le_log (by positivity) ?_
          rw [hd]
          linarith
      _ = Real.log d + 22 * Real.log X := by
          rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]
          norm_num
      _ ≤ (2 * Real.log d + 22) * Real.log X := by linarith
  refine ⟨l, ?_, ?_⟩
  · have h1 : (1 / 2 : ℝ) ^ 2 ^ (l + 1) ≤ (1 / 2) ^ (2 ^ l - 1) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num)
        ((Nat.sub_le _ _).trans (Nat.pow_le_pow_right two_pos (Nat.le_succ l)))
    rw [div_mul_eq_mul_div, div_le_one hε] at hl
    have h2 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ c * ρ ^ 5 * W ^ 2 by positivity)
    linarith
  · have h1 : 0 ≤ Real.log (2 + 32 * (c * ρ ^ 5 * W ^ 2) / ε) :=
      Real.log_nonneg (by linarith)
    calc (Γ : ℝ) ^ (l + 1) = Γ ^ l * Γ := pow_succ _ _
      _ ≤ B₂ * Real.log (2 + 32 * (c * ρ ^ 5 * W ^ 2) / ε) ^ Γ * Γ := by gcongr
      _ ≤ B₂ * ((2 * Real.log d + 22) * Real.log X) ^ Γ * Γ := by gcongr
      _ = _ := by
        rw [mul_pow]
        ring

/-- **The choice of the number of rounds and of the level** (Gottesman, Sections 13.4 and 14.7.2):
for `Γ` the factor of the size of a level there are a constant `B` and an exponent `a` such that for
all `W` and `ε ≤ 1` there are a number `r` of rounds of distillation and a level `l` for which the
error of `W` magic states after `r` rounds and the error of a circuit of `15 ^ (5 r) W ^ 2`
locations at the level `l + 1` are at most `ε / 32`, while a circuit of `15 ^ (4 r) W` locations has
at most `B W log (2 + W / ε) ^ a` locations at the level `l + 1`. -/
theorem exists_rounds_level_size {c : ℝ} (hc : 0 ≤ c) (Γ : ℕ) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {W : ℕ} {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ r l : ℕ,
      W * (1 / 2 : ℝ) ^ 2 ^ r ≤ ε / 32 ∧
      c * (15 ^ r) ^ 5 * W ^ 2 * (1 / 2) ^ 2 ^ (l + 1) ≤ ε / 32 ∧
      c * (15 ^ r) ^ 4 * W * Γ ^ (l + 1) ≤ polyBound B a W ε := by
  obtain ⟨b, hb, h₁⟩ := exists_rounds_size
  obtain ⟨B, hB, h₂⟩ := exists_level_size hc hb Γ
  refine ⟨c * b ^ 4 * B, 16 + Γ, by positivity, fun {W ε} hε hε1 => ?_⟩
  obtain ⟨r, hr, hr'⟩ := h₁ (y := W / ε) (by positivity)
  obtain ⟨l, hl, hl'⟩ := h₂ (W := W) (Nat.cast_nonneg W) hε hε1 (ρ := 15 ^ r) (by positivity) hr'
  refine ⟨r, l, ?_, hl, ?_⟩
  · rw [div_mul_eq_mul_div, div_le_iff₀ hε] at hr
    linarith
  · calc c * (15 ^ r) ^ 4 * W * Γ ^ (l + 1)
        ≤ c * (b * Real.log (2 + W / ε) ^ 4) ^ 4 * W * (B * Real.log (2 + W / ε) ^ Γ) := by gcongr
      _ = polyBound (c * b ^ 4 * B) (16 + Γ) W ε := by
        rw [polyBound]
        ring

/-! ### Two lines as a part of the grid -/

/-- **A circuit on two parallel lines in time steps is a circuit in time steps on the square grid**
(Gottesman, Section 15.2.2, Figure 15.3), with every system at a site of its own. -/
theorem KSpec.OnTwoLines.onGridInTime {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb}
    {Out : Type} {s : KSpec A Out} (h : s.OnTwoLines) (hs : s.InTimeSteps) : s.OnGridInTime := by
  obtain ⟨site, h1, -, h2⟩ := h
  obtain ⟨τ, h3, h4⟩ := hs
  exact ⟨site, τ, h3, h4, fun _ _ _ _ _ e => h1 e, h2⟩

/-! ### The sizes -/

/-- The number of time steps on two lines for one time step of a circuit on `N` positions. -/
theorem per_le {N : ℕ} (hN : 1 ≤ N) : Strip.per N (4 * (N + 1) + 2) ≤ 21 * N ^ 2 := by
  unfold Strip.per
  nlinarith

theorem stripSize_le {N : ℕ} (hN : 1 ≤ N) : stripSize N ≤ 84 * N ^ 3 := by
  calc stripSize N ≤ 21 * N ^ 2 * (4 * N) := Nat.mul_le_mul (per_le hN) (by omega)
    _ = _ := by ring

/-- **The number of qubits and of time steps of the program of a word** of `k` gates on `n` qubits
with `r` rounds of distillation. -/
theorem program_size {n k r N m : ℕ} (hn : 0 < n) (hN : N = n + locU r 1 2)
    (hm : m ≤ 2 + k * (2 * locU r 1 2) + n) :
    74 ≤ N ∧ N ≤ 74 * (15 ^ r * n) ∧ 3 * N + m ≤ 400 * (15 ^ r * (k + n)) := by
  have hρ : 1 ≤ 15 ^ r := Nat.one_le_pow _ _ (by norm_num)
  unfold locU at hN hm
  generalize 15 ^ r = ρ at *
  have h1 : n ≤ ρ * n := Nat.le_mul_of_pos_left n hρ
  have h2 : ρ ≤ ρ * n := Nat.le_mul_of_pos_right ρ hn
  have h3 : k ≤ ρ * k := Nat.le_mul_of_pos_left k hρ
  have h4 : k * (2 * (56 * ρ * 1 + 7 * 2 + 3)) = 112 * (ρ * k) + 34 * k := by ring
  rw [h4] at hm
  rw [Nat.mul_add ρ]
  generalize ρ * n = u at *
  generalize ρ * k = v at *
  omega

/-- **The number of locations of the program with wait locations, times the number of locations on
two lines for each of them.** -/
theorem program_rate_le {n k ρ N m : ℕ} (hn : 0 < n) (hN1 : 1 ≤ N) (hN : N ≤ 74 * (ρ * n))
    (hm : 3 * N + m ≤ 400 * (ρ * (k + n))) :
    ((3 * N + m) * N + (2 * N + m)) * (2 * stripSize N) ≤
      336 * 400 * 74 ^ 4 * ρ ^ 5 * (n ^ 3 * (k + n)) ^ 2 := by
  have h1 : (3 * N + m) * N + (2 * N + m) ≤ 2 * (3 * N + m) * N := by nlinarith
  have h2 := stripSize_le hN1
  have h3 : n ^ 4 * (k + n) ≤ (n ^ 3 * (k + n)) ^ 2 := by
    calc n ^ 4 * (k + n) ≤ n ^ 6 * (k + n) ^ 2 :=
          Nat.mul_le_mul (Nat.pow_le_pow_right hn (by norm_num)) (Nat.le_self_pow two_ne_zero _)
      _ = _ := by ring
  calc ((3 * N + m) * N + (2 * N + m)) * (2 * stripSize N)
      ≤ 2 * (3 * N + m) * N * (2 * (84 * N ^ 3)) :=
        Nat.mul_le_mul h1 (Nat.mul_le_mul_left 2 h2)
    _ = 336 * (3 * N + m) * N ^ 4 := by ring
    _ ≤ 336 * (400 * (ρ * (k + n))) * (74 * (ρ * n)) ^ 4 := by gcongr
    _ = 336 * 400 * 74 ^ 4 * ρ ^ 5 * (n ^ 4 * (k + n)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

/-- **The number of locations on two lines**, `Q` being the factor of the levels. -/
theorem program_volume_le {n k ρ N m : ℕ} (hN1 : 1 ≤ N) (hN : N ≤ 74 * (ρ * n))
    (hm : 3 * N + m ≤ 400 * (ρ * (k + n))) (Q : ℕ) :
    2 * N * ((3 * N + m) * Strip.per N (4 * (N + 1) + 2) * Q) ≤
      336 * 400 * 74 ^ 4 * ρ ^ 4 * (n ^ 3 * (k + n)) * Q := by
  have h2 := per_le hN1
  calc 2 * N * ((3 * N + m) * Strip.per N (4 * (N + 1) + 2) * Q)
      ≤ 2 * N * ((3 * N + m) * (21 * N ^ 2) * Q) := by gcongr
    _ = 42 * (3 * N + m) * N ^ 3 * Q := by ring
    _ ≤ 42 * (400 * (ρ * (k + n))) * (74 * (ρ * n)) ^ 3 * Q := by gcongr
    _ = 42 * 400 * 74 ^ 3 * (ρ ^ 4 * (n ^ 3 * (k + n)) * Q) := by ring
    _ ≤ 336 * 400 * 74 ^ 4 * (ρ ^ 4 * (n ^ 3 * (k + n)) * Q) :=
      Nat.mul_le_mul_right _ (by norm_num)
    _ = _ := by ring

end Kit

namespace StabKit

open HilbertStrip CMCircuit Kit KitMeas SteaneKit MemTower FProg MagicRealize QHam QCoh
open CoherentTower DistillTower Geometry

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

/-! ### The rates of a program on two lines -/

/-- **The choice of the parameters for a program on two lines** (Gottesman, Sections 13.4 and 14.7.2
with Proposition 15.3), for a stabilizer code with one logical qubit. For a program of `k` gates on
`n` qubits there are a number `r` of rounds of distillation and a level `L + 1`, such that for a
program with `N` qubits, the ancillas included, and at most `m` locations

* on two lines of registers of the level `L + 1` the program has a rate `q` at its ordinary
  locations and a rate `ω` at the preparations of raw magic states for which the total amplitude `x`
  of the fault paths that are not good satisfies `x (2 + 3 x) ≤ ε`;
* the circuit of qubits on two lines has at most `B W log (2 + W / ε) ^ a` locations,
  `W = n ^ 3 (k + n)`. -/
theorem exists_size_rates (hk : 0 < S.numLogical) (hk1 : S.numLogical = 1) (ht : 1 ≤ t) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t → ∀ {n k : ℕ}, 0 < n →
      ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 → ∃ r L : ℕ, ∀ {N m : ℕ}, N = n + locU r 1 2 →
        m ≤ 2 + k * (2 * locU r 1 2) + n → ∃ q ω x : ℝ, 0 ≤ q ∧ 0 ≤ ω ∧
          1 ≤ (1 + malCost r ω) ^ k ∧
          (∀ b, laneRate (stripSize N) (laneSeq (levSize hk t True) t (laneSize ι) p (L + 1)) b ≤
            if b = true then ω else q) ∧
          (1 + q) ^ ((3 * N + m) * N + (2 * N + m)) * (1 + malCost r ω) ^ k - 1 = x ∧
          x * (2 + 3 * x) ≤ ε ∧
          ((2 * N * ((3 * N + m) * Strip.per N (4 * (N + 1) + 2) *
            ∏ j ∈ range (L + 1), laneSize ι * levSize hk t True j) : ℕ) : ℝ) ≤
              polyBound B a (n ^ 3 * (k + n)) ε := by
  classical
  have hE := one_le_laneSize (ι := ι)
  have ha := one_le_size S t
  -- the size of the gadgets does not depend on the level
  have hlev : ∀ m, levSize hk t True m ≤ 6 * wL S t := fun m =>
    (recSize_towK_le hk t True m).trans_eq (by rw [hk1, one_pow, one_pow, mul_one])
  have hN : ∀ m, (levSize hk t True m : ℝ) ≤ 6 * wL S t := fun m => by exact_mod_cast hlev m
  obtain ⟨B, a, hB, h⟩ := exists_rounds_level_size (c := 336 * 400 * 74 ^ 4) (by norm_num)
    (laneSize ι * (6 * wL S t))
  refine ⟨B, a, hB, fun {p} hp0 hle n k hn ε hε hε1 => ?_⟩
  have hω := magicRate_lane_le hk ht hp0 hle
  have hle' : p ≤ seqThreshold (2 * laneSize ι * (6 * wL S t)) 1 t := by
    rwa [laneThreshold, hk1, Nat.cast_one, one_pow] at hle
  set x : ℝ := 2 * laneSize ι * (6 * wL S t) * p with hx
  have hx0 : 0 ≤ x := by positivity
  obtain ⟨r, L, h1, h2, h3⟩ := h (W := n ^ 3 * (k + n)) hε hε1
  refine ⟨r, L, fun {N m} hNr hm => ?_⟩
  obtain ⟨hN74, hNn, hNm⟩ := program_size hn hNr hm
  have hvol := program_volume_le (by omega) hNn hNm ((laneSize ι * (6 * wL S t)) ^ (L + 1))
  have hrate := program_rate_le hn (by omega) hNn hNm
  have hr := laneSeq_nonneg (N := levSize hk t True) (t := t) (E := laneSize ι) hp0 (L + 1)
  -- the rates
  set E₀ := stripSize N with hE₀
  set θ : ℝ := (1 / 2) ^ 2 ^ (L + 1) with hθ
  have hθ0 : 0 ≤ θ := by positivity
  set X : ℕ := (3 * N + m) * N + (2 * N + m) with hX
  have hXq : X * (2 * E₀ * θ) ≤ ε / 32 := by
    have h4 : ((X * (2 * E₀) : ℕ) : ℝ) ≤
        ((336 * 400 * 74 ^ 4 * (15 ^ r) ^ 5 * (n ^ 3 * (k + n)) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hrate
    refine le_trans (le_of_eq_of_le ?_ (mul_le_mul_of_nonneg_right h4 hθ0)) (le_trans ?_ h2)
    · push_cast
      ring
    · exact le_of_eq (by push_cast; ring)
  have hX1 : (16000 : ℝ) ≤ X := by
    have : 16000 ≤ X := by rw [hX]; nlinarith
    exact_mod_cast this
  have hq0 : 0 ≤ 2 * E₀ * θ := by positivity
  have hq1 : 2 * E₀ * θ ≤ 1 / 500000 := by
    have := mul_le_mul_of_nonneg_right hX1 hq0
    linarith
  have h5 : laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) false ≤ θ :=
    laneSeq_false_le_half_pow ht hE ha hp0 hN hle' (L + 1)
  have h6 : laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) true ≤ 13 * x := by
    have h7 := laneSeq_true_le ht hE ha le_rfl (g := 1) (fun m => by simpa using hN m) hp0 hle'
      (L + 1)
    have h8 : 0 ≤ x / 2 ^ (L + 1) := by positivity
    rw [← hx] at h7
    linarith
  have h7 : E₀ * laneSeq (levSize hk t True) t (laneSize ι) p (L + 1) false ≤ E₀ * θ := by
    gcongr
  set ω : ℝ := 13 * x + 2 * (2 * E₀ * θ) with hωd
  have hω0 : 0 ≤ ω := by positivity
  have hω1 : 210 * ω ≤ 1 / 2 := by linarith
  have hY := malCost_nonneg r hω0
  -- the total amplitude
  have hY1 : k * malCost r ω ≤ ε / 32 := by
    have h8 : malCost r ω ≤ (1 / 2) ^ 2 ^ r :=
      (malCost_le r hω0 (by linarith)).trans ((div_le_self (by positivity) (by norm_num)).trans
        (pow_le_pow_left₀ (by positivity) hω1 _))
    have h9 : k ≤ n ^ 3 * (k + n) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    exact (mul_le_mul (by exact_mod_cast h9) h8 hY (by positivity)).trans h1
  have he := one_add_pow_mul_sub_one_le hq0 hY (M := X) (k := k) (δ := ε / 16)
    (by linarith) (by linarith)
  have hy1 : 1 ≤ (1 + malCost r ω) ^ k := one_le_pow₀ (by linarith)
  have he0 : 0 ≤ (1 + 2 * E₀ * θ) ^ X * (1 + malCost r ω) ^ k - 1 :=
    sub_nonneg.2 (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) hy1)
  refine ⟨2 * E₀ * θ, ω, _, hq0, hω0, hy1, fun b => ?_, rfl, by nlinarith, ?_⟩
  · cases b with
    | false =>
      refine (laneRate_false_le hr (by linarith)).trans (le_trans ?_ (ite_eq_right
        Bool.false_ne_true).ge)
      linarith
    | true =>
      refine (laneRate_true_le hr (by linarith) (by linarith)).trans (le_trans ?_
        (ite_eq_left rfl).ge)
      linarith
  · have h11 : ∏ j ∈ range (L + 1), laneSize ι * levSize hk t True j ≤
        (laneSize ι * (6 * wL S t)) ^ (L + 1) := by
      refine (Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun j _ =>
        Nat.mul_le_mul_left _ (hlev j)).trans_eq ?_
      rw [prod_const, card_range]
    have h12 := (Nat.mul_le_mul_left (2 * N) (Nat.mul_le_mul_left
      ((3 * N + m) * Strip.per N (4 * (N + 1) + 2)) h11)).trans hvol
    refine le_trans ?_ h3
    exact_mod_cast h12

/-! ### Clifford + `T` words -/

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines with the size bound, Clifford + `T` words**
(Gottesman, Section 15.2.2, Figure 15.3, Theorems 10.4 and 15.5 with Proposition 15.3). Let `S` be a
stabilizer code with one logical qubit and distance at least `2 t + 1`, `t ≥ 1`. There are a
constant `B` and an exponent `a` such that for every rate `0 ≤ p ≤ StabKit.laneThreshold S t`, every
Clifford + `T` word of `k` gates on `n ≥ 1` qubits and every `0 < ε ≤ 1` there is a circuit on two
parallel lines of qubits, with locations on one qubit or on two neighbours, that runs in time steps
with a wait location on every idle qubit and begins with the preparation of its qubits, such that

* every coherent family of the circuit with the rate `p` gives an outcome distribution within `ε` of
  the measurement distribution of the word applied to `|0…0⟩`, from every initial state;
* the circuit has at most `B W log (2 + W / ε) ^ a` locations, `W = n ^ 3 (k + n)`. -/
theorem exists_twoLines_size_cliffordT (hk1 : S.numLogical = 1) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) : ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t →
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (gl : List (RGate κ)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ (s : KSpec (alph True fun _ => ()) (κ → F2)) (k : ℕ), k ≤ s.n + 2 ∧
        s.OnTwoLines ∧ s.InTimeStepsCut k ∧ s.circ.CutClose.{w} k p (wordLaw gl) ε ∧
        ((s.n + 2 : ℕ) : ℝ) ≤
          polyBound B a (Fintype.card κ ^ 3 * (gl.length + Fintype.card κ)) ε := by
  classical
  have hk : 0 < S.numLogical := by omega
  obtain ⟨B, a, hB, h⟩ := exists_size_rates hk hk1 ht
  refine ⟨B, a, hB, fun {p} hp0 hle κ _ _ _ gl ε hε hε1 => ?_⟩
  obtain ⟨r, L, h⟩ := h hp0 hle (n := Fintype.card κ) (k := gl.length) Fintype.card_pos hε hε1
  obtain ⟨s, hsB, hsn, 𝒢, hs, hA⟩ := exists_wordProgram.{w} gl (le_refl (locU r 1 2))
  obtain ⟨q, ω, x, hq, hω, hy, hrate, hx, hxε, hvol⟩ := h hsB hsn
  -- the program on registers, one qubit of the program in each
  have hl : Nonempty (Lam S.numLogical L) := nonempty_lam hk L
  let pl : s.B ↪ s.B × Lam S.numLogical L :=
    ⟨fun b => (b, Classical.arbitrary _), fun b b' h => congrArg Prod.fst h⟩
  have hpl : Function.Injective fun b => (pl b).1 := fun b b' h => h
  -- the circuit on two lines
  have hr := laneSeq_nonneg (N := levSize hk t True) (t := t) (E := laneSize ι) hp0 (L + 1)
  obtain ⟨hf0, hf1⟩ := firstIn_waitPlace_init s pl
  obtain ⟨s₁, x₁, k₁, hk₁, hadj, hT₁, hf, hf', hs₁⟩ := exists_ladder.{w} hk
    (waitPlace (initSpec (fun _ => ()) s) pl) (R := Fintype.card s.B)
    (Fintype.equivFin s.B).toEmbedding (fun i c c' =>
      (Fin.isLt _).le.trans (Nat.le_add_left _ _))
    (inStepsCut_waitPlace (initSpec (fun _ => ()) s) pl (2 * Fintype.card s.B)) hr
  obtain ⟨s', k', hk', hs', hT', hsz, hsim⟩ := exists_twoLines.{w} hk hd ht True hp0 hle (L + 1) s₁
    x₁ hadj hk₁ hT₁ hf hf'
  refine ⟨s', k', hk', hs', hT', ?_, le_trans (Nat.cast_le.2 hsz) hvol⟩
  have h10 := cutClose_of_performs (sum_norm_wordVec_sq gl) hs hpl ((hsim.trans hs₁).mono
    (fun j => laneRate_nonneg _ hr _) fun j => hrate _) hq hω hy (hA hq hω) hx hxε
  rwa [show (fun o => ‖wordVec gl o‖ ^ 2) = wordLaw gl from funext (norm_wordVec_sq gl)] at h10

/-! ### Finite gate sets -/

/-- A larger circuit has a larger bound. -/
theorem polyBound_mono {B : ℝ} (hB : 0 ≤ B) (a : ℕ) {T T' : ℕ} (hT : T ≤ T') {ε : ℝ} (hε : 0 < ε) :
    polyBound B a T ε ≤ polyBound B a T' ε := by
  have h0 : 0 ≤ (T : ℝ) / ε := by positivity
  have h1 : 0 ≤ Real.log (2 + T / ε) := Real.log_nonneg (by linarith)
  have hT' : (T : ℝ) ≤ T' := by exact_mod_cast hT
  unfold polyBound
  gcongr

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines with the size bound, circuits over a finite gate
set** (Gottesman, Section 15.2.2, Figure 15.3, Theorems 10.4 and 15.5 with Proposition 15.3 and
Theorem 15.1): as `StabKit.exists_twoLines_size_cliffordT`, for the circuits of the gates of a
finite family of unitaries. The constants depend on the code and on the family. For a circuit of `T`
gates on `n` qubits the circuit on two lines has at most `B W log (2 + W / ε) ^ a` locations,
`W = n ^ 3 (T + n)`. -/
theorem exists_twoLines_size_gateSet (hk1 : S.numLogical = 1) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {G : Type} [Finite G] {θ : G → Type} [∀ g, Fintype (θ g)]
    [∀ g, DecidableEq (θ g)] [∀ g, Nonempty (θ g)] (U : ∀ g, Matrix.unitaryGroup (θ g → F2) ℂ) :
    ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ laneThreshold S t →
      ∀ {κ : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] (c : List (Σ g, θ g ↪ κ)) {ε : ℝ},
      0 < ε → ε ≤ 1 → ∃ (s : KSpec (alph True fun _ => ()) (κ → F2)) (k : ℕ), k ≤ s.n + 2 ∧
        s.OnTwoLines ∧ s.InTimeStepsCut k ∧ s.circ.CutClose.{w} k p (gateSetLaw U c) ε ∧
        ((s.n + 2 : ℕ) : ℝ) ≤
          polyBound B a (Fintype.card κ ^ 3 * (c.length + Fintype.card κ)) ε := by
  classical
  obtain ⟨K₂, hK₂, h₂⟩ := exists_word_approx U
  obtain ⟨B₁, a₁, hB₁, h₁⟩ := exists_twoLines_size_cliffordT.{w} hk1 hd ht
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_pow a₁ 4 hB₁ (show 0 ≤ K₂ + 16 by positivity)
  refine ⟨B, a₁ + 4, hB, fun {p} hp0 hle κ _ _ _ c ε hε hε1 => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := h₂ c (half_pos hε)
  obtain ⟨s, k, hk', hs, hT, hc, hsz⟩ := h₁ hp0 hle gl (half_pos hε) (by linarith)
  refine ⟨s, k, hk', hs, hT, hc.of_statDist_le fun P hP => ?_, hsz.trans (hcomp _ _ hε ?_)⟩
  · exact (statDist_triangle P (wordLaw gl) (gateSetLaw U c)).trans
      ((add_le_add hP hgl).trans (add_halves ε).le)
  · -- the length of the word
    set n := Fintype.card κ
    have hn : 0 < n := Fintype.card_pos
    have h3 : c.length ≤ n ^ 3 * (c.length + n) :=
      (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by positivity))
    have h3' : (c.length : ℝ) ≤ ((n ^ 3 * (c.length + n) : ℕ) : ℝ) := by exact_mod_cast h3
    unfold polyBound at hlen ⊢
    set Λ := Real.log (2 + ((n ^ 3 * (c.length + n) : ℕ) : ℝ) / (ε / 2)) with hΛ
    have hΛh : 1 / 2 ≤ Λ := half_le_log_two_add (by positivity)
    have h4 : 0 ≤ Real.log (2 + (c.length : ℝ) / (ε / 2)) :=
      Real.log_nonneg (by linarith [show 0 ≤ (c.length : ℝ) / (ε / 2) by positivity])
    have h5 : Real.log (2 + (c.length : ℝ) / (ε / 2)) ≤ Λ := by
      refine Real.log_le_log (by positivity) ?_
      gcongr
    have h6 : (gl.length : ℝ) ≤ K₂ * c.length * Λ ^ 4 := hlen.trans (by gcongr)
    have h7 : 1 ≤ 16 * Λ ^ 4 := by
      have := pow_le_pow_left₀ (by norm_num) hΛh 4
      linarith
    have h8 : (n : ℝ) ≤ n * (16 * Λ ^ 4) := le_mul_of_one_le_right (Nat.cast_nonneg _) h7
    have h9 : 0 ≤ Λ ^ 4 := by positivity
    have h10 : (gl.length + n : ℝ) ≤ (K₂ + 16) * (c.length + n) * Λ ^ 4 := by
      have h11 : 0 ≤ (16 * c.length + K₂ * n) * Λ ^ 4 := by positivity
      linarith
    push_cast
    calc (n : ℝ) ^ 3 * (gl.length + n) ≤ n ^ 3 * ((K₂ + 16) * (c.length + n) * Λ ^ 4) := by gcongr
      _ = _ := by ring

/-! ### Circuits with measurements, codes with several logical qubits -/

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines with the size bound** (Gottesman, Section 15.2.2,
Figure 15.3, Theorems 10.4 and 15.5 with Proposition 15.3), for every stabilizer code with a logical
qubit and distance at least `2 t + 1`, `t ≥ 1`. There is a rate `p₀ > 0`, which depends on the code
only. For every finite family of gates `V g b`, chosen by the contents `b` of records, there are a
constant `B` and an exponent `a` such that for every rate `0 ≤ p ≤ p₀`, every ideal circuit `c` in
time steps on a nonempty register `ι` with record slots `R` (gates controlled by records,
measurements of qubits into records, started on `|0…0⟩`, every qubit measured at the end) and every
`0 < ε ≤ 1` there is a circuit

* on two parallel lines of qubits, with locations on one qubit or on two neighbours, so on the
  square grid (`Kit.KSpec.OnTwoLines.onGridInTime`), every qubit at one position for the whole
  computation;
* that runs in time steps with a wait location on every idle qubit, also between the preparation and
  the computation, and begins with the preparation of its qubits;
* for which every coherent family of the rate `p` on all locations, preparations and wait locations
  included, gives an outcome distribution within `ε` of the outcome law of `c`, final measurement
  and records, from every initial state of the qubits;
* of at most `B W log (2 + W / ε) ^ a` locations, wait locations included, where
  `W = n ^ 3 T`, `n` the number of qubits and record slots and `T` the number of locations of `c`:
  the size `O(n ^ 3 T)` of Proposition 15.3 with the overhead of Theorem 10.4.

Coherent families contain block-local CP noise of the rate `p ^ 2`
(`StabKit.threshold_adversarial_twoLines_size`), Hamiltonian noise
(`StabKit.threshold_hamiltonian_twoLines_size`) and independent noise with channels within the
diamond distance `p ^ 2 / d` of the ideal locations, `d` the dimension of the systems of a location
(`Kit.ACircuit.CutClose.statDist_noisy`). No qubit is supplied without errors: a qubit used again
is prepared by the noisy gadgets.

The measurements of `c` are deferred: a record of `c` is held in a qubit until the final
measurement, so it counts in `n` as a qubit. In `StabKit.threshold_twoLines_size_adaptive` they are
not, and only the qubits of `c` count. -/
theorem threshold_twoLines_size (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
      [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
      [∀ g, DecidableEq (lam g)] (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ),
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, 0 ≤ p → p ≤ p₀ → ∀ {ι R : Type} [Fintype ι]
        [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R] (c : LCircuit κ lam ι R) {ε : ℝ},
        0 < ε → ε ≤ 1 → ∃ (s : KSpec (alph True fun _ => ()) (ι ⊕ R → F2)) (k : ℕ), k ≤ s.n + 2 ∧
          s.OnTwoLines ∧ s.InTimeStepsCut k ∧
          s.circ.CutClose.{w} k p (mLaw V c.toM.instrs) ε ∧
          ((s.n + 2 : ℕ) : ℝ) ≤
            polyBound B a ((Fintype.card ι + Fintype.card R) ^ 3 * c.size) ε := by
  classical
  obtain ⟨S', hk', hd'⟩ := exists_subcode_one hk hd
  refine ⟨laneThreshold S' t, laneThreshold_pos (by omega) t, fun {G} _ {κ lam} _ _ _ _ _ V => ?_⟩
  obtain ⟨B, a, hB, h⟩ := exists_twoLines_size_gateSet.{w} hk' hd' ht (deferU V)
  refine ⟨B, a, hB, fun {p} hp0 hp ι R _ _ _ _ _ c ε hε hε1 => ?_⟩
  obtain ⟨s, k, hk₁, hs, hT, hc, hsz⟩ := h hp0 hp (c.toM.instrs.map defer) hε hε1
  refine ⟨s, k, hk₁, hs, hT, by rwa [mLaw_eq_gateSetLaw], hsz.trans (polyBound_mono hB a ?_ hε)⟩
  rw [List.length_map, Fintype.card_sum]
  refine Nat.mul_le_mul_left _ ?_
  change c.layers.flatten.length + (Fintype.card ι + Fintype.card R) ≤
    c.layers.flatten.length + 2 * Fintype.card (ι ⊕ R) + _
  rw [Fintype.card_sum]
  omega

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines and on the square grid with the size bound for
block-local CP noise** (Gottesman, Section 15.2.2, Figure 15.3, Definitions 10.2, 10.3 and 14.1 and
Theorem 10.4 with Proposition 15.3), for every stabilizer code with a logical qubit and distance at
least `2 t + 1`, `t ≥ 1`: as `StabKit.threshold_twoLines_size`, where the outcome distribution of
the circuit is within `ε` of the outcome law of `c` for every adversarial local stochastic noise of
rate at most `p ≤ p₀`, preparations and wait locations included, and every pure initial state `ψ` of
the qubits. The faults act on the qubits of their location and on environments of these qubits that
persist through the computation. No qubit is supplied without errors at any time. -/
theorem threshold_adversarial_twoLines_size (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
      [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
      [∀ g, DecidableEq (lam g)] (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ),
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {p : ℝ}, p ≤ p₀ → ∀ {ι R : Type} [Fintype ι] [DecidableEq ι]
        [Nonempty ι] [Fintype R] [DecidableEq R] (c : LCircuit κ lam ι R) {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ s : KSpec (alph True fun _ => ()) (ι ⊕ R → F2), s.OnTwoLines ∧ s.OnGridInTime ∧
          (∀ (ψ : (s.B → F2) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (I : Type) [Fintype I]
            (ν : AdvNoise ((s.circ.withInput ψ hψ).cm.noisyViewAny s.circ.blk) I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (mLaw V c.toM.instrs) ≤ ε) ∧
          ((s.n + 2 : ℕ) : ℝ) ≤
            polyBound B a ((Fintype.card ι + Fintype.card R) ^ 3 * c.size) ε := by
  obtain ⟨p₀, hp₀, H⟩ := threshold_twoLines_size.{0} hk hd ht
  refine ⟨p₀ ^ 2, by positivity, fun V => ?_⟩
  obtain ⟨B, a, hB, h⟩ := H V
  refine ⟨B, a, hB, fun {p} hp _ _ _ _ _ _ _ c _ hε hε1 => ?_⟩
  obtain ⟨s, k, hk', hs, hT, hc, hsz⟩ := h (Real.sqrt_nonneg p)
    (Real.sqrt_le_iff.2 ⟨hp₀.le, hp⟩) c hε hε1
  exact ⟨s, hs, hs.onGridInTime hT.inTimeSteps, fun ψ hψ I _ ν hν =>
    (hc.withInput ψ hψ).statDist_advNoise hk' ν hν, hsz⟩

omit [DecidableEq ι] in
/-- **The threshold theorem on two parallel lines with the size bound for Hamiltonian noise**
(Gottesman, Section 15.2.2, Figure 15.3, Definition 15.2 and Theorem 15.5 with Proposition 15.3),
for every stabilizer code with a logical qubit and distance at least `2 t + 1`, `t ≥ 1`: as
`StabKit.threshold_twoLines_size`, where the outcome distribution of the circuit is within `ε` of
the outcome law of `c` for every Hamiltonian model with coupling terms of norm at most `η`, at most
`m` of them at each location, `m η ≤ p₀`, and every mixed initial state of the qubits and the bath,
as in `Kit.KSpec.HamClose`. -/
theorem threshold_hamiltonian_twoLines_size (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) :
    ∃ p₀ : ℝ, 0 < p₀ ∧ ∀ {G : Type} [Finite G] {κ lam : G → Type} [∀ g, Fintype (κ g)]
      [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)] [∀ g, Fintype (lam g)]
      [∀ g, DecidableEq (lam g)] (V : ∀ g, (lam g → F2) → Matrix.unitaryGroup (κ g → F2) ℂ),
      ∃ (B : ℝ) (a : ℕ), 0 ≤ B ∧ ∀ {η : ℝ}, 0 ≤ η → ∀ {m : ℕ}, m * η ≤ p₀ → ∀ {ι R : Type}
        [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        (c : LCircuit κ lam ι R) {ε : ℝ}, 0 < ε → ε ≤ 1 →
        ∃ (s : KSpec (alph True fun _ => ()) (ι ⊕ R → F2)) (k : ℕ), k ≤ s.n + 2 ∧
          s.OnTwoLines ∧ s.InTimeStepsCut k ∧
          s.HamClose.{w} k η m (mLaw V c.toM.instrs) ε ∧
          ((s.n + 2 : ℕ) : ℝ) ≤
            polyBound B a ((Fintype.card ι + Fintype.card R) ^ 3 * c.size) ε := by
  obtain ⟨p₀, hp₀, H⟩ := threshold_twoLines_size.{w} hk hd ht
  refine ⟨p₀, hp₀, fun V => ?_⟩
  obtain ⟨B, a, hB, h⟩ := H V
  refine ⟨B, a, hB, fun hη _ hm _ _ _ _ _ _ _ c _ hε hε1 => ?_⟩
  obtain ⟨s, k, hk', hs, hT, hc, hsz⟩ := h (by positivity) hm c hε hε1
  exact ⟨s, k, hk', hs, hT, hc.hamClose hk', hsz⟩

end StabKit

end HilbertMB
