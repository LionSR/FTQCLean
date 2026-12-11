/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.FanIn

/-!
# The tower with two rates behind the level reduction with bounded fan-in

Gottesman, Section 15.3.1 (p. 286-289). The level reduction `MFU.FanInReduction` of the
measurement-free tower with gates of bounded fan-in is a composition of one-level reductions in
which the locations are of two kinds, as in Section 13.3: an ordinary location of rate `q` is
simulated with rate `c q ^ 2`, and a location at which a raw magic state is injected keeps a
rate of first order, `w + b q`.

This file states the iteration over the levels for arbitrary noisy circuits, and reduces
`FanInReduction` to the data of the levels (`MFU.FanInLevels`): the circuits of the levels, a
noise class on each of them that contains the Pauli noise of the top level, the one-level
reductions, and the comparison of the lowest level with the composite with measurements.

## Main statements

* `MFU.TwoRateReduces`: a one-level reduction with two rates.
* `MFU.exists_advNoise_zero_of_twoRateReduces`: `n` levels; the rates at the level `0` are
  `(1 + 2 b) p` on the injection locations and `c⁻¹ (c p) ^ 2 ^ n` elsewhere.
* `MFU.FanInLevels`, `MFU.fanInReduction_of_levels`: the level reduction from the levels.
-/

open Finset

namespace MFU

open CSSTower HTower STower ATower MTower MInj DistillTower

section TwoRate

variable {Out : Type} [Fintype Out]

/-- **A one-level reduction with two rates** (Gottesman, Sections 10.2 and 13.3): noise on `N₁`
of rate `q`, `c q ≤ 1 / 2`, outside `W₁` and `w` on `W₁` has the outcome distribution of a noise
on `N₀` of rate `c q ^ 2` outside `W₀` and `w + b q` on `W₀`. The hidden variable may change. -/
def TwoRateReduces {L₁ L₀ : Type} [DecidableEq L₁] [DecidableEq L₀] (N₁ : NoisyCircuit L₁ Out)
    (N₀ : NoisyCircuit L₀ Out) (W₁ : Finset L₁) (W₀ : Finset L₀) (c b : ℝ) : Prop :=
  ∀ {I : Type} [Fintype I] (ν : AdvNoise N₁ I) {q w : ℝ}, 0 ≤ q → c * q ≤ 1 / 2 → 0 ≤ w →
    (∀ l, l ∉ W₁ → ν.rate l ≤ q) → (∀ l, l ∈ W₁ → ν.rate l ≤ w) →
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise N₀ I'), ν₀.out = ν.out ∧
      (∀ l, l ∉ W₀ → ν₀.rate l ≤ c * q ^ 2) ∧ ∀ l, l ∈ W₀ → ν₀.rate l ≤ w + b * q

/-- The rates of the ordinary locations of all levels add up to at most twice the first:
`∑ j < n, x ^ 2 ^ j ≤ 2 x` for `0 ≤ x ≤ 1 / 2`. -/
theorem sum_pow_two_pow_le {x : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 2) (n : ℕ) :
    ∑ j ∈ Finset.range n, x ^ 2 ^ j ≤ 2 * x := by
  have hterm : ∀ j : ℕ, x ^ 2 ^ j ≤ x * (1 / 2) ^ j := by
    intro j
    have hj : j ≤ 2 ^ j - 1 := by have := Nat.lt_two_pow_self (n := j); omega
    calc x ^ 2 ^ j = x * x ^ (2 ^ j - 1) := by
          rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := j); omega
      _ ≤ x * x ^ j := mul_le_mul_of_nonneg_left
          (pow_le_pow_of_le_one hx0 (by linarith) hj) hx0
      _ ≤ x * (1 / 2) ^ j := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hx0 hx j) hx0
  calc ∑ j ∈ Finset.range n, x ^ 2 ^ j ≤ ∑ j ∈ Finset.range n, x * (1 / 2) ^ j :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = x * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by rw [Finset.mul_sum]
    _ ≤ x * 2 := mul_le_mul_of_nonneg_left (by
        have := sum_geometric_two_le n
        simpa using this) hx0
    _ = 2 * x := mul_comm _ _

/-- **The tower with two rates, general form**: noise on the level `n` of rate `q` outside
`W n` and `w` on `W n` has the outcome distribution of a noise on the level `0` of rate
`c⁻¹ (c q) ^ 2 ^ n` outside `W 0` and `w + b c⁻¹ ∑ j < n, (c q) ^ 2 ^ j` on `W 0`. -/
theorem exists_advNoise_zero_of_twoRateReduces_aux {L : ℕ → Type} [∀ k, DecidableEq (L k)]
    (N : ∀ k, NoisyCircuit (L k) Out) (W : ∀ k, Finset (L k)) {c b : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b) : ∀ (n : ℕ),
    (∀ k, k < n → TwoRateReduces (N (k + 1)) (N k) (W (k + 1)) (W k) c b) →
    ∀ {I : Type} [Fintype I] (ν : AdvNoise (N n) I) {q w : ℝ}, 0 ≤ q → c * q ≤ 1 / 2 → 0 ≤ w →
    (∀ l, l ∉ W n → ν.rate l ≤ q) → (∀ l, l ∈ W n → ν.rate l ≤ w) →
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise (N 0) I'), ν₀.out = ν.out ∧
      (∀ l, l ∉ W 0 → ν₀.rate l ≤ c⁻¹ * (c * q) ^ 2 ^ n) ∧
      ∀ l, l ∈ W 0 → ν₀.rate l ≤ w + b * c⁻¹ * ∑ j ∈ Finset.range n, (c * q) ^ 2 ^ j
  | 0, _, I, _, ν, q, w, _, _, _, hq, hw => by
    refine ⟨I, inferInstance, ν, rfl, fun l hl => ?_, fun l hl => ?_⟩
    · simpa [hc.ne'] using hq l hl
    · simpa using hw l hl
  | n + 1, H, I, _, ν, q, w, hq0, hcq, hw0, hq, hw => by
    obtain ⟨I₁, _, ν₁, h₁, hq₁, hw₁⟩ := H n (Nat.lt_succ_self n) ν hq0 hcq hw0 hq hw
    have hcq0 : 0 ≤ c * q := mul_nonneg hc.le hq0
    obtain ⟨I₂, _, ν₂, h₂, hq₂, hw₂⟩ := exists_advNoise_zero_of_twoRateReduces_aux N W hc hb n
      (fun k hk => H k (Nat.lt_succ_of_lt hk)) ν₁ (q := c * q ^ 2) (w := w + b * q)
      (mul_nonneg hc.le (sq_nonneg q)) (by nlinarith) (by positivity) hq₁ hw₁
    have hsq : c * (c * q ^ 2) = (c * q) ^ 2 := by ring
    refine ⟨I₂, inferInstance, ν₂, h₂.trans h₁, fun l hl => ?_, fun l hl => ?_⟩
    · refine (hq₂ l hl).trans (le_of_eq ?_)
      rw [hsq, ← pow_mul, pow_succ' 2 n]
    · refine (hw₂ l hl).trans (le_of_eq ?_)
      rw [Finset.sum_range_succ', hsq]
      simp_rw [← pow_mul, ← pow_succ']
      field_simp
      ring

/-- **The tower with two rates**: if every level below `n` has a one-level reduction with two
rates, noise of rate `p`, `c p ≤ 1 / 2`, on the level `n` has the outcome distribution of a
noise on the level `0` of rate `(1 + 2 b) p` on `W 0` and `c⁻¹ (c p) ^ 2 ^ n` elsewhere. -/
theorem exists_advNoise_zero_of_twoRateReduces {L : ℕ → Type} [∀ k, DecidableEq (L k)]
    (N : ∀ k, NoisyCircuit (L k) Out) (W : ∀ k, Finset (L k)) {c b : ℝ} (hc : 0 < c)
    (hb : 0 ≤ b) (n : ℕ)
    (H : ∀ k, k < n → TwoRateReduces (N (k + 1)) (N k) (W (k + 1)) (W k) c b)
    {I : Type} [Fintype I] (ν : AdvNoise (N n) I) {p : ℝ} (hp0 : 0 ≤ p) (hp : c * p ≤ 1 / 2)
    (hν : ∀ l, ν.rate l ≤ p) :
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise (N 0) I'), ν₀.out = ν.out ∧
      ∀ l, ν₀.rate l ≤ if l ∈ W 0 then (1 + 2 * b) * p else c⁻¹ * (c * p) ^ 2 ^ n := by
  obtain ⟨I', _, ν₀, h, hq, hw⟩ := exists_advNoise_zero_of_twoRateReduces_aux N W hc hb n H ν
    hp0 hp hp0 (fun l _ => hν l) (fun l _ => hν l)
  refine ⟨I', inferInstance, ν₀, h, fun l => ?_⟩
  split_ifs with hl
  · refine (hw l hl).trans ?_
    have hs := sum_pow_two_pow_le (mul_nonneg hc.le hp0) hp n
    have : b * c⁻¹ * ∑ j ∈ Finset.range n, (c * p) ^ 2 ^ j ≤ b * c⁻¹ * (2 * (c * p)) :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    calc p + b * c⁻¹ * ∑ j ∈ Finset.range n, (c * p) ^ 2 ^ j ≤ p + b * c⁻¹ * (2 * (c * p)) := by
          linarith
      _ = (1 + 2 * b) * p := by field_simp
  · exact hq l hl

end TwoRate

/-- **Extra levels pay for a factor**: `m y ^ 2 ^ m ≤ y` for `0 ≤ y ≤ 1 / 2`. -/
theorem natCast_mul_pow_two_pow_le {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) (m : ℕ) :
    (m : ℝ) * y ^ 2 ^ m ≤ y := by
  set e := 2 ^ m - 1
  have hme : m ≤ e := by have := Nat.lt_two_pow_self (n := m); omega
  have hpow : y ^ 2 ^ m = y * y ^ e := by
    rw [← pow_succ']; congr 1; have := Nat.one_le_two_pow (n := m); omega
  have hm2 : (m : ℝ) ≤ 2 ^ e := by
    exact_mod_cast hme.trans (Nat.lt_two_pow_self (n := e)).le
  have hye : y ^ e ≤ (1 / 2) ^ e := pow_le_pow_left₀ hy0 hy e
  have h2e : (m : ℝ) * (1 / 2) ^ e ≤ 1 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
    exact hm2
  calc (m : ℝ) * y ^ 2 ^ m = y * ((m : ℝ) * y ^ e) := by rw [hpow]; ring
    _ ≤ y * ((m : ℝ) * (1 / 2) ^ e) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hye (Nat.cast_nonneg m)) hy0
    _ ≤ y * 1 := mul_le_mul_of_nonneg_left h2e hy0
    _ = y := mul_one y

section Levels

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]

/-- **The levels of the measurement-free tower with bounded fan-in** over the composite of the
consumer `A` and the factories `F` (Gottesman, Section 15.3.1): the circuits `C k` of the levels
`k ≤ n`, a noise class `N k` on each with its injection locations `W k`, such that
* the top circuit has distinct labels and at most two control qubits per gate, and its Pauli
  noise on all qubits of the gates is noise of the class `N n` with the same rates;
* every level below `n` has a one-level reduction with two rates;
* noise of the class `N 0` is noise on the completed composite with measurements (`level0`),
  with the same rate on the input waits and `m` times the rate elsewhere (`m` bounds the number
  of gates of `C 0` that replace one location of the composite). -/
structure FanInLevels (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (n : ℕ) (c b : ℝ)
    (m : ℕ) where
  /-- The circuits of the levels. -/
  C : ℕ → Circuit Out
  /-- The labels of the top circuit are distinct. -/
  nodup : (C n).Nodup
  /-- Every gate of the top circuit has at most two control qubits. -/
  fanIn : (C n).FanIn 2
  /-- The noise classes of the levels. -/
  N : ∀ k, NoisyCircuit (C k).L Out
  /-- The injection locations of the levels. -/
  W : ∀ k, Finset (C k).L
  /-- Pauli noise on the top circuit is noise of the class of the top level. -/
  top : ∀ {I : Type} [Fintype I] (ν : AdvNoise ((C n).noisy true) I),
    ∃ (I' : Type) (_ : Fintype I') (ν' : AdvNoise (N n) I'), ν'.out = ν.out ∧
      ∀ p : ℝ, (∀ l, ν.rate l ≤ p) → ∀ l, ν'.rate l ≤ p
  /-- The one-level reductions. -/
  step : ∀ k, k < n → TwoRateReduces (N (k + 1)) (N k) (W (k + 1)) (W k) c b
  /-- Noise of the class of the level `0` is noise on the completed composite. -/
  bottom : ∀ {I : Type} [Fintype I] (ν : AdvNoise (N 0) I),
    ∃ (I' : Type) (_ : Fintype I') (ν₀ : AdvNoise (level0 A M F) I'), ν₀.out = ν.out ∧
      ∀ q w : ℝ, (∀ l, l ∉ W 0 → ν.rate l ≤ q) → (∀ l, l ∈ W 0 → ν.rate l ≤ w) →
        ∀ l, ν₀.rate l ≤ if l ∈ inWaits A M F then w else m * q

/-- **The level reduction from the levels**: if for every consumer and factory the levels exist
for all `n`, with constants `c`, `b` and a bound `m` that does not depend on `n`, the tower has
the level reduction `FanInReduction c (1 + 2 b)`. The circuit for `k` levels of accuracy is the
top circuit of `n = k + m` levels. -/
theorem fanInReduction_of_levels {c b : ℝ} (hc : 0 < c) (hb : 0 ≤ b)
    (H : ∀ (Out Rm : Type) [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac),
      ∃ m : ℕ, ∀ n : ℕ, Nonempty (FanInLevels A M F n c b m)) :
    FanInReduction c (1 + 2 * b) := by
  intro Out Rm _ _ _ _ A M F k
  obtain ⟨m, hm⟩ := H Out Rm A M F
  obtain ⟨X⟩ := hm (k + m)
  refine ⟨X.C (k + m), X.nodup, X.fanIn, fun {I} _ ν {p} hp0 hp hν => ?_⟩
  obtain ⟨I₁, _, ν₁, h₁, hr₁⟩ := X.top ν
  obtain ⟨I₂, _, ν₂, h₂, hr₂⟩ := exists_advNoise_zero_of_twoRateReduces X.N X.W hc hb (k + m)
    X.step ν₁ hp0 hp (hr₁ p hν)
  obtain ⟨I₃, _, ν₃, h₃, hr₃⟩ := X.bottom ν₂
  have hr := hr₃ (c⁻¹ * (c * p) ^ 2 ^ (k + m)) ((1 + 2 * b) * p)
    (fun l hl => by simpa [hl] using hr₂ l) (fun l hl => by simpa [hl] using hr₂ l)
  refine ⟨I₃, inferInstance, ν₃, h₃.trans (h₂.trans h₁), fun l => ?_⟩
  refine (hr l).trans ?_
  split_ifs
  · exact le_rfl
  · have hcp0 : 0 ≤ c * p := mul_nonneg hc.le hp0
    have hy0 : 0 ≤ (c * p) ^ 2 ^ k := pow_nonneg hcp0 _
    have hy : (c * p) ^ 2 ^ k ≤ 1 / 2 :=
      (pow_le_of_le_one hcp0 (by linarith) (by positivity)).trans hp
    have := natCast_mul_pow_two_pow_le hy0 hy m
    rw [pow_add, pow_mul]
    calc (m : ℝ) * (c⁻¹ * ((c * p) ^ 2 ^ k) ^ 2 ^ m)
        = c⁻¹ * ((m : ℝ) * ((c * p) ^ 2 ^ k) ^ 2 ^ m) := by ring
      _ ≤ c⁻¹ * (c * p) ^ 2 ^ k := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hc.le)

end Levels

end MFU
