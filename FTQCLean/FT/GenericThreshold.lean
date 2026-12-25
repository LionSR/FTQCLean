/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Malignant
import FTQCLean.FT.Threshold.Threshold
import FTQCLean.ForMathlib.Probability.ProfiledRecursion

/-!
# The threshold theorem from generic gadget properties

This file connects the generic level reduction of `FTQCLean.FT.ExRec.Simulation` (Gottesman's
Lemma 14.5 and Theorem 14.6, derived from the gadget properties of an arbitrary located one-block
protocol for any stabilizer code of distance at least `2 t + 1`) to the threshold theorem
(Theorem 10.4, Theorem 14.7) of `FTQCLean.FT.Threshold.Threshold`, with the threshold
`p_th = A.choose (t + 1) ^ (-1 / t)` of eq. (14.50), and to the fault-tolerant protocols of
Theorem 13.3 (`PauliFrame.FTProtocol`).

## What is proved, and what is assumed

* **One level, fully derived.** For every located protocol (`PauliFrame.LocatedProtocol`) and
  every one-block circuit `C` with a deterministic ideal outcome,
  `PauliFrame.LocatedProtocol.levelReduction` is an instance of `LevelReduction` between the noisy
  `FT(C)` and the noisy `C`, proved from ECRP, ECCP, GPP, GCP, PPP, PCP and MCP alone. Its malignant
  sets are the sets of `t + 1` locations of exRecs with at most `A` locations, which is exactly the
  per-level hypothesis of the tower theorems below (`LocatedProtocol.malignant_subset`,
  `LocatedProtocol.card_exRec_le`), and rate `p` becomes at most `A.choose (t + 1) * p ^ (t + 1)`
  (`LocatedProtocol.tvDist_out_le_thresholdRate`).
* **Concatenation, assumed level by level.** Theorem 10.4 is proved for a tower of noisy circuits
  whose every level is a `LevelReduction` of that shape (`toleratesRate_of_lt_thresholdRate`,
  `tvDist_le_thresholdRate_pow`). The Pauli-frame gadgets of `FTQCLean.FT.FrameGadgets` and
  `PauliFrame.FTProtocol` are abstract (an output frame and a fault count per branch), not circuits
  of elementary locations, and the gadgets of `FTProtocol` are one-block gadgets only. So the
  circuit `C_{k+1} = FT(C_k)` of Section 14.7.1 cannot be formed inside this model: `FT(C_k)` is
  not itself a one-block circuit, and the gadgets have no locations that a next level could
  replace. The per-level reductions of the tower are therefore hypotheses of the concatenated
  theorem; one level is what the generic construction supplies.
* **Locations.** `PauliFrame.FTProtocol` records how many faults a branch has, not where they are.
  `PauliFrame.FTProtocol.Locations` is this missing datum, an explicit hypothesis, and
  `PauliFrame.FTProtocol.toLocated` turns a protocol with locations into a located protocol for
  the gate set of all logical Clifford gates and the wait (`PauliFrame.FTProtocol.levelReduces`).
* **Non-vacuity.** `PauliFrame.idealProtocol` is a located protocol for every stabilizer space of
  distance at least `2 t + 1` and every family of frame actions (ideal operations followed by Pauli
  errors at located qubits, and a repeated measurement), for which every circuit is deterministic;
  `PauliFrame.idealProtocol_tvDist_out_le` is the resulting one-level threshold statement.

## Main statements

* `thresholdRate`, `lt_thresholdRate_iff`, `le_thresholdRate_iff`: the threshold
  `p_th = c ^ (-1 / t)` and `p < p_th ↔ c * p ^ t < 1` (eq. (14.50)).
* `mul_pow_sum_eq_thresholdRate`: `p * (c * p ^ t) ^ G l = p_th * (p / p_th) ^ ((t + 1) ^ l)`
  (eq. (14.57) for every `t`).
* `tvDist_le_thresholdRate_pow` (**Theorem 14.7**): the level `l` of a tower is within
  `T * p_th * (p / p_th) ^ ((t + 1) ^ l)` of the ideal outcome.
* `tvDist_le_of_pow_ge`, `exists_level_tvDist_le_and_card_le`: the number of levels reaching
  accuracy `ε` and the polylogarithmic overhead (Trivedi, NAT3045 (2026), Part 3, §1.3, in
  corrected form), at the explicit level `⌈log_{t+1} x⌉` (`tvDist_le_at_natCeil_logb`,
  `card_le_at_natCeil_logb`).
* `toleratesRate_of_lt_thresholdRate` (**Theorem 10.4**): a tower whose levels are level
  reductions with malignant sets of `t + 1` locations in exRecs of at most `A` locations tolerates
  every `p < A.choose (t + 1) ^ (-1 / t)`.
* `PauliFrame.LocatedProtocol.tvDist_out_le_thresholdRate`: one level of the generic
  construction in the same form.
* `PauliFrame.LocatedProtocol.malStatDist_out_le`: one level with the exact enumerators of minimal
  malignant sets (Theorems 14.6 and 14.7, from `FTQCLean.FT.ExRec.Malignant`).
* `PauliFrame.LocatedProtocol.card_sites_le`: the circuit size overhead of `FT(C)` is at most the
  size `A` of the largest exRec (Definition 10.6).
* `PauliFrame.FTProtocol.levelReduces`: Theorem 14.6 for a fault-tolerant protocol of
  Theorem 13.3 with locations, for circuits of logical Clifford gates and waits.
* `PauliFrame.idealProtocol_tvDist_out_le`: the one-level statement for an explicit located
  protocol on every stabilizer code.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Definition 10.5, Theorem 13.3, Section 14.6.2 (eqs. (14.49),
(14.50)), Section 14.7 (Definition 14.9, eqs. (14.55)–(14.59), Theorem 14.7, Definition 14.10).
-/

open Finset

/-! ### The threshold and the tower theorem -/

section Tower

/-- **The threshold** `p_th = c ^ (-1 / t)` of a family of level reductions `q ↦ c * q ^ (t + 1)`
(Gottesman, eq. (14.50) with `c = A.choose (t + 1)`; for `t = 1` it is `1 / c`). -/
noncomputable def thresholdRate (c : ℝ) (t : ℕ) : ℝ :=
  c ^ (-(1 : ℝ) / t)

variable {c : ℝ} {t : ℕ}

theorem thresholdRate_pos (hc : 0 < c) : 0 < thresholdRate c t :=
  Real.rpow_pos_of_pos hc _

theorem thresholdRate_pow (hc : 0 < c) (ht : t ≠ 0) : thresholdRate c t ^ t = c⁻¹ := by
  rw [thresholdRate, ← Real.rpow_natCast, ← Real.rpow_mul hc.le,
    div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr ht), Real.rpow_neg_one]

/-- Below the threshold: `p < p_th` exactly when `c * p ^ t < 1`. -/
theorem lt_thresholdRate_iff (hc : 0 < c) (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    p < thresholdRate c t ↔ c * p ^ t < 1 :=
  (mul_pow_lt_one_iff_lt_rpow hc hp ht).symm

/-- At most the threshold: `p ≤ p_th` exactly when `c * p ^ t ≤ 1`. -/
theorem le_thresholdRate_iff (hc : 0 < c) (ht : t ≠ 0) {p : ℝ} (hp : 0 ≤ p) :
    p ≤ thresholdRate c t ↔ c * p ^ t ≤ 1 := by
  have hy := thresholdRate_pos (t := t) hc
  rw [← pow_le_pow_iff_left₀ hp hy.le ht, thresholdRate_pow hc ht, inv_eq_one_div,
    le_div_iff₀' hc]

/-- The normalized rate in terms of the threshold: `c * p ^ t = (p / p_th) ^ t`. -/
theorem mul_pow_eq_div_thresholdRate_pow (hc : 0 < c) (ht : t ≠ 0) (p : ℝ) :
    c * p ^ t = (p / thresholdRate c t) ^ t := by
  rw [div_pow, thresholdRate_pow hc ht, div_inv_eq_mul, mul_comm]

/-- **The doubly exponential closed form** (Gottesman, eq. (14.57), for every `t`): the iterated
rate `p * (c * p ^ t) ^ G l`, `G l = ∑ j < l, (t + 1) ^ j`, is
`p_th * (p / p_th) ^ ((t + 1) ^ l)`. -/
theorem mul_pow_sum_eq_thresholdRate (hc : 0 < c) (ht : t ≠ 0) (p : ℝ) (l : ℕ) :
    p * (c * p ^ t) ^ ∑ j ∈ range l, (t + 1) ^ j =
      thresholdRate c t * (p / thresholdRate c t) ^ ((t + 1) ^ l) := by
  have hq := (thresholdRate_pos (t := t) hc).ne'
  have hpq : thresholdRate c t * (p / thresholdRate c t) = p := by field_simp
  rw [mul_pow_eq_div_thresholdRate_pow hc ht, ← pow_mul, ← mul_sum_range_pow_add_one t l,
    pow_succ, mul_comm (_ ^ _) (p / thresholdRate c t), ← mul_assoc, hpq]

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **Theorem 14.7** (Gottesman, p. 273, with eqs. (14.57) and (14.59), for every `t ≥ 1`). If
every level of a tower reduces the rate `q ≤ p` to `c * q ^ (t + 1)` and `p` is at most the
threshold `p_th = c ^ (-1 / t)`, the outcome distribution of the level `l` under noise of rate `p`
is within `T * p_th * (p / p_th) ^ ((t + 1) ^ l)` of the ideal one, where `T` is the number of
locations of the original circuit. -/
theorem tvDist_le_thresholdRate_pow [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hc : 0 < c) (ht : t ≠ 0) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    (l : ℕ) (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤
      Fintype.card (Loc 0) * (thresholdRate c t * (p / thresholdRate c t) ^ ((t + 1) ^ l)) := by
  have h := totalVariationDistance_out_ideal_le_of_levelReduces N hc.le hp0
    ((le_thresholdRate_iff hc ht hp0).mp hp) hred l ν hν
  rwa [mul_pow_sum_eq_thresholdRate hc ht] at h

/-- **The number of levels** (Trivedi, NAT3045 (2026), Part 3, §1.3, in corrected form): below
the threshold, `0 < p < p_th = c ^ (-1 / t)`, the accuracy `ε > 0` is reached at every level `l`
with `(t + 1) ^ l ≥ log (T p_th / ε) / log (p_th / p)`, `T` the number of locations of the
original circuit.

**Local fix (Trivedi, Part 3, §1.3, number of levels):** the notes write
`(t + 1) ^ L ≥ log T / log (p / p_th)`, without `ε` and with a denominator that is negative below
the threshold; documented in `docs/paper-gaps/trivedi_concatenation_levels.tex`. -/
theorem tvDist_le_of_pow_ge [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hc : 0 < c) (ht : t ≠ 0) {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {ε : ℝ} (hε : 0 < ε) {l : ℕ}
    (hl : Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
      Real.log (thresholdRate c t / p) ≤ ((t + 1) ^ l : ℕ))
    (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ ε := by
  refine (tvDist_le_thresholdRate_pow N hc ht hp.le hpp.le hred l ν hν).trans ?_
  set pth := thresholdRate c t with hpth_def
  have hpth : 0 < pth := thresholdRate_pos hc
  rcases Nat.eq_zero_or_pos (Fintype.card (Loc 0)) with hT | hT
  · simp [hT, hε.le]
  have hT' : (0 : ℝ) < Fintype.card (Loc 0) := Nat.cast_pos.mpr hT
  have hx0 : 0 < p / pth := div_pos hp hpth
  have hx1 : p / pth < 1 := (div_lt_one hpth).mpr hpp
  have hδ : 0 < ε / (Fintype.card (Loc 0) * pth) := div_pos hε (mul_pos hT' hpth)
  have hlog : Real.log (ε / (Fintype.card (Loc 0) * pth)) / Real.log (p / pth) =
      Real.log (Fintype.card (Loc 0) * pth / ε) / Real.log (pth / p) := by
    rw [← neg_div_neg_eq, ← Real.log_inv, ← Real.log_inv, inv_div, inv_div]
  have hpow : (p / pth) ^ ((t + 1) ^ l) ≤ ε / (Fintype.card (Loc 0) * pth) :=
    pow_le_of_log_div_log_le hx0 hx1 hδ (by rw [hlog]; exact hl)
  calc (Fintype.card (Loc 0) : ℝ) * (pth * (p / pth) ^ ((t + 1) ^ l))
      ≤ Fintype.card (Loc 0) * (pth * (ε / (Fintype.card (Loc 0) * pth))) := by gcongr
    _ = ε := by field_simp

/-- **The level `⌈log_{t+1} x⌉` is accurate** (Gottesman, Theorem 14.7, eq. (14.58)): if every
level of a tower reduces the rate `q ≤ p` to `c q ^ (t + 1)`, `t ≥ 1`, `0 < p < p_th`, and
`x ≥ 1` is at least `log (T p_th / ε) / log (p_th / p)` (`T` the number of original locations),
then the level `⌈log_{t+1} x⌉` is within `ε` of the ideal outcome distribution under every noise
of rate `p`. -/
theorem tvDist_le_at_natCeil_logb [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hc : 0 < c) (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx1 : 1 ≤ x)
    (hx : Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
      Real.log (thresholdRate c t / p) ≤ x)
    (ν : AdvNoise (N ⌈Real.logb (t + 1) x⌉₊) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ ε := by
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  refine tvDist_le_of_pow_ge N hc (by omega) hp hpp hred hε ?_ ν hν
  refine hx.trans ((FTQCLean.le_pow_natCeil_logb hb hx1).trans_eq ?_)
  push_cast
  ring

/-- **The size at the level `⌈log_b x⌉`** (Gottesman, eq. (14.60)): a family of finite types
growing by a factor at most `G ≥ 1` per level has, at the level `⌈log_b x⌉` (`b > 1`, `x ≥ 1`),
at most `G x ^ (log_b G)` times the elements of the level `0`. -/
theorem card_le_at_natCeil_logb {S : ℕ → Type*} [∀ k, Fintype (S k)] {G : ℕ} (hG1 : 1 ≤ G)
    (hG : ∀ k, Fintype.card (S (k + 1)) ≤ G * Fintype.card (S k)) {b x : ℝ} (hb : 1 < b)
    (hx1 : 1 ≤ x) :
    (Fintype.card (S ⌈Real.logb b x⌉₊) : ℝ) ≤ G * x ^ Real.logb b G * Fintype.card (S 0) := by
  have h1 : (Fintype.card (S ⌈Real.logb b x⌉₊) : ℝ) ≤ (G : ℝ) ^ ⌈Real.logb b x⌉₊ *
      Fintype.card (S 0) := by
    exact_mod_cast card_loc_le_pow_mul hG _
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_natCeil_logb_le hb (by exact_mod_cast hG1) hx1) (Nat.cast_nonneg _))

/-- **Accuracy `ε` with polylogarithmic overhead** (Trivedi, NAT3045 (2026), Part 3, §1.3, in
corrected form). Let every level of a tower reduce the rate `q ≤ p` to `c q ^ (t + 1)`, with
`t ≥ 1` and `0 < p < p_th = c ^ (-1 / t)`, and multiply the number of locations by at most
`B ≥ 1`. Then for every `ε > 0` some level is within `ε` of the ideal outcome distribution under
every noise of rate `p`, and has at most `B x ^ (log_{t+1} B)` times the `T` locations of the
original circuit, where `x = max 1 (log (T p_th / ε) / log (p_th / p))`.

**Local fix (Trivedi, Part 3, §1.3, overhead):** the notes state the overhead as the ratio of
logarithms itself; after `L` levels a code of length `n` has `n ^ L = ((t + 1) ^ L) ^ log_{t+1} n`
qubits per logical qubit, so the overhead is that power of the ratio; documented in
`docs/paper-gaps/trivedi_concatenation_levels.tex`. -/
theorem exists_level_tvDist_le_and_card_le [∀ k, Fintype (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (hc : 0 < c) (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p)
    (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {B : ℕ} (hB1 : 1 ≤ B) (hB : ∀ k, Fintype.card (Loc (k + 1)) ≤ B * Fintype.card (Loc k))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ, (∀ ν : AdvNoise (N l) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (N 0).ideal ≤ ε) ∧
      (Fintype.card (Loc l) : ℝ) ≤ B *
        max 1 (Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
          Real.log (thresholdRate c t / p)) ^ Real.logb (t + 1) B * Fintype.card (Loc 0) := by
  obtain ⟨x, hx⟩ : ∃ x : ℝ, x = max 1 (Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
      Real.log (thresholdRate c t / p)) := ⟨_, rfl⟩
  rw [← hx]
  have hx1 : 1 ≤ x := hx ▸ le_max_left _ _
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  exact ⟨⌈Real.logb (t + 1) x⌉₊, fun ν hν => tvDist_le_at_natCeil_logb N hc ht hp hpp hred hε hx1
    (hx ▸ le_max_right _ _) ν hν, card_le_at_natCeil_logb hB1 hB hb hx1⟩

/-- **Theorem 10.4** (Gottesman, p. 173) for towers of exRec level reductions. Let every level of
a tower be a level reduction whose malignant sets are sets of `t + 1` locations of extended
rectangles of at most `A` locations, `t ≥ 1` and `A ≥ t + 1`. Then the tower tolerates every
physical rate below the threshold `p_th = A.choose (t + 1) ^ (-1 / t)` (eq. (14.50)): for every
`ε > 0`, all high enough levels are `ε`-close to the ideal outcome distribution under every
adversarial local stochastic noise of rate `p`. -/
theorem toleratesRate_of_lt_thresholdRate [∀ k, Finite (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {A : ℕ}
    (ht : t ≠ 0) (hAt : t + 1 ≤ A) (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA : ∀ k L, #(E k L) ≤ A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate (A.choose (t + 1)) t) : ToleratesRate I N p := by
  have hc : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  exact toleratesRate_of_choose N R E hE hA hp0 ((lt_thresholdRate_iff hc ht hp0).mp hp)

/-- The accuracy of the level `l` of a tower of exRec level reductions below the threshold
(Gottesman, Theorem 14.7, with `c = A.choose (t + 1)`, eq. (14.49)). -/
theorem tvDist_le_thresholdRate_pow_of_exRecs [Fintype (Loc 0)] [∀ k, Finite (Loc k)]
    (N : ∀ k, NoisyCircuit (Loc k) Out) (R : ∀ k, LevelReduction (N (k + 1)) (N k)) {A : ℕ}
    (ht : t ≠ 0) (hAt : t + 1 ≤ A) (E : ∀ k, Loc k → Finset (Loc (k + 1)))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA : ∀ k L, #(E k L) ≤ A)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate (A.choose (t + 1)) t) (l : ℕ)
    (ν : AdvNoise (N l) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ Fintype.card (Loc 0) *
      (thresholdRate (A.choose (t + 1)) t * (p / thresholdRate (A.choose (t + 1)) t) ^
        ((t + 1) ^ l)) := by
  have hc : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  exact tvDist_le_thresholdRate_pow N hc ht hp0 hp
    (fun k q hq _ => (R k).levelReduces_choose (E k) (hE k) (hA k) hq) l ν hν

end Tower

namespace PauliFrame

/-! ### One level of the generic construction in threshold form -/

namespace LocatedProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {Gt Le Lp Lm : Type} {Lg : Gt → Type} (P : LocatedProtocol ι V t Gt Le Lp Lm Lg)
  {n : ℕ} (c : Fin n → Gt) [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]

/-- The malignant sets of the generic level reduction are the sets of `t + 1` locations of the
untruncated exRecs: the per-level hypothesis `hE` of the tower theorems. -/
theorem malignant_subset (hdet : P.IsDeterministic c) (j : Fin (n + 2)) :
    (P.levelReduction c hdet).malignant j ⊆
      (StripExRec.exRec (Lg := fun i => Lg (c i)) j false).powersetCard (t + 1) :=
  subset_rfl

omit [Fintype ι] in
/-- The exRecs of the generic level reduction have at most `A` locations: the per-level hypothesis
`hA` of the tower theorems. -/
theorem card_exRec_le {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg A) (j : Fin (n + 2)) :
    (StripExRec.exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := fun i => Lg (c i)) j false).card
      ≤ A :=
  card_exRec_le_of_exRecSizeLE c hA j false

/-- **One level of fault tolerance in threshold form** (Gottesman, eqs. (14.49), (14.50)): with
`c = A.choose (t + 1)` and `p_th = c ^ (-1 / t)`, the outcome of `FT(C)` under noise of rate `p`
is within `(n + 2) * p_th * (p / p_th) ^ (t + 1)` of ideal: below the threshold one level of
fault tolerance improves on the `(n + 2) * p` of the bare circuit. -/
theorem tvDist_out_le_thresholdRate (hdet : P.IsDeterministic c) [DecidableEq Le]
    [DecidableEq Lp] [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] {I : Type*} [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg A) (ht : t ≠ 0) (hAt : t + 1 ≤ A) {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (P.ftCircuit c hdet) I) (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) * (thresholdRate (A.choose (t + 1)) t *
      (p / thresholdRate (A.choose (t + 1)) t) ^ (t + 1)) := by
  have hc : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  have h := P.totalVariationDistance_out_le c hdet hA hp ν hν
  have hform := mul_pow_sum_eq_thresholdRate hc ht p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rwa [show (A.choose (t + 1) : ℝ) * p ^ (t + 1) = p * ((A.choose (t + 1) : ℝ) * p ^ t) by ring,
    hform] at h

omit [Fintype ι] in
/-- **The circuit size overhead of `FT(C)`** (Definition 10.6): if every exRec has at most `A`
locations, `FT(C)` has at most `A` times as many locations as `C`, which has `n + 2`. -/
theorem card_sites_le {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg A) :
    Fintype.card (Sites Le Lp Lm Lg c) ≤ (n + 2) * A := by
  classical
  obtain ⟨hp, hg, hm⟩ := hA
  simp only [Sites, StripExRec.Site, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Fintype.card_sigma]
  have hsum : ∑ i : Fin n, (Fintype.card (Lg (c i)) + Fintype.card Le) ≤ ∑ _i : Fin n, A :=
    Finset.sum_le_sum fun i _ => by have := hg (c i); omega
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul, smul_eq_mul] at hsum
  have e1 : (n + 1) * Fintype.card Le = n * Fintype.card Le + Fintype.card Le := by ring
  have e2 : (n + 2) * A = n * A + 2 * A := by ring
  omega

omit [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)] in
/-- A circuit of gates acting trivially on logical frames (waits) is deterministic as soon as the
measured operator commutes with the target stabilizer space. -/
theorem isDeterministic_of_act_eq_id (hc : ∀ i, P.act (c i) = AddMonoidHom.id _)
    (hP : ∀ τ ∈ P.prepTarget, Symp.form τ P.measOp = 0) : P.IsDeterministic c := by
  have hcomp : ∀ k, P.compAct c k = AddMonoidHom.id _ := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      by_cases h : k < n
      · ext v
        rw [compAct_succ P c h, ih, hc]
        rfl
      · rw [compAct, dite_eq_right h, ih]
  intro τ hτ
  rw [hcomp]
  exact hP τ hτ

end LocatedProtocol

namespace LocatedProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {Gt Le Lp Lm : Type} {Lg : Gt → Type} (P : LocatedProtocol ι V t Gt Le Lp Lm Lg)
  {n : ℕ} (c : Fin n → Gt) [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]

/-- **One level of fault tolerance with exact enumerators** (Gottesman, Theorems 14.6 and 14.7):
if at the rate `p₀` the enumerator of the minimal malignant sets of every exRec of `FT(C)` is at
most `θ * p₀`, then under noise of rate `q ≤ p₀` the outcome of `FT(C)` is within
`(n + 2) * θ / p₀ ^ t * q ^ (t + 1)` of ideal. -/
theorem malStatDist_out_le (hdet : P.IsDeterministic c) [DecidableEq Le] [DecidableEq Lp]
    [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] {I : Type*} [Fintype I] {p₀ θ : ℝ}
    (hp₀ : 0 < p₀) (hθ : ∀ j, ∑ M ∈ P.minMal c j, p₀ ^ M.card ≤ θ * p₀) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ p₀) (ν : AdvNoise (P.ftCircuit c hdet) I) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) * (θ / p₀ ^ t * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := P.malLevelReduces_of_enumerator_le c hdet I hp₀ hθ hq0 hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  simpa [logCircuit] using h

end LocatedProtocol

/-! ### The fault-tolerant protocols of Theorem 13.3 -/

section FTProtocol

variable {ι lam : Type} [Fintype ι] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  {L : S.LogicalFrame lam} {t : ℕ}

/-- **The locations of the faults of a fault-tolerant protocol**: for every gadget of
`PauliFrame.FTProtocol` (EC, preparation, storage, Clifford gates, measurement) a finite type of
locations and, for every branch, its faulty locations, at least as many as its faults.
`FTProtocol` counts faults but does not say where they sit; this is the datum that the fault
paths of Chapter 14 need, and it is an explicit hypothesis of `FTProtocol.levelReduces`. -/
structure FTProtocol.Locations (Pr : FTProtocol S L t) (Le Lp Lg Lm : Type) where
  /-- The locations of the EC gadget. -/
  ec : Located Pr.ec.faults Le
  /-- The locations of the preparation gadget. -/
  prep : Located Pr.prep.faults Lp
  /-- The locations of the storage gadget. -/
  storage : Located Pr.storage.faults Lg
  /-- The locations of the Clifford gadgets. -/
  clifford : ∀ C, Located (Pr.clifford C).faults Lg
  /-- The locations of the measurement gadget. -/
  meas : Located Pr.meas.faults Lm

/-- The gate labels of a fault-tolerant protocol: the wait (`none`) and every logical Clifford
gate. -/
abbrev FTProtocol.GateLabel (lam : Type) [Fintype lam] [DecidableEq lam] : Type :=
  Option (Clifford lam)

/-- The branch type of the gadget of a gate label. -/
def FTProtocol.gateBranch (Pr : FTProtocol S L t) : FTProtocol.GateLabel lam → Type
  | none => Pr.Φs
  | some _ => Pr.Φc

/-- The gadget of a gate label. -/
def FTProtocol.gateOf (Pr : FTProtocol S L t) :
    (g : FTProtocol.GateLabel lam) → GateGadget ι (Pr.gateBranch g)
  | none => Pr.storage
  | some C => Pr.clifford C

/-- The logical action of a gate label. -/
noncomputable def FTProtocol.actOf (L : S.LogicalFrame lam) :
    FTProtocol.GateLabel lam → (Symp ι F2 →+ Symp ι F2)
  | none => AddMonoidHom.id _
  | some C => cliffordAction L C

theorem FTProtocol.isFrameAction_actOf (L : S.LogicalFrame lam) (g : FTProtocol.GateLabel lam) :
    IsFrameAction S.hat (FTProtocol.actOf L g) := by
  cases g with
  | none => exact ⟨fun _ h => h, fun _ h => h⟩
  | some C => exact isFrameAction_cliffordAction L C

theorem FTProtocol.gateOf_isFTGate (Pr : FTProtocol S L t) (g : FTProtocol.GateLabel lam) :
    (Pr.gateOf g).IsFTGate S.hat t (FTProtocol.actOf L g) := by
  cases g with
  | none => exact Pr.storage_ft
  | some C => exact Pr.clifford_ft C

/-- The locations of the gadget of a gate label. -/
def FTProtocol.Locations.gateLoc {Pr : FTProtocol S L t} {Le Lp Lg Lm : Type}
    (Lo : Pr.Locations Le Lp Lg Lm) :
    (g : FTProtocol.GateLabel lam) → Located (Pr.gateOf g).faults Lg
  | none => Lo.storage
  | some C => Lo.clifford C

/-- **A fault-tolerant protocol with locations is a located protocol** for the gate set of all
logical Clifford gates and the wait: EC, preparation and measurement as in the protocol, storage
for the wait, the Clifford gadgets of Theorem 13.2 for the Clifford gates. -/
noncomputable def FTProtocol.toLocated (Pr : FTProtocol S L t) (hd : S.DistGE (2 * t + 1))
    {Le Lp Lg Lm : Type} (Lo : Pr.Locations Le Lp Lg Lm) :
    LocatedProtocol ι S.hat t (FTProtocol.GateLabel lam) Le Lp Lm (fun _ => Lg) where
  iso := S.hat_le_dual
  dist := StabCode.distGE_iff_frame.1 hd
  Φe := Pr.Φe
  ec := Pr.ec
  ec_ftec := Pr.ec_ftec
  ecLoc := Lo.ec
  Φp := Pr.Φp
  prep := Pr.prep
  prepTarget := Pr.prepTarget
  hat_le_prepTarget := Pr.hat_le_prepTarget
  prepTarget_le_dual := Pr.prepTarget_le_dual
  prep_ppp := Pr.prep_ppp
  prep_pcp := Pr.prep_pcp
  prepLoc := Lo.prep
  Φg := Pr.gateBranch
  gate := Pr.gateOf
  act := FTProtocol.actOf L
  act_frame := FTProtocol.isFrameAction_actOf L
  gate_ft := Pr.gateOf_isFTGate
  gateLoc := Lo.gateLoc
  R := Symp.dual S.hat
  Φm := Pr.Φm
  measOp := Pr.measOp
  measOp_mem := Pr.measOp_mem
  base := Subtype.val
  meas := Pr.meas
  meas_mcp := Pr.meas_mcp
  measLoc := Lo.meas

/-- **Theorem 14.6 for the fault-tolerant protocols of Theorem 13.3.** Let `Pr` be a
fault-tolerant protocol for a stabilizer code of distance at least `2 t + 1`, with the locations of
the faults of its gadgets, and let `C` be a one-block circuit of logical Clifford gates and waits
with a deterministic ideal outcome. If every exRec of the protocol has at most `A` locations, noise
of rate at most `q` on `FT(C)` is simulated by noise of rate at most
`A.choose (t + 1) * q ^ (t + 1)` on `C`. -/
theorem FTProtocol.levelReduces (Pr : FTProtocol S L t) (hd : S.DistGE (2 * t + 1))
    {Le Lp Lg Lm : Type} [Fintype Le] [Fintype Lp] [Fintype Lg] [Fintype Lm]
    [DecidableEq Le] [DecidableEq Lp] [DecidableEq Lg] [DecidableEq Lm]
    (Lo : Pr.Locations Le Lp Lg Lm) {n : ℕ} (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : (Pr.toLocated hd Lo).IsDeterministic c) (I : Type*) [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm (fun _ : FTProtocol.GateLabel lam => Lg) A) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Pr.toLocated hd Lo).ftCircuit c hdet) ((Pr.toLocated hd Lo).logCircuit c) q
      (A.choose (t + 1) * q ^ (t + 1)) :=
  (Pr.toLocated hd Lo).levelReduces c hdet I hA hq

end FTProtocol

/-! ### A located protocol for every stabilizer code -/

section Ideal

variable {ι : Type} [Fintype ι] (V : Submodule F2 (Symp ι F2)) (t : ℕ)

/-- The EC gadget of `idealProtocol`: the ideal decoder followed by a Pauli error, whose faults sit
on the qubits it acts on. -/
noncomputable def idealEC : ECGadget ι (Symp ι F2) where
  out e φ := vDec V e + φ
  faults φ := Symp.weight φ

/-- The gate gadget of `idealProtocol` for the frame action `w`: the ideal decoder and the ideal
gate, followed by a Pauli error. -/
noncomputable def idealGate (w : Symp ι F2 →+ Symp ι F2) : GateGadget ι (Symp ι F2) where
  out e φ := w (vDec V e) + φ
  faults φ := Symp.weight φ

/-- The measurement gadget of `idealProtocol` for the logical Pauli `P`: the ideal measurement of
the decoded state repeated `2 t + 1` times with independent flips `φ`, and a majority vote. -/
noncomputable def idealMeas (P : Symp ι F2) : MeasGadget ι Unit (Fin (2 * t + 1) → F2) F2 where
  outcome _ e φ := Symp.form (vDec V e) P + if t < hammingNorm φ then 1 else 0
  faults φ := hammingNorm φ

/-- Pauli errors are located on the qubits they act on. -/
def sympLocated : Located (fun φ : Symp ι F2 => Symp.weight φ) ι where
  supp φ := Symp.support φ
  faults_le _ := le_rfl

/-- Flips of repeated measurements are located on the repetitions they affect. -/
def flipLocated : Located (fun φ : Fin (2 * t + 1) → F2 => hammingNorm φ) (Fin (2 * t + 1)) where
  supp φ := univ.filter fun i => φ i ≠ 0
  faults_le _ := le_rfl

variable {V t}

theorem idealEC_isFTEC (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) :
    (idealEC V).IsFTEC V t := by
  refine ⟨fun e φ _ => ⟨φ, le_rfl, ?_⟩, fun r e l φ hl h hrs => ⟨φ, ?_, ?_⟩⟩
  · change vDec V e + φ + φ ∈ Symp.dual V
    rw [add_assoc, f2_add_self, add_zero]
    exact vDec_mem_dual V e
  · change r + Symp.weight φ ≤ t at hrs
    omega
  · change r + Symp.weight φ ≤ t at hrs
    have := idealDec_add_mem hV (span_range_subtype_val V) hd
      (isSympDecoder_minWeightSympDecoder _ t) (by omega) hl h
    change vDec V e + φ + φ + l ∈ V
    rw [add_assoc (vDec V e), f2_add_self, add_zero]
    exact this

theorem idealGate_isFTGate (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {w : Symp ι F2 →+ Symp ι F2} (hw : IsFrameAction V w) : (idealGate V w).IsFTGate V t w := by
  refine ⟨fun r e φ _ _ => ⟨φ, Nat.le_add_left _ _, ?_⟩, fun r e l φ hl h hrs => ⟨φ, ?_, ?_⟩⟩
  · change w (vDec V e) + φ + φ ∈ Symp.dual V
    rw [add_assoc, f2_add_self, add_zero]
    exact hw.map_dual _ (vDec_mem_dual V e)
  · change r + Symp.weight φ ≤ t at hrs
    omega
  · change r + Symp.weight φ ≤ t at hrs
    have := idealDec_add_mem hV (span_range_subtype_val V) hd
      (isSympDecoder_minWeightSympDecoder _ t) (by omega) hl h
    change w (vDec V e) + φ + φ + w l ∈ V
    rw [add_assoc (w (vDec V e)), f2_add_self, add_zero, ← map_add]
    exact hw.map_mem _ this

theorem idealMeas_isMCP (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) {P : Symp ι F2}
    (hP : P ∈ Symp.dual V) :
    (idealMeas V t P).IsMCP V t fun _ l => Symp.form ((0 : Symp ι F2) + l) P := by
  intro ρ r e l φ hl h hrs
  change r + hammingNorm φ ≤ t at hrs
  have hdec := idealDec_add_mem hV (span_range_subtype_val V) hd
    (isSympDecoder_minWeightSympDecoder _ t) (by omega) hl h
  change Symp.form (vDec V e) P + (if t < hammingNorm φ then 1 else 0) = Symp.form (0 + l) P
  rw [ite_eq_right (by omega), add_zero, zero_add]
  exact form_eq_of_add_mem hP hdec

/-- **A located protocol for every stabilizer code** of distance at least `2 t + 1` and every
gate set with frame actions `act`: ideal operations followed by Pauli errors located on the qubits
they act on (EC, preparation of the code state, gates), and a measurement of the logical Pauli
`P` repeated `2 t + 1` times with a majority vote. It shows that the hypotheses of the generic
level reduction can be met, for every code. Its gadgets are idealized: they are not circuits of
elementary locations. -/
noncomputable def idealProtocol (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1)) {Gt : Type}
    (act : Gt → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) :
    LocatedProtocol ι V t Gt ι ι (Fin (2 * t + 1)) (fun _ => ι) where
  iso := hV
  dist := hd
  Φe := Symp ι F2
  ec := idealEC V
  ec_ftec := idealEC_isFTEC hV hd
  ecLoc := sympLocated
  Φp := Symp ι F2
  prep := PrepGadget.idealWithError ι
  prepTarget := V
  hat_le_prepTarget := le_rfl
  prepTarget_le_dual := hV
  prep_ppp := PrepGadget.idealWithError_isPPP t
  prep_pcp := PrepGadget.idealWithError_isPCP V t
  prepLoc := sympLocated
  Φg _ := Symp ι F2
  gate g := idealGate V (act g)
  act := act
  act_frame := hact
  gate_ft g := idealGate_isFTGate hV hd (hact g)
  gateLoc _ := sympLocated
  R := Unit
  Φm := Fin (2 * t + 1) → F2
  measOp := P
  measOp_mem := hP
  base _ := 0
  meas := idealMeas V t P
  meas_mcp := idealMeas_isMCP hV hd hP
  measLoc := flipLocated t

theorem idealProtocol_isDeterministic (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Gt : Type} (act : Gt → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) {n : ℕ} (c : Fin n → Gt) :
    (idealProtocol hV hd act hact hP).IsDeterministic c :=
  LocatedProtocol.isDeterministic_of_prepTarget_eq _ c rfl

theorem exRecSizeLE_idealProtocol (t : ℕ) {Gt : Type} :
    ExRecSizeLE ι ι (Fin (2 * t + 1)) (fun _ : Gt => ι)
      (max (3 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))) := by
  refine ⟨le_max_of_le_left (by omega), fun _ => le_max_of_le_left (by dsimp only; omega), ?_⟩
  rw [Fintype.card_fin]
  exact le_max_right _ _

/-- **One level of fault tolerance for every stabilizer code**, the generic construction applied
to `idealProtocol`: for every stabilizer space of distance at least `2 t + 1`, every gate set with
frame actions, every measured logical Pauli and every one-block circuit `C`, the outcome of `FT(C)`
under adversarial local stochastic noise of rate `q` is within
`(n + 2) * A.choose (t + 1) * q ^ (t + 1)` of the ideal one, with `A = max (3 |ι|) (|ι| + 2t + 1)`
the size of the largest exRec. -/
theorem idealProtocol_tvDist_out_le (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    {Gt : Type} (act : Gt → (Symp ι F2 →+ Symp ι F2)) (hact : ∀ g, IsFrameAction V (act g))
    {P : Symp ι F2} (hP : P ∈ Symp.dual V) {n : ℕ} (c : Fin n → Gt) [DecidableEq ι] {I : Type*}
    [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((idealProtocol hV hd act hact hP).ftCircuit c
      (idealProtocol_isDeterministic hV hd act hact hP c)) I)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) *
      ((max (3 * Fintype.card ι) (Fintype.card ι + (2 * t + 1))).choose (t + 1) *
        q ^ (t + 1)) := by
  have h := (idealProtocol hV hd act hact hP).totalVariationDistance_out_le c
    (idealProtocol_isDeterministic hV hd act hact hP c) (exRecSizeLE_idealProtocol t) hq ν hν
  -- the two `DecidableEq` instances on the locations differ by a beta reduction
  convert h using 4

end Ideal

end PauliFrame
