/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.LinearProgramming

/-!
# The shadow linear program for codes of any dimension, and Rains' "Moreover" for `t ≤ 7`

Rains, *Quantum shadow enumerators* (quant-ph/9611001, v2), Theorem 15, verbatim:

> If a ((6m − 1 + l, K, d)) exists for K > 1, with 0 ≤ l ≤ 5, then d ≤ 2m + 1 if l < 5, and
> d ≤ 2m + 2 if l = 5. Moreover, any ((6m − 1, K, 2m + 1)) is the even subcode of a
> ((6m − 1, 1, 2m + 1)) (in particular, K = 2).

Only the count in the "Moreover" sentence is proved here, and only for `t = m ≤ 7`:
`QCode.not_distGE_of_card_eq_six_mul_sub_one` shows that no `((6t − 1, K, 2t + 1))` code with
`K ≥ 3` exists, impure and nonadditive codes included. The structural statement (the code is the
even subcode of a self-dual code) is not proved.

* `QCode.not_distGE_of_shadowLPK`: the shadow linear program for a code of any dimension `K ≥ 1`,
  with weights `QCode.shadowLPWeightK n K wB wS`. The library's `QCode.not_distGE_of_shadowLP_le`
  needs `K ≥ 2^{n−r}`; here `K` need not be a power of `2` (`K = 3` below). A code of dimension
  at least `K` contains one of dimension exactly `K` with the same distance.
* The certificates for `K = 3`, `n = 6t − 1`, `d = 2t + 1` are the family of
  `docs/research/rains_thm15_proof.md` §10 (`a = 16t/3`, `b = (76t + 30)/15`), scaled to integers.
  They are checked by `decide +kernel`, one declaration per `t` (`k3_cert_1`, …, `k3_cert_7`).
  The same family is valid for `t ≤ 25` in exact arithmetic, but the kernel check of `t ≥ 8` needs
  more than 5 GB.
-/

open Finset Module

namespace QCode

/-- The weights of the shadow linear program for a code of dimension `K`:
`w_i = ∑_j wB_j (K K_j(i) − 2ⁿ [i = j]) − K ∑_j wS_j (−1)^i K_j(i)`. -/
def shadowLPWeightK (n K : ℕ) (wB wS : ℕ → ℤ) (i : ℕ) : ℤ :=
  ∑ j ∈ range (n + 1),
    (wB j * ((K : ℤ) * krawtchouk 3 n j i - if i = j then (2 ^ n : ℤ) else 0) -
      (K : ℤ) * wS j * ((-1 : ℤ) ^ i * krawtchouk 3 n j i))

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (Q : QCode (ι → F2))

/-- The dual-primal pairing for a code of dimension `K`:
`∑_i A_i w_i = ∑_j wB_j 2ⁿ (B_j − A_j) − ∑_j wS_j 2ⁿ Sh_j`. -/
theorem sum_weightCoeff_mul_shadowLPWeightK (wB wS : ℕ → ℤ) :
    ∑ i ∈ range (Fintype.card ι + 1),
        Q.weightCoeff i * (shadowLPWeightK (Fintype.card ι) (finrank ℂ Q) wB wS i : ℝ) =
      ∑ j ∈ range (Fintype.card ι + 1),
          (wB j : ℝ) * ((2 : ℝ) ^ Fintype.card ι * (Q.dualWeightCoeff j - Q.weightCoeff j)) -
        ∑ j ∈ range (Fintype.card ι + 1),
          (wS j : ℝ) * ((2 : ℝ) ^ Fintype.card ι * Q.shadowCoeff j) := by
  set n := Fintype.card ι
  set K := finrank ℂ Q
  have hB : ∀ j ∈ range (n + 1), (2 : ℝ) ^ n * (Q.dualWeightCoeff j - Q.weightCoeff j) =
      ∑ i ∈ range (n + 1), Q.weightCoeff i *
        ((K : ℝ) * krawtchouk 3 n j i - if i = j then (2 : ℝ) ^ n else 0) := by
    intro j hj
    rw [mul_sub, Q.macWilliams j]
    simp_rw [mul_sub, sum_sub_distrib, mul_ite, mul_zero]
    rw [sum_ite_eq' _ j (fun i => Q.weightCoeff i * (2 : ℝ) ^ n), ite_eq_left hj,
      mul_comm _ ((2 : ℝ) ^ n), mul_sum]
    congr 1
    exact sum_congr rfl fun i _ => by ring
  have hS : ∀ j ∈ range (n + 1), (2 : ℝ) ^ n * Q.shadowCoeff j =
      ∑ i ∈ range (n + 1), Q.weightCoeff i * ((K : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i)) := by
    intro j _
    rw [Q.shadow_macWilliams j, mul_sum]
    exact sum_congr rfl fun i _ => by ring
  calc ∑ i ∈ range (n + 1), Q.weightCoeff i * (shadowLPWeightK n K wB wS i : ℝ)
      = ∑ i ∈ range (n + 1), ∑ j ∈ range (n + 1), Q.weightCoeff i *
          ((wB j : ℝ) * ((K : ℝ) * krawtchouk 3 n j i - if i = j then (2 : ℝ) ^ n else 0) -
            (wS j : ℝ) * ((K : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i))) := by
        refine sum_congr rfl fun i _ => ?_
        rw [shadowLPWeightK, Int.cast_sum, mul_sum]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        split_ifs <;> ring
    _ = ∑ j ∈ range (n + 1), ∑ i ∈ range (n + 1),
          ((wB j : ℝ) * (Q.weightCoeff i *
              ((K : ℝ) * krawtchouk 3 n j i - if i = j then (2 : ℝ) ^ n else 0)) -
            (wS j : ℝ) * (Q.weightCoeff i * ((K : ℝ) * ((-1 : ℝ) ^ i * krawtchouk 3 n j i)))) := by
        rw [sum_comm]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = ∑ j ∈ range (n + 1),
          ((wB j : ℝ) * ((2 : ℝ) ^ n * (Q.dualWeightCoeff j - Q.weightCoeff j)) -
            (wS j : ℝ) * ((2 : ℝ) ^ n * Q.shadowCoeff j)) := by
        refine sum_congr rfl fun j hj => ?_
        rw [sum_sub_distrib, ← mul_sum, ← mul_sum, hB j hj, hS j hj]
    _ = _ := sum_sub_distrib _ _

/-- **The shadow linear programming bound for codes of any dimension `K ≥ 1`** (Rains,
quant-ph/9611001; Gottesman, Section 7.4.4). A certificate `(wB, wS)` with `wB j ≤ 0` for
`d ≤ j ≤ n`, `wS j ≥ 0`, `w_0 > 0` and `w_i ≥ 0` for `0 < i ≤ n`, where
`w = shadowLPWeightK n K wB wS`, shows that no code of dimension at least `K` has distance `d`.
Unlike `QCode.not_distGE_of_shadowLP_le`, `K` need not be a power of `2`. -/
theorem not_distGE_of_shadowLPK {K d : ℕ} (hK1 : 1 ≤ K) (hK : K ≤ finrank ℂ Q)
    (wB wS : ℕ → ℤ)
    (hwB : ∀ j ∈ range (Fintype.card ι + 1), d ≤ j → wB j ≤ 0)
    (hwS : ∀ j ∈ range (Fintype.card ι + 1), 0 ≤ wS j)
    (h0 : 0 < shadowLPWeightK (Fintype.card ι) K wB wS 0)
    (hpos : ∀ i ∈ range (Fintype.card ι + 1), 0 < i →
      0 ≤ shadowLPWeightK (Fintype.card ι) K wB wS i) :
    ¬ DistGE (X := fun _ : ι => F2) Q d := by
  intro hd0
  obtain ⟨Q', _, hQ'⟩ := exists_hasParams_of_le hd0 hK
  have hd := hQ'.distGE
  have hKe : finrank ℂ Q' = K := hQ'.finrank_eq
  set n := Fintype.card ι
  have hQ : Q' ≠ ⊥ := by
    rintro rfl
    rw [finrank_bot] at hKe
    omega
  have hle : ∑ i ∈ range (n + 1),
      Q'.weightCoeff i * (shadowLPWeightK n K wB wS i : ℝ) ≤ 0 := by
    rw [← hKe, Q'.sum_weightCoeff_mul_shadowLPWeightK]
    have hB_le : ∑ j ∈ range (n + 1),
        (wB j : ℝ) * ((2 : ℝ) ^ n * (Q'.dualWeightCoeff j - Q'.weightCoeff j)) ≤ 0 := by
      refine sum_nonpos fun j hj => ?_
      by_cases hjd : j < d
      · rw [hd.weightCoeff_eq hjd, sub_self, mul_zero, mul_zero]
      · exact mul_nonpos_of_nonpos_of_nonneg (by exact_mod_cast hwB j hj (not_lt.1 hjd))
          (mul_nonneg (by positivity) (sub_nonneg.2 (Q'.weightCoeff_le_dualWeightCoeff j)))
    have hS_ge : 0 ≤ ∑ j ∈ range (n + 1), (wS j : ℝ) * ((2 : ℝ) ^ n * Q'.shadowCoeff j) :=
      sum_nonneg fun j hj => mul_nonneg (by exact_mod_cast hwS j hj)
        (mul_nonneg (by positivity) (Q'.shadowCoeff_nonneg j))
    linarith
  have hgt : 0 < ∑ i ∈ range (n + 1),
      Q'.weightCoeff i * (shadowLPWeightK n K wB wS i : ℝ) := by
    rw [sum_range_succ']
    have hrest : 0 ≤ ∑ k ∈ range n,
        Q'.weightCoeff (k + 1) * (shadowLPWeightK n K wB wS (k + 1) : ℝ) :=
      sum_nonneg fun k hk => by
        have := hpos (k + 1) (mem_range.2 (Nat.succ_lt_succ (mem_range.1 hk))) (Nat.succ_pos k)
        exact mul_nonneg (Q'.weightCoeff_nonneg _) (by exact_mod_cast this)
    have hzero : Q'.weightCoeff 0 * (shadowLPWeightK n K wB wS 0 : ℝ) =
        (shadowLPWeightK n K wB wS 0 : ℝ) := by
      rw [Q'.weightCoeff_zero hQ, one_mul]
    have h0' : (0 : ℝ) < shadowLPWeightK n K wB wS 0 := by exact_mod_cast h0
    linarith
  linarith

/-! ### Rains' "Moreover": no `((6t − 1, K ≥ 3, 2t + 1))` code -/

def k3BList : ℕ → List ℤ
  | 1 => [80, 18, 15, 0, 0, 0]
  | 2 => [464, 154, 110, 18, 15, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [2752, 1016, 729, 190, 140, 18, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [16720, 6490, 4690, 1450, 1054, 226, 170, 18, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0]
  | 5 => [103376, 41314, 30017, 10140, 7368, 1956, 1439, 262, 200, 18, 15, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [647360, 263704, 192360, 68600, 49945, 14910, 10906, 2534, 1884, 298, 230, 18, 15, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [4093056, 1689936, 1236444, 457368, 333744, 107304, 78404, 20944, 15424, 3184, 2389, 334,
      260, 18, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []

def k3SList : ℕ → List ℤ
  | 1 => [0, 28, 0, 0, 0, 0]
  | 2 => [64, 204, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0]
  | 3 => [512, 1296, 64, 260, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 4 => [3520, 8140, 640, 1900, 64, 316, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 5 => [23296, 51324, 4992, 13000, 768, 2616, 64, 372, 0, 28, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0]
  | 6 => [152320, 325584, 35840, 86800, 6720, 19460, 896, 3444, 64, 428, 0, 28, 0, 0, 0, 0, 0, 0, 0,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | 7 => [992256, 2077536, 248064, 573648, 52224, 137904, 8704, 27744, 1024, 4384, 64, 484, 0, 28,
      0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
  | _ => []


/-- The certificate `wB` for `K = 3`, `n = 6t − 1`, `d = 2t + 1`. -/
def k3B (t j : ℕ) : ℤ := (k3BList t).getD j 0

/-- The certificate `wS` for `K = 3`, `n = 6t − 1`, `d = 2t + 1`. -/
def k3S (t j : ℕ) : ℤ := (k3SList t).getD j 0

/-- Conditions (L1)–(L4) of the certificate for `K = 3`, `n = 6t − 1`, `d = 2t + 1`. -/
def K3Cert (t : ℕ) : Prop :=
  (∀ j ∈ range (6 * t - 1 + 1), 2 * t + 1 ≤ j → k3B t j ≤ 0) ∧
    (∀ j ∈ range (6 * t - 1 + 1), 0 ≤ k3S t j) ∧
    0 < shadowLPWeightK (6 * t - 1) 3 (k3B t) (k3S t) 0 ∧
    ∀ i ∈ range (6 * t - 1 + 1), 0 < i → 0 ≤ shadowLPWeightK (6 * t - 1) 3 (k3B t) (k3S t) i

-- One kernel check per `t`, to keep the memory of each check small.
set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_1 : K3Cert 1 := by unfold K3Cert; decide +kernel

set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_2 : K3Cert 2 := by unfold K3Cert; decide +kernel

set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_3 : K3Cert 3 := by unfold K3Cert; decide +kernel

set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_4 : K3Cert 4 := by unfold K3Cert; decide +kernel

set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_5 : K3Cert 5 := by unfold K3Cert; decide +kernel

set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_6 : K3Cert 6 := by unfold K3Cert; decide +kernel

set_option maxHeartbeats 4000000 in
-- `decide +kernel` evaluates the Krawtchouk sums of the certificate at length `6t − 1`
set_option maxRecDepth 100000 in
theorem k3_cert_7 : K3Cert 7 := by unfold K3Cert; decide +kernel






/-- The certificates satisfy (L1)–(L4) for `1 ≤ t ≤ 7`, checked by the kernel. -/
theorem k3_cert (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7) : K3Cert t := by
  interval_cases t
  · exact k3_cert_1
  · exact k3_cert_2
  · exact k3_cert_3
  · exact k3_cert_4
  · exact k3_cert_5
  · exact k3_cert_6
  · exact k3_cert_7

/-- **Rains' "Moreover", dimension part, for `t ≤ 7`**: there is no `((6t − 1, K, 2t + 1))` code
with `K ≥ 3`. -/
theorem not_distGE_of_card_eq_six_mul_sub_one (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7)
    (hn : Fintype.card ι = 6 * t - 1) (hK : 3 ≤ finrank ℂ Q) :
    ¬ DistGE (X := fun _ : ι => F2) Q (2 * t + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := k3_cert t ht ht'
  rw [← hn] at h1 h2 h3 h4
  exact Q.not_distGE_of_shadowLPK (by norm_num) hK _ _ h1 h2 h3 h4

end QCode
