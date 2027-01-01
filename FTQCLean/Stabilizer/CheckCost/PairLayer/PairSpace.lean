/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.PairLayer.LayerPacking
import FTQCLean.Stabilizer.CheckCost.Priority.Grid

/-!
# Check space for partial correction of pairs

New two-sided estimates uniform in the requested pair count.
The upper bound places the protected pairs inside one region,
which may be chosen by the user. The lower bound allows arbitrary
graphs of protected pairs, nonuniform degrees and degeneracy.
-/

open Finset

namespace StabCode

variable {n s k b : ℕ}

private theorem priority_capacity (hn : 8192 ≤ n) (hb : b ≤ n.choose 2)
    (hs : 6 ≤ s) (hk : 8 ≤ k) (hu : n ≤ 2 ^ s)
    (hc : 2 ^ k + 6 ≤ n → 2 * b + 2 ^ k ≤ (2 ^ k) ^ 2) :
    ∃ (S : StabCode (Fin n)) (X : Finset (Fin n)),
      S.rank ≤ 2 + max (2 * k + 6) s + n % 2 ∧ b ≤ (#X).choose 2 ∧ S.Prioritizes X 2 := by
  have hl : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  by_cases ha : 2 ^ k + 6 ≤ n
  · obtain ⟨S, X, hr, hx, ht⟩ := priority_power hk hs ha hu
    have := circleDegree_bounds k
    refine ⟨S, X, by omega, ?_, ht⟩
    rw [hx, Nat.choose_two_right, Nat.mul_sub, mul_one]
    have he := hc ha
    rw [sq] at he
    omega
  have hw : Nat.clog 2 n ≤ k + 1 := by
    rw [Nat.clog_le_iff_le_pow (by decide), pow_succ]
    omega
  obtain ⟨S, hr, hd⟩ := leastRank_attained n 5
  have h := hr.trans_le (leastRank_five_upper hn)
  have := circleDegree_bounds (Nat.clog 2 n)
  exact ⟨S, univ, by omega, by simpa, hd.prioritizes (by decide : 0 < 2) _⟩

/-- One address for each requested support, with a uniform
ten-bit overhead and at most one parity bit. -/
theorem priority_support (hn : 8192 ≤ n) (hb : b ≤ n.choose 2) :
    ∃ (S : StabCode (Fin n)) (X : Finset (Fin n)),
      S.rank ≤ Nat.clog 2 (1 + n + b) + 10 + n % 2 ∧ b ≤ (#X).choose 2 ∧
      S.Prioritizes X 2 := by
  let s := Nat.clog 2 (1 + n + b)
  let k := s / 2 + 1
  have hs : 14 ≤ s := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have hu : 1 + n + b ≤ 2 ^ s := Nat.le_pow_clog (by decide) _
  have he : s + 1 ≤ 2 * k ∧ 2 * k ≤ s + 2 := by unfold k; omega
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.1
  rw [pow_succ, mul_comm 2 k, pow_mul] at hw
  obtain ⟨S, X, hr, h⟩ := priority_capacity hn hb (by omega : 6 ≤ s) (by omega : 8 ≤ k)
    (by omega) (fun _ => by omega)
  exact ⟨S, X, by change _ ≤ s + _ + _; omega, h⟩

/-- A seven-bit overhead above the number of bits needed for all
Pauli labels, plus at most one parity bit. -/
theorem priority_labels (hn : 21846 ≤ n) (hb : b ≤ n.choose 2) :
    ∃ (S : StabCode (Fin n)) (X : Finset (Fin n)),
      S.rank ≤ Nat.clog 2 (1 + 3 * n + 9 * b) + 7 + n % 2 ∧ b ≤ (#X).choose 2 ∧
      S.Prioritizes X 2 := by
  let s := Nat.clog 2 (1 + 3 * n + 9 * b)
  let k := (s - 1) / 2
  have hu : 1 + 3 * n + 9 * b ≤ 2 ^ s := Nat.le_pow_clog (by decide) _
  have hh : 16 < s := (Nat.lt_clog_iff_pow_lt (by decide : 1 < 2)).mpr (by norm_num; omega)
  have he : s ≤ 2 * k + 2 ∧ 2 * k + 1 ≤ s := by unfold k; omega
  have hw := Nat.pow_le_pow_right (by decide : 0 < 2) he.1
  rw [pow_add, mul_comm 2 k, pow_mul, show 2 ^ 2 = 4 by rfl] at hw
  have hc : 2 ^ k + 6 ≤ n → 2 * b + 2 ^ k ≤ (2 ^ k) ^ 2 := by
    intro ha
    have hl : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 8 ≤ k)
    nlinarith
  obtain ⟨S, X, hr, h⟩ := priority_capacity (by omega : 8192 ≤ n) hb (by omega : 6 ≤ s)
    (by omega : 8 ≤ k) (by omega) hc
  exact ⟨S, X, by change _ ≤ s + _ + _; omega, h⟩

/-- The entire transition costs `log₂(1+n+b) + O(1)` checks. -/
theorem layerRank_pairs (hn : 8192 ≤ n) (hb : b ≤ n.choose 2) :
    Nat.clog 2 (1 + n + b) ≤ layerRank n 1 b ∧
      layerRank n 1 b ≤ Nat.clog 2 (1 + n + b) + 10 + n % 2 := by
  constructor
  · rw [Nat.clog_le_iff_le_pow (by decide)]
    simpa [hammingBallCard_succ] using layerRank_packing (t := 1) hb
  obtain ⟨S, X, hr, hx, ht⟩ := priority_support hn hb
  exact (layerRank_le (ht.pairs.mono hx)).trans hr

theorem layerRank_pairs_dense (hn : 21846 ≤ n) (hb : b ≤ n.choose 2) (hd : 28 * n ≤ b) :
    Nat.clog 2 (1 + 3 * n + 9 * b) ≤ layerRank n 1 b ∧
      layerRank n 1 b ≤ Nat.clog 2 (1 + 3 * n + 9 * b) + 7 + n % 2 := by
  obtain ⟨S, X, hr, hx, ht⟩ := priority_labels hn hb
  exact ⟨(Nat.clog_le_iff_le_pow (by decide)).mpr (layerRank_pair_volume hb hd),
    (layerRank_le (ht.pairs.mono hx)).trans hr⟩

end StabCode
