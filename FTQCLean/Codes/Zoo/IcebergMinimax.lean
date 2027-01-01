/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Zoo.Iceberg
import FTQCLean.Stabilizer.Hilbert.Recovery.OneSiteMinimax

/-!
# The minimax error of the iceberg code

A single syndrome contains all the individual bit flips. With
`n = 2m ≥ 4` and `n p ≤ 1` their exact worst-case cost is
`(n-1)p`, while every logical cut packing is worth at most
`n p / 2`. Thus no uniform constant below two can suffice in
the comparison with cut packings, even at arbitrarily low noise.
-/

open Finset StabCode FinitePacking

namespace Zoo.Iceberg

variable {m : ℕ} {p : ℝ}

/-- All single X faults in the iceberg family compete at one syndrome. -/
theorem rivals_X (hm : 2 ≤ m) : (code m).Rivals Pauli.X univ := by
  constructor
  · intro i _ j _
    rw [code, GenPauli.X_def, GenPauli.X_def, GenPauli.ofX_inv, ← GenPauli.ofX_add,
      CSSCode.ofX_mem_normalizer_toStabCode_iff]
    change _ ∈ (classicalCode m).dual
    rw [mem_dual_classicalCode]
    simp [sum_add_distrib, F2.add_self]
  · intro i _ j _ hn h
    have he := (CSSCode.mem_hat_toStabCode.mp h).1
    rw [GenPauli.X_def, GenPauli.X_def, GenPauli.ofX_inv, ← GenPauli.ofX_add,
      GenPauli.toSymp_ofX] at he
    change -Pi.single i 1 + Pi.single j 1 ∈ classicalCode m at he
    rcases eq_zero_or_eq_one_of_mem he with hz | ho
    · have := congrFun hz i
      simp [hn] at this
    · have hc : ({i, j} : Finset (Fin (2 * m))).card < (univ : Finset (Fin (2 * m))).card := by
        rw [card_pair hn, card_univ, Fintype.card_fin]
        omega
      obtain ⟨k, _, hk⟩ := exists_mem_notMem_of_card_lt_card hc
      simp only [mem_insert, mem_singleton, not_or] at hk
      have := congrFun ho k
      simp [hk.1, hk.2] at this

/-- **Exact minimax error.** The bound holds for every allowed
quantum channel, including coherent faults on multiple sites. -/
theorem localRisk_code (hm : 2 ≤ m) (hp : 0 ≤ p) (ht : 2 * m * p ≤ 1) :
    (code m).localRisk p = (2 * m - 1 : ℝ) * p := by
  have : Nonempty (Fin (2 * m)) := ⟨⟨0, by omega⟩⟩
  have hd : (code m).DistGE 2 := le_distance_iff.mp (by rw [distance_code hm]; norm_num)
  simpa using localRisk_of_oneSite hd (rivals_X hm) (fun i => (GenPauli.support_X i).le) hp
    (by simpa using ht)

/-- The ratio between true error and the cut LP approaches two. -/
theorem cut_gap (hm : 2 ≤ m) (hp : 0 ≤ p) (ht : 2 * m * p ≤ 1)
    {x : (code m).codeSpace.logicalRegions.Split → ℝ}
    (hx : Packs (code m).codeSpace.logicalRegions.cutLoad (fun A => p ^ A.card) x) :
    (2 - 1 / (m : ℝ)) * ∑ L, x L ≤ (code m).localRisk p := by
  have hd : (code m).DistGE 2 := le_distance_iff.mp (by rw [distance_code hm]; norm_num)
  have h := site_cut_bound hd (by norm_num) hx
  have hm' : (2 : ℝ) ≤ m := by exact_mod_cast hm
  have hm₀ : (0 : ℝ) < m := by linarith
  have h₁ : 0 ≤ 2 - 1 / (m : ℝ) := sub_nonneg.mpr ((div_le_iff₀ hm₀).mpr (by linarith))
  refine (mul_le_mul_of_nonneg_left h h₁).trans_eq ?_
  rw [localRisk_code hm hp ht]
  simp [div_eq_mul_inv]
  field_simp

end Zoo.Iceberg
