/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.Walks.LatticeWalkWords

/-!
# A certified bound on self-avoiding walks of the cubic lattice: growth at most `4.8646`

The transfer matrix of walks on `ℤ³` whose every window of `4` steps is self-avoiding (no square)
has `150` states, the self-avoiding words of length `3`, and spectral radius `4.86454...`. The table
`LatWalk.table3` is a positive vector `v` with `10000 · ∑_{s → t} v t ≤ 48646 · v s` for every
state, checked by `decide +kernel`. Hence the self-avoiding words of length `3 + n` number at most
`150 · 1.247825 · 4.8646 ^ n` (`LatWalk.card_SA_le_cert3`).

For comparison, the connective constant of the cubic lattice is `μ₃ = 4.684...` (an estimate).
-/

open Finset

namespace LatWalk

/-- The six unit steps of `ℤ³`: `±x`, `±y`, `±t`. -/
def step3 : Fin 6 → ℤ × ℤ × ℤ
  | 0 => (1, 0, 0)
  | 1 => (-1, 0, 0)
  | 2 => (0, 1, 0)
  | 3 => (0, -1, 0)
  | 4 => (0, 0, 1)
  | 5 => (0, 0, -1)

/-- The certificate: the self-avoiding words of length `3` with their weights. -/
def table3 : List (List (Fin 6) × ℕ) := [
  ([0, 0, 0], 1247825), ([0, 0, 2], 1205567), ([0, 0, 3], 1205567), ([0, 0, 4], 1205567),
  ([0, 0, 5], 1205567), ([0, 2, 0], 1205567), ([0, 2, 1], 1000001), ([0, 2, 2], 1247825),
  ([0, 2, 4], 1205567), ([0, 2, 5], 1205567), ([0, 3, 0], 1205567), ([0, 3, 1], 1000001),
  ([0, 3, 3], 1247825), ([0, 3, 4], 1205567), ([0, 3, 5], 1205567), ([0, 4, 0], 1205567),
  ([0, 4, 1], 1000001), ([0, 4, 2], 1205567), ([0, 4, 3], 1205567), ([0, 4, 4], 1247825),
  ([0, 5, 0], 1205567), ([0, 5, 1], 1000001), ([0, 5, 2], 1205567), ([0, 5, 3], 1205567),
  ([0, 5, 5], 1247825), ([1, 1, 1], 1247825), ([1, 1, 2], 1205567), ([1, 1, 3], 1205567),
  ([1, 1, 4], 1205567), ([1, 1, 5], 1205567), ([1, 2, 0], 1000001), ([1, 2, 1], 1205567),
  ([1, 2, 2], 1247825), ([1, 2, 4], 1205567), ([1, 2, 5], 1205567), ([1, 3, 0], 1000001),
  ([1, 3, 1], 1205567), ([1, 3, 3], 1247825), ([1, 3, 4], 1205567), ([1, 3, 5], 1205567),
  ([1, 4, 0], 1000001), ([1, 4, 1], 1205567), ([1, 4, 2], 1205567), ([1, 4, 3], 1205567),
  ([1, 4, 4], 1247825), ([1, 5, 0], 1000001), ([1, 5, 1], 1205567), ([1, 5, 2], 1205567),
  ([1, 5, 3], 1205567), ([1, 5, 5], 1247825), ([2, 0, 0], 1247825), ([2, 0, 2], 1205567),
  ([2, 0, 3], 1000001), ([2, 0, 4], 1205567), ([2, 0, 5], 1205567), ([2, 1, 1], 1247825),
  ([2, 1, 2], 1205567), ([2, 1, 3], 1000001), ([2, 1, 4], 1205567), ([2, 1, 5], 1205567),
  ([2, 2, 0], 1205567), ([2, 2, 1], 1205567), ([2, 2, 2], 1247825), ([2, 2, 4], 1205567),
  ([2, 2, 5], 1205567), ([2, 4, 0], 1205567), ([2, 4, 1], 1205567), ([2, 4, 2], 1205567),
  ([2, 4, 3], 1000001), ([2, 4, 4], 1247825), ([2, 5, 0], 1205567), ([2, 5, 1], 1205567),
  ([2, 5, 2], 1205567), ([2, 5, 3], 1000001), ([2, 5, 5], 1247825), ([3, 0, 0], 1247825),
  ([3, 0, 2], 1000001), ([3, 0, 3], 1205567), ([3, 0, 4], 1205567), ([3, 0, 5], 1205567),
  ([3, 1, 1], 1247825), ([3, 1, 2], 1000000), ([3, 1, 3], 1205567), ([3, 1, 4], 1205567),
  ([3, 1, 5], 1205567), ([3, 3, 0], 1205567), ([3, 3, 1], 1205567), ([3, 3, 3], 1247825),
  ([3, 3, 4], 1205567), ([3, 3, 5], 1205567), ([3, 4, 0], 1205567), ([3, 4, 1], 1205567),
  ([3, 4, 2], 1000001), ([3, 4, 3], 1205567), ([3, 4, 4], 1247825), ([3, 5, 0], 1205567),
  ([3, 5, 1], 1205567), ([3, 5, 2], 1000001), ([3, 5, 3], 1205567), ([3, 5, 5], 1247825),
  ([4, 0, 0], 1247825), ([4, 0, 2], 1205567), ([4, 0, 3], 1205567), ([4, 0, 4], 1205567),
  ([4, 0, 5], 1000000), ([4, 1, 1], 1247825), ([4, 1, 2], 1205567), ([4, 1, 3], 1205567),
  ([4, 1, 4], 1205567), ([4, 1, 5], 1000000), ([4, 2, 0], 1205567), ([4, 2, 1], 1205567),
  ([4, 2, 2], 1247825), ([4, 2, 4], 1205567), ([4, 2, 5], 1000000), ([4, 3, 0], 1205567),
  ([4, 3, 1], 1205567), ([4, 3, 3], 1247825), ([4, 3, 4], 1205567), ([4, 3, 5], 1000000),
  ([4, 4, 0], 1205567), ([4, 4, 1], 1205567), ([4, 4, 2], 1205567), ([4, 4, 3], 1205567),
  ([4, 4, 4], 1247825), ([5, 0, 0], 1247825), ([5, 0, 2], 1205567), ([5, 0, 3], 1205567),
  ([5, 0, 4], 1000001), ([5, 0, 5], 1205567), ([5, 1, 1], 1247825), ([5, 1, 2], 1205567),
  ([5, 1, 3], 1205567), ([5, 1, 4], 1000001), ([5, 1, 5], 1205567), ([5, 2, 0], 1205567),
  ([5, 2, 1], 1205567), ([5, 2, 2], 1247825), ([5, 2, 4], 1000001), ([5, 2, 5], 1205567),
  ([5, 3, 0], 1205567), ([5, 3, 1], 1205567), ([5, 3, 3], 1247825), ([5, 3, 4], 1000000),
  ([5, 3, 5], 1205567), ([5, 5, 0], 1205567), ([5, 5, 1], 1205567), ([5, 5, 2], 1205567),
  ([5, 5, 3], 1205567), ([5, 5, 5], 1247825)
]

/-- The words of length `n`, as a list. -/
def wordsL6 : ℕ → List (List (Fin 6))
  | 0 => [[]]
  | n + 1 => (List.finRange 6).flatMap fun d => (wordsL6 n).map (d :: ·)

/-- The weight of a word in the table, `0` if absent. -/
def v3 (w : List (Fin 6)) : ℕ := (table3.lookup w).getD 0

/-- Every self-avoiding word of length `3` is in the table. -/
def chkComplete3 : Bool :=
  (wordsL6 3).all fun w => !saB step3 w || (table3.map Prod.fst).contains w

/-- The checks at a node. -/
def chkNode3 (p : List (Fin 6) × ℕ) : Bool :=
  v3 p.1 == p.2 && 1000000 ≤ p.2 && p.2 ≤ 1247825 &&
    ((List.finRange 6).all fun d => !saB step3 (p.1 ++ [d]) ||
      (table3.map Prod.fst).contains (p.1 ++ [d]).tail) &&
    10000 * ((List.finRange 6).map fun d =>
      if saB step3 (p.1 ++ [d]) then v3 (p.1 ++ [d]).tail else 0).sum ≤ 48646 * p.2

theorem chkComplete3_eq : chkComplete3 = true := by decide +kernel

theorem chkNode3_eq : table3.all chkNode3 = true := by decide +kernel

theorem mem_wordsL6 {n : ℕ} {w : List (Fin 6)} : w ∈ wordsL6 n ↔ w.length = n := by
  induction n generalizing w with
  | zero => simp [wordsL6, List.length_eq_zero_iff]
  | succ n ih =>
    simp only [wordsL6, List.mem_flatMap, List.mem_finRange, List.mem_map, true_and]
    constructor
    · rintro ⟨d, u, hu, rfl⟩
      simp [ih.1 hu]
    · intro hw
      match w, hw with
      | d :: u, hw => exact ⟨d, u, ih.2 (by simpa using hw), rfl⟩

/-- The states of the certificate. -/
def S3 : Finset (List (Fin 6)) := (table3.map Prod.fst).toFinset

theorem card_S3_le : (S3.card : ℝ) ≤ 150 := by
  have h : S3.card ≤ (table3.map Prod.fst).length := List.toFinset_card_le _
  have h2 : (table3.map Prod.fst).length = 150 := by decide +kernel
  exact_mod_cast h.trans h2.le

theorem node3_of_mem {s : List (Fin 6)} (hs : s ∈ S3) : ∃ x, (s, x) ∈ table3 ∧ chkNode3 (s, x) := by
  simp only [S3, List.mem_toFinset, List.mem_map, Prod.exists, exists_and_right,
    exists_eq_right] at hs
  obtain ⟨x, hx⟩ := hs
  exact ⟨x, hx, List.all_eq_true.1 chkNode3_eq _ hx⟩

theorem finRange_six : List.finRange 6 = [0, 1, 2, 3, 4, 5] := by decide

/-- **Self-avoiding walks of the cubic lattice, certified**: the self-avoiding words of length
`3 + n` number at most `150 · 1.247825 · 4.8646 ^ n`. -/
theorem card_SA_le_cert3 (n : ℕ) :
    (#((words (3 + n)).filter (SA step3)) : ℝ) ≤
      150 * 1247825 / 1000000 * ((48646 : ℝ) / 10000) ^ n := by
  have key := card_SA_le_of_cert (step := step3) (S := S3) (v := v3) (j := 3) (a := 48646)
    (b := 10000) (vmin := 1000000) (vmax := 1247825) (by norm_num) (by norm_num) (by norm_num)
    (fun w hw hsa => by
      have := List.all_eq_true.1 chkComplete3_eq w (mem_wordsL6.2 hw)
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
      rcases this with h | h
      · exact absurd ((saB_iff step3 w).2 hsa) (by simp [h])
      · simp only [S3, List.mem_toFinset]
        exact List.contains_iff_mem.1 h)
    (fun s hs => by
      obtain ⟨x, -, hc⟩ := node3_of_mem hs
      simp only [chkNode3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rw [hc.1.1.1.1]; exact hc.1.1.1.2)
    (fun s hs => by
      obtain ⟨x, -, hc⟩ := node3_of_mem hs
      simp only [chkNode3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rw [hc.1.1.1.1]; exact hc.1.1.2)
    (fun s hs d hd => by
      obtain ⟨x, -, hc⟩ := node3_of_mem hs
      simp only [chkNode3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      have := List.all_eq_true.1 hc.1.2 d (List.mem_finRange d)
      simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at this
      rcases this with h | h
      · exact absurd ((saB_iff step3 _).2 hd) (by simp [h])
      · simp only [S3, List.mem_toFinset]
        exact List.contains_iff_mem.1 h)
    (fun s hs => by
      obtain ⟨x, -, hc⟩ := node3_of_mem hs
      simp only [chkNode3, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hc
      rw [hc.1.1.1.1]
      have h2 := hc.2
      rw [finRange_six] at h2
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h2
      rw [Fin.sum_univ_six]
      simp only [← saB_iff]
      simpa [add_assoc] using h2) n
  simp only [Nat.cast_ofNat] at key
  refine key.trans ?_
  gcongr
  exact card_S3_le

end LatWalk
