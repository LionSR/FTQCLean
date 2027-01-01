/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.NormOneSidon
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckSelection
import FTQCLean.Stabilizer.CheckCost.Redundancy.RankOptimum

/-!
# Two-error correction with twice the logarithm in binary checks

New stabilizer construction. Use each orbit of order three on a
norm-one circle as a site. A two-dimensional binary plane supplies
exactly the three required syndrome columns. The Sidon property
rules out every collision up through two errors. Finally, extract
a commuting subfamily without enlarging the syndrome space.
-/

open Module Function NormOneSidon

namespace Symp.Checks.Circle

variable {m M : ℕ} {K κ : Type*} [Field K] [Algebra F2 K]
  {a : K} {e : K ≃ₗ[F2] (κ → F2)}

/-- Read the first two elements of every orbit in binary coordinates. -/
def checks (M : ℕ) (a : K) (e : K ≃ₗ[F2] (κ → F2)) :
    κ → Symp (Fin M) F2 :=
  rows (fun i => e (point a (i, 0))) (fun i => e (point a (i, 1)))

variable [CharP K 2]

theorem columns_eq (ha : orderOf a = 3 * M) (p : Fin M × Fin 3) :
    columns (checks M a e) p = e (point a p) := by
  obtain ⟨i, b⟩ := p
  fin_cases b
  · rfl
  · rfl
  change _ = e (point a (i, 2))
  rw [← point_add ha, map_add]
  rfl

theorem good (ha : orderOf a = 3 * M) (hb : orderOf a = 2 ^ m + 1) :
    Separate (checks M a e) ∧ PairUnique (checks M a e) := by
  have hi := point_injective ha
  constructor
  · constructor
    · intro p
      rw [columns_eq ha]
      exact (map_ne_zero_iff e e.injective).mpr (point_ne hb p)
    intro p q he
    simp only [columns_eq ha] at he
    exact hi (e.injective he)
  intro p q r s hn he
  simp only [columns_eq ha, ← map_add] at he
  have hne : p ≠ q := fun hh => hn (congrArg Prod.fst hh)
  have ht := sidon (on_circle hb p) (on_circle hb q) (on_circle hb r) (on_circle hb s)
    (hi.ne hne) (e.injective he)
  exact ht.imp (fun h => hi h) (fun h => hi h)

/-- Binary Sidon triples on `(2^m+1)/3` sites for every odd degree `m`. -/
theorem exists_checks (hm : Odd m) :
    ∃ g : Fin (2 * m) → Symp (Fin ((2 ^ m + 1) / 3)) F2, Separate g ∧ PairUnique g := by
  have hp : 0 < m := hm.pos
  let e : GaloisField 2 (2 * m) ≃ₗ[F2] (Fin (2 * m) → F2) :=
    LinearEquiv.ofFinrankEq _ _ (by
      rw [GaloisField.finrank 2 (by omega), finrank_pi, Fintype.card_fin])
  obtain ⟨a, ha⟩ := generator hp
  exact ⟨checks _ a e, good (by rw [ha, Nat.mul_div_cancel' (three_dvd hm)]) ha⟩

end Symp.Checks.Circle

namespace StabCode

variable {m h n : ℕ}

/-- New sufficient budget for correcting two arbitrary errors with
`2m` checks. Even-length blocks require no padding. -/
theorem exists_sidon (hm : Odd m) (hn : 15 * h ≤ 2 ^ m + 1)
    (hd : 20 * ((2 * m).choose 2 / 2 + 1) ≤ h) :
    ∃ S : StabCode (Fin (2 * h)), S.rank ≤ 2 * m ∧ S.DistGE 5 := by
  obtain ⟨g, hs, hu⟩ := Symp.Checks.Circle.exists_checks hm
  simpa only [Fintype.card_fin] using hu.select hs
    (h := h) (by rw [Fintype.card_fin]; omega) (by rw [Fintype.card_fin]; exact hd)

/-- Odd lengths cost at most one extra rank, for one fixed qubit. -/
theorem leastRank_five_sidon (hm : Odd m) (hn : 15 * (n / 2) ≤ 2 ^ m + 1)
    (hd : 20 * ((2 * m).choose 2 / 2 + 1) ≤ n / 2) :
    leastRank n 5 ≤ 2 * m + n % 2 := by
  obtain ⟨S, hr, he⟩ := exists_sidon hm hn hd
  exact (leastRank_pad (d := 5) (by omega : 2 * (n / 2) ≤ n)).trans
    (Nat.add_le_add ((leastRank_le he).trans hr) (by omega))

end StabCode
