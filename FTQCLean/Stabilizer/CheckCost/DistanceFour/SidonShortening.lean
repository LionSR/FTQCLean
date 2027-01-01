/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.DistanceFour.SidonFamily
import FTQCLean.Quantum.Code.Enumerators.ThinSelection

/-!
# Shortening the Sidon construction at additive cost

For a given number of rows, we can reach every sufficiently large
even length up to the size of the circle divided by three, less
a quadratic number of spare sites. For dyadic lengths greater than
the number of commutation conditions we need just one spare site
per pair of checks.
-/

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder κ]
  {g : κ → Symp ι F2} {n d : ℕ}

theorem PairUnique.shorten (hu : PairUnique g) (hs : Separate g)
    (h : F2.Selects (contribution g) n d) (hn : n + d ≤ Fintype.card ι) :
    ∃ S : StabCode (Fin n), S.rank ≤ Fintype.card κ ∧ S.DistGE 5 := by
  obtain ⟨e, he⟩ := h.embedding hn
  exact (hu.pick e).code (hs.pick e) (commute_pick he)

end Symp.Checks

namespace StabCode

variable {n m k h : ℕ}

/-- A dyadic length (or any multiple of it) needs only one extra
candidate per off-diagonal commutator. -/
theorem exists_sidon_multiple (hm : Odd m) (hk : (2 * m).choose 2 < 2 ^ k)
    (hn : 2 ^ k ∣ n) (hs : 3 * (n + (2 * m).choose 2) ≤ 2 ^ m + 1) :
    ∃ S : StabCode (Fin n), S.rank ≤ 2 * m ∧ S.DistGE 5 := by
  obtain ⟨g, hg, hu⟩ := Symp.Checks.Circle.exists_checks hm
  have he : Fintype.card {jk : Fin (2 * m) × Fin (2 * m) // jk.1 < jk.2} =
      (2 * m).choose 2 := by rw [Fintype.card_subtype, Fintype.card_product_filter_lt,
        Fintype.card_fin]
  have ht := F2.selects_power (Symp.Checks.contribution g) (by rw [he]; exact hk) hn
  rw [he] at ht
  simpa only [Fintype.card_fin] using hu.shorten hg ht (by rw [Fintype.card_fin]; omega)

theorem leastRank_five_power (hm : Odd m) (hk : (2 * m).choose 2 < 2 ^ k)
    (hn : 3 * (2 ^ k + (2 * m).choose 2) ≤ 2 ^ m + 1) :
    leastRank (2 ^ k) 5 ≤ 2 * m := by
  obtain ⟨S, hr, hd⟩ := exists_sidon_multiple hm hk (dvd_refl _) hn
  exact (leastRank_le hd).trans hr

/-- For large even lengths the number of extra candidate sites
depends only on the check count. -/
theorem exists_sidon_even (hm : Odd m) (hd : 20 * ((2 * m).choose 2 / 2 + 1) ≤ h)
    (hn : 3 * (2 * h + F2.spare ((2 * m).choose 2)) ≤ 2 ^ m + 1) :
    ∃ S : StabCode (Fin (2 * h)), S.rank ≤ 2 * m ∧ S.DistGE 5 := by
  obtain ⟨g, hg, hu⟩ := Symp.Checks.Circle.exists_checks hm
  have he : Fintype.card {jk : Fin (2 * m) × Fin (2 * m) // jk.1 < jk.2} =
      (2 * m).choose 2 := by rw [Fintype.card_subtype, Fintype.card_product_filter_lt,
        Fintype.card_fin]
  have ht := F2.selects_even (Symp.Checks.contribution g) (h := h) (by rw [he]; exact hd)
  rw [he] at ht
  simpa only [Fintype.card_fin] using hu.shorten hg ht (by rw [Fintype.card_fin]; omega)

/-- The budget with optional padding to accommodate odd lengths. -/
theorem leastRank_five_even (hm : Odd m) (hd : 20 * ((2 * m).choose 2 / 2 + 1) ≤ n / 2)
    (hn : 3 * (n + F2.spare ((2 * m).choose 2)) ≤ 2 ^ m + 1) :
    leastRank n 5 ≤ 2 * m + n % 2 := by
  obtain ⟨S, hr, he⟩ := exists_sidon_even hm hd (by omega)
  exact (leastRank_pad (d := 5) (by omega : 2 * (n / 2) ≤ n)).trans
    (Nat.add_le_add ((leastRank_le he).trans hr) (by omega))

end StabCode
