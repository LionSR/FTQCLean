/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Priority.Overlay
import FTQCLean.Stabilizer.CheckCost.Packets.Lengths
import FTQCLean.Stabilizer.CheckCost.DistanceFour.DistanceFiveSpace

/-!
# Addressing the ordinary sites at full density

Group ordinary sites in variable-size packets to enforce
commutation at even lengths with no padding checks. Combine with
a commuting subset of a norm-one circle
on the designated region to get the two-error guarantee.
-/

open Function Finset Symp Symp.Checks

namespace StabCode

variable {n a b s m t k : ℕ}

/-- Overlay any pure check family with the ordinary sites. -/
theorem priority_grid {α : Type*} [Fintype α] {g : α → Symp (Fin a) F2}
    (ht : 0 < t) (h₁ : ∀ v ∈ Symp.dual (Submodule.span F2 (Set.range g)),
      weight v ≤ 2 * t → v = 0)
    (hg : ∀ j k, form (g j) (g k) = 0)
    (hs : 6 ≤ s) (hb : 6 ≤ b) (hd : 2 ∣ b) (hc : b + 6 ≤ 2 ^ s ∨ b = 2 ^ s) :
    ∃ (S : StabCode (Fin (a + b))) (X : Finset (Fin (a + b))),
      S.rank ≤ 2 + max (Fintype.card α) s ∧ #X = a ∧ S.Prioritizes X t := by
  obtain ⟨x, y, hx, hh⟩ := Packets.tagged_even hs hb hd hc
  obtain ⟨S, hr, ht⟩ := Overlay.priority ht h₁ hx hg hh
  simp only [Fintype.card_sum, Fintype.card_fin] at hr
  let f : Fin a ⊕ Fin b ≃ Fin (a + b) := Fintype.equivOfCardEq (by simp)
  refine ⟨_, _, ?_, by simp, ht.reindex f⟩
  rw [rank_reindex]
  omega

/-- A programmable finite-length test using a circle of degree
`m` and an exactly chosen number `a` of designated sites. -/
theorem priority_circle (hm : Odd m) (hk : m ^ 2 < 2 ^ k)
    (ha : 2 ^ k ∣ a) (hu : 3 * (a + m ^ 2) ≤ 2 ^ m + 1)
    (hs : 6 ≤ s) (hb : 6 ≤ b) (hd : 2 ∣ b) (hc : b + 6 ≤ 2 ^ s ∨ b = 2 ^ s) :
    ∃ (S : StabCode (Fin (a + b))) (X : Finset (Fin (a + b))),
      S.rank ≤ 2 + max (2 * m) s ∧ #X = a ∧ S.Prioritizes X 2 := by
  obtain ⟨g, hp, hg, hv⟩ := Symp.Checks.Circle.exists_paired hm
  have he : Fintype.card (Fin m × Fin m) = m ^ 2 := by simp [sq]
  have ht := F2.selects_power (cross g) (by rw [he]; exact hk) ha
  rw [he] at ht
  obtain ⟨e, he⟩ := ht.embedding (by rw [Fintype.card_fin]; omega)
  simpa only [Fintype.card_sum, Fintype.card_fin, two_mul] using priority_grid
    (t := 2) (by decide) (fun v h w => (hv.pick e).pure (hg.pick e) v h (by omega))
    (hp.commute he) hs hb hd hc

/-- With a dyadic designated region, the only rounding cost is
one check at an odd total length. -/
theorem priority_power (hk : 8 ≤ k) (hs : 6 ≤ s) (ha : 2 ^ k + 6 ≤ n) (hn : n ≤ 2 ^ s) :
    ∃ (S : StabCode (Fin n)) (X : Finset (Fin n)),
      S.rank ≤ 2 + max (2 * circleDegree k) s + n % 2 ∧
      #X = 2 ^ k ∧ S.Prioritizes X 2 := by
  let b := n - 2 ^ k - n % 2
  have he : 2 ∣ 2 ^ k := (dvd_pow_self _ (by omega : k ≠ 0))
  have hh : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (by decide : 0 < 2) hk
  obtain ⟨S, X, hr, hx, ht⟩ := priority_circle (circleDegree_odd k) (circleDegree_room hk).1
    (dvd_refl _) (circleDegree_room hk).2 hs (show 6 ≤ b by unfold b; omega)
    (by unfold b; omega) (.inl (by unfold b; omega))
  obtain ⟨T, Y, hy, hz, hw⟩ := ht.pad (by decide) (show 2 ^ k + b ≤ n by unfold b; omega)
  exact ⟨T, Y, by unfold b at *; omega, hz.trans hx, hw⟩

end StabCode
