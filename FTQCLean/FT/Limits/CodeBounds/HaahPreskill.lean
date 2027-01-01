/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.BravyiPoulinTerhalD
import FTQCLean.Stabilizer.ErrorStructure.Erasure.LogicalCounting

/-!
# The Haah–Preskill logical-operator tradeoff

**Theorem** (Haah–Preskill). In a range-`r` local stabilizer code on `(Fin L)^D` of distance at
least `d`, every logical operator can be supported, up to a stabilizer, on a fixed *skeleton*: the
points within distance `r` of the hyperplanes `x_i ≡ 0 (mod s)`, for any tile size `s` with
`3 r < s` and `2 D r (2 s r)^(D - 1) < d` (`BravyiKoenig.GridD.exists_clean_skeleton`). The
skeleton has `d̃ ≤ D (L / s + 1) (2 r + 1) L^(D - 1)` qubits (`card_skeleton_le`), so for
`s ≤ L`, `d̃ s ≤ 2 D (2 r + 1) L^D` (`card_skeleton_mul_le`). With `s ≈ d^(1/(D-1)) / r²` this
is the tradeoff `d̃ d^(1/(D-1)) = O(n)`: the better the distance, the smaller the set on which all
logical operators can be put simultaneously.

The proof: the tile interiors, the points at distance more than `r` from all the hyperplanes, form
a correctable region (`correctsErasure_region`: separated pieces of size below `d`), and by the
cleaning lemma (`StabCode.exists_clean_of_correctsErasure`) every logical operator has a
representative on the complement, which is the skeleton.

Source: J. Haah and J. Preskill, *Logical-operator tradeoff for local quantum codes*,
Phys. Rev. A 86, 032308 (2012), arXiv:1011.3529, Theorem 2 (for stabilizer codes).
-/

namespace BravyiKoenig

namespace GridD

open LocalCode

variable {D L : ℕ}

/-- The skeleton of the tiling of side `s`: the points with some coordinate within `t` of a
multiple of `s`. -/
def skeleton (L s t : ℕ) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun p => 1 ≤ (nearSet L s t p).card

theorem mem_skeleton {s t : ℕ} {p : Fin D → Fin L} :
    p ∈ skeleton L s t ↔ 1 ≤ (nearSet L s t p).card := by
  simp [skeleton]

/-- The skeleton is the complement of the tile interiors. -/
theorem compl_region_eq_skeleton (s t : ℕ) :
    (region (D := D) L s 0 0 t)ᶜ = skeleton L s t := by
  ext p
  simp only [Finset.mem_compl, mem_region, mem_skeleton, zero_le, true_and, not_le]
  omega

theorem mem_nearVals_of_mem_nearSet {s t : ℕ} {p : Fin D → Fin L} {i : Fin D}
    (hi : i ∈ nearSet L s t p) : p i ∈ nearVals L s t := by
  obtain ⟨g, hg, hgs, hpg⟩ := mem_nearSet.mp hi
  simp only [nearVals, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
  exact ⟨g, hg, hgs, hpg⟩

/-- The skeleton has at most `D (L / s + 1) (2 t + 1) L^(D - 1)` points. -/
theorem card_skeleton_le (s t : ℕ) :
    (skeleton (D := D) L s t).card ≤ D * ((L / s + 1) * (2 * t + 1) * L ^ (D - 1)) := by
  classical
  set P : Fin D → Finset (Fin D → Fin L) := fun i =>
    Fintype.piFinset fun k => if k = i then nearVals L s t else Finset.univ
  have hsub : skeleton (D := D) L s t ⊆ Finset.univ.biUnion P := by
    intro p hp
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (mem_skeleton.mp hp)
    refine Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, Fintype.mem_piFinset.mpr fun k => ?_⟩
    by_cases hk : k = i
    · subst hk
      simp only [ite_true]
      exact mem_nearVals_of_mem_nearSet hi
    · simp only [hk, ite_false, Finset.mem_univ]
  calc (skeleton (D := D) L s t).card ≤ (Finset.univ.biUnion P).card := Finset.card_le_card hsub
    _ ≤ ∑ i, (P i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i : Fin D, (L / s + 1) * (2 * t + 1) * L ^ (D - 1) := by
        refine Finset.sum_le_sum fun i _ => card_piFinset_le _ i ?_ fun k hk => ?_
        · simp only [ite_true]
          exact card_nearVals_le s t
        · simp only [hk, ite_false, Finset.card_univ, Fintype.card_fin, le_refl]
    _ = D * ((L / s + 1) * (2 * t + 1) * L ^ (D - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]

/-- For `s ≤ L`, the skeleton times the tile size is at most `2 D (2 t + 1) L^D`. -/
theorem card_skeleton_mul_le (hD : 1 ≤ D) {s : ℕ} (t : ℕ) (hsL : s ≤ L) :
    (skeleton (D := D) L s t).card * s ≤ 2 * D * (2 * t + 1) * L ^ D := by
  have hAs : (L / s + 1) * s ≤ 2 * L := by
    have := Nat.div_mul_le_self L s
    rw [add_mul, one_mul]
    omega
  calc (skeleton (D := D) L s t).card * s
      ≤ D * ((L / s + 1) * (2 * t + 1) * L ^ (D - 1)) * s :=
        Nat.mul_le_mul_right _ (card_skeleton_le s t)
    _ = D * (2 * t + 1) * L ^ (D - 1) * ((L / s + 1) * s) := by ring
    _ ≤ D * (2 * t + 1) * L ^ (D - 1) * (2 * L) := Nat.mul_le_mul_left _ hAs
    _ = 2 * D * (2 * t + 1) * (L ^ (D - 1) * L) := by ring
    _ = 2 * D * (2 * t + 1) * L ^ D := by rw [← pow_succ, Nat.sub_add_cancel hD]

variable {S : StabCode (Fin D → Fin L)} {r d : ℕ}

/-- The tile interiors are correctable. -/
theorem correctsErasure_interiors (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {s : ℕ} (hs : 3 * r < s)
    (hsd : 2 * D * r * (2 * s * r) ^ (D - 1) < d) :
    S.CorrectsErasure (region L s 0 0 r) := by
  have hsT : s ≤ 2 * s * r := by
    have := Nat.mul_le_mul_left (2 * s) hr
    omega
  exact correctsErasure_region hr (by omega) (by omega) hD hloc hd hsd hsT

/-- **Haah–Preskill.** Every logical operator of a range-`r` local code of distance at least `d`
is equivalent, up to a stabilizer, to one supported on the skeleton of side `s`, for every `s`
with `3 r < s` and `2 D r (2 s r)^(D - 1) < d`. -/
theorem exists_clean_skeleton (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {s : ℕ} (hs : 3 * r < s)
    (hsd : 2 * D * r * (2 * s * r) ^ (D - 1) < d) {v : Symp (Fin D → Fin L) F2}
    (hv : v ∈ Symp.dual S.hat) :
    ∃ u ∈ S.hat, v + u ∈
      Symp.supported ((skeleton (D := D) L s r : Finset _) : Set (Fin D → Fin L)) := by
  have := S.exists_clean_of_correctsErasure
    (correctsErasure_interiors hD hloc hr hd hs hsd) hv
  rwa [compl_region_eq_skeleton] at this

/-- **Haah–Preskill, all logical operators at once.** All `2 k` logical operators are supported on
the skeleton: `g(skeleton) = 2 k`. -/
theorem logicalCount_skeleton (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {s : ℕ} (hs : 3 * r < s)
    (hsd : 2 * D * r * (2 * s * r) ^ (D - 1) < d) :
    S.logicalCount (skeleton L s r) = 2 * S.numLogical := by
  have := S.logicalCount_compl_of_correctsErasure
    (correctsErasure_interiors hD hloc hr hd hs hsd)
  rwa [compl_region_eq_skeleton] at this

/-- **The Haah–Preskill tradeoff.** For every admissible tile size `s ≤ L`, all logical operators
are supported, up to stabilizers, on a set of `d̃` qubits with `d̃ s ≤ 2 D (2 r + 1) L^D`; as
`s` can be taken `≈ d^(1/(D-1)) / r²`, `d̃ d^(1/(D-1)) = O(n)`. -/
theorem exists_small_support_tradeoff (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {s : ℕ} (hs : 3 * r < s) (hsL : s ≤ L)
    (hsd : 2 * D * r * (2 * s * r) ^ (D - 1) < d) :
    ∃ M : Finset (Fin D → Fin L), M.card * s ≤ 2 * D * (2 * r + 1) * L ^ D ∧
      ∀ v ∈ Symp.dual S.hat, ∃ u ∈ S.hat, v + u ∈ Symp.supported (M : Set (Fin D → Fin L)) :=
  ⟨skeleton L s r, card_skeleton_mul_le hD r hsL,
    fun _ hv => exists_clean_skeleton hD hloc hr hd hs hsd hv⟩

end GridD

end BravyiKoenig
