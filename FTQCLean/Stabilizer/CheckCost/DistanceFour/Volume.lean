/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.Tricolor.LineMatching
import FTQCLean.Stabilizer.CheckCost.DistanceFour.Bound
import FTQCLean.Stabilizer.CheckCost.PairLayer.PairTrade

/-!
# A finite-length distance-four converse with all three Pauli labels

For a pure code, apply the binary determinant slice bound to the
union of its syndrome lines. Puncturing extends the estimate to
arbitrary degeneracy with only a small-rank fallback `n ≤ 3r`.
The three cutoffs may differ. If `r=3a` the choice `a,a,a+1`
saves two copies of the last binomial coefficient.
-/

open Module Finset

namespace Symp.Checks

variable {ι κ : Type*} {g : κ → Symp ι F2}

/-- All six permutations of each line, and no other additive triples. -/
theorem NoTriangle.lines (h : NoTriangle g) (hs : Separate g) :
    F2.LineMatching (columns g) := by
  intro i j k a b c
  constructor
  · intro he
    have hij : i = j := h _ _ _ he
    subst j
    have hab : a ≠ b := by
      intro hh
      subst b
      rw [F2.vec_add_self] at he
      exact hs.1 _ he.symm
    obtain ⟨d, hd⟩ := column_pair g i a b hab
    have hik := (Prod.mk.inj (hs.2 (hd.symm.trans he))).1
    subst k
    refine ⟨rfl, rfl, hab, ?_, ?_⟩
    · rintro rfl
      exact hs.1 _ (add_left_cancel (he.trans (add_zero _).symm))
    rintro rfl
    exact hs.1 _ (add_right_cancel (he.trans (zero_add _).symm))
  rintro ⟨rfl, rfl, hab, hac, hbc⟩
  have ht : ∀ a b c : Fin 3, a ≠ b → a ≠ c → b ≠ c →
      (b = a + 1 ∧ c = a + 2) ∨ (a = b + 1 ∧ c = b + 2) := by decide +kernel
  rcases ht _ _ _ hab hac hbc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact column_cycle g i a
  exact (add_comm _ _).trans (column_cycle g i b)

end Symp.Checks

namespace F2.LineMatching

/-- Number of binary monomials of degree strictly less than `a`. -/
def volume (r a : ℕ) := ∑ j ∈ range a, r.choose j

theorem volume_mono {s r a b : ℕ} (hs : s ≤ r) (ha : a ≤ b) : volume s a ≤ volume r b := by
  refine (sum_le_sum (s := range a) (fun i _ => Nat.choose_le_choose i hs)).trans ?_
  exact sum_le_sum_of_subset (range_mono ha)

theorem volume_step (r a : ℕ) :
    volume (r + 1) (a + 1) = volume r a + volume r (a + 1) := by
  unfold volume
  rw [sum_range_succ', sum_range_succ' (fun i => r.choose i)]
  simp only [Nat.choose_succ_succ', sum_add_distrib, Nat.choose_zero_right, add_assoc]

theorem volume_gap {s r a : ℕ} (hs : s < r) (hr : 6 ≤ r) (ha : 3 ≤ a) :
    volume s (a - 1) + 9 ≤ volume r a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  rw [volume_step]
  exact Nat.add_le_add (volume_mono (by omega) (by omega))
    ((by decide +kernel : 9 ≤ volume 4 3).trans (volume_mono (by omega) ha))

/-- A length bound that remains valid after restoring up to
three sites per check lost during puncturing. -/
def Fits (n r : ℕ) : Prop :=
  ∀ a b c, r < a + b + c → 3 * n ≤ max (9 * r) (volume r a + volume r b + volume r c)

theorem restore (n r m s : ℕ) (hr : 3 ≤ r) (hs : s < r) (hn : n ≤ m + 3)
    (h : Fits m s) : Fits n r := by
  intro a b c ht
  rcases le_or_gt (3 * n) (9 * r) with hh | hh
  · exact hh.trans (le_max_left _ _)
  have h' (i j k : ℕ) (hi : s < i + j + k) :
      3 * m ≤ volume s i + volume s j + volume s k := by
    have := h i j k hi
    omega
  by_cases hr' : r < 6
  · have hh' := h' 2 2 2 (by omega)
    rw [show volume s 2 = 1 + s by simp [volume, sum_range_succ]] at hh'
    omega
  apply le_max_of_le_right
  have ha := volume_mono hs.le (le_refl a)
  have hb := volume_mono hs.le (le_refl b)
  have hc := volume_mono hs.le (le_refl c)
  rcases (by omega : 3 ≤ a ∨ 3 ≤ b ∨ 3 ≤ c) with hi | hi | hi
  · have := h' (a - 1) b c (by omega)
    have := volume_gap hs (le_of_not_gt hr') hi
    omega
  · have := h' a (b - 1) c (by omega)
    have := volume_gap hs (le_of_not_gt hr') hi
    omega
  have := h' a b (c - 1) (by omega)
  have := volume_gap hs (le_of_not_gt hr') hi
  omega

end F2.LineMatching

open F2.LineMatching Symp.Checks

variable {ι : Type*} [Fintype ι]

/-- Simultaneous determinant bound, including noncommuting
checks and all degeneracies. -/
theorem Symp.four_volume {U : Submodule F2 (Symp ι F2)}
    (hd : ∀ v ∈ Symp.dual U, Symp.weight v < 4 → v ∈ U) :
    Fits (Fintype.card ι) (finrank F2 U) := by
  refine Symp.pure_transfer hd (P := Fits) ?_ ?_ restore
  · intro α _ V hv
    let e := Module.finBasis F2 V
    let g := V.subtype ∘ e
    have he : Submodule.span F2 (Set.range g) = V := by
      rw [show g = V.subtype ∘ e from rfl, Set.range_comp, Submodule.span_image, e.span_eq,
        Submodule.map_top, Submodule.range_subtype]
    obtain ⟨hs, ht⟩ := (noTriangle_iff (g := g)).mpr (by rwa [he])
    intro a b c hh
    apply le_max_of_le_right
    simpa [volume] using (ht.lines hs).volume_bound (a := a) (b := b) (c := c) (by simpa)
  intro n r _ hn a b c _
  exact le_max_of_le_left (by omega)

/-- **Finite distance-four packing bound.** For any three
first excluded degrees summing to more than the number of
checks we get an integral bound on three times the length. -/
theorem StabCode.DistGE.four_volume {S : StabCode ι} (h : S.DistGE 4)
    {a b c : ℕ} (hh : S.rank < a + b + c) :
    3 * Fintype.card ι ≤ max (9 * S.rank)
      (volume S.rank a + volume S.rank b + volume S.rank c) :=
  Symp.four_volume (StabCode.distGE_iff_symp.mp h) _ _ _ hh
/-- Check a proposed redundancy ceiling once, without a
case split over smaller ranks. -/
theorem StabCode.DistGE.more_checks {S : StabCode ι} (h : S.DistGE 4)
    {a b c r : ℕ} (hr : r < a + b + c) (hn : 3 * r < Fintype.card ι)
    (ht : volume r a + volume r b + volume r c < 3 * Fintype.card ι) : r < S.rank := by
  by_contra! hs
  have := h.four_volume (hs.trans_lt hr)
  have := volume_mono hs (le_refl a)
  have := volume_mono hs (le_refl b)
  have := volume_mono hs (le_refl c)
  omega
