/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.EvenPlan
import FTQCLean.Stabilizer.CheckCost.Layouts.CheckBatches

/-!
# Sign-free schedules from locally commuting batches

Use a bipartite edge coloring within each batch. Rows in one batch
commute at each site, while the order between two different batches
is uniform across sites. Both cases give zero crossing sign.
-/

open Finset StabCode Symp.Checks

namespace PauliReadout

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r n k G c w A : ℕ}
  {M : Fin r → Pauli ι}

theorem block_lt {j k : Fin c} (hj : j < k) (p q : Fin w) :
    finProdFinEquiv (j, p) < finProdFinEquiv (k, q) := by
  change p.val + w * j.val < q.val + w * k.val
  have hh := Nat.mul_le_mul_left w (show j.val + 1 ≤ k.val from hj)
  rw [Nat.mul_add, Nat.mul_one] at hh
  omega

/-- A schedule with one wire per row in exactly the advertised slots. -/
theorem batch_clock_all (hm : ∀ j k, Commute (M j) (M k))
    (hb : Batches (fun j => (M j).toSymp) c w) (hw : 0 < w) :
    ∃ τ : Schedule M (fun _ => 1) (c * w), ∀ j k, τ.crossing j k = 0 := by
  classical
  obtain ⟨t, hw', hi, he⟩ := hb
  let Q (d : Fin c) (j : Fin r) := if t j = d then M j else 1
  have hQ (d : Fin c) : Nonempty (Schedule (Q d) (fun _ => 1) w) := by
    rw [schedule_iff (Q d) (fun _ => by decide) hw]
    refine ⟨fun j => ?_, fun i => ?_⟩
    · rw [mul_one]
      unfold Q
      split
      · exact hw' j
      simp
    apply le_trans _ (hi i d)
    apply card_le_card
    intro j hj
    rw [mem_rows] at hj
    unfold Q at hj
    split at hj
    · exact mem_filter.mpr ⟨mem_univ _, by assumption, hj⟩
    simp [GenPauli.mem_support] at hj
  let f (d : Fin c) := (hQ d).some
  have hmem (j : Fin r) (i : ι) (d : Fin c) (ht : t j = d) (hi : i ∈ (M j).support) :
      i ∈ (Q d j).support := by simpa only [Q, ht, ↓reduceIte] using hi
  let a (j : Fin r) (i : ι) := finProdFinEquiv (t j, ((f (t j)).link j i).2)
  let τ : Schedule M (fun _ => 1) (c * w) := {
    link := fun j i => (0, a j i)
    control := fun j _ hi _ hl h => (f (t j)).control j (hmem j _ _ rfl hi)
      (hmem j _ _ rfl hl) (Prod.ext (Subsingleton.elim _ _)
        (Prod.mk.inj (finProdFinEquiv.injective (Prod.mk.inj h).2)).2)
    data := by
      intro i j hj k hk h
      obtain ⟨ht, hτ⟩ := Prod.mk.inj (finProdFinEquiv.injective h)
      change ((f (t j)).link j i).2 = ((f (t k)).link k i).2 at hτ
      rw [ht] at hτ
      exact (f (t k)).data i (mem_rows.mpr (hmem j i _ ht (mem_rows.mp hj)))
        (mem_rows.mpr (hmem k i _ rfl (mem_rows.mp hk))) hτ }
  refine ⟨τ, fun j k => ?_⟩
  unfold Schedule.crossing
  rcases lt_trichotomy (t j) (t k) with h | h | h
  · have ht (i : ι) : τ.tick (j, i) < τ.tick (k, i) :=
      block_lt h ((f (t j)).link j i).2 ((f (t k)).link k i).2
    simp only [ht, ↓reduceIte]
    have hh := Pauli.commute_iff.mp (hm k j)
    rw [Symp.form_eq_add, dotProduct, dotProduct, ← sum_add_distrib] at hh
    convert hh using 1
    exact sum_congr rfl fun i _ => by simp [GenPauli.toSymp, mul_comm]
  · refine sum_eq_zero fun i _ => ?_
    split
    · simpa [Corners.cross, GenPauli.toSymp, mul_comm] using he i k j h.symm
    rfl
  refine sum_eq_zero fun i _ => ite_eq_right (not_lt.mpr (le_of_lt ?_))
  exact block_lt h ((f (t k)).link k i).2 ((f (t j)).link j i).2

theorem batch_clock (hm : ∀ j k, Commute (M j) (M k))
    (hb : Batches (fun j => (M j).toSymp) c w) (hw : 0 < w) :
    ∃ τ : Schedule M (fun _ => 1) (c * w), τ.Even := by
  obtain ⟨τ, ht⟩ := batch_clock_all hm hb hw
  exact ⟨τ, fun j k _ => ht j k⟩

/-- The depth includes the entire sign and fanout budget, both
zero for this construction. -/
theorem Direct.of_batches (h : Batched n k c w G) (hw : 0 < w) (ha : n - k ≤ A) :
    Direct n k A G (c * w) := by
  obtain ⟨S, M, hm, hd, hk, hg, hb⟩ := h
  obtain ⟨_, he⟩ := batch_clock hm.isGeneratedBy.commute hb hw
  have hp := Direct.of_even (h := 0) hm.isGeneratedBy hd hk (fun _ => by decide)
    (fun _ => by decide) he
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, zero_add,
    Nat.add_sub_cancel] at hp
  have := S.rank_add_numLogical
  rw [Fintype.card_fin] at this
  exact hp.mono le_rfl (by omega) hg le_rfl

end PauliReadout
