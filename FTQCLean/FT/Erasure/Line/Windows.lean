/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.TailBounds.SequentialCoupling
import FTQCLean.FT.Erasure.Hazard.Overlapping

/-!
# Overlapping windows on a line of atoms

Put a trigger on each length-w subinterval of a line of n sites. Each
fires independently with probability p, erasing its whole subinterval.
The sites may be hit by multiple triggers. The conflict sets are length
2w − 1 windows, shortened at the ends. Thus p ≤ 1/(2w) suffices to couple
the process to a copy erasing no common sites.
-/

open Finset OrderedConflicts

namespace HazardLoss

variable {ι : Type*} [DecidableEq ι]

variable {n m w D : ℕ} {p : ℝ}

/-- Ordered conflict sets give a conditional probability bound. -/
theorem paired_ordered (H : Fin m → Finset ι) (hw : Windows (conflicts H) D)
    (hp : Rates D p) {r : ℕ} (hr : ∀ i, (incident H i).card ≤ r) :
    ∃ Q : ErasurePairing (lost H) (faultWeight (fun _ => p)),
      Q.MarginalLE (1 - (1 - cap D p) ^ r) := by
  obtain ⟨W⟩ := exists_law hw hp.pos hp.lt hp.small
  let Q : ErasurePairing (lost H) (faultWeight (fun _ => p)) :=
    { mass := fun C A => W.mass A C
      nonneg := fun C A => W.nonneg A C
      left := W.right
      right := W.left
      disjoint := by
        intro C A h
        refine disjoint_left.2 fun i hi hc => ?_
        obtain ⟨j, hj, hj'⟩ := (mem_lost H).1 hi
        obtain ⟨l, hl, hl'⟩ := (mem_lost H).1 hc
        exact disjoint_left.1 (W.safe A C h j hj) ((mem_touching H).2 ⟨i, hj', hl'⟩) hl }
  refine ⟨Q, fun A i => ?_⟩
  have h₀ : 0 ≤ faultWeight (fun _ => p) A :=
    faultWeight_nonneg (fun _ => hp.pos) (fun _ => hp.lt.le) A
  have ha := (mul_le_mul_of_nonneg_right
    (pow_le_pow_of_le_one (sub_nonneg.2 hp.upper)
      (sub_le_self _ (hp.pos.trans hp.lower)) (hr i)) h₀).trans (W.avoid A (incident H i))
  have he (C) : Disjoint (incident H i) C ↔ i ∉ lost H C := by
    simpa only [disjoint_singleton_left, touching, singleton_biUnion] using
      (disjoint_lost H (U := {i}) (E := C)).symm
  simp_rw [he] at ha
  have ht := sum_filter_add_sum_filter_not univ (fun C => i ∈ lost H C) (W.mass A)
  rw [W.left] at ht
  dsimp only [Q]
  linarith

namespace Line

/-- Exactly one trigger per valid start. There is no periodic wrap. -/
def window (n w : ℕ) (j : Fin (n + 1 - w)) : Finset (Fin n) :=
  (Ico j.val (j.val + w)).attachFin fun a ha => by rw [mem_Ico] at ha; omega

@[simp] theorem mem_window {j : Fin (n + 1 - w)} {i : Fin n} :
    i ∈ window n w j ↔ j.val ≤ i.val ∧ i.val < j.val + w := by
  rw [window, mem_attachFin, mem_Ico]

@[simp] theorem card_window (j : Fin (n + 1 - w)) :
    (window n w j).card = w := by
  rw [window, card_attachFin, Nat.card_Ico, Nat.add_sub_cancel_left]

theorem card_incident (i : Fin n) : (incident (window n w) i).card ≤ w := by
  have hh : (incident (window n w) i).card ≤ #(Ico (i.val + 1 - w) (i.val + 1)) := by
    refine card_le_card_of_injOn Fin.val (fun j hj => ?_) Fin.val_injective.injOn
    rw [mem_coe, mem_incident, mem_window] at hj
    rw [mem_coe, mem_Ico]
    omega
  rw [Nat.card_Ico] at hh
  omega

theorem mem_conflicts {i j : Fin (n + 1 - w)} :
    i ∈ conflicts (window n w) j ↔ i.val < j.val + w ∧ j.val < i.val + w := by
  simp only [conflicts, mem_touching, mem_window]
  constructor
  · rintro ⟨a, ha, ha'⟩
    omega
  · intro h
    refine ⟨⟨max i.val j.val, by omega⟩, ?_, ?_⟩ <;> dsimp <;> omega

theorem windows (n w : ℕ) : Windows (conflicts (window n w)) (2 * w - 1) where
  interval := by
    intro k j i hkj hji a ha
    simp only [mem_inter, mem_conflicts] at ha
    rw [mem_conflicts]
    omega
  overlap := by
    intro j i hji
    refine le_trans (b := #(Ico (i.val + 1 - w) (j.val + w))) ?_ ?_
    · refine card_le_card_of_injOn Fin.val (fun a ha => ?_) Fin.val_injective.injOn
      simp only [mem_coe, mem_inter, mem_conflicts] at ha
      rw [mem_coe, mem_Ico]
      omega
    · rw [Nat.card_Ico]
      omega

theorem rates (hw : 0 < w) (hp : 0 ≤ p) (h : 2 * w * p ≤ 1) : Rates (2 * w - 1) p where
  pos := hp
  lt := by
    have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
    nlinarith
  small := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 * w)]
    push_cast
    simpa using h

/-- Disjoint pairing and the conditional bound on every physical site. -/
theorem paired (n : ℕ) (hw : 0 < w) (hp : 0 ≤ p) (h : 2 * w * p ≤ 1) :
    ∃ Q : ErasurePairing (lost (window n w)) (faultWeight (fun _ => p)),
      Q.MarginalLE (1 - (1 - cap (2 * w - 1) p) ^ w) :=
  paired_ordered _ (windows n w) (rates hw hp h) card_incident

end Line

end HazardLoss
