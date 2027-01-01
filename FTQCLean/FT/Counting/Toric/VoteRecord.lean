/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.VoteGraph
import FTQCLean.FT.Counting.Toric.SpacetimeWitness
import FTQCLean.FT.Noise.Models.Majority

/-!
# Voting on the actual noisy toric record

Partition the `T` noisy readings into blocks of `B` rounds. Vote separately at
each site, breaking ties toward zero. For a partial last block use the perfect
terminal reading. The decoder only needs the resulting record and that terminal
reading. No data fault times are revealed.

If the vote differs from the true check at the end of its block, then a
data edge incident to that check was faulty in the block, or at least half
its readouts were faulty. This statement is deterministic.
-/

open Finset

namespace Toric.Spacetime.Vote

variable {L T B M : ℕ}

/-- Number of coarse time bins, allowing a partially filled last bin. -/
abbrev bins (T B : ℕ) := (T + B - 1) / B

def bin (hB : 1 ≤ B) (t : Fin T) : Fin (bins T B) :=
  ⟨t.val / B, by
    have h := Nat.div_mul_le_self t.val B
    rw [← Nat.succ_le_iff, bins, Nat.le_div_iff_mul_le hB, Nat.succ_mul]
    omega⟩

/-- The actual noisy readout times in a block. -/
def times (T B j : ℕ) : Finset (Fin T) :=
  univ.filter fun t => j * B ≤ t.val ∧ t.val < (j + 1) * B

@[simp] theorem mem_times {j : ℕ} {t : Fin T} :
    t ∈ times T B j ↔ j * B ≤ t.val ∧ t.val < (j + 1) * B := by simp [times]

theorem mem_times_iff (hB : 1 ≤ B) (j : Fin (bins T B)) (t : Fin T) :
    t ∈ times T B j.val ↔ bin hB t = j := by
  rw [mem_times, Fin.ext_iff]
  change _ ↔ t.val / B = j.val
  rw [← Nat.le_div_iff_mul_le hB, ← Nat.div_lt_iff_lt_mul hB]
  omega

theorem times_card_le (T B j : ℕ) : (times T B j).card ≤ B := by
  refine (card_le_card_of_injOn Fin.val (t := Ico (j * B) ((j + 1) * B))
    (fun _ ht => mem_Ico.mpr (mem_times.mp ht)) Fin.val_injective.injOn).trans ?_
  simp [Nat.card_Ico, Nat.succ_mul]

theorem times_card {j : ℕ} (h : (j + 1) * B ≤ T) : (times T B j).card = B := by
  have he : (times T B j).image Fin.val = Ico (j * B) ((j + 1) * B) := by
    ext k
    constructor
    · intro hk
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
      exact mem_Ico.mpr (mem_times.mp hi)
    · intro hk
      have hh := mem_Ico.mp hk
      exact mem_image.mpr ⟨⟨k,hh.2.trans_le h⟩, mem_times.mpr hh, rfl⟩
  rw [← card_image_of_injective _ Fin.val_injective, he, Nat.card_Ico, Nat.succ_mul]
  omega

/-- The raw data edges whose parity gives the accumulated error after `n` rounds. -/
def prefixData (D : Finset (Fin T × Edge L)) (n : ℕ) : Edge L → F2 :=
  ∑ i ∈ D, if i.1.val < n then Pi.single i.2 1 else 0

private theorem prefixData_step (F : Finset (Location L T)) (t : Fin T) :
    prefixData F.toLeft (t.val + 1) = prefixData F.toLeft t.val + (ofSet F).data t := by
  funext e
  have he : (ofSet F).data t e = ∑ i ∈ F.toLeft, if (t,e) = i then (1 : F2) else 0 := by
    rw [sum_ite_eq]
    simp [ofSet, F2.indicator_apply]
  rw [Pi.add_apply, he, prefixData, prefixData, Finset.sum_apply, Finset.sum_apply,
    ← sum_add_distrib]
  refine sum_congr rfl fun ⟨s,f⟩ _ => ?_
  simp only [ite_apply, Pi.single_apply, Pi.zero_apply, Prod.mk.injEq]
  by_cases ht : t = s
  · subst s; simp
  have hne : s.val ≠ t.val := fun h => ht (Fin.ext h.symm)
  simp [ht, show s.val < t.val + 1 ↔ s.val < t.val by omega]

private theorem accumulated_prefix (F : Finset (Location L T)) (k : Fin (T + 1)) :
    accumulated (ofSet F) k.castSucc = prefixData F.toLeft k.val := by
  induction k using Fin.inductionOn with
  | zero => simp [accumulated, prefixData]
  | succ t ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, prefixData_step, ← ih]
    simp only [accumulated, Fin.castSucc_succ, Fin.partialSum_succ, Fin.snoc_castSucc]

theorem project_eq (F : Finset (Location L T)) :
    project (ofSet F) = ∑ i ∈ F.toLeft, Pi.single i.2 1 := by
  have h := accumulated_prefix F (Fin.last T)
  rw [Fin.val_last, prefixData] at h
  have hproj : accumulated (ofSet F) (Fin.last T).castSucc = project (ofSet F) := by
    rw [accumulated, ← Fin.partialSum_init]
    rw [Fin.init_snoc, Fin.partialSum, List.take_of_length_le (by simp),
      Fin.sum_ofFn, project]
  rw [hproj] at h
  exact h.trans (sum_congr rfl fun i _ => ite_eq_left i.1.isLt)

/-- Physical reading after round `t`, skipping the known initial zero. -/
def sample (t : Fin T) : Fin (T + 2) := t.castSucc.succ

theorem sample_eq (F : Finset (Location L T)) (t : Fin T) (v : Site L) :
    record (ofSet F) (sample t) v =
      boundary (prefixData F.toLeft (t.val + 1)) v + (ofSet F).readout t v := by
  rw [record, sample, Pi.add_apply, Fin.cons_succ, Fin.snoc_castSucc,
    ← Fin.castSucc_succ, accumulated_prefix]
  rfl

/-- A single spatial link with neither endpoint delayed. -/
def pulse (j : Fin M) (e : Edge L) (x : Detector L M) : F2 :=
  if j.val ≤ x.1.val then boundary (Pi.single e 1) x.2 else 0

/-- Ideal, uncorrupted readings at the ends of the blocks. -/
def ideal (hB : 1 ≤ B) (D : Finset (Fin T × Edge L)) : Detector L (bins T B) → F2 :=
  ∑ i ∈ D, pulse (bin hB i.1) i.2

private theorem ideal_prefix (hB : 1 ≤ B) (D : Finset (Fin T × Edge L))
    (x : Detector L (bins T B)) :
    ideal hB D x = boundary (prefixData D ((x.1.val + 1) * B)) x.2 := by
  rw [ideal, prefixData, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  unfold pulse bin
  simp only [← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul hB]
  split <;> simp

private theorem ideal_terminal (hB : 1 ≤ B) (F : Finset (Location L T))
    (x : Detector L (bins T B)) (h : x.1.val = bins T B ∨ T ≤ (x.1.val + 1) * B) :
    ideal hB F.toLeft x = record (ofSet F) (Fin.last (T + 1)) x.2 := by
  rw [record_final, project_eq, ideal, map_sum, Finset.sum_apply, Finset.sum_apply]
  refine sum_congr rfl fun i _ => ?_
  have ht : (bin hB i.1).val ≤ x.1.val := by
    rcases h with h | h
    · rw [h]; exact (bin hB i.1).isLt.le
    · exact Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hB).mpr (i.1.isLt.trans_le h))
  exact ite_eq_left ht

/-- Majority preprocessing, including the closing perfect sample. -/
def votes (B : ℕ) (y : Fin (T + 2) → Site L → F2) (x : Detector L (bins T B)) : F2 :=
  if x.1.val < bins T B ∧ (x.1.val + 1) * B ≤ T then
    if B < 2 * ((times T B x.1.val).filter fun t => y (sample t) x.2 = 1).card
    then 1 else 0
  else y (Fin.last (T + 1)) x.2

/-- Actual readout locations entering one vote. -/
def bits (T B : ℕ) (y : Fin (bins T B) × Site L) : Finset (Location L T) :=
  (times T B y.1.val).image fun t => Sum.inr (t, y.2)

theorem bits_card_le (T B : ℕ) (y : Fin (bins T B) × Site L) :
    (bits T B y).card ≤ B := card_image_le.trans (times_card_le _ _ _)

theorem bits_disjoint (hB : 1 ≤ B) (x y : Fin (bins T B) × Site L) (hne : x ≠ y) :
    Disjoint (bits T B x) (bits T B y) := by
  rw [disjoint_left]
  intro i hx hy
  obtain ⟨t,ht,rfl⟩ := mem_image.mp hx
  obtain ⟨s,hs,he⟩ := mem_image.mp hy
  obtain ⟨rfl, hv⟩ := Prod.mk.inj (Sum.inr.inj he)
  rw [mem_times_iff hB] at ht hs
  exact hne (Prod.ext (ht.symm.trans hs) hv.symm)

/-- The data fault is incident to the check and occurs in its vote window. -/
def hits (hB : 1 ≤ B) (i : Fin T × Edge L) (y : Fin (bins T B) × Site L) : Prop :=
  bin hB i.1 = y.1 ∧ ((toricEnds i.2).1 = y.2 ∨ (toricEnds i.2).2 = y.2)

def liftSite (y : Fin M × Site L) : Detector L M := (y.1.castSucc, y.2)

private theorem reading_of_no_hit (hB : 1 ≤ B) (F : Finset (Location L T))
    (y : Fin (bins T B) × Site L) (quiet : ∀ i ∈ F.toLeft, ¬ hits hB i y)
    (t : Fin T) (ht : t ∈ times T B y.1.val) (clean : Sum.inr (t, y.2) ∉ F) :
    record (ofSet F) (sample t) y.2 = ideal hB F.toLeft (liftSite y) := by
  have good : (ofSet F).readout t y.2 = 0 := by simp [ofSet, F2.indicator_apply, clean]
  rw [sample_eq, good, add_zero, ideal_prefix]
  simp only [prefixData, liftSite, Fin.val_castSucc, map_sum, Finset.sum_apply]
  refine sum_congr rfl fun i hi => ?_
  obtain ⟨lo,up⟩ := mem_times.mp ht
  change boundary (if i.1.val < t.val + 1 then Pi.single i.2 1 else 0) y.2 =
    boundary (if i.1.val < (y.1.val + 1) * B then Pi.single i.2 1 else 0) y.2
  by_cases early : i.1.val < t.val + 1
  · rw [ite_eq_left early, ite_eq_left (by omega : i.1.val < (y.1.val + 1) * B)]
  rw [ite_eq_right early]
  split
  · next hin =>
    have same := (mem_times_iff hB y.1 i.1).mp (mem_times.mpr ⟨by omega, hin⟩)
    rw [map_zero, boundary_single]
    exact (LabelledCycles.edgeMark_eq_zero_of_not_incident toricEnds
      (i := i.2) (u := y.2) (fun h => quiet i hi ⟨same,h⟩)).symm
  · rfl

private theorem half_of_wrong_vote (A : Finset (Fin T)) (x : Fin T → F2) (a : F2)
    (bad : (if A.card < 2 * (A.filter fun t => x t = 1).card then (1 : F2) else 0) ≠ a) :
    A.card ≤ 2 * (A.filter fun t => x t ≠ a).card := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · have h : A.card < 2 * (A.filter fun t => x t = 1).card :=
      by_contra fun hn => bad (ite_eq_right hn)
    refine h.le.trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro t ht
    obtain ⟨ht, hx⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨ht, by simp [hx]⟩
  · have h : ¬ A.card < 2 * (A.filter fun t => x t = 1).card := fun ht => bad (ite_eq_left ht)
    have := card_filter_add_card_filter_not (s := A) (fun t => x t = 1)
    change A.card ≤ 2 * (A.filter fun t => ¬ x t = 1).card
    omega

/-- Any discrepancy in the voted record has an incident data fault or a
half-faulty readout window. The perfect terminal sample has no discrepancy. -/
theorem cause (hB : 1 ≤ B) (F : Finset (Location L T)) (x : Detector L (bins T B))
    (bad : votes B (record (ofSet F)) x ≠ ideal hB F.toLeft x) :
    ∃ y : Fin (bins T B) × Site L, x = liftSite y ∧
      ((∃ i ∈ F.toLeft, hits hB i y) ∨ B ≤ 2 * (bits T B y ∩ F).card) := by
  unfold votes at bad
  split at bad
  · next h =>
    let y : Fin (bins T B) × Site L := (⟨x.1.val,h.1⟩,x.2)
    refine ⟨y, rfl, or_iff_not_imp_left.mpr ?_⟩
    intro quiet
    push Not at quiet
    let A := times T B x.1.val
    let f (t : Fin T) := record (ofSet F) (sample t) x.2
    have ha : A.card = B := times_card h.2
    have hbad : (if A.card < 2 * (A.filter fun t => f t = 1).card then (1 : F2) else 0) ≠
        ideal hB F.toLeft x := by rw [ha]; exact bad
    refine ha.ge.trans ((half_of_wrong_vote A f _ hbad).trans (Nat.mul_le_mul_left _ ?_))
    refine card_le_card_of_injOn (fun t => Sum.inr (t,x.2)) ?_ ?_
    · intro t ht
      obtain ⟨ht, hn⟩ := mem_filter.mp ht
      exact mem_inter.mpr ⟨mem_image_of_mem _ ht, by_contra fun hu =>
        hn (reading_of_no_hit hB F y quiet t ht hu)⟩
    · exact fun _ _ _ _ e => (Prod.mk.inj (Sum.inr.inj e)).1
  · next h =>
    exact (bad (ideal_terminal hB F x (by omega)).symm).elim

end Toric.Spacetime.Vote
