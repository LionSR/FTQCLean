/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Elimination
import FTQCLean.Stabilizer.LDPC.LocalCount

/-!
# Incidence counting on a mixture of Pauli lines and planes

Each surviving coordinate costs at least five half-incidences, or six when
there are only two local check labels. Count syndrome directions of weight at
most two with the Moore bound. Two penalties remain for now, one for sites
with a unit direction and one for coordinates whose cost grew too large.
-/

open Finset Submodule

namespace CheckWeight.Frame

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
  {w q m b l T : ℕ} {F : Frame ι} {g : κ → Symp ι F2} {c : ι → ℕ}

/-- Dimension of the short directions at an affordable site. -/
def score (F : Frame ι) (g : κ → Symp ι F2) (c : ι → ℕ) (T : ℕ) (i : ι) : ℕ :=
  if c i ≤ T then min 2 (F.alphabet i ∩ sparseAxes g i).card else 0

private theorem Safe.plane (h : F.Safe g c l) (hT : T ≤ l) {i : ι} (hi : c i ≤ T)
    (hc : (F.labels i).card = 2) (hb : b ≤ 1) :
    5 + b ≤ degree g i + F.score g c T i +
      2 * (if i ∈ F.singles g c T then 1 else 0) + b * (if i ∈ tricolored g then 1 else 0) := by
  have he : F.alphabet i = axes := by simp [alphabet, hc]
  have hf : Full g i := (full_iff _ _).2 fun a ha =>
    h.detect (hi.trans hT) (by rwa [he, mem_axes])
  have h₁ : F.score g c T i = width g i := by
    have hh : sparseAxes g i ⊆ axes := filter_subset _ _
    rw [score, ite_eq_left hi, he, inter_eq_right.2 hh]
    rfl
  have h₂ : i ∈ F.singles g c T ↔ (units g i).Nonempty := by
    have hh : units g i ⊆ axes := filter_subset _ _
    rw [mem_singles, he, inter_eq_right.2 hh, and_iff_right hi]
  simp only [h₁, h₂]
  have h' := hf.incidence hb
  exact h'.trans (Nat.add_le_add (Nat.add_le_add le_rfl (Nat.mul_le_mul_right _ (by omega))) le_rfl)

private theorem Safe.line (h : F.Safe g c l) (hT : T ≤ l) {i : ι} (hi : c i ≤ T)
    (hc : (F.labels i).card = 1) :
    3 ≤ degree g i + F.score g c T i + 2 * (if i ∈ F.singles g c T then 1 else 0) := by
  obtain ⟨a, ha⟩ := card_eq_one.1 hc
  have hm : a ∈ F.alphabet i := by simp [alphabet, ha]
  have hn := mem_axes.1 (F.alphabet_subset i hm)
  have hw := column_weight_add_frequency g hn i
  have hp := hammingNorm_pos_iff.2 (h.detect (hi.trans hT) hm)
  by_cases h₁ : hammingNorm (column g i a) = 1
  · have hs : i ∈ F.singles g c T :=
      mem_singles.2 ⟨hi, a, mem_inter.2 ⟨hm, (mem_units _).2 ⟨hn, h₁⟩⟩⟩
    rw [ite_eq_left hs]
    omega
  by_cases h₂ : hammingNorm (column g i a) ≤ 2
  · have hs : 1 ≤ F.score g c T i := by
      rw [score, ite_eq_left hi]
      exact le_min (by decide) (card_pos.2
        ⟨a, mem_inter.2 ⟨hm, (mem_sparseAxes _).2 ⟨hn, h₂⟩⟩⟩)
    omega
  omega

private theorem Safe.local_count (h : F.Safe g c l) (hT : T ≤ l) (hb : b ≤ 1) (i : ι) :
    (5 + b) * (F.labels i).card ≤
      2 * degree g i + 2 * F.score g c T i + 4 * (if i ∈ F.singles g c T then 1 else 0) +
      2 * b * (if i ∈ tricolored g then 1 else 0) + 12 * (if T < c i then 1 else 0) := by
  by_cases hi : c i ≤ T
  · have hcap := F.cap i
    interval_cases hcard : (F.labels i).card
    · simp
    · rw [mul_one]
      have := h.line hT hi hcard
      omega
    · have h' := h.plane hT hi hcard hb
      linarith only [h', Nat.zero_le (12 * (if T < c i then 1 else 0))]
  rw [ite_eq_left (not_le.1 hi)]
  have hle := Nat.mul_le_mul (show 5 + b ≤ 6 by omega) (F.cap i)
  omega

private theorem Safe.sparse (h : F.Safe g c l) (hl : (2 * m + 1) * T ≤ l)
    (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m) :
    q * ∑ i, F.score g c T i ≤ (q + 1) * (Fintype.card κ + 1) := by
  have he (i : ι) : F.score g c T i ≤ (F.alphabet i ∩ sparseAxes g i).card := by
    rw [score]
    split
    · exact min_le_right _ _
    omega
  choose s hs hc using fun i => exists_subset_card_eq (he i)
  let E : Frame ι :=
    { labels := s
      valid := fun i => ((hs i).trans inter_subset_left).trans (F.alphabet_subset i)
      cap := fun i => by rw [hc, score]; split <;> first | exact min_le_left _ _ | omega }
  have hE : E.space ≤ F.space :=
    F.space_of_alphabet fun i => (hs i).trans inter_subset_left
  have heq : E.points.card = ∑ i, F.score g c T i := by simp [E, points_card, hc]
  rw [← heq]
  refine E.sparse (g := g) (m := m)
    (fun i a ha => ((mem_sparseAxes _).1 (mem_inter.1 (hs i ha)).2).2) ?_ hm
  intro v hv hw hz
  have hsupp : Symp.support v ⊆ univ.filter (fun i => c i ≤ T) := by
    refine E.supported ?_ hv
    intro i hi
    have hn : ¬c i ≤ T := fun hh => hi (mem_filter.2 ⟨mem_univ _, hh⟩)
    exact card_eq_zero.1 ((hc i).trans (by simp [score, hn]))
  refine h v (hE hv) ?_ hz
  calc
    _ ≤ ∑ _i ∈ Symp.support v, T := sum_le_sum fun i hi => (mem_filter.1 (hsupp hi)).2
    _ = Symp.weight v * T := by rw [sum_const, smul_eq_mul, Symp.weight]
    _ ≤ _ := (Nat.mul_le_mul_right _ hw).trans hl

/-- The mixed count before eliminating the unit directions. -/
theorem Safe.count (h : F.Safe g c l) (hb : b ≤ 1) (hg : ∀ j, Symp.weight (g j) ≤ w)
    (hl : (2 * m + 1) * T ≤ l) (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m) :
    q * ((5 + b) * F.points.card) ≤ q * ((2 * (w + 1)) * Fintype.card κ) +
      2 * (Fintype.card κ + q + 1) + 2 * q * b * (tricolored g).card +
      12 * q * (univ.filter fun i => T < c i).card + 4 * q * (F.singles g c T).card := by
  have hT : T ≤ l := (Nat.le_mul_of_pos_left _ (show 0 < 2 * m + 1 by omega)).trans hl
  have hsum := sum_le_sum (s := univ) (fun i _ => h.local_count hT hb i)
  simp only [sum_add_distrib, ← mul_sum, ← card_filter, filter_mem_eq_inter, univ_inter] at hsum
  have hd : ∑ i, degree g i ≤ w * Fintype.card κ := by
    simpa [degree] using sum_degreeOn_le g hg univ
  rw [points_card]
  linarith only [Nat.mul_le_mul_left q hsum, Nat.mul_le_mul_left q hd, h.sparse hl hm]

end CheckWeight.Frame
