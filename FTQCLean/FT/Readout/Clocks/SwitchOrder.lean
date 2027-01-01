/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Readout.Clocks.SwitchClock

/-!
# All crossing parities can be prescribed independently

Collapse the special gates to a single virtual time. Ordinary work
on their sites is over by then. The only comparison lost for a pair
of distinct rows is at their unique common special site. Its bit is
one, so its orientation can either keep or toggle the crossing sum.
-/

open Finset

namespace PauliReadout.SwitchSites

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r c b T : ℕ} {M : Fin r → Pauli ι}
  (p : SwitchSites M) (f : SwitchClock r c b) (τ : Fin r → ι → Fin (T + 2 * b))

def ordinary (j : Fin r) := (M j).support \ p.block j

theorem hit (j : Fin r) (u : Fin r × Bool) : p.site j u ∈ p.block j :=
  mem_image_of_mem _ (mem_univ _)

theorem common {j k : Fin r} (hj : j ≠ k) {i : ι}
    (hi : i ∈ p.block j) (hi' : i ∈ p.block k) : i = p.site j (k, true) := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hi
  obtain ⟨v, _, he⟩ := mem_image.mp hi'
  exact congrArg _ ((p.unique j k u v he.symm).resolve_left fun h => hj h.1).1

/-- Ordinary gates may continue during the two-tick rounds but
must avoid reserved sites from time `T` onward. -/
structure Clear : Prop where
  data : ∀ i j k, i ∈ p.ordinary j → i ∈ p.ordinary k → τ j i = τ k i → j = k
  early : ∀ j i, i ∈ p.ordinary j → i ∈ p.allSites → (τ j i).val < T

/-- The reference time forgets the ordering of the special gates. -/
def flat (j : Fin r) (i : ι) : ℕ := if i ∈ p.block j then T else (τ j i).val

def baseline (j k : Fin r) : F2 :=
  ∑ i, if p.flat τ j i < p.flat τ k i then localBit (M j) (M k) i else 0

variable (x : Fin r → Fin r → F2)

/-- The actual assignment substitutes two consecutive clock ticks
for each pair's virtual comparison. -/
noncomputable def place (j : Fin r) (i : ι) : Fin (T + 2 * b) :=
  if h : i ∈ p.block j then
    ⟨f.time x T j (mem_image.mp h).choose, (f.bounds x _ _).2⟩ else τ j i

theorem ordinary_place {j : Fin r} {i : ι} (hi : i ∉ p.block j) :
    p.place f τ x j i = τ j i := dite_eq_right hi

theorem special_place (j : Fin r) (u : Fin r × Bool) :
    (p.place f τ x j (p.site j u)).val = f.time x T j u := by
  have h := p.hit j u
  have he := p.inj j (mem_image.mp h).choose_spec.2
  simp only [place, h, ↓reduceDIte, he]

theorem late {j : Fin r} {i : ι} (hi : i ∈ p.block j) :
    T ≤ (p.place f τ x j i).val := by
  obtain ⟨u, _, rfl⟩ := mem_image.mp hi
  rw [special_place]
  exact (f.bounds x _ _).1

theorem different (h : p.Clear τ) {j k : Fin r} (hj : j < k) {i : ι}
    (hi : i ∈ (M j).support) (hi' : i ∈ (M k).support) :
    p.place f τ x j i ≠ p.place f τ x k i := by
  intro he
  have ht := congrArg Fin.val he
  by_cases ha : i ∈ p.block j <;> by_cases hb : i ∈ p.block k
  · rw [p.common hj.ne ha hb, p.special_place, p.same j k, p.special_place] at ht
    exact (f.order x hj).2 ht
  · have hl := h.early k i (mem_sdiff.mpr ⟨hi', hb⟩) (p.includes _ ha)
    rw [p.ordinary_place f τ x hb] at ht
    exact hl.not_ge ((p.late f τ x ha).trans_eq ht)
  · have hl := h.early j i (mem_sdiff.mpr ⟨hi, ha⟩) (p.includes _ hb)
    rw [p.ordinary_place f τ x ha] at ht
    exact hl.not_ge ((p.late f τ x hb).trans_eq ht.symm)
  rw [p.ordinary_place f τ x ha, p.ordinary_place f τ x hb] at he
  exact hj.ne (h.data _ _ _ (mem_sdiff.mpr ⟨hi, ha⟩) (mem_sdiff.mpr ⟨hi', hb⟩) he)

theorem compare (h : p.Clear τ) {j k : Fin r} (hj : j < k) (i : ι) :
    (if p.place f τ x j i < p.place f τ x k i then localBit (M j) (M k) i else 0) =
      (if p.flat τ j i < p.flat τ k i then localBit (M j) (M k) i else 0) +
      if i = p.site j (k, true) then x j k else 0 := by
  by_cases he : i = p.site j (k, true)
  · subst i
    have ha := p.hit j (k, true)
    have hb : p.site j (k, true) ∈ p.block k := by rw [p.same]; exact p.hit _ _
    have hu := p.bit j k hj
    simp only [flat, ha, hb, ↓reduceIte, lt_self_iff_false, zero_add, Fin.lt_def, hu]
    rw [p.special_place, p.same j k, p.special_place]
    simp only [(f.order x hj).1]
    rcases F2.eq_zero_or_eq_one (x j k) with h₀ | h₀ <;> simp [h₀]
  rw [ite_eq_right he, add_zero]
  by_cases hc : localBit (M j) (M k) i = 0
  · simp [hc]
  have hi := localBit_left hc
  have hi' := localBit_right hc
  by_cases ha : i ∈ p.block j <;> by_cases hb : i ∈ p.block k
  · exact (he (p.common hj.ne ha hb)).elim
  · have hl := h.early k i (mem_sdiff.mpr ⟨hi', hb⟩) (p.includes _ ha)
    have hh := hl.trans_le (p.late f τ x ha)
    simp only [p.ordinary_place f τ x hb, Fin.lt_def, hh.not_gt, flat, ha, hb, hl.not_gt,
      ↓reduceIte]
  · have hl := h.early j i (mem_sdiff.mpr ⟨hi, ha⟩) (p.includes _ hb)
    have hh := hl.trans_le (p.late f τ x hb)
    simp only [p.ordinary_place f τ x ha, Fin.lt_def, hh, flat, ha, hb, hl, ↓reduceIte]
  simp only [p.ordinary_place f τ x ha, p.ordinary_place f τ x hb, flat, ha, hb, Fin.lt_def,
    ↓reduceIte]

/-- Choosing the reference parities as the switch bits cancels
all signs simultaneously, before any data arrive. -/
theorem even (h : p.Clear τ) {a : Fin r → ℕ}
    {s : Schedule M a (T + 2 * b)}
    (hs : ∀ j i, (s.link j i).2 = p.place f τ (p.baseline τ) j i) : s.Even := by
  intro j k hj
  simp only [Schedule.crossing, Schedule.tick, hs]
  change (∑ i, if p.place f τ (p.baseline τ) j i < p.place f τ (p.baseline τ) k i then
    localBit (M j) (M k) i else 0) = 0
  rw [sum_congr rfl (fun i _ => p.compare f τ (p.baseline τ) h hj i), sum_add_distrib,
    sum_ite_eq', ite_eq_left (mem_univ _)]
  exact F2.add_self _

end PauliReadout.SwitchSites
