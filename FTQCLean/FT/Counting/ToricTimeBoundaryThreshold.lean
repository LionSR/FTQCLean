/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.RelativeCyclePeierls
import FTQCLean.Codes.Quantum.ToricTimeBoundary

/-!
# Minimum-weight decoding with a noisy final round

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.1 ("Minimal-weight chains"): `T + 1`
rounds of noisy syndrome measurement, with no perfect final round, are decoded by a chain `E'`
whose boundary agrees with that of the syndrome *relative to the time boundaries*. The step is
the library's `Toric.TimeBoundary` model: data errors and readout flips in rounds `0, …, T`, and
an error of the reference record handed over by the previous step.

The decoding graph has the detectors of rounds `0, …, T` as vertices, together with two layers
of boundary vertices: a reference error joins the initial time boundary to round `0`, and a
readout flip in round `T` joins round `T` to the final time boundary (`ends`). The detectors of
a fault set are the parities of its links at the detector vertices (`marks_eq_chainBoundary`).
Every vertex meets at most six links.

The residual `E + E'` of a minimum-weight decoder is closed relative to the time boundaries. Its
relative polygons are closed polygons or paths with both ends on a time boundary (DKLP: "`E + E'`
contains open chains bounded by the final time slice"). Each carries at least half of its weight
on actual faults, so (`prob_relPolygon_le`) a relative polygon of at least `ℓ` links appears
with probability at most `(2/5) (3T + 4) L² (10 √m) ^ ℓ / (1 - 10 √m)`, and a closed polygon
with nontrivial winding (`prob_closedWinding_le`) with probability at most the same with
`ℓ = L`.

**Scope restriction (no logical failure for paths ending on a time boundary):** the winding of
the projected residual is not decided by the detectors of one step:
`TimeBoundary.late_error_indistinguishable` gives a three-link relative polygon (a data error in
the last round and flips at its ends) with nonzero winding. The theorems here bound the
probability of a long relative polygon and of a winding closed polygon; whether the handed-over
defects cause a logical error is decided by later steps (DKLP §6.2). Documented in
`docs/paper-gaps/dklp_time_boundary.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace Toric.TimeBoundary

variable {L T : ℕ}

/-- The fault locations of rounds `0, …, T`: data errors, readout flips, and errors of the
reference record. -/
abbrev Loc (L T : ℕ) := (Fin (T + 1) × Edge L) ⊕ (Fin (T + 1) × Site L) ⊕ Site L

/-- The two sites joined by a spatial edge, in the convention of `boundary`. -/
def spEnds : Edge L → Site L × Site L
  | .inl (a, b) => ((a, b), ((finRotate L).symm a, b))
  | .inr (a, b) => ((a, b), (a, finRotate L b))

theorem boundary_single (q : Edge L) (v : Site L) :
    boundary (Pi.single q 1) v = EndpointPairing.mark (spEnds q).1 (spEnds q).2 v := by
  obtain ⟨i, j⟩ := v
  have : NeZero L := ⟨Nat.pos_iff_ne_zero.mp i.pos⟩
  rcases q with ⟨a, b⟩ | ⟨a, b⟩ <;>
    simp [boundary, spEnds, EndpointPairing.mark, Pi.single_apply, eq_sub_iff_add_eq,
      sub_eq_iff_eq_add]

/-- The detector layer of round `t`; layer `0` and layer `T + 2` are the time boundaries. -/
def lay (t : Fin (T + 1)) : Fin (T + 3) := ⟨t + 1, by omega⟩

/-- The two vertices joined by a fault location. -/
def ends : Loc L T → (Fin (T + 3) × Site L) × (Fin (T + 3) × Site L)
  | .inl (t, q) => ((lay t, (spEnds q).1), (lay t, (spEnds q).2))
  | .inr (.inl (t, w)) => ((lay t, w), (⟨t + 2, by omega⟩, w))
  | .inr (.inr w) => ((0, w), (⟨1, by omega⟩, w))

/-- The boundary vertices: the initial and the final time boundary. -/
def bd (x : Fin (T + 3) × Site L) : Prop := x.1.val = 0 ∨ x.1.val = T + 2

/-- The history of a set of fault locations. -/
def ofSet (S : Finset (Loc L T)) : History L where
  data t q := if h : t < T + 1 then (if .inl (⟨t, h⟩, q) ∈ S then 1 else 0) else 0
  readout t w := if h : t < T + 1 then (if .inr (.inl (⟨t, h⟩, w)) ∈ S then 1 else 0) else 0
  init w := if .inr (.inr w) ∈ S then 1 else 0

private theorem ind_insert {α : Type*} [DecidableEq α] {i : α} {S : Finset α} (hi : i ∉ S)
    (j : α) : (if j ∈ insert i S then 1 else 0 : F2) =
      (if j ∈ ({i} : Finset α) then 1 else 0) + (if j ∈ S then 1 else 0) := by
  by_cases h : j = i
  · subst h
    simp [hi]
  · simp [h]

theorem ofSet_insert {i : Loc L T} {S : Finset (Loc L T)} (hi : i ∉ S) :
    ofSet (insert i S) = ofSet {i} + ofSet S := by
  ext t q
  · simp only [ofSet, add_data, Pi.add_apply]
    by_cases h : t < T + 1
    · simp only [h, ↓reduceDIte]
      exact ind_insert hi _
    · simp [h]
  · simp only [ofSet, add_readout, Pi.add_apply]
    by_cases h : t < T + 1
    · simp only [h, ↓reduceDIte]
      exact ind_insert hi _
    · simp [h]
  · exact ind_insert hi _

theorem ofSet_empty : ofSet (∅ : Finset (Loc L T)) = ⟨0, 0, 0⟩ := by
  ext t q <;> simp [ofSet]

theorem ofSet_data_single (s : Fin (T + 1)) (q : Edge L) :
    ofSet {(.inl (s, q) : Loc L T)} = ⟨fun t => if t = s.val then Pi.single q 1 else 0, 0, 0⟩ := by
  ext t q'
  · simp only [ofSet, mem_singleton]
    split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff]; omega
  · simp [ofSet]
  · simp [ofSet]

theorem ofSet_readout_single (s : Fin (T + 1)) (w : Site L) :
    ofSet {(.inr (.inl (s, w)) : Loc L T)} =
      ⟨0, fun t => if t = s.val then Pi.single w 1 else 0, 0⟩ := by
  ext t q'
  · simp [ofSet]
  · simp only [ofSet, mem_singleton]
    split_ifs <;> simp_all [Pi.single_apply, Fin.ext_iff]; omega
  · simp [ofSet]

theorem ofSet_init_single (w : Site L) :
    ofSet {(.inr (.inr w) : Loc L T)} = ⟨0, 0, Pi.single w 1⟩ := by
  ext t q'
  · simp [ofSet]
  · simp [ofSet]
  · simp [ofSet, Pi.single_apply]

/-- Linear functionals of a history are read off label by label. -/
private theorem induction_marks (g : History L → F2)
    (g0 : g ⟨0, 0, 0⟩ = 0) (gadd : ∀ f f', g (f + f') = g f + g f')
    (x : Fin (T + 3) × Site L) (single : ∀ i : Loc L T, edgeMark ends i x = g (ofSet {i}))
    (S : Finset (Loc L T)) : marks ends S x = g (ofSet S) := by
  induction S using Finset.induction_on with
  | empty => simp [marks, ofSet_empty, g0]
  | insert i S hi ih =>
    rw [ofSet_insert hi, gadd, ← single, ← ih, marks, marks, sum_insert hi]
    rfl

private theorem lay_inj {s t : Fin (T + 1)} : lay s = lay t ↔ s = t := by
  simp [lay, Fin.ext_iff]

/-- **The detectors are the parities of the links at the detector vertices.** -/
theorem marks_eq_chainBoundary (S : Finset (Loc L T)) (t : Fin (T + 1)) (v : Site L) :
    marks ends S (lay t, v) = chainBoundary (ofSet S) t v := by
  refine induction_marks (fun f => chainBoundary f t v) ?_ ?_ _ ?_ S
  · cases h : (t : ℕ) <;> simp [chainBoundary, below]
  · intro f f'
    rw [chainBoundary_add]
    rfl
  · rintro (⟨s, q⟩ | ⟨s, w⟩ | w)
    · rw [ofSet_data_single]
      have hb : below (⟨fun t => if t = s.val then Pi.single q 1 else 0, 0, 0⟩ : History L)
          t = 0 := by cases (t : ℕ) <;> rfl
      simp only [chainBoundary, hb, add_zero, Pi.zero_apply]
      by_cases h : (t : ℕ) = s
      · have hts : t = s := Fin.ext h
        subst hts
        simp [boundary_single, edgeMark, ends, EndpointPairing.mark, Pi.single_apply]
      · have hts : t ≠ s := fun e => h (congrArg Fin.val e)
        simp [h, edgeMark, ends, EndpointPairing.mark, lay_inj, hts]
    · rw [ofSet_readout_single]
      have hs := s.isLt
      have ht := t.isLt
      simp only [chainBoundary, map_zero, zero_add, Pi.add_apply, Pi.zero_apply]
      cases h : (t : ℕ) with
      | zero =>
        by_cases h0 : (s : ℕ) = 0 <;>
          simp [below, h0, edgeMark, ends, EndpointPairing.mark, Pi.single_apply, lay,
            Fin.ext_iff, h, eq_comm (a := (0 : ℕ))]
      | succ k =>
        by_cases h1 : k + 1 = (s : ℕ) <;> by_cases h2 : k = (s : ℕ) <;>
          simp [below, h1, h2, edgeMark, ends, EndpointPairing.mark, Pi.single_apply, lay,
            Fin.ext_iff, h] <;> omega
    · rw [ofSet_init_single]
      simp only [chainBoundary, map_zero, zero_add, Pi.add_apply, Pi.zero_apply]
      cases h : (t : ℕ) with
      | zero =>
        simp [below, edgeMark, ends, EndpointPairing.mark, Pi.single_apply, lay, Fin.ext_iff, h]
      | succ k =>
        simp [below, edgeMark, ends, EndpointPairing.mark, Pi.single_apply, lay, Fin.ext_iff, h]

/-- At the initial time boundary the parity is the reference error. -/
theorem marks_initial (S : Finset (Loc L T)) (v : Site L) :
    marks ends S (0, v) = (ofSet S).init v := by
  refine induction_marks (fun f => f.init v) rfl (fun _ _ => rfl) _ ?_ S
  rintro (⟨s, q⟩ | ⟨s, w⟩ | w)
  · rw [ofSet_data_single]
    have h0 : (0 : Fin (T + 3)) ≠ lay s := by simp [lay, Fin.ext_iff]
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply, h0]
  · rw [ofSet_readout_single]
    have h0 : (0 : Fin (T + 3)) ≠ lay s := by simp [lay, Fin.ext_iff]
    have h1 : (0 : Fin (T + 3)) ≠ ⟨s + 2, by omega⟩ := by simp [Fin.ext_iff]
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply, h0, h1]
  · rw [ofSet_init_single]
    have h1 : (0 : Fin (T + 3)) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply, h1]

/-- At the final time boundary the parity is the readout flip of the last round. -/
theorem marks_final (S : Finset (Loc L T)) (v : Site L) :
    marks ends S (Fin.last (T + 2), v) = (ofSet S).readout T v := by
  refine induction_marks (fun f => f.readout T v) rfl (fun _ _ => rfl) _ ?_ S
  rintro (⟨s, q⟩ | ⟨s, w⟩ | w)
  · rw [ofSet_data_single]
    have h0 : Fin.last (T + 2) ≠ lay s := by
      have := s.isLt
      simp [lay, Fin.ext_iff]
      omega
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply, h0]
  · rw [ofSet_readout_single]
    have h0 : Fin.last (T + 2) ≠ lay s := by
      have := s.isLt
      simp [lay, Fin.ext_iff]
      omega
    have h1 : Fin.last (T + 2) = ⟨s + 2, by omega⟩ ↔ T = s := by
      simp [Fin.ext_iff, eq_comm]
    by_cases hs : T = (s : ℕ) <;> simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply,
      h0, h1, hs]
  · rw [ofSet_init_single]
    have h0 : Fin.last (T + 2) ≠ 0 := by simp [Fin.ext_iff]
    have h1 : Fin.last (T + 2) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply, h0, h1]

end Toric.TimeBoundary
