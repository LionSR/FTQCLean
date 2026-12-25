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
`docs/paper-gaps/dklp02_time_boundary.tex`.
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
            Fin.ext_iff, h]
    · rw [ofSet_init_single]
      simp only [chainBoundary, map_zero, zero_add, Pi.add_apply, Pi.zero_apply]
      cases h : (t : ℕ) with
      | zero =>
        simp [below, edgeMark, ends, EndpointPairing.mark, Pi.single_apply, lay, h]
      | succ k =>
        simp [below, edgeMark, ends, EndpointPairing.mark, lay, Fin.ext_iff, h]

/-- At the initial time boundary the parity is the reference error. -/
theorem marks_initial (S : Finset (Loc L T)) (v : Site L) :
    marks ends S (0, v) = (ofSet S).init v := by
  refine induction_marks (fun f => f.init v) rfl (fun _ _ => rfl) _ ?_ S
  rintro (⟨s, q⟩ | ⟨s, w⟩ | w)
  · rw [ofSet_data_single]
    have h0 : (0 : Fin (T + 3)) ≠ lay s := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    simp [edgeMark, ends, EndpointPairing.mark, h0]
  · rw [ofSet_readout_single]
    have h0 : (0 : Fin (T + 3)) ≠ lay s := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    have h1 : (0 : Fin (T + 3)) ≠ ⟨s + 2, by omega⟩ := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_zero] at this
      exact Nat.succ_ne_zero _ this.symm
    simp [edgeMark, ends, EndpointPairing.mark, h0, h1]
  · rw [ofSet_init_single]
    simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply]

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
    simp [edgeMark, ends, EndpointPairing.mark, h0]
  · rw [ofSet_readout_single]
    have h0 : Fin.last (T + 2) ≠ lay s := by
      have := s.isLt
      simp [lay, Fin.ext_iff]
      omega
    have h1 : Fin.last (T + 2) = ⟨s + 2, by omega⟩ ↔ T = s := by
      simp [Fin.ext_iff]
    by_cases hs : T = (s : ℕ) <;> simp [edgeMark, ends, EndpointPairing.mark, Pi.single_apply,
      h0, h1, hs]
  · rw [ofSet_init_single]
    have h0 : Fin.last (T + 2) ≠ 0 := by simp [Fin.ext_iff]
    have h1 : Fin.last (T + 2) ≠ 1 := fun h => by
      have := congrArg Fin.val h
      rw [Fin.val_last, Fin.val_one] at this
      omega
    simp [edgeMark, ends, EndpointPairing.mark, h0, h1]

/-! ### The decoding graph -/

private theorem rotate_ne' (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have := i.neZero
  have h := congrArg Fin.val heq
  rw [finRotate_apply] at h
  simp only [Fin.val_add] at h
  have h1 : ((1 : Fin L) : ℕ) = 1 := by
    rw [Fin.val_one']
    exact Nat.mod_eq_of_lt (by omega)
  rw [h1] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

/-- Every link has two distinct ends. -/
theorem ends_ne (hL : 2 ≤ L) (i : Loc L T) : (ends i).1 ≠ (ends i).2 := by
  rcases i with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩ | w
  · intro h
    have h' : a = (finRotate L).symm a := congrArg (fun x => x.2.1) h
    exact rotate_ne' hL a (by rw [h', Equiv.apply_symm_apply, ← h'])
  · intro h
    have h' : b = finRotate L b := congrArg (fun x => x.2.2) h
    exact rotate_ne' hL b h'.symm
  · intro h
    have := congrArg (fun x => x.1.val) h
    simp [ends, lay] at this
  · intro h
    have := congrArg (fun x => x.1.val) h
    simp [ends] at this

/-- The type of a link: horizontal, vertical, or temporal. -/
def linkType : Loc L T → Fin 3
  | .inl (_, .inl _) => 0
  | .inl (_, .inr _) => 1
  | .inr _ => 2

/-- Recovering a link from its type and its first end. -/
def recFst (k : Fin 3) (x : Fin (T + 3) × Site L) : Loc L T :=
  match k with
  | 0 => .inl (⟨(x.1 - 1) % (T + 1), Nat.mod_lt _ (by omega)⟩, .inl x.2)
  | 1 => .inl (⟨(x.1 - 1) % (T + 1), Nat.mod_lt _ (by omega)⟩, .inr x.2)
  | 2 => if (x.1 : ℕ) = 0 then .inr (.inr x.2)
      else .inr (.inl (⟨(x.1 - 1) % (T + 1), Nat.mod_lt _ (by omega)⟩, x.2))

/-- Recovering a link from its type and its second end. -/
def recSnd (k : Fin 3) (x : Fin (T + 3) × Site L) : Loc L T :=
  match k with
  | 0 => .inl (⟨(x.1 - 1) % (T + 1), Nat.mod_lt _ (by omega)⟩, .inl (finRotate L x.2.1, x.2.2))
  | 1 => .inl (⟨(x.1 - 1) % (T + 1), Nat.mod_lt _ (by omega)⟩,
      .inr (x.2.1, (finRotate L).symm x.2.2))
  | 2 => if (x.1 : ℕ) = 1 then .inr (.inr x.2)
      else .inr (.inl (⟨(x.1 - 2) % (T + 1), Nat.mod_lt _ (by omega)⟩, x.2))

private theorem fin_key (t : Fin (T + 1)) (k : ℕ) :
    (⟨((t : ℕ) + k - k) % (T + 1), Nat.mod_lt _ (by omega)⟩ : Fin (T + 1)) = t :=
  Fin.ext (by simp [Nat.mod_eq_of_lt t.isLt])

theorem recFst_ends (i : Loc L T) : recFst (linkType i) (ends i).1 = i := by
  rcases i with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩ | w
  · simp only [recFst, linkType, ends, spEnds, lay]
    rw [fin_key t 1]
  · simp only [recFst, linkType, ends, spEnds, lay]
    rw [fin_key t 1]
  · simp only [recFst, linkType, ends, lay, Nat.add_one_ne_zero, ↓reduceIte]
    rw [fin_key t 1]
  · simp only [recFst, linkType, ends, Fin.val_zero, ↓reduceIte]

theorem recSnd_ends (i : Loc L T) : recSnd (linkType i) (ends i).2 = i := by
  rcases i with ⟨t, ⟨a, b⟩ | ⟨a, b⟩⟩ | ⟨t, w⟩ | w
  · simp only [recSnd, linkType, ends, spEnds, lay, Equiv.apply_symm_apply]
    rw [fin_key t 1]
  · simp only [recSnd, linkType, ends, spEnds, lay, Equiv.symm_apply_apply]
    rw [fin_key t 1]
  · have h : (t : ℕ) + 2 ≠ 1 := by omega
    simp only [recSnd, linkType, ends, h, ↓reduceIte]
    rw [fin_key t 2]
  · simp only [recSnd, linkType, ends, ↓reduceIte]

/-- Every vertex meets at most six links (DKLP §5.3, `2d = 6`). -/
theorem degreeIn_le_six (x : Fin (T + 3) × Site L) :
    degreeIn ends (univ : Finset (Loc L T)) x ≤ 6 :=
  degreeIn_le_of_type ends univ linkType
    (fun i j hty h => by rw [← recFst_ends i, ← recFst_ends j, hty, h])
    (fun i j hty h => by rw [← recSnd_ends i, ← recSnd_ends j, hty, h]) x

private theorem not_bd_lay (t : Fin (T + 1)) (v : Site L) : ¬bd (lay t, v) := by
  have := t.isLt
  simp only [bd, lay]
  omega

/-- **Detectors and relative closedness.** Two fault sets have the same detectors in every
round `0, …, T` exactly when their symmetric difference is closed relative to the time
boundaries. -/
theorem isRelClosed_iff (F G : Finset (Loc L T)) :
    IsRelClosed ends bd (F ∆ G) ↔
      ∀ t : Fin (T + 1), chainBoundary (ofSet F) t = chainBoundary (ofSet G) t := by
  constructor
  · intro h t
    funext v
    have := h (lay t, v) (not_bd_lay t v)
    rw [marks_symmDiff, Pi.add_apply, marks_eq_chainBoundary, marks_eq_chainBoundary] at this
    exact CharTwo.add_eq_zero.mp this
  · intro h x hx
    obtain ⟨k, v⟩ := x
    simp only [bd, not_or] at hx
    have := k.isLt
    have hk1 : 1 ≤ (k : ℕ) := by omega
    have hk2 : (k : ℕ) ≤ T + 1 := by omega
    have hkt : k = lay ⟨(k : ℕ) - 1, by omega⟩ := Fin.ext (by simp [lay]; omega)
    rw [hkt, marks_symmDiff, Pi.add_apply, marks_eq_chainBoundary, marks_eq_chainBoundary, h]
    exact F2.add_self _

private theorem ind_union {α : Type*} [DecidableEq α] {A B : Finset α} (h : Disjoint A B)
    (j : α) : (if j ∈ A ∪ B then 1 else 0 : F2) =
      (if j ∈ A then 1 else 0) + (if j ∈ B then 1 else 0) := by
  by_cases ha : j ∈ A
  · have hb : j ∉ B := disjoint_left.mp h ha
    simp [ha, hb]
  · by_cases hb : j ∈ B <;> simp [ha, hb]

theorem ofSet_union {A B : Finset (Loc L T)} (h : Disjoint A B) :
    ofSet (A ∪ B) = ofSet A + ofSet B := by
  ext t q
  · simp only [ofSet, add_data, Pi.add_apply]
    by_cases ht : t < T + 1
    · simp only [ht, ↓reduceDIte]
      exact ind_union h _
    · simp [ht]
  · simp only [ofSet, add_readout, Pi.add_apply]
    by_cases ht : t < T + 1
    · simp only [ht, ↓reduceDIte]
      exact ind_union h _
    · simp [ht]
  · exact ind_union h _

/-- The projected winding is additive over disjoint sets of links. -/
theorem winding_project_union (cut : Site L) {A B : Finset (Loc L T)} (h : Disjoint A B) :
    winding cut (project (ofSet (A ∪ B)) T) =
      winding cut (project (ofSet A) T) + winding cut (project (ofSet B) T) := by
  rw [← map_add, ofSet_union h]
  congr 1
  simp only [project, acc, add_data, Pi.add_apply, sum_add_distrib]

/-- The data errors of a set of links number at most its links. -/
theorem sum_data_le_card (C : Finset (Loc L T)) :
    ∑ t ∈ range (T + 1), hammingNorm ((ofSet C).data t) ≤ C.card := by
  classical
  rw [sum_range (fun t => hammingNorm ((ofSet C).data t))]
  let A (t : Fin (T + 1)) : Finset (Edge L) :=
    univ.filter fun q => (Sum.inl (t, q) : Loc L T) ∈ C
  have hA (t : Fin (T + 1)) : hammingNorm ((ofSet C).data t) = (A t).card := by
    unfold hammingNorm
    congr 1
    ext q
    have := t.isLt
    simp [A, ofSet]
    omega
  simp only [hA]
  rw [← card_sigma]
  refine card_le_card_of_injOn (t := C) (fun x => (Sum.inl (x.1, x.2) : Loc L T)) ?_ ?_
  · intro x hx
    exact (mem_filter.mp (mem_sigma.mp hx).2).2
  · intro x _ y _ hxy
    simp only [Sum.inl.injEq, Prod.mk.injEq] at hxy
    exact Sigma.ext hxy.1 (heq_of_eq hxy.2)

/-- **Distance of closed polygons.** A set of links closed at every vertex, including the time
boundaries, whose projected data error winds around the torus has at least `L` links. -/
theorem card_le_of_closed_winding (hL : 2 ≤ L) (cut : Site L) {C : Finset (Loc L T)}
    (closed : marks ends C = 0) (hw : winding cut (project (ofSet C) T) ≠ 0) :
    L ≤ C.card := by
  have hcb (t : ℕ) (ht : t ∈ range (T + 1)) : chainBoundary (ofSet C) t = 0 := by
    funext v
    have := marks_eq_chainBoundary C ⟨t, mem_range.mp ht⟩ v
    rw [closed] at this
    exact this.symm
  have hte : timeEdges (ofSet C) T = 0 := by
    funext v
    have h0 := marks_initial C v
    have h1 := marks_final C v
    rw [closed] at h0 h1
    simp only [timeEdges, Pi.add_apply, ← h0, ← h1]
    rfl
  have hbd : boundary (project (ofSet C) T) = 0 := by
    have := sum_chainBoundary (ofSet C) T
    rw [sum_eq_zero hcb, hte, add_zero] at this
    exact this.symm
  have hd : (toricCode L hL).ZDistGE L :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_toricCode])
  by_contra hlt
  push Not at hlt
  have hweight := (weight_project_le (ofSet C) T).trans (sum_data_le_card C)
  have hz := hd _ ((mem_dual_xStabilizers_iff hL _).2 hbd) (by omega)
  obtain ⟨a, ha⟩ := (mem_zStabilizers_iff hL _).1 hz
  exact hw (ha ▸ winding_faceBoundary cut a)

/-! ### The threshold -/

/-- The cost of a link: `h` per data error, `v` per readout flip or reference error, as in
`TimeBoundary.cost`. -/
def linkCost (h v : ℕ) : Loc L T → ℕ := Sum.elim (fun _ => h) (fun _ => v)

/-- The rates of the links: `p` per data error, `q` per readout flip, `r` per reference
error. -/
def linkRate (p q r : ℝ) : Loc L T → ℝ := Sum.elim (fun _ => p) (Sum.elim (fun _ => q) fun _ => r)

theorem card_loc : Fintype.card (Loc L T) = (3 * T + 4) * L ^ 2 := by
  simp [Loc, Edge, Site, Fintype.card_sum, Fintype.card_prod]
  ring

private theorem factor_le {p q r : ℝ} {h v : ℕ} {b : ℝ} (hb : 1 ≤ b) (hp : 0 ≤ p)
    (hq : 0 ≤ q) (hr0 : 0 ≤ r) (hrq : r ≤ q)
    (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q) (i : Loc L T) :
    (1 - linkRate p q r i) / b ^ linkCost h v i + linkRate p q r i * b ^ linkCost h v i ≤
      2 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) := by
  rcases i with _ | _ | _
  · exact (momentFactor_le_of_odds hp le_rfl hb oh).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_left _ _)) zero_le_two)
  · exact (momentFactor_le_of_odds hq le_rfl hb ov).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) zero_le_two)
  · exact (momentFactor_le_of_odds hr0 hrq hb ov).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (le_max_right _ _)) zero_le_two)

open scoped Classical in
/-- **Long relative polygons in the residual** (DKLP §6.1, with the counting of §5.3). Let
`dec` be any decoder that returns, for the fault set `F` of rounds `0, …, T`, a fault set with
the same detectors (`TimeBoundary.chainBoundary`) and minimum cost among all such. For local
stochastic noise with rates `p` (data), `q` (readout) and `r ≤ q` (reference), costs matched to
the log-odds of `p` and `q`, and `10 √m < 1`, `m = max(p (1 - p), q (1 - q))`, the residual
`F ∆ dec F` contains a relatively closed relative polygon of at least `ℓ` links with probability
at most `(2/5) (3T + 4) L² (10 √m) ^ ℓ / (1 - 10 √m)`. -/
theorem prob_relPolygon_le {w : Finset (Loc L T) → ℝ} {p q r : ℝ}
    (noise : IsLocalStochastic w (linkRate p q r)) (hL : 2 ≤ L) (h v : ℕ) {b : ℝ}
    (hb : 1 ≤ b) (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr0 : 0 ≤ r) (hrq : r ≤ q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1)
    (dec : Finset (Loc L T) → Finset (Loc L T))
    (hsyn : ∀ F (t : Fin (T + 1)), chainBoundary (ofSet (dec F)) t = chainBoundary (ofSet F) t)
    (hmin : ∀ F G : Finset (Loc L T),
      (∀ t : Fin (T + 1), chainBoundary (ofSet G) t = chainBoundary (ofSet F) t) →
      labelCost (linkCost h v) (dec F) ≤ labelCost (linkCost h v) G)
    {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ∑ F with (∃ C ⊆ F ∆ dec F, IsRelClosed ends bd C ∧ IsWalkSet ends C ∧ ℓ ≤ C.card), w F ≤
      2 * ((3 * T + 4) * L ^ 2 : ℝ) / 5 *
        (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ ℓ /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  set s := Real.sqrt (max (p * (1 - p)) (q * (1 - q)))
  have hp : 0 ≤ p := noise.rate_nonneg (.inl (0, .inl (⟨0, by omega⟩, ⟨0, by omega⟩)))
  have hq : 0 ≤ q := noise.rate_nonneg (.inr (.inl (0, (⟨0, by omega⟩, ⟨0, by omega⟩))))
  have h10 : ((5 : ℕ) : ℝ) * (2 * s) = 10 * s := by push_cast; ring
  have bound := sum_le_of_minCost ends (ends_ne hL) bd (D := 5) (by norm_num)
    (fun x => degreeIn_le_six x) (linkCost h v) noise hb (by positivity)
    (factor_le hb hp hq hr0 hrq oh ov) (by rw [h10]; exact hr) dec
    (fun F => (isRelClosed_iff F (dec F)).2 fun t => (hsyn F t).symm)
    (fun F G hG => hmin F G fun t => ((isRelClosed_iff F G).1 hG t).symm) _ hℓ
    (fun F hF => hF)
  rw [h10, card_loc] at bound
  refine bound.trans (le_of_eq ?_)
  push_cast
  ring

open scoped Classical in
/-- **Closed winding polygons in the residual** (DKLP §5.2 and §6.1). Under the hypotheses of
`prob_relPolygon_le`, the residual contains a set of links closed at every vertex, time
boundaries included, whose projected data error winds around the torus with probability at
most `(2/5) (3T + 4) L² (10 √m) ^ L / (1 - 10 √m)`. -/
theorem prob_closedWinding_le {w : Finset (Loc L T) → ℝ} {p q r : ℝ}
    (noise : IsLocalStochastic w (linkRate p q r)) (hL : 2 ≤ L) (cut : Site L) (h v : ℕ)
    {b : ℝ} (hb : 1 ≤ b) (oh : p * b ^ (2 * h) = 1 - p) (ov : q * b ^ (2 * v) = 1 - q)
    (hr0 : 0 ≤ r) (hrq : r ≤ q)
    (hr : 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q))) < 1)
    (dec : Finset (Loc L T) → Finset (Loc L T))
    (hsyn : ∀ F (t : Fin (T + 1)), chainBoundary (ofSet (dec F)) t = chainBoundary (ofSet F) t)
    (hmin : ∀ F G : Finset (Loc L T),
      (∀ t : Fin (T + 1), chainBoundary (ofSet G) t = chainBoundary (ofSet F) t) →
      labelCost (linkCost h v) (dec F) ≤ labelCost (linkCost h v) G) :
    ∑ F with (∃ C ⊆ F ∆ dec F, marks ends C = 0 ∧ winding cut (project (ofSet C) T) ≠ 0),
        w F ≤
      2 * ((3 * T + 4) * L ^ 2 : ℝ) / 5 *
        (10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) ^ L /
        (1 - 10 * Real.sqrt (max (p * (1 - p)) (q * (1 - q)))) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun F _ _ => noise.nonneg F)
    (prob_relPolygon_le noise hL h v hb oh ov hr0 hrq hr dec hsyn hmin (ℓ := L) (by omega))
  intro F hF
  obtain ⟨C, sub, closed, hw⟩ := (mem_filter.mp hF).2
  obtain ⟨C', sub', cyc, even, hw'⟩ := exists_isSimpleCycle_of_additive ends
    (fun A => winding cut (project (ofSet A) T)) (fun _ _ => winding_project_union cut) C
    (fun i _ => ends_ne hL i) closed hw
  refine mem_filter.mpr ⟨mem_univ _, C', sub'.trans sub, fun x _ => ?_,
    isWalkSet_of_isSimpleCycle cyc, card_le_of_closed_winding hL cut even hw'⟩
  change (∑ i ∈ C', edgeMark ends i) x = 0
  rw [even]
  rfl

end Toric.TimeBoundary
