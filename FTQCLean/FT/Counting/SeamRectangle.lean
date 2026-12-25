/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurgeryFrameStandard

/-!
# The merged patch's spacetime graph from the seam readout model

`FTQCLean.FT.Counting.MergedPatchMemory` defines the spacetime graph of the merged patch from the
geometry of the rectangular planar code (`RectSpacetime.ends`, `T` noisy rounds and a perfect
one, rough sides only), while `FTQCLean.FT.Counting.SeamReadoutGraph` derives a spacetime graph
from the seam readout model of a merge (`LatticeSurgery.SeamReadout.Graph.ends`: the last round
noisy, the seam checks of layer `0` a time-like boundary). This file reconciles the two
(Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2, §5.3, §6.1; Horsman et al.,
arXiv:1111.4022, §3–§4).

* `RectSpacetime.bdT`: the rectangle with **time-like boundaries** at given vertices of the first
  and of the last layer, besides the rough sides; `bdT_bot` (none: the old boundary). The links,
  their ends and the degree bound are those of `RectSpacetime`.
* `RectSpacetime.card_le_of_crossing_bdT`: if every time-like boundary vertex lies at column
  `≥ k` (`k ≤ L`), a relatively closed set crossing the first column an odd number of times has
  at least `k` links; `RectSpacetime.card_le_of_crossing` is the case of no time-like boundary
  (`card_le_of_crossing_of_bot`).
* `RectSpacetime.exists_short_crossing_last`: with the whole last layer a time-like boundary (a
  noisy last round, DKLP §6.1) there is a relatively closed set of **two** links with odd
  crossing: the crossing observable has no distance. This is why the memory of a merged patch
  cannot be read off the merge alone.
* `LabelledCycles.isRelClosed_map_iff`: relative closure is transported along a bijection of
  links whose ends correspond under a vertex map that is injective at interior vertices and
  matches the boundaries.
* `LatticeSurgery.RoughSeam.labEquiv`, `vtxMap`, `ends_labEquiv`, `bd_iff_vtxMap`,
  `isRelClosed_iff_rect`: **the spacetime graph of the rough merge is the rectangle**
  `RectSpacetime (2 m + 2) (m + 1) (T + 1)` with the seam row of layer `0` and the whole last
  layer as time-like boundaries (`seamBd`).
* `LatticeSurgery.RoughSeam.exists_decode_rect`: the library's minimum-cost seam decoder
  `SeamReadout.decode` is a minimum-weight decoder of that rectangle: its explanation differs
  from the actual history by a relatively closed set of the rectangle, of least size among all
  such.
* `SurfaceComputation.IsSeamPatchMemory`: the merged-patch memory with time-like boundaries at
  columns `≥ d`; `IsSeamPatchMemory.witnessed`, `IsMergedPatchMemory.isSeamPatchMemory` (the
  old predicate is the case of no time-like boundary).
* `LatticeSurgery.RoughSeam.isSeamPatchMemory`: **the merged patch of the rough merge followed
  by its split** (seam row of the first and last layer time-like, the inherited checks of the
  last layer read perfectly after the cut) is a merged-patch memory of distance `m + 1`, derived
  from the seam model's graph; `RectSpacetime.exists_minDec`: a minimum-weight decoder exists.
* `SurfaceComputation.IsSeamSurgeryCNOT`, `.isFullSurgeryCNOT`, `.witnessed`,
  `SurgeryFrame.surface_threshold_standard_seam`: the full surgery CNOT and the threshold theorem
  for standard circuits with the merged-patch memories in this derived form.

**Scope restriction (merge followed by split):** the merged-patch memory is decoded on the
rectangle with the seam rows of the merge's first round and of the split's cut as time-like
boundaries and the inherited checks after the cut read perfectly (the convention of the seam
models: the reference after the cut belongs to the next gadget). The library's own
`SeamReadout.decode` is identified with a minimum-weight decoder of the merge's rectangle (whole
last layer a boundary), on which the merged-patch crossing has no distance
(`exists_short_crossing_last`); the decoder of the merge followed by the split is a
minimum-weight decoder of the rectangle (`exists_minDec`), not a decoder of a seam readout model
of the library. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace LabelledCycles

variable {ι ι' V V' : Type*} [DecidableEq V] [DecidableEq V']

/-- **Transport of marks along a link bijection** (DKLP §5.3): if the ends of each link are
carried by `φ` onto the ends of its image (in either order), and `φ` separates an interior vertex
from every other vertex, the marks of the image of `S` at `φ v` are the marks of `S` at `v`. -/
theorem marks_map_apply (ends : ι → V × V) (ends' : ι' → V' × V') (bd : V → Prop) (e : ι ≃ ι')
    (φ : V → V')
    (hends : ∀ l, (φ (ends l).1 = (ends' (e l)).1 ∧ φ (ends l).2 = (ends' (e l)).2) ∨
      (φ (ends l).1 = (ends' (e l)).2 ∧ φ (ends l).2 = (ends' (e l)).1))
    (hinj : ∀ a v, ¬ bd v → φ a = φ v → a = v) (S : Finset ι) {v : V} (hv : ¬ bd v) :
    marks ends' (S.map e.toEmbedding) (φ v) = marks ends S v := by
  simp only [marks, Finset.sum_apply, sum_map, Equiv.coe_toEmbedding]
  refine sum_congr rfl fun l _ => ?_
  have key : ∀ a, (Pi.single (φ a) (1 : F2) : V' → F2) (φ v) =
      (Pi.single a (1 : F2) : V → F2) v := by
    intro a
    by_cases h : a = v
    · subst h; simp
    · have h' : φ a ≠ φ v := fun e => h (hinj a v hv e)
      simp [Ne.symm h', Ne.symm h]
  simp only [edgeMark, EndpointPairing.mark, Pi.add_apply]
  rcases hends l with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [← h1, ← h2, key, key]
  · rw [← h1, ← h2, key, key, add_comm]

/-- **Relative closure is transported along a link bijection** (DKLP §5.3, §6.1): the ends
correspond under `φ` (in either order), `φ` separates interior vertices, maps boundary to
boundary and interior to interior, and every interior vertex of the target is an image. -/
theorem isRelClosed_map_iff (ends : ι → V × V) (ends' : ι' → V' × V') (bd : V → Prop)
    (bd' : V' → Prop) (e : ι ≃ ι') (φ : V → V')
    (hends : ∀ l, (φ (ends l).1 = (ends' (e l)).1 ∧ φ (ends l).2 = (ends' (e l)).2) ∨
      (φ (ends l).1 = (ends' (e l)).2 ∧ φ (ends l).2 = (ends' (e l)).1))
    (hinj : ∀ a v, ¬ bd v → φ a = φ v → a = v) (hbd : ∀ v, bd' (φ v) ↔ bd v)
    (hsurj : ∀ v', ¬ bd' v' → ∃ v, φ v = v') (S : Finset ι) :
    IsRelClosed ends' bd' (S.map e.toEmbedding) ↔ IsRelClosed ends bd S := by
  constructor
  · intro h v hv
    rw [← marks_map_apply ends ends' bd e φ hends hinj S hv]
    exact h _ fun h' => hv ((hbd v).mp h')
  · intro h v' hv'
    obtain ⟨v, rfl⟩ := hsurj v' hv'
    have hv : ¬ bd v := fun h' => hv' ((hbd v).mpr h')
    rw [marks_map_apply ends ends' bd e φ hends hinj S hv]
    exact h v hv

end LabelledCycles

namespace RectSpacetime

variable {L W T : ℕ}

/-- **The rectangle with time-like boundaries** (DKLP §3.2, §5.3, §6.1): besides the rough sides
(columns `0` and `L`), the vertices `(0, y)` of the first layer with `first y` and the vertices
`(T, y)` of the last layer with `last y` are boundary vertices (their checks are not compared with
a reference: a random first outcome, or a round that is not followed by a perfect one). -/
def bdT (first last : Fin (L + 1) × Fin W → Prop) (x : Vtx L W T) : Prop :=
  bd x ∨ (x.1 = 0 ∧ first x.2) ∨ (x.1 = Fin.last T ∧ last x.2)

/-- With no time-like boundary, `bdT` is the boundary of `RectSpacetime` (DKLP §3.2). -/
theorem bdT_bot (x : Vtx L W T) : bdT (fun _ => False) (fun _ => False) x ↔ bd x := by
  simp [bdT]

/-- **Distance with time-like boundaries** (DKLP §3.2, §5.3). If every time-like boundary vertex
lies at column at least `k`, `k ≤ L`, a relatively closed set crossing the first column an odd
number of times has at least `k` links. -/
theorem card_le_of_crossing_bdT {first last : Fin (L + 1) × Fin W → Prop} {k : ℕ} (hk : k ≤ L)
    (hf : ∀ y, first y → k ≤ y.1.val) (hl : ∀ y, last y → k ≤ y.1.val)
    {S : Finset (Loc L W T)} (closed : IsRelClosed ends (bdT first last) S)
    (odd : crossing ends col 0 S ≠ 0) : k ≤ S.card :=
  card_le_of_cut_parity ends (bdT first last) col col_adj (fun x h0 hkx hb => by
    simp only [col] at h0 hkx
    rcases hb with (hb | hb) | ⟨-, hb⟩ | ⟨-, hb⟩
    · omega
    · omega
    · have := hf _ hb; omega
    · have := hl _ hb; omega) closed odd

/-- `RectSpacetime.card_le_of_crossing` as the case of no time-like boundary of
`card_le_of_crossing_bdT` (DKLP §3.2, §5.3). -/
theorem card_le_of_crossing_of_bot {S : Finset (Loc L W T)} (closed : IsRelClosed ends bd S)
    (odd : crossing ends col 0 S ≠ 0) : L ≤ S.card :=
  card_le_of_crossing_bdT (first := fun _ => False) (last := fun _ => False) le_rfl
    (fun _ h => h.elim) (fun _ h => h.elim)
    (fun v hv => closed v fun h => hv ((bdT_bot v).mpr h)) odd

/-- **No distance with a noisy last round** (DKLP §6.1). If the whole last layer is a time-like
boundary, the horizontal link of the first column in the last noisy round together with the
readout flip at its interior end is a relatively closed set of two links with odd crossing. -/
theorem exists_short_crossing_last (hL : 2 ≤ L) (hW : 1 ≤ W)
    (first : Fin (L + 1) × Fin W → Prop) :
    ∃ S : Finset (Loc L W (T + 1)), IsRelClosed ends (bdT first fun _ => True) S ∧
      crossing ends col 0 S ≠ 0 ∧ S.card = 2 := by
  classical
  let j : Fin W := ⟨0, hW⟩
  let a : Loc L W (T + 1) := .inl (Fin.last T, ⟨0, by omega⟩, j)
  let b : Loc L W (T + 1) := .inr (.inr (Fin.last T, ⟨0, by omega⟩, j))
  have hab : a ≠ b := by simp [a, b]
  refine ⟨{a, b}, ?_, ?_, by rw [card_pair hab]⟩
  · intro v hv
    rw [marks, sum_pair hab]
    obtain ⟨t, i, r⟩ := v
    simp only [bdT, bd, not_or, not_and] at hv
    have h0 : i.val ≠ 0 := hv.1.1
    have hlast : t ≠ Fin.last (T + 1) := fun h => hv.2.2 h trivial
    simp only [edgeMark, EndpointPairing.mark, ends, a, b, Pi.add_apply, Pi.single_apply,
      Prod.mk.injEq, Fin.ext_iff]
    have : ¬ (t.val = (Fin.last T).succ.val) := fun h => hlast (Fin.ext (by simpa using h))
    simp only [Fin.val_succ, Fin.val_last] at this
    simp only [Fin.val_castSucc, Fin.val_succ, Fin.val_last, h0, this, false_and,
      and_false, ite_false, zero_add, add_zero]
    exact F2.add_self _
  · simp only [crossing, sum_pair hab, Crosses, ends, col, a, b]
    simp only [Fin.val_castSucc, Fin.val_succ]
    decide

end RectSpacetime

namespace LabelledCycles

variable {ι V : Type*} [DecidableEq V]

/-- **A minimum-weight decoder exists** for any finite graph and boundary (DKLP §5.2): for every
link set `F` a link set `dec F` of least size among those differing from `F` by a relatively
closed set. -/
theorem exists_minDec [Finite ι] [DecidableEq ι] (ends : ι → V × V) (bd : V → Prop) :
    ∃ dec : Finset ι → Finset ι, (∀ F, IsRelClosed ends bd (F ∆ dec F)) ∧
      ∀ F G, IsRelClosed ends bd (F ∆ G) → (dec F).card ≤ G.card := by
  classical
  have := Fintype.ofFinite ι
  have h : ∀ F : Finset ι, ∃ D, IsRelClosed ends bd (F ∆ D) ∧
      ∀ G, IsRelClosed ends bd (F ∆ G) → D.card ≤ G.card := by
    intro F
    obtain ⟨D, hD, hmin⟩ := Finset.exists_min_image
      (univ.filter fun G : Finset ι => IsRelClosed ends bd (F ∆ G)) card
      ⟨F, by simp [IsRelClosed, marks]⟩
    exact ⟨D, (mem_filter.mp hD).2, fun G hG => hmin G (mem_filter.mpr ⟨mem_univ _, hG⟩)⟩
  choose dec h1 h2 using h
  exact ⟨dec, h1, h2⟩

end LabelledCycles

namespace LatticeSurgery.RoughSeam

open SeamReadout

variable (m T : ℕ)

set_option synthInstance.maxSize 1024

/-- The seam row of the rough merge is the row `m` of vertex checks (Gottesman §17.3.3). -/
theorem rowEquiv_eq_inr_iff (x : Fin (2 * m + 1) × Fin (m + 1)) (r : Fin (m + 1)) :
    rowEquiv m x = .inr r ↔ x.1.val = m ∧ x.2 = r := by
  obtain ⟨i, c⟩ := x
  simp only [rowEquiv, Equiv.coe_fn_mk]
  by_cases h : i.val < m
  · simp only [h, dite_true, reduceCtorEq, false_iff, not_and]
    omega
  · by_cases h' : i.val = m
    · simp only [h', dite_true]
      simp
    · simp only [h, h', dite_false]
      simp

/-- **The links of the rough merge as links of the rectangle** (DKLP §3.2, §5.3): the data error
on a horizontal-row site `(r, c)` before round `t` is the horizontal link `(t, r, c)`, on a
vertical-row site `(i, j)` the vertical link `(t, i, j)`; the flip of the report of the check in
row `i`, column `j` in round `t` is the readout link `(t, i, j)`. -/
def labEquiv :
    Lab (RoughQubit m) (Fin (m + 1)) (Old m) T ≃ RectSpacetime.Loc (2 * m + 2) (m + 1) (T + 1) where
  toFun
    | .inl (t, .inl (r, c)) => .inl (t, r, c)
    | .inl (t, .inr (i, j)) => .inr (.inl (t, ⟨i.val, by omega⟩, ⟨j.val, by omega⟩))
    | .inr (t, c) => .inr (.inr (t, ⟨((rowEquiv m).symm c).1.val, by omega⟩,
        ((rowEquiv m).symm c).2))
  invFun
    | .inl (t, r, c) => .inl (t, .inl (r, c))
    | .inr (.inl (t, i, j)) => .inl (t, .inr (⟨i.val, by omega⟩, ⟨j.val, by omega⟩))
    | .inr (.inr (t, i, j)) => .inr (t, rowEquiv m (⟨i.val, by omega⟩, j))
  left_inv l := by
    rcases l with ⟨t, ⟨r, c⟩ | ⟨i, j⟩⟩ | ⟨t, c⟩
    · rfl
    · rfl
    · simp
  right_inv l := by
    rcases l with ⟨t, r, c⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
    · rfl
    · rfl
    · simp

/-- **The vertex map of the rough merge into the rectangle** (DKLP §3.2): the check in row `i`,
column `j` of layer `k` is the vertex `(k, i + 1, j)`; the boundary half-edge of a
horizontal-row site is the rough side it ends on (column `0` above the top row, column `2 m + 2`
below the bottom row). -/
def vtxMap :
    Vtx (RoughQubit m) (Fin (m + 1)) (Old m) T → RectSpacetime.Vtx (2 * m + 2) (m + 1) (T + 1)
  | (k, .inl c) => (k, ⟨((rowEquiv m).symm c).1.val + 1, by omega⟩, ((rowEquiv m).symm c).2)
  | (k, .inr (.inl (r, c))) => (k, if r.val = 0 then 0 else Fin.last _, c)
  | (k, .inr (.inr _)) => (k, 0, 0)

/-- The time-like boundary of the merge in the rectangle (Gottesman §17.3.3; DKLP §6.1): the seam
row (column `m + 1`) of the first layer, whose first outcomes are random, and the whole last
layer, since the last round is noisy. -/
def seamBd : RectSpacetime.Vtx (2 * m + 2) (m + 1) (T + 1) → Prop :=
  RectSpacetime.bdT (fun y => y.1.val = m + 1) fun _ => True

theorem vtxMap_inl (k : Fin (T + 2)) (x : Fin (2 * m + 1) × Fin (m + 1)) :
    vtxMap m T (k, .inl (rowEquiv m x)) = (k, ⟨x.1.val + 1, by omega⟩, x.2) := by
  simp [vtxMap]

/-- **The ends of the rough merge's links are those of the rectangle** (DKLP §3.2, §5.3), up to
the order of the two ends of a horizontal link. -/
theorem ends_labEquiv (l : Lab (RoughQubit m) (Fin (m + 1)) (Old m) T) :
    (vtxMap m T ((graph m).ends l).1 = (RectSpacetime.ends (labEquiv m T l)).1 ∧
        vtxMap m T ((graph m).ends l).2 = (RectSpacetime.ends (labEquiv m T l)).2) ∨
      (vtxMap m T ((graph m).ends l).1 = (RectSpacetime.ends (labEquiv m T l)).2 ∧
        vtxMap m T ((graph m).ends l).2 = (RectSpacetime.ends (labEquiv m T l)).1) := by
  rcases l with ⟨t, ⟨r, c⟩ | ⟨i, j⟩⟩ | ⟨t, c⟩
  · right
    simp only [Graph.ends, graph, e₁, e₂, labEquiv, Equiv.coe_fn_mk, RectSpacetime.ends]
    constructor
    · by_cases h : r.val < 2 * m + 1
      · simp only [h, dite_true, vtx, Option.elim_some, vtxMap_inl]
        simp [Prod.ext_iff, Fin.ext_iff]
      · simp only [h, dite_false, vtx, Option.elim_none, vtxMap]
        have : r.val ≠ 0 := by omega
        simp only [this, ite_false, Prod.ext_iff, Fin.ext_iff, true_and, and_true]
        simp
        omega
    · by_cases h : 1 ≤ r.val
      · simp only [h, dite_true, vtx, Option.elim_some, vtxMap_inl]
        simp [Prod.ext_iff, Fin.ext_iff]
        omega
      · simp only [h, dite_false, vtx, Option.elim_none, vtxMap]
        have : r.val = 0 := by omega
        simp only [this, ite_true, Prod.ext_iff, Fin.ext_iff, true_and, and_true]
        simp [this]
  · left
    simp only [Graph.ends, graph, e₁, e₂, labEquiv, Equiv.coe_fn_mk, RectSpacetime.ends, vtx,
      Option.elim_some, vtxMap_inl]
    constructor <;> simp [Prod.ext_iff, Fin.ext_iff]
  · left
    obtain ⟨x, rfl⟩ := (rowEquiv m).surjective c
    simp only [Graph.ends, labEquiv, Equiv.coe_fn_mk, RectSpacetime.ends, vtxMap_inl,
      Equiv.symm_apply_apply]
    exact ⟨trivial, trivial⟩

/-- **The boundaries agree** (Gottesman §17.3.3; DKLP §3.2, §6.1): a vertex of the merge's graph
is a boundary vertex (half-edge, last layer, seam check of layer `0`) iff its image is a boundary
vertex of the rectangle with the seam boundary `seamBd`. -/
theorem bd_iff_vtxMap (x : Vtx (RoughQubit m) (Fin (m + 1)) (Old m) T) :
    seamBd m T (vtxMap m T x) ↔ bd x := by
  obtain ⟨k, c | q⟩ := x
  · obtain ⟨y, rfl⟩ := (rowEquiv m).surjective c
    obtain ⟨i, j⟩ := y
    rw [vtxMap_inl]
    simp only [seamBd, RectSpacetime.bdT, RectSpacetime.bd, bd, and_true]
    have hi := i.isLt
    constructor
    · rintro ((h | h) | ⟨h0, h⟩ | h0)
      · omega
      · omega
      · refine Or.inr (Or.inr ⟨h0, j, ?_⟩)
        rw [Sum.inl.injEq, rowEquiv_eq_inr_iff]
        exact ⟨show i.val = m by omega, rfl⟩
      · exact Or.inl h0
    · rintro (h | ⟨q, h⟩ | ⟨h0, r, h⟩)
      · exact Or.inr (Or.inr h)
      · cases h
      · rw [Sum.inl.injEq, rowEquiv_eq_inr_iff] at h
        have : i.val = m := h.1
        exact Or.inr (Or.inl ⟨h0, by omega⟩)
  · refine iff_of_true ?_ (Or.inr (Or.inl ⟨q, rfl⟩))
    rcases q with ⟨r, c⟩ | ⟨i, j⟩
    · by_cases h : r.val = 0
      · simp only [vtxMap, h, ite_true, seamBd, RectSpacetime.bdT, RectSpacetime.bd]
        exact Or.inl (Or.inl rfl)
      · simp only [vtxMap, h, ite_false, seamBd, RectSpacetime.bdT, RectSpacetime.bd]
        exact Or.inl (Or.inr (by simp))
    · simp only [vtxMap, seamBd, RectSpacetime.bdT, RectSpacetime.bd]
      exact Or.inl (Or.inl rfl)

theorem vtxMap_inj (a v : Vtx (RoughQubit m) (Fin (m + 1)) (Old m) T) (hv : ¬ bd v)
    (h : vtxMap m T a = vtxMap m T v) : a = v := by
  obtain ⟨k, c | q⟩ := v
  · obtain ⟨y, rfl⟩ := (rowEquiv m).surjective c
    rw [vtxMap_inl] at h
    obtain ⟨k', c' | q'⟩ := a
    · obtain ⟨y', rfl⟩ := (rowEquiv m).surjective c'
      rw [vtxMap_inl] at h
      simp only [Prod.mk.injEq, Fin.ext_iff] at h
      obtain ⟨h1, h2, h3⟩ := h
      have : y' = y := Prod.ext (Fin.ext (by omega)) (Fin.ext h3)
      rw [Fin.ext h1, this]
    · exfalso
      have hy := y.1.isLt
      rcases q' with ⟨r, c⟩ | ⟨i, j⟩
      · by_cases hr : r.val = 0
        · simp only [vtxMap, hr, ite_true, Prod.ext_iff, Fin.ext_iff] at h
          simp at h
        · simp only [vtxMap, hr, ite_false, Prod.ext_iff, Fin.ext_iff] at h
          simp at h
          omega
      · simp only [vtxMap, Prod.ext_iff, Fin.ext_iff] at h
        simp at h
  · exact absurd (Or.inr (Or.inl ⟨q, rfl⟩)) hv

theorem exists_vtxMap (v : RectSpacetime.Vtx (2 * m + 2) (m + 1) (T + 1)) (hv : ¬ seamBd m T v) :
    ∃ x, vtxMap m T x = v := by
  obtain ⟨k, i, j⟩ := v
  simp only [seamBd, RectSpacetime.bdT, RectSpacetime.bd, not_or] at hv
  have h0 : i.val ≠ 0 := hv.1.1
  have hL : i.val ≠ 2 * m + 2 := hv.1.2
  have hi := i.isLt
  refine ⟨(k, .inl (rowEquiv m (⟨i.val - 1, by omega⟩, j))), ?_⟩
  rw [vtxMap_inl]
  simp only [Prod.ext_iff, Fin.ext_iff, true_and, and_true]
  omega

/-- **The spacetime graph of the rough merge is the rectangle with time-like boundaries**
(DKLP §3.2, §5.3, §6.1; Gottesman §17.3.3): a set of links of the merge's graph is relatively
closed iff its image in `RectSpacetime (2 m + 2) (m + 1) (T + 1)` is relatively closed for the
boundary `seamBd` (rough sides, the seam row of layer `0`, the whole last layer). -/
theorem isRelClosed_iff_rect (S : Finset (Lab (RoughQubit m) (Fin (m + 1)) (Old m) T)) :
    IsRelClosed RectSpacetime.ends (seamBd m T) (S.map (labEquiv m T).toEmbedding) ↔
      IsRelClosed (graph m).ends bd S :=
  isRelClosed_map_iff (graph m).ends RectSpacetime.ends bd (seamBd m T) (labEquiv m T)
    (vtxMap m T) (ends_labEquiv m T) (vtxMap_inj m T) (bd_iff_vtxMap m T) (exists_vtxMap m T) S

theorem map_symmDiff {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (A B : Finset α) :
    (A ∆ B).map e.toEmbedding = A.map e.toEmbedding ∆ B.map e.toEmbedding := by
  simp only [map_eq_image]
  exact image_symmDiff A B e.injective

/-- **The library's minimum-cost seam decoder is a minimum-weight decoder of the rectangle**
(DKLP §5.2, §6.1; Gottesman §17.3.3). For every history `h` and seam word `s`, `decode` announces
the parity `bit s'` of an explanation `h'` of the record whose link set differs from that of `h`,
in `RectSpacetime (2 m + 2) (m + 1) (T + 1)`, by a relatively closed set for `seamBd`, and has
least size among all such link sets. -/
theorem exists_decode_rect (h : History (RoughQubit m) (Fin (m + 1)) (Old m) T)
    (s : Fin (m + 1) → F2) :
    ∃ (h' : History (RoughQubit m) (Fin (m + 1)) (Old m) T) (s' : Fin (m + 1) → F2),
      tape (model m) h' s' = tape (model m) h s ∧ decode (model m) (tape (model m) h s) = bit s' ∧
      IsRelClosed RectSpacetime.ends (seamBd m T)
        ((links h).map (labEquiv m T).toEmbedding ∆ (links h').map (labEquiv m T).toEmbedding) ∧
      ∀ G, IsRelClosed RectSpacetime.ends (seamBd m T)
          ((links h).map (labEquiv m T).toEmbedding ∆ G) →
        ((links h').map (labEquiv m T).toEmbedding).card ≤ G.card := by
  classical
  obtain ⟨h', s', ht, hdec, hmin⟩ := exists_decode (M := model m) h s
  refine ⟨h', s', ht, hdec, ?_, fun G hG => ?_⟩
  · rw [← map_symmDiff, isRelClosed_iff_rect]
    exact isRelClosed_of_rep_eq (graph m) fun i c =>
      (((tape_eq_iff _ _ _ _).mp ht) i c).symm
  · set G' := G.map (labEquiv m T).symm.toEmbedding with hG'
    have hGG : G = G'.map (labEquiv m T).toEmbedding := by
      rw [hG', map_map]
      convert (map_refl (s := G)).symm
      ext x
      simp
    rw [hGG, ← map_symmDiff, isRelClosed_iff_rect] at hG
    obtain ⟨u, hu⟩ := exists_rep_eq_of_isRelClosed (graph m) (h := h) (k := histOf G') s
      (by rwa [links_histOf])
    have := hmin (histOf G') u ((tape_eq_iff _ _ _ _).mpr hu)
    rw [cost_histOf, cost_eq_card] at this
    rw [card_map, hGG, card_map]
    exact this

end LatticeSurgery.RoughSeam

namespace SurfaceComputation

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The memory of a merged patch with time-like seam boundaries** (DKLP §3.2, §5.3, §6.1;
Horsman et al. §4). The event `E` in the region `R` implies a logical error (odd crossing of the
first column) of a minimum-weight decoder of at most `d` noisy rounds of a rectangular planar
code with `L ≥ d` columns between its rough sides and `W` rows, `L W ≤ 2 d²`, followed by a
perfect one, where the vertices `first` of the first layer and `last` of the last layer are
time-like boundaries lying at column `≥ d` (for the merged patch: the seam row, at the merge's
first round and at the split's cut), on a copy of its spacetime graph embedded in `R` whose local
faults lie in the global fault path. Structural data only. -/
def IsSeamPatchMemory (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (L W T : ℕ) (first last : Fin (L + 1) × Fin W → Prop) (_ : d ≤ L) (_ : L * W ≤ 2 * d ^ 2)
    (_ : T ≤ d) (_ : ∀ y, first y → d ≤ y.1.val) (_ : ∀ y, last y → d ≤ y.1.val)
    (emb : RectSpacetime.Loc L W T ↪ Loc)
    (dec : Finset (RectSpacetime.Loc L W T) → Finset (RectSpacetime.Loc L W T))
    (loc : Ω → Finset (RectSpacetime.Loc L W T)),
    univ.map emb ⊆ R ∧ (∀ ω, (loc ω).map emb ⊆ path ω) ∧
      (∀ F, IsRelClosed RectSpacetime.ends (RectSpacetime.bdT first last) (F ∆ dec F)) ∧
      (∀ F G, IsRelClosed RectSpacetime.ends (RectSpacetime.bdT first last) (F ∆ G) →
        (dec F).card ≤ G.card) ∧
      ∀ ω, E ω → crossing RectSpacetime.ends RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0

/-- **The old merged-patch memory is the case of no time-like boundary** (DKLP §3.2, §5.3). -/
theorem IsMergedPatchMemory.isSeamPatchMemory {R : Finset Loc} {E : Ω → Prop} {d : ℕ}
    (hm : IsMergedPatchMemory path R E d) : IsSeamPatchMemory path R E d := by
  obtain ⟨L, W, T, hdL, hLW, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
  have hiff : ∀ S, IsRelClosed RectSpacetime.ends
      (RectSpacetime.bdT (L := L) (W := W) (T := T) (fun _ => False) fun _ => False) S ↔
      IsRelClosed RectSpacetime.ends RectSpacetime.bd S := fun S =>
    ⟨fun h v hv => h v fun h' => hv ((RectSpacetime.bdT_bot v).mp h'),
      fun h v hv => h v fun h' => hv ((RectSpacetime.bdT_bot v).mpr h')⟩
  exact ⟨L, W, T, fun _ => False, fun _ => False, hdL, hLW, hT, fun _ h => h.elim,
    fun _ h => h.elim, emb, dec, loc, hR, hloc, fun F => (hiff _).mpr (hsyn F),
    fun F G h => hmin F G ((hiff _).mp h), hE⟩

/-- **The merged-patch memory with seam boundaries is witnessed with the uniform bound** (DKLP
§5.2–5.3 with the relative chains of §3.2 and §6.1), for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`,
`2 e Δ √p < 1`. -/
theorem IsSeamPatchMemory.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsSeamPatchMemory path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  classical
  obtain ⟨L, W, T, first, last, hdL, hLW, hT, hf, hl, emb, dec, loc, hR, hloc, hsyn, hmin,
    hE⟩ := hm
  have h5 := five_le_exp_mul hΔ
  have hr5 : 5 * (2 * Real.sqrt p) < 1 := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
    push_cast at this
    linarith
  have hp1 : p ≤ 1 := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  have w := Witnessed.ofWalkSets RectSpacetime.ends RectSpacetime.ends_ne (D := 5) (by norm_num)
    RectSpacetime.degreeIn_le_six emb hp hp1 (by exact_mod_cast hr5) (ℓ := d) hd loc hloc
    (E := fun ω => crossing RectSpacetime.ends RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0)
    fun ω bad => by
      obtain ⟨C, sub, closed, walk, odd⟩ := exists_relPolygon_of_additive RectSpacetime.ends
        (RectSpacetime.bdT first last) (crossing RectSpacetime.ends RectSpacetime.col 0)
        (fun _ _ hAB => crossing_union RectSpacetime.ends RectSpacetime.col 0 hAB) _
        (fun i _ => RectSpacetime.ends_ne i) (hsyn (loc ω)) bad
      have half := half_weight_of_minCost RectSpacetime.ends (RectSpacetime.bdT first last)
        (fun _ => 1) (hsyn (loc ω))
        (fun G hG => by rw [labelCost_one, labelCost_one]; exact hmin _ G hG) sub closed
      rw [labelCost_one, labelCost_one] at half
      exact ⟨C, walk, RectSpacetime.card_le_of_crossing_bdT hdL hf hl closed odd, half⟩
  refine w.mono hR hE ?_
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) h5 (by omega) hd hr
  have h6 : (Fintype.card (RectSpacetime.Loc L W T) : ℝ) ≤ 6 * (d : ℝ) ^ 3 := by
    exact_mod_cast card_rectLoc_le hLW hT
  calc 2 * (Fintype.card (RectSpacetime.Loc L W T) : ℝ) ≤ 12 * (d : ℝ) ^ 3 := by linarith
    _ ≤ c * (d : ℝ) ^ 3 := by gcongr

end SurfaceComputation

namespace LatticeSurgery.RoughSeam

open SurfaceComputation

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The time-like boundary of a merge followed by its split** (Horsman et al. §3–§4; Gottesman
§17.3.3): the seam row (column `m + 1` of the rectangle of `isRelClosed_iff_rect`) of the
merge's first round, whose outcomes are random, and of the split's cut, after which the seam
checks are no longer measured. -/
def cutRow (m : ℕ) (y : Fin (2 * m + 2 + 1) × Fin (m + 1)) : Prop := y.1.val = m + 1

/-- **The merged patch of the rough merge followed by its split is a merged-patch memory of
distance `m + 1`** (DKLP §3.2, §5.2–5.3, §6.1; Horsman et al. §4). The graph is the spacetime
graph of the rough merge (`isRelClosed_iff_rect`: the rectangle `RectSpacetime (2 m + 2) (m + 1)`
with the seam row of the first layer a time-like boundary), run for `T ≤ m + 1` noisy rounds; at
the split's cut the seam row is a time-like boundary and the inherited checks are read perfectly
(the convention of the seam models). Any minimum-weight decoder for this boundary
(`RectSpacetime.exists_minDec`) whose crossing parity is wrong on the event `E` gives a
merged-patch memory. -/
theorem isSeamPatchMemory {m T : ℕ} (hT : T ≤ m + 1) {R : Finset Loc} {E : Ω → Prop}
    (emb : RectSpacetime.Loc (2 * m + 2) (m + 1) T ↪ Loc)
    (dec : Finset (RectSpacetime.Loc (2 * m + 2) (m + 1) T) →
      Finset (RectSpacetime.Loc (2 * m + 2) (m + 1) T))
    (hsyn : ∀ F, IsRelClosed RectSpacetime.ends (RectSpacetime.bdT (cutRow m) (cutRow m))
      (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed RectSpacetime.ends (RectSpacetime.bdT (cutRow m) (cutRow m))
      (F ∆ G) → (dec F).card ≤ G.card)
    (loc : Ω → Finset (RectSpacetime.Loc (2 * m + 2) (m + 1) T)) (hR : univ.map emb ⊆ R)
    (hloc : ∀ ω, (loc ω).map emb ⊆ path ω)
    (hE : ∀ ω, E ω → crossing RectSpacetime.ends RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0) :
    IsSeamPatchMemory path R E (m + 1) :=
  ⟨2 * m + 2, m + 1, T, cutRow m, cutRow m, by omega, by ring_nf; omega, hT,
    fun _ h => h.ge, fun _ h => h.ge, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩

/-- **The merge's boundary and that of the merge followed by its split differ only in the last
layer** (DKLP §6.1; Horsman et al. §4): away from it both are the rough sides and the seam row of
the first layer. -/
theorem seamBd_iff_cut {m T : ℕ} (x : RectSpacetime.Vtx (2 * m + 2) (m + 1) (T + 1))
    (hx : x.1 ≠ Fin.last (T + 1)) :
    seamBd m T x ↔ RectSpacetime.bdT (cutRow m) (cutRow m) x := by
  simp only [seamBd, RectSpacetime.bdT, cutRow, hx, false_and, or_false]

/-- **A minimum-weight decoder of the merged patch exists** (DKLP §5.2), for the boundary of the
merge followed by its split. -/
theorem exists_minDec_cut (m T : ℕ) :
    ∃ dec : Finset (RectSpacetime.Loc (2 * m + 2) (m + 1) T) →
        Finset (RectSpacetime.Loc (2 * m + 2) (m + 1) T),
      (∀ F, IsRelClosed RectSpacetime.ends (RectSpacetime.bdT (cutRow m) (cutRow m))
        (F ∆ dec F)) ∧
      ∀ F G, IsRelClosed RectSpacetime.ends (RectSpacetime.bdT (cutRow m) (cutRow m))
        (F ∆ G) → (dec F).card ≤ G.card :=
  exists_minDec _ _

end LatticeSurgery.RoughSeam

namespace SurfaceComputation

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The full lattice-surgery CNOT of distance `d` with merged-patch memories with seam
boundaries** (Horsman et al. §4; DKLP §3.2, §5.2–5.3, §6.1, §8): its four seam gadgets
(`IsSurgeryCNOT`), the preparation and readout of the ancilla (planar memories), and the logical
errors of the two merged patches as `IsSeamPatchMemory`, all in regions inside `R`; the CNOT
fails only if one of them fails. Structural data only. -/
def IsSeamSurgeryCNOT (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (Rs Rp Rr Rz Rx : Finset Loc) (Es Ep Er Ez Ex : Ω → Prop),
    IsSurgeryCNOT path Rs Es d ∧ IsPlanarMemory path Rp Ep d ∧ IsPlanarMemory path Rr Er d ∧
      IsSeamPatchMemory path Rz Ez d ∧ IsSeamPatchMemory path Rx Ex d ∧
      Rs ⊆ R ∧ Rp ⊆ R ∧ Rr ⊆ R ∧ Rz ⊆ R ∧ Rx ⊆ R ∧
      ∀ ω, E ω → Es ω ∨ Ep ω ∨ Er ω ∨ Ez ω ∨ Ex ω

/-- `IsMergedSurgeryCNOT` is the case of no time-like boundary (DKLP §3.2, §5.3). -/
theorem IsMergedSurgeryCNOT.isSeamSurgeryCNOT {R : Finset Loc} {E : Ω → Prop} {d : ℕ}
    (hm : IsMergedSurgeryCNOT path R E d) : IsSeamSurgeryCNOT path R E d := by
  obtain ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd, hz, hx, rest⟩ := hm
  exact ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd, hz.isSeamPatchMemory,
    hx.isSeamPatchMemory, rest⟩

/-- **The merged-patch memory hypotheses of `IsFullSurgeryCNOT` are discharged** with seam
boundaries (DKLP §5.2–5.3, §6.1; Horsman et al. §4), for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`,
`2 e Δ √p < 1`. -/
theorem IsSeamSurgeryCNOT.isFullSurgeryCNOT {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ}
    {c p : ℝ} (hm : IsSeamSurgeryCNOT path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    IsFullSurgeryCNOT path R E d c Δ p := by
  obtain ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd, hz, hx, ss, sp, sr, sz, sx,
    hE⟩ := hm
  exact ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd,
    hz.witnessed hd hΔ hc hp hr, hx.witnessed hd hΔ hc hp hr, ss, sp, sr, sz, sx, hE⟩

/-- **The full surgery CNOT with seam-boundary merged-patch memories is witnessed with
`8 · uniformBound c Δ p d`** (DKLP §5.2–5.3; Horsman et al. §4). -/
theorem IsSeamSurgeryCNOT.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsSeamSurgeryCNOT path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (8 * uniformBound c Δ p d) :=
  (hm.isFullSurgeryCNOT hd hΔ hc hp hr).witnessed hd hΔ hc hp hr

end SurfaceComputation

namespace SurfaceComputation.SurgeryFrame

open scoped Classical in
/-- **Threshold theorem for standard lattice-surgery circuits with merged-patch memories derived
from the seam graph** (Gottesman §17.3.5 with DKLP §3.2, §5.2–5.3, §6.1, §6.3, §8; Horsman et al.
§3–§4). The statement of `surface_threshold_standard` with the full surgery CNOT whose merged
patches carry time-like seam boundaries (`IsSeamSurgeryCNOT`, which contains
`IsMergedSurgeryCNOT`) in place of `IsMergedSurgeryCNOT`. -/
theorem surface_threshold_standard_seam {Δ m : ℕ} (hΔ : 10 ≤ Δ) (hm : 8 ≤ m) {c cG p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ {q : ℕ} (S : StdCircuit q Loc Ω), (S.K : ℝ) ≤ cG * N →
          (∀ k, IsGadgetComposite m path (S.region k) (S.toCircuit.fails k) d ∨
            IsSurgeryGadget path (S.region k) (S.toCircuit.fails k) d ∨
            IsSurgeryCNOT path (S.region k) (S.toCircuit.fails k) d ∨
            IsSeamSurgeryCNOT path (S.region k) (S.toCircuit.fails k) d ∨
            IsPlanarGrowth path (S.region k) (S.toCircuit.fails k) d ∨
            Witnessed path (fun _ => p) (S.region k) (S.toCircuit.fails k)
              (uniformBound (m * c) Δ p d)) →
          ∑ ω with S.toCircuit.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_standard hΔ hm hc hcG hp hr
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, hd, hdl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, hd, hdl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise q S hG hgad
  refine hfail path μ hμ noise S hG fun k => ?_
  rcases hgad k with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · refine Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ?_))))
    refine (h.witnessed hd (by omega) hc hp.le hr).mono subset_rfl (fun _ h => h) ?_
    rw [uniformBound_mul]
    have h0 := uniformBound_nonneg (by linarith : (0 : ℝ) ≤ c) d (Δ := Δ) hr
    have h1 : (8 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))

end SurfaceComputation.SurgeryFrame
