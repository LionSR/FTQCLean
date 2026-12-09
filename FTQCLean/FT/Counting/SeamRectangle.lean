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
of the library. See `docs/paper-gaps/dklp_surgery_seams.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace LabelledCycles

variable {ι ι' V V' : Type*} [DecidableEq ι] [DecidableEq ι'] [DecidableEq V] [DecidableEq V']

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
  have key : ∀ a, (Pi.single (φ a) (1 : F2) : V' → F2) (φ v) = Pi.single a 1 v := by
    intro a
    by_cases h : a = v
    · subst h; simp
    · rw [Pi.single_apply, Pi.single_apply, if_neg h, if_neg fun h' => h (hinj a v hv h'.symm)]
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
    split_ifs <;> simp_all <;> omega
  · simp only [crossing, sum_pair hab, Crosses, ends, col, a, b]
    simp

end RectSpacetime
