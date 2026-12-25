/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SeamRectangle
import FTQCLean.FT.Counting.PlanarSpacetimeCode

/-!
# The rectangular spacetime graph is the decoding graph of `planarCode a b`

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2 and §5.3.
`FTQCLean.FT.Counting.PlanarSpacetimeCode` identifies the square spacetime graph with the checks
of `planarCode m m`. This file does the same for the rectangle `RectSpacetime (a + 1) (b + 1) T`
of `FTQCLean.FT.Counting.MergedPatchMemory` (the merged patch, and every layer of a growing patch)
and the code `planarCode a b` (`X`-distance `a + 1`, `Z`-distance `b + 1`).

* `RectSpacetime.dataVec`, `proj`: the data links of a round are the qubits of `planarCode a b`;
  the projection of a set of links onto one round is its net data error.
* `RectSpacetime.sum_marks_eq_syndrome`: **the syndrome map is the relative boundary.** Summed
  over the layers, the parities of a set of links at the interior site of a face are the
  `Z`-syndrome of its projection; `hz_proj_eq_zero`: a set relatively closed for any boundary
  that leaves the interior sites free (`bdT` with no time-like boundary at interior columns, in
  particular the rough sides alone) projects into `ker H_Z`.
* `RectSpacetime.card_le_of_notMem_C_X`: a relatively closed set whose projection is not an
  `X`-stabilizer of `planarCode a b` has at least `a + 1` links.
* `RectSpacetime.dataVec_square`: for `a = b = m` these are the maps of
  `PlanarSpacetimeCode` (the square case).
* `GrowSpacetime.dataVec_layer`, `GrowSpacetime.marks_eq_layer`: **in a growing patch, each layer
  is the planar code of that layer.** The data links active in layer `t` are the qubits of
  `planarCode (Lt t - 1) (Wt t - 1)` placed in the largest rectangle; the parity at an interior
  site of layer `t` is the `Z`-syndrome there of the data links of layer `t` (in the code of
  layer `t`) plus the readout flips leaving and entering it.

**Scope restriction (growth between rounds):** the per-layer identification does not transport
the data error of one layer across the growth CNOTs into the next (the CNOTs carry the old checks
onto the new ones only as spans, `PlanarGrowth.map_span_colInitZ`), so the growth decoder is not
yet a decoder of records of the growing code. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset LabelledCycles Matrix
open scoped symmDiff

namespace RectSpacetime

variable {a b T : ℕ}

/-- The qubits of `planarCode a b` (DKLP §3.2): vertical edges `inl (i, j)`, horizontal edges
`inr (i, j)`. -/
abbrev Qubit (a b : ℕ) := (Fin a × Fin b) ⊕ (Fin (a + 1) × Fin (b + 1))

/-- The `Z`-checks (faces) of `planarCode a b` (DKLP §3.2). -/
abbrev Face (a b : ℕ) := Fin a × Fin (b + 1)

/-- The `Z`-check matrix of `planarCode a b` (DKLP §3.2). -/
abbrev checkZ (a b : ℕ) : Matrix (Face a b) (Qubit a b) F2 :=
  hgpHZ (openRepCheck a)ᵀ (openRepCheck b)ᵀ

/-- The qubit of a data link (DKLP §5.3); readout flips carry no qubit. -/
def dataVec : Loc (a + 1) (b + 1) T → Qubit a b → F2
  | .inl (_, i, j) => Pi.single (.inr (i, j)) 1
  | .inr (.inl (_, i, j)) => Pi.single (.inl (i, j)) 1
  | .inr (.inr _) => 0

/-- The projection of a set of links onto one round: the net data error (DKLP §5.3). -/
def proj (S : Finset (Loc (a + 1) (b + 1) T)) : Qubit a b → F2 := ∑ i ∈ S, dataVec i

/-- The interior site of the face `(i, j)` in layer `k` (DKLP §3.2). -/
def faceVtx (k : Fin (T + 1)) (f : Face a b) : Vtx (a + 1) (b + 1) T :=
  (k, ⟨f.1.val + 1, by omega⟩, f.2)

/-- One link: summed over the layers, its marks at a face are its `Z`-syndrome there
(DKLP §3.2, §5.3). -/
theorem sum_edgeMark_eq (l : Loc (a + 1) (b + 1) T) (f : Face a b) :
    ∑ k, edgeMark ends l (faceVtx k f) = (checkZ a b *ᵥ dataVec l) f := by
  obtain ⟨x, y⟩ := f
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
  · simp only [dataVec, mulVec_single_one, col_apply, checkZ, hgpHZ_apply_inr, transpose_apply,
      openRepCheck, of_apply]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply, Pi.single_apply,
      Prod.ext_iff, sum_add_distrib]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases hb : y = j
    · subst hb
      simp only [↓reduceIte, Fin.ext_iff, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | rfl | (exfalso; omega)
    · simp [hb]
  · simp only [dataVec, mulVec_single_one, col_apply, checkZ, hgpHZ_apply_inl, transpose_apply,
      openRepCheck, of_apply]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply, Pi.single_apply,
      Prod.ext_iff, sum_add_distrib]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    simp only [Fin.ext_iff]
    split_ifs <;> first | rfl | (exfalso; omega)
  · simp only [dataVec, mulVec_zero, Pi.zero_apply]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, Pi.add_apply, Pi.single_apply,
      Prod.ext_iff, sum_add_distrib]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    split_ifs <;> rfl

/-- **The syndrome map is the relative boundary** (DKLP §3.2, §5.3). Summed over the layers, the
parities of a set of links at the interior site of a face are the `Z`-syndrome of its
projection. -/
theorem sum_marks_eq_syndrome (S : Finset (Loc (a + 1) (b + 1) T)) (f : Face a b) :
    ∑ k, marks ends S (faceVtx k f) = (checkZ a b *ᵥ proj S) f := by
  simp only [marks, Finset.sum_apply, proj, mulVec_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ => sum_edgeMark_eq l f

/-- A set relatively closed for a boundary that leaves every interior site free projects into
`ker H_Z` (DKLP §3.2). -/
theorem hz_proj_eq_zero {bd' : Vtx (a + 1) (b + 1) T → Prop}
    (hbd : ∀ k (f : Face a b), ¬ bd' (faceVtx k f)) {S : Finset (Loc (a + 1) (b + 1) T)}
    (closed : IsRelClosed ends bd' S) : checkZ a b *ᵥ proj S = 0 := by
  funext f
  rw [← sum_marks_eq_syndrome]
  exact sum_eq_zero fun k _ => closed _ (hbd k f)

/-- The rough sides leave the interior sites free (DKLP §3.2). -/
theorem not_bd_faceVtx (k : Fin (T + 1)) (f : Face a b) : ¬ bd (faceVtx k f) := by
  simp only [bd, faceVtx]
  omega

theorem proj_union {A B : Finset (Loc (a + 1) (b + 1) T)} (h : Disjoint A B) :
    proj (A ∪ B) = proj A + proj B :=
  sum_union h

/-- The net data error has weight at most the number of links (DKLP §5.3). -/
theorem hammingNorm_proj_le (S : Finset (Loc (a + 1) (b + 1) T)) :
    hammingNorm (proj S) ≤ S.card := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [proj]
  | insert l S hl ih =>
    rw [proj, sum_insert hl, card_insert_of_notMem hl]
    refine (hammingNorm_add_le _ _).trans (by
      have : hammingNorm (dataVec l) ≤ 1 := by
        rcases l with _ | _ | _
        · exact (hammingNorm_single _ one_ne_zero).le
        · exact (hammingNorm_single _ one_ne_zero).le
        · simp [dataVec]
      have : hammingNorm (∑ i ∈ S, dataVec i) ≤ S.card := ih
      omega)

/-- **Distance on the library's code** (DKLP §3.2). A set of links, relatively closed for a
boundary leaving every interior site free, whose projection is not an `X`-stabilizer of
`planarCode a b` has at least `a + 1` links. -/
theorem card_le_of_notMem_C_X {bd' : Vtx (a + 1) (b + 1) T → Prop}
    (hbd : ∀ k (f : Face a b), ¬ bd' (faceVtx k f)) {S : Finset (Loc (a + 1) (b + 1) T)}
    (closed : IsRelClosed ends bd' S) (h : proj S ∉ (planarCode a b).C_X) : a + 1 ≤ S.card := by
  have hd : (planarCode a b).XDistGE (a + 1) :=
    CSSCode.le_xDistance_iff.mp (by rw [xDistance_planarCode])
  by_contra hlt
  push Not at hlt
  refine h (hd _ ?_ ((hammingNorm_proj_le S).trans_lt hlt))
  rw [planarCode, CSSCode.hgp, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck]
  exact hz_proj_eq_zero hbd closed

/-- The square case is the map of `FTQCLean.FT.Counting.PlanarSpacetimeCode` (DKLP §3.2). -/
theorem dataVec_square {m : ℕ} (l : Loc (m + 1) (m + 1) T) :
    dataVec l = PlanarSpacetime.dataVec l := by
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;> rfl

end RectSpacetime

namespace RectSpacetime

variable {a b T : ℕ}

/-- The round of a link (DKLP §5.3): the layer of a data error, or the round of a readout flip. -/
def round : Loc (a + 1) (b + 1) T → Fin T
  | .inl (t, _, _) => t
  | .inr (.inl (t, _, _)) => t
  | .inr (.inr (t, _, _)) => t

/-- The marks of a readout flip at the interior site of a face (DKLP §5.3): one in the layer of
its round and one in the next, at its own site; data links have none. -/
def flipMark : Loc (a + 1) (b + 1) T → Fin (T + 1) → Face a b → F2
  | .inl _ => fun _ _ => 0
  | .inr (.inl _) => fun _ _ => 0
  | .inr (.inr (t, i, j)) => fun k f =>
      (if t.castSucc = k ∧ (i, j) = f then 1 else 0) + (if t.succ = k ∧ (i, j) = f then 1 else 0)

/-- **One link, one layer** (DKLP §5.3): the mark of a link at the interior site of a face in
layer `k` is its `Z`-syndrome at that face if it is a data error of layer `k`, plus its readout
marks. -/
theorem edgeMark_faceVtx (l : Loc (a + 1) (b + 1) T) (k : Fin (T + 1)) (f : Face a b) :
    edgeMark ends l (faceVtx k f) =
      (if (round l).castSucc = k then (checkZ a b *ᵥ dataVec l) f else 0) + flipMark l k f := by
  have hs := sum_edgeMark_eq l f
  obtain ⟨x, y⟩ := f
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
  · rw [← hs]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, round, flipMark, Pi.add_apply,
      Pi.single_apply, Prod.ext_iff, sum_add_distrib, add_zero]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases hk : t.castSucc = k
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · rw [← hs]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, round, flipMark, Pi.add_apply,
      Pi.single_apply, Prod.ext_iff, sum_add_distrib, add_zero]
    simp only [ite_and, sum_ite_eq', mem_univ, ↓reduceIte]
    by_cases hk : t.castSucc = k
    · subst hk; simp
    · simp [hk, Ne.symm hk]
  · simp only [dataVec, mulVec_zero, Pi.zero_apply, ite_self, zero_add]
    simp only [edgeMark, EndpointPairing.mark, ends, faceVtx, flipMark, Pi.add_apply,
      Pi.single_apply, Prod.ext_iff, Fin.ext_iff]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | rfl | (exfalso; omega)

/-- **Each layer reads the planar code** (DKLP §3.2, §5.3): the parity of a set of links at the
interior site of a face in layer `k` is the `Z`-syndrome there of its data errors of layer `k`,
plus the readout flips of that site in the rounds ending and starting at layer `k`. -/
theorem marks_faceVtx (S : Finset (Loc (a + 1) (b + 1) T)) (k : Fin (T + 1)) (f : Face a b) :
    marks ends S (faceVtx k f) =
      (checkZ a b *ᵥ ∑ l ∈ S with (round l).castSucc = k, dataVec l) f +
        ∑ l ∈ S, flipMark l k f := by
  simp only [marks, Finset.sum_apply, edgeMark_faceVtx, sum_add_distrib, mulVec_sum,
    Finset.sum_apply, sum_filter]
  congr 1
  refine sum_congr rfl fun l _ => ?_
  split_ifs <;> simp

end RectSpacetime

namespace RectSpacetime

variable {a b a' b' T : ℕ}

/-- The qubits of the smaller planar code `planarCode a' b'` placed in `planarCode a b` (DKLP
§8.3: the patch before it grows), at the same coordinates. -/
def embQ (ha : a' ≤ a) (hb : b' ≤ b) : Qubit a' b' → Qubit a b
  | .inl (i, j) => .inl (Fin.castLE ha i, Fin.castLE hb j)
  | .inr (i, j) => .inr (Fin.castLE (by omega) i, Fin.castLE (by omega) j)

/-- The faces of the smaller planar code placed in the larger one (DKLP §8.3). -/
def embF (ha : a' ≤ a) (hb : b' ≤ b) (f : Face a' b') : Face a b :=
  (Fin.castLE ha f.1, Fin.castLE (by omega) f.2)

theorem embQ_injective (ha : a' ≤ a) (hb : b' ≤ b) : Function.Injective (embQ ha hb) := by
  rintro (⟨i, j⟩ | ⟨i, j⟩) (⟨i', j'⟩ | ⟨i', j'⟩) h
  · simp only [embQ, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
    rw [Fin.ext h.1, Fin.ext h.2]
  · simp [embQ] at h
  · simp [embQ] at h
  · simp only [embQ, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castLE] at h
    rw [Fin.ext h.1, Fin.ext h.2]

/-- The checks of the smaller code are the rows of the larger one restricted to its qubits
(DKLP §3.2, §8.3). -/
theorem checkZ_embF_embQ (ha : a' ≤ a) (hb : b' ≤ b) (f : Face a' b') (q : Qubit a' b') :
    checkZ a b (embF ha hb f) (embQ ha hb q) = checkZ a' b' f q := by
  obtain ⟨x, y⟩ := f
  rcases q with ⟨i, j⟩ | ⟨i, j⟩ <;>
    simp [embF, embQ, checkZ, openRepCheck, Function.swap, Fin.ext_iff]

/-- **The syndrome of the smaller code** (DKLP §3.2, §8.3): on a data error supported on the
qubits of the smaller code, the syndrome of the larger code at a face of the smaller one is the
syndrome of the smaller code. -/
theorem checkZ_mulVec_embF (ha : a' ≤ a) (hb : b' ≤ b) (v : Qubit a b → F2)
    (hv : ∀ q, q ∉ Set.range (embQ ha hb) → v q = 0) (f : Face a' b') :
    (checkZ a b *ᵥ v) (embF ha hb f) = (checkZ a' b' *ᵥ (v ∘ embQ ha hb)) f := by
  simp only [mulVec, dotProduct, Function.comp_apply]
  refine (Fintype.sum_of_injective (embQ ha hb) (embQ_injective ha hb) _ _
    (fun q hq => by rw [hv q hq, mul_zero]) fun q => ?_).symm
  rw [checkZ_embF_embQ]

end RectSpacetime

namespace GrowSpacetime

open RectSpacetime

variable {a b T : ℕ} {A B : ℕ → ℕ}

/-- The data error of round `t` of a set of active links, in the largest rectangle (DKLP §5.3,
§8.3). -/
def layerVec (t : Fin T)
    (S : Finset (GrowSpacetime.Loc (a + 1) (b + 1) T (fun s => A s + 1) (fun s => B s + 1))) :
    Qubit a b → F2 :=
  ∑ l ∈ S.map (Function.Embedding.subtype _) with RectSpacetime.round l = t, dataVec l

/-- The data error of an active link of round `t` lies on the qubits of the code of that round
(DKLP §8.3). -/
theorem dataVec_active (t : Fin T) (ha : A t ≤ a) (hb : B t ≤ b)
    (l : GrowSpacetime.Loc (a + 1) (b + 1) T (fun s => A s + 1) (fun s => B s + 1))
    (hl : RectSpacetime.round l.val = t) (q : Qubit a b) (hq : q ∉ Set.range (embQ ha hb)) :
    dataVec l.val q = 0 := by
  obtain ⟨l, hact⟩ := l
  rcases l with ⟨s, i, j⟩ | ⟨s, i, j⟩ | ⟨s, i, j⟩
  · simp only [RectSpacetime.round] at hl
    subst hl
    simp only [Active] at hact
    simp only [dataVec, Pi.single_apply]
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hq
    subst h
    exact ⟨.inr (⟨i.val, by omega⟩, ⟨j.val, by omega⟩), by simp [embQ]⟩
  · simp only [RectSpacetime.round] at hl
    subst hl
    simp only [Active] at hact
    simp only [dataVec, Pi.single_apply]
    refine ite_eq_right_iff.mpr fun h => absurd ?_ hq
    subst h
    exact ⟨.inl (⟨i.val, by omega⟩, ⟨j.val, by omega⟩), by simp [embQ]⟩
  · rfl

/-- **Each layer of a growing patch reads the planar code of that layer** (DKLP §3.2, §5.3,
§8.3). In round `t` the patch is `planarCode (A t) (B t)` (with `A t + 1` columns between its
rough sides and `B t + 1` rows) placed in the largest rectangle. The parity of a set of active
links at the interior site of a face of that code in layer `t` is the `Z`-syndrome, in the code
of round `t`, of its data errors of round `t`, plus the readout flips of that site in the rounds
ending and starting at layer `t`. -/
theorem marks_eq_layer (t : Fin T) (ha : A t ≤ a) (hb : B t ≤ b)
    (S : Finset (GrowSpacetime.Loc (a + 1) (b + 1) T (fun s => A s + 1) (fun s => B s + 1)))
    (f : Face (A t) (B t)) :
    marks (GrowSpacetime.ends _ _) S (faceVtx t.castSucc (embF ha hb f)) =
      (checkZ (A t) (B t) *ᵥ (layerVec t S ∘ embQ ha hb)) f +
        ∑ l ∈ S, flipMark l.val t.castSucc (embF ha hb f) := by
  have hm : marks (GrowSpacetime.ends _ _) S (faceVtx t.castSucc (embF ha hb f)) =
      marks RectSpacetime.ends (S.map (Function.Embedding.subtype _))
        (faceVtx t.castSucc (embF ha hb f)) := by
    simp only [marks, Finset.sum_apply, sum_map, Function.Embedding.subtype_apply]
    rfl
  rw [hm, marks_faceVtx, sum_map]
  simp only [Function.Embedding.subtype_apply, Fin.castSucc_inj]
  congr 1
  refine checkZ_mulVec_embF ha hb _ (fun q hq => ?_) f
  simp only [Finset.sum_apply]
  refine sum_eq_zero fun l hl => ?_
  obtain ⟨hl, hr⟩ := mem_filter.mp hl
  obtain ⟨l', -, rfl⟩ := mem_map.mp hl
  exact dataVec_active t ha hb l' hr q hq

end GrowSpacetime
