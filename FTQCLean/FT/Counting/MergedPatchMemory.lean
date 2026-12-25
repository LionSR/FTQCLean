/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SurgeryCNOTGadget

/-!
# The memory of a merged patch and the full surgery CNOT without a memory hypothesis

`SurfaceComputation.IsFullSurgeryCNOT` (`FTQCLean.FT.Counting.SurgeryCNOTGadget`) admits the
logical errors of the two merged patches of the lattice-surgery CNOT (Horsman et al.,
arXiv:1111.4022, §4) only as gadgets *witnessed by hypothesis*. This file proves those witnesses.

The merged patch of two distance-`d` planar patches is a planar code on a rectangle with two
rough and two smooth sides (Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §3.2, the
rectangular case of Fig. 4), of size `d × 2d`. Its phenomenological spacetime graph
(`RectSpacetime.ends`, DKLP §5.3, `T` noisy rounds and a perfect one) has `L` columns between the
rough sides and `W` rows; a logical string of the merged patch is a relative chain joining the
two rough sides, and such a chain crosses every column.

* `RectSpacetime.card_le_of_crossing`: **distance.** A relatively closed set of links crossing
  the first column an odd number of times has at least `L` links (DKLP §3.2, §5.3).
* `RectSpacetime.card_loc_le`: the graph has at most `3 T L W` links, so at most `6 d³` for the
  merged `d × 2d` patch with `T ≤ d`.
* `SurfaceComputation.ScaledDecodingGadget`, `ScaledDecodingGadget.witnessed`: the decoding-graph
  gadget of `DecodingGadget` with the link budget `3 d³` replaced by a parameter `B d³`; witnessed
  with `uniformBound c Δ p d` for `c ≥ 3 B`. `DecodingGadget.toScaled` and
  `DecodingGadget.witnessed_of_scaled` recover the old statement (`B = 3`, `c ≥ 9`).
* `SurfaceComputation.IsMergedPatchMemory`: the memory gadget of a rectangle with `d ≤ L`,
  `L W ≤ 2 d²`, `T ≤ d` (structural data only); `IsMergedPatchMemory.witnessed` (`Δ ≥ 2`,
  `c ≥ 12`) and `IsMergedPatchMemory.scaledDecodingGadget` (a scaled decoding gadget with
  `B = 6`).
* `SurfaceComputation.IsMergedSurgeryCNOT`: the full surgery CNOT with the merged-patch memories
  as `IsMergedPatchMemory`; `IsMergedSurgeryCNOT.isFullSurgeryCNOT`,
  `IsMergedSurgeryCNOT.witnessed` (`8 · uniformBound c Δ p d`), and
  `surface_threshold_surgery_merged`: the threshold theorem of `surface_threshold_surgery_full`
  with **no merged-patch memory hypothesis**.

**Scope restriction (merged patch as a rectangle):** the decoding graph of the merged patch is
defined here from the geometry of the rectangular planar code (DKLP §3.2), as for the square
patch in `FTQCLean.FT.Counting.PlanarSpacetimePathThreshold`; it is not derived from the seam
readout models of `FTQCLean.FT.Counting.SeamReadoutGraph` (whose observable is the seam parity),
and its first and last rounds are perfect (the convention of the seam models: boundary rounds
belong to the neighbouring gadget). See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace RectSpacetime

variable {L W T : ℕ}

/-- Fault locations of the rectangular planar code (DKLP §3.2, §5.3): horizontal data links
`(t, i, j)` between columns `i` and `i + 1` of row `j`; vertical data links `(t, i, j)` in the
interior column `i + 1` between rows `j` and `j + 1`; readout flips `(t, i, j)` at the interior
site of column `i + 1` and row `j`. There are `L` columns of horizontal links and `W` rows. -/
abbrev Loc (L W T : ℕ) :=
  (Fin T × Fin L × Fin W) ⊕ (Fin T × Fin (L - 1) × Fin (W - 1)) ⊕ (Fin T × Fin (L - 1) × Fin W)

/-- Vertices (DKLP §5.3): (layer, column, row); the columns `0` and `L` are the rough sides. -/
abbrev Vtx (L W T : ℕ) := Fin (T + 1) × Fin (L + 1) × Fin W

/-- The two vertices joined by a fault location (DKLP §5.3, Fig. 4 for a rectangle). -/
def ends : Loc L W T → Vtx L W T × Vtx L W T
  | .inl (t, i, j) => ((t.castSucc, i.castSucc, j), (t.castSucc, i.succ, j))
  | .inr (.inl (t, i, j)) => ((t.castSucc, ⟨i + 1, by omega⟩, ⟨j, by omega⟩),
      (t.castSucc, ⟨i + 1, by omega⟩, ⟨j + 1, by omega⟩))
  | .inr (.inr (t, i, j)) => ((t.castSucc, ⟨i + 1, by omega⟩, j), (t.succ, ⟨i + 1, by omega⟩, j))

/-- The rough sides (DKLP §3.2): the vertices of the columns `0` and `L`. -/
def bd (x : Vtx L W T) : Prop := x.2.1.val = 0 ∨ x.2.1.val = L

/-- The column of a vertex. -/
def col (x : Vtx L W T) : ℕ := x.2.1.val

/-- Every link of the rectangular spacetime graph joins two distinct vertices (DKLP §5.3). -/
theorem ends_ne (i : Loc L W T) : (ends i).1 ≠ (ends i).2 := by
  rcases i with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;> intro h <;>
    simp [ends, Prod.ext_iff, Fin.ext_iff] at h

/-- The type of a link (DKLP §5.3): horizontal, vertical, or temporal. -/
def linkType : Loc L W T → Fin 3
  | .inl _ => 0
  | .inr (.inl _) => 1
  | .inr (.inr _) => 2

/-- Links of one type are determined by their first end (DKLP §5.3, degree count). -/
theorem fst_inj (x y : Loc L W T) (hty : linkType x = linkType y)
    (h : (ends x).1 = (ends y).1) : x = y := by
  rcases x with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;>
    rcases y with ⟨t', i', j'⟩ | ⟨t', i', j'⟩ | ⟨t', i', j'⟩
  all_goals first
    | (simp [linkType] at hty; done)
    | (simp [ends, Prod.ext_iff, Fin.ext_iff] at h; simp [Fin.ext_iff]; omega)

/-- Links of one type are determined by their second end (DKLP §5.3, degree count). -/
theorem snd_inj (x y : Loc L W T) (hty : linkType x = linkType y)
    (h : (ends x).2 = (ends y).2) : x = y := by
  rcases x with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;>
    rcases y with ⟨t', i', j'⟩ | ⟨t', i', j'⟩ | ⟨t', i', j'⟩
  all_goals first
    | (simp [linkType] at hty; done)
    | (simp [ends, Prod.ext_iff, Fin.ext_iff] at h; simp [Fin.ext_iff]; omega)

/-- Every vertex meets at most six links (DKLP §5.3: the cubic lattice). -/
theorem degreeIn_le_six (x : Vtx L W T) : degreeIn ends (univ : Finset (Loc L W T)) x ≤ 6 :=
  degreeIn_le_of_type ends univ linkType fst_inj snd_inj x

/-- A link changes the column by at most one (DKLP §3.2). -/
theorem col_adj (i : Loc L W T) :
    col (ends i).1 ≤ col (ends i).2 + 1 ∧ col (ends i).2 ≤ col (ends i).1 + 1 := by
  rcases i with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩
  · simp only [col, ends, Fin.val_castSucc, Fin.val_succ]; omega
  · simp [col, ends]
  · simp [col, ends]

/-- **Distance of the merged patch** (DKLP §3.2, §5.3). A relatively closed set of links of the
rectangular spacetime graph crossing the first column an odd number of times (a logical string
joining the two rough sides, possibly through time) has at least `L` links. -/
theorem card_le_of_crossing {S : Finset (Loc L W T)} (closed : IsRelClosed ends bd S)
    (odd : crossing ends col 0 S ≠ 0) : L ≤ S.card :=
  card_le_of_cut_parity ends bd col col_adj (fun x h0 hL hb => by
    simp only [col] at h0 hL
    rcases hb with hb | hb <;> omega) closed odd

/-- The number of links of the rectangular spacetime graph (DKLP §5.3). -/
theorem card_loc :
    Fintype.card (Loc L W T) = T * (L * W + (L - 1) * (W - 1) + (L - 1) * W) := by
  simp [Loc, Fintype.card_sum, Fintype.card_prod]
  ring

/-- At most `3 T L W` links (DKLP §5.3). -/
theorem card_loc_le : Fintype.card (Loc L W T) ≤ 3 * T * L * W := by
  rw [card_loc]
  have h1 : (L - 1) * (W - 1) ≤ L * W := Nat.mul_le_mul (Nat.sub_le L 1) (Nat.sub_le W 1)
  have h2 : (L - 1) * W ≤ L * W := Nat.mul_le_mul_right W (Nat.sub_le L 1)
  calc T * (L * W + (L - 1) * (W - 1) + (L - 1) * W) ≤ T * (3 * (L * W)) :=
        Nat.mul_le_mul_left T (by omega)
    _ = 3 * T * L * W := by ring

/-- The square case is the planar spacetime graph of DKLP Fig. 4
(`FTQCLean.FT.Counting.PlanarSpacetimePathThreshold`). -/
theorem ends_square (i : Loc L L T) : ends i = PlanarSpacetime.ends i := by
  rcases i with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;> rfl

end RectSpacetime

namespace SurfaceComputation

/-! ### Decoding-graph gadgets with a link budget `B d³` -/

section Scaled

variable {Loc Ω : Type*} [DecidableEq Loc]

/-- **A decoding-graph gadget with link budget `B d³`** (DKLP §3.2, §5.2–5.3, §6.1–6.3): the data
of `DecodingGadget` with the bound `3 d³` on the number of labels replaced by `B d³`. -/
structure ScaledDecodingGadget (B : ℕ) (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop)
    (d : ℕ) where
  /-- The labels (fault locations) of the decoding graph. -/
  Lab : Type
  /-- The vertices (detectors and boundary vertices) of the decoding graph. -/
  Vtx : Type
  [instFintypeLab : Fintype Lab]
  [instDecEqLab : DecidableEq Lab]
  [instFintypeVtx : Fintype Vtx]
  [instDecEqVtx : DecidableEq Vtx]
  /-- The two ends of each label. -/
  ends : Lab → Vtx × Vtx
  ends_ne : ∀ i, (ends i).1 ≠ (ends i).2
  degree_le : ∀ x, degreeIn ends univ x ≤ 6
  card_le : Fintype.card Lab ≤ B * d ^ 3
  one_le : 1 ≤ d
  /-- The boundary vertices (no check). -/
  bd : Vtx → Prop
  /-- The logical observable of a residual. -/
  obs : Finset Lab → F2
  obs_union : ∀ A B, Disjoint A B → obs (A ∪ B) = obs A + obs B
  distance : ∀ C, IsRelClosed ends bd C → obs C ≠ 0 → d ≤ C.card
  /-- The decoder. -/
  dec : Finset Lab → Finset Lab
  dec_syndrome : ∀ F, IsRelClosed ends bd (F ∆ dec F)
  dec_min : ∀ F G, IsRelClosed ends bd (F ∆ G) → (dec F).card ≤ G.card
  /-- The physical locations whose faults flip each label. -/
  src : Lab → Finset Loc
  src_card : ∀ s, (src s).card ≤ 2
  src_mult : ∀ l, #(univ.filter fun s => l ∈ src s) ≤ 1
  src_sub : ∀ s, src s ⊆ R
  /-- The flipped labels of a run. -/
  loc : Ω → Finset Lab
  loc_faulty : ∀ ω, ∀ s ∈ loc ω, ∃ l ∈ src s, l ∈ path ω
  fails : ∀ ω, E ω → obs (loc ω ∆ dec (loc ω)) ≠ 0

attribute [instance] ScaledDecodingGadget.instFintypeLab ScaledDecodingGadget.instDecEqLab
  ScaledDecodingGadget.instFintypeVtx ScaledDecodingGadget.instDecEqVtx

variable {path : Ω → Finset Loc}

/-- The link-count comparison at the doubled rate `2 p` with budget `B d³` (DKLP §6.3). -/
theorem two_mul_card_sqrt_le_scaled {V c : ℝ} {B d : ℕ} (hV0 : 0 ≤ V)
    (hV : V ≤ B * (d : ℝ) ^ 3) (hc : 3 * (B : ℝ) ≤ c) (p : ℝ) :
    2 * V * Real.sqrt (2 * p) ≤ c * (d : ℝ) ^ 3 * Real.sqrt p := by
  have hs := sqrt_two_mul_le p
  have hp := Real.sqrt_nonneg p
  have hd : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  calc 2 * V * Real.sqrt (2 * p) ≤ 2 * V * (3 / 2 * Real.sqrt p) := by gcongr
    _ ≤ 2 * (B * (d : ℝ) ^ 3) * (3 / 2 * Real.sqrt p) := by gcongr
    _ = 3 * B * (d : ℝ) ^ 3 * Real.sqrt p := by ring
    _ ≤ c * (d : ℝ) ^ 3 * Real.sqrt p := by gcongr

/-- **A decoding-graph gadget with link budget `B d³` is witnessed with the uniform bound**
(DKLP §5.2–5.3 with the relative chains of §3.2 and §6.1), for `Δ ≥ 3` and `c ≥ 3 B`. -/
theorem ScaledDecodingGadget.witnessed {B : ℕ} {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ}
    {c p : ℝ} (G : ScaledDecodingGadget B path R E d) (hΔ : 3 ≤ Δ) (hc : 3 * (B : ℝ) ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  classical
  have hr5 := rate_five_two_lt hΔ hr
  have hE : ∀ ω, E ω → ∃ C, IsWalkSet G.ends C ∧ d ≤ C.card ∧
      C.card ≤ 2 * (C ∩ G.loc ω).card := by
    intro ω bad
    obtain ⟨C, sub, closed, walk, hC⟩ := exists_relPolygon_of_additive G.ends G.bd G.obs
      G.obs_union _ (fun i _ => G.ends_ne i) (G.dec_syndrome (G.loc ω)) (G.fails ω bad)
    have half := half_weight_of_minCost G.ends G.bd (fun _ => 1) (G.dec_syndrome (G.loc ω))
      (fun H hH => by rw [labelCost_one, labelCost_one]; exact G.dec_min _ H hH) sub closed
    rw [labelCost_one, labelCost_one] at half
    exact ⟨C, walk, G.distance C closed hC, half⟩
  have w := Witnessed.ofWalkSetsSources (path := path) G.ends G.ends_ne (D := 5)
    (by norm_num) G.degree_le G.src (k := 2) (m := 1) le_rfl G.src_card G.src_mult hp
    (le_one_of_rate_two hp hr5) (by rw [rate_two_eq]; exact hr5) G.one_le G.loc G.loc_faulty hE
  rw [rate_two_eq] at w
  have hB : (0 : ℝ) ≤ B := Nat.cast_nonneg B
  refine w.mono (fun l hl => ?_) (fun _ h => h) ?_
  · obtain ⟨s, -, hs⟩ := mem_biUnion.mp hl
    exact G.src_sub s hs
  · refine walkBound_le_uniformBound_of_sqrt (by linarith) (by norm_num) (by omega) G.one_le
      (five_sqrt_two_mul_le hΔ p) (two_mul_card_sqrt_le_scaled (by positivity) ?_ hc p) hr
    exact_mod_cast G.card_le

/-- A decoding-graph gadget is a scaled one with `B = 3` (DKLP §5.2–5.3). -/
def DecodingGadget.toScaled {R : Finset Loc} {E : Ω → Prop} {d : ℕ}
    (G : DecodingGadget path R E d) : ScaledDecodingGadget 3 path R E d where
  Lab := G.Lab
  Vtx := G.Vtx
  ends := G.ends
  ends_ne := G.ends_ne
  degree_le := G.degree_le
  card_le := G.card_le
  one_le := G.one_le
  bd := G.bd
  obs := G.obs
  obs_union := G.obs_union
  distance := G.distance
  dec := G.dec
  dec_syndrome := G.dec_syndrome
  dec_min := G.dec_min
  src := G.src
  src_card := G.src_card
  src_mult := G.src_mult
  src_sub := G.src_sub
  loc := G.loc
  loc_faulty := G.loc_faulty
  fails := G.fails

/-- **The statement of `DecodingGadget.witnessed` as a corollary of the scaled one** (DKLP
§5.2–5.3): `B = 3`, `Δ ≥ 3`, `c ≥ 9`. -/
theorem DecodingGadget.witnessed_of_scaled {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (G : DecodingGadget path R E d) (hΔ : 3 ≤ Δ) (hc : 9 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) :=
  G.toScaled.witnessed hΔ (by norm_num; linarith) hp hr

end Scaled

/-! ### The merged-patch memory -/

section Merged

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The memory of a merged patch of distance `d`** (DKLP §3.2, §5.3; Horsman et al. §4: the
`d × 2d` patch formed by a merge). The event `E` in the region `R` implies a logical error of a
minimum-weight decoder of at most `d` noisy rounds of a rectangular planar code with `L ≥ d`
columns between its rough sides and `W` rows, `L W ≤ 2 d²` (either orientation of `d × 2d`),
followed by a perfect one, on a copy of its spacetime graph embedded in `R` whose local faults lie
in the global fault path. Structural data only. -/
def IsMergedPatchMemory (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) :
    Prop :=
  ∃ (L W T : ℕ) (_ : d ≤ L) (_ : L * W ≤ 2 * d ^ 2) (_ : T ≤ d)
    (emb : RectSpacetime.Loc L W T ↪ Loc)
    (dec : Finset (RectSpacetime.Loc L W T) → Finset (RectSpacetime.Loc L W T))
    (loc : Ω → Finset (RectSpacetime.Loc L W T)),
    univ.map emb ⊆ R ∧ (∀ ω, (loc ω).map emb ⊆ path ω) ∧
      (∀ F, IsRelClosed RectSpacetime.ends RectSpacetime.bd (F ∆ dec F)) ∧
      (∀ F G, IsRelClosed RectSpacetime.ends RectSpacetime.bd (F ∆ G) →
        (dec F).card ≤ G.card) ∧
      ∀ ω, E ω → crossing RectSpacetime.ends RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0

/-- The link count of a merged patch: at most `6 d³` (DKLP §5.3). -/
theorem card_rectLoc_le {d L W T : ℕ} (hLW : L * W ≤ 2 * d ^ 2) (hT : T ≤ d) :
    Fintype.card (RectSpacetime.Loc L W T) ≤ 6 * d ^ 3 := by
  calc Fintype.card (RectSpacetime.Loc L W T) ≤ 3 * T * L * W := RectSpacetime.card_loc_le
    _ = 3 * T * (L * W) := by ring
    _ ≤ 3 * d * (2 * d ^ 2) := Nat.mul_le_mul (Nat.mul_le_mul_left 3 hT) hLW
    _ = 6 * d ^ 3 := by ring

/-- **The merged-patch memory is witnessed with the uniform bound** (DKLP §5.2–5.3 with the
relative chains of §3.2), for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`, `2 e Δ √p < 1`. -/
theorem IsMergedPatchMemory.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsMergedPatchMemory path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  classical
  obtain ⟨L, W, T, hdL, hLW, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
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
        RectSpacetime.bd (crossing RectSpacetime.ends RectSpacetime.col 0)
        (fun _ _ hAB => crossing_union RectSpacetime.ends RectSpacetime.col 0 hAB) _
        (fun i _ => RectSpacetime.ends_ne i) (hsyn (loc ω)) bad
      have half := half_weight_of_minCost RectSpacetime.ends RectSpacetime.bd (fun _ => 1)
        (hsyn (loc ω)) (fun G hG => by rw [labelCost_one, labelCost_one]; exact hmin _ G hG)
        sub closed
      rw [labelCost_one, labelCost_one] at half
      exact ⟨C, walk, hdL.trans (RectSpacetime.card_le_of_crossing closed odd), half⟩
  refine w.mono hR hE ?_
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) h5 (by omega) hd hr
  have h6 : (Fintype.card (RectSpacetime.Loc L W T) : ℝ) ≤ 6 * (d : ℝ) ^ 3 := by
    exact_mod_cast card_rectLoc_le hLW hT
  calc 2 * (Fintype.card (RectSpacetime.Loc L W T) : ℝ) ≤ 12 * (d : ℝ) ^ 3 := by linarith
    _ ≤ c * (d : ℝ) ^ 3 := by gcongr

/-- **The merged-patch memory as a decoding-graph gadget with budget `6 d³`** (DKLP §3.2,
§5.2–5.3): the rectangular spacetime graph, the crossing parity as observable, the distance
`card_le_of_crossing`, and one source (its embedded location) per label. -/
theorem IsMergedPatchMemory.scaledDecodingGadget [DecidableEq Loc] {R : Finset Loc}
    {E : Ω → Prop} {d : ℕ} (hm : IsMergedPatchMemory path R E d) (hd : 1 ≤ d) :
    Nonempty (ScaledDecodingGadget 6 path R E d) := by
  classical
  obtain ⟨L, W, T, hdL, hLW, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
  refine ⟨{
    Lab := RectSpacetime.Loc L W T
    Vtx := RectSpacetime.Vtx L W T
    ends := RectSpacetime.ends
    ends_ne := RectSpacetime.ends_ne
    degree_le := RectSpacetime.degreeIn_le_six
    card_le := card_rectLoc_le hLW hT
    one_le := hd
    bd := RectSpacetime.bd
    obs := crossing RectSpacetime.ends RectSpacetime.col 0
    obs_union := fun _ _ hAB => crossing_union RectSpacetime.ends RectSpacetime.col 0 hAB
    distance := fun C closed odd => hdL.trans (RectSpacetime.card_le_of_crossing closed odd)
    dec := dec
    dec_syndrome := hsyn
    dec_min := hmin
    src := fun s => {emb s}
    src_card := fun s => by simp
    src_mult := fun l => ?_
    src_sub := fun s => by
      intro l hl
      rw [mem_singleton] at hl
      exact hR (hl ▸ mem_map_of_mem emb (mem_univ s))
    loc := loc
    loc_faulty := fun ω s hs => ⟨emb s, mem_singleton_self _,
      hloc ω (mem_map_of_mem emb hs)⟩
    fails := hE }⟩
  refine card_le_one.mpr fun a ha b hb => ?_
  simp only [mem_filter, mem_univ, mem_singleton, true_and] at ha hb
  exact emb.injective (ha.symm.trans hb)

end Merged

/-! ### The full surgery CNOT with structural merged-patch memories -/

section Full

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **The full lattice-surgery CNOT of distance `d` with structural merged-patch memories**
(Horsman et al. §4; DKLP §3.2, §5.2–5.3, §8): its four seam gadgets (`IsSurgeryCNOT`), the
preparation and readout of the ancilla (planar memories, DKLP §8.1–8.2), and the logical errors of
the merged `Z̄_C Z̄_A` and `X̄_A X̄_T` patches as merged-patch memories (`IsMergedPatchMemory`),
all in regions inside `R`; the CNOT fails only if one of them fails. Structural data only. -/
def IsMergedSurgeryCNOT (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) :
    Prop :=
  ∃ (Rs Rp Rr Rz Rx : Finset Loc) (Es Ep Er Ez Ex : Ω → Prop),
    IsSurgeryCNOT path Rs Es d ∧ IsPlanarMemory path Rp Ep d ∧ IsPlanarMemory path Rr Er d ∧
      IsMergedPatchMemory path Rz Ez d ∧ IsMergedPatchMemory path Rx Ex d ∧
      Rs ⊆ R ∧ Rp ⊆ R ∧ Rr ⊆ R ∧ Rz ⊆ R ∧ Rx ⊆ R ∧
      ∀ ω, E ω → Es ω ∨ Ep ω ∨ Er ω ∨ Ez ω ∨ Ex ω

/-- **The merged-patch memory hypothesis of `IsFullSurgeryCNOT` is discharged** (DKLP §5.2–5.3;
Horsman et al. §4): a full surgery CNOT with structural merged-patch memories is a full surgery
CNOT in the sense of `IsFullSurgeryCNOT`, for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`, `2 e Δ √p < 1`. -/
theorem IsMergedSurgeryCNOT.isFullSurgeryCNOT {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ}
    {c p : ℝ} (hm : IsMergedSurgeryCNOT path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    IsFullSurgeryCNOT path R E d c Δ p := by
  obtain ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd, hz, hx, ss, sp, sr, sz, sx,
    hE⟩ := hm
  exact ⟨Rs, Rp, Rr, Rz, Rx, Es, Ep, Er, Ez, Ex, hs, hpr, hrd,
    hz.witnessed hd hΔ hc hp hr, hx.witnessed hd hΔ hc hp hr, ss, sp, sr, sz, sx, hE⟩

/-- **The full surgery CNOT with structural merged-patch memories is witnessed with
`8 · uniformBound c Δ p d`** (DKLP §5.2–5.3; Horsman et al. §4), for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 12`,
`2 e Δ √p < 1`. -/
theorem IsMergedSurgeryCNOT.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsMergedSurgeryCNOT path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c)
    (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (8 * uniformBound c Δ p d) :=
  (hm.isFullSurgeryCNOT hd hΔ hc hp hr).witnessed hd hΔ hc hp hr

open scoped Classical in
/-- **Threshold theorem for lattice-surgery circuits with the full surgery CNOT and no memory
hypothesis** (Gottesman §17.3.5 with DKLP §3.2, §5.2–5.3, §6.3, §8; Horsman et al. §3–§4). For
`Δ ≥ 10`, `n ≥ 8`, `c ≥ 12` and `2 e Δ √p < 1` there are constants `a, b` such that for every
`N ≥ 1` and `0 < ε ≤ 1` there is a distance `d ≥ 1`, `d ≤ a log (N / ε) + b`, such that every
circuit of the Pauli-frame class (`SurgeryFrame.Circuit`) with at most `cG N` gadgets, each of
which (with its discrepancy event) is a composite of at most `n` basic gadgets, a seam gadget, a
surgery CNOT, a full surgery CNOT with structural merged-patch memories (`IsMergedSurgeryCNOT`)
or witnessed with `uniformBound (n c) Δ p d`, is wrong with probability at most `ε`. -/
theorem surface_threshold_surgery_merged {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 8 ≤ n) {c cG p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ {q : ℕ} (C : SurgeryFrame.Circuit q Loc Ω), (C.K : ℝ) ≤ cG * N →
          (∀ k, IsGadgetComposite n path (C.region k) (C.fails k) d ∨
            IsSurgeryGadget path (C.region k) (C.fails k) d ∨
            IsSurgeryCNOT path (C.region k) (C.fails k) d ∨
            IsMergedSurgeryCNOT path (C.region k) (C.fails k) d ∨
            Witnessed path (fun _ => p) (C.region k) (C.fails k) (uniformBound (n * c) Δ p d)) →
          ∑ ω with C.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_surgery_full hΔ hn hc hcG hp hr
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, hd, hdl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, hd, hdl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise q C hG hgad
  refine hfail path μ hμ noise C hG fun k => ?_
  rcases hgad k with h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (h.isFullSurgeryCNOT hd (by omega) hc hp.le hr))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end Full

end SurfaceComputation
