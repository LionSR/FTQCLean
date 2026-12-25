/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.MergedPatchMemory

/-!
# The spacetime graph of a growing planar code, and the growth step as a gadget

Dennis, Kitaev, Landahl and Preskill, arXiv:quant-ph/0110143, §8.3 ("Encoding of unknown
states"): a distance-`L` planar code is enlarged to distance `L + 1` by adding qubits at its
boundary, while the syndrome continues to be measured. Between two rounds the boundary moves: the
rough side of one decoding sector moves out by one column, and its smooth sides by one row. The
code-level identification of the result with the distance-`(L + 1)` planar code is in
`FTQCLean.FT.Counting.PlanarGrowthMoves`; this file gives the decoding graph of the deformation.

The spacetime graph `RectSpacetime.ends` of `FTQCLean.FT.Counting.MergedPatchMemory` describes a
fixed rectangle. Here the number of columns `Lt t` and of rows `Wt t` depend on the layer `t`; the
graph (`GrowSpacetime.ends`) is the subgraph of the rectangle of the largest size made of the links
present in their layer (`GrowSpacetime.Active`), and the rough boundary of layer `t` is the column
`0` together with every column `≥ Lt t` (`GrowSpacetime.bd`). A site present in a layer but not in
the one before has no temporal link below: its first readout is compared with a fixed value, since
every new check of the growth circuit has a fixed first value
(`FTQCLean.FT.Counting.PlanarGrowthMoves`: the new checks are images of the single-qubit
stabilizers of the prepared qubits).

* `GrowSpacetime.degreeIn_le_six`, `GrowSpacetime.card_loc_le`: degree at most six, at most
  `3 T L W` links (the same counts as the fixed rectangle, by restriction).
* `GrowSpacetime.card_le_of_crossing`: **distance of the deformation.** If `Lmin ≤ Lt t` in every
  layer, a relatively closed set crossing the first column an odd number of times has at least
  `Lmin` links (DKLP §3.2, §5.3, §8.3).
* `GrowSpacetime.constEquiv`, `GrowSpacetime.ends_constEquiv`, `GrowSpacetime.bd_const_iff`: with
  constant sizes the graph is the fixed rectangle `RectSpacetime`.
* `SurfaceComputation.IsGrowthSector`, `IsGrowthSector.witnessed`: one decoding sector of a
  growth step from distance `d` (at most `d` rounds, at most `(d + 1)²` sites), witnessed with
  `uniformBound c Δ p d` for `Δ ≥ 2`, `c ≥ 24`; `IsGrowthSector.scaledDecodingGadget` (`B = 12`).
* `SurfaceComputation.IsPlanarGrowth`, `IsPlanarGrowth.witnessed`: both sectors,
  `2 · uniformBound c Δ p d`; `surface_threshold_surgery_growth`: the threshold theorem of
  `surface_threshold_surgery_merged` with growth steps admitted as gadgets.

**Scope restriction (growth between rounds):** the growth circuit of
`FTQCLean.FT.Counting.PlanarGrowthMoves` acts between two rounds and its own faults are not
modelled; faults are the phenomenological data and readout errors of the rounds (DKLP §4.1), and
the last round is perfect (the convention of `RectSpacetime`). DKLP §8.3 add the boundary moves one
at a time and measure in between; the moves of one row commute, so the whole row is added between
two rounds here. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset LabelledCycles
open scoped symmDiff

namespace GrowSpacetime

variable {L W T : ℕ}

/-- **A link present in its layer** (DKLP §8.3 with the lattice of §3.2, §5.3): in layer `t` the
patch has `Lt t` columns of horizontal links and `Wt t` rows. A horizontal link `(t, i, j)` is
present when `i < Lt t` and `j < Wt t`; a vertical link in column `i + 1` between the rows `j`
and `j + 1` when `i + 1 < Lt t` and `j + 1 < Wt t`; the temporal link of the site `(i + 1, j)`
from layer `t` to layer `t + 1` when that site is present in layer `t`. -/
def Active (Lt Wt : ℕ → ℕ) : RectSpacetime.Loc L W T → Prop
  | .inl (t, i, j) => i.val < Lt t.val ∧ j.val < Wt t.val
  | .inr (.inl (t, i, j)) => i.val + 1 < Lt t.val ∧ j.val + 1 < Wt t.val
  | .inr (.inr (t, i, j)) => i.val + 1 < Lt t.val ∧ j.val < Wt t.val

instance (Lt Wt : ℕ → ℕ) : DecidablePred (Active (L := L) (W := W) (T := T) Lt Wt) := by
  intro l
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;> unfold Active <;> infer_instance

/-- The fault locations of the growing patch (DKLP §8.3): the links of the largest rectangle
present in their layer. -/
abbrev Loc (L W T : ℕ) (Lt Wt : ℕ → ℕ) := {l : RectSpacetime.Loc L W T // Active Lt Wt l}

instance (Lt Wt : ℕ → ℕ) : DecidableEq (Loc L W T Lt Wt) := fun a b =>
  decidable_of_iff (a.val = b.val) Subtype.ext_iff.symm

/-- The two vertices joined by a fault location (DKLP §5.3), as in the largest rectangle. -/
def ends (Lt Wt : ℕ → ℕ) (l : Loc L W T Lt Wt) :
    RectSpacetime.Vtx L W T × RectSpacetime.Vtx L W T :=
  RectSpacetime.ends l.val

/-- **The moving rough boundary** (DKLP §3.2, §8.3): in layer `t`, the column `0` and every
column `≥ Lt t`. -/
def bd (Lt : ℕ → ℕ) (x : RectSpacetime.Vtx L W T) : Prop :=
  x.2.1.val = 0 ∨ Lt x.1.val ≤ x.2.1.val

variable {Lt Wt : ℕ → ℕ}

/-- Every link joins two distinct vertices (DKLP §5.3). -/
theorem ends_ne (l : Loc L W T Lt Wt) : (ends Lt Wt l).1 ≠ (ends Lt Wt l).2 :=
  RectSpacetime.ends_ne l.val

/-- Every vertex meets at most six links (DKLP §5.3), by restriction from the rectangle. -/
theorem degreeIn_le_six (x : RectSpacetime.Vtx L W T) :
    degreeIn (ends Lt Wt) (univ : Finset (Loc L W T Lt Wt)) x ≤ 6 :=
  degreeIn_le_of_type (ends Lt Wt) univ (fun l => RectSpacetime.linkType l.val)
    (fun a b h e => Subtype.ext (RectSpacetime.fst_inj a.val b.val h e))
    (fun a b h e => Subtype.ext (RectSpacetime.snd_inj a.val b.val h e)) x

/-- At most `3 T L W` links (DKLP §5.3), by restriction from the rectangle. -/
theorem card_loc_le : Fintype.card (Loc L W T Lt Wt) ≤ 3 * T * L * W :=
  (Fintype.card_subtype_le _).trans RectSpacetime.card_loc_le

/-- **Distance of the growing patch** (DKLP §3.2, §5.3, §8.3). If the patch has at least `Lmin`
columns in every layer, a relatively closed set of links crossing the first column an odd number of
times (a logical string joining the two rough sides, possibly through the deformation) has at
least `Lmin` links. -/
theorem card_le_of_crossing {Lmin : ℕ} (hmin : ∀ t, t ≤ T → Lmin ≤ Lt t)
    {S : Finset (Loc L W T Lt Wt)} (closed : IsRelClosed (ends Lt Wt) (bd Lt) S)
    (odd : crossing (ends Lt Wt) RectSpacetime.col 0 S ≠ 0) : Lmin ≤ S.card :=
  card_le_of_cut_parity (ends Lt Wt) (bd Lt) RectSpacetime.col
    (fun l => RectSpacetime.col_adj l.val) (fun x h0 hL hb => by
      have hx := hmin x.1.val (Nat.lt_succ_iff.mp x.1.isLt)
      simp only [RectSpacetime.col] at h0 hL
      rcases hb with hb | hb <;> omega) closed odd

/-- With constant sizes every link of the rectangle is present (DKLP §3.2). -/
theorem active_const (l : RectSpacetime.Loc L W T) : Active (fun _ => L) (fun _ => W) l := by
  rcases l with ⟨t, i, j⟩ | ⟨t, i, j⟩ | ⟨t, i, j⟩ <;> simp only [Active] <;> omega

/-- With constant sizes the graph is the fixed rectangle (DKLP §3.2, §5.3). -/
def constEquiv : Loc L W T (fun _ => L) (fun _ => W) ≃ RectSpacetime.Loc L W T :=
  Equiv.subtypeUnivEquiv active_const

/-- The ends agree along `constEquiv` (DKLP §5.3). -/
theorem ends_constEquiv (l : Loc L W T (fun _ => L) (fun _ => W)) :
    ends _ _ l = RectSpacetime.ends (constEquiv l) :=
  rfl

/-- With constant sizes the moving boundary is the boundary of the rectangle (DKLP §3.2). -/
theorem bd_const_iff (x : RectSpacetime.Vtx L W T) : bd (fun _ => L) x ↔ RectSpacetime.bd x := by
  have := x.2.1.isLt
  simp only [bd, RectSpacetime.bd]
  omega

/-- The column counts of one growth step (DKLP §8.3): `L₀` columns up to the layer `t₀`, then
`L₀ + 1`. -/
def stepCols (t₀ L₀ : ℕ) (t : ℕ) : ℕ := if t ≤ t₀ then L₀ else L₀ + 1

/-- A growth step has at least `L₀` columns in every layer (DKLP §8.3). -/
theorem le_stepCols (t₀ L₀ t : ℕ) : L₀ ≤ stepCols t₀ L₀ t := by
  unfold stepCols
  split_ifs <;> omega

end GrowSpacetime

namespace SurfaceComputation

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-- **One decoding sector of a growth step from distance `d`** (DKLP §8.3 with §3.2, §5.3). The
event `E` in the region `R` implies a logical error of a minimum-weight decoder of at most `d`
noisy rounds followed by a perfect one of a planar patch whose number of columns `Lt t ≥ d` and
of rows `Wt t` may change between rounds, inside a rectangle of at most `(d + 1) × (d + 1)`
sites, on a copy of its spacetime graph embedded in `R` whose local faults lie in the global fault
path. Structural data only. -/
def IsGrowthSector (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (L W T : ℕ) (Lt Wt : ℕ → ℕ) (_ : ∀ t, t ≤ T → d ≤ Lt t) (_ : L ≤ d + 1) (_ : W ≤ d + 1)
    (_ : T ≤ d) (emb : GrowSpacetime.Loc L W T Lt Wt ↪ Loc)
    (dec : Finset (GrowSpacetime.Loc L W T Lt Wt) → Finset (GrowSpacetime.Loc L W T Lt Wt))
    (loc : Ω → Finset (GrowSpacetime.Loc L W T Lt Wt)),
    univ.map emb ⊆ R ∧ (∀ ω, (loc ω).map emb ⊆ path ω) ∧
      (∀ F, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ dec F)) ∧
      (∀ F G, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ G) →
        (dec F).card ≤ G.card) ∧
      ∀ ω, E ω →
        crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0

/-- The link count of a growth sector: at most `12 d³` for `d ≥ 1` (DKLP §5.3). -/
theorem card_growLoc_le {d L W T : ℕ} {Lt Wt : ℕ → ℕ} (hd : 1 ≤ d) (hL : L ≤ d + 1)
    (hW : W ≤ d + 1) (hT : T ≤ d) :
    Fintype.card (GrowSpacetime.Loc L W T Lt Wt) ≤ 12 * d ^ 3 := by
  calc Fintype.card (GrowSpacetime.Loc L W T Lt Wt) ≤ 3 * T * L * W := GrowSpacetime.card_loc_le
    _ ≤ 3 * d * (d + 1) * (d + 1) :=
        Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 3 hT) hL) hW
    _ ≤ 3 * d * (2 * d) * (2 * d) := by gcongr <;> omega
    _ = 12 * d ^ 3 := by ring

/-- **A growth sector is witnessed with the uniform bound** (DKLP §5.2–5.3 with the relative
chains of §3.2 and the deformation of §8.3), for `d ≥ 1`, `Δ ≥ 2`, `c ≥ 24`, `2 e Δ √p < 1`. -/
theorem IsGrowthSector.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsGrowthSector path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 24 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  classical
  obtain ⟨L, W, T, Lt, Wt, hdL, hL, hW, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
  have h5 := five_le_exp_mul hΔ
  have hr5 : 5 * (2 * Real.sqrt p) < 1 := by
    have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
    push_cast at this
    linarith
  have hp1 : p ≤ 1 := by nlinarith [Real.sq_sqrt hp, Real.sqrt_nonneg p]
  have w := Witnessed.ofWalkSets (GrowSpacetime.ends Lt Wt) GrowSpacetime.ends_ne (D := 5)
    (by norm_num) GrowSpacetime.degreeIn_le_six emb hp hp1 (by exact_mod_cast hr5) (ℓ := d) hd
    loc hloc
    (E := fun ω => crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0
      (loc ω ∆ dec (loc ω)) ≠ 0)
    fun ω bad => by
      obtain ⟨C, sub, closed, walk, odd⟩ := exists_relPolygon_of_additive
        (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt)
        (crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0)
        (fun _ _ hAB => crossing_union (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 hAB) _
        (fun i _ => GrowSpacetime.ends_ne i) (hsyn (loc ω)) bad
      have half := half_weight_of_minCost (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt)
        (fun _ => 1) (hsyn (loc ω))
        (fun G hG => by rw [labelCost_one, labelCost_one]; exact hmin _ G hG) sub closed
      rw [labelCost_one, labelCost_one] at half
      exact ⟨C, walk, GrowSpacetime.card_le_of_crossing hdL closed odd, half⟩
  refine w.mono hR hE ?_
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) h5 (by omega) hd hr
  have h12 : (Fintype.card (GrowSpacetime.Loc L W T Lt Wt) : ℝ) ≤ 12 * (d : ℝ) ^ 3 := by
    exact_mod_cast card_growLoc_le (Lt := Lt) (Wt := Wt) hd hL hW hT
  calc 2 * (Fintype.card (GrowSpacetime.Loc L W T Lt Wt) : ℝ) ≤ 24 * (d : ℝ) ^ 3 := by linarith
    _ ≤ c * (d : ℝ) ^ 3 := by gcongr

/-- **A growth sector as a decoding-graph gadget with budget `12 d³`** (DKLP §3.2, §5.2–5.3,
§8.3): the growing spacetime graph, the crossing parity as observable, the distance
`GrowSpacetime.card_le_of_crossing`, and one source (its embedded location) per label. -/
theorem IsGrowthSector.scaledDecodingGadget [DecidableEq Loc] {R : Finset Loc} {E : Ω → Prop}
    {d : ℕ} (hm : IsGrowthSector path R E d) (hd : 1 ≤ d) :
    Nonempty (ScaledDecodingGadget 12 path R E d) := by
  classical
  obtain ⟨L, W, T, Lt, Wt, hdL, hL, hW, hT, emb, dec, loc, hR, hloc, hsyn, hmin, hE⟩ := hm
  refine ⟨{
    Lab := GrowSpacetime.Loc L W T Lt Wt
    Vtx := RectSpacetime.Vtx L W T
    ends := GrowSpacetime.ends Lt Wt
    ends_ne := GrowSpacetime.ends_ne
    degree_le := GrowSpacetime.degreeIn_le_six
    card_le := card_growLoc_le hd hL hW hT
    one_le := hd
    bd := GrowSpacetime.bd Lt
    obs := crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0
    obs_union := fun _ _ hAB => crossing_union (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 hAB
    distance := fun C closed odd => GrowSpacetime.card_le_of_crossing hdL closed odd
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

/-- **A growth step from distance `d` to `d + 1`** (DKLP §8.3): its two decoding sectors (one
for each Pauli type, DKLP §4.1), in regions inside `R`; the step fails only if a sector fails.
Structural data only. -/
def IsPlanarGrowth (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (Rx Rz : Finset Loc) (Ex Ez : Ω → Prop),
    IsGrowthSector path Rx Ex d ∧ IsGrowthSector path Rz Ez d ∧ Rx ⊆ R ∧ Rz ⊆ R ∧
      ∀ ω, E ω → Ex ω ∨ Ez ω

/-- **A growth step is witnessed with `2 · uniformBound c Δ p d`** (DKLP §5.2–5.3, §8.3), for
`d ≥ 1`, `Δ ≥ 2`, `c ≥ 24`, `2 e Δ √p < 1`. -/
theorem IsPlanarGrowth.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsPlanarGrowth path R E d) (hd : 1 ≤ d) (hΔ : 2 ≤ Δ) (hc : 24 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (2 * uniformBound c Δ p d) := by
  classical
  obtain ⟨Rx, Rz, Ex, Ez, hx, hz, sx, sz, hE⟩ := hm
  have w := (hx.witnessed hd hΔ hc hp hr).or (fun _ => hp) (hz.witnessed hd hΔ hc hp hr)
  exact w.mono (union_subset sx sz) (fun ω h => hE ω h) (by linarith)

open scoped Classical in
/-- **Threshold theorem for lattice-surgery circuits with growth steps** (Gottesman §17.3.5 with
DKLP §3.2, §5.2–5.3, §6.3, §8.3; Horsman et al. §3–§4). For `Δ ≥ 10`, `n ≥ 8`, `c ≥ 12` and
`2 e Δ √p < 1` there are constants `a, b` such that for every `N ≥ 1` and `0 < ε ≤ 1` there is a
distance `d ≥ 1`, `d ≤ a log (N / ε) + b`, such that every circuit of the Pauli-frame class
(`SurgeryFrame.Circuit`) with at most `cG N` gadgets, each of which is a composite of at most `n`
basic gadgets, a seam gadget, a surgery CNOT, a full surgery CNOT with structural merged-patch
memories, a growth step from distance `d` (`IsPlanarGrowth`) or witnessed with
`uniformBound (n c) Δ p d`, is wrong with probability at most `ε`. -/
theorem surface_threshold_surgery_growth {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 8 ≤ n) {c cG p : ℝ}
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
            IsPlanarGrowth path (C.region k) (C.fails k) d ∨
            Witnessed path (fun _ => p) (C.region k) (C.fails k) (uniformBound (n * c) Δ p d)) →
          ∑ ω with C.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_surgery_merged hΔ hn hc hcG hp hr
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, hd, hdl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, hd, hdl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise q C hG hgad
  refine hfail path μ hμ noise C hG fun k => ?_
  rcases hgad k with h | h | h | h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · refine Or.inr (Or.inr (Or.inr (Or.inr ((h.witnessed (c := 2 * c) hd (by omega)
      (by linarith) hp.le hr).mono subset_rfl (fun _ h => h) ?_))))
    have h0 := uniformBound_nonneg (by linarith : (0 : ℝ) ≤ c) (Δ := Δ) (p := p) d hr
    have hn' : (8 : ℝ) ≤ n := by exact_mod_cast hn
    rw [uniformBound_mul, uniformBound_mul]
    nlinarith
  · exact Or.inr (Or.inr (Or.inr (Or.inr h)))

end SurfaceComputation
