/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.SeamSplitGadget

/-!
# The smooth merge by transposition, and the four seam gadgets of lattice surgery

The rough merge of `FTQCLean.FT.LatticeSurgeryXX` (two patches stacked, `X̄ X̄` measured by new
vertex checks, `Z` errors) and the smooth merge of `FTQCLean.FT.LatticeSurgery` (two patches side
by side, `Z̄ Z̄` measured by new plaquette checks, `X` errors) are transposes of each other: both
merged patches are hypergraph products of the open repetition codes of lengths `m + 1` and
`2 m + 2`, with the factors in opposite order, and the `Z` checks of `hgp H₁ H₂` are the `X`
checks of `hgp H₂ H₁` after exchanging the two coordinates of every site
(`hgpHZ_eq_submatrix_hgpHX`; DKLP §3.2, the dual lattice). This file proves the transposition
once, in syndrome form (`hgpHZ_mulVec`), and obtains:

* `LatticeSurgery.SmoothSeam.model`, `graph`, `protects`: **the smooth merge as a seam readout
  model** with its graph presentation and distance `m + 1`, transported from the rough merge
  along the site relabelling `smoothEquiv` (`SeamReadout.Model.comap`). `word_checkEquiv`: its
  check words are the syndromes of the library's merged check matrix `surfaceMergeHZ m`;
  `checkEquiv_seam`: the seam checks are the `m + 1` new seam plaquettes; `mask_eq`: the parity
  is the overlap with `Z̄₁ Z̄₂` (`surfaceMerge_seam_prod_eq_ZZ`).
* `SurfaceComputation.IsSeamMerge`, `IsSeamSplit` and their witnesses `IsSeamMerge.witnessed`,
  `IsSeamSplit.witnessed`: a seam readout model of distance `d` over `d` rounds, with a graph
  presentation on at most `6 d³` links, is witnessed with `uniformBound c Δ p d` for `Δ ≥ 2`,
  `c ≥ 12`, as a merge (`decode`) and as a split (`decodeSplit`, time reversal).
* `IsSplitXX`, `IsMergeZZPath`, `IsSplitZZ`: the rough split, the smooth merge (with the path
  bound, `Δ ≥ 2`, instead of the cluster bound of `IsMergeZZ`, `Δ ≥ 10`) and the smooth split.
* `IsSurgeryCNOT`: **the lattice-surgery CNOT** (Horsman et al., arXiv:1111.4022, §4; the logical
  action is `LatticeSurgery.surfaceCode_latticeSurgeryCNOT`): a smooth merge and split of control
  and ancilla, and a rough merge and split of ancilla and target; witnessed with
  `4 · uniformBound c Δ p d`.
* `surface_threshold_surgery_split`: the threshold theorem with all four seam gadgets and the
  CNOT discharged structurally; `surface_threshold_clifford`: for computations without magic
  slots, with no factory hypothesis.

**What remains.** The soundness field `Computation.sound` (no surface-code computation is
constructed, so the statement that a run with no failed gadget computes the right answer is part
of the data of the computation), and, when magic states are consumed, the factory slots
`IsFactorySlot` (injection weight and round soundness).

**Scope restriction (seam gadgets):** a split fails only through a wrong seam parity at the cut
(the frame bit of the outgoing patches); logical errors of the merged patch during its rounds, and
the preparation and readout of the CNOT ancilla, are separate gadgets; the reference layers of the
seam models are perfect. See `docs/paper-gaps/dklp02_surgery_seams.tex`.
-/

open Finset LabelledCycles Matrix
open scoped symmDiff

/-! ### Transposition of a hypergraph product -/

/-- **Transposition of a hypergraph product in syndrome form** (DKLP §3.2: the `Z` checks of a
planar code are the `X` checks of its dual lattice): the `Z`-check syndrome of `hgp H₁ H₂` at
`(j, i)` is the `X`-check syndrome of `hgp H₂ H₁` at `(i, j)` of the error with the two
coordinates of every site exchanged. -/
theorem hgpHZ_mulVec {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₁] [Fintype r₂] [Fintype n₂]
    [DecidableEq n₁] [DecidableEq r₂] (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2)
    (v : (n₁ × n₂) ⊕ (r₁ × r₂) → F2) (j : n₁) (i : r₂) :
    (hgpHZ H₁ H₂ *ᵥ v) (j, i) =
      (hgpHX H₂ H₁ *ᵥ (v ∘ (hgpSwapEquiv r₁ n₁ r₂ n₂).symm)) (i, j) := by
  rw [hgpHZ_eq_submatrix_hgpHX, submatrix_mulVec_equiv]
  rfl

namespace LatticeSurgery.SmoothSeam

open LatticeSurgery SeamReadout

variable (m : ℕ)

/-- The sites of the side-by-side merged patch, read as sites of the stacked one (DKLP §3.2, the
dual lattice): the library's identification with `hgp (openRepCheck m) (openRepCheck (2 m + 1))`
followed by the exchange of coordinates. -/
def smoothEquiv : SurfaceMergeQubit m ≃ RoughQubit m :=
  (surfaceMergeQubitEquiv m).trans
    (hgpSwapEquiv (Fin m) (Fin (m + 1)) (Fin (2 * m + 1)) (Fin (2 * m + 2)))

/-- The checks of the side-by-side merged patch, read as checks of the stacked one. -/
def checkEquiv : SurfaceMergeZCheck m ≃ RoughSeam.Old m ⊕ Fin (m + 1) :=
  ((surfaceMergeZCheckEquiv m).trans (Equiv.prodComm _ _)).trans (RoughSeam.rowEquiv m)

/-- **The smooth merge as a seam readout model** (Gottesman §17.3.3; DKLP §3.2 by
transposition): the rough merge model read through `smoothEquiv`. -/
def model : Model (SurfaceMergeQubit m) (Fin (m + 1)) (RoughSeam.Old m) :=
  (RoughSeam.model m).comap (smoothEquiv m)

/-- **The check words of the smooth model are the syndromes of the library's merged plaquette
checks** `surfaceMergeHZ m` (Gottesman §17.3.3), by transposition (`hgpHZ_mulVec`). -/
theorem word_checkEquiv (v : SurfaceMergeQubit m → F2) (z : SurfaceMergeZCheck m) :
    (model m).word v (checkEquiv m z) = (surfaceMergeHZ m *ᵥ v) z := by
  rw [model, Model.word_comap, checkEquiv, Equiv.trans_apply, RoughSeam.word_rowEquiv,
    Equiv.trans_apply, Equiv.prodComm_apply, surfaceMergeHZ_eq_submatrix_hgpHZ,
    submatrix_mulVec_equiv, Function.comp_apply]
  generalize surfaceMergeZCheckEquiv m z = y
  obtain ⟨j, i⟩ := y
  rw [hgpHZ_mulVec]
  rfl

/-- The seam plaquettes are the seam checks (Gottesman §17.3.3). -/
theorem checkEquiv_seam (r : Fin (m + 1)) : checkEquiv m (.inr r) = .inr r := by
  have h : (surfaceMergeZCheckEquiv m (.inr r)) = (r, ⟨m, by omega⟩) := rfl
  simp only [checkEquiv, Equiv.trans_apply, h, Equiv.prodComm_apply, Prod.swap_prod_mk,
    RoughSeam.rowEquiv, Equiv.coe_fn_mk, lt_irrefl, dite_false, dite_true]

/-- **The seam words of the smooth model are the seam plaquettes** of `surfaceMergeHZ m`. -/
theorem seam_eq (v : SurfaceMergeQubit m → F2) (r : Fin (m + 1)) :
    (model m).seam v r = (surfaceMergeHZ m *ᵥ v) (.inr r) := by
  rw [← word_checkEquiv, checkEquiv_seam]
  rfl

/-- **The smooth merge measures `Z̄₁ Z̄₂`** (Gottesman §17.3.3): the parity of the smooth model is
the overlap of the `X` error with the two logical `Z` strings along the seam. -/
theorem mask_eq (v : SurfaceMergeQubit m → F2) :
    (model m).mask v = Sum.elim (Sum.elim (surfaceZLogRight m) (surfaceZLogLeft m)) 0 ⬝ᵥ v := by
  rw [← (model m).parity, ← surfaceMerge_seam_prod_eq_ZZ, sum_dotProduct]
  refine sum_congr rfl fun r _ => ?_
  rw [seam_eq, mulVec, row]

/-- The graph presentation of the smooth merge (DKLP §3.2), transported from the rough one. -/
def graph : Graph (model m) := (RoughSeam.graph m).comap (smoothEquiv m)

/-- **The smooth merge protects to the patch distance `m + 1`** (DKLP §3.2, by transposition from
`RoughSeam.protects`). -/
theorem protects : (model m).Protects (m + 1) := (RoughSeam.protects m).comap (smoothEquiv m)

/-- With `T = m` the spacetime graph of the smooth merge has at most `6 (m + 1)³` links. -/
theorem card_lab_le :
    Fintype.card (Lab (SurfaceMergeQubit m) (Fin (m + 1)) (RoughSeam.Old m) m) ≤
      6 * (m + 1) ^ 3 := by
  rw [card_lab, Fintype.card_congr (smoothEquiv m), ← card_lab]
  exact RoughSeam.card_lab_le m

end LatticeSurgery.SmoothSeam

namespace SurfaceComputation

open LatticeSurgery LatticeSurgery.SeamReadout

variable {Loc Ω : Type*} {path : Ω → Finset Loc}

/-! ### Seam gadgets in general -/

/-- A spacetime graph on at most `6 d³` links with the path bound of DKLP §5.3 (degree `6`,
`D = 5`) is below the uniform gadget bound for `Δ ≥ 2`, `c ≥ 12`. -/
theorem walkBound_le_uniformBound_six {V d Δ : ℕ} {c p : ℝ} (hV : V ≤ 6 * d ^ 3)
    (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hd : 1 ≤ d) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    walkBound V 5 d p ≤ uniformBound c Δ p d := by
  refine walkBound_le_uniformBound (by positivity) ?_ (by norm_num) (five_le_exp_mul hΔ)
    (by omega) hd hr
  have h6 : (V : ℝ) ≤ 6 * (d : ℝ) ^ 3 := by exact_mod_cast hV
  have : (0 : ℝ) ≤ (d : ℝ) ^ 3 := by positivity
  nlinarith

/-- The rate condition of the uniform bound implies the rate condition `10 √p < 1` of the path
count on a graph of degree `6` (DKLP §5.3). -/
theorem rate_five_of_exp {Δ : ℕ} (hΔ : 2 ≤ Δ) {p : ℝ}
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) : 5 * (2 * Real.sqrt p) < 1 := by
  have h5 := five_le_exp_mul hΔ
  have := mul_le_mul_of_nonneg_right h5 (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt p)
  push_cast at this
  linarith

/-- **A merge of a seam readout model `M` over `T + 1` rounds** (Gottesman §17.3.3, Horsman et al.
§3): the links of its spacetime graph embedded at distinct locations of `R`, each faulty link of
the run's history a faulty location, and the event `E` forcing the minimum-cost decoder to
announce the wrong parity. Structural data only. -/
def IsSeamMerge {P S O : Type} [Fintype P] [Fintype S] [Fintype O] (M : Model P S O) (T : ℕ)
    (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) : Prop :=
  ∃ (emb : Lab P S O T ↪ Loc) (h : Ω → History P S O T) (s : Ω → S → F2),
    univ.map emb ⊆ R ∧ (∀ ω, (links (h ω)).map emb ⊆ path ω) ∧
      ∀ ω, E ω → decode M (tape M (h ω) (s ω)) ≠ bit (s ω)

/-- **A split of a seam readout model `M` after `T + 1` rounds** (Horsman et al. §3; the merge
read backwards in time, `splitTape`): the links of its spacetime graph embedded at distinct
locations of `R`, each faulty link of the run's split history a faulty location, and the event
`E` forcing the minimum-cost split decoder to return the wrong seam parity at the cut. -/
def IsSeamSplit {P S O : Type} [Fintype P] [Fintype S] [Fintype O] (M : Model P S O) (T : ℕ)
    (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) : Prop :=
  ∃ (emb : Lab P S O T ↪ Loc) (h : Ω → History P S O T) (x : Ω → (O → F2) × (S → F2)),
    univ.map emb ⊆ R ∧ (∀ ω, (links (h ω)).map emb ⊆ path ω) ∧
      ∀ ω, E ω → decodeSplit M (splitTape M (h ω) (x ω)) ≠ splitBit M (h ω) (x ω)

variable {P S O : Type} [Fintype P] [Fintype S] [Fintype O] [DecidableEq P] [DecidableEq S]
  [DecidableEq O]

/-- **A seam merge is witnessed with the uniform bound** (DKLP §5.2–5.3) when the model has a
graph presentation, protects to distance `d`, is read for at least `d` rounds, and its spacetime
graph has at most `6 d³` links; `Δ ≥ 2`, `c ≥ 12`. -/
theorem IsSeamMerge.witnessed {M : Model P S O} {T : ℕ} {R : Finset Loc} {E : Ω → Prop}
    (hm : IsSeamMerge M T path R E) (G : Graph M) {d Δ : ℕ} {c p : ℝ} (hd : M.Protects d)
    (hdT : min d (T + 1) = d) (h1 : 1 ≤ d) (hcard : Fintype.card (Lab P S O T) ≤ 6 * d ^ 3)
    (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨emb, h, s, hR, hloc, hE⟩ := hm
  have w := G.witnessed hd (by omega) emb h s hloc hp (rate_five_of_exp hΔ hr)
  rw [hdT] at w
  exact w.mono hR hE (walkBound_le_uniformBound_six hcard hΔ hc h1 hr)

/-- **A seam split is witnessed with the uniform bound** (DKLP §5.2–5.3 on the time-reversed
graph, `Graph.witnessedSplit`), under the hypotheses of `IsSeamMerge.witnessed`. -/
theorem IsSeamSplit.witnessed {M : Model P S O} {T : ℕ} {R : Finset Loc} {E : Ω → Prop}
    (hm : IsSeamSplit M T path R E) (G : Graph M) {d Δ : ℕ} {c p : ℝ} (hd : M.Protects d)
    (hdT : min d (T + 1) = d) (h1 : 1 ≤ d) (hcard : Fintype.card (Lab P S O T) ≤ 6 * d ^ 3)
    (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨emb, h, x, hR, hloc, hE⟩ := hm
  have w := G.witnessedSplit hd (by omega) emb h x hloc hp (rate_five_of_exp hΔ hr)
  rw [hdT] at w
  exact w.mono hR hE (walkBound_le_uniformBound_six hcard hΔ hc h1 hr)

/-! ### The four seam gadgets of lattice surgery -/

/-- **The rough (`X̄ X̄`) split of distance `d`** (Horsman et al. §3, Gottesman §17.3.3,
`LatticeSurgery.roughSplit_iff`): the rough merge model of two distance-`d` patches, read for
`d` noisy rounds before the cut. -/
def IsSplitXX (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  1 ≤ d ∧ IsSeamSplit (RoughSeam.model (d - 1)) (d - 1) path R E

/-- **The smooth (`Z̄ Z̄`) merge of distance `d`** as a seam readout model (Gottesman §17.3.3,
`surfaceMergeCode`; by transposition, `SmoothSeam.model`). -/
def IsMergeZZPath (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  1 ≤ d ∧ IsSeamMerge (SmoothSeam.model (d - 1)) (d - 1) path R E

/-- **The smooth (`Z̄ Z̄`) split of distance `d`** (Horsman et al. §3, by transposition). -/
def IsSplitZZ (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  1 ≤ d ∧ IsSeamSplit (SmoothSeam.model (d - 1)) (d - 1) path R E

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- The rough split is witnessed with `uniformBound c Δ p d`, `Δ ≥ 2`, `c ≥ 12` (DKLP §5.2–5.3). -/
theorem IsSplitXX.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsSplitXX path R E d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, hm⟩ := hm
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  exact hm.witnessed (RoughSeam.graph k) (RoughSeam.protects k) (min_self _) (by omega)
    (RoughSeam.card_lab_le k) hΔ hc hp hr

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- The smooth merge is witnessed with `uniformBound c Δ p d`, `Δ ≥ 2`, `c ≥ 12` (DKLP
§5.2–5.3; compare `IsMergeZZ.witnessed`, `Δ ≥ 10`, from the cluster count). -/
theorem IsMergeZZPath.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsMergeZZPath path R E d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, hm⟩ := hm
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  exact hm.witnessed (SmoothSeam.graph k) (SmoothSeam.protects k) (min_self _) (by omega)
    (SmoothSeam.card_lab_le k) hΔ hc hp hr

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- The smooth split is witnessed with `uniformBound c Δ p d`, `Δ ≥ 2`, `c ≥ 12` (DKLP
§5.2–5.3). -/
theorem IsSplitZZ.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsSplitZZ path R E d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  obtain ⟨hd, hm⟩ := hm
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at hm
  exact hm.witnessed (SmoothSeam.graph k) (SmoothSeam.protects k) (min_self _) (by omega)
    (SmoothSeam.card_lab_le k) hΔ hc hp hr

/-- **A seam gadget of lattice surgery** of distance `d`: a rough or smooth merge or split
(Horsman et al. §3, Gottesman §17.3.3). -/
def IsSurgeryGadget (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  IsMergeXX path R E d ∨ IsSplitXX path R E d ∨ IsMergeZZPath path R E d ∨
    IsSplitZZ path R E d

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- Every seam gadget is witnessed with `uniformBound c Δ p d`, `Δ ≥ 2`, `c ≥ 12`. -/
theorem IsSurgeryGadget.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ} {c p : ℝ}
    (hm : IsSurgeryGadget path R E d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (uniformBound c Δ p d) := by
  rcases hm with h | h | h | h
  · exact h.witnessed hΔ hc hp hr
  · exact h.witnessed hΔ hc hp hr
  · exact h.witnessed hΔ hc hp hr
  · exact h.witnessed hΔ hc hp hr

/-- **The lattice-surgery CNOT of distance `d`** (Horsman et al., arXiv:1111.4022, §4; logical
action `LatticeSurgery.surfaceCode_latticeSurgeryCNOT`): a smooth merge and a smooth split of
control and ancilla (`Z̄_C Z̄_A`), and a rough merge and a rough split of ancilla and target
(`X̄_A X̄_T`), in regions inside `R`; the CNOT fails only if one of the four fails. The
preparation and readout of the ancilla and the idle rounds are separate gadgets. -/
def IsSurgeryCNOT (path : Ω → Finset Loc) (R : Finset Loc) (E : Ω → Prop) (d : ℕ) : Prop :=
  ∃ (R₁ R₂ R₃ R₄ : Finset Loc) (E₁ E₂ E₃ E₄ : Ω → Prop),
    IsMergeZZPath path R₁ E₁ d ∧ IsSplitZZ path R₂ E₂ d ∧ IsMergeXX path R₃ E₃ d ∧
      IsSplitXX path R₄ E₄ d ∧ R₁ ⊆ R ∧ R₂ ⊆ R ∧ R₃ ⊆ R ∧ R₄ ⊆ R ∧
        ∀ ω, E ω → E₁ ω ∨ E₂ ω ∨ E₃ ω ∨ E₄ ω

omit [DecidableEq P] [DecidableEq S] [DecidableEq O] in
/-- **The lattice-surgery CNOT is witnessed with `4 · uniformBound c Δ p d`** (DKLP §5.2–5.3 for
each of its four seam gadgets), `Δ ≥ 2`, `c ≥ 12`. -/
theorem IsSurgeryCNOT.witnessed {R : Finset Loc} {E : Ω → Prop} {d Δ : ℕ}
    {c p : ℝ} (hm : IsSurgeryCNOT path R E d) (hΔ : 2 ≤ Δ) (hc : 12 ≤ c) (hp : 0 ≤ p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    Witnessed path (fun _ => p) R E (4 * uniformBound c Δ p d) := by
  classical
  obtain ⟨R₁, R₂, R₃, R₄, E₁, E₂, E₃, E₄, h₁, h₂, h₃, h₄, s₁, s₂, s₃, s₄, hE⟩ := hm
  have w := ((h₁.witnessed hΔ hc hp hr).or (fun _ => hp) (h₂.witnessed hΔ hc hp hr)).or
    (fun _ => hp) ((h₃.witnessed hΔ hc hp hr).or (fun _ => hp) (h₄.witnessed hΔ hc hp hr))
  refine w.mono (union_subset (union_subset s₁ s₂) (union_subset s₃ s₄)) (fun ω h => ?_)
    (by ring_nf; rfl)
  rcases hE ω h with h | h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)

/-! ### The threshold theorem with lattice surgery -/

open scoped Classical in
/-- **Threshold theorem for surface-code computations with lattice surgery discharged**
(Gottesman §17.3.5 with DKLP §5.2–5.3 and §6.3; Horsman et al. §3–§4). The statement of
`surface_threshold_surgery` (`Δ ≥ 10`, `c ≥ 12`, `2 e Δ √p < 1`, `4 A ε₀² < 1`), now with
`n ≥ 4` and each gadget a union of at most `n` basic gadgets (`IsGadgetComposite`), **or** one of
the four seam gadgets (`IsSurgeryGadget`: rough or smooth merge or split; structural data only),
**or** a lattice-surgery CNOT by merges and splits (`IsSurgeryCNOT`), **or** witnessed with
weight `uniformBound (n c) Δ p d`. The remaining hypotheses are the factory slots
(`IsFactorySlot`) and the soundness field of the computation (`Computation.sound`). -/
theorem surface_threshold_surgery_split {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 4 ≤ n) {c cG cR ε₀ p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hcR : 0 ≤ cR) (hp : 0 < p)
    (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) (hε₀ : 0 < ε₀) (hq : 4 * 14865 * ε₀ ^ 2 < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d r : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        (3 : ℝ) ^ r ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT ≤ N →
          (∀ g, IsGadgetComposite n path (P.region g) (P.fails g) d ∨
            IsSurgeryGadget path (P.region g) (P.fails g) d ∨
            IsSurgeryCNOT path (P.region g) (P.fails g) d ∨
            Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound (n * c) Δ p d)) →
          (∀ j, IsFactorySlot path (fun _ => p) QRM15 3 ε₀ (cR * uniformBound (n * c) Δ p d) r
            (P.slotRegion j) (P.slot j)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_gadgets (n := n) hΔ hc hcG hcR hp hr hε₀ hq
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hdl, hrl, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, r, hd, hdl, hrl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise P hG hT hgad hslot
  have h0 := uniformBound_nonneg (by linarith : (0 : ℝ) ≤ c) (Δ := Δ) (p := p) d hr
  have hn' : (4 : ℝ) ≤ n := by exact_mod_cast hn
  refine hfail path μ hμ noise P hG hT (fun g => ?_) hslot
  rcases hgad g with hm | hm | hm | hw
  · exact Or.inl hm
  · refine Or.inr ((hm.witnessed (by omega) hc hp.le hr).mono subset_rfl (fun _ h => h) ?_)
    rw [uniformBound_mul]
    nlinarith
  · refine Or.inr ((hm.witnessed (by omega) hc hp.le hr).mono subset_rfl (fun _ h => h) ?_)
    rw [uniformBound_mul]
    nlinarith
  · exact Or.inr hw

open scoped Classical in
/-- **Threshold theorem for Clifford surface-code computations by lattice surgery, with no
factory hypothesis** (Gottesman §17.3.5 with DKLP §5.2–5.3; Horsman et al. §3–§4). For
`Δ ≥ 10`, `n ≥ 4`, `c ≥ 12` and `2 e Δ √p < 1` there are constants `a, b` such that for every
`N ≥ 1` and `0 < ε ≤ 1` there is a distance `d ≤ a log (N / ε) + b` such that every computation
that consumes no magic state (`P.nT = 0`), with at most `cG N` gadgets, each a composite of at
most `n` basic gadgets, a seam gadget, a lattice-surgery CNOT, or witnessed with
`uniformBound (n c) Δ p d`, fails with probability at most `ε`. The remaining hypothesis is the
soundness field of the computation (`Computation.sound`). -/
theorem surface_threshold_clifford {Δ n : ℕ} (hΔ : 10 ≤ Δ) (hn : 4 ≤ n) {c cG p : ℝ}
    (hc : 12 ≤ c) (hcG : 0 ≤ cG) (hp : 0 < p) (hr : 2 * Real.exp 1 * Δ * Real.sqrt p < 1) :
    ∃ a b : ℝ, ∀ (N : ℕ) (ε : ℝ), 1 ≤ N → 0 < ε → ε ≤ 1 →
      ∃ d : ℕ, 1 ≤ d ∧ (d : ℝ) ≤ a * Real.log (N / ε) + b ∧
        ∀ {Loc Ω : Type} [Fintype Loc] [DecidableEq Loc] [Fintype Ω] (path : Ω → Finset Loc)
          (μ : Ω → ℝ), (∀ ω, 0 ≤ μ ω) → IsLocalStochastic (pathLaw path μ) (fun _ => p) →
          ∀ P : Computation Loc Ω, (P.G : ℝ) ≤ cG * N → P.nT = 0 →
          (∀ g, IsGadgetComposite n path (P.region g) (P.fails g) d ∨
            IsSurgeryGadget path (P.region g) (P.fails g) d ∨
            IsSurgeryCNOT path (P.region g) (P.fails g) d ∨
            Witnessed path (fun _ => p) (P.region g) (P.fails g) (uniformBound (n * c) Δ p d)) →
          ∑ ω with P.wrong ω, μ ω ≤ ε := by
  obtain ⟨a, b, H⟩ := surface_threshold_surgery_split (cR := 0) (ε₀ := 1 / 1000) hΔ hn hc hcG
    le_rfl hp hr (by norm_num) (by norm_num)
  refine ⟨a, b, fun N ε hN hε hε1 => ?_⟩
  obtain ⟨d, r, hd, hdl, -, hfail⟩ := H N ε hN hε hε1
  refine ⟨d, hd, hdl, ?_⟩
  intro Loc Ω _ _ _ path μ hμ noise P hG hT hgad
  exact hfail path μ hμ noise P hG (by omega) hgad fun j => absurd j.isLt (by omega)

end SurfaceComputation
