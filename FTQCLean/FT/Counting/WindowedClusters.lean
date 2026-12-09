/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.LabelComponents
import FTQCLean.FT.Counting.FractionalPeierls

/-!
# The windowed decoder: the cluster route to a logical failure bound

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §6.2 ("Overlapping recovery method"):
each window computes a minimal chain `E'`, acts on the part it trusts, and hands the boundary of
the rest (`E'_keep`) to the next window. `FTQCLean.FT.Counting.WindowedRecovery` proves the
consistency of the committed corrections and the per-window polygon bound; the implication from
a logical failure of the windowed decoder to a rare event was left open. This file proves it by
the cluster route recorded in `docs/paper-gaps/dklp_window_recovery.tex` (section "A cluster
route").

Window `k` has the residual `R_k = (F ∩ Λ_k) ∆ D_k` (`windowResidualAt`). The *carried part*
`E_k` (`carried`) is defined recursively: `E_0 = ∅`, and `E_{k+1}` is the part outside `κ_k` of
the connected components (in the label graph) of the adjusted residual `R'_k = R_k ∆ E_k`
(`adjusted`) that meet the commit set `κ_k`. The *pieces* of window `k` (`clusterPieces`) are the
union of those components.

* `adjusted_invariant`: **the deterministic claim.** Off the bad event `Bad` (some connected set
  `X` of at least `ℓ` labels has `|X| ≤ 6 |X ∩ F|`), for every window `k`: `E_k ⊆ κ_k`, the
  adjusted residual `R'_k` is closed at the interior of window `k` (the carried defects are
  explained by `E_k`), and every connected component of `R'_k` has fewer than `ℓ` labels. The
  inductive step compares each component `Z` of `R'_{k+1}` with `D_{k+1} ∆ Z` and joins to `Z`
  the components of `R'_k` it meets through `E_{k+1}`: the union `X` is connected and has
  `|X| ≤ 6 |X ∩ F|`.
* `residual_eq_symmAcc`: off `Bad`, the global residual `F ∆ K_n` is the symmetric difference
  of the pieces of all windows; each piece is a union of components that are closed relative to
  the boundary, connected, and have fewer than `ℓ` labels (`isRelClosed_compIn_pieces`).
* `logical_eq_zero_of_not_bad`: an observable that vanishes on such short closed sets vanishes
  on the global residual.
* `prob_logical_windowed_le`, `prob_logical_windowed_le_linear`: **the threshold.** For local
  stochastic noise of rate `p ≤ q ^ 6` and a label graph of degree at most `Δ`, the logical
  failure probability of the windowed decoder is at most
  `|ι| / (e Δ) · (2 e Δ q) ^ ℓ / (1 - 2 e Δ q)`, and at most
  `n M / (e Δ) · (2 e Δ q) ^ ℓ / (1 - 2 e Δ q)` when every commit set has at most `M` labels:
  linear in the number of windows.

**Scope restriction (geometric hypotheses and unit costs):** the geometry of the time slabs of
DKLP §6.2 enters through the hypotheses of `ClusterSchedule` (commit slabs of temporal length at
least `2ℓ`, at distance at least `ℓ` from the open future face), stated as properties of
connected sets of fewer than `ℓ` (or `2ℓ`) labels; they are not derived here for a concrete
toric schedule. The window decoders are minimum-cardinality decoders (all labels of equal cost),
whereas DKLP weigh data and readout errors differently; and the bad event is controlled at
fraction `1/6`, so the threshold `(2 e Δ) ^ (-6)` (`(20 e) ^ (-6)` on the toric spacetime
lattice, `Toric.TimeBoundary.prob_bad_le`) is far below the per-window polygon bound. Documented
in `docs/paper-gaps/dklp_window_recovery.tex`.
-/

namespace LabelledCycles

open Finset SimpleGraph
open scoped symmDiff

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V] {n : ℕ}

/-! ### Windows indexed by natural numbers -/

namespace WindowSchedule

/-- The labels window `k` may use, and `∅` for `k ≥ n` (DKLP §6.2). -/
def labAt (W : WindowSchedule ι V n) (k : ℕ) : Finset ι :=
  if h : k < n then W.lab ⟨k, h⟩ else ∅

/-- The labels whose decisions window `k` commits, and `∅` for `k ≥ n` (DKLP §6.2). -/
def comAt (W : WindowSchedule ι V n) (k : ℕ) : Finset ι :=
  if h : k < n then W.com ⟨k, h⟩ else ∅

/-- The interior vertices of window `k`; no vertex for `k ≥ n` (DKLP §6.2). -/
def intAt (W : WindowSchedule ι V n) (k : ℕ) (v : V) : Prop :=
  ∃ h : k < n, W.int ⟨k, h⟩ v

omit [DecidableEq ι] [DecidableEq V] in
theorem labAt_fin (W : WindowSchedule ι V n) (j : Fin n) : W.labAt j = W.lab j := by
  simp [labAt]

omit [DecidableEq ι] [DecidableEq V] in
theorem comAt_fin (W : WindowSchedule ι V n) (j : Fin n) : W.comAt j = W.com j := by
  simp [comAt]

omit [DecidableEq ι] [DecidableEq V] in
theorem intAt_fin (W : WindowSchedule ι V n) (j : Fin n) (v : V) : W.intAt j v ↔ W.int j v := by
  simp [intAt]

omit [DecidableEq ι] [DecidableEq V] in
theorem labAt_mk (W : WindowSchedule ι V n) {k : ℕ} (h : k < n) : W.labAt k = W.lab ⟨k, h⟩ := by
  simp [labAt, h]

omit [DecidableEq ι] [DecidableEq V] in
theorem comAt_mk (W : WindowSchedule ι V n) {k : ℕ} (h : k < n) : W.comAt k = W.com ⟨k, h⟩ := by
  simp [comAt, h]

omit [DecidableEq ι] [DecidableEq V] in
theorem comAt_of_le (W : WindowSchedule ι V n) {k : ℕ} (h : n ≤ k) : W.comAt k = ∅ := by
  simp [comAt, show ¬k < n by omega]

end WindowSchedule

/-! ### Hypotheses -/

/-- **Geometric hypotheses on a window schedule** (DKLP §6.2 with time slabs; see
`docs/paper-gaps/dklp_window_recovery.tex`, "A cluster route"). They say, for the label graph
`labelGraph ends`, that commit slabs are long and far from the open future face:

* `com_sub`, `early`: a window commits only its own labels, and no later window may use a label
  committed earlier;
* `int_labels`, `int_not_bd`: a label at an interior vertex of window `k` is a label of window
  `k` or a committed label of window `k - 1`; interior vertices are not boundary vertices;
* `reach`: a connected set of fewer than `ℓ` labels of window `k` meeting `κ_k` lies in
  `κ_k ∪ κ_{k+1}` (`κ_n = ∅`, so the last window commits it entirely);
* `closed`: its non-boundary vertices are interior to window `k`;
* `far`: its labels outside `κ_k` meet no interior vertex of window `k + 2`;
* `sep`: no connected set of fewer than `2ℓ` labels meets both `κ_k` and `κ_{k+2}`;
* `cover`: every label is committed by some window. -/
structure ClusterSchedule (ends : ι → V × V) (bd : V → Prop) (W : WindowSchedule ι V n)
    (ℓ : ℕ) : Prop where
  com_sub : ∀ k, W.comAt k ⊆ W.labAt k
  early : ∀ k j, k < j → Disjoint (W.comAt k) (W.labAt j)
  int_labels : ∀ k v i, W.intAt k v → Incident ends i v → i ∈ W.labAt k ∪ W.comAt (k - 1)
  int_not_bd : ∀ k v, W.intAt k v → ¬bd v
  reach : ∀ k X, X ⊆ W.labAt k → (labelGraph ends).IsConnectedFinset X → X.card < ℓ →
    (X ∩ W.comAt k).Nonempty → X \ W.comAt k ⊆ W.comAt (k + 1)
  closed : ∀ k X, X ⊆ W.labAt k → (labelGraph ends).IsConnectedFinset X → X.card < ℓ →
    (X ∩ W.comAt k).Nonempty → ∀ i ∈ X, ∀ v, Incident ends i v → ¬bd v → W.intAt k v
  far : ∀ k X, X ⊆ W.labAt k → (labelGraph ends).IsConnectedFinset X → X.card < ℓ →
    (X ∩ W.comAt k).Nonempty → ∀ i ∈ X \ W.comAt k, ∀ v, W.intAt (k + 2) v → ¬Incident ends i v
  sep : ∀ k X, (labelGraph ends).IsConnectedFinset X → X.card < 2 * ℓ →
    (X ∩ W.comAt k).Nonempty → Disjoint X (W.comAt (k + 2))
  cover : ∀ i, ∃ k, i ∈ W.comAt k

/-- **Minimum-cardinality window decoders** (DKLP §6.2 with unit costs): each window decoder
uses only the labels of its window, meets the parities it is given at the interior of its
window, and has the fewest labels among all such sets. -/
structure IsMinWindowDecoder (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) : Prop where
  lab : ∀ j τ, dec j τ ⊆ W.lab j
  syn : ∀ F j v, W.int j v →
    marks ends (windowOutput ends W dec F j) v = windowTarget ends W dec F j v
  min : ∀ F j G, G ⊆ W.lab j → (∀ v, W.int j v → marks ends G v = windowTarget ends W dec F j v) →
    (windowOutput ends W dec F j).card ≤ G.card

/-- **The bad event at fraction `1/6`** (`docs/paper-gaps/dklp_window_recovery.tex`): some
connected set `X` of at least `ℓ` labels has `|X| ≤ 6 |X ∩ F|`. -/
def ClusterBad (ends : ι → V × V) (ℓ : ℕ) (F : Finset ι) : Prop :=
  ∃ X : Finset ι, ℓ ≤ X.card ∧ (labelGraph ends).IsConnectedFinset X ∧ X.card ≤ 6 * (X ∩ F).card

/-! ### The carried parts -/

/-- The residual of window `k`, `(F ∩ Λ_k) ∆ D_k`, and `∅` for `k ≥ n` (DKLP §6.2). -/
def windowResidualAt (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (k : ℕ) : Finset ι :=
  if h : k < n then (F ∩ W.lab ⟨k, h⟩) ∆ windowOutput ends W dec F ⟨k, h⟩ else ∅

/-- **The carried parts** `E_k` (DKLP §6.2, the part of `E'_keep` explaining the carried
defects): `E_0 = ∅`, and `E_{k+1}` is the part outside `κ_k` of the components of
`R_k ∆ E_k` that meet `κ_k`. -/
noncomputable def carried (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | k + 1 => (labelGraph ends).reachSet (windowResidualAt ends W dec F k ∆ carried ends W dec F k)
      (W.comAt k) \ W.comAt k

/-- The adjusted residual `R'_k = R_k ∆ E_k` of window `k` (DKLP §6.2). -/
noncomputable def adjusted (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (k : ℕ) : Finset ι :=
  windowResidualAt ends W dec F k ∆ carried ends W dec F k

/-- The pieces of window `k`: the union of the components of `R'_k` that meet `κ_k`
(DKLP §6.2, the components of `E'` acted upon). -/
noncomputable def clusterPieces (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (k : ℕ) : Finset ι :=
  (labelGraph ends).reachSet (adjusted ends W dec F k) (W.comAt k)

/-- The symmetric difference of the pieces of the first `m` windows. -/
noncomputable def symmAcc (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) : ℕ → Finset ι
  | 0 => ∅
  | m + 1 => symmAcc ends W dec F m ∆ clusterPieces ends W dec F m

theorem carried_succ (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (k : ℕ) :
    carried ends W dec F (k + 1) = clusterPieces ends W dec F k \ W.comAt k := rfl

/-! ### Elementary facts -/

section Facts

variable {ends : ι → V × V} {bd : V → Prop} {W : WindowSchedule ι V n}
  {dec : Fin n → (V → F2) → Finset ι} {F : Finset ι} {ℓ k : ℕ}

theorem windowResidualAt_subset (hD : IsMinWindowDecoder ends W dec) (k : ℕ) :
    windowResidualAt ends W dec F k ⊆ W.labAt k := by
  unfold windowResidualAt WindowSchedule.labAt
  split_ifs with h
  · intro i hi
    rcases mem_symmDiff.mp hi with ⟨hi, -⟩ | ⟨hi, -⟩
    · exact (mem_inter.mp hi).2
    · exact hD.lab _ _ hi
  · exact Subset.rfl

theorem mem_clusterPieces {i : ι} : i ∈ clusterPieces ends W dec F k ↔
    i ∈ adjusted ends W dec F k ∧
      ((labelGraph ends).compIn (adjusted ends W dec F k) i ∩ W.comAt k).Nonempty :=
  mem_reachSet

theorem clusterPieces_subset : clusterPieces ends W dec F k ⊆ adjusted ends W dec F k :=
  reachSet_subset _ _ _

theorem carried_subset_adjusted_of :
    carried ends W dec F (k + 1) ⊆ adjusted ends W dec F k :=
  sdiff_subset.trans clusterPieces_subset

omit [DecidableEq V] in
/-- A union of components of `S` is closed under adjacency inside `S`. -/
theorem reachSet_saturated {S K T : Finset ι} (hT : T = (labelGraph ends).reachSet S K) :
    ∀ i ∈ T, ∀ j ∈ S, (labelGraph ends).Adj i j → j ∈ T := by
  subst hT
  intro i hi j hj hadj
  exact compIn_subset_reachSet hi (compIn_isolated (self_mem_compIn (reachSet_subset _ _ _ hi))
    hj hadj)

omit [DecidableEq ι] [DecidableEq V] in
/-- A component of `S` is closed under adjacency inside `S`. -/
theorem compIn_saturated {S : Finset ι} {u : ι} :
    ∀ i ∈ (labelGraph ends).compIn S u, ∀ j ∈ S, (labelGraph ends).Adj i j →
      j ∈ (labelGraph ends).compIn S u :=
  fun _ hi _ hj hadj => compIn_isolated hi hj hadj

omit [DecidableEq ι] in
/-- A component of a set that is closed at the vertices satisfying `P` is closed there. -/
theorem marks_compIn_eq_zero [Finite ι] {S : Finset ι} {u : ι} {P : V → Prop}
    (hS : ∀ v, P v → marks ends S v = 0) {v : V} (hv : P v) :
    marks ends ((labelGraph ends).compIn S u) v = 0 := by
  by_cases h : ∃ i ∈ (labelGraph ends).compIn S u, Incident ends i v
  · obtain ⟨i, hi, hiv⟩ := h
    rw [marks_of_saturated ends (compIn_subset _ _ _) compIn_saturated hi hiv, hS v hv]
  · push Not at h
    exact marks_eq_zero_of_not_incident ends h

private theorem card_inter_le_of_toggle {D Z : Finset ι} (h : D.card ≤ (D ∆ Z).card) :
    (Z ∩ D).card ≤ (Z \ D).card := by
  have h1 : (D ∆ Z).card = (D \ Z).card + (Z \ D).card := by
    rw [symmDiff_def, sup_eq_union, card_union_of_disjoint disjoint_sdiff_sdiff]
  have h2 := card_sdiff_add_card_inter D Z
  have h3 : (D ∩ Z).card = (Z ∩ D).card := by rw [inter_comm]
  omega

/-- **The toggle inequality for a window** (DKLP §5.2, used in §6.2). If `Z` lies in the
adjusted residual `R'_k` and in the labels of window `k`, and is closed at the interior of the
window, then `|Z| ≤ 2 |Z ∩ F| + 2 |Z ∩ E_k|`: toggling `Z` in the window's output meets the same
parities, so it does not decrease the number of labels. -/
theorem card_le_of_closed [Finite ι] (hD : IsMinWindowDecoder ends W dec) {k : ℕ} (hk : k < n)
    {Z : Finset ι} (hZ : Z ⊆ adjusted ends W dec F k) (hZl : Z ⊆ W.labAt k)
    (hclosed : ∀ v, W.intAt k v → marks ends Z v = 0) :
    Z.card ≤ 2 * (Z ∩ F).card + 2 * (Z ∩ carried ends W dec F k).card := by
  set j : Fin n := ⟨k, hk⟩
  set D := windowOutput ends W dec F j
  have hDl : D ⊆ W.lab j := hD.lab _ _
  have hZl' : Z ⊆ W.lab j := by simpa [WindowSchedule.labAt, hk] using hZl
  have hmin := hD.min F j (D ∆ Z) (fun i hi => by
      rcases mem_symmDiff.mp hi with ⟨h, -⟩ | ⟨h, -⟩
      · exact hDl h
      · exact hZl' h)
    (fun v hv => by
      rw [marks_symmDiff, Pi.add_apply, hclosed v ⟨hk, hv⟩, add_zero, hD.syn F j v hv])
  have htog : (Z ∩ D).card ≤ (Z \ D).card := card_inter_le_of_toggle hmin
  have hsub : Z \ D ⊆ (Z ∩ F) ∪ (Z ∩ carried ends W dec F k) := by
    intro i hi
    obtain ⟨hiZ, hiD⟩ := mem_sdiff.mp hi
    have hiA := hZ hiZ
    simp only [adjusted, windowResidualAt, hk, ↓reduceDIte, mem_symmDiff, mem_inter] at hiA
    simp only [mem_union, mem_inter]
    change i ∉ windowOutput ends W dec F ⟨k, hk⟩ at hiD
    tauto
  have hsplit : (Z ∩ D).card + (Z \ D).card = Z.card := card_inter_add_card_sdiff Z D
  have hle : (Z \ D).card ≤ (Z ∩ F).card + (Z ∩ carried ends W dec F k).card :=
    (card_le_card hsub).trans (card_union_le _ _)
  omega

end Facts

/-! ### The induction over windows -/

section Induction

variable {ends : ι → V × V} {bd : V → Prop} {W : WindowSchedule ι V n}
  {dec : Fin n → (V → F2) → Finset ι} {F : Finset ι} {ℓ : ℕ}

/-- The inductive invariant of window `k` (`docs/paper-gaps/dklp_window_recovery.tex`, claims
(i) and (ii)): `E_k ⊆ κ_k`; `R'_k` is closed at the interior of window `k`; its components have
fewer than `ℓ` labels; and each label of `E_k` comes from a short component of the previous
window that meets the previous commit set. -/
def WindowInvariant (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (ℓ k : ℕ) : Prop :=
  carried ends W dec F k ⊆ W.comAt k ∧
  (∀ v, W.intAt k v → marks ends (adjusted ends W dec F k) v = 0) ∧
  (∀ i ∈ adjusted ends W dec F k,
    ((labelGraph ends).compIn (adjusted ends W dec F k) i).card < ℓ) ∧
  ∀ e ∈ carried ends W dec F k, ∃ Y ⊆ W.labAt (k - 1), (labelGraph ends).IsConnectedFinset Y ∧
    Y.card < ℓ ∧ (Y ∩ W.comAt (k - 1)).Nonempty ∧ e ∈ Y ∧ e ∉ W.comAt (k - 1)

theorem adjusted_subset_labAt (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k) :
    adjusted ends W dec F k ⊆ W.labAt k := by
  intro i hi
  rcases mem_symmDiff.mp hi with ⟨h, -⟩ | ⟨h, -⟩
  · exact windowResidualAt_subset hD k h
  · exact hS.com_sub k (h1 h)

/-- The short components meeting `κ_k` are the origins of `E_{k+1}`. -/
theorem origin_succ (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinWindowDecoder ends W dec)
    {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k)
    (h3 : ∀ i ∈ adjusted ends W dec F k,
      ((labelGraph ends).compIn (adjusted ends W dec F k) i).card < ℓ) :
    ∀ e ∈ carried ends W dec F (k + 1), ∃ Y ⊆ W.labAt k, (labelGraph ends).IsConnectedFinset Y ∧
      Y.card < ℓ ∧ (Y ∩ W.comAt k).Nonempty ∧ e ∈ Y ∧ e ∉ W.comAt k := by
  intro e he
  rw [carried_succ] at he
  obtain ⟨hpe, hec⟩ := mem_sdiff.mp he
  obtain ⟨heA, hK⟩ := mem_reachSet.mp hpe
  exact ⟨_, (compIn_subset _ _ _).trans (adjusted_subset_labAt hS hD h1),
    isConnectedFinset_compIn heA, h3 e heA, hK, self_mem_compIn heA, hec⟩

theorem carried_succ_subset (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k)
    (h3 : ∀ i ∈ adjusted ends W dec F k,
      ((labelGraph ends).compIn (adjusted ends W dec F k) i).card < ℓ) :
    carried ends W dec F (k + 1) ⊆ W.comAt (k + 1) := by
  intro e he
  obtain ⟨Y, hYl, hYc, hYs, hYk, heY, hek⟩ := origin_succ hS hD h1 h3 e he
  exact hS.reach k Y hYl hYc hYs hYk (mem_sdiff.mpr ⟨heY, hek⟩)

omit [DecidableEq V] in
private theorem inter_eq_aux {R E K M : Finset ι} (hMK : M ∩ K = (R ∆ E) ∩ K) (hEK : E ⊆ K)
    (hM : M ⊆ R ∆ E) : R ∩ K = M ∆ (M \ K) ∆ E := by
  ext i
  have h1 := congrArg (i ∈ ·) hMK
  have h2 := @hEK i
  have h3 := @hM i
  simp only [eq_iff_iff, mem_inter, mem_symmDiff] at h1 h3
  by_cases hR : i ∈ R <;> by_cases hE : i ∈ E <;> by_cases hK : i ∈ K <;>
    by_cases hm : i ∈ M <;> simp_all [mem_symmDiff]

/-- On the commit set of window `k`, the residual of window `k` is
`pieces_k ∆ E_{k+1} ∆ E_k`. -/
theorem windowResidualAt_inter_comAt {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k) :
    windowResidualAt ends W dec F k ∩ W.comAt k =
      clusterPieces ends W dec F k ∆ carried ends W dec F (k + 1) ∆ carried ends W dec F k := by
  rw [carried_succ]
  exact inter_eq_aux ((labelGraph ends).reachSet_inter (adjusted ends W dec F k) (W.comAt k))
    h1 clusterPieces_subset

/-- Parities of window `k + 1` at its interior: the residual `R_{k+1}` has the parities of
`R_k ∩ κ_k` (the carried defects). -/
theorem marks_windowResidualAt_succ [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) {k : ℕ} (hk : k + 1 < n) {v : V}
    (hv : W.intAt (k + 1) v) :
    marks ends (windowResidualAt ends W dec F (k + 1)) v =
      marks ends (windowResidualAt ends W dec F k ∩ W.comAt k) v := by
  set j : Fin n := ⟨k + 1, hk⟩
  have hvj : W.int j v := (WindowSchedule.intAt_fin W j v).mp hv
  have hdisj : ∀ a b : Fin n, a ≠ b → Disjoint (W.com a) (W.com b) := by
    intro a b hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
    · have := (hS.early a b h).mono_right (hS.com_sub b)
      simpa [WindowSchedule.comAt_fin] using this
    · have := (hS.early b a h).mono_right (hS.com_sub a)
      simpa [WindowSchedule.comAt_fin] using this.symm
  have key := marks_windowResidual ends W dec F j (fun a ha => by
      simpa [WindowSchedule.comAt_fin, WindowSchedule.labAt_fin] using hS.early a j ha)
    (hD.syn F j) hvj
  have hres : windowResidualAt ends W dec F (k + 1) =
      (F ∩ W.lab j) ∆ windowOutput ends W dec F j := by
    simp [windowResidualAt, hk, j]
  rw [hres, key]
  set S := F ∆ committed ends W dec F j
  -- labels of `S \ Λ_{k+1}` at `v` lie in `κ_k`
  have hsplit : S \ W.lab j = (S ∩ W.comAt k) ∆ ((S \ W.lab j) \ W.comAt k) := by
    have hdk : Disjoint (W.comAt k) (W.lab j) := by
      rw [← WindowSchedule.labAt_mk W hk]
      exact hS.early k (k + 1) (by omega)
    ext i
    have := fun h : i ∈ W.comAt k => disjoint_left.mp hdk h
    simp only [mem_symmDiff, mem_inter, mem_sdiff]
    tauto
  have hk' : k < n := by omega
  have hSK : S ∩ W.comAt k = windowResidualAt ends W dec F k ∩ W.comAt k := by
    rw [WindowSchedule.comAt_mk W hk']
    simp only [windowResidualAt, hk', ↓reduceDIte]
    have hci := committed_inter_com ends W dec F hdisj ⟨k, hk'⟩ (k + 1)
    have hlt : ((⟨k, hk'⟩ : Fin n) : ℕ) < k + 1 := by simp
    simp only [hlt, ↓reduceIte] at hci
    have hcl : W.com ⟨k, hk'⟩ ⊆ W.lab ⟨k, hk'⟩ := by
      rw [← WindowSchedule.comAt_mk W hk', ← WindowSchedule.labAt_mk W hk']
      exact hS.com_sub k
    change (F ∆ committed ends W dec F (k + 1)) ∩ _ = _
    ext i
    have h1 := congrArg (i ∈ ·) hci
    have h2 := @hcl i
    simp only [eq_iff_iff, mem_inter] at h1
    simp only [mem_inter, mem_symmDiff] at h1 ⊢
    tauto
  rw [hsplit, marks_symmDiff_apply_of_not_incident, hSK]
  · intro i hi hiv
    obtain ⟨⟨-, hil⟩, hik⟩ := mem_sdiff.mp hi |>.imp_left mem_sdiff.mp
    rcases mem_union.mp (hS.int_labels (k + 1) v i hv hiv) with h | h
    · exact hil (by rwa [WindowSchedule.labAt_mk W hk] at h)
    · exact hik (by simpa using h)

/-- **Closedness step** (claim (i) of the cluster route): if the invariant holds at window `k`,
the adjusted residual of window `k + 1` is closed at the interior of window `k + 1`. -/
theorem closed_succ [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) {k : ℕ} (hk : k + 1 < n)
    (hinv : WindowInvariant ends W dec F ℓ k) {v : V} (hv : W.intAt (k + 1) v) :
    marks ends (adjusted ends W dec F (k + 1)) v = 0 := by
  obtain ⟨h1, h2, h3, h4⟩ := hinv
  have hvbd := hS.int_not_bd _ _ hv
  -- the pieces of window `k` have even parity at `v`
  have hpieces : marks ends (clusterPieces ends W dec F k) v = 0 := by
    by_cases h : ∃ i ∈ clusterPieces ends W dec F k, Incident ends i v
    · obtain ⟨i, hi, hiv⟩ := h
      have hiA := clusterPieces_subset hi
      obtain ⟨-, hK⟩ := mem_clusterPieces.mp hi
      have hvk := hS.closed k ((labelGraph ends).compIn (adjusted ends W dec F k) i)
        ((compIn_subset _ _ _).trans (adjusted_subset_labAt hS hD h1))
        (isConnectedFinset_compIn hiA) (h3 i hiA) hK i (self_mem_compIn hiA) v hiv hvbd
      rw [marks_of_saturated ends clusterPieces_subset (reachSet_saturated rfl) hi hiv]
      exact h2 v hvk
    · push Not at h
      exact marks_eq_zero_of_not_incident ends h
  -- the carried part of window `k` meets no interior vertex of window `k + 1`
  have hold : marks ends (carried ends W dec F k) v = 0 := by
    refine marks_eq_zero_of_not_incident ends fun e he hev => ?_
    obtain ⟨Y, hYl, hYc, hYs, hYk, heY, hek⟩ := h4 e he
    have hk1 : 1 ≤ k := by
      rcases k with _ | k
      · simp [carried] at he
      · omega
    have := hS.far (k - 1) Y hYl hYc hYs hYk e (mem_sdiff.mpr ⟨heY, hek⟩) v
      (by rwa [show k - 1 + 2 = k + 1 by omega])
    exact this hev
  have hres := marks_windowResidualAt_succ hS hD hk hv (F := F)
  rw [windowResidualAt_inter_comAt h1, marks_symmDiff, marks_symmDiff, Pi.add_apply,
    Pi.add_apply, hpieces, hold, zero_add, add_zero] at hres
  rw [adjusted, marks_symmDiff, Pi.add_apply, hres]
  exact F2.add_self _

/-- Closedness of window `0`: its residual has even parity at its interior. -/
theorem closed_zero [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) (hn : 0 < n) {v : V} (hv : W.intAt 0 v) :
    marks ends (adjusted ends W dec F 0) v = 0 := by
  set j : Fin n := ⟨0, hn⟩
  have hvj : W.int j v := (WindowSchedule.intAt_fin W j v).mp hv
  have key := marks_windowResidual ends W dec F j
    (fun a ha => absurd (Fin.lt_def.mp ha) (by simp [j])) (hD.syn F j) hvj
  have hadj : adjusted ends W dec F 0 = (F ∩ W.lab j) ∆ windowOutput ends W dec F j := by
    simp [adjusted, carried, windowResidualAt, hn, j]
  rw [hadj, key]
  refine marks_eq_zero_of_not_incident ends fun i hi hiv => ?_
  have hil := (mem_sdiff.mp hi).2
  rcases mem_union.mp (hS.int_labels 0 v i hv hiv) with h | h
  · exact hil (by rwa [WindowSchedule.labAt_mk W hn] at h)
  · have := hS.com_sub 0 h
    exact hil (by rwa [WindowSchedule.labAt_mk W hn] at this)

/-- **Shortness step** (claim (ii) of the cluster route). Let `R'_k` be closed at the interior
of window `k`, let `E_k ⊆ κ_k` lie in a set `P` whose components through `E_k` satisfy
`|C| ≤ 2 |C ∩ F|`. Off the bad event, every component of `R'_k` has fewer than `ℓ` labels: a
component `Z` and the components of `P` it meets through `E_k` form a connected set `X` with
`|X| ≤ 6 |X ∩ F|`. -/
theorem short_of [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) {k : ℕ} (hk : k < n)
    (h1 : carried ends W dec F k ⊆ W.comAt k)
    (h2 : ∀ v, W.intAt k v → marks ends (adjusted ends W dec F k) v = 0)
    {P : Finset ι} (hEP : carried ends W dec F k ⊆ P)
    (hcomp : ∀ e ∈ carried ends W dec F k,
      ((labelGraph ends).compIn P e).card ≤ 2 * ((labelGraph ends).compIn P e ∩ F).card)
    (hnot : ¬ClusterBad ends ℓ F) :
    ∀ i ∈ adjusted ends W dec F k,
      ((labelGraph ends).compIn (adjusted ends W dec F k) i).card < ℓ := by
  intro i hi
  set A := adjusted ends W dec F k
  set E := carried ends W dec F k
  set Gr := labelGraph ends
  set Z := Gr.compIn A i
  have hZA : Z ⊆ A := compIn_subset _ _ _
  have hZc : Gr.IsConnectedFinset Z := isConnectedFinset_compIn hi
  have hZ : Z.card ≤ 2 * (Z ∩ F).card + 2 * (Z ∩ E).card :=
    card_le_of_closed hD hk hZA (hZA.trans (adjusted_subset_labAt hS hD h1))
      fun v hv => marks_compIn_eq_zero h2 hv
  set W' := Gr.reachSet P (Z ∩ E)
  have hW'P : W' ⊆ P := reachSet_subset _ _ _
  have hW'sat : ∀ u ∈ W', Gr.compIn P u ⊆ W' := fun u hu => compIn_subset_reachSet hu
  have hW' : W'.card ≤ 2 * (W' ∩ F).card := by
    refine Gr.card_le_of_saturated hW'sat hW'P fun u hu => ?_
    obtain ⟨-, e, he⟩ := mem_reachSet.mp hu
    obtain ⟨heC, heZE⟩ := mem_inter.mp he
    rw [← compIn_eq_of_mem heC]
    exact hcomp e (mem_inter.mp heZE).2
  have hZEW : Z ∩ E ⊆ W' := by
    intro e he
    have heP := hEP (mem_inter.mp he).2
    exact mem_reachSet.mpr ⟨heP, e, mem_inter.mpr ⟨self_mem_compIn heP, he⟩⟩
  set X := Z ∪ W'
  have hXc : Gr.IsConnectedFinset X := by
    refine IsConnectedFinset.of_star hZc subset_union_left fun x hx => ?_
    rcases mem_union.mp hx with hx | hx
    · exact ⟨Z, subset_union_left, hZc, hx, ⟨x, mem_inter.mpr ⟨hx, hx⟩⟩⟩
    · obtain ⟨hxP, e, he⟩ := mem_reachSet.mp hx
      obtain ⟨heC, heZE⟩ := mem_inter.mp he
      refine ⟨Gr.compIn P x, (hW'sat x hx).trans subset_union_right,
        isConnectedFinset_compIn hxP, self_mem_compIn hxP,
        ⟨e, mem_inter.mpr ⟨heC, (mem_inter.mp heZE).1⟩⟩⟩
  by_contra hlong
  push Not at hlong
  apply hnot
  refine ⟨X, hlong.trans (card_le_card subset_union_left), hXc, ?_⟩
  have e1 : (Z \ W').card + W'.card = X.card := card_sdiff_add_card Z W'
  have e2 := card_sdiff_add_card_inter Z W'
  have e3 : (Z ∩ E).card ≤ (Z ∩ W').card := card_le_card (subset_inter inter_subset_left hZEW)
  have e4 : (Z ∩ W').card ≤ W'.card := card_le_card inter_subset_right
  have e5 : (Z ∩ F).card ≤ ((Z \ W') ∩ F).card + (W' ∩ F).card := by
    calc (Z ∩ F).card ≤ (((Z \ W') ∩ F) ∪ (W' ∩ F)).card := card_le_card fun x hx => by
          simp only [mem_inter, mem_union, mem_sdiff] at hx ⊢
          tauto
      _ ≤ _ := card_union_le _ _
  have e6 : ((Z \ W') ∩ F).card + (W' ∩ F).card = (X ∩ F).card := by
    rw [← card_union_of_disjoint]
    · congr 1
      ext x
      simp only [X, mem_inter, mem_union, mem_sdiff]
      tauto
    · exact disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hx').1
  omega

/-- **The deterministic claim of the cluster route** (DKLP §6.2;
`docs/paper-gaps/dklp_window_recovery.tex`, claims (i) and (ii)). Off the bad event, the
invariant holds at every window. -/
theorem adjusted_invariant [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinWindowDecoder ends W dec) (hnot : ¬ClusterBad ends ℓ F) :
    ∀ k < n, WindowInvariant ends W dec F ℓ k := by
  intro k
  induction k with
  | zero =>
    intro hn
    have h1 : carried ends W dec F 0 ⊆ W.comAt 0 := by simp [carried]
    have h2 := fun v (hv : W.intAt 0 v) => closed_zero hS hD hn hv (F := F)
    refine ⟨h1, h2, short_of hS hD hn h1 h2 (P := ∅) (by simp [carried])
      (by simp [carried]) hnot, by simp [carried]⟩
  | succ k ih =>
    intro hk
    have hinv := ih (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have h1' := carried_succ_subset hS hD h1 h3
    have h2' := fun v (hv : W.intAt (k + 1) v) => closed_succ hS hD hk ⟨h1, h2, h3, h4⟩ hv
    refine ⟨h1', h2', ?_, by simpa using origin_succ hS hD h1 h3⟩
    refine short_of hS hD hk h1' h2' (P := adjusted ends W dec F k) carried_subset_adjusted_of
      ?_ hnot
    intro e he
    set C := (labelGraph ends).compIn (adjusted ends W dec F k) e
    have heA := carried_subset_adjusted_of he
    have hCl : C ⊆ W.labAt k := (compIn_subset _ _ _).trans (adjusted_subset_labAt hS hD h1)
    -- `C` meets no label of `E_k`, by the separation of commit slabs
    have hCE : C ∩ carried ends W dec F k = ∅ := by
      refine eq_empty_of_forall_notMem fun x hx => ?_
      obtain ⟨hxC, hxE⟩ := mem_inter.mp hx
      obtain ⟨Y, hYl, hYc, hYs, hYk, hxY, -⟩ := h4 x hxE
      have hk1 : 1 ≤ k := by
        rcases k with _ | k
        · simp [carried] at hxE
        · omega
      have hXc : (labelGraph ends).IsConnectedFinset (C ∪ Y) := by
        refine IsConnectedFinset.of_star (isConnectedFinset_compIn heA) subset_union_left
          fun z hz => ?_
        rcases mem_union.mp hz with hz | hz
        · exact ⟨C, subset_union_left, isConnectedFinset_compIn heA, hz,
            ⟨z, mem_inter.mpr ⟨hz, hz⟩⟩⟩
        · exact ⟨Y, subset_union_right, hYc, hz, ⟨x, mem_inter.mpr ⟨hxY, hxC⟩⟩⟩
      have hsep := hS.sep (k - 1) (C ∪ Y) hXc
        (by have := card_union_le C Y; have hCs : C.card < ℓ := h3 e heA; omega)
        (hYk.mono (inter_subset_inter_right subset_union_right))
      rw [show k - 1 + 2 = k + 1 by omega] at hsep
      exact disjoint_left.mp hsep (mem_union_left _ (self_mem_compIn heA)) (h1' he)
    have := card_le_of_closed hD (show k < n by omega) (compIn_subset _ _ _) hCl
      fun v hv => marks_compIn_eq_zero h2 hv
    rw [hCE, card_empty] at this
    omega

end Induction

end LabelledCycles
