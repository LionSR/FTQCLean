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
the cluster route recorded in `docs/paper-gaps/dklp02_window_recovery.tex` (section "A cluster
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
  the boundary, connected, and have fewer than `ℓ` labels (`isRelClosed_componentOf_pieces`).
* `logical_eq_zero_of_not_bad`: an observable that vanishes on such short closed sets vanishes
  on the global residual.
* `prob_logical_windowed_le`, `prob_logical_windowed_le_linear`: **the threshold.** For local
  stochastic noise of rate `p ≤ q ^ 6` and a label graph of degree at most `Δ`, the logical
  failure probability of the windowed decoder is at most
  `|ι| / (e Δ) · (2 e Δ q) ^ ℓ / (1 - 2 e Δ q)`, and at most
  `n M / (e Δ) · (2 e Δ q) ^ ℓ / (1 - 2 e Δ q)` when every commit set has at most `M` labels:
  linear in the number of windows.
* `IsMinCostWindowDecoder`, `ClusterBadCost`, `logical_eq_zero_of_not_badCost`,
  `prob_logical_windowed_le_cost`: **the same with costs.** The induction is carried out for
  window decoders minimising any nonnegative cost `∑ i, c i` (DKLP's weight
  `H log((1-p)/p) + V log((1-q)/q)`, eq. (weight)); the bad event becomes a connected set `X` of
  at least `ℓ` labels with `c(X) ≤ 6 c(X ∩ F)`, and its probability is bounded for rates
  `r ≤ e ^ (-c)` with `e ^ (-c) ≤ q ^ 6`. The unit-cost statements are the case `c = 1`
  (`IsMinWindowDecoder.toCost`, `clusterBadCost_one_iff`).

**Scope restriction (geometric hypotheses):** the geometry of the time slabs of
DKLP §6.2 enters through the hypotheses of `ClusterSchedule` (commit slabs of temporal length at
least `2ℓ`, at distance at least `ℓ` from the open future face), stated as properties of
connected sets of fewer than `ℓ` (or `2ℓ`) labels; they are derived for the toric slab schedule
in `FTQCLean.FT.Counting.ToricSlabSchedule`. The bad event is controlled at
fraction `1/6`, so the threshold `(2 e Δ) ^ (-6)` (`(20 e) ^ (-6)` on the toric spacetime
lattice, `Toric.TimeBoundary.prob_clusterBad_le`) is far below the per-window polygon bound.
Documented in `docs/paper-gaps/dklp02_window_recovery.tex`.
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
`docs/paper-gaps/dklp02_window_recovery.tex`, "A cluster route"). They say, for the label graph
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

/-- **The bad event at fraction `1/6`** (`docs/paper-gaps/dklp02_window_recovery.tex`): some
connected set `X` of at least `ℓ` labels has `|X| ≤ 6 |X ∩ F|`. -/
def ClusterBad (ends : ι → V × V) (ℓ : ℕ) (F : Finset ι) : Prop :=
  ∃ X : Finset ι, ℓ ≤ X.card ∧ (labelGraph ends).IsConnectedFinset X ∧ X.card ≤ 6 * (X ∩ F).card

/-- **Minimum-cost window decoders** (DKLP §6.2, with the weight of eq. (weight), toric.tex
lines 751–772: a chain with `H` horizontal and `V` vertical links weighs
`H log((1-p)/p) + V log((1-q)/q)`). Each window decoder uses only the labels of its window, meets
the parities it is given at the interior of its window, and has the least total cost
`∑ i, c i` among all such sets. -/
structure IsMinCostWindowDecoder (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (c : ι → ℝ) : Prop where
  lab : ∀ j τ, dec j τ ⊆ W.lab j
  syn : ∀ F j v, W.int j v →
    marks ends (windowOutput ends W dec F j) v = windowTarget ends W dec F j v
  min : ∀ F j G, G ⊆ W.lab j → (∀ v, W.int j v → marks ends G v = windowTarget ends W dec F j v) →
    ∑ i ∈ windowOutput ends W dec F j, c i ≤ ∑ i ∈ G, c i

/-- A minimum-cardinality window decoder is a minimum-cost window decoder for unit costs. -/
theorem IsMinWindowDecoder.toCost {ends : ι → V × V} {W : WindowSchedule ι V n}
    {dec : Fin n → (V → F2) → Finset ι} (hD : IsMinWindowDecoder ends W dec) :
    IsMinCostWindowDecoder ends W dec (fun _ => 1) :=
  ⟨hD.lab, hD.syn, fun F j G hG hGv => by simpa using hD.min F j G hG hGv⟩

/-- **The bad event at cost fraction `1/6`** (`docs/paper-gaps/dklp02_window_recovery.tex`, the
cluster route with costs): some connected set `X` of at least `ℓ` labels carries at least a sixth
of its cost on faulty labels, `∑_{X} c ≤ 6 ∑_{X ∩ F} c`. -/
def ClusterBadCost (ends : ι → V × V) (ℓ : ℕ) (c : ι → ℝ) (F : Finset ι) : Prop :=
  ∃ X : Finset ι, ℓ ≤ X.card ∧ (labelGraph ends).IsConnectedFinset X ∧
    ∑ i ∈ X, c i ≤ 6 * ∑ i ∈ X ∩ F, c i

omit [DecidableEq V] in
/-- With unit costs the bad event at cost fraction `1/6` is the bad event `ClusterBad`. -/
theorem clusterBadCost_one_iff {ends : ι → V × V} {ℓ : ℕ} {F : Finset ι} :
    ClusterBadCost ends ℓ (fun _ => 1) F ↔ ClusterBad ends ℓ F := by
  constructor <;> rintro ⟨X, h1, h2, h3⟩ <;> refine ⟨X, h1, h2, ?_⟩
  · simp only [sum_const, nsmul_eq_mul, mul_one] at h3
    exact_mod_cast h3
  · simp only [sum_const, nsmul_eq_mul, mul_one]
    exact_mod_cast h3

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
  {dec : Fin n → (V → F2) → Finset ι} {F : Finset ι} {ℓ k : ℕ} {c : ι → ℝ}

theorem windowResidualAt_subset (hD : IsMinCostWindowDecoder ends W dec c) (k : ℕ) :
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
      ((labelGraph ends).componentOf (adjusted ends W dec F k) i ∩ W.comAt k).Nonempty :=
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
  exact componentOf_subset_reachSet hi (mem_componentOf_of_adj (self_mem_componentOf
    (reachSet_subset _ _ _ hi))
    hj hadj)

omit [DecidableEq ι] [DecidableEq V] in
/-- A component of `S` is closed under adjacency inside `S`. -/
theorem componentOf_saturated {S : Finset ι} {u : ι} :
    ∀ i ∈ (labelGraph ends).componentOf S u, ∀ j ∈ S, (labelGraph ends).Adj i j →
      j ∈ (labelGraph ends).componentOf S u :=
  fun _ hi _ hj hadj => mem_componentOf_of_adj hi hj hadj

omit [DecidableEq ι] in
/-- A component of a set that is closed at the vertices satisfying `P` is closed there. -/
theorem marks_componentOf_eq_zero [Finite ι] {S : Finset ι} {u : ι} {P : V → Prop}
    (hS : ∀ v, P v → marks ends S v = 0) {v : V} (hv : P v) :
    marks ends ((labelGraph ends).componentOf S u) v = 0 := by
  by_cases h : ∃ i ∈ (labelGraph ends).componentOf S u, Incident ends i v
  · obtain ⟨i, hi, hiv⟩ := h
    rw [marks_of_saturated ends (componentOf_subset _ _ _) componentOf_saturated hi hiv, hS v hv]
  · push Not at h
    exact marks_eq_zero_of_not_incident ends h

omit [DecidableEq V] in
/-- The cost of a union of two sets is at most the sum of their costs, for nonnegative costs. -/
theorem sum_union_le_of_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) (A B : Finset ι) :
    ∑ i ∈ A ∪ B, c i ≤ ∑ i ∈ A, c i + ∑ i ∈ B, c i := by
  have := sum_union_inter (s₁ := A) (s₂ := B) (f := c)
  have h0 : 0 ≤ ∑ i ∈ A ∩ B, c i := sum_nonneg fun i _ => hc i
  linarith

omit [DecidableEq ι] [DecidableEq V] in
/-- The cost is monotone under inclusion, for nonnegative costs. -/
theorem sum_le_sum_of_subset_nonneg {c : ι → ℝ} (hc : ∀ i, 0 ≤ c i) {A B : Finset ι}
    (h : A ⊆ B) : ∑ i ∈ A, c i ≤ ∑ i ∈ B, c i :=
  sum_le_sum_of_subset_of_nonneg h fun i _ _ => hc i

omit [DecidableEq V] in
private theorem cost_inter_le_of_toggle {c : ι → ℝ} {D Z : Finset ι}
    (h : ∑ i ∈ D, c i ≤ ∑ i ∈ D ∆ Z, c i) :
    ∑ i ∈ Z ∩ D, c i ≤ ∑ i ∈ Z \ D, c i := by
  have h1 : ∑ i ∈ D ∆ Z, c i = ∑ i ∈ D \ Z, c i + ∑ i ∈ Z \ D, c i := by
    rw [symmDiff_def, sum_union disjoint_sdiff_sdiff]
  have h2 := sum_inter_add_sum_sdiff D Z c
  rw [inter_comm] at h2
  linarith

/-- **The toggle inequality for a window** (DKLP §5.2, toric.tex lines 800–830, used in §6.2).
If `Z` lies in the adjusted residual `R'_k` and in the labels of window `k`, and is closed at the
interior of the window, then `c(Z) ≤ 2 c(Z ∩ F) + 2 c(Z ∩ E_k)` for nonnegative costs `c`:
toggling `Z` in the window's output meets the same parities, so it does not decrease the cost. -/
theorem cost_le_of_closed [Finite ι] (hD : IsMinCostWindowDecoder ends W dec c)
    (hc : ∀ i, 0 ≤ c i) {k : ℕ} (hk : k < n)
    {Z : Finset ι} (hZ : Z ⊆ adjusted ends W dec F k) (hZl : Z ⊆ W.labAt k)
    (hclosed : ∀ v, W.intAt k v → marks ends Z v = 0) :
    ∑ i ∈ Z, c i ≤
      2 * ∑ i ∈ Z ∩ F, c i + 2 * ∑ i ∈ Z ∩ carried ends W dec F k, c i := by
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
  have htog := cost_inter_le_of_toggle hmin
  have hsub : Z \ D ⊆ (Z ∩ F) ∪ (Z ∩ carried ends W dec F k) := by
    intro i hi
    obtain ⟨hiZ, hiD⟩ := mem_sdiff.mp hi
    have hiA := hZ hiZ
    simp only [adjusted, windowResidualAt, hk, ↓reduceDIte, mem_symmDiff, mem_inter] at hiA
    simp only [mem_union, mem_inter]
    change i ∉ windowOutput ends W dec F ⟨k, hk⟩ at hiD
    tauto
  have hsplit := sum_inter_add_sum_sdiff Z D c
  have hle := (sum_le_sum_of_subset_nonneg hc hsub).trans (sum_union_le_of_nonneg hc _ _)
  linarith

end Facts

/-! ### The induction over windows -/

section Induction

variable {ends : ι → V × V} {bd : V → Prop} {W : WindowSchedule ι V n}
  {dec : Fin n → (V → F2) → Finset ι} {F : Finset ι} {ℓ : ℕ} {c : ι → ℝ}

/-- The inductive invariant of window `k` (`docs/paper-gaps/dklp02_window_recovery.tex`, claims
(i) and (ii)): `E_k ⊆ κ_k`; `R'_k` is closed at the interior of window `k`; its components have
fewer than `ℓ` labels; and each label of `E_k` comes from a short component of the previous
window that meets the previous commit set. -/
def WindowInvariant (ends : ι → V × V) (W : WindowSchedule ι V n)
    (dec : Fin n → (V → F2) → Finset ι) (F : Finset ι) (ℓ k : ℕ) : Prop :=
  carried ends W dec F k ⊆ W.comAt k ∧
  (∀ v, W.intAt k v → marks ends (adjusted ends W dec F k) v = 0) ∧
  (∀ i ∈ adjusted ends W dec F k,
    ((labelGraph ends).componentOf (adjusted ends W dec F k) i).card < ℓ) ∧
  ∀ e ∈ carried ends W dec F k, ∃ Y ⊆ W.labAt (k - 1), (labelGraph ends).IsConnectedFinset Y ∧
    Y.card < ℓ ∧ (Y ∩ W.comAt (k - 1)).Nonempty ∧ e ∈ Y ∧ e ∉ W.comAt (k - 1)

theorem adjusted_subset_labAt (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k) :
    adjusted ends W dec F k ⊆ W.labAt k := by
  intro i hi
  rcases mem_symmDiff.mp hi with ⟨h, -⟩ | ⟨h, -⟩
  · exact windowResidualAt_subset hD k h
  · exact hS.com_sub k (h1 h)

/-- The short components meeting `κ_k` are the origins of `E_{k+1}`. -/
theorem origin_succ (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinCostWindowDecoder ends W dec c)
    {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k)
    (h3 : ∀ i ∈ adjusted ends W dec F k,
      ((labelGraph ends).componentOf (adjusted ends W dec F k) i).card < ℓ) :
    ∀ e ∈ carried ends W dec F (k + 1), ∃ Y ⊆ W.labAt k, (labelGraph ends).IsConnectedFinset Y ∧
      Y.card < ℓ ∧ (Y ∩ W.comAt k).Nonempty ∧ e ∈ Y ∧ e ∉ W.comAt k := by
  intro e he
  rw [carried_succ] at he
  obtain ⟨hpe, hec⟩ := mem_sdiff.mp he
  obtain ⟨heA, hK⟩ := mem_reachSet.mp hpe
  exact ⟨_, (componentOf_subset _ _ _).trans (adjusted_subset_labAt hS hD h1),
    isConnectedFinset_componentOf heA, h3 e heA, hK, self_mem_componentOf heA, hec⟩

theorem carried_succ_subset (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) {k : ℕ} (h1 : carried ends W dec F k ⊆ W.comAt k)
    (h3 : ∀ i ∈ adjusted ends W dec F k,
      ((labelGraph ends).componentOf (adjusted ends W dec F k) i).card < ℓ) :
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
    (hD : IsMinCostWindowDecoder ends W dec c) {k : ℕ} (hk : k + 1 < n) {v : V}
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
    (hD : IsMinCostWindowDecoder ends W dec c) {k : ℕ} (hk : k + 1 < n)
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
      have hvk := hS.closed k ((labelGraph ends).componentOf (adjusted ends W dec F k) i)
        ((componentOf_subset _ _ _).trans (adjusted_subset_labAt hS hD h1))
        (isConnectedFinset_componentOf hiA) (h3 i hiA) hK i (self_mem_componentOf hiA) v hiv hvbd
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
    (hD : IsMinCostWindowDecoder ends W dec c) (hn : 0 < n) {v : V} (hv : W.intAt 0 v) :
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

omit [DecidableEq V] in
/-- An inequality `c(C) ≤ 2 c(C ∩ F)` on every component of a union `T` of components of `S`
holds on `T` (the cost form of `SimpleGraph.card_le_of_saturated`). -/
theorem cost_le_of_saturated (G : SimpleGraph ι) {S T F : Finset ι} (c : ι → ℝ)
    (hT : ∀ u ∈ T, G.componentOf S u ⊆ T) (hTS : T ⊆ S)
    (hC : ∀ u ∈ T, ∑ i ∈ G.componentOf S u, c i ≤ 2 * ∑ i ∈ G.componentOf S u ∩ F, c i) :
    ∑ i ∈ T, c i ≤ 2 * ∑ i ∈ T ∩ F, c i := by
  set 𝒞 := T.image (G.componentOf S)
  have hpd : (𝒞 : Set (Finset ι)).PairwiseDisjoint id := fun A hA B hB hne => by
    obtain ⟨u, -, rfl⟩ := mem_image.1 hA
    obtain ⟨v, -, rfl⟩ := mem_image.1 hB
    exact disjoint_componentOf_of_ne hne
  have hpdF : (𝒞 : Set (Finset ι)).PairwiseDisjoint (· ∩ F) := fun A hA B hB hne =>
    (hpd hA hB hne).mono inter_subset_left inter_subset_left
  have hT_eq : T = 𝒞.biUnion id := by
    ext u
    simp only [mem_biUnion, id, 𝒞, mem_image]
    constructor
    · intro hu
      exact ⟨_, ⟨u, hu, rfl⟩, self_mem_componentOf (hTS hu)⟩
    · rintro ⟨_, ⟨v, hv, rfl⟩, hu⟩
      exact hT v hv hu
  have hTF_eq : T ∩ F = 𝒞.biUnion (· ∩ F) := by
    rw [hT_eq, biUnion_inter]
    rfl
  rw [hTF_eq, sum_biUnion hpdF, mul_sum]
  conv_lhs => rw [hT_eq, sum_biUnion hpd]
  refine sum_le_sum fun A hA => ?_
  obtain ⟨u, hu, rfl⟩ := mem_image.1 hA
  exact hC u hu

/-- **Shortness step** (claim (ii) of the cluster route, with nonnegative costs `c`). Let `R'_k`
be closed at the interior of window `k`, let `E_k ⊆ κ_k` lie in a set `P` whose components
through `E_k` satisfy `c(C) ≤ 2 c(C ∩ F)`. Off the bad event, every component of `R'_k` has fewer
than `ℓ` labels: a component `Z` and the components of `P` it meets through `E_k` form a connected
set `X` with `c(X) ≤ 6 c(X ∩ F)`. -/
theorem short_of [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i) {k : ℕ} (hk : k < n)
    (h1 : carried ends W dec F k ⊆ W.comAt k)
    (h2 : ∀ v, W.intAt k v → marks ends (adjusted ends W dec F k) v = 0)
    {P : Finset ι} (hEP : carried ends W dec F k ⊆ P)
    (hcomp : ∀ e ∈ carried ends W dec F k,
      ∑ i ∈ (labelGraph ends).componentOf P e, c i ≤
        2 * ∑ i ∈ (labelGraph ends).componentOf P e ∩ F, c i)
    (hnot : ¬ClusterBadCost ends ℓ c F) :
    ∀ i ∈ adjusted ends W dec F k,
      ((labelGraph ends).componentOf (adjusted ends W dec F k) i).card < ℓ := by
  intro i hi
  set A := adjusted ends W dec F k
  set E := carried ends W dec F k
  set Gr := labelGraph ends
  set Z := Gr.componentOf A i
  have hZA : Z ⊆ A := componentOf_subset _ _ _
  have hZc : Gr.IsConnectedFinset Z := isConnectedFinset_componentOf hi
  have hZ := cost_le_of_closed hD hc hk hZA (hZA.trans (adjusted_subset_labAt hS hD h1))
    fun v hv => marks_componentOf_eq_zero h2 hv
  set W' := Gr.reachSet P (Z ∩ E)
  have hW'P : W' ⊆ P := reachSet_subset _ _ _
  have hW'sat : ∀ u ∈ W', Gr.componentOf P u ⊆ W' := fun u hu => componentOf_subset_reachSet hu
  have hW' : ∑ x ∈ W', c x ≤ 2 * ∑ x ∈ W' ∩ F, c x := by
    refine cost_le_of_saturated Gr c hW'sat hW'P fun u hu => ?_
    obtain ⟨-, e, he⟩ := mem_reachSet.mp hu
    obtain ⟨heC, heZE⟩ := mem_inter.mp he
    rw [← componentOf_eq_of_mem heC]
    exact hcomp e (mem_inter.mp heZE).2
  have hZEW : Z ∩ E ⊆ W' := by
    intro e he
    have heP := hEP (mem_inter.mp he).2
    exact mem_reachSet.mpr ⟨heP, e, mem_inter.mpr ⟨self_mem_componentOf heP, he⟩⟩
  set X := Z ∪ W'
  have hXc : Gr.IsConnectedFinset X := by
    refine IsConnectedFinset.of_star hZc subset_union_left fun x hx => ?_
    rcases mem_union.mp hx with hx | hx
    · exact ⟨Z, subset_union_left, hZc, hx, ⟨x, mem_inter.mpr ⟨hx, hx⟩⟩⟩
    · obtain ⟨hxP, e, he⟩ := mem_reachSet.mp hx
      obtain ⟨heC, heZE⟩ := mem_inter.mp he
      refine ⟨Gr.componentOf P x, (hW'sat x hx).trans subset_union_right,
        isConnectedFinset_componentOf hxP, self_mem_componentOf hxP,
        ⟨e, mem_inter.mpr ⟨heC, (mem_inter.mp heZE).1⟩⟩⟩
  by_contra hlong
  push Not at hlong
  apply hnot
  refine ⟨X, hlong.trans (card_le_card subset_union_left), hXc, ?_⟩
  have e1 : ∑ x ∈ X, c x = ∑ x ∈ Z \ W', c x + ∑ x ∈ W', c x := by
    rw [← sum_union disjoint_sdiff_self_left, sdiff_union_self_eq_union]
  have e2 := sum_inter_add_sum_sdiff Z W' c
  have e3 : ∑ x ∈ Z ∩ E, c x ≤ ∑ x ∈ Z ∩ W', c x :=
    sum_le_sum_of_subset_nonneg hc (subset_inter inter_subset_left hZEW)
  have e4 : ∑ x ∈ Z ∩ W', c x ≤ ∑ x ∈ W', c x :=
    sum_le_sum_of_subset_nonneg hc inter_subset_right
  have e5 : ∑ x ∈ Z ∩ F, c x ≤ ∑ x ∈ (Z \ W') ∩ F, c x + ∑ x ∈ W' ∩ F, c x := by
    refine (sum_le_sum_of_subset_nonneg hc fun x hx => ?_).trans
      (sum_union_le_of_nonneg hc _ _)
    simp only [mem_inter, mem_union, mem_sdiff] at hx ⊢
    tauto
  have e6 : ∑ x ∈ (Z \ W') ∩ F, c x + ∑ x ∈ W' ∩ F, c x = ∑ x ∈ X ∩ F, c x := by
    rw [← sum_union]
    · congr 1
      ext x
      simp only [X, mem_inter, mem_union, mem_sdiff]
      tauto
    · exact disjoint_left.mpr fun x hx hx' =>
        (mem_sdiff.mp (mem_inter.mp hx).1).2 (mem_inter.mp hx').1
  have e7 : 0 ≤ ∑ x ∈ (Z \ W') ∩ F, c x := sum_nonneg fun x _ => hc x
  linarith

/-- **The deterministic claim of the cluster route** (DKLP §6.2;
`docs/paper-gaps/dklp02_window_recovery.tex`, claims (i) and (ii)). Off the bad event, the
invariant holds at every window. -/
theorem adjusted_invariant [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i)
    (hnot : ¬ClusterBadCost ends ℓ c F) :
    ∀ k < n, WindowInvariant ends W dec F ℓ k := by
  intro k
  induction k with
  | zero =>
    intro hn
    have h1 : carried ends W dec F 0 ⊆ W.comAt 0 := by simp [carried]
    have h2 := fun v (hv : W.intAt 0 v) => closed_zero hS hD hn hv (F := F)
    refine ⟨h1, h2, short_of hS hD hc hn h1 h2 (P := ∅) (by simp [carried])
      (by simp [carried]) hnot, by simp [carried]⟩
  | succ k ih =>
    intro hk
    have hinv := ih (by omega)
    obtain ⟨h1, h2, h3, h4⟩ := hinv
    have h1' := carried_succ_subset hS hD h1 h3
    have h2' := fun v (hv : W.intAt (k + 1) v) => closed_succ hS hD hk ⟨h1, h2, h3, h4⟩ hv
    refine ⟨h1', h2', ?_, by simpa using origin_succ hS hD h1 h3⟩
    refine short_of hS hD hc hk h1' h2' (P := adjusted ends W dec F k) carried_subset_adjusted_of
      ?_ hnot
    intro e he
    set C := (labelGraph ends).componentOf (adjusted ends W dec F k) e
    have heA := carried_subset_adjusted_of he
    have hCl : C ⊆ W.labAt k := (componentOf_subset _ _ _).trans (adjusted_subset_labAt hS hD h1)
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
        refine IsConnectedFinset.of_star (isConnectedFinset_componentOf heA) subset_union_left
          fun z hz => ?_
        rcases mem_union.mp hz with hz | hz
        · exact ⟨C, subset_union_left, isConnectedFinset_componentOf heA, hz,
            ⟨z, mem_inter.mpr ⟨hz, hz⟩⟩⟩
        · exact ⟨Y, subset_union_right, hYc, hz, ⟨x, mem_inter.mpr ⟨hxY, hxC⟩⟩⟩
      have hsep := hS.sep (k - 1) (C ∪ Y) hXc
        (by have := card_union_le C Y; have hCs : C.card < ℓ := h3 e heA; omega)
        (hYk.mono (inter_subset_inter_right subset_union_right))
      rw [show k - 1 + 2 = k + 1 by omega] at hsep
      exact disjoint_left.mp hsep (mem_union_left _ (self_mem_componentOf heA)) (h1' he)
    have := cost_le_of_closed hD hc (show k < n by omega) (componentOf_subset _ _ _) hCl
      fun v hv => marks_componentOf_eq_zero h2 hv
    rw [hCE, sum_empty] at this
    linarith

end Induction

/-! ### Assembly of the global residual -/

section Assembly

variable {ends : ι → V × V} {bd : V → Prop} {W : WindowSchedule ι V n}
  {dec : Fin n → (V → F2) → Finset ι} {F : Finset ι} {ℓ : ℕ} {c : ι → ℝ}

/-- The labels committed by the first `m` windows. -/
def comBelow (W : WindowSchedule ι V n) (m : ℕ) : Finset ι :=
  (range m).biUnion W.comAt

omit [DecidableEq V] in
private theorem inter_union_aux {G A B S E P E' : Finset ι} (hAB : Disjoint A B)
    (hA : G ∩ A = S ∆ E) (hB : G ∩ B = P ∆ E' ∆ E) : G ∩ (A ∪ B) = (S ∆ P) ∆ E' := by
  rw [inter_union_distrib_left,
    ← (hAB.mono inter_subset_right inter_subset_right).symmDiff_eq_sup, hA, hB]
  ext i
  simp only [mem_symmDiff]
  by_cases h1 : i ∈ S <;> by_cases h2 : i ∈ E <;> by_cases h3 : i ∈ P <;>
    by_cases h4 : i ∈ E' <;> simp [h1, h2, h3, h4]

/-- Off the bad event the carried part after the last window is empty. -/
theorem carried_n_eq_empty [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i)
    (hnot : ¬ClusterBadCost ends ℓ c F) :
    carried ends W dec F n = ∅ := by
  rcases n with _ | m
  · rfl
  · obtain ⟨h1, -, h3, -⟩ := adjusted_invariant hS hD hc hnot m (by omega)
    have := carried_succ_subset hS hD h1 h3
    rw [WindowSchedule.comAt_of_le W le_rfl] at this
    exact subset_empty.mp this

/-- **The global residual on the first `m` commit sets** (DKLP §6.2;
`docs/paper-gaps/dklp02_window_recovery.tex`): off the bad event it is the symmetric difference of
the pieces of the first `m` windows, corrected by the carried part `E_m`. -/
theorem residual_inter_comBelow [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i)
    (hnot : ¬ClusterBadCost ends ℓ c F) :
    ∀ m ≤ n, (F ∆ committed ends W dec F n) ∩ comBelow W m =
      symmAcc ends W dec F m ∆ carried ends W dec F m := by
  intro m
  induction m with
  | zero => intro _; simp [comBelow, symmAcc, carried]
  | succ m ih =>
    intro hm
    have hm' : m < n := by omega
    obtain ⟨h1, -, -, -⟩ := adjusted_invariant hS hD hc hnot m hm'
    have hdisj : ∀ a b : Fin n, a ≠ b → Disjoint (W.com a) (W.com b) := by
      intro a b hab
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with h | h
      · have := (hS.early a b h).mono_right (hS.com_sub b)
        simpa [WindowSchedule.comAt_fin] using this
      · have := (hS.early b a h).mono_right (hS.com_sub a)
        simpa [WindowSchedule.comAt_fin] using this.symm
    have hsplit : comBelow W (m + 1) = comBelow W m ∪ W.comAt m := by
      simp [comBelow, range_add_one, biUnion_insert, union_comm]
    have hAB : Disjoint (comBelow W m) (W.comAt m) := by
      refine disjoint_left.mpr fun i hi hi' => ?_
      obtain ⟨k, hk, hik⟩ := mem_biUnion.mp hi
      exact disjoint_left.mp ((hS.early k m (mem_range.mp hk)).mono_right (hS.com_sub m))
        hik hi'
    have hB : (F ∆ committed ends W dec F n) ∩ W.comAt m =
        clusterPieces ends W dec F m ∆ carried ends W dec F (m + 1) ∆ carried ends W dec F m := by
      rw [← windowResidualAt_inter_comAt h1, WindowSchedule.comAt_mk W hm',
        residual_inter_com ends W dec F hdisj ⟨m, hm'⟩]
      simp only [windowResidualAt, hm', ↓reduceDIte]
      have hcl : W.com ⟨m, hm'⟩ ⊆ W.lab ⟨m, hm'⟩ := by
        rw [← WindowSchedule.comAt_mk W hm', ← WindowSchedule.labAt_mk W hm']
        exact hS.com_sub m
      ext i
      have h2 := @hcl i
      simp only [mem_inter, mem_symmDiff]
      tauto
    rw [hsplit, inter_union_aux hAB (ih (by omega)) hB]
    rfl

/-- **The global residual is a sum of short closed pieces** (DKLP §6.2;
`docs/paper-gaps/dklp02_window_recovery.tex`, last step of the cluster route): off the bad event,
the residual `F ∆ K_n` of the committed corrections is the symmetric difference of the pieces
of all windows. -/
theorem residual_eq_symmAcc [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i)
    (hnot : ¬ClusterBadCost ends ℓ c F) :
    F ∆ committed ends W dec F n = symmAcc ends W dec F n := by
  have h := residual_inter_comBelow hS hD hc hnot n le_rfl
  rw [carried_n_eq_empty hS hD hc hnot,
    show symmAcc ends W dec F n ∆ ∅ = symmAcc ends W dec F n from symmDiff_bot _] at h
  rw [← h]
  ext i
  obtain ⟨k, hk⟩ := hS.cover i
  have hkn : k < n := by
    by_contra h'
    rw [WindowSchedule.comAt_of_le W (by omega)] at hk
    simp at hk
  have : i ∈ comBelow W n := mem_biUnion.mpr ⟨k, mem_range.mpr hkn, hk⟩
  simp [this]

/-- **The pieces are short closed sets** (DKLP §6.2). Off the bad event, every component of the
adjusted residual of window `k` that meets `κ_k` is closed relative to the boundary, connected,
and has fewer than `ℓ` labels. -/
theorem isRelClosed_componentOf_pieces [Finite ι] (hS : ClusterSchedule ends bd W ℓ)
    (hD : IsMinCostWindowDecoder ends W dec c) (hc : ∀ i, 0 ≤ c i)
    (hnot : ¬ClusterBadCost ends ℓ c F) {k : ℕ} (hk : k < n)
    {i : ι} (hi : i ∈ clusterPieces ends W dec F k) :
    IsRelClosed ends bd ((labelGraph ends).componentOf (adjusted ends W dec F k) i) ∧
      (labelGraph ends).IsConnectedFinset ((labelGraph ends).componentOf (adjusted ends W dec F k)
        i) ∧
      ((labelGraph ends).componentOf (adjusted ends W dec F k) i).card < ℓ := by
  obtain ⟨h1, h2, h3, -⟩ := adjusted_invariant hS hD hc hnot k hk
  obtain ⟨hiA, hK⟩ := mem_clusterPieces.mp hi
  refine ⟨fun v hv => ?_, isConnectedFinset_componentOf hiA, h3 i hiA⟩
  by_cases h : ∃ j ∈ (labelGraph ends).componentOf (adjusted ends W dec F k) i, Incident ends j v
  · obtain ⟨j, hj, hjv⟩ := h
    have hvk := hS.closed k ((labelGraph ends).componentOf (adjusted ends W dec F k) i)
      ((componentOf_subset _ _ _).trans (adjusted_subset_labAt hS hD h1))
      (isConnectedFinset_componentOf hiA) (h3 i hiA) hK j hj v hjv hv
    exact marks_componentOf_eq_zero h2 hvk
  · push Not at h
    exact marks_eq_zero_of_not_incident ends h

omit [DecidableEq V] in
/-- An additive observable that vanishes on every component of `S` contained in a union `T` of
components of `S` vanishes on `T`. -/
theorem observable_saturated_eq_zero {M : Type*} [AddCommGroup M] (G : SimpleGraph ι)
    (φ : Finset ι → M) (hφ : ∀ A B, φ (A ∆ B) = φ A + φ B) (S : Finset ι) :
    ∀ T : Finset ι, (∀ u ∈ T, G.componentOf S u ⊆ T) → T ⊆ S → (∀ u ∈ T, φ (G.componentOf S u) = 0)
      →
      φ T = 0 := by
  have h0 : φ ∅ = 0 := by
    have := hφ ∅ ∅
    rw [symmDiff_self, bot_eq_empty] at this
    exact add_eq_left.mp this.symm
  intro T
  induction hT : T.card using Nat.strong_induction_on generalizing T with
  | _ c ih =>
    intro hsat hTS hzero
    rcases T.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · exact h0
    set C := G.componentOf S u
    have hCT : C ⊆ T := hsat u hu
    have hsplit : T = C ∆ (T \ C) := by
      rw [(disjoint_sdiff : Disjoint C (T \ C)).symmDiff_eq_sup, union_sdiff_of_subset hCT]
    have hrest : φ (T \ C) = 0 := by
      refine ih (T \ C).card ?_ (T \ C) rfl ?_ (sdiff_subset.trans hTS)
        fun x hx => hzero x (mem_sdiff.mp hx).1
      · rw [← hT]
        exact card_lt_card (sdiff_ssubset hCT ⟨u, self_mem_componentOf (hTS hu)⟩)
      · intro x hx y hy
        obtain ⟨hxT, hxC⟩ := mem_sdiff.mp hx
        refine mem_sdiff.mpr ⟨hsat x hxT hy, fun hyC => hxC ?_⟩
        have e1 : G.componentOf S y = G.componentOf S u := componentOf_eq_of_mem hyC
        have e2 : G.componentOf S y = G.componentOf S x := componentOf_eq_of_mem hy
        have hx' : x ∈ G.componentOf S x := self_mem_componentOf (hTS hxT)
        rw [← e2, e1] at hx'
        exact hx'
    rw [hsplit, hφ, hzero u hu, hrest, add_zero]

/-- **No logical failure off the bad event, with costs** (DKLP §6.2, toric.tex lines 1043–1061,
with the window decoders minimising the weight of eq. (weight);
`docs/paper-gaps/dklp02_window_recovery.tex`). If an observable is additive over symmetric
differences and vanishes on every connected set of fewer than `ℓ` labels that is closed relative
to the boundary, it vanishes on the global residual `F ∆ K_n` of the minimum-cost windowed
decoder (nonnegative costs `c`) whenever no connected set `X` of at least `ℓ` labels has
`c(X) ≤ 6 c(X ∩ F)`. -/
theorem logical_eq_zero_of_not_badCost [Finite ι] {M : Type*} [AddCommGroup M]
    (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinCostWindowDecoder ends W dec c)
    (hc : ∀ i, 0 ≤ c i)
    (φ : Finset ι → M) (hφ : ∀ A B, φ (A ∆ B) = φ A + φ B)
    (dist : ∀ S, IsRelClosed ends bd S → (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
      φ S = 0)
    (hnot : ¬ClusterBadCost ends ℓ c F) : φ (F ∆ committed ends W dec F n) = 0 := by
  rw [residual_eq_symmAcc hS hD hc hnot]
  have h0 : φ ∅ = 0 := by
    have := hφ ∅ ∅
    rw [symmDiff_self, bot_eq_empty] at this
    exact add_eq_left.mp this.symm
  suffices ∀ m ≤ n, φ (symmAcc ends W dec F m) = 0 from this n le_rfl
  intro m
  induction m with
  | zero => intro _; exact h0
  | succ m ih =>
    intro hm
    rw [symmAcc, hφ, ih (by omega), zero_add]
    refine observable_saturated_eq_zero (labelGraph ends) φ hφ (adjusted ends W dec F m) _
      (fun u hu => componentOf_subset_reachSet hu) clusterPieces_subset fun u hu => ?_
    obtain ⟨hcl, hconn, hs⟩ := isRelClosed_componentOf_pieces hS hD hc hnot (by omega) hu
    exact dist _ hcl hconn hs

/-- **No logical failure off the bad event** (DKLP §6.2;
`docs/paper-gaps/dklp02_window_recovery.tex`). If an observable is additive over symmetric
differences and vanishes on every connected set of fewer than `ℓ` labels that is closed relative
to the boundary, it vanishes on the global residual `F ∆ K_n` of the windowed decoder whenever
no connected set `X` of at least `ℓ` labels has `|X| ≤ 6 |X ∩ F|`. -/
theorem logical_eq_zero_of_not_bad [Finite ι] {M : Type*} [AddCommGroup M]
    (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinWindowDecoder ends W dec)
    (φ : Finset ι → M) (hφ : ∀ A B, φ (A ∆ B) = φ A + φ B)
    (dist : ∀ S, IsRelClosed ends bd S → (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
      φ S = 0)
    (hnot : ¬ClusterBad ends ℓ F) : φ (F ∆ committed ends W dec F n) = 0 :=
  logical_eq_zero_of_not_badCost hS hD.toCost (fun _ => zero_le_one) φ hφ dist
    (clusterBadCost_one_iff.not.mpr hnot)

end Assembly

/-! ### The threshold -/

section Threshold

variable {ends : ι → V × V} {bd : V → Prop} {W : WindowSchedule ι V n}
  {dec : Fin n → (V → F2) → Finset ι} {ℓ : ℕ}

open scoped Classical in
/-- **Logical failure of the windowed decoder** (DKLP §6.2, by the cluster route of
`docs/paper-gaps/dklp02_window_recovery.tex`). Under the schedule hypotheses `ClusterSchedule` and
minimum-cardinality window decoders, let `φ` be an observable additive over symmetric differences
that vanishes on every connected set of fewer than `ℓ ≥ 1` labels closed relative to the
boundary. If the label graph has degree at most `Δ ≥ 1` and the noise is local stochastic of
rate `p ≤ q ^ 6` with `2 e Δ q < 1`, the residual of the committed corrections has `φ ≠ 0` with
probability at most `|ι| / (e Δ) · (2 e Δ q) ^ ℓ / (1 - 2 e Δ q)`. -/
theorem prob_logical_windowed_le [Fintype ι] {M : Type*} [AddCommGroup M]
    (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinWindowDecoder ends W dec)
    (φ : Finset ι → M) (hφ : ∀ A B, φ (A ∆ B) = φ A + φ B)
    (dist : ∀ S, IsRelClosed ends bd S → (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
      φ S = 0)
    {Δ : ℕ} (hΔ : ∀ i, ((labelGraph ends).neighborFinset i).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hℓ : 1 ≤ ℓ) {w : Finset ι → ℝ} {p q : ℝ} (noise : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6) (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ F with φ (F ∆ committed ends W dec F n) ≠ 0, w F ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * q) ^ ℓ /
        (1 - 2 * Real.exp 1 * Δ * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => noise.nonneg F)
    ((labelGraph ends).prob_exists_kFracFaulty_connected_le (k := 6) (by norm_num) hΔ hΔ1 hℓ
      noise hq0 hpq hr)
  have hfail := (mem_filter.mp hF).2
  by_contra hnot
  refine hfail (logical_eq_zero_of_not_bad hS hD φ hφ dist fun ⟨X, h1, h2, h3⟩ => hnot ?_)
  exact mem_filter.mpr ⟨mem_univ _, X, h1, h2, h3⟩

open scoped Classical in
/-- **Logical failure of the minimum-cost windowed decoder** (DKLP §6.2, toric.tex
lines 1043–1061, with the window decoders minimising the weight of eq. (weight), lines 751–772;
cluster route of `docs/paper-gaps/dklp02_window_recovery.tex`). Under the schedule hypotheses
`ClusterSchedule` and minimum-cost window decoders with nonnegative costs `c`, let `φ` be an
observable additive over symmetric differences that vanishes on every connected set of fewer than
`ℓ ≥ 1` labels closed relative to the boundary. If the label graph has degree at most `Δ ≥ 1` and
the noise is local stochastic with rates `r ≤ e ^ (-c)`, `e ^ (-c) ≤ q ^ 6` at every label and
`2 e Δ q < 1`, the residual of the committed corrections has `φ ≠ 0` with probability at most
`|ι| / (e Δ) · (2 e Δ q) ^ ℓ / (1 - 2 e Δ q)`. For the log-odds costs `c = log ((1 - r) / r)`
one has `e ^ (-c) = r / (1 - r)`. -/
theorem prob_logical_windowed_le_cost [Fintype ι] {M : Type*} [AddCommGroup M] {c : ι → ℝ}
    (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinCostWindowDecoder ends W dec c)
    (hc : ∀ i, 0 ≤ c i)
    (φ : Finset ι → M) (hφ : ∀ A B, φ (A ∆ B) = φ A + φ B)
    (dist : ∀ S, IsRelClosed ends bd S → (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
      φ S = 0)
    {Δ : ℕ} (hΔ : ∀ i, ((labelGraph ends).neighborFinset i).card ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hℓ : 1 ≤ ℓ) {w : Finset ι → ℝ} {r : ι → ℝ} {q : ℝ} (noise : IsLocalStochastic w r)
    (hrc : ∀ i, r i ≤ Real.exp (-c i)) (hq0 : 0 ≤ q) (hcq : ∀ i, Real.exp (-c i) ≤ q ^ 6)
    (hr : 2 * Real.exp 1 * (Δ : ℝ) * q < 1) :
    ∑ F with φ (F ∆ committed ends W dec F n) ≠ 0, w F ≤
      (Fintype.card ι : ℝ) / (Real.exp 1 * Δ) * (2 * Real.exp 1 * Δ * q) ^ ℓ /
        (1 - 2 * Real.exp 1 * Δ * q) := by
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => noise.nonneg F)
    ((labelGraph ends).prob_exists_costFrac_connected_le (k := 6) (by norm_num) hΔ hΔ1 hℓ
      noise hrc hq0 hcq hr)
  have hfail := (mem_filter.mp hF).2
  by_contra hnot
  refine hfail (logical_eq_zero_of_not_badCost hS hD hc φ hφ dist fun ⟨X, h1, h2, h3⟩ => hnot ?_)
  exact mem_filter.mpr ⟨mem_univ _, X, h1, h2, by exact_mod_cast h3⟩

omit [DecidableEq V] in
/-- Under `cover`, the labels number at most the sum of the sizes of the commit sets. -/
theorem card_le_of_cover [Fintype ι] (hS : ClusterSchedule ends bd W ℓ) {M : ℕ}
    (hM : ∀ k, (W.comAt k).card ≤ M) : Fintype.card ι ≤ n * M := by
  have hsub : (univ : Finset ι) ⊆ comBelow W n := by
    intro i _
    obtain ⟨k, hk⟩ := hS.cover i
    have hkn : k < n := by
      by_contra h'
      rw [WindowSchedule.comAt_of_le W (by omega)] at hk
      simp at hk
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hkn, hk⟩
  calc Fintype.card ι = (univ : Finset ι).card := card_univ.symm
    _ ≤ (comBelow W n).card := card_le_card hsub
    _ ≤ ∑ k ∈ range n, (W.comAt k).card := card_biUnion_le
    _ ≤ ∑ _k ∈ range n, M := sum_le_sum fun k _ => hM k
    _ = n * M := by simp

open scoped Classical in
/-- **Linear in the number of windows** (DKLP §6.2: the failure probability of overlapping
recovery grows linearly with the duration of the memory). If, moreover, every vertex meets at
most `D + 1` labels and every commit set has at most `M` labels, the logical failure
probability of the windowed decoder is at most
`n M / (2 e D) · (4 e D q) ^ ℓ / (1 - 4 e D q)` for `p ≤ q ^ 6` and `4 e D q < 1`. -/
theorem prob_logical_windowed_le_linear [Fintype ι] {M : Type*} [AddCommGroup M]
    (hS : ClusterSchedule ends bd W ℓ) (hD : IsMinWindowDecoder ends W dec)
    (φ : Finset ι → M) (hφ : ∀ A B, φ (A ∆ B) = φ A + φ B)
    (dist : ∀ S, IsRelClosed ends bd S → (labelGraph ends).IsConnectedFinset S → S.card < ℓ →
      φ S = 0)
    {D : ℕ} (hD1 : 1 ≤ D) (deg : ∀ x, degreeIn ends univ x ≤ D + 1)
    {m : ℕ} (hm : ∀ k, (W.comAt k).card ≤ m)
    (hℓ : 1 ≤ ℓ) {w : Finset ι → ℝ} {p q : ℝ} (noise : IsLocalStochastic w (fun _ => p))
    (hq0 : 0 ≤ q) (hpq : p ≤ q ^ 6) (hr : 4 * Real.exp 1 * (D : ℝ) * q < 1) :
    ∑ F with φ (F ∆ committed ends W dec F n) ≠ 0, w F ≤
      (n * m : ℝ) / (2 * Real.exp 1 * D) * (4 * Real.exp 1 * D * q) ^ ℓ /
        (1 - 4 * Real.exp 1 * D * q) := by
  have h2D : ((2 * D : ℕ) : ℝ) = 2 * D := by push_cast; ring
  have hr' : 2 * Real.exp 1 * ((2 * D : ℕ) : ℝ) * q < 1 := by rw [h2D]; linarith
  have bound := prob_logical_windowed_le hS hD φ hφ dist (labelGraph_degree_le ends deg)
    (by omega) hℓ noise hq0 hpq hr'
  have e1 : Real.exp 1 * (2 * (D : ℝ)) = 2 * Real.exp 1 * D := by ring
  have e2 : 2 * Real.exp 1 * (2 * (D : ℝ)) * q = 4 * Real.exp 1 * D * q := by ring
  rw [h2D, e1, e2] at bound
  refine bound.trans ?_
  have hD0 : (0 : ℝ) < D := by exact_mod_cast hD1
  have hden : 0 < 1 - 4 * Real.exp 1 * D * q := by linarith
  have hcard : (Fintype.card ι : ℝ) ≤ n * m := by exact_mod_cast card_le_of_cover hS hm
  gcongr

end Threshold

end LabelledCycles
