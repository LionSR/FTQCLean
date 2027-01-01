/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.ToricCircuit.HookPairCount
import FTQCLean.FT.Counting.Toric.SpacetimeAnisotropic

/-!
# Walk counts with transition weights: the orientational entropy of hooks

Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §7 ("Error-chain combinatorics",
toric.tex lines 1325–1383). DKLP count the self-avoiding walks that carry the errors of a chain
"constructed from hooks, single errors, and the links of `E_min`": a hook occupies two
*consecutive* links of the walk, and only few of the two-step continuations of a walk are hooks
(`2` or `4` of the `25`; DKLP's "orientational entropy"). This file makes that count rigorous as a
walk count with *transition weights*: a step from the label `j` to the label `i` costs
`u i * z j i`, where `z j i ≥ 1` is the factor of the hooks with links `{j, i}`.

* `LabelledCycles.cycPairs`: the consecutive pairs of a closed walk, the closing pair included.
* `LabelledCycles.CycAdj`: two labels of the walk that share a vertex are consecutive.
* `LabelledCycles.exists_walk_cycAdj_of_isSimpleCycle`: every simple cycle is traversed by a
  non-backtracking walk with distinct labels in which labels sharing a vertex are consecutive (the
  vertices of the cycle are distinct).
* `LabelledCycles.sum_walks_some_le_path`: if a positive function `g` of a label and a vertex
  satisfies `∑_{i ≠ j at x} u i z j i g i (other i x) ≤ ρ g j x` (a transfer-matrix certificate),
  the walks of length `n` after `j` have total transition weight at most `ρ ^ n g j x`.
* `LabelledCycles.sum_le_of_cycle_witness_path`: **the Peierls bound with transition weights.**
  If every bad set contains a simple cycle of at least `L` labels which is heavy with weight at
  most `∏_C u ∏_{consecutive pairs} z`, the bad sets have weight at most
  `Z Γ ρ ^ (L - 1) / (1 - ρ)`, `Z ≥ z` bounding the closing pair and
  `Γ = ∑_x ∑_{i at x} u i g i (other i x)`.
* `HookPairs.prod_pairs_le_cycPairs`: the hooks inside a cycle are consecutive pairs of its walk,
  so the hook factor `∏_{μ ⊆ C} (1 + ρ μ / 4)` of `HookPairs.sum_heavy_le_cost_pairs` is at most
  the product of the pair factors `HookPairs.pairFactor` along the walk.
-/

open Finset

namespace LabelledCycles

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- The consecutive pairs `(l₀, l₁), …, (l_{n-1}, l₀)` of a closed walk `l` (DKLP §7: the pairs of
consecutive links on which a hook can sit). -/
def cycPairs : List ι → List (ι × ι)
  | [] => []
  | a :: l => (a :: l).zip (l ++ [a])

/-- The transition weight of a walk `l` continuing after the label `j`:
`∏_k u (l k) z (l (k - 1)) (l k)` with `l (-1) = j` (DKLP §7: single-error weight per link, hook
factor per consecutive pair). -/
def pathWeight (u : ι → ℝ) (z : ι → ι → ℝ) : ι → List ι → ℝ
  | _, [] => 1
  | j, i :: l => u i * z j i * pathWeight u z i l

/-- The transition weight of a walk started without a previous label. -/
def openWeight (u : ι → ℝ) (z : ι → ι → ℝ) : List ι → ℝ
  | [] => 1
  | i :: l => u i * pathWeight u z i l

/-- In a closed walk `l`, two distinct labels of `l` that share a vertex are consecutive (DKLP §7:
the two links of a hook lie on the chain next to each other). -/
def CycAdj (ends : ι → V × V) (l : List ι) : Prop :=
  ∀ s ∈ l, ∀ t ∈ l, s ≠ t → (∃ v, Incident ends s v ∧ Incident ends t v) →
    (s, t) ∈ cycPairs l ∨ (t, s) ∈ cycPairs l

omit [DecidableEq ι] in
/-- Transition weights of nonnegative weights are nonnegative. -/
theorem pathWeight_nonneg {u : ι → ℝ} {z : ι → ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ j i, 0 ≤ z j i) : ∀ (j : ι) (l : List ι), 0 ≤ pathWeight u z j l
  | _, [] => zero_le_one
  | j, i :: l => mul_nonneg (mul_nonneg (hu i) (hz j i)) (pathWeight_nonneg hu hz i l)

omit [DecidableEq ι] in
/-- Open transition weights of nonnegative weights are nonnegative. -/
theorem openWeight_nonneg {u : ι → ℝ} {z : ι → ι → ℝ} (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ j i, 0 ≤ z j i) : ∀ l : List ι, 0 ≤ openWeight u z l
  | [] => zero_le_one
  | i :: l => mul_nonneg (hu i) (pathWeight_nonneg hu hz i l)

omit [DecidableEq ι] in
/-- Zipping a walk with its rotation: the last pair closes the walk. -/
private theorem zip_append_singleton (b : ι) :
    ∀ (a : ι) (l : List ι),
      (a :: l).zip (l ++ [b]) = (a :: l).zip l ++ [((a :: l).getLast (by simp), b)]
  | a, [] => by simp
  | a, c :: l => by
    rw [List.cons_append, List.zip_cons_cons, zip_append_singleton b c l, List.zip_cons_cons,
      List.cons_append, List.getLast_cons_cons]

omit [DecidableEq ι] in
/-- The transition weight is the product of the link weights and the pair factors. -/
private theorem prod_zip_eq_pathWeight (u : ι → ℝ) (z : ι → ι → ℝ) :
    ∀ (a : ι) (l : List ι),
      (l.map u).prod * (((a :: l).zip l).map fun p => z p.1 p.2).prod = pathWeight u z a l
  | a, [] => by simp [pathWeight]
  | a, i :: l => by
    rw [List.zip_cons_cons, List.map_cons, List.map_cons, List.prod_cons, List.prod_cons,
      pathWeight, ← prod_zip_eq_pathWeight u z i l]
    ring

omit [DecidableEq ι] in
/-- The weight of a closed walk is its transition weight times the factor of the closing pair. -/
theorem prod_cycPairs_eq (u : ι → ℝ) (z : ι → ι → ℝ) (a : ι) (l : List ι) :
    ((a :: l).map u).prod * ((cycPairs (a :: l)).map fun p => z p.1 p.2).prod =
      openWeight u z (a :: l) * z ((a :: l).getLast (by simp)) a := by
  rw [cycPairs, zip_append_singleton, List.map_append, List.prod_append, List.map_cons,
    List.prod_cons, openWeight, ← prod_zip_eq_pathWeight u z a l]
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  ring

/-- **Transition-weighted walk sums decay at the certified rate** (DKLP §7, toric.tex
lines 1359–1376). If `1 ≤ g` on `A` and every label `j ∈ A` at a vertex `x` satisfies
`∑_{i ∈ A at x, i ≠ j} u i z j i g i (other i x) ≤ ρ g j x`, then the non-backtracking walks of
length `n` from `x` after `j` have total transition weight at most `ρ ^ n g j x`. -/
theorem sum_walks_some_le_path {ends : ι → V × V} {A : Finset ι} (u : ι → ℝ)
    (z : ι → ι → ℝ) (g : ι → V → ℝ) (hu : ∀ i, 0 ≤ u i) (hz : ∀ j i, 0 ≤ z j i)
    (hg : ∀ i ∈ A, ∀ x, 1 ≤ g i x) {ρ : ℝ}
    (cert : ∀ j ∈ A, ∀ x, Incident ends j x →
      ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * z j i * g i (other ends i x)
        ≤ ρ * g j x) :
    ∀ (n : ℕ) {x : V} {j : ι}, j ∈ A → Incident ends j x →
      ∑ l ∈ walks ends A n x (some j), pathWeight u z j l ≤ ρ ^ n * g j x
  | 0, x, j, hj, _ => by simp [walks, pathWeight, hg _ hj x]
  | n + 1, x, j, hjA, hj => by
    rw [walks]
    have hfilter : A.filter (fun i => Incident ends i x ∧ some j ≠ some i) =
        A.filter fun i => Incident ends i x ∧ i ≠ j :=
      filter_congr fun _ _ => by simp [eq_comm]
    rw [hfilter]
    have nonneg := pathWeight_nonneg hu hz j
    calc _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
          ∑ l ∈ (walks ends A n (other ends i x) (some i)).image (List.cons i),
            pathWeight u z j l :=
          sum_biUnion_le_sum_of_nonneg _ _ _ nonneg
      _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
          u i * z j i * (ρ ^ n * g i (other ends i x)) := by
          refine sum_le_sum fun i hi => ?_
          refine (sum_image_le_sum_of_nonneg _ _ _ nonneg).trans ?_
          simp only [pathWeight, ← mul_sum]
          exact mul_le_mul_of_nonneg_left (sum_walks_some_le_path u z g hu hz hg cert n
            (mem_filter.mp hi).1 (incident_other ends i x)) (mul_nonneg (hu i) (hz j i))
      _ = ρ ^ n * ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
          u i * z j i * g i (other ends i x) := by
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by ring
      _ ≤ ρ ^ n * (ρ * g j x) := by
          refine mul_le_mul_of_nonneg_left (cert j hjA x hj) ?_
          rcases le_or_gt 0 ρ with hρ | hρ
          · exact pow_nonneg hρ _
          · exfalso
            have hsum : 0 ≤ ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j),
                u i * z j i * g i (other ends i x) := sum_nonneg fun i hi =>
              mul_nonneg (mul_nonneg (hu i) (hz j i))
                (by linarith [hg i (mem_filter.mp hi).1 (other ends i x)])
            have := cert j hjA x hj
            have := hg j hjA x
            nlinarith
      _ = ρ ^ (n + 1) * g j x := by ring

/-- Walks of length `n + 1` from `x` have total transition weight at most
`ρ ^ n ∑_{i ∈ A at x} u i g i (other i x)`. -/
theorem sum_walks_none_le_path {ends : ι → V × V} {A : Finset ι} (u : ι → ℝ)
    (z : ι → ι → ℝ) (g : ι → V → ℝ) (hu : ∀ i, 0 ≤ u i) (hz : ∀ j i, 0 ≤ z j i)
    (hg : ∀ i ∈ A, ∀ x, 1 ≤ g i x) {ρ : ℝ}
    (cert : ∀ j ∈ A, ∀ x, Incident ends j x →
      ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * z j i * g i (other ends i x)
        ≤ ρ * g j x) (n : ℕ) (x : V) :
    ∑ l ∈ walks ends A (n + 1) x none, openWeight u z l ≤
      ρ ^ n * ∑ i ∈ A.filter (fun i => Incident ends i x), u i * g i (other ends i x) := by
  rw [walks]
  have hfilter : A.filter (fun i => Incident ends i x ∧ (none : Option ι) ≠ some i) =
      A.filter fun i => Incident ends i x := filter_congr fun _ _ => by simp
  rw [hfilter]
  have nonneg := openWeight_nonneg hu hz
  calc _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x),
        ∑ l ∈ (walks ends A n (other ends i x) (some i)).image (List.cons i), openWeight u z l :=
        sum_biUnion_le_sum_of_nonneg _ _ _ nonneg
    _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i x), u i * (ρ ^ n * g i (other ends i x)) := by
        refine sum_le_sum fun i hi => ?_
        refine (sum_image_le_sum_of_nonneg _ _ _ nonneg).trans ?_
        simp only [openWeight, ← mul_sum]
        exact mul_le_mul_of_nonneg_left (sum_walks_some_le_path u z g hu hz hg cert n
          (mem_filter.mp hi).1 (incident_other ends i x)) (hu i)
    _ = _ := by
        rw [mul_sum]
        exact sum_congr rfl fun i _ => by ring

omit [DecidableEq ι] [DecidableEq V] in
/-- Incidence is membership in the footprint. -/
private theorem incident_iff_mem_footprint (ends : ι → V × V) (i : ι) (v : V) :
    Incident ends i v ↔ v ∈ footprint ends i := by
  simp [Incident, footprint, Sym2.mem_iff, eq_comm]

omit [DecidableEq ι] in
/-- The pair at position `k < |l|` of `cycPairs (a :: l)`. -/
private theorem mem_cycPairs_of_lt {a : ι} {l : List ι} {k : ℕ} (hk : k < l.length) :
    ((a :: l)[k]'(by simp; omega), l[k]) ∈ cycPairs (a :: l) := by
  rw [cycPairs, List.mem_iff_getElem]
  refine ⟨k, by simp; omega, ?_⟩
  rw [List.getElem_zip, List.getElem_append_left hk]

omit [DecidableEq ι] in
/-- The closing pair of `cycPairs (a :: l)`. -/
private theorem mem_cycPairs_last {a : ι} {l : List ι} :
    ((a :: l)[l.length]'(by simp), a) ∈ cycPairs (a :: l) := by
  rw [cycPairs, List.mem_iff_getElem]
  refine ⟨l.length, by simp, ?_⟩
  rw [List.getElem_zip, List.getElem_append_right (le_refl _)]
  simp

/-- **Labels of a simple cycle that share a vertex are consecutive** (DKLP §7). A simple cycle
`C ⊆ A` is traversed by a non-backtracking walk `l` with distinct labels and `l.toFinset = C` in
which any two labels sharing a vertex form a consecutive pair (the closing pair included). -/
theorem exists_walk_cycAdj_of_isSimpleCycle {ends : ι → V × V} {A : Finset ι} {C : Finset ι}
    (h : IsSimpleCycle ends C) (hA : C ⊆ A) :
    ∃ u, ∃ l ∈ walks ends A C.card u none, l.Nodup ∧ l.toFinset = C ∧ CycAdj ends l := by
  obtain ⟨r, _, ne, p, hp, ls, hmap, nd, hC⟩ := h
  have mem : ∀ i ∈ r :: ls, i ∈ A := fun i hi => hA (hC ▸ List.mem_toFinset.mpr hi)
  have walk : IsNBWalk ends A (ends r).2 none (r :: ls) := by
    refine ⟨mem r (List.mem_cons_self ..), Or.inr rfl, by simp, ?_⟩
    have hother : other ends r (ends r).2 = (ends r).1 := by simp [other, ne]
    rw [hother]
    obtain ⟨nr, nd'⟩ := List.nodup_cons.mp nd
    exact isNBWalk_of_walk ends A p ls (some r) hmap nd'
      (fun j hj => mem j (List.mem_cons_of_mem _ hj)) (fun j hj => by simp_all)
  refine ⟨(ends r).2, r :: ls, ?_, nd, hC, ?_⟩
  · have hlen : C.card = (r :: ls).length := by rw [← hC, List.toFinset_card_of_nodup nd]
    rw [hlen]
    exact mem_walks walk
  -- the vertices of the cycle: `getVert 0, …, getVert m`, distinct
  set m := ls.length with hm
  have hlen : p.length = m := by
    rw [hm, ← List.length_map (f := footprint ends), hmap, SimpleGraph.Walk.length_edges]
  have inj : ∀ a b, a ≤ m → b ≤ m → p.getVert a = p.getVert b → a = b := fun a b ha hb hab =>
    hp.getVert_injOn (by simp [hlen]; omega) (by simp [hlen]; omega) hab
  -- the ends of the label at position `k` of `r :: ls`
  have fp : ∀ (k : ℕ) (hk : k < m + 1), ∀ v, Incident ends ((r :: ls)[k]'(by simp; omega)) v ↔
      v = p.getVert (if k = 0 then m else k - 1) ∨ v = p.getVert k := by
    intro k hk v
    rw [incident_iff_mem_footprint]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp only [List.getElem_cons_zero, ite_true, footprint, Sym2.mem_iff]
      rw [SimpleGraph.Walk.getVert_zero, ← hlen, SimpleGraph.Walk.getVert_length]
      tauto
    · have hk' : k - 1 < ls.length := by omega
      have e1 : (r :: ls)[k]'(by simp; omega) = ls[k - 1] := by
        rw [List.getElem_cons (by omega)]
        simp [Nat.pos_iff_ne_zero.mp hk0]
      have e2 : footprint ends ls[k - 1] = p.edges[k - 1]'(by
          rw [SimpleGraph.Walk.length_edges]; omega) := by
        simp only [← hmap, List.getElem_map]
      rw [e1, e2, SimpleGraph.Walk.getElem_edges, ite_eq_right (by omega), Nat.sub_add_cancel hk0,
        Sym2.mem_iff]
  intro s hs t ht hst ⟨v, hsv, htv⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_iff_getElem.mp hs
  obtain ⟨b, hb, rfl⟩ := List.mem_iff_getElem.mp ht
  simp only [List.length_cons] at ha hb
  have hab : a ≠ b := fun h => hst (by subst h; rfl)
  rw [fp a ha] at hsv
  rw [fp b hb] at htv
  -- `key a b`: positions `a < b` sharing a vertex are consecutive
  have key : ∀ a b (ha : a < m + 1) (hb : b < m + 1), a < b →
      (p.getVert (if a = 0 then m else a - 1) = p.getVert (if b = 0 then m else b - 1) ∨
        p.getVert (if a = 0 then m else a - 1) = p.getVert b ∨
        p.getVert a = p.getVert (if b = 0 then m else b - 1) ∨ p.getVert a = p.getVert b) →
      ((r :: ls)[a]'(by simp; omega), (r :: ls)[b]'(by simp; omega)) ∈ cycPairs (r :: ls) ∨
        ((r :: ls)[b]'(by simp; omega), (r :: ls)[a]'(by simp; omega)) ∈
          cycPairs (r :: ls) := by
    intro a b ha hb hlt hv
    have hb0 : b ≠ 0 := by omega
    simp only [ite_eq_right hb0] at hv
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp only [ite_true] at hv
      rcases hv with h | h | h | h
      · exact absurd (inj _ _ (by omega) (by omega) h) (by omega)
      · obtain rfl := inj _ _ (le_refl _) (by omega) h
        right
        exact mem_cycPairs_last
      · have hb1 : b = 1 := by have := inj _ _ (by omega) (by omega) h; omega
        subst hb1
        left
        have := mem_cycPairs_of_lt (a := r) (l := ls) (k := 0) (by omega)
        simpa using this
      · exact absurd (inj _ _ (by omega) (by omega) h) (by omega)
    · simp only [ite_eq_right (Nat.pos_iff_ne_zero.mp ha0)] at hv
      rcases hv with h | h | h | h
      · exact absurd (inj _ _ (by omega) (by omega) h) (by omega)
      · exact absurd (inj _ _ (by omega) (by omega) h) (by omega)
      · have hba : b = a + 1 := by have := inj _ _ (by omega) (by omega) h; omega
        subst hba
        left
        have := mem_cycPairs_of_lt (a := r) (l := ls) (k := a) (by omega)
        simpa using this
      · exact absurd (inj _ _ (by omega) (by omega) h) (by omega)
  have hv : (p.getVert (if a = 0 then m else a - 1) = p.getVert (if b = 0 then m else b - 1) ∨
        p.getVert (if a = 0 then m else a - 1) = p.getVert b ∨
        p.getVert a = p.getVert (if b = 0 then m else b - 1) ∨ p.getVert a = p.getVert b) := by
    rcases hsv with h1 | h1 <;> rcases htv with h2 | h2 <;> rw [← h1, ← h2] <;> simp
  rcases lt_or_gt_of_ne hab with hlt | hlt
  · exact key a b ha hb hlt hv
  · have hv' : (p.getVert (if b = 0 then m else b - 1) =
          p.getVert (if a = 0 then m else a - 1) ∨
        p.getVert (if b = 0 then m else b - 1) = p.getVert a ∨
        p.getVert b = p.getVert (if a = 0 then m else a - 1) ∨ p.getVert b = p.getVert a) := by
      rcases hv with h | h | h | h
      · exact Or.inl h.symm
      · exact Or.inr (Or.inr (Or.inl h.symm))
      · exact Or.inr (Or.inl h.symm)
      · exact Or.inr (Or.inr (Or.inr h.symm))
    exact (key b a hb ha hlt hv').symm

/-- **The Peierls bound with transition weights** (DKLP §7, toric.tex lines 1359–1383). Links
carry weights `u ≥ 0`, consecutive pairs carry factors `0 ≤ z ≤ Z`, and `g ≥ 1` is a
transfer-matrix certificate of rate `ρ < 1`. If every bad set contains a simple cycle `C ⊆ A` of
at least `L` labels that is heavy, and a fixed cycle is heavy with weight at most
`∏_{i ∈ C} u i ∏_{consecutive pairs} z` along every walk of `C` in which labels sharing a vertex
are consecutive, then the bad sets have weight at most `Z Γ ρ ^ (L - 1) / (1 - ρ)` with
`Γ = ∑_x ∑_{i ∈ A at x} u i g i (other i x)`. -/
theorem sum_le_of_cycle_witness_path [Fintype ι] [Fintype V] (ends : ι → V × V)
    (A : Finset ι) (u : ι → ℝ) (z : ι → ι → ℝ) (g : ι → V → ℝ) (hu : ∀ i, 0 ≤ u i)
    (hz : ∀ j i, 0 ≤ z j i) (hg : ∀ i ∈ A, ∀ x, 1 ≤ g i x) {ρ Z : ℝ} (hρ0 : 0 ≤ ρ)
    (hρ : ρ < 1) (hZ0 : 0 ≤ Z) (hZ : ∀ j i, z j i ≤ Z)
    (cert : ∀ j ∈ A, ∀ x, Incident ends j x →
      ∑ i ∈ A.filter (fun i => Incident ends i x ∧ i ≠ j), u i * z j i * g i (other ends i x)
        ≤ ρ * g j x)
    (w : Finset ι → ℝ) (hw : ∀ F, 0 ≤ w F) (bad : Finset ι → Prop) [DecidablePred bad]
    (heavy : Finset ι → Finset ι → Prop) [∀ C, DecidablePred (heavy C)] {L : ℕ} (hL : 1 ≤ L)
    (witness : ∀ F, bad F → ∃ C ⊆ A, IsSimpleCycle ends C ∧ L ≤ C.card ∧ heavy C F)
    (fixed : ∀ C ⊆ A, ∀ l : List ι, l.Nodup → l.toFinset = C → CycAdj ends l →
      ∑ F with heavy C F, w F ≤ (l.map u).prod * ((cycPairs l).map fun p => z p.1 p.2).prod) :
    ∑ F with bad F, w F ≤
      Z * (∑ x, ∑ i ∈ A.filter (fun i => Incident ends i x), u i * g i (other ends i x)) *
        ρ ^ (L - 1) / (1 - ρ) := by
  classical
  let X := Ico L (Fintype.card ι + 1) ×ˢ (univ : Finset V)
  let I := X.sigma fun x =>
    (walks ends A x.1 x.2 none).filter fun l => l.Nodup ∧ CycAdj ends l
  have ononneg := openWeight_nonneg hu hz
  have Γnonneg : ∀ x : V, 0 ≤ ∑ i ∈ A.filter (fun i => Incident ends i x),
      u i * g i (other ends i x) := fun x => sum_nonneg fun i hi =>
    mul_nonneg (hu i) (by linarith [hg i (mem_filter.mp hi).1 (other ends i x)])
  calc ∑ F with bad F, w F
      ≤ ∑ F ∈ I.biUnion (fun j => univ.filter (heavy j.2.toFinset)), w F := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hw F
        obtain ⟨C, hCA, cyc, long, hv⟩ := witness F (mem_filter.mp hF).2
        obtain ⟨y, l, hl, nd, hlC, adj⟩ := exists_walk_cycAdj_of_isSimpleCycle cyc hCA
        refine mem_biUnion.mpr ⟨⟨(C.card, y), l⟩, mem_sigma.mpr ⟨mem_product.mpr
          ⟨mem_Ico.mpr ⟨long, Nat.lt_succ_of_le (card_le_univ C)⟩, mem_univ _⟩,
          mem_filter.mpr ⟨hl, nd, adj⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [hlC]
        exact hv
    _ ≤ ∑ j ∈ I, ∑ F with heavy j.2.toFinset F, w F := sum_biUnion_le_sum_of_nonneg _ _ _ hw
    _ ≤ ∑ j ∈ I, Z * openWeight u z j.2 := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hw', nd, adj⟩ := mem_filter.mp (mem_sigma.mp hj).2
        refine (fixed _ (fun i hi => subset_of_mem_walks hw' i (List.mem_toFinset.mp hi))
          j.2 nd rfl adj).trans ?_
        rcases hl : j.2 with _ | ⟨a, l⟩
        · simp [cycPairs, openWeight]
          have hlen := length_of_mem_walks hw'
          rw [hl] at hlen
          have := (mem_Ico.mp (mem_product.mp (mem_sigma.mp hj).1).1).1
          simp at hlen
          omega
        · rw [prod_cycPairs_eq, mul_comm Z]
          exact mul_le_mul_of_nonneg_left (hZ _ _) (ononneg _)
    _ = ∑ x ∈ X, ∑ l ∈ (walks ends A x.1 x.2 none).filter (fun l => l.Nodup ∧ CycAdj ends l),
          Z * openWeight u z l := sum_sigma _ _ _
    _ ≤ ∑ x ∈ X, ∑ l ∈ walks ends A x.1 x.2 none, Z * openWeight u z l :=
        sum_le_sum fun x _ => sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          fun l _ _ => mul_nonneg hZ0 (ononneg l)
    _ ≤ ∑ x ∈ X, Z * (ρ ^ (x.1 - 1) *
          ∑ i ∈ A.filter (fun i => Incident ends i x.2), u i * g i (other ends i x.2)) := by
        refine sum_le_sum fun x hx => ?_
        obtain ⟨k, hk⟩ : ∃ k, x.1 = k + 1 :=
          ⟨x.1 - 1, by have := (mem_Ico.mp (mem_product.mp hx).1).1; omega⟩
        rw [← mul_sum, hk, Nat.add_sub_cancel]
        refine mul_le_mul_of_nonneg_left ?_ ?_
        · exact sum_walks_none_le_path u z g hu hz hg cert k x.2
        · exact hZ0
    _ = Z * (∑ x, ∑ i ∈ A.filter (fun i => Incident ends i x), u i * g i (other ends i x)) *
          ∑ ℓ ∈ Ico L (Fintype.card ι + 1), ρ ^ (ℓ - 1) := by
        rw [sum_product, mul_sum]
        refine sum_congr rfl fun ℓ _ => ?_
        rw [← mul_sum]
        dsimp only
        rw [← mul_sum]
        ring
    _ ≤ Z * (∑ x, ∑ i ∈ A.filter (fun i => Incident ends i x), u i * g i (other ends i x)) *
          (ρ ^ (L - 1) / (1 - ρ)) := by
        exact mul_le_mul_of_nonneg_left (sum_pow_pred_le hρ0 hρ hL)
          (mul_nonneg hZ0 (sum_nonneg fun x _ => Γnonneg x))
    _ = _ := (mul_div_assoc _ _ _).symm

end LabelledCycles

namespace HookPairs

variable {S M V : Type*} [Fintype S] [DecidableEq S] [Fintype M]

/-- The factor of the hooks whose two links are `a` and `b`:
`∏_{μ hook, eff μ = {a, b}} f μ` (DKLP §7: the weight of a hook placed on two consecutive links
of a walk, relative to two single errors). -/
noncomputable def pairFactor (eff : M → Finset S) (f : M → ℝ) (a b : S) : ℝ :=
  ∏ μ ∈ pairs eff univ with eff μ = {a, b}, f μ

/-- The pair factor does not depend on the order of the two links. -/
theorem pairFactor_comm (eff : M → Finset S) (f : M → ℝ) (a b : S) :
    pairFactor eff f a b = pairFactor eff f b a := by
  unfold pairFactor
  rw [pair_comm]

/-- Pair factors of factors `≥ 1` are `≥ 1`. -/
theorem one_le_pairFactor (eff : M → Finset S) {f : M → ℝ} (hf : ∀ μ, 1 ≤ f μ) (a b : S) :
    1 ≤ pairFactor eff f a b :=
  one_le_prod₀ fun μ _ => hf μ

omit [Fintype S] [Fintype M] in
/-- A product of factors `≥ 1` over an image is at most the product over the domain. -/
private theorem prod_image_le_of_one_le' {α β : Type*} [DecidableEq β] (s : Finset α)
    (g : α → β) {F : β → ℝ} (hF : ∀ y, 1 ≤ F y) :
    ∏ y ∈ s.image g, F y ≤ ∏ x ∈ s, F (g x) := by
  classical
  rw [← prod_fiberwise_of_maps_to (fun x hx => mem_image_of_mem g hx) (fun x => F (g x))]
  refine prod_le_prod₀ (fun y _ => zero_le_one.trans (hF y)) fun y hy => ?_
  rw [prod_congr rfl fun x hx => by rw [(mem_filter.mp hx).2], prod_const]
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
  exact le_self_pow₀ (hF _) (card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, (rfl : g x = g x)⟩⟩).ne'

omit [Fintype S] [Fintype M] in
/-- A product of factors `≥ 1` over the elements of a list is at most the list product. -/
private theorem prod_toFinset_le_list {α : Type*} [DecidableEq α] (K : List α) {F : α → ℝ}
    (hF : ∀ y, 1 ≤ F y) : ∏ y ∈ K.toFinset, F y ≤ (K.map F).prod := by
  rw [prod_list_map_count]
  refine prod_le_prod₀ (fun y _ => zero_le_one.trans (hF y)) fun y hy => ?_
  exact le_self_pow₀ (hF y) (List.count_pos_iff.mpr (List.mem_toFinset.mp hy)).ne'

/-- **The hooks inside a cycle sit on consecutive links** (DKLP §7, toric.tex lines 1359–1363).
If the two links of every hook share a vertex and `l` is a closed walk in which labels sharing a
vertex are consecutive (`CycAdj`), the hook factor `∏_{μ hook, eff μ ⊆ l} f μ` with `f ≥ 1` is
at most the product of the pair factors along the consecutive pairs of `l`. -/
theorem prod_pairs_le_cycPairs (eff : M → Finset S) {f : M → ℝ} (hf : ∀ μ, 1 ≤ f μ)
    (ends : S → V × V)
    (hshare : ∀ μ ∈ pairs eff univ, ∃ v, ∀ s ∈ eff μ, LabelledCycles.Incident ends s v)
    {l : List S} (adj : LabelledCycles.CycAdj ends l) :
    ∏ μ ∈ pairs eff l.toFinset, f μ ≤
      ((LabelledCycles.cycPairs l).map fun p => pairFactor eff f p.1 p.2).prod := by
  classical
  set C := l.toFinset
  set G : Finset S → ℝ := fun E => ∏ μ ∈ pairs eff univ with eff μ = E, f μ with hG
  have hG1 : ∀ E, 1 ≤ G E := fun E => one_le_prod₀ fun μ _ => hf μ
  set K := LabelledCycles.cycPairs l
  have mem_pairs : ∀ {A : Finset S} {μ : M}, μ ∈ pairs eff A ↔ (eff μ).card = 2 ∧ eff μ ⊆ A := by
    intro A μ
    simp [pairs]
  calc ∏ μ ∈ pairs eff C, f μ
      = ∏ E ∈ (pairs eff C).image eff, ∏ μ ∈ pairs eff C with eff μ = E, f μ :=
        (prod_fiberwise_of_maps_to (fun μ hμ => mem_image_of_mem eff hμ) f).symm
    _ = ∏ E ∈ (pairs eff C).image eff, G E := by
        refine prod_congr rfl fun E hE => ?_
        obtain ⟨μ₀, hμ₀, rfl⟩ := mem_image.mp hE
        refine prod_congr (ext fun μ => ?_) fun _ _ => rfl
        simp only [mem_filter, mem_pairs]
        constructor
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨⟨h1, subset_univ _⟩, h3⟩
        · rintro ⟨⟨h1, _⟩, h3⟩
          exact ⟨⟨h1, h3 ▸ (mem_pairs.mp hμ₀).2⟩, h3⟩
    _ ≤ ∏ E ∈ K.toFinset.image (fun p => ({p.1, p.2} : Finset S)), G E := by
        refine prod_le_prod_of_subset_of_one_le₀ ?_ (fun E _ => zero_le_one.trans (hG1 E))
          fun E _ _ => hG1 E
        intro E hE
        obtain ⟨μ₀, hμ₀, rfl⟩ := mem_image.mp hE
        obtain ⟨h2, hsub⟩ := mem_pairs.mp hμ₀
        obtain ⟨s, t, hst, he⟩ := card_eq_two.mp h2
        obtain ⟨v, hv⟩ := hshare μ₀ (mem_pairs.mpr ⟨h2, subset_univ _⟩)
        have hs : s ∈ l := List.mem_toFinset.mp (hsub (by rw [he]; simp))
        have ht : t ∈ l := List.mem_toFinset.mp (hsub (by rw [he]; simp))
        rcases adj s hs t ht hst ⟨v, hv s (by rw [he]; simp), hv t (by rw [he]; simp)⟩ with
          h | h
        · exact mem_image.mpr ⟨(s, t), List.mem_toFinset.mpr h, he.symm⟩
        · exact mem_image.mpr ⟨(t, s), List.mem_toFinset.mpr h, by rw [he, pair_comm]⟩
    _ ≤ ∏ p ∈ K.toFinset, G {p.1, p.2} := prod_image_le_of_one_le' _ _ hG1
    _ ≤ (K.map fun p => G {p.1, p.2}).prod := prod_toFinset_le_list K fun p => hG1 _
    _ = _ := rfl

end HookPairs
