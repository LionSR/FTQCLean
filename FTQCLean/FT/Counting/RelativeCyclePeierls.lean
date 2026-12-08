/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.CyclePeierls
import FTQCLean.FT.Noise.LocalStochastic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith

/-!
# The Peierls bound for minimum-weight decoding with boundaries

A decoding graph has labelled edges (fault locations) between vertices, some of which are
*boundary* vertices: the time boundaries of a step of error correction, or the rough boundaries
of a planar code. A set of labels is *relatively closed* if it meets every non-boundary vertex
an even number of times; the syndrome of a fault set is its parity at the non-boundary vertices,
so two fault sets have the same syndrome exactly when their symmetric difference is relatively
closed.

A *relative polygon* is a set of labels traversed by one non-backtracking walk with distinct
labels (`IsWalkSet`): a simple cycle, or a simple path whose two ends are boundary vertices.
The main results:

* `exists_relPolygon_of_additive`: a relatively closed set on which an additive invariant does
  not vanish contains a relatively closed relative polygon on which it does not vanish.
* `half_weight_of_minCost`: a minimum-cost correction carries at most half the cost of every
  relatively closed subset of the residual.
* `sum_le_of_minCost`, `sum_logical_le_of_minCost`: **the Peierls bound.** If the decoding graph
  has degree at most `D + 1`, the noise is local stochastic with per-location moment factor at
  most `u`, and the bad event forces a relative polygon of at least `ℓ` labels in the residual,
  then its probability is at most `2 |ι| / D · (D u) ^ ℓ / (1 - D u)`.
* `card_le_of_cut_parity`: a relatively closed set crossing a cut an odd number of times, in a
  graph whose boundary vertices lie on the two extreme columns, crosses every column cut, so it
  has at least as many labels as there are columns.

This is the argument of Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §5.2–5.3
(half-weight inequality and counting), extended to the relative chains of §3.2 (planar code)
and §6.1 (a final time slice as relative boundary).
-/

namespace LabelledCycles

open Finset
open scoped symmDiff

variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]

/-- The parities of a set of labels at the vertices. -/
def marks (ends : ι → V × V) (S : Finset ι) : V → F2 := ∑ i ∈ S, edgeMark ends i

/-- A set of labels is relatively closed if it has even parity at every non-boundary vertex. -/
def IsRelClosed (ends : ι → V × V) (bd : V → Prop) (S : Finset ι) : Prop :=
  ∀ v, ¬bd v → marks ends S v = 0

/-- A relative polygon: the labels of one non-backtracking walk with distinct labels. -/
def IsWalkSet (ends : ι → V × V) (C : Finset ι) : Prop :=
  ∃ u, ∃ l ∈ walks ends C C.card u none, l.Nodup ∧ l.toFinset = C

/-- The cost of a set of labels. -/
def labelCost (c : ι → ℕ) (S : Finset ι) : ℕ := ∑ i ∈ S, c i

theorem marks_symmDiff [Finite ι] (ends : ι → V × V) (A B : Finset ι) :
    marks ends (A ∆ B) = marks ends A + marks ends B := by
  have := Fintype.ofFinite ι
  have key (S : Finset ι) :
      marks ends S = ∑ i, if i ∈ S then edgeMark ends i else 0 := by
    rw [marks, ← sum_filter]
    congr 1
    ext i
    simp
  rw [key, key, key, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;>
    simp [mem_symmDiff, ha, hb, F2.vec_add_self]

theorem IsRelClosed.symmDiff [Finite ι] {ends : ι → V × V} {bd : V → Prop} {A B : Finset ι}
    (hA : IsRelClosed ends bd A) (hB : IsRelClosed ends bd B) :
    IsRelClosed ends bd (A ∆ B) := fun v hv => by
  rw [marks_symmDiff, Pi.add_apply, hA v hv, hB v hv, add_zero]

theorem walks_mono {ends : ι → V × V} {A B : Finset ι} (h : A ⊆ B) :
    ∀ (n : ℕ) (u : V) (prev : Option ι), walks ends A n u prev ⊆ walks ends B n u prev
  | 0, _, _ => by simp [walks]
  | n + 1, u, prev => by
    intro l hl
    rw [walks] at hl ⊢
    obtain ⟨i, hi, hl⟩ := mem_biUnion.mp hl
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    obtain ⟨hiA, hinc⟩ := mem_filter.mp hi
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨h hiA, hinc⟩,
      mem_image_of_mem _ (walks_mono h n _ _ hl')⟩

/-- A simple cycle is a relative polygon. -/
theorem isWalkSet_of_isSimpleCycle {ends : ι → V × V} {C : Finset ι}
    (h : IsSimpleCycle ends C) : IsWalkSet ends C :=
  exists_walk_of_isSimpleCycle h (subset_refl C)

/-! ### Extraction of a relative polygon -/

omit [DecidableEq ι] in
private theorem lift_walk' (ends : ι → V × V) (S : Finset ι) {u v : V}
    (p : (graph ends S).Walk u v) :
    ∃ ls : List ι, (∀ i ∈ ls, i ∈ S) ∧ ls.map (footprint ends) = p.edges ∧
      (ls.map (edgeMark ends)).sum = EndpointPairing.mark u v := by
  induction p with
  | nil => exact ⟨[], by simp, rfl, by simp [EndpointPairing.mark, F2.vec_add_self]⟩
  | @cons u v w adj p ih =>
    obtain ⟨_, i, hi, eq⟩ := adj
    obtain ⟨ls, mem, hp, odd⟩ := ih
    have hmark : edgeMark ends i = EndpointPairing.mark u v := by
      rcases Sym2.eq_iff.mp eq with ⟨a, b⟩ | ⟨a, b⟩ <;>
        simp [edgeMark, EndpointPairing.mark, a, b, add_comm]
    refine ⟨i :: ls, ?_, ?_, ?_⟩
    · simpa using And.intro hi mem
    · change footprint ends i :: ls.map (footprint ends) = s(u, v) :: p.edges
      rw [eq, hp]
    · simp only [List.map_cons, List.sum_cons, odd, hmark, EndpointPairing.mark]
      rw [add_assoc, ← add_assoc (Pi.single v 1) (Pi.single v 1), F2.vec_add_self, zero_add]

omit [DecidableEq V] in
private theorem sum_labels' (f : ι → V → F2) (ls : List ι) (h : ls.Nodup) :
    ∑ i ∈ ls.toFinset, f i = (ls.map f).sum := by
  induction ls with
  | nil => simp
  | cons i ls ih =>
    obtain ⟨ne, hn⟩ := List.nodup_cons.mp h
    simp [ne, ih hn]

/-- If a set of labels is odd at some vertex `v`, it contains a nonempty simple path from `v`
to another odd vertex, as a relative polygon whose parities are those two vertices. -/
private theorem exists_odd_path [Finite V] (ends : ι → V × V) (S : Finset ι)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) {v : V} (hv : marks ends S v ≠ 0) :
    ∃ x, x ≠ v ∧ marks ends S x ≠ 0 ∧ ∃ P ⊆ S, P.Nonempty ∧ IsWalkSet ends P ∧
      marks ends P = EndpointPairing.mark v x := by
  classical
  have := Fintype.ofFinite V
  let G := graph ends S
  let K := univ.filter (G.Reachable v)
  have mass (a b : V) : ∑ k ∈ K, EndpointPairing.mark a b k =
      (if a ∈ K then 1 else 0) + (if b ∈ K then 1 else 0) := by
    simp [EndpointPairing.mark, Pi.single_apply, sum_add_distrib]
  have zero (i) (hi : i ∈ S) : ∑ k ∈ K, edgeMark ends i k = 0 := by
    have adj : G.Adj (ends i).1 (ends i).2 := ⟨good i hi, i, hi, rfl⟩
    have iff : (ends i).1 ∈ K ↔ (ends i).2 ∈ K := by
      simp only [K, mem_filter, mem_univ, true_and]
      exact ⟨fun h => h.trans adj.reachable, fun h => h.trans adj.symm.reachable⟩
    simp only [edgeMark, mass, iff, F2.add_self]
  have parity : ∑ k ∈ K, marks ends S k = 0 := by
    simp only [marks, Finset.sum_apply]
    rw [sum_comm]
    exact sum_eq_zero zero
  have hvK : v ∈ K := mem_filter.mpr ⟨mem_univ _, SimpleGraph.Reachable.rfl⟩
  obtain ⟨x, hxK, hxv, hx⟩ : ∃ x ∈ K, x ≠ v ∧ marks ends S x ≠ 0 := by
    by_contra h
    push Not at h
    have split := add_sum_erase K (marks ends S) hvK
    rw [sum_eq_zero fun y hy => h y (mem_of_mem_erase hy) (ne_of_mem_erase hy), add_zero,
      parity] at split
    exact hv split
  obtain ⟨p, path⟩ := (mem_filter.mp hxK).2.exists_isPath
  obtain ⟨ls, mem, walk, total⟩ := lift_walk' ends S p
  have nd : ls.Nodup := List.Nodup.of_map _ (walk ▸ path.edges_nodup)
  let route := p.transfer (⊤ : SimpleGraph V) (fun e he =>
    SimpleGraph.edgeSet_mono le_top (p.edges_subset_edgeSet he))
  have nb : IsNBWalk ends ls.toFinset v none ls :=
    isNBWalk_of_walk ends ls.toFinset route ls none (by simpa [route] using walk) nd
      (fun i hi => List.mem_toFinset.mpr hi) (by simp)
  have hne : ls ≠ [] := by
    intro h
    rw [h, List.map_nil] at walk
    have hlen : p.length = 0 := by rw [← SimpleGraph.Walk.length_edges, ← walk]; rfl
    exact hxv (SimpleGraph.Walk.eq_of_length_eq_zero hlen).symm
  refine ⟨x, hxv, hx, ls.toFinset, fun i hi => mem i (List.mem_toFinset.mp hi), ?_,
    ⟨v, ls, ?_, nd, rfl⟩, ?_⟩
  · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil ls hne
    exact ⟨i, List.mem_toFinset.mpr hi⟩
  · rw [List.toFinset_card_of_nodup nd]
    exact mem_walks nb
  · rw [marks, sum_labels' _ _ nd, total]

/-- **Relative polygon witness.** If an additive invariant `φ` does not vanish on a relatively
closed set `S`, then `S` contains a relatively closed relative polygon on which `φ` does not
vanish: a simple cycle, or a simple path between two boundary vertices (DKLP §5.2, with the
relative chains of §3.2 and §6.1). -/
theorem exists_relPolygon_of_additive [Finite V] {M : Type*} [AddCommGroup M]
    (ends : ι → V × V) (bd : V → Prop) (φ : Finset ι → M)
    (hφ : ∀ A B, Disjoint A B → φ (A ∪ B) = φ A + φ B) (S : Finset ι)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (closed : IsRelClosed ends bd S)
    (hS : φ S ≠ 0) :
    ∃ C ⊆ S, IsRelClosed ends bd C ∧ IsWalkSet ends C ∧ φ C ≠ 0 := by
  by_cases even : marks ends S = 0
  · obtain ⟨C, sub, cyc, zero, hC⟩ :=
      exists_isSimpleCycle_of_additive ends φ hφ S good even hS
    exact ⟨C, sub, fun v _ => by rw [marks, zero]; rfl, isWalkSet_of_isSimpleCycle cyc, hC⟩
  · obtain ⟨v, hv⟩ : ∃ v, marks ends S v ≠ 0 := by
      by_contra h
      push Not at h
      exact even (funext h)
    have bv : bd v := by_contra fun h => hv (closed v h)
    obtain ⟨x, hxv, hx, P, sub, nonempty, walk, hmarks⟩ := exists_odd_path ends S good hv
    have bx : bd x := by_contra fun h => hx (closed x h)
    have Pclosed : IsRelClosed ends bd P := fun y hy => by
      have hyv : y ≠ v := fun h => hy (h ▸ bv)
      have hyx : y ≠ x := fun h => hy (h ▸ bx)
      simp [hmarks, EndpointPairing.mark, hyv, hyx]
    by_cases hP : φ P = 0
    · have split : φ S = φ P + φ (S \ P) := by
        rw [← hφ P (S \ P) disjoint_sdiff, union_sdiff_of_subset sub]
      have rest : IsRelClosed ends bd (S \ P) := fun y hy => by
        have h := congrFun (sum_sdiff (f := edgeMark ends) sub) y
        simp only [Pi.add_apply] at h
        change marks ends (S \ P) y + marks ends P y = marks ends S y at h
        rw [Pclosed y hy, closed y hy, add_zero] at h
        exact h
      obtain ⟨C, sub', h1, h2, h3⟩ := exists_relPolygon_of_additive ends bd φ hφ (S \ P)
        (fun i hi => good i (mem_sdiff.mp hi).1) rest (by rwa [split, hP, zero_add] at hS)
      exact ⟨C, sub'.trans sdiff_subset, h1, h2, h3⟩
    · exact ⟨P, sub, Pclosed, walk, hP⟩
termination_by S.card
decreasing_by
  rw [card_sdiff_of_subset sub]
  have := nonempty.card_pos
  have := card_le_card sub
  omega

/-! ### Minimum-cost decoding -/

private theorem split_cost (c : ι → ℕ) (A S : Finset ι) :
    labelCost c (A \ S) + labelCost c (S ∩ A) = labelCost c A := by
  have disj : Disjoint (A \ S) (S ∩ A) := disjoint_left.mpr fun _ hi hj =>
    (mem_sdiff.mp hi).2 (mem_inter.mp hj).1
  unfold labelCost
  rw [← sum_union disj]
  congr 1
  ext
  simp only [mem_union, mem_sdiff, mem_inter]
  tauto

/-- **Half-weight inequality** (DKLP §5.2). If `C` has the same syndrome as `F` and minimum
cost among all such sets, every relatively closed subset `S` of the residual `F ∆ C` carries
at least half of its cost on `F`. -/
theorem half_weight_of_minCost [Finite ι] (ends : ι → V × V) (bd : V → Prop) (c : ι → ℕ)
    {F C : Finset ι} (hC : IsRelClosed ends bd (F ∆ C))
    (hmin : ∀ G, IsRelClosed ends bd (F ∆ G) → labelCost c C ≤ labelCost c G)
    {S : Finset ι} (hS : S ⊆ F ∆ C) (closed : IsRelClosed ends bd S) :
    labelCost c S ≤ 2 * labelCost c (S ∩ F) := by
  have compl : S \ C = S ∩ F := by
    ext i
    have hi : i ∈ S → i ∈ F ∆ C := fun hi => hS hi
    simp only [mem_sdiff, mem_inter, mem_symmDiff] at *
    tauto
  have better := hmin (C ∆ S) (by rw [← symmDiff_assoc]; exact hC.symmDiff closed)
  have disj : Disjoint (C \ S) (S \ C) := disjoint_left.mpr fun _ a b =>
    (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  have toggle : labelCost c (C ∆ S) = labelCost c (C \ S) + labelCost c (S \ C) := by
    rw [symmDiff_def, sup_eq_union]
    exact sum_union disj
  have inside := split_cost c C S
  have whole := split_cost c S C
  rw [inter_comm C S] at whole
  rw [toggle] at better
  rw [compl] at whole better
  omega

/-! ### One fixed relative polygon -/

private theorem prod_moment_le' [Fintype ι] {w : Finset ι → ℝ} {p : ι → ℝ}
    (noise : IsLocalStochastic w p) (S : Finset ι) (u : ι → ℝ) (hu : ∀ i, 0 ≤ u i) :
    ∑ F, w F * ∏ i ∈ S, (1 + if i ∈ F then u i else 0) ≤ ∏ i ∈ S, (1 + p i * u i) := by
  have term (F U : Finset ι) : (∏ i ∈ U, if i ∈ F then u i else 0) =
      if U ⊆ F then ∏ i ∈ U, u i else 0 := by
    by_cases H : U ⊆ F
    · rw [ite_eq_left H]
      exact prod_congr rfl fun i hi => ite_eq_left (H hi)
    · rw [ite_eq_right H]
      obtain ⟨i, hi, hn⟩ := not_subset.mp H
      exact prod_eq_zero hi (ite_eq_right hn)
  simp_rw [prod_one_add, Finset.mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro U _
  simp_rw [term, mul_ite, mul_zero]
  rw [← sum_filter, ← Finset.sum_mul, prod_mul_distrib]
  exact mul_le_mul_of_nonneg_right (noise.sum_superset_le U) (prod_nonneg fun i _ => hu i)

/-- The probability that a fixed set `S` carries at least half of its cost on the faults is at
most a product of per-label moment factors, for local stochastic noise and any base `b ≥ 1`
(DKLP §5.2, the bound `Prob(H, V) ≤ 2^(H+V) (p̃^H q̃^V)^(1/2)`). -/
theorem sum_heavy_le [Fintype ι] {w : Finset ι → ℝ} {p : ι → ℝ}
    (noise : IsLocalStochastic w p) (c : ι → ℕ) (S : Finset ι) {b : ℝ} (hb : 1 ≤ b) :
    ∑ F with labelCost c S ≤ 2 * labelCost c (S ∩ F), w F ≤
      ∏ i ∈ S, ((1 - p i) / b ^ c i + p i * b ^ c i) := by
  have hb0 : 0 < b := by linarith
  let u (i : ι) := b ^ (2 * c i) - 1
  have hu (i) : 0 ≤ u i := sub_nonneg.mpr (one_le_pow₀ hb)
  have score (F : Finset ι) :
      (∏ i ∈ S, (1 + if i ∈ F then u i else 0)) = b ^ (2 * labelCost c (S ∩ F)) := by
    calc
      _ = ∏ i ∈ S, if i ∈ F then b ^ (2 * c i) else 1 := by
        apply prod_congr rfl
        intro i _
        by_cases hi : i ∈ F <;> simp [u, hi]
      _ = _ := by
        have expand := S.prod_filter (fun i => i ∈ F) (fun i => b ^ (2 * c i))
        rw [filter_mem_eq_inter, prod_pow_eq_pow_sum, ← Finset.mul_sum] at expand
        exact expand.symm
  have moment : (∑ F with labelCost c S ≤ 2 * labelCost c (S ∩ F), w F) * b ^ labelCost c S ≤
      ∏ i ∈ S, (1 + p i * u i) := by
    apply le_trans _ (prod_moment_le' noise S u hu)
    rw [Finset.sum_mul, sum_filter]
    apply sum_le_sum
    intro F _
    rw [score]
    split
    next H => exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hb H) (noise.nonneg F)
    next => exact mul_nonneg (noise.nonneg F) (pow_nonneg hb0.le _)
  apply le_trans ((le_div_iff₀ (pow_pos hb0 _)).mpr moment)
  apply le_of_eq
  rw [labelCost, ← prod_pow_eq_pow_sum, ← prod_div_distrib]
  apply prod_congr rfl
  intro i _
  simp only [u]
  rw [two_mul, pow_add]
  field_simp
  ring

/-- At matched odds the moment factor is `2 √(p (1 - p))`; a smaller rate gives a smaller
factor (the decoder's weights are matched to the larger rate `p`). -/
theorem momentFactor_le_of_odds {p p' b : ℝ} {c : ℕ} (hp' : 0 ≤ p') (hpp : p' ≤ p) (hb : 1 ≤ b)
    (odds : p * b ^ (2 * c) = 1 - p) :
    (1 - p') / b ^ c + p' * b ^ c ≤ 2 * Real.sqrt (p * (1 - p)) := by
  have hB := one_le_pow₀ (n := c) hb
  have hB0 : 0 < b ^ c := by linarith
  have hp : 0 ≤ p := hp'.trans hpp
  rw [two_mul, pow_add] at odds
  have root : p * (1 - p) = (p * b ^ c) ^ 2 := by rw [← odds]; ring
  rw [root, Real.sqrt_sq (mul_nonneg hp hB0.le)]
  have key : (1 - p) / b ^ c = p * b ^ c := by
    rw [← odds]
    field_simp
  have mono : (1 - p') / b ^ c + p' * b ^ c ≤ (1 - p) / b ^ c + p * b ^ c := by
    have h1 : (p - p') * (b ^ c - 1 / b ^ c) ≥ 0 := by
      apply mul_nonneg (by linarith)
      rw [sub_nonneg, div_le_iff₀ hB0]
      nlinarith
    have : (1 - p) / b ^ c + p * b ^ c - ((1 - p') / b ^ c + p' * b ^ c) =
        (p - p') * (b ^ c - 1 / b ^ c) := by
      field_simp
      ring
    linarith
  linarith

/-- The moment factor is nonnegative for every nonnegative rate. -/
theorem factor_nonneg {p b : ℝ} {c : ℕ} (hp : 0 ≤ p) (hb : 1 ≤ b) :
    0 ≤ (1 - p) / b ^ c + p * b ^ c := by
  have hB := one_le_pow₀ (n := c) hb
  have hB0 : 0 < b ^ c := by linarith
  have eq : (1 - p) / b ^ c + p * b ^ c = 1 / b ^ c + p * (b ^ c - 1 / b ^ c) := by
    field_simp
    ring
  have le : 1 / b ^ c ≤ b ^ c := by
    rw [div_le_iff₀ hB0]
    nlinarith
  rw [eq]
  exact add_nonneg (by positivity) (mul_nonneg hp (by linarith))

/-! ### Counting relative polygons -/

/-- **Peierls bound over relative polygons.** If each bad fault set has, among the labels of
`A`, a relative polygon of at least `L` labels on which it is heavy, and each fixed polygon is
heavy with weight at most `u ^ |C|`, then the bad sets have weight at most
`2 |A| / D · (D u) ^ L / (1 - D u)`, where `D + 1` bounds the degrees into `A`. -/
theorem sum_le_of_walk_witness [Fintype ι] [Finite V] (ends : ι → V × V) (A : Finset ι)
    {D : ℕ} (hD : 1 ≤ D) (deg : ∀ u, degreeIn ends A u ≤ D + 1)
    (good : ∀ i ∈ A, (ends i).1 ≠ (ends i).2)
    (w : Finset ι → ℝ) (hw : ∀ F, 0 ≤ w F) (bad : Finset ι → Prop) [DecidablePred bad]
    (heavy : Finset ι → Finset ι → Prop) [∀ C, DecidablePred (heavy C)]
    {u : ℝ} (hu : 0 ≤ u) (hr : D * u < 1) {L : ℕ} (hL : 1 ≤ L)
    (witness : ∀ F, bad F → ∃ C ⊆ A, IsWalkSet ends C ∧ L ≤ C.card ∧ heavy C F)
    (fixed : ∀ C ⊆ A, ∑ F with heavy C F, w F ≤ u ^ C.card) :
    ∑ F with bad F, w F ≤ 2 * A.card / D * (D * u) ^ L / (1 - D * u) := by
  have := Fintype.ofFinite V
  let X := Ico L (Fintype.card ι + 1) ×ˢ (univ : Finset V)
  let I := X.sigma fun x => (walks ends A x.1 x.2 none).filter List.Nodup
  calc ∑ F with bad F, w F
      ≤ ∑ F ∈ I.biUnion (fun j => univ.filter (heavy j.2.toFinset)), w F := by
        refine sum_le_sum_of_subset_of_nonneg (fun F hF => ?_) fun F _ _ => hw F
        obtain ⟨C, hCA, ⟨y, l, hl, nd, hlC⟩, long, hv⟩ := witness F (mem_filter.mp hF).2
        refine mem_biUnion.mpr ⟨⟨(C.card, y), l⟩, mem_sigma.mpr ⟨mem_product.mpr
          ⟨mem_Ico.mpr ⟨long, Nat.lt_succ_of_le (card_le_univ C)⟩, mem_univ _⟩,
          mem_filter.mpr ⟨walks_mono hCA _ _ _ hl, nd⟩⟩, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
        rw [hlC]
        exact hv
    _ ≤ ∑ j ∈ I, ∑ F with heavy j.2.toFinset F, w F := sum_biUnion_le_sum_of_nonneg _ _ _ hw
    _ ≤ ∑ j ∈ I, u ^ j.1.1 := by
        refine sum_le_sum fun j hj => ?_
        obtain ⟨hw', nd⟩ := mem_filter.mp (mem_sigma.mp hj).2
        have hcard : j.2.toFinset.card = j.1.1 := by
          rw [List.toFinset_card_of_nodup nd, length_of_mem_walks hw']
        rw [← hcard]
        exact fixed _ fun i hi => subset_of_mem_walks hw' i (List.mem_toFinset.mp hi)
    _ = ∑ x ∈ X, (((walks ends A x.1 x.2 none).filter List.Nodup).card : ℝ) * u ^ x.1 := by
        rw [sum_sigma]
        simp only [sum_const, nsmul_eq_mul]
    _ ≤ ∑ x ∈ X, ((degreeIn ends A x.2 : ℝ) * D ^ (x.1 - 1)) * u ^ x.1 := by
        refine sum_le_sum fun x hx => mul_le_mul_of_nonneg_right ?_ (pow_nonneg hu _)
        obtain ⟨k, hk⟩ : ∃ k, x.1 = k + 1 :=
          ⟨x.1 - 1, by have := (mem_Ico.mp (mem_product.mp hx).1).1; omega⟩
        have h1 := card_filter_le (walks ends A x.1 x.2 none) List.Nodup
        have h2 := card_walks_none deg k x.2
        rw [hk] at h1
        rw [hk, Nat.add_sub_cancel]
        exact_mod_cast h1.trans h2
    _ = ∑ ℓ ∈ Ico L (Fintype.card ι + 1), (2 * A.card : ℝ) * D ^ (ℓ - 1) * u ^ ℓ := by
        rw [sum_product]
        refine sum_congr rfl fun ℓ _ => ?_
        simp only
        rw [← sum_mul, ← sum_mul]
        congr 2
        exact_mod_cast sum_degreeIn ends A good
    _ ≤ _ := sum_count_tail_le hD hL hu hr

/-- **Peierls bound for minimum-cost decoding with boundaries** (DKLP §5.2–5.3). Let `dec` be
any decoder returning, for each fault set `F`, a set with the same syndrome and minimum cost.
If the bad event forces a relatively closed relative polygon of at least `ℓ` labels in the
residual `F ∆ dec F`, then its probability is at most `2 |ι| / D · (D u) ^ ℓ / (1 - D u)`. -/
theorem sum_le_of_minCost [Fintype ι] [Finite V] (ends : ι → V × V)
    (good : ∀ i, (ends i).1 ≠ (ends i).2) (bd : V → Prop) {D : ℕ} (hD : 1 ≤ D)
    (deg : ∀ x, degreeIn ends univ x ≤ D + 1) (c : ι → ℕ) {w : Finset ι → ℝ} {p : ι → ℝ}
    (noise : IsLocalStochastic w p) {b : ℝ} (hb : 1 ≤ b) {u : ℝ} (hu : 0 ≤ u)
    (factor : ∀ i, (1 - p i) / b ^ c i + p i * b ^ c i ≤ u) (hr : D * u < 1)
    (dec : Finset ι → Finset ι) (hsyn : ∀ F, IsRelClosed ends bd (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed ends bd (F ∆ G) → labelCost c (dec F) ≤ labelCost c G)
    (bad : Finset ι → Prop) [DecidablePred bad] {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (witness : ∀ F, bad F → ∃ C ⊆ F ∆ dec F, IsRelClosed ends bd C ∧ IsWalkSet ends C ∧
      ℓ ≤ C.card) :
    ∑ F with bad F, w F ≤ 2 * Fintype.card ι / D * (D * u) ^ ℓ / (1 - D * u) := by
  classical
  rw [← card_univ]
  refine sum_le_of_walk_witness ends univ hD deg (fun i _ => good i) w noise.nonneg bad
    (fun C F => labelCost c C ≤ 2 * labelCost c (C ∩ F)) hu hr hℓ ?_ ?_
  · intro F hF
    obtain ⟨C, sub, closed, walk, long⟩ := witness F hF
    exact ⟨C, subset_univ C, walk, long,
      half_weight_of_minCost ends bd c (hsyn F) (hmin F) sub closed⟩
  · intro C _
    refine (sum_heavy_le noise c C hb).trans ?_
    calc _ ≤ ∏ _i ∈ C, u := prod_le_prod₀ (fun i _ => factor_nonneg (noise.rate_nonneg i) hb)
          fun i _ => factor i
      _ = _ := prod_const _

/-- **Logical failure of minimum-cost decoding** (DKLP §5.2–5.3). If an additive observable
`φ` vanishes on every relatively closed set of fewer than `ℓ` labels, a minimum-cost decoder
leaves a residual with `φ ≠ 0` with probability at most `2 |ι| / D · (D u) ^ ℓ / (1 - D u)`. -/
theorem sum_logical_le_of_minCost [Fintype ι] [Finite V] {M : Type*} [AddCommGroup M]
    [DecidableEq M] (ends : ι → V × V)
    (good : ∀ i, (ends i).1 ≠ (ends i).2) (bd : V → Prop) {D : ℕ} (hD : 1 ≤ D)
    (deg : ∀ x, degreeIn ends univ x ≤ D + 1) (c : ι → ℕ) {w : Finset ι → ℝ} {p : ι → ℝ}
    (noise : IsLocalStochastic w p) {b : ℝ} (hb : 1 ≤ b) {u : ℝ} (hu : 0 ≤ u)
    (factor : ∀ i, (1 - p i) / b ^ c i + p i * b ^ c i ≤ u) (hr : D * u < 1)
    (dec : Finset ι → Finset ι) (hsyn : ∀ F, IsRelClosed ends bd (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed ends bd (F ∆ G) → labelCost c (dec F) ≤ labelCost c G)
    (φ : Finset ι → M) (hφ : ∀ A B, Disjoint A B → φ (A ∪ B) = φ A + φ B) {ℓ : ℕ}
    (hℓ : 1 ≤ ℓ) (dist : ∀ S, IsRelClosed ends bd S → φ S ≠ 0 → ℓ ≤ S.card) :
    ∑ F with φ (F ∆ dec F) ≠ 0, w F ≤ 2 * Fintype.card ι / D * (D * u) ^ ℓ / (1 - D * u) := by
  refine sum_le_of_minCost ends good bd hD deg c noise hb hu factor hr dec hsyn hmin _ hℓ ?_
  intro F hF
  obtain ⟨C, sub, closed, walk, hC⟩ := exists_relPolygon_of_additive ends bd φ hφ _
    (fun i _ => good i) (hsyn F) hF
  exact ⟨C, sub, closed, walk, dist C closed hC⟩

/-! ### Degree bounds and cut parity -/

omit [DecidableEq ι] in
/-- If the labels fall into `k` types, and within a type each end determines the label, then
every vertex meets at most `2 k` labels. -/
theorem degreeIn_le_of_type {k : ℕ} (ends : ι → V × V) (A : Finset ι) (ty : ι → Fin k)
    (inj₁ : ∀ i j, ty i = ty j → (ends i).1 = (ends j).1 → i = j)
    (inj₂ : ∀ i j, ty i = ty j → (ends i).2 = (ends j).2 → i = j) (x : V) :
    degreeIn ends A x ≤ 2 * k := by
  unfold degreeIn
  calc _ ≤ (univ : Finset (Fin k × Bool)).card :=
        card_le_card_of_injOn (fun i => (ty i, decide ((ends i).1 = x)))
          (by intro i _; exact mem_univ _) ?_
    _ = 2 * k := by simp [card_univ, mul_comm]
  intro i hi j hj h
  replace hi := mem_filter.mp hi
  replace hj := mem_filter.mp hj
  simp only [Incident] at hi hj
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  by_cases hx : (ends i).1 = x
  · have hjx : (ends j).1 = x := by simpa [hx] using h2.symm
    exact inj₁ i j h1 (hx.trans hjx.symm)
  · have hjx : ¬(ends j).1 = x := by simpa [hx] using h2.symm
    exact inj₂ i j h1 ((hi.2.resolve_left hx).trans (hj.2.resolve_left hjx).symm)

/-- The label `i` crosses the cut between the columns `c` and `c + 1` of the column map `κ`. -/
def Crosses (ends : ι → V × V) (κ : V → ℕ) (c : ℕ) (i : ι) : Prop :=
  (κ (ends i).1 = c ∧ κ (ends i).2 = c + 1) ∨ (κ (ends i).1 = c + 1 ∧ κ (ends i).2 = c)

instance (ends : ι → V × V) (κ : V → ℕ) (c : ℕ) (i : ι) : Decidable (Crosses ends κ c i) := by
  unfold Crosses
  infer_instance

/-- The parity of the labels of `S` crossing the cut between the columns `c` and `c + 1`. -/
def crossing (ends : ι → V × V) (κ : V → ℕ) (c : ℕ) (S : Finset ι) : F2 :=
  ∑ i ∈ S, if Crosses ends κ c i then 1 else 0

omit [DecidableEq V] in
theorem crossing_union (ends : ι → V × V) (κ : V → ℕ) (c : ℕ) {A B : Finset ι}
    (h : Disjoint A B) : crossing ends κ c (A ∪ B) = crossing ends κ c A + crossing ends κ c B :=
  sum_union h

private theorem per_aux (a b c : ℕ) (h : a ≤ b + 1 ∧ b ≤ a + 1) :
    ((if a = c + 1 then 1 else 0) + (if b = c + 1 then 1 else 0) : F2) =
      (if (a = c ∧ b = c + 1) ∨ (a = c + 1 ∧ b = c) then 1 else 0) +
        (if (a = c + 1 ∧ b = c + 1 + 1) ∨ (a = c + 1 + 1 ∧ b = c + 1) then 1 else 0) := by
  by_cases ha : a = c + 1 <;> by_cases hb : b = c + 1
  · subst ha hb
    simp [F2.add_self]
  · rcases (by omega : b = c ∨ b = c + 2) with h | h <;> simp [ha, h, show c ≠ c + 1 + 1 by omega]
  · rcases (by omega : a = c ∨ a = c + 2) with h | h <;> simp [hb, h, show c ≠ c + 1 + 1 by omega]
  · simp [ha, hb]

omit [DecidableEq ι] in
private theorem crossing_step [Finite V] (ends : ι → V × V) (bd : V → Prop) (κ : V → ℕ)
    (adj : ∀ i, κ (ends i).1 ≤ κ (ends i).2 + 1 ∧ κ (ends i).2 ≤ κ (ends i).1 + 1) (c : ℕ)
    (interior : ∀ v, κ v = c + 1 → ¬bd v) {S : Finset ι} (closed : IsRelClosed ends bd S) :
    crossing ends κ (c + 1) S = crossing ends κ c S := by
  have := Fintype.ofFinite V
  have h0 : ∑ v ∈ univ.filter (fun v => κ v = c + 1), marks ends S v = 0 :=
    sum_eq_zero fun v hv => closed v (interior v (mem_filter.mp hv).2)
  have expand : ∑ v ∈ univ.filter (fun v => κ v = c + 1), marks ends S v =
      ∑ i ∈ S, ((if κ (ends i).1 = c + 1 then 1 else 0) +
        (if κ (ends i).2 = c + 1 then 1 else 0)) := by
    simp only [marks, Finset.sum_apply]
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    simp [edgeMark, EndpointPairing.mark, Pi.single_apply, sum_add_distrib]
  have per (i : ι) : ((if κ (ends i).1 = c + 1 then 1 else 0) +
      (if κ (ends i).2 = c + 1 then 1 else 0) : F2) =
      (if Crosses ends κ c i then 1 else 0) + (if Crosses ends κ (c + 1) i then 1 else 0) := by
    unfold Crosses
    exact per_aux _ _ c (adj i)
  rw [expand, sum_congr rfl fun i _ => per i, sum_add_distrib] at h0
  exact (CharTwo.add_eq_zero.mp h0).symm

omit [DecidableEq ι] in
/-- **Cut parity.** Let every label join columns at distance at most one, and let no boundary
vertex lie strictly between the columns `0` and `n`. A relatively closed set crossing the cut
between the columns `0` and `1` an odd number of times crosses every cut between the columns
`c` and `c + 1`, `c < n`, so it has at least `n` labels (DKLP §3.2: a relative cycle joining
the two rough boundaries of the planar code has length at least `L`). -/
theorem card_le_of_cut_parity [Finite V] (ends : ι → V × V) (bd : V → Prop) (κ : V → ℕ)
    {n : ℕ} (adj : ∀ i, κ (ends i).1 ≤ κ (ends i).2 + 1 ∧ κ (ends i).2 ≤ κ (ends i).1 + 1)
    (interior : ∀ v, 0 < κ v → κ v < n → ¬bd v) {S : Finset ι}
    (closed : IsRelClosed ends bd S) (odd : crossing ends κ 0 S ≠ 0) : n ≤ S.card := by
  have all : ∀ c, c < n → crossing ends κ c S = crossing ends κ 0 S := by
    intro c
    induction c with
    | zero => exact fun _ => rfl
    | succ c ih =>
      intro hc
      rw [crossing_step ends bd κ adj c (fun v hv => interior v (by omega) (by omega)) closed,
        ih (by omega)]
  have ex (c : ℕ) (hc : c < n) : ∃ i ∈ S, Crosses ends κ c i := by
    by_contra h
    push Not at h
    apply odd
    rw [← all c hc]
    exact sum_eq_zero fun i hi => by simp [h i hi]
  rcases Nat.eq_zero_or_pos n with hn | hn
  · omega
  obtain ⟨i₀, -⟩ := ex 0 hn
  classical
  let g (c : ℕ) : ι := if hc : c < n then (ex c hc).choose else i₀
  calc n = (range n).card := (card_range n).symm
    _ ≤ S.card := card_le_card_of_injOn g (by
        intro c hc
        have hc' : c < n := mem_range.mp hc
        simp only [g, hc', ↓reduceDIte]
        exact (ex c hc').choose_spec.1) (by
        intro c hc c' hc' h
        have hc1 : c < n := mem_range.mp hc
        have hc2 : c' < n := mem_range.mp hc'
        have e1 := (ex c hc1).choose_spec.2
        have e2 := (ex c' hc2).choose_spec.2
        simp only [g, hc1, hc2, ↓reduceDIte] at h
        rw [h] at e1
        unfold Crosses at e1 e2
        omega)

end LabelledCycles
