/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.LabelledCycles

/-!
# Counting simple cycles of labelled edges by non-backtracking walks

Edges carry labels and may be parallel. A walk is a list of labels, each incident to the
current vertex, with no label repeated immediately. From a fixed vertex, at most
`deg u * D ^ n` such walks of length `n + 1` use labels of a set `A` whose degrees are at
most `D + 1`. Every simple cycle of `LabelledCycles.IsSimpleCycle` is traversed by one of
these walks with distinct labels, so the cycles with `n + 1` labels number at most
`2 |A| D ^ n` (each label has two ends).

An additive invariant `φ` that is nonzero on an even set is nonzero on one of the simple
cycles of its decomposition (`exists_isSimpleCycle_of_additive`); for the toric code `φ`
is the winding, and this is the polygon witness of Dennis–Kitaev–Landahl–Preskill,
arXiv:quant-ph/0110143, §5.2.
-/

namespace LabelledCycles

open Finset
open scoped Sym2

variable {ι V : Type*} [DecidableEq V]

/-- The label `i` has `u` as one of its two ends. -/
def Incident (ends : ι → V × V) (i : ι) (u : V) : Prop :=
  (ends i).1 = u ∨ (ends i).2 = u

instance (ends : ι → V × V) (i : ι) (u : V) : Decidable (Incident ends i u) := by
  unfold Incident
  infer_instance

/-- The end of `i` opposite to `u` (the second end when `u` is the first). -/
def other (ends : ι → V × V) (i : ι) (u : V) : V :=
  if (ends i).1 = u then (ends i).2 else (ends i).1

theorem incident_other (ends : ι → V × V) (i : ι) (u : V) :
    Incident ends i (other ends i u) := by
  unfold Incident other
  split_ifs <;> simp

/-- For a label with distinct ends, incidence is the nonvanishing of its endpoint mark. -/
theorem incident_iff_edgeMark_ne_zero (ends : ι → V × V) (i : ι)
    (h : (ends i).1 ≠ (ends i).2) (u : V) : Incident ends i u ↔ edgeMark ends i u ≠ 0 := by
  simp only [Incident, edgeMark, EndpointPairing.mark, Pi.add_apply, Pi.single_apply]
  by_cases h1 : u = (ends i).1 <;> by_cases h2 : u = (ends i).2
  · exact absurd (h1.symm.trans h2) h
  · subst h1
    simp [h]
  · subst h2
    simp [Ne.symm h]
  · simp [h1, h2, eq_comm]

theorem edgeMark_eq_zero_of_not_incident (ends : ι → V × V) {i : ι} {u : V}
    (h : ¬Incident ends i u) : edgeMark ends i u = 0 := by
  simp only [Incident, not_or] at h
  simp [edgeMark, EndpointPairing.mark, Ne.symm h.1, Ne.symm h.2]

/-- A label that is the only label of `S` at one of its ends does not lie in an even set
`S`. -/
theorem notMem_of_forall_incident_eq (ends : ι → V × V) {S : Finset ι}
    (even : ∑ i ∈ S, edgeMark ends i = 0) {j : ι} {u : V} (hj : Incident ends j u)
    (hjne : (ends j).1 ≠ (ends j).2) (uniq : ∀ i ∈ S, Incident ends i u → i = j) :
    j ∉ S := by
  classical
  intro hjS
  have h := congrFun even u
  rw [Finset.sum_apply, ← add_sum_erase S _ hjS, sum_eq_zero, add_zero] at h
  · exact (incident_iff_edgeMark_ne_zero ends j hjne u).mp hj h
  · intro i hi
    obtain ⟨hij, hiS⟩ := mem_erase.mp hi
    exact edgeMark_eq_zero_of_not_incident ends fun hu => hij (uniq i hiS hu)

/-- A non-backtracking walk from `u` with labels in `A`: each label is incident to the
current vertex, and differs from the previous label (`prev` for the first one). -/
def IsNBWalk (ends : ι → V × V) (A : Finset ι) : V → Option ι → List ι → Prop
  | _, _, [] => True
  | u, prev, i :: l => i ∈ A ∧ Incident ends i u ∧ prev ≠ some i ∧
      IsNBWalk ends A (other ends i u) (some i) l

variable [DecidableEq ι]

/-- The finite set of non-backtracking walks of length `n` from `u` with labels in `A`. -/
def walks (ends : ι → V × V) (A : Finset ι) : ℕ → V → Option ι → Finset (List ι)
  | 0, _, _ => {[]}
  | n + 1, u, prev => (A.filter fun i => Incident ends i u ∧ prev ≠ some i).biUnion
      fun i => (walks ends A n (other ends i u) (some i)).image (List.cons i)

theorem mem_walks {ends : ι → V × V} {A : Finset ι} :
    ∀ {l : List ι} {u : V} {prev : Option ι}, IsNBWalk ends A u prev l →
      l ∈ walks ends A l.length u prev
  | [], _, _, _ => by simp [walks]
  | i :: l, u, prev, ⟨hA, hi, hp, hl⟩ => by
    rw [List.length_cons, walks]
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hA, hi, hp⟩, mem_image_of_mem _ (mem_walks hl)⟩

theorem length_of_mem_walks {ends : ι → V × V} {A : Finset ι} :
    ∀ {n : ℕ} {u : V} {prev : Option ι} {l : List ι}, l ∈ walks ends A n u prev → l.length = n
  | 0, _, _, l, h => by simp_all [walks]
  | n + 1, u, prev, l, h => by
    rw [walks] at h
    obtain ⟨i, _, hl⟩ := mem_biUnion.mp h
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    simp [length_of_mem_walks hl']

theorem subset_of_mem_walks {ends : ι → V × V} {A : Finset ι} :
    ∀ {n : ℕ} {u : V} {prev : Option ι} {l : List ι}, l ∈ walks ends A n u prev →
      ∀ i ∈ l, i ∈ A
  | 0, _, _, l, h => by simp_all [walks]
  | n + 1, u, prev, l, h => by
    rw [walks] at h
    obtain ⟨i, hi, hl⟩ := mem_biUnion.mp h
    obtain ⟨l', hl', rfl⟩ := mem_image.mp hl
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · exact (mem_filter.mp hi).1
    · exact subset_of_mem_walks hl' j hj

/-- The number of labels of `A` incident to `u`. -/
def degreeIn (ends : ι → V × V) (A : Finset ι) (u : V) : ℕ :=
  (A.filter fun i => Incident ends i u).card

/-- Once a previous label `j ∈ A` incident to `u` is fixed, each step has at most `D`
choices. -/
theorem card_walks_some {ends : ι → V × V} {A : Finset ι} {D : ℕ}
    (deg : ∀ u, degreeIn ends A u ≤ D + 1) :
    ∀ (n : ℕ) {u : V} {j : ι}, j ∈ A → Incident ends j u →
      (walks ends A n u (some j)).card ≤ D ^ n
  | 0, _, _, _, _ => by simp [walks]
  | n + 1, u, j, hjA, hj => by
    rw [walks]
    have sub : A.filter (fun i => Incident ends i u ∧ some j ≠ some i) ⊆
        (A.filter fun i => Incident ends i u).erase j := by
      intro i hi
      obtain ⟨hA, hu, hne⟩ := mem_filter.mp hi
      exact mem_erase.mpr ⟨fun h => hne (by rw [h]), mem_filter.mpr ⟨hA, hu⟩⟩
    have step : (A.filter fun i => Incident ends i u ∧ some j ≠ some i).card ≤ D := by
      have := card_le_card sub
      rw [card_erase_of_mem (mem_filter.mpr ⟨hjA, hj⟩)] at this
      have := deg u
      unfold degreeIn at this
      omega
    calc _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i u ∧ some j ≠ some i),
          ((walks ends A n (other ends i u) (some i)).image (List.cons i)).card :=
          card_biUnion_le
      _ ≤ ∑ _i ∈ A.filter (fun i => Incident ends i u ∧ some j ≠ some i), D ^ n :=
          sum_le_sum fun i hi => card_image_le.trans
            (card_walks_some deg n (mem_filter.mp hi).1 (incident_other ends i u))
      _ = (A.filter fun i => Incident ends i u ∧ some j ≠ some i).card * D ^ n := by
          rw [sum_const, smul_eq_mul]
      _ ≤ D * D ^ n := Nat.mul_le_mul_right _ step
      _ = D ^ (n + 1) := (pow_succ' D n).symm

/-- Walks of length `n + 1` from `u` number at most `deg u * D ^ n`. -/
theorem card_walks_none {ends : ι → V × V} {A : Finset ι} {D : ℕ}
    (deg : ∀ u, degreeIn ends A u ≤ D + 1) (n : ℕ) (u : V) :
    (walks ends A (n + 1) u none).card ≤ degreeIn ends A u * D ^ n := by
  rw [walks]
  have hfilter : A.filter (fun i => Incident ends i u ∧ (none : Option ι) ≠ some i) =
      A.filter fun i => Incident ends i u := filter_congr fun _ _ => by simp
  rw [hfilter]
  calc _ ≤ ∑ i ∈ A.filter (fun i => Incident ends i u),
        ((walks ends A n (other ends i u) (some i)).image (List.cons i)).card := card_biUnion_le
    _ ≤ ∑ _i ∈ A.filter (fun i => Incident ends i u), D ^ n :=
        sum_le_sum fun i hi => card_image_le.trans
          (card_walks_some deg n (mem_filter.mp hi).1 (incident_other ends i u))
    _ = _ := by rw [sum_const, smul_eq_mul, degreeIn]

omit [DecidableEq ι] in
/-- Each label with two distinct ends is incident to exactly two vertices. -/
theorem card_incident [Fintype V] (ends : ι → V × V) (i : ι) (hi : (ends i).1 ≠ (ends i).2) :
    (univ.filter fun u => Incident ends i u).card = 2 := by
  have : univ.filter (fun u => Incident ends i u) = {(ends i).1, (ends i).2} := by
    ext u
    simp [Incident, eq_comm]
  rw [this, card_pair hi]

omit [DecidableEq ι] in
/-- Handshake: the degrees into `A` sum to twice the number of labels of `A`. -/
theorem sum_degreeIn [Fintype V] (ends : ι → V × V) (A : Finset ι)
    (good : ∀ i ∈ A, (ends i).1 ≠ (ends i).2) :
    ∑ u, degreeIn ends A u = 2 * A.card := by
  simp only [degreeIn, card_eq_sum_ones, sum_filter]
  rw [sum_comm, mul_sum, mul_one]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter, ← card_eq_sum_ones, card_incident ends i (good i hi)]

omit [DecidableEq ι] in
/-- A path of the complete graph whose edges are the footprints of distinct labels is a
non-backtracking walk with those labels. -/
theorem isNBWalk_of_walk (ends : ι → V × V) (A : Finset ι) :
    ∀ {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) (ls : List ι) (prev : Option ι),
      ls.map (footprint ends) = p.edges → ls.Nodup → (∀ i ∈ ls, i ∈ A) →
      (∀ j ∈ prev, j ∉ ls) → IsNBWalk ends A u prev ls
  | _, _, .nil, ls, _, hmap, _, _, _ => by
    rw [SimpleGraph.Walk.edges_nil, List.map_eq_nil_iff] at hmap
    subst hmap
    trivial
  | u, _, .cons (v := w) hadj p, ls, prev, hmap, nd, hA, hprev => by
    rw [SimpleGraph.Walk.edges_cons] at hmap
    obtain ⟨i, ls', rfl, hi, hrest⟩ := List.map_eq_cons_iff.mp hmap
    obtain ⟨ni, nd'⟩ := List.nodup_cons.mp nd
    have huw : u ≠ w := hadj
    have ends_eq : ((ends i).1 = u ∧ (ends i).2 = w) ∨ ((ends i).1 = w ∧ (ends i).2 = u) :=
      Sym2.eq_iff.mp hi
    refine ⟨hA i (List.mem_cons_self ..), ?_, ?_, ?_⟩
    · rcases ends_eq with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact Or.inl h1
      · exact Or.inr h2
    · intro h
      exact hprev i (by simp [h]) (List.mem_cons_self ..)
    · have hother : other ends i u = w := by
        unfold other
        rcases ends_eq with ⟨h1, h2⟩ | ⟨h1, _⟩
        · simp [h1, h2]
        · simp [h1, Ne.symm huw]
      rw [hother]
      exact isNBWalk_of_walk ends A p ls' (some i) hrest nd'
        (fun j hj => hA j (List.mem_cons_of_mem _ hj)) (fun j hj => by simp_all)

/-- A simple cycle with labels in `A` is the label set of a non-backtracking walk with
distinct labels, as long as the cycle. -/
theorem exists_walk_of_isSimpleCycle {ends : ι → V × V} {A : Finset ι} {C : Finset ι}
    (h : IsSimpleCycle ends C) (hA : C ⊆ A) :
    ∃ u, ∃ l ∈ walks ends A C.card u none, l.Nodup ∧ l.toFinset = C := by
  obtain ⟨r, _, ne, p, _, ls, hmap, nd, hC⟩ := h
  have mem : ∀ i ∈ r :: ls, i ∈ A := fun i hi => hA (hC ▸ List.mem_toFinset.mpr hi)
  have walk : IsNBWalk ends A (ends r).2 none (r :: ls) := by
    refine ⟨mem r (List.mem_cons_self ..), Or.inr rfl, by simp, ?_⟩
    have hother : other ends r (ends r).2 = (ends r).1 := by simp [other, ne]
    rw [hother]
    obtain ⟨nr, nd'⟩ := List.nodup_cons.mp nd
    exact isNBWalk_of_walk ends A p ls (some r) hmap nd'
      (fun j hj => mem j (List.mem_cons_of_mem _ hj)) (fun j hj => by simp_all)
  refine ⟨(ends r).2, r :: ls, ?_, nd, hC⟩
  have hlen : C.card = (r :: ls).length := by rw [← hC, List.toFinset_card_of_nodup nd]
  rw [hlen]
  exact mem_walks walk

/-- If an additive invariant is nonzero on an even set, it is nonzero on a simple cycle
of the set (DKLP §5.2: a nontrivial closed chain contains a nontrivial polygon). -/
theorem exists_isSimpleCycle_of_additive [Finite V] {M : Type*} [AddCommGroup M]
    (ends : ι → V × V) (φ : Finset ι → M)
    (hφ : ∀ A B, Disjoint A B → φ (A ∪ B) = φ A + φ B) (S : Finset ι)
    (good : ∀ i ∈ S, (ends i).1 ≠ (ends i).2) (even : ∑ i ∈ S, edgeMark ends i = 0)
    (hS : φ S ≠ 0) :
    ∃ C ⊆ S, IsSimpleCycle ends C ∧ ∑ i ∈ C, edgeMark ends i = 0 ∧ φ C ≠ 0 := by
  have empty : φ ∅ = 0 := by
    have := hφ ∅ ∅ (disjoint_empty_left _)
    rw [empty_union] at this
    exact left_eq_add.mp this
  have nonempty : S.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact hS empty
  obtain ⟨C, sub, cne, cyc, zero⟩ := exists_cycle ends S nonempty good even
  by_cases hC : φ C = 0
  · have split : φ S = φ C + φ (S \ C) := by
      rw [← hφ C (S \ C) disjoint_sdiff, union_sdiff_of_subset sub]
    rw [hC, zero_add] at split
    have rest := sum_sdiff (f := edgeMark ends) sub
    rw [zero, add_zero, even] at rest
    obtain ⟨C', sub', cyc', zero', hC'⟩ := exists_isSimpleCycle_of_additive ends φ hφ (S \ C)
      (fun i hi => good i (mem_sdiff.mp hi).1) rest (split ▸ hS)
    exact ⟨C', sub'.trans sdiff_subset, cyc', zero', hC'⟩
  · exact ⟨C, sub, cyc, zero, hC⟩
termination_by S.card
decreasing_by
  rw [card_sdiff_of_subset sub]
  have := cne.card_pos
  have := card_le_card sub
  omega

end LabelledCycles
