/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ClusterDecoder.Threshold

/-!
# Cluster decoders can fail on logarithmically many errors

`ClusterGrowth.prob_fail_le` bounds the failure probability of a cluster decoder with an exponent of
order `log d`. We show that for general parity-check matrices of bounded degree this order is
optimal, whatever solutions are chosen in the clusters, so in particular for minimum-weight
solutions.

The example is a repetition code on a tree. Take two complete binary trees with `2 ^ (j + 1) - 1`
nodes, join their roots by a line of `2 (j + 1)` further nodes, let the nodes be the faults, and let
the checks be the edges, each of which compares its two ends (the middle edge is taken twice). The
only nonzero vector of the kernel has weight `d = 2 (2 ^ (j + 1) + j)`. If the error is the line,
the violated checks are the two edges at the roots. The two clusters grow for at most `j` rounds,
then each contains a whole tree, and flipping this tree solves it. The clusters never meet, so every
output of the decoder flips both trees, and the residual error is the nonzero vector of the kernel.

The code is classical (a stabilizer code that protects against one type of error only). It shows
that bounded degree and distance alone cannot give an exponent linear in `d`. It does not decide the
question for quantum codes with a large distance for both types of errors.

## Main result

* `limit`: for every `j`, faults have at most three checks, the distance is at least `2 ^ (j + 2)`,
  and an error of weight `2 (j + 1)` makes every output of the decoder fail.
-/

open Finset Matrix UnionFind

namespace ClusterGrowth

namespace Limit

/-- The nodes on one side: a binary tree in heap order and half of the line. -/
abbrev Side (j : ℕ) : Type := Fin (2 ^ (j + 1) - 1) ⊕ Fin (j + 1)

/-- The nodes, which are the faults. Each node also names the edge to its parent. -/
abbrev Node (j : ℕ) : Type := Bool × Side j

variable {j : ℕ}

/-- The parent of a node; the last nodes of the two halves of the line are parents of each other. -/
def up : Node j → Node j
  | (b, .inl n) => if n.val = 0 then (b, .inr 0) else
      (b, .inl ⟨(n.val - 1) / 2, by have := n.isLt; omega⟩)
  | (b, .inr i) => if h : i.val + 1 < j + 1 then (b, .inr ⟨i.val + 1, h⟩) else (!b, .inr i)

theorem up_inl (b : Bool) (n : Fin (2 ^ (j + 1) - 1)) : up (b, .inl n) =
    if n.val = 0 then (b, .inr 0) else
      (b, .inl ⟨(n.val - 1) / 2, by have := n.isLt; omega⟩) := rfl

theorem up_inr (b : Bool) (i : Fin (j + 1)) : up (b, .inr i) =
    if h : i.val + 1 < j + 1 then (b, .inr ⟨i.val + 1, h⟩) else (!b, .inr i) := rfl

/-- The check of a node compares it with its parent. -/
def mat (j : ℕ) : Matrix (Node j) (Node j) F2 := fun c f => if f = c ∨ f = up c then 1 else 0

/-- The error: the line. -/
def line (j : ℕ) : Node j → F2
  | (_, .inl _) => 0
  | (_, .inr _) => 1

theorem up_ne (c : Node j) : c ≠ up c := by
  obtain ⟨b, n | i⟩ := c
  · simp only [up_inl]
    split_ifs with h
    · simp
    · simp only [ne_eq, Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff, true_and]
      omega
  · simp only [up_inr]
    split_ifs with h
    · simp [Fin.ext_iff]
    · simp

theorem mem_checks_iff {c f : Node j} : c ∈ FlipDecoder.nbr (mat j) f ↔ f = c ∨ f = up c := by
  rw [mem_checks, mat]
  split_ifs with h <;> simp [h]

theorem mulVec_eq (x : Node j → F2) (c : Node j) : (mat j *ᵥ x) c = x c + x (up c) := by
  have h : ∀ f, mat j c f * x f = (if f = c then x f else 0) + if f = up c then x f else 0 := by
    intro f
    unfold mat
    by_cases h1 : f = c
    · have : f ≠ up c := h1 ▸ up_ne c
      simp [h1, up_ne c]
    · simp [h1]
  simp only [mulVec, dotProduct]
  rw [sum_congr rfl fun f _ => h f, sum_add_distrib]
  simp

/-- The syndrome of the line: the edges at the two roots. -/
theorem syndrome_line (c : Node j) :
    (mat j *ᵥ line j) c = if ∃ n : Fin (2 ^ (j + 1) - 1), c.2 = .inl n ∧ n.val = 0 then 1 else 0
    := by
  rw [mulVec_eq]
  obtain ⟨b, n | i⟩ := c
  · by_cases h : n.val = 0
    · simp [up, h, line]
    · simp [up, h, line]
  · simp only [up_inr]
    split_ifs with h h' h'
    · simp at h'
    · exact F2.add_self 1
    · simp at h'
    · exact F2.add_self 1

/-- The kernel has one nonzero vector. -/
theorem kernel {y : Node j → F2} (hy : mat j *ᵥ y = 0) (c d : Node j) : y c = y d := by
  have h : ∀ c, y c = y (up c) := fun c => by
    have h1 := congrFun hy c
    rw [mulVec_eq, Pi.zero_apply] at h1
    rw [← sub_eq_zero, sub_eq_add_neg, F2.neg_eq]
    exact h1
  have hlast : ∀ b, y (b, .inr (Fin.last j)) = y (!b, .inr (Fin.last j)) := fun b => by
    rw [h (b, .inr (Fin.last j))]
    simp [up]
  have hline : ∀ b (k : ℕ) (i : Fin (j + 1)), i.val + k = j →
      y (b, .inr i) = y (b, .inr (Fin.last j)) := by
    intro b k
    induction k with
    | zero => intro i hi; rw [show i = Fin.last j from Fin.ext (by simpa using hi)]
    | succ k ih =>
      intro i hi
      have hlt : i.val + 1 < j + 1 := by omega
      rw [h (b, .inr i), up, dite_eq_left hlt]
      exact ih ⟨i.val + 1, hlt⟩ (by simp only; omega)
  have htree : ∀ b (m : ℕ) (n : Fin (2 ^ (j + 1) - 1)), n.val ≤ m →
      y (b, .inl n) = y (b, .inr (Fin.last j)) := by
    intro b m
    induction m with
    | zero =>
      intro n hn
      rw [h (b, .inl n), up, ite_eq_left (Nat.le_zero.1 hn)]
      exact hline b j 0 (by simp)
    | succ m ih =>
      intro n hn
      by_cases h0 : n.val = 0
      · exact ih n (by omega)
      · rw [h (b, .inl n), up, ite_eq_right h0]
        exact ih _ (by simp only; omega)
  have hall : ∀ c : Node j, y c = y (true, .inr (Fin.last j)) := by
    rintro ⟨b, n | i⟩
    · rw [htree b _ n le_rfl]
      cases b
      · exact hlast false
      · rfl
    · rw [hline b (j - i.val) i (by omega)]
      cases b
      · exact hlast false
      · rfl
  rw [hall c, hall d]

/-- The region reaches along the line at most one node per round. -/
theorem lt_of_mem_region (s : ℕ) : ∀ (b : Bool) (i : Fin (j + 1)),
    (b, .inr i) ∈ region (mat j) (mat j *ᵥ line j) s → i.val < s := by
  classical
  induction s with
  | zero =>
    intro b i h
    have h1 := (mem_filter.1 h).2
    rw [syndrome_line] at h1
    simp at h1
  | succ s ih =>
    intro b i h
    rw [region_succ] at h
    rcases mem_union.1 h with h | h
    · exact (ih b i h).trans (Nat.lt_succ_self s)
    obtain ⟨-, f, hcf, d, hdf, hd, -⟩ := mem_filter.1 h
    rw [mem_checks_iff] at hcf hdf
    -- one step along the line
    have key : ∀ e : Node j, ∀ (b : Bool) (i : Fin (j + 1)), e = (b, .inr i) →
        e = d ∨ e = up d → i.val ≤ s := by
      rintro e b i rfl (rfl | h)
      · exact (ih b i hd).le
      · obtain ⟨b', n | i'⟩ := d
        · simp only [up_inl] at h
          split_ifs at h
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.2]; simp
          · simp at h
        · have h1 := ih b' i' hd
          simp only [up_inr] at h
          split_ifs at h
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.2]; simp only; omega
          · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
            rw [h.2]; omega
    rcases hcf with rfl | rfl
    · exact Nat.lt_succ_of_le (key _ b i rfl hdf)
    · by_cases hi : i.val + 1 < j + 1
      · have h1 := key _ b ⟨i.val + 1, hi⟩ (by simp [up, hi]) hdf
        simp only at h1
        omega
      · exact Nat.lt_succ_of_le (key _ (!b) i (by simp [up, hi]) hdf)

/-- While the last nodes of the line are not reached, every cluster stays on one side. -/
theorem side_eq {U : Finset (Node j)} (hU : ∀ b, (b, .inr (Fin.last j)) ∉ U) {c d : Node j}
    (hd : d ∈ cl (mat j) U c) : d.1 = c.1 := by
  have hside : ∀ {a f : Node j}, a ∈ U → a ∈ FlipDecoder.nbr (mat j) f → a.1 = f.1 := by
    intro a f ha haf
    rcases mem_checks_iff.1 haf with rfl | rfl
    · rfl
    · obtain ⟨b, n | i⟩ := a
      · simp only [up_inl]
        split_ifs <;> rfl
      · simp only [up_inr]
        split_ifs with h
        · rfl
        · have : i = Fin.last j := Fin.ext (by have := i.isLt; simp only [Fin.val_last]; omega)
          exact absurd (this ▸ ha) (hU b)
  obtain ⟨p⟩ := mem_cluster.1 hd
  induction p with
  | nil => rfl
  | @cons u v w hadj p ih =>
    obtain ⟨-, e, he, hfoot⟩ := hadj
    obtain ⟨h1, h2, h3, h4⟩ := (mem_filter.1 he).2
    have h5 : e.2.1.1 = e.2.2.1 := (hside h3 h1).trans (hside h4 h2).symm
    rw [ih (mem_cluster.2 ⟨p⟩)]
    rcases Sym2.eq_iff.1 hfoot with ⟨h, h'⟩ | ⟨h, h'⟩
    · exact (congrArg Prod.fst h').symm.trans (h5.symm.trans (congrArg Prod.fst h))
    · exact (congrArg Prod.fst h).symm.trans (h5.trans (congrArg Prod.fst h'))

/-- A cluster at a root that is still growing contains the tree up to the depth of the round. -/
theorem tree_mem {b : Bool} {r : Fin (2 ^ (j + 1) - 1)} (hr : r.val = 0) (s : ℕ)
    (hact : ∀ s' < s, ¬ Solvable (mat j) (mat j *ᵥ line j)
      (clAt (mat j) (mat j *ᵥ line j) s' (b, .inl r))) :
    ∀ n : Fin (2 ^ (j + 1) - 1), n.val + 1 < 2 ^ (s + 1) →
      (b, .inl n) ∈ clAt (mat j) (mat j *ᵥ line j) s (b, .inl r) := by
  induction s with
  | zero =>
    intro n hn
    have : n = r := Fin.ext (by rw [hr]; simp at hn; omega)
    rw [this]
    exact self_mem_cluster _ _
  | succ s ih =>
    intro n hn
    by_cases h0 : n.val = 0
    · rw [show n = r from Fin.ext (h0.trans hr.symm)]
      exact self_mem_cluster _ _
    · have hlt : (n.val - 1) / 2 < 2 ^ (j + 1) - 1 := by have := n.isLt; omega
      set m : Fin (2 ^ (j + 1) - 1) := ⟨(n.val - 1) / 2, hlt⟩ with hm
      have hmem := ih (fun s' hs' => hact s' (hs'.trans (Nat.lt_succ_self s))) m (by
        have hn' := hn.trans_eq (pow_succ 2 (s + 1))
        simp only [hm]
        omega)
      have hact' : ¬ Solvable (mat j) (mat j *ᵥ line j)
          (clAt (mat j) (mat j *ᵥ line j) s (b, .inl m)) := by
        rw [clAt_eq hmem]; exact hact s (Nat.lt_succ_self s)
      have hreg : (b, .inl m) ∈ region (mat j) (mat j *ᵥ line j) s := by
        by_contra h
        exact hact' (solvable_of_notMem h)
      have h1 := checks_subset_of_not_solvable (f := (b, .inl m)) (mem_checks_iff.2 (Or.inl rfl))
        hreg hact'
      rw [← clAt_eq (clAt_mono (Nat.le_succ s) _ hmem)]
      exact h1 (mem_checks_iff.2 (Or.inr (by simp [up, h0, hm])))

/-- All clusters are solvable after `j` rounds. -/
theorem solvable_at (c : Node j) :
    Solvable (mat j) (mat j *ᵥ line j) (clAt (mat j) (mat j *ᵥ line j) j c) := by
  classical
  by_contra hact
  obtain ⟨⟨b, u⟩, hu, hcore⟩ := exists_core hact
  rw [← clAt_eq hu] at hact
  have h1 := hcore.1
  rw [syndrome_line] at h1
  obtain ⟨r, hur, hr⟩ : ∃ n : Fin (2 ^ (j + 1) - 1), u = .inl n ∧ n.val = 0 := by
    by_contra h
    exact h1 (ite_eq_right h)
  subst hur
  have htree : ∀ n, (b, .inl n) ∈ clAt (mat j) (mat j *ᵥ line j) j (b, .inl r) := fun n =>
    tree_mem hr j (fun s hs => hcore.2 s (hs.trans (Nat.lt_succ_self j))) n
      (by have := n.isLt; omega)
  have hU : ∀ b, (b, .inr (Fin.last j)) ∉ region (mat j) (mat j *ᵥ line j) j := fun b h => by
    simpa using lt_of_mem_region j b _ h
  refine hact ⟨fun f => if f.1 = b ∧ ∃ n, f.2 = .inl n then 1 else 0, fun f hf d hd => ?_,
    fun d hd => ?_⟩
  · obtain ⟨rfl, n, hn⟩ : f.1 = b ∧ ∃ n, f.2 = .inl n := by
      by_contra h
      exact hf (ite_eq_right h)
    obtain ⟨b, f⟩ := f
    simp only at hn
    subst hn
    rcases mem_checks_iff.1 hd with rfl | h
    · exact htree n
    · obtain ⟨b', n' | i⟩ := d
      · have hb : b' = b := by
          simp only [up_inl] at h
          split_ifs at h <;> simp only [Prod.mk.injEq] at h <;> exact h.1.symm
        rw [hb]
        exact htree n'
      · simp only [up_inr] at h
        split_ifs at h <;> simp at h
  · have hdb : d.1 = b := side_eq hU hd
    rw [mulVec_eq, syndrome_line]
    obtain ⟨b', n | i⟩ := d
    · simp only at hdb
      subst hdb
      by_cases h : n.val = 0
      · simp [up, h]
      · simp [up, h, F2.add_self]
    · have h2 : ∀ n, (up (b', Sum.inr i)).2 ≠ .inl n := by
        intro n
        simp only [up_inr]
        split_ifs <;> simp
      simp [h2]

/-- The region does not change after `j` rounds. -/
theorem region_eq {s : ℕ} (hs : j ≤ s) :
    region (mat j) (mat j *ᵥ line j) s = region (mat j) (mat j *ᵥ line j) j := by
  classical
  induction s, hs using Nat.le_induction with
  | base => rfl
  | succ s _ ih =>
    rw [region_succ, ih]
    refine (union_subset Subset.rfl fun c hc => ?_).antisymm subset_union_left
    obtain ⟨-, f, -, d, -, -, hact⟩ := mem_filter.1 hc
    exact absurd (solvable_at d) hact

/-- Every output of the decoder flips the two trees. -/
theorem residual {x : Node j → F2} (hx : IsOutput (mat j) (mat j *ᵥ line j) x) :
    line j + x = 1 := by
  have hker : mat j *ᵥ (line j + x) = 0 := by rw [mulVec_add, hx.2, F2.vec_add_self]
  -- the end of the line is not flipped
  have hend : x (true, .inr (Fin.last j)) = 0 := by
    by_contra hne
    obtain ⟨c, hc⟩ := hx.1 _ hne
    have h1 := hc (mem_checks_iff.2 (Or.inl rfl))
    have h2 := hc ((mem_checks_iff (c := (false, .inr (Fin.last j)))).2
      (Or.inr (by simp [up_inr])))
    have hj : j ≤ lastRound (Node j) := by
      have h3 : #(univ : Finset (Fin (j + 1))) ≤ Fintype.card (Node j) :=
        (card_le_card_of_injOn (fun i => ((true, .inr i) : Node j)) (fun _ _ => mem_univ _)
          (fun a _ b _ h => by simpa using h)).trans_eq card_univ
      rw [card_univ, Fintype.card_fin] at h3
      exact (Nat.le_succ j).trans h3
    rw [clAt, region_eq hj] at h1 h2
    have hU : (true, .inr (Fin.last j)) ∉ region (mat j) (mat j *ᵥ line j) j := fun h => by
      simpa using lt_of_mem_region j true _ h
    rw [cl, ← cluster_eq_of_mem h1] at h2
    simpa using eq_of_mem_cl hU h2
  funext c
  rw [kernel hker c (true, .inr (Fin.last j)), Pi.add_apply, hend, add_zero]
  rfl

theorem card_checks_le (f : Node j) : #(FlipDecoder.nbr (mat j) f) ≤ 3 := by
  classical
  obtain ⟨b, n | i⟩ := f
  · -- the node and its children
    let g : Fin 3 → ℕ := fun k => if k = 0 then n.val else 2 * n.val + k.val
    have h : FlipDecoder.nbr (mat j) (b, .inl n) ⊆ (univ : Finset (Fin 3)).biUnion fun k =>
        univ.filter fun c : Node j => ∃ m, c = (b, .inl m) ∧ m.val = g k := by
      intro c hc
      rcases mem_checks_iff.1 hc with rfl | h
      · exact mem_biUnion.2 ⟨0, mem_univ _, mem_filter.2 ⟨mem_univ _, n, rfl, rfl⟩⟩
      · obtain ⟨b', m | i⟩ := c
        · simp only [up_inl] at h
          split_ifs at h with h0
          · simp at h
          · simp only [Prod.mk.injEq, Sum.inl.injEq, Fin.ext_iff] at h
            obtain ⟨rfl, h⟩ := h
            rcases Nat.even_or_odd' m.val with ⟨k, hk | hk⟩
            · exact mem_biUnion.2 ⟨2, mem_univ _, mem_filter.2 ⟨mem_univ _, m, rfl, by
                simp only [g]; norm_num; omega⟩⟩
            · exact mem_biUnion.2 ⟨1, mem_univ _, mem_filter.2 ⟨mem_univ _, m, rfl, by
                simp only [g]; norm_num; omega⟩⟩
        · simp only [up_inr] at h
          split_ifs at h <;> simp at h
    refine (card_le_card h).trans (card_biUnion_le.trans ?_)
    calc _ ≤ ∑ _k : Fin 3, 1 := sum_le_sum fun k _ => card_le_one.2 fun c hc d hd => by
          obtain ⟨m, rfl, hm⟩ := (mem_filter.1 hc).2
          obtain ⟨m', rfl, hm'⟩ := (mem_filter.1 hd).2
          rw [Fin.ext (hm.trans hm'.symm)]
      _ = 3 := by simp
  · -- the node, the node before it, and the last node of the other half
    let before : Node j := if h : i.val = 0 then
      (b, .inl ⟨0, by have := Nat.one_lt_two_pow (n := j + 1) (by omega); omega⟩) else
      (b, .inr ⟨i.val - 1, by omega⟩)
    refine (card_le_card (t := {(b, .inr i), before, (!b, .inr i)}) fun c hc => ?_).trans
      card_le_three
    rw [mem_insert, mem_insert, mem_singleton]
    rcases mem_checks_iff.1 hc with rfl | h
    · exact Or.inl rfl
    · obtain ⟨b', m | i'⟩ := c
      · simp only [up_inl] at h
        split_ifs at h with h0
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine Or.inr (Or.inl ?_)
          simp [before, Fin.ext_iff, h0]
        · simp at h
      · simp only [up_inr] at h
        split_ifs at h with h0
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          refine Or.inr (Or.inl ?_)
          simp [before]
        · simp only [Prod.mk.injEq, Sum.inr.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact Or.inr (Or.inr (by simp))

/-- **Logarithmically many errors can defeat every cluster decoder.** For the matrix `mat j`:
every fault has at most three checks; every nonzero vector of the kernel has weight at least
`2 ^ (j + 2)`; and there is an error of weight `2 (j + 1)` such that the residual error is a nonzero
vector of the kernel for every choice of solutions inside the clusters. So no bound
`n (p / p₀) ^ (c d)` with constants that depend only on the degrees holds for all matrices. -/
theorem limit (j : ℕ) :
    (∀ f, #(FlipDecoder.nbr (mat j) f) ≤ 3) ∧
    (∀ y, mat j *ᵥ y = 0 → y ≠ 0 → 2 ^ (j + 2) ≤ #(univ.filter (y · ≠ 0))) ∧
    ∃ z : Node j → F2, #(univ.filter (z · ≠ 0)) = 2 * (j + 1) ∧
      (∃ x, IsOutput (mat j) (mat j *ᵥ z) x) ∧
      ∀ x, IsOutput (mat j) (mat j *ᵥ z) x → mat j *ᵥ (z + x) = 0 ∧ z + x ≠ 0 := by
  classical
  refine ⟨card_checks_le, fun y hy hne => ?_, line j, ?_, ?_, fun x hx => ⟨?_, ?_⟩⟩
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 hne
    have hall : univ.filter (y · ≠ 0) = univ :=
      filter_true_of_mem fun d _ => by rw [kernel hy d c]; exact hc
    rw [hall, card_univ, Fintype.card_prod, Fintype.card_bool, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin]
    have h1 := Nat.one_le_two_pow (n := j + 1)
    have h2 : 2 ^ (j + 2) = 2 * 2 ^ (j + 1) := by ring
    omega
  · have h : univ.filter (line j · ≠ 0) =
        (univ : Finset (Bool × Fin (j + 1))).image fun a => ((a.1, .inr a.2) : Node j) := by
      ext ⟨b, n | i⟩
      · have : line j (b, .inl n) = 0 := rfl
        simp [this]
      · have : line j (b, .inr i) = 1 := rfl
        simp [this]
    rw [h, card_image_of_injective _ fun a b h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h
      exact Prod.ext h.1 h.2]
    simp
  · refine exists_isOutput rfl
  · rw [mulVec_add, hx.2, F2.vec_add_self]
  · rw [residual hx]
    exact fun h => one_ne_zero (congrFun h (true, .inr 0))

end Limit

end ClusterGrowth
