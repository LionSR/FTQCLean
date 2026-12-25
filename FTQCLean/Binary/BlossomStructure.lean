/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.EdmondsMatching

/-!
# Nested blossoms: their matchings and their factor-criticality

A blossom (Definition 17.6) collapsed by Subroutine 17.2 of Algorithm 17.6 is an odd cycle
whose nodes may themselves be collapsed blossoms. This file records such a blossom as an odd
vertex set `B` together with its cycle `Cyc`: sub-nodes `C 0, …, C (n - 1)` (each a single
vertex or a smaller blossom) and edges `s(a i, b i)` joining `C i` to `C (i + 1 mod n)`. A
matching *fits* the blossom if, for some base index `j`, the cycle edges in the matching are
exactly those at odd distance from `j` along the cycle, and every other matched edge inside `B`
lies inside one sub-node.

## Main results

* `Blossom.exists_base`: if a matching fits every listed blossom, each node `X` (a vertex or a
  listed blossom) has a *base* `β ∈ X` such that the matched edges inside `X` cover exactly
  `X \ {β}`. In particular every blossom has odd size and contains `⌊|B| / 2⌋` matched edges
  (`Blossom.card_inside`), which is the fullness condition of the optimality certificate.
* `Blossom.ext_eq_base`, `Blossom.ext_unique`: a matched edge leaving a node meets it at its
  base, so a node is matched to the outside by at most one edge. This is why the collapsed
  matching `ℳ'` of Subroutine 17.2 is a matching.
* `Blossom.exists_cover`: **every node is factor-critical in the tight edges.** For each node
  `X` and each `s ∈ X` there is a matching of tight edges inside `X` covering exactly
  `X \ {s}` and fitting every blossom inside `X`. This is the matching that steps 5 and 6 of
  Subroutine 17.3 rebuild "around `B`", and it is what lifts an augmenting path of the
  collapsed graph to the original graph.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.2.2 (Definition 17.6, Subroutines 17.2 and 17.3).
-/

namespace Edmonds

namespace Blossom

open Finset

variable {V : Type*} [DecidableEq V]

/-! ### Cyclic indices -/

/-- The cyclic successor of `i` modulo `n`. -/
def nxt (n i : ℕ) : ℕ := (i + 1) % n

/-- The cyclic predecessor of `i` modulo `n`. -/
def prv (n i : ℕ) : ℕ := (i + n - 1) % n

/-- The distance from `j` forward to `i` along a cycle of length `n`. -/
def off (n j i : ℕ) : ℕ := (i + n - j) % n

theorem nxt_lt {n i : ℕ} (hn : 0 < n) : nxt n i < n := Nat.mod_lt _ hn

theorem prv_lt {n i : ℕ} (hn : 0 < n) : prv n i < n := Nat.mod_lt _ hn

theorem off_lt {n j i : ℕ} (hn : 0 < n) : off n j i < n := Nat.mod_lt _ hn

theorem nxt_eq {n i : ℕ} (hi : i < n) : nxt n i = if i + 1 < n then i + 1 else 0 := by
  unfold nxt
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show i + 1 = n by omega, Nat.mod_self]

theorem prv_eq {n i : ℕ} (hi : i < n) : prv n i = if i = 0 then n - 1 else i - 1 := by
  unfold prv
  split_ifs with h
  · subst h; rw [show 0 + n - 1 = n - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · rw [show i + n - 1 = (i - 1) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem off_eq {n j i : ℕ} (hi : i < n) (hj : j < n) :
    off n j i = if j ≤ i then i - j else i + n - j := by
  unfold off
  split_ifs with h
  · rw [show i + n - j = (i - j) + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem off_self {n j : ℕ} (hj : j < n) : off n j j = 0 := by
  rw [off_eq hj hj]; simp

theorem off_eq_zero {n j i : ℕ} (hi : i < n) (hj : j < n) : off n j i = 0 ↔ i = j := by
  rw [off_eq hi hj]; split_ifs <;> omega

theorem off_nxt {n j i : ℕ} (hi : i < n) (hj : j < n) :
    off n j (nxt n i) = if off n j i + 1 < n then off n j i + 1 else 0 := by
  have hn := nxt_lt (n := n) (i := i) (by omega)
  rw [off_eq hn hj, off_eq hi hj, nxt_eq hi]
  split_ifs <;> omega

theorem nxt_inj {n i i' : ℕ} (hi : i < n) (hi' : i' < n) (h : nxt n i = nxt n i') : i = i' := by
  rw [nxt_eq hi, nxt_eq hi'] at h
  split_ifs at h <;> omega

theorem nxt_prv {n i : ℕ} (hi : i < n) : nxt n (prv n i) = i := by
  have hp := prv_lt (n := n) (i := i) (by omega)
  rw [nxt_eq hp, prv_eq hi]
  split_ifs <;> omega

theorem prv_nxt {n i : ℕ} (hi : i < n) : prv n (nxt n i) = i := by
  rw [nxt_eq hi]
  split_ifs with h1
  · rw [prv_eq h1]; simp
  · rw [prv_eq (by omega)]; simp; omega

theorem nxt_ne_self {n i : ℕ} (hn : 2 ≤ n) (hi : i < n) : nxt n i ≠ i := by
  rw [nxt_eq hi]; split_ifs <;> omega

/-- With an odd cycle length, a cycle edge at odd distance from the base is followed by one at
even distance, without wrapping around. -/
theorem off_nxt_of_odd {n j i : ℕ} (hn : Odd n) (hi : i < n) (hj : j < n)
    (ho : Odd (off n j i)) : off n j (nxt n i) = off n j i + 1 := by
  rw [off_nxt hi hj]
  have := off_lt (n := n) (j := j) (i := i) (by omega)
  rcases hn with ⟨k, rfl⟩
  rcases ho with ⟨m, hm⟩
  split_ifs <;> omega

theorem off_prv {n j i : ℕ} (hi : i < n) (hj : j < n) (h0 : off n j i ≠ 0) :
    off n j (prv n i) = off n j i - 1 := by
  have hp := prv_lt (n := n) (i := i) (by omega)
  rw [off_eq hp hj, off_eq hi hj, prv_eq hi] at *
  split_ifs at * <;> omega

/-! ### Blossom cycles -/

/-- The odd cycle of a collapsed blossom: sub-nodes `C 0, …, C (n - 1)` and, for each `i`,
an edge `s(a i, b i)` with `a i ∈ C i` and `b i ∈ C (nxt n i)`. -/
structure Cyc (V : Type*) where
  /-- The length of the cycle. -/
  n : ℕ
  /-- The sub-nodes. -/
  C : ℕ → Finset V
  /-- The end of the `i`-th cycle edge in `C i`. -/
  a : ℕ → V
  /-- The end of the `i`-th cycle edge in `C (i + 1)`. -/
  b : ℕ → V

/-- The `i`-th cycle edge. -/
def Cyc.edge (c : Cyc V) (i : ℕ) : Sym2 V := s(c.a i, c.b i)

/-- A node: a single vertex or a listed blossom. -/
def IsNode (Ω : Finset (Finset V)) (X : Finset V) : Prop := X ∈ Ω ∨ ∃ v, X = {v}

/-- The listed sets `Ω` with cycles `cyc` are nested blossoms whose cycle edges are edges of
`E` satisfying `T` (in the algorithm: tight edges). -/
structure WF (E : Finset (Sym2 V)) (T : Sym2 V → Prop) (Ω : Finset (Finset V))
    (cyc : Finset V → Cyc V) : Prop where
  odd : ∀ B ∈ Ω, Odd (cyc B).n
  three : ∀ B ∈ Ω, 3 ≤ (cyc B).n
  node : ∀ B ∈ Ω, ∀ i < (cyc B).n, IsNode Ω ((cyc B).C i)
  a_mem : ∀ B ∈ Ω, ∀ i < (cyc B).n, (cyc B).a i ∈ (cyc B).C i
  b_mem : ∀ B ∈ Ω, ∀ i < (cyc B).n, (cyc B).b i ∈ (cyc B).C (nxt (cyc B).n i)
  edge_mem : ∀ B ∈ Ω, ∀ i < (cyc B).n, (cyc B).edge i ∈ E
  edge_T : ∀ B ∈ Ω, ∀ i < (cyc B).n, T ((cyc B).edge i)
  disj : ∀ B ∈ Ω, ∀ i < (cyc B).n, ∀ j < (cyc B).n, ∀ v, v ∈ (cyc B).C i →
    v ∈ (cyc B).C j → i = j
  union : ∀ B ∈ Ω, B = (range (cyc B).n).biUnion (cyc B).C
  nested : ∀ B ∈ Ω, ∀ B' ∈ Ω, B' ⊆ B → B' = B ∨ ∃ i < (cyc B).n, B' ⊆ (cyc B).C i

/-- The matching `M` fits the blossom `B` with cycle `c` and base index `j`: the cycle edges
in `M` are those at odd distance from `j`, and every other edge of `M` inside `B` lies inside
a sub-node. -/
def FitsAt (M : Finset (Sym2 V)) (B : Finset V) (c : Cyc V) (j : ℕ) : Prop :=
  j < c.n ∧ (∀ i < c.n, (c.edge i ∈ M ↔ Odd (off c.n j i))) ∧
    ∀ e ∈ M, e.toFinset ⊆ B → (∃ i < c.n, e.toFinset ⊆ c.C i) ∨ ∃ i < c.n, e = c.edge i

/-- The matching `M` fits the blossom `B` with cycle `c` for some base index. -/
def Fits (M : Finset (Sym2 V)) (B : Finset V) (c : Cyc V) : Prop := ∃ j, FitsAt M B c j

section WF

variable {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {Ω : Finset (Finset V)}
  {cyc : Finset V → Cyc V}

theorem WF.n_pos (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) : 0 < (cyc B).n := by
  have := h.three B hB; omega

theorem WF.C_subset (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : (cyc B).C i ⊆ B := fun v hv =>
  (Finset.ext_iff.mp (h.union B hB) v).mpr (mem_biUnion.mpr ⟨i, mem_range.mpr hi, hv⟩)

theorem WF.a_mem_B (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : (cyc B).a i ∈ B :=
  h.C_subset hB hi (h.a_mem B hB i hi)

theorem WF.b_mem_B (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : (cyc B).b i ∈ B :=
  h.C_subset hB (nxt_lt (h.n_pos hB)) (h.b_mem B hB i hi)

theorem WF.edge_subset (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : ((cyc B).edge i).toFinset ⊆ B := by
  intro v hv
  rw [Cyc.edge, Sym2.mem_toFinset, Sym2.mem_iff] at hv
  rcases hv with rfl | rfl
  · exact h.a_mem_B hB hi
  · exact h.b_mem_B hB hi

theorem WF.exists_idx (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {v : V} (hv : v ∈ B) :
    ∃ i < (cyc B).n, v ∈ (cyc B).C i := by
  rw [h.union B hB, mem_biUnion] at hv
  obtain ⟨i, hi, hv⟩ := hv
  exact ⟨i, mem_range.mp hi, hv⟩

theorem WF.a_ne_b (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : (cyc B).a i ≠ (cyc B).b i := by
  intro hab
  have := h.disj B hB i hi _ (nxt_lt (h.n_pos hB)) _ (h.a_mem B hB i hi)
    (hab ▸ h.b_mem B hB i hi)
  exact nxt_ne_self (by have := h.three B hB; omega) hi this.symm

/-- A cycle edge is not inside any sub-node. -/
theorem WF.edge_not_sub (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i k : ℕ}
    (hi : i < (cyc B).n) (hk : k < (cyc B).n) : ¬ ((cyc B).edge i).toFinset ⊆ (cyc B).C k := by
  intro hs
  have ha : (cyc B).a i ∈ (cyc B).C k :=
    hs (by rw [Cyc.edge, Sym2.mem_toFinset]; exact Sym2.mem_mk_left _ _)
  have hb : (cyc B).b i ∈ (cyc B).C k :=
    hs (by rw [Cyc.edge, Sym2.mem_toFinset]; exact Sym2.mem_mk_right _ _)
  have h1 := h.disj B hB i hi k hk _ (h.a_mem B hB i hi) ha
  have h2 := h.disj B hB _ (nxt_lt (h.n_pos hB)) k hk _ (h.b_mem B hB i hi) hb
  exact nxt_ne_self (by have := h.three B hB; omega) hi (h2.trans h1.symm)

/-- Distinct cycle indices give distinct cycle edges. -/
theorem WF.edge_inj (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i k : ℕ}
    (hi : i < (cyc B).n) (hk : k < (cyc B).n) (he : (cyc B).edge i = (cyc B).edge k) :
    i = k := by
  have hn := h.n_pos hB
  have h3 := h.three B hB
  unfold Cyc.edge at he
  rcases Sym2.eq_iff.mp he with ⟨ha, -⟩ | ⟨ha, hb⟩
  · exact h.disj B hB i hi k hk _ (h.a_mem B hB i hi) (ha ▸ h.a_mem B hB k hk)
  · have h1 := h.disj B hB i hi _ (nxt_lt hn) _ (h.a_mem B hB i hi) (ha ▸ h.b_mem B hB k hk)
    have h2 := h.disj B hB _ (nxt_lt hn) k hk _ (h.b_mem B hB i hi) (hb ▸ h.a_mem B hB k hk)
    -- `i = k + 1` and `k = i + 1` modulo `n ≥ 3`: impossible
    rw [nxt_eq hk] at h1
    rw [nxt_eq hi] at h2
    split_ifs at h1 h2 <;> omega

theorem WF.C_nonempty (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : ((cyc B).C i).Nonempty := ⟨_, h.a_mem B hB i hi⟩

/-- A sub-node of a blossom is strictly smaller than the blossom. -/
theorem WF.card_C_lt (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω) {i : ℕ}
    (hi : i < (cyc B).n) : ((cyc B).C i).card < B.card := by
  have hn := h.n_pos hB
  refine card_lt_card ⟨h.C_subset hB hi, fun hs => ?_⟩
  have hb := hs (h.b_mem_B hB hi)
  have := h.disj B hB _ (nxt_lt hn) i hi _ (h.b_mem B hB i hi) hb
  exact nxt_ne_self (by have := h.three B hB; omega) hi this

/-- A node is nonempty. -/
theorem WF.node_nonempty (h : WF E T Ω cyc) {X : Finset V} (hX : IsNode Ω X) : X.Nonempty := by
  rcases hX with hX | ⟨v, rfl⟩
  · exact ⟨_, h.a_mem_B hX (h.n_pos hX)⟩
  · exact singleton_nonempty v

end WF

/-- Whether `M` fits `B` depends only on the edges of `M` inside `B`. -/
theorem fitsAt_congr {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {Ω : Finset (Finset V)}
    {cyc : Finset V → Cyc V} (h : WF E T Ω cyc) {B : Finset V} (hB : B ∈ Ω)
    {M M' : Finset (Sym2 V)} (hMM : ∀ e, e.toFinset ⊆ B → (e ∈ M ↔ e ∈ M')) {j : ℕ}
    (hf : FitsAt M B (cyc B) j) : FitsAt M' B (cyc B) j := by
  obtain ⟨hj, halt, hch⟩ := hf
  refine ⟨hj, fun i hi => ?_, fun e he heB => hch e ((hMM e heB).mpr he) heB⟩
  rw [← hMM _ (h.edge_subset hB hi)]
  exact halt i hi

/-! ### Bases and fullness -/

section Base

variable {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {Ω : Finset (Finset V)}
  {cyc : Finset V → Cyc V} {M : Finset (Sym2 V)}

theorem mem_cover_inside {B : Finset V} {v : V} :
    v ∈ cover (inside M B) ↔ ∃ e ∈ M, e.toFinset ⊆ B ∧ v ∈ e := by
  simp [mem_cover, inside, and_assoc]

/-- The base of a fitting blossom at base index `j` lies in `C j`, assuming every sub-node
already has a base. -/
theorem exists_base_step (h : WF E T Ω cyc) (hM : IsMatching E M) {B : Finset V} (hB : B ∈ Ω)
    {j : ℕ} (hfit : FitsAt M B (cyc B) j)
    (ih : ∀ i < (cyc B).n, ∃ β ∈ (cyc B).C i, cover (inside M ((cyc B).C i)) =
      ((cyc B).C i).erase β) :
    ∃ β ∈ (cyc B).C j, cover (inside M B) = B.erase β := by
  obtain ⟨hj, halt, hch⟩ := hfit
  have hn := h.n_pos hB
  have hodd := h.odd B hB
  choose β hβ hcov using ih
  -- the base of a sub-node is covered by a matched cycle edge unless the sub-node is `C j`
  have hbase : ∀ i (hi : i < (cyc B).n), (cyc B).edge i ∈ M → (cyc B).a i = β i hi ∧
      (cyc B).b i = β (nxt (cyc B).n i) (nxt_lt hn) := by
    intro i hi he
    constructor
    · by_contra hne
      have : (cyc B).a i ∈ cover (inside M ((cyc B).C i)) := by
        rw [hcov i hi]; exact mem_erase.mpr ⟨hne, h.a_mem B hB i hi⟩
      obtain ⟨f, hf, hfC, hvf⟩ := mem_cover_inside.mp this
      have := hM.disjoint _ he f hf _ (Sym2.mem_mk_left _ _) hvf
      exact h.edge_not_sub hB hi hi (this ▸ hfC)
    · by_contra hne
      have : (cyc B).b i ∈ cover (inside M ((cyc B).C (nxt (cyc B).n i))) := by
        rw [hcov _ (nxt_lt hn)]; exact mem_erase.mpr ⟨hne, h.b_mem B hB i hi⟩
      obtain ⟨f, hf, hfC, hvf⟩ := mem_cover_inside.mp this
      have := hM.disjoint _ he f hf _ (Sym2.mem_mk_right _ _) hvf
      exact h.edge_not_sub hB hi (nxt_lt hn) (this ▸ hfC)
  refine ⟨β j hj, hβ j hj, ?_⟩
  ext v
  rw [mem_cover_inside, mem_erase]
  constructor
  · rintro ⟨e, he, heB, hve⟩
    refine ⟨fun hvβ => ?_, heB (Sym2.mem_toFinset.mpr hve)⟩
    subst hvβ
    rcases hch e he heB with ⟨i, hi, heC⟩ | ⟨i, hi, rfl⟩
    · have hvi := heC (Sym2.mem_toFinset.mpr hve)
      have := h.disj B hB i hi j hj _ hvi (hβ j hj)
      subst this
      have : β i hi ∈ cover (inside M ((cyc B).C i)) := mem_cover_inside.mpr ⟨_, he, heC, hve⟩
      rw [hcov i hi] at this
      exact (notMem_erase _ _) this
    · obtain ⟨ha, hb⟩ := hbase i hi he
      have ho := (halt i hi).mp he
      rcases Sym2.mem_iff.mp hve with hv | hv
      · have haC : (cyc B).a i ∈ (cyc B).C i := by rw [ha]; exact hβ i hi
        have hjC : (cyc B).a i ∈ (cyc B).C j := by rw [← hv]; exact hβ j hj
        have := h.disj B hB i hi j hj _ haC hjC
        subst this
        rw [off_self hj] at ho; exact Nat.not_odd_zero ho
      · have hbC : (cyc B).b i ∈ (cyc B).C (nxt (cyc B).n i) := by rw [hb]; exact hβ _ _
        have hjC : (cyc B).b i ∈ (cyc B).C j := by rw [← hv]; exact hβ j hj
        have := h.disj B hB _ (nxt_lt hn) j hj _ hbC hjC
        have h2 := off_nxt_of_odd hodd hi hj ho
        rw [this, off_self hj] at h2; omega
  · rintro ⟨hvβ, hvB⟩
    obtain ⟨i, hi, hvi⟩ := h.exists_idx hB hvB
    by_cases hv : v = β i hi
    · subst hv
      have hij : i ≠ j := fun hij => by subst hij; exact hvβ rfl
      have h0 : off (cyc B).n j i ≠ 0 := fun h0 => hij ((off_eq_zero hi hj).mp h0)
      rcases Nat.even_or_odd (off (cyc B).n j i) with hev | hodd'
      · -- covered by the previous cycle edge
        have hp := prv_lt (n := (cyc B).n) (i := i) hn
        have hpo : Odd (off (cyc B).n j (prv (cyc B).n i)) := by
          rw [off_prv hi hj h0]
          rcases hev with ⟨m, hm⟩
          exact ⟨m - 1, by omega⟩
        have hpe := (halt _ hp).mpr hpo
        have hb := (hbase _ hp hpe).2
        refine ⟨_, hpe, h.edge_subset hB hp, ?_⟩
        rw [Cyc.edge]
        have : β (nxt (cyc B).n (prv (cyc B).n i)) (nxt_lt hn) = β i hi := by
          congr 1; exact nxt_prv hi
        rw [this] at hb
        exact hb ▸ Sym2.mem_mk_right _ _
      · have he := (halt i hi).mpr hodd'
        refine ⟨_, he, h.edge_subset hB hi, ?_⟩
        rw [Cyc.edge, (hbase i hi he).1]
        exact Sym2.mem_mk_left _ _
    · have : v ∈ cover (inside M ((cyc B).C i)) := by rw [hcov i hi]; exact mem_erase.mpr ⟨hv, hvi⟩
      obtain ⟨e, he, heC, hve⟩ := mem_cover_inside.mp this
      exact ⟨e, he, heC.trans (h.C_subset hB hi), hve⟩

/-- **Every node has a base.** If `M` fits every listed blossom, every node `X` contains a
vertex `β` such that the edges of `M` inside `X` cover exactly `X \ {β}`; for a blossom fitting
at base index `j`, the base lies in the sub-node `C j`. -/
theorem exists_base (hE : Loopless E) (h : WF E T Ω cyc) (hM : IsMatching E M)
    (hfit : ∀ B ∈ Ω, Fits M B (cyc B)) :
    ∀ X, IsNode Ω X → ∃ β ∈ X, cover (inside M X) = X.erase β := by
  intro X
  induction hX : X.card using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    rintro (hX' | ⟨v, rfl⟩)
    · obtain ⟨j, hj⟩ := hfit X hX'
      obtain ⟨β, hβ, hcov⟩ := exists_base_step h hM hX' hj fun i hi =>
        ih _ (hX ▸ h.card_C_lt hX' hi) _ rfl (h.node X hX' i hi)
      exact ⟨β, h.C_subset hX' hj.1 hβ, hcov⟩
    · refine ⟨v, mem_singleton_self v, ?_⟩
      rw [erase_singleton]
      ext u
      simp only [mem_cover_inside, notMem_empty, iff_false]
      rintro ⟨e, he, heX, hue⟩
      have hd := hE e (hM.subset he)
      have : e.toFinset.card ≤ 1 := card_le_one.mpr fun a ha b hb => by
        rw [mem_singleton.mp (heX ha), mem_singleton.mp (heX hb)]
      rw [Sym2.card_toFinset_of_not_isDiag e hd] at this
      omega

/-- A matched edge leaving a node meets it at the base. -/
theorem ext_eq_base (hM : IsMatching E M) {X : Finset V} {β : V}
    (hβ : cover (inside M X) = X.erase β) {e : Sym2 V} (he : e ∈ M) {u : V} (hue : u ∈ e)
    (huX : u ∈ X) (hout : ¬ e.toFinset ⊆ X) : u = β := by
  by_contra hu
  have : u ∈ cover (inside M X) := by rw [hβ]; exact mem_erase.mpr ⟨hu, huX⟩
  obtain ⟨f, hf, hfX, huf⟩ := mem_cover_inside.mp this
  exact hout (hM.disjoint e he f hf u hue huf ▸ hfX)

/-- A node is matched to the outside by at most one edge. -/
theorem ext_unique (hM : IsMatching E M) {X : Finset V} {β : V}
    (hβ : cover (inside M X) = X.erase β) {e f : Sym2 V} (he : e ∈ M) (hf : f ∈ M) {u u' : V}
    (hue : u ∈ e) (huX : u ∈ X) (heX : ¬ e.toFinset ⊆ X) (hu'f : u' ∈ f) (hu'X : u' ∈ X)
    (hfX : ¬ f.toFinset ⊆ X) : e = f := by
  have h1 := ext_eq_base hM hβ he hue huX heX
  have h2 := ext_eq_base hM hβ hf hu'f hu'X hfX
  subst h1; subst h2
  exact hM.disjoint e he f hf _ hue hu'f

/-- **Fullness.** A node with a base contains `⌊|X| / 2⌋` matched edges, and has odd size. -/
theorem card_inside (hE : Loopless E) (hM : IsMatching E M) {X : Finset V} {β : V}
    (hβX : β ∈ X) (hβ : cover (inside M X) = X.erase β) :
    2 * (inside M X).card + 1 = X.card := by
  have := card_cover hE (hM.mono (filter_subset _ _) : IsMatching E (inside M X))
  rw [hβ, card_erase_of_mem hβX] at this
  have := card_pos.mpr ⟨β, hβX⟩
  omega

end Base

/-! ### Factor-criticality -/

section Cover

variable {E : Finset (Sym2 V)} {T : Sym2 V → Prop} {Ω : Finset (Finset V)}
  {cyc : Finset V → Cyc V}

/-- The properties of the matching rebuilt inside a node `X` around the vertex `s`: tight edges
of `E` inside `X`, covering `X \ {s}`, fitting every blossom inside `X`. -/
structure Covers (E : Finset (Sym2 V)) (T : Sym2 V → Prop) (Ω : Finset (Finset V))
    (cyc : Finset V → Cyc V) (X : Finset V) (s : V) (N : Finset (Sym2 V)) : Prop where
  matching : IsMatching E N
  tight : ∀ e ∈ N, T e
  inside : ∀ e ∈ N, e.toFinset ⊆ X
  cover : cover N = X.erase s
  fits : ∀ B ∈ Ω, B ⊆ X → Fits N B (cyc B)

theorem sym2_nonempty (e : Sym2 V) : e.toFinset.Nonempty :=
  ⟨e.out.1, Sym2.mem_toFinset.mpr (Sym2.out_fst_mem e)⟩

/-- The vertex of the sub-node `C i` that the cover of a blossom around `s ∈ C j` leaves to the
cycle edges: `s` itself in `C j`, the end of the matched cycle edge leaving `C i` at odd
distance from `j`, and the end of the edge entering it otherwise. -/
def coverVertex (c : Cyc V) (j : ℕ) (s : V) (i : ℕ) : V :=
  if i = j then s else if Odd (off c.n j i) then c.a i else c.b (prv c.n i)

/-- The matching of the cover construction of a blossom: the covers `N i` of its sub-nodes and
the cycle edges at odd distance from the sub-node `j`. -/
def coverOf (c : Cyc V) (j : ℕ) (N : ℕ → Finset (Sym2 V)) : Finset (Sym2 V) :=
  (range c.n).biUnion N ∪ ((range c.n).filter fun i => Odd (off c.n j i)).image c.edge

/-- **Factor-criticality of blossoms (one step), with the construction.** If `s ∈ C j` and each
sub-node `C i` is covered by `N i` around `coverVertex (cyc X) j s i`, then `coverOf (cyc X) j N`
covers the blossom around `s`: go around the odd cycle from `C j`, alternately using and skipping
cycle edges. -/
theorem covers_step (h : WF E T Ω cyc) {X : Finset V} (hX : X ∈ Ω) {s : V} {j : ℕ}
    (hj : j < (cyc X).n) (hsj : s ∈ (cyc X).C j) (N : ℕ → Finset (Sym2 V))
    (hN : ∀ i (_ : i < (cyc X).n),
      Covers E T Ω cyc ((cyc X).C i) (coverVertex (cyc X) j s i) (N i)) :
    Covers E T Ω cyc X s (coverOf (cyc X) j N) := by
  have hn := h.n_pos hX
  have hodd := h.odd X hX
  set t : ℕ → V := coverVertex (cyc X) j s with ht_def
  let P := (range (cyc X).n).filter fun i => Odd (off (cyc X).n j i)
  have hP : ∀ {i}, i ∈ P ↔ i < (cyc X).n ∧ Odd (off (cyc X).n j i) := by
    intro i; simp [P]
  unfold coverOf
  have memN : ∀ {e}, e ∈ (range (cyc X).n).biUnion N ∪ P.image (cyc X).edge ↔
      (∃ i, ∃ _ : i < (cyc X).n, e ∈ N i) ∨ ∃ i ∈ P, e = (cyc X).edge i := by
    intro e
    simp only [mem_union, mem_biUnion, mem_range, mem_image]
    constructor
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr ⟨i, hi, rfl⟩
    · rintro (⟨i, hi, he⟩ | ⟨i, hi, rfl⟩)
      · exact Or.inl ⟨i, hi, he⟩
      · exact Or.inr ⟨i, hi, rfl⟩
  -- the inside of `C i` meets no other part
  have idx : ∀ {i k} (hi : i < (cyc X).n) (hk : k < (cyc X).n) {v}, v ∈ (cyc X).C i →
      v ∈ (cyc X).C k → i = k := fun hi hk _ h1 h2 => h.disj X hX _ hi _ hk _ h1 h2
  have cov_i : ∀ i (hi : i < (cyc X).n) {v}, v ∈ cover (N i) ↔ v ∈ (cyc X).C i ∧ v ≠ t i := by
    intro i hi v
    rw [(hN i hi).cover, mem_erase, and_comm]
  have inN : ∀ i (hi : i < (cyc X).n) {e v}, e ∈ N i → v ∈ e → v ∈ (cyc X).C i ∧ v ≠ t i :=
    fun i hi e v he hv => (cov_i i hi).mp (mem_cover.mpr ⟨e, he, hv⟩)
  have Pne : ∀ {p}, p ∈ P → p ≠ j := by
    intro p hp hpj
    have := (hP.mp hp).2
    rw [hpj, off_self hj] at this
    exact Nat.not_odd_zero this
  have tP : ∀ {p} (hp : p ∈ P), t p = (cyc X).a p := by
    intro p hp
    simp [t, coverVertex, Pne hp, (hP.mp hp).2]
  have tPn : ∀ {p} (hp : p ∈ P), t (nxt (cyc X).n p) = (cyc X).b p ∧
      nxt (cyc X).n p ≠ j ∧ ¬ Odd (off (cyc X).n j (nxt (cyc X).n p)) := by
    intro p hp
    obtain ⟨hp, ho⟩ := hP.mp hp
    have hoff := off_nxt_of_odd hodd hp hj ho
    have hne : nxt (cyc X).n p ≠ j := fun he => by
      rw [he, off_self hj] at hoff; omega
    have hev : ¬ Odd (off (cyc X).n j (nxt (cyc X).n p)) := by
      rw [hoff, Nat.not_odd_iff_even]; exact ho.add_one
    refine ⟨?_, hne, hev⟩
    simp [t, coverVertex, hne, hev, prv_nxt hp]
  have edge_mem : ∀ {p} (hp : p < (cyc X).n) {v}, v ∈ (cyc X).edge p →
      (v ∈ (cyc X).C p ∧ v = (cyc X).a p) ∨
        (v ∈ (cyc X).C (nxt (cyc X).n p) ∧ v = (cyc X).b p) := by
    intro p hp v hv
    rcases Sym2.mem_iff.mp hv with rfl | rfl
    · exact Or.inl ⟨h.a_mem X hX p hp, rfl⟩
    · exact Or.inr ⟨h.b_mem X hX p hp, rfl⟩
  constructor
  · -- a matching
    refine ⟨fun e he => ?_, fun e he f hf v hve hvf => ?_⟩
    · rcases memN.mp he with ⟨i, hi, he⟩ | ⟨i, hi, rfl⟩
      · exact (hN i hi).matching.subset he
      · exact h.edge_mem X hX i (hP.mp hi).1
    have key : ∀ i (hi : i < (cyc X).n) p, p ∈ P → ∀ e', e' ∈ N i → v ∈ e' →
        v ∈ (cyc X).edge p → False := by
      intro i hi p hp e he hve hvp
      obtain ⟨hvC, hvt⟩ := inN i hi he hve
      rcases edge_mem (hP.mp hp).1 hvp with ⟨hC, rfl⟩ | ⟨hC, rfl⟩
      · have := idx hi (hP.mp hp).1 hvC hC
        subst this
        exact hvt (tP hp).symm
      · have := idx hi (nxt_lt hn) hvC hC
        subst this
        exact hvt (tPn hp).1.symm
    rcases memN.mp he with ⟨i, hi, he'⟩ | ⟨p, hp, rfl⟩ <;>
      rcases memN.mp hf with ⟨k, hk, hf'⟩ | ⟨p', hp', rfl⟩
    · have := idx hi hk (inN i hi he' hve).1 (inN k hk hf' hvf).1
      subst this
      exact (hN i hi).matching.disjoint e he' f hf' v hve hvf
    · exact (key i hi p' hp' _ he' hve hvf).elim
    · exact (key k hk p hp _ hf' hvf hve).elim
    · obtain ⟨hp1, ho⟩ := hP.mp hp
      obtain ⟨hp1', ho'⟩ := hP.mp hp'
      have step : ∀ q q', q ∈ P → q' ∈ P → q = nxt (cyc X).n q' → False := by
        intro q q' hq hq' hqq
        have := (tPn hq').2.2
        rw [← hqq] at this
        exact this (hP.mp hq).2
      rcases edge_mem hp1 hve with ⟨h1, -⟩ | ⟨h1, -⟩ <;>
        rcases edge_mem hp1' hvf with ⟨h2, -⟩ | ⟨h2, -⟩
      · rw [idx hp1 hp1' h1 h2]
      · exact (step p p' hp hp' (idx hp1 (nxt_lt hn) h1 h2)).elim
      · exact (step p' p hp' hp (idx hp1' (nxt_lt hn) h2 h1)).elim
      · rw [nxt_inj hp1 hp1' (idx (nxt_lt hn) (nxt_lt hn) h1 h2)]
  · intro e he
    rcases memN.mp he with ⟨i, hi, he⟩ | ⟨i, hi, rfl⟩
    · exact (hN i hi).tight e he
    · exact h.edge_T X hX i (hP.mp hi).1
  · intro e he
    rcases memN.mp he with ⟨i, hi, he⟩ | ⟨i, hi, rfl⟩
    · exact ((hN i hi).inside e he).trans (h.C_subset hX hi)
    · exact h.edge_subset hX (hP.mp hi).1
  · ext v
    rw [mem_cover, mem_erase]
    constructor
    · rintro ⟨e, he, hve⟩
      rcases memN.mp he with ⟨i, hi, he⟩ | ⟨p, hp, rfl⟩
      · obtain ⟨hvC, hvt⟩ := inN i hi he hve
        refine ⟨fun hvs => hvt ?_, h.C_subset hX hi hvC⟩
        subst hvs
        have := idx hi hj hvC hsj
        subst this
        simp [t, coverVertex]
      · refine ⟨fun hvs => ?_, h.edge_subset hX (hP.mp hp).1 (Sym2.mem_toFinset.mpr hve)⟩
        subst hvs
        rcases edge_mem (hP.mp hp).1 hve with ⟨hC, -⟩ | ⟨hC, -⟩
        · exact Pne hp (idx (hP.mp hp).1 hj hC hsj)
        · exact (tPn hp).2.1 (idx (nxt_lt hn) hj hC hsj)
    · rintro ⟨hvs, hvX⟩
      obtain ⟨i, hi, hvi⟩ := h.exists_idx hX hvX
      by_cases hvt : v = t i
      · have hij : i ≠ j := fun hij => by subst hij; exact hvs (by simpa [t, coverVertex] using hvt)
        by_cases ho : Odd (off (cyc X).n j i)
        · refine ⟨(cyc X).edge i, memN.mpr (Or.inr ⟨i, hP.mpr ⟨hi, ho⟩, rfl⟩), ?_⟩
          rw [hvt]; simp [t, coverVertex, hij, ho, Cyc.edge]
        · have h0 : off (cyc X).n j i ≠ 0 := fun h0 => hij ((off_eq_zero hi hj).mp h0)
          have hpo : Odd (off (cyc X).n j (prv (cyc X).n i)) := by
            rw [off_prv hi hj h0]
            rcases Nat.not_odd_iff_even.mp ho with ⟨m, hm⟩
            exact ⟨m - 1, by omega⟩
          refine ⟨(cyc X).edge (prv (cyc X).n i),
            memN.mpr (Or.inr ⟨_, hP.mpr ⟨prv_lt hn, hpo⟩, rfl⟩), ?_⟩
          rw [hvt]; simp [t, coverVertex, hij, ho, Cyc.edge]
      · obtain ⟨e, he, hve⟩ := mem_cover.mp ((cov_i i hi).mpr ⟨hvi, hvt⟩)
        exact ⟨e, memN.mpr (Or.inl ⟨i, hi, he⟩), hve⟩
  · intro B hB hBX
    rcases h.nested X hX B hB hBX with rfl | ⟨i, hi, hBi⟩
    · refine ⟨j, hj, fun i hi => ⟨fun he => ?_, fun ho => memN.mpr (Or.inr ⟨i, hP.mpr ⟨hi, ho⟩,
        rfl⟩)⟩, fun e he _ => ?_⟩
      · rcases memN.mp he with ⟨k, hk, he⟩ | ⟨p, hp, hpe⟩
        · exact (h.edge_not_sub hB hi hk ((hN k hk).inside _ he)).elim
        · rw [h.edge_inj hB hi (hP.mp hp).1 hpe]; exact (hP.mp hp).2
      · rcases memN.mp he with ⟨k, hk, he⟩ | ⟨p, hp, rfl⟩
        · exact Or.inl ⟨k, hk, (hN k hk).inside _ he⟩
        · exact Or.inr ⟨p, (hP.mp hp).1, rfl⟩
    · obtain ⟨jB, hjB⟩ := (hN i hi).fits B hB hBi
      refine ⟨jB, fitsAt_congr h hB (fun e heB => ?_) hjB⟩
      constructor
      · exact fun he => memN.mpr (Or.inl ⟨i, hi, he⟩)
      · intro he
        rcases memN.mp he with ⟨k, hk, he⟩ | ⟨p, hp, rfl⟩
        · obtain ⟨v, hv⟩ := sym2_nonempty e
          have := idx hk hi ((hN k hk).inside _ he hv) (hBi (heB hv))
          subst this
          exact he
        · exact (h.edge_not_sub hX (hP.mp hp).1 hi (heB.trans hBi)).elim

/-- **Factor-criticality of blossoms (one step).** If every sub-node of a blossom can be
covered around any of its vertices, so can the blossom: go around the odd cycle from the sub-node
containing `s`, alternately using and skipping cycle edges. -/
theorem exists_cover_step (h : WF E T Ω cyc) {X : Finset V} (hX : X ∈ Ω) {s : V} (hs : s ∈ X)
    (ih : ∀ i < (cyc X).n, ∀ t ∈ (cyc X).C i, ∃ N, Covers E T Ω cyc ((cyc X).C i) t N) :
    ∃ N, Covers E T Ω cyc X s N := by
  classical
  obtain ⟨j, hj, hsj⟩ := h.exists_idx hX hs
  have hn := h.n_pos hX
  have ht : ∀ i < (cyc X).n, coverVertex (cyc X) j s i ∈ (cyc X).C i := by
    intro i hi
    simp only [coverVertex]
    split_ifs with h1 h2
    · exact h1 ▸ hsj
    · exact h.a_mem X hX i hi
    · have := h.b_mem X hX _ (prv_lt (i := i) hn)
      rwa [nxt_prv hi] at this
  have := fun i (hi : i < (cyc X).n) => ih i hi _ (ht i hi)
  choose N hN using this
  exact ⟨_, covers_step h hX hj hsj (fun i => if hi : i < (cyc X).n then N i hi else ∅)
    fun i hi => by simpa [hi] using hN i hi⟩

/-- **Every node is factor-critical in the tight edges.** For every node `X` and every
`s ∈ X` there is a matching of tight edges inside `X` that covers exactly `X \ {s}` and fits
every blossom inside `X`. -/
theorem exists_cover (h : WF E T Ω cyc) :
    ∀ X, IsNode Ω X → ∀ s ∈ X, ∃ N, Covers E T Ω cyc X s N := by
  intro X
  induction hX : X.card using Nat.strong_induction_on generalizing X with
  | _ m ih =>
    rintro (hX' | ⟨v, rfl⟩) s hs
    · exact exists_cover_step h hX' hs fun i hi t ht =>
        ih _ (hX ▸ h.card_C_lt hX' hi) _ rfl (h.node X hX' i hi) t ht
    · rw [mem_singleton] at hs
      subst hs
      refine ⟨∅, ⟨empty_subset _, by simp⟩, by simp, by simp, by simp [cover], ?_⟩
      intro B hB hBX
      have h1 := h.card_C_lt hB (h.n_pos hB)
      have h2 := card_le_card hBX
      have h3 := card_pos.mpr (h.C_nonempty hB (h.n_pos hB))
      rw [card_singleton] at h2
      omega

end Cover

end Blossom

end Edmonds
