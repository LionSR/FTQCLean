/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillVerifiedBell

/-!
# Knill's `C4/C6` scheme: the layout of the recursion and its threshold

`FTQCLean.FT.KnillFlaggedDecoding` reduces the failure of Knill's flagged decoding of a level-`n`
block to witness sets of **marks** (flagged or damaged nodes of the block tree), under the
hypothesis `hV` of `KnillConcat.prob_decF_ne_le` that the marks of a witness set have pairwise
disjoint witnesses in the fault path, and it solves the recursion `KnillConcat.kb` of the rates.
This file supplies the layout that discharges `hV` (Knill, Nature 434, 39 (2005); Gottesman,
Section 16.1, titled only; book lines L8921, L13867, L15313), jointly across sub-blocks and
levels, and closes the recursion: the rates of the marks are themselves failure rates of
lower-level gadgets laid out in the same way, down to the physical locations.

## Regions

* `KnillConcat.NodeLe`, `KnillConcat.Sep`: the ancestor order of the block tree, and separated
  nodes (neither is an ancestor of the other).
* `KnillConcat.witF_sep` (**witness sets are antichains**): two distinct marks of a witness set
  of `KnillConcat.witF` sit at separated nodes.
* `KnillConcat.hV_of_regions`, `KnillConcat.prob_decF_ne_le_regions` (**the layout discharges
  `hV`**): if every node `β` has a region `reg β` of locations, separated nodes having disjoint
  regions, and every mark that holds is explained by a member of its family inside the region of
  its node, the hypothesis `hV` holds and the level reduction applies.

## The recursive layout

`KnillConcat.RecLayout Loc Gd` is a recursive simulation: `Gd m` are the level-`m` **gadgets**,
each ending with the flagged decoding of a level-`m` block (its flags `E`, its damaged nodes `D`,
its frame `u`, covered as in `KnillConcat.Cov`). Every node `β` of the block of a gadget `g` has a
region `reg g β`, physical locations `phys g β` (for a qubit), the **local gadgets** `loc g β` of
level `nlev β` acting on it, and the **Bell pairs** `bell g β`: pairs of sets of gadgets of level
`nlev β - 1` whose failures together damage the Bell pair of `β` as a whole (two failed gadgets
of a verified preparation, `FTQCLean.FT.KnillVerifiedBell`).

* `KnillConcat.RecLayout.fam`: the **failure families** of the gadgets, by recursion on the
  level: witness sets of `KnillConcat.witF`, each mark replaced by a physical location, a failure
  family of a local gadget, or the union of disjoint failure families of the two halves of a Bell
  pair; the explanations of distinct marks are disjoint.
* `KnillConcat.RecLayout.wt_fam_le` (**the recursion is closed**): with at most `c` local gadgets
  per node, at most `d` Bell pairs per node, halves of at most `1 + c` gadgets (one physical
  location set of rate `r` at level `0`), the failure families of every level-`m` gadget weigh at
  most `KnillConcat.kb c d r m`.
* `KnillConcat.RecLayout.CountsG`, `KnillConcat.RecLayout.wt_fam_leG`,
  `KnillConcat.RecLayout.prob_fail_leDG`: the same with halves of at most `hs k` gadgets and
  local gadgets and Bell pairs counted only above the qubits, with the recursion
  `KnillConcat.kbG`; `KnillConcat.RecLayout.Counts.toCountsG` gives the case `hs = hsz c`.
* `KnillConcat.RecLayout.fail_sound` (**soundness**): if every mark that holds is caused by a
  physical fault, a failed local gadget or a Bell pair with both halves failed, inside the
  regions, then every failed decoding contains a member of its failure family.
* `KnillConcat.RecLayout.prob_fail_le`, `KnillConcat.RecLayout.prob_fail_odd_le` (**the threshold
  of the recursive scheme**): under local stochastic noise the decoding of a level-`n` gadget
  fails with probability at most `(kb c d r n).1`, at level `2 k + 1` at most
  `(κ (4 + d) r) ^ (2 ^ k) / κ` (`KnillConcat.kb_odd_le`).
* `KnillConcat.RecLayout.prob_all_fail_le` (**failed gadgets are local stochastic at the next
  level**): gadgets with pairwise disjoint regions all fail with probability at most the product
  of their rates `(kb c d r m).1`.
* `KnillConcat.RecLayout.hV_of_layout`: the layout gives the hypothesis `hV` of
  `KnillConcat.prob_decF_ne_le` at every level.
* `KnillConcat.recordLayout`, `KnillConcat.recordLayout_prob_le` (**a satisfiable instance**):
  independent faults on the qubits of a record of every level; the flagged decoding of a level-`n`
  record fails with probability at most `(eb r n).1`, recovering `KnillConcat.eb`.

## A layout with dynamic disjointness

`KnillConcat.RecLayout.Sound` asks for a **static** region of every node of a block, the regions
of separated nodes being disjoint. In the circuit of Knill's scheme this cannot hold: two
consecutive teleportations of one block share the Bell pair between them (its first block is
measured by the first, its second block is the input of the second), so the gadgets of
consecutive steps always have overlapping regions; and the encoders of a verified Bell pair act
on all sub-blocks, while their single failures are charged to one sub-block. What the level
reduction really needs is weaker: on every fault path, the **causes chosen for the marks that
hold** have disjoint regions when the marks sit at separated nodes.

* `KnillConcat.RecLayout.CauseIn`, `KnillConcat.RecLayout.SoundD`: this dynamic form. Every
  explanation lies in the region of its gadget (`greg`), and on every fault path there is a
  choice `κ` of a region for every mark that holds, containing a cause of the mark, with
  disjoint regions at separated nodes.
* `KnillConcat.RecLayout.Sound.toSoundD`: the static layouts are dynamic ones.
* `KnillConcat.RecLayout.fail_soundD`, `prob_fail_leD`, `prob_fail_odd_leD`,
  `prob_all_fail_leD` (**the threshold of the recursive scheme with a dynamic layout**): the
  conclusions of `KnillConcat.RecLayout.fail_sound`, `prob_fail_le`, `prob_fail_odd_le` and
  `prob_all_fail_le` hold, with the same failure families and the same recursion `kb`.

## A circuit instance

* `KnillConcat.compLayout`, `KnillConcat.compLayout_sound`, `KnillConcat.compLayout_counts`: the
  record decodings of a Knill computation (`FTQCLean.FT.KnillComputation`, physical locations
  `KnillConcat.Loc`) form a layout, the region of a node being the windows (`KnillConcat.win`) of
  the qubits below it; `KnillConcat.wstep_of_mem_win`: every location enters the records of one
  step only.
* `KnillConcat.prob_records_fail_le` (**record failures are jointly local stochastic**): the
  records of a set `S` of (step, block) pairs with distinct steps all fail with probability at
  most `(eb (9 q) n).1 ^ #S`; the union bounds of `FTQCLean.FT.KnillRecursiveBell` treat them one
  at a time.

## Restrictions

* The layout is a hypothesis of this file. A layout of the whole recursive scheme that satisfies
  the dynamic conditions `KnillConcat.RecLayout.SoundD` is constructed in
  `FTQCLean.FT.KnillTopComputation` (`KnillConcat.Top.layout_soundD`). Here it is derived for one
  level (`KnillConcat.compLayout`), where the marks are physical.
  Records of the same step are not covered by `KnillConcat.prob_records_fail_le`: the location of
  the transversal `CNOT` of a step and position is in the windows of all blocks. Two points of
  the recursive circuit model are not shown to fit the separation of regions: the overlap of
  consecutive extended rectangles (the output errors of a step enter the records of both blocks
  of the next transversal `CNOT`), and the encoders of a verified Bell pair, whose gadgets act
  on several sub-blocks (in `KnillConcat.VUnit.home` their single failures are charged to one
  designated sub-block, which places their region across siblings).
* Gadgets are counted per node (`c`, `d`) and every gadget of a level has the same rate bound;
  repeat-until-success is replaced by two parallel attempts (`KnillConcat.vsel`).
-/

open Finset KnillHTower

namespace KnillConcat

/-! ### The ancestor order of the block tree -/

/-- **`β` is an ancestor of `γ` or `γ` itself.** -/
def NodeLe : (n : ℕ) → Node n → Node n → Prop
  | 0, _, _ => True
  | _ + 1, none, _ => True
  | _ + 1, some _, none => False
  | n + 1, some (j, β), some (j', γ) => j = j' ∧ NodeLe n β γ

/-- **Separated nodes**: neither is an ancestor of the other. -/
def Sep (n : ℕ) (β γ : Node n) : Prop := ¬ NodeLe n β γ ∧ ¬ NodeLe n γ β

theorem nodeLe_refl : ∀ (n : ℕ) (β : Node n), NodeLe n β β
  | 0, _ => trivial
  | _ + 1, none => trivial
  | n + 1, some (_, β) => ⟨rfl, nodeLe_refl n β⟩

theorem root_nodeLe : ∀ (n : ℕ) (β : Node n), NodeLe n (root n) β
  | 0, _ => trivial
  | _ + 1, _ => trivial

theorem nodeLe_child {n : ℕ} {j j' : Lev n} {β γ : Node n} :
    NodeLe (n + 1) (child j β) (child j' γ) ↔ j = j' ∧ NodeLe n β γ := Iff.rfl

/-- Two ancestors of a node are comparable. -/
theorem nodeLe_total_of_le : ∀ (n : ℕ) {β γ δ : Node n}, NodeLe n β δ → NodeLe n γ δ →
    NodeLe n β γ ∨ NodeLe n γ β
  | 0, _, _, _, _, _ => Or.inl trivial
  | _ + 1, none, _, _, _, _ => Or.inl trivial
  | _ + 1, some _, none, _, _, _ => Or.inr trivial
  | _ + 1, some _, some _, none, h, _ => h.elim
  | n + 1, some (j, β), some (j', γ), some (_, δ), h, h' => by
    obtain ⟨rfl, hβ⟩ := h
    obtain ⟨rfl, hγ⟩ := h'
    rcases nodeLe_total_of_le n hβ hγ with h | h
    · exact Or.inl ⟨rfl, h⟩
    · exact Or.inr ⟨rfl, h⟩

theorem Sep.symm {n : ℕ} {β γ : Node n} (h : Sep n β γ) : Sep n γ β := ⟨h.2, h.1⟩

theorem sep_child_of_ne {n : ℕ} {j j' : Lev n} (h : j ≠ j') (β γ : Node n) :
    Sep (n + 1) (child j β) (child j' γ) :=
  ⟨fun h' => h h'.1, fun h' => h h'.1.symm⟩

theorem sep_child_iff {n : ℕ} {j : Lev n} {β γ : Node n} :
    Sep (n + 1) (child j β) (child j γ) ↔ Sep n β γ :=
  ⟨fun h => ⟨fun h' => h.1 ⟨rfl, h'⟩, fun h' => h.2 ⟨rfl, h'⟩⟩,
    fun h => ⟨fun h' => h.1 h'.2, fun h' => h.2 h'.2⟩⟩

/-- A node is not separated from a node above or below it; in particular from the root. -/
theorem not_sep_of_nodeLe {n : ℕ} {β γ : Node n} (h : NodeLe n β γ) : ¬ Sep n β γ :=
  fun h' => h'.1 h

theorem nlev_le : ∀ (n : ℕ) (β : Node n), nlev n β ≤ n
  | 0, _ => le_rfl
  | _ + 1, none => le_rfl
  | n + 1, some (_, β) => (nlev_le n β).trans (Nat.le_succ n)

theorem nlev_lt_of_ne_root : ∀ (n : ℕ) (β : Node n), β ≠ root n → nlev n β < n
  | 0, (), h => absurd rfl h
  | _ + 1, none, h => absurd rfl h
  | n + 1, some (_, β), _ => Nat.lt_succ_of_le (nlev_le n β)

theorem nlev_leaf : ∀ (n : ℕ) (π : Pos n), nlev n (leaf n π) = 0
  | 0, _ => rfl
  | n + 1, π => nlev_leaf n (tail π)

theorem leaf_injective : ∀ (n : ℕ), Function.Injective (leaf n)
  | 0, π, π', _ => Subsingleton.elim π π'
  | n + 1, π, π', h => by
    obtain ⟨h1, h2⟩ := child_inj h
    have h3 := leaf_injective n h2
    change (head π, tail π) = (head π', tail π')
    rw [h1, h3]

/-! ### Witness sets are antichains -/

theorem mem_stepG {M α β : Type*} [Fintype M] [DecidableEq M] [DecidableEq β]
    {emb : M → α ↪ β} {k : ℕ} {F : Finset (Finset α)} {W : Finset β}
    (h : W ∈ stepG emb k F) :
    ∃ (S : Finset M) (f : (j : M) → j ∈ S → Finset α), (∀ j hj, f j hj ∈ F) ∧
      W = glueG emb S f := by
  simp only [stepG, mem_biUnion, mem_image] at h
  obtain ⟨S, -, f, hf, rfl⟩ := h
  exact ⟨S, f, fun j hj => mem_pi.1 hf j hj, rfl⟩

/-- The marks of a set of witness sets sit at pairwise separated nodes. -/
def Anti {n : ℕ} (F : Finset (Finset (Mark n))) : Prop :=
  ∀ W ∈ F, ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Sep n μ.1 μ'.1

theorem anti_stepG {n k : ℕ} {F : Finset (Finset (Mark n))} (hF : Anti F) :
    Anti (stepG childMark k F) := by
  intro W hW μ hμ μ' hμ' hne
  obtain ⟨S, f, hf, rfl⟩ := mem_stepG hW
  simp only [glueG, mem_biUnion, mem_attach, true_and, mem_map] at hμ hμ'
  obtain ⟨⟨j, hj⟩, a, ha, rfl⟩ := hμ
  obtain ⟨⟨j', hj'⟩, a', ha', rfl⟩ := hμ'
  change Sep (n + 1) (child j a.1) (child j' a'.1)
  by_cases hjj : j = j'
  · subst hjj
    refine sep_child_iff.2 (hF _ (hf j hj) a ?_ a' ?_ fun h => hne (by rw [h]))
    · exact ha
    · rwa [show hj' = hj from rfl] at ha'
  · exact sep_child_of_ne hjj _ _

theorem anti_insert {n : ℕ} {F : Finset (Finset (Mark n))} (hF : Anti F) (μ : Mark n) :
    Anti (insert {μ} F) := by
  intro W hW
  rcases mem_insert.1 hW with rfl | hW
  · intro a ha a' ha' hne
    exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 ha').symm) hne
  · exact hF W hW

theorem anti_union {n : ℕ} {F G : Finset (Finset (Mark n))} (hF : Anti F) (hG : Anti G) :
    Anti (F ∪ G) := by
  intro W hW
  rcases mem_union.1 hW with hW | hW
  · exact hF W hW
  · exact hG W hW

/-- **The witness sets of Knill's flagged decoding are antichains**: distinct marks of a witness
set sit at separated nodes. -/
theorem witF_sep : ∀ n, Anti (witF n).1 ∧ Anti (witF n).2
  | 0 => by
    refine ⟨fun W hW a ha a' ha' hne => ?_, fun W hW a ha a' ha' hne => ?_⟩
    · rw [show (witF 0).1 = {{(root 0, false)}} from rfl, mem_singleton] at hW
      subst hW
      exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 ha').symm) hne
    · rw [show (witF 0).2 = {{(root 0, true)}} from rfl, mem_singleton] at hW
      subst hW
      exact absurd ((mem_singleton.1 ha).trans (mem_singleton.1 ha').symm) hne
  | 1 => ⟨anti_insert (anti_stepG (witF_sep 0).1) _, anti_insert (anti_stepG (witF_sep 0).2) _⟩
  | n + 2 =>
    ⟨anti_insert (anti_union (anti_stepG (witF_sep (n + 1)).1)
        (anti_stepG (witF_sep (n + 1)).2)) _,
      anti_insert (anti_stepG (witF_sep (n + 1)).1) _⟩

/-! ### Regions discharge the hypothesis of the level reduction -/

section Regions

variable {Loc : Type*}

open scoped Classical in
/-- **The layout discharges `hV`.** If separated nodes have disjoint regions, the family of every
mark lies in the region of its node, and every mark that holds is explained by a member of its
family, then the marks of every witness set that hold have pairwise disjoint witnesses: the
hypothesis `hV` of `KnillConcat.prob_decF_ne_le`. -/
theorem hV_of_regions {n : ℕ} (E D : Finset Loc → Finset (Node n)) (reg : Node n → Finset Loc)
    (hreg : ∀ β γ, Sep n β γ → Disjoint (reg β) (reg γ)) (𝒱 : Mark n → Finset (Finset Loc))
    (h𝒱 : ∀ μ, ∀ V ∈ 𝒱 μ, V ⊆ reg μ.1)
    (hex : ∀ Ψ μ, Holds (E Ψ) (D Ψ) μ → ∃ V ∈ 𝒱 μ, V ⊆ Ψ) :
    ∀ Ψ, ∀ W ∈ (witF n).1, (∀ μ ∈ W, Holds (E Ψ) (D Ψ) μ) →
      ∃ g : Mark n → Finset Loc, (∀ μ ∈ W, g μ ∈ 𝒱 μ ∧ g μ ⊆ Ψ) ∧
        ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Disjoint (g μ) (g μ') := by
  intro Ψ W hW hh
  let g : Mark n → Finset Loc := fun μ =>
    if h : Holds (E Ψ) (D Ψ) μ then (hex Ψ μ h).choose else ∅
  have hg : ∀ μ ∈ W, g μ ∈ 𝒱 μ ∧ g μ ⊆ Ψ := fun μ hμ => by
    simp only [g, hh μ hμ, ↓reduceDIte]
    exact (hex Ψ μ (hh μ hμ)).choose_spec
  refine ⟨g, hg, fun μ hμ μ' hμ' hne => ?_⟩
  exact (hreg _ _ ((witF_sep n).1 W hW μ hμ μ' hμ' hne)).mono (h𝒱 μ _ (hg μ hμ).1)
    (h𝒱 μ' _ (hg μ' hμ').1)

variable [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}

open scoped Classical in
/-- **The level reduction with a layout**: Knill's flagged decoding fails with probability at
most the weight of the witness sets, with the families of the marks as rates. -/
theorem prob_decF_ne_le_regions (hw : IsLocalStochastic w p) (n : ℕ)
    (E D : Finset Loc → Finset (Node n)) (u : Finset Loc → Symp (Pos n) F2)
    (hcov : ∀ Ψ, Cov n (E Ψ ∪ D Ψ) (u Ψ)) (reg : Node n → Finset Loc)
    (hreg : ∀ β γ, Sep n β γ → Disjoint (reg β) (reg γ)) (𝒱 : Mark n → Finset (Finset Loc))
    (h𝒱 : ∀ μ, ∀ V ∈ 𝒱 μ, V ⊆ reg μ.1)
    (hex : ∀ Ψ μ, Holds (E Ψ) (D Ψ) μ → ∃ V ∈ 𝒱 μ, V ⊆ Ψ) :
    ∑ Ψ with decF knillCorr n (E Ψ) (u Ψ) ≠ some 0, w Ψ ≤
      ∑ W ∈ (witF n).1, ∏ μ ∈ W, ∑ V ∈ 𝒱 μ, ∏ l ∈ V, p l :=
  prob_decF_ne_le hw n E D u hcov 𝒱 (hV_of_regions E D reg hreg 𝒱 h𝒱 hex)

end Regions

/-! ### Weights of families -/

section Families

variable {Loc : Type*}

/-- The weight of a family of sets of locations with the rates `p`. -/
def wt (p : Loc → ℝ) (𝒱 : Finset (Finset Loc)) : ℝ := ∑ V ∈ 𝒱, ∏ l ∈ V, p l

variable {p : Loc → ℝ}

theorem wt_nonneg (hp : ∀ l, 0 ≤ p l) (𝒱 : Finset (Finset Loc)) : 0 ≤ wt p 𝒱 :=
  sum_nonneg fun _ _ => prod_nonneg fun l _ => hp l

variable [DecidableEq Loc]

theorem wt_union_le (hp : ∀ l, 0 ≤ p l) (𝒱 𝒲 : Finset (Finset Loc)) :
    wt p (𝒱 ∪ 𝒲) ≤ wt p 𝒱 + wt p 𝒲 :=
  sum_union_le_add hp

theorem wt_biUnion_le (hp : ∀ l, 0 ≤ p l) {ι : Type*} (s : Finset ι)
    (t : ι → Finset (Finset Loc)) : wt p (s.biUnion t) ≤ ∑ i ∈ s, wt p (t i) :=
  sum_biUnion_le_sum_of_nonneg _ _ _ fun _ => prod_nonneg fun l _ => hp l

theorem wt_biUnion_le_card (hp : ∀ l, 0 ≤ p l) {ι : Type*} (s : Finset ι)
    (t : ι → Finset (Finset Loc)) {b : ℝ} (hb : ∀ i ∈ s, wt p (t i) ≤ b) :
    wt p (s.biUnion t) ≤ #s * b :=
  (wt_biUnion_le hp s t).trans ((sum_le_card_nsmul _ _ b hb).trans (by rw [nsmul_eq_mul]))

theorem wt_image_singleton (hp : ∀ l, 0 ≤ p l) (P : Finset Loc) :
    wt p (P.image singleton) ≤ ∑ l ∈ P, p l := by
  refine (sum_image_le_sum_of_nonneg _ _ (fun V => ∏ l ∈ V, p l)
    (fun V => prod_nonneg fun l _ => hp l)).trans (le_of_eq ?_)
  simp

/-- **The family of two disjoint witnesses**, one from each of two families. -/
def pairFam (𝒱 𝒲 : Finset (Finset Loc)) : Finset (Finset Loc) :=
  ((𝒱 ×ˢ 𝒲).filter fun V => Disjoint V.1 V.2).image fun V => V.1 ∪ V.2

theorem mem_pairFam {𝒱 𝒲 : Finset (Finset Loc)} {V V' : Finset Loc} (hV : V ∈ 𝒱) (hV' : V' ∈ 𝒲)
    (h : Disjoint V V') : V ∪ V' ∈ pairFam 𝒱 𝒲 :=
  mem_image.2 ⟨(V, V'), mem_filter.2 ⟨mem_product.2 ⟨hV, hV'⟩, h⟩, rfl⟩

theorem wt_pairFam_le (hp : ∀ l, 0 ≤ p l) (𝒱 𝒲 : Finset (Finset Loc)) :
    wt p (pairFam 𝒱 𝒲) ≤ wt p 𝒱 * wt p 𝒲 := by
  unfold wt pairFam
  refine (sum_image_le_sum_of_nonneg _ _ (fun V => ∏ l ∈ V, p l)
    (fun V => prod_nonneg fun l _ => hp l)).trans ?_
  rw [sum_filter, sum_mul_sum, ← sum_product']
  refine sum_le_sum fun V _ => ?_
  split_ifs with h
  · rw [prod_union h]
  · exact mul_nonneg (prod_nonneg fun l _ => hp l) (prod_nonneg fun l _ => hp l)

open scoped Classical in
/-- **The family of the witness sets `F`, each mark `μ` replaced by a member of `mk μ`**, the
members chosen for distinct marks being disjoint. -/
noncomputable def glueFam {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (mk : α → Finset (Finset Loc)) : Finset (Finset Loc) :=
  F.biUnion fun W => ((W.pi mk).filter fun f =>
      ∀ μ (hμ : μ ∈ W) μ' (hμ' : μ' ∈ W), μ ≠ μ' → Disjoint (f μ hμ) (f μ' hμ')).image
    fun f => W.attach.biUnion fun μ => f μ.val μ.property

theorem mem_glueFam {α : Type*} [DecidableEq α] {F : Finset (Finset α)}
    {mk : α → Finset (Finset Loc)} {W : Finset α} (hW : W ∈ F) (g : α → Finset Loc)
    (hg : ∀ μ ∈ W, g μ ∈ mk μ)
    (hd : ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Disjoint (g μ) (g μ')) :
    W.biUnion g ∈ glueFam F mk := by
  classical
  refine mem_biUnion.2 ⟨W, hW, mem_image.2 ⟨fun μ _ => g μ, mem_filter.2
    ⟨mem_pi.2 fun μ hμ => hg μ hμ, fun μ hμ μ' hμ' hne => hd μ hμ μ' hμ' hne⟩, ?_⟩⟩
  ext l
  simp

/-- The weight of disjoint choices below the marks of one witness set. -/
theorem sum_glue_le (hp : ∀ l, 0 ≤ p l) {α : Type*} [DecidableEq α] (W : Finset α)
    (mk : α → Finset (Finset Loc)) (G : Finset ((μ : α) → μ ∈ W → Finset Loc))
    (hG : G ⊆ W.pi mk) (hd : ∀ f ∈ G, ∀ μ (hμ : μ ∈ W) μ' (hμ' : μ' ∈ W), μ ≠ μ' →
      Disjoint (f μ hμ) (f μ' hμ')) :
    ∑ f ∈ G, ∏ l ∈ W.attach.biUnion (fun μ => f μ.val μ.property), p l ≤ ∏ μ ∈ W, wt p (mk μ) := by
  unfold wt
  rw [prod_sum]
  calc ∑ f ∈ G, ∏ l ∈ W.attach.biUnion (fun μ => f μ.val μ.property), p l
      = ∑ f ∈ G, ∏ μ ∈ W.attach, ∏ l ∈ f μ.val μ.property, p l := by
        refine sum_congr rfl fun f hf => ?_
        rw [prod_biUnion]
        intro μ _ μ' _ hne
        exact hd f hf μ.val μ.property μ'.val μ'.property fun h => hne (Subtype.ext h)
    _ ≤ ∑ f ∈ W.pi mk, ∏ μ ∈ W.attach, ∏ l ∈ f μ.val μ.property, p l :=
        sum_le_sum_of_subset_of_nonneg hG fun f _ _ =>
          prod_nonneg fun μ _ => prod_nonneg fun l _ => hp l

theorem wt_glueFam_le (hp : ∀ l, 0 ≤ p l) {α : Type*} [DecidableEq α] (F : Finset (Finset α))
    (mk : α → Finset (Finset Loc)) :
    wt p (glueFam F mk) ≤ ∑ W ∈ F, ∏ μ ∈ W, wt p (mk μ) := by
  refine (wt_biUnion_le hp _ _).trans (sum_le_sum fun W _ => ?_)
  refine (sum_image_le_sum_of_nonneg _ _ (fun V => ∏ l ∈ V, p l)
    (fun V => prod_nonneg fun l _ => hp l)).trans ?_
  exact sum_glue_le hp W mk _ (filter_subset _ _) fun f hf => (mem_filter.1 hf).2

end Families

/-! ### The recursive layout -/

/-- **A recursive layout of Knill's scheme.** `Gd m` are the level-`m` gadgets; each ends with
the flagged decoding of a level-`m` block. For a gadget `g` and a node `β` of its block:
`reg g β` is the region of `β`, `phys g β` the physical locations of a qubit, `loc g β` the
local gadgets of level `nlev β` acting on `β`, and `bell g β` the Bell pairs of `β`: pairs of sets
of gadgets of level `nlev β - 1` whose failures together damage the Bell pair of `β` as a whole.
`E`, `D`, `u` are the flags, the damaged nodes and the frame of the decoding on a fault path. -/
structure RecLayout (Loc : Type*) (Gd : ℕ → Type*) where
  /-- The region of a node of the block of a gadget. -/
  reg : ∀ {m : ℕ}, Gd m → Node m → Finset Loc
  /-- The local gadgets acting on a node. -/
  loc : ∀ {m : ℕ}, Gd m → (β : Node m) → Finset (Gd (nlev m β))
  /-- The Bell pairs of a node: pairs of halves, each a set of gadgets one level below. -/
  bell : ∀ {m : ℕ}, Gd m → (β : Node m) →
    Finset (Finset (Gd (nlev m β - 1)) × Finset (Gd (nlev m β - 1)))
  /-- The physical locations of a qubit. -/
  phys : ∀ {m : ℕ}, Gd m → Node m → Finset Loc
  /-- The flagged nodes on a fault path. -/
  E : ∀ {m : ℕ}, Gd m → Finset Loc → Finset (Node m)
  /-- The damaged nodes on a fault path. -/
  D : ∀ {m : ℕ}, Gd m → Finset Loc → Finset (Node m)
  /-- The frame of the decoded block on a fault path. -/
  u : ∀ {m : ℕ}, Gd m → Finset Loc → Symp (Pos m) F2

namespace RecLayout

variable {Loc : Type*} [DecidableEq Loc] {Gd : ℕ → Type*} (Λ : RecLayout Loc Gd)

/-- The decoding of the gadget `g` is not correct. -/
def Fail {m : ℕ} (g : Gd m) (Ψ : Finset Loc) : Prop :=
  decF knillCorr m (Λ.E g Ψ) (Λ.u g Ψ) ≠ some 0

/-- The decoding of the gadget `g` is wrong (not flagged, not correct). -/
def Wrong {m : ℕ} (g : Gd m) (Ψ : Finset Loc) : Prop :=
  decF knillCorr m (Λ.E g Ψ) (Λ.u g Ψ) ≠ none ∧ decF knillCorr m (Λ.E g Ψ) (Λ.u g Ψ) ≠ some 0

/-- The region of a gadget: the region of the root of its block. -/
def greg {m : ℕ} (g : Gd m) : Finset Loc := Λ.reg g (root m)

theorem bell_lt {m : ℕ} {β : Node m} (h : nlev m β ≠ 0) : nlev m β - 1 < m := by
  have := nlev_le m β
  omega

/-- The component of a pair of families for a mark of kind `b`: wrong (`true`) or not correct
(`false`). -/
def famPick {α : Type*} (b : Bool) (P : α × α) : α := if b then P.2 else P.1

/-- **The explanations of a mark**, from the families `F` of the lower levels: a physical
location (at a qubit), a member of the failure family of a local gadget, or two disjoint members
of the failure families of the two halves of a Bell pair. -/
noncomputable def markFam {m : ℕ}
    (F : ∀ k, k < m → Gd k → Finset (Finset Loc) × Finset (Finset Loc)) (g : Gd m)
    (μ : Mark m) : Finset (Finset Loc) :=
  if h0 : nlev m μ.1 = 0 then (Λ.phys g μ.1).image singleton
  else (if hr : nlev m μ.1 < m then (Λ.loc g μ.1).biUnion fun h => famPick μ.2 (F _ hr h)
      else ∅) ∪
    (Λ.bell g μ.1).biUnion fun SS =>
      pairFam (SS.1.biUnion fun h => (F _ (bell_lt h0) h).1)
        (SS.2.biUnion fun h => (F _ (bell_lt h0) h).1)

/-- **The failure families of the gadgets** (`.1`: not correct, `.2`: wrong), by recursion on
the level: the witness sets of Knill's flagged decoding with every mark explained, the
explanations of distinct marks being disjoint. -/
noncomputable def fam : (m : ℕ) → Gd m → Finset (Finset Loc) × Finset (Finset Loc)
  | m, g => (glueFam (witF m).1 (Λ.markFam (fun k _ h => fam k h) g),
      glueFam (witF m).2 (Λ.markFam (fun k _ h => fam k h) g))
termination_by m => m

theorem fam_eq (m : ℕ) (g : Gd m) :
    Λ.fam m g = (glueFam (witF m).1 (Λ.markFam (fun k _ h => Λ.fam k h) g),
      glueFam (witF m).2 (Λ.markFam (fun k _ h => Λ.fam k h) g)) := by
  rw [fam]

/-! #### The weights: the recursion is closed -/

section Weight

variable {p : Loc → ℝ} {c d : ℕ} {r : ℝ}

/-- The size bound of a half of a Bell pair: one gadget at level `0`, `1 + c` above. -/
def hsz (c : ℕ) (k : ℕ) : ℕ := if k = 0 then 1 else 1 + c

/-- **The counts of a layout with halves of at most `hs k` gadgets** of level `k`: at most `c`
local gadgets and `d` Bell pairs per node above the qubits, every half of a Bell pair of a node of
level `k + 1` of at most `hs k` gadgets, and physical locations of total rate at most `r` per
qubit. The library's `KnillConcat.RecLayout.Counts` gives the case `hs = hsz c`
(`KnillConcat.RecLayout.Counts.toCountsG`); singleton halves are `hs = 1`. -/
structure CountsG (Λ : RecLayout Loc Gd) (p : Loc → ℝ) (c d : ℕ) (r : ℝ) (hs : ℕ → ℕ) :
    Prop where
  rate_nonneg : ∀ l, 0 ≤ p l
  r_nonneg : 0 ≤ r
  loc_le : ∀ m (g : Gd m) β, nlev m β ≠ 0 → #(Λ.loc g β) ≤ c
  bell_le : ∀ m (g : Gd m) β, nlev m β ≠ 0 → #(Λ.bell g β) ≤ d
  half_le : ∀ m (g : Gd m) β, ∀ SS ∈ Λ.bell g β,
    #SS.1 ≤ hs (nlev m β - 1) ∧ #SS.2 ≤ hs (nlev m β - 1)
  phys_le : ∀ m (g : Gd m) β, nlev m β = 0 → ∑ l ∈ Λ.phys g β, p l ≤ r

/-- The rates of the marks of a level-`m` block with halves of `hs k` gadgets: `r` at a qubit;
`c kbG + d (hs X) ^ 2` below the root; `d (hs X) ^ 2` at the root. -/
noncomputable def νG (c d : ℕ) (r : ℝ) (hs : ℕ → ℕ) (m k : ℕ) (b : Bool) : ℝ :=
  if k = 0 then r else
    (if k < m then (c : ℝ) * famPick b (kbG c d r (fun k => hs k) k) else 0) +
      d * (hs (k - 1) * (kbG c d r (fun k => hs k) (k - 1)).1) ^ 2

theorem famPick_kbG_nonneg {h : ℕ → ℝ} (hr : 0 ≤ r) (b : Bool) (k : ℕ) :
    0 ≤ famPick b (kbG c d r h k) := by
  have := kbG_nonneg (h := h) (Nat.cast_nonneg c) (Nat.cast_nonneg d) hr k
  cases b
  · exact this.1
  · exact this.2

theorem νG_nonneg {hs : ℕ → ℕ} (hr : 0 ≤ r) (m k : ℕ) (b : Bool) : 0 ≤ νG c d r hs m k b := by
  unfold νG
  split_ifs
  · exact hr
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg c) (famPick_kbG_nonneg hr b k))
      (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
  · rw [zero_add]
    exact mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)

theorem ebF_νG_le {hs : ℕ → ℕ} (hr : 0 ≤ r) (m : ℕ) :
    (ebF (νG c d r hs m) m).1 ≤ (kbG c d r (fun k => hs k) m).1 ∧
      (ebF (νG c d r hs m) m).2 ≤ (kbG c d r (fun k => hs k) m).2 := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp [ebF, νG, kbG]
  refine ebF_le_kbG hm (νG_nonneg hr m) (fun b => by simp [νG]) (fun k hk hkm => ?_)
    (fun k hk hkm => ?_) fun b => ?_
  · simp [νG, show k ≠ 0 by omega, hkm, famPick]
  · simp [νG, show k ≠ 0 by omega, hkm, famPick]
  · simp [νG, show m ≠ 0 by omega]

variable {Λ}

/-- A half of at most `hs k` gadgets weighs at most `hs k` times the failure rate of a gadget. -/
theorem wt_half_leG {hs : ℕ → ℕ} (hC : Λ.CountsG p c d r hs) {k : ℕ} (S : Finset (Gd k))
    (hS : #S ≤ hs k) (hk : ∀ h ∈ S, wt p (Λ.fam k h).1 ≤ (kbG c d r (fun k => hs k) k).1) :
    wt p (S.biUnion fun h => (Λ.fam k h).1) ≤ hs k * (kbG c d r (fun k => hs k) k).1 :=
  (wt_biUnion_le_card hC.rate_nonneg S _ hk).trans (mul_le_mul_of_nonneg_right
    (by exact_mod_cast hS) (kbG_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg k).1)

/-- **The weight of the explanations of a mark** is at most its rate, if the failure families of
the lower levels weigh at most `kbG`. -/
theorem wt_markFam_leG {hs : ℕ → ℕ} (hC : Λ.CountsG p c d r hs) {m : ℕ}
    (ih : ∀ k < m, ∀ h : Gd k, wt p (Λ.fam k h).1 ≤ (kbG c d r (fun k => hs k) k).1 ∧
      wt p (Λ.fam k h).2 ≤ (kbG c d r (fun k => hs k) k).2)
    (g : Gd m) (μ : Mark m) :
    wt p (Λ.markFam (fun k _ h => Λ.fam k h) g μ) ≤ νG c d r hs m (nlev m μ.1) μ.2 := by
  have hp := hC.rate_nonneg
  unfold markFam νG
  by_cases h0 : nlev m μ.1 = 0
  · simp only [h0, ↓reduceDIte, ↓reduceIte]
    exact (wt_image_singleton hp _).trans (hC.phys_le m g μ.1 h0)
  simp only [h0, ↓reduceDIte, ↓reduceIte]
  refine (wt_union_le hp _ _).trans (add_le_add ?_ ?_)
  · by_cases hr : nlev m μ.1 < m
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      refine wt_biUnion_le_card hp _ _
        (b := famPick μ.2 (kbG c d r (fun k => hs k) (nlev m μ.1))) (fun h _ => ?_) |>.trans ?_
      · have := ih _ hr h
        cases μ.2
        · exact this.1
        · exact this.2
      · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC.loc_le m g μ.1 h0)
          (famPick_kbG_nonneg hC.r_nonneg _ _)
    · simp only [hr, ↓reduceDIte, ↓reduceIte]
      simp [wt]
  · have hk := bell_lt h0
    have hX : 0 ≤ (hs (nlev m μ.1 - 1) : ℝ) * (kbG c d r (fun k => hs k) (nlev m μ.1 - 1)).1 :=
      mul_nonneg (Nat.cast_nonneg _)
        (kbG_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg _).1
    refine (wt_biUnion_le_card hp _ _ (b := ((hs (nlev m μ.1 - 1) : ℝ) *
      (kbG c d r (fun k => hs k) (nlev m μ.1 - 1)).1) ^ 2) (fun SS hSS => ?_)).trans ?_
    · refine (wt_pairFam_le hp _ _).trans ?_
      have hs' := hC.half_le m g μ.1 SS hSS
      have h1 := wt_half_leG hC SS.1 hs'.1 fun h _ => (ih _ hk h).1
      have h2 := wt_half_leG hC SS.2 hs'.2 fun h _ => (ih _ hk h).1
      rw [sq]
      exact mul_le_mul h1 h2 (wt_nonneg hp _) hX
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hC.bell_le m g μ.1 h0) (sq_nonneg _)

/-- **The recursion with halves of `hs k` gadgets is closed**: the failure families of every
level-`m` gadget weigh at most `kbG c d r hs m`. -/
theorem wt_fam_leG {hs : ℕ → ℕ} (hC : Λ.CountsG p c d r hs) : ∀ (m : ℕ) (g : Gd m),
    wt p (Λ.fam m g).1 ≤ (kbG c d r (fun k => hs k) m).1 ∧
      wt p (Λ.fam m g).2 ≤ (kbG c d r (fun k => hs k) m).2 := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g
    have hp := hC.rate_nonneg
    have hmk := wt_markFam_leG hC ih g
    have hsum := sum_witF_le (ν := νG c d r hs m) m
      (fun μ => wt p (Λ.markFam (fun k _ h => Λ.fam k h) g μ)) (fun μ => wt_nonneg hp _) hmk
    have heb := ebF_νG_le (c := c) (d := d) (hs := hs) hC.r_nonneg m
    rw [fam_eq]
    exact ⟨(wt_glueFam_le hp _ _).trans (hsum.1.trans heb.1),
      (wt_glueFam_le hp _ _).trans (hsum.2.trans heb.2)⟩

/-- The rates of the marks of a level-`m` block: `r` at a qubit; `c kb + d X ^ 2` below the
root; `d X ^ 2` at the root. -/
noncomputable def νL (c d : ℕ) (r : ℝ) (m k : ℕ) (b : Bool) : ℝ :=
  if k = 0 then r else
    (if k < m then (c : ℝ) * famPick b (kb c d r k) else 0) + d * kX c d r (k - 1) ^ 2

theorem hsz_cast (c k : ℕ) : (hsz c k : ℝ) = kH c k := by
  unfold hsz kH
  split_ifs <;> push_cast <;> rfl

/-- **The library's recursion is the recursion with halves of `hsz c` gadgets.** -/
theorem kbG_hsz (c d : ℕ) (r : ℝ) : kbG c d r (fun k => (hsz c k : ℝ)) = kb c d r := by
  simp only [hsz_cast]
  exact (kb_eq_kbG _ _ _).symm

theorem νL_eq (c d : ℕ) (r : ℝ) (m : ℕ) : νL c d r m = νG c d r (hsz c) m := by
  funext k b
  unfold νL νG
  rw [kbG_hsz, hsz_cast, ← kX_eq]

theorem kX_nonneg (hr : 0 ≤ r) (k : ℕ) : 0 ≤ kX c d r k := by
  unfold kX
  split_ifs
  · exact hr
  · exact mul_nonneg (by positivity) (kb_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hr k).1

theorem famPick_kb_nonneg (hr : 0 ≤ r) (b : Bool) (k : ℕ) : 0 ≤ famPick b (kb c d r k) := by
  have := kb_nonneg (Nat.cast_nonneg c) (Nat.cast_nonneg d) hr k
  cases b
  · exact this.1
  · exact this.2

theorem νL_nonneg (hr : 0 ≤ r) (m k : ℕ) (b : Bool) : 0 ≤ νL c d r m k b := by
  unfold νL
  split_ifs
  · exact hr
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg c) (famPick_kb_nonneg hr b k))
      (mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _))
  · rw [zero_add]
    exact mul_nonneg (Nat.cast_nonneg d) (sq_nonneg _)

theorem ebF_νL_le (hr : 0 ≤ r) (m : ℕ) :
    (ebF (νL c d r m) m).1 ≤ (kb c d r m).1 ∧ (ebF (νL c d r m) m).2 ≤ (kb c d r m).2 := by
  rw [νL_eq, ← kbG_hsz]
  exact ebF_νG_le hr m

/-- The hypotheses on the counts of the layout. -/
structure Counts (Λ : RecLayout Loc Gd) (p : Loc → ℝ) (c d : ℕ) (r : ℝ) : Prop where
  rate_nonneg : ∀ l, 0 ≤ p l
  r_nonneg : 0 ≤ r
  loc_le : ∀ m (g : Gd m) β, #(Λ.loc g β) ≤ c
  bell_le : ∀ m (g : Gd m) β, #(Λ.bell g β) ≤ d
  half_le : ∀ m (g : Gd m) β, ∀ SS ∈ Λ.bell g β,
    #SS.1 ≤ hsz c (nlev m β - 1) ∧ #SS.2 ≤ hsz c (nlev m β - 1)
  phys_le : ∀ m (g : Gd m) β, nlev m β = 0 → ∑ l ∈ Λ.phys g β, p l ≤ r

omit [DecidableEq Loc] in
theorem Counts.toCountsG (hC : Λ.Counts p c d r) : Λ.CountsG p c d r (hsz c) :=
  ⟨hC.rate_nonneg, hC.r_nonneg, fun m g β _ => hC.loc_le m g β, fun m g β _ => hC.bell_le m g β,
    hC.half_le, hC.phys_le⟩

theorem wt_half_le (hC : Λ.Counts p c d r) {k : ℕ} (S : Finset (Gd k)) (hS : #S ≤ hsz c k)
    (hk : ∀ h ∈ S, wt p (Λ.fam k h).1 ≤ (kb c d r k).1) :
    wt p (S.biUnion fun h => (Λ.fam k h).1) ≤ kX c d r k := by
  have h := wt_half_leG hC.toCountsG S hS (by rwa [kbG_hsz])
  rwa [kbG_hsz, hsz_cast, ← kX_eq] at h

/-- **The weight of the explanations of a mark** is at most its rate, if the failure families of
the lower levels weigh at most `kb`. -/
theorem wt_markFam_le (hC : Λ.Counts p c d r) {m : ℕ}
    (ih : ∀ k < m, ∀ h : Gd k, wt p (Λ.fam k h).1 ≤ (kb c d r k).1 ∧
      wt p (Λ.fam k h).2 ≤ (kb c d r k).2)
    (g : Gd m) (μ : Mark m) :
    wt p (Λ.markFam (fun k _ h => Λ.fam k h) g μ) ≤ νL c d r m (nlev m μ.1) μ.2 := by
  rw [νL_eq]
  exact wt_markFam_leG hC.toCountsG (by rwa [kbG_hsz]) g μ

/-- **The recursion of Knill's scheme is closed**: the failure families of every level-`m`
gadget weigh at most `kb c d r m`. -/
theorem wt_fam_le (hC : Λ.Counts p c d r) : ∀ (m : ℕ) (g : Gd m),
    wt p (Λ.fam m g).1 ≤ (kb c d r m).1 ∧ wt p (Λ.fam m g).2 ≤ (kb c d r m).2 := by
  rw [← kbG_hsz]
  exact wt_fam_leG hC.toCountsG

end Weight

/-! #### Soundness -/

section Sound

/-- **The cause of a mark**: a physical fault at a qubit, a failed local gadget (wrong, for a
damaged mark), or a Bell pair with a failed gadget in each half. -/
def Cause {m : ℕ} (g : Gd m) (Ψ : Finset Loc) (μ : Mark m) : Prop :=
  (nlev m μ.1 = 0 ∧ ∃ l ∈ Λ.phys g μ.1, l ∈ Ψ) ∨
  (nlev m μ.1 ≠ 0 ∧
    ((nlev m μ.1 < m ∧ ∃ h ∈ Λ.loc g μ.1, if μ.2 then Λ.Wrong h Ψ else Λ.Fail h Ψ) ∨
      ∃ SS ∈ Λ.bell g μ.1, (∃ h ∈ SS.1, Λ.Fail h Ψ) ∧ ∃ h ∈ SS.2, Λ.Fail h Ψ))

/-- **The hypotheses of the layout**: covered frames, separated regions, nested regions, and a
cause for every mark that holds. Fixed disjoint regions are too strong for Knill's actual
factories (consecutive teleportations share a Bell pair); `FTQCLean.FT.KnillNestedFactory` uses
the weaker per-fault-path condition `RecLayout.SoundD` (with `Sound.toSoundD`) and derives it from
the circuit model. -/
structure Sound (Λ : RecLayout Loc Gd) : Prop where
  cov : ∀ m (g : Gd m) Ψ, Cov m (Λ.E g Ψ ∪ Λ.D g Ψ) (Λ.u g Ψ)
  reg_sep : ∀ m (g : Gd m) β γ, Sep m β γ → Disjoint (Λ.reg g β) (Λ.reg g γ)
  reg_root : ∀ m (g : Gd m) β, Λ.reg g β ⊆ Λ.greg g
  phys_sub : ∀ m (g : Gd m) β, Λ.phys g β ⊆ Λ.reg g β
  loc_sub : ∀ m (g : Gd m) β, ∀ h ∈ Λ.loc g β, Λ.greg h ⊆ Λ.reg g β
  bell_sub : ∀ m (g : Gd m) β, ∀ SS ∈ Λ.bell g β,
    (∀ h ∈ SS.1, Λ.greg h ⊆ Λ.reg g β) ∧ (∀ h ∈ SS.2, Λ.greg h ⊆ Λ.reg g β) ∧
      ∀ h ∈ SS.1, ∀ h' ∈ SS.2, Disjoint (Λ.greg h) (Λ.greg h')
  cause : ∀ m (g : Gd m) Ψ (μ : Mark m), Holds (Λ.E g Ψ) (Λ.D g Ψ) μ → Λ.Cause g Ψ μ

/-- **A cause of the mark `μ` of the gadget `g` inside the set `K`**: a faulty physical location
of `K` at a qubit, a failed local gadget (wrong, for a damaged mark) whose region lies in `K`, or
a Bell pair with a failed gadget in each half, their regions in `K`. -/
def CauseIn {m : ℕ} (g : Gd m) (Ψ : Finset Loc) (μ : Mark m) (K : Finset Loc) : Prop :=
  (nlev m μ.1 = 0 ∧ ∃ l ∈ Λ.phys g μ.1, l ∈ Ψ ∧ l ∈ K) ∨
  (nlev m μ.1 ≠ 0 ∧
    ((nlev m μ.1 < m ∧ ∃ h ∈ Λ.loc g μ.1,
        (if μ.2 then Λ.Wrong h Ψ else Λ.Fail h Ψ) ∧ Λ.greg h ⊆ K) ∨
      ∃ SS ∈ Λ.bell g μ.1, (∃ h ∈ SS.1, Λ.Fail h Ψ ∧ Λ.greg h ⊆ K) ∧
        ∃ h ∈ SS.2, Λ.Fail h Ψ ∧ Λ.greg h ⊆ K))

/-- **A layout with dynamic disjointness**: covered frames; every physical location, local
gadget and Bell pair of a gadget lies in its region, the two halves of a Bell pair in disjoint
regions; and on every fault path the marks that hold have causes in regions `κ μ` that are
disjoint at separated nodes. -/
structure SoundD : Prop where
  cov : ∀ m (g : Gd m) Ψ, Cov m (Λ.E g Ψ ∪ Λ.D g Ψ) (Λ.u g Ψ)
  phys_sub : ∀ m (g : Gd m) β, Λ.phys g β ⊆ Λ.greg g
  loc_sub : ∀ m (g : Gd m) β, ∀ h ∈ Λ.loc g β, Λ.greg h ⊆ Λ.greg g
  bell_sub : ∀ m (g : Gd m) β, ∀ SS ∈ Λ.bell g β,
    (∀ h ∈ SS.1, Λ.greg h ⊆ Λ.greg g) ∧ (∀ h ∈ SS.2, Λ.greg h ⊆ Λ.greg g) ∧
      ∀ h ∈ SS.1, ∀ h' ∈ SS.2, Disjoint (Λ.greg h) (Λ.greg h')
  cause : ∀ m (g : Gd m) Ψ, ∃ κ : Mark m → Finset Loc,
    (∀ μ, Holds (Λ.E g Ψ) (Λ.D g Ψ) μ → Λ.CauseIn g Ψ μ (κ μ)) ∧
    ∀ μ μ', Holds (Λ.E g Ψ) (Λ.D g Ψ) μ → Holds (Λ.E g Ψ) (Λ.D g Ψ) μ' →
      Sep m μ.1 μ'.1 → Disjoint (κ μ) (κ μ')

variable {Λ}

theorem mem_famPick {α : Type*} [DecidableEq α] {b : Bool} {P : Finset α × Finset α} {x : α}
    (h : x ∈ famPick b P) : x ∈ P.1 ∪ P.2 := by
  cases b
  · exact mem_union_left _ h
  · exact mem_union_right _ h

omit [DecidableEq Loc] in
/-- **Static layouts are dynamic layouts**, with the region of the node of a mark as its
region. -/
theorem Sound.toSoundD (hS : Λ.Sound) : Λ.SoundD where
  cov := hS.cov
  phys_sub m g β := (hS.phys_sub m g β).trans (hS.reg_root m g β)
  loc_sub m g β h hh := (hS.loc_sub m g β h hh).trans (hS.reg_root m g β)
  bell_sub m g β SS hSS := by
    obtain ⟨h1, h2, h3⟩ := hS.bell_sub m g β SS hSS
    exact ⟨fun h hh => (h1 h hh).trans (hS.reg_root m g β),
      fun h hh => (h2 h hh).trans (hS.reg_root m g β), h3⟩
  cause m g Ψ := by
    refine ⟨fun μ => Λ.reg g μ.1, fun μ hμ => ?_, fun μ μ' _ _ hsep => hS.reg_sep m g _ _ hsep⟩
    rcases hS.cause m g Ψ μ hμ with ⟨h0, l, hl, hlΨ⟩ |
        ⟨h0, ⟨hr, h, hh, hf⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1⟩, h2, hh2, hf2⟩⟩
    · exact Or.inl ⟨h0, l, hl, hlΨ, hS.phys_sub m g μ.1 hl⟩
    · exact Or.inr ⟨h0, Or.inl ⟨hr, h, hh, hf, hS.loc_sub m g μ.1 h hh⟩⟩
    · have hb := hS.bell_sub m g μ.1 SS hSS
      exact Or.inr ⟨h0, Or.inr ⟨SS, hSS, ⟨h1, hh1, hf1, hb.1 h1 hh1⟩,
        h2, hh2, hf2, hb.2.1 h2 hh2⟩⟩

/-- The explanations of a mark lie in the region of its gadget. -/
theorem markFam_subD (hS : Λ.SoundD) {m : ℕ}
    (ih : ∀ k < m, ∀ h : Gd k, ∀ V ∈ (Λ.fam k h).1 ∪ (Λ.fam k h).2, V ⊆ Λ.greg h)
    (g : Gd m) (μ : Mark m) :
    ∀ V ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ, V ⊆ Λ.greg g := by
  intro V hV
  unfold markFam at hV
  by_cases h0 : nlev m μ.1 = 0
  · simp only [h0, ↓reduceDIte, mem_image] at hV
    obtain ⟨l, hl, rfl⟩ := hV
    exact singleton_subset_iff.2 (hS.phys_sub m g μ.1 hl)
  simp only [h0, ↓reduceDIte, mem_union] at hV
  rcases hV with hV | hV
  · by_cases hr : nlev m μ.1 < m
    · simp only [hr, ↓reduceDIte, mem_biUnion] at hV
      obtain ⟨h, hh, hV⟩ := hV
      exact (ih _ hr h V (mem_famPick hV)).trans (hS.loc_sub m g μ.1 h hh)
    · simp [hr] at hV
  · simp only [mem_biUnion, pairFam, mem_image, mem_filter] at hV
    obtain ⟨SS, hSS, ⟨V₁, V₂⟩, ⟨hV12, -⟩, rfl⟩ := hV
    obtain ⟨h1, hh1, hV1⟩ := mem_biUnion.1 (mem_product.1 hV12).1
    obtain ⟨h2, hh2, hV2⟩ := mem_biUnion.1 (mem_product.1 hV12).2
    have hb := hS.bell_sub m g μ.1 SS hSS
    exact union_subset ((ih _ (bell_lt h0) h1 V₁ (mem_union_left _ hV1)).trans (hb.1 h1 hh1))
      ((ih _ (bell_lt h0) h2 V₂ (mem_union_left _ hV2)).trans (hb.2.1 h2 hh2))

/-- The failure families of a gadget lie in its region. -/
theorem fam_subD (hS : Λ.SoundD) : ∀ (m : ℕ) (g : Gd m),
    ∀ V ∈ (Λ.fam m g).1 ∪ (Λ.fam m g).2, V ⊆ Λ.greg g := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g V hV
    rw [fam_eq] at hV
    have key : ∀ (F : Finset (Finset (Mark m))),
        ∀ V ∈ glueFam F (Λ.markFam (fun k _ h => Λ.fam k h) g), V ⊆ Λ.greg g := by
      intro F V hV
      classical
      simp only [glueFam, mem_biUnion, mem_image, mem_filter] at hV
      obtain ⟨W, -, f, ⟨hf, -⟩, rfl⟩ := hV
      intro l hl
      simp only [mem_biUnion, mem_attach, true_and] at hl
      obtain ⟨⟨μ, hμ⟩, hl⟩ := hl
      exact markFam_subD hS ih g μ _ (mem_pi.1 hf μ hμ) hl
    rcases mem_union.1 hV with hV | hV
    · exact key _ V hV
    · exact key _ V hV

/-- **The explanation of a mark from a cause in `K`**, inside `K`. -/
theorem exists_markFamD (hS : Λ.SoundD) {m : ℕ}
    (ih : ∀ k < m, ∀ (h : Gd k) Ψ, (Λ.Fail h Ψ → ∃ V ∈ (Λ.fam k h).1, V ⊆ Ψ) ∧
      (Λ.Wrong h Ψ → ∃ V ∈ (Λ.fam k h).2, V ⊆ Ψ))
    (g : Gd m) (Ψ : Finset Loc) (μ : Mark m) {K : Finset Loc} (hμ : Λ.CauseIn g Ψ μ K) :
    ∃ V ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ, V ⊆ Ψ ∧ V ⊆ K := by
  have hsub : ∀ k < m, ∀ h : Gd k, ∀ V ∈ (Λ.fam k h).1 ∪ (Λ.fam k h).2, V ⊆ Λ.greg h :=
    fun k _ h => fam_subD hS k h
  rcases hμ with ⟨h0, l, hl, hlΨ, hlK⟩ |
      ⟨h0, ⟨hr, h, hh, hfail, hK⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1, hK1⟩, h2, hh2, hf2, hK2⟩⟩
  · refine ⟨{l}, ?_, singleton_subset_iff.2 hlΨ, singleton_subset_iff.2 hlK⟩
    unfold markFam
    simp only [h0, ↓reduceDIte]
    exact mem_image_of_mem _ hl
  · have hex : ∃ V ∈ famPick μ.2 (Λ.fam _ h), V ⊆ Ψ := by
      cases hb : μ.2
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hfail
        exact (ih _ hr h Ψ).1 hfail
      · simp only [hb, ↓reduceIte] at hfail
        exact (ih _ hr h Ψ).2 hfail
    obtain ⟨V, hV, hVΨ⟩ := hex
    refine ⟨V, ?_, hVΨ, (hsub _ hr h V (mem_famPick hV)).trans hK⟩
    unfold markFam
    simp only [h0, ↓reduceDIte, hr]
    exact mem_union_left _ (mem_biUnion.2 ⟨h, hh, hV⟩)
  · have hk := bell_lt h0
    obtain ⟨V₁, hV₁, hV₁Ψ⟩ := (ih _ hk h1 Ψ).1 hf1
    obtain ⟨V₂, hV₂, hV₂Ψ⟩ := (ih _ hk h2 Ψ).1 hf2
    have hb := hS.bell_sub m g μ.1 SS hSS
    have hd : Disjoint V₁ V₂ := (hb.2.2 h1 hh1 h2 hh2).mono
      (hsub _ hk h1 V₁ (mem_union_left _ hV₁)) (hsub _ hk h2 V₂ (mem_union_left _ hV₂))
    refine ⟨V₁ ∪ V₂, ?_, union_subset hV₁Ψ hV₂Ψ,
      union_subset ((hsub _ hk h1 V₁ (mem_union_left _ hV₁)).trans hK1)
        ((hsub _ hk h2 V₂ (mem_union_left _ hV₂)).trans hK2)⟩
    unfold markFam
    simp only [h0, ↓reduceDIte]
    exact mem_union_right _ (mem_biUnion.2 ⟨SS, hSS, mem_pairFam (mem_biUnion.2 ⟨h1, hh1, hV₁⟩)
      (mem_biUnion.2 ⟨h2, hh2, hV₂⟩) hd⟩)

/-- **Disjoint explanations**: if the marks of an antichain `W` hold, they have pairwise disjoint
explanations in the fault path. -/
theorem exists_disjoint_expl (hS : Λ.SoundD) {m : ℕ}
    (ih : ∀ k < m, ∀ (h : Gd k) Ψ, (Λ.Fail h Ψ → ∃ V ∈ (Λ.fam k h).1, V ⊆ Ψ) ∧
      (Λ.Wrong h Ψ → ∃ V ∈ (Λ.fam k h).2, V ⊆ Ψ))
    (g : Gd m) (Ψ : Finset Loc) {F : Finset (Finset (Mark m))} (hF : Anti F) {W : Finset (Mark m)}
    (hW : W ∈ F) (hh : ∀ μ ∈ W, Holds (Λ.E g Ψ) (Λ.D g Ψ) μ) :
    ∃ v : Mark m → Finset Loc,
      (∀ μ ∈ W, v μ ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ ∧ v μ ⊆ Ψ) ∧
      ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Disjoint (v μ) (v μ') := by
  classical
  obtain ⟨κ, hκ, hdisj⟩ := hS.cause m g Ψ
  let V : Mark m → Finset Loc := fun μ =>
    if h : Holds (Λ.E g Ψ) (Λ.D g Ψ) μ then
      (exists_markFamD hS ih g Ψ μ (hκ μ h)).choose else ∅
  have hV : ∀ μ ∈ W, V μ ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ ∧ V μ ⊆ Ψ ∧ V μ ⊆ κ μ :=
    fun μ hμ => by
      simp only [V, hh μ hμ, ↓reduceDIte]
      exact (exists_markFamD hS ih g Ψ μ (hκ μ (hh μ hμ))).choose_spec
  exact ⟨V, fun μ hμ => ⟨(hV μ hμ).1, (hV μ hμ).2.1⟩, fun μ hμ μ' hμ' hne =>
    (hdisj μ μ' (hh μ hμ) (hh μ' hμ') (hF W hW μ hμ μ' hμ' hne)).mono
      (hV μ hμ).2.2 (hV μ' hμ').2.2⟩

/-- **Soundness of the failure families with a dynamic layout**: a decoding that is not correct
(wrong) contains a member of the failure family `.1` (`.2`) of its gadget. -/
theorem fail_soundD (hS : Λ.SoundD) : ∀ (m : ℕ) (g : Gd m) (Ψ : Finset Loc),
    (Λ.Fail g Ψ → ∃ V ∈ (Λ.fam m g).1, V ⊆ Ψ) ∧ (Λ.Wrong g Ψ → ∃ V ∈ (Λ.fam m g).2, V ⊆ Ψ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro g Ψ
    have hwit := decF_wit m (Λ.E g Ψ) (Λ.D g Ψ) (Λ.u g Ψ) (hS.cov m g Ψ)
    have glue : ∀ F : Finset (Finset (Mark m)), Anti F → ∀ W ∈ F,
        (∀ μ ∈ W, Holds (Λ.E g Ψ) (Λ.D g Ψ) μ) →
        ∃ V ∈ glueFam F (Λ.markFam (fun k _ h => Λ.fam k h) g), V ⊆ Ψ := by
      intro F hF W hW hh
      obtain ⟨V, hV, hdisj⟩ := exists_disjoint_expl hS ih g Ψ hF hW hh
      exact ⟨W.biUnion V, mem_glueFam hW V (fun μ hμ => (hV μ hμ).1) hdisj,
        biUnion_subset.2 fun μ hμ => (hV μ hμ).2⟩
    refine ⟨fun hf => ?_, fun hf => ?_⟩
    · obtain ⟨W, hW, hh⟩ := hwit.1 hf
      rw [fam_eq]
      exact glue _ (witF_sep m).1 W hW hh
    · obtain ⟨W, hW, hh⟩ := hwit.2 hf.1 hf.2
      rw [fam_eq]
      exact glue _ (witF_sep m).2 W hW hh

/-- **Soundness of the failure families**: a decoding that is not correct (wrong) contains a
member of the failure family `.1` (`.2`) of its gadget. -/
theorem fail_sound (hS : Λ.Sound) (m : ℕ) (g : Gd m) (Ψ : Finset Loc) :
    (Λ.Fail g Ψ → ∃ V ∈ (Λ.fam m g).1, V ⊆ Ψ) ∧ (Λ.Wrong g Ψ → ∃ V ∈ (Λ.fam m g).2, V ⊆ Ψ) :=
  fail_soundD hS.toSoundD m g Ψ

/-- **The layout gives the hypothesis `hV` of the level reduction** at every gadget, with the
explanations of the marks as families. -/
theorem hV_of_layout (hS : Λ.Sound) {n : ℕ} (g : Gd n) :
    ∀ Ψ, ∀ W ∈ (witF n).1, (∀ μ ∈ W, Holds (Λ.E g Ψ) (Λ.D g Ψ) μ) →
      ∃ v : Mark n → Finset Loc,
        (∀ μ ∈ W, v μ ∈ Λ.markFam (fun k _ h => Λ.fam k h) g μ ∧ v μ ⊆ Ψ) ∧
        ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Disjoint (v μ) (v μ') :=
  fun Ψ _ hW hh => exists_disjoint_expl hS.toSoundD
    (fun k _ h => fail_soundD hS.toSoundD k h) g Ψ (witF_sep n).1 hW hh

end Sound

/-! #### The threshold -/

section Threshold

variable [Fintype Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ} {c d : ℕ} {r : ℝ} {Λ}

open scoped Classical in
/-- **The decoding of a level-`n` gadget fails rarely** (dynamic layout, halves of `hs k`
gadgets): with probability at most `(kbG c d r hs n).1`, and it is wrong with probability at most
`(kbG c d r hs n).2`. -/
theorem prob_fail_leDG {hs : ℕ → ℕ} (hw : IsLocalStochastic w p) (hC : Λ.CountsG p c d r hs)
    (hS : Λ.SoundD) {n : ℕ} (g : Gd n) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kbG c d r (fun k => hs k) n).1 ∧
      ∑ Ψ with Λ.Wrong g Ψ, w Ψ ≤ (kbG c d r (fun k => hs k) n).2 :=
  ⟨(hw.sum_le_sum_of_exists_subset _ _ fun Ψ h => (fail_soundD hS n g Ψ).1 h).trans
      (wt_fam_leG hC n g).1,
    (hw.sum_le_sum_of_exists_subset _ _ fun Ψ h => (fail_soundD hS n g Ψ).2 h).trans
      (wt_fam_leG hC n g).2⟩

open scoped Classical in
/-- **The decoding of a level-`n` gadget fails rarely** (dynamic layout): with probability at
most `(kb c d r n).1`, and it is wrong with probability at most `(kb c d r n).2`. -/
theorem prob_fail_leD (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.SoundD)
    {n : ℕ} (g : Gd n) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kb c d r n).1 ∧ ∑ Ψ with Λ.Wrong g Ψ, w Ψ ≤ (kb c d r n).2 := by
  rw [← kbG_hsz]
  exact prob_fail_leDG hw hC.toCountsG hS g

open scoped Classical in
/-- **The threshold of Knill's recursive scheme with a dynamic layout.** With `κ = kκ c d` and
`κ (4 + d) r ≤ 1`, the decoding of a level-`(2 k + 1)` gadget fails with probability at most
`(κ (4 + d) r) ^ (2 ^ k) / κ`. -/
theorem prob_fail_odd_leD (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.SoundD)
    (hr1 : kκ c d * ((4 + d) * r) ≤ 1) (k : ℕ) (g : Gd (2 * k + 1)) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kκ c d * ((4 + d) * r)) ^ (2 ^ k) / kκ c d :=
  (prob_fail_leD hw hC hS g).1.trans
    (kb_odd_le (Nat.cast_nonneg c) (Nat.cast_nonneg d) hC.r_nonneg hr1 k).1

open scoped Classical in
/-- **Failed gadgets with disjoint regions are jointly local stochastic** (dynamic layout). -/
theorem prob_all_fail_leD (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.SoundD)
    {ι : Type*} (T : Finset ι) (lev : ι → ℕ) (g : (i : ι) → Gd (lev i))
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Λ.greg (g i)) (Λ.greg (g j))) :
    ∑ Ψ with ∀ i ∈ T, Λ.Fail (g i) Ψ, w Ψ ≤ ∏ i ∈ T, (kb c d r (lev i)).1 := by
  refine (hw.sum_le_prod_of_disjoint_witness T (fun i => (Λ.fam (lev i) (g i)).1) _
    fun Ψ hΨ => ?_).trans ?_
  · let V : ι → Finset Loc := fun i =>
      if h : i ∈ T then ((fail_soundD hS _ (g i) Ψ).1 (hΨ i h)).choose else ∅
    have hV : ∀ i ∈ T, V i ∈ (Λ.fam (lev i) (g i)).1 ∧ V i ⊆ Ψ := fun i hi => by
      simp only [V, hi, ↓reduceDIte]
      exact ((fail_soundD hS _ (g i) Ψ).1 (hΨ i hi)).choose_spec
    refine ⟨V, hV, fun i hi j hj hij => (hdisj i hi j hj hij).mono ?_ ?_⟩
    · exact fam_subD hS _ (g i) _ (mem_union_left _ (hV i hi).1)
    · exact fam_subD hS _ (g j) _ (mem_union_left _ (hV j hj).1)
  · exact prod_le_prod₀ (fun i _ => wt_nonneg hC.rate_nonneg _) fun i _ =>
      (wt_fam_le hC (lev i) (g i)).1

open scoped Classical in
/-- **The decoding of a level-`n` gadget fails rarely**: with probability at most
`(kb c d r n).1`, and it is wrong with probability at most `(kb c d r n).2`. -/
theorem prob_fail_le (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.Sound)
    {n : ℕ} (g : Gd n) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kb c d r n).1 ∧ ∑ Ψ with Λ.Wrong g Ψ, w Ψ ≤ (kb c d r n).2 :=
  prob_fail_leD hw hC hS.toSoundD g

open scoped Classical in
/-- **The threshold of Knill's recursive scheme with a layout.** With `κ = kκ c d` and
`κ (4 + d) r ≤ 1`, the decoding of a level-`(2 k + 1)` gadget fails with probability at most
`(κ (4 + d) r) ^ (2 ^ k) / κ`. -/
theorem prob_fail_odd_le (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.Sound)
    (hr1 : kκ c d * ((4 + d) * r) ≤ 1) (k : ℕ) (g : Gd (2 * k + 1)) :
    ∑ Ψ with Λ.Fail g Ψ, w Ψ ≤ (kκ c d * ((4 + d) * r)) ^ (2 ^ k) / kκ c d :=
  prob_fail_odd_leD hw hC hS.toSoundD hr1 k g

open scoped Classical in
/-- **Failed gadgets are local stochastic at the next level.** The decodings of gadgets `g i`
(`i ∈ T`, of levels `lev i`) with pairwise disjoint regions all fail with probability at most
`∏ i ∈ T, (kb c d r (lev i)).1`: the failures of level-`n` gadgets are jointly local stochastic
with the rate `(kb c d r n).1`, the input of the next level of the recursion. -/
theorem prob_all_fail_le (hw : IsLocalStochastic w p) (hC : Λ.Counts p c d r) (hS : Λ.Sound)
    {ι : Type*} (T : Finset ι) (lev : ι → ℕ) (g : (i : ι) → Gd (lev i))
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (Λ.greg (g i)) (Λ.greg (g j))) :
    ∑ Ψ with ∀ i ∈ T, Λ.Fail (g i) Ψ, w Ψ ≤ ∏ i ∈ T, (kb c d r (lev i)).1 :=
  prob_all_fail_leD hw hC hS.toSoundD T lev g hdisj

end Threshold

end RecLayout

/-! ### A satisfiable instance: the records of every level -/

section Record

variable (K : ℕ)

/-- The locations of the record instance: a qubit of a block of every level `m ≤ K`. -/
abbrev RLoc : Type := (m : Fin (K + 1)) × Pos m

/-- The qubits of the level-`m` record that are faulty on `Ψ`. -/
def rqs (m : ℕ) (Ψ : Finset (RLoc K)) : Finset (Pos m) :=
  if h : m < K + 1 then univ.filter fun π => (⟨⟨m, h⟩, π⟩ : RLoc K) ∈ Ψ else ∅

open scoped Classical in
/-- The locations of the qubits below a node. -/
noncomputable def rreg {m : ℕ} (β : Node m) : Finset (RLoc K) :=
  if h : m < K + 1 then (univ.filter fun π => NodeLe m β (leaf m π)).image
    fun π => (⟨⟨m, h⟩, π⟩ : RLoc K) else ∅

/-- The location of the qubit at a node (none if the node is not a qubit). -/
def rphys {m : ℕ} (β : Node m) : Finset (RLoc K) :=
  if h : m < K + 1 then (univ.filter fun π => leaf m π = β).image
    fun π => (⟨⟨m, h⟩, π⟩ : RLoc K) else ∅

/-- **The record layout**: one gadget per level, the decoding of a level-`m` record whose qubits
carry an `X` error at every faulty location; no flags, no local gadgets, no Bell pairs. -/
noncomputable def recordLayout : RecLayout (RLoc K) fun _ => Unit where
  reg := fun {m} _ β => rreg K (m := m) β
  loc := fun _ _ => ∅
  bell := fun _ _ => ∅
  phys := fun {m} _ β => rphys K (m := m) β
  E := fun _ _ => ∅
  D := fun {m} _ Ψ => (rqs K m Ψ).image (leaf m)
  u := fun {m} _ Ψ => Symp.mk (fun π => if π ∈ rqs K m Ψ then 1 else 0) 0

theorem recordLayout_sound : (recordLayout K).Sound := by
  classical
  constructor
  · intro m _ Ψ
    refine Cov.mono (fun β hβ => ?_) (cov_support m _)
    obtain ⟨π, hπ, rfl⟩ := mem_image.1 hβ
    refine mem_union_right _ (mem_image.2 ⟨π, ?_, rfl⟩)
    rw [Symp.mem_support] at hπ
    by_contra h
    change ¬ (if π ∈ rqs K m Ψ then (1 : F2) else 0) = 0 ∨ ¬ (0 : F2) = 0 at hπ
    simp [h] at hπ
  · intro m _ β γ hsep
    change Disjoint (rreg K β) (rreg K γ)
    unfold rreg
    split_ifs with h
    · refine disjoint_left.2 fun l hl hl' => ?_
      obtain ⟨π, hπ, rfl⟩ := mem_image.1 hl
      obtain ⟨π', hπ', hπ'eq⟩ := mem_image.1 hl'
      have : π' = π := eq_of_heq (Sigma.mk.inj_iff.1 hπ'eq).2
      subst this
      rcases nodeLe_total_of_le m (mem_filter.1 hπ).2 (mem_filter.1 hπ').2 with h1 | h1
      · exact hsep.1 h1
      · exact hsep.2 h1
    · exact disjoint_empty_left _
  · intro m _ β l hl
    change l ∈ rreg K β at hl
    change l ∈ rreg K (root m)
    unfold rreg at hl ⊢
    split_ifs at hl ⊢ with h
    · obtain ⟨π, -, rfl⟩ := mem_image.1 hl
      exact mem_image.2 ⟨π, mem_filter.2 ⟨mem_univ _, root_nodeLe m _⟩, rfl⟩
    · exact hl
  · intro m _ β l hl
    change l ∈ rphys K β at hl
    change l ∈ rreg K β
    unfold rphys at hl
    unfold rreg
    split_ifs at hl ⊢ with h
    · obtain ⟨π, hπ, rfl⟩ := mem_image.1 hl
      refine mem_image.2 ⟨π, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
      rw [(mem_filter.1 hπ).2]
      exact nodeLe_refl m β
    · exact hl
  · intro m _ β h hh
    exact absurd hh (notMem_empty _)
  · intro m _ β SS hSS
    exact absurd hSS (notMem_empty _)
  · intro m _ Ψ μ hμ
    have hD : μ.1 ∈ (rqs K m Ψ).image (leaf m) := by
      rcases μ with ⟨β, _ | _⟩
      · simpa [Holds, recordLayout] using hμ
      · simpa [Holds, recordLayout] using hμ
    obtain ⟨π, hπ, hβ⟩ := mem_image.1 hD
    have hl0 : nlev m μ.1 = 0 := by rw [← hβ]; exact nlev_leaf m π
    refine Or.inl ⟨hl0, ?_⟩
    unfold rqs at hπ
    split_ifs at hπ with h
    · refine ⟨⟨⟨m, h⟩, π⟩, ?_, (mem_filter.1 hπ).2⟩
      change _ ∈ rphys K μ.1
      unfold rphys
      simp only [h, ↓reduceDIte]
      exact mem_image.2 ⟨π, mem_filter.2 ⟨mem_univ _, hβ⟩, rfl⟩
    · exact absurd hπ (notMem_empty _)

theorem recordLayout_counts {p : RLoc K → ℝ} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l) (hq : ∀ l, p l ≤ q) :
    (recordLayout K).Counts p 0 0 q := by
  have hq0 : 0 ≤ q := (hp0 ⟨0, ()⟩).trans (hq _)
  refine ⟨hp0, hq0, fun _ _ _ => by simp [recordLayout], fun _ _ _ => by simp [recordLayout],
    fun _ _ _ SS hSS => absurd hSS (notMem_empty _), fun m _ β _ => ?_⟩
  change ∑ l ∈ rphys K β, p l ≤ q
  unfold rphys
  split_ifs with h
  · have hcard : #((univ.filter fun π => leaf m π = β).image
        fun π => (⟨⟨m, h⟩, π⟩ : RLoc K)) ≤ 1 := by
      refine card_image_le.trans (card_le_one.2 fun π hπ π' hπ' => ?_)
      exact leaf_injective m ((mem_filter.1 hπ).2.trans (mem_filter.1 hπ').2.symm)
    calc _ ≤ #((univ.filter fun π => leaf m π = β).image
          fun π => (⟨⟨m, h⟩, π⟩ : RLoc K)) • q := sum_le_card_nsmul _ _ q fun l _ => hq l
      _ ≤ 1 • q := by
          rw [nsmul_eq_mul, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq0
      _ = q := one_nsmul q
  · simpa using hq0

open scoped Classical in
/-- **The record instance**: under independent faults of rate `q` on the qubits, the flagged
decoding (without flags) of the level-`n` record (`n ≤ K`) fails with probability at most
`(eb q n).1`, recovering `KnillConcat.eb` from the recursive layout. -/
theorem recordLayout_prob_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ) :
    ∑ Ψ with (recordLayout K).Fail (m := n) () Ψ, faultWeight (fun _ : RLoc K => q) Ψ ≤
      (eb q n).1 := by
  have h := (RecLayout.prob_fail_le (isLocalStochastic_faultWeight (fun _ => hq0) fun _ => hq1)
    (recordLayout_counts K (fun _ => hq0) fun _ => le_rfl) (recordLayout_sound K)
    (n := n) ()).1
  rwa [Nat.cast_zero, kb_zero_eq_eb] at h

end Record

/-! ### A circuit instance: the records of a Knill computation -/

section Circuit

/-- The value `x` at the level `n`, and `d m` at the other levels. -/
def atLev (β : ℕ → Type*) (n : ℕ) (x : β n) (d : ∀ m, β m) (m : ℕ) : β m :=
  if h : n = m then h ▸ x else d m

@[simp] theorem atLev_self (β : ℕ → Type*) (n : ℕ) (x : β n) (d : ∀ m, β m) :
    atLev β n x d n = x := by
  simp [atLev]

theorem atLev_ne (β : ℕ → Type*) {n m : ℕ} (x : β n) (d : ∀ m, β m) (h : n ≠ m) :
    atLev β n x d m = d m := by
  simp [atLev, h]

variable {k n T : ℕ}

/-- **The step whose record window contains a location**: the output locations of step `s`
(second Bell qubit, correction) enter the record of step `s + 1`, the other locations of step
`s` (first Bell qubit, Bell measurement, transversal `CNOT`) the record of step `s`. -/
def wstep : Loc k n T → ℕ
  | .inl (_, _, .inl ()) => 0
  | .inl (_, _, .inr (.inl (s, .bell2))) => s + 1
  | .inl (_, _, .inr (.inl (s, .corr))) => s + 1
  | .inl (_, _, .inr (.inl (s, _))) => s
  | .inl (_, _, .inr (.inr ())) => T
  | .inr (s, _) => s

/-- **The windows of the records of distinct steps are disjoint.** -/
theorem wstep_of_mem_win (G : ℕ → Gate k n) {t : Fin T} {b : Fin k} {x : Pos n}
    {l : Loc k n T} (hl : l ∈ win G t b x) : wstep l = t := by
  rcases mem_union.1 hl with h | h
  · obtain ⟨b', -, h'⟩ := mem_biUnion.1 h
    unfold prevLocs at h'
    split_ifs at h' with h0 h1
    · rw [mem_singleton.1 h']
      exact h0.symm
    · rcases mem_insert.1 h' with h' | h'
      · rw [h']
        change (t : ℕ) - 1 + 1 = t
        omega
      · rw [mem_singleton.1 h']
        change (t : ℕ) - 1 + 1 = t
        omega
    · exact absurd h' (notMem_empty _)
  · simp only [mem_insert, mem_singleton] at h
    rcases h with h | h | h | h | h <;> (rw [h]; rfl)

variable (G : ℕ → Gate k n) (real : Finset (Loc k n T) → Faults k n)

open scoped Classical in
/-- **The layout of the records of a Knill computation** (`FTQCLean.FT.KnillComputation`): one
gadget per step and block, the decoding of its record fault at level `n`, whose qubit `x` is
damaged when a location of its window at `x` is faulty; the region of a node is the union of the
windows of the qubits below it. -/
noncomputable def compLayout : RecLayout (Loc k n T) fun _ => Fin T × Fin k where
  reg := fun {m} g => atLev (fun m => Node m → Finset (Loc k n T)) n
    (fun β => (univ.filter fun x => NodeLe n β (leaf n x)).biUnion (win G g.1 g.2))
    (fun _ _ => ∅) m
  loc := fun _ _ => ∅
  bell := fun _ _ => ∅
  phys := fun {m} g => atLev (fun m => Node m → Finset (Loc k n T)) n
    (fun β => (univ.filter fun x => leaf n x = β).biUnion (win G g.1 g.2)) (fun _ _ => ∅) m
  E := fun _ _ => ∅
  D := fun {m} g Ψ => atLev (fun m => Finset (Node m)) n
    ((Symp.support (recFaultAt G (real Ψ) g.1 g.2)).image (leaf n)) (fun _ => ∅) m
  u := fun {m} g Ψ => atLev (fun m => Symp (Pos m) F2) n (recFaultAt G (real Ψ) g.1 g.2)
    (fun _ => 0) m

open scoped Classical in
theorem compLayout_reg {m : ℕ} (g : Fin T × Fin k) :
    (compLayout G real).reg (m := m) g = atLev (fun m => Node m → Finset (Loc k n T)) n
      (fun β => (univ.filter fun x => NodeLe n β (leaf n x)).biUnion (win G g.1 g.2))
      (fun _ _ => ∅) m := rfl

theorem compLayout_phys {m : ℕ} (g : Fin T × Fin k) :
    (compLayout G real).phys (m := m) g = atLev (fun m => Node m → Finset (Loc k n T)) n
      (fun β => (univ.filter fun x => leaf n x = β).biUnion (win G g.1 g.2))
      (fun _ _ => ∅) m := rfl

theorem compLayout_D {m : ℕ} (g : Fin T × Fin k) (Ψ : Finset (Loc k n T)) :
    (compLayout G real).D (m := m) g Ψ = atLev (fun m => Finset (Node m)) n
      ((Symp.support (recFaultAt G (real Ψ) g.1 g.2)).image (leaf n)) (fun _ => ∅) m := rfl

theorem compLayout_u {m : ℕ} (g : Fin T × Fin k) (Ψ : Finset (Loc k n T)) :
    (compLayout G real).u (m := m) g Ψ = atLev (fun m => Symp (Pos m) F2) n
      (recFaultAt G (real Ψ) g.1 g.2) (fun _ => 0) m := rfl

theorem compLayout_E {m : ℕ} (g : Fin T × Fin k) (Ψ : Finset (Loc k n T)) :
    (compLayout G real).E (m := m) g Ψ = ∅ := rfl

theorem compLayout_fail_iff (g : Fin T × Fin k) (Ψ : Finset (Loc k n T)) :
    (compLayout G real).Fail (m := n) g Ψ ↔ Fail G (real Ψ) g.1 g.2 := by
  unfold RecLayout.Fail
  rw [compLayout_E, compLayout_u, atLev_self, decF_empty]
  rfl

theorem compLayout_sound (hreal : PostSelected.IsRealization supp real) :
    (compLayout G real).Sound := by
  classical
  have hwin : ∀ (g : Fin T × Fin k) x y l, l ∈ win G g.1 g.2 x → l ∈ win G g.1 g.2 y →
      x = y := fun g x y l hx hy =>
    (posOf_of_mem_win G hx).symm.trans (posOf_of_mem_win G hy)
  have hD0 : ∀ {m : ℕ} (g : Fin T × Fin k) Ψ (μ : Mark m),
      Holds ((compLayout G real).E g Ψ) ((compLayout G real).D g Ψ) μ →
      μ.1 ∈ (compLayout G real).D g Ψ := by
    intro m g Ψ μ hμ
    rw [compLayout_E] at hμ
    rcases μ with ⟨β, _ | _⟩
    · simpa [Holds] using hμ
    · simpa [Holds] using hμ
  constructor
  · intro m g Ψ
    rw [compLayout_E, compLayout_D, compLayout_u, empty_union]
    by_cases h : n = m
    · subst h
      rw [atLev_self, atLev_self]
      exact cov_support n _
    · rw [atLev_ne _ _ _ h, atLev_ne _ _ _ h]
      exact cov_zero m _
  · intro m g β γ hsep
    rw [compLayout_reg]
    by_cases h : n = m
    · subst h
      rw [atLev_self]
      refine disjoint_left.2 fun l hl hl' => ?_
      obtain ⟨x, hx, hlx⟩ := mem_biUnion.1 hl
      obtain ⟨y, hy, hly⟩ := mem_biUnion.1 hl'
      have hxy := hwin g x y l hlx hly
      subst hxy
      rcases nodeLe_total_of_le n (mem_filter.1 hx).2 (mem_filter.1 hy).2 with h1 | h1
      · exact hsep.1 h1
      · exact hsep.2 h1
    · rw [atLev_ne _ _ _ h]
      exact disjoint_empty_left _
  · intro m g β l hl
    rw [RecLayout.greg, compLayout_reg]
    rw [compLayout_reg] at hl
    by_cases h : n = m
    · subst h
      rw [atLev_self] at hl ⊢
      obtain ⟨x, -, hlx⟩ := mem_biUnion.1 hl
      exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, root_nodeLe n _⟩, hlx⟩
    · rw [atLev_ne _ _ _ h] at hl
      exact absurd hl (notMem_empty _)
  · intro m g β l hl
    rw [compLayout_reg]
    rw [compLayout_phys] at hl
    by_cases h : n = m
    · subst h
      rw [atLev_self] at hl ⊢
      obtain ⟨x, hx, hlx⟩ := mem_biUnion.1 hl
      refine mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, ?_⟩, hlx⟩
      rw [(mem_filter.1 hx).2]
      exact nodeLe_refl n β
    · rw [atLev_ne _ _ _ h] at hl
      exact absurd hl (notMem_empty _)
  · intro m g β h hh
    exact absurd hh (notMem_empty _)
  · intro m g β SS hSS
    exact absurd hSS (notMem_empty _)
  · intro m g Ψ μ hμ
    have hD := hD0 g Ψ μ hμ
    rw [compLayout_D] at hD
    by_cases h : n = m
    · subst h
      rw [atLev_self] at hD
      obtain ⟨x, hx, hβ⟩ := mem_image.1 hD
      obtain ⟨l, hl, hlw⟩ := support_recFaultAt G g.1 g.2 hx
      refine Or.inl ⟨by rw [← hβ]; exact nlev_leaf n x, l, ?_, hreal Ψ hl⟩
      rw [compLayout_phys, atLev_self]
      exact mem_biUnion.2 ⟨x, mem_filter.2 ⟨mem_univ _, hβ⟩, hlw⟩
    · rw [atLev_ne _ _ _ h] at hD
      exact absurd hD (notMem_empty _)

theorem compLayout_counts {p : Loc k n T → ℝ} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l) (hq : ∀ l, p l ≤ q)
    (hq0 : 0 ≤ q) : (compLayout G real).Counts p 0 0 (9 * q) := by
  classical
  refine ⟨hp0, by positivity, fun _ _ _ => by simp [compLayout],
    fun _ _ _ => by simp [compLayout], fun _ _ _ SS hSS => absurd hSS (notMem_empty _),
    fun m g β _ => ?_⟩
  rw [compLayout_phys]
  by_cases h : n = m
  · subst h
    rw [atLev_self]
    have h1 : #(univ.filter fun x => leaf n x = β) ≤ 1 :=
      card_le_one.2 fun x hx y hy =>
        leaf_injective n ((mem_filter.1 hx).2.trans (mem_filter.1 hy).2.symm)
    have hcard : #((univ.filter fun x => leaf n x = β).biUnion (win G g.1 g.2)) ≤ 9 :=
      card_biUnion_le.trans ((sum_le_card_nsmul _ _ 9 fun x _ => card_win_le G _ _ x).trans
        (by rw [smul_eq_mul]; nlinarith))
    calc _ ≤ #((univ.filter fun x => leaf n x = β).biUnion (win G g.1 g.2)) • q :=
          sum_le_card_nsmul _ _ q fun l _ => hq l
      _ ≤ 9 * q := by
          rw [nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hq0
  · rw [atLev_ne _ _ _ h]
    simpa using hq0

variable {w : Finset (Loc k n T) → ℝ} {p : Loc k n T → ℝ} {q : ℝ}

open scoped Classical in
/-- **The record failures of distinct steps are jointly local stochastic.** Under local
stochastic noise of rate at most `q` per location, the decodings of the records of a set `S` of
(step, block) pairs with pairwise distinct steps all fail with probability at most
`(eb (9 q) n).1 ^ #S`: the failures of the level-`n` teleportations of a Knill computation are
local stochastic faults of the logical circuit, not only individually rare. -/
theorem prob_records_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : PostSelected.IsRealization supp real) (S : Finset (Fin T × Fin k))
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → x.1 ≠ y.1) :
    ∑ Ψ with ∀ x ∈ S, Fail G (real Ψ) x.1 x.2, w Ψ ≤ (eb (9 * q) n).1 ^ #S := by
  have h := RecLayout.prob_all_fail_le hw (compLayout_counts G real hw.rate_nonneg hq hq0)
    (compLayout_sound G real hreal) S (fun _ => n) id fun x hx y hy hxy => by
      rw [RecLayout.greg, RecLayout.greg, compLayout_reg, compLayout_reg, atLev_self, atLev_self]
      refine disjoint_left.2 fun l hl hl' => hS x hx y hy hxy ?_
      obtain ⟨a, -, ha⟩ := mem_biUnion.1 hl
      obtain ⟨b, -, hb⟩ := mem_biUnion.1 hl'
      exact Fin.ext ((wstep_of_mem_win G ha).symm.trans (wstep_of_mem_win G hb))
  simp only [id, compLayout_fail_iff, Nat.cast_zero, kb_zero_eq_eb, prod_const] at h
  exact h

end Circuit

end KnillConcat
