/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Knill.Computation

/-!
# Knill's `C4/C6` decoding with flags from lower-level gadgets: the level reduction

In Knill's recursive scheme (Knill, Nature 434, 39 (2005); Gottesman, Section 16.1, titled only;
book lines L8921, L13867, L15313) every level-`(m + 1)` operation is carried out by level-`m`
gadgets, each ending with a level-`m` error-correcting teleportation. A level-`m` gadget can fail
in two ways: its decoding is **flagged** (the failure is detected, the logical value of the block
is known to be lost), or it is **wrong** (an undetected logical error). At the next decoding of the
level-`(m + 1)` block, a sub-block whose gadget was flagged is an *erasure*, which the flagged
`C6` correction repairs; a sub-block with an undetected error is arbitrary. This file proves that
Knill's hierarchical decoder, fed with these erasures, fails only through witness sets of such
events, and that the resulting recursion has a threshold.

## Model

* `KnillConcat.Node n`: the nodes of a level-`n` block (the block itself, `root n`, or a node of one
  of its sub-blocks); the node of a level-`0` block is its qubit. `KnillConcat.nlev` is the level of
  a node.
* `KnillConcat.Cov n D u`: the frame `u` is **covered** by the damaged nodes `D`: at every node,
  either it is damaged or all its sub-blocks are covered (a qubit is covered when it is damaged or
  carries no error). Physical faults are damaged qubits; a damaged block may carry any frame.
  The decoding is analysed for frames covered by `E ∪ D`: flagged blocks may carry any frame.
* `KnillConcat.decF corr n E u`: the hierarchical decoder in which the blocks of the **flag set**
  `E` are erased (decoded to `none`) whatever their record. `KnillConcat.decF_empty`: without
  flags it is `KnillConcat.dec`.
* `KnillConcat.Mark n = Node n × Bool` and `KnillConcat.Holds E D`: the mark `(β, true)` holds when
  `β` is damaged, `(β, false)` when `β` is flagged or damaged.

## Main results

* `KnillConcat.decF_add`: the flagged decoder is equivariant under the normalizer.
* `KnillConcat.decF_wit` (**the witnesses of Knill's flagged decoding**): with `C4` detection and
  flagged `C6` correction, a decoding that is not correct contains a witness set of
  `(KnillConcat.witF n).1` among the marks that hold, a wrong decoding one of
  `(KnillConcat.witF n).2`: a flagged or damaged block, or two sub-blocks that are not correct, or
  (at a `C6` level) one wrong sub-block, recursively.
* `KnillConcat.sum_witF_le`: with rates `ν m b` per mark at level `m`, the witnesses weigh at most
  `KnillConcat.ebF ν n`.
* `KnillConcat.prob_decF_ne_le` (**level reduction**): if the events of the marks are local
  stochastic in the sense that the marks of every witness set that hold have pairwise disjoint
  witnesses in the fault path (families `𝒱`), the decoding fails with probability at most the
  weight of the witness sets.
* `KnillConcat.ebF_le_kb`, `KnillConcat.kb_odd_le` (**the threshold of the recursive scheme**):
  if every node of level `1 ≤ m < n` is flagged or damaged at most at the rate of `c` level-`m`
  gadgets (each failing at the rate `kb m` of this very recursion), every Bell pair of level
  `m + 1` is damaged as a whole at most at the rate `d X_m ^ 2` (two failed level-`m` gadgets
  in its verified preparation, or its starvation), and qubits at rate `r`, then the level-`n`
  decoding fails with probability at most `(kb c d r n).1`, and at level `2 k + 1` at most
  `(κ (4 + d) r) ^ (2 ^ k) / κ` with `κ = (3 + d) A² (μ² + 3 A)`, `μ = (3 + d) A² + 3 A`,
  `A = 1 + c` (`κ = 117` for `c = d = 0`, recovering `KnillConcat.eb_odd_le`).
* `KnillConcat.kbG`, `KnillConcat.ebF_le_kbG`: the same recursion when a half of a Bell pair of
  level `m + 1` holds at most `h m` level-`m` gadgets; `kb` is the case `h = kH c`
  (`KnillConcat.kb_eq_kbG`), and singleton halves are `h = 1`.
* `KnillConcat.decF_wit_instance`, `KnillConcat.prob_decF_instance`,
  `KnillConcat.ebF_le_kb_instance`, `KnillConcat.kb_instance`: the hypotheses are satisfiable.
* The rates of the marks of a level-`(m + 1)` block delivered by a level-`m` computation
  (flagged, wrong and physical) are derived in `FTQCLean.FT.Knill.RecursiveBell`.

## Restrictions

* The level-reduction hypothesis (`hV` of `KnillConcat.prob_decF_ne_le`) and the gadget counts
  `c`, `d` are not derived in this file from a circuit-level layout of the full recursive
  simulation: the file proves the decoding-level reduction and the recursion. The layout (which
  gadget acts on which block in which window, and the disjointness of their locations) is
  constructed and proved sound in `FTQCLean.FT.Knill.TopComputation`
  (`KnillConcat.Top.layout_soundD`).
* A verified level-`(m + 1)` Bell-pair preparation in which one failed level-`m` gadget damages at
  most one sub-block of each Bell block is what makes `d X_m ^ 2` quadratic; it is not proved
  here for the `C6` encoders.
* The `C4` level detects only (an erased qubit flags its `C4` block), as in
  `KnillConcat.knillCorr`.
-/

open Finset KnillHTower

namespace KnillConcat

/-! ### Nodes -/

/-- **The nodes of a level-`n` block**: the block itself (`none`) or a node of one of its
sub-blocks; the node of a level-`0` block is its qubit. -/
def Node : ℕ → Type
  | 0 => Unit
  | n + 1 => Option (Lev n × Node n)

instance instFintypeNode : ∀ n, Fintype (Node n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := instFintypeNode n
    inferInstanceAs (Fintype (Option (Lev n × Node n)))

instance instDecidableEqNode : ∀ n, DecidableEq (Node n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => letI := instDecidableEqNode n
    inferInstanceAs (DecidableEq (Option (Lev n × Node n)))

/-- The block itself. -/
def root : ∀ n, Node n
  | 0 => ()
  | _ + 1 => none

/-- The node `β` of the sub-block `j`. -/
def child {n : ℕ} (j : Lev n) (β : Node n) : Node (n + 1) := some (j, β)

theorem child_inj {n : ℕ} {j j' : Lev n} {β β' : Node n} (h : child j β = child j' β') :
    j = j' ∧ β = β' := by
  have := Option.some.inj h
  exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

theorem child_ne_root {n : ℕ} (j : Lev n) (β : Node n) : child j β ≠ root (n + 1) :=
  Option.some_ne_none _

/-- The level of a node. -/
def nlev : (n : ℕ) → Node n → ℕ
  | 0, _ => 0
  | n + 1, none => n + 1
  | n + 1, some (_, β) => nlev n β

@[simp] theorem nlev_root : ∀ n, nlev n (root n) = n
  | 0 => rfl
  | _ + 1 => rfl

@[simp] theorem nlev_child {n : ℕ} (j : Lev n) (β : Node n) : nlev (n + 1) (child j β) = nlev n β :=
  rfl

/-- The nodes of `S` below the sub-block `j`. -/
def nsub {n : ℕ} (j : Lev n) (S : Finset (Node (n + 1))) : Finset (Node n) :=
  univ.filter fun β => child j β ∈ S

@[simp] theorem mem_nsub {n : ℕ} {j : Lev n} {S : Finset (Node (n + 1))} {β : Node n} :
    β ∈ nsub j S ↔ child j β ∈ S := by
  simp [nsub]

theorem nsub_union {n : ℕ} (j : Lev n) (S S' : Finset (Node (n + 1))) :
    nsub j (S ∪ S') = nsub j S ∪ nsub j S' := by
  ext β
  simp

@[simp] theorem nsub_empty {n : ℕ} (j : Lev n) : nsub j (∅ : Finset (Node (n + 1))) = ∅ := by
  ext β
  simp

/-! ### Covered frames -/

/-- **The frame `u` is covered by the damaged nodes `D`**: the block is damaged, or each of its
sub-blocks is covered; a qubit is covered when it is damaged or carries no error. -/
def Cov : (n : ℕ) → Finset (Node n) → Symp (Pos n) F2 → Prop
  | 0, D, u => u = 0 ∨ root 0 ∈ D
  | n + 1, D, u => root (n + 1) ∈ D ∨ ∀ j, Cov n (nsub j D) (res j u)

theorem cov_zero : ∀ (n : ℕ) (D : Finset (Node n)), Cov n D 0
  | 0, _ => Or.inl rfl
  | n + 1, _ => Or.inr fun j => by rw [map_zero]; exact cov_zero n _

theorem Cov.mono : ∀ {n : ℕ} {D D' : Finset (Node n)} {u : Symp (Pos n) F2}, D ⊆ D' →
    Cov n D u → Cov n D' u
  | 0, _, _, _, h, hu => hu.imp id fun hr => h hr
  | _ + 1, _, _, _, h, hu => hu.imp (fun hr => h hr) fun hj j =>
      Cov.mono (fun _ hβ => mem_nsub.2 (h (mem_nsub.1 hβ))) (hj j)

theorem Cov.add : ∀ {n : ℕ} {D D' : Finset (Node n)} {u v : Symp (Pos n) F2}, Cov n D u →
    Cov n D' v → Cov n (D ∪ D') (u + v)
  | 0, _, _, _, _, hu, hv => by
    rcases hu with rfl | hu
    · rcases hv with rfl | hv
      · exact Or.inl (by simp)
      · exact Or.inr (mem_union_right _ hv)
    · exact Or.inr (mem_union_left _ hu)
  | _ + 1, D, D', _, _, hu, hv => by
    rcases hu with hu | hu
    · exact Or.inl (mem_union_left _ hu)
    rcases hv with hv | hv
    · exact Or.inl (mem_union_right _ hv)
    refine Or.inr fun j => ?_
    have h := Cov.add (hu j) (hv j)
    rw [← map_add] at h
    refine Cov.mono (fun β hβ => ?_) h
    simp only [mem_union, mem_nsub] at hβ ⊢
    exact hβ

/-- The qubit of a position, as a node. -/
def leaf : (n : ℕ) → Pos n → Node n
  | 0, _ => ()
  | n + 1, π => child (head π) (leaf n (tail π))

/-- **A frame is covered by the qubits of its support.** -/
theorem cov_support : ∀ (n : ℕ) (u : Symp (Pos n) F2),
    Cov n ((Symp.support u).image (leaf n)) u
  | 0, u => by
    by_cases hu : u = 0
    · exact Or.inl hu
    · refine Or.inr (mem_image.2 ?_)
      obtain ⟨π, hπ⟩ := (ne_empty_iff_nonempty (s := Symp.support u)).1
        (by rwa [Ne, Symp.support_eq_empty])
      exact ⟨π, hπ, rfl⟩
  | n + 1, u => Or.inr fun j => by
    refine Cov.mono (fun β hβ => ?_) (cov_support n (res j u))
    obtain ⟨π, hπ, rfl⟩ := mem_image.1 hβ
    refine mem_nsub.2 (mem_image.2 ⟨cons j π, ?_, rfl⟩)
    rw [← sub_support] at hπ
    exact KnillHTower.mem_sub.1 hπ

/-! ### The decoder with external flags -/

/-- **Knill's hierarchical decoder with external flags**: a block of the flag set `E` is erased
(decoded to `none`); otherwise a block is decoded by the rule of its code from its sub-blocks. -/
noncomputable def decF (corr : ℕ → Bool) : (n : ℕ) → Finset (Node n) → Symp (Pos n) F2 →
    Option (Symp (KA n) F2)
  | 0, E, u => if root 0 ∈ E then none else some u
  | n + 1, E, u => if root (n + 1) ∈ E then none
      else flagRule (top n) (corr n) fun j => decF corr n (nsub j E) (res j u)

/-- **Without flags the decoder is `KnillConcat.dec`.** -/
theorem decF_empty (corr : ℕ → Bool) : ∀ (n : ℕ) (u : Symp (Pos n) F2),
    decF corr n ∅ u = dec corr n u
  | 0, _ => rfl
  | n + 1, u => by
    have h : (fun j => decF corr n (nsub j ∅) (res j u)) = fun j => dec corr n (res j u) :=
      funext fun j => by rw [nsub_empty, decF_empty corr n]
    simp only [decF, notMem_empty, ↓reduceIte]
    rw [h, dec_succ]

/-- **The flagged decoder is equivariant** under the normalizer. -/
theorem decF_add (corr : ℕ → Bool) : ∀ (n : ℕ) (E : Finset (Node n)) {ρ : Symp (Pos n) F2},
    ρ ∈ N n → ∀ u, decF corr n E (ρ + u) = (decF corr n E u).map (L n ρ + ·)
  | 0, E, ρ, _, u => by
    by_cases hE : root 0 ∈ E
    · simp [decF, hE]
    · simp only [decF, hE, ↓reduceIte]
      rfl
  | n + 1, E, ρ, hρ, u => by
    have hρ' := mem_N_succ.1 hρ
    by_cases hE : root (n + 1) ∈ E
    · simp [decF, hE]
    · have h1 : (fun j => decF corr n (nsub j E) (res j (ρ + u))) =
          fun j => (decF corr n (nsub j E) (res j u)).map (blockOf (lift n ρ) j + ·) := by
        funext j
        rw [map_add, decF_add corr n _ (hρ'.1 j), blockOf_lift]
      simp only [decF, hE, ↓reduceIte]
      rw [h1, flagRule_map _ _ _ hρ'.2, L_succ]
      rfl

/-- A harmless frame does not change the flagged decoding. -/
theorem decF_add_harmless (corr : ℕ → Bool) {n : ℕ} (E : Finset (Node n)) {s : Symp (Pos n) F2}
    (hs : Harmless n s) (u : Symp (Pos n) F2) : decF corr n E (s + u) = decF corr n E u := by
  rw [decF_add corr n E hs.1, hs.2]
  cases decF corr n E u <;> simp

/-! ### Marks and witness sets -/

/-- A **mark**: `(β, true)` for a damaged node, `(β, false)` for a flagged or damaged node. -/
abbrev Mark (n : ℕ) : Type := Node n × Bool

/-- The mark `μ` holds for the flag set `E` and the damaged nodes `D`. -/
def Holds {n : ℕ} (E D : Finset (Node n)) (μ : Mark n) : Prop :=
  if μ.2 then μ.1 ∈ D else μ.1 ∈ E ∨ μ.1 ∈ D

/-- The mark of the node `β` of the sub-block `j`. -/
def childMark {n : ℕ} (j : Lev n) : Mark n ↪ Mark (n + 1) :=
  ⟨fun μ => (child j μ.1, μ.2), fun μ μ' h => by
    simp only [Prod.mk.injEq] at h
    exact Prod.ext (child_inj h.1).2 h.2⟩

theorem holds_childMark {n : ℕ} {E D : Finset (Node (n + 1))} {j : Lev n} {μ : Mark n} :
    Holds E D (childMark j μ) ↔ Holds (nsub j E) (nsub j D) μ := by
  change Holds E D (child j μ.1, μ.2) ↔ _
  simp only [Holds, mem_nsub]

section Step

variable {M α β : Type*} [Fintype M] [DecidableEq β]

/-- Glue witness sets chosen below the blocks of `S`. -/
def glueG (emb : M → α ↪ β) (S : Finset M) (f : (j : M) → j ∈ S → Finset α) : Finset β :=
  S.attach.biUnion fun j => (f j.val j.property).map (emb j.val)

variable [DecidableEq M]

/-- **The witness sets from `k` blocks**: choose `k` blocks and a member of `F` below each. -/
def stepG (emb : M → α ↪ β) (k : ℕ) (F : Finset (Finset α)) : Finset (Finset β) :=
  (univ.powersetCard k).biUnion fun S => (S.pi fun _ => F).image (glueG emb S)

theorem exists_stepG (emb : M → α ↪ β) {k : ℕ} {F : Finset (Finset α)} {P : β → Prop}
    {T : Finset M} (hT : k ≤ #T) (hw : ∀ j ∈ T, ∃ W ∈ F, ∀ a ∈ W, P (emb j a)) :
    ∃ W ∈ stepG emb k F, ∀ b ∈ W, P b := by
  obtain ⟨S, hST, hS⟩ := exists_subset_card_eq hT
  have hx : ∀ j ∈ S, ∃ W ∈ F, ∀ a ∈ W, P (emb j a) := fun j hj => hw j (hST hj)
  choose f hf hfP using hx
  refine ⟨glueG emb S f, ?_, ?_⟩
  · simp only [stepG, mem_biUnion, mem_powersetCard, mem_image]
    exact ⟨S, ⟨subset_univ _, hS⟩, f, mem_pi.2 fun j hj => hf j hj, rfl⟩
  · intro b hb
    simp only [glueG, mem_biUnion, mem_attach, true_and, mem_map] at hb
    obtain ⟨⟨j, hj⟩, a, ha, rfl⟩ := hb
    exact hfP j hj a ha

/-- **The weight of `stepG emb k F`**, for embeddings with disjoint ranges. -/
theorem sum_stepG_le (emb : M → α ↪ β) (hdisj : ∀ i j a a', emb i a = emb j a' → i = j)
    {k : ℕ} {F : Finset (Finset α)} (f : β → ℝ) (hf0 : ∀ b, 0 ≤ f b) {b₀ : ℝ}
    (hb : ∀ j, ∑ W ∈ F, ∏ a ∈ W, f (emb j a) ≤ b₀) :
    ∑ W ∈ stepG emb k F, ∏ b ∈ W, f b ≤ (Fintype.card M).choose k * b₀ ^ k := by
  have hpd : ∀ (S : Finset M) (g : (j : M) → j ∈ S → Finset α),
      (S.attach : Set {j // j ∈ S}).PairwiseDisjoint
        fun j => (g j.val j.property).map (emb j.val) := by
    intro S g i _ j _ hij
    refine disjoint_left.2 fun b hbi hbj => hij ?_
    obtain ⟨a, -, rfl⟩ := mem_map.1 hbi
    obtain ⟨a', -, h⟩ := mem_map.1 hbj
    exact Subtype.ext (hdisj _ _ _ _ h).symm
  have hS : ∀ S ∈ univ.powersetCard k, ∑ W ∈ (S.pi fun _ => F).image (glueG emb S),
      ∏ b ∈ W, f b ≤ b₀ ^ k := by
    intro S hS
    rw [mem_powersetCard] at hS
    refine (sum_image_le_sum_of_nonneg _ _ _ fun W => prod_nonneg fun b _ => hf0 b).trans ?_
    simp_rw [glueG, prod_biUnion (hpd S _), prod_map]
    rw [← prod_sum (s := S) (t := fun _ => F) (f := fun j W => ∏ a ∈ W, f (emb j a))]
    calc ∏ j ∈ S, ∑ W ∈ F, ∏ a ∈ W, f (emb j a) ≤ ∏ _j ∈ S, b₀ :=
          prod_le_prod₀ (fun j _ => sum_nonneg fun W _ => prod_nonneg fun a _ => hf0 _)
            fun j _ => hb j
      _ = b₀ ^ k := by rw [prod_const, hS.2]
  calc ∑ W ∈ stepG emb k F, ∏ b ∈ W, f b
      ≤ ∑ S ∈ univ.powersetCard k, ∑ W ∈ (S.pi fun _ => F).image (glueG emb S),
          ∏ b ∈ W, f b :=
        sum_biUnion_le_sum_of_nonneg _ _ _ fun W => prod_nonneg fun b _ => hf0 b
    _ ≤ ∑ _S ∈ univ.powersetCard k, b₀ ^ k := sum_le_sum hS
    _ = (Fintype.card M).choose k * b₀ ^ k := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end Step

theorem childMark_disj {n : ℕ} (i j : Lev n) (μ μ' : Mark n)
    (h : childMark i μ = childMark j μ') : i = j :=
  (child_inj (congrArg Prod.fst h)).1

/-- **The witness sets of Knill's flagged decoding** at level `n`: `(witF n).1` for a decoding
that is not correct, `(witF n).2` for a wrong one. A flagged or damaged block (a damaged one for
`.2`), or: at level `1` (`C4` with detection) one sub-block not correct, two wrong ones; at a
`C6` level (flagged correction) two not correct or one wrong, two not correct for `.2`. -/
def witF : (n : ℕ) → Finset (Finset (Mark n)) × Finset (Finset (Mark n))
  | 0 => ({{(root 0, false)}}, {{(root 0, true)}})
  | 1 => (insert {(root 1, false)} (stepG childMark 1 (witF 0).1),
      insert {(root 1, true)} (stepG childMark 2 (witF 0).2))
  | n + 2 => (insert {(root (n + 2), false)}
        (stepG childMark 2 (witF (n + 1)).1 ∪ stepG childMark 1 (witF (n + 1)).2),
      insert {(root (n + 2), true)} (stepG childMark 2 (witF (n + 1)).1))

theorem holds_false_of_mem_E {n : ℕ} {E D : Finset (Node n)} {β : Node n} (h : β ∈ E) :
    Holds E D (β, false) := by
  simp [Holds, h]

theorem holds_of_mem_D {n : ℕ} {E D : Finset (Node n)} {β : Node n} (b : Bool) (h : β ∈ D) :
    Holds E D (β, b) := by
  cases b <;> simp [Holds, h]

/-- A witness given by the sub-blocks. -/
theorem exists_sub_wit {n k : ℕ} {E D : Finset (Node (n + 1))} {F : Finset (Finset (Mark n))}
    {T : Finset (Lev n)} (hT : k ≤ #T)
    (hw : ∀ j ∈ T, ∃ W ∈ F, ∀ μ ∈ W, Holds (nsub j E) (nsub j D) μ) :
    ∃ W ∈ stepG childMark k F, ∀ μ ∈ W, Holds E D μ :=
  exists_stepG childMark hT fun j hj => by
    obtain ⟨W, hW, hWh⟩ := hw j hj
    exact ⟨W, hW, fun μ hμ => holds_childMark.2 (hWh μ hμ)⟩

/-- **The witnesses of Knill's flagged decoding.** For a frame covered by the flagged and the
damaged nodes `E ∪ D` (a flagged block is erased, its frame is arbitrary), a decoding that is
not correct contains a witness set of `(witF n).1` of marks that hold, and a wrong decoding (not
flagged, not `0`) one of `(witF n).2`. -/
theorem decF_wit : ∀ (n : ℕ) (E D : Finset (Node n)) (u : Symp (Pos n) F2),
    Cov n (E ∪ D) u →
    (decF knillCorr n E u ≠ some 0 → ∃ W ∈ (witF n).1, ∀ μ ∈ W, Holds E D μ) ∧
    (decF knillCorr n E u ≠ none → decF knillCorr n E u ≠ some 0 →
      ∃ W ∈ (witF n).2, ∀ μ ∈ W, Holds E D μ)
  | 0, E, D, u, hcov => by
    simp only [decF]
    by_cases hE : root 0 ∈ E
    · simp only [hE, ↓reduceIte]
      exact ⟨fun _ => ⟨_, mem_singleton_self _, fun μ hμ => by
        rw [mem_singleton.1 hμ]; exact holds_false_of_mem_E hE⟩, fun h => absurd rfl h⟩
    · simp only [hE, ↓reduceIte]
      have hD : u ≠ 0 → root 0 ∈ D := fun hu =>
        (mem_union.1 (hcov.resolve_left hu)).resolve_left hE
      refine ⟨fun h => ⟨_, mem_singleton_self _, fun μ hμ => ?_⟩,
        fun _ h => ⟨_, mem_singleton_self _, fun μ hμ => ?_⟩⟩
      · rw [mem_singleton.1 hμ]
        exact holds_of_mem_D _ (hD fun hu => h (by rw [hu]; rfl))
      · rw [mem_singleton.1 hμ]
        exact holds_of_mem_D _ (hD fun hu => h (by rw [hu]; rfl))
  | 1, E, D, u, hcov => by
    by_cases hE : root 1 ∈ E
    · have h0 : decF knillCorr 1 E u = none := by simp [decF, hE]
      refine ⟨fun _ => ⟨_, mem_insert_self _ _, fun μ hμ => ?_⟩, fun h => absurd h0 h⟩
      rw [mem_singleton.1 hμ]
      exact holds_false_of_mem_E hE
    by_cases hD : root 1 ∈ D
    · exact ⟨fun _ => ⟨_, mem_insert_self _ _, fun μ hμ => by
          rw [mem_singleton.1 hμ]; exact holds_of_mem_D _ hD⟩,
        fun _ _ => ⟨_, mem_insert_self _ _, fun μ hμ => by
          rw [mem_singleton.1 hμ]; exact holds_of_mem_D _ hD⟩⟩
    have hcov' : ∀ j, Cov 0 (nsub j E ∪ nsub j D) (res j u) := fun j => by
      rw [← nsub_union]; exact hcov.resolve_left (by simp [hE, hD]) j
    set vals := fun j => decF knillCorr 0 (nsub j E) (res j u) with hvals
    have hdec : decF knillCorr 1 E u = flagRule (top 0) false vals := by
      simp only [decF, hE, ↓reduceIte]
      rfl
    refine ⟨fun h => ?_, fun hn h => ?_⟩
    · rw [hdec] at h
      obtain ⟨j, hj⟩ := exists_ne_of_flagRule_ne _ _ _ h
      obtain ⟨W, hW, hWs⟩ := exists_sub_wit (k := 1) (T := {j}) (E := E) (D := D)
        (F := (witF 0).1) (by simp) fun x hx => by
          rw [mem_singleton.1 hx]
          exact (decF_wit 0 _ _ _ (hcov' j)).1 hj
      exact ⟨W, mem_insert_of_mem hW, hWs⟩
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hdec] at hℓ h
      have hℓ0 : ℓ ≠ 0 := fun h0 => h (by rw [hℓ, h0])
      obtain ⟨W, hW, hWs⟩ := exists_sub_wit (E := E) (D := D) (F := (witF 0).2)
        (two_le_bad_of_flagRule_false _ _ hℓ hℓ0) fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx
          exact (decF_wit 0 _ _ _ (hcov' x)).2 hx.1 hx.2
      exact ⟨W, mem_insert_of_mem hW, hWs⟩
  | n + 2, E, D, u, hcov => by
    by_cases hE : root (n + 2) ∈ E
    · have h0 : decF knillCorr (n + 2) E u = none := by simp [decF, hE]
      refine ⟨fun _ => ⟨_, mem_insert_self _ _, fun μ hμ => ?_⟩, fun h => absurd h0 h⟩
      rw [mem_singleton.1 hμ]
      exact holds_false_of_mem_E hE
    by_cases hD : root (n + 2) ∈ D
    · exact ⟨fun _ => ⟨_, mem_insert_self _ _, fun μ hμ => by
          rw [mem_singleton.1 hμ]; exact holds_of_mem_D _ hD⟩,
        fun _ _ => ⟨_, mem_insert_self _ _, fun μ hμ => by
          rw [mem_singleton.1 hμ]; exact holds_of_mem_D _ hD⟩⟩
    have hcov' : ∀ j, Cov (n + 1) (nsub j E ∪ nsub j D) (res j u) := fun j => by
      rw [← nsub_union]; exact hcov.resolve_left (by simp [hE, hD]) j
    set vals := fun j => decF knillCorr (n + 1) (nsub j E) (res j u) with hvals
    have hdec : decF knillCorr (n + 2) E u = flagRule (top (n + 1)) true vals := by
      simp only [decF, hE, ↓reduceIte]
      rfl
    refine ⟨fun h => ?_, fun hn h => ?_⟩
    · rw [hdec] at h
      rcases ne_of_flagRule_true _ _ h with h2 | ⟨j, hj1, hj2⟩
      · obtain ⟨W, hW, hWs⟩ := exists_sub_wit (E := E) (D := D) (F := (witF (n + 1)).1) h2
          fun x hx => by
            simp only [mem_filter, mem_univ, true_and] at hx
            exact (decF_wit (n + 1) _ _ _ (hcov' x)).1 hx
        exact ⟨W, mem_insert_of_mem (mem_union_left _ hW), hWs⟩
      · obtain ⟨W, hW, hWs⟩ := exists_sub_wit (k := 1) (T := {j}) (E := E) (D := D)
          (F := (witF (n + 1)).2) (by simp) fun x hx => by
            rw [mem_singleton.1 hx]
            exact (decF_wit (n + 1) _ _ _ (hcov' j)).2 hj1 hj2
        exact ⟨W, mem_insert_of_mem (mem_union_right _ hW), hWs⟩
    · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.1 hn
      rw [hdec] at hℓ h
      have hℓ0 : ℓ ≠ 0 := fun h0 => h (by rw [hℓ, h0])
      obtain ⟨W, hW, hWs⟩ := exists_sub_wit (E := E) (D := D) (F := (witF (n + 1)).1)
        (two_le_ne_of_flagRule_true _ _ hℓ hℓ0) fun x hx => by
          simp only [mem_filter, mem_univ, true_and] at hx
          exact (decF_wit (n + 1) _ _ _ (hcov' x)).1 hx
      exact ⟨W, mem_insert_of_mem hW, hWs⟩

/-! ### Weights -/

/-- The combinatorics of one level: `C4` (`C(4, 1) X`, `C(4, 2) Z ^ 2`) at level `1`, `C6`
(`C(3, 2) X ^ 2 + C(3, 1) Z`, `C(3, 2) X ^ 2`) above, from the rates `X` (not correct) and `Z`
(wrong) of the sub-blocks. -/
def topE : ℕ → ℝ → ℝ → ℝ × ℝ
  | 0, X, Z => (4 * X, 6 * Z ^ 2)
  | _ + 1, X, Z => (3 * X ^ 2 + 3 * Z, 3 * X ^ 2)

theorem topE_mono (m : ℕ) {X Z X' Z' : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hXX : X ≤ X')
    (hZZ : Z ≤ Z') : (topE m X Z).1 ≤ (topE m X' Z').1 ∧ (topE m X Z).2 ≤ (topE m X' Z').2 := by
  rcases m with _ | m
  · simp only [topE]
    constructor <;> nlinarith
  · simp only [topE]
    constructor <;> nlinarith

theorem topE_nonneg (m : ℕ) {X Z : ℝ} (hX : 0 ≤ X) (hZ : 0 ≤ Z) :
    0 ≤ (topE m X Z).1 ∧ 0 ≤ (topE m X Z).2 := by
  rcases m with _ | m <;> simp only [topE] <;> constructor <;> positivity

/-- **The weights of the witnesses of the flagged decoding** with the rates `ν m b` of the marks
at level `m`. -/
def ebF (ν : ℕ → Bool → ℝ) : ℕ → ℝ × ℝ
  | 0 => (ν 0 false, ν 0 true)
  | m + 1 => (ν (m + 1) false + (topE m (ebF ν m).1 (ebF ν m).2).1,
      ν (m + 1) true + (topE m (ebF ν m).1 (ebF ν m).2).2)

theorem ebF_nonneg {ν : ℕ → Bool → ℝ} (hν : ∀ m b, 0 ≤ ν m b) :
    ∀ n, 0 ≤ (ebF ν n).1 ∧ 0 ≤ (ebF ν n).2
  | 0 => ⟨hν 0 false, hν 0 true⟩
  | m + 1 => by
    have h := ebF_nonneg hν m
    have ht := topE_nonneg m h.1 h.2
    exact ⟨add_nonneg (hν _ _) ht.1, add_nonneg (hν _ _) ht.2⟩

theorem sum_insert_le_add {α : Type*} [DecidableEq α] {s : Finset (Finset α)} {a : Finset α}
    {f : Finset α → ℝ} (hf : ∀ x, 0 ≤ f x) : ∑ x ∈ insert a s, f x ≤ f a + ∑ x ∈ s, f x := by
  by_cases ha : a ∈ s
  · rw [insert_eq_of_mem ha]
    exact le_add_of_nonneg_left (hf a)
  · rw [sum_insert ha]

/-- **The weight of the witnesses of the flagged decoding**: with rates `f μ ≤ ν (nlev μ) μ.2`,
the witness sets weigh at most `ebF ν n`. -/
theorem sum_witF_le {ν : ℕ → Bool → ℝ} : ∀ (n : ℕ) (f : Mark n → ℝ), (∀ μ, 0 ≤ f μ) →
    (∀ μ, f μ ≤ ν (nlev n μ.1) μ.2) →
    ∑ W ∈ (witF n).1, ∏ μ ∈ W, f μ ≤ (ebF ν n).1 ∧ ∑ W ∈ (witF n).2, ∏ μ ∈ W, f μ ≤ (ebF ν n).2
  | 0, f, _, hf => by
    simp only [witF, sum_singleton, prod_singleton, ebF]
    exact ⟨hf _, hf _⟩
  | 1, f, hf0, hf => by
    have hb : ∀ (j : Lev 0), ∑ W ∈ (witF 0).1, ∏ μ ∈ W, f (childMark j μ) ≤ (ebF ν 0).1 ∧
        ∑ W ∈ (witF 0).2, ∏ μ ∈ W, f (childMark j μ) ≤ (ebF ν 0).2 := fun j =>
      sum_witF_le 0 (fun μ => f (childMark j μ)) (fun _ => hf0 _) fun _ => hf _
    have hs1 := sum_stepG_le childMark childMark_disj (k := 1) (F := (witF 0).1) f hf0
      fun j => (hb j).1
    have hs2 := sum_stepG_le childMark childMark_disj (k := 2) (F := (witF 0).2) f hf0
      fun j => (hb j).2
    have hr1 : ∏ μ ∈ ({(root 1, false)} : Finset (Mark 1)), f μ ≤ ν 1 false := by
      rw [prod_singleton]; simpa using hf (root 1, false)
    have hr2 : ∏ μ ∈ ({(root 1, true)} : Finset (Mark 1)), f μ ≤ ν 1 true := by
      rw [prod_singleton]; simpa using hf (root 1, true)
    have hp : ∀ W : Finset (Mark 1), 0 ≤ ∏ μ ∈ W, f μ := fun W => prod_nonneg fun μ _ => hf0 μ
    rw [card_lev_zero] at hs1 hs2
    refine ⟨(sum_insert_le_add hp).trans ?_, (sum_insert_le_add hp).trans ?_⟩
    · change _ ≤ ν 1 false + 4 * (ebF ν 0).1
      norm_num [Nat.choose] at hs1
      linarith
    · change _ ≤ ν 1 true + 6 * (ebF ν 0).2 ^ 2
      norm_num [Nat.choose] at hs2
      linarith
  | n + 2, f, hf0, hf => by
    have hb : ∀ (j : Lev (n + 1)), ∑ W ∈ (witF (n + 1)).1, ∏ μ ∈ W, f (childMark j μ) ≤
        (ebF ν (n + 1)).1 ∧ ∑ W ∈ (witF (n + 1)).2, ∏ μ ∈ W, f (childMark j μ) ≤
        (ebF ν (n + 1)).2 := fun j =>
      sum_witF_le (n + 1) (fun μ => f (childMark j μ)) (fun _ => hf0 _) fun _ => hf _
    have hs21 := sum_stepG_le childMark childMark_disj (k := 2) (F := (witF (n + 1)).1) f hf0
      fun j => (hb j).1
    have hs12 := sum_stepG_le childMark childMark_disj (k := 1) (F := (witF (n + 1)).2) f hf0
      fun j => (hb j).2
    have hp : ∀ W : Finset (Mark (n + 2)), 0 ≤ ∏ μ ∈ W, f μ :=
      fun W => prod_nonneg fun μ _ => hf0 μ
    have hr1 : ∏ μ ∈ ({(root (n + 2), false)} : Finset (Mark (n + 2))), f μ ≤
        ν (n + 2) false := by
      rw [prod_singleton]; simpa using hf (root (n + 2), false)
    have hr2 : ∏ μ ∈ ({(root (n + 2), true)} : Finset (Mark (n + 2))), f μ ≤
        ν (n + 2) true := by
      rw [prod_singleton]; simpa using hf (root (n + 2), true)
    rw [card_lev_succ] at hs21 hs12
    have c2 : ((Nat.choose 3 2 : ℕ) : ℝ) = 3 := by norm_num [Nat.choose]
    have c1 : ((Nat.choose 3 1 : ℕ) : ℝ) = 3 := by norm_num
    rw [c2] at hs21
    rw [c1, pow_one] at hs12
    refine ⟨(sum_insert_le_add hp).trans ?_, (sum_insert_le_add hp).trans ?_⟩
    · change _ ≤ ν (n + 2) false + (3 * (ebF ν (n + 1)).1 ^ 2 + 3 * (ebF ν (n + 1)).2)
      have := sum_union_le_add (s := stepG childMark 2 (witF (n + 1)).1)
        (t := stepG childMark 1 (witF (n + 1)).2) hf0
      linarith
    · change _ ≤ ν (n + 2) true + 3 * (ebF ν (n + 1)).1 ^ 2
      linarith

/-! ### Level reduction -/

section Prob

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}

open scoped Classical in
/-- **Level reduction for Knill's flagged decoding.** On every fault path `Ψ` let the record
frame `u Ψ` of a level-`n` block be covered by the flagged nodes `E Ψ` and the damaged nodes
`D Ψ`. If the marks of every witness set that hold on `Ψ` have pairwise disjoint
witnesses in `Ψ`, from the families `𝒱 μ` (the events of distinct marks are local stochastic
jointly), the decoding fails with probability at most the weight of the witness sets of
`(witF n).1` with the rates `∑ V ∈ 𝒱 μ, ∏ l ∈ V, p l` of the marks. -/
theorem prob_decF_ne_le (hw : IsLocalStochastic w p) (n : ℕ) (E D : Finset Loc → Finset (Node n))
    (u : Finset Loc → Symp (Pos n) F2) (hcov : ∀ Ψ, Cov n (E Ψ ∪ D Ψ) (u Ψ))
    (𝒱 : Mark n → Finset (Finset Loc))
    (hV : ∀ Ψ, ∀ W ∈ (witF n).1, (∀ μ ∈ W, Holds (E Ψ) (D Ψ) μ) →
      ∃ g : Mark n → Finset Loc, (∀ μ ∈ W, g μ ∈ 𝒱 μ ∧ g μ ⊆ Ψ) ∧
        ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Disjoint (g μ) (g μ')) :
    ∑ Ψ with decF knillCorr n (E Ψ) (u Ψ) ≠ some 0, w Ψ ≤
      ∑ W ∈ (witF n).1, ∏ μ ∈ W, ∑ V ∈ 𝒱 μ, ∏ l ∈ V, p l := by
  calc ∑ Ψ with decF knillCorr n (E Ψ) (u Ψ) ≠ some 0, w Ψ
      ≤ ∑ Ψ ∈ (witF n).1.biUnion (fun W => univ.filter fun Ψ =>
          ∀ μ ∈ W, Holds (E Ψ) (D Ψ) μ), w Ψ := by
        refine sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => ?_) fun Ψ _ _ => hw.nonneg Ψ
        obtain ⟨W, hW, hWh⟩ := (decF_wit n (E Ψ) (D Ψ) (u Ψ) (hcov Ψ)).1 (mem_filter.1 hΨ).2
        exact mem_biUnion.2 ⟨W, hW, mem_filter.2 ⟨mem_univ _, hWh⟩⟩
    _ ≤ ∑ W ∈ (witF n).1, ∑ Ψ with ∀ μ ∈ W, Holds (E Ψ) (D Ψ) μ, w Ψ :=
        sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
    _ ≤ ∑ W ∈ (witF n).1, ∏ μ ∈ W, ∑ V ∈ 𝒱 μ, ∏ l ∈ V, p l := sum_le_sum fun W hW =>
        hw.sum_le_prod_of_disjoint_witness W 𝒱 _ fun Ψ hΨ => hV Ψ W hW hΨ

open scoped Classical in
/-- **Level reduction with rates per level**: if the marks at level `m` have rate at most
`ν m b`, the flagged decoding of a level-`n` block fails with probability at most
`(ebF ν n).1`. -/
theorem prob_decF_ne_le_ebF (hw : IsLocalStochastic w p) (n : ℕ)
    (E D : Finset Loc → Finset (Node n)) (u : Finset Loc → Symp (Pos n) F2)
    (hcov : ∀ Ψ, Cov n (E Ψ ∪ D Ψ) (u Ψ)) (𝒱 : Mark n → Finset (Finset Loc))
    (hV : ∀ Ψ, ∀ W ∈ (witF n).1, (∀ μ ∈ W, Holds (E Ψ) (D Ψ) μ) →
      ∃ g : Mark n → Finset Loc, (∀ μ ∈ W, g μ ∈ 𝒱 μ ∧ g μ ⊆ Ψ) ∧
        ∀ μ ∈ W, ∀ μ' ∈ W, μ ≠ μ' → Disjoint (g μ) (g μ'))
    {ν : ℕ → Bool → ℝ} (hν : ∀ μ, ∑ V ∈ 𝒱 μ, ∏ l ∈ V, p l ≤ ν (nlev n μ.1) μ.2) :
    ∑ Ψ with decF knillCorr n (E Ψ) (u Ψ) ≠ some 0, w Ψ ≤ (ebF ν n).1 :=
  (prob_decF_ne_le hw n E D u hcov 𝒱 hV).trans (sum_witF_le n _
    (fun _ => sum_nonneg fun _ _ => prod_nonneg fun l _ => hw.rate_nonneg l) hν).1

end Prob

/-! ### The recursion of the recursive scheme and its threshold -/

/-- The rate of a level-`m` sub-block from the rate `x` of its decoding: `r` at a qubit, and
`(1 + c) x` above (its own record, or one of `c` level-`m` gadgets acting on it since the last
decoding of its parent). -/
def kSub (c r : ℝ) (m : ℕ) (x : ℝ) : ℝ := if m = 0 then r else (1 + c) * x

/-- **The failure rates of the recursive scheme with halves of `h m` gadgets**: as
`KnillConcat.kb`, but a whole Bell pair of level `m + 1` is damaged at the rate
`d (h m X_m) ^ 2`, `X_m = (kbG c d r h m).1`, where `h m` bounds the number of level-`m` gadgets
in each half of the Bell pair. The library's `KnillConcat.kb` is the case `h = kH c`
(`KnillConcat.kb_eq_kbG`). -/
def kbG (c d r : ℝ) (h : ℕ → ℝ) : ℕ → ℝ × ℝ
  | 0 => (r, r)
  | m + 1 =>
    ((topE m (kSub c r m (kbG c d r h m).1) (kSub c r m (kbG c d r h m).2)).1 +
        d * (h m * (kbG c d r h m).1) ^ 2,
      (topE m (kSub c r m (kbG c d r h m).1) (kSub c r m (kbG c d r h m).2)).2 +
        d * (h m * (kbG c d r h m).1) ^ 2)

theorem kbG_succ (c d r : ℝ) (h : ℕ → ℝ) (m : ℕ) :
    kbG c d r h (m + 1) =
      ((topE m (kSub c r m (kbG c d r h m).1) (kSub c r m (kbG c d r h m).2)).1 +
          d * (h m * (kbG c d r h m).1) ^ 2,
        (topE m (kSub c r m (kbG c d r h m).1) (kSub c r m (kbG c d r h m).2)).2 +
          d * (h m * (kbG c d r h m).1) ^ 2) := rfl

theorem kSub_nonneg {c r x : ℝ} (hc : 0 ≤ c) (hr : 0 ≤ r) (hx : 0 ≤ x) (m : ℕ) :
    0 ≤ kSub c r m x := by
  unfold kSub; split_ifs <;> positivity

theorem kSub_mono {c r x y : ℝ} (hc : 0 ≤ c) (hxy : x ≤ y) (m : ℕ) :
    kSub c r m x ≤ kSub c r m y := by
  unfold kSub; split_ifs
  · exact le_rfl
  · exact mul_le_mul_of_nonneg_left hxy (by linarith)

theorem kbG_nonneg {c d r : ℝ} {h : ℕ → ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    ∀ m, 0 ≤ (kbG c d r h m).1 ∧ 0 ≤ (kbG c d r h m).2
  | 0 => ⟨hr, hr⟩
  | m + 1 => by
    have hm := kbG_nonneg (h := h) hc hd hr m
    have ht := topE_nonneg m (kSub_nonneg hc hr hm.1 m) (kSub_nonneg hc hr hm.2 m)
    rw [kbG_succ]
    exact ⟨add_nonneg ht.1 (mul_nonneg hd (sq_nonneg _)),
      add_nonneg ht.2 (mul_nonneg hd (sq_nonneg _))⟩

/-- **The flagged decoding meets the recursion with halves of `h m` gadgets.** If qubits fail at
rate `r`, every node of level `1 ≤ m < n` is flagged or damaged at most at the rate
`c kbG m + d (h (m - 1) X_{m - 1}) ^ 2` (damaged: `c kbG m .2 + …`), and the block of level
`n ≥ 1` itself at most at the rate `d (h (n - 1) X_{n - 1}) ^ 2`, `X = (kbG c d r h ·).1`, then
the witnesses of the level-`n` flagged decoding weigh at most `kbG c d r h n`. -/
theorem ebF_le_kbG {c d r : ℝ} {h : ℕ → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {ν : ℕ → Bool → ℝ} (hν0 : ∀ m b, 0 ≤ ν m b) (hν₀ : ∀ b, ν 0 b ≤ r)
    (hνF : ∀ m, 1 ≤ m → m < n →
      ν m false ≤ c * (kbG c d r h m).1 + d * (h (m - 1) * (kbG c d r h (m - 1)).1) ^ 2)
    (hνT : ∀ m, 1 ≤ m → m < n →
      ν m true ≤ c * (kbG c d r h m).2 + d * (h (m - 1) * (kbG c d r h (m - 1)).1) ^ 2)
    (hνn : ∀ b, ν n b ≤ d * (h (n - 1) * (kbG c d r h (n - 1)).1) ^ 2) :
    (ebF ν n).1 ≤ (kbG c d r h n).1 ∧ (ebF ν n).2 ≤ (kbG c d r h n).2 := by
  -- below the top: the sub-block rates
  have hlow : ∀ m, m < n → (ebF ν m).1 ≤ kSub c r m (kbG c d r h m).1 ∧
      (ebF ν m).2 ≤ kSub c r m (kbG c d r h m).2 := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨by simpa [ebF, kSub] using hν₀ false, by simpa [ebF, kSub] using hν₀ true⟩
    | succ m ih =>
      intro hm
      have h := ih (by omega)
      have hmono := topE_mono m (ebF_nonneg hν0 m).1 (ebF_nonneg hν0 m).2 h.1 h.2
      have hF := hνF (m + 1) (by omega) hm
      have hT := hνT (m + 1) (by omega) hm
      simp only [Nat.add_sub_cancel] at hF hT
      simp only [kSub, Nat.add_one_ne_zero, ↓reduceIte]
      rw [kbG_succ] at hF hT ⊢
      simp only [ebF]
      constructor <;> nlinarith [hmono.1, hmono.2]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have h := hlow m (by omega)
  have hmono := topE_mono m (ebF_nonneg hν0 m).1 (ebF_nonneg hν0 m).2 h.1 h.2
  have h1 := hνn false
  have h2 := hνn true
  simp only [Nat.add_sub_cancel] at h1 h2
  rw [kbG_succ]
  simp only [ebF]
  constructor <;> linarith [hmono.1, hmono.2]

/-- **The failure rates of the recursive scheme**: `kb c d r m` bounds the probability that a
level-`m` decoding is not correct (`.1`) or wrong (`.2`). Qubits fail at rate `r`. A level-`m`
sub-block is not correct (wrong) at the rate `X = (1 + c) kb m` (`Z`): its own record, or one of
`c` level-`m` gadgets acting on it since the last decoding of its parent; a whole Bell pair of
level `m + 1` is damaged at the rate `d X ^ 2`. -/
def kb (c d r : ℝ) : ℕ → ℝ × ℝ
  | 0 => (r, r)
  | m + 1 =>
    ((topE m (if m = 0 then r else (1 + c) * (kb c d r m).1)
        (if m = 0 then r else (1 + c) * (kb c d r m).2)).1 +
        d * (if m = 0 then r else (1 + c) * (kb c d r m).1) ^ 2,
      (topE m (if m = 0 then r else (1 + c) * (kb c d r m).1)
        (if m = 0 then r else (1 + c) * (kb c d r m).2)).2 +
        d * (if m = 0 then r else (1 + c) * (kb c d r m).1) ^ 2)

/-- The not-correct rate of a level-`m` sub-block, its own record and the `c` gadgets. -/
def kX (c d r : ℝ) (m : ℕ) : ℝ := if m = 0 then r else (1 + c) * (kb c d r m).1

/-- The wrong rate of a level-`m` sub-block. -/
def kZ (c d r : ℝ) (m : ℕ) : ℝ := if m = 0 then r else (1 + c) * (kb c d r m).2

theorem kb_succ (c d r : ℝ) (m : ℕ) :
    kb c d r (m + 1) = ((topE m (kX c d r m) (kZ c d r m)).1 + d * kX c d r m ^ 2,
      (topE m (kX c d r m) (kZ c d r m)).2 + d * kX c d r m ^ 2) := rfl

/-- The size of a half of a Bell pair in the library's counts: one gadget at level `0`,
`1 + c` above. -/
def kH (c : ℝ) (m : ℕ) : ℝ := if m = 0 then 1 else 1 + c

theorem kX_eq (c d r : ℝ) (m : ℕ) : kX c d r m = kH c m * (kb c d r m).1 := by
  unfold kX kH
  split_ifs with h
  · subst h
    exact (one_mul r).symm
  · rfl

/-- **The library's recursion is the recursion with halves of `kH c` gadgets.** -/
theorem kb_eq_kbG (c d r : ℝ) : kb c d r = kbG c d r (kH c) := by
  funext m
  induction m with
  | zero => rfl
  | succ m ih => rw [kb_succ, kbG_succ, ← ih, ← kX_eq]; rfl

theorem kb_nonneg {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) :
    ∀ m, 0 ≤ (kb c d r m).1 ∧ 0 ≤ (kb c d r m).2 := by
  rw [kb_eq_kbG]
  exact kbG_nonneg hc hd hr

/-- **The flagged decoding meets the recursion.** If qubits fail at rate `r`, every node of level
`1 ≤ m < n` is flagged or damaged at most at the rate of `c` level-`m` gadgets plus a damaged
level-`m` Bell pair, `c kb m + d X_{m - 1} ^ 2` (damaged: `c kb m .2 + d X_{m - 1} ^ 2`), and
the block of level `n ≥ 1` itself only when its Bell pair is damaged, at rate `d X_{n - 1} ^ 2`,
then the witnesses of the level-`n` flagged decoding weigh at most `kb c d r n`. -/
theorem ebF_le_kb {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) {n : ℕ} (hn : 1 ≤ n)
    {ν : ℕ → Bool → ℝ} (hν0 : ∀ m b, 0 ≤ ν m b) (hν₀ : ∀ b, ν 0 b ≤ r)
    (hνF : ∀ m, 1 ≤ m → m < n →
      ν m false ≤ c * (kb c d r m).1 + d * kX c d r (m - 1) ^ 2)
    (hνT : ∀ m, 1 ≤ m → m < n →
      ν m true ≤ c * (kb c d r m).2 + d * kX c d r (m - 1) ^ 2)
    (hνn : ∀ b, ν n b ≤ d * kX c d r (n - 1) ^ 2) :
    (ebF ν n).1 ≤ (kb c d r n).1 ∧ (ebF ν n).2 ≤ (kb c d r n).2 := by
  have hkb := kb_nonneg hc hd hr
  simp only [kX_eq, kb_eq_kbG] at hνF hνT hνn hkb ⊢
  exact ebF_le_kbG hn hν0 hν₀ hνF hνT hνn

/-- The growth factor of two `C6` levels of the recursive scheme: `μ = (3 + d) A² + 3 A`. -/
def kμ (c d : ℝ) : ℝ := (3 + d) * (1 + c) ^ 2 + 3 * (1 + c)

/-- **The threshold constant of the recursive scheme**: `κ = (3 + d) A² (μ² + 3 A)`,
`A = 1 + c`; `κ = 117` for `c = d = 0`. -/
def kκ (c d : ℝ) : ℝ := (3 + d) * (1 + c) ^ 2 * (kμ c d ^ 2 + 3 * (1 + c))

theorem kκ_zero : kκ 0 0 = 117 := by norm_num [kκ, kμ]

theorem one_le_kκ {c d : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) : 1 ≤ kκ c d := by
  have hA : 1 ≤ 1 + c := by linarith
  have hμ : 1 ≤ kμ c d := by unfold kμ; nlinarith
  unfold kκ
  have h1 : 1 ≤ (3 + d) * (1 + c) ^ 2 := by nlinarith
  have h2 : 1 ≤ kμ c d ^ 2 + 3 * (1 + c) := by nlinarith
  nlinarith

/-- **Two `C6` levels of the recursive scheme square the failure rate**: from sub-block rates at
most `A a` at an odd level, the rates two levels up are at most `κ a ^ 2`. -/
theorem two_level_step {c d a : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {X Z X' Z' : ℝ} (hX0 : 0 ≤ X) (hX : X ≤ (1 + c) * a) (hZ : Z ≤ (1 + c) * a)
    (hX'0 : 0 ≤ X') (hX' : X' ≤ (1 + c) * (3 * X ^ 2 + 3 * Z + d * X ^ 2))
    (hZ' : Z' ≤ (1 + c) * (3 * X ^ 2 + d * X ^ 2)) :
    3 * X' ^ 2 + 3 * Z' + d * X' ^ 2 ≤ kκ c d * a ^ 2 ∧
      3 * X' ^ 2 + d * X' ^ 2 ≤ kκ c d * a ^ 2 := by
  set A := 1 + c with hA
  have hA0 : 0 ≤ A := by linarith
  have hXsq : X ^ 2 ≤ A ^ 2 * a ^ 2 := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hX0 hX 2
  have ha2 : a ^ 2 ≤ a := by nlinarith
  have hA2 : 0 ≤ A ^ 2 := sq_nonneg A
  have h3d : 0 ≤ 3 + d := by linarith
  have hη : 3 * X ^ 2 + 3 * Z + d * X ^ 2 ≤ kμ c d * a := by
    have h1 : (3 + d) * X ^ 2 ≤ (3 + d) * A ^ 2 * a := by
      calc (3 + d) * X ^ 2 ≤ (3 + d) * (A ^ 2 * a ^ 2) := mul_le_mul_of_nonneg_left hXsq h3d
        _ ≤ (3 + d) * (A ^ 2 * a) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha2 hA2) h3d
        _ = (3 + d) * A ^ 2 * a := by ring
    have : kμ c d * a = (3 + d) * A ^ 2 * a + 3 * (A * a) := by unfold kμ; ring
    rw [this]
    linarith
  have hβ : 3 * X ^ 2 + d * X ^ 2 ≤ (3 + d) * A ^ 2 * a ^ 2 := by
    have : 3 * X ^ 2 + d * X ^ 2 = (3 + d) * X ^ 2 := by ring
    rw [this, mul_assoc]
    exact mul_le_mul_of_nonneg_left hXsq h3d
  have hX'b : X' ≤ A * kμ c d * a := by
    calc X' ≤ A * (3 * X ^ 2 + 3 * Z + d * X ^ 2) := hX'
      _ ≤ A * (kμ c d * a) := mul_le_mul_of_nonneg_left hη hA0
      _ = A * kμ c d * a := by ring
  have hX'sq : X' ^ 2 ≤ A ^ 2 * kμ c d ^ 2 * a ^ 2 := by
    calc X' ^ 2 ≤ (A * kμ c d * a) ^ 2 := pow_le_pow_left₀ hX'0 hX'b 2
      _ = A ^ 2 * kμ c d ^ 2 * a ^ 2 := by ring
  have hZ'b : Z' ≤ (3 + d) * A ^ 3 * a ^ 2 := by
    calc Z' ≤ A * (3 * X ^ 2 + d * X ^ 2) := hZ'
      _ ≤ A * ((3 + d) * A ^ 2 * a ^ 2) := mul_le_mul_of_nonneg_left hβ hA0
      _ = (3 + d) * A ^ 3 * a ^ 2 := by ring
  have hκ : kκ c d * a ^ 2 =
      (3 + d) * (A ^ 2 * kμ c d ^ 2 * a ^ 2) + 3 * ((3 + d) * A ^ 3 * a ^ 2) := by
    unfold kκ; ring
  have hsq : (3 + d) * X' ^ 2 ≤ (3 + d) * (A ^ 2 * kμ c d ^ 2 * a ^ 2) :=
    mul_le_mul_of_nonneg_left hX'sq h3d
  have hrest : 0 ≤ 3 * ((3 + d) * A ^ 3 * a ^ 2) := by positivity
  have e1 : 3 * X' ^ 2 + 3 * Z' + d * X' ^ 2 = (3 + d) * X' ^ 2 + 3 * Z' := by ring
  have e2 : 3 * X' ^ 2 + d * X' ^ 2 = (3 + d) * X' ^ 2 := by ring
  rw [e1, e2, hκ]
  constructor <;> linarith

/-- **The threshold of the recursive scheme**: with `a₀ = (4 + d) r` and `κ a₀ ≤ 1`, at level
`2 k + 1` the decoding is not correct, and wrong, with probability at most
`(κ a₀) ^ (2 ^ k) / κ`. -/
theorem kb_odd_le {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r)
    (hr1 : kκ c d * ((4 + d) * r) ≤ 1) (k : ℕ) :
    (kb c d r (2 * k + 1)).1 ≤ (kκ c d * ((4 + d) * r)) ^ (2 ^ k) / kκ c d ∧
      (kb c d r (2 * k + 1)).2 ≤ (kκ c d * ((4 + d) * r)) ^ (2 ^ k) / kκ c d := by
  have hκ := one_le_kκ hc hd
  have h := le_pow_two_pow_div_of_sq
    (a := fun j => max (kb c d r (2 * j + 1)).1 (kb c d r (2 * j + 1)).2) (by linarith)
    (mul_nonneg (by linarith) hr) hr1 ?_ (fun j a ha0 hκa haj => ?_) k
  · exact ⟨(le_max_left _ _).trans h, (le_max_right _ _).trans h⟩
  · have hr' : (4 + d) * r ≤ 1 := by nlinarith
    have hr2 : r ^ 2 ≤ r := by nlinarith
    have hdr : d * r ^ 2 ≤ d * r := mul_le_mul_of_nonneg_left hr2 hd
    have hkb := kb_succ c d r 0
    simp only [kX, kZ, ↓reduceIte, topE] at hkb
    simp only [mul_zero, zero_add, hkb]
    exact max_le (by nlinarith) (by nlinarith)
  obtain ⟨ih1, ih2⟩ := max_le_iff.1 haj
  have ha1 : a ≤ 1 := by nlinarith
  have hnn := kb_nonneg hc hd hr (2 * j + 1)
  have hnn2 := kb_nonneg hc hd hr (2 * j + 1 + 1)
  have hc1 : 0 ≤ 1 + c := by linarith
  have hX : kX c d r (2 * j + 1) = (1 + c) * (kb c d r (2 * j + 1)).1 := by
    simp only [kX, Nat.add_one_ne_zero, ↓reduceIte]
  have hZ : kZ c d r (2 * j + 1) = (1 + c) * (kb c d r (2 * j + 1)).2 := by
    simp only [kZ, Nat.add_one_ne_zero, ↓reduceIte]
  have hX' : kX c d r (2 * j + 1 + 1) = (1 + c) * (kb c d r (2 * j + 1 + 1)).1 := by
    simp only [kX, Nat.add_one_ne_zero, ↓reduceIte]
  have hZ' : kZ c d r (2 * j + 1 + 1) = (1 + c) * (kb c d r (2 * j + 1 + 1)).2 := by
    simp only [kZ, Nat.add_one_ne_zero, ↓reduceIte]
  have hX'0 : 0 ≤ kX c d r (2 * j + 1 + 1) := by rw [hX']; exact mul_nonneg hc1 hnn2.1
  have h2 := kb_succ c d r (2 * j + 1)
  have h3 := kb_succ c d r (2 * j + 1 + 1)
  simp only [topE] at h2 h3
  rw [h2] at hX' hZ'
  dsimp only at hX' hZ'
  change max (kb c d r (2 * j + 1 + 1 + 1)).1 (kb c d r (2 * j + 1 + 1 + 1)).2 ≤ _
  rw [h3]
  have hs := two_level_step hc hd ha0 ha1 (by rw [hX]; exact mul_nonneg hc1 hnn.1)
    (by rw [hX]; exact mul_le_mul_of_nonneg_left ih1 hc1)
    (by rw [hZ]; exact mul_le_mul_of_nonneg_left ih2 hc1) hX'0 hX'.le hZ'.le
  exact max_le hs.1 hs.2

/-- **Without lower-level gadgets and Bell-pair damage the recursion is that of Knill's
decoding of one record** (`KnillConcat.eb`), with the threshold `1 / 468`. -/
theorem kb_zero_eq_eb (r : ℝ) : ∀ m, kb 0 0 r m = eb r m
  | 0 => rfl
  | 1 => by
    rw [kb_succ]
    simp [kX, kZ, topE, eb]
  | m + 2 => by
    rw [kb_succ]
    have h := kb_zero_eq_eb r (m + 1)
    simp only [kX, kZ, Nat.add_one_ne_zero, ↓reduceIte, h, topE, eb]
    simp

/-! ### The hypotheses are satisfiable -/

/-- **A satisfiable instance of `decF_wit`**: the fault-free frame, with no flags and no
damage, decodes to `0`. -/
theorem decF_wit_instance (n : ℕ) : decF knillCorr n ∅ 0 = some 0 := by
  rw [decF_empty, dec_zero_frame]

/-- **A satisfiable instance of `kb_odd_le`**: every rate `r ≤ 1 / ((4 + d) κ)` satisfies its
hypothesis, e.g. `r = 1 / 468` for `c = d = 0`, or `r = 1 / (5 κ)` for `c = 2`, `d = 1`. -/
theorem kb_instance : kκ 0 0 * ((4 + 0) * (1 / 468 : ℝ)) ≤ 1 ∧
    kκ 2 1 * ((4 + 1) * (1 / (5 * kκ 2 1))) ≤ 1 := by
  have h := one_le_kκ (c := 2) (d := 1) (by norm_num) (by norm_num)
  refine ⟨by rw [kκ_zero]; norm_num, le_of_eq ?_⟩
  field_simp
  norm_num

/-- **A satisfiable instance of `ebF_le_kb`**: marks that never hold. -/
theorem ebF_le_kb_instance {c d r : ℝ} (hc : 0 ≤ c) (hd : 0 ≤ d) (hr : 0 ≤ r) {n : ℕ}
    (hn : 1 ≤ n) : (ebF (fun _ _ => 0) n).1 ≤ (kb c d r n).1 ∧
      (ebF (fun _ _ => 0) n).2 ≤ (kb c d r n).2 :=
  ebF_le_kb hc hd hr hn (fun _ _ => le_rfl) (fun _ => hr)
    (fun m _ _ => add_nonneg (mul_nonneg hc (kb_nonneg hc hd hr m).1) (mul_nonneg hd (sq_nonneg _)))
    (fun m _ _ => add_nonneg (mul_nonneg hc (kb_nonneg hc hd hr m).2) (mul_nonneg hd (sq_nonneg _)))
    fun _ => mul_nonneg hd (sq_nonneg _)

open scoped Classical in
/-- **A satisfiable instance of `prob_decF_ne_le_ebF`**: independent noise, no flags, no damage,
the fault-free frame. -/
theorem prob_decF_instance {Loc : Type*} [Fintype Loc] [DecidableEq Loc] (n : ℕ) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    ∑ Ψ with decF knillCorr n ∅ (0 : Symp (Pos n) F2) ≠ some 0,
      faultWeight (fun _ : Loc => q) Ψ ≤ (ebF (fun _ _ => 0) n).1 :=
  prob_decF_ne_le_ebF (isLocalStochastic_faultWeight (fun _ => hq0) fun _ => hq1) n
    (fun _ => ∅) (fun _ => ∅) (fun _ => 0) (fun _ => cov_zero n _) (fun _ => ∅)
    (fun _ W _ hh => ⟨fun _ => ∅, fun μ hμ => absurd (hh μ hμ) (by
      rcases μ with ⟨β, _ | _⟩ <;> simp [Holds]), fun μ hμ => absurd (hh μ hμ) (by
      rcases μ with ⟨β, _ | _⟩ <;> simp [Holds])⟩)
    fun _ => by simp

end KnillConcat
