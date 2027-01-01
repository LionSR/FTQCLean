/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.SingleShot.Memory

/-!
# Several code blocks and transversal gates between them

`B` copies of a code, indexed by a finite type `β`, form one code: the qubits are `β × Q`, the
checks `β × κ`, the check matrix is block diagonal (`bdiag HX`), the generators of the small flips
are those of the blocks (`bgen G`), and the stabilizer space is `S` in every block (`bstab S`).
This file shows that the hypotheses of single-shot decoding pass from one block to all blocks:
the single-shot property `Key`, the distance, the column weights and the degrees of the cluster
graph. The small-set-flip decoder of the block code flips one small set of one block at a time,
so it runs the decoders of the blocks in some interleaving.

A **block-linear gate** `blin M` (`M : Matrix β β F2`) maps an `X` error `u` to
`(blin M u) (i, q) = ∑ⱼ M i j u (j, q)`. A transversal CNOT from block `c` to block `t` acts on
`X` errors by `cnotMat c t = 1 + E_{t c}`: an `X` error on the control is copied onto the target.
Every block-linear gate preserves `bstab S` and is local, with `a` and `b` the maximal row and
column weights of `M` (`a = b = 2` for a transversal CNOT, `cnotMat_row_le`, `cnotMat_col_le`).
So `SingleShotPerc.single_shot_memory_gates` applies to circuits of transversal CNOTs between
blocks, decoded once per round (`blocks_memory_gates`).

## Main statements

* `SingleShotBlocks.key_bdiag`: the single-shot property of all blocks.
* `SingleShotBlocks.card_neighborFinset_bdiag_le`: the cluster graph of all blocks has the degree
  bound of one block.
* `SingleShotBlocks.blin_mem_bstab`, `SingleShotBlocks.blin_local`: block-linear gates.
* `SingleShotBlocks.blocks_memory_gates`: the memory with gates between blocks.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace SingleShotBlocks

variable {β α κ Q ι : Type*}

/-! ### Blocks of vectors -/

section Vectors

/-- The part of a vector on the block `i`. -/
def blk (v : β × α → F2) (i : β) : α → F2 := fun x => v (i, x)

/-- The vector equal to `u` on the block `i` and zero elsewhere. -/
def put [DecidableEq β] (i : β) (u : α → F2) : β × α → F2 :=
  fun a => if a.1 = i then u a.2 else 0

theorem blk_add (v v' : β × α → F2) (i : β) : blk (v + v') i = blk v i + blk v' i := rfl

theorem blk_put [DecidableEq β] (i j : β) (u : α → F2) :
    blk (put i u) j = if j = i then u else 0 := by
  funext x
  by_cases h : j = i <;> simp [blk, put, h]

theorem hammingNorm_eq_sum_blk [Fintype β] [Fintype α] (v : β × α → F2) :
    hammingNorm v = ∑ i, hammingNorm (blk v i) := by
  unfold hammingNorm
  rw [card_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [card_filter]
  rfl

theorem hammingNorm_blk_le [Fintype β] [Fintype α] (v : β × α → F2) (i : β) :
    hammingNorm (blk v i) ≤ hammingNorm v := by
  rw [hammingNorm_eq_sum_blk v]
  exact single_le_sum (f := fun j => hammingNorm (blk v j)) (fun _ _ => Nat.zero_le _)
    (mem_univ i)

theorem hammingNorm_put [Fintype β] [DecidableEq β] [Fintype α] (i : β) (u : α → F2) :
    hammingNorm (put i u) = hammingNorm u := by
  rw [hammingNorm_eq_sum_blk]
  simp only [blk_put]
  rw [sum_eq_single i (fun j _ hj => by simp [hj]) (by simp)]
  simp

/-- Sums that differ in one term. -/
theorem sum_eq_of_ne [Fintype β] {f g : β → ℕ} (i : β) (h : ∀ j, j ≠ i → f j = g j) :
    ∑ j, f j + g i = ∑ j, g j + f i := by
  classical
  have hf := add_sum_erase univ f (mem_univ i)
  have hg := add_sum_erase univ g (mem_univ i)
  have : ∑ j ∈ univ.erase i, f j = ∑ j ∈ univ.erase i, g j :=
    sum_congr rfl fun j hj => h j (ne_of_mem_erase hj)
  omega

end Vectors

/-! ### The block code -/

section Code

/-- The block-diagonal check matrix of the blocks. -/
def bdiag [DecidableEq β] (HX : Matrix κ Q F2) : Matrix (β × κ) (β × Q) F2 :=
  fun a b => if a.1 = b.1 then HX a.2 b.2 else 0

/-- The generators of the small flips of the blocks. -/
def bgen (G : ι → Finset Q) : β × ι → Finset (β × Q) :=
  fun a => (G a.2).map (Function.Embedding.sectR a.1 Q)

theorem mem_bgen {G : ι → Finset Q} {a : β × ι} {x : β × Q} :
    x ∈ bgen G a ↔ x.1 = a.1 ∧ x.2 ∈ G a.2 := by
  rcases x with ⟨j, q⟩
  simp only [bgen, mem_map, Function.Embedding.sectR_apply]
  constructor
  · rintro ⟨q', hq', h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, hq'⟩
  · rintro ⟨h1, hq⟩
    subst h1
    exact ⟨q, hq, rfl⟩

/-- The stabilizer space of the blocks: `S` in every block. -/
def bstab (S : Submodule F2 (Q → F2)) : Submodule F2 (β × Q → F2) where
  carrier := {v | ∀ i, blk v i ∈ S}
  add_mem' hu hv i := S.add_mem (hu i) (hv i)
  zero_mem' _ := S.zero_mem
  smul_mem' c _ hv i := S.smul_mem c (hv i)

theorem mem_bstab {S : Submodule F2 (Q → F2)} {v : β × Q → F2} :
    v ∈ bstab S ↔ ∀ i, blk v i ∈ S := Iff.rfl

theorem mulVec_bdiag [Fintype β] [DecidableEq β] [Fintype Q] (HX : Matrix κ Q F2)
    (v : β × Q → F2) (i : β) (k : κ) : (bdiag HX *ᵥ v) (i, k) = (HX *ᵥ blk v i) k := by
  simp only [mulVec, dotProduct, bdiag, Fintype.sum_prod_type, ite_mul, zero_mul, blk]
  rw [sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
  simp

theorem blk_mulVec_bdiag [Fintype β] [DecidableEq β] [Fintype Q] (HX : Matrix κ Q F2)
    (v : β × Q → F2) (i : β) : blk (bdiag HX *ᵥ v) i = HX *ᵥ blk v i :=
  funext fun k => mulVec_bdiag HX v i k

variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {S : Submodule F2 (Q → F2)}

theorem bdiag_mulVec_of_mem [Fintype β] [DecidableEq β] [Fintype Q]
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0) {z : β × Q → F2} (hz : z ∈ bstab S) :
    bdiag HX *ᵥ z = 0 := by
  funext a
  rw [show a = (a.1, a.2) from rfl, mulVec_bdiag, hS0 _ (hz a.1)]
  rfl

theorem mem_bstab_of_dist [Fintype β] [DecidableEq β] [Fintype Q] {W : ℕ}
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S)
    {x : β × Q → F2} (hx : bdiag HX *ᵥ x = 0) (hW : hammingNorm x < W) : x ∈ bstab S := by
  intro i
  refine hdist _ ?_ ((hammingNorm_blk_le x i).trans_lt hW)
  rw [← blk_mulVec_bdiag, hx]
  rfl

theorem red_blk [Fintype β] [Fintype Q] {x : β × Q → F2}
    (hx : Red (bstab S) x) (i : β) : Red S (blk x i) := by
  classical
  intro z hz
  have hz' : put i z ∈ bstab S := by
    intro j
    rw [blk_put]
    split_ifs
    · exact hz
    · exact S.zero_mem
  have h := hx _ hz'
  rw [hammingNorm_eq_sum_blk x, hammingNorm_eq_sum_blk (x + put i z)] at h
  have := sum_eq_of_ne (f := fun j => hammingNorm (blk (x + put i z) j))
    (g := fun j => hammingNorm (blk x j)) i fun j hj => by
      simp only [blk_add, blk_put, hj, ↓reduceIte, add_zero]
  simp only [blk_add, blk_put, ↓reduceIte] at this h
  omega

/-- **The single-shot property of all blocks.** -/
theorem key_bdiag [Fintype β] [DecidableEq β] [Fintype Q] [Fintype κ] {K W : ℕ}
    (hkey : Key HX G S K W) :
    Key (bdiag HX : Matrix (β × κ) (β × Q) F2) (bgen G) (bstab S) K W := by
  intro x hred hW hne
  obtain ⟨i, hi⟩ : ∃ i, HX *ᵥ blk x i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hne (funext fun a => by rw [show a = (a.1, a.2) from rfl, mulVec_bdiag, hcon]; rfl)
  obtain ⟨F, ⟨hF0, g, hg⟩, hsub, hK, hineq⟩ :=
    hkey _ (red_blk hred i) ((hammingNorm_blk_le x i).trans_lt hW) hi
  have hmv : bdiag HX *ᵥ put i F = put i (HX *ᵥ F) := by
    funext a
    rw [show a = (a.1, a.2) from rfl, mulVec_bdiag, blk_put]
    by_cases h : a.1 = i <;> simp [put, h]
  refine ⟨put i F, ⟨fun h0 => hF0 (funext fun q => ?_), (i, g), fun a ha => ?_⟩, fun a ha => ?_,
    ?_, ?_⟩
  · have := congrFun h0 (i, q)
    simpa [put] using this
  · simp only [put] at ha
    split_ifs at ha with h
    · exact mem_bgen.2 ⟨h, hg _ ha⟩
    · exact absurd rfl ha
  · simp only [put] at ha
    split_ifs at ha with h
    · have := hsub _ ha
      simpa [blk, ← h] using this
    · exact absurd rfl ha
  · rw [hammingNorm_put, hmv, hammingNorm_put]
    exact hK
  · rw [hmv, hammingNorm_put, hammingNorm_eq_sum_blk (bdiag HX *ᵥ x),
      hammingNorm_eq_sum_blk (bdiag HX *ᵥ (x + put i F))]
    have := sum_eq_of_ne (f := fun j => hammingNorm (blk (bdiag HX *ᵥ (x + put i F)) j))
      (g := fun j => hammingNorm (blk (bdiag HX *ᵥ x) j)) i fun j hj => by
        simp only [blk_mulVec_bdiag, blk_add, blk_put, hj, ↓reduceIte, add_zero]
    simp only [blk_mulVec_bdiag, blk_add, blk_put, ↓reduceIte] at this ⊢
    omega

theorem mem_nbr_bdiag [Fintype β] [DecidableEq β] [Fintype κ] {a : β × Q} {y : β × κ} :
    y ∈ FlipDecoder.nbr (bdiag HX : Matrix (β × κ) (β × Q) F2) a ↔
      y.1 = a.1 ∧ HX y.2 a.2 ≠ 0 := by
  simp only [FlipDecoder.nbr, bdiag]
  by_cases h : y.1 = a.1 <;> simp [h]

theorem card_nbr_bdiag_le [Fintype β] [DecidableEq β] [Fintype κ] {Δ : ℕ}
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (a : β × Q) :
    #(FlipDecoder.nbr (bdiag HX : Matrix (β × κ) (β × Q) F2) a) ≤ Δ := by
  refine le_trans (card_le_card_of_injOn Prod.snd (by
    intro y hy
    rw [Finset.mem_coe, mem_nbr_bdiag] at hy
    rw [Finset.mem_coe, FlipDecoder.nbr, mem_filter]
    exact ⟨mem_univ _, hy.2⟩) ?_) (hcol a.2)
  intro y hy y' hy' h
  rw [Finset.mem_coe, mem_nbr_bdiag] at hy hy'
  exact Prod.ext (hy.1.trans hy'.1.symm) h

/-- The vertex of one block corresponding to a vertex of the cluster graph of all blocks. -/
def toB : (β × Q) ⊕ (β × κ) → Q ⊕ κ := Sum.map Prod.snd Prod.snd

/-- The block of a vertex of the cluster graph of all blocks. -/
def blockOf : (β × Q) ⊕ (β × κ) → β := Sum.elim Prod.fst Prod.fst

theorem tAdj_bdiag [DecidableEq β] {u v : (β × Q) ⊕ (β × κ)}
    (h : (clusterGraph (bdiag HX : Matrix (β × κ) (β × Q) F2) (bgen G)).Adj u v) :
    blockOf u = blockOf v ∧ (clusterGraph HX G).Adj (toB u) (toB v) := by
  change tAdj _ _ u v at h
  change _ ∧ tAdj HX G (toB u) (toB v)
  rcases u with ⟨i, q⟩ | ⟨i, k⟩ <;> rcases v with ⟨j, q'⟩ | ⟨j, k'⟩ <;>
    simp only [tAdj, bdiag, blockOf, toB, Sum.elim_inl, Sum.elim_inr, Sum.map_inl,
      Sum.map_inr] at h ⊢
  · obtain ⟨hne, ⟨⟨l, k⟩, h1, h2⟩ | ⟨⟨l, g⟩, h1, h2⟩⟩ := h
    · by_cases e1 : l = i
      · by_cases e2 : l = j
        · subst e1; subst e2
          simp only [↓reduceIte] at h1 h2
          exact ⟨rfl, fun e => hne (by rw [e]), Or.inl ⟨k, h1, h2⟩⟩
        · simp [e2] at h2
      · simp [e1] at h1
    · obtain ⟨e1, g1⟩ := mem_bgen.1 h1
      obtain ⟨e2, g2⟩ := mem_bgen.1 h2
      simp only at e1 e2 g1 g2
      subst e1; subst e2
      exact ⟨rfl, fun e => hne (by rw [e]), Or.inr ⟨g, g1, g2⟩⟩
  · by_cases e : j = i
    · simp only [e, ↓reduceIte] at h
      exact ⟨e.symm, h⟩
    · simp [e] at h
  · by_cases e : i = j
    · simp only [e, ↓reduceIte] at h
      exact ⟨e, h⟩
    · simp [e] at h

/-- **The cluster graph of all blocks has the degree bound of one block.** -/
theorem card_neighborFinset_bdiag_le [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q]
    [DecidableRel (clusterGraph HX G).Adj]
    [DecidableRel (clusterGraph (bdiag HX : Matrix (β × κ) (β × Q) F2) (bgen G)).Adj]
    {ΔG : ℕ} (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG)
    (u : (β × Q) ⊕ (β × κ)) :
    ((clusterGraph (bdiag HX : Matrix (β × κ) (β × Q) F2) (bgen G)).neighborFinset u).card ≤
      ΔG := by
  refine le_trans (card_le_card_of_injOn toB (fun v hv => ?_) ?_) (hΔG (toB u))
  · rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv ⊢
    exact (tAdj_bdiag hv).2
  intro v hv v' hv' h
  rw [Finset.mem_coe, SimpleGraph.mem_neighborFinset] at hv hv'
  have e1 := (tAdj_bdiag hv).1
  have e2 := (tAdj_bdiag hv').1
  rcases v with ⟨j, q⟩ | ⟨j, k⟩ <;> rcases v' with ⟨j', q'⟩ | ⟨j', k'⟩ <;>
    simp only [toB, blockOf, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr,
      Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h e1 e2 ⊢
  all_goals (subst h; subst e1; subst e2; rfl)

end Code

/-! ### Block-linear gates -/

section Gates

/-- The block-linear map of `M`: `(blin M u) (i, q) = ∑ⱼ M i j u (j, q)`. -/
def blin [Fintype β] (M : Matrix β β F2) (u : β × Q → F2) : β × Q → F2 :=
  fun a => ∑ j, M a.1 j * u (j, a.2)

theorem blin_add [Fintype β] (M : Matrix β β F2) (u u' : β × Q → F2) :
    blin M (u + u') = blin M u + blin M u' := by
  funext a
  simp only [blin, Pi.add_apply, mul_add, sum_add_distrib]

theorem blk_blin [Fintype β] (M : Matrix β β F2) (u : β × Q → F2) (i : β) :
    blk (blin M u) i = ∑ j, M i j • blk u j := by
  funext q
  simp only [blk, blin, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

theorem blin_mem_bstab [Fintype β] {S : Submodule F2 (Q → F2)} (M : Matrix β β F2)
    {z : β × Q → F2} (hz : z ∈ bstab S) : blin M z ∈ bstab S := by
  intro i
  rw [blk_blin]
  exact S.sum_mem fun j _ => S.smul_mem _ (hz j)

/-- The inputs of the output `(i, q)` of `blin M`. -/
def blinNbr [Fintype β] [DecidableEq β] [DecidableEq Q] (M : Matrix β β F2) (a : β × Q) :
    Finset (β × Q) :=
  (univ.filter fun j => M a.1 j ≠ 0).image fun j => (j, a.2)

theorem blin_local [Fintype β] [DecidableEq β] [DecidableEq Q] (M : Matrix β β F2)
    (u : β × Q → F2) (a : β × Q) (h : ∀ y ∈ blinNbr M a, u y = 0) : blin M u a = 0 := by
  refine sum_eq_zero fun j _ => ?_
  by_cases hj : M a.1 j = 0
  · rw [hj, zero_mul]
  · rw [h (j, a.2) (mem_image.2 ⟨j, mem_filter.2 ⟨mem_univ _, hj⟩, rfl⟩), mul_zero]

theorem card_blinNbr_le [Fintype β] [DecidableEq β] [DecidableEq Q] (M : Matrix β β F2) {a : ℕ}
    (ha : ∀ i, #(univ.filter fun j => M i j ≠ 0) ≤ a) (x : β × Q) : #(blinNbr M x) ≤ a :=
  card_image_le.trans (ha x.1)

theorem card_fanout_blin_le [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
    (M : Matrix β β F2) {b : ℕ} (hb : ∀ j, #(univ.filter fun i => M i j ≠ 0) ≤ b)
    (y : β × Q) : #(univ.filter fun x => y ∈ blinNbr M x) ≤ b := by
  refine le_trans (card_le_card_of_injOn Prod.fst (fun x hx => ?_) ?_) (hb y.1)
  · rw [Finset.mem_coe, mem_filter] at hx ⊢
    obtain ⟨j, hj, e⟩ := mem_image.1 hx.2
    refine ⟨mem_univ _, ?_⟩
    rw [← e]
    exact (mem_filter.1 hj).2
  intro x hx x' hx' h
  rw [Finset.mem_coe, mem_filter] at hx hx'
  obtain ⟨j, -, e⟩ := mem_image.1 hx.2
  obtain ⟨j', -, e'⟩ := mem_image.1 hx'.2
  exact Prod.ext h ((congrArg Prod.snd e).trans (congrArg Prod.snd e').symm)

/-- A transversal CNOT from block `c` to block `t` acting on `X` errors: the `X` error of the
control is copied onto the target. -/
def cnotMat [DecidableEq β] (c t : β) : Matrix β β F2 :=
  fun i j => if i = j then 1 else if i = t ∧ j = c then 1 else 0

/-- The transpose of a transversal CNOT is the CNOT with control and target exchanged. -/
theorem cnotMat_transpose [DecidableEq β] (c t : β) : (cnotMat c t)ᵀ = cnotMat t c := by
  ext i j
  simp only [transpose_apply, cnotMat]
  by_cases h : j = i
  · simp [h]
  · simp [h, Ne.symm h, and_comm]

theorem blin_cnotMat_target [Fintype β] [DecidableEq β] {c t : β} (hct : c ≠ t)
    (u : β × Q → F2) (q : Q) : blin (cnotMat c t) u (t, q) = u (t, q) + u (c, q) := by
  have key : ∀ j, cnotMat c t t j * u (j, q) =
      (if j = t then u (t, q) else 0) + (if j = c then u (c, q) else 0) := by
    intro j
    by_cases h1 : j = t
    · subst h1
      simp [cnotMat, Ne.symm hct]
    · by_cases h2 : j = c
      · subst h2
        simp [cnotMat, h1, Ne.symm h1]
      · simp [cnotMat, h1, h2, Ne.symm h1]
  simp only [blin]
  rw [sum_congr rfl fun j _ => key j, sum_add_distrib]
  simp

theorem blin_cnotMat_ne [Fintype β] [DecidableEq β] {c t i : β} (hi : i ≠ t)
    (u : β × Q → F2) (q : Q) : blin (cnotMat c t) u (i, q) = u (i, q) := by
  simp only [blin]
  rw [sum_eq_single i (fun j _ hj => by simp [cnotMat, Ne.symm hj, hi]) (by simp)]
  simp [cnotMat]

theorem cnotMat_row_le [Fintype β] [DecidableEq β] (c t : β) (i : β) :
    #(univ.filter fun j => cnotMat c t i j ≠ 0) ≤ 2 := by
  refine (card_le_card (s := univ.filter fun j => cnotMat c t i j ≠ 0) (t := {i, c}) ?_).trans
    card_le_two
  intro j hj
  rw [mem_filter] at hj
  rw [mem_insert, mem_singleton]
  by_contra hcon
  push Not at hcon
  exact hj.2 (by simp [cnotMat, Ne.symm hcon.1, hcon.2])

theorem cnotMat_col_le [Fintype β] [DecidableEq β] (c t : β) (j : β) :
    #(univ.filter fun i => cnotMat c t i j ≠ 0) ≤ 2 := by
  refine (card_le_card (s := univ.filter fun i => cnotMat c t i j ≠ 0) (t := {j, t}) ?_).trans
    card_le_two
  intro i hi
  rw [mem_filter] at hi
  rw [mem_insert, mem_singleton]
  by_contra hcon
  push Not at hcon
  exact hi.2 (by simp [cnotMat, hcon.1, hcon.2])

end Gates

/-! ### The memory with transversal gates between blocks -/

section Memory

variable [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q]
variable {HX : Matrix κ Q F2} {G : ι → Finset Q} {K Δ : ℕ}

/-- **A memory of several blocks with transversal gates, decoded by single-shot decoding.** Let
one block satisfy the hypotheses of `SingleShotPerc.single_shot_memory`. Run `T` rounds on the
blocks `β`; at the start of round `s` the block-linear gate `blin (Ms s)` acts on the `X` errors
(for instance a layer of transversal CNOTs), where the rows of `Ms s` have at most `a` and the
columns at most `b` nonzero entries. With `ρ = 2 e q / (1 - 2 e Δ_G q) ≤ σ^b`, `0 ≤ σ ≤ 1` and
`√(a σ) + √p_Q ≤ q₀^M`, the total error ends outside the stabilizers with probability at most
`(T + 1) (|V| / (e Δ_G)) (2 e Δ_G q₀)^t / (1 - 2 e Δ_G q₀)`, where `V` are the qubits and checks
of all blocks. -/
theorem blocks_memory_gates [Finite ι] [DecidableRel (clusterGraph HX G).Adj]
    {S : Submodule F2 (Q → F2)} {W t ΔG T : ℕ}
    (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S K W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ Δ) (ht : (1 + 2 * K * (Δ + 1)) * t ≤ W) (ht1 : 1 ≤ t)
    (hΔG : ∀ v, ((clusterGraph HX G).neighborFinset v).card ≤ ΔG) (hΔG1 : 1 ≤ ΔG)
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag HX) (bgen G) K) (σ, 0) (decS σ) ∧
      Terminal (bdiag HX) (bgen G) K (decS σ))
    (Ms : ℕ → Matrix β β F2) {a b : ℕ} (ha1 : 1 ≤ a) (hb1 : 1 ≤ b)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hb : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ b)
    {w : Finset (Fin T × ((β × Q) ⊕ (β × κ))) → ℝ} {p : Fin T × ((β × Q) ⊕ (β × κ)) → ℝ}
    (h : IsLocalStochastic w p)
    {pQ pD q₀ q σ : ℝ} (hpQ0 : 0 ≤ pQ) (hpD0 : 0 ≤ pD)
    (hpQ : ∀ s x, p (s, .inl x) ≤ pQ) (hpD : ∀ s k, p (s, .inr k) ≤ pD)
    (hq₀0 : 0 ≤ q₀) (hq₀1 : q₀ ≤ 1) (hr₀ : 2 * Real.exp 1 * (ΔG : ℝ) * q₀ < 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hr : 2 * Real.exp 1 * (ΔG : ℝ) * q < 1)
    (hσ0 : 0 ≤ σ) (hσ1 : σ ≤ 1)
    (hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q) ≤ σ ^ b)
    (hρQ : Real.sqrt ((a : ℝ) * σ) + Real.sqrt pQ ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hρD : Real.sqrt pD ≤ q₀ ^ ((1 + 2 * K) * (1 + Δ)))
    (hqD : Real.sqrt pD ≤ q ^ (20 * K + 1)) :
    ∑ Φ with LogicalErrorG (bdiag HX) (bstab S) decS (fun s => blin (Ms s)) Φ, w Φ ≤
      ((T : ℝ) + 1) * ((Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) / (Real.exp 1 * (ΔG : ℝ)) *
        (2 * Real.exp 1 * (ΔG : ℝ) * q₀) ^ t / (1 - 2 * Real.exp 1 * (ΔG : ℝ) * q₀)) := by
  classical
  exact single_shot_memory_gates (fun _ hz => bdiag_mulVec_of_mem hS0 hz)
    (fun _ hx hW => mem_bstab_of_dist hdist hx hW) (key_bdiag hkey) (card_nbr_bdiag_le hcol)
    ht ht1 (card_neighborFinset_bdiag_le hΔG) hΔG1 decS hdecS (fun s => blin (Ms s))
    (fun s => blin_add (Ms s)) (fun s _ hz => blin_mem_bstab (Ms s) hz)
    (fun s => blinNbr (Ms s)) (fun s => blin_local (Ms s)) ha1 hb1
    (fun s => card_blinNbr_le (Ms s) (ha s)) (fun s => card_fanout_blin_le (Ms s) (hb s)) h
    hpQ0 hpD0 hpQ hpD hq₀0 hq₀1 hr₀ hq0 hq1 hr hσ0 hσ1 hρσ hρQ hρD hqD

end Memory

end SingleShotBlocks
