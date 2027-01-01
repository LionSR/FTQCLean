/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.MultiBlock

/-!
# The blocks of a location and the faults of its exRec

A block of a location of a circuit is *fed*, if a link brings it from an earlier location, or
*fresh*, if no earlier location acts on it (`Layout.Fed`, `Layout.Fresh`, `Layout.FedOrFresh`).
The proof of Theorem 14.1 (Gottesman, eqs. (14.9)–(14.14)) filters every fed block at the number
of faults of its leading EC gadget (`Layout.leadFaults`) and every fresh block at `0`, and uses
only that these numbers and the faults of the gadget, with those of any single trailing EC
gadget, are at most `t` (`Layout.FewFaults`). This holds for every exRec with at most `t` faults
(`Layout.fewFaults_of_card_le`), good in the sense of Definition 14.4.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2–14.5, Theorem 14.1, eqs. (14.9)–(14.14).
-/

open Finset

namespace HilbertMB

/-- **Every block of a location after the preparation is fed by a link** (the layout of a circuit
whose preparation acts on all blocks): for every location `j ≠ 0` and every block `b` of `j`
there is a link of `b` entering `j`. -/
def Layout.Fed {n : ℕ} {B Lk : Type} (Λ : Layout n B Lk) : Prop :=
  ∀ j : Fin (n + 2), j.val ≠ 0 → ∀ b ∈ Λ.blk j, ∃ k, Λ.W.cons k = j ∧ Λ.lblk k = b

namespace Layout

variable {n : ℕ} {B Lk : Type} (Λ : Layout n B Lk)

/-! ### Fresh blocks -/

/-- **The block `b` is fresh at the location `j`**: no location before `j` acts on it, so the
location `j` receives it in its input state (lazy preparation). -/
def Fresh (j : Fin (n + 2)) (b : B) : Prop :=
  ∀ u : Fin (n + 2), u.val < j.val → b ∉ Λ.blk u

instance [DecidableEq B] (j : Fin (n + 2)) (b : B) : Decidable (Λ.Fresh j b) := by
  unfold Fresh
  infer_instance

/-- **Every block of every location is fed by a link or fresh.** -/
def FedOrFresh : Prop :=
  ∀ j : Fin (n + 2), ∀ b ∈ Λ.blk j, (∃ k, Λ.W.cons k = j ∧ Λ.lblk k = b) ∨ Λ.Fresh j b

/-- The block of a link entering `j` is not fresh at `j`. -/
theorem not_fresh_lblk {k : Lk} {j : Fin (n + 2)} (hk : Λ.W.cons k = j) :
    ¬ Λ.Fresh j (Λ.lblk k) :=
  fun h => h (Λ.W.prod k) (hk ▸ Λ.prod_lt_cons k) (Λ.lblk_prod k)

/-- Every block is fresh at the location `0`. -/
theorem fresh_zero (b : B) : Λ.Fresh 0 b :=
  fun _ hu => absurd hu (Nat.not_lt_zero _)

/-- **The layouts with an all-block preparation are covered**: a fed layout is fed or fresh. -/
theorem Fed.fedOrFresh {Λ : Layout n B Lk} (h : Λ.Fed) : Λ.FedOrFresh := by
  intro j b hb
  by_cases hj : j.val = 0
  · right
    intro _ hu
    omega
  · exact Or.inl (h j hj b hb)

/-! ### The faults of an exRec, block by block -/

section Faults

variable [DecidableEq B] [Fintype Lk] [DecidableEq Lk] {Le Lg : Type} [Fintype Le]
  [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] (Φ : Finset (Site n Lk Le Lg))
  {j : Fin (n + 2)}

/-- **The number of faults of the leading EC gadget of the block `b` at the location `j`** (zero
if no link brings `b` to `j`). -/
def leadFaults (j : Fin (n + 2)) (b : B) : ℕ :=
  ∑ k with Λ.W.cons k = j ∧ Λ.lblk k = b, (ecFaults Φ k).card

omit [Fintype Lg] in
/-- A block is brought to a location by at most one link. -/
theorem leadFaults_lblk {k : Lk} (hk : Λ.W.cons k = j) :
    Λ.leadFaults Φ j (Λ.lblk k) = (ecFaults Φ k).card :=
  Finset.sum_eq_single_of_mem k (Finset.mem_filter.2 ⟨Finset.mem_univ _, hk, rfl⟩)
    fun k' hk' hne => by
      obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk'
      exact (Λ.lblk_ne_of_live (Λ.live_of_cons_eq h1) (Λ.live_of_cons_eq hk) hne h2).elim

omit [Fintype Lg] in
/-- No link brings a fresh block to its location. -/
theorem leadFaults_of_fresh {b : B} (hb : Λ.Fresh j b) : Λ.leadFaults Φ j b = 0 := by
  refine Finset.sum_eq_zero fun k hk => ?_
  obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hk
  exact absurd (h2 ▸ hb) (Λ.not_fresh_lblk h1)

omit [Fintype Lg] in
/-- The leading faults of a location, block by block. -/
theorem sum_leadFaults (j : Fin (n + 2)) :
    ∑ b ∈ Λ.blk j, Λ.leadFaults Φ j b = ∑ k with Λ.W.cons k = j, (ecFaults Φ k).card := by
  simp only [leadFaults, ← Finset.filter_filter]
  exact Finset.sum_fiberwise_of_maps_to
    (fun k hk => (Finset.mem_filter.1 hk).2 ▸ Λ.lblk_cons k) _

/-- **The fault counts that the proof of Theorem 14.1 uses**: the faults of the leading EC gadgets
and of the gadget of `j`, together with those of any single trailing EC gadget that is not cut,
number at most `t`. -/
def FewFaults (t : ℕ) (j : Fin (n + 2)) (cut : Lk → Bool) : Prop :=
  ∑ b ∈ Λ.blk j, Λ.leadFaults Φ j b + (gadFaults Φ j).card ≤ t ∧
    ∀ k, Λ.W.prod k = j → cut k = false →
      ∑ b ∈ Λ.blk j, Λ.leadFaults Φ j b + (gadFaults Φ j).card + (ecFaults Φ k).card ≤ t

variable {Λ Φ} {t : ℕ} {cut : Lk → Bool}

/-- **An exRec with at most `t` faults has few faults block by block.** -/
theorem fewFaults_of_card_le (h : (Λ.W.faultsIn Φ j cut).card ≤ t) : Λ.FewFaults Φ t j cut := by
  have key : ∀ Ks : Finset Lk, (∀ k ∈ Ks, Λ.W.cons k = j ∨ (Λ.W.prod k = j ∧ cut k = false)) →
      ∑ k ∈ Ks, (ecFaults Φ k).card + (gadFaults Φ j).card ≤ t := fun Ks hKs =>
    (Λ.W.sum_card_le_card_faultsIn (Φ := Φ) (cut := cut) Ks (fun k => ecFaults Φ k)
      (gadFaults Φ j) hKs (fun k _ a ha => (Finset.mem_filter.1 ha).2)
      fun a ha => (Finset.mem_filter.1 ha).2).trans h
  rw [FewFaults, sum_leadFaults]
  refine ⟨key _ fun k hk => Or.inl (Finset.mem_filter.1 hk).2, fun k hk hc => ?_⟩
  have hk' : k ∉ univ.filter fun k => Λ.W.cons k = j := fun h' => by
    have := Λ.prod_lt_cons k
    rw [(Finset.mem_filter.1 h').2, hk] at this
    exact lt_irrefl _ this
  have := key (insert k (univ.filter fun k => Λ.W.cons k = j)) fun k' hk'' => by
    rcases Finset.mem_insert.1 hk'' with rfl | h'
    · exact Or.inr ⟨hk, hc⟩
    · exact Or.inl (Finset.mem_filter.1 h').2
  rw [Finset.sum_insert hk'] at this
  omega

/-- **A good exRec in the sense of Definition 14.4** has few faults block by block. -/
theorem fewFaults_of_not_countBad
    (h : ¬ DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t j cut
      (Λ.W.faultsIn Φ j cut)) : Λ.FewFaults Φ t j cut :=
  fewFaults_of_card_le (Nat.le_of_lt_succ (not_le.1 h))

/-- A leading EC gadget of an exRec with few faults has at most `t` faults. -/
theorem FewFaults.card_ecFaults_le (h : Λ.FewFaults Φ t j cut) {k : Lk} (hk : Λ.W.cons k = j) :
    (ecFaults Φ k).card ≤ t := by
  rw [← Λ.leadFaults_lblk Φ hk]
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (hk ▸ Λ.lblk_cons k)).trans
    ((Nat.le_add_right _ _).trans h.1)

/-! ### Witnesses of the bad locations -/

omit [DecidableEq B] in
/-- **The bad locations have pairwise disjoint witnesses, read through an embedding** (Procedure
14.1, Lemma 14.7): if the locations `X` of a circuit are locations of `FT(C)` by the embedding `e`,
the bad locations of the image of a fault path `F` of the circuit have pairwise disjoint sets of
`t + 1` faults of `F` in their exRecs. -/
theorem exists_disjoint_witness_map {X : Type} [Fintype X] {t : ℕ}
    (e : X ↪ Site n Lk Le Lg) (F : Finset X) :
    ∃ g : Fin (n + 2) → Finset X,
      (∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F.map e),
        g j ∈ (univ.filter fun x => e x ∈ Λ.W.exRec (Le := Le) (Lg := fun _ => Lg) j
          fun _ => false).powersetCard (t + 1) ∧ g j ⊆ F) ∧
      ∀ j ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F.map e),
        ∀ j' ∈ Λ.W.badBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F.map e),
          j ≠ j' → Disjoint (g j) (g j') := by
  obtain ⟨g, hg, hd⟩ := Λ.W.exists_disjoint_witness_full (Le := Le) (Lg := fun _ => Lg)
    (t := t) (F.map e)
  refine ⟨fun j => F.filter fun x => e x ∈ g j, fun j hj => ⟨?_, filter_subset _ _⟩,
    fun j hj j' hj' hne => disjoint_left.2 fun x hx hx' =>
      disjoint_left.1 (hd j hj j' hj' hne) (mem_filter.1 hx).2 (mem_filter.1 hx').2⟩
  obtain ⟨hgm, hgs⟩ := hg j hj
  obtain ⟨hsub, hcard⟩ := mem_powersetCard.1 hgm
  have hmap : (F.filter fun x => e x ∈ g j).map e = g j := by
    ext y
    simp only [mem_map, mem_filter]
    refine ⟨fun ⟨x, ⟨_, hx⟩, h⟩ => h ▸ hx, fun hy => ?_⟩
    obtain ⟨x, hx, rfl⟩ := mem_map.1 (hgs hy)
    exact ⟨x, ⟨hx, hy⟩, rfl⟩
  exact mem_powersetCard.2 ⟨fun x hx => mem_filter.2 ⟨mem_univ _, hsub (mem_filter.1 hx).2⟩,
    by rw [← card_map e, hmap, hcard]⟩

end Faults

end Layout

end HilbertMB
