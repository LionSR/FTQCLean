/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CutEntanglement

/-!
# Packing the forced ebits of many correctable blocks into few cuts

A sum of entanglement bounds over many regions need not give a large *single* cut.
For bounded-weight stabilizer checks one can merge regions at small cost. At each
block choose just enough restrictions of checks to complete the internal stabilizers
to the restricted space. A selected restriction is still available after merging
if the check meets no other block of the same color. A uniformly random coloring
loses at most a `(w-1)/t` fraction of the selected restrictions on average, for
check weight `w` and `t` colors.

This argument uses no bound on the number of checks at a qubit. It works for
redundant generators and for arbitrary correctable blocks. In particular the cuts
do not depend on the logical state.
-/

open Module Symp Finset

namespace StabCode

section Counting

variable {β κ : Type*} [Fintype β] [DecidableEq β] {t : ℕ}

/-- Among all colorings of the blocks exactly one in `t` identifies two fixed
distinct blocks. The bijection saves the overwritten color. -/
private theorem count_collision {i j : β} (h : i ≠ j) (t : ℕ) :
    t * (∑ c : β → Fin t, if c i = c j then 1 else 0) = Fintype.card (β → Fin t) := by
  let e : (β → Fin t) ≃ Fin t × {c : β → Fin t // c i = c j} :=
    { toFun := fun c => (c i, ⟨Function.update c i (c j), by simp [h.symm]⟩)
      invFun := fun a => Function.update a.2.val i a.1
      left_inv := fun c => by simp
      right_inv := by
        rintro ⟨x, c, hc⟩
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simp [h.symm, ← hc] }
  simpa only [Fintype.card_prod, Fintype.card_fin, Fintype.card_subtype, card_filter]
    using (Fintype.card_congr e).symm

/-- Count once for every other hit of the same color. -/
private def collisions (J : β → Finset κ) (other : β → κ → Finset β) (c : β → Fin t)
    (i : β) : ℕ :=
  ∑ j ∈ J i, ∑ b ∈ other i j, if c b = c i then 1 else 0

omit [DecidableEq β] in
private theorem exists_few_collisions (ht : 0 < t) (J : β → Finset κ)
    (other : β → κ → Finset β) (hne : ∀ i j, i ∉ other i j) :
    ∃ c : β → Fin t, t * (∑ i, collisions J other c i) ≤
      ∑ i, ∑ j ∈ J i, (other i j).card := by
  classical
  have : NeZero t := ⟨ht.ne'⟩
  have hsum : ∑ c : β → Fin t, t * (∑ i, collisions J other c i) =
      ∑ _ : β → Fin t, ∑ i, ∑ j ∈ J i, (other i j).card := by
    rw [← Finset.mul_sum, Finset.sum_comm, Finset.mul_sum,
      Finset.sum_comm (f := fun (_ : β → Fin t) i => ∑ j ∈ J i, (other i j).card)]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold collisions
    rw [Finset.sum_comm, Finset.mul_sum, Finset.sum_comm (f := fun (_ : β → Fin t) j =>
      (other i j).card)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul]
    rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_congr rfl fun b hb => count_collision (fun (he : b = i) =>
      hne i j (he ▸ hb)) t
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty hsum.le
  exact ⟨c, hc⟩

end Counting

/-- Complete a subspace from a spanning family by adding at most its codimension
many vectors. Keeping the original indices preserves the sparsity information. -/
theorem complete_from_checks {E κ : Type*} [AddCommGroup E] [Module F2 E]
    [FiniteDimensional F2 E] (f : κ → E) (V W : Submodule F2 E)
    (hV : V = Submodule.span F2 (Set.range f)) (hW : W ≤ V) :
    ∃ J : Finset κ, J.card + finrank F2 W ≤ finrank F2 V ∧
      (∀ j ∈ J, f j ≠ 0) ∧
      ∀ U : Submodule F2 E, W ≤ U → (∀ j ∈ J, f j ∈ U) → V ≤ U := by
  classical
  by_cases h : ∀ j, f j ∈ W
  · refine ⟨∅, by simpa using Submodule.finrank_mono hW, by simp, fun U hU _ => ?_⟩
    rw [hV]
    exact Submodule.span_le.2 (by rintro _ ⟨j, rfl⟩; exact hU (h j))
  push Not at h
  obtain ⟨j, hj⟩ := h
  let W' := W ⊔ Submodule.span F2 {f j}
  have hw' : W' ≤ V := sup_le hW ((Submodule.span_singleton_le_iff_mem _ _).2
    (hV.symm ▸ Submodule.subset_span (Set.mem_range_self j) : f j ∈ V))
  have hr : finrank F2 W' = finrank F2 W + 1 := Submodule.finrank_sup_span_singleton hj
  obtain ⟨J, hcard, hne, hspan⟩ := complete_from_checks f V W' hV hw'
  refine ⟨insert j J, ?_, ?_, fun U hu hj' => ?_⟩
  · have := card_insert_le j J
    omega
  · intro k hk
    rcases mem_insert.1 hk with rfl | hk
    · rintro hz
      exact hj (hz.symm ▸ W.zero_mem)
    · exact hne k hk
  · exact hspan U (sup_le hu ((Submodule.span_singleton_le_iff_mem _ _).2
      (hj' j (mem_insert_self _ _)))) fun k hk => hj' k (mem_insert_of_mem hk)
termination_by finrank F2 V - finrank F2 W
decreasing_by
  change finrank F2 V - finrank F2 W' < finrank F2 V - finrank F2 W
  have := Submodule.finrank_mono hw'
  rw [hr] at this ⊢
  omega


variable {ι β κ : Type*} [Fintype ι] [DecidableEq β]

/-- The qubits allocated to block `i` by `f`. Empty blocks are allowed. -/
def block (f : ι → β) (i : β) : Finset ι :=
  univ.filter fun q => f q = i

@[simp]
theorem mem_block {f : ι → β} {i : β} {q : ι} : q ∈ block f i ↔ f q = i := by
  simp [block]

theorem pairwiseDisjoint_block (f : ι → β) (I : Finset β) :
    (I : Set β).PairwiseDisjoint (block f) := by
  intro i _ j _ hij
  exact Finset.disjoint_left.2 fun _ hi hj => hij ((mem_block.1 hi).symm.trans (mem_block.1 hj))

variable {S : StabCode ι} {G : κ → Pauli ι}

private theorem IsGeneratedBy.exists_subfamily (hG : S.IsGeneratedBy G) (J : Finset κ) :
    ∃ T : StabCode ι, T ≤ S ∧ T.IsGeneratedBy (fun j : ↥J => G j) := by
  let M : ↥J → Pauli ι := fun j => G j
  have hs : Subgroup.closure (Set.range M) ≤ S.toSubgroup := by
    rw [Subgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    exact hG.mem j
  exact ⟨ofChecks M (fun h => S.neg_one_notMem (hs h)), hs, rfl⟩

/-- Select a basis modulo any prescribed subspace, retaining original check indices.
The selected checks themselves generate a stabilizer with no nontrivial label in `V`. -/
theorem IsGeneratedBy.exists_basis_mod (hG : S.IsGeneratedBy G) (V : Submodule F2 (Symp ι F2)) :
    ∃ (J : Finset κ) (T : StabCode ι), T ≤ S ∧ T.IsBasis (fun j : ↥J => G j) ∧
      Disjoint T.hat V ∧ S.hat ≤ T.hat ⊔ V ∧ J.card + finrank F2 ↥(S.hat ⊓ V) = S.rank := by
  let W := S.hat ⊓ V
  obtain ⟨J, hj, _, hfill⟩ := complete_from_checks _ _ W hG.hat_eq inf_le_left
  obtain ⟨T, hs, hT⟩ := hG.exists_subfamily J
  have he : T.hat ⊔ W = S.hat := le_antisymm (sup_le (hat_mono hs) inf_le_left)
    (hfill _ le_sup_right fun j hj' => Submodule.mem_sup_left (toSymp_mem_hat (hT.mem ⟨j, hj'⟩)))
  have hd := Submodule.finrank_sup_add_finrank_inf_eq T.hat W
  rw [he, show T.hat ⊓ W = T.hat ⊓ V by
    rw [← inf_assoc, inf_eq_left.mpr (hat_mono hs)]] at hd
  have ht := hT.rank_le_card
  rw [rank, Fintype.card_coe] at ht
  refine ⟨J, T, hs, hT.isBasis_of_card_eq ?_, ?_, he.ge.trans (sup_le_sup_left inf_le_right _), ?_⟩
  · rw [Fintype.card_coe, rank]
    omega
  · rw [disjoint_iff, ← Submodule.finrank_eq_zero]
    omega
  · change J.card + finrank F2 W = finrank F2 S.hat
    omega

/-- Select a basis among the supplied checks, preserving the original
supports. Even an infinite generating family admits such a finite subfamily. -/
theorem IsGeneratedBy.exists_basis_subset (hG : S.IsGeneratedBy G) :
    ∃ J : Finset κ, S.IsBasis (fun j : ↥J => G j) := by
  obtain ⟨J, T, hs, hT, _, he, _⟩ := hG.exists_basis_mod ⊥
  rw [sup_bot_eq] at he
  exact ⟨J, eq_of_le_of_hat_le hs he ▸ hT⟩

variable [Fintype β] [DecidableEq ι]

theorem numLogical_le_sum_block_cutEbits (S : StabCode ι) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (block f i : Set ι)) :
    S.numLogical ≤ ∑ i, S.cutEbits (block f i) := by
  refine S.numLogical_le_sum_cutEbits univ _ (pairwiseDisjoint_block _ _) ?_ fun i _ => hc i
  ext q
  simp

private theorem choose_cut_checks (hG : S.IsGeneratedBy G) (A : Finset ι) :
    ∃ J : Finset κ, J.card ≤ 2 * S.cutEbits A ∧
      (∀ j ∈ J, Symp.restrict (A : Set ι) (G j).toSymp ≠ 0) ∧
      ∀ U : Submodule F2 (Symp ι F2), radical (S.cutSpace A) ≤ U →
        (∀ j ∈ J, Symp.restrict (A : Set ι) (G j).toSymp ∈ U) →
        S.cutSpace A ≤ U := by
  let r := Symp.restrict (K := F2) (A : Set ι)
  have hspan : S.cutSpace A = Submodule.span F2 (Set.range fun j => r (G j).toSymp) := by
    rw [cutSpace, hG.hat_eq, Submodule.map_span, ← Set.range_comp]
    rfl
  obtain ⟨J, hj, hne, hfill⟩ := complete_from_checks _ _ _ hspan (radical_le _)
  refine ⟨J, ?_, hne, hfill⟩
  have h := finrank_eq_radical_add_two_mul_ebitNum (S.cutSpace A)
  unfold cutEbits
  omega

omit [DecidableEq ι] in
private theorem ebitNum_eq_of_sup_radical {U V : Submodule F2 (Symp ι F2)}
    (h : U ⊔ radical V = V) : ebitNum U = ebitNum V := by
  have hu : U ≤ V := le_sup_left.trans_eq h
  have he : radical U = U ⊓ radical V := by
    refine le_antisymm (le_inf (radical_le _) (le_inf ((radical_le _).trans hu) ?_))
      (le_inf inf_le_left (inf_le_right.trans ((radical_le_dual _).trans (dual_le_dual hu))))
    have hd := congrArg dual h
    rw [dual_sup, dual_radical] at hd
    exact (le_inf (radical_le_dual _) ((radical_le _).trans (hu.trans le_sup_left))).trans_eq hd
  have hs := Submodule.finrank_sup_add_finrank_inf_eq U (radical V)
  rw [h, ← he] at hs
  have hU := finrank_eq_radical_add_two_mul_ebitNum U
  have hV := finrank_eq_radical_add_two_mul_ebitNum V
  omega

/-- **Sparse witness for a cut.** A cut forcing `e` ebits already does so
for a subset of exactly `2e` of the given checks. They are independent as
global checks, even when the original family has redundant checks. -/
theorem IsGeneratedBy.exists_cut_basis (hG : S.IsGeneratedBy G) (A : Finset ι) :
    ∃ (J : Finset κ) (T : StabCode ι), J.card = 2 * S.cutEbits A ∧
      T.IsBasis (fun j : ↥J => G j) ∧ T.cutEbits A = S.cutEbits A := by
  obtain ⟨J, hj, _, hfill⟩ := choose_cut_checks hG A
  obtain ⟨T, hs, hT⟩ := hG.exists_subfamily J
  have hspan : T.cutSpace A ⊔ radical (S.cutSpace A) = S.cutSpace A := by
    refine le_antisymm (sup_le (Submodule.map_mono (hat_mono (show T ≤ S from hs)))
      (radical_le _)) (hfill _ le_sup_right ?_)
    intro j hj'
    exact Submodule.mem_sup_left ⟨_, mem_hat.2 ⟨_, hT.mem ⟨j, hj'⟩, rfl⟩, rfl⟩
  have he : T.cutEbits A = S.cutEbits A := ebitNum_eq_of_sup_radical hspan
  have hm : finrank F2 (T.cutSpace A) ≤ T.rank := Submodule.finrank_map_le _ _
  have hd := finrank_eq_radical_add_two_mul_ebitNum (T.cutSpace A)
  have hTcard := hT.rank_le_card
  rw [Fintype.card_coe] at hTcard
  change _ = _ + 2 * T.cutEbits A at hd
  refine ⟨J, T, by omega, hT.isBasis_of_card_eq ?_, he⟩
  rw [Fintype.card_coe]
  omega

omit [Fintype β] in
private def otherBlocks (f : ι → β) (G : κ → Pauli ι) (i : β) (j : κ) : Finset β :=
  ((G j).support.image f).erase i

omit [Fintype β] in
/-- A nonzero block restriction can be charged to a touched block. -/
theorem mem_image_of_restrict_ne_zero {f : ι → β} {i : β} {P : Pauli ι}
    (h : Symp.restrict (block f i : Set ι) P.toSymp ≠ 0) :
    i ∈ P.support.image f := by
  by_contra hi
  apply h
  apply restrict_eq_zero_of_mem_supported_compl
  rw [mem_supported_iff]
  intro q hq hqi
  exact hi (mem_image.2 ⟨q, hq, mem_block.1 hqi⟩)

omit [Fintype β] in
private theorem restrict_eq_of_no_collision {f : ι → β} {i : β} {j : κ} {t : ℕ}
    (c : β → Fin t) (h : ∀ b ∈ otherBlocks f G i j, c b ≠ c i) :
    Symp.restrict (block (c ∘ f) (c i) : Set ι) (G j).toSymp =
      Symp.restrict (block f i : Set ι) (G j).toSymp := by
  have hz (q : ι) (hne : f q ≠ i) (he : c (f q) = c i) :
      (G j).toSymp (Sum.inl q) = 0 ∧ (G j).toSymp (Sum.inr q) = 0 :=
    Symp.notMem_support.1 fun hq =>
      h (f q) (mem_erase.2 ⟨hne, mem_image_of_mem f hq⟩) he
  funext x
  cases x with
  | inl q | inr q =>
    by_cases hq : f q = i
    · simp [hq]
    by_cases he : c (f q) = c i
    · simp [hq, he, (hz q hq he).1, (hz q hq he).2]
    · simp [hq, he]

omit [Fintype β] in
private theorem choose_restrictions (hG : S.IsGeneratedBy G) (f : ι → β) (i : β)
    (hc : S.IsCorrectable (block f i : Set ι)) :
    ∃ J : Finset κ, J.card ≤ 2 * S.cutEbits (block f i) ∧
      (∀ j ∈ J, i ∈ (G j).support.image f) ∧
      ∀ U : Submodule F2 (Symp ι F2), S.hat ⊓ supported (block f i : Set ι) ≤ U →
        (∀ j ∈ J, Symp.restrict (block f i : Set ι) (G j).toSymp ∈ U) →
        S.cutSpace (block f i) ≤ U := by
  obtain ⟨J, hj, hne, hfill⟩ := choose_cut_checks hG (block f i)
  rw [hc.radical_cutSpace] at hfill
  exact ⟨J, hj, fun j h => mem_image_of_restrict_ne_zero (hne j h), hfill⟩

omit [Fintype β] in
private theorem cutSpace_loss_le (hG : S.IsGeneratedBy G) (f : ι → β) (J : β → Finset κ)
    (i : β) (hc : S.IsCorrectable (block f i : Set ι))
    (hfill : ∀ U : Submodule F2 (Symp ι F2), S.hat ⊓ supported (block f i : Set ι) ≤ U →
      (∀ j ∈ J i, Symp.restrict (block f i : Set ι) (G j).toSymp ∈ U) →
      S.cutSpace (block f i) ≤ U) {t : ℕ} (c : β → Fin t) :
    S.cutEbits (block f i) + (block f i).card ≤
      finrank F2 (S.cutSpace (block (c ∘ f) (c i)) ⊓ supported (block f i : Set ι) :
        Submodule F2 (Symp ι F2)) + collisions J (otherBlocks f G) c i := by
  classical
  let U := S.cutSpace (block (c ∘ f) (c i)) ⊓ supported (block f i : Set ι)
  let bad := (J i).filter fun j => ∃ b ∈ otherBlocks f G i j, c b = c i
  let r (j : κ) := Symp.restrict (block f i : Set ι) (G j).toSymp
  let extra := Submodule.span F2 (Set.range fun j : ↥bad => r j)
  have hbad : bad.card ≤ collisions J (otherBlocks f G) c i := by
    unfold bad
    rw [card_filter]
    refine Finset.sum_le_sum fun j _ => ?_
    split
    next h =>
      rw [← card_filter]
      exact card_pos.2 (by obtain ⟨b, hb, he⟩ := h; exact ⟨b, mem_filter.2 ⟨hb, he⟩⟩)
    next => exact Nat.zero_le _
  have he : finrank F2 extra ≤ bad.card := by
    exact (finrank_range_le_card (R := F2) (fun j : ↥bad => r j)).trans_eq
      (Fintype.card_coe bad)
  have hle : S.cutSpace (block f i) ≤ U ⊔ extra := by
    apply hfill
    · refine le_sup_of_le_left (le_inf ?_ inf_le_right)
      exact (inf_le_inf_left S.hat (supported_mono (by
        intro q hq
        exact mem_block.2 (congrArg c (mem_block.1 hq))))).trans (S.inf_supported_le_cutSpace _)
    · intro j hj
      by_cases h : ∃ b ∈ otherBlocks f G i j, c b = c i
      · exact Submodule.mem_sup_right (Submodule.subset_span ⟨⟨j, mem_filter.2 ⟨hj, h⟩⟩, rfl⟩)
      push Not at h
      exact Submodule.mem_sup_left ⟨⟨_, toSymp_mem_hat (hG.mem j),
        restrict_eq_of_no_collision c h⟩, restrict_mem_supported _ _⟩
  have h := (Submodule.finrank_mono hle).trans
    (Submodule.finrank_add_le_finrank_add_finrank U extra)
  have hv := finrank_eq_radical_add_two_mul_ebitNum (S.cutSpace (block f i))
  rw [hc.radical_cutSpace] at hv
  have ha := hc.cutEbits_add
  change S.cutEbits (block f i) + _ ≤ finrank F2 U + _
  unfold cutEbits at ha ⊢
  omega

private theorem sum_merged_lower (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (block f i : Set ι)) (J : β → Finset κ)
    (hfill : ∀ i, ∀ U : Submodule F2 (Symp ι F2), S.hat ⊓ supported (block f i : Set ι) ≤ U →
      (∀ j ∈ J i, Symp.restrict (block f i : Set ι) (G j).toSymp ∈ U) →
      S.cutSpace (block f i) ≤ U) {t : ℕ} (c : β → Fin t) :
    ∑ i, S.cutEbits (block f i) ≤
      (∑ a, S.cutEbits (block (c ∘ f) a)) + ∑ i, collisions J (otherBlocks f G) c i := by
  rw [← Finset.sum_fiberwise univ c (fun i => S.cutEbits (block f i)),
    ← Finset.sum_fiberwise univ c (collisions J (otherBlocks f G) c), ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun a _ => ?_
  let I := univ.filter (fun i => c i = a)
  let V := S.cutSpace (block (c ∘ f) a)
  have hcard : ∑ i ∈ I, (block f i).card = (block (c ∘ f) a).card := by
    rw [← Finset.card_biUnion (pairwiseDisjoint_block f I)]
    congr 1
    ext q
    simp [I, and_comm]
  have hi : ∑ i ∈ I, (S.cutEbits (block f i) + (block f i).card) ≤
      ∑ i ∈ I, (finrank F2 (V ⊓ supported (block f i : Set ι) : Submodule F2 (Symp ι F2)) +
        collisions J (otherBlocks f G) c i) := by
    refine Finset.sum_le_sum fun i h => ?_
    have hle := cutSpace_loss_le hG f J i (hc i) (hfill i) c
    rw [(mem_filter.1 h).2] at hle
    exact hle
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hcard] at hi
  have hdim := (sum_finrank_inf_supported_le I _ (pairwiseDisjoint_block f I) V).trans
    (S.finrank_cutSpace_le _)
  change ∑ i ∈ I, S.cutEbits (block f i) ≤
    S.cutEbits (block (c ∘ f) a) + ∑ i ∈ I, collisions J (otherBlocks f G) c i
  omega

/-- **Coarsening theorem.** Suppose every block is correctable, and each generator
touches at most `w+1` different blocks. The blocks can be merged to `t` colors with
at most a `2w/t` fractional loss in total forced entanglement. This is insensitive
to both the number of blocks and the number of generators. -/
theorem exists_coarsening_cutEbits (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (block f i : Set ι)) {w : ℕ}
    (hw : ∀ j, ((G j).support.image f).card ≤ w + 1) {t : ℕ} (ht : 0 < t) :
    ∃ c : β → Fin t, (t - 2 * w) * (∑ i, S.cutEbits (block f i)) ≤
      t * ∑ a, S.cutEbits (block (c ∘ f) a) := by
  choose J hcard hhit hfill using fun i => choose_restrictions hG f i (hc i)
  obtain ⟨c, hcol⟩ := exists_few_collisions ht J (otherBlocks f G) (by simp [otherBlocks])
  refine ⟨c, ?_⟩
  have hcount : ∑ i, ∑ j ∈ J i, (otherBlocks f G i j).card ≤
      2 * w * ∑ i, S.cutEbits (block f i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    have hle : ∑ j ∈ J i, (otherBlocks f G i j).card ≤ ∑ _j ∈ J i, w := by
      refine Finset.sum_le_sum fun j hj => ?_
      rw [otherBlocks, card_erase_of_mem (hhit i j hj)]
      have := hw j
      omega
    rw [Finset.sum_const, smul_eq_mul] at hle
    apply hle.trans
    exact (Nat.mul_le_mul_right w (hcard i)).trans_eq (by ring)
  have h := Nat.mul_le_mul_left t (sum_merged_lower hG f hc J hfill c)
  rw [Nat.mul_add] at h
  rw [Nat.sub_mul]
  omega

omit [Fintype β] in
/-- With `4w` colors, at least half the forced entanglement survives. A single
union of the original correctable blocks therefore forces at least `k / (8w)`
ebits. The check weight bound alone suffices, even without an LDPC degree bound. -/
theorem exists_block_cutEbits [Finite β] (hG : S.IsGeneratedBy G) (f : ι → β)
    (hc : ∀ i, S.IsCorrectable (block f i : Set ι)) {w : ℕ} (hw : 0 < w)
    (hwt : ∀ j, (G j).weight ≤ w + 1) :
    ∃ U : Finset β, S.numLogical ≤ 8 * w * S.cutEbits (U.biUnion (block f)) := by
  let := Fintype.ofFinite β
  have h₀ := S.numLogical_le_sum_block_cutEbits f hc
  obtain ⟨c, h⟩ := exists_coarsening_cutEbits hG f hc (w := w)
    (fun j => card_image_le.trans (hwt j)) (t := 4 * w) (by omega)
  rw [show 4 * w - 2 * w = 2 * w by omega,
    show ∀ n : ℕ, 4 * w * n = 2 * w * (2 * n) from fun n => by ring] at h
  have hs := h₀.trans (Nat.le_of_mul_le_mul_left h (by omega))
  have : NeZero (4 * w) := ⟨by omega⟩
  obtain ⟨a, _, ha⟩ := Finset.exists_max_image univ
    (fun a => S.cutEbits (block (c ∘ f) a)) univ_nonempty
  refine ⟨univ.filter (fun i => c i = a), ?_⟩
  have he : (univ.filter (fun i => c i = a)).biUnion (block f) = block (c ∘ f) a := by
    ext q
    simp [and_comm]
  rw [he]
  apply hs.trans
  have hsum := Finset.sum_le_card_nsmul _ _ _ ha
  rw [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  exact (Nat.mul_le_mul_left 2 hsum).trans_eq (by ring)

end StabCode
