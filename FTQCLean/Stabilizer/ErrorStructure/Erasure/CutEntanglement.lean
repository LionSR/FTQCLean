/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.TopologicalCodes.BPT.Correctable

/-!
# Entanglement forced by the stabilizer on a cut

The restrictions of commuting Pauli checks to a region need not commute. Count the
hyperbolic pairs of the restricted space using the existing entanglement-assisted
code invariant `Symp.ebitNum`. Each pair forces an ebit across the cut, whatever the
logical state. This is the local anticommutation count of Fattal et al.,
*Entanglement in the stabilizer formalism* (quant-ph/0406168, Theorem 1) extended
from stabilizer states to a whole codespace.

On a correctable region the count is exactly its size minus the number of independent
stabilizers supported there. Thus it sums to at least `k` over a correctable partition.
Compare the entropy argument of Baspin, Fawzi and Shayeghi (arXiv:2302.04317,
Lemma 22) and Chu (arXiv:2609.39705, Appendix D, Eq. (D34)). Here only dimensions
of binary spaces enter. In particular, no entropy inequalities are needed.
-/

open Module Symp Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- All restrictions of the stabilizer to `A`, with zeros off `A`. -/
def cutSpace (S : StabCode ι) (A : Finset ι) : Submodule F2 (Symp ι F2) :=
  S.hat.map (Symp.restrict (A : Set ι))

/-- The number of anticommuting pairs in a symplectic basis of the restricted checks. -/
noncomputable def cutEbits (S : StabCode ι) (A : Finset ι) : ℕ :=
  ebitNum (S.cutSpace A)

theorem cutSpace_le_supported (S : StabCode ι) (A : Finset ι) :
    S.cutSpace A ≤ supported (A : Set ι) := by
  rintro _ ⟨v, _, rfl⟩
  exact restrict_mem_supported _ v

theorem inf_supported_le_cutSpace (S : StabCode ι) (A : Finset ι) :
    S.hat ⊓ supported (A : Set ι) ≤ S.cutSpace A :=
  fun v hv => ⟨v, hv.1, restrict_eq_self_iff.2 hv.2⟩

theorem dual_cutSpace_inf_supported (S : StabCode ι) (A : Finset ι) :
    dual (S.cutSpace A) ⊓ supported (A : Set ι) =
      dual S.hat ⊓ supported (A : Set ι) := by
  ext v
  refine and_congr_left fun hv => ?_
  have heq : ∀ w, form (Symp.restrict (A : Set ι) w) v = form w v :=
    fun w => by rw [form_restrict_left, restrict_eq_self_iff.2 hv]
  constructor
  · intro h w hw
    rw [← heq]
    exact h _ ⟨w, hw, rfl⟩
  · rintro h _ ⟨w, hw, rfl⟩
    rw [heq]
    exact h _ hw

omit [Fintype ι] [DecidableEq ι] in
private theorem disjoint_supported_finset {A B : Finset ι} (h : Disjoint A B) :
    Disjoint (supported (A : Set ι) : Submodule F2 (Symp ι F2)) (supported (B : Set ι)) := by
  rw [disjoint_iff_inf_le]
  rintro v ⟨hA, hB⟩
  rw [Submodule.mem_bot]
  have hz (i : ι) : v (Sum.inl i) = 0 ∧ v (Sum.inr i) = 0 := by
    by_cases hi : i ∈ A
    · exact hB i (Finset.disjoint_left.1 h hi)
    · exact hA i hi
  funext i
  exact Sum.rec (fun j => (hz j).1) (fun j => (hz j).2) i

/-- The rank of the restricted checks and the dimension of the normalizer supported
on the region add to the dimension of its ambient Pauli space. -/
theorem finrank_cutSpace_add (S : StabCode ι) (A : Finset ι) :
    finrank F2 (S.cutSpace A) +
      finrank F2 (dual S.hat ⊓ supported (A : Set ι) : Submodule F2 (Symp ι F2)) =
        2 * A.card := by
  have hd := (disjoint_supported_finset (disjoint_compl_right (a := A))).mono_left
    (S.cutSpace_le_supported A)
  have h := finrank_dual_inf_supported (S.cutSpace A) A
  rw [hd.eq_bot, finrank_bot, dual_cutSpace_inf_supported] at h
  have hc := Finset.card_add_card_compl A
  omega

/-- The rank in excess of the number of sites counts forced ebits from below.
This direction works even when the region is too large to be correctable. -/
theorem finrank_cutSpace_le (S : StabCode ι) (A : Finset ι) :
    finrank F2 (S.cutSpace A) ≤ A.card + S.cutEbits A := by
  have hrad : radical (S.cutSpace A) ≤ dual S.hat ⊓ supported (A : Set ι) := by
    rw [← dual_cutSpace_inf_supported]
    exact le_inf (radical_le_dual _) ((radical_le _).trans (S.cutSpace_le_supported A))
  have h := Submodule.finrank_mono hrad
  have h₁ := S.finrank_cutSpace_add A
  have h₂ := finrank_eq_radical_add_two_mul_ebitNum (S.cutSpace A)
  unfold cutEbits
  omega

variable {S : StabCode ι} {A : Finset ι}

/-- On a correctable region all locally commuting restrictions are themselves stabilizers. -/
theorem IsCorrectable.radical_cutSpace (h : S.IsCorrectable (A : Set ι)) :
    radical (S.cutSpace A) = S.hat ⊓ supported (A : Set ι) := by
  have heq : dual (S.cutSpace A) ⊓ supported (A : Set ι) =
      S.hat ⊓ supported (A : Set ι) := by
    rw [dual_cutSpace_inf_supported]
    exact le_antisymm (le_inf h inf_le_right) (S.hat_inf_le_dual_inf_set _)
  refine le_antisymm ?_ (le_inf (S.inf_supported_le_cutSpace A) ?_)
  · rw [← heq]
    exact le_inf (radical_le_dual _) ((radical_le _).trans (S.cutSpace_le_supported A))
  · rw [← heq]
    exact inf_le_left

/-- A correctable region with `s` independent internal checks forces `|A| - s` ebits. -/
theorem IsCorrectable.cutEbits_add (h : S.IsCorrectable (A : Set ι)) :
    S.cutEbits A +
      finrank F2 (S.hat ⊓ supported (A : Set ι) : Submodule F2 (Symp ι F2)) = A.card := by
  have h₁ := S.finrank_cutSpace_add A
  have h₂ := finrank_eq_radical_add_two_mul_ebitNum (S.cutSpace A)
  rw [h.radical_cutSpace] at h₂
  rw [show dual S.hat ⊓ supported (A : Set ι) = S.hat ⊓ supported (A : Set ι) from
    le_antisymm (le_inf h inf_le_right) (S.hat_inf_le_dual_inf_set _)] at h₁
  unfold cutEbits
  omega

omit [Fintype ι] [DecidableEq ι] in
/-- Dimensions of the parts of a subspace supported on disjoint regions add without
overcounting. The ambient subspace need not be a stabilizer. -/
theorem sum_finrank_inf_supported_le [Finite ι] {β : Type*} (I : Finset β) (B : β → Finset ι)
    (hd : (I : Set β).PairwiseDisjoint B) (V : Submodule F2 (Symp ι F2)) :
    ∑ i ∈ I, finrank F2 (V ⊓ supported (B i : Set ι) : Submodule F2 (Symp ι F2)) ≤
      finrank F2 V := by
  classical
  let := Fintype.ofFinite ι
  suffices ∑ i ∈ I, finrank F2 (V ⊓ supported (B i : Set ι) : Submodule F2 (Symp ι F2)) ≤
      finrank F2 (V ⊓ supported (↑(I.biUnion B) : Set ι) : Submodule F2 (Symp ι F2)) from
    this.trans (Submodule.finrank_mono inf_le_left)
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    have hprev : (I : Set β).PairwiseDisjoint B :=
      fun _ hj _ hk => hd (mem_insert_of_mem hj) (mem_insert_of_mem hk)
    have hdis : Disjoint (B i) (I.biUnion B) := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      obtain ⟨j, hj, hxj⟩ := Finset.mem_biUnion.1 hx'
      exact Finset.disjoint_left.1 (hd (by simp) (by simp [hj]) (by
        rintro rfl
        exact hi hj)) hx hxj
    rw [Finset.sum_insert hi, Finset.biUnion_insert]
    refine (Nat.add_le_add_left (ih hprev) _).trans ?_
    rw [← Submodule.finrank_sup_add_finrank_inf_eq,
      ((disjoint_supported_finset hdis).mono inf_le_right inf_le_right).eq_bot, finrank_bot,
      add_zero]
    refine Submodule.finrank_mono (sup_le (inf_le_inf_left _ (supported_mono ?_))
      (inf_le_inf_left _ (supported_mono ?_))) <;> simp

/-- The sum of the forced ebits over a partition into correctable regions is at
least the number of encoded qubits. -/
theorem numLogical_le_sum_cutEbits (S : StabCode ι) {β : Type*} (I : Finset β)
    (B : β → Finset ι) (hd : (I : Set β).PairwiseDisjoint B)
    (hcov : I.biUnion B = univ) (hc : ∀ i ∈ I, S.IsCorrectable (B i : Set ι)) :
    S.numLogical ≤ ∑ i ∈ I, S.cutEbits (B i) := by
  have heq := Finset.sum_congr (s₁ := I) (s₂ := I) rfl
    (fun i hi => (hc i hi).cutEbits_add)
  rw [Finset.sum_add_distrib, ← Finset.card_biUnion hd, hcov, Finset.card_univ] at heq
  have h := sum_finrank_inf_supported_le I B hd S.hat
  have hr := S.rank_add_numLogical
  rw [rank] at hr
  omega

end StabCode
