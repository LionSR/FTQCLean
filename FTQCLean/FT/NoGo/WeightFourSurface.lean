/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NoGo.WeightFourCycles
import FTQCLean.Stabilizer.CSS

/-!
# Weight-4 CSS codes with every qubit in two `X` and two `Z` checks

`WeightFour.sq_le_of_css_twoX_twoZ` derives the hypotheses of `WeightFour.sq_le_of_graph` from the
`X` and `Z` checks of a CSS code in which every qubit lies in exactly two `X` checks and two `Z`
checks, all of weight at most `4` (the class `CSS*(4)` of Wang et al., arXiv:2601.15446), under four
explicit extra hypotheses listed in its docstring. The even overlaps of `X` and `Z` checks are
derived from the commutation of the generators (`WeightFour.two_dvd_card_inter`).
-/

open Finset

namespace WeightFour

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The indicator vector of a set of qubits. -/
def ind (A : Finset ι) : ι → F2 := fun i => if i ∈ A then 1 else 0

theorem support_ofX_ind (A : Finset ι) : (Pauli.ofX (ind A) : Pauli ι).support = A := by
  ext k
  rw [GenPauli.mem_support]
  by_cases hk : k ∈ A <;> simp [ind, hk]

theorem support_ofZ_ind (A : Finset ι) : (Pauli.ofZ (ind A) : Pauli ι).support = A := by
  ext k
  rw [GenPauli.mem_support]
  by_cases hk : k ∈ A <;> simp [ind, hk]

theorem ind_dotProduct_ind (A B : Finset ι) : ind A ⬝ᵥ ind B = ((A ∩ B).card : F2) := by
  have h (i : ι) : ind A i * ind B i = if i ∈ A ∩ B then 1 else 0 := by
    by_cases ha : i ∈ A <;> by_cases hb : i ∈ B <;> simp [ind, ha, hb]
  simp only [dotProduct, h]
  rw [sum_boole]
  congr 2
  ext i
  simp

theorem two_dvd_card_inter {S : StabCode ι} {G : Set (Pauli ι)}
    (hG : Subgroup.closure G = S.toSubgroup) {A B : Finset ι}
    (hA : (Pauli.ofX (ind A) : Pauli ι) ∈ G) (hB : (Pauli.ofZ (ind B) : Pauli ι) ∈ G) :
    2 ∣ (A ∩ B).card := by
  have h1 : (Pauli.ofX (ind A) : Pauli ι) ∈ S := by
    change _ ∈ S.toSubgroup
    rw [← hG]
    exact Subgroup.subset_closure hA
  have h2 : (Pauli.ofZ (ind B) : Pauli ι) ∈ S := by
    change _ ∈ S.toSubgroup
    rw [← hG]
    exact Subgroup.subset_closure hB
  have h := (CSSCode.commute_ofX_ofZ_iff (ind A) (ind B)).1 (S.commute h1 h2)
  rw [ind_dotProduct_ind] at h
  exact (ZMod.natCast_eq_zero_iff _ _).1 h

/-- **Weight-4 CSS codes in which every qubit lies in two `X` and two `Z` checks have `d = O(√n)`.**
Let
the `X` checks (supports `Xs`) and `Z` checks (supports `Zs`) have weight at most `4`, every qubit
lie in exactly two `X` checks and exactly two `Z` checks, and the code encode a qubit with distance
at least `d`. Assume in addition:

* `honce`: a `Z` check meets an `X` check in at most two qubits (each face passes a vertex once);
* `hpinch`: at an `X` check of weight at least `3`, the two `Z` checks through a qubit meet it in
  different pairs (the vertex is not pinched);
* `hsplit`: a `Z` check that contains two qubits lying in the same two `X` checks contains no other
  qubit (no `Z` check is two disjoint `2`-cycles);
* `hconn`: the `X` checks are connected through shared qubits.

Then `d² ≤ 128 n + 384`.

This is the class of Wang et al. (arXiv:2601.15446, `CSS*(4)`: every qubit in exactly two `X` and
two `Z` checks, weights at most `4`), with the four additional hypotheses above; Wang et al. prove
`k d² = O(n)` for their class by showing the codes are surface codes. The proof here is
`WeightFour.sq_le_of_graph`: the `X` checks are the vertices of a multigraph whose edges are the
qubits, the `Z` checks are closed walks of length at most `4` (`onShortWalk_of_evenAt`), and the two
`Z` checks through a qubit link it to two different qubits at each end (`linked_of_evenAt`). The
even overlaps of `X` and `Z` checks are derived from the commutation of the generators. The constant
is not optimized, and the bound is on `d` only (with `k ≥ 1`), not on `k d²`. -/
theorem sq_le_of_css_twoX_twoZ {S : StabCode ι} (Xs Zs : Finset (Finset ι))
    (hG : Subgroup.closure ((Xs.image fun A => (Pauli.ofX (ind A) : Pauli ι) : Set (Pauli ι)) ∪
      (Zs.image fun B => (Pauli.ofZ (ind B) : Pauli ι) : Set (Pauli ι))) = S.toSubgroup)
    {d : ℕ} (hd : S.DistGE d) (hk : 0 < S.numLogical)
    (hXw : ∀ A ∈ Xs, A.card ≤ 4) (hZw : ∀ B ∈ Zs, B.card ≤ 4)
    (hX2 : ∀ e, (Xs.filter (e ∈ ·)).card = 2) (hZ2 : ∀ e, (Zs.filter (e ∈ ·)).card = 2)
    (honce : ∀ A ∈ Xs, ∀ B ∈ Zs, (A ∩ B).card ≤ 2)
    (hpinch : ∀ A ∈ Xs, 3 ≤ A.card → ∀ e ∈ A, ∀ B₁ ∈ Zs, ∀ B₂ ∈ Zs, B₁ ≠ B₂ → e ∈ B₁ →
      e ∈ B₂ → A ∩ B₁ ≠ A ∩ B₂)
    (hsplit : ∀ B ∈ Zs, ∀ a ∈ B, ∀ b ∈ B, a ≠ b → (∀ A ∈ Xs, a ∈ A ↔ b ∈ A) →
      ∀ g ∈ B, g = a ∨ g = b)
    (hconn :
      (SimpleGraph.fromRel fun A B : {A // A ∈ Xs} => (A.val ∩ B.val).Nonempty).Connected) :
    (d : ℝ) ^ 2 ≤ 128 * Fintype.card ι + 384 := by
  -- the two ends of every qubit
  have hex : ∀ e, ∃ p : {A // A ∈ Xs} × {A // A ∈ Xs}, p.1 ≠ p.2 ∧
      ∀ A : {A // A ∈ Xs}, e ∈ A.val ↔ (A = p.1 ∨ A = p.2) := by
    intro e
    obtain ⟨x, y, hxy, hxy'⟩ := card_eq_two.1 (hX2 e)
    have hmem : ∀ z, z ∈ Xs.filter (e ∈ ·) ↔ z = x ∨ z = y := by
      intro z
      rw [hxy']
      simp
    have hx : x ∈ Xs.filter (e ∈ ·) := (hmem x).2 (Or.inl rfl)
    have hy : y ∈ Xs.filter (e ∈ ·) := (hmem y).2 (Or.inr rfl)
    refine ⟨(⟨x, (mem_filter.1 hx).1⟩, ⟨y, (mem_filter.1 hy).1⟩), fun h => hxy ?_, fun A => ?_⟩
    · exact congrArg Subtype.val h
    · have : e ∈ A.val ↔ A.val ∈ Xs.filter (e ∈ ·) := by simp [A.property]
      rw [this, hmem, Subtype.ext_iff, Subtype.ext_iff]
  choose p hp hpi using hex
  set s : ι → {A // A ∈ Xs} := fun e => (p e).1
  set t : ι → {A // A ∈ Xs} := fun e => (p e).2
  have hst : ∀ e, s e ≠ t e := hp
  have hstar (v : {A // A ∈ Xs}) : star s t v = v.val := by
    ext e
    simp only [star, mem_filter, mem_univ, true_and]
    rw [hpi e v, eq_comm, @eq_comm _ (t e)]
  have hdeg (v : {A // A ∈ Xs}) : (star s t v).card ≤ 4 := by rw [hstar]; exact hXw v.val v.property
  set G : Set (Pauli ι) := (Xs.image fun A => (Pauli.ofX (ind A) : Pauli ι) : Set (Pauli ι)) ∪
    (Zs.image fun B => (Pauli.ofZ (ind B) : Pauli ι) : Set (Pauli ι))
  have hXG {A : Finset ι} (hA : A ∈ Xs) : (Pauli.ofX (ind A) : Pauli ι) ∈ G :=
    Or.inl (mem_coe.2 (mem_image_of_mem _ hA))
  have hZG {B : Finset ι} (hB : B ∈ Zs) : (Pauli.ofZ (ind B) : Pauli ι) ∈ G :=
    Or.inr (mem_coe.2 (mem_image_of_mem _ hB))
  have heven {B : Finset ι} (hB : B ∈ Zs) : EvenAt s t B := by
    intro v
    rw [hstar, inter_comm]
    have h1 := honce v.val v.property B hB
    have h2 := two_dvd_card_inter hG (hXG v.property) (hZG hB)
    omega
  have hsplit' {B : Finset ι} (hB : B ∈ Zs) : ∀ a ∈ B, ∀ b ∈ B, a ≠ b →
      Joins s t a (s b) (t b) → ∀ g ∈ B, g = a ∨ g = b := by
    intro a ha b hb hab hj
    refine hsplit B hB a ha b hb hab fun A hA => ?_
    rw [hpi a ⟨A, hA⟩, hpi b ⟨A, hA⟩]
    rcases hj with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [show (p a).1 = s a from rfl, show (p a).2 = t a from rfl, h1, h2]
    · rw [show (p a).1 = s a from rfl, show (p a).2 = t a from rfl, h1, h2, or_comm]
  have hgr :
      graph s t = SimpleGraph.fromRel fun A B : {A // A ∈ Xs} => (A.val ∩ B.val).Nonempty := by
    ext x y
    simp only [graph, SimpleGraph.fromRel_adj]
    refine and_congr_right fun hxy => ⟨?_, ?_⟩
    · rintro (⟨e, h1, h2⟩ | ⟨e, h1, h2⟩)
      · left
        exact ⟨e, mem_inter.2 ⟨(hpi e x).2 (Or.inl h1.symm), (hpi e y).2 (Or.inr h2.symm)⟩⟩
      · left
        exact ⟨e, mem_inter.2 ⟨(hpi e x).2 (Or.inr h2.symm), (hpi e y).2 (Or.inl h1.symm)⟩⟩
    · intro h
      obtain ⟨e, he⟩ : (x.val ∩ y.val).Nonempty := by
        rcases h with h | h
        · exact h
        · rwa [inter_comm] at h
      have hx := (hpi e x).1 (mem_inter.1 he).1
      have hy := (hpi e y).1 (mem_inter.1 he).2
      rcases hx with hx | hx <;> rcases hy with hy | hy
      · exact absurd (hx.trans hy.symm) hxy
      · exact Or.inl ⟨e, hx.symm, hy.symm⟩
      · exact Or.inr ⟨e, hy.symm, hx.symm⟩
      · exact absurd (hx.trans hy.symm) hxy
  have hconn' : (graph s t).Connected := hgr ▸ hconn
  obtain ⟨v0⟩ := hconn.nonempty
  have hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b := by
    intro v hv e he
    obtain ⟨B₁, B₂, h12, h12'⟩ := card_eq_two.1 (hZ2 e)
    have hB₁ : B₁ ∈ Zs.filter (e ∈ ·) := by rw [h12']; simp
    have hB₂ : B₂ ∈ Zs.filter (e ∈ ·) := by rw [h12']; simp
    obtain ⟨hB₁Z, heB₁⟩ := mem_filter.1 hB₁
    obtain ⟨hB₂Z, heB₂⟩ := mem_filter.1 hB₂
    have he₁ : e ∈ B₁ ∩ star s t v := mem_inter.2 ⟨heB₁, he⟩
    have he₂ : e ∈ B₂ ∩ star s t v := mem_inter.2 ⟨heB₂, he⟩
    obtain ⟨f₁, hf₁, hf₁e⟩ := exists_other_of_evenAt (heven hB₁Z) he₁
    obtain ⟨f₂, hf₂, hf₂e⟩ := exists_other_of_evenAt (heven hB₂Z) he₂
    refine ⟨f₁, f₂, fun h => ?_, linked_of_evenAt hst (hZw B₁ hB₁Z) (heven hB₁Z) he₁ hf₁
      (Ne.symm hf₁e), linked_of_evenAt hst (hZw B₂ hB₂Z) (heven hB₂Z) he₂ hf₂ (Ne.symm hf₂e)⟩
    subst h
    rw [hstar] at hv he
    have hpair (B : Finset ι) (hBZ : B ∈ Zs) (heB : e ∈ B) (hfB : f₁ ∈ B) :
        v.val ∩ B = {e, f₁} := by
      symm
      refine eq_of_subset_of_card_le (fun x hx => ?_) ?_
      · simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_inter.2 ⟨he, heB⟩
        · exact mem_inter.2 ⟨(hstar v ▸ (mem_inter.1 hf₁).2), hfB⟩
      · rw [card_pair (Ne.symm hf₁e)]
        exact honce v.val v.property B hBZ
    exact hpinch v.val v.property hv e he B₁ hB₁Z B₂ hB₂Z h12 heB₁ heB₂
      ((hpair B₁ hB₁Z heB₁ (mem_inter.1 hf₁).1).trans
        (hpair B₂ hB₂Z heB₂ (mem_inter.1 hf₂).1).symm)
  have hgen : ∀ g ∈ G, (∃ v, g.support ⊆ star s t v) ∨ OnShortWalk s t g.support := by
    rintro g (hg | hg)
    · obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 hg)
      exact Or.inl ⟨⟨A, hA⟩, by rw [support_ofX_ind, hstar]⟩
    · obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hg)
      rw [support_ofZ_ind]
      exact Or.inr (onShortWalk_of_evenAt hst (hZw B hB) (heven hB) (hsplit' hB) v0)
  exact sq_le_of_graph hG hd hk s t hst hconn' hdeg hlink hgen

end WeightFour
