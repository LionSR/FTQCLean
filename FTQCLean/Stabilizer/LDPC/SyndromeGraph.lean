/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.SparseColumns
import FTQCLean.Stabilizer.LDPC.ColumnCount

/-!
# From a quantum distance bound to a sparse classical check matrix

The selected local errors are independent even after quotienting by stabilizers of
vanishing syndrome. Their syndrome matrix therefore has no short kernel vector when
the quantum code has no short logical operator on the allowed set. Apply the
sparse-column bound and both incidence counts.
-/

open Finset Module Submodule

namespace CheckWeight

variable {ι κ E : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]

section Local

variable (site : E → ι) (axis : E → Letter)

private theorem support_sum (A : Finset E) :
    Symp.support (∑ e ∈ A, atSite (site e) (axis e)) ⊆ A.image site := by
  intro i hi
  by_contra hn
  refine (letter_ne_iff _ _).2 hi ?_
  rw [map_sum]
  exact sum_eq_zero fun e he => letter_atSite_of_ne
    (fun h => hn (mem_image.2 ⟨e, he, h.symm⟩)) _

omit [Fintype ι] in
/-- A nonempty sum of distinct local directions cannot vanish if we use at most two
nonzero directions per qubit. -/
private theorem independent_sum {A : Finset E}
    (hn : ∀ e, axis e ≠ 0)
    (hi : ∀ e f, site e = site f → axis e = axis f → e = f)
    (hc : ∀ i, (A.filter fun e => site e = i).card ≤ 2)
    (hz : ∑ e ∈ A, atSite (site e) (axis e) = 0) : A = ∅ := by
  classical
  by_contra! h
  obtain ⟨e, he⟩ := h
  let B := A.filter fun f => site f = site e
  have hB : B.Nonempty := ⟨e, mem_filter.2 ⟨he, rfl⟩⟩
  have hsum : ∑ f ∈ B, axis f = 0 := by
    have h₁ := congrArg (letter (site e)) hz
    rw [map_zero, map_sum] at h₁
    unfold B
    rw [← h₁, sum_filter]
    refine sum_congr rfl fun f _ => ?_
    by_cases hfe : site f = site e
    · rw [ite_eq_left hfe, hfe, letter_atSite]
    · rw [ite_eq_right hfe, letter_atSite_of_ne (Ne.symm hfe)]
  have hcard : B.card = 1 ∨ B.card = 2 := by
    have h₁ := card_pos.2 hB
    have h₂ : B.card ≤ 2 := hc _
    omega
  rcases hcard with h₁ | h₂
  · obtain ⟨f, hf⟩ := card_eq_one.1 h₁
    rw [hf, sum_singleton] at hsum
    exact hn f hsum
  · obtain ⟨f, g, hfg, hb⟩ := card_eq_two.1 h₂
    have hf : f ∈ B := by simp [hb]
    have hg : g ∈ B := by simp [hb]
    rw [hb, sum_insert (by simp [hfg]), sum_singleton] at hsum
    have heq : ∀ a b : Letter, a + b = 0 → a = b := by decide
    exact hfg (hi f g ((mem_filter.1 hf).2.trans (mem_filter.1 hg).2.symm) (heq _ _ hsum))

end Local

variable {g : κ → Symp ι F2} {G : Finset ι}

/-- Any nontrivial logical error supported on `G` has weight strictly larger than `l`. -/
def Protected (g : κ → Symp ι F2) (G : Finset ι) (l : ℕ) : Prop :=
  ∀ v, Symp.support v ⊆ G → Symp.weight v ≤ l → syndrome g v = 0 →
    v ∈ span F2 (Set.range g)

namespace Pivots

variable (P : Pivots g G)

private theorem sum_allows (site : E → ι) (axis : E → Letter)
    (hv : ∀ e, site e ∈ G ∧ axis e ∈ P.short (site e)) (A : Finset E) :
    P.Allows (∑ e ∈ A, atSite (site e) (axis e)) := by
  classical
  induction A using Finset.induction with
  | empty => simp [Allows]
  | @insert e A he ih =>
    rw [sum_insert he]
    refine Allows.add ⟨?_, ?_⟩ ih
    · intro i hi
      by_cases h : i = site e
      · exact h.symm ▸ (hv e).1
      · exact ((letter_ne_iff _ _).2 hi (letter_atSite_of_ne h _)).elim
    · intro i hi
      by_cases h : i = site e
      · subst i
        exact Or.inr ((letter_atSite _ _).trans ((P.mem_short.1 (hv e).2).2.2 hi))
      · exact Or.inl (letter_atSite_of_ne h _)

private theorem bound_family {E : Type*} [Fintype E] (site : E → ι) (axis : E → Letter)
    (hv : ∀ e, site e ∈ G ∧ axis e ∈ P.short (site e))
    (hinj : ∀ e f, site e = site f → axis e = axis f → e = f)
    (hc : ∀ A : Finset E, ∀ i, (A.filter fun e => site e = i).card ≤ 2)
    {q m : ℕ} (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m)
    (hG : ∀ i ∈ G, Full g i) (hd : Protected g G (2 * m + 1)) :
    q * Fintype.card E ≤ (q + 1) * (Fintype.card κ + 1) := by
  classical
  let f (e : E) := atSite (site e) (axis e)
  let H := (syndrome g).comp (Fintype.linearCombination F2 f)
  refine SparseColumns.card_le H ?_ ?_ hm
  · intro e
    have hs : H (Pi.single e 1) = column g (site e) (axis e) := by
      simp [H, Fintype.linearCombination_apply, Pi.single_apply, ite_smul, column, f]
    rw [hs]
    exact (P.mem_short.1 (hv e).2).2.1
  · intro x hx hz
    let A := univ.filter fun e => x e ≠ 0
    let v := ∑ e ∈ A, f e
    have he : Fintype.linearCombination F2 f x = v := by
      unfold v A
      rw [Fintype.linearCombination_apply, sum_filter]
      refine sum_congr rfl fun e _ => ?_
      by_cases h : x e = 0
      · simp [h]
      · simp [F2.eq_one_of_ne_zero h]
    change syndrome g (Fintype.linearCombination F2 f x) = 0 at hz
    rw [he] at hz
    have hw : Symp.weight v ≤ 2 * m + 1 :=
      (card_le_card (support_sum site axis A)).trans (card_image_le.trans hx)
    have ha := P.sum_allows site axis hv A
    have hzero := P.eq_zero_of_mem_checks hG ha (hd v ha.1 hw hz) hz
    have hA := independent_sum site axis (fun e => (P.mem_short.1 (hv e).2).1) hinj (hc A) hzero
    exact hammingNorm_eq_zero.1 (card_eq_zero.2 hA)

theorem count_bound {q m : ℕ} (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m)
    (hG : ∀ i ∈ G, Full g i) (hd : Protected g G (2 * m + 1)) :
    q * (∑ i ∈ G, P.count i) ≤ (q + 1) * (Fintype.card κ + 1) := by
  classical
  choose L hL hcard using fun i => exists_subset_card_eq
    (show P.count i ≤ (P.short i).card from min_le_right _ _)
  let A := G.sigma (fun i => L i)
  have ha : Fintype.card A = ∑ i ∈ G, P.count i := by
    rw [Fintype.card_coe]
    simp only [A, card_sigma, hcard]
  rw [← ha]
  let site (e : A) := e.val.fst
  let axis (e : A) := e.val.snd
  have hinj (e f : A) (hs : site e = site f) (he : axis e = axis f) : e = f :=
    Subtype.ext (Sigma.ext hs (heq_of_eq he))
  refine P.bound_family site axis (fun e => ?_) hinj ?_ hm hG hd
  · obtain ⟨hi, h⟩ := mem_sigma.1 e.property
    exact ⟨hi, hL _ h⟩
  intro B i
  refine (card_le_card_of_injOn axis (t := L i) ?_ ?_).trans ?_
  · intro e he
    obtain ⟨_, hi⟩ := mem_filter.1 he
    subst i
    exact (mem_sigma.1 e.property).2
  · intro e he f hf hef
    exact hinj e f ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) hef
  · rw [hcard]
    exact min_le_left _ _

end Pivots

/-- Finite rate inequality before removing degree-two sites. The code need only
exclude short logicals on the designated set of full local projections. -/
theorem protected_card_le {q m w : ℕ} (hm : q ^ m * (Fintype.card κ + 1) < (q + 1) ^ m)
    (hw : ∀ j, Symp.weight (g j) ≤ w) (hG : ∀ i ∈ G, Full g i)
    (hd : Protected g G (2 * m + 1)) :
    q * ((5 * w + 2) * G.card) ≤ q * ((w ^ 2 + w + 1) * Fintype.card κ) +
      (w + 1) * ((q + 1) * (Fintype.card κ + 1)) +
      q * w * (G.filter fun i => degree g i = 2).card := by
  obtain ⟨P⟩ := exists_pivots g G
  linarith only [Nat.mul_le_mul_left q (P.incidence_bound hw hG),
    Nat.mul_le_mul_left (w + 1) (P.count_bound hm hG hd)]

end CheckWeight
