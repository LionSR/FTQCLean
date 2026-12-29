/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.LDPC.Directions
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

variable {g : κ → Symp ι F2} {G : Finset ι}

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
  refine local_card_le site axis (fun e => (P.mem_short.1 (hv e).2).1) hinj hc
    (fun e => (P.mem_short.1 (hv e).2).2.1) ?_ hm
  intro A hw hz
  have ha := P.sum_allows site axis hv A
  exact P.eq_zero_of_mem_checks hG ha (hd _ ha.1 hw hz) hz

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
