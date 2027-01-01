/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckColumns

/-!
# Total support of a generating family

Every nonidentity single-qubit error costs two syndrome bits per
check touching its site, summed over the three Pauli labels. Counting
the lightest distinct syndrome columns gives a family of lower bounds.
In addition, the Gram constraint rules out a unit excess above each
bound, except at the boundary of the binary cube.

These estimates count qubit-check incidences, irrespective of a
particular measurement circuit. They extend to overcomplete lists
by taking a generating subfamily.
-/

open Finset Function F2.WeightFloor

namespace Symp.Checks

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {g : κ → Symp ι F2}

/-- The syndromes of errors on at most one site, including the identity. -/
def syndromes (g : κ → Symp ι F2) : Finset (κ → F2) :=
  insert 0 (univ.image (columns g))

theorem zero_mem_syndromes (g : κ → Symp ι F2) : 0 ∈ syndromes g := mem_insert_self _ _

theorem Separate.zero_notMem (h : Separate g) : 0 ∉ univ.image (columns g) := by
  intro hm
  obtain ⟨p, _, hp⟩ := mem_image.mp hm
  exact h.1 p hp

theorem Separate.card (h : Separate g) : #(syndromes g) = 3 * Fintype.card ι + 1 := by
  rw [syndromes, card_insert_of_notMem h.zero_notMem, card_image_of_injective _ h.2,
    card_univ, Fintype.card_prod, Fintype.card_fin, mul_comm]

theorem Separate.sum {A : Type*} [AddCommMonoid A] (h : Separate g)
    (f : (κ → F2) → A) (hf : f 0 = 0) :
    ∑ x ∈ syndromes g, f x = ∑ p, f (columns g p) := by
  rw [syndromes, sum_insert h.zero_notMem, hf, zero_add, sum_image h.2.injOn]

theorem Separate.gram (h : Separate g) (ho : ∀ j k, form (g j) (g k) = 0) :
    GramZero (syndromes g) := by
  intro j k
  rw [h.sum (fun x => x j * x k) (by simp), sum_columns_mul, ho]

/-- Summing the weights of all the single-error columns counts each
check incidence twice. -/
theorem sum_columns_weight (g : κ → Symp ι F2) :
    ∑ p, hammingNorm (columns g p) = 2 * ∑ j, weight (g j) := by
  simp only [hammingNorm, card_filter, weight_eq_sum, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  simp only [Fin.sum_univ_three, columns, triple, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, Pi.add_apply]
  rcases F2.eq_zero_or_eq_one (g j (.inl i)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (g j (.inr i)) with hz | hz <;>
    simp [hx, hz, F2.add_self]

theorem Separate.weight (h : Separate g) :
    ∑ x ∈ syndromes g, hammingNorm x = 2 * ∑ j, Symp.weight (g j) := by
  rw [h.sum _ (by simp), sum_columns_weight]

/-- **Total incidence bound.** At threshold `s` the right side
charges two per incidence plus the unused weight in light layers. -/
theorem Separate.incidence_lower (h : Separate g) (s : ℕ) :
    (3 * Fintype.card ι + 1) * s ≤ 2 * ∑ j, Symp.weight (g j) + saving (Fintype.card κ) s := by
  have hh := weight_lower (syndromes g) s
  rwa [h.card, h.weight] at hh

/-- **Parity refinement** of the incidence bound, valid for commuting
checks. A total only one above the floor is impossible. -/
theorem Separate.incidence_ne_succ (h : Separate g) (ho : ∀ j k, form (g j) (g k) = 0)
    {s : ℕ} (hs : s + 1 < Fintype.card κ) :
    2 * ∑ j, Symp.weight (g j) + saving (Fintype.card κ) s ≠ (3 * Fintype.card ι + 1) * s + 1 := by
  have hh := weight_ne_succ (h.gram ho) (zero_mem_syndromes g) hs
  rwa [h.card, h.weight] at hh

/-- Contribution of a single site to the commutator. -/
def Corners.cross (g : κ → Symp ι F2) (i : ι) (j k : κ) : F2 :=
  g j (.inl i) * g k (.inr i) + g k (.inl i) * g j (.inr i)

end Symp.Checks

namespace StabCode

open Symp.Checks

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι}

/-- Lifting a generating set in phase space back to elements of `S`
suffices for generation of the original stabilizer. -/
theorem isGeneratedBy_of_span (hm : ∀ i, M i ∈ S)
    (hs : Submodule.span F2 (Set.range fun i => (M i).toSymp) = S.hat) :
    S.IsGeneratedBy M := by
  have hsub : Subgroup.closure (Set.range M) ≤ S.toSubgroup :=
    (Subgroup.closure_le _).mpr (by rintro _ ⟨j, rfl⟩; exact hm j)
  let T := StabCode.ofChecks M (fun h => S.neg_one_notMem (hsub h))
  have hTS : T = S := by
    refine StabCode.eq_of_le_of_hat_le (S := T) hsub ?_
    rw [StabCode.hat_ofChecks, hs]
  exact hTS ▸ (show T.IsGeneratedBy M from rfl)

variable [Fintype κ]

/-- Redundant generators can be discarded without increasing any
remaining weight, or the total weight. -/
theorem IsGeneratedBy.exists_basis_embedding (hM : S.IsGeneratedBy M) :
    ∃ e : Fin S.rank ↪ κ, S.IsBasis (M ∘ e) ∧
      ∑ j, (M (e j)).weight ≤ ∑ j, (M j).weight := by
  classical
  let v := fun i => (M i).toSymp
  obtain ⟨τ, f, hf, hs, hlin⟩ := exists_linearIndependent' F2 v
  let := Fintype.ofInjective f hf
  have hcard : Fintype.card τ = S.rank := by
    rw [← finrank_span_eq_card hlin, hs, rank, hM.hat_eq]
  let e := (Fintype.equivFinOfCardEq hcard).symm
  let a : Fin S.rank ↪ κ := ⟨f ∘ e, hf.comp e.injective⟩
  refine ⟨a, ?_, ?_⟩
  · have hgen : S.IsGeneratedBy (M ∘ a) := by
      refine isGeneratedBy_of_span (fun _ => hM.mem _) ?_
      change Submodule.span F2 (Set.range ((v ∘ f) ∘ e)) = S.hat
      rw [e.surjective.range_comp, hs, hM.hat_eq]
    exact hgen.isBasis_of_card_eq (Fintype.card_fin _)
  · have hh := sum_le_univ_sum_of_nonneg (s := univ.image a) (fun j => Nat.zero_le (M j).weight)
    rwa [sum_image a.injective.injOn] at hh

omit [Fintype κ] in
/-- Recover the nonzero, distinct columns from a pure distance-three
stabilizer and any generating family. -/
theorem IsGeneratedBy.separate (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hp : ¬ S.IsDegenerateFor 1) : Separate (fun j => (M j).toSymp) := by
  rw [separate_iff, ← hM.hat_eq]
  intro v hv hw
  by_contra hn
  have hmem := distGE_iff_symp.mp hd v hv hw
  exact hp (isDegenerateFor_iff_exists_weightCount_pos.mpr
    ⟨Symp.weight v, Nat.pos_of_ne_zero (mt Symp.weight_eq_zero.mp hn),
      Nat.le_of_lt_succ hw, weightCount_pos_iff.mpr ⟨v, hmem, rfl⟩⟩)

/-- The incidence bound for any generating family, using only the
number of independent checks on the right. -/
theorem IsGeneratedBy.incidence_lower (hM : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hp : ¬ S.IsDegenerateFor 1) (s : ℕ) :
    (3 * Fintype.card ι + 1) * s ≤ 2 * ∑ j, (M j).weight + saving S.rank s := by
  obtain ⟨_, hb, hle⟩ := hM.exists_basis_embedding
  have hh := (hb.isGeneratedBy.separate hd hp).incidence_lower s
  rw [Fintype.card_fin] at hh
  exact hh.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ hle) _)

end StabCode
