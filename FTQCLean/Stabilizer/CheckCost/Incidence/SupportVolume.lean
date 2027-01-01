/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Bounds.HashingBound
import FTQCLean.ForMathlib.Coding.Hamming

/-!
# Counting labeled errors on a selected family of supports

The local incidence of a site is the number of allowed nonidentity
Pauli strings touching it. Dropping several sites costs at most
the sum of their incidences, without a regularity assumption.
-/

open Finset

namespace StabCode

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- There are three choices of Pauli class per nonidentity site. -/
theorem card_support_eq (I : Finset ι) :
    #{v : Symp ι F2 | v.support = I} = 3 ^ I.card := by
  classical
  let e := Equiv.subtypeEquiv (sympEquivPi (ι := ι)) (p := fun v => v.support = I)
    (q := fun y => univ.filter (fun i => (0 : ι → F2 × F2) i ≠ y i) = I) (by
      intro v
      suffices v.support = univ.filter (fun i => (0 : ι → F2 × F2) i ≠ sympEquivPi v i) by
        rw [this]
      ext i
      simp [Symp.mem_support,Prod.ext_iff,ne_comm]
      tauto)
  rw [← Fintype.card_subtype,Fintype.card_congr e,Fintype.card_subtype,card_filter_ne_eq
    (0 : ι → F2 × F2),Fintype.card_prod,ZMod.card]

end StabCode

namespace Symp

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {G H : Finset (Finset ι)} {d t : ℕ}

/-- Size of the set of all labeled Pauli strings on these supports. -/
def labelCount (G : Finset (Finset ι)) := ∑ A ∈ G, 3 ^ #A

theorem labelCount_eq (G : Finset (Finset ι)) :
    labelCount G = #{v : Symp ι F2 | v.support ∈ G} := by
  rw [card_eq_sum_card_fiberwise (s := univ.filter fun v : Symp ι F2 => v.support ∈ G)
    (f := support) (t := G) (fun _ h => (mem_filter.mp h).2)]
  refine sum_congr rfl fun A ha => ?_
  rw [← StabCode.card_support_eq, filter_filter]
  congr 1
  ext v
  simp only [mem_filter, mem_univ, true_and]
  exact ⟨fun h => ⟨h.symm ▸ ha, h⟩, And.right⟩

omit [Fintype ι] [DecidableEq ι] in
theorem labelCount_mono (h : G ⊆ H) : labelCount G ≤ labelCount H :=
  sum_le_sum_of_subset h

omit [Fintype ι] [DecidableEq ι] in
theorem labelCount_uniform (ht : ∀ A ∈ G, #A = t) :
    labelCount G = #G * 3 ^ t := by
  unfold labelCount
  rw [sum_congr rfl (fun A h => congrArg (fun i : ℕ => 3 ^ i) (ht A h)), sum_const, smul_eq_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem labelCount_le (ht : ∀ A ∈ G, #A ≤ t) :
    labelCount G ≤ #G * 3 ^ t := by
  rw [← smul_eq_mul, ← sum_const]
  exact sum_le_sum fun A ha => Nat.pow_le_pow_right (by decide) (ht A ha)

omit [Fintype ι] in
theorem labelCount_union (h : Disjoint G H) :
    labelCount (G ∪ H) = labelCount G + labelCount H := sum_union h

/-- At most `d` labeled strings touch each site. -/
def IncidenceLE (G : Finset (Finset ι)) (d : ℕ) : Prop :=
  ∀ i, labelCount (G.filter (i ∈ ·)) ≤ d

omit [Fintype ι] in
theorem IncidenceLE.mono (h : IncidenceLE G d) (hs : H ⊆ G) : IncidenceLE H d :=
  fun i => (labelCount_mono (filter_subset_filter _ hs)).trans (h i)

omit [Fintype ι] in
theorem IncidenceLE.remove (h : IncidenceLE G d) (R : Finset ι) :
    labelCount G ≤ labelCount (G.filter (Disjoint · R)) + #R * d := by
  classical
  induction R using Finset.induction_on with
  | empty => simp
  | @insert i R hi ih =>
    let H := G.filter (Disjoint · R)
    have he : H = G.filter (Disjoint · (insert i R)) ∪ H.filter (i ∈ ·) := by
      ext A
      simp only [H, mem_filter, mem_union, disjoint_insert_right]
      tauto
    have hd : Disjoint (G.filter (Disjoint · (insert i R))) (H.filter (i ∈ ·)) := by
      apply disjoint_left.mpr
      intro A ha hb
      exact (disjoint_insert_right.mp (mem_filter.mp ha).2).1 (mem_filter.mp hb).2
    have hv := h.mono (show H ⊆ G from filter_subset _ _) i
    change labelCount G ≤ labelCount H + _ at ih
    rw [he, labelCount_union hd] at ih
    rw [card_insert_of_notMem hi, add_mul, one_mul]
    omega

end Symp
