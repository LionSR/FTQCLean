/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.LDPC.PermutationExpansion

/-!
# Parallel cat verification with Bell pairs and permutation matchings

Make a Bell pair at each site, with a reference and an output arm. In matching `j`, compare
reference `i` to output `p j i` by two CNOTs into a flag. For the last comparison the
reference itself serves as flag. Measure all flags in Z. The output arms are the cat.
The comparison record is random and can be kept for decoding together with the data syndrome.

This file treats the bit flips that can spread through a transversal coupling. A history
is a computational path. A faulty CNOT can change its control and spoil its flag at the
same time. We prove a distance statement *between* histories with the same record, charging
the union of their faulty locations only once. In particular no zero-flag postselection is
needed for that statement. Compare Gottesman, §12.1.3, and Khesin et al., arXiv:2603.05391,
§§3–5, on verification and the cut criterion.

The main point is that an output arm that changes on a faulty comparison still sees
both bits on the two sides of that gate. When the output does not change, the fault can
instead be charged to the reference. Charging a single fault for both would lose distance.
-/

open Finset Equiv PermutationExpansion

namespace PermutationCat

variable {V : Type*} {r : ℕ}

/-- A reference site includes the Bell preparation and *all* reference-side faults
there, which may spoil every incident flag. Each CNOT from an output arm has its own
location, indexed by its matching number and its reference partner. -/
abbrev Loc (V : Type*) (r : ℕ) := V ⊕ (Fin r × V)

theorem card_loc [Fintype V] :
    Fintype.card (Loc V r) = (r + 1) * Fintype.card V := by
  simp only [Loc, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- Values on either side of every parity comparison. The last output value is
the control of the subsequent transversal gate to data. -/
abbrev Path (V : Type*) (r : ℕ) := Fin (r + 1) → V → F2

/-- Bit at the data coupling. -/
def out (P : Path V r) := P (Fin.last r)

variable [DecidableEq V] {p : Fin r → Perm V} {P Q : Path V r}
  {z : Fin r → V → F2} {F G : Finset (Loc V r)}

/-- The constraints on computational paths. Faults on a reference, its gates,
or its flags can make *all* comparisons of that reference arbitrary. A faulty output
CNOT can change the output arm and spoil its flag in the same occurrence. -/
structure Consistent (p : Fin r → Perm V) (z : Fin r → V → F2)
    (F : Finset (Loc V r)) (P : Path V r) : Prop where
  /-- A healthy output CNOT leaves the output unchanged. -/
  tip : ∀ j i, .inr (j, i) ∉ F → P j.castSucc (p j i) = P j.succ (p j i)
  /-- A clean reference retains its Bell partner's initial bit. -/
  flag : ∀ j i, .inl i ∉ F → .inr (j, i) ∉ F →
    P 0 i + P j.castSucc (p j i) = z j i

/-- The two histories need only agree on the observed comparison record. -/
theorem Consistent.difference (h : Consistent p z F P) (h' : Consistent p z G Q) :
    Consistent p 0 (F ∪ G) (P + Q) where
  tip j i hi := by
    have hi' := not_or.mp (mt mem_union.mpr hi)
    simp only [Pi.add_apply, h.tip j i hi'.1, h'.tip j i hi'.2]
  flag j i ha hb := by
    have ha' := not_or.mp (mt mem_union.mpr ha)
    have hb' := not_or.mp (mt mem_union.mpr hb)
    simp only [Pi.add_apply, Pi.zero_apply]
    rw [add_add_add_comm, h.flag j i ha'.1 hb'.1, h'.flag j i ha'.2 hb'.2, F2.add_self]

private def change (x y : F2) : ℕ := if x = y then 0 else 1

@[simp] private theorem change_self (x : F2) : change x x = 0 := by simp [change]

private theorem change_tri (x y z : F2) : change x z ≤ change x y + change y z := by
  unfold change
  split_ifs <;> grind

private theorem travel (f : Fin (r + 1) → F2) (i : Fin (r + 1)) :
    change (f 0) (f i) + change (f i) (f (Fin.last r)) ≤
      ∑ j : Fin r, change (f j.castSucc) (f j.succ) := by
  induction r with
  | zero => simp [Fin.eq_zero i, change]
  | succ r ih =>
    rw [Fin.sum_univ_succ, Fin.castSucc_zero]
    cases i using Fin.cases with
    | zero =>
      have h := ih (fun j => f j.succ) 0
      simp only [change_self, zero_add, Fin.succ_last] at h
      have ht := change_tri (f 0) (f (Fin.succ 0)) (f (Fin.last (r + 1)))
      simp only [Fin.castSucc_succ, show change (f 0) (f 0) = 0 by simp [change], zero_add]
      exact ht.trans (Nat.add_le_add_left h _)
    | succ i =>
      have h := ih (fun j => f j.succ) i
      simp only [Fin.succ_last, Nat.succ_eq_add_one] at h
      simp only [Fin.castSucc_succ]
      have ht := change_tri (f 0) (f (Fin.succ 0)) (f i.succ)
      omega

private def expense (P : Path V r) (i : V) : ℕ :=
  ∑ j : Fin r, change (P j.castSucc i) (P j.succ i)

variable [Fintype V]

/-- A fault on an output CNOT is charged to its reference only if the output did
not change. All changes are charged to the output. -/
private def discard (p : Fin r → Perm V) (P : Path V r)
    (F : Finset (Loc V r)) (j : Fin r) : Finset V :=
  univ.filter fun i => .inr (j, i) ∈ F ∧ P j.castSucc (p j i) = P j.succ (p j i)

private def broken (p : Fin r → Perm V) (P : Path V r) (F : Finset (Loc V r)) :=
  (univ.filter fun i => .inl i ∈ F) ∪ univ.biUnion (discard p P F)

private theorem budget (h : Consistent p 0 F P) :
    #(broken p P F) + ∑ i, expense P i ≤ #F := by
  have hj (j : Fin r) :
      #(discard p P F j) + ∑ i, change (P j.castSucc i) (P j.succ i) ≤
      ∑ i, if (.inr (j, i) : Loc V r) ∈ F then 1 else 0 := by
    rw [← Equiv.sum_comp (p j) (fun i => change (P j.castSucc i) (P j.succ i)),
      discard, card_filter, ← sum_add_distrib]
    refine sum_le_sum fun i _ => ?_
    have ht := h.tip j i
    unfold change
    split_ifs <;> grind
  have hh := sum_le_sum (s := univ) fun j _ => hj j
  rw [sum_add_distrib] at hh
  have hf : #F = ∑ x : Loc V r, if x ∈ F then 1 else 0 := by simp
  rw [hf, Fintype.sum_sum_type, Fintype.sum_prod_type]
  unfold expense broken
  rw [sum_comm]
  exact (Nat.add_le_add_right (card_union_le _ _) _).trans (by
    rw [add_assoc, card_filter]
    exact Nat.add_le_add_left ((Nat.add_le_add_right card_biUnion_le _).trans hh) _)

private theorem visited (h : Consistent p 0 F P) {i : V} (hi : i ∉ broken p P F)
    (j : Fin r) : ∃ k, P k (p j i) = P 0 i := by
  by_cases ht : P j.castSucc (p j i) = P j.succ (p j i)
  · have hz := h.flag j i (fun he => hi (mem_union_left _
      (mem_filter.mpr ⟨mem_univ _, he⟩))) (fun he => hi (mem_union_right _
        (mem_biUnion.mpr ⟨j, mem_univ _, mem_filter.mpr ⟨mem_univ _, he, ht⟩⟩)))
    simp only [Pi.zero_apply, add_eq_zero_iff_eq_neg, F2.neg_eq] at hz
    exact ⟨j.castSucc, hz.symm⟩
  · have pair : ∀ x y b : F2, x ≠ y → x = b ∨ y = b := by decide
    rcases pair _ _ (P 0 i) ht with h0 | h1
    · exact ⟨j.castSucc, h0⟩
    · exact ⟨j.succ, h1⟩

private theorem majority (D : Finset V) (x : V → F2) :
    ∃ b, Fintype.card V ≤ #D + 2 * #{i ∈ Dᶜ | x i = b} := by
  have hcount := card_filter_add_card_filter_not (s := Dᶜ) fun i => x i = 0
  have h1 : {i ∈ Dᶜ | ¬x i = 0} = {i ∈ Dᶜ | x i = 1} := by
    ext i
    rcases F2.eq_zero_or_eq_one (x i) with h | h <;> simp [h]
  rw [h1, card_compl] at hcount
  by_cases h : Fintype.card V ≤ #D + 2 * #{i ∈ Dᶜ | x i = 0}
  · exact ⟨0, h⟩
  · exact ⟨1, by omega⟩

/-- An output that has visited the majority bit already pays for any deviation at
the end. If it started in the minority, its first change pays an extra unit. -/
private theorem from_visits (hp : Expands p) (D : Finset V) (x y : V → F2) (w : V → ℕ)
    (h : ∀ b, ∀ i ∈ reach p {j ∈ Dᶜ | x j = b},
      change (x i) b + change b (y i) ≤ w i) :
    ∃ b : F2, hammingNorm (y + fun _ => b) ≤ #D + ∑ i, w i := by
  obtain ⟨b, hb⟩ := majority D x
  let A := {i ∈ Dᶜ | x i = b}
  let Y := reach p A
  let Z := {i ∈ Y | x i ≠ b}
  have hsub : Y ⊆ A ∪ D ∪ Z := by
    intro i hi
    by_cases hxi : x i = b
    · by_cases hd : i ∈ D
      · exact mem_union_left _ (mem_union_right _ hd)
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr hd, hxi⟩))
    · exact mem_union_right _ (mem_filter.mpr ⟨hi, hxi⟩)
  have hc : #Y ≤ #A + #D + #Z :=
    (card_le_card hsub).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
  have hn : Fintype.card V ≤ #Y + #Z + #D := by
    change Fintype.card V ≤ #D + 2 * #A at hb
    rcases (show 2 * #A ≤ #Y ∨ Fintype.card V + #A ≤ 2 * #Y from hp A) with h1 | h2 <;> omega
  have hw (i : V) : (if (y i + b) ≠ 0 then 1 else 0) + (if i ∈ Y then 1 else 0) +
      (if i ∈ Z then 1 else 0) ≤ 1 + w i := by
    simp only [ne_eq, add_eq_zero_iff_eq_neg, F2.neg_eq]
    by_cases hi : i ∈ Y
    · have hh := h b i hi
      simp only [change] at hh
      simp only [hi, ite_true, Z, mem_filter, true_and]
      split_ifs <;> grind
    · simp only [hi, ite_false, Z, mem_filter, false_and, add_zero]
      split <;> omega
  have hw' := sum_le_sum (s := univ) fun i _ => hw i
  rw [sum_add_distrib, sum_add_distrib, sum_add_distrib] at hw'
  simp only [sum_boole, filter_mem_eq_inter, univ_inter, sum_const, card_univ,
    smul_eq_mul, mul_one, Nat.cast_id] at hw'
  refine ⟨b, ?_⟩
  simp only [hammingNorm, Pi.add_apply]
  omega

/-- **Unit spread at every fault weight.** With zero comparison record the output
differs from a constant on at most one site per fault. -/
theorem Consistent.zero_record (h : Consistent p 0 F P) (hp : Expands p) :
    ∃ b : F2, hammingNorm (out P + fun _ => b) ≤ #F := by
  have hv : ∀ b, ∀ i ∈ reach p {j ∈ (broken p P F)ᶜ | P 0 j = b},
      change (P 0 i) b + change b (out P i) ≤ expense P i := by
    intro b i hi
    rcases mem_reach.mp hi with h0 | ⟨j, hj⟩
    · rw [← (mem_filter.mp h0).2, change_self, zero_add]
      have ht := travel (fun l => P l i) (Fin.last r)
      rw [show P (Fin.last r) i = out P i from rfl, change_self, add_zero] at ht
      exact ht
    · obtain ⟨hd, he⟩ := mem_filter.mp hj
      obtain ⟨k, hk⟩ := visited h (mem_compl.mp hd) j
      rw [Equiv.apply_symm_apply, he] at hk
      rw [← hk]
      exact travel (fun l => P l i) k
  obtain ⟨b, hb⟩ := from_visits hp _ _ _ _ hv
  exact ⟨b, hb.trans (budget h)⟩

/-- **Record distance without postselection.** If two paths give the same flags, their
output words differ, up to a global flip, at no more sites than the number of distinct
faulty locations in the two paths. Either assignment of Pauli labels is allowed at shared
locations. In particular a fault that changes both outputs of a CNOT costs just one. -/
theorem Consistent.same_record (h : Consistent p z F P) (h' : Consistent p z G Q)
    (hp : Expands p) :
    ∃ b : F2, hammingNorm (out P + out Q + fun _ => b) ≤ #(F ∪ G) :=
  (h.difference h').zero_record hp

/-- Width-independent construction, including the fault quantifiers. -/
theorem exists_verifier (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ p : Fin 7 → Perm V, ∀ {z : Fin 7 → V → F2} {F G : Finset (Loc V 7)}
      {P Q : Path V 7}, Consistent p z F P → Consistent p z G Q →
        ∃ b : F2, hammingNorm (out P + out Q + fun _ => b) ≤ #(F ∪ G) := by
  obtain ⟨p, hp, -⟩ := exists_seven V
  exact ⟨p, fun h h' => h.same_record h' hp⟩

/-- Comparison bits in the absence of faults. -/
def parity (p : Fin r → Perm V) (x : V → F2) (j : Fin r) (i : V) : F2 :=
  x i + x (p j i)

omit [Fintype V] [DecidableEq V] in
theorem consistent_ideal (p : Fin r → Perm V) (x : V → F2) :
    Consistent p (parity p x) ∅ (fun _ => x) where
  tip _ _ _ := rfl
  flag _ _ _ _ := rfl

/-- The flags determine the Bell labels up to the one global bit that must remain
coherent. This includes repeated partners and fixed points of the permutations. -/
theorem parity_eq_iff (hp : Expands p) (x y : V → F2) :
    parity p x = parity p y ↔ ∃ b : F2, y = x + fun _ => b := by
  constructor
  · intro he
    have h := consistent_ideal p y
    rw [← he] at h
    obtain ⟨b, hb⟩ := (consistent_ideal p x).same_record h hp
    change hammingNorm (x + y + fun _ => b) ≤ #(∅ ∪ ∅ : Finset (Loc V r)) at hb
    simp only [union_empty, card_empty, nonpos_iff_eq_zero, hammingNorm_eq_zero] at hb
    rw [F2.vec_add_eq_zero_iff] at hb
    exact ⟨b, by rw [← hb, ← add_assoc, F2.vec_add_self, zero_add]⟩
  · rintro ⟨b, rfl⟩
    funext j i
    simp only [parity, Pi.add_apply, add_add_add_comm (x i) b, F2.add_self, add_zero]

end PermutationCat
