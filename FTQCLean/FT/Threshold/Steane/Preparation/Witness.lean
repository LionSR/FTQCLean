/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Steane.Preparation.Attempts
import FTQCLean.FT.Gadget.ThresholdTheorem

/-! # Physical two-attempt preparation witnesses

A silent decoded error needs a pair of locations within the selected
attempt. Exhaustion requires one internal factory location in each attempt.
The seven final H/idle locations per attempt cannot affect acceptance. -/

open Finset ConcatThreshold Steane713.Ancilla.FactoryHistory Steane713.Syndrome

namespace Steane713.Ancilla.Preparation

abbrev Address := Bool × Site

theorem address_count : Fintype.card Address = 496 := by
  rw [Fintype.card_prod,Fintype.card_bool,site_count]

def clock (l : Address) : Nat := match l.2 with
  | .inl k => Layout.factoryClock k
  | .inr _ => 19

def pins (l : Address) : Finset Layout.Pin := match l.2 with
  | .inl k => Layout.factoryPins l.1 k
  | .inr j => {(.candidate l.1,j)}

set_option maxRecDepth 100000 in
theorem physical_counts : (univ.filter (fun l : Address => (pins l).card = 1)).card = 446 ∧
    (univ.filter (fun l : Address => (pins l).card = 2)).card = 50 ∧
    ∀ l : Address, clock l < 20 := by decide +kernel

def bank (b : Bool) : Finset Address := univ.map (Function.Embedding.sectR b Site)

private theorem in_bank (x : Address) (b : Bool) : x ∈ bank b ↔ x.1 = b := by
  obtain ⟨i,k⟩ := x
  constructor
  · intro h
    obtain ⟨_,_,h⟩ := mem_map.mp h
    exact (congrArg Prod.fst h).symm
  · rintro rfl
    exact mem_map.mpr ⟨k,mem_univ _,rfl⟩

def silent : BadFamily Address := (bank false).powersetCard 2 ∪ (bank true).powersetCard 2

private def across : Location × Location ↪ Finset Address where
  toFun p := {(false, Sum.inl p.1),(true, Sum.inl p.2)}
  inj' := by
    intro p q eq
    have h (x : Address) := Finset.ext_iff.mp eq x
    apply Prod.ext
    · simpa using (h (false,Sum.inl p.1)).mp (by simp)
    · simpa using (h (true,Sum.inl p.2)).mp (by simp)

def exhausted : BadFamily Address := univ.map across

theorem witness_counts : silent.card = 61256 ∧ exhausted.card = 58081 := by
  have dis : Disjoint ((bank false).powersetCard 2) ((bank true).powersetCard 2) := by
    apply disjoint_left.mpr
    intro s hs ht
    obtain ⟨x,hx⟩ := card_pos.mp (by rw [(mem_powersetCard.mp hs).2]; decide)
    have e := (in_bank x false).mp ((mem_powersetCard.mp hs).1 hx)
    exact Bool.false_ne_true (e.symm.trans ((in_bank x true).mp ((mem_powersetCard.mp ht).1 hx)))
  constructor
  · rw [silent,card_union_of_disjoint dis]
    simp only [card_powersetCard,bank,card_map,card_univ,site_count]
    norm_num [Nat.choose_two_right]
  · simp only [exhausted,card_map,card_univ,Fintype.card_prod,location_count]

def Confined (v : Attempts) (Φ : Finset Address) : Prop :=
  ∀ b s, s ∈ (v b).path → (b,s) ∈ Φ

private theorem accepted_port {v : Attempts} {b : Bool} (h : port v = some b) :
    accepts (verifierFrame (v b).history).x = true := by
  cases b <;> unfold port firstAccepted at h <;> split_ifs at h <;> simp_all

theorem silent_witness {v : Attempts} {Φ : Finset Address} (inside : Confined v Φ) (a : Axis)
    (bad : result a v = some 1) : ¬ silent.Avoiding Φ := by
  obtain ⟨b,portEq,wrongBit⟩ := Option.map_eq_some_iff.mp bad
  have two : 2 ≤ (v b).path.card := by
    by_contra! small
    exact zero_ne_one ((good_bit a (v b) (by omega) (accepted_port portEq)).symm.trans wrongBit)
  obtain ⟨s,sub,size⟩ := exists_subset_card_eq two
  let t := s.map (Function.Embedding.sectR b Site)
  have localPair : t ∈ (bank b).powersetCard 2 :=
    mem_powersetCard.mpr ⟨map_subset_map.mpr (subset_univ _),by simpa [t] using size⟩
  apply (BadFamily.not_avoiding_iff _ _).mpr
  refine ⟨t,?_,?_⟩
  · cases b
    · exact mem_union_left _ localPair
    · exact mem_union_right _ localPair
  · intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_map.mp hx
    exact inside b k (sub hk)

private theorem rejected_live (h : History) (no : accepts (verifierFrame h).x = false) :
    h.charged.Nonempty := by
  by_contra! empty
  rw [eq_zero_of_empty empty,clean_frames.2] at no
  exact (by decide +kernel : accepts (1 : Pauli Wire).x ≠ false) no

theorem exhausted_witness {v : Attempts} {Φ : Finset Address} (inside : Confined v Φ)
    (abort : port v = none) : ¬ exhausted.Avoiding Φ := by
  have no (b : Bool) : accepts (verifierFrame (v b).history).x = false := by
    cases b <;> cases hp : accepts (verifierFrame (v false).history).x <;>
      cases hb : accepts (verifierFrame (v true).history).x <;> simp_all [port,firstAccepted]
  obtain ⟨i,hi⟩ := rejected_live _ (no false)
  obtain ⟨j,hj⟩ := rejected_live _ (no true)
  apply (BadFamily.not_avoiding_iff _ _).mpr
  refine ⟨across (i,j),?_,?_⟩
  · unfold exhausted
    simp only [mem_map,mem_univ,true_and]
    exact ⟨(i,j),rfl⟩
  change insert (false,Sum.inl i) {(true,Sum.inl j)} ⊆ Φ
  exact insert_subset (inside false _ (inl_mem_disjSum.mpr hi))
    (singleton_subset_iff.mpr (inside true _ (inl_mem_disjSum.mpr hj)))

private theorem pair_size (F : BadFamily Address) (hf : F = silent ∨ F = exhausted)
    {s : Finset Address} (hs : s ∈ F) : s.card = 2 := by
  rcases hf with rfl | rfl
  · rcases mem_union.mp hs with h | h <;> exact (mem_powersetCard.mp h).2
  · unfold exhausted at hs
    rw [mem_map] at hs
    obtain ⟨p,_,eq⟩ := hs
    rw [← eq]
    change ({(false,Sum.inl p.1),(true,Sum.inl p.2)} : Finset Address).card = 2
    simp

/-- A single charged address anywhere in the two attempts guarantees delivery
on a resident port with the intended decoded eigenvalue. -/
theorem one_total {v : Attempts} {Φ : Finset Address} (inside : Confined v Φ)
    (one : Φ.card ≤ 1) (a : Axis) : result a v = some 0 := by
  have avoids (F : BadFamily Address) (hf : F = silent ∨ F = exhausted) : F.Avoiding Φ := by
    intro s hs sub
    have size := (card_le_card sub).trans one
    rw [pair_size F hf hs] at size
    omega
  have ok : port v ≠ none := fun no => exhausted_witness inside no (avoids _ (Or.inr rfl))
  have right : result a v ≠ some 1 := fun no => silent_witness inside a no (avoids _ (Or.inl rfl))
  obtain ⟨b,hb⟩ := Option.ne_none_iff_exists'.mp ok
  rcases F2.eq_zero_or_eq_one (wrong a (v b)) with h | h <;> simp_all [result]

private theorem probability_le {I : Type*} [Fintype I] (path : I → Finset Address)
    (w : I → ℝ) (hw : ∀ i, 0 ≤ w i) {p : Address → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p)
    (bound : ∀ s, p s ≤ q) (F : BadFamily Address) (hf : F = silent ∨ F = exhausted)
    (ev : I → Prop) [DecidablePred ev] (hit : ∀ i, ev i → ¬ F.Avoiding (path i)) :
    ∑ i with ev i, w i ≤ F.card * q ^ 2 := by
  have h := (BadFamily.prob_not_avoiding_le law F).trans
    (BadFamily.enumerator_mono F law.rate_nonneg bound)
  rw [sum_fiberwise_eq_sum_filter] at h
  have enumerator : F.enumerator (fun _ => q) = F.card * q ^ 2 := by
    unfold BadFamily.enumerator
    simp only [prod_const]
    simp [sum_congr rfl (fun s hs => congrArg (q ^ ·) (pair_size F hf hs))]
  rw [enumerator] at h
  apply le_trans (sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hw j)) h
  intro i hi
  simpa only [mem_filter,mem_univ,true_and] using
    And.intro (mem_univ (path i)) (hit i (mem_filter.mp hi).2)

/-- Unconditional probabilities under the original joint history law. The
witness counts bound these events and need not be malignant-pair counts. -/
theorem failure_law {I : Type*} [Fintype I] (a : Axis) (v : I → Attempts)
    (path : I → Finset Address) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (inside : ∀ i, Confined (v i) (path i)) {p : Address → ℝ} {q : ℝ}
    (law : IsLocalStochastic (fun Φ => ∑ i with path i = Φ, w i) p) (bound : ∀ s, p s ≤ q) :
    (∑ i with result a (v i) = some 1, w i) ≤ 61256 * q ^ 2 ∧
    (∑ i with port (v i) = none, w i) ≤ 58081 * q ^ 2 := by
  constructor
  · simpa only [witness_counts.1,Nat.cast_ofNat] using
      probability_le path w hw law bound silent (Or.inl rfl) _
        (fun i => silent_witness (inside i) a)
  · simpa only [witness_counts.2,Nat.cast_ofNat] using
      probability_le path w hw law bound exhausted (Or.inr rfl) _
        (fun i => exhausted_witness (inside i))

end Steane713.Ancilla.Preparation
