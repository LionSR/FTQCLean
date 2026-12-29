/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.RailAllocation

/-!
# Short translations for a whole bank of selective encoders

Store each primary and its partners along a private row segment.
The selected partners move one lattice unit off the row. Bit by bit
they clear their horizontal offset and end up next to the corresponding
primaries. All remaining atoms stay fixed. Each move has only one
common axial displacement for its selected atoms.
-/

open Finset

namespace AtomArray.Transport.Rail

noncomputable section

variable {A B : Type} {t d u : ℕ} {F ticks : ℕ → ℕ} {params : Params} {W : Finset Point}

/-- Each group owns a row segment of length `2^d` in slot coordinates. -/
structure Rows (A B : Type) (t d : ℕ) where
  house : B → A
  seat : B → ℕ
  positive : ∀ b, 0 < seat b
  inside : ∀ b, seat b < 2 ^ d
  unique : Function.Injective (fun b => (house b, seat b))
  x : A → ℕ
  y : A → ℕ
  width : ∀ i, x i + 2 ^ d ≤ 2 ^ (t + 1)
  height : ∀ i, y i < 2 ^ t
  separate : ∀ i j, i ≠ j →
    x i + 2 ^ d ≤ x j ∨ x j + 2 ^ d ≤ x i ∨ y i ≠ y j

namespace Rows

theorem place [Fintype A] (house : B → A) (seat : B → ℕ)
    (hp : ∀ b, 0 < seat b) (hs : ∀ b, seat b < 2 ^ d)
    (hi : Function.Injective (fun b => (house b, seat b))) (hd : d ≤ t + 1)
    (hn : 2 ^ d * Fintype.card A ≤ 2 * 4 ^ t) :
    ∃ p : Rows A B t d, p.house = house ∧ p.seat = seat := by
  have he : 2 ^ d * (2 ^ (t + 1 - d)) = (2 : ℕ) ^ (t + 1) := by
    rw [← pow_add, Nat.add_sub_of_le hd]
  have hh : Fintype.card A ≤ Fintype.card (Fin (2 ^ (t + 1 - d)) × Fin (2 ^ t)) := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    apply Nat.le_of_mul_le_mul_left _ (show 0 < (2 : ℕ) ^ d by positivity)
    rw [← Nat.mul_assoc, he, pow_succ', Nat.mul_assoc, ← mul_pow]
    exact hn
  obtain ⟨p⟩ := Function.Embedding.nonempty_of_card_le hh
  refine ⟨⟨house,seat,hp,hs,hi,fun a => 2 ^ d * (p a).1.val,
    fun a => (p a).2.val,?_,fun a => (p a).2.isLt,?_⟩,rfl,rfl⟩
  · intro a
    rw [← Nat.mul_succ, ← he]
    exact Nat.mul_le_mul_left _ (p a).1.isLt
  · intro i j hij
    rcases lt_trichotomy (p i).1.val (p j).1.val with h | h | h
    · exact Or.inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h)
    · exact Or.inr (Or.inr fun g => hij (p.injective (Prod.ext (Fin.ext h) (Fin.ext g))))
    · exact Or.inr (Or.inl (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ h))

variable (p : Rows A B t d)

def group : A ⊕ B → A := Sum.elim id p.house

def offset : A ⊕ B → ℕ := Sum.elim (fun _ => 0) p.seat

theorem offset_lt (i : A ⊕ B) : p.offset i < 2 ^ d := by
  rcases i with i | b
  · exact pow_pos (by decide) _
  · exact p.inside b

theorem distinct {i j : A ⊕ B} (hg : p.group i = p.group j) (ho : p.offset i = p.offset j) :
    i = j := by
  rcases i with i | b <;> rcases j with j | c
  · exact congrArg Sum.inl hg
  · exact (Nat.ne_of_gt (p.positive c) ho.symm).elim
  · exact (Nat.ne_of_gt (p.positive b) ho).elim
  · exact congrArg Sum.inr (p.unique (Prod.ext hg ho))

def column (i : A ⊕ B) := p.x (p.group i)

def row (i : A ⊕ B) := p.y (p.group i)

theorem gap {i j : A ⊕ B} (h : p.group i ≠ p.group j) :
    p.column i + 2 ^ d ≤ p.column j ∨ p.column j + 2 ^ d ≤ p.column i ∨
      p.row i ≠ p.row j := p.separate _ _ h

theorem home_x (i : A ⊕ B) : p.column i + p.offset i < 2 ^ (t + 1) :=
  (Nat.add_lt_add_left (p.offset_lt i) _).trans_le (p.width _)

def layout : A ⊕ B ↪ Slot (t + 1) where
  toFun i := (⟨_, p.home_x i⟩, ⟨2 * p.row i, by
    have h : p.row i < 2 ^ t := p.height _
    rw [pow_succ']
    omega⟩)
  inj' := by
    intro i j h
    simp only [Prod.mk.injEq, Fin.mk.injEq] at h
    have hg : p.group i = p.group j := by
      by_contra hn
      have := p.gap hn
      have hi := p.offset_lt i
      have hj := p.offset_lt j
      omega
    have hc : p.column i = p.column j := congrArg p.x hg
    exact p.distinct hg (by omega)

theorem centre_eq (i : A ⊕ B) :
    centre p.layout i = (3 * ((p.column i + p.offset i : ℕ) : ℤ) + 1,
      6 * (p.row i : ℤ) + 1) := by
  refine Prod.ext rfl ?_
  change 3 * ((2 * p.row i : ℕ) : ℤ) + 1 = 6 * (p.row i : ℤ) + 1
  omega

variable [Fintype A] [DecidableEq B] (e : A ↪ B)

def moving : A ⊕ B → Prop
  | .inl _ => False
  | .inr b => ∃ i, e i = b

instance (i : A ⊕ B) : Decidable (moving e i) := by
  cases i <;> unfold moving <;> infer_instance

def side (i : A ⊕ B) : ℕ := if moving e i then 1 else 0

def slide (k : ℕ) (i : A ⊕ B) := if moving e i then p.offset i % 2 ^ k else p.offset i

def shifted (k : ℕ) (i : A ⊕ B) : Point :=
  (3 * ((p.column i + p.slide e k i : ℕ) : ℤ) + 1, 6 * (p.row i : ℤ) + 1 + side e i)

theorem side_le (i : A ⊕ B) : side e i ≤ 1 := by unfold side; split <;> decide

theorem slide_lt (k : ℕ) (i : A ⊕ B) : p.slide e k i < 2 ^ d := by
  unfold slide
  split
  · exact lt_of_le_of_lt (Nat.mod_le _ _) (p.offset_lt _)
  · exact p.offset_lt i

theorem shifted_mem (k : ℕ) (i : A ⊕ B) :
    p.shifted e k i ∈ square 0 (3 * 2 ^ (t + 1)) := by
  have hw : p.column i + 2 ^ d ≤ 2 ^ (t + 1) := p.width _
  have hy : p.row i < 2 ^ t := p.height _
  have := p.slide_lt e k i
  have := side_le e i
  simp only [square, shifted, mem_product, mem_Ico, Prod.fst_zero, Prod.snd_zero, pow_succ']
  rw [pow_succ'] at hw
  omega

theorem raised (i : A ⊕ B) :
    p.shifted e d i = centre p.layout i + (0, (side e i : ℤ)) := by
  rw [shifted, centre_eq]
  simp [slide, Nat.mod_eq_of_lt (p.offset_lt i)]

private theorem half (n k : ℕ) :
    n % 2 ^ (k + 1) = n % 2 ^ k ∨ n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k := by
  rw [pow_succ]
  set z := n % (2 ^ k * 2) with hz
  have h : z < 2 ^ k * 2 := Nat.mod_lt _ (by positivity)
  have he : z % 2 ^ k = n % 2 ^ k := Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)
  rw [← he]
  by_cases h' : z < 2 ^ k
  · exact Or.inl (Nat.mod_eq_of_lt h').symm
  · right
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

theorem displacement (i : A ⊕ B) (k : ℕ) :
    p.shifted e k i = p.shifted e (k + 1) i ∨
      p.shifted e k i = p.shifted e (k + 1) i + (-3 * ((2 ^ k : ℕ) : ℤ), 0) := by
  have h : p.slide e (k + 1) i = p.slide e k i ∨
      p.slide e (k + 1) i = p.slide e k i + 2 ^ k := by
    unfold slide
    by_cases hi : moving e i
    · simp only [hi, ite_true]
      exact half _ _
    · simp [hi]
  rcases h with h | h
  · left
    rw [shifted, shifted, h]
  · right
    simp [shifted, h, Prod.ext_iff]
    ring

theorem lift_cross {i j : A ⊕ B} (hne : i ≠ j) :
    nonCrossingPairB 1 (centre p.layout i) (p.shifted e d i)
      (centre p.layout j) (p.shifted e d j) = true := by
  have h : p.column i + p.offset i ≠ p.column j + p.offset j ∨ p.row i ≠ p.row j := by
    by_contra! g
    refine hne (p.layout.injective ?_)
    exact Prod.ext (Fin.ext g.1) (Fin.ext (congrArg (2 * ·) g.2))
  have := side_le e i
  have := side_le e j
  simp only [nonCrossingPairB, raised, centre_eq, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq, Prod.fst_add, Prod.snd_add]
  omega

variable (hs : ∀ i, p.house (e i) = i)

omit [Fintype A] [DecidableEq B] in
include hs in
theorem selected {i : A ⊕ B} (h : moving e i) : i = .inr (e (p.group i)) := by
  rcases i with i | b
  · exact h.elim
  · obtain ⟨a,rfl⟩ := h
    simp [group, hs]

include hs in
theorem sweep_cross {i j : A ⊕ B} (hne : i ≠ j) (k : ℕ) :
    nonCrossingPairB 1 (p.shifted e (k + 1) i) (p.shifted e k i)
      (p.shifted e (k + 1) j) (p.shifted e k j) = true := by
  have hi := p.slide_lt e k i
  have hj := p.slide_lt e k j
  have hi' := p.slide_lt e (k + 1) i
  have hj' := p.slide_lt e (k + 1) j
  have h₁ := side_le e i
  have h₂ := side_le e j
  simp only [nonCrossingPairB, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  simp only [shifted]
  by_cases hg : p.group i = p.group j
  · have hx : p.column i = p.column j := congrArg p.x hg
    have hy : p.row i = p.row j := congrArg p.y hg
    have ho : p.offset i ≠ p.offset j := fun h => hne (p.distinct hg h)
    by_cases h : moving e i
    · have hjm : ¬ moving e j := fun g => hne (by rw [p.selected e hs h, hg, ← p.selected e hs g])
      simp only [side, h, hjm, ite_true, ite_false]
      omega
    · by_cases g : moving e j
      · simp only [side, h, g, ite_true, ite_false]
        omega
      · simp only [slide, h, g, ite_false]
        omega
  · have := p.gap hg
    omega

private theorem apart {a b : Point}
    (h : 3 ≤ (a.1 - b.1).natAbs ∨ 3 ≤ (a.2 - b.2).natAbs) : 9 ≤ distSq a b := by
  have hs (x : ℤ) (hx : 3 ≤ x.natAbs) : 9 ≤ x ^ 2 := by
    rw [← Int.natAbs_sq]
    exact_mod_cast Nat.pow_le_pow_left hx 2
  rcases h with h | h
  · exact (hs _ h).trans (le_add_of_nonneg_right (sq_nonneg _))
  · exact (hs _ h).trans (le_add_of_nonneg_left (sq_nonneg _))

include hs in
theorem close {i j : A ⊕ B} (hg : p.group i = p.group j)
    (hm : moving e i) (ho : p.slide e 0 i = p.slide e 0 j) (hne : i ≠ j) :
    (j,i) ∈ links e := by
  have hj : ¬ moving e j := fun g => hne (by rw [p.selected e hs hm, hg, ← p.selected e hs g])
  have hz : 0 = p.offset j := by simpa [slide, hm, hj, Nat.mod_one] using ho
  have he : Sum.inl (p.group i) = j := p.distinct hg hz
  rw [← he, p.selected e hs hm]
  simp [links, Cat.pairs, group, hs]

variable [Fintype B] [DecidableEq A]

omit [Fintype B] in
include hs in
theorem other_pairs {i j : A ⊕ B} (hne : i ≠ j) (hm : inPairsB (links e) i j = false) :
    9 ≤ distSq (p.shifted e 0 i) (p.shifted e 0 j) := by
  refine apart ?_
  have hi := p.slide_lt e 0 i
  have hj := p.slide_lt e 0 j
  have h₁ := side_le e i
  have h₂ := side_le e j
  simp only [shifted]
  by_cases hg : p.group i = p.group j
  · have hx : p.column i = p.column j := congrArg p.x hg
    have h : p.slide e 0 i ≠ p.slide e 0 j := by
      intro ho
      have he : inPairsB (links e) i j = true := by
        rw [inPairsB, List.any_eq_true]
        by_cases h : moving e i
        · exact ⟨_,p.close e hs hg h ho hne,by simp⟩
        by_cases g : moving e j
        · exact ⟨_,p.close e hs hg.symm g ho.symm hne.symm,by simp⟩
        exact (hne (p.distinct hg (by simpa [slide,h,g] using ho))).elim
      exact Bool.false_ne_true (hm.symm.trans he)
    omega
  · have := p.gap hg
    omega

include hs in
theorem valid (h : GridSpec params t u F ticks) :
    (Machine params (A ⊕ B)).valid (Transport.layout params (p.shifted e 0))
      (.rydberg (links e)) = true := by
  simp only [Machine, validRydbergB, Bool.and_eq_true, nodupB_iff, List.all_eq_true,
    decide_eq_true_eq, Transport.layout, Function.comp_apply]
  refine ⟨⟨matching e, fun ⟨i,j⟩ hij => ⟨⟨h.zone _ (p.shifted_mem e 0 _),
    h.zone _ (p.shifted_mem e 0 _)⟩, ?_⟩⟩, ?_⟩
  · obtain ⟨a,_,he⟩ := List.mem_map.mp hij
    have he' : (Sum.inl a, Sum.inr (e a)) = (i,j) := he
    cases he'
    refine le_trans (b := (1 : ℤ)) ?_ h.gate
    have hm : moving e (.inr (e a)) := ⟨a,rfl⟩
    have hn : ¬ moving e (.inl a) := id
    simp [distSq, shifted, column, row, slide, side, hm, hn, group, hs, offset]
  · intro i j hne _ _ hm
    exact h.safe.trans_le (p.other_pairs e hs hne hm)

variable (h : GridSpec params t u F ticks) (hw : square 0 (3 * 2 ^ (t + 1)) ⊆ W)

include h hw in
theorem raise_move :
    Implements params u F W (centre p.layout) (p.shifted e d) [] 1 (ticks 0) ∧
    Implements params u F W (p.shifted e d) (centre p.layout) [] 1 (ticks 0) := by
  have hc := h.clock 0 (Nat.zero_lt_succ _)
  refine Implements.move_pair (fun i => hw (centre_mem p.layout i))
    (fun i => hw (p.shifted_mem e _ i)) hc.1 ?_ ?_ ?_
  · rw [h.minSep]
    exact fun _ _ hne => p.lift_cross e hne
  · intro i
    refine (Nat.mul_le_mul_left _ ?_).trans hc.2
    have := side_le e i
    simp only [span, raised, Prod.fst_add, Prod.snd_add, pow_zero]
    omega
  · refine ⟨(0,1),Or.inl rfl,fun i => ?_⟩
    rw [raised]
    unfold side
    split <;> simp

include hs h hw in
theorem sweep_move (k : ℕ) (hk : k < t + 1) :
    Implements params u F W (p.shifted e (k + 1)) (p.shifted e k) [] 1 (ticks k) ∧
    Implements params u F W (p.shifted e k) (p.shifted e (k + 1)) [] 1 (ticks k) := by
  have hc := h.clock k hk
  refine Implements.move_pair (fun i => hw (p.shifted_mem e _ i))
    (fun i => hw (p.shifted_mem e _ i)) hc.1 ?_ ?_ ?_
  · rw [h.minSep]
    exact fun _ _ hne => p.sweep_cross e hs hne k
  · intro i
    refine (Nat.mul_le_mul_left _ ?_).trans hc.2
    rcases p.displacement e i k with he | he <;>
      rw [he] <;> simp only [span, Prod.fst_add, Prod.snd_add] <;> omega
  · exact ⟨_,Or.inr rfl,fun i => p.displacement e i k⟩

include hs h hw in
theorem sweep (k : ℕ) (hk : k ≤ t + 1) :
    Implements params u F W (p.shifted e k) (p.shifted e 0) [] k (∑ j ∈ range k, ticks j) ∧
    Implements params u F W (p.shifted e 0) (p.shifted e k) [] k (∑ j ∈ range k, ticks j) := by
  induction k with
  | zero =>
    simp only [range_zero, sum_empty]
    exact ⟨Implements.nil fun i => hw (p.shifted_mem e _ i),
      Implements.nil fun i => hw (p.shifted_mem e _ i)⟩
  | succ k ih =>
    obtain ⟨ho,hi⟩ := ih (by omega)
    obtain ⟨hm,hm'⟩ := p.sweep_move e hs h hw k hk
    rw [sum_range_succ]
    exact ⟨(hm.append ho).mono (by omega) (by omega), hi.append hm'⟩

/-- Travel time for one encoding or decoding CZ bank, in both
directions. The storage parameter `d` is independent of the area. -/
def localTime (params : Params) (ticks : ℕ → ℕ) (d : ℕ) :=
  2 * (ticks 0 + ∑ j ∈ range d, ticks j) + params.tRydberg

include hs h hw in
theorem pulse (hd : d ≤ t + 1) :
    Pulsed params u F W (centre p.layout) (centre p.layout) (emitRydberg (links e))
      (2 * d + 3) (localTime params ticks d) 1 := by
  obtain ⟨ha,hb⟩ := p.raise_move e h hw
  obtain ⟨hc,hd⟩ := p.sweep e hs h hw d hd
  have hz (i) := hw (p.shifted_mem e 0 i)
  have hg : Implements params u F W (p.shifted e 0) (p.shifted e 0)
      (emitRydberg (links e)) 1 params.tRydberg :=
    Implements.single (op := .rydberg (links e)) hz hz (p.valid e hs h) rfl trivial trivial
  have hr := (((ha.append hc).silent.append hg.pulsed).append (hd.append hb).silent)
  simp only [List.nil_append, List.append_nil] at hr
  exact hr.mono (by omega) (by unfold localTime; omega) le_rfl

section Allocation

open Cat

variable {Q U : Type} [Fintype Q] [Fintype U] {s : ℕ}

/-- One layout works for every selection in the round. -/
theorem for_stock (hd : d ≤ t + 1) (hs : s + 4 ≤ 2 ^ d)
    (hn : 2 ^ d * Fintype.card (Q ⊕ Cat.W U s) ≤ 2 * 4 ^ t) :
    ∃ p : Rows (Q ⊕ Cat.W U s) (Stock Q U s) t d, ∀ k i, p.house (allocate k i) = i := by
  obtain ⟨p,hp,_⟩ := place primaryOf (fun b : Stock Q U s => (level b).val + 1)
    (fun _ => Nat.succ_pos _) (fun b => by have := (level b).isLt; omega)
    (fun a b he => fixed_layout (Prod.ext (Prod.mk.inj he).1
      (Fin.ext (Nat.succ.inj (Prod.mk.inj he).2)))) hd hn
  exact ⟨p,by intro k i; rw [hp,primaryOf_allocate]⟩

theorem capacity (hd : 8 ≤ 2 ^ d)
    (hn : 2 ^ d * Fintype.card (Q ⊕ Cat.W U s) ≤ 2 * 4 ^ t) :
    Fintype.card (Rail.Array Q U s) ≤ 4 ^ t := by
  have hi : 8 * Fintype.card (Q ⊕ Cat.W U s) ≤ 2 * 4 ^ t :=
    (Nat.mul_le_mul_right _ hd).trans hn
  rw [Fintype.card_sum, card_wires] at hi
  rw [count]
  nlinarith

end Allocation

end Rows

end

end AtomArray.Transport.Rail
