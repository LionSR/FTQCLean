/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic

/-!
# Energy barriers of classical codes and of tensor product codes

A classical code is given by a family of parity checks `H : ι → Finset α`, check `i` being the
set of bits it reads. A state is a set `S` of flipped bits. Its *energy* is the number of checks
that read an odd number of flipped bits, the syndrome weight `wt(H v)` of its indicator vector `v`.

A *walk* is a sequence of states in which consecutive states differ in at most one bit (the "local
error condition"). The *energy barrier* is the least `e` such that some walk from the empty state
to a nonzero codeword stays at energy at most `e`. This is the definition of Bravyi and Terhal
(arXiv:0810.1983) used by G. Zhao, *Improved energy barrier in higher-dimensional hypergraph
product codes*, arXiv:2506.19219, Sec. II.B, specialized to classical codes.

The *tensor product code* has bits `α × β` (an `α`-by-`β` array), and the checks `δ_a ⊗ I` (each
check of the first code on each column) and `I ⊗ δ_b` (each check of the second code on each
row), as in Zhao, Sec. III.A.

## Main results

* `EnergyBarrier.energy_tensor`: the energy of a state of the tensor product code is the sum of
  the energies of its columns in the first code and of its rows in the second.
* `EnergyBarrier.min_distance_le_barrier_tensor`: the energy barrier of the tensor product code is
  at least `min(d_a, d_b)`. This is Zhao's Lemma (arXiv:2506.19219, Lemma 11, stated there for
  `d_a, d_b ≥ 2`); here only `d_b ≥ 2` is assumed. The proof follows Zhao's: look at the first
  state in which some row or column is a nonzero codeword.
-/

open Finset

namespace EnergyBarrier

section Code

variable {α ι : Type*} [DecidableEq α] [Fintype ι]

/-- The energy of the state `S`: the number of checks reading an odd number of its bits. -/
def energy (H : ι → Finset α) (S : Finset α) : ℕ :=
  (univ.filter fun i => Odd (H i ∩ S).card).card

/-- `S` is a codeword: every check reads an even number of its bits. -/
def IsCodeword (H : ι → Finset α) (S : Finset α) : Prop :=
  ∀ i, Even (H i ∩ S).card

/-- Consecutive states of `p` up to time `N` differ in at most one bit. -/
def IsWalk (p : ℕ → Finset α) (N : ℕ) : Prop :=
  ∀ t < N, (symmDiff (p t) (p (t + 1))).card ≤ 1

/-- Some walk from the empty state to a nonzero codeword stays at energy at most `e`. -/
def BarrierLE (H : ι → Finset α) (e : ℕ) : Prop :=
  ∃ (p : ℕ → Finset α) (N : ℕ), p 0 = ∅ ∧ IsWalk p N ∧ p N ≠ ∅ ∧ IsCodeword H (p N) ∧
    ∀ t ≤ N, energy H (p t) ≤ e

/-- The energy barrier of the code (Zhao, arXiv:2506.19219, Definition 1, for classical codes). -/
noncomputable def barrier (H : ι → Finset α) : ℕ := sInf {e | BarrierLE H e}

/-- The code has a nonzero codeword. -/
def HasCodeword (H : ι → Finset α) : Prop := ∃ S : Finset α, S ≠ ∅ ∧ IsCodeword H S

/-- The minimum distance: the least weight of a nonzero codeword. -/
noncomputable def distance (H : ι → Finset α) : ℕ :=
  sInf {c | ∃ S : Finset α, S ≠ ∅ ∧ IsCodeword H S ∧ S.card = c}

variable {H : ι → Finset α} {S : Finset α}

theorem isCodeword_iff_energy_eq_zero : IsCodeword H S ↔ energy H S = 0 := by
  simp [IsCodeword, energy, Finset.filter_eq_empty_iff]

omit [Fintype ι] in
@[simp] theorem isCodeword_empty : IsCodeword H ∅ := by
  intro i
  simp

theorem one_le_energy (h : ¬ IsCodeword H S) : 1 ≤ energy H S := by
  rw [isCodeword_iff_energy_eq_zero] at h
  omega

theorem barrier_le {e : ℕ} (h : BarrierLE H e) : barrier H ≤ e := Nat.sInf_le h

theorem le_barrier {e₀ e₁ : ℕ} (h₁ : BarrierLE H e₁) (h : ∀ e, BarrierLE H e → e₀ ≤ e) :
    e₀ ≤ barrier H :=
  le_csInf ⟨e₁, h₁⟩ h

omit [Fintype ι] in
theorem distance_le_card (hS : S ≠ ∅) (hc : IsCodeword H S) : distance H ≤ S.card :=
  Nat.sInf_le ⟨S, hS, hc, rfl⟩

omit [Fintype ι] in
theorem le_distance {c : ℕ} (hne : HasCodeword H)
    (h : ∀ S : Finset α, S ≠ ∅ → IsCodeword H S → c ≤ S.card) : c ≤ distance H := by
  obtain ⟨S, hS, hc⟩ := hne
  exact le_csInf ⟨_, S, hS, hc, rfl⟩ (by rintro _ ⟨T, hT, hTc, rfl⟩; exact h T hT hTc)

theorem energy_le_card (H : ι → Finset α) (S : Finset α) : energy H S ≤ Fintype.card ι :=
  card_filter_le _ _

/-- Every nonzero codeword is reached by the walk that adds its bits one at a time. -/
theorem barrierLE_of_isCodeword (hS : S ≠ ∅) (hc : IsCodeword H S) :
    BarrierLE H (Fintype.card ι) := by
  classical
  refine ⟨fun t => (S.toList.take t).toFinset, S.card, by simp, ?_, ?_, ?_,
    fun t _ => energy_le_card _ _⟩
  · intro t _
    dsimp only
    rw [List.take_add_one, List.toFinset_append]
    refine (card_le_card (t := S.toList[t]?.toList.toFinset) ?_).trans
      ((List.toFinset_card_le _).trans Option.length_toList_le)
    intro x hx
    rw [mem_symmDiff] at hx
    simp only [mem_union] at hx
    tauto
  · simpa [← Finset.length_toList] using hS
  · simpa [← Finset.length_toList] using hc

theorem barrier_le_card (hS : S ≠ ∅) (hc : IsCodeword H S) : barrier H ≤ Fintype.card ι :=
  barrier_le (barrierLE_of_isCodeword hS hc)

end Code

section Tensor

variable {α ι β κ : Type*} [DecidableEq α] [DecidableEq β]

/-- The tensor product code (Zhao, arXiv:2506.19219, Sec. III.A): bits `α × β`; the checks of the
first code on every column `b` and the checks of the second code on every row `a`. -/
def tensor (Ha : ι → Finset α) (Hb : κ → Finset β) : ι × β ⊕ α × κ → Finset (α × β)
  | .inl (i, b) => Ha i ×ˢ {b}
  | .inr (a, k) => {a} ×ˢ Hb k

theorem isCodeword_tensor_product {Ha : ι → Finset α} {Hb : κ → Finset β} {Sa : Finset α}
    {Sb : Finset β} (ha : IsCodeword Ha Sa) (hb : IsCodeword Hb Sb) :
    IsCodeword (tensor Ha Hb) (Sa ×ˢ Sb) := by
  rintro (⟨i, b⟩ | ⟨a, k⟩)
  · change Even ((Ha i ×ˢ {b}) ∩ (Sa ×ˢ Sb)).card
    rw [product_inter_product, card_product]
    exact (ha i).mul_right _
  · change Even (({a} ×ˢ Hb k) ∩ (Sa ×ˢ Sb)).card
    rw [product_inter_product, card_product]
    exact (hb k).mul_left _

theorem hasCodeword_tensor {Ha : ι → Finset α} {Hb : κ → Finset β} (ha : HasCodeword Ha)
    (hb : HasCodeword Hb) : HasCodeword (tensor Ha Hb) := by
  obtain ⟨Sa, hSa, ha⟩ := ha
  obtain ⟨Sb, hSb, hb⟩ := hb
  refine ⟨Sa ×ˢ Sb, ?_, isCodeword_tensor_product ha hb⟩
  rw [ne_empty_iff_nonempty] at hSa hSb ⊢
  exact hSa.product hSb

variable [Fintype α] [Fintype β]

/-- Column `b` of a state of the tensor product code. -/
def col (S : Finset (α × β)) (b : β) : Finset α := univ.filter fun a => (a, b) ∈ S

/-- Row `a` of a state of the tensor product code. -/
def row (S : Finset (α × β)) (a : α) : Finset β := univ.filter fun b => (a, b) ∈ S

omit [Fintype β] in
@[simp] theorem mem_col {S : Finset (α × β)} {a : α} {b : β} : a ∈ col S b ↔ (a, b) ∈ S := by
  simp [col]

omit [Fintype α] in
@[simp] theorem mem_row {S : Finset (α × β)} {a : α} {b : β} : b ∈ row S a ↔ (a, b) ∈ S := by
  simp [row]

omit [Fintype β] in
theorem card_prod_singleton_inter (s : Finset α) (b : β) (S : Finset (α × β)) :
    ((s ×ˢ {b}) ∩ S).card = (s ∩ col S b).card := by
  refine card_nbij' Prod.fst (fun a => (a, b)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_product, mem_singleton] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    exact ⟨h1, by rw [mem_col, ← h2]; exact h3⟩
  · intro a ha
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_col] at ha
    simp [ha.1, ha.2]
  · intro x hx
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_product, mem_singleton] at hx
    ext <;> simp [hx.1.2]
  · intro a _
    rfl

omit [Fintype α] in
theorem card_singleton_prod_inter (a : α) (s : Finset β) (S : Finset (α × β)) :
    (({a} ×ˢ s) ∩ S).card = (s ∩ row S a).card := by
  refine card_nbij' Prod.snd (fun b => (a, b)) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_product, mem_singleton] at hx ⊢
    obtain ⟨⟨h1, h2⟩, h3⟩ := hx
    exact ⟨h2, by rw [mem_row, ← h1]; exact h3⟩
  · intro b hb
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_row] at hb
    simp [hb.1, hb.2]
  · intro x hx
    simp only [coe_inter, Set.mem_inter_iff, mem_coe, mem_product, mem_singleton] at hx
    ext <;> simp [hx.1.1]
  · intro b _
    rfl

theorem isCodeword_tensor_iff {Ha : ι → Finset α} {Hb : κ → Finset β} {S : Finset (α × β)} :
    IsCodeword (tensor Ha Hb) S ↔
      (∀ b, IsCodeword Ha (col S b)) ∧ ∀ a, IsCodeword Hb (row S a) := by
  constructor
  · intro h
    refine ⟨fun b i => ?_, fun a k => ?_⟩
    · have := h (.inl (i, b))
      rwa [tensor, card_prod_singleton_inter] at this
    · have := h (.inr (a, k))
      rwa [tensor, card_singleton_prod_inter] at this
  · rintro ⟨h1, h2⟩ (⟨i, b⟩ | ⟨a, k⟩)
    · change Even ((Ha i ×ˢ {b}) ∩ S).card
      rw [card_prod_singleton_inter]
      exact h1 b i
    · change Even (({a} ×ˢ Hb k) ∩ S).card
      rw [card_singleton_prod_inter]
      exact h2 a k

variable [Fintype ι] [Fintype κ]

/-- The energy of a state of the tensor product code is the sum of the energies of its columns
in the first code and of its rows in the second. -/
theorem energy_tensor (Ha : ι → Finset α) (Hb : κ → Finset β) (S : Finset (α × β)) :
    energy (tensor Ha Hb) S = ∑ b, energy Ha (col S b) + ∑ a, energy Hb (row S a) := by
  simp only [energy, card_filter]
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type_right, Fintype.sum_prod_type]
  simp only [tensor, card_prod_singleton_inter, card_singleton_prod_inter]

end Tensor

section Zhao

variable {α ι β κ : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
  [Fintype β] [DecidableEq β] [Fintype κ] {Ha : ι → Finset α} {Hb : κ → Finset β}

/-- Some column of `S` is a nonzero codeword of the first code, or some row a nonzero codeword of
the second. -/
def HasCodewordLine (Ha : ι → Finset α) (Hb : κ → Finset β) (S : Finset (α × β)) : Prop :=
  (∃ b, col S b ≠ ∅ ∧ IsCodeword Ha (col S b)) ∨ ∃ a, row S a ≠ ∅ ∧ IsCodeword Hb (row S a)

theorem card_le_sum_energy_rows {T : Finset α} (S : Finset (α × β))
    (h : ∀ a ∈ T, ¬ IsCodeword Hb (row S a)) : T.card ≤ ∑ a, energy Hb (row S a) := by
  classical
  calc T.card = ∑ _a ∈ T, 1 := by simp
    _ ≤ ∑ a ∈ T, energy Hb (row S a) := sum_le_sum fun a ha => one_le_energy (h a ha)
    _ ≤ ∑ a, energy Hb (row S a) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

theorem card_le_sum_energy_cols {T : Finset β} (S : Finset (α × β))
    (h : ∀ b ∈ T, ¬ IsCodeword Ha (col S b)) : T.card ≤ ∑ b, energy Ha (col S b) := by
  classical
  calc T.card = ∑ _b ∈ T, 1 := by simp
    _ ≤ ∑ b ∈ T, energy Ha (col S b) := sum_le_sum fun b hb => one_le_energy (h b hb)
    _ ≤ ∑ b, energy Ha (col S b) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)

/-- Every walk of the tensor product code from the empty state to a nonzero codeword passes
through a state of energy at least `min(d_a, d_b)`, provided `d_b ≥ 2`. -/
theorem min_distance_le_of_barrierLE (hdb : 2 ≤ distance Hb) {e : ℕ}
    (h : BarrierLE (tensor Ha Hb) e) : min (distance Ha) (distance Hb) ≤ e := by
  classical
  obtain ⟨p, N, h0, hw, hne, hcw, hen⟩ := h
  have hN : HasCodewordLine Ha Hb (p N) := by
    obtain ⟨⟨a, b⟩, hab⟩ := ne_empty_iff_nonempty.1 hne
    rw [isCodeword_tensor_iff] at hcw
    exact Or.inl ⟨b, ne_empty_of_mem (mem_col.2 hab), hcw.1 b⟩
  have hex : ∃ t, HasCodewordLine Ha Hb (p t) := ⟨N, hN⟩
  set τ := Nat.find hex with hτdef
  have hτP : HasCodewordLine Ha Hb (p τ) := Nat.find_spec hex
  have hτN : τ ≤ N := Nat.find_min' hex hN
  have hτ0 : τ ≠ 0 := by
    intro h
    rw [h, h0] at hτP
    rcases hτP with ⟨b, hb, -⟩ | ⟨a, ha, -⟩
    · exact hb (by ext; simp)
    · exact ha (by ext; simp)
  obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hτ0
  have hsP : ¬ HasCodewordLine Ha Hb (p s) := Nat.find_min hex (by omega)
  rw [hs] at hτP
  have hdiff : symmDiff (p s) (p (s + 1)) ≠ ∅ := by
    intro hd
    rw [← bot_eq_empty, symmDiff_eq_bot] at hd
    exact hsP (hd ▸ hτP)
  obtain ⟨⟨i, j⟩, hx⟩ :=
    card_eq_one.1 (le_antisymm (hw s (by omega)) (card_pos.2 (ne_empty_iff_nonempty.1 hdiff)))
  have hsame : ∀ y, y ≠ (i, j) → (y ∈ p (s + 1) ↔ y ∈ p s) := by
    intro y hy
    have : y ∉ symmDiff (p s) (p (s + 1)) := by rw [hx]; simpa using hy
    rw [mem_symmDiff] at this
    tauto
  have hcol : ∀ b, b ≠ j → col (p (s + 1)) b = col (p s) b := by
    intro b hb
    ext a
    simp only [mem_col]
    exact hsame _ (by simp [hb])
  have hrow : ∀ a, a ≠ i → row (p (s + 1)) a = row (p s) a := by
    intro a ha
    ext b
    simp only [mem_row]
    exact hsame _ (by simp [ha])
  have hnc : ∀ b, b ≠ j → col (p (s + 1)) b ≠ ∅ → ¬ IsCodeword Ha (col (p (s + 1)) b) := by
    intro b hb hne hc
    exact hsP (Or.inl ⟨b, by rwa [← hcol b hb], by rwa [← hcol b hb]⟩)
  have hnr : ∀ a, a ≠ i → row (p (s + 1)) a ≠ ∅ → ¬ IsCodeword Hb (row (p (s + 1)) a) := by
    intro a ha hne hc
    exact hsP (Or.inr ⟨a, by rwa [← hrow a ha], by rwa [← hrow a ha]⟩)
  have hE : energy (tensor Ha Hb) (p (s + 1)) ≤ e := hen _ (by omega)
  rw [energy_tensor] at hE
  set S := p (s + 1)
  by_cases hA : col S j ≠ ∅ ∧ IsCodeword Ha (col S j)
  · have hda : distance Ha ≤ (col S j).card := distance_le_card hA.1 hA.2
    by_cases hB : i ∈ col S j ∧ IsCodeword Hb (row S i)
    · have hj : j ∈ row S i := mem_row.2 (mem_col.1 hB.1)
      have hdb' : distance Hb ≤ (row S i).card := distance_le_card (ne_empty_of_mem hj) hB.2
      have h1 : ((col S j).erase i).card ≤ ∑ a, energy Hb (row S a) :=
        card_le_sum_energy_rows S fun a ha => by
          obtain ⟨hai, haj⟩ := mem_erase.1 ha
          exact hnr a hai (ne_empty_of_mem (mem_row.2 (mem_col.1 haj)))
      have h2 : ((row S i).erase j).card ≤ ∑ b, energy Ha (col S b) :=
        card_le_sum_energy_cols S fun b hb => by
          obtain ⟨hbj, hbi⟩ := mem_erase.1 hb
          exact hnc b hbj (ne_empty_of_mem (mem_col.2 (mem_row.1 hbi)))
      rw [card_erase_of_mem hB.1] at h1
      rw [card_erase_of_mem hj] at h2
      omega
    · have h3 : (col S j).card ≤ ∑ a, energy Hb (row S a) :=
        card_le_sum_energy_rows S fun a ha => by
          by_cases hai : a = i
          · subst hai
            exact fun hc => hB ⟨ha, hc⟩
          · exact hnr a hai (ne_empty_of_mem (mem_row.2 (mem_col.1 ha)))
      omega
  · have hrowi : row S i ≠ ∅ ∧ IsCodeword Hb (row S i) := by
      rcases hτP with ⟨b, hb1, hb2⟩ | ⟨a, ha1, ha2⟩
      · by_cases hbj : b = j
        · subst hbj
          exact absurd ⟨hb1, hb2⟩ hA
        · exact absurd hb2 (hnc b hbj hb1)
      · by_cases hai : a = i
        · subst hai
          exact ⟨ha1, ha2⟩
        · exact absurd ha2 (hnr a hai ha1)
    have hdb' := distance_le_card hrowi.1 hrowi.2
    have h4 : (row S i).card ≤ ∑ b, energy Ha (col S b) :=
      card_le_sum_energy_cols S fun b hb => by
        by_cases hbj : b = j
        · subst hbj
          exact fun hc => hA ⟨ne_empty_of_mem (mem_col.2 (mem_row.1 hb)), hc⟩
        · exact hnc b hbj (ne_empty_of_mem (mem_col.2 (mem_row.1 hb)))
    omega

/-- **Zhao's Lemma** (arXiv:2506.19219, Lemma 11): the energy barrier of the tensor product code is
at least `min(d_a, d_b)`. Zhao assumes `d_a, d_b ≥ 2`; only `d_b ≥ 2` is needed. -/
theorem min_distance_le_barrier_tensor (ha : HasCodeword Ha) (hb : HasCodeword Hb)
    (hdb : 2 ≤ distance Hb) : min (distance Ha) (distance Hb) ≤ barrier (tensor Ha Hb) := by
  obtain ⟨S, hS, hc⟩ := hasCodeword_tensor ha hb
  exact le_barrier (barrierLE_of_isCodeword hS hc) fun e he => min_distance_le_of_barrierLE hdb he

end Zhao

end EnergyBarrier
