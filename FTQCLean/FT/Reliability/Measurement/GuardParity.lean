/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.PairedRows

/-!
# Comparing a fixed family of parities with a variable question

A guard register gives a fixed comparison. Its zero row arguments all
indicate the same logical product. The coefficients in a second register
may now depend on the compression matrices. Only the word left after
adding this one product has to come from a prescribed list.

The packet inequality bounds the weight needed to name that word.
The two matrices on a packet give respectively the contribution from
check rows and from the requested products. The control next to a packet
may have an arbitrary row of coefficients.
-/

open Matrix Finset

namespace Reliability.Observation

noncomputable section

variable {ι γ π α β : Type*} [Fintype ι] [Fintype γ] [Fintype α] [Fintype β]

/-- Every wrong contribution outside the exceptional controls costs a
different nonzero position of the guard word. Only disjointness of packets
attached to nonzero rows of the request is needed. -/
theorem packet_bound (V : Matrix ι α F2) (u : ι → α → F2) (w : α → F2)
    (z : γ → F2) (bad : Finset ι) (slot : ι → π → γ) (owner : γ → ι)
    (A : ι → Matrix π β F2) (J : Matrix π α F2) (c : ι → β → F2)
    (hs : ∀ i, V i ≠ 0 → ∀ j, owner (slot i j) = i)
    (hr : ∀ i, V i ≠ 0 → ∀ x y, A i *ᵥ x + J *ᵥ y = 0 → y = 0)
    (hp : ∀ i ∉ bad, V i ≠ 0 →
      (fun j ↦ z (slot i j)) = A i *ᵥ c i + J *ᵥ (u i + w)) :
    hammingNorm ((fun i ↦ V i ⬝ᵥ u i) + V *ᵥ w) ≤ bad.card + hammingNorm z := by
  classical
  let S := univ.filter fun j ↦ z j ≠ 0
  have hc : #(bad ∪ S.image owner) ≤ bad.card + hammingNorm z :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  apply le_trans _ hc
  apply card_le_card
  intro i hi
  by_cases h : i ∈ bad
  · exact mem_union_left _ h
  have hn := (mem_filter.mp hi).2
  change V i ⬝ᵥ u i + V i ⬝ᵥ w ≠ 0 at hn
  have hv : V i ≠ 0 := by
    intro hz
    exact hn (by simp [hz])
  have he : ∃ j, z (slot i j) ≠ 0 := by
    by_contra! hz
    have hu := hr i hv (c i) (u i + w) ((hp i h hv).symm.trans (funext hz))
    exact hn (by rw [← dotProduct_add, hu, dotProduct_zero])
  obtain ⟨j, hj⟩ := he
  exact mem_union_right _ (mem_image.mpr
    ⟨slot i j, mem_filter.mpr ⟨mem_univ _, hj⟩, hs i hv j⟩)

/-- An example of packet matrices for which the rank hypothesis holds
for arbitrary nonzero coefficients in both sets of columns. -/
theorem packet_identity (β α : Type*) [Fintype β] [Fintype α] :
    ∃ (A : Matrix (β ⊕ α) β F2) (J : Matrix (β ⊕ α) α F2),
       ∀ x y, A *ᵥ x + J *ᵥ y = 0 → y = 0 := by
  classical
  refine ⟨Matrix.of (Sum.elim (1 : Matrix β β F2) (fun _ ↦ 0)),
    Matrix.of (Sum.elim (fun _ ↦ 0) (1 : Matrix α α F2)), ?_⟩
  intro x y he
  ext j
  have hj : (0 : β → F2) ⬝ᵥ x + ((1 : Matrix α α F2) *ᵥ y) j = 0 :=
    congrFun he (Sum.inr j)
  simpa using hj

variable {κ δ τ : Type*} [Fintype κ] [Fintype δ] [Fintype τ]

omit [Fintype δ] [Fintype κ] [Fintype τ] in
/-- Fixed guard columns distinguish different products in the cell basis. -/
def Distinguishes (p : Comparison γ δ τ α) (L : Matrix δ γ F2) : Prop :=
  Function.Injective fun w ↦ L *ᵥ (p.list *ᵥ w)

omit [Fintype δ] [Fintype κ] [Fintype τ] in
theorem Distinguishes.same {p : Comparison γ δ τ α} {L : Matrix δ γ F2}
    (h : Distinguishes p L) {ω : τ → α → F2} {i j : τ}
    (hi : p.argument L ω i = 0) (hj : p.argument L ω j = 0) : ω i = ω j := by
  apply h
  have he := (F2.vec_add_eq_zero_iff.mp hi).trans (F2.vec_add_eq_zero_iff.mp hj).symm
  simp only [Comparison.word, Matrix.mulVec_add] at he
  exact add_left_cancel he

/-- A list entry for a question after removal of the product. It contains
no matrix of requested coefficients. -/
structure Remainder (ι κ τ : Type*) where
  word : ι → F2
  cell : κ → F2
  pivot : τ → F2

/-- Two compression matrices chosen before the variable request. The
cardinality conditions count only the guards and the possible remainders.
The word estimate for the variable register is required just for the
common product, even at indices with a different mask. -/
theorem guarded_rows {X : Type*} (s : Finset X) (p : X → Comparison γ δ τ α)
    (ω : X → τ → α → F2) (t : Finset (Remainder ι κ τ))
    {d n : ℕ} {L : Matrix δ γ F2} {M : Matrix κ ι F2}
    (hL : CellSection.Expands L d) (hM : CellSection.Expands M d)
    (hn : 2 * n ≤ Fintype.card τ + 1) (hs : s.card < 2 ^ n)
    (ht : s.card * t.card < 2 ^ n) :
    ∃ (U : Matrix τ δ F2) (V : Matrix τ κ F2), ∀ x ∈ s,
      Distinguishes (p x) L → (p x).allowed L (ω x) d → (p x).agrees L U (ω x) →
      ∃ w, (p x).reduces L U (ω x) d w ∧
        (∀ j, (p x).argument L (ω x) j = 0 → ω x j = w) ∧
        ∀ q : Comparison ι κ τ α,
          (⟨q.word w, q.cell, q.pivot⟩ : Remainder ι κ τ) ∈ t →
          hammingNorm q.cell ≤ d →
          (8 * d < hammingNorm (q.word w) → 2 * d < hammingNorm (M *ᵥ q.word w)) →
          q.agrees M V (ω x) → q.reduces M V (ω x) d w := by
  classical
  let a := fun x ↦ (p x).argument L (ω x)
  let b := fun y : X × Remainder ι κ τ ↦ fun j ↦
    if a y.1 j = 0 then M *ᵥ y.2.word + y.2.cell else 0
  let c := fun y : X × Remainder ι κ τ ↦ fun j ↦
    if a y.1 j = 0 then y.2.pivot j else 0
  have hs' : s.card < Fintype.card F2 ^ n := by rwa [ZMod.card]
  have ht' : #(s ×ˢ t) < Fintype.card F2 ^ n := by rwa [ZMod.card, card_product]
  obtain ⟨U, hU⟩ := exists_rows s a (fun x ↦ (p x).pivot) n hs'
  obtain ⟨V, hV⟩ := exists_rows (s ×ˢ t) b c n ht'
  refine ⟨Matrix.of U, Matrix.of V, ?_⟩
  intro x hx hsep hp hu
  have ha := hU x hx ((Comparison.equations ..).mp hu)
  obtain ⟨i, hi⟩ : ∃ i, a x i = 0 := by
    by_contra! h
    have hh : active (a x) = univ :=
      eq_univ_of_forall fun j ↦ mem_filter.mpr ⟨mem_univ _, h j⟩
    rw [hh, card_univ] at ha
    omega
  have hw : ∀ j, a x j = 0 → ω x j = ω x i := fun _ h ↦ hsep.same h hi
  refine ⟨ω x i, Comparison.reduce hL hp hu hi, hw, ?_⟩
  intro q hq hcell hl hv
  let r : Remainder ι κ τ := ⟨q.word (ω x i), q.cell, q.pivot⟩
  have hr : (x, r) ∈ s ×ˢ t := mem_product.mpr ⟨hx, hq⟩
  have hb : ∀ j, V j ⬝ᵥ b (x, r) j = c (x, r) j := by
    intro j
    by_cases hj : a x j = 0
    · have he := (Comparison.equations ..).mp hv j
      rw [Comparison.argument, hw j hj] at he
      change V j ⬝ᵥ (M *ᵥ q.word (ω x i) + q.cell) = q.pivot j at he
      simpa only [b, c, r, ite_eq_left hj] using he
    simp [b, c, hj]
  have hk := hV (x, r) hr hb
  have hz : M *ᵥ q.word (ω x i) + q.cell = 0 := by
    by_contra he
    have hu' : univ ⊆ active (a x) ∪ active (b (x, r)) := by
      intro j hj
      by_cases hj' : a x j = 0
      · exact mem_union_right _ (mem_filter.mpr ⟨hj, by simp [b, r, hj', he]⟩)
      exact mem_union_left _ (mem_filter.mpr ⟨hj, hj'⟩)
    have hc := (card_le_card hu').trans (card_union_le _ _)
    rw [card_univ] at hc
    omega
  exact Comparison.reduce_at hM hcell hv (j := i) hz hl

omit [Fintype τ] in
/-- A nonempty family of guard comparisons. For any measured product
the guard may carry the entire product. The same remainder then works
for every choice of the variable matrix, including full row rank. -/
theorem whole_guard [DecidableEq α] (w : α → F2) (U : Matrix τ α F2)
    (M : Matrix κ ι F2) (V : Matrix τ κ F2) (D : Matrix ι α F2) (d : ℕ) :
    let p : Comparison α α τ α := ⟨w, 0, 0, 1⟩
    let q : Comparison ι κ τ α := ⟨D *ᵥ w, 0, 0, D⟩
    Distinguishes p 1 ∧ p.allowed 1 (fun _ ↦ w) d ∧ p.agrees 1 U (fun _ ↦ w) ∧
      q.agrees M V (fun _ ↦ w) ∧ q.word w = 0 ∧ q.reduces M V (fun _ ↦ w) d w := by
  have hp := whole_product 1 U (1 : Matrix α α F2) w d
  rw [Matrix.one_mulVec] at hp
  have hq := whole_product M V D w d
  refine ⟨?_, hp.1, hp.2.1, hq.2.1, ?_, hq.2.2⟩
  · intro a b hab
    simpa using hab
  · simp [Comparison.word, F2.vec_add_self]

end

end Reliability.Observation
