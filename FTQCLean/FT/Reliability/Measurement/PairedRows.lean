/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Measurement.CellSection
import FTQCLean.FT.Reliability.Measurement.ObservationCount

/-!
# Comparing joint measurements in two registers

The first part treats the opposite basis after a measurement. The error
on pivot j depends on the product indexed by ω j. The two registers must
remove the same product. The common index theorem chooses two compression
matrices simultaneously for a whole list of possible comparisons.

The last part treats the reported signs. The errors in the arguments of
cell parities are zero on selected groups. Local expansion excludes all
disagreements of the possible short data words there.

The hypotheses are equations on binary rows. Deriving these equations
from a measurement circuit is a separate problem.
-/

open Matrix Finset

namespace Reliability.Observation

noncomputable section

/-- Nonpivot, cell, pivot and logical product indices are respectively
ι, κ, τ and α. The data word and the pivot word are canonical coordinates
before adding the pivot terms involving the unknown compression. -/
structure Comparison (ι κ τ α : Type*) where
  data : ι → F2
  cell : κ → F2
  pivot : τ → F2
  list : Matrix ι α F2

variable {ι κ τ α : Type*} [Fintype ι] [Fintype κ] [Fintype α]

namespace Comparison

variable (p : Comparison ι κ τ α) (L : Matrix κ ι F2)
  (U : Matrix τ κ F2) (ω : τ → α → F2)

/-- Data remaining after adding one full logical product. -/
def word (w : α → F2) : ι → F2 := p.data + p.list *ᵥ w

/-- A different logical product may contribute at each pivot. -/
def mask : τ → F2 := fun j ↦ (U *ᵥ (L *ᵥ (p.list *ᵥ ω j))) j

/-- The measured syndrome agrees after the named cell changes. -/
def agrees : Prop :=
  U *ᵥ (L *ᵥ p.data) + (p.pivot + p.mask L U ω) = U *ᵥ p.cell

/-- The argument of the jth compression equation. -/
def argument (j : τ) : κ → F2 := L *ᵥ p.word (ω j) + p.cell

theorem equations :
    p.agrees L U ω ↔ ∀ j, U j ⬝ᵥ p.argument L ω j = p.pivot j := by
  rw [agrees, ← F2.vec_add_eq_zero_iff, funext_iff]
  apply forall_congr'
  intro j
  simp only [argument, word, mulVec_add, dotProduct_add, Pi.add_apply, mask,
    Matrix.mulVec, Pi.zero_apply]
  have shift (a b c d : F2) : a + (b + c) + d = 0 ↔ a + c + d = b := by
    rw [show a + (b + c) + d = a + c + d + b by ac_rfl,
      add_eq_zero_iff_eq_neg, F2.neg_eq]
  exact shift _ _ _ _

/-- The lower bound on syndrome weight is required only for the indicated
long words in the list. -/
def allowed (d : ℕ) : Prop :=
  hammingNorm p.cell ≤ d ∧
  ∀ j, 8 * d < hammingNorm (p.word (ω j)) →
    2 * d < hammingNorm (L *ᵥ p.word (ω j))

/-- The same product makes the data short and clears every pivot. -/
def reduces (d : ℕ) (w : α → F2) : Prop :=
  hammingNorm (p.word w) ≤ 2 * d ∧
    p.pivot + p.mask L U ω = U *ᵥ (L *ᵥ (p.list *ᵥ w))

variable {p L U ω} {d : ℕ}

/-- Only the word at the selected coordinate needs the estimate on long words. -/
theorem reduce_at (h : CellSection.Expands L d) (hc₀ : hammingNorm p.cell ≤ d)
    (hu : p.agrees L U ω) {j : τ} (hj : p.argument L ω j = 0)
    (hl : 8 * d < hammingNorm (p.word (ω j)) →
      2 * d < hammingNorm (L *ᵥ p.word (ω j))) :
    p.reduces L U ω d (ω j) := by
  have ha : L *ᵥ p.word (ω j) = p.cell := F2.vec_add_eq_zero_iff.mp hj
  have hw : hammingNorm (p.word (ω j)) ≤ 8 * d := by
    by_contra! hh
    have hc := hl hh
    rw [ha] at hc
    omega
  constructor
  · have hc := h _ hw
    rw [ha] at hc
    omega
  apply add_left_cancel (a := U *ᵥ (L *ᵥ p.data))
  rw [← mulVec_add, ← mulVec_add]
  exact hu.trans (congrArg (fun w ↦ U *ᵥ w) ha.symm)

theorem reduce (h : CellSection.Expands L d) (hp : p.allowed L ω d)
    (hu : p.agrees L U ω) {j : τ} (hj : p.argument L ω j = 0) :
    p.reduces L U ω d (ω j) :=
  reduce_at h hp.1 hu hj (hp.2 j)

end Comparison

variable {X ι' κ' : Type*} [Fintype ι'] [Fintype κ'] [Fintype τ]

private theorem common_index {a : τ → κ → F2} {b : τ → κ' → F2} {n : ℕ}
    (hn : 2 * n ≤ Fintype.card τ + 1)
    (ha : #(active a) < n) (hb : #(active b) < n) : ∃ j, a j = 0 ∧ b j = 0 := by
  classical
  by_contra! h
  have hc : univ ⊆ active a ∪ active b := by
    intro j _
    by_cases hj : a j = 0
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _, h j hj⟩)
    exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hj⟩)
  have := (card_le_card hc).trans (card_union_le _ _)
  rw [card_univ] at this
  omega

/-- Two matrices working for a prescribed finite list. Passing comparisons
admit a single common product whose removal clears every pivot in both
registers. The registers need not have the same size. -/
theorem paired_rows (s : Finset X) (p : X → Comparison ι κ τ α)
    (q : X → Comparison ι' κ' τ α) (ω : X → τ → α → F2)
    {d n : ℕ} {L : Matrix κ ι F2} {M : Matrix κ' ι' F2}
    (hL : CellSection.Expands L d) (hM : CellSection.Expands M d)
    (hn : 2 * n ≤ Fintype.card τ + 1) (hs : s.card < 2 ^ n) :
    ∃ (U : Matrix τ κ F2) (V : Matrix τ κ' F2), ∀ x ∈ s,
      (p x).allowed L (ω x) d → (q x).allowed M (ω x) d →
      (p x).agrees L U (ω x) → (q x).agrees M V (ω x) →
      ∃ j, (p x).reduces L U (ω x) d (ω x j) ∧ (q x).reduces M V (ω x) d (ω x j) := by
  classical
  have hs' : s.card < Fintype.card F2 ^ n := by rwa [ZMod.card]
  obtain ⟨U, hU⟩ := exists_rows s (fun x ↦ (p x).argument L (ω x))
    (fun x ↦ (p x).pivot) n hs'
  obtain ⟨V, hV⟩ := exists_rows s (fun x ↦ (q x).argument M (ω x))
    (fun x ↦ (q x).pivot) n hs'
  refine ⟨Matrix.of U, Matrix.of V, ?_⟩
  intro x hx hp hq hu hv
  obtain ⟨j, hj, hj'⟩ := common_index hn
    (hU x hx ((Comparison.equations ..).mp hu))
    (hV x hx ((Comparison.equations ..).mp hv))
  exact ⟨j, Comparison.reduce hL hp hu hj, Comparison.reduce hM hq hv hj'⟩

/-- Cells from selected groups and the data in them are supported on the
same side of the partition. No affected cell is on that side. The logical
list has no entries outside these groups. -/
def Selected (L : Matrix κ ι F2) (p : Comparison ι κ τ α) : Prop :=
  ∃ (S : Set ι) (T : Set κ),
    (∀ i j, L i j ≠ 0 → (i ∈ T ↔ j ∈ S)) ∧
    (∀ i ∈ T, p.cell i = 0) ∧ (∀ j ∉ S, ∀ h, p.list j h = 0)

omit [Fintype τ] [Fintype α] in
private theorem selected_zero {d : ℕ} {L : Matrix κ ι F2}
    (hex : CellSection.Expands L d) (p : Comparison ι κ τ α) (hs : Selected L p)
    (hv : hammingNorm p.data ≤ 8 * d) (he : L *ᵥ p.data = p.cell) :
    p.listᵀ *ᵥ p.data = 0 := by
  classical
  obtain ⟨S, T, hst, ht, hS⟩ := hs
  let v : ι → F2 := fun j ↦ if j ∈ S then p.data j else 0
  have hsmall : hammingNorm v ≤ hammingNorm p.data := by
    unfold hammingNorm
    refine card_le_card ?_
    intro j hj
    obtain ⟨hu, hn⟩ := mem_filter.mp hj
    refine mem_filter.mpr ⟨hu, ?_⟩
    exact fun h ↦ hn (by simp [v, h])
  have hzero : L *ᵥ v = 0 := by
    ext i
    by_cases hi : i ∈ T
    · change (L *ᵥ v) i = 0
      rw [← ht i hi, ← he, Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
      apply sum_congr rfl
      intro j _
      by_cases hl : L i j = 0
      · simp [hl]
      simp [v, (hst _ _ hl).mp hi]
    change (L *ᵥ v) i = 0
    rw [Matrix.mulVec, dotProduct]
    apply sum_eq_zero
    intro j _
    by_cases hl : L i j = 0
    · simp [hl]
    have hn : j ∉ S := fun h ↦ hi ((hst _ _ hl).mpr h)
    simp [v, hn]
  have hw := hex v (hsmall.trans hv)
  rw [hzero, hammingNorm_zero] at hw
  have hv0 : v = 0 := hammingNorm_eq_zero.mp (by omega)
  ext a
  change (p.listᵀ *ᵥ p.data) a = 0
  rw [Matrix.mulVec, dotProduct]
  apply sum_eq_zero
  intro j _
  by_cases hj : j ∈ S
  · have hh : p.data j = 0 := by simpa [v, hj] using congrFun hv0 j
    simp [hh]
  simp [hS j hj]

namespace Comparison

/-- The discrepancy after shifting the cell arguments of a report. -/
def syndrome (p : Comparison ι κ τ α) (L : Matrix κ ι F2) (U : Matrix τ κ F2) :
    τ → F2 := U *ᵥ (L *ᵥ p.data + p.cell) + p.pivot

/-- The only extra estimate required outside the expansion range for a
description without any pivot mask. -/
def long (p : Comparison ι κ τ α) (L : Matrix κ ι F2) (d : ℕ) : Prop :=
  8 * d < hammingNorm p.data → hammingNorm p.cell < hammingNorm (L *ᵥ p.data)

end Comparison

omit [Fintype α] in
/-- Simultaneous compression preserving a prescribed logical list on every
selected comparison with zero syndrome. -/
theorem selected_matrix {d : ℕ} {L : Matrix κ ι F2} (hex : CellSection.Expands L d)
    (s : Finset X) (p : X → Comparison ι κ τ α) (hs : s.card < 2 ^ Fintype.card τ) :
    ∃ U : Matrix τ κ F2, ∀ x ∈ s, Selected L (p x) → (p x).long L d →
      (p x).syndrome L U = 0 → (p x).listᵀ *ᵥ (p x).data = 0 := by
  classical
  have hs' : s.card < Fintype.card F2 ^ Fintype.card τ := by rwa [ZMod.card]
  obtain ⟨U, hU⟩ := one_row s (fun x _ ↦ L *ᵥ (p x).data + (p x).cell)
    (fun x ↦ (p x).pivot) hs'
  refine ⟨Matrix.of U, ?_⟩
  intro x hx hsel hlong he
  have ha := F2.vec_add_eq_zero_iff.mp he
  obtain ⟨_, hj⟩ := hU x hx (congrFun ha)
  have hc := F2.vec_add_eq_zero_iff.mp hj
  refine selected_zero hex _ hsel ?_ hc
  by_contra! h
  have hbad := hlong h
  rw [hc] at hbad
  exact (Nat.lt_irrefl _) hbad

/-- The two syndromes and the discrepancy in the logical answers all
contribute to the same scalar report on one row. -/
def joint (p : Comparison ι κ τ α) (q : Comparison ι' κ' τ α)
    (L : Matrix κ ι F2) (M : Matrix κ' ι' F2) (U : Matrix τ κ F2)
    (V : Matrix τ κ' F2) (Δ : α → F2) : τ ⊕ τ ⊕ α → F2 :=
  Sum.elim (p.syndrome L U) (Sum.elim (q.syndrome M V)
    (Δ + p.listᵀ *ᵥ p.data + q.listᵀ *ᵥ q.data))

variable {ρ : Type*} [Fintype ρ]

/-- On each row the arguments of the two registers may have changed.
If the two comparisons use the same arguments for the check and the sign,
one choice of three matrices works for the entire prescribed list. -/
theorem joint_signs {d : ℕ} {L : Matrix κ ι F2} {M : Matrix κ' ι' F2}
    (hL : CellSection.Expands L d) (hM : CellSection.Expands M d)
    (s : Finset X) (p : X → ρ → Comparison ι κ τ α)
    (q : X → ρ → Comparison ι' κ' τ α) (Δ : X → α → F2) (c : X → ρ → F2)
    (hs : s.card * Fintype.card ρ < 2 ^ Fintype.card τ)
    (ht : s.card < 2 ^ Fintype.card ρ) :
    ∃ (U : Matrix τ κ F2) (V : Matrix τ κ' F2) (W : ρ → τ ⊕ τ ⊕ α → F2),
      ∀ x ∈ s,
      (∀ i, Selected L (p x i) ∧ (p x i).long L d) →
      (∀ i, Selected M (q x i) ∧ (q x i).long M d) →
      (∀ i, W i ⬝ᵥ joint (p x i) (q x i) L M U V (Δ x) = c x i) →
      Δ x = 0 := by
  classical
  have hs' : #(s ×ˢ (univ : Finset ρ)) < 2 ^ Fintype.card τ := by simpa using hs
  obtain ⟨U, hU⟩ := selected_matrix hL _ (fun z ↦ p z.1 z.2) hs'
  obtain ⟨V, hV⟩ := selected_matrix hM _ (fun z ↦ q z.1 z.2) hs'
  have ht' : s.card < Fintype.card F2 ^ Fintype.card ρ := by rwa [ZMod.card]
  obtain ⟨W, hW⟩ := one_row s (fun x i ↦ joint (p x i) (q x i) L M U V (Δ x)) c ht'
  refine ⟨U, V, W, ?_⟩
  intro x hx hp hq he
  obtain ⟨i, hi⟩ := hW x hx he
  have hi' : (x, i) ∈ s ×ˢ (univ : Finset ρ) := mem_product.mpr ⟨hx, mem_univ _⟩
  have ha : (p x i).syndrome L U = 0 := funext fun j ↦ congrFun hi (Sum.inl j)
  have hb : (q x i).syndrome M V = 0 :=
    funext fun j ↦ congrFun hi (Sum.inr (Sum.inl j))
  have h₁ := hU _ hi' (hp i).1 (hp i).2 ha
  have h₂ := hV _ hi' (hq i).1 (hq i).2 hb
  have h₃ : Δ x + (p x i).listᵀ *ᵥ (p x i).data + (q x i).listᵀ *ᵥ (q x i).data = 0 :=
    funext fun j ↦ congrFun hi (Sum.inr (Sum.inr j))
  simpa only [h₁, h₂, add_zero] using h₃

omit [Fintype τ] [Fintype ι] [Fintype κ] [Fintype α] in
/-- Nonempty selected groups and arbitrary logical lists are allowed when
the cell changes vanish. -/
theorem selected_all (L : Matrix κ ι F2) (p : Comparison ι κ τ α) (h : p.cell = 0) :
    Selected L p := by
  exact ⟨Set.univ, Set.univ, fun _ _ _ ↦ Iff.rfl, fun i _ ↦ congrFun h i,
    fun j hj ↦ (hj (Set.mem_univ j)).elim⟩

omit [Fintype τ] in
/-- Every full measured product, including products of large weight, passes
the actual compression equations for every matrix when the mask is constant. -/
theorem whole_product (L : Matrix κ ι F2) (U : Matrix τ κ F2) (V : Matrix ι α F2)
    (w : α → F2) (d : ℕ) :
    let p : Comparison ι κ τ α := ⟨V *ᵥ w, 0, 0, V⟩
    p.allowed L (fun _ ↦ w) d ∧ p.agrees L U (fun _ ↦ w) ∧
      p.reduces L U (fun _ ↦ w) d w := by
  have h : (Comparison.mk (V *ᵥ w) 0 0 V).mask L U (fun _ ↦ w) =
      U *ᵥ (L *ᵥ (V *ᵥ w)) := rfl
  simp [Comparison.allowed, Comparison.word, Comparison.agrees,
    Comparison.reduces, F2.vec_add_self, h]

omit [Fintype τ] [Fintype α] in
/-- In a noiseless comparison both syndromes and the sign discrepancy
vanish in all columns, whatever the logical lists. -/
theorem zero_discrepancy (L : Matrix κ ι F2) (M : Matrix κ' ι' F2)
    (U : Matrix τ κ F2) (V : Matrix τ κ' F2)
    (P : Matrix ι α F2) (Q : Matrix ι' α F2) :
    joint ⟨0, 0, 0, P⟩ ⟨0, 0, 0, Q⟩ L M U V 0 = 0 := by
  funext j
  rcases j with j | (j | j) <;> simp [joint, Comparison.syndrome]

end

end Reliability.Observation
