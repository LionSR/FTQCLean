/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.PeierlsResidual
import FTQCLean.Stabilizer.ProductCodes.HGP.LogicalBasis
import FTQCLean.Stabilizer.Expander.SmallSetFlip.LocalStochasticSet

/-!
# Syndrome decoding on a slice of a hypergraph product

For the product of `A` and `B`, place a binary phase error in column `j`
of the first block. Suppose some word `y` in the kernel of `B` has
`y j = 1`. Contraction with `y` annihilates phase stabilizers, commutes
with the syndrome map, and is a left inverse to placement. It never
increases the weight of a correction.

Compare Tillich and Zémor, arXiv:0903.0566, proof of Lemma 17, where
such a column carries a classical minimum word to a logical operator.
Here errors of every weight and syndrome are allowed. A decoder may
use the entire product block for its correction.
-/

open Finset Matrix SmallSetFlip

namespace ProductSlice

variable {V X W Y : Type*}

/-- Physical coordinates of the hypergraph product with check matrices
`A : X × V` and `B : Y × W`. -/
abbrev Q (V X W Y : Type*) := (V × W) ⊕ (X × Y)

/-- Embed an entire copy of the first classical code. -/
def coord (X Y : Type*) (j : W) : V ↪ Q V X W Y :=
  ⟨fun v => .inl (v, j), fun _ _ h => congrArg Prod.fst (Sum.inl.inj h)⟩

@[simp]
theorem coord_apply (j : W) (v : V) : coord X Y j v = Sum.inl (v, j) := rfl

/-- Place a word on column `j`. -/
abbrev place [DecidableEq W] (X Y : Type*) (j : W) (f : V → F2) : Q V X W Y → F2 :=
  hgpLogicalZ X Y f j

/-- Contract the first block with a word in the second code. -/
def project [Fintype W] (y : W → F2) (e : Q V X W Y → F2) (v : V) :=
  ∑ j, e (.inl (v, j)) * y j

theorem project_add [Fintype W] (y : W → F2) (e f : Q V X W Y → F2) :
    project y (e + f) = project y e + project y f := by
  funext v
  simp only [project, Pi.add_apply, add_mul, sum_add_distrib]

theorem project_place [Fintype W] [DecidableEq W] (X Y : Type*) {j : W} {y : W → F2}
    (hj : y j = 1) (f : V → F2) : project y (place X Y j f) = f := by
  funext v
  simp [project, place, hgpLogicalZ, ite_mul, hj]

theorem place_indicator [DecidableEq V] [DecidableEq W] [DecidableEq X] [DecidableEq Y]
    (j : W) (D : Finset V) :
    place X Y j (F2.indicator D) = F2.indicator (D.map (coord X Y j)) := by
  funext q
  rcases q with ⟨v, i⟩ | z
  · by_cases h : i = j
    · subst i
      simp [place, hgpLogicalZ, mem_map]
    · simp [place, hgpLogicalZ, mem_map, h, Ne.symm h]
  · simp [place, hgpLogicalZ, mem_map]

section Embed

variable [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] {p : ℝ}
  {ρ : Finset V → ℝ}

/-- Push a law forward along an injection of the physical sites. -/
noncomputable def push (e : V ↪ W) (ρ : Finset V → ℝ) (T : Finset W) : ℝ :=
  ∑ D with D.map e = T, ρ D

omit [DecidableEq V] in
theorem push_event (e : V ↪ W) (ρ : Finset V → ℝ) (P : Finset W → Prop) [DecidablePred P] :
    ∑ E with P E, push e ρ E = ∑ D with P (D.map e), ρ D :=
  (sum_filter_eq_sum_fiber ρ (fun D => D.map e) P).symm

/-- Any injection preserves the local stochastic rate. -/
theorem push_ls (e : V ↪ W) (hp : 0 ≤ p) (hρ : IsLocalStochastic ρ fun _ => p) :
    IsLocalStochastic (push e ρ) (fun _ => p) := by
  classical
  refine IsLocalStochasticSet.isLocalStochastic hρ.nonneg hρ.sum_eq_one
    (X := fun D => D.map e) (fun T => ?_)
  by_cases hs : ∀ y ∈ T, y ∈ Set.range e
  · have hcard : #(T.preimage e e.injective.injOn) = #T := by
      rw [card_preimage, filter_true_of_mem hs]
    have hb := hρ.sum_superset_le (T.preimage e e.injective.injOn)
    rw [prod_const, hcard] at hb
    refine (sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hρ.nonneg D)).trans hb
    intro D hD
    exact mem_filter.mpr ⟨mem_univ _, fun i hi => (mem_map' e).mp
      ((mem_filter.mp hD).2 (mem_preimage.mp hi))⟩
  · refine (sum_eq_zero (fun D hD => ?_)).le.trans (pow_nonneg hp _)
    apply (hs _).elim
    intro y hy
    obtain ⟨i, _, hi⟩ := mem_map.mp ((mem_filter.mp hD).2 hy)
    exact ⟨i, hi⟩

end Embed

variable [Fintype V] [Fintype X] [Fintype W] [Fintype Y]

theorem weight_place [DecidableEq W] (X Y : Type*) [Fintype X] [Fintype Y]
    (j : W) (f : V → F2) :
    hammingNorm (place X Y j f) = hammingNorm f := by
  classical
  conv_lhs => rw [← F2.indicator_support f, place_indicator, F2.hammingNorm_indicator, card_map]
  exact F2.card_support f

/-- The contraction cannot increase the support size, even on a word
with both blocks occupied. -/
theorem weight_project (y : W → F2) (e : Q V X W Y → F2) :
    hammingNorm (project y e) ≤ hammingNorm e := by
  simp only [hammingNorm, card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type]
  refine le_add_right (sum_le_sum fun v _ => ?_)
  split
  next hv =>
    obtain ⟨j, _, hj⟩ := exists_ne_zero_of_sum_ne_zero hv
    simpa only [ite_eq_left (left_ne_zero_of_mul hj)] using single_le_sum
      (f := fun j => if e (.inl (v, j)) ≠ 0 then 1 else 0) (fun _ _ => Nat.zero_le _) (mem_univ j)
  next => exact Nat.zero_le _

variable [DecidableEq X] [DecidableEq W] (A : Matrix X V F2) (B : Matrix Y W F2)

theorem syndrome (e : Q V X W Y → F2) (x : X) (j : W) :
    (hgpHX A B *ᵥ e) (x, j) =
      (∑ v, A x v * e (.inl (v, j))) + ∑ i, B i j * e (.inr (x, i)) := by
  simp only [mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, hgpHX_apply_inl,
    hgpHX_apply_inr, ite_mul, zero_mul, Fintype.sum_ite_eq]
  congr 1
  rw [sum_comm]
  simp

theorem syndrome_place (j : W) (f : V → F2) :
    hgpHX A B *ᵥ place X Y j f = CSSCode.placeColumn j (A *ᵥ f) := by
  funext ⟨x, i⟩
  rw [syndrome]
  by_cases h : i = j <;> simp [place, hgpLogicalZ, CSSCode.placeColumn, h, mulVec, dotProduct]

theorem syndrome_project {y : W → F2} (hy : B *ᵥ y = 0) (e : Q V X W Y → F2) (x : X) :
    (A *ᵥ project y e) x = ∑ j, (hgpHX A B *ᵥ e) (x, j) * y j := by
  have hr (i : Y) : ∑ j, B i j * y j = 0 := congrFun hy i
  have hz : ∑ j, (∑ i, B i j * e (.inr (x, i))) * y j = 0 := by
    simp only [sum_mul]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    simp_rw [mul_right_comm (B i _) _ (y _)]
    rw [← sum_mul, hr, zero_mul]
  simp only [syndrome, add_mul, sum_add_distrib, hz, add_zero]
  simp only [sum_mul]
  rw [sum_comm (s := (univ : Finset W))]
  simp [mulVec, dotProduct, project, mul_sum, mul_assoc]

variable [DecidableEq V] [DecidableEq Y]

/-- The contraction kills every `Z` stabilizer. -/
theorem project_zero {y : W → F2} (hy : B *ᵥ y = 0) {e : Q V X W Y → F2}
    (he : e ∈ (CSSCode.hgp A B).C_Z) : project y e = 0 := by
  change e ∈ LinearCode.ofGenerator (hgpHZ A B) at he
  obtain ⟨c, rfl⟩ := LinearCode.mem_ofGenerator.mp he
  funext v
  have h (j : W) : (c ᵥ* hgpHZ A B) (.inl (v, j)) = ∑ i, c (v, i) * B i j := by
    simp only [vecMul, dotProduct, Fintype.sum_prod_type, hgpHZ_apply_inl, mul_ite, mul_zero]
    rw [sum_comm]
    simp
  simp only [project, h, sum_mul, mul_assoc, Pi.zero_apply]
  rw [sum_comm]
  refine sum_eq_zero fun i _ => ?_
  rw [← mul_sum, show ∑ j, B i j * y j = 0 from congrFun hy i, mul_zero]

/-- Classical syndrome task. We compare the entire decoded word. -/
def classicalProblem (A : Matrix X V F2) : DistProblem X Unit V := ⟨A, 0⟩

/-- Full phase-decoding task for the hypergraph product. -/
noncomputable abbrev phaseProblem (A : Matrix X V F2) (B : Matrix Y W F2) :=
  (CSSCode.hgp A B).zDistProblem (hgpHX A B)

variable {A B} {j : W} {y : W → F2}

/-- Read off a classical correction from an arbitrary quantum phase decoder. -/
noncomputable def induced (j : W) (y : W → F2) (dec : Decoder (phaseProblem A B)) :
    Decoder (classicalProblem A) where
  decode s := project y (dec.decode (CSSCode.placeColumn j s))

theorem induced_consistent (hy : B *ᵥ y = 0) (hj : y j = 1)
    {dec : Decoder (phaseProblem A B)} (hd : dec.IsConsistent) :
    (induced j y dec).IsConsistent := by
  intro f
  have he : hgpHX A B *ᵥ dec.decode (hgpHX A B *ᵥ place X Y j f) =
      hgpHX A B *ᵥ place X Y j f := hd (place X Y j f)
  rw [syndrome_place] at he
  funext x
  change (A *ᵥ project y (dec.decode (CSSCode.placeColumn j (A *ᵥ f)))) x = (A *ᵥ f) x
  rw [syndrome_project A B hy, he]
  simp [CSSCode.placeColumn, ite_mul, hj]

/-- **Exact preservation of minimum weight.** The lifted syndrome has
the same minimum cost as the classical syndrome. Every minimizer in
the product projects to a minimizer for `A`. -/
theorem induced_minWeight (hy : B *ᵥ y = 0) (hj : y j = 1)
    {dec : Decoder (phaseProblem A B)} (hd : dec.IsMinWeight) :
    (induced j y dec).IsMinWeight := by
  refine ⟨induced_consistent hy hj hd.1, ?_⟩
  intro f e he
  change A *ᵥ e = A *ᵥ f at he
  have hs : hgpHX A B *ᵥ place X Y j e = hgpHX A B *ᵥ place X Y j f := by
    rw [syndrome_place, syndrome_place, he]
  have hh : hammingNorm (dec.decode (hgpHX A B *ᵥ place X Y j f)) ≤
      hammingNorm (place X Y j e) := hd.2 (place X Y j f) (place X Y j e) hs
  rw [syndrome_place, weight_place] at hh
  exact (weight_project y _).trans hh

theorem minWeight_eq (hy : B *ᵥ y = 0) (hj : y j = 1)
    {dec : Decoder (phaseProblem A B)} (hd : dec.IsMinWeight)
    {d : Decoder (classicalProblem A)} (hd' : d.IsMinWeight) (f : V → F2) :
    hammingNorm (dec.decode (CSSCode.placeColumn j (A *ᵥ f))) =
      hammingNorm (d.decode (A *ᵥ f)) := by
  have hmin := induced_minWeight hy hj hd
  have hs : hgpHX A B *ᵥ place X Y j (d.decode (A *ᵥ f)) = hgpHX A B *ᵥ place X Y j f := by
    rw [syndrome_place, syndrome_place, show A *ᵥ d.decode (A *ᵥ f) = A *ᵥ f from hd'.1 f]
  have hh : hammingNorm (dec.decode (hgpHX A B *ᵥ place X Y j f)) ≤
      hammingNorm (place X Y j (d.decode (A *ᵥ f))) := hd.2 (place X Y j f) _ hs
  rw [syndrome_place, weight_place] at hh
  refine le_antisymm hh ?_
  exact (hd'.2 f ((induced j y dec).decode (A *ᵥ f)) (hmin.1 f)).trans (weight_project y _)

/-- If the residual is logically trivial, the classical word is recovered
exactly, including any degenerate freedom in the choice of correction. -/
theorem exact_of_success (hy : B *ᵥ y = 0) (hj : y j = 1)
    (dec : Decoder (phaseProblem A B)) (D : Finset V)
    (hs : (phaseProblem A B).L *ᵥ dec.residualOfSet (D.map (coord X Y j)) = 0) :
    (induced j y dec).decode (A *ᵥ F2.indicator D) = F2.indicator D := by
  have h := project_zero A B hy (((CSSCode.hgp A B).zDistProblem_L_mulVec_eq_zero_iff
    (hgpHX A B) _).mp hs)
  rw [Decoder.residualOfSet, ← place_indicator, project_add, project_place X Y hj,
    show (phaseProblem A B).H = hgpHX A B from rfl, syndrome_place, add_comm] at h
  exact (add_eq_zero_iff_eq_neg.mp h).trans (funext fun _ => F2.neg_eq _)

/-- Decode the selected column and ignore all other syndrome entries.
This rule can be completed arbitrarily off the slice. -/
noncomputable def fromClassical (A : Matrix X V F2) (B : Matrix Y W F2) (j : W)
    (δ : (X → F2) → V → F2) : Decoder (phaseProblem A B) where
  decode s := place X Y j (δ fun i => s (i, j))

theorem success_iff (hy : B *ᵥ y = 0) (hj : y j = 1)
    (δ : (X → F2) → V → F2) (D : Finset V) :
    (phaseProblem A B).L *ᵥ (fromClassical A B j δ).residualOfSet (D.map (coord X Y j)) = 0 ↔
      δ (A *ᵥ F2.indicator D) = F2.indicator D := by
  have hl (s : X → F2) : (fun i => CSSCode.placeColumn j s (i, j)) = s :=
      by funext i; simp [CSSCode.placeColumn]
  constructor
  · intro hs
    have he := exact_of_success hy hj (fromClassical A B j δ) D hs
    simpa only [induced, fromClassical, hl, project_place X Y hj] using he
  · intro he
    rw [Decoder.residualOfSet, ← place_indicator, show (phaseProblem A B).H = hgpHX A B from rfl,
      syndrome_place]
    simp only [fromClassical, hl, he, F2.vec_add_self, mulVec_zero]

/-- The probability of failing to correct a phase error modulo the
full stabilizer space of a CSS code. -/
noncomputable def failure (dec : Decoder (phaseProblem A B)) (ρ : Finset (Q V X W Y) → ℝ) : ℝ :=
  ∑ F with (phaseProblem A B).L *ᵥ dec.residualOfSet F ≠ 0, ρ F

theorem induced_le (hy : B *ᵥ y = 0) (hj : y j = 1)
    {ρ : Finset V → ℝ} (hρ : ∀ D, 0 ≤ ρ D) (dec : Decoder (phaseProblem A B)) :
    ∑ D with (induced j y dec).decode (A *ᵥ F2.indicator D) ≠ F2.indicator D, ρ D ≤
      failure dec (push (coord X Y j) ρ) := by
  rw [failure, push_event]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hρ D)
  exact fun D hD => mem_filter.mpr ⟨mem_univ _, fun hs =>
    (mem_filter.mp hD).2 (exact_of_success hy hj dec D hs)⟩

/-- **Exact equality of the two optimal decoding risks.** A phase-error
law on the slice can be decoded modulo HGP stabilizers with error at
most `ε` precisely when the original fault word can be inferred from
its classical syndrome with error at most `ε`. No rank assumption on
either matrix is needed. -/
theorem recoverable_iff (A : Matrix X V F2) (hy : B *ᵥ y = 0) (hj : y j = 1)
    {ρ : Finset V → ℝ} (hρ : ∀ D, 0 ≤ ρ D) (ε : ℝ) :
    (∃ dec : Decoder (phaseProblem A B), failure dec (push (coord X Y j) ρ) ≤ ε) ↔
    ∃ δ : (X → F2) → V → F2, (∑ D with δ (A *ᵥ F2.indicator D) ≠ F2.indicator D, ρ D) ≤ ε := by
  constructor
  · rintro ⟨dec, hd⟩
    exact ⟨_, (induced_le hy hj hρ dec).trans hd⟩
  · rintro ⟨δ, hδ⟩
    refine ⟨fromClassical A B j δ, ?_⟩
    rw [failure, push_event]
    simpa only [ne_eq, success_iff hy hj] using hδ

end ProductSlice
