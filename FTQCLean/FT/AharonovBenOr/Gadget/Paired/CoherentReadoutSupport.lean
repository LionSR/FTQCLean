/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.ReadoutInstrument

/-!
# Termwise coordinate support for coherent terminal readout

An arbitrary coherent term may couple dirty coordinates and retained
work. The entire sum need not admit one small influence set.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)

noncomputable section

/-- A physical readout term has no amplitude to change a symbol
outside its influence set, on either block. -/
def ReadoutCopyOutside (D : Finset I) (M : Matrix W W ℂ) : Prop :=
  ∀ raw input, M raw input ≠ 0 →
    ∀ j i, i ∉ D → raw (j, i) = input (j, i)

omit [Fintype I] [DecidableEq I] [Fact p.Prime] in
theorem readoutCopyOutside_mono {D E : Finset I} {M : Matrix W W ℂ}
    (hDE : D ⊆ E) (hM : ReadoutCopyOutside D M) :
    ReadoutCopyOutside E M :=
  fun raw input hn j i hi => hM raw input hn j i fun h => hi (hDE h)

omit [DecidableEq I] [Fact p.Prime] in
theorem readoutCopyOutside_one :
    ReadoutCopyOutside (I := I) (p := p) ∅ (1 : Matrix W W ℂ) := by
  classical
  intro raw input hn j i _
  have h : raw = input := by
    by_contra hh
    exact hn (Matrix.one_apply_ne hh)
  rw [h]

/-- Consecutive operations within one term can change symbols in
either of their footprints. This is different from summing coherent
terms with unrelated footprints. -/
theorem readoutCopyOutside_mul {D E : Finset I} {M N : Matrix W W ℂ}
    (hM : ReadoutCopyOutside D M) (hN : ReadoutCopyOutside E N) :
    ReadoutCopyOutside (D ∪ E) (M * N) := by
  intro raw input hn j i hi
  by_contra hdiff
  apply hn
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro mid _
  by_cases hm : M raw mid = 0
  · simp [hm]
  by_cases hNzero : N mid input = 0
  · simp [hNzero]
  exact (hdiff ((hM raw mid hm j i (fun h => hi (mem_union_left E h))).trans
    (hN mid input hNzero j i (fun h => hi (mem_union_right D h))))).elim

omit [DecidableEq I] [Fact p.Prime] in
/-- A product of per-port operations with diagonal clean factors
copies each clean symbol. The entry may still accrue a phase. -/
theorem readoutCopyOutside_port_product (D : Finset I)
    (F : Wire I → Matrix (ZMod p) (ZMod p) ℂ)
    (hF : ∀ j i, i ∉ D → ∀ u v, u ≠ v → F (j, i) u v = 0) :
    ReadoutCopyOutside D (fun raw input => ∏ w, F w (raw w) (input w)) := by
  intro raw input hn j i hi
  by_contra h
  exact hn (Finset.prod_eq_zero (mem_univ (j, i)) (hF j i hi _ _ h))

/-- The polynomial code restricted to its computational-basis
coordinates; the row index is the addressed physical word pair. -/
def readoutCode (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) : Matrix W Q ℂ :=
  fun w q =>
    polynomialLabelKet α hα d q.1 (fun i => w (none, i)) *
    polynomialLabelKet α hα d q.2 (fun i => w (some (), i))

/-- The destructive decoder distinguishes the disjoint logical
fibres; the shifted zero-label state is normalized in each fibre. -/
theorem polynomialLabelKet_gram
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) (a b : ZMod p) :
    (∑ w : U, star (polynomialLabelKet α hα d a w) * polynomialLabelKet α hα d b w) =
      if a = b then 1 else 0 := by
  classical
  by_cases hh : a = b
  · subst b
    simpa only [polynomialLabelKet, eq_self, ite_true] using
      shiftedSyndromeTarget_normalized (zeroLabelCode α hα d) (fun _ => a)
  · simp only [hh, ite_false]
    apply sum_eq_zero
    intro w _
    by_cases ha : polynomialLabelKet α hα d a w = 0
    · simp [ha]
    by_cases hb : polynomialLabelKet α hα d b w = 0
    · simp [hb]
    have h0 := readoutDistance_of_support α hi hd (D := ∅) (e := 0)
      (by simp [wordSupport]) (by simp)
    have h₁ := polynomialReadLabel_of_error α hi hα hd ha h0
    have h₂ := polynomialReadLabel_of_error α hi hα hd hb h0
    exact (hh (h₁.symm.trans h₂)).elim

/-- The addressed polynomial-code embedding needs no external
normalization certificate. -/
theorem readoutCode_isometry
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) :
    (readoutCode α hα d)ᴴ * readoutCode α hα d = 1 := by
  classical
  ext a b
  rw [Matrix.mul_apply, ← Equiv.sum_comp wireWordsEquiv, Fintype.sum_prod_type]
  let g (j k : ZMod p) (w : U) :=
    star (polynomialLabelKet α hα d j w) * polynomialLabelKet α hα d k w
  calc
    _ = ∑ u : U, ∑ v : U, g a.1 b.1 u * g a.2 b.2 v := by
      apply sum_congr rfl
      intro u _
      apply sum_congr rfl
      intro v _
      change star (polynomialLabelKet α hα d a.1 u * polynomialLabelKet α hα d a.2 v) *
        (polynomialLabelKet α hα d b.1 u * polynomialLabelKet α hα d b.2 v) = _
      rw [star_mul]
      dsimp only [g]
      ring
    _ = (∑ u, g a.1 b.1 u) * ∑ v, g a.2 b.2 v := by
      rw [sum_mul]
      apply sum_congr rfl
      intro u _
      rw [mul_sum]
    _ = _ := by
      dsimp only [g]
      rw [polynomialLabelKet_gram α hi hα hd, polynomialLabelKet_gram α hi hα hd]
      by_cases ha : a.1 = b.1 <;> by_cases hb : a.2 = b.2 <;>
        simp [Matrix.one_apply, Prod.ext_iff, ha, hb]

theorem readoutCopyOutside_report_support
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (M : Matrix W W ℂ) (hM : ReadoutCopyOutside D M)
    {raw report : W} (hk : k.weight raw report ≠ 0) (q : Q)
    (hq : q ≠ reportedPairLabel α d report) :
    (M * readoutCode α hα d) raw q = 0 := by
  classical
  rw [Matrix.mul_apply]
  apply sum_eq_zero
  intro input _
  by_cases hm : M raw input = 0
  · simp [hm]
  by_cases hc : readoutCode α hα d input q = 0
  · simp [hc]
  exfalso
  apply hq
  have hdiff (j : Option Unit) :
      wordSupport (fun i => raw (j, i) - input (j, i)) ⊆ D := by
    intro i hi'
    by_contra hn
    have hz := hM raw input hm j i hn
    simp [wordSupport, hz] at hi'
  have he (j : Option Unit) : wordSupport (fun i => report (j, i) - input (j, i)) ⊆ D ∪ E := by
    have hsplit : (fun i => report (j, i) - input (j, i)) =
        (fun i => raw (j, i) - input (j, i)) + (fun i => report (j, i) - raw (j, i)) := by
      funext i
      change _ = (raw (j, i) - input (j, i)) + (report (j, i) - raw (j, i))
      abel
    rw [hsplit]
    exact (wordSupport_add _ _).trans (union_subset_union (hdiff j) (k.support _ _ hk j))
  have hb (j : Option Unit) (v : ZMod p)
      (hv : polynomialLabelKet α hα d v (fun i => input (j, i)) ≠ 0) :
      polynomialReadLabel α d (fun i => report (j, i)) = v := by
    have h := polynomialReadLabel_of_error α hi hα hd hv
      (readoutDistance_of_support α hi hd (he j) hcard)
    have heq : (fun i => input (j, i)) + (fun i => report (j, i) - input (j, i)) =
        fun i => report (j, i) := by
      funext i
      simp
    simpa only [heq] using h
  exact Prod.ext (hb none q.1 (left_ne_zero_of_mul hc)).symm
    (hb (some ()) q.2 (right_ne_zero_of_mul hc)).symm

/-- All coherent terms may share a record. The radius is imposed on
each term before summing, never on the union of different terms. -/
theorem coherentReadoutResponse_support {S J : Type} [Fintype J]
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {E : Finset I}
    (k : PairReportKernel (p := p) E)
    (D : S → J → Finset I) (M : S → J → Matrix W W ℂ)
    (hD : ∀ s j, 2 * (D s j ∪ E).card ≤ Fintype.card I - (d + 1))
    (hM : ∀ s j, ReadoutCopyOutside (D s j) (M s j))
    (s : S) (raw report : W) (hk : k.weight raw report ≠ 0)
    (q : Q) (hq : q ≠ reportedPairLabel α d report) :
    ((∑ j, M s j) * readoutCode α hα d) raw q = 0 := by
  rw [Matrix.sum_mul, Matrix.sum_apply]
  exact sum_eq_zero fun j _ =>
    readoutCopyOutside_report_support α hi hα hd (hD s j) k _ (hM s j) hk q hq

/-- The actual complete physical response is used for normalization;
the individual terms are not positive instruments or independent
fault events. -/
theorem coherentReadout_eq_ideal {R S J : Type} [Fintype S] [Fintype J]
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {E : Finset I}
    (k : PairReportKernel (p := p) E)
    (D : S → J → Finset I) (M : S → J → Matrix W W ℂ)
    (hD : ∀ s j, 2 * (D s j ∪ E).card ≤ Fintype.card I - (d + 1))
    (hM : ∀ s j, ReadoutCopyOutside (D s j) (M s j))
    (hn : ∑ s, (∑ j, M s j)ᴴ * (∑ j, M s j) = 1)
    (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k
      (applyReadoutResponse (fun s => (∑ j, M s j) * readoutCode α hα d) ψ) q =
      idealOutput (fun r => ψ (r, q)) :=
  decodedReferenceBlock_eq_ideal_of_support α d k _
    (coherentReadoutResponse_support α hi hα hd k D M hD hM)
    (readoutBasisComplete_of_encoded_kraus _ (readoutCode_isometry α hi hα hd)
      (fun s => ∑ j, M s j) hn) ψ q

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary
