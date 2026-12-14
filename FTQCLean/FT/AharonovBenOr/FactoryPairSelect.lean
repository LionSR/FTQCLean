/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.InformationTheory.Hamming

/-!
# Disjoint-reserve selection for two target-factory faults

The primary factories are compared in the syndrome of the component that
kicks into the data, before either primary or reserve couples to the data.
Acceptance identifies the two physical perturbations in a separated ball.
Rejection spends at least one charge in the discarded pair. Neither argument
requires independent probabilities or independently sampled branch amplitudes.

This is a deterministic contract on verified branch transcripts. It does not
assert that the existing computational-basis membership readout observes the
conjugate component, or that a faulty syndrome measurement is reliable.
-/

namespace FTQCLean.AharonovBenOr.FactoryPairSelect

variable {I A S : Type*}

section Support

variable [Fintype I] [DecidableEq A] [Zero A]

/-- The nonzero physical coordinates of the frame component. -/
def siteSet (x : I → A) : Finset I :=
  Finset.univ.filter fun i => x i ≠ 0

@[simp]
theorem mem_siteSet {x : I → A} {i : I} : i ∈ siteSet x ↔ x i ≠ 0 := by
  simp [siteSet]

@[simp]
theorem siteSet_zero : siteSet (0 : I → A) = ∅ := by
  ext i
  simp

/-- Local combinations of two equal words cannot create new sites. -/
theorem diagonal_sites (combine : I → A → A → A)
    (hz : ∀ i, combine i 0 0 = 0) (x : I → A) :
    siteSet (fun i => combine i (x i) (x i)) ⊆ siteSet x := by
  intro i hi
  rw [mem_siteSet] at hi ⊢
  intro h
  exact hi (by rw [h, hz])

variable [DecidableEq I]

/-- Different component values can contribute at no more than the union
of the two site sets. -/
theorem combine_sites (combine : I → A → A → A)
    (hz : ∀ i, combine i 0 0 = 0) (x y : I → A) :
    siteSet (fun i => combine i (x i) (y i)) ⊆ siteSet x ∪ siteSet y := by
  intro i hi
  by_contra hn
  simp only [Finset.mem_union, mem_siteSet, not_or, not_not] at hn
  exact (mem_siteSet.mp hi) (by rw [hn.1, hn.2, hz])

omit [DecidableEq I] in
/-- The union bound is deterministic and interprets two charges at a
common site as at most one resulting error. -/
theorem combine_weight_le (combine : I → A → A → A)
    (hz : ∀ i, combine i 0 0 = 0) (x y : I → A) :
    hammingNorm (fun i => combine i (x i) (y i)) ≤ hammingNorm x + hammingNorm y := by
  classical
  exact (Finset.card_le_card (combine_sites combine hz x y)).trans (Finset.card_union_le _ _)

end Support

section DistanceCertificate

variable [Fintype I] [DecidableEq I] [DecidableEq A] [AddGroup A] [AddGroup S]

/-- A check that separates all one-site syndromes rules out a nonzero
kernel word on at most two sites, even when both faults hit one factory.
The finite check runs over two sites and two amplitudes, not over all words. -/
theorem kernel_two_sites_of_single_separation (syndrome : (I → A) →+ S)
    (separated : ∀ (i j : I) (a b : A),
      syndrome (Pi.single i a) = syndrome (Pi.single j b) →
        (Pi.single i a : I → A) = Pi.single j b)
    {x : I → A} (hz : syndrome x = 0) (hw : hammingNorm x ≤ 2) : x = 0 := by
  by_cases h0 : hammingNorm x = 0
  · exact hammingNorm_eq_zero.mp h0
  by_cases h1 : hammingNorm x = 1
  · obtain ⟨i, h⟩ := Finset.card_eq_one.mp h1
    have hs : (Pi.single i (x i) : I → A) = x := by
      funext t
      by_cases ht : t = i
      · subst t
        exact Pi.single_eq_same (M := fun _ : I => A) i (x i)
      · rw [Pi.single_eq_of_ne ht]
        by_contra ht0
        have hm : t ∈ siteSet x := mem_siteSet.mpr (Ne.symm ht0)
        exact ht (Finset.mem_singleton.mp (h ▸ hm))
    have he := separated i i (x i) 0 (by rw [hs, Pi.single_zero, hz, map_zero])
    simpa only [hs, Pi.single_zero] using he
  have h2 : hammingNorm x = 2 := by omega
  obtain ⟨i, j, hij, h⟩ := Finset.card_eq_two.mp h2
  have hs : (Pi.single i (x i) : I → A) - Pi.single j (-x j) = x := by
    funext t
    by_cases hti : t = i
    · subst t
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij, sub_zero]
    by_cases htj : t = j
    · subst t
      simp only [Pi.sub_apply, Pi.single_eq_same, Pi.single_eq_of_ne hij.symm, zero_sub, neg_neg]
    simp only [Pi.sub_apply, Pi.single_eq_of_ne hti, Pi.single_eq_of_ne htj, sub_zero]
    by_contra ht0
    have hm : t ∈ siteSet x := mem_siteSet.mpr (Ne.symm ht0)
    have hmem : t ∈ ({i, j} : Finset I) := h ▸ hm
    simp [hti, htj] at hmem
  have he : syndrome (Pi.single i (x i)) = syndrome (Pi.single j (-x j)) := by
    apply sub_eq_zero.mp
    rw [← map_sub, hs, hz]
  rw [← hs, separated i j (x i) (-x j) he, sub_self]

end DistanceCertificate

section TwoMomentCheck

variable [Fintype I] [Field A]

/-- Two weighted parity checks. The column at site `i` has slope
`nodes i`. The two rows need not be normalized. -/
def twoMomentSyndrome (nodes weights : I → A) : (I → A) →+ (A × A) where
  toFun x := (∑ i, weights i * x i, ∑ i, weights i * x i * nodes i)
  map_zero' := by simp
  map_add' x y := by
    simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
    rfl

variable [DecidableEq I]

/-- The measured column includes its physical amplitude, in both rows. -/
theorem twoMoment_single (nodes weights : I → A) (i : I) (a : A) :
    twoMomentSyndrome nodes weights (Pi.single i a) =
      (weights i * a, weights i * a * nodes i) := by
  simp [twoMomentSyndrome, Pi.single_apply, mul_ite, ite_mul]

/-- Distinct slopes and nonzero column weights distinguish single-site
faults. The zero syndrome is handled explicitly, not assigned a slope. -/
theorem twoMoment_single_separation (nodes weights : I → A) (hα : Function.Injective nodes)
    (hw : ∀ i, weights i ≠ 0) (i j : I) (a b : A)
    (he : twoMomentSyndrome nodes weights (Pi.single i a) =
      twoMomentSyndrome nodes weights (Pi.single j b)) :
    (Pi.single i a : I → A) = Pi.single j b := by
  rw [twoMoment_single, twoMoment_single] at he
  have h₁ : weights i * a = weights j * b := congrArg Prod.fst he
  have h₂ : weights i * a * nodes i = weights j * b * nodes j := congrArg Prod.snd he
  by_cases ha : a = 0
  · have hb : b = 0 := by
      have hh : weights j * b = 0 := by simpa [ha] using h₁.symm
      exact (mul_eq_zero.mp hh).resolve_left (hw j)
    simp [ha, hb]
  · have hij : i = j := by
      apply hα
      apply mul_left_cancel₀ (mul_ne_zero (hw i) ha)
      rw [← h₁] at h₂
      exact h₂
    subst j
    rw [mul_left_cancel₀ (hw i) h₁]

end TwoMomentCheck

section Select

variable [Fintype I] [DecidableEq A] [AddGroup A] [AddGroup S]

/-- If the syndrome map has no nonzero kernel word of weight at most
`B`, it separates any pair whose total support costs at most `B`. -/
theorem eq_of_syndrome_eq_of_weight_add_le (syndrome : (I → A) →+ S) {B : ℕ}
    (separated : ∀ x, syndrome x = 0 → hammingNorm x ≤ B → x = 0)
    {x y : I → A} (h : syndrome x = syndrome y) (hB : hammingNorm x + hammingNorm y ≤ B) :
    x = y := by
  have hsub : hammingNorm (x - y) ≤ hammingNorm x + hammingNorm y :=
    combine_weight_le (fun _ a b => a - b) (fun _ => sub_self 0) x y
  exact sub_eq_zero.mp (separated (x - y) (by simp [map_sub, h]) (hsub.trans hB))

variable [DecidableEq S]

/-- The selector looks only at the two primary reports. The reserve
pair has disjoint preparation and no role in this decision. -/
def usePrimary (r₀ r₁ : S) : Bool := decide (r₀ = r₁)

/-- The selected combined perturbation. An ideal selector routes just
one pair; the discarded pair must not already have touched the data. -/
def selectKick (r₀ r₁ : S) (combine : I → A → A → A) (a b c d : I → A) : I → A :=
  if usePrimary r₀ r₁ then fun i => combine i (a i) (b i)
  else fun i => combine i (c i) (d i)

omit [Fintype I] [DecidableEq A] in
/-- The observed reports may share an arbitrary baseline, not known
to the selector. Equality is nevertheless equality of the two kick
syndromes, by cancellation. -/
theorem report_agreement_iff (syndrome : (I → A) →+ S)
    (baseline : S) (a b : I → A) :
    usePrimary (baseline + syndrome a) (baseline + syndrome b) = true ↔
      syndrome a = syndrome b := by
  simp [usePrimary]

/-- Exact bookkeeping for an arbitrary shared deterministic fault
budget. On primary acceptance the selected support is contained in the
intersection of equal primary supports (hence bounded by both charges).
On rejection at least one charge is spent before selecting the reserve. -/
theorem selectKick_branch_budget (syndrome : (I → A) →+ S) {B : ℕ}
    (separated : ∀ x, syndrome x = 0 → hammingNorm x ≤ B → x = 0)
    (combine : I → A → A → A) (hz : ∀ i, combine i 0 0 = 0)
    (a b c d : I → A) {fa fb fc fd : ℕ}
    (ha : hammingNorm a ≤ fa) (hb : hammingNorm b ≤ fb)
    (hc : hammingNorm c ≤ fc) (hd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ B)
    (baseline : S) :
    let r₀ := baseline + syndrome a
    let r₁ := baseline + syndrome b
    let k := selectKick r₀ r₁ combine a b c d
    if usePrimary r₀ r₁ then
      a = b ∧ hammingNorm k ≤ min fa fb
    else
      0 < fa + fb ∧ hammingNorm k ≤ B - 1 := by
  dsimp only
  split_ifs with h
  · have he : a = b := eq_of_syndrome_eq_of_weight_add_le syndrome separated
      ((report_agreement_iff syndrome baseline a b).mp h) (by omega)
    refine ⟨he, ?_⟩
    rw [selectKick, ite_eq_left h, ← he]
    have hw : hammingNorm (fun i => combine i (a i) (a i)) ≤ hammingNorm a :=
      Finset.card_le_card (diagonal_sites combine hz a)
    exact le_min (hw.trans ha) (hw.trans (by simpa only [he] using hb))
  · have hp : 0 < fa + fb := by
      by_contra hn
      have hza : a = 0 := hammingNorm_eq_zero.mp (by omega)
      have hzb : b = 0 := hammingNorm_eq_zero.mp (by omega)
      exact h (by simp [hza, hzb, usePrimary])
    rw [selectKick, ite_eq_right h]
    exact ⟨hp, (combine_weight_le combine hz c d).trans (by omega)⟩

/-- At most two charges across four disjoint factories leave at most
one physical site of kick, in every accepted or fallback branch. This
also handles concentrated faults if the stated weight bounds include
that case. No conditional probability is involved. -/
theorem selectKick_two_faults (syndrome : (I → A) →+ S)
    (separated : ∀ x, syndrome x = 0 → hammingNorm x ≤ 2 → x = 0)
    (combine : I → A → A → A) (hz : ∀ i, combine i 0 0 = 0)
    (a b c d : I → A) {fa fb fc fd : ℕ}
    (ha : hammingNorm a ≤ fa) (hb : hammingNorm b ≤ fb)
    (hc : hammingNorm c ≤ fc) (hd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ 2)
    (baseline : S) :
    hammingNorm (selectKick (baseline + syndrome a) (baseline + syndrome b)
      combine a b c d) ≤ 1 := by
  have hh := selectKick_branch_budget syndrome separated combine hz a b c d ha hb hc hd
    budget baseline
  dsimp only at hh
  split_ifs at hh
  · exact hh.2.trans (by omega)
  · exact hh.2

/-- Raw readouts are allowed to carry different codewords. The only
required relation to the actual kicking components is that after
subtracting them the two reported syndromes have a common baseline. -/
theorem selectKick_two_faults_of_raw (syndrome : (I → A) →+ S)
    (separated : ∀ x, syndrome x = 0 → hammingNorm x ≤ 2 → x = 0)
    (combine : I → A → A → A) (hz : ∀ i, combine i 0 0 = 0)
    (a b c d r₀ r₁ : I → A) {fa fb fc fd : ℕ}
    (ha : hammingNorm a ≤ fa) (hb : hammingNorm b ≤ fb)
    (hc : hammingNorm c ≤ fc) (hd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ 2)
    (raw : syndrome (r₀ - a) = syndrome (r₁ - b)) :
    hammingNorm (selectKick (syndrome r₀) (syndrome r₁) combine a b c d) ≤ 1 := by
  have ea : syndrome r₀ = syndrome (r₀ - a) + syndrome a := by
    rw [map_sub, sub_add_cancel]
  have eb : syndrome r₁ = syndrome (r₀ - a) + syndrome b := by
    rw [raw, map_sub, sub_add_cancel]
  rw [ea, eb]
  exact selectKick_two_faults syndrome separated combine hz a b c d ha hb hc hd budget _

end Select

end FTQCLean.AharonovBenOr.FactoryPairSelect
