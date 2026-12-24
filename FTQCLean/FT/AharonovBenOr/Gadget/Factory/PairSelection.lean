/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Factory.BranchSupport
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.InformationTheory.Hamming

/-!
# Two target factories with a shared fault budget

Weighted reports for two disjoint factories, and recovery when they have at most two faults in all.
-/

/-!
## Physical boundary recovery for the verified-zero factory

Specialize the initialization column, selected-data delay, and flag
instrument to the actual factory branch. A terminal fault is the only
charged fault in these statements.
-/

section

open Matrix ManyBody

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes (Word)

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]

variable (p : ℕ) [Fact p.Prime] {d : ℕ}

local notation "W" => Word I p

/-- A seed initialization replacement uses the established seed Fourier
case in whichever resource is supplied. The equality before the native
fill is established by seedInitialization_eq. -/
noncomputable def seedInitializationLocation (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (resource : SourceResource ⊕ ProbeResource)
    (j : Fin d) (a : ZMod p → ℂ) : LocatedFault p α ha h₀ e :=
  let K := weightedFourier p 1 * Matrix.of (fun i k : ZMod p => if k = 0 then a i else 0)
  match resource with
  | .inl b => .sourcePreparation b (.seed j) K
  | .inr b => .probePreparation b (.seed j) K

/-- With all earlier locations ideal, every physical selected slice
is a scalar multiple of the clean zero-label state. -/
theorem ideal_complement_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hk : d < Fintype.card I)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    ∃ c : ℂ, (fun x => (elementaryTail p (zeroLabelCode α h₀ d)
      (reedSolomon α (Fintype.card I - d)) t.report (nativeBeforeTail p R α ha h₀ e 0) *ᵥ ψ)
        (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) =
      c • syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup := by
  let C : Set W := zeroLabelCode α h₀ d
  let D : Set W := reedSolomon α (Fintype.card I - d)
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  apply selectedProperty_of_ideal_image p C D (fun a => ∃ c : ℂ, a = c • S)
  · exact ⟨0, (zero_smul ℂ S).symm⟩
  · exact elementaryTail_off_image p C D _ ψ t.report
  · intro s q y other
    let z := PairedReplacement.reject p C D (PairedReplacement.packProbe p q y)
    let v := fun x : W => selectedInput p C D s q y other x
    let A := nativeBeforeTail p R α ha h₀ e 0
    by_cases hf : (fun _ : I => z) = t.report
    · let T := syndromeTarget (reedSolomon α (Fintype.card I - d)).toAddSubgroup
      let c := ψ s.1.1 * S q * T y *
        FactoryProbes.probeProfile p (zeroLabelCode α h₀ d).toAddSubgroup 0 s.1.2 s.2 * S other
      refine ⟨c, ?_⟩
      funext x
      change (elementaryTail p C D t.report A *ᵥ ψ)
        (selectedSourceRecord p C D s q y other x) = _
      rw [elementaryTail_record, ite_eq_left hf, nativeBeforeTail_mulVec_of_lt p α ha h₀ e hk,
        Function.comp_apply, Equiv.apply_symm_apply]
      change complementaryTailKet p α h₀ d 0 ψ (v x) = _
      dsimp [v, selectedInput]
      have hk (a b : W) :
          complementaryTailKet p α h₀ d 0 ψ ((((s, a), b), PairedReplacement.packProbe p q y)) =
            ψ s.1.1 * S a * S q * T y *
              FactoryProbes.probeProfile p (zeroLabelCode α h₀ d).toAddSubgroup 0 s.1.2 s.2 *
                S b := by
        rcases s with ⟨⟨r, w⟩, bank⟩
        rfl
      split_ifs <;> rw [hk] <;> dsimp only [c, T, Pi.smul_apply, smul_eq_mul] <;> ring
    · refine ⟨0, ?_⟩
      funext x
      change (elementaryTail p C D t.report A *ᵥ ψ)
        (selectedSourceRecord p C D s q y other x) = _
      rw [elementaryTail_record, ite_eq_right hf, zero_smul]
      rfl

/-- With all earlier locations ideal, every physical selected slice
is a scalar multiple of the clean zero-label state. -/
theorem ideal_selectedScalar (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1)
    (ψ : R → ℂ) (t : FactoryOutputRecord R I p) :
    let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
    ∃ c : ℂ, (fun x => (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
      (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch x)) = c • S := by
  obtain ⟨a, h⟩ := ideal_complement_selectedScalar p α ha h₀ e (by omega) ψ t
  have hdim : Fintype.card I - d = 2 * d + 1 := by omega
  refine ⟨a, ?_⟩
  simpa only [hdim, nativeFactoryBranch, afterTail, ElementaryReplacement.publishedBranch,
    elementaryTail] using h

/-- A single explicit identity slot on the selected output, with ideal
earlier locations and the ordinary flag readout. -/
theorem selectedIdle_logicalZero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (ψ : R → ℂ) :
    ∃ junk : FactoryOutputRecord R I p → W × W → ℂ,
      ∀ t x z y, correctSlice p α ha h₀ d
        (selectedIdleFault p j K (fun a => (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a))) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (z, y) := by
  classical
  have h (t : FactoryOutputRecord R I p) : ∃ η : W × W → ℂ, ∀ x z y,
      correctSlice p α ha h₀ d
        (selectedIdleFault p j K (fun a => (nativeFactoryBranch p R α ha h₀ e 0 t.report *ᵥ ψ)
          (selectedOutputRow p t.reference t.other t.probes t.bank t.scratch a))) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * η (z, y) := by
    obtain ⟨c, hc⟩ := ideal_selectedScalar p α ha h₀ e hm ψ t
    obtain ⟨η, hη⟩ := selectedIdleFault_corrected p α ha h₀ hm hd j K c
    rw [hc, hη, FactoryProbes.labelZero_eq p α h₀ d]
    exact ⟨η, fun _ _ _ => rfl⟩
  choose junk hjunk using h
  exact ⟨junk, hjunk⟩

/-- The record seen by a terminal readout leaves the flag digits free
and keeps the actual nonflag scratch and the other data block. -/
structure BeforeFlagReadout (R I : Type) [Fintype I] (p : ℕ) [Fact p.Prime] where
  reference : TailReference R I p
  other : Word I p
  probes : PairedReplacement.Probe I p
  work : PairedReplacement.SpareBank I p
  scratch : Word I p

/-- Slice the ideal pre-read amplitude at a candidate old flag word.
Each slice is supplied by the actual factory projector for that word. -/
noncomputable def idealFlagInput (α : W) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0)
    (e : Fin d ↪ I) (ψ : R → ℂ) (f : W) (t : BeforeFlagReadout R I p) : W → ℂ :=
  fun x => (nativeFactoryBranch p R α ha h₀ e 0 f *ᵥ ψ)
    (selectedOutputRow p t.reference t.other t.probes
      ((PairedReplacement.splitFlags p).symm (t.work, f)) t.scratch x)

/-- Replace a single final flag readout, with no earlier fault. The
declared readout may report a different value or keep a live environment
amplitude. The physical data had already been chosen before it acted. -/
theorem flagReadout_logicalZero (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (hm : Fintype.card I = 3 * d + 1) (hd : 2 ≤ d)
    (j : I) (K : Matrix (ZMod p) (ZMod p) ℂ) (ψ : R → ℂ) :
    ∃ junk : (W × BeforeFlagReadout R I p) → W × W → ℂ,
      ∀ t x z y, correctSlice p α ha h₀ d
        (flagReadoutFault p j K (idealFlagInput p α ha h₀ e ψ) t.1 t.2) ((x, z), y) =
        polynomialLabelKet α h₀ d 0 x * junk t (z, y) := by
  classical
  let S := syndromeTarget (zeroLabelCode α h₀ d).toAddSubgroup
  have hs (f : W) (t : BeforeFlagReadout R I p) :
      SelectedSupport p S (idealFlagInput p α ha h₀ e ψ f t) := by
    obtain ⟨c, hc⟩ := ideal_selectedScalar p α ha h₀ e hm ψ
      ⟨f, t.reference, t.other, t.probes, (PairedReplacement.splitFlags p).symm (t.work, f),
        t.scratch⟩
    rw [show idealFlagInput p α ha h₀ e ψ f t = c • S from hc]
    exact SelectedSupport.clean p S c
  choose E hE he using hs
  apply corrected_records p α ha h₀ hm hd
  intro t
  exact flagReadoutFault_siteErrors p j K _ E hE he t.1 t.2

end FTQCLean.AharonovBenOr.PreparedFactory

end

/-!
## Disjoint-reserve selection for two target-factory faults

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

/-!
## Weighted polynomial-code reports for disjoint-reserve selection

For the complementary code with dimension at most `m - 2`, the existing
weighted Fourier pairing supplies two syndrome rows, from `X` and `X^2`.
They ignore the clean codeword but distinguish all one-coordinate reports.
The result requires a report of the actual back-acting component in the
right basis, measured before destination coupling.
-/

section

open Matrix Polynomial

namespace FTQCLean.AharonovBenOr.FactoryPairSelect

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p

/-- Two rows of the weighted polynomial check, with the same weights
as the implemented Fourier conjugation. -/
noncomputable def recoveryPairSyndrome (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) : W →+ (ZMod p × ZMod p) :=
  twoMomentSyndrome α (fun i => (polynomialFourierWeights p α ha h₀ i : ZMod p) * α i)

/-- The two check rows both vanish on the complementary code.
The clean word in each report can differ. -/
theorem recoveryPairSyndrome_eq_zero_of_mem (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hn : 2 < Fintype.card I) {k : ℕ}
    (hk : k ≤ Fintype.card I - 2) {y : W} (hy : y ∈ reedSolomon α k) :
    recoveryPairSyndrome α ha h₀ y = 0 := by
  let c := polynomialFourierWeights p α ha h₀
  have ha' := (weightedAnnihilator_iff_reedSolomon α ha h₀ (d := 2) hn y).mpr
    (reedSolomon_mono α hk hy)
  have hX : α ∈ zeroLabelCode α h₀ 2 :=
    (mem_zeroLabelCode α h₀).mpr ⟨X, by simp, by simp, fun _ => by simp⟩
  have hXX : (fun i => α i ^ 2) ∈ zeroLabelCode α h₀ 2 :=
    (mem_zeroLabelCode α h₀).mpr ⟨X ^ 2, by simp, by simp, fun _ => by simp⟩
  have hA := ha' α hX
  have hB := ha' (fun i => α i ^ 2) hXX
  apply Prod.ext
  · change (∑ i, ((c i : ZMod p) * α i) * y i) = 0
    rw [← hA]
    apply Finset.sum_congr rfl
    intro i _
    change (↑(c i) * α i) * y i = α i * (↑(c i) * y i)
    ring
  · change (∑ i, ((c i : ZMod p) * α i) * y i * α i) = 0
    rw [← hB]
    apply Finset.sum_congr rfl
    intro i _
    change (↑(c i) * α i) * y i * α i = α i ^ 2 * (↑(c i) * y i)
    ring

/-- No nonzero two-site disturbance escapes both weighted reports. -/
theorem recoveryPairSyndrome_no_small_kernel (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {y : W} (hy : recoveryPairSyndrome α ha h₀ y = 0)
    (hw : hammingNorm y ≤ 2) : y = 0 :=
  kernel_two_sites_of_single_separation (recoveryPairSyndrome α ha h₀)
    (twoMoment_single_separation α _ ha
      (fun i => mul_ne_zero (Units.ne_zero (polynomialFourierWeights p α ha h₀ i)) (h₀ i)))
    hy hw

/-- Actual raw-format contract: equalities of reports are not required,
only that each raw word minus the corresponding physical kick lies in
the complementary code. The resulting selected kick is supported on at
most one site when the four charges total at most two. This theorem does
not supply the physical comparators or their fault behavior. -/
theorem recoveryPair_selectKick (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (hn : 2 < Fintype.card I) {k : ℕ}
    (hk : k ≤ Fintype.card I - 2)
    (combine : I → ZMod p → ZMod p → ZMod p) (hz : ∀ i, combine i 0 0 = 0)
    (a b c d r₀ r₁ : W) {fa fb fc fd : ℕ}
    (hwa : hammingNorm a ≤ fa) (hwb : hammingNorm b ≤ fb)
    (hwc : hammingNorm c ≤ fc) (hwd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ 2)
    (hr₀ : r₀ - a ∈ reedSolomon α k) (hr₁ : r₁ - b ∈ reedSolomon α k) :
    hammingNorm (selectKick (recoveryPairSyndrome α ha h₀ r₀)
      (recoveryPairSyndrome α ha h₀ r₁) combine a b c d) ≤ 1 := by
  have hs₀ := recoveryPairSyndrome_eq_zero_of_mem α ha h₀ hn hk hr₀
  have hs₁ := recoveryPairSyndrome_eq_zero_of_mem α ha h₀ hn hk hr₁
  exact selectKick_two_faults_of_raw (recoveryPairSyndrome α ha h₀)
    (fun _ => recoveryPairSyndrome_no_small_kernel α ha h₀)
    combine hz a b c d r₀ r₁ hwa hwb hwc hwd budget (hs₀.trans hs₁.symm)

/-- The complementary dimension in the length-`3d+1` recovery
is `2d+1`. Two parity checks are available already at `d = 2`,
the first case where the radius-one alias can occur. -/
theorem complementary_selectKick (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {n : ℕ} (hm : Fintype.card I = 3 * n + 1) (hn : 2 ≤ n)
    (a b c d r₀ r₁ : W) {fa fb fc fd : ℕ}
    (hwa : hammingNorm a ≤ fa) (hwb : hammingNorm b ≤ fb)
    (hwc : hammingNorm c ≤ fc) (hwd : hammingNorm d ≤ fd) (budget : fa + fb + fc + fd ≤ 2)
    (hr₀ : r₀ - a ∈ reedSolomon α (2 * n + 1)) (hr₁ : r₁ - b ∈ reedSolomon α (2 * n + 1)) :
    hammingNorm (selectKick (recoveryPairSyndrome α ha h₀ r₀)
      (recoveryPairSyndrome α ha h₀ r₁) (fun _ x y => x + y) a b c d) ≤ 1 :=
  recoveryPair_selectKick α ha h₀ (by omega) (by omega) (fun _ x y => x + y)
    (fun _ => zero_add 0) a b c d r₀ r₁ hwa hwb hwc hwd budget hr₀ hr₁

end FTQCLean.AharonovBenOr.FactoryPairSelect

end

/-!
## Shared two-fault budget with corrupted factory reports or routing

A charged comparator/control fault may invalidate the raw certificate
or the routing decision. It also leaves at most one source charge.
A zero-preserving, coordinatewise combination of the remaining frame
components is then safe without inspecting the reported syndromes.

Only the disturbing component is bounded. An arbitrary physical
swap/output fault, mixing of encoded wavefunctions, and a comparator
that adds its own data kick are not zero-preserving routing by default.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.FactoryPairSelect

variable {F A : Type*} {I : Type} [Fintype F] [Fintype I] [DecidableEq A] [Zero A]

/-- Every disturbed output site is already disturbed in at least one
source: even adversarial choices made separately by coordinate cannot
exceed the total weight of the input frame components. -/
theorem localRouting_weight_le (combine : I → (F → A) → A)
    (hz : ∀ i, combine i 0 = 0) (e : F → I → A) :
    hammingNorm (fun i => combine i (fun j => e j i)) ≤ ∑ j, hammingNorm (e j) := by
  classical
  have hs : siteSet (fun i => combine i (fun j => e j i)) ⊆
      (Finset.univ : Finset F).biUnion (fun j => siteSet (e j)) := by
    intro i hi
    by_contra hn
    have hz' : (fun j => e j i) = 0 := by
      funext j
      by_contra hji
      exact hn (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, mem_siteSet.mpr hji⟩)
    exact (mem_siteSet.mp hi) (by rw [hz', hz])
  exact (Finset.card_le_card hs).trans Finset.card_biUnion_le

/-- A nonzero control charge replaces the need to trust the reports:
under a shared budget of two, there is at most one source charge left. -/
theorem localRouting_of_chargedControl (combine : I → (F → A) → A)
    (hz : ∀ i, combine i 0 = 0) (e : F → I → A) (charge : F → ℕ)
    (bounds : ∀ j, hammingNorm (e j) ≤ charge j) {control : ℕ} (faulty : 0 < control)
    (budget : (∑ j, charge j) + control ≤ 2) :
    hammingNorm (fun i => combine i (fun j => e j i)) ≤ 1 :=
  (localRouting_weight_le combine hz e).trans <|
    (Finset.sum_le_sum fun j _ => bounds j).trans (by omega)

section Complementary

variable [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "W" => I → ZMod p
local notation "Reports" => Bool × Bool

/-- The complementary selector still works when either the report
or the routing decision is arbitrary on a charged control fault.
With no such charge the raw-word and clean routing certificates apply.
The total budget counts control and all four sources together. -/
theorem complementary_selectKick_control (α : W) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) {n : ℕ} (hm : Fintype.card I = 3 * n + 1) (hn : 2 ≤ n)
    (e : Reports → W) (charge : Reports → ℕ) {control : ℕ}
    (bounds : ∀ j, hammingNorm (e j) ≤ charge j)
    (budget : (∑ j, charge j) + control ≤ 2)
    (r₀ r₁ : W) (route : I → (Reports → ZMod p) → ZMod p) (hz : ∀ i, route i 0 = 0)
    (clean : control = 0 →
      r₀ - e (false, false) ∈ reedSolomon α (2 * n + 1) ∧
      r₁ - e (false, true) ∈ reedSolomon α (2 * n + 1) ∧
      (fun i => route i (fun j => e j i)) =
        selectKick (recoveryPairSyndrome α ha h₀ r₀) (recoveryPairSyndrome α ha h₀ r₁)
          (fun _ x y => x + y) (e (false, false)) (e (false, true))
          (e (true, false)) (e (true, true))) :
    hammingNorm (fun i => route i (fun j => e j i)) ≤ 1 := by
  by_cases h : control = 0
  · obtain ⟨hr₀, hr₁, hr⟩ := clean h
    rw [hr]
    have hb : charge (false, false) + charge (false, true) +
        charge (true, false) + charge (true, true) ≤ 2 := by
      simp only [Fintype.sum_prod_type, Fintype.sum_bool] at budget
      omega
    exact complementary_selectKick α ha h₀ hm hn _ _ _ _ _ _
      (bounds _) (bounds _) (bounds _) (bounds _) hb hr₀ hr₁
  · exact localRouting_of_chargedControl route hz e charge bounds
      (Nat.pos_of_ne_zero h) budget

end Complementary

end FTQCLean.AharonovBenOr.FactoryPairSelect

end
