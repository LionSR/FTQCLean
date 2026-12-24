/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.DestructiveReadout
import FTQCLean.FT.AharonovBenOr.Gadget.Paired.Pipeline

/-!
# Terminal readout with native faults

Readout of a recorded recovery handoff, addressed native replacements, and the coordinates reached
by a coherent term.
-/

/-!
## Termwise coordinate support for coherent terminal readout

An arbitrary coherent term may couple dirty coordinates and retained
work. The entire sum need not admit one small influence set.
-/

section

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

end

/-!
## Terminal readout from addressed native replacement paths

The ideal circuit may attach phases to basis symbols. A replacement
is charged at every report coordinate in its forward influence, not
just at its original location.
-/

section

open Matrix Finset ManyBody
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open AddressedFaultSupport RepeatedExtraction

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "X" => (fun _ : Wire I => ZMod p)

noncomputable section

/-- Matrix entries of an addressed operator copy every untouched
symbol. Dependence on the retained coordinates need not factor. -/
theorem readoutCopyOutside_of_supported {L : Finset (Wire I)} {D : Finset I}
    {M : Matrix W W ℂ} (hM : M ∈ ManyBody.supportedOperators X L) (hL : L ⊆ region D) :
    ReadoutCopyOutside D M := by
  intro raw input hm j i hi
  by_contra hh
  exact hm (ManyBody.apply_eq_zero_of_mem_supportedOperators hM
    (fun h => hi ((mem_region D (j, i)).mp (hL h))) hh)

/-- A sequence of ideal symbol-preserving operations need not be
the identity: diagonal phases are allowed. -/
theorem idealTerminal_copy (gs : List (Gate X))
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op) :
    ReadoutCopyOutside (∅ : Finset I) (eval gs) := by
  induction gs with
  | nil => exact readoutCopyOutside_one
  | cons g rest ih =>
    have hr := ih (fun a ha => hg a (List.mem_cons_of_mem _ ha))
    simpa only [eval, empty_union] using
      readoutCopyOutside_mul hr (hg g List.mem_cons_self)

/-- Factor the actual native branch relative to its ideal suffix.
The allowed footprint is that of the propagated replacement, in
addition to any coordinates deliberately changed by the ideal map. -/
theorem nativeTerminal_path_copy {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K) (u : P.Outcome)
    {D A : Finset I} (hA : ReadoutCopyOutside A (eval gs))
    (hD : historyForward (P.steps u) ⊆ region D) :
    ReadoutCopyOutside (D ∪ A) (P.operator u) := by
  obtain ⟨M, hM, heq⟩ := evalHistory_factor (P.steps u)
  rw [P.steps_schedule] at heq
  change ReadoutCopyOutside (D ∪ A) (evalHistory (P.steps u))
  rw [heq]
  exact readoutCopyOutside_mul (readoutCopyOutside_of_supported hM hD) hA

/-- For a fixed located pattern, a column set closed under the
scheduled gates certifies the footprint for *every* internal record.
A shared gate touching a dirty port must be entirely covered. -/
theorem nativeTerminal_forward_subset {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K) (u : P.Outcome) {D : Finset I}
    (hm : ∀ i, P.marked i = true → (gs[i]).ports ⊆ region D)
    (hc : ∀ g ∈ gs, Disjoint (region D) g.ports ∨ g.ports ⊆ region D) :
    historyForward (P.steps u) ⊆ region D := by
  apply historyForward_subset_of_closed
  · intro t ht
    obtain ⟨i, hi, hp⟩ := (P.steps_faultPorts u t).mp ht
    exact hm i hi hp
  · simpa only [P.steps_schedule] using hc

/-- For ideal gates that copy *all* computational-basis symbols,
entangling phases can spread phase support, but cannot relay altered
symbols to a clean port. It is therefore enough to bound the original
marked ports, even when the ideal phase gates cross columns. -/
theorem terminalHistory_copy_of_faultPorts (steps : List (Step X)) {D : Finset I}
    (hg : ∀ g ∈ steps.map Step.gate, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : faultPorts steps ⊆ region D) :
    ReadoutCopyOutside D (evalHistory steps) := by
  induction steps with
  | nil =>
    exact readoutCopyOutside_mono (empty_subset D) readoutCopyOutside_one
  | cons step rest ih =>
    have hr : ∀ g ∈ rest.map Step.gate, ReadoutCopyOutside (∅ : Finset I) g.op :=
      fun g h => hg g (List.mem_cons_of_mem _ h)
    cases step with
    | ideal g =>
      have hs := readoutCopyOutside_mul (ih hr hf) (hg g List.mem_cons_self)
      simpa only [evalHistory, Step.op, union_empty] using hs
    | replaced g F hF =>
      have hrest : faultPorts rest ⊆ region D := subset_union_right.trans hf
      have hhead : g.ports ⊆ region D := subset_union_left.trans hf
      have hs := readoutCopyOutside_mul (ih hr hrest)
        (readoutCopyOutside_of_supported hF hhead)
      simpa only [evalHistory, Step.op, union_self] using hs

/-- A fully summed native replacement pattern, followed by a correlated
classical report kernel, implements exact destructive logical readout
whenever its addressed support lies within the decoding radius. No
completeness or copy hypothesis is imposed separately on each outcome. -/
theorem nativeTerminal_eq_ideal {R : Type} {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : ∀ u, faultPorts (P.steps u) ⊆ region D)
    (hcard : 2 * (D ∪ E).card ≤ Fintype.card I - (d + 1))
    (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k
      (applyReadoutResponse (fun u => P.operator u * readoutCode α hα d) ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  apply decodedReferenceBlock_eq_ideal_of_support
  · intro u raw report hk v hv
    apply readoutCopyOutside_report_support α hi hα hd hcard k _ _ hk v hv
    exact terminalHistory_copy_of_faultPorts (P.steps u)
      (by simpa only [P.steps_schedule] using hg) (hf u)
  · exact readoutBasisComplete_of_encoded_kraus _ (readoutCode_isometry α hi hα hd)
      P.operator P.operator_complete

/-- Charge original marked locations once, then project their physical
ports to paired report columns. Idle locations are not erased. -/
def terminalMarkedColumns {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K) : Finset I :=
  (univ.filter fun i => P.marked i = true).biUnion fun i => (gs[i]).ports.image Prod.snd

theorem nativeTerminal_marked_ports {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (i : Fin gs.length) (hi : P.marked i = true) :
    (gs[i]).ports ⊆ region (terminalMarkedColumns P) := by
  intro t ht
  apply (mem_region _ _).mpr
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩, mem_image_of_mem _ ht⟩

/-- A schedule whose locations are each confined to one column is
closed under every union of whole columns. -/
theorem terminalColumns_closed {gs : List (Gate X)}
    (hport : ∀ g ∈ gs, ∃ i, g.ports ⊆ region ({i} : Finset I)) (D : Finset I) :
    ∀ g ∈ gs, Disjoint (region D) g.ports ∨ g.ports ⊆ region D := by
  intro g hg
  obtain ⟨i, hi⟩ := hport g hg
  by_cases hd : i ∈ D
  · exact Or.inr (hi.trans (region_mono (singleton_subset_iff.mpr hd)))
  · left
    rw [Finset.disjoint_left]
    intro t ht ht'
    have hti : t.2 = i := mem_singleton.mp ((mem_region _ _).mp (hi ht'))
    exact hd (hti ▸ (mem_region _ _).mp ht)

/-- With one column per addressed location, even a shared two-wire
fault consumes at most one column. Duplicate or idle addresses do
not inflate the support cardinality. -/
theorem terminalMarkedColumns_card_le {gs : List (Gate X)} {K : Fin gs.length → Type}
    [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (hport : ∀ g ∈ gs, ∃ i, g.ports ⊆ region ({i} : Finset I)) :
    (terminalMarkedColumns P).card ≤ (univ.filter fun i => P.marked i = true).card := by
  unfold terminalMarkedColumns
  apply Finset.card_biUnion_le.trans
  calc
    _ ≤ ∑ i ∈ univ.filter (fun j => P.marked j = true), 1 := by
      apply sum_le_sum
      intro i _
      obtain ⟨j, hj⟩ := hport gs[i] (List.getElem_mem i.isLt)
      have hs : (gs[i]).ports.image Prod.snd ⊆ {j} := by
        rintro _ ht
        obtain ⟨t, hpt, rfl⟩ := mem_image.mp ht
        exact (mem_region _ _).mp (hj hpt)
      simpa only [card_singleton] using card_le_card hs
    _ = _ := by simp

/-- In the column-local native schedule no extra influence premise
is needed. The physical mark count and later classical report error
count alone certify the exact logical/reference instrument. -/
theorem columnLocalTerminal_eq_ideal {R : Type} {gs : List (Gate X)}
    {K : Fin gs.length → Type} [∀ i, Fintype (K i)] (P : NativeKrausPattern gs K)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hport : ∀ g ∈ gs, ∃ i, g.ports ⊆ region ({i} : Finset I))
    (hb : 2 * ((univ.filter fun i => P.marked i = true).card + E.card) ≤
      Fintype.card I - (d + 1))
    (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k
      (applyReadoutResponse (fun u => P.operator u * readoutCode α hα d) ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  apply nativeTerminal_eq_ideal P α hi hα hd (D := terminalMarkedColumns P) k hg
  · intro u t ht
    obtain ⟨i, hi, hp⟩ := (P.steps_faultPorts u t).mp ht
    exact nativeTerminal_marked_ports P i hi hp
  · exact (Nat.mul_le_mul_left _ ((card_union_le _ _).trans
      (Nat.add_le_add_right (terminalMarkedColumns_card_le P hport) _))).trans hb

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Native terminal readout of a recorded recovery handoff

The physical suffix is applied to the existing wave function, not to
its diagonal or to the decoded logical label. The joint response retains
the recovery record and the native terminal outcome.
-/

section

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RepeatedExtraction AddressedFaultSupport RecoveryFaultSets

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

local notation "U" => RepeatedExtraction.Word I p
local notation "W" => WordPair I p
local notation "Q" => (ZMod p × ZMod p)
local notation "X" => (fun _ : Wire I => ZMod p)

noncomputable section

omit [Fintype I] [DecidableEq I] in
theorem encodedPair_probe_eq_readoutCode (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ)
    (q : Q) (w : W) :
    encodedPair α hα d (identityProbe p) (q, w) = readoutCode α hα d w q := by
  simp [encodedPair, polynomialPairKet, identityProbe, readoutCode, wordBasis]

theorem readoutCopyOutside_pauli {D : Finset I} (B : QuditPauli p (Wire I))
    (hB : B.support ⊆ region D) : ReadoutCopyOutside D (QuditPauli.toMatrix B) := by
  apply readoutCopyOutside_of_supported _ (subset_refl _)
  exact (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar p) B).mono hB

/-- Left composition by a copy-outside matrix keeps the decoder
support of a coherent recovery span; it need not preserve its Pauli
phase footprint. The proof tests every generator at the same report. -/
theorem readoutCopyOutside_afterSpan
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D T E : Finset I}
    (hcard : 2 * ((T ∪ D) ∪ E).card ≤ Fintype.card I - (d + 1))
    (k : PairReportKernel (p := p) E) (M : Matrix W W ℂ) (hM : ReadoutCopyOutside T M)
    {v : Q × W → ℂ}
    (hv : v ∈ pairSpan D (encodedPair α hα d (identityProbe p)))
    {raw report : W} (hk : k.weight raw report ≠ 0)
    (q : Q) (hq : q ≠ reportedPairLabel α d report) :
    onPair M v (q, raw) = 0 := by
  let L : (Q × W → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj (q, raw)).comp (onPair M)
  change v ∈ LinearMap.ker L
  refine (Submodule.span_le.mpr ?_) hv
  rintro _ ⟨B, hB, rfl⟩
  change onPair M (onPair (QuditPauli.toMatrix B)
    (encodedPair α hα d (identityProbe p))) (q, raw) = 0
  rw [← onPair_mul]
  have h := readoutCopyOutside_report_support α hi hα hd hcard k
    (M * QuditPauli.toMatrix B) (readoutCopyOutside_mul hM (readoutCopyOutside_pauli B hB))
    hk q hq
  simpa only [onPair, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct, Matrix.mul_apply,
    encodedPair_probe_eq_readoutCode] using h

/-- Terminal and predecessor records are distinct. Their whole
instrument is complete even if the decoder's good-draw test fails. -/
theorem readoutBasisComplete_appendNative {S : Type} [Fintype S]
    {gs : List (Gate X)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern gs K) (B : S → Matrix W Q ℂ)
    (hB : ∑ s, (B s)ᴴ * B s = 1) :
    ReadoutBasisComplete (fun (t : S × P.Outcome) raw q => (P.operator t.2 * B t.1) raw q) := by
  apply readoutBasisComplete_of_kraus (fun (t : S × P.Outcome) => P.operator t.2 * B t.1)
  rw [Fintype.sum_prod_type]
  calc
    _ = ∑ s, (B s)ᴴ * (∑ u, (P.operator u)ᴴ * P.operator u) * B s := by
      apply sum_congr rfl
      intro s _
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro u _
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [P.operator_complete, Matrix.mul_one, hB]

/-- Joint recovery and physical terminal readout give exact absolute
logical probabilities and unnormalized reference states. No
normalization is performed at an individual recovery report. -/
theorem nativeSuffix_of_recordedResponse {R S : Type} [Fintype S]
    {gs : List (Gate X)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]
    (P : NativeKrausPattern gs K)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) {D T E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : ∀ u, faultPorts (P.steps u) ⊆ region T)
    (hcard : 2 * ((T ∪ D) ∪ E).card ≤ Fintype.card I - (d + 1))
    (B : S → Matrix W Q ℂ) (hB : ∑ s, (B s)ᴴ * B s = 1)
    (hspan : RecordedPairSpan D (encodedPair α hα d (identityProbe p))
      (applyReadoutResponse (fun s => B s) (identityProbe p)))
    (ψ : R × Q → ℂ) (q : Q) :
    decodedReferenceBlock α d k
      (applyReadoutResponse
        (fun (t : S × P.Outcome) raw v => (P.operator t.2 * B t.1) raw v) ψ) q =
      idealOutput (fun r => ψ (r, q)) := by
  apply decodedReferenceBlock_eq_ideal_of_support
  · intro t raw report hk j hj
    have hh := terminalHistory_copy_of_faultPorts (P.steps t.2)
      (by simpa only [P.steps_schedule] using hg) (hf t.2)
    have h := readoutCopyOutside_afterSpan α hi hα hd hcard k (P.operator t.2) hh
      (hspan t.1) hk j hj
    have he (w : W) : applyReadoutResponse (fun s => B s) (identityProbe p) ((j, t.1), w) =
        B t.1 w j := applyReadoutResponse_probe (fun s w q => B s w q) j t.1 w
    simpa only [onPair, LinearMap.coe_mk, AddHom.coe_mk, mulVec, dotProduct,
      he, Matrix.mul_apply] using h
  · exact readoutBasisComplete_appendNative P B hB

section Successor

open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault
open RecoveryFaultLocations

variable {S T J L R : Type} [Fintype S] [Fintype T] [Fintype J] [Fintype L]

/-- At fixed work records, the two rectangular maps are one operator
on the paired physical word. The tensor factors keep the site order. -/
def pairRecoveryOperator (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (s : S) (t : T) : Matrix W W ℂ := fun y x =>
  M (s, fun i => y (none, i)) (fun i => x (none, i)) *
    N (t, fun i => y (some (), i)) (fun i => x (some (), i))

omit [Fintype S] [Fintype T] in
theorem pairRecoveryOperator_onPair
    (M : Matrix (S × U) U ℂ) (N : Matrix (T × U) U ℂ)
    (s : S) (t : T) (v : R × W → ℂ) (r : R) (y : W) :
    onPair (pairRecoveryOperator M N s t) v (r, y) =
      applyLocalPair M N v ((r, (s, t)), y) := by
  change (∑ x : W, pairRecoveryOperator M N s t y x * v (r, x)) = _
  rw [← Equiv.sum_comp wireWordsEquiv]
  rfl

/-- Slicing the full recovery instrument by its physical work records
preserves the cross-Gram matrix of the input. -/
theorem pairRecoveryOperator_complete
    (M : J → Matrix (S × U) U ℂ) (N : L → Matrix (T × U) U ℂ)
    (hM : ∑ j, (M j)ᴴ * M j = 1) (hN : ∑ l, (N l)ᴴ * N l = 1) :
    (∑ a : J × L × S × T,
      (pairRecoveryOperator (M a.1) (N a.2.1) a.2.2.1 a.2.2.2)ᴴ *
        pairRecoveryOperator (M a.1) (N a.2.1) a.2.2.1 a.2.2.2) = 1 := by
  apply gram_one_of_sum_mulVec_cross
  intro v w
  let vv : Unit × W → ℂ := fun x => v x.2
  let ww : Unit × W → ℂ := fun x => w x.2
  simp only [Fintype.sum_prod_type]
  have h := sum_localPair_jointPair M N hM hN vv ww
  simp only [jointPair, slicePair, Fintype.sum_unique, default, Fintype.sum_prod_type,
    vv, ww] at h
  simp only [dotProduct, Pi.star_apply]
  convert h using 1
  simp only [← pairRecoveryOperator_onPair]
  rfl

variable {pre : List I} {K : SUMClock I p pre → Type} [∀ j, Fintype (K j)]

/-- One actual SUM outcome selects the two complete recovery families.
Each block's raw report is still recorded, not used as a filtering test. -/
def successorOperator (P : NativeKrausPattern (addressedSUM (p := p) pre) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (a : P.Outcome × J × L × S × T) : Matrix W W ℂ :=
  pairRecoveryOperator (M a.1 a.2.1) (N a.1 a.2.2.1) a.2.2.2.1 a.2.2.2.2 *
    P.operator a.1

omit [Fintype S] [Fintype T] [Fintype J] [Fintype L] in
theorem successorOperator_apply
    (P : NativeKrausPattern (addressedSUM (p := p) pre) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (a : P.Outcome × J × L × S × T) (v : R × W → ℂ) (r : R) (y : W) :
    onPair (successorOperator P M N a) v (r, y) =
      applyLocalPair (M a.1 a.2.1) (N a.1 a.2.2.1) (onPair (P.operator a.1) v)
        ((r, (a.2.2.2.1, a.2.2.2.2)), y) := by
  rw [successorOperator, onPair_mul, pairRecoveryOperator_onPair]

theorem successorOperator_complete
    (P : NativeKrausPattern (addressedSUM (p := p) pre) K)
    (M : P.Outcome → J → Matrix (S × U) U ℂ)
    (N : P.Outcome → L → Matrix (T × U) U ℂ)
    (hM : ∀ u, ∑ j, (M u j)ᴴ * M u j = 1)
    (hN : ∀ u, ∑ l, (N u l)ᴴ * N u l = 1) :
    (∑ a : P.Outcome × J × L × S × T,
      (successorOperator P M N a)ᴴ * successorOperator P M N a) = 1 := by
  rw [Fintype.sum_prod_type, ← P.operator_complete]
  apply sum_congr rfl
  intro u _
  calc
    _ = (P.operator u)ᴴ * (∑ a : J × L × S × T,
        (pairRecoveryOperator (M u a.1) (N u a.2.1) a.2.2.1 a.2.2.2)ᴴ *
          pairRecoveryOperator (M u a.1) (N u a.2.1) a.2.2.1 a.2.2.2) * P.operator u := by
      rw [Matrix.mul_sum, Matrix.sum_mul]
      apply sum_congr rfl
      intro a _
      simp only [successorOperator, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [pairRecoveryOperator_complete _ _ (hM u) (hN u), Matrix.mul_one]

/-- Logical labels are indexed at the output of the ideal SUM. Its
inverse controls which physical input codeword is placed in each column. -/
def preSUMCode (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) : Matrix W Q ℂ :=
  fun w q => readoutCode α hα d w (q.1, q.2 - q.1)

theorem preSUMCode_isometry
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I) :
    (preSUMCode α hα d)ᴴ * preSUMCode α hα d = 1 := by
  ext a b
  let e : Q ≃ Q :=
    { toFun := fun q => (q.1, q.2 - q.1)
      invFun := fun q => (q.1, q.2 + q.1)
      left_inv := fun q => Prod.ext rfl (sub_add_cancel _ _)
      right_inv := fun q => Prod.ext rfl (add_sub_cancel_right _ _) }
  change ((readoutCode α hα d)ᴴ * readoutCode α hα d) (e a) (e b) = _
  rw [readoutCode_isometry α hi hα hd]
  simp [Matrix.one_apply, e.injective.eq_iff]

omit [Fintype I] [DecidableEq I] in
/-- Pulling the probe back through the logical encoding changes only
the column label, before any real physical operation. -/
theorem preSUMCode_probe (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) :
    (fun y : Q × W => preSUMCode α hα d y.2 y.1) =
      encodedPair α hα d (fun y : Q × Q => identityProbe p (y.1, (y.2.1, y.2.2 + y.2.1))) := by
  funext ⟨q, w⟩
  have he (v : Q) : q = (v.1, v.2 + v.1) ↔ (q.1, q.2 - q.1) = v := by
    constructor
    · rintro rfl
      simp
    · rintro rfl
      simp
  simp [preSUMCode, encodedPair, polynomialPairKet, readoutCode, identityProbe, he, wordBasis]

end Successor

section Owned

open RecoveryLaneFault JointExtractionFault JointPhaseExtractionFault RecoveryFaultLocations

variable {A Ω H T₀ J V R : Type} [DecidableEq A]
  [Fintype H] [Fintype T₀] [Fintype J] [Fintype V]
  {b s : Bool → OwnedRecovery.NativeSchedule I p}
  {pre post : List I} {K : SUMClock I p pre → Type} [∀ j, Fintype (K j)]

local notation "Env" => OtherPorts I p
local notation "Label" => (H × T₀) × (J × V) × (Raw I p × Raw I p)

noncomputable local instance nativeReportEnv : Fintype Env := inferInstance

noncomputable local instance nativeReportEnvPair : Fintype (Env × Env) := inferInstance

noncomputable local instance nativeReportLabel : Fintype Label := inferInstance

noncomputable local instance nativeReportWork : Fintype ((Env × Env) × (Env × Env)) :=
  inferInstance

noncomputable local instance nativeReportRight : Fintype (Label × (Env × Env) × (Env × Env)) :=
  inferInstance

noncomputable local instance nativeReportBoth :
    Fintype (Label × Label × (Env × Env) × (Env × Env)) := inferInstance

set_option maxHeartbeats 2000000 in
-- Elaborates both the owned recovery clock and the terminal outcome alphabet.
/-- Run the real marked native SUM, two outgoing owned noisy recoveries,
and an addressed native terminal circuit before corruptible classical
reporting. The logical label and absolute reference state are correct
under the joint budget; no recovery or terminal record is postselected. -/
theorem ownedSuccessorNativeReport_eq
    (clock : (PairedClock b pre ⊕ PairedClock s post) ↪ A)
    (M : ∀ j, OwnedRecoveryInstrument (s j) A Ω H T₀ J V)
    (hM : ∀ j, (M j).MatchesDraw s (incomingEmbedding (pipePost clock)) j)
    (weights : Bool → I → (ZMod p)ˣ) (bX bZ : Bool → U)
    (α : U) (hi : Function.Injective α) (hα : ∀ i, α i ≠ 0)
    {d : ℕ} (hd : d < Fintype.card I)
    (hX : ∀ j, ((2 * (s j).ditRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).ditCode : Set U))
    (hZ : ∀ j, ((2 * (s j).phaseRadius + 1 : ℕ) : ℕ∞) ≤
      ClassicalCode.minDist ((s j).phaseCode : Set U))
    (hC : ∀ j (y : ZMod p × U), polynomialLabelKet α hα d y.1 y.2 ≠ 0 →
      y.2 ∈ (s j).ditCode)
    (hFourier : ∀ j (y : ZMod p × U),
      wordAction (weightedFourierCircuit p (weights j)).op
        (fun a => polynomialLabelKet α hα d a.1 a.2) y ≠ 0 → y.2 ∈ (s j).phaseCode)
    (hn : pre.Nodup) (hall : ∀ i, i ∈ pre)
    (x : Finset A × Ω) (hx : ¬ PipeBad clock x.1)
    (P : NativeKrausPattern (addressedSUM (p := p) pre) K)
    (hP : ∀ j, P.marked j = true ↔ sumEmbedding (pipePre clock) j ∈ x.1)
    {gs : List (Gate X)} {K' : Fin gs.length → Type} [∀ i, Fintype (K' i)]
    (B : NativeKrausPattern gs K') {D E : Finset I}
    (k : PairReportKernel (p := p) E)
    (hg : ∀ g ∈ gs, ReadoutCopyOutside (∅ : Finset I) g.op)
    (hf : ∀ u, faultPorts (B.steps u) ⊆ region D)
    (hcard : 2 * ((D ∪ successorColumns (pipePost clock) x.1) ∪ E).card ≤
      Fintype.card I - (d + 1))
    (ψ : R × Q → ℂ) (q : Q) :
    let m j := ownedSelectedFamily (M j) (weights j) 0 0 (bX j) (bZ j) x
    let C a := successorOperator P (fun _ => m false) (fun _ => m true) a
    decodedReferenceBlock α d k
      (applyReadoutResponse
        (fun (t : (P.Outcome × Label × Label × (Env × Env) × (Env × Env)) × B.Outcome)
          raw v => (B.operator t.2 * (C t.1 * preSUMCode α hα d)) raw v)
        (fun y => ψ (y.1, (y.2.1, y.2.2 - y.2.1)))) q =
      idealOutput (fun r => ψ (r, (q.1, q.2 - q.1))) := by
  intro m C
  have hm j : ∑ l, (m j l)ᴴ * m j l = 1 :=
    ownedSelectedFamily_complete (M j) (weights j) 0 0 (bX j) (bZ j) x
  have hc : ∑ a, (C a)ᴴ * C a = 1 :=
    successorOperator_complete P (fun _ => m false) (fun _ => m true)
      (fun _ => hm false) (fun _ => hm true)
  let F := preSUMCode α hα d
  have hCF : ∑ a, (C a * F)ᴴ * (C a * F) = 1 := by
    calc
      _ = Fᴴ * (∑ a, (C a)ᴴ * C a) * F := by
        rw [Matrix.mul_sum, Matrix.sum_mul]
        apply sum_congr rfl
        intro a _
        simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hc, Matrix.mul_one, preSUMCode_isometry α hi hα hd]
  apply nativeSuffix_of_recordedResponse B α hi hα hd k hg hf hcard _ hCF
  let φ : Q × Q → ℂ := fun y => identityProbe p (y.1, (y.2.1, y.2.2 + y.2.1))
  let v : Q × W → ℂ := encodedPair α hα d φ
  have hφ : (fun y : Q × Q => φ (y.1, (y.2.1, y.2.2 - y.2.1))) = identityProbe p := by
    funext y
    simp [φ]
  let w : (Q × Unit) × W → ℂ := fun y => v (y.1.1, y.2)
  have hw : RecordedPairSpan (successorColumns (pipePre clock) x.1) v w :=
    fun _ => ideal_mem _ _
  rintro ⟨u, j, l, e, f⟩
  have hs := pipeGood_encodedHandoff clock M hM weights bX bZ α hα d
    hX hZ hC hFourier hn hall φ hx hw P hP u j l
  rw [hφ] at hs
  have he : (fun y : Q × W =>
      applyReadoutResponse (fun a => C a * F) (identityProbe p)
        ((y.1, (u, j, l, e, f)), y.2)) =
      (fun y : Q × W => appendPairRecovery (m false j) (m true l)
        (onPair (P.operator u) w) ((y.1, ((), e, f)), y.2)) := by
    funext ⟨r, raw⟩
    calc
      _ = (C (u, j, l, e, f) * F) raw r :=
        applyReadoutResponse_probe (fun a raw q => (C a * F) raw q) r (u, j, l, e, f) raw
      _ = onPair (C (u, j, l, e, f)) (fun y : Q × W => F y.2 y.1) (r, raw) := rfl
      _ = _ := by
        change onPair (successorOperator P (fun _ => m false) (fun _ => m true)
          (u, j, l, e, f)) (fun y : Q × W => preSUMCode α hα d y.2 y.1) (r, raw) = _
        rw [preSUMCode_probe α hα d, successorOperator_apply]
        rfl
  change (fun y : Q × W => applyReadoutResponse (fun a => C a * F) (identityProbe p)
    ((y.1, (u, j, l, e, f)), y.2)) ∈
      pairSpan (successorColumns (pipePost clock) x.1) (encodedPair α hα d (identityProbe p))
  rw [he]
  exact hs ((), e, f)

end Owned

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end
