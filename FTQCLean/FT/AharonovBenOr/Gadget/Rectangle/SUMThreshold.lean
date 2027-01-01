/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.GuardedSUM
import FTQCLean.FT.AharonovBenOr.Network.Release.Discard
import FTQCLean.ForMathlib.Fintype.Enumeration

/-!
# Substitution rule and threshold for the polynomial SUM

The protected SUM satisfies the substitution rule, with the resulting stochastic threshold and the
obstruction from an uncorrected block.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

section

local notation "W" => DitWord I p

section

local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open Network

/-!
## Native polynomial comparison maps for recursive simulation

The recovery circuit gives a complete decoder. The classical
label is the Reed–Solomon decoder applied to all physical reports.
Alignment proves that this actual readout implements the comparison,
including for coherent sums of errors on different sets of sites.
-/

abbrev fieldPorts (p : ℕ) [Fact p.Prime] : Ports := Ports.of (ZMod p)

abbrev positionsOf (I : Type) [Fintype I] [DecidableEq I] : Ports := Ports.of I

scoped instance positionsOf_nonempty (I : Type) [Fintype I] [DecidableEq I] [Nonempty I] :
    Nonempty (positionsOf I).Carrier :=
  inferInstanceAs (Nonempty I)

def nativeBoundary : Boundary (fieldPorts p) (words (positionsOf I) (fieldPorts p)) where
  read := f.Reads
  write E := E ∈ f.sector f.budget
  pair h g := h _ g

def reportWord : W → Q := polynomialReadLabel f.points f.degree

theorem sector_support {E : Op} (h : E ∈ f.sector f.budget) (x : W) (a : Q) :
    E x a ≠ 0 → f.reportWord x = a := by
  refine Submodule.span_induction (p := fun M _ => M x a ≠ 0 → f.reportWord x = a)
    ?_ ?_ ?_ ?_ h
  · rintro _ ⟨S, e, z, hs, he, _, rfl⟩ hn
    rw [disturbed_apply] at hn
    have hl := f.length
    have hk := f.room
    have hd : f.degree < Fintype.card I := by omega
    have hr := readoutDistance_of_support f.points f.inj hd he (by omega)
    have hread := polynomialReadLabel_of_error f.points f.inj f.nz hd
      (right_ne_zero_of_mul hn) hr
    rwa [sub_add_cancel] at hread
  · simp
  · intro M N _ _ hm hn hmn
    by_cases hm' : M x a = 0
    · apply hn
      simpa only [Matrix.add_apply, hm', zero_add] using hmn
    exact hm hm'
  · intro c M _ hm hcm
    apply hm
    intro hz
    exact hcm (by rw [Matrix.smul_apply, hz, smul_zero])

def polynomialCoding [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) :
    Coding (fieldPorts p) (positionsOf I) where
  letter := (0 : Q)
  cut := f.nativeBoundary
  encode := f.encodeWord
  gram := f.encodeWord_gram
  writes := f.encoder_mem _
  decode := aligned (f.comparisonDecoder hp hk).family f.reportWord (0 : Q)
  tp := aligned_tp _ _ _ (f.comparisonDecoder hp hk).complete
  reads i E he :=
    aligned_read _ _ _ i (f.sector_support he) ((f.comparisonDecoder hp hk).reads _ E he)
  report := f.reportWord
  support := aligned_support _ _ _

section

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

/-!
## Concrete one-block probes for the polynomial code

The input tests are normalized XZ translates of the polynomial
encoder. The support can be any set of the allowed size. Prove
that the tests cover all local matrix units, including off-diagonal
errors on the damaged sites.
-/

section

theorem shiftWord_gram (e z : W) : (shiftWord e z)ᴴ * shiftWord e z = 1 := by
  let P : QuditPauli p I := ⟨e, z, 0⟩
  change (QuditPauli.toMatrix P)ᴴ * QuditPauli.toMatrix P = 1
  rw [QuditPauli.conjTranspose_toMatrix, ← map_mul, inv_mul_cancel, map_one]

theorem disturbed_gram (e z : W) : (f.disturbed e z)ᴴ * f.disturbed e z = 1 := by
  rw [disturbed, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc
    (shiftWord e z)ᴴ, shiftWord_gram, Matrix.one_mul, encodeWord_gram]

theorem pauli_disturbed (P : QuditPauli p I) : QuditPauli.toMatrix P * f.encodeWord =
    QuditPauli.phaseChar p P.phase • f.disturbed P.x P.z := by
  have he : QuditPauli.toMatrix P = QuditPauli.phaseChar p P.phase • shiftWord P.x P.z := by
    ext x y
    simp [shiftWord, QuditPauli.toMatrix_apply, Matrix.smul_apply]
  rw [he, Matrix.smul_mul, disturbed]

theorem site_sector {T : Matrix W W ℂ} {n : ℕ}
    (ht : T ∈ siteErrors (fun _ : I => ZMod p) n) : T * f.encodeWord ∈ f.sector n := by
  rw [← GenPauli.span_toMatrix_weight_le (ι := I) (QuditPauli.phaseChar p)
    (QuditPauli.isPrimitive_phaseChar_id p) n] at ht
  refine Submodule.span_induction (p := fun (M : Matrix W W ℂ) _ => M * f.encodeWord ∈ f.sector n)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨P, hP, rfl⟩
    change QuditPauli.toMatrix P * f.encodeWord ∈ _
    rw [pauli_disturbed]
    refine (f.sector n).smul_mem _ (f.disturbed_mem (S := P.support) hP _ _ ?_ ?_)
    · intro i hi
      exact GenPauli.mem_support.mpr (Or.inl ((mem_wordSupport _ _).mp hi))
    · intro i hi
      exact GenPauli.mem_support.mpr (Or.inr ((mem_wordSupport _ _).mp hi))
  · simp
  · intro M N _ _ hm hn
    rw [Matrix.add_mul]
    exact (f.sector n).add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul]
    exact (f.sector n).smul_mem a hm

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)

def polynomialProbes : Probes (f.polynomialCoding hp hk) f.budget where
  tests := {E | ∃ (S : Finset I) (e z : W), S.card ≤ f.budget ∧ wordSupport e ⊆ S ∧
    wordSupport z ⊆ S ∧ E = f.disturbed e z}
  normalized := by
    rintro _ ⟨S, e, z, _, _, _, rfl⟩
    exact f.disturbed_gram e z
  sector _ := Iff.rfl
  covers := covers_of_siteErrors fun _ ht => f.site_sector ht

end

/-!
## The installed polynomial correction against the recursive checks

The clean and faulty assertions are consequences of the native
target banks, reserves and data histories. Translation to a flat
recipe needs equality of the physical maps including on arbitrary
incoming blocks. No logical correctness statement occurs in that
translation condition.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {A : Type} [DecidableEq A] {w : Waits I p}
    (c : f.NativeClock (withTurns w) ↪ A) (F : Finset A)
    (d : f.NativeStation (withTurns w)) (j : Bool)

include hk in
theorem repair_resets (h : (hits c F).card = 0)
    (i : (f.liveRepair hp c F d j).Index) :
    Reset f.nativeBoundary f.encodeWord ((f.liveRepair hp c F d j).op i) := by
  refine ⟨f.liveRepair_reset hp c F d h j i, ?_⟩
  intro R hr
  have hc := f.liveRepair_confines F hp c d j (by omega) hk i
  have hz := Nat.eq_zero_of_le_zero ((f.repair_le c F j).trans h.le)
  rw [hz] at hc
  exact f.sector_zero (hc _ hr)

include hk in
theorem repair_confines (h : (hits c F).card ≤ 1)
    (i : (f.liveRepair hp c F d j).Index) :
    ContainsErrors f.nativeBoundary ((f.liveRepair hp c F d j).op i) := by
  intro R hr
  exact f.sector_mono ((f.repair_le c F j).trans (h.trans hk))
    (f.liveRepair_confines F hp c d j h hk i R hr)

theorem repair_corrects (h : (hits c F).card = 0) :
    (f.polynomialProbes hp hk).Corrects (f.liveRepair hp c F d j) := by
  let K := f.liveRepair hp c F d j
  have hr : ∀ i, Reset f.nativeBoundary f.encodeWord (K.op i) :=
    f.repair_resets hp hk c F d j h
  refine ⟨reset_mixed (c := f.polynomialCoding hp hk) (K := K) hr, ?_⟩
  intro R hR
  have hg := (f.polynomialProbes hp hk).normalized R hR
  have htp : (KrausFamily.single R).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, hg]
  have ht : (KrausFamily.single f.encodeWord).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, f.encodeWord_gram]
  exact line_agreement (0 : Q) ((f.liveRepair_tp hp c F d j).comp htp) ht f.encodeWord
    (fun i => (hr i.1).2 R (Submodule.subset_span hR))
    (fun _ => ⟨1, (one_smul _ _).symm⟩)

variable {m : ℕ} {G : Alphabet (fieldPorts p)}

theorem slot_hits {L : Type} [Fintype L] (e : L ↪ Fin m) (h : Fin m → Bool) :
    (hits e (Fintype.trueSet h)).card ≤ tally h := by
  rw [hits_card, tally_eq_filter_card]
  exact card_le_card inter_subset_left

/-- A physical translation obligation. The same embedding and conversion
from the installed gates to the native hardware must work at every
single marked slot. -/
structure RepairWiring (u : Stage G m Γi one one) (j : Bool)
    (e : f.NativeClock (withTurns w) ↪ Fin m) where
  install : Network.Hardware G (Fin m) → f.NativeStation (withTurns w)
  map_eq : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ a,
    (Stage.singleRun u h a).map = (f.liveRepair hp e (Fintype.trueSet h) (install a) j).map

theorem repair_from_wiring {u : Stage G m Γi one one}
    {e : f.NativeClock (withTurns w) ↪ Fin m} {j : Bool}
    (a : f.RepairWiring hp u j e) (hd : u.events.Nodup) :
    Repair (f.polynomialCoding hp hk) u := by
  refine Repair.via_single hd ?_ ?_
  · intro t
    have hh := slot_hits e (fun _ => false)
    rw [tally_false] at hh
    exact ⟨_, a.map_eq _ (by rw [tally_false]; decide) t,
      f.repair_resets hp hk e _ (a.install t) j (Nat.eq_zero_of_le_zero hh)⟩
  intro h ht t
  exact ⟨_, a.map_eq h ht t,
    f.repair_confines hp hk e _ (a.install t) j ((slot_hits e h).trans ht)⟩

end

/-!
## The substitution rule detects an uncorrected block

A clean identity on an incoming polynomial word is correct on all
encoded inputs. It fails the stronger requirement on arbitrary
inputs even if arbitrary logical actions and coherent sums of
boundary factorizations are allowed. This example also checks that
the reset obligation survived passage from products to spans.
-/

/-- A word in the larger Reed–Solomon code but outside the data code
has distance larger than the correction budget from every data word. -/
theorem out_of_sector (hp : 0 < f.degree) :
    ∃ x : W, ∀ E ∈ f.sector f.budget, ∀ a, E x a = 0 := by
  let U := reedSolomon f.points (f.degree + 1)
  let V := reedSolomon f.points (2 * f.degree + 1)
  have hl := f.length
  have hk := f.room
  have hle : ¬ V ≤ U := by
    intro h
    have hf := Submodule.finrank_mono h
    dsimp only [U, V] at hf
    rw [finrank_reedSolomon f.inj (by omega), finrank_reedSolomon f.inj (by omega)] at hf
    omega
  obtain ⟨x, hx, hx'⟩ := Set.not_subset.mp (show ¬ (V : Set W) ⊆ U from hle)
  refine ⟨x, ?_⟩
  intro E he
  refine Submodule.span_induction (p := fun T _ => ∀ a, T x a = 0) ?_ ?_ ?_ ?_ he
  · rintro _ ⟨S, e, z, hs, het, _, rfl⟩ a
    rw [disturbed_apply]
    apply mul_eq_zero_of_right
    by_contra h
    have hc : x - e ∈ U := f.dit_support (a, x - e) h
    have hd : x - e ∈ V := reedSolomon_mono f.points (by omega) hc
    have hv : e ∈ V := by simpa using V.sub_mem hx hd
    have hn : e ≠ 0 := by
      intro hz
      rw [hz, sub_zero] at hc
      exact hx' hc
    have h₁ := card_lt_hammingNorm_add_of_mem_reedSolomon f.inj hv hn
    have h₂ := (hammingNorm_eq_support_card e).trans_le (card_le_card het)
    omega
  · exact fun _ => rfl
  · intro T Y _ _ ht hy a
    rw [Matrix.add_apply, ht, hy, zero_add]
  · intro c T _ ht a
    rw [Matrix.smul_apply, ht, smul_zero]

theorem raw_delay_excluded (hp : 0 < f.degree) (U : Space Σp one one) :
    (1 : Act Ωb one one) ∉ f.nativeBoundary.through (Clean one) (Clean one) U := by
  obtain ⟨x, hx⟩ := f.out_of_sector hp
  let y : Network.Wire one Ωb := fun _ => x
  intro h
  have he : (1 : Act Ωb one one) y y = 0 := by
    refine Submodule.span_induction (p := fun M _ => M y y = 0) ?_ ?_ ?_ ?_ h
    · rintro _ ⟨L, R, G, _, hr, _, rfl⟩
      rw [Matrix.mul_assoc, Matrix.mul_apply]
      refine sum_eq_zero fun a _ => mul_eq_zero_of_left ?_ _
      exact Finset.prod_eq_zero (mem_univ ()) (hx _ (hr () rfl) (a ()))
    · rfl
    · intro M N _ _ hm hn
      rw [Matrix.add_apply, hm, hn, zero_add]
    · intro a M _ hm
      rw [Matrix.smul_apply, hm, smul_zero]
  exact one_ne_zero ((Matrix.one_apply_eq (α := ℂ) y).symm.trans he)

end

end

/-!
## The protected polynomial SUM satisfies the wire-factor rule

This connects the full charged, two-pass native channel to the
same local submodule used in the substitution theorem. It is an
inclusion for the native interpreter. Compiling the interpreter's
internal vertices into a closed recipe alphabet is a separate step.
-/

section

local notation "Dq" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Dq ℂ
local notation "Rows" => Matrix Dq W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open Network

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

def sumOnWires (p : ℕ) [Fact p.Prime] : Act (fieldPorts p) two two :=
  (logicalSUM p).submatrix (twoBasis (fieldPorts p)) (twoBasis (fieldPorts p))

theorem sumOnWires_tp (p : ℕ) [Fact p.Prime] :
    (KrausFamily.single (sumOnWires p)).IsTP := by
  have h : (KrausFamily.single (logicalSUM p)).IsTP := by
    rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, logicalSUM_gram]
  exact h.reindex (twoBasis (fieldPorts p)) (twoBasis (fieldPorts p))

theorem two_outputs (L R : Op) :
    bank (A := two) (X := Σp) (Q := Ωb) (doublet L R) =
      (outputPair L R).submatrix (collect two Γi Σp).symm (twoBasis Σp) := by
  exact two_bank (Q := Ωb) (X := Σp) L R

theorem two_inputs (L R : Rows) :
    bank (A := two) (Q := Σp) (X := Ωb) (doublet L R) =
      (inputPair L R).submatrix (twoBasis Σp) (collect two Γi Σp).symm := by
  exact two_bank (Q := Σp) (X := Ωb) L R

def sumContract : Space Ωb two two :=
  f.nativeBoundary.through (Clean two) (Clean two) (Submodule.span ℂ {sumOnWires p})

def pairedBlocks (T : Both) : Act Ωb two two :=
  Network.blocks (A := two) (B := two) (S := Γi) (Q := Σp) T

private theorem rearrange_sum {X Y U V : Type} [Fintype Y] [Fintype V]
    (d : U ≃ X) (e : V ≃ Y) (T : Matrix X Y ℂ) (G : Matrix Y Y ℂ) (M : Matrix Y X ℂ) :
    (T * G * M).submatrix d d =
      T.submatrix d e * G.submatrix e e * M.submatrix e d := by
  rw [Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]

theorem native_sum_term {L R : Rows} (hl : f.Reads L) (hr : f.Reads R)
    {E F : Op} (he : E ∈ f.sector f.budget) (hf : F ∈ f.sector f.budget) :
    pairedBlocks (outputPair E F * logicalSUM p * inputPair L R) ∈ f.sumContract := by
  have h := f.nativeBoundary.factor (U := Submodule.span ℂ {sumOnWires p})
    (L := doublet L R) (R := doublet E F)
    (allows_pair hl hr) (allows_pair he hf) (Submodule.subset_span (Set.mem_singleton _))
  rw [two_inputs, two_outputs] at h
  have hv := rearrange_sum (collect two Γi Σp).symm (twoBasis Σp)
    (outputPair E F) (logicalSUM p) (inputPair L R)
  exact (congrArg (fun M => M ∈ f.sumContract) hv).mpr h

theorem native_sum_rule {T : Both} {n : ℕ} (h : f.SumHandoff n T) (hn : n ≤ f.budget) :
    pairedBlocks T ∈ f.sumContract := by
  obtain ⟨L, R, Y, hl, hr, hy, rfl⟩ := h
  refine Submodule.span_induction
    (p := fun M _ => pairedBlocks (M * logicalSUM p * inputPair L R) ∈ f.sumContract)
    ?_ ?_ ?_ ?_ (f.pair_sector_mono hn hy)
  · rintro _ ⟨E, he, F, hf, rfl⟩
    exact f.native_sum_term hl hr he hf
  · rw [Matrix.zero_mul, Matrix.zero_mul]
    exact f.sumContract.zero_mem
  · intro M N _ _ hm hn
    rw [Matrix.add_mul, Matrix.add_mul]
    exact f.sumContract.add_mem hm hn
  · intro a M _ hm
    rw [Matrix.smul_mul, Matrix.smul_mul]
    exact f.sumContract.smul_mem a hm

variable [Nonempty I] (hp : 0 < f.degree) {w : Waits I p} {A : Type} [DecidableEq A]
    (c : f.GuardClock (withTurns w) ↪ A) (F : Finset A)

/-- Span over all installed physical replacements and their hidden outcomes. -/
def nativeResponse : Space Σp (grid two Γi) (grid two Γi) :=
  Submodule.span ℂ {T | ∃ (d e : f.NativeStation (withTurns w)), ∃ i,
    (f.protectedSUM hp c F d e).op i = T}

theorem native_local_rule (hk : 0 < f.budget) (h : (hits c F).card ≤ 1) :
    grouping (f.nativeResponse hp c F) ≤ f.sumContract := by
  rintro _ ⟨T, ht, rfl⟩
  refine Submodule.span_induction (p := fun M _ => pairedBlocks M ∈ f.sumContract)
    ?_ ?_ ?_ ?_ ht
  · rintro _ ⟨d, e, i, rfl⟩
    exact f.native_sum_rule (f.protectedSUM_handoff hp c F d e hk h i) (h.trans hk)
  · exact f.sumContract.zero_mem
  · intro M N _ _ hm hn
    exact f.sumContract.add_mem hm hn
  · intro a M _ hm
    exact f.sumContract.smul_mem a hm

end

section

local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

open Network

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

/-!
## The full protected SUM as a member of a recursive gate library

A translation to the flat circuit language is required to agree
as a completely positive map, on all input matrices, at the same
marked physical addresses. It may use different internal records.
Both passes, private work wires and charged waits in the native
interpreter are retained in this test.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {G : Alphabet (fieldPorts p)} {m : ℕ} {w : Waits I p}

structure SumWiring (u : Stage G m Γi two two)
    (e : f.GuardClock (withTurns w) ↪ Fin m) where
  first : Network.Hardware G (Fin m) → f.NativeStation (withTurns w)
  second : Network.Hardware G (Fin m) → f.NativeStation (withTurns w)
  map_eq : ∀ h : Fin m → Bool, tally h ≤ 1 → ∀ a,
    (u.run h a).map =
      (f.protectedSUM hp e (Fintype.trueSet h) (first a) (second a)).map

include hk in
theorem sum_from_wiring {u : Stage G m Γi two two}
    {e : f.GuardClock (withTurns w) ↪ Fin m} (a : f.SumWiring hp u e)
    (hd : u.events.Nodup) (h : Fin m → Bool) (ht : tally h ≤ 1) :
    grouping (u.path h) ≤ f.sumContract := by
  have he : u.path h ≤ f.nativeResponse hp e (Fintype.trueSet h) := by
    rw [u.path_eq_span_histories h hd]
    apply Submodule.span_le.mpr
    rintro _ ⟨d, i, rfl⟩
    refine channel_span (U := f.nativeResponse hp e (Fintype.trueSet h)) (a.map_eq h ht d) ?_ i
    exact fun j => Submodule.subset_span ⟨a.first d, a.second d, j, rfl⟩
  rintro _ ⟨T, hT, rfl⟩
  exact f.native_local_rule hp e _ hk ((slot_hits e h).trans ht) (blocks_mem (he hT))

/-- A raw delay agrees on clean encoded inputs but is not a
substitute for a protected wait on the recursive boundary. -/
theorem raw_not_procedure {u : Stage G m Γi one one} {V : Device Σp one one}
    (hd : u.events.Nodup) (h : (1 : Act Ωb one one) ∈ grouping (u.path (fun _ => false))) :
    ¬ PhysicalProcedure (f.polynomialProbes hp hk) V u := by
  intro hv
  exact f.raw_delay_excluded hp _ ((hv.procedure hd).local_inclusion hd _
    (by rw [tally_false]; decide) h)

inductive RoutedRepair : {m : ℕ} → {A : Ports} → Stage G m Γi A A → Prop where
  | single {m : ℕ} {u : Stage G m Γi one one} {j : Bool} {z : Waits I p}
      {e : f.NativeClock (withTurns z) ↪ Fin m}
      (a : f.RepairWiring hp u j e) : RoutedRepair u
  | index {m n : ℕ} {A : Ports} {u : Stage G n Γi A A}
      (e : Fin n ↪ Fin m) (hu : RoutedRepair u) : RoutedRepair (u.index e)
  | pair {m : ℕ} {A B : Ports} {u : Stage G m Γi A A} {v : Stage G m Γi B B}
      (hu : RoutedRepair u) (hv : RoutedRepair v) : RoutedRepair (pairStages u v)
  | move {m : ℕ} {A B : Ports} {u : Stage G m Γi A A} (e : B ≃ A)
      (hu : RoutedRepair u) : RoutedRepair (moveStage e u)

theorem routed_repair {A : Ports} {u : Stage G m Γi A A}
    (h : f.RoutedRepair hp u) (hd : u.events.Nodup) :
    Repair (f.polynomialCoding hp hk) u := by
  induction h with
  | single a => exact f.repair_from_wiring hp hk a hd
  | index e _ a => exact .index (a (Net.only_once hd)) e
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

end

/-!
## Transverse procedures with the native polynomial recovery

Identify the proven polynomial correction sector with the span of
all local site errors. For a flat semitransversal recipe only the
clean intertwining equation and the two physical correction circuits
remain to be supplied.
-/

section

theorem sector_as_sites (n : ℕ) :
    f.sector n = siteImages (show Mat Ωb Σp from f.encodeWord) n := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨s, e, z, hs, he, hz, rfl⟩
    refine site_images_local _ _ hs ?_
    let P : QuditPauli p I := ⟨e, z, 0⟩
    refine (GenPauli.isSupportedOn_toMatrix (QuditPauli.phaseChar p) P).mono ?_
    intro i hi
    rcases GenPauli.mem_support.mp hi with hx | ht
    · exact he ((mem_wordSupport _ _).mpr hx)
    exact hz ((mem_wordSupport _ _).mpr ht)
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨s, R, hs, hr, rfl⟩
  exact f.site_sector ((product_support hr).mem_siteErrors hs)

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {G : Alphabet (fieldPorts p)} {m : ℕ} {A B : Ports}

theorem polynomial_site_code : SiteCode (f.polynomialCoding hp hk) f.budget := by
  intro R
  exact SetLike.ext_iff.mp (f.sector_as_sites _) R

theorem native_banked {u : Stage G m Γi A A} (hu : f.RoutedRepair hp u)
    (hd : u.events.Nodup) : Banked (f.polynomialCoding hp hk) u := by
  induction hu with
  | single a => exact .single (f.repair_from_wiring hp hk a hd)
  | index e _ a => exact .index (a (Net.only_once hd)) e
  | pair _ _ a b =>
    have hs := List.nodup_append.mp hd
    exact .pair (a hs.1) (b hs.2.1)
  | move e _ a => exact .move e (a hd)

theorem native_transverse {u : Stage G m Γi A B} {x y : Stage G m Γi A A}
    {j : Γi ↪ Fin m} {L : Γi → Act Σp B A} {V : Act Σp B A} {U : Space Σp B A}
    (hv : V ∈ U) (h : Encodes (f.polynomialCoding hp hk).encode L V)
    (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
    (hu : Transverse j L u) (hd : (x.events ++ (y.events ++ u.events)).Nodup) :
    Procedure (f.polynomialCoding hp hk) U (x.thenDo (y.thenDo u)) := by
  have hs := List.nodup_append.mp hd
  exact hu.procedure h hv (f.polynomial_site_code hp hk) hk
    (f.routed_repair hp hk hx hs.1)
    (f.native_banked hp hk hy (List.nodup_append.mp hs.2.1).1) hs.2.1

end

/-!
## Threshold from physical tests and checked native interpretations

Each symbol must have a flat circuit over the original alphabet.
A symbol may use direct physical marginal checks, two translated
native corrections and a tested or semitransversal body,
or the full protected SUM
interpreter. No global correctness statement is required. This is
a criterion for a library, not a construction of every recipe.
-/

section

variable [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {G : Alphabet (fieldPorts p)} {m : ℕ}

/-- The remaining obligations for an actual circuit library. -/
inductive Assembly :
    {A B : Ports} → Device Σp A B → Stage G m Γi A B → Prop where
  | direct {A B : Ports} {V : Device Σp A B} {u : Stage G m Γi A B}
      (a : PhysicalProcedure (f.polynomialProbes hp hk) V u) : Assembly V u
  | corrected {A B : Ports} {V : Device Σp A B}
      (x y : Stage G m Γi A A) (u : Stage G m Γi A B)
      (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
      (ideal : Stage.Exact (f.polynomialCoding hp hk) u V)
      (noisy : Stage.Deviates (f.polynomialCoding hp hk) f.budget (y.thenDo u) V) :
      Assembly V (x.thenDo (y.thenDo u))
  | transverse {A B : Ports} {V : Act Σp B A}
      {x y : Stage G m Γi A A} {u : Stage G m Γi A B}
      {j : Γi ↪ Fin m} {L : Γi → Act Σp B A}
      (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
      (body : Transverse j L u) (clean : Encodes (f.polynomialCoding hp hk).encode L V) :
      Assembly (KrausFamily.single V) (x.thenDo (y.thenDo u))
  | discard {A : Ports} {x y : Stage G m Γi A A}
      (hx : f.RoutedRepair hp x) (hy : f.RoutedRepair hp y)
      (v : Stage G m Γi A Network.start) :
      Assembly (traceWord Σp A) (x.thenDo (y.thenDo v))
  | sum {u : Stage G m Γi two two} {w : Waits I p} {e : f.GuardClock (withTurns w) ↪ Fin m}
      (a : f.SumWiring hp u e) : Assembly (KrausFamily.single (sumOnWires p)) u

theorem assembly_step {A B : Ports} {V : Device Σp A B} {u : Stage G m Γi A B}
    (a : f.Assembly hp hk V u) (hd : u.events.Nodup)
    (h : Fin m → Bool) (ht : tally h ≤ 1) :
    grouping (u.path h) ≤ f.nativeBoundary.through (Clean A) (Clean B)
      (Submodule.span ℂ (Set.range V.op)) := by
  cases a with
  | direct a => exact (a.procedure hd).local_inclusion hd h ht
  | corrected x y v hx hy hi hn =>
    have hs := List.nodup_append.mp hd
    have hs' := List.nodup_append.mp hs.2.1
    have hh := Procedure.of_repaired (f.routed_repair hp hk hx hs.1)
      (f.routed_repair hp hk hy hs'.1) hs.2.1 (Stage.exact_spread hi)
      (Stage.physical_spread (f.polynomialProbes hp hk).covers hn)
    exact hh.local_inclusion hd h ht
  | transverse hx hy body clean =>
    refine (f.native_transverse hp hk ?_ clean hx hy body hd).local_inclusion hd h ht
    exact Submodule.subset_span ⟨(), rfl⟩
  | discard hx hy v =>
    have hs := List.nodup_append.mp hd
    exact (discard_procedure (f.routed_repair hp hk hx hs.1)
      (f.routed_repair hp hk hy (List.nodup_append.mp hs.2.1).1) v).local_inclusion hd h ht
  | sum a =>
    have he : Set.range (KrausFamily.single (sumOnWires p)).op = {sumOnWires p} := by
      ext T
      exact ⟨fun ⟨_, h⟩ => h.symm, fun h => ⟨(), Eq.symm h⟩⟩
    rw [he]
    exact f.sum_from_wiring hp hk a hd h ht

open PhysicalClock

variable {w b : ℕ} (P : Book G (positionsOf I) m) (hs : P.Schedule w b)
    (ha : ∀ g, f.Assembly hp hk (G.gate g) (P.recipe g))

include hs ha in
theorem assembly_rule : P.LocalRule f.nativeBoundary 1 :=
  fun g => f.assembly_step hp hk (ha g) (hs.once g)

include hs ha in
theorem assembly_threshold {J O : Type} {Y : Ports}
    [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]
    (hw : 1 ≤ w) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (u : Net G J Network.start Y) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (read : Network.Wire Y Σp → O) {ε : ℝ} (hε : 0 < ε) :
    let r := depth 1 u.events.length ε
    0 < cap m 1 ∧ P.Overhead w b 1 ε r u ∧
    Fintype.card (P.Occurrence r u) = (P.compile r u).events.length ∧
    P.Accurate (f.polynomialCoding hp hk) r u read (cap m 1) ε :=
  ⟨cap_pos _ _, Book.LocalRule.physical_threshold (c := f.polynomialCoding hp hk)
    (f.assembly_rule hp hk P hs ha) hs hw hb hm (by decide) u hu hn ht read hε⟩

end

end

end

/-!
## Stochastic bound with the native polynomial comparison and readout

This specialization still requires the one-level matrix inclusions
and schedule for every symbol in a closed book. It fixes all
comparison data from the polynomial parameters. In particular
neither a decoder nor any recursive assertion is a hypothesis.
-/

section

open Network

local notation "Σp" => fieldPorts p
local notation "Γi" => positionsOf I
local notation "Ωb" => words Γi Σp

open PhysicalClock

variable {G : Alphabet (fieldPorts p)} {m w b : ℕ} {J O : Type} {Y : Ports}
    [Nonempty I] [Fintype J] [DecidableEq J] [Fintype O] [DecidableEq O]

theorem polynomial_book_threshold (hp : 0 < f.degree) (hk : 0 < f.budget)
    (P : Book G Γi m) (hs : P.Schedule w b) (hw : 1 ≤ w) (hb : 1 ≤ b) (hm : 1 ≤ m)
    (localProof : ∀ (g : G.Symbol) (h : Fin m → Bool), tally h ≤ 1 →
      grouping ((P.recipe g).path h) ≤ f.nativeBoundary.through
        (Clean (G.input g)) (Clean (G.output g)) (alphabetSpace G g))
    (u : Net G J Network.start Y) (hu : u.Simple) (hn : u.Numbered) (ht : u.Timed)
    (read : Network.Wire Y Σp → O) {ε : ℝ} (hε : 0 < ε) (μ : ℕ) :
    let r := depth 1 u.events.length ε
    0 < cap m 1 ^ μ ∧ P.Overhead w b 1 ε r u ∧
    ∀ (L Ξ : Type) [Fintype L] [DecidableEq L] [Fintype Ξ]
      (wire : J × Address m r → Option L), ReuseLE wire μ →
      ∀ (law : FaultRecordLaw L Ξ), (∀ a, law.rates a ≤ cap m 1 ^ μ) →
      ∀ (d : Finset L × Ξ → Network.Hardware G (sites m r J)),
        IsProbDist (P.average (f.polynomialCoding hp hk) r u read wire law d) ∧
          statDist (P.average (f.polynomialCoding hp hk) r u read wire law d)
            (u.expected read) ≤ ε := by
  have hc : P.LocalRule (f.polynomialCoding hp hk).cut 1 := localProof
  exact hc.stochastic_threshold hs hw hb hm (by decide) u hu hn ht read hε μ

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame
