/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Rectangle.Reset
import FTQCLean.FT.AharonovBenOr.Gadget.Repetition.QuantumThreshold
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The SUM rectangle on arbitrary inputs

Two corrections followed by a SUM on one ledger, comparison decoders, and the reduction when one
input block is damaged.
-/

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

/-!
## Two independent incoming decoder factors

The logical labels are kept as a joint reference, so all equalities
of columns are matrix identities. The two physical word registers
are in the address order used by the native transversal SUM.
-/

def outputPair (L R : Op) : Cols := Matrix.of fun y q =>
  L (fun i => y (none, i)) q.1 * R (fun i => y (some (), i)) q.2

def inputPair (L R : Rows) : Matrix Log Pair ℂ := Matrix.of fun q y =>
  L q.1 (fun i => y (none, i)) * R q.2 (fun i => y (some (), i))

omit [Fintype I] [DecidableEq I] in
theorem output_input (L R : Op) (A B : Rows) :
    outputPair L R * inputPair A B = coupled (L * A) (R * B) := by
  ext y x
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, inputPair, outputPair, coupled,
    Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

def asColumns : (Log × Pair → ℂ) →ₗ[ℂ] Cols where
  toFun v := Matrix.of fun x q => v (q, x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def asState : Cols →ₗ[ℂ] (Log × Pair → ℂ) where
  toFun E x := E x.2 x.1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem asState_mul (A : Both) (E : Cols) :
    asState (A * E) = onPair A (asState E) := rfl

theorem asColumns_on (A : Both) (v : Log × Pair → ℂ) :
    asColumns (onPair A v) = A * asColumns v := rfl

def logicalSUM (q : ℕ) : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ :=
  Matrix.of fun y x =>
  if (y.1, y.2 - y.1) = x then 1 else 0

def labelColumns (q : ℕ) (x : (ZMod q × ZMod q) × (ZMod q × ZMod q)) : ℂ :=
  (1 : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ) x.2 x.1

omit [DecidableEq I] in
theorem code_columns :
    f.code (labelColumns p) = asState (outputPair f.encodeWord f.encodeWord) := by
  funext x
  change (∑ q : Log, (1 : Gate) q x.1 * outputPair f.encodeWord f.encodeWord x.2 q) = _
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, sum_ite_eq',
    mem_univ, ite_true]
  rfl

omit [DecidableEq I] in
theorem sum_columns :
    asColumns (f.code (sumLabels (labelColumns p))) =
      outputPair f.encodeWord f.encodeWord * logicalSUM p := by
  ext x q
  rw [Matrix.mul_apply]
  refine sum_congr rfl fun a _ => ?_
  change (1 : Gate) (a.1, a.2 - a.1) q * _ = _
  rw [Matrix.one_apply, mul_comm]
  rfl

theorem perturbed_columns (a z b t : W) :
    asState (outputPair (f.disturbed a z) (f.disturbed b t)) =
      onPair (QuditPauli.toMatrix (pairWeyl a z b t)) (f.code (labelColumns p)) := by
  funext ⟨q, v⟩
  obtain ⟨x, y, rfl⟩ := wireWords_surjective v
  rw [onPair_pairWeyl, code_columns]
  change f.disturbed a z x q.1 * f.disturbed b t y q.2 =
    (_ * _) * (f.encodeWord (x - a) q.1 * f.encodeWord (y - b) q.2)
  rw [disturbed_apply, disturbed_apply]
  exact mul_mul_mul_comm _ _ _ _

def outputLeft (R : Op) : Op →ₗ[ℂ] Cols where
  toFun L := outputPair L R
  map_add' _ _ := by ext; exact add_mul _ _ _
  map_smul' _ _ := by ext; exact mul_assoc _ _ _

def outputRight (L : Op) : Op →ₗ[ℂ] Cols where
  toFun R := outputPair L R
  map_add' _ _ := by ext; exact mul_add _ _ _
  map_smul' _ _ := by ext; exact mul_left_comm _ _ _

theorem state_mem {L R : Op} {a b : ℕ} (hl : L ∈ f.sector a) (hr : R ∈ f.sector b) :
    asState (outputPair L R) ∈ tier (a + b) (f.code (labelColumns p)) := by
  let V := tier (a + b) (f.code (labelColumns p))
  change L ∈ V.comap (asState.comp (outputLeft R))
  refine (Submodule.span_le.mpr ?_) hl
  rintro _ ⟨S, e, z, hs, he, hz, rfl⟩
  change R ∈ V.comap (asState.comp (outputRight (f.disturbed e z)))
  refine (Submodule.span_le.mpr ?_) hr
  rintro _ ⟨T, u, v, ht, hu, hv, rfl⟩
  change asState (outputPair (f.disturbed e z) (f.disturbed u v)) ∈ V
  rw [perturbed_columns]
  exact mem_tier ((card_union_le _ _).trans (Nat.add_le_add hs ht))
    (Submodule.subset_span ⟨_, pairWeyl_support he hz hu hv, rfl⟩)

/-!
## Logical SUM and its outgoing physical factors

Reversing the reference-column identification retains all phases.
In particular the outgoing expression is a coherent span of products.
It need not be a convex mixture of errors or a single fixed support.
-/

section

def pairSector (n : ℕ) : Submodule ℂ Cols :=
  Submodule.span ℂ {V | ∃ L ∈ f.sector n, ∃ R ∈ f.sector n, V = outputPair L R}

theorem pair_sector_of_pauli (P : QuditPauli p (Wire I)) {S : Finset I} {n : ℕ}
    (hs : S.card ≤ n) (hp : P.support ⊆ region S) :
    QuditPauli.toMatrix P * outputPair f.encodeWord f.encodeWord ∈ f.pairSector n := by
  let x (j : Option Unit) : W := fun i => P.x (j, i)
  let z (j : Option Unit) : W := fun i => P.z (j, i)
  have hx (j) : wordSupport (x j) ⊆ S := by
    intro i hi
    exact (mem_region S (j, i)).mp (hp (GenPauli.mem_support.mpr
      (Or.inl ((mem_wordSupport (x j) i).mp hi))))
  have hz (j) : wordSupport (z j) ⊆ S := by
    intro i hi
    exact (mem_region S (j, i)).mp (hp (GenPauli.mem_support.mpr
      (Or.inr ((mem_wordSupport (z j) i).mp hi))))
  let l := f.disturbed (x none) (z none)
  let r := f.disturbed (x (some ())) (z (some ()))
  have hw (u : Pair) : u = wireWords (fun i => u (none, i)) (fun i => u (some (), i)) := by
    obtain ⟨a, b, rfl⟩ := wireWords_surjective u
    rfl
  have he : QuditPauli.toMatrix P * outputPair f.encodeWord f.encodeWord =
      QuditPauli.phaseChar p P.phase • outputPair l r := by
    ext y q
    obtain ⟨a, b, rfl⟩ := wireWords_surjective y
    change (QuditPauli.toMatrix P *ᵥ (fun w => outputPair f.encodeWord f.encodeWord w q))
      (wireWords a b) = _
    rw [pauli_mulVec, Matrix.smul_apply, smul_eq_mul]
    rw [hw P.x, hw P.z, wireWords_sub, wireWords_dot, AddChar.map_add_eq_mul]
    change (_ * (_ * _)) * (f.encodeWord (a - x none) q.1 *
      f.encodeWord (b - x (some ())) q.2) =
        _ * (f.disturbed (x none) (z none) a q.1 *
          f.disturbed (x (some ())) (z (some ())) b q.2)
    rw [disturbed_apply, disturbed_apply]
    rw [mul_assoc, mul_mul_mul_comm (QuditPauli.phaseChar p _) (QuditPauli.phaseChar p _)]
    rfl
  rw [he]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, f.disturbed_mem hs _ _ (hx none)
    (hz none), _, f.disturbed_mem hs _ _ (hx (some ())) (hz (some ())), rfl⟩)

theorem sum_factor {V : Cols} {n : ℕ}
    (hv : asState V ∈ tier n (f.code (sumLabels (labelColumns p)))) :
    ∃ Y ∈ f.pairSector n, V = Y * logicalSUM p := by
  let L := (f.pairSector n).map (pre (logicalSUM p))
  suffices V ∈ L by
    obtain ⟨Y, hy, he⟩ := this
    exact ⟨Y, hy, he.symm⟩
  change asColumns (asState V) ∈ L
  apply tier_induction hv
  intro S hs v h
  change v ∈ L.comap asColumns
  refine (Submodule.span_le.mpr ?_) h
  rintro _ ⟨P, hp, rfl⟩
  change asColumns (onPair _ _) ∈ L
  rw [asColumns_on, sum_columns, ← Matrix.mul_assoc]
  exact Submodule.mem_map_of_mem (f.pair_sector_of_pauli P hs hp)

variable {w : Waits I p} {A : Type} [DecidableEq A]

theorem transversal_factor (c : f.Clock w ↪ A) (F : Finset A) (d : f.Devices w)
    (u : (f.transversal c F d).Outcome) {X Y : Op} {a b n : ℕ}
    (hx : X ∈ f.sector a) (hy : Y ∈ f.sector b)
    (hn : a + b + (sumDrawColumns c F).card ≤ n) :
    ∃ Z ∈ f.pairSector n,
      (f.transversal c F d).operator u * outputPair X Y = Z * logicalSUM p := by
  let P := f.transversal c F d
  apply f.sum_factor
  rw [asState_mul]
  apply tier_induction (f.state_mem hx hy)
  intro S hs v hv
  have he : nativeSUMColumns P = sumDrawColumns c F :=
    native_columns_from_pairedClock _ F P (d.gate.marked _ _)
  have h := nativeSUM_encoded_mem P (fullSchedule I).order_nodup (fullSchedule I).all_lanes
    f.points f.nz f.degree S (labelColumns p) hv u
  apply mem_tier _ h
  rw [he]
  exact (card_union_le _ _).trans ((Nat.add_le_add hs le_rfl).trans hn)

end

/-!
## A physical two-block rectangle on completely arbitrary input

Each block undergoes two real leading passes. The last pass is
followed by the actual transversal SUM. A single joint budget covers
the factory, each wait, both passes on both blocks, and the SUM.
The conclusion is an identity of matrices before any input is chosen.
It applies to one bad input block as well as to two bad inputs.
-/

section

/-- The logical operation stands between two independent local decoders
and a coherent span of outgoing error factors. -/
def SumHandoff (n : ℕ) (T : Both) : Prop :=
  ∃ (L R : Rows) (Y : Cols), f.Reads L ∧ f.Reads R ∧ Y ∈ f.pairSector n ∧
    T = Y * logicalSUM p * inputPair L R

variable {w : Waits I p} {A : Type} [DecidableEq A]

/-- Local handoffs can carry distinct budgets, and the transversal
gate can have its own marks. None of the three has to be clean. -/
theorem carry_sum (c : f.Clock w ↪ A) (F : Finset A) (d : f.Devices w)
    (u : (f.transversal c F d).Outcome) {X Y : Matrix W W ℂ} {a b n : ℕ}
    (hx : f.Handoff a X) (hy : f.Handoff b Y)
    (hn : a + b + (sumDrawColumns c F).card ≤ n) :
    f.SumHandoff n ((f.transversal c F d).operator u * coupled X Y) := by
  obtain ⟨V, L, hv, hl, rfl⟩ := hx
  obtain ⟨Z, R, hz, hr, rfl⟩ := hy
  obtain ⟨J, hj, he⟩ := f.transversal_factor c F d u hv hz hn
  refine ⟨L, R, J, hl, hr, hj, ?_⟩
  rw [← output_input, ← Matrix.mul_assoc, he]

variable [Nonempty I] (hp : 0 < f.degree)
  (a b : f.NativeClock (withTurns w) ↪ A) (F : Finset A)
  (d e : f.NativeStation (withTurns w))

def guardedSUM : KrausFamily Pair Pair :=
  let P := f.transversal (bodyPart (f.testedClock b)) F e.rest
  (KrausFamily.mk P.Outcome P.operator).comp
    (together (f.doubleRepair F hp a b d e false) (f.doubleRepair F hp a b d e true))

theorem guardedSUM_tp : (f.guardedSUM hp a b F d e).IsTP := by
  unfold guardedSUM
  apply KrausFamily.IsTP.comp
  · exact (f.transversal (bodyPart (f.testedClock b)) F e.rest).operator_complete
  apply together_tp
  · exact f.doubleRepair_tp F hp a b d e false
  exact f.doubleRepair_tp F hp a b d e true

theorem guardedSUM_handoff (hk : 0 < f.budget)
    (h : (hits a F).card + (hits b F).card ≤ 1)
    (l : (f.guardedSUM hp a b F d e).Index) :
    f.SumHandoff (hits b F).card ((f.guardedSUM hp a b F d e).op l) :=
  f.carry_sum (bodyPart (f.testedClock b)) F e.rest l.1
    (f.doubleRepair_handoff F hp a b d e false hk h l.2.1)
    (f.doubleRepair_handoff F hp a b d e true hk h l.2.2)
    (f.total_charge b F)

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

/-!
## Keeping the undamaged input when its neighbor is arbitrary

These are rectangular-matrix statements. The defective port can be
entangled with the good port or the reference, and has its entire
physical dimension as input. Its local operator is absorbed before
the intended SUM. There is no extra paid occurrence on either port.
-/

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

def pack {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ) : Matrix Pair (X × Y) ℂ :=
  Matrix.of fun w x => A (fun i => w (none, i)) x.1 * B (fun i => w (some (), i)) x.2

theorem input_pack {X Y : Type} (L R : Rows) (A : Matrix W X ℂ) (B : Matrix W Y ℂ) :
    inputPair L R * pack A B = (L * A) ⊗ₖ (R * B) := by
  rw [Matrix.mul_kronecker_mul]
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp wireWordsEquiv]
  rfl

variable {n : ℕ} {T : Matrix (WordPair I p) (WordPair I p) ℂ}

theorem keep_control (h : f.SumHandoff n T) {E : Op} (he : E ∈ f.sector f.budget) :
    ∃ (Y : Cols) (A : Rows), Y ∈ f.pairSector n ∧
      T * pack E (1 : Matrix W W ℂ) = Y * logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ A) := by
  obtain ⟨L, R, Y, hl, _, hy, rfl⟩ := h
  obtain ⟨c, hc⟩ := hl E he
  refine ⟨Y, c • R, hy, ?_⟩
  rw [Matrix.mul_assoc, input_pack, hc, Matrix.mul_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem keep_target (h : f.SumHandoff n T) {E : Op} (he : E ∈ f.sector f.budget) :
    ∃ (Y : Cols) (A : Rows), Y ∈ f.pairSector n ∧
      T * pack (1 : Matrix W W ℂ) E = Y * logicalSUM p * (A ⊗ₖ (1 : Matrix Q Q ℂ)) := by
  obtain ⟨L, R, Y, _, hr, hy, rfl⟩ := h
  obtain ⟨c, hc⟩ := hr E he
  refine ⟨Y, c • L, hy, ?_⟩
  rw [Matrix.mul_assoc, input_pack, hc, Matrix.mul_one,
    Matrix.smul_kronecker, Matrix.kronecker_smul]

theorem read_pair {L R : Rows} (hl : f.Reads L) (hr : f.Reads R)
    {E : Cols} (he : E ∈ f.pairSector n) (hn : n ≤ f.budget) :
    ∃ c : ℂ, inputPair L R * E = c • (1 : Gate) := by
  let S := Submodule.span ℂ ({1} : Set Gate)
  have h : f.pairSector n ≤ S.comap (post (inputPair L R)) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨A, ha, B, hb, rfl⟩
    obtain ⟨a, h₁⟩ := hl A (f.sector_mono hn ha)
    obtain ⟨b, h₂⟩ := hr B (f.sector_mono hn hb)
    change inputPair L R * pack A B ∈ S
    rw [input_pack, h₁, h₂, Matrix.smul_kronecker, Matrix.kronecker_smul,
      Matrix.one_kronecker_one]
    exact S.smul_mem _ (S.smul_mem _ (Submodule.subset_span (Set.mem_singleton _)))
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (show inputPair L R * E ∈ S from h he)
  exact ⟨c, hc.symm⟩

theorem keep_both (h : f.SumHandoff n T) {E : Cols} {m : ℕ}
    (he : E ∈ f.pairSector m) (hm : m ≤ f.budget) :
    ∃ Y ∈ f.pairSector n, T * E = Y * logicalSUM p := by
  obtain ⟨L, R, Y, hl, hr, hy, rfl⟩ := h
  obtain ⟨c, hc⟩ := f.read_pair hl hr he hm
  refine ⟨c • Y, Submodule.smul_mem _ _ hy, ?_⟩
  rw [Matrix.mul_assoc, hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]

theorem pair_encoder_mem (n : ℕ) : outputPair f.encodeWord f.encodeWord ∈ f.pairSector n :=
  Submodule.subset_span ⟨_, f.encoder_mem n, _, f.encoder_mem n, rfl⟩

theorem pair_sector_mono {a b : ℕ} (h : a ≤ b) : f.pairSector a ≤ f.pairSector b := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨L, hl, R, hr, rfl⟩
  exact Submodule.subset_span ⟨_, f.sector_mono h hl, _, f.sector_mono h hr, rfl⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

section

open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

/-!
## Two corrections followed by one SUM on a single occurrence ledger

The first stage contains no transversal operation. Its shorter
alphabet is included in the full second-stage alphabet only to
reuse the physical recovery interpreter. There is no fault slot
or cost for a missing first SUM.
-/

section

open Function.Embedding

section Clock

variable {X Y A : Type} [Fintype X] [Fintype Y] [DecidableEq A]

def twoWindows (inc : X ↪ Y) (c : X ⊕ Y ↪ A) (F : Finset A) : Finset (Y ⊕ Y) :=
  (hits c F).map (sumMap inc (Function.Embedding.refl Y))

theorem twoWindows_count [DecidableEq (Y ⊕ Y)] (inc : X ↪ Y) (c : X ⊕ Y ↪ A) (F : Finset A) :
    (hits inl (twoWindows inc c F)).card + (hits inr (twoWindows inc c F)).card =
      (hits c F).card := by
  have h (S : Finset (Y ⊕ Y)) :
      (hits inl S).card + (hits inr S).card = S.card := by
    have he : (univ.filter fun i => i ∈ S) = S := by ext; simp
    calc
      _ = (univ.filter fun i => i ∈ S).card := by
        conv_rhs => rw [card_filter, Fintype.sum_sum_type]
        rw [hits, hits, card_filter, card_filter]
        rfl
      _ = S.card := congrArg Finset.card he
  rw [h, twoWindows, card_map]

private theorem count_without_gate {S T U V : Type} [Fintype S] [Fintype T]
    [Fintype U] [Fintype V] :
    Fintype.card (((S ⊕ T) ⊕ U) ⊕ ((S ⊕ T ⊕ V) ⊕ U)) + Fintype.card V =
      2 * Fintype.card ((S ⊕ T ⊕ V) ⊕ U) := by
  simp only [Fintype.card_sum]
  omega

end Clock

abbrev FirstPass (w : Waits I p) :=
  ((Bool × (Σ b, I × f.FullPort b)) ⊕ IncomingClock (f.schedule w)) ⊕
    (Bool × Σ b, f.Internal (!b))

def firstInclude (w : Waits I p) : f.FirstPass w ↪ f.NativeClock w :=
  sumMap (sumMap (Function.Embedding.refl _) inl) (Function.Embedding.refl _)

abbrev GuardClock (w : Waits I p) := f.FirstPass w ⊕ f.NativeClock w

theorem guard_count (w : Waits I p) :
    Fintype.card (f.GuardClock w) + Fintype.card (SUMClock I p (fullSchedule I).order) =
      2 * Fintype.card (f.NativeClock w) :=
  count_without_gate

variable [Nonempty I] (hp : 0 < f.degree) {w : Waits I p} {A : Type} [DecidableEq A]
  (c : f.GuardClock (withTurns w) ↪ A) (F : Finset A)
  (d e : f.NativeStation (withTurns w))

open scoped _root_.Classical in
def protectedSUM : KrausFamily Pair Pair :=
  f.guardedSUM hp inl inr (twoWindows (f.firstInclude (withTurns w)) c F) d e

theorem protectedSUM_tp : (f.protectedSUM hp c F d e).IsTP := by
  classical
  unfold protectedSUM
  apply guardedSUM_tp

omit [Nonempty I] in
theorem handoff_mono {a b : ℕ} {T : Both} (h : a ≤ b)
    (ht : f.SumHandoff a T) : f.SumHandoff b T := by
  obtain ⟨L, R, Y, hl, hr, hy, hz⟩ := ht
  exact ⟨L, R, Y, hl, hr, f.pair_sector_mono h hy, hz⟩

theorem compressed_handoff
    [DecidableEq (f.NativeClock (withTurns w) ⊕ f.NativeClock (withTurns w))]
    (S : Finset (f.NativeClock (withTurns w) ⊕ f.NativeClock (withTurns w))) (n : ℕ)
    (hk : 0 < f.budget) (h : n ≤ 1) (he : (hits inl S).card + (hits inr S).card = n)
    (l : (f.guardedSUM hp inl inr S d e).Index) :
    f.SumHandoff n ((f.guardedSUM hp inl inr S d e).op l) :=
  f.handoff_mono ((Nat.le_add_left _ _).trans he.le)
    (f.guardedSUM_handoff hp inl inr S d e hk (he.le.trans h) l)

theorem protectedSUM_handoff (hk : 0 < f.budget) (h : (hits c F).card ≤ 1) :
    ∀ l, f.SumHandoff (hits c F).card ((f.protectedSUM hp c F d e).op l) := by
  classical
  unfold protectedSUM
  exact f.compressed_handoff hp d e _ _ hk h (twoWindows_count _ _ _)

end

/-!
## A boundary that cannot be skipped

Correctable inputs alone do not determine arbitrary-input behavior.
In particular a full-rank block operator cannot be a clean reset or a
single pair of decoder and outgoing factors when the block has more
than one site.
-/

theorem handoff_rank {n : ℕ} {T : Matrix W W ℂ} (h : f.Handoff n T) :
    T.rank ≤ p := by
  obtain ⟨E, L, _, _, rfl⟩ := h
  exact ((Matrix.rank_mul_le_left E L).trans (Matrix.rank_le_card_width E)).trans
    (ZMod.card p).le

theorem uncorrected_identity (h : 1 < Fintype.card I) (n : ℕ) :
    ¬ f.Handoff n (1 : Matrix W W ℂ) := by
  intro he
  have hn := f.handoff_rank he
  rw [Matrix.rank_one, Fintype.card_fun, ZMod.card] at hn
  have hp := (Fact.out : p.Prime).one_lt
  have hh := Nat.pow_lt_pow_right hp h
  rw [pow_one] at hh
  exact (not_lt_of_ge hn) hh

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end

section

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

open RecoveryFaultSets RecoveryLaneFault

noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime] (f : PolynomialFrame I p)

local notation "W" => JointExtractionFault.Word I p
local notation "Q" => ZMod p
local notation "Pair" => WordPair I p
local notation "Log" => (ZMod p × ZMod p)
local notation "Op" => Matrix W Q ℂ
local notation "Rows" => Matrix Q W ℂ
local notation "Cols" => Matrix Pair Log ℂ
local notation "Both" => Matrix Pair Pair ℂ
local notation "Gate" => Matrix Log Log ℂ

/-!
## A normalized comparison decoder

A clean live recovery, followed by restriction to its proved range,
gives a decoder for arbitrary words. This is a mathematical comparison
map at a cut. It does not add an uncharged recovery to the device.
-/

section

/-- A decoder includes all hidden Kraus outcomes. -/
structure ReadDecoder where
  family : KrausFamily W Q
  complete : family.IsTP
  reads : ∀ i, f.Reads (family.op i)

theorem restrict_tp (K : KrausFamily W W) (h : K.IsTP) (L : K.Index → Rows)
    (hL : ∀ i, K.op i = f.encodeWord * L i) : (KrausFamily.mk K.Index L).IsTP := by
  change ∑ i, (K.op i)ᴴ * K.op i = 1 at h
  change ∑ i, (L i)ᴴ * L i = 1
  refine Eq.trans ?_ h
  exact sum_congr rfl fun i _ => by
    rw [hL, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc f.encodeWordᴴ,
      f.encodeWord_gram, Matrix.one_mul]

theorem decoder_from_reset (K : KrausFamily W W) (ht : K.IsTP)
    (hr : ∀ i, f.Resets (K.op i)) (hc : ∀ i, f.Confining 0 (K.op i)) :
    Nonempty f.ReadDecoder := by
  choose L hl he using fun i => f.reads_of_reset (hr i) (hc i)
  exact ⟨⟨KrausFamily.mk K.Index L, f.restrict_tp K ht L he, hl⟩⟩

theorem clean_decoder [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) :
    Nonempty f.ReadDecoder := by
  classical
  let w : Waits I p := fun _ _ => []
  let c := Function.Embedding.refl (f.NativeClock (withTurns w))
  let d : f.NativeStation (withTurns w) :=
    ⟨fun _ z _ => f.omitHardware z 0, fun _ z => f.omitReserve z 0, f.skip _⟩
  have h : (hits c ∅).card = 0 := (quiet_hits c ∅).mpr fun _ => notMem_empty _
  refine f.decoder_from_reset (f.liveRepair hp c ∅ d false)
    (f.liveRepair_tp hp c ∅ d false) (f.liveRepair_reset hp c ∅ d h false) ?_
  intro i
  have hz : f.repairCharge c ∅ false = 0 :=
    Nat.eq_zero_of_le_zero ((f.repair_le c ∅ false).trans h.le)
  have he := f.liveRepair_confines ∅ hp c d false (h.le.trans (by decide)) hk i
  rwa [hz] at he

def comparisonDecoder [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget) : f.ReadDecoder :=
  Classical.choice (f.clean_decoder hp hk)

variable {f}

def ReadDecoder.pair (d : f.ReadDecoder) : KrausFamily Pair Log :=
  (d.family.prod d.family).reindex wireWordsEquiv.symm (Equiv.refl _)

theorem ReadDecoder.pair_tp (d : f.ReadDecoder) : d.pair.IsTP :=
  (d.complete.prod d.complete).reindex _ _

theorem ReadDecoder.pair_reads (d : f.ReadDecoder) (i : d.pair.Index)
    {E : Cols} {n : ℕ} (he : E ∈ f.pairSector n) (hn : n ≤ f.budget) :
    ∃ c : ℂ, d.pair.op i * E = c • (1 : Gate) :=
  f.read_pair (d.reads i.1) (d.reads i.2) he hn

theorem pack_gram {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ) :
    (pack A B)ᴴ * pack A B = (Aᴴ * A) ⊗ₖ (Bᴴ * B) := by
  rw [Matrix.mul_kronecker_mul, ← Matrix.conjTranspose_kronecker]
  ext x y
  rw [Matrix.mul_apply, ← Equiv.sum_comp wireWordsEquiv]
  rfl

end

/-!
## Normalizing the operation on the damaged neighbor

The Kraus coefficient of a correctable port need not have unit modulus.
The full physical channel supplies exactly the Gram identity needed on
the other port. This calculation never divides by the mass of a history.
-/

section

theorem logicalSUM_gram (q : ℕ) [Fact q.Prime] :
    (logicalSUM q)ᴴ * logicalSUM q = 1 := by
  let e : (ZMod q × ZMod q) ≃ (ZMod q × ZMod q) :=
    ⟨fun y => (y.1, y.2 - y.1), fun x => (x.1, x.2 + x.1),
      fun _ => Prod.ext rfl (sub_add_cancel _ _),
      fun _ => Prod.ext rfl (add_sub_cancel_right _ _)⟩
  have h : logicalSUM q =
      (1 : Matrix (ZMod q × ZMod q) (ZMod q × ZMod q) ℂ).submatrix e (Equiv.refl _) := by
    ext
    rw [Matrix.submatrix_apply, Matrix.one_apply]
    rfl
  rw [h, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv, Matrix.conjTranspose_one,
    Matrix.one_mul, Matrix.submatrix_one_equiv]

section General

variable {A B C : Type} [Fintype A] [Fintype B] [Fintype C] [DecidableEq A]
    [DecidableEq B] [DecidableEq C]

omit [Fintype A] [DecidableEq C] in
theorem strip_isometry {K : KrausFamily A C} (ht : K.IsTP) {V : Matrix C B ℂ}
    (hv : Vᴴ * V = 1) (M : K.Index → Matrix B A ℂ) (he : ∀ i, K.op i = V * M i) :
    ∑ i, (M i)ᴴ * M i = 1 := by
  refine Eq.trans ?_ (show ∑ i, (K.op i)ᴴ * K.op i = 1 from ht)
  refine sum_congr rfl fun i _ => ?_
  rw [he, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ, hv, Matrix.one_mul]

omit [Fintype A] [DecidableEq C] in
theorem strip_control (b : B) {J : Type} [Fintype J] (M : J → Matrix C A ℂ)
    (h : ∑ i, ((1 : Matrix B B ℂ) ⊗ₖ M i)ᴴ * ((1 : Matrix B B ℂ) ⊗ₖ M i) = 1) :
    (KrausFamily.mk J M).IsTP := by
  change ∑ i, (M i)ᴴ * M i = 1
  ext x y
  have he := congrArg (fun U : Matrix (B × A) (B × A) ℂ => U (b, x) (b, y)) h
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.one_apply_eq, one_mul, Matrix.one_apply, Prod.mk.injEq, true_and, eq_self] using he

omit [Fintype A] [DecidableEq C] in
theorem strip_target (b : B) {J : Type} [Fintype J] (M : J → Matrix C A ℂ)
    (h : ∑ i, (M i ⊗ₖ (1 : Matrix B B ℂ))ᴴ * (M i ⊗ₖ (1 : Matrix B B ℂ)) = 1) :
    (KrausFamily.mk J M).IsTP := by
  change ∑ i, (M i)ᴴ * M i = 1
  ext x y
  have he := congrArg (fun U : Matrix (A × B) (A × B) ℂ => U (x, b) (y, b)) h
  simpa only [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Matrix.conjTranspose_one, Matrix.one_mul, Matrix.sum_apply, Matrix.kronecker_apply,
    Matrix.one_apply_eq, mul_one, Matrix.one_apply, Prod.mk.injEq, and_true, eq_self] using he

end General

variable {f} (d : f.ReadDecoder) (K : KrausFamily (WordPair I p) (WordPair I p))

def ReadDecoder.compare {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ) :
    KrausFamily (X × Y) Log :=
  d.pair.comp (K.comp (KrausFamily.single (pack A B)))

theorem ReadDecoder.compare_tp (ht : K.IsTP)
    {X Y : Type} [DecidableEq X] [DecidableEq Y]
    {A : Matrix W X ℂ} {B : Matrix W Y ℂ} (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) :
    (d.compare K A B).IsTP := by
  refine d.pair_tp.comp (ht.comp ?_)
  rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single,
    pack_gram, ha, hb, Matrix.one_kronecker_one]

theorem ReadDecoder.compare_op {X Y : Type} (A : Matrix W X ℂ) (B : Matrix W Y ℂ)
    (i : (d.compare K A B).Index) :
    (d.compare K A B).op i = d.pair.op i.1 * (K.op i.2.1 * pack A B) := rfl

end

/-!
## Arbitrary-input reduction for the whole protected SUM channel

At a comparison cut a bad neighbor is a normalized local channel
from a whole physical block to one logical qudit. The label still
contains both recovery records, the SUM record and the comparison
outcome. The healthy two-port conclusion is equality of channels
tensored with any finite reference.
-/

section

def KeepsControl (K : KrausFamily (Q × W) Log) : Prop :=
  ∃ L : K.Index → Rows, (KrausFamily.mk K.Index L).IsTP ∧
    ∀ i, K.op i = logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ L i)

def KeepsTarget (K : KrausFamily (W × Q) Log) : Prop :=
  ∃ L : K.Index → Rows, (KrausFamily.mk K.Index L).IsTP ∧
    ∀ i, K.op i = logicalSUM p * (L i ⊗ₖ (1 : Matrix Q Q ℂ))

def KeepsBoth (K : KrausFamily Log Log) : Prop :=
  ∀ (R : Type) [Fintype R] [DecidableEq R] (ρ : Matrix (Log × R) (Log × R) ℂ),
    (K.tensorRight R).map ρ = ((KrausFamily.single (logicalSUM p)).tensorRight R).map ρ

def ReducesPair (K : KrausFamily (W × W) Log) : Prop :=
  ∃ L R : K.Index → Rows, (KrausFamily.mk K.Index fun i => L i ⊗ₖ R i).IsTP ∧
    ∀ i, K.op i = logicalSUM p * (L i ⊗ₖ R i)

variable {f} (d : f.ReadDecoder) {K : KrausFamily (WordPair I p) (WordPair I p)}
    {n : ℕ} (ht : K.IsTP) (hh : ∀ i, f.SumHandoff n (K.op i)) (hn : n ≤ f.budget)

include ht hh hn

theorem ReadDecoder.keep_control :
    KeepsControl (d.compare K f.encodeWord (1 : Matrix W W ℂ)) := by
  let T := d.compare K f.encodeWord (1 : Matrix W W ℂ)
  have hT : T.IsTP := d.compare_tp K ht f.encodeWord_gram (by simp)
  have fact (i : T.Index) : ∃ L : Rows, T.op i =
      logicalSUM p * ((1 : Matrix Q Q ℂ) ⊗ₖ L) := by
    obtain ⟨Y, A, hy, he⟩ := f.keep_control (hh i.2.1) (f.encoder_mem _)
    obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
    refine ⟨c • A, ?_⟩
    rw [show T.op i = _ from d.compare_op _ _ _ i, he, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.kronecker_smul, Matrix.mul_smul]
  choose L hL using fact
  exact ⟨L, strip_control (0 : Q) L (strip_isometry hT (logicalSUM_gram p) _ hL), hL⟩

theorem ReadDecoder.keep_target :
    KeepsTarget (d.compare K (1 : Matrix W W ℂ) f.encodeWord) := by
  let T := d.compare K (1 : Matrix W W ℂ) f.encodeWord
  have hT : T.IsTP := d.compare_tp K ht (by simp) f.encodeWord_gram
  have fact (i : T.Index) : ∃ L : Rows, T.op i =
      logicalSUM p * (L ⊗ₖ (1 : Matrix Q Q ℂ)) := by
    obtain ⟨Y, A, hy, he⟩ := f.keep_target (hh i.2.1) (f.encoder_mem _)
    obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
    refine ⟨c • A, ?_⟩
    rw [show T.op i = _ from d.compare_op _ _ _ i, he, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
      Matrix.smul_kronecker, Matrix.mul_smul]
  choose L hL using fact
  exact ⟨L, strip_target (0 : Q) L (strip_isometry hT (logicalSUM_gram p) _ hL), hL⟩

theorem ReadDecoder.keep_both :
    KeepsBoth (d.compare K f.encodeWord f.encodeWord) := by
  have hT := d.compare_tp K ht f.encodeWord_gram f.encodeWord_gram
  intro R _ _ ρ
  refine Repetition.Quantum.channel_of_proportional (0, 0) _ _ hT ?_ ?_ ρ
  · rw [KrausFamily.isTP_iff_effect_eq_one, KrausFamily.effect_single, logicalSUM_gram]
  intro i
  obtain ⟨Y, hy, he⟩ := f.keep_both (hh i.2.1) (f.pair_encoder_mem _) (Nat.le_refl _)
  obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
  change K.op i.2.1 * pack f.encodeWord f.encodeWord = _ at he
  refine ⟨c, ?_⟩
  rw [d.compare_op, he, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul]

theorem ReadDecoder.reduce_pair :
    ReducesPair (d.compare K (1 : Matrix W W ℂ) (1 : Matrix W W ℂ)) := by
  let T := d.compare K (1 : Matrix W W ℂ) (1 : Matrix W W ℂ)
  have hT : T.IsTP := d.compare_tp K ht (by simp) (by simp)
  have fact (i : T.Index) : ∃ L R : Rows, T.op i = logicalSUM p * (L ⊗ₖ R) := by
    obtain ⟨A, B, Y, _, _, hy, he⟩ := hh i.2.1
    obtain ⟨c, hc⟩ := d.pair_reads i.1 hy hn
    refine ⟨c • A, B, ?_⟩
    rw [show T.op i = _ from d.compare_op _ _ _ i, he,
      Matrix.mul_assoc (_ * _) (inputPair A B), input_pack, Matrix.mul_one, Matrix.mul_one,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.one_mul,
      Matrix.smul_mul, Matrix.smul_kronecker, Matrix.mul_smul]
  choose L R hL using fact
  exact ⟨L, R, strip_isometry hT (logicalSUM_gram p) (fun i => L i ⊗ₖ R i) hL, hL⟩

omit ht hh hn

/-- All four input cases share the actual protected operation and the
same analytical comparison at its output. -/
def BoundaryReduction (T : KrausFamily Pair Pair) : Prop :=
  T.IsTP ∧ KeepsControl (d.compare T f.encodeWord (1 : Matrix W W ℂ)) ∧
    KeepsTarget (d.compare T (1 : Matrix W W ℂ) f.encodeWord) ∧
    ReducesPair (d.compare T (1 : Matrix W W ℂ) (1 : Matrix W W ℂ)) ∧
    KeepsBoth (d.compare T f.encodeWord f.encodeWord)

theorem reduction_of_handoff (hT : K.IsTP) (h : ∀ i, f.SumHandoff n (K.op i))
    (hb : n ≤ f.budget) : BoundaryReduction d K :=
  ⟨hT, d.keep_control hT h hb, d.keep_target hT h hb, d.reduce_pair hT h hb, d.keep_both hT h hb⟩

variable (f)

theorem protectedSUM_channel [Nonempty I] (hp : 0 < f.degree) (hk : 0 < f.budget)
    {w : Waits I p} {A : Type} [DecidableEq A] (c : f.GuardClock (withTurns w) ↪ A)
    (F : Finset A) (a b : f.NativeStation (withTurns w)) (h : (hits c F).card ≤ 1) :
    BoundaryReduction (f.comparisonDecoder hp hk) (f.protectedSUM hp c F a b) :=
  reduction_of_handoff _ (f.protectedSUM_tp hp c F a b)
    (f.protectedSUM_handoff hp c F a b hk h) (h.trans hk)

end

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary.PolynomialFrame

end
