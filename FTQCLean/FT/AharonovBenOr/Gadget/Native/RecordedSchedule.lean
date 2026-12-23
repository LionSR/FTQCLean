/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.FlaggedHistories

/-!
# Recorded schedules of the native SUM

Schedules built one address at a time, the evolution they record, and differences of raw record
columns.
-/

/-!
## A native leading-correction SUM rectangle on an arbitrary global clock

A single marked occurrence in either addressed syndrome acquisition, its
private conditional tail (including the listed waits), or a transversal SUM
has at most one terminal column. This proof counts only the restriction
of the draw to the current rectangle. Consequently a long sequence can
pay for the incoming and fresh faults separately at *every* boundary.
-/

section

open Finset

namespace FTQCLean.AharonovBenOr.TwoBlockSumBoundary

open RecoveryFaultSets

noncomputable section

variable {I A : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}

def columnFoot (clock : PairedClock s order ↪ A) : PairedClock s order → Finset I
  | .inl u => ((pairedIncoming clock).footprint u.1 u.2).terminal
  | .inr u => (addressedSUM (p := p) order)[u].ports.image Prod.snd

theorem columnFoot_card (clock : PairedClock s order ↪ A) (u : PairedClock s order) :
    (columnFoot clock u).card ≤ 1 := by
  rcases u with ⟨j, l⟩ | l
  · exact nativeSchedule_terminal_card_le_one (s j) l
  · obtain ⟨h, he⟩ := addressedSUM_portColumn (p := p) order l.val l.isLt
    change ((addressedSUM (p := p) order)[l.val].ports.image Prod.snd).card ≤ 1
    rw [he, card_singleton]

variable [DecidableEq A]

def localDraw (clock : PairedClock s order ↪ A) (F : Finset A) : Finset (PairedClock s order) :=
  univ.filter fun u => clock u ∈ F

theorem pairedResidual_eq_columns (clock : PairedClock s order ↪ A) (F : Finset A) :
    pairedResidual clock F = (localDraw clock F).biUnion (columnFoot clock) := by
  simp only [pairedResidual, incomingMasks, RecoveryMasks.terminal_ofOccurrences]
  ext i
  simp only [sumDrawColumns, mem_union, mem_biUnion, OwnedRecovery.mem_draw, mem_sumDraw,
    localDraw, mem_filter, mem_univ, true_and]
  constructor
  · rintro ((⟨u, hu, hi⟩ | ⟨u, hu, hi⟩) | ⟨u, hu, hi⟩)
    · exact ⟨.inl ⟨false, u⟩, hu, hi⟩
    · exact ⟨.inl ⟨true, u⟩, hu, hi⟩
    · exact ⟨.inr u, hu, hi⟩
  · rintro ⟨⟨j, u⟩ | u, hu, hi⟩
    · cases j
      · exact Or.inl (Or.inl ⟨u, hu, hi⟩)
      · exact Or.inl (Or.inr ⟨u, hu, hi⟩)
    · exact Or.inr ⟨u, hu, hi⟩

/-- Outgoing spread from actual marked occurrences. Incoming errors
are deliberately absent on the right. -/
theorem pairedResidual_le_draw (clock : PairedClock s order ↪ A) (F : Finset A) :
    (pairedResidual clock F).card ≤ (localDraw clock F).card := by
  rw [pairedResidual_eq_columns]
  exact card_biUnion_le.trans ((sum_le_sum (fun l _ => columnFoot_card clock l)).trans
    (by simp))

theorem terminal_subset_residual (clock : PairedClock s order ↪ A) (F : Finset A) (j : Bool) :
    (incomingMasks clock j F).terminal ⊆ pairedResidual clock F := by
  cases j
  · exact subset_union_left.trans subset_union_left
  · exact subset_union_right.trans subset_union_left

/-- Sufficient code headroom for a rectangle with arbitrary incoming
support and its own restricted fresh marks. The two sets may overlap. -/
theorem inputFits_of_draw (clock : PairedClock s order ↪ A) (F : Finset A)
    {D : Finset I} {k : ℕ} (hd : D.card ≤ k) (hf : (localDraw clock F).card ≤ k)
    (hx : ∀ j, 2 * k ≤ (s j).ditRadius) (hz : ∀ j, 2 * k ≤ (s j).phaseRadius)
    (j : Bool) :
    (incomingMasks clock j F).InputFits D (s j).ditRadius (s j).phaseRadius := by
  let v := incomingMasks clock j F
  have hc : v.terminal.card ≤ k := (card_le_card (terminal_subset_residual clock F j)).trans
    ((pairedResidual_le_draw clock F).trans hf)
  have hc' (E : Finset I) (he : E ⊆ v.terminal) : (D ∪ E).card ≤ 2 * k :=
    (card_union_le _ _).trans ((Nat.add_le_add hd ((card_le_card he).trans hc)).trans
      (by omega))
  exact ⟨(hc' _ v.ditExtract_subset_terminal).trans (hx j),
    (hc' _ v.beforePhaseTail_subset_terminal).trans (hz j)⟩

end

end FTQCLean.AharonovBenOr.TwoBlockSumBoundary

end

/-!
## Per-address recorded evolution for native SUM feedback

Apply one Kraus sandwich for each physical address. The output alphabet
retains the original dependent tape, including labels of zero branches.
The feedback sees the complete first tape and does not consult a hybrid's
realized support. No normalization is performed at any slot.
-/

section

open Matrix
open scoped Matrix BigOperators Kronecker

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM

open HermitianRecordChronology KrausRecordTraceNorm NativeFlaggedPattern
open NativeSUMRawAlphabet TwoBlockSumBoundary RecordChronology

noncomputable section

section Tape

/-- Traverse a typed tape in physical order, applying the first branch
before any successor. A branch of weight zero still advances the tape. -/
def runTape {V : Type*} : {n : ℕ} → {T : Fin n → Type*} →
    ((i : Fin n) → T i → V → V) → ((i : Fin n) → T i) → V → V
  | 0, _, _, _, z => z
  | n + 1, _, step, u, z =>
      runTape (fun i : Fin n => step i.succ) (fun i : Fin n => u i.succ)
        (step 0 (u 0) z)

variable {m : ℕ}

theorem sandwich_mul_same (A B : Matrix (Fin m) (Fin m) ℂ) (X : Hermitian m) :
    sandwich A (sandwich B X) = sandwich (A * B) X := by
  apply Subtype.ext
  simp only [sandwich_val, conjTranspose_mul]
  simp only [mul_assoc]

theorem sandwich_one_same (X : Hermitian m) :
    sandwich (1 : Matrix (Fin m) (Fin m) ℂ) X = X := by
  apply Subtype.ext
  simp

/-- The iterated per-slot instrument is the instrument with the
chronological Kraus product, on every Hermitian input (not just states). -/
theorem runTape_sandwich {n : ℕ} {T : Fin n → Type*}
    (step : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (u : (i : Fin n) → T i) (X : Hermitian m) :
    runTape (fun i t => sandwich (step i t)) u X =
      sandwich (chronologicalKraus step u) X := by
  induction n generalizing X with
  | zero => exact (sandwich_one_same X).symm
  | succ n ih =>
      rw [runTape, chronologicalKraus, ih, sandwich_mul_same]

variable {R A : Type} [Fintype A] [DecidableEq A] [Finite R] [DecidableEq R]

omit [DecidableEq A] in
theorem referenced_mul_same (e : Fin m ≃ R × A) (K L : Matrix A A ℂ) :
    referenced e e (K * L) = referenced e e K * referenced e e L := by
  let _ : Fintype R := Fintype.ofFinite R
  simp only [referenced, submatrix_mul_equiv, ← mul_kronecker_mul, one_mul]

/-- The reference is transported through all microsteps without
permitting the recorded operations to act on it. -/
theorem referenced_chronological (e : Fin m ≃ R × A)
    {n : ℕ} {T : Fin n → Type*} (step : (i : Fin n) → T i → Matrix A A ℂ)
    (u : (i : Fin n) → T i) :
    chronologicalKraus (fun i t => referenced e e (step i t)) u =
      referenced e e (chronologicalKraus step u) := by
  induction n with
  | zero => exact (referenced_one e).symm
  | succ n ih => rw [chronologicalKraus, chronologicalKraus, ih, referenced_mul_same]

theorem runTape_referenced (e : Fin m ≃ R × A)
    {n : ℕ} {T : Fin n → Type*} (step : (i : Fin n) → T i → Matrix A A ℂ)
    (u : (i : Fin n) → T i) (X : Hermitian m) :
    runTape (fun i t => sandwich (referenced e e (step i t))) u X =
      sandwich (referenced e e (chronologicalKraus step u)) X := by
  rw [runTape_sandwich, referenced_chronological]

/-- Injective append routing retains exactly one contribution at a leaf
even when its input is a signed block. -/
theorem routed_append_apply {H O : Type} [Fintype H] [Fintype O]
    [DecidableEq H] [DecidableEq O] {n : ℕ}
    (K : H → O → Matrix (Fin n) (Fin m) ℂ) (X : H → Hermitian m)
    (h : H) (o : O) :
    routedStep K Prod.mk X (h, o) = sandwich (K h o) (X h) := by
  classical
  rw [routedStep, stream_apply]
  simp only [routedColumn_apply, Prod.mk.injEq, Finset.sum_filter]
  simp [ite_and, eq_comm]

end Tape

namespace FeedbackPlan

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

/-- Execute both chronological tapes on their original physical ports.
The second list is selected by the retained first tape, not by a decoder
or by re-sampling the bit that marks a physical location. -/
def runRecord (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    (uv : RawHistory K₀ × RawHistory K₁) : Hermitian m :=
  runTape (fun i t => sandwich (referenced e e ((F.next uv.1 i).raw (b i) t))) uv.2
    (runTape (fun i t => sandwich (referenced e e ((F.first i).raw (a i) t))) uv.1 X)

theorem runRecord_eq_rawPair (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    (uv : RawHistory K₀ × RawHistory K₁) :
    F.runRecord a b e X uv = sandwich (referenced e e (F.rawPair a b uv)) X := by
  unfold runRecord
  rw [runTape_referenced, runTape_referenced, sandwich_mul_same, ← referenced_mul_same]
  rfl

/-- Coarse routing by full tapes agrees with carrying out each microstep.
This comparison is exact on every signed Hermitian input block. -/
theorem routed_pair_eq_runRecord (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]
    (u : RawHistory K₀) (v : RawHistory K₁) :
    let first := fun (_ : Unit) t => referenced e e (rawOperator F.first a t)
    let second := fun (h : Unit × RawHistory K₀) t => referenced e e (rawOperator (F.next h.2) b t)
    routedStep second Prod.mk (routedStep first Prod.mk (fun _ => X)) (((), u), v) =
      F.runRecord a b e X (u, v) := by
  dsimp only
  rw [routed_append_apply, routed_append_apply, sandwich_mul_same,
    ← referenced_mul_same, runRecord_eq_rawPair]
  rfl

/-- Off-image records carry a zero block even for signed inputs;
summing or coalescing records is unnecessary for this identity. -/
theorem runRecord_off_image (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    (uv : RawHistory K₀ × RawHistory K₁)
    (hu : ¬ ∃ w, F.pairEmbedding a b w = uv) :
    F.runRecord a b e X uv = 0 := by
  rw [runRecord_eq_rawPair, rawPair_eq_pad, pad_miss _ _ hu]
  apply Subtype.ext
  simp [referenced]

/-- On a realized pair of tapes, per-address evolution is the original
native operator with exactly its native Kraus weight. -/
theorem runRecord_hit (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    (w : (Σ u, (F.nextPattern a b u).Outcome)) :
    F.runRecord a b e X (F.pairEmbedding a b w) =
      sandwich (referenced e e
        (sequentialSUMOperator (F.firstPattern a) (F.nextPattern a b) w)) X := by
  rw [runRecord_eq_rawPair, rawPair_eq_pad, pad_hit]

/-- A single signed input column contracts in the sum over the full raw
tape. This is an actual-instrument bound, not a difference bound. -/
theorem runRecord_traceNorm_le (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m) :
    (∑ uv, traceNorm (F.runRecord a b e X uv).val) ≤ traceNorm X.val := by
  simpa only [runRecord_eq_rawPair, sandwich_val] using
    referenced_sum_outcome_traceNorm_le (F.rawPair a b) (F.rawPair_complete a b) e e X.val
      (isSelfAdjoint_iff.mp (selfAdjoint.isSelfAdjoint (x := X)))

/-- Arbitrary signed linear combinations can be supplied before the tape
is run, so later good-hybrid comparison need not reweight pure states. -/
theorem runRecord_add (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X Y : Hermitian m)
    (uv : RawHistory K₀ × RawHistory K₁) :
    F.runRecord a b e (X + Y) uv = F.runRecord a b e X uv + F.runRecord a b e Y uv := by
  simp only [runRecord_eq_rawPair, map_add]

end FeedbackPlan

end

end FTQCLean.AharonovBenOr.NativeFlaggedSUM

end

section

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM

/-!
## Signed differences of complete raw tape columns

These bounds telescope the actual physical instruments, keeping all labels.
Feedback may depend on the first tape, but both instruments use the same
label space and no outcome is resampled or normalized.
-/

section

open HermitianRecordChronology KrausRecordTraceNorm RecordChronology
open NativeFlaggedPattern TwoBlockSumBoundary AddressedFaultSupport

noncomputable section

section Columns

variable {m : ℕ} {O J : Type*} [Fintype O] [Fintype J]

/-- Two consecutive full records admit a signed telescoping bound on
arbitrary Hermitian input. The tail may be selected by the first label. -/
theorem bind_column_sub_le
    (A B : O → Hermitian m →ₗ[ℝ] Hermitian m)
    (C D : O → J → Hermitian m →ₗ[ℝ] Hermitian m) (a b : ℝ)
    (hb : 0 ≤ b)
    (hB : ∀ X, (∑ o, (traceGauge m).size (B o X)) ≤ (traceGauge m).size X)
    (hC : ∀ o X, (∑ j, (traceGauge m).size (C o j X)) ≤ (traceGauge m).size X)
    (hAB : ∀ X, (∑ o, (traceGauge m).size (A o X - B o X)) ≤ a * (traceGauge m).size X)
    (hCD : ∀ o X, (∑ j, (traceGauge m).size (C o j X - D o j X)) ≤ b * (traceGauge m).size X)
    (X : Hermitian m) :
    (∑ o, ∑ j, (traceGauge m).size (C o j (A o X) - D o j (B o X))) ≤
      (a + b) * (traceGauge m).size X := by
  calc
    _ ≤ ∑ o, ((traceGauge m).size (A o X - B o X) + b * (traceGauge m).size (B o X)) := by
      apply sum_le_sum
      intro o _
      calc
        _ ≤ ∑ j, ((traceGauge m).size (C o j (A o X - B o X)) +
            (traceGauge m).size (C o j (B o X) - D o j (B o X))) := by
          apply sum_le_sum
          intro j _
          rw [show C o j (A o X) - D o j (B o X) =
            C o j (A o X - B o X) + (C o j (B o X) - D o j (B o X)) by
              rw [map_sub]
              abel]
          exact (traceGauge m).add_le _ _
        _ ≤ _ := by
          rw [sum_add_distrib]
          exact add_le_add (hC o _) (hCD o _)
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, add_mul]
      exact add_le_add (hAB X) (mul_le_mul_of_nonneg_left (hB X) hb)

end Columns

section Tape

variable {m n : ℕ} {T : Fin n → Type}

/-- A column on the entire tape acts linearly on the incoming block. -/
def tapeColumn (A : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (u : (i : Fin n) → T i) : Hermitian m →ₗ[ℝ] Hermitian m :=
  sandwich (chronologicalKraus A u)

theorem tapeColumn_apply (A : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (u : (i : Fin n) → T i) (X : Hermitian m) :
    tapeColumn A u X = runTape (fun i t => sandwich (A i t)) u X :=
  (runTape_sandwich A u X).symm

variable [∀ i, Fintype (T i)]

theorem tapeColumn_contraction (A : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i, ∑ o, (A i o)ᴴ * A i o = 1) (X : Hermitian m) :
    (∑ u, (traceGauge m).size (tapeColumn A u X)) ≤ (traceGauge m).size X :=
  complete_column_le _ (chronologicalKraus_complete A hA) X

/-- Telescope over heterogeneous raw outcomes in physical order.
This counts gate slots, not samples, and makes no stochastic-independence
assumption about the signed differences. -/
theorem tapeColumn_sub_le
    (A B : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ)
    (hA : ∀ i, ∑ o, (A i o)ᴴ * A i o = 1)
    (hB : ∀ i, ∑ o, (B i o)ᴴ * B i o = 1)
    (c : Fin n → ℝ) (hc : ∀ i, 0 ≤ c i)
    (hAB : ∀ i X, (∑ o, (traceGauge m).size (sandwich (A i o) X - sandwich (B i o) X)) ≤
      c i * (traceGauge m).size X)
    (X : Hermitian m) :
    (∑ u, (traceGauge m).size (tapeColumn A u X - tapeColumn B u X)) ≤
      (∑ i, c i) * (traceGauge m).size X := by
  induction n generalizing X with
  | zero =>
      simp [tapeColumn, chronologicalKraus, (traceGauge m).zero]
  | succ n ih =>
      rw [← Equiv.sum_comp (Fin.consEquiv T), Fintype.sum_prod_type, Fin.sum_univ_succ]
      simp only [Fin.consEquiv_apply, tapeColumn, chronologicalKraus, Fin.cons_zero,
        Fin.cons_succ, ← sandwich_mul_same]
      exact bind_column_sub_le (fun o => sandwich (A 0 o)) (fun o => sandwich (B 0 o))
        (fun _ => tapeColumn (fun i : Fin n => A i.succ))
        (fun _ => tapeColumn (fun i : Fin n => B i.succ))
        (c 0) (∑ i : Fin n, c i.succ) (sum_nonneg fun i _ => hc i.succ)
        (complete_column_le (B 0) (hB 0))
        (fun _ => tapeColumn_contraction _ (fun i => hA i.succ))
        (hAB 0) (fun _ Y => ih _ _ (fun i => hA i.succ) (fun i => hB i.succ)
          (fun i => c i.succ) (fun i => hc i.succ) (fun i => hAB i.succ) Y) X

end Tape

section Addressed

open NativeSUMRawAlphabet

variable {S : Type} [Fintype S] [DecidableEq S] {Y : S → Type}
  [∀ s, Fintype (Y s)] [∀ s, DecidableEq (Y s)]
  {gs : List (Gate Y)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

theorem raw_family_complete {j : Gate Y} {O : Type} [Fintype O]
    (L : LocalFamily j O) (b : Bool) :
    ∑ o, (L.raw b o)ᴴ * L.raw b o = 1 := by
  cases b with
  | false =>
      have hj : j.opᴴ * j.op = 1 := Matrix.mem_unitaryGroup_iff'.mp j.unitary
      simpa [LocalFamily.raw, Fintype.sum_option] using hj
  | true => exact L.replacement_complete

/-- Transport the exact local signed column estimate from contiguous
system coordinates to the physical configuration type. -/
theorem referenced_raw_budget {j : Gate Y} {O : Type} [Fintype O]
    (L : LocalFamily j O) (b : Bool) (e : Fin m ≃ R × ManyBody.Config Y)
    (X : Hermitian m) :
    (∑ o, (traceGauge m).size (sandwich (referenced e e (L.raw b o)) X -
      sandwich (referenced e e (L.raw false o)) X)) ≤
      (if b then 2 * L.mass else 0) * (traceGauge m).size X := by
  let w := Fintype.equivFin (ManyBody.Config Y)
  let e' := e.trans (Equiv.prodCongr (Equiv.refl R) w)
  have he (A : Matrix (ManyBody.Config Y) (ManyBody.Config Y) ℂ) :
      referenced e' e' (A.submatrix w.symm w.symm) = referenced e e A := by
    ext i j
    simp [referenced_apply, e']
  simpa only [he] using L.raw_budget_at w.symm b e' X

/-- One complete referenced tape, expressed in the common raw alphabet. -/
def rawTapeColumn (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (e : Fin m ≃ R × ManyBody.Config Y) (u : RawHistory K) :
    Hermitian m →ₗ[ℝ] Hermitian m :=
  tapeColumn (fun i t => referenced e e ((L i).raw (b i) t)) u

theorem rawTapeColumn_contracts (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (e : Fin m ≃ R × ManyBody.Config Y) (X : Hermitian m) :
    (∑ u, (traceGauge m).size (rawTapeColumn L b e u X)) ≤ (traceGauge m).size X :=
  tapeColumn_contraction _ (fun i => referenced_complete _ (raw_family_complete (L i) (b i)) e e) X

theorem rawTapeColumn_sub_le (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (e : Fin m ≃ R × ManyBody.Config Y) (X : Hermitian m)
    (c : Fin gs.length → ℝ) (hc : ∀ i, (if b i then 2 * (L i).mass else 0) ≤ c i) :
    (∑ u, (traceGauge m).size (rawTapeColumn L b e u X - rawTapeColumn L (fun _ => false) e u X)) ≤
      (∑ i, c i) * (traceGauge m).size X := by
  refine tapeColumn_sub_le _ _
    (fun i => referenced_complete _ (raw_family_complete (L i) (b i)) e e)
    (fun i => referenced_complete _ (raw_family_complete (L i) false) e e) c ?_ ?_ X
  · intro i
    apply le_trans _ (hc i)
    split
    · exact mul_nonneg (by norm_num) (L i).nonneg
    · exact le_rfl
  · intro i V
    exact (referenced_raw_budget (L i) (b i) e V).trans
      (mul_le_mul_of_nonneg_right (hc i) ((traceGauge m).nonneg V))

end Addressed

namespace FeedbackPlan

open NativeSUMRawAlphabet

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

/-- The first tape can be noisy and change the feedback distribution.
The tail bound is uniform over the raw labels of the first tape, so
the first-slot discrepancy need not be paid again through feedback.
The costs here are indexed by execution slots, before any proof that
they inject into a common physical occurrence ledger. -/
theorem runRecord_sub_le (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m)
    (c₀ : SUMClock I p order₀ → ℝ) (c₁ : SUMClock I p order₁ → ℝ)
    (hc₀ : ∀ i, (if a i then 2 * (F.first i).mass else 0) ≤ c₀ i)
    (hc₁ : ∀ u i, (if b i then 2 * (F.next u i).mass else 0) ≤ c₁ i) :
    (∑ uv, (traceGauge m).size
      (F.runRecord a b e X uv - F.runRecord (fun _ => false) (fun _ => false) e X uv)) ≤
      ((∑ i, c₀ i) + (∑ i, c₁ i)) * (traceGauge m).size X := by
  rw [Fintype.sum_prod_type]
  simp only [runRecord, runTape_sandwich]
  have h₁ (i : SUMClock I p order₁) : 0 ≤ c₁ i := by
    let u : RawHistory K₀ := fun _ => none
    apply le_trans _ (hc₁ u i)
    split
    · exact mul_nonneg (by norm_num) (F.next u i).nonneg
    · exact le_rfl
  exact bind_column_sub_le (rawTapeColumn F.first a e)
    (rawTapeColumn F.first (fun _ => false) e)
    (fun u => rawTapeColumn (F.next u) b e)
    (fun u => rawTapeColumn (F.next u) (fun _ => false) e) _ _
    (sum_nonneg fun i _ => h₁ i)
    (rawTapeColumn_contracts F.first _ e)
    (fun u => rawTapeColumn_contracts (F.next u) b e)
    (fun V => rawTapeColumn_sub_le F.first a e V c₀ hc₀)
    (fun u V => rawTapeColumn_sub_le (F.next u) b e V c₁ (hc₁ u)) X

open RecoveryFaultSets

/-- Charge the sum of actually executed marked locations by physical ID.
The disjointness premise forbids certifying two executions of one address
with a single charge. A larger circuit with reused descriptions must
first exhibit its single actual execution, not relax this premise. -/
theorem runRecord_sub_le_ledger (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    {P : Type} [DecidableEq P]
    {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}
    (j₀ : PairedClock s₀ order₀ ↪ P) (j₁ : PairedClock s₁ order₁ ↪ P)
    (hd : Disjoint (univ.map (sumEmbedding j₀)) (univ.map (sumEmbedding j₁)))
    (f : Finset P) (r : P → ℝ)
    (h₀ : ∀ i, (F.first i).mass ≤ r (sumEmbedding j₀ i))
    (h₁ : ∀ u i, (F.next u i).mass ≤ r (sumEmbedding j₁ i))
    (e : Fin m ≃ R × WordPair I p) (X : Hermitian m) :
    (∑ uv, (traceGauge m).size
      (F.runRecord (markOf j₀ f) (markOf j₁ f) e X uv -
        F.runRecord (fun _ => false) (fun _ => false) e X uv)) ≤
      (∑ k ∈ univ.map (sumEmbedding j₀) ∪ univ.map (sumEmbedding j₁),
        if k ∈ f then 2 * r k else 0) * (traceGauge m).size X := by
  let c (k : P) := if k ∈ f then 2 * r k else 0
  change _ ≤ (∑ k ∈ univ.map (sumEmbedding j₀) ∪ univ.map (sumEmbedding j₁), c k) * _
  rw [sum_union hd]
  simp only [sum_map]
  apply F.runRecord_sub_le _ _ e X (fun i => c (sumEmbedding j₀ i))
    (fun i => c (sumEmbedding j₁ i))
  · intro i
    by_cases hi : sumEmbedding j₀ i ∈ f
    · simpa [c, markOf, hi] using (mul_le_mul_of_nonneg_left (h₀ i) (by norm_num : (0 : ℝ) ≤ 2))
    · simp [c, markOf, hi]
  · intro u i
    by_cases hi : sumEmbedding j₁ i ∈ f
    · simpa [c, markOf, hi] using
        (mul_le_mul_of_nonneg_left (h₁ u i) (by norm_num : (0 : ℝ) ≤ 2))
    · simp [c, markOf, hi]

end FeedbackPlan

end

end

/-!
## Single-address appending in the signed record schedule

A physical microstep writes exactly one raw label. At the point of writing,
the coordinate is still at its designated blank value on the support of
the input. The output block then has one canonical predecessor. Nothing in
this statement requires positivity, normalization, or a probability law.
-/

section

open HermitianRecordChronology RecordChronology KrausRecordTraceNorm
open NativeFlaggedPattern NativeSUMRawAlphabet TwoBlockSumBoundary

noncomputable section

section Append

variable {H J O : Type} [Fintype H] [Fintype O] [DecidableEq J] {m n : ℕ}

/-- On the eligible input records, an append leaf with a single
predecessor is an actual Kraus sandwich, not a renormalized state. -/
theorem routed_unique_apply (K : H → O → Matrix (Fin n) (Fin m) ℂ)
    (route : H → O → J) (x : H → Hermitian m) (ok : H → Prop)
    (hx : ∀ h, ¬ ok h → x h = 0)
    (j : J) (h₀ : H) (o₀ : O) (hr : route h₀ o₀ = j)
    (hu : ∀ h o, ok h → route h o = j → h = h₀ ∧ o = o₀) :
    routedStep K route x j = sandwich (K h₀ o₀) (x h₀) := by
  classical
  by_cases hh₀ : ok h₀
  · rw [routedStep, stream_apply, sum_eq_single h₀]
    · rw [routedColumn_apply, sum_eq_single o₀]
      · intro o ho hn
        exact (hn (hu h₀ o hh₀ (mem_filter.mp ho).2).2).elim
      · simp [hr]
    · intro h _ hne
      by_cases hh : ok h
      · rw [routedColumn_apply]
        apply sum_eq_zero
        intro o ho
        exact (hne (hu h o hh (mem_filter.mp ho).2).1).elim
      · rw [hx h hh, map_zero]
    · simp
  · rw [hx h₀ hh₀, map_zero, routedStep, stream_apply]
    apply sum_eq_zero
    intro h _
    by_cases hh : ok h
    · rw [routedColumn_apply]
      apply sum_eq_zero
      intro o ho
      exact (hh₀ ((hu h o hh (mem_filter.mp ho).2).1 ▸ hh)).elim
    · rw [hx h hh, map_zero]

/-- A forbidden output cannot receive amplitude from supported histories.
This also applies after subtraction of two schedules with the same route. -/
theorem routed_zero_of_no_preimage (K : H → O → Matrix (Fin n) (Fin m) ℂ)
    (route : H → O → J) (x : H → Hermitian m) (ok : H → Prop)
    (hx : ∀ h, ¬ ok h → x h = 0)
    (j : J) (hj : ∀ h o, ok h → route h o ≠ j) :
    routedStep K route x j = 0 := by
  classical
  rw [routedStep, stream_apply]
  apply sum_eq_zero
  intro h _
  by_cases hh : ok h
  · rw [routedColumn_apply]
    apply sum_eq_zero
    intro o ho
    exact (hj h o hh (mem_filter.mp ho).2).elim
  · rw [hx h hh, map_zero]

end Append

section Tape

variable {S : Type} [Fintype S] [DecidableEq S] {T : S → Type}
  [∀ i, Fintype (T i)] [∀ i, DecidableEq (T i)] {m : ℕ}

/-- At one address, the predecessor is obtained by restoring the blank
coordinate. Every other already written label is unchanged. -/
theorem routed_update_apply (i : S) (blank : T i)
    (K : (∀ i, T i) → T i → Matrix (Fin m) (Fin m) ℂ)
    (x : (∀ i, T i) → Hermitian m) (hx : ∀ u, u i ≠ blank → x u = 0)
    (v : ∀ i, T i) :
    routedStep K (fun u o => Function.update u i o) x v =
      sandwich (K (Function.update v i blank) (v i)) (x (Function.update v i blank)) := by
  apply routed_unique_apply _ _ _ (fun u => u i = blank) hx _ _ _
  · simp
  · intro u o hu ho
    refine ⟨?_, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simpa using hu
      · simpa [Function.update_of_ne hj] using congrFun ho j
    · simpa using congrFun ho i

/-- Writing an address cannot populate records with a nonblank value
at a distinct still-unused address. -/
theorem routed_update_preserves_blank (i j : S) (hji : j ≠ i) (blank : T j)
    (K : (∀ i, T i) → T i → Matrix (Fin m) (Fin m) ℂ)
    (x : (∀ i, T i) → Hermitian m) (hx : ∀ u, u j ≠ blank → x u = 0)
    (v : ∀ i, T i) (hv : v j ≠ blank) :
    routedStep K (fun u o => Function.update u i o) x v = 0 := by
  refine routed_zero_of_no_preimage _ _ _ (fun u => u j = blank) hx _ ?_
  intro u o hu he
  exact hv ((congrFun he j).symm.trans (by simpa [Function.update_of_ne hji] using hu))

/-- The selected-minus-ideal operation at an address uses one common
record predecessor and one common outcome label. -/
theorem routed_update_sub_apply (i : S) (blank : T i)
    (A B : (∀ i, T i) → T i → Matrix (Fin m) (Fin m) ℂ)
    (x : (∀ i, T i) → Hermitian m) (hx : ∀ u, u i ≠ blank → x u = 0)
    (v : ∀ i, T i) :
    (routedStep A (fun u o => Function.update u i o) -
      routedStep B (fun u o => Function.update u i o)) x v =
      sandwich (A (Function.update v i blank) (v i)) (x (Function.update v i blank)) -
        sandwich (B (Function.update v i blank) (v i)) (x (Function.update v i blank)) := by
  simp only [LinearMap.sub_apply, Pi.sub_apply, routed_update_apply i blank _ x hx]

end Tape

namespace FeedbackPlan

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

local notation "Clock" => SUMClock I p order₀ ⊕ SUMClock I p order₁
local notation "Tape" => RawHistory K₀ × RawHistory K₁

/-- The raw label type varies with the addressed microstep. -/
def addressRaw {S₀ S₁ : Type} (A₀ : S₀ → Type) (A₁ : S₁ → Type) :
    S₀ ⊕ S₁ → Type
  | .inl i => Option (A₀ i)
  | .inr i => Option (A₁ i)

instance addressRawFintype {S₀ S₁ : Type} {A₀ : S₀ → Type} {A₁ : S₁ → Type}
    [∀ s, Fintype (A₀ s)] [∀ s, Fintype (A₁ s)] (i : S₀ ⊕ S₁) : Fintype (addressRaw A₀ A₁ i) := by
  cases i <;> dsimp [addressRaw] <;> infer_instance

/-- Record exactly one outcome without altering the other tape. -/
def appendAddress : (i : Clock) → Tape → addressRaw K₀ K₁ i → Tape
  | .inl i, h, o => (Function.update h.1 i o, h.2)
  | .inr i, h, o => (h.1, Function.update h.2 i o)

/-- Both marking patterns use the same total pre-existing feedback
table. In particular there is no fallback chosen by the marking. -/
def addressKraus (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) :
    (i : Clock) → Tape → addressRaw K₀ K₁ i → Matrix (Fin m) (Fin m) ℂ
  | .inl i, _, o => referenced e e ((F.first i).raw (a i) o)
  | .inr i, h, o => referenced e e ((F.next h.1 i).raw (b i) o)

theorem addressKraus_complete (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : Clock) (h : Tape) :
    ∑ o, (F.addressKraus a b e i h o)ᴴ * F.addressKraus a b e i h o = 1 := by
  cases i with
  | inl i =>
      exact referenced_complete _ (raw_family_complete (F.first i) (a i)) e e
  | inr i =>
      exact referenced_complete _ (raw_family_complete (F.next h.1 i) (b i)) e e

/-- Chronological concatenation of the two addressed lists, with no
duplication of slot tags. Their identification with physical IDs still
requires the disjointness of the prior ledger theorem. -/
def twoListOrder :
    Fin ((addressedSUM (p := p) order₀).length + (addressedSUM (p := p) order₁).length) ↪ Clock :=
  finSumFinEquiv.symm.toEmbedding

@[simp] theorem twoListOrder_first (i : SUMClock I p order₀) :
    twoListOrder (I := I) (p := p) (order₁ := order₁)
      (Fin.castAdd (addressedSUM (p := p) order₁).length i) = .inl i :=
  finSumFinEquiv_symm_apply_castAdd i

@[simp] theorem twoListOrder_second (i : SUMClock I p order₁) :
    twoListOrder (I := I) (p := p) (order₀ := order₀)
      (Fin.natAdd (addressedSUM (p := p) order₀).length i) = .inr i :=
  finSumFinEquiv_symm_apply_natAdd i

/-- The append-only route for use with the addressed physical schedule. -/
def addressedRoute {n : ℕ} (addr : Fin n ↪ Clock) :
    (i : Fin n) → Tape → addressRaw K₀ K₁ (addr i) → Tape :=
  fun i => appendAddress (addr i)

/-- A schedule reads the local family for the original address. The
embedding precludes repeated execution under the same address tag. -/
def addressedSchedule (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) :
    PhysicalSchedule (fun i => addressRaw K₀ K₁ (addr i)) (fun _ => Tape) (fun _ => m) :=
  fun i => F.addressKraus a b e (addr i)

theorem addressedSchedule_complete
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : Fin n) (h : Tape) :
    ∑ o, (F.addressedSchedule addr a b e i h o)ᴴ *
      F.addressedSchedule addr a b e i h o = 1 :=
  F.addressKraus_complete a b e (addr i) h

/-- Instantiate the native per-column budget consumed by the signed
chronology. It is tested before coalescing any reported histories. -/
theorem addressedSchedule_rawBudget
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (c : Clock → ℝ)
    (hc₀ : ∀ i, (if a i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ u i, (if b i then 2 * (F.next u i).mass else 0) ≤ c (.inr i)) :
    RawBudget (F.addressedSchedule addr a b e)
      (F.addressedSchedule addr (fun _ => false) (fun _ => false) e) (fun i => c (addr i)) := by
  intro i h X
  have bound (j : Clock) :
      (∑ o, (traceGauge m).size (sandwich (F.addressKraus a b e j h o) X -
        sandwich (F.addressKraus (fun _ => false) (fun _ => false) e j h o) X)) ≤
        c j * (traceGauge m).size X := by
    cases j with
    | inl j =>
        exact (referenced_raw_budget (F.first j) (a j) e X).trans
          (mul_le_mul_of_nonneg_right (hc₀ j) ((traceGauge m).nonneg X))
    | inr j =>
        exact (referenced_raw_budget (F.next h.1 j) (b j) e X).trans
          (mul_le_mul_of_nonneg_right (hc₁ h.1 j) ((traceGauge m).nonneg X))
  exact bound (addr i)

variable [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]

omit [Finite R] in
/-- A second-list event reads the same complete first tape at both its
source and target. The predecessor restores only its own second slot. -/
theorem append_second_apply (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : SUMClock I p order₁)
    (x : Tape → Hermitian m) (hx : ∀ h, h.2 i ≠ none → x h = 0) (v : Tape) :
    routedStep (F.addressKraus a b e (.inr i)) (appendAddress (.inr i)) x v =
      sandwich (referenced e e ((F.next v.1 i).raw (b i) (v.2 i)))
        (x (v.1, Function.update v.2 i none)) := by
  apply routed_unique_apply _ _ _ (fun h => h.2 i = none) hx _ (v.1, Function.update v.2 i none)
    (v.2 i)
  · simp [appendAddress]
  · intro h o hh ho
    have e₁ := congrArg (fun z : Tape => z.1) ho
    change h.1 = v.1 at e₁
    have e₂ : Function.update h.2 i o = v.2 := congrArg Prod.snd ho
    refine ⟨Prod.ext e₁ ?_, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simpa using hh
      · simpa [Function.update_of_ne hj] using congrFun e₂ j
    · simpa using congrFun e₂ i

omit [Finite R] in
/-- A first-list event writes just its own raw outcome, without using
the current or future second-list transcript. -/
theorem append_first_apply (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (i : SUMClock I p order₀)
    (x : Tape → Hermitian m) (hx : ∀ h, h.1 i ≠ none → x h = 0) (v : Tape) :
    routedStep (F.addressKraus a b e (.inl i)) (appendAddress (.inl i)) x v =
      sandwich (referenced e e ((F.first i).raw (a i) (v.1 i)))
        (x (Function.update v.1 i none, v.2)) := by
  apply routed_unique_apply _ _ _ (fun h => h.1 i = none) hx _ (Function.update v.1 i none, v.2)
    (v.1 i)
  · simp [appendAddress]
  · intro h o hh ho
    have e₁ : Function.update h.1 i o = v.1 := congrArg Prod.fst ho
    have e₂ := congrArg (fun z : Tape => z.2) ho
    change h.2 = v.2 at e₂
    refine ⟨Prod.ext ?_ e₂, ?_⟩
    · funext j
      by_cases hj : j = i
      · subst j
        simpa using hh
      · simpa [Function.update_of_ne hj] using congrFun e₁ j
    · simpa using congrFun e₁ i

/-- Pull a set of selected schedule slots back to the native address
tags. No quantum outcome participates in this decision. -/
def selectedAddress {n : ℕ} (addr : Fin n ↪ Clock) (G : Finset (Fin n)) (j : Clock) : Bool :=
  decide (∃ i ∈ G, addr i = j)

theorem selectedAddress_apply {n : ℕ} (addr : Fin n ↪ Clock) (G : Finset (Fin n))
    (i : Fin n) : selectedAddress addr G (addr i) = decide (i ∈ G) := by
  simp [selectedAddress, addr.injective.eq_iff]

omit [Finite R] in
/-- Every mixed schedule is exactly the same addressed evaluator with
the original marks restricted to the selected addresses. -/
theorem addressed_piecewise
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (G : Finset (Fin n)) :
    let route := addressedRoute (K₀ := K₀) (K₁ := K₁) addr
    G.piecewise (scheduledStep route (F.addressedSchedule addr a b e))
        (scheduledStep route (F.addressedSchedule addr (fun _ => false) (fun _ => false) e)) =
      scheduledStep route (F.addressedSchedule addr
        (fun i => a i && selectedAddress addr G (.inl i))
        (fun i => b i && selectedAddress addr G (.inr i)) e) := by
  dsimp only
  funext i
  have hs := selectedAddress_apply addr G i
  have on (j : Clock) (hj : selectedAddress addr G j = true) :
      F.addressKraus a b e j = F.addressKraus
        (fun k => a k && selectedAddress addr G (.inl k))
        (fun k => b k && selectedAddress addr G (.inr k)) e j := by
    funext h o
    cases j <;> simp [addressKraus, hj]
  have off (j : Clock) (hj : selectedAddress addr G j = false) :
      F.addressKraus (fun _ => false) (fun _ => false) e j = F.addressKraus
        (fun k => a k && selectedAddress addr G (.inl k))
        (fun k => b k && selectedAddress addr G (.inr k)) e j := by
    funext h o
    cases j <;> simp [addressKraus, hj]
  by_cases hi : i ∈ G
  · rw [piecewise_eq_of_mem G _ _ hi]
    simp only [scheduledStep, addressedSchedule]
    rw [on (addr i) (by simpa [hi] using hs)]
  · rw [piecewise_eq_of_notMem G _ _ hi]
    simp only [scheduledStep, addressedSchedule]
    rw [off (addr i) (by simpa [hi] using hs)]

open SignedExpansion

/-- The signed chronological bound with the actual raw SUM columns.
The witness-free hypothesis is about the same routed microstep
evaluator and fixed decoder; it is not inferred from slot budgets. -/
theorem addressed_decoded_bound
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) {n : ℕ} (addr : Fin n ↪ Clock)
    (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
    (e : Fin m ≃ R × WordPair I p) (c : Clock → ℝ)
    (hc : ∀ j, 0 ≤ c j)
    (hc₀ : ∀ i, (if a i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ u i, (if b i then 2 * (F.next u i).mass else 0) ≤ c (.inr i))
    {Out : Type} [AddCommGroup Out] [Module ℝ Out]
    (g : Gauge Out) (x : Tape → Hermitian m)
    (decode : (Tape → Hermitian m) →ₗ[ℝ] Out)
    (ws : List (Finset (Fin n))) (h0 : ∅ ∉ ws)
    (hD : ∀ y, g.size (decode y) ≤ (Gauge.record fun _ : Tape => traceGauge m).size y) :
    let route := addressedRoute (K₀ := K₀) (K₁ := K₁) addr
    let A := scheduledStep route (F.addressedSchedule addr a b e)
    let B := scheduledStep route (F.addressedSchedule addr (fun _ => false) (fun _ => false) e)
    let V := fun _ : ℕ => Tape → Hermitian m
    (∀ G ∈ witnessFree ws, decode (eval V n x (G.piecewise A B)) = decode (eval V n x B)) →
    g.size (decode (eval V n x A) - decode (eval V n x B)) ≤
      (∑ S : Finset (Fin n), (witnessCoefficients ws S).natAbs * ∏ i ∈ S, c (addr i)) *
        (Gauge.record fun _ : Tape => traceGauge m).size x := by
  dsimp only
  intro hGood
  exact signed_routed_decoded_le (addressedRoute addr) g x decode
    (F.addressedSchedule addr a b e) (F.addressedSchedule addr (fun _ => false) (fun _ => false) e)
    (fun i => c (addr i)) (fun i => hc (addr i)) (F.addressedSchedule_complete addr a b e)
    (F.addressedSchedule_rawBudget addr a b e c hc₀ hc₁) ws h0 hGood hD

end FeedbackPlan

end

end

end FTQCLean.AharonovBenOr.NativeFlaggedSUM

end
