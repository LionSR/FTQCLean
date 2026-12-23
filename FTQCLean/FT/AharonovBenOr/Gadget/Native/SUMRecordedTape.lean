/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.FlaggedSUM

/-!
# Per-address recorded evolution for native SUM feedback

Apply one Kraus sandwich for each physical address. The output alphabet
retains the original dependent tape, including labels of zero branches.
The feedback sees the complete first tape and does not consult a hybrid's
realized support. No normalization is performed at any slot.
-/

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
