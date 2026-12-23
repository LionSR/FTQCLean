/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.FlaggedPattern
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMRawAlphabet

/-!
# Common feedback for aligned weak-noise SUM histories

The feedback consumes the first raw history itself, not a hybrid-specific
inverse embedding. This permits the same feedback rule at every history,
including when one hybrid reaches a record that another hybrid cannot.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM

open NativeFlaggedPattern NativeSUMRawAlphabet TwoBlockSumBoundary

noncomputable section

section Generic

open AddressedFaultSupport

variable {S : Type} [Fintype S] [DecidableEq S] {X : S → Type}
  [∀ s, Fintype (X s)] [∀ s, DecidableEq (X s)]
  {gs : List (Gate X)} {K : Fin gs.length → Type} [∀ i, Fintype (K i)]

local notation "M" => Matrix (ManyBody.Config X) (ManyBody.Config X) ℂ

/-- The aligned embedding is injective within each hybrid. Its range is
allowed to intersect the range of a different hybrid. -/
def embedded (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) : (nativePattern L b).Outcome ↪ RawHistory K where
  toFun := rawHistory L b
  inj' _ _ h := funext fun i =>
    (LocalFamily.alignedLabel (b i)).injective (congrFun h i)

/-- Execute one whole raw tape by the original addressed operations. -/
def rawOperator (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (u : RawHistory K) : M :=
  chronologicalKraus (fun i => (L i).raw (b i)) u

theorem rawOperator_eq_pad (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) (u : RawHistory K) :
    rawOperator L b u = pad (embedded L b) (nativePattern L b).operator u := by
  by_cases hu : ∃ v, embedded L b v = u
  · obtain ⟨v, rfl⟩ := hu
    rw [pad_hit]
    exact chronological_rawHistory L b v
  · rw [pad_miss _ _ hu]
    exact chronological_zero_off_rawHistory L b u hu

theorem rawOperator_complete (L : ∀ i : Fin gs.length, LocalFamily gs[i] (K i))
    (b : Fin gs.length → Bool) :
    ∑ u, (rawOperator L b u)ᴴ * rawOperator L b u = 1 := by
  simp_rw [rawOperator_eq_pad]
  exact pad_complete _ _ (nativePattern L b).operator_complete

end Generic

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]

/-- A common feedback table returns the next local noise family at
every raw history, reachable or not. The marked sets are separate
inputs and are not recovered by inspecting jump labels. -/
structure FeedbackPlan where
  first : ∀ i : SUMClock I p order₀, LocalFamily (addressedSUM (p := p) order₀)[i] (K₀ i)
  next : RawHistory K₀ → ∀ i : SUMClock I p order₁,
    LocalFamily (addressedSUM (p := p) order₁)[i] (K₁ i)

namespace FeedbackPlan

variable (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
variable (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)

def firstPattern := nativePattern F.first a

def nextPattern (u : (F.firstPattern a).Outcome) :=
  nativePattern (F.next (embedded F.first a u)) b

/-- This is the identical feedback table for all subdraw comparisons;
the matrices on raw histories are selected before decoding. -/
def rawPair (uv : RawHistory K₀ × RawHistory K₁) :
    Matrix (WordPair I p) (WordPair I p) ℂ :=
  rawOperator (F.next uv.1) b uv.2 * rawOperator F.first a uv.1

def pairEmbedding :
    (Σ u, (F.nextPattern a b u).Outcome) ↪ RawHistory K₀ × RawHistory K₁ :=
  bindEmbedding (embedded F.first a) (fun u => embedded (F.next (embedded F.first a u)) b)

/-- Fixed feedback gives exactly the physical dependent product, with
zero padding outside its image. No fallback is chosen per hybrid. -/
theorem rawPair_eq_pad (uv : RawHistory K₀ × RawHistory K₁) :
    F.rawPair a b uv = pad (F.pairEmbedding a b)
      (sequentialSUMOperator (F.firstPattern a) (F.nextPattern a b)) uv := by
  rcases uv with ⟨u,v⟩
  unfold rawPair pairEmbedding sequentialSUMOperator firstPattern nextPattern
  rw [pad_bind (embedded F.first a) (fun j => embedded (F.next (embedded F.first a j)) b)
    (nativePattern F.first a).operator
    (fun j => (nativePattern (F.next (embedded F.first a j)) b).operator)
    (fun t => rawOperator (F.next u) b t) u v, rawOperator_eq_pad F.first]
  by_cases h : ∃ j, embedded F.first a j = u
  · obtain ⟨j,rfl⟩ := h
    rw [paddedTail_hit, rawOperator_eq_pad (F.next (embedded F.first a j))]
  · rw [pad_miss _ _ h, mul_zero, mul_zero]

/-- Both actual slots are complete on all input records, not only on
those reached by the first instrument. -/
theorem slots_complete :
    (∑ u, (rawOperator F.first a u)ᴴ * rawOperator F.first a u) = 1 ∧
      ∀ u, ∑ v, (rawOperator (F.next u) b v)ᴴ * rawOperator (F.next u) b v = 1 :=
  ⟨rawOperator_complete F.first a, fun u => rawOperator_complete (F.next u) b⟩

theorem rawPair_complete :
    ∑ uv, (F.rawPair a b uv)ᴴ * F.rawPair a b uv = 1 := by
  simp_rw [F.rawPair_eq_pad a b]
  exact pad_complete _ _ (sequentialSUMOperator_complete _ _)

section Decode

open NativeCleanStack
variable {R L E : Type} [Fintype E]

/-- The common feedback does not affect the transfer of any native
decoder equality to the aligned raw representation. -/
theorem rawPair_observed
    (D : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ)) (v w : R × WordPair I p → ℂ) :
    (∑ uv, crossGram (D (onPair (F.rawPair a b uv) v))
        (D (onPair (F.rawPair a b uv) w))) =
      ∑ u, crossGram (D (onPair (sequentialSUMOperator (F.firstPattern a) (F.nextPattern a b) u) v))
        (D (onPair (sequentialSUMOperator (F.firstPattern a) (F.nextPattern a b) u) w)) := by
  simp_rw [F.rawPair_eq_pad a b]
  exact padded_pair_gram _ _ D v w

section GoodDraw

open RecoveryFaultSets FTQCLean.Location.DecodedCutSpan
variable [Fintype R] [Fintype L]
variable {A : Type} [DecidableEq A]
variable {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}

/-- Interpret a local ordinal using the shared physical occurrence ID.
An outcome label is never consulted to decide which slots are selected. -/
def markOf {s : Bool → OwnedRecovery.NativeSchedule I p} {order : List I}
    (c : PairedClock s order ↪ A) (f : Finset A) (i : SUMClock I p order) : Bool :=
  decide (sumEmbedding c i ∈ f)

/-- A common decoder compares two actual raw-feedback hybrids whenever
the shared outer draw certifies its output ray. The individual mark
tests are supplied by the physical clocks, not by the observed flags. -/
theorem same_decoded_of_draws
    (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (out : L → ℂ) (hout : (dyad out out).trace = 1)
    (c₀ : PairedClock s₀ order₀ ↪ A) (c₁ : PairedClock s₁ order₁ ↪ A)
    {f f' outer : Finset A} (hf : f ⊆ outer) (hf' : f' ⊆ outer)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : RepeatedExtraction.Word I p) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hRay : ∀ w ∈ pairSpan ((D ∪ sumDrawColumns c₀ outer) ∪ sumDrawColumns c₁ outer)
      (encodedPair α hα d (sumLabels (sumLabels ψ))), M w ∈ ray out)
    (u v : R × WordPair I p → ℂ) (hu : u ∈ pairSpan D (encodedPair α hα d ψ))
    (hv : v ∈ pairSpan D (encodedPair α hα d ψ)) :
    (∑ h, crossGram (M (onPair (F.rawPair (markOf c₀ f) (markOf c₁ f) h) u))
      (M (onPair (F.rawPair (markOf c₀ f) (markOf c₁ f) h) v))) =
    ∑ h, crossGram (M (onPair (F.rawPair (markOf c₀ f') (markOf c₁ f') h) u))
      (M (onPair (F.rawPair (markOf c₀ f') (markOf c₁ f') h) v)) := by
  rw [rawPair_observed, rawPair_observed]
  refine sequentialSUM_same_decoded M hM out hout _ _ _ _ c₀ c₁ hf hf'
    ?_ ?_ ?_ ?_ hn₀ ha₀ hn₁ ha₁ α hα d D ψ hRay u v hu hv
  all_goals
    simp [firstPattern, nextPattern, nativePattern, markOf]

end GoodDraw

variable [Finite R] [DecidableEq R]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]

open HermitianRecordChronology KrausRecordTraceNorm NativeSUMSignedCut

/-- The recorded operations carry the same quantum reference throughout
and use the same raw feedback rule, including on unreachable inputs. -/
theorem routed_full_record {m : ℕ} (e : Fin m ≃ R × WordPair I p)
    (u : RawHistory K₀) (v : RawHistory K₁) (ψ : R × WordPair I p → ℂ) :
    let first := fun (_ : Unit) t => referenced e e (rawOperator F.first a t)
    let second := fun (h : Unit × RawHistory K₀) t => referenced e e (rawOperator (F.next h.2) b t)
    routedStep second Prod.mk
      (routedStep first Prod.mk (fun _ => pureBlock (ψ ∘ e))) (((), u), v) =
      pureBlock (onPair (F.rawPair a b (u, v)) ψ ∘ e) := by
  dsimp only
  exact routedStep_native_pair_prefix e e e _ _ (fun _ => ψ) () u v

end Decode

end FeedbackPlan

end

end FTQCLean.AharonovBenOr.NativeFlaggedSUM
