/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMPrefix
import FTQCLean.FT.AharonovBenOr.Gadget.Native.SUMSignedCut

/-!
# Common raw histories for marked native SUM patterns

A pattern changes the type of native outcome at each physical location.
Inject its actual history into a fixed raw alphabet and fill absent
outcomes with zero. This is a routing identity, not a noise estimate.
-/

open Matrix Finset
open scoped Matrix BigOperators

namespace FTQCLean.AharonovBenOr.NativeSUMRawAlphabet

noncomputable section

section Padding

variable {H U V : Type}

/-- Extend a physical outcome family by zero on labels that never occur. -/
def pad [Zero V] (e : H ↪ U) (f : H → V) (u : U) : V := by
  classical
  exact if h : ∃ i, e i = u then f h.choose else 0

@[simp] theorem pad_hit [Zero V] (e : H ↪ U) (f : H → V) (h : H) :
    pad e f (e h) = f h := by
  classical
  unfold pad
  rw [dite_eq_left (show ∃ i, e i = e h from ⟨h, rfl⟩)]
  congr 1
  exact e.injective (Exists.choose_spec (show ∃ i, e i = e h from ⟨h, rfl⟩))

theorem pad_miss [Zero V] (e : H ↪ U) (f : H → V) {u : U}
    (hu : ¬ ∃ h, e h = u) : pad e f u = 0 := by
  classical
  exact dite_eq_right hu

/-- An observation vanishing on a zero column is unchanged after padding.
It need not be linear, so this also applies to Gram and Kraus squares. -/
theorem sum_pad [Fintype H] [Fintype U] [Zero V] {Z : Type} [AddCommMonoid Z]
    (e : H ↪ U) (f : H → V) (g : V → Z) (hg : g 0 = 0) :
    (∑ u, g (pad e f u)) = ∑ h, g (f h) := by
  classical
  rw [← Finset.sum_subset (show Finset.univ.map e ⊆ Finset.univ from subset_univ _)]
  · rw [Finset.sum_map]
    simp
  · intro u _ hu
    rw [pad_miss e f (fun ⟨h, hh⟩ => hu (mem_map.mpr ⟨h, mem_univ _, hh⟩)), hg]

theorem pad_complete [Fintype H] [Fintype U] {A B : Type}
    [Fintype B] [DecidableEq A] (e : H ↪ U) (K : H → Matrix B A ℂ)
    (hc : ∑ h, (K h)ᴴ * K h = 1) :
    ∑ u, (pad e K u)ᴴ * pad e K u = 1 := by
  rw [sum_pad e K (fun A => Aᴴ * A) (by simp), hc]

section Adaptive

variable {C : H → Type} {T : Type}

/-- The global embedding retains both labels and can select the second
embedding from the first physical outcome. -/
def bindEmbedding (e : H ↪ U) (d : ∀ h, C h ↪ T) : (Σ h, C h) ↪ U × T where
  toFun x := (e x.1, d x.1 x.2)
  inj' := by
    rintro ⟨u, v⟩ ⟨u', v'⟩ h
    have hu : u = u' := e.injective (congrArg Prod.fst h)
    subst u'
    have hv : v = v' := (d u).injective (congrArg Prod.snd h)
    subst v'
    rfl

/-- An admitted first record dispatches only to its native continuation.
The supplied fallback makes the slot physical on unreachable histories. -/
def paddedTail [Zero V] (e : H ↪ U) (d : ∀ h, C h ↪ T)
    (L : ∀ h, C h → V) (fallback : T → V) (u : U) (t : T) : V := by
  classical
  exact if hu : ∃ h, e h = u then pad (d hu.choose) (L hu.choose) t else fallback t

theorem paddedTail_hit [Zero V] (e : H ↪ U) (d : ∀ h, C h ↪ T)
    (L : ∀ h, C h → V) (fallback : T → V) (h : H) (t : T) :
    paddedTail e d L fallback (e h) t = pad (d h) (L h) t := by
  classical
  unfold paddedTail
  have he : ∃ i, e i = e h := ⟨h, rfl⟩
  rw [dite_eq_left he]
  have hh := e.injective he.choose_spec
  rw [hh]

/-- Padding the completed adaptive instrument and padding the two
chronological slots independently produce identical raw columns. This
uses only the absorbing-zero laws, not probability or trace preservation. -/
theorem pad_bind [MulZeroClass V] (e : H ↪ U) (d : ∀ h, C h ↪ T)
    (K : H → V) (L : ∀ h, C h → V) (fallback : T → V) (u : U) (t : T) :
    pad (bindEmbedding e d) (fun x => L x.1 x.2 * K x.1) (u, t) =
      paddedTail e d L fallback u t * pad e K u := by
  classical
  by_cases hu : ∃ h, e h = u
  · obtain ⟨h, rfl⟩ := hu
    rw [paddedTail_hit, pad_hit]
    by_cases ht : ∃ j, d h j = t
    · obtain ⟨j, rfl⟩ := ht
      rw [show (e h, d h j) = bindEmbedding e d ⟨h,j⟩ from rfl, pad_hit]
      rw [pad_hit]
    · rw [pad_miss (d h) _ ht, zero_mul]
      apply pad_miss
      rintro ⟨⟨h', j⟩, he⟩
      have hh : h' = h := e.injective (congrArg Prod.fst he)
      subst h'
      exact ht ⟨j, congrArg Prod.snd he⟩
  · rw [pad_miss e K hu, mul_zero]
    apply pad_miss
    rintro ⟨⟨h, _⟩, he⟩
    exact hu ⟨h, congrArg Prod.fst he⟩

/-- Fallback choices are invisible for this particular first instrument.
The statement does not let a hybrid substitute a different prefix. -/
theorem paddedTail_mul_independent [MulZeroClass V] (e : H ↪ U)
    (d : ∀ h, C h ↪ T) (K : H → V) (L : ∀ h, C h → V)
    (F G : T → V) (u : U) (t : T) :
    paddedTail e d L F u t * pad e K u =
      paddedTail e d L G u t * pad e K u :=
  (pad_bind e d K L F u t).symm.trans (pad_bind e d K L G u t)

/-- The second slot is complete even on unreachable records, which
the arbitrary signed input norm bound must still be able to test. -/
theorem paddedTail_complete [Fintype T] [∀ h, Fintype (C h)]
    {A B : Type} [Fintype B] [DecidableEq A]
    (e : H ↪ U) (d : ∀ h, C h ↪ T) (L : ∀ h, C h → Matrix B A ℂ)
    (fallback : T → Matrix B A ℂ)
    (hL : ∀ h, ∑ v, (L h v)ᴴ * L h v = 1)
    (hf : ∑ t, (fallback t)ᴴ * fallback t = 1)
    (u : U) :
    ∑ t, (paddedTail e d L fallback u t)ᴴ * paddedTail e d L fallback u t = 1 := by
  classical
  by_cases hu : ∃ i, e i = u
  · obtain ⟨i, rfl⟩ := hu
    simp only [paddedTail_hit]
    exact pad_complete (d i) (L i) (hL i)
  · simpa only [paddedTail, dite_eq_right hu] using hf

/-- A single identity column is a complete fallback for an unreachable
history. It is not a postselection rule for reachable records. -/
def identityTail {A : Type} [DecidableEq A] (t₀ : T) (t : T) : Matrix A A ℂ := by
  classical
  exact if t = t₀ then 1 else 0

theorem identityTail_complete {A : Type} [Fintype A] [DecidableEq A] [Fintype T]
    (t₀ : T) : ∑ t, (identityTail (A := A) t₀ t)ᴴ * identityTail t₀ t = 1 := by
  classical
  have h (t : T) :
      (identityTail (A := A) t₀ t)ᴴ * identityTail t₀ t =
        if t = t₀ then 1 else 0 := by
    by_cases ht : t = t₀ <;> simp [identityTail, ht]
  simp only [h, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end Adaptive

end Padding

section Native

open AddressedFaultSupport

/-- The unmarked gate uses the distinguished ordinary label; a marked
replacement uses its own raw outcome. Neither is confused with a zero
padding column. -/
def labelEmbedding (b : Bool) (K : Type) : PatternLabel b K ↪ Option K := by
  cases b
  · refine ⟨fun _ => none, fun u v _ => ?_⟩
    exact @Subsingleton.elim Unit inferInstance u v
  · exact ⟨some, fun _ _ h => Option.some.inj h⟩

@[simp] theorem labelEmbedding_unmarked {K : Type} (u : PatternLabel false K) :
    labelEmbedding false K u = none := rfl

@[simp] theorem labelEmbedding_marked {K : Type} (u : PatternLabel true K) :
    labelEmbedding true K u = some u := rfl

/-- No marked history can be misread as an unmarked one at a location. -/
theorem labelEmbedding_disjoint {K : Type} (u : PatternLabel false K)
    (v : PatternLabel true K) : labelEmbedding false K u ≠ labelEmbedding true K v := by
  intro h
  change (none : Option K) = some v at h
  cases h

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]

open TwoBlockSumBoundary

variable {order₀ order₁ : List I}
variable {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
variable {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]

/-- The padded history type depends on the addressed list and raw
replacement types, but not on the chosen subdraw. -/
abbrev RawHistory {n : ℕ} (K : Fin n → Type) := ∀ i, Option (K i)

def historyEmbedding (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀) :
    P.Outcome ↪ RawHistory K₀ where
  toFun u i := labelEmbedding (P.marked i) (K₀ i) (u i)
  inj' _ _ h := funext fun i =>
    (labelEmbedding (P.marked i) (K₀ i)).injective (congrFun h i)

/-- The two chronological slots use a fixed product of raw histories.
The second embedding uses the pattern selected by the actual first
history, not a seed shared across distinct first outcomes. -/
def twoHistoryEmbedding (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁) :
    (Σ u, (B u).Outcome) ↪ RawHistory K₀ × RawHistory K₁ :=
  bindEmbedding (historyEmbedding P) (fun u => historyEmbedding (B u))

/-- On every raw outcome, the operator is exactly the adaptive product
of the two padded physical slots. -/
theorem sequentialSUM_pad_eq (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (fallback : RawHistory K₁ → Matrix (WordPair I p) (WordPair I p) ℂ)
    (u : RawHistory K₀) (v : RawHistory K₁) :
    pad (twoHistoryEmbedding P B) (sequentialSUMOperator P B) (u, v) =
      paddedTail (historyEmbedding P) (fun h => historyEmbedding (B h))
        (fun h => (B h).operator) fallback u v * pad (historyEmbedding P) P.operator u :=
  pad_bind (historyEmbedding P) (fun h => historyEmbedding (B h)) P.operator
    (fun h => (B h).operator) fallback u v

/-- The first padded slot remains complete. The second slot must use a
complete fallback, not the zero instrument, on absent first records. -/
theorem sequentialSUM_slot_complete
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (fallback : RawHistory K₁ → Matrix (WordPair I p) (WordPair I p) ℂ)
    (hf : ∑ v, (fallback v)ᴴ * fallback v = 1) :
    (∑ u, (pad (historyEmbedding P) P.operator u)ᴴ * pad (historyEmbedding P) P.operator u) = 1 ∧
      ∀ u, let L := paddedTail (historyEmbedding P) (fun h => historyEmbedding (B h))
                    (fun h => (B h).operator) fallback u
           ∑ v, (L v)ᴴ * L v = 1 :=
  ⟨pad_complete _ _ P.operator_complete, fun u =>
    paddedTail_complete _ _ _ _ (fun h => (B h).operator_complete) hf u⟩

open NativeCleanStack NativeSUMSignedCut

variable {R L E : Type} [Fintype E]

/-- Inserting absent raw histories does not affect the decoded matrix,
even with an external reference and a retained decoder environment. -/
theorem padded_pair_gram {H U : Type} [Fintype H] [Fintype U]
    (e : H ↪ U) (K : H → Matrix (WordPair I p) (WordPair I p) ℂ)
    (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (v w : R × WordPair I p → ℂ) :
    (∑ u, crossGram (M (onPair (pad e K u) v)) (M (onPair (pad e K u) w))) =
      ∑ h, crossGram (M (onPair (K h) v)) (M (onPair (K h) w)) := by
  apply sum_pad e K (fun A => crossGram (M (onPair A v)) (M (onPair A w)))
  have h (u : R × WordPair I p → ℂ) :
      onPair (0 : Matrix (WordPair I p) (WordPair I p) ℂ) u = 0 := by
    funext x
    change ((0 : Matrix (WordPair I p) (WordPair I p) ℂ) *ᵥ
      (fun y => u (x.1, y))) x.2 = 0
    simp
  simp only [h, map_zero]
  ext i j
  change (∑ e : E, (0 : ℂ) * star 0) = 0
  simp

/-- Compare two good native subdraws on the same padded public shape
even if their valid raw records do not coincide. This supplies the
native equality required by the signed Hermitian observation bridge. -/
theorem sequentialSUM_padded_gram_eq
    (P P' : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (B' : P'.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (v w : R × WordPair I p → ℂ)
    (h : (∑ e, crossGram (M (onPair (sequentialSUMOperator P B e) v))
        (M (onPair (sequentialSUMOperator P B e) w))) =
      ∑ e, crossGram (M (onPair (sequentialSUMOperator P' B' e) v))
        (M (onPair (sequentialSUMOperator P' B' e) w))) :
    (∑ u, crossGram (M (onPair (pad (twoHistoryEmbedding P B)
          (sequentialSUMOperator P B) u) v))
        (M (onPair (pad (twoHistoryEmbedding P B) (sequentialSUMOperator P B) u) w))) =
      ∑ u, crossGram (M (onPair (pad (twoHistoryEmbedding P' B')
          (sequentialSUMOperator P' B') u) v))
        (M (onPair (pad (twoHistoryEmbedding P' B') (sequentialSUMOperator P' B') u) w)) := by
  rw [padded_pair_gram, padded_pair_gram, h]

section Routed

open HermitianRecordChronology KrausRecordTraceNorm

variable [Finite R] [DecidableEq R]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]

/-- The common-alphabet native prefix evaluates to exactly the padded
amplitude at each full recorded leaf. Coordinates are finitary only
for the trace-norm interface and leave the reference untouched. -/
theorem sequentialSUM_routed_full_record {m : ℕ} (a : Fin m ≃ R × WordPair I p)
    (P : NativeKrausPattern (addressedSUM (p := p) order₀) K₀)
    (B : P.Outcome → NativeKrausPattern (addressedSUM (p := p) order₁) K₁)
    (fallback : RawHistory K₁ → Matrix (WordPair I p) (WordPair I p) ℂ)
    (u : RawHistory K₀) (v : RawHistory K₁) (ψ : R × WordPair I p → ℂ) :
    let first := fun (_ : Unit) t => referenced a a (pad (historyEmbedding P) P.operator t)
    let second := fun (h : Unit × RawHistory K₀) t => referenced a a
      (paddedTail (historyEmbedding P) (fun j => historyEmbedding (B j))
        (fun j => (B j).operator) fallback h.2 t)
    routedStep second Prod.mk
      (routedStep first Prod.mk (fun _ => pureBlock (ψ ∘ a))) (((), u), v) =
      pureBlock (onPair
        (pad (twoHistoryEmbedding P B) (sequentialSUMOperator P B) (u, v)) ψ ∘ a) := by
  dsimp only
  rw [routedStep_native_pair_prefix, sequentialSUM_pad_eq]

end Routed

end Native

end

end FTQCLean.AharonovBenOr.NativeSUMRawAlphabet
