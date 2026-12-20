import FTQCLean.FT.AharonovBenOr.CatComparatorCopiedRecord

/-!
# Selective environment observations of a comparator history

Applying a basis gate and copying a tape cell into a retained environment
label are distinct events. Samples may read a different address from
the last gate or may be delayed past a second write.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

inductive RecordEvent (I : Type) where
  | apply : NativeSlot I → RecordEvent I
  | copy : I × Nat → RecordEvent I

variable {I : Type} [DecidableEq I]

def retainedSamples (s : History.State I) : List (RecordEvent I) → List Bool
  | [] => []
  | .apply a :: es => retainedSamples (nativeStep s a) es
  | .copy k :: es => s.tape k :: retainedSamples s es

def sampledDifferences (d : I × Nat → Bool) : List (RecordEvent I) → List Bool
  | [] => []
  | .apply a :: es => sampledDifferences (addLeak d a) es
  | .copy k :: es => d k :: sampledDifferences d es

theorem retainedSamples_paired (s : History.State I) (d : I × Nat → Bool)
    (es : List (RecordEvent I)) :
    retainedSamples (paired s d) es =
      List.zipWith Bool.xor (retainedSamples s es) (sampledDifferences d es) := by
  induction es generalizing s d with
  | nil => rfl
  | cons ev es ih =>
    cases ev with
    | apply a =>
      simpa only [retainedSamples, sampledDifferences, nativeStep_paired] using
        (ih (nativeStep s a) (addLeak d a))
    | copy k =>
      simp only [retainedSamples, sampledDifferences, List.zipWith_cons_cons, ih]
      rfl

theorem retainedSamples_equal_iff (s : History.State I) (d : I × Nat → Bool)
    (es : List (RecordEvent I)) :
    retainedSamples (paired s d) es = retainedSamples s es ↔
      (sampledDifferences d es).all (!·) = true := by
  induction es generalizing s d with
  | nil => simp [retainedSamples, sampledDifferences]
  | cons ev es ih =>
    cases ev with
    | apply a =>
      simpa only [retainedSamples, sampledDifferences, nativeStep_paired] using
        (ih (nativeStep s a) (addLeak d a))
    | copy k =>
      simp only [retainedSamples, sampledDifferences, List.cons.injEq, ih,
        List.all_cons, Bool.and_eq_true]
      change
        ((((s.tape k) ^^ d k) = s.tape k) ∧ (sampledDifferences d es).all (!·) = true) ↔
          (!d k = true ∧ (sampledDifferences d es).all (!·) = true)
      have hd : ((s.tape k ^^ d k) = s.tape k) ↔ !d k = true := by
        cases s.tape k <;> cases d k <;> decide
      rw [hd]

theorem retainedTraceCoefficient_eq {R : Type} [Zero R] (c : R)
    (s : History.State I) (d : I × Nat → Bool) (es : List (RecordEvent I)) :
    recordTraceCoefficient (retainedSamples (paired s d) es) (retainedSamples s es) c =
      if (sampledDifferences d es).all (!·) then c else 0 := by
  unfold recordTraceCoefficient
  have hh := retainedSamples_equal_iff s d es
  by_cases he : retainedSamples (paired s d) es = retainedSamples s es
  · simp [he, hh.mp he]
  · exact (ite_eq_right he).trans (ite_eq_right fun ht => he (hh.mpr ht)).symm

def allCopies (xs : List (NativeSlot I)) : List (RecordEvent I) :=
  xs.flatMap fun a => [.apply a, .copy a.key]

theorem retainedSamples_allCopies (s : History.State I) (xs : List (NativeSlot I)) :
    retainedSamples s (allCopies xs) = copiedRecord s xs := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (nativeStep s a).tape a.key :: retainedSamples (nativeStep s a) (allCopies xs) = _
    rw [ih]
    rfl

theorem retainedSamples_after_run (s : History.State I)
    (xs : List (NativeSlot I)) (es : List (RecordEvent I)) :
    retainedSamples s (xs.map RecordEvent.apply ++ es) = retainedSamples (nativeRun s xs) es := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change retainedSamples (nativeStep s a) (xs.map RecordEvent.apply ++ es) = _
    rw [ih]
    rfl

theorem retainedFinalCopies_eq (s : History.State I) (d : I × Nat → Bool)
    (xs : List (NativeSlot I)) (keys : List (I × Nat)) :
    retainedSamples (paired s d) (xs.map RecordEvent.apply ++ keys.map RecordEvent.copy) =
      retainedSamples s (xs.map RecordEvent.apply ++ keys.map RecordEvent.copy) ↔
        (keys.all fun k => !leakLedger d xs k) = true := by
  rw [retainedSamples_after_run, retainedSamples_after_run, nativeRun_paired,
    retainedSamples_equal_iff]
  have h (ks : List (I × Nat)) :
      sampledDifferences (leakLedger d xs) (ks.map RecordEvent.copy) =
        ks.map (leakLedger d xs) := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change leakLedger d xs k :: sampledDifferences (leakLedger d xs)
        (ks.map RecordEvent.copy) = _
      rw [ih]
      rfl
  rw [h, List.all_map]
  rfl

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
