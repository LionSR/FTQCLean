import FTQCLean.FT.AharonovBenOr.CatComparatorTapeLedger

/-!
# Chronological copies of native comparator records

A read-only copy into a fresh environment wire after each slot preserves the
whole record string. The overlap of the resulting computational-basis
environment labels is a Boolean selector on a cross coefficient. This model
does not assume that the native factory makes these copies.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed

variable {I : Type} [DecidableEq I]

def copiedRecord (s : History.State I) : List (NativeSlot I) → List Bool
  | [] => []
  | a :: rest =>
    let next := nativeStep s a
    next.tape a.key :: copiedRecord next rest

def copiedDifference (d : I × Nat → Bool) : List (NativeSlot I) → List Bool
  | [] => []
  | a :: rest =>
    let next := addLeak d a
    next a.key :: copiedDifference next rest

theorem copiedRecord_difference (s : History.State I) (d : I × Nat → Bool)
    (xs : List (NativeSlot I)) :
    copiedRecord (paired s d) xs =
      List.zipWith Bool.xor (copiedRecord s xs) (copiedDifference d xs) := by
  induction xs generalizing s d with
  | nil => rfl
  | cons a rest ih =>
    simp only [copiedRecord, copiedDifference, nativeStep_paired, List.zipWith_cons_cons]
    rw [ih]
    rfl

theorem zero_ledger_step (a : NativeSlot I) (h : a.faults.leakBit = false) :
    addLeak (fun _ => false) a = fun _ => false := by
  funext k
  simp [addLeak, h]

theorem copiedRecord_equal_iff (s : History.State I) (xs : List (NativeSlot I)) :
    copiedRecord (paired s fun _ => false) xs = copiedRecord s xs ↔
      ∀ a ∈ xs, a.faults.leakBit = false := by
  induction xs generalizing s with
  | nil => simp [copiedRecord]
  | cons a rest ih =>
    simp only [copiedRecord, nativeStep_paired, List.cons.injEq, List.mem_cons]
    constructor
    · rintro ⟨hh, ht⟩
      have hb : a.faults.leakBit = false := by
        change (((nativeStep s a).tape a.key) ^^ addLeak (fun _ => false) a a.key) =
          (nativeStep s a).tape a.key at hh
        simp only [addLeak, ite_true, Bool.false_xor] at hh
        generalize (nativeStep s a).tape a.key = t at hh
        generalize a.faults.leakBit = b at hh ⊢
        cases t <;> cases b <;> simp_all
      rw [zero_ledger_step a hb] at ht
      intro b h
      rcases h with rfl | h
      · exact hb
      · exact (ih _).mp ht b h
    · intro h
      have hb := h a (Or.inl rfl)
      rw [zero_ledger_step a hb]
      refine ⟨?_, (ih _).mpr (fun b hb' => h b (Or.inr hb'))⟩
      change (((nativeStep s a).tape a.key) ^^ false) = _
      exact Bool.xor_false _

def recordTraceCoefficient {R : Type} [Zero R] (left right : List Bool) (c : R) : R :=
  if left = right then c else 0

theorem copiedTraceCoefficient_eq {R : Type} [Zero R] (c : R)
    (s : History.State I) (xs : List (NativeSlot I)) :
    recordTraceCoefficient (copiedRecord (paired s fun _ => false) xs)
      (copiedRecord s xs) c =
      if xs.all (fun a => !a.faults.leakBit) then c else 0 := by
  unfold recordTraceCoefficient
  have h : copiedRecord (paired s fun _ => false) xs = copiedRecord s xs ↔
      xs.all (fun a => !a.faults.leakBit) = true := by
    rw [copiedRecord_equal_iff, List.all_eq_true]
    simp
  by_cases he : copiedRecord (paired s fun _ => false) xs = copiedRecord s xs
  · simp [he, h.mp he]
  · exact (ite_eq_right he).trans (ite_eq_right fun ht => he (h.mpr ht)).symm

theorem final_tape_double (s : History.State I) (a : NativeSlot I) :
    (nativeRun (paired s fun _ => false) [a, a]).tape = (nativeRun s [a, a]).tape := by
  rw [nativeRun_paired]
  funext k
  change (((nativeRun s [a, a]).tape k) ^^
    addLeak (addLeak (fun _ => false) a) a k) = _
  by_cases hk : k = a.key
  · simp [addLeak, hk]
  · simp [addLeak, hk]

theorem doubled_leak_traced {R : Type} [Zero R] (c : R)
    (s : History.State I) (a : NativeSlot I) (h : a.faults.leakBit = true) :
    recordTraceCoefficient (copiedRecord (paired s fun _ => false) [a, a])
      (copiedRecord s [a, a]) c = 0 := by
  rw [copiedTraceCoefficient_eq]
  simp [h]

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.Addressed
