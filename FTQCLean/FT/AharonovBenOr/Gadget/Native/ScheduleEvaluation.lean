/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Gadget.Native.RecordedSchedule

/-!
# Evaluation of a feedback schedule

The exact operator of an addressed feedback schedule, and column witnesses for two recorded SUM
gates.
-/

open Matrix Finset
open scoped Matrix BigOperators

/-!
## Exact evaluation of addressed feedback schedules

The evaluator retains the entire raw record. Erasure below only identifies
the unique predecessor of a leaf; it is not an implemented physical step.
-/

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM

open HermitianRecordChronology RecordChronology KrausRecordTraceNorm
open NativeFlaggedPattern NativeSUMRawAlphabet TwoBlockSumBoundary

noncomputable section

section Chronology

variable {V : Type} [AddCommGroup V] [Module ℝ V]

theorem eval_finCongr {k l : ℕ} (h : k = l) (x : V)
    (f : Fin l → V →ₗ[ℝ] V) :
    eval (fun _ => V) k x (fun i => f (finCongr h i)) = eval (fun _ => V) l x f := by
  subst l
  rfl

/-- Split the evaluator at a physical time boundary, without changing
the order of operations in either interval. -/
theorem eval_castAdd_natAdd (k l : ℕ) (x : V)
    (f : Fin (k + l) → V →ₗ[ℝ] V) :
    eval (fun _ => V) (k + l) x f =
      eval (fun _ => V) l
        (eval (fun _ => V) k x (fun i => f (i.castAdd l)))
        (fun i => f (i.natAdd k)) := by
  induction k generalizing x with
  | zero =>
      rw [eval_zero]
      calc
        _ = eval (fun _ => V) l x (fun i => f (finCongr (Nat.zero_add l).symm i)) :=
          (eval_finCongr (Nat.zero_add l).symm x f).symm
        _ = _ := by
          congr 1
          funext i
          exact congrArg f (Fin.ext (by simp))
  | succ k ih =>
      let toSucc : Fin ((k + l) + 1) ≃ Fin (k + 1 + l) :=
        finCongr (Nat.succ_add k l).symm
      have recut :
          eval (fun _ => V) (k + 1 + l) x f =
          eval (fun _ => V) ((k + l) + 1) x (fun i => f (toSucc i)) :=
        (eval_finCongr (Nat.succ_add k l).symm x f).symm
      rw [recut, eval_succ, ih, eval_succ]
      have h₀ : toSucc 0 = (0 : Fin (k + 1)).castAdd l := Fin.ext rfl
      have h₁ (i : Fin k) : toSucc (i.castAdd l).succ = i.succ.castAdd l := Fin.ext rfl
      have h₂ (i : Fin l) : toSucc (i.natAdd k).succ = i.natAdd (k + 1) :=
        Fin.ext (by simp [toSucc]; omega)
      simp only [h₀, h₁, h₂]

end Chronology

section Fresh

variable {S H : Type} {m : ℕ}

/-- Return the predecessor record by erasing precisely the scheduled
coordinates, in reverse order. -/
def eraseTape (erase : S → H → H) :
    {n : ℕ} → (Fin n → S) → H → H
  | 0, _, v => v
  | n + 1, addr, v => erase (addr 0) (eraseTape erase (fun i : Fin n => addr i.succ) v)

theorem eraseTape_invariant {B : Type} (erase : S → H → H) (read : H → B)
    {n : ℕ} (addr : Fin n → S) (v : H)
    (hr : ∀ i w, read (erase (addr i) w) = read w) :
    read (eraseTape erase addr v) = read v := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [eraseTape, hr, ih (fun i => addr i.succ) (fun i => hr i.succ)]

/-- Evaluate a fresh-coordinate schedule one leaf at a time. This
requires only that other writes preserve freshness, and that erasing
a different future coordinate cannot change the current leaf operator. -/
theorem eval_fresh (blank : S → H → Prop) (erase : S → H → H)
    (step : S → (H → Hermitian m) →ₗ[ℝ] (H → Hermitian m))
    (op : S → H → Matrix (Fin m) (Fin m) ℂ)
    {n : ℕ} (addr : Fin n ↪ S) (x : H → Hermitian m) (v : H)
    (hx : ∀ i : Fin n, ∀ w, ¬ blank (addr i) w → x w = 0)
    (hstep : ∀ j y, (∀ w, ¬ blank j w → y w = 0) →
      ∀ w, step j y w = sandwich (op j w) (y (erase j w)))
    (hkeep : ∀ i j, i ≠ j → ∀ y, (∀ w, ¬ blank j w → y w = 0) →
      ∀ w, ¬ blank j w → step i y w = 0)
    (hread : ∀ i j, i ≠ j → ∀ w, op i (erase j w) = op i w) :
    eval (fun _ => H → Hermitian m) n x (fun i => step (addr i)) v =
      runTape (T := fun _ => Unit) (fun i _ => sandwich (op (addr i) v))
        (fun _ => ()) (x (eraseTape erase addr v)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      let tail : Fin n ↪ S := ⟨fun i => addr i.succ,
        fun _ _ h => Fin.succ_injective _ (addr.injective h)⟩
      have neq (i : Fin n) : addr 0 ≠ tail i := by
        intro h
        change addr 0 = addr i.succ at h
        exact Fin.succ_ne_zero i (addr.injective h).symm
      have hf (i : Fin n) (w : H) (h : ¬ blank (tail i) w) :
          step (addr 0) x w = 0 :=
        hkeep _ _ (neq i) x (hx i.succ) w h
      rw [eval_succ]
      change eval (fun _ => H → Hermitian m) n (step (addr 0) x) (fun i => step (tail i)) v = _
      rw [ih tail (step (addr 0) x) hf, runTape, eraseTape, hstep (addr 0) x (hx 0)]
      have hr := eraseTape_invariant erase (op (addr 0)) tail v
        (fun i w => hread _ _ (neq i) w)
      rw [hr]
      rfl

/-- The dependent label types of the original execution can be recovered
after evaluating a leaf, since each label is determined by that leaf. -/
theorem runTape_unit_eq {V : Type*} {n : ℕ} {T : Fin n → Type*}
    (f : (i : Fin n) → T i → V → V) (v : (i : Fin n) → T i) (x : V) :
    runTape (T := fun _ => Unit) (fun i _ => f i (v i)) (fun _ => ()) x =
      runTape f v x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
      rw [runTape, runTape]
      exact ih (fun i => f i.succ) (fun i => v i.succ) _

end Fresh

section Erasure

variable {S H : Type}

/-- An addressed coordinate really is blank in the computed predecessor,
even when it is not the first coordinate in the schedule. -/
theorem eraseTape_forces (erase : S → H → H) (blank : S → H → Prop)
    (here : ∀ i w, blank i (erase i w))
    (away : ∀ i j, i ≠ j → ∀ w, blank j w → blank j (erase i w))
    {n : ℕ} (addr : Fin n → S) (v : H) (i : Fin n) :
    blank (addr i) (eraseTape erase addr v) := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
      refine Fin.cases ?_ (fun j => ?_) i
      · exact here _ _
      · rw [eraseTape]
        by_cases h : addr 0 = addr j.succ
        · rw [← h]
          exact here _ _
        · exact away _ _ h _ (ih (fun k => addr k.succ) j)

end Erasure

namespace FeedbackPlan

variable {I : Type} [Fintype I] [DecidableEq I] {p : ℕ} [Fact p.Prime]
  {order₀ order₁ : List I}
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  {R : Type} [Finite R] [DecidableEq R] {m : ℕ}

local notation "Clock" => SUMClock I p order₀ ⊕ SUMClock I p order₁
local notation "Tape" => RawHistory K₀ × RawHistory K₁

variable [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]

local notation "blank" => (fun _ => none)

/-- Place the input at the single all-blank raw history. -/
def blankRecord (X : Hermitian m) : Tape → Hermitian m :=
  fun uv => if uv = (blank, blank) then X else 0

omit [∀ i, Fintype (K₀ i)] [∀ i, Fintype (K₁ i)]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)] in
/-- Restore one first-list coordinate without touching the second list. -/
def firstErase (i : SUMClock I p order₀) (h : Tape) : Tape :=
  (Function.update h.1 i none, h.2)

omit [∀ i, Fintype (K₀ i)] [∀ i, Fintype (K₁ i)]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)] in
/-- Restore one second-list coordinate without touching the feedback tape. -/
def secondErase (i : SUMClock I p order₁) (h : Tape) : Tape :=
  (h.1, Function.update h.2 i none)

omit [∀ i, Fintype (K₀ i)] [∀ i, Fintype (K₁ i)]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)] in
theorem erase_all_first (v : Tape) :
    eraseTape firstErase (fun i : SUMClock I p order₀ => i) v = (blank, v.2) := by
  refine Prod.ext (funext fun i => ?_) ?_
  · exact eraseTape_forces firstErase (fun j (w : Tape) => w.1 j = none)
      (fun j w => by simp [firstErase])
      (fun j k hjk w hw => by simpa [firstErase, Function.update_of_ne hjk.symm] using hw)
      id v i
  · exact eraseTape_invariant firstErase (fun w : Tape => w.2)
      (fun i : SUMClock I p order₀ => i) v (fun _ _ => rfl)

omit [∀ i, Fintype (K₀ i)] [∀ i, Fintype (K₁ i)]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)] in
theorem erase_all_second (v : Tape) :
    eraseTape secondErase (fun i : SUMClock I p order₁ => i) v = (v.1, blank) := by
  refine Prod.ext ?_ (funext fun i => ?_)
  · exact eraseTape_invariant secondErase (fun w : Tape => w.1)
      (fun i : SUMClock I p order₁ => i) v (fun _ _ => rfl)
  · exact eraseTape_forces secondErase (fun j (w : Tape) => w.2 j = none)
      (fun j w => by simp [secondErase])
      (fun j k hjk w hw => by simpa [secondErase, Function.update_of_ne hjk.symm] using hw)
      id v i

variable (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁))
  (a : SUMClock I p order₀ → Bool) (b : SUMClock I p order₁ → Bool)
  (e : Fin m ≃ R × WordPair I p)

local notation "runV" => (fun _ : ℕ => Tape → Hermitian m)

local notation "step₀" => (fun i => routedStep (F.addressKraus a b e (Sum.inl i))
  (appendAddress (Sum.inl i)))

local notation "step₁" => (fun i => routedStep (F.addressKraus a b e (Sum.inr i))
  (appendAddress (Sum.inr i)))

omit [Finite R] in
/-- The first list preserves the second (still blank) tape and computes
exactly its native chronological leaf for every first record. -/
theorem eval_first (x : Tape → Hermitian m)
    (hx : ∀ (i : SUMClock I p order₀) h, h.1 i ≠ none → x h = 0) (v : Tape) :
    eval runV _ x step₀ v =
      runTape (fun i t => sandwich (referenced e e ((F.first i).raw (a i) t))) v.1
        (x (blank, v.2)) := by
  rw [← runTape_unit_eq]
  have h := eval_fresh (fun j (w : Tape) => w.1 j = none) firstErase step₀
    (fun j w => referenced e e ((F.first j).raw (a j) (w.1 j)))
    (Function.Embedding.refl _) x v hx
    (fun j y hy w => F.append_first_apply a b e j y hy w) ?_ ?_
  · have he : eraseTape firstErase (Function.Embedding.refl (SUMClock I p order₀)) v =
        (blank, v.2) := erase_all_first v
    rw [he] at h
    exact h
  · intro j k hjk y hy w hw
    refine routed_zero_of_no_preimage _ _ _ (fun h : Tape => h.1 k = none) hy _ ?_
    intro z o hz he
    have eq := congrFun (congrArg (fun h : Tape => h.1) he) k
    let o' : Option (K₀ j) := o
    change Function.update z.1 j o' k = w.1 k at eq
    rw [Function.update_of_ne hjk.symm] at eq
    exact hw (eq.symm.trans hz)
  · intro j k hjk w
    simp [firstErase, Function.update_of_ne hjk]

omit [Finite R] in
/-- Every second-list operation consults the retained first tape, which
is the same before and after the second-list coordinate is written. -/
theorem eval_second (x : Tape → Hermitian m)
    (hx : ∀ (i : SUMClock I p order₁) h, h.2 i ≠ none → x h = 0) (v : Tape) :
    eval runV _ x step₁ v =
      runTape (fun i t => sandwich (referenced e e ((F.next v.1 i).raw (b i) t))) v.2
        (x (v.1, blank)) := by
  rw [← runTape_unit_eq]
  have h := eval_fresh (fun j (w : Tape) => w.2 j = none) secondErase step₁
    (fun j w => referenced e e ((F.next w.1 j).raw (b j) (w.2 j)))
    (Function.Embedding.refl _) x v hx
    (fun j y hy w => F.append_second_apply a b e j y hy w) ?_ ?_
  · have he : eraseTape secondErase (Function.Embedding.refl (SUMClock I p order₁)) v =
        (v.1, blank) := erase_all_second v
    rw [he] at h
    exact h
  · intro j k hjk y hy w hw
    refine routed_zero_of_no_preimage _ _ _ (fun h : Tape => h.2 k = none) hy _ ?_
    intro z o hz he
    have eq := congrFun (congrArg (fun h : Tape => h.2) he) k
    let o' : Option (K₁ j) := o
    change Function.update z.2 j o' k = w.2 k at eq
    rw [Function.update_of_ne hjk.symm] at eq
    exact hw (eq.symm.trans hz)
  · intro j k hjk w
    simp [secondErase, Function.update_of_ne hjk]

theorem runTape_sandwich_zero {n : ℕ} {T : Fin n → Type*}
    (f : (i : Fin n) → T i → Matrix (Fin m) (Fin m) ℂ) (v : (i : Fin n) → T i) :
    runTape (fun i t => sandwich (f i t)) v 0 = 0 := by
  rw [runTape_sandwich, map_zero]

omit [Finite R] in
/-- The signed microstep evaluator with an initialized tape and the
coarse native instrument agree at every raw leaf and on every Hermitian
input. No completeness or positivity premise is used in this equality. -/
theorem eval_twoListOrder (X : Hermitian m) :
    let addr := twoListOrder (p := p) (order₀ := order₀) (order₁ := order₁)
    eval runV _ (blankRecord X)
      (scheduledStep (addressedRoute addr) (F.addressedSchedule addr a b e)) =
      F.runRecord a b e X := by
  dsimp only
  rw [eval_castAdd_natAdd]
  simp only [scheduledStep, addressedRoute, addressedSchedule]
  let op (j : Clock) := routedStep (F.addressKraus a b e j) (appendAddress j)
  have first : (fun i : SUMClock I p order₀ =>
      op (twoListOrder (Fin.castAdd (addressedSUM (p := p) order₁).length i))) = step₀ :=
    funext fun i => congrArg op (twoListOrder_first i)
  have second : (fun i : SUMClock I p order₁ =>
      op (twoListOrder (Fin.natAdd (addressedSUM (p := p) order₀).length i))) = step₁ :=
    funext fun i => congrArg op (twoListOrder_second i)
  change eval runV _ (eval runV _ (blankRecord X)
    (fun i => op (twoListOrder (i.castAdd (addressedSUM (p := p) order₁).length))))
    (fun i => op (twoListOrder (i.natAdd (addressedSUM (p := p) order₀).length))) = _
  rw [first, second]
  have init (i : SUMClock I p order₀) (h : Tape) (hi : h.1 i ≠ none) :
      blankRecord X h = 0 := by
    refine ite_eq_right (fun eq => hi ?_)
    exact congrFun (congrArg (fun w : Tape => w.1) eq) i
  have fresh (i : SUMClock I p order₁) (h : Tape) (hi : h.2 i ≠ none) :
      eval runV _ (blankRecord X) step₀ h = 0 := by
    rw [F.eval_first a b e (blankRecord X) init]
    have hz : blankRecord X ((blank : RawHistory K₀), h.2) = 0 :=
      ite_eq_right (fun eq => hi (congrFun (congrArg (fun w : Tape => w.2) eq) i))
    rw [hz, runTape_sandwich_zero]
  funext v
  rw [F.eval_second a b e _ fresh, F.eval_first a b e _ init]
  simp only [blankRecord, ite_true, runRecord]

omit [Finite R] in
/-- Every hybrid in the signed expansion now has an exact native run
with just the indicated subdraw at the original addresses. -/
theorem eval_twoListOrder_piecewise (X : Hermitian m)
    (G : Finset (Fin ((addressedSUM (p := p) order₀).length +
      (addressedSUM (p := p) order₁).length))) :
    let addr := twoListOrder (p := p) (order₀ := order₀) (order₁ := order₁)
    let route := addressedRoute (K₀ := K₀) (K₁ := K₁) addr
    eval runV _ (blankRecord X)
      (G.piecewise (scheduledStep route (F.addressedSchedule addr a b e))
        (scheduledStep route (F.addressedSchedule addr (fun _ => false) (fun _ => false) e))) =
      F.runRecord (fun i => a i && selectedAddress addr G (.inl i))
        (fun i => b i && selectedAddress addr G (.inr i)) e X := by
  dsimp only
  rw [F.addressed_piecewise, F.eval_twoListOrder]

open NativeSUMSignedCut NativeCleanStack

omit [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)] in
/-- On a reference-bearing pure input, the addressed evaluator produces
the native unnormalized ket at each leaf, including all zero leaves. -/
theorem runRecord_pure (ψ : R × WordPair I p → ℂ) :
    F.runRecord a b e (pureBlock (ψ ∘ e)) =
      fun h => pureBlock (onPair (F.rawPair a b h) ψ ∘ e) := by
  classical
  funext h
  rw [← F.routed_pair_eq_runRecord a b e (pureBlock (ψ ∘ e)) h.1 h.2]
  exact F.routed_full_record a b e h.1 h.2 ψ

omit [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)] in
/-- Transfer a native output-Gram equality to the same fixed observable
on the two executed record columns. The registered input contains an
arbitrary external reference. -/
theorem decode_runRecord_eq_of_native {L E : Type} [Fintype E] {q : ℕ}
    (ι : Fin q ≃ L) (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (ψ : R × WordPair I p → ℂ)
    (a' : SUMClock I p order₀ → Bool) (b' : SUMClock I p order₁ → Bool)
    (h : (∑ z, crossGram (M (onPair (F.rawPair a b z) ψ))
        (M (onPair (F.rawPair a b z) ψ))) =
      ∑ z, crossGram (M (onPair (F.rawPair a' b' z) ψ))
        (M (onPair (F.rawPair a' b' z) ψ))) :
    decodeRecord (reindexDecoder e ι M) (F.runRecord a b e (pureBlock (ψ ∘ e))) =
      decodeRecord (reindexDecoder e ι M) (F.runRecord a' b' e (pureBlock (ψ ∘ e))) := by
  rw [F.runRecord_pure a b e, F.runRecord_pure a' b' e]
  exact decodeRecord_eq_of_native e ι M _ _ h

section Ledger

open RecoveryFaultSets FTQCLean.Location.DecodedCutSpan

variable {P : Type}
  {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}
  (c₀ : PairedClock s₀ order₀ ↪ P) (c₁ : PairedClock s₁ order₁ ↪ P)
  (hd : Disjoint (univ.map (sumEmbedding c₀)) (univ.map (sumEmbedding c₁)))

/-- The stitched SUM lists execute distinct original physical IDs. -/
def twoListLedger
    (hd : Disjoint (univ.map (sumEmbedding c₀)) (univ.map (sumEmbedding c₁))) : Clock ↪ P where
  toFun := Sum.elim (sumEmbedding c₀) (sumEmbedding c₁)
  inj' := by
    intro i j h
    have hdis : ∀ {k : P}, k ∈ univ.map (sumEmbedding c₀) →
        k ∈ univ.map (sumEmbedding c₁) → False :=
      fun {_} h₀ h₁ => Finset.disjoint_left.mp hd h₀ h₁
    cases i with
    | inl i =>
      cases j with
      | inl j => exact congrArg Sum.inl ((sumEmbedding c₀).injective h)
      | inr j =>
        exact (hdis (k := sumEmbedding c₀ i) (by simp) (by
          rw [show sumEmbedding c₀ i = sumEmbedding c₁ j from h]
          simp)).elim
    | inr i =>
      cases j with
      | inl j =>
        exact (hdis (k := sumEmbedding c₁ i) (by
          rw [show sumEmbedding c₁ i = sumEmbedding c₀ j from h]
          simp) (by simp)).elim
      | inr j => exact congrArg Sum.inr ((sumEmbedding c₁).injective h)

@[simp] theorem twoListLedger_inl (i : SUMClock I p order₀) :
    twoListLedger c₀ c₁ hd (Sum.inl i) = sumEmbedding c₀ i := rfl

@[simp] theorem twoListLedger_inr (i : SUMClock I p order₁) :
    twoListLedger c₀ c₁ hd (Sum.inr i) = sumEmbedding c₁ i := rfl

variable [DecidableEq P]

/-- Intersect the actual draw with the images of the selected slots.
Restriction never creates or re-samples a location. -/
def physicalSubdraw {n : ℕ} (addr : Fin n ↪ Clock) (f : Finset P)
    (G : Finset (Fin n)) : Finset P :=
  f ∩ G.map (addr.trans (twoListLedger c₀ c₁ hd))

theorem physicalSubdraw_subset {n : ℕ} (addr : Fin n ↪ Clock) (f : Finset P)
    (G : Finset (Fin n)) : physicalSubdraw c₀ c₁ hd addr f G ⊆ f :=
  inter_subset_left

theorem physicalSubdraw_mark {n : ℕ} (addr : Fin n ↪ Clock) (f : Finset P)
    (G : Finset (Fin n)) (j : Clock) :
    decide (twoListLedger c₀ c₁ hd j ∈ physicalSubdraw c₀ c₁ hd addr f G) =
      (decide (twoListLedger c₀ c₁ hd j ∈ f) && selectedAddress addr G j) := by
  have map_iff : twoListLedger c₀ c₁ hd j ∈ G.map (addr.trans (twoListLedger c₀ c₁ hd)) ↔
      ∃ i ∈ G, addr i = j := by
    simp only [mem_map, Function.Embedding.trans_apply, (twoListLedger c₀ c₁ hd).injective.eq_iff]
  by_cases hf : twoListLedger c₀ c₁ hd j ∈ f <;>
    simp [physicalSubdraw, map_iff, selectedAddress, hf]

local notation "ord" => (twoListOrder (p := p) (order₀ := order₀) (order₁ := order₁))

omit [Finite R] in
/-- The common-ray hypothesis on a certified outer draw now transfers
to the actual microstep hybrid. The outer draw need only cover the
selected subdraw, not the unselected physical locations. -/
theorem decode_hybrid_of_outer {L E : Type} [Fintype R] [Fintype L] [Fintype E] {q : ℕ}
    (ι : Fin q ≃ L) (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (out : L → ℂ) (hout : (dyad out out).trace = 1)
    (f outer : Finset P) (G : Finset (Fin ((addressedSUM (p := p) order₀).length +
      (addressedSUM (p := p) order₁).length)))
    (hf : physicalSubdraw c₀ c₁ hd ord f G ⊆ outer)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : RepeatedExtraction.Word I p) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hRay : ∀ w ∈ pairSpan ((D ∪ sumDrawColumns c₀ outer) ∪ sumDrawColumns c₁ outer)
      (encodedPair α hα d (sumLabels (sumLabels ψ))), M w ∈ ray out)
    (u : R × WordPair I p → ℂ) (hu : u ∈ pairSpan D (encodedPair α hα d ψ)) :
    let route := addressedRoute (K₀ := K₀) (K₁ := K₁) ord
    let A := scheduledStep route (F.addressedSchedule ord (markOf c₀ f) (markOf c₁ f) e)
    let B := scheduledStep route (F.addressedSchedule ord (fun _ => false) (fun _ => false) e)
    let X : Tape → Hermitian m := blankRecord (pureBlock (u ∘ e))
    decodeRecord (reindexDecoder e ι M) (eval runV _ X (G.piecewise A B)) =
      decodeRecord (reindexDecoder e ι M) (eval runV _ X B) := by
  dsimp only
  rw [F.eval_twoListOrder_piecewise, F.eval_twoListOrder]
  let sub := physicalSubdraw c₀ c₁ hd ord f G
  have ha : (fun i => markOf c₀ f i && selectedAddress ord G (.inl i)) = markOf c₀ sub := by
    funext i
    have hm := physicalSubdraw_mark c₀ c₁ hd ord f G (.inl i)
    change markOf c₀ sub i = (markOf c₀ f i && selectedAddress ord G (.inl i)) at hm
    exact hm.symm
  have hb : (fun i => markOf c₁ f i && selectedAddress ord G (.inr i)) = markOf c₁ sub := by
    funext i
    have hm := physicalSubdraw_mark c₀ c₁ hd ord f G (.inr i)
    change markOf c₁ sub i = (markOf c₁ f i && selectedAddress ord G (.inr i)) at hm
    exact hm.symm
  rw [ha, hb]
  apply F.decode_runRecord_eq_of_native _ _ e ι M u
  have hclean₀ : markOf c₀ (∅ : Finset P) = fun _ => false := by
    funext i
    simp [markOf]
  have hclean₁ : markOf c₁ (∅ : Finset P) = fun _ => false := by
    funext i
    simp [markOf]
  have hg := F.same_decoded_of_draws M hM out hout c₀ c₁ (f := sub) (f' := ∅)
    hf (empty_subset outer) hn₀ ha₀ hn₁ ha₁ α hα d D ψ hRay u u hu hu
  rw [hclean₀, hclean₁] at hg
  exact hg

open SignedExpansion

omit [Finite R] in
/-- A signed, higher-order error estimate for the actual recorded pair
of flagged SUMs. The geometric witness argument supplies an outer draw
and a common decoder ray for each witness-free selected schedule.
No equality between arbitrary routed evolutions is an input premise. -/
theorem signed_decode_twoSUM_le {L E : Type} [Fintype R] [Fintype L] [Fintype E] {q : ℕ}
    (ι : Fin q ≃ L) (M : (R × WordPair I p → ℂ) →ₗ[ℂ] (L × E → ℂ))
    (hM : ∀ u v, (crossGram (M u) (M v)).trace = (dyad u v).trace)
    (out : L → ℂ) (hout : (dyad out out).trace = 1)
    (f : Finset P) (c : Clock → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hc₀ : ∀ i, (if markOf c₀ f i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ v i, (if markOf c₁ f i then 2 * (F.next v i).mass else 0) ≤ c (.inr i))
    (ws : List (Finset (Fin ((addressedSUM (p := p) order₀).length +
      (addressedSUM (p := p) order₁).length)))) (h0 : ∅ ∉ ws)
    (outer : Finset (Fin ((addressedSUM (p := p) order₀).length +
      (addressedSUM (p := p) order₁).length)) → Finset P)
    (hcover : ∀ G ∈ witnessFree ws, physicalSubdraw c₀ c₁ hd ord f G ⊆ outer G)
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : RepeatedExtraction.Word I p) (hα : ∀ i, α i ≠ 0) (d : ℕ) (D : Finset I)
    (ψ : R × (ZMod p × ZMod p) → ℂ)
    (hRay : ∀ G ∈ witnessFree ws,
      ∀ w ∈ pairSpan ((D ∪ sumDrawColumns c₀ (outer G)) ∪ sumDrawColumns c₁ (outer G))
        (encodedPair α hα d (sumLabels (sumLabels ψ))), M w ∈ ray out)
    (u : R × WordPair I p → ℂ) (hu : u ∈ pairSpan D (encodedPair α hα d ψ)) :
    let X := pureBlock (u ∘ e)
    let dec := decodeRecord (H := Tape) (reindexDecoder e ι M)
    (traceGauge q).size
        (dec (F.runRecord (markOf c₀ f) (markOf c₁ f) e X) -
          dec (F.runRecord (fun _ => false) (fun _ => false) e X)) ≤
      (∑ S : Finset (Fin ((addressedSUM (p := p) order₀).length +
        (addressedSUM (p := p) order₁).length)),
        (witnessCoefficients ws S).natAbs * ∏ i ∈ S, c (ord i)) *
        (Gauge.record fun _ : Tape => traceGauge m).size (blankRecord X) := by
  dsimp only
  have hD := decodeRecord_contracts (H := Tape) (reindexDecoder e ι M)
    (reindexDecoder_trace e ι M hM)
  have he := F.addressed_decoded_bound ord (markOf c₀ f) (markOf c₁ f) e c hc hc₀ hc₁
    (traceGauge q) (blankRecord (pureBlock (u ∘ e))) (decodeRecord (reindexDecoder e ι M))
    ws h0 hD
  dsimp only at he
  have good G hG := F.decode_hybrid_of_outer e c₀ c₁ hd ι M hM out hout f (outer G) G
    (hcover G hG) hn₀ ha₀ hn₁ ha₁ α hα d D ψ (hRay G hG) u hu
  have res := he good
  rw [F.eval_twoListOrder, F.eval_twoListOrder] at res
  exact res

end Ledger

end FeedbackPlan

end

end FTQCLean.AharonovBenOr.NativeFlaggedSUM

/-!
## Physical column witnesses for two recorded SUMs

A witness charges only columns outside the admitted incoming support.
Two marked occurrences in the same column give one new column, even
if the occurrences belong to different stages of the feedback plan.
-/

namespace FTQCLean.SignedExpansion

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The compiler does not introduce terms below the smallest witness
order, even when different witness unions coalesce. -/
theorem witnessCoefficients_eq_zero_of_card_lt (ws : List (Finset X)) (k : ℕ)
    (hw : ∀ w ∈ ws, k ≤ w.card) (A : Finset X) (hA : A.card < k) :
    witnessCoefficients ws A = 0 := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hcard := hw w (by simp)
    have hne : A ≠ w := by
      intro h
      subst w
      exact (not_le_of_gt hA) hcard
    have hnone (B : Finset X) : B ∪ w ≠ A := by
      intro h
      have hs : w ⊆ A := h ▸ subset_union_right
      exact (not_le_of_gt hA) (hcard.trans (card_le_card hs))
    rw [witnessCoefficients, addWitness, ih (fun B hB => hw B (List.mem_cons_of_mem _ hB))]
    simp [hne, hnone]

end FTQCLean.SignedExpansion

namespace FTQCLean.AharonovBenOr

open SignedExpansion

namespace OccurrenceCover

variable {X I : Type} [Fintype X] [DecidableEq X] [DecidableEq I]

/-- Every witness has the exact overflow cardinality. Footprints may
be empty, for example when a slot is unmarked or already covered. -/
noncomputable def slotWitnesses (foot : X → Finset I) (k : ℕ) : List (Finset X) :=
  (((univ : Finset X).powersetCard k).filter fun w =>
    k ≤ (columns (Function.Embedding.refl X) foot w).card).toList

@[simp] theorem mem_slotWitnesses (foot : X → Finset I) (k : ℕ) (w : Finset X) :
    w ∈ slotWitnesses foot k ↔
      w.card = k ∧ k ≤ (columns (Function.Embedding.refl X) foot w).card := by
  simp [slotWitnesses]

theorem empty_not_mem_slotWitnesses (foot : X → Finset I) {k : ℕ} (hk : 0 < k) :
    ∅ ∉ slotWitnesses foot k := by
  intro he
  exact hk.ne' (mem_slotWitnesses _ _ _ |>.mp he).1.symm

/-- For at-most-singleton footprints the witness family is exact,
not just a sufficient condition for staying within budget. -/
theorem witnessFree_slotWitnesses_iff (foot : X → Finset I)
    (hfoot : ∀ i, (foot i).card ≤ 1) (k : ℕ) (G : Finset X) :
    G ∈ witnessFree (slotWitnesses foot k) ↔
      (columns (Function.Embedding.refl X) foot G).card < k := by
  rw [mem_witnessFree]
  constructor
  · intro hn
    by_contra! h
    obtain ⟨w, hw, hc, hcov⟩ :=
      exists_column_witness (Function.Embedding.refl X) foot hfoot G k h
    exact hn ⟨w, (mem_slotWitnesses _ _ _).mpr ⟨hc, hcov⟩, hw⟩
  · rintro h ⟨w, hw, hs⟩
    exact (not_le_of_gt h) (((mem_slotWitnesses _ _ _).mp hw).2.trans
      (card_le_card (columns_mono_draw (Function.Embedding.refl X) foot hs)))

end OccurrenceCover

end FTQCLean.AharonovBenOr

namespace FTQCLean.AharonovBenOr.NativeFlaggedSUM.FeedbackPlan

open TwoBlockSumBoundary AddressedFaultSupport
open RecoveryFaultSets SignedExpansion

noncomputable section

variable {I P : Type} [Fintype I] [DecidableEq I] [DecidableEq P]
  {p : ℕ} [Fact p.Prime] {order₀ order₁ : List I}
  {s₀ s₁ : Bool → OwnedRecovery.NativeSchedule I p}

local notation "Clock" => (SUMClock I p order₀ ⊕ SUMClock I p order₁)
local notation "ord" => (twoListOrder (p := p) (order₀ := order₀) (order₁ := order₁))

local notation "Slot" => (Fin (List.length (addressedSUM (p := p) order₀) +
  List.length (addressedSUM (p := p) order₁)))

variable (c₀ : PairedClock s₀ order₀ ↪ P) (c₁ : PairedClock s₁ order₁ ↪ P)
  (hd : Disjoint (univ.map (sumEmbedding c₀)) (univ.map (sumEmbedding c₁)))

/-- The conservative footprints come from the actual addressed ports
of the native gates. No measured outcome or Kraus label defines them. -/
def twoSUMFoot : Clock → Finset I
  | .inl i => (addressedSUM (p := p) order₀)[i].ports.image Prod.snd
  | .inr i => (addressedSUM (p := p) order₁)[i].ports.image Prod.snd

theorem twoSUMFoot_card (i : Clock) :
    (twoSUMFoot i).card = 1 := by
  rcases i with i | i
  · obtain ⟨h, hp⟩ := addressedSUM_portColumn (p := p) order₀ i.val i.isLt
    change ((addressedSUM (p := p) order₀)[i.val].ports.image Prod.snd).card = 1
    rw [hp, card_singleton]
  · obtain ⟨h, hp⟩ := addressedSUM_portColumn (p := p) order₁ i.val i.isLt
    change ((addressedSUM (p := p) order₁)[i.val].ports.image Prod.snd).card = 1
    rw [hp, card_singleton]

/-- A scheduled slot contributes strictly new columns only when its
original physical ID is marked. -/
def twoSUMFreshFoot (f : Finset P) (D : Finset I) (i : Slot) : Finset I :=
  if twoListLedger c₀ c₁ hd (ord i) ∈ f then twoSUMFoot (ord i) \ D else ∅

theorem twoSUMFreshFoot_card_le (f : Finset P) (D : Finset I) (i : Slot) :
    (twoSUMFreshFoot c₀ c₁ hd f D i).card ≤ 1 := by
  by_cases h : twoListLedger c₀ c₁ hd (ord i) ∈ f
  · rw [twoSUMFreshFoot, ite_eq_left h, ← twoSUMFoot_card (ord i)]
    exact card_le_card sdiff_subset
  · simp [twoSUMFreshFoot, h]

theorem selectedPhysical_iff (f : Finset P) (G : Finset Slot) (j : Clock) :
    twoListLedger c₀ c₁ hd j ∈ physicalSubdraw c₀ c₁ hd ord f G ↔
      ∃ i ∈ G, twoListLedger c₀ c₁ hd (ord i) ∈ f ∧ ord i = j := by
  simp only [physicalSubdraw, mem_inter, mem_map, Function.Embedding.trans_apply,
    (twoListLedger c₀ c₁ hd).injective.eq_iff]
  constructor
  · rintro ⟨hf, i, hi, rfl⟩
    exact ⟨i, hi, hf, rfl⟩
  · rintro ⟨i, hi, hf, rfl⟩
    exact ⟨hf, i, hi, rfl⟩

theorem mem_twoSUM_cover (sub : Finset P) (x : I) :
    x ∈ sumDrawColumns c₀ sub ∪ sumDrawColumns c₁ sub ↔
      ∃ j : Clock, twoListLedger c₀ c₁ hd j ∈ sub ∧ x ∈ twoSUMFoot j := by
  simp only [sumDrawColumns, mem_union, mem_biUnion, mem_sumDraw]
  constructor
  · rintro (⟨j, hj, hx⟩ | ⟨j, hj, hx⟩)
    · exact ⟨.inl j, hj, hx⟩
    · exact ⟨.inr j, hj, hx⟩
  · rintro ⟨(j | j), hj, hx⟩
    · exact Or.inl ⟨j, hj, hx⟩
    · exact Or.inr ⟨j, hj, hx⟩

theorem twoSUM_freshColumns (f : Finset P) (D : Finset I) (G : Finset Slot) :
    OccurrenceCover.columns (Function.Embedding.refl Slot) (twoSUMFreshFoot c₀ c₁ hd f D) G =
      (sumDrawColumns c₀ (physicalSubdraw c₀ c₁ hd ord f G) ∪
        sumDrawColumns c₁ (physicalSubdraw c₀ c₁ hd ord f G)) \ D := by
  ext x
  simp only [OccurrenceCover.mem_columns, mem_sdiff,
    mem_twoSUM_cover c₀ c₁ hd]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases h : twoListLedger c₀ c₁ hd (ord i) ∈ f
    · have hcol : x ∈ twoSUMFoot (ord i) ∧ x ∉ D := by
        simpa [twoSUMFreshFoot, h] using hx
      exact ⟨⟨ord i, (selectedPhysical_iff c₀ c₁ hd f G _).mpr ⟨i, hi, h, rfl⟩,
        hcol.1⟩, hcol.2⟩
    · simp [twoSUMFreshFoot, h] at hx
  · rintro ⟨⟨j, hj, hx⟩, hD⟩
    obtain ⟨i, hi, hm, rfl⟩ := (selectedPhysical_iff c₀ c₁ hd f G _).mp hj
    exact ⟨i, hi, by simp [twoSUMFreshFoot, hm, hx, hD]⟩

/-- This witness list charges the exact remaining capacity, including
the possibility that the incoming support already fills it. -/
def twoSUMWitnesses (f : Finset P) (D : Finset I) (m : ℕ) : List (Finset Slot) :=
  OccurrenceCover.slotWitnesses (twoSUMFreshFoot c₀ c₁ hd f D) (m - D.card + 1)

theorem twoSUMWitnesses_nonempty (f : Finset P) (D : Finset I) (m : ℕ) :
    ∅ ∉ twoSUMWitnesses c₀ c₁ hd f D m :=
  OccurrenceCover.empty_not_mem_slotWitnesses _ (Nat.zero_lt_succ _)

/-- The native bound has no coefficient below the available headroom
plus one, including when a column appears in both SUMs. -/
theorem twoSUM_coefficients_low_order (f : Finset P) (D : Finset I) (m : ℕ)
    (A : Finset Slot) (hA : A.card ≤ m - D.card) :
    witnessCoefficients (twoSUMWitnesses c₀ c₁ hd f D m) A = 0 := by
  apply witnessCoefficients_eq_zero_of_card_lt _ (m - D.card + 1) _ A (Nat.lt_succ_of_le hA)
  intro w hw
  change w ∈ OccurrenceCover.slotWitnesses (twoSUMFreshFoot c₀ c₁ hd f D)
    (m - D.card + 1) at hw
  exact ((OccurrenceCover.mem_slotWitnesses _ _ _).mp hw).1.ge

theorem twoSUM_witnessFree_iff (f : Finset P) (D : Finset I) (m : ℕ)
    (hD : D.card ≤ m) (G : Finset Slot) :
    let sub := physicalSubdraw c₀ c₁ hd ord f G
    G ∈ witnessFree (twoSUMWitnesses c₀ c₁ hd f D m) ↔
      ((D ∪ sumDrawColumns c₀ sub) ∪ sumDrawColumns c₁ sub).card ≤ m := by
  dsimp only
  rw [twoSUMWitnesses,
    OccurrenceCover.witnessFree_slotWitnesses_iff _ (twoSUMFreshFoot_card_le c₀ c₁ hd f D),
    twoSUM_freshColumns]
  let A := sumDrawColumns c₀ (physicalSubdraw c₀ c₁ hd ord f G)
  let B := sumDrawColumns c₁ (physicalSubdraw c₀ c₁ hd ord f G)
  change ((A ∪ B) \ D).card < m - D.card + 1 ↔ ((D ∪ A) ∪ B).card ≤ m
  have hc : ((A ∪ B) \ D).card + D.card = ((D ∪ A) ∪ B).card := by
    rw [card_sdiff_add_card]
    ac_rfl
  omega

open NativeCleanStack NativeEncodedCut CleanPhaseRange CleanRawSyndromeInstrument
open HermitianRecordChronology RecordChronology KrausRecordTraceNorm
open NativeSUMRawAlphabet NativeSUMSignedCut FTQCLean.Location.DecodedCutSpan QuantumCircuit

local notation "U" => RepeatedExtraction.Word I p

omit [DecidableEq I] in
/-- The two numerical distances come from the actual Reed--Solomon
codes used by the fixed decoder. -/
theorem polynomial_twoSUM_distances (α : U) (hα : Function.Injective α)
    (d : ℕ) (hnI : Fintype.card I = 3 * d + 1) :
    ClassicalCode.minDist (reedSolomon α (d + 1) : Set U) = ((2 * d + 1 : ℕ) : ℕ∞) ∧
    ClassicalCode.minDist (reedSolomon α (2 * d + 1) : Set U) = ((d + 1 : ℕ) : ℕ∞) := by
  have distance (k x : ℕ) (hk₁ : 1 ≤ k) (hk : k ≤ Fintype.card I)
      (hx : x + k = Fintype.card I + 1) :
      ClassicalCode.minDist (reedSolomon α k : Set U) = (x : ℕ∞) := by
    apply ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top k)
    change ClassicalCode.minDist (reedSolomon α k : Set U) + (k : ℕ∞) = (x : ℕ∞) + k
    rw [minDist_reedSolomon hα hk₁ hk]
    exact_mod_cast hx.symm
  exact ⟨distance (d + 1) (2 * d + 1) (by omega) (by omega) (by omega),
    distance (2 * d + 1) (d + 1) (by omega) (by omega) (by omega)⟩

variable {R : Type} [Fintype R]

local notation "Out" => U × (R × U)
local notation "Q" => ZMod p × ZMod p

/-- An ideal SUM preserves the incoming norm, including the reference.
The proof uses the real addressed circuit, not an assumption about the
normalization of each logical branch. -/
theorem sumLabels_trace (order : List I) (hn : order.Nodup) (ha : ∀ i, i ∈ order)
    (α : U) (hα : ∀ i, α i ≠ 0) (d : ℕ) (ψ : R × Q → ℂ) :
    (dyad (encodedPair α hα d (sumLabels ψ)) (encodedPair α hα d (sumLabels ψ))).trace =
      (dyad (encodedPair α hα d ψ) (encodedPair α hα d ψ)).trace := by
  change (dyad (encodedPair α hα d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))))
    (encodedPair α hα d (fun x => ψ (x.1, (x.2.1, x.2.2 - x.2.1))))).trace = _
  rw [trace_dyad_jointPair, ← sum_encodedPair order hn ha α hα d ψ,
    idealSUM_jointPair, ← trace_dyad_jointPair]

variable [DecidableEq R]
  {K₀ : SUMClock I p order₀ → Type} [∀ i, Fintype (K₀ i)]
  {K₁ : SUMClock I p order₁ → Type} [∀ i, Fintype (K₁ i)]
  [DecidableEq (RawHistory K₀)] [DecidableEq (RawHistory K₁)]
  {n q : ℕ}

local notation "Tape" => RawHistory K₀ × RawHistory K₁

local instance twoSUMWordHist : Fintype (WordHist I p) :=
  instFintypeProd (α := ((HalfHist I p × Unit) × HalfHist I p)) (β := Unit)

set_option maxHeartbeats 850000 in
-- Dependent raw tapes, both syndrome stages, and the witness ledger elaborate together.
/-- A signed fault bound for the actual recorded two-SUM prefix read by
the native two-block decoder. The good-hybrid condition is a conclusion
of the port witness and strict radius bounds, not an input. -/
theorem signed_decode_twoSUM_native_le {S T : Type} [AddCommGroup S] [AddCommGroup T]
    (F : FeedbackPlan (K₀ := K₀) (K₁ := K₁)) (e : Fin n ≃ R × WordPair I p)
    (ι : Fin q ≃ Out)
    (f : Finset P) (c : Clock → ℝ) (hc : ∀ j, 0 ≤ c j)
    (hc₀ : ∀ i, (if markOf c₀ f i then 2 * (F.first i).mass else 0) ≤ c (.inl i))
    (hc₁ : ∀ v i, (if markOf c₁ f i then 2 * (F.next v i).mass else 0) ≤ c (.inr i))
    (hn₀ : order₀.Nodup) (ha₀ : ∀ i, i ∈ order₀)
    (hn₁ : order₁.Nodup) (ha₁ : ∀ i, i ∈ order₁)
    (α : U) (hα : Function.Injective α) (hα₀ : ∀ i, α i ≠ 0)
    (d : ℕ) (hnI : Fintype.card I = 3 * d + 1)
    (checkDit : U →+ S) (checkPhase : U →+ T)
    (hdit : ∀ w, checkDit w = 0 ↔ w ∈ reedSolomon α (d + 1))
    (hphase : ∀ w, checkPhase w = 0 ↔ w ∈ reedSolomon α (2 * d + 1))
    (qx qz : ℕ) (cx cz : ℂ) (j : I) (reserveDit reservePhase : U → ℂ)
    (hvD : ∑ w : U, reserveDit w * star (reserveDit w) = 1)
    (hvZ : ∑ w : U, reservePhase w * star (reservePhase w) = 1)
    (hcD : ∑ w : U, target checkDit cx w * star (target checkDit cx w) = 1)
    (hcZ : ∑ w : U, target checkPhase cz w * star (target checkPhase cz w) = 1)
    {m : ℕ} (hcut : CutHeadroom m qx qz (2 * d + 1) (d + 1))
    (D : Finset I) (hD : D.card ≤ m)
    (ψ : R × Q → ℂ)
    (hψ : (dyad (encodedPair α hα₀ d ψ) (encodedPair α hα₀ d ψ)).trace = 1)
    (u : R × WordPair I p → ℂ) (hu : u ∈ pairSpan D (encodedPair α hα₀ d ψ)) :
    let M := (pairStack (R := R) α hα hα₀ d checkDit checkPhase qx qz
      cx cz j reserveDit reservePhase).comp firstCut
    let obs := decodeRecord (H := Tape) (reindexDecoder e ι M)
    let X := pureBlock (u ∘ e)
    let ws := twoSUMWitnesses c₀ c₁ hd f D m
    (traceGauge q).size
        (obs (F.runRecord (markOf c₀ f) (markOf c₁ f) e X) -
          obs (F.runRecord (fun _ => false) (fun _ => false) e X)) ≤
      (∑ A : Finset Slot, (witnessCoefficients ws A).natAbs * ∏ i ∈ A, c (ord i)) *
        (Gauge.record fun _ : Tape => traceGauge n).size (blankRecord X) := by
  intro M obs X ws
  let ψ' := sumLabels (sumLabels ψ)
  have hψ' : (dyad (encodedPair α hα₀ d ψ') (encodedPair α hα₀ d ψ')).trace = 1 := by
    exact (sumLabels_trace order₁ hn₁ ha₁ α hα₀ d (sumLabels ψ)).trans
      ((sumLabels_trace order₀ hn₀ ha₀ α hα₀ d ψ).trans hψ)
  let out := pairCutKet true α hα₀ d ψ'
  obtain ⟨hDX, hDZ⟩ := polynomial_twoSUM_distances α hα d hnI
  have native (G : Finset I) (hG : G.card ≤ m) :=
    nativePairStack_on_common_span α hα hα₀ d hnI checkDit checkPhase hdit hphase
      qx qz order₀ hn₀ ha₀ cx cz j reserveDit reservePhase hvD hvZ hcD hcZ
      hDX.ge hDZ.ge G (hcut.of_le hG) ψ' hψ'
  obtain ⟨hout, hM, _⟩ := native D hD
  apply F.signed_decode_twoSUM_le e c₀ c₁ hd ι M hM out hout f c hc hc₀ hc₁ ws
    (twoSUMWitnesses_nonempty c₀ c₁ hd f D m) (physicalSubdraw c₀ c₁ hd ord f)
    (fun _ _ _ hi => hi) hn₀ ha₀ hn₁ ha₁ α hα₀ d D ψ _ u hu
  intro G hG
  exact (native _ ((twoSUM_witnessFree_iff c₀ c₁ hd f D m hD G).mp hG)).2.2

end

end FTQCLean.AharonovBenOr.NativeFlaggedSUM.FeedbackPlan
