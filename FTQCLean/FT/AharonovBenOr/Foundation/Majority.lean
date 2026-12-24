/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Foundation.BadRectangles
import Mathlib.Data.List.Basic
import Mathlib.Logic.Equiv.Set

/-!
# Recursive majority and clean logical readout

Recursive majority on corrupted strings over a finite alphabet, and logical outcomes determined by
clean output marginals.
-/

namespace FTQCLean.AharonovBenOr

/-!
## Recursive majority on hierarchically corrupted repetition strings

Aharonov–Ben-Or §7.2 and Lemma 9 (arXiv:quant-ph/9906129).
This is the classical decision statement. The physical decoding channel
and its action on a quantum state with a reference are separate.
-/

namespace Labels

/-- At each internal node, take a strict majority of the recursively decoded
child bits. A tie is decoded as zero; the theorem uses a strict radius. -/
def majority {m : Nat} : {r : Nat} → Labels m r → Bool
  | 0, x => x
  | _r + 1, x => decide (m < 2 * tally (fun i => majority (x i)))

/-- The measured string disagrees from a repetition of `b` only on a
hierarchically sparse support. -/
def SparseDisagreement {m r : Nat} (k : Nat) (x : Labels m r) (b : Bool) : Prop :=
  Sparse k (zip Bool.xor x (constant b r))

/-- If every good child votes for `b` and there are at most `k` bad children,
the parent votes for `b`, as long as `2 * k < m`. -/
theorem majority_of_sparseDisagreement {m r k : Nat} (hradius : 2 * k < m)
    {x : Labels m r} {b : Bool} (h : SparseDisagreement k x b) :
    majority x = b := by
  induction r with
  | zero =>
      cases b <;> cases x <;> simp_all [SparseDisagreement, Sparse, bad, zip,
        constant, majority, Bool.xor]
  | succ r ih =>
      let badChild : Fin m → Bool :=
        fun i => bad k (zip Bool.xor (x i) (constant b r))
      have hc : tally badChild ≤ k := by
        unfold SparseDisagreement at h
        rw [sparse_succ] at h
        exact h
      have hv : ∀ i, majority (x i) ≠ b → badChild i = true := by
        intro i hi
        cases hh : badChild i
        · exact False.elim (hi (ih hh))
        · rfl
      change decide (m < 2 * tally (fun i => majority (x i))) = b
      cases hb : b
      · have hv' : tally (fun i => majority (x i)) ≤ tally badChild :=
          tally_mono (fun i hi => hv i (by simp [hi, hb]))
        simp only [decide_eq_false_iff_not]
        omega
      · have hv' : tally (fun i => !majority (x i)) ≤ tally badChild :=
          tally_mono (fun i hi => hv i (by simpa [hb] using hi))
        have hsum := tally_complement (fun i => majority (x i))
        simp only [decide_eq_true_eq]
        omega

/-- The classical postprocessing for several disjoint output blocks is
coordinatewise and requires no independence assumptions between them. -/
theorem majority_array {ι : Type} {m r k : Nat} (hradius : 2 * k < m)
    (x : ι → Labels m r) (b : ι → Bool)
    (hx : ∀ i, SparseDisagreement k (x i) (b i)) :
    (fun i => majority (x i)) = b :=
  funext (fun i => majority_of_sparseDisagreement hradius (hx i))

end Labels

/-!
## Recursive majority over an arbitrary readout alphabet

The physical fault mask remains Boolean, independently of the alphabet
of measured symbols. The decoder takes an explicit finite alphabet
enumeration and can be evaluated; it needs no witness for the support.
-/

section

variable {α : Type} [DecidableEq α]

/-- At every leaf record a physical symbol, rather than a Boolean fault
flag. A depth-`r` block has the same branching structure as `Labels`. -/
def Word (α : Type) (m : Nat) : Nat → Type
  | 0 => α
  | r + 1 => Fin m → Word α m r

namespace Word

/-- The fault-free repetition word with symbol `a`. -/
def repetition {m : Nat} (a : α) : (r : Nat) → Word α m r
  | 0 => a
  | r + 1 => fun _ => repetition a r

/-- A Boolean mask displaying exactly the positions that differ. -/
def differs {m : Nat} : {r : Nat} → Word α m r → Word α m r → Labels m r
  | 0, x, y => decide ((show α from x) ≠ (show α from y))
  | _r + 1, x, y => fun i => differs (x i) (y i)

/-- Score of a symbol in a finite row of candidate child outputs. -/
def score {m : Nat} (f : Fin m → α) (a : α) : Nat :=
  tally (fun j => decide (f j = a))

theorem score_add_le {m : Nat} (f : Fin m → α) {a b : α} (hab : a ≠ b) :
    score f a + score f b ≤ m := by
  have hc : score f b ≤ tally (fun j => !decide (f j = a)) := by
    apply tally_mono
    intro j h
    have hb : f j = b := of_decide_eq_true h
    simp [hb, Ne.symm hab]
  have hsum := tally_complement (fun j => decide (f j = a))
  unfold score at *
  omega

/-- Pick any strict majority, falling back only when none is found.
The order of the enumeration has no effect whenever a strict majority
exists, even if the enumeration has repeated entries. -/
def majorityRow {m : Nat} (alphabet : List α) (fallback : α) (f : Fin m → α) : α :=
  (alphabet.find? (fun a => decide (m < 2 * score f a))).getD fallback

theorem majorityRow_eq {m : Nat} {alphabet : List α} {fallback a : α}
    {f : Fin m → α} (ha : a ∈ alphabet) (hmaj : m < 2 * score f a) :
    majorityRow alphabet fallback f = a := by
  unfold majorityRow
  cases h : alphabet.find? (fun b => decide (m < 2 * score f b)) with
  | none =>
      have hn := List.find?_eq_none.mp h a ha
      simp [hmaj] at hn
  | some b =>
      have hb : m < 2 * score f b :=
        of_decide_eq_true (List.find?_some (p := fun c => decide (m < 2 * score f c)) h)
      have he : b = a := by
        by_contra hba
        have hc := score_add_le f hba
        omega
      exact he

/-- Decode an entire word by bottom-up strict majority. -/
def majority {m : Nat} (alphabet : List α) (fallback : α) :
    {r : Nat} → Word α m r → α
  | 0, x => x
  | _r + 1, x => majorityRow alphabet fallback (fun j => majority alphabet fallback (x j))

/-- If the disagreement with a repetition is sparse, recursive
majority recovers the logical symbol. No symbol-specific noise model
is imposed. -/
theorem majority_of_sparse {m k r : Nat} (alphabet : List α)
    (fallback : α) {a : α} (ha : a ∈ alphabet) (hradius : 2 * k < m)
    {x : Word α m r} (h : Labels.Sparse k (differs x (repetition a r))) :
    majority alphabet fallback x = a := by
  induction r with
  | zero =>
      have h' : decide ((show α from x) ≠ a) = false := h
      simpa [majority] using h'
  | succ r ih =>
      let bad : Fin m → Bool := fun i =>
        Labels.bad k (differs (x i) (repetition a r))
      let decoded : Fin m → α := fun i => majority alphabet fallback (x i)
      have hc : tally bad ≤ k := (Labels.sparse_succ _).mp h
      have hh : tally (fun i => !decide (decoded i = a)) ≤ tally bad := by
        apply tally_mono
        intro i hi
        cases hh : bad i
        · have hi' := ih hh
          have : decoded i = a := hi'
          simp [this] at hi
        · rfl
      have hsum := tally_complement (fun i => decide (decoded i = a))
      have hmaj : m < 2 * score decoded a := by
        unfold score
        omega
      exact majorityRow_eq ha hmaj

/-- Erase the masked sites using an arbitrary fixed filler. Equality of
the result is independent of the filler. -/
def retain {m : Nat} (filler : α) : {r : Nat} → Labels m r → Word α m r → Word α m r
  | 0, erase, x => if (show Bool from erase) then filler else x
  | _r + 1, erase, x => fun i => retain filler (erase i) (x i)

/-- Equality of retained data is precisely containment of disagreement
in the discarded set. -/
theorem retain_eq_iff {m r : Nat} (filler : α) (mask : Labels m r) (x y : Word α m r) :
    retain filler mask x = retain filler mask y ↔ Labels.Contained (differs x y) mask := by
  induction r with
  | zero =>
      change α at x y
      change Bool at mask
      cases mask
      · change x = y ↔ (decide (x ≠ y) = true → (false : Bool) = true)
        by_cases he : x = y <;> simp [he]
      · change filler = filler ↔ (decide (x ≠ y) = true → (true : Bool) = true)
        simp
  | succ r ih =>
      change (fun i => retain filler (mask i) (x i)) =
          (fun i => retain filler (mask i) (y i)) ↔
        ∀ i, Labels.Contained (differs (x i) (y i)) (mask i)
      constructor
      · intro h i
        exact (ih (mask i) (x i) (y i)).mp (congrFun h i)
      · intro h
        funext i
        exact (ih (mask i) (x i) (y i)).mpr (h i)

omit [DecidableEq α] in
theorem retain_idem {m r : Nat} (filler : α) (mask : Labels m r) (x : Word α m r) :
    retain filler mask (retain filler mask x) = retain filler mask x := by
  induction r with
  | zero =>
      change Bool at mask
      cases mask <;> rfl
  | succ r ih =>
      funext i
      exact ih (mask i) (x i)

theorem majority_of_retained_eq {m r k : Nat} (alphabet : List α)
    (fallback filler : α) {a : α} (ha : a ∈ alphabet) (hradius : 2 * k < m)
    {mask : Labels m r} {x : Word α m r} (hm : Labels.Sparse k mask)
    (hview : retain filler mask x = retain filler mask (repetition a r)) :
    majority alphabet fallback x = a := by
  apply majority_of_sparse alphabet fallback ha hradius
  have hh := (retain_eq_iff filler mask x _).mp hview
  unfold Labels.Sparse at hm ⊢
  cases h : Labels.bad k (differs x (repetition a r))
  · rfl
  · have h' := hh.bad_mono h
    rw [hm] at h'
    contradiction

end Word

end

end FTQCLean.AharonovBenOr

/-!
## Lemma 9: determining the logical outcome from the clean marginal

Unlike a correction procedure, the receiver does not know the sparse
support. In a proof one can fix that support, project both classical
strings onto the clean positions, and show that the recursive majority
decoder agrees with any compatible repetition string.
-/

namespace FTQCLean.AharonovBenOr.Labels

/-- Drop the questionable entries, using zero as a placeholder so that
the recursive type is unchanged. -/
def cleanView {m r : Nat} (mask x : Labels m r) : Labels m r :=
  zip (fun absent v => !absent && v) mask x

theorem cleanView_eq_iff {m r : Nat} (mask x y : Labels m r) :
    cleanView mask x = cleanView mask y ↔ Contained (zip Bool.xor x y) mask := by
  induction r with
  | zero =>
      cases x <;> cases y <;> cases mask <;>
        simp [cleanView, zip, Contained] <;> rfl
  | succ r ih =>
      change (fun i => cleanView (mask i) (x i)) =
          (fun i => cleanView (mask i) (y i)) ↔
        ∀ i, Contained (zip Bool.xor (x i) (y i)) (mask i)
      constructor
      · intro h i
        exact (ih _ _ _).mp (congrFun h i)
      · intro h
        funext i
        exact (ih _ _ _).mpr (h i)

theorem cleanView_idem {m r : Nat} (mask x : Labels m r) :
    cleanView mask (cleanView mask x) = cleanView mask x := by
  induction r with
  | zero => cases x <;> cases mask <;> rfl
  | succ r ih =>
      funext i
      exact ih (mask i) (x i)

theorem Sparse.of_contained {m r k : Nat} {s t : Labels m r}
    (ht : Sparse k t) (hst : Contained s t) : Sparse k s := by
  unfold Sparse at ht ⊢
  cases hs : bad k s
  · rfl
  · have hh := hst.bad_mono hs
    rw [ht] at hh
    contradiction

/-- Fixing the mask is only part of the proof. The actual decoder is
`majority x` and is not given the mask. -/
theorem majority_of_cleanView_eq {m r k : Nat} (hradius : 2 * k < m)
    {mask x : Labels m r} {b : Bool} (hs : Sparse k mask)
    (hview : cleanView mask x = cleanView mask (constant b r)) :
    majority x = b :=
  majority_of_sparseDisagreement hradius
    (hs.of_contained ((cleanView_eq_iff mask x _).mp hview))

/-- The fault-free repetition outcomes have disjoint clean views. -/
theorem repetition_cleanView_injective {m r k : Nat} (hradius : 2 * k < m)
    {mask : Labels m r} (hs : Sparse k mask) :
    Function.Injective (fun b => cleanView mask (constant b r)) := by
  intro b c h
  have hb := majority_of_cleanView_eq hradius hs
    (x := cleanView mask (constant b r)) (b := b) (cleanView_idem mask _)
  have hc := majority_of_cleanView_eq hradius hs
    (x := cleanView mask (constant b r)) (b := c) ((cleanView_idem mask _).trans h)
  exact hb.symm.trans hc

end FTQCLean.AharonovBenOr.Labels

/-!
## Equality of the complete logical-output law from equal clean marginals

The published Lemma 10 (preprint Lemma 9) first passes to diagonal
classical laws. Given equality of those marginal laws, this file proves
equality of the joint decoded output law, including correlated outputs.
The proof neither factors the distribution over outputs nor conditions on
a likely set of histories.
-/

section

open Finset
open scoped BigOperators

namespace FTQCLean.AharonovBenOr

variable {ι Ω : Type} {m r k : Nat}

/-- The clean view acts coordinatewise but is an observable on all
output blocks jointly. -/
def view (mask x : ι → Labels m r) : ι → Labels m r :=
  fun i => Labels.cleanView (mask i) (x i)

/-- The code's terminal classical repetition word. -/
def repeated (r : Nat) (b : ι → Bool) : ι → Labels m r :=
  fun i => Labels.constant (b i) r

theorem decoded_of_view_eq (hradius : 2 * k < m)
    {mask x : ι → Labels m r} {b : ι → Bool}
    (hs : ∀ i, Labels.Sparse k (mask i)) (h : view mask x = view mask (repeated r b)) :
    (fun i => Labels.majority (x i)) = b :=
  funext (fun i => Labels.majority_of_cleanView_eq hradius (hs i) (congrFun h i))

theorem view_repeated_injective (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i)) :
    Function.Injective (fun b : ι → Bool => view mask (repeated r b)) :=
  fun _ _ h => funext (fun i => Labels.repetition_cleanView_injective hradius (hs i) (congrFun h i))

variable [Fintype ι] [DecidableEq ι] [Fintype Ω]

private theorem exists_repeated_of_pos
    {mask : ι → Labels m r} {x : Ω → ι → Labels m r}
    {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω) {p : (ι → Bool) → ℝ}
    (hview : ∀ y, eventMass w (fun ω => view mask (x ω) = view mask y) =
      eventMass p (fun b => view mask (repeated r b) = view mask y))
    (ω : Ω) (hω : 0 < w ω) :
    ∃ b, view mask (x ω) = view mask (repeated r b) := by
  classical
  by_contra hn
  let v := view mask (x ω)
  have he : eventMass p (fun b => view mask (repeated r b) = v) = 0 := by
    unfold eventMass
    suffices h : (univ.filter (fun b : ι → Bool =>
        view mask (repeated r b) = v)) = ∅ by simp [h]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro b hb
    exact hn ⟨b, (Finset.mem_filter.mp hb).2.symm⟩
  have hwle : w ω ≤ eventMass w (fun ω' => view mask (x ω') = v) := by
    unfold eventMass
    exact Finset.single_le_sum (fun a _ => hw a) (by simp [v])
  rw [hview (x ω), he] at hwle
  exact not_lt_of_ge hwle hω

/-- If the joint output distribution after discarding the sparse mask
equals that of the ideal repetition law, then recursive majority returns
exactly the ideal logical law. The decoder does not know the mask. -/
theorem decodedLaw_eq_of_clean_marginal (hradius : 2 * k < m)
    {mask : ι → Labels m r} (hs : ∀ i, Labels.Sparse k (mask i))
    {x : Ω → ι → Labels m r} {w : Ω → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {p : (ι → Bool) → ℝ}
    (hview : ∀ y, eventMass w (fun ω => view mask (x ω) = view mask y) =
      eventMass p (fun b => view mask (repeated r b) = view mask y))
    (b : ι → Bool) :
    eventMass w (fun ω => (fun i => Labels.majority (x ω i)) = b) = p b := by
  classical
  calc
    _ = eventMass w (fun ω => view mask (x ω) = view mask (repeated r b)) := by
      unfold eventMass
      simp only [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro ω _
      by_cases hz : w ω = 0
      · simp [hz]
      · obtain ⟨c, hc⟩ := exists_repeated_of_pos hw hview ω
          (lt_of_le_of_ne (hw ω) (Ne.symm hz))
        have hd := decoded_of_view_eq hradius hs hc
        have hiff : (fun i => Labels.majority (x ω i)) = b ↔
            view mask (x ω) = view mask (repeated r b) := by
          exact ⟨fun h =>
            hc.trans (congrArg (fun z => view mask (repeated r z)) (hd.symm.trans h)),
            decoded_of_view_eq hradius hs⟩
        simp [hiff]
    _ = eventMass p (fun c => view mask (repeated r c) = view mask (repeated r b)) := hview _
    _ = p b := by
      have hiff (c : ι → Bool) :
          view mask (repeated r c) = view mask (repeated r b) ↔ c = b :=
        (view_repeated_injective hradius hs).eq_iff
      simp [eventMass, hiff, Finset.sum_filter]

end FTQCLean.AharonovBenOr

end

/-!
## Basis splitting for clean output marginals

One computational-basis bit per physical leaf. A fixed support splits
the measured wires into the retained and discarded coordinates. The
coordinates may be scattered across all output blocks.
-/

namespace FTQCLean.AharonovBenOr

namespace Address

@[simp] theorem label_get {m r : Nat} (x : Labels m r) :
    label (get x) = x := by
  induction r with
  | zero => rfl
  | succ r ih => exact funext (fun i => ih (x i))

/-- The hierarchy is a reindexing of a flat computational basis. -/
def basisEquiv (m r : Nat) : Labels m r ≃ (Address m r → Bool) where
  toFun := get
  invFun := label
  left_inv := label_get
  right_inv f := funext (get_label f)

theorem get_zip {m r : Nat} (f : Bool → Bool → Bool)
    (x y : Labels m r) (a : Address m r) :
    get (Labels.zip f x y) a = f (get x a) (get y a) := by
  induction r with
  | zero => rfl
  | succ r ih =>
      obtain ⟨i, a⟩ := a
      exact ih (x i) (y i) a

end Address

variable {ι : Type} {m r : Nat}

/-- A physical output address whose mask flag is zero. -/
def CleanAddress (mask : ι → Labels m r) :=
  {a : ι × Address m r // Address.get (mask a.1) a.2 = false}

/-- A physical output address that is discarded. -/
def DirtyAddress (mask : ι → Labels m r) :=
  {a : ι × Address m r // ¬ Address.get (mask a.1) a.2 = false}

instance [Fintype ι] (mask : ι → Labels m r) : Fintype (CleanAddress mask) :=
  inferInstanceAs (Fintype {a : ι × Address m r // Address.get (mask a.1) a.2 = false})

instance [Fintype ι] (mask : ι → Labels m r) : Fintype (DirtyAddress mask) :=
  inferInstanceAs (Fintype {a : ι × Address m r // ¬ Address.get (mask a.1) a.2 = false})

instance {m : Nat} (r : Nat) : DecidableEq (Address m r) := by
  induction r with
  | zero => exact inferInstanceAs (DecidableEq Unit)
  | succ r ih => exact inferInstanceAs (DecidableEq (Fin m × Address m r))

instance [DecidableEq ι] (mask : ι → Labels m r) : DecidableEq (CleanAddress mask) :=
  inferInstanceAs (DecidableEq {a : ι × Address m r // Address.get (mask a.1) a.2 = false})

instance [DecidableEq ι] (mask : ι → Labels m r) : DecidableEq (DirtyAddress mask) :=
  inferInstanceAs (DecidableEq {a : ι × Address m r // ¬ Address.get (mask a.1) a.2 = false})

/-- Collect the clean and dirty coordinates as separate basis factors. -/
def basisPartition (mask : ι → Labels m r) :
    (ι → Labels m r) ≃ (CleanAddress mask → Bool) × (DirtyAddress mask → Bool) :=
  (Equiv.piCongrRight (fun _ => Address.basisEquiv m r)).trans
    ((Equiv.curry ι (Address m r) Bool).symm.trans
      (Equiv.piEquivPiSubtypeProd (fun a : ι × Address m r =>
        Address.get (mask a.1) a.2 = false) (fun _ => Bool)))

@[simp] theorem basisPartition_clean_apply (mask x : ι → Labels m r) (a : CleanAddress mask) :
    (basisPartition mask x).1 a = Address.get (x a.val.1) a.val.2 := rfl

theorem basisPartition_clean_eq_iff (mask x y : ι → Labels m r) :
    (basisPartition mask x).1 = (basisPartition mask y).1 ↔ view mask x = view mask y := by
  constructor
  · intro h
    funext i
    apply (Address.basisEquiv m r).injective
    funext a
    change Address.get (Labels.cleanView (mask i) (x i)) a =
      Address.get (Labels.cleanView (mask i) (y i)) a
    simp only [Labels.cleanView, Address.get_zip]
    cases ha : Address.get (mask i) a
    · exact congrFun h ⟨(i, a), ha⟩
    · rfl
  · intro h
    funext a
    have hc := congrArg (fun z => Address.get (z a.val.1) a.val.2) h
    simpa [view, Labels.cleanView, Address.get_zip, a.property] using hc

end FTQCLean.AharonovBenOr
