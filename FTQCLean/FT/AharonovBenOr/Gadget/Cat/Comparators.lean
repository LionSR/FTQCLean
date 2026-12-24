/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Std

/-!
# Comparisons on a shared cat state

Addressed comparator gates on a cat wire, the X faults that survive them, and the history of a cat
shared by several comparisons.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies

/-!
## Dedicated coherent cat-check bits

The binary comparator and the dedicated per-data-site check registers of
Aharonov–Ben-Or §4.6 (arXiv numbering). These are computational-basis maps,
so arbitrary superpositions are transported by their linear extension.
The independently addressed copy faults below are faults after the checks
have been computed, not a model of faults inside the shared cat verifier.
-/

/-- Boolean action of a Toffoli on its target. -/
def toffoliTarget (a b t : Bool) : Bool := Bool.xor t (a && b)

/-- Run the positive-control Toffoli and the negative-control Toffoli.
The negative controls are implemented by conjugating by NOT on both controls. -/
def compareTarget (a b t : Bool) : Bool :=
  toffoliTarget (!a) (!b) (toffoliTarget a b t)

theorem compareTarget_eq (a b t : Bool) :
    compareTarget a b t = Bool.xor t (a == b) := by
  cases a <;> cases b <;> cases t <;> rfl

theorem compareTarget_involutive (a b t : Bool) :
    compareTarget a b (compareTarget a b t) = t := by
  cases a <;> cases b <;> cases t <;> rfl

/-- Each comparator targets its own bit; the even edges are executed first. -/
def edgeOrder (n : Nat) : List Nat :=
  ((List.range n).filter fun k => k % 2 == 0) ++
  ((List.range n).filter fun k => !(k % 2 == 0))

theorem mem_edgeOrder {n k : Nat} : k ∈ edgeOrder n ↔ k < n := by
  by_cases h : k % 2 == 0 <;> simp [edgeOrder, h, List.mem_range]

theorem edgeOrder_perm (n : Nat) : (edgeOrder n).Perm (List.range n) :=
  List.filter_append_perm _ _

theorem edgeOrder_nodup (n : Nat) : (edgeOrder n).Nodup :=
  (edgeOrder_perm n).nodup_iff.mpr List.nodup_range

/-- The two passes have disjoint cat pairs within each pass. The copies
at one edge still share controls, so this is not a parallelism theorem
for all copy-indexed Toffolis. -/
theorem disjoint_same_pass {a b : Nat} (h : a % 2 = b % 2) (hab : a ≠ b) :
    a + 1 < b ∨ b + 1 < a := by
  omega

/-- A scheduled comparator changes only the scratch bit at its own edge. -/
def compareStep (x r : Nat → Bool) (k : Nat) : Nat → Bool :=
  fun i => if i = k then compareTarget (x i) (x (i + 1)) (r i) else r i

/-- The order matters for fault bookkeeping but the ideal net value at
each addressed target is the result of its unique local comparison. -/
theorem fold_compareStep (x r : Nat → Bool) (ks : List Nat) (hn : ks.Nodup) (i : Nat) :
    ks.foldl (compareStep x) r i =
      if i ∈ ks then compareTarget (x i) (x (i + 1)) (r i) else r i := by
  induction ks generalizing r with
  | nil => simp
  | cons k ks ih =>
    rw [List.nodup_cons] at hn
    simp only [List.foldl_cons, ih _ hn.2, List.mem_cons]
    by_cases h : i = k
    · subst k
      simp [hn.1, compareStep]
    · simp [compareStep, h]

theorem fold_compareStep_edgeOrder (n : Nat) (x r : Nat → Bool) (i : Nat) :
    (edgeOrder n).foldl (compareStep x) r i =
      if i < n then compareTarget (x i) (x (i + 1)) (r i) else r i := by
  rw [fold_compareStep _ _ _ (edgeOrder_nodup n)]
  simp only [mem_edgeOrder]

/-- Every checked edge belongs to the chain; consecutive edges suffice to
establish equality of all entries of the word. -/
theorem all_edgeOrder_iff_constant (n : Nat) (x : Nat → Bool) :
    (edgeOrder n).all (fun k => compareTarget (x k) (x (k + 1)) false) = true ↔
      ∀ j ≤ n, x j = x 0 := by
  rw [List.all_eq_true]
  constructor
  · intro h j hj
    induction j with
    | zero => rfl
    | succ k ih =>
      have he := h k (mem_edgeOrder.mpr (by omega))
      have hs : x k = x (k + 1) := by
        simpa [compareTarget_eq] using he
      exact hs.symm.trans (ih (by omega))
  · intro h k hk
    have hk' := mem_edgeOrder.mp hk
    simp [compareTarget_eq, h k (by omega), h (k + 1) (by omega)]

/-- Fresh check-target value for one copy, before any perturbation.
The full tape retained by the reversible circuit is not erased by this read. -/
def cleanCheck (n : Nat) (x : Nat → Bool) : Bool :=
  (edgeOrder n).all fun k => compareTarget (x k) (x (k + 1)) false

/-- Address the comparison tapes by (copy, edge), then independently XOR
each tape's AND into the corresponding check register. -/
def checkLayer {I : Type} (n : Nat) (tape : I → Nat → Bool) (q : I → Bool) :
    I → Bool :=
  fun i => Bool.xor (q i) ((edgeOrder n).all (tape i))

theorem checkLayer_involutive {I : Type} (n : Nat) (tape : I → Nat → Bool)
    (q : I → Bool) :
    checkLayer n tape (checkLayer n tape q) = q := by
  funext i
  simp only [checkLayer]
  cases q i <;> cases (edgeOrder n).all (tape i) <;> rfl

theorem checkLayer_eq_of_tape_eq {I : Type} (n : Nat)
    (tape tape' : I → Nat → Bool) (q : I → Bool) (i : I)
    (h : ∀ k < n, tape i k = tape' i k) :
    checkLayer n tape q i = checkLayer n tape' q i := by
  have ha : (edgeOrder n).all (tape i) = (edgeOrder n).all (tape' i) := by
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true]
    constructor
    · intro ht k hk
      rw [← h k (mem_edgeOrder.mp hk)]
      exact ht k hk
    · intro ht k hk
      rw [h k (mem_edgeOrder.mp hk)]
      exact ht k hk
  simp [checkLayer, ha]

/-- Local controlled-X step on data (one basis-level instance of the
paper's per-site controlled syndrome operations). -/
def routeX {I : Type} (check mask data : I → Bool) : I → Bool :=
  fun i => toffoliTarget (check i) (mask i) (data i)

theorem routeX_eq_of_check_eq {I : Type} (check check' mask data : I → Bool)
    (i : I) (h : check i = check' i) :
    routeX check mask data i = routeX check' mask data i := by
  simp [routeX, h]

/-- A fault in one dedicated comparison tape cannot change any data output
at another address. Shared cat-wire faults are outside this lemma. -/
theorem routeX_checkLayer_eq_outside {I : Type} (n : Nat)
    (tape tape' : I → Nat → Bool) (q mask data : I → Bool) (j i : I)
    (h : ∀ a ≠ j, ∀ k < n, tape a k = tape' a k) (hi : i ≠ j) :
    routeX (checkLayer n tape q) mask data i =
      routeX (checkLayer n tape' q) mask data i :=
  routeX_eq_of_check_eq _ _ _ _ i (checkLayer_eq_of_tape_eq n _ _ _ i (h i hi))

/-- Fresh identical comparisons in every tape produce one check bit per
data site, each equal to the full-chain check. -/
theorem checkLayer_fresh {I : Type} (n : Nat) (x : Nat → Bool) (i : I) :
    checkLayer n (fun _ k => compareTarget (x k) (x (k + 1)) false)
      (fun _ : I => false) i = cleanCheck n x := by
  simp [checkLayer, cleanCheck]

/-- The ideal ordered network, with zero initialization, produces the
dedicated checks. It does not merge the scratch tapes or uncompute them. -/
theorem checkLayer_after_edgeOrder {I : Type} (n : Nat) (x : Nat → Bool) (i : I) :
    checkLayer n (fun _ => (edgeOrder n).foldl (compareStep x) (fun _ => false))
      (fun _ : I => false) i = cleanCheck n x := by
  rw [← checkLayer_fresh n x i]
  apply checkLayer_eq_of_tape_eq
  intro k hk
  simp [fold_compareStep_edgeOrder, hk]

/-- At every data address outside a declared dirty set, the actual route
agrees with the clean route provided that address's tape is undisturbed. -/
theorem routeX_checkLayer_eq_of_clean_lane {I : Type} (n : Nat)
    (tape tape' : I → Nat → Bool) (q mask data : I → Bool)
    (dirty : I → Prop) (h : ∀ i, ¬ dirty i → ∀ k < n, tape i k = tape' i k)
    (i : I) (hi : ¬ dirty i) :
    routeX (checkLayer n tape q) mask data i =
      routeX (checkLayer n tape' q) mask data i :=
  routeX_eq_of_check_eq _ _ _ _ i (checkLayer_eq_of_tape_eq n _ _ _ i (h i hi))

/-!
## Shared cat history with copy-addressed comparison records

Each event occurs once in chronological order. A cat shift can affect many
later copies, whereas a scratch shift touches only its assigned address.
Stable comparisons certify equality of untouched endpoints; no claim is
made here about Pauli phases or faults inside the comparison/AND gates.
-/

namespace History

variable {I : Type} [DecidableEq I]

/-- Comparison copy and left edge, or an imposed cat/scratch bit shift. -/
inductive Event (I : Type) where
  | sample (copy : I) (edge : Nat)
  | catX (site : Nat)
  | scratchX (copy : I) (edge : Nat)

structure State (I : Type) where
  cat : Nat → Bool
  tape : I × Nat → Bool

def step (s : State I) : Event I → State I
  | .sample j e =>
    { s with tape := fun a => if a = (j, e) then
          compareTarget (s.cat e) (s.cat (e + 1)) (s.tape a) else s.tape a }
  | .catX k => { s with cat := fun i => if i = k then !s.cat i else s.cat i }
  | .scratchX j e =>
    { s with tape := fun a => if a = (j, e) then !s.tape a else s.tape a }

def run (s : State I) (events : List (Event I)) : State I :=
  events.foldl step s

def Event.avoidsCat (i : Nat) : Event I → Prop
  | .catX k => i ≠ k
  | _ => True

def Event.avoidsTape (a : I × Nat) : Event I → Prop
  | .sample j e | .scratchX j e => a ≠ (j, e)
  | _ => True

theorem run_append (s : State I) (pre post : List (Event I)) :
    run s (pre ++ post) = run (run s pre) post := by
  simp [run, List.foldl_append]

theorem step_cat_of_avoids (s : State I) (ev : Event I) (i : Nat)
    (h : ev.avoidsCat i) : (step s ev).cat i = s.cat i := by
  cases ev <;> simp_all [step, Event.avoidsCat]

theorem step_tape_of_avoids (s : State I) (ev : Event I) (a : I × Nat)
    (h : ev.avoidsTape a) : (step s ev).tape a = s.tape a := by
  cases ev <;> simp_all [step, Event.avoidsTape]

theorem run_cat_of_avoids (s : State I) (events : List (Event I)) (i : Nat)
    (h : ∀ ev ∈ events, ev.avoidsCat i) : (run s events).cat i = s.cat i := by
  induction events generalizing s with
  | nil => rfl
  | cons ev tail ih =>
    change (run (step s ev) tail).cat i = s.cat i
    rw [ih _ (fun ev' he => h ev' (List.mem_cons_of_mem _ he))]
    exact step_cat_of_avoids s ev i (h ev (List.mem_cons_self ..))

theorem run_tape_of_avoids (s : State I) (events : List (Event I)) (a : I × Nat)
    (h : ∀ ev ∈ events, ev.avoidsTape a) : (run s events).tape a = s.tape a := by
  induction events generalizing s with
  | nil => rfl
  | cons ev tail ih =>
    change (run (step s ev) tail).tape a = s.tape a
    rw [ih _ (fun ev' he => h ev' (List.mem_cons_of_mem _ he))]
    exact step_tape_of_avoids s ev a (h ev (List.mem_cons_self ..))

/-- The selected tape cell reports the two cat bits at the instant of
sampling, even with arbitrarily many other samples and shifts. -/
theorem run_sample (s : State I) (pre post : List (Event I)) (j : I) (e : Nat)
    (hp : ∀ ev ∈ pre, ev.avoidsTape (j, e))
    (hq : ∀ ev ∈ post, ev.avoidsTape (j, e)) :
    (run s (pre ++ .sample j e :: post)).tape (j, e) =
      compareTarget ((run s pre).cat e) ((run s pre).cat (e + 1)) (s.tape (j, e)) := by
  rw [run_append]
  change (run (step (run s pre) (.sample j e)) post).tape (j, e) = _
  rw [run_tape_of_avoids _ _ _ hq]
  simp [step, run_tape_of_avoids _ _ _ hp]

/-- One undisturbed tape cell sampled once, certifying endpoint equality. -/
def StableSample (events : List (Event I)) (j : I) (e : Nat) : Prop :=
  ∃ pre post, events = pre ++ .sample j e :: post ∧
    (∀ ev ∈ pre, ev.avoidsTape (j, e)) ∧
    (∀ ev ∈ post, ev.avoidsTape (j, e)) ∧
    (∀ ev ∈ events, ev.avoidsCat e) ∧ (∀ ev ∈ events, ev.avoidsCat (e + 1))

theorem stableSample_final_eq_iff (s : State I) (events : List (Event I)) (j : I) (e : Nat)
    (h : StableSample events j e) (hzero : s.tape (j, e) = false) :
    (run s events).tape (j, e) = true ↔ (run s events).cat e = (run s events).cat (e + 1) := by
  obtain ⟨pre, post, hsplit, hp, hq, hl, hr⟩ := h
  have hpre (i : Nat) (hi : ∀ ev ∈ events, ev.avoidsCat i) :
      ∀ ev ∈ pre, ev.avoidsCat i := by
    intro ev hev
    exact hi ev (hsplit ▸ List.mem_append_left _ hev)
  have hc := run_sample s pre post j e hp hq
  rw [run_cat_of_avoids _ _ _ (hpre e hl), run_cat_of_avoids _ _ _ (hpre (e + 1) hr),
    hzero, compareTarget_eq] at hc
  rw [run_cat_of_avoids _ _ _ hl, run_cat_of_avoids _ _ _ hr, hsplit, hc]
  simp

/-- Different clean copies may certify different edges. To infer equality
across a chain interval one needs one stable accepted sample per edge,
not one wholly untouched copy and not a separate cat per copy. -/
theorem final_cat_eq_on_interval (s : State I) (events : List (Event I))
    (lo hi : Nat) (hle : lo ≤ hi)
    (h : ∀ e, lo ≤ e → e < hi → ∃ j, StableSample events j e ∧
      s.tape (j, e) = false ∧ (run s events).tape (j, e) = true) :
    (run s events).cat lo = (run s events).cat hi := by
  induction hi with
  | zero =>
    have heq : lo = 0 := by omega
    rw [heq]
  | succ k ih =>
    by_cases hk : lo ≤ k
    · obtain ⟨j, hj, hz, ha⟩ := h k hk (by omega)
      exact (ih hk (fun e he he' => h e he (by omega))).trans
        ((stableSample_final_eq_iff s events j k hj hz).mp ha)
    · have heq : lo = k + 1 := by omega
      rw [heq]

end History

/-!
## Shared cat-control faults across a comparison cut

A bit flip on either control of a comparison changes the shared cat word,
not just its scratch tape. The following basis-map calculation tracks the
old word in already completed comparisons and the translated word in later
comparisons. It does not model phase errors or faults within the AND circuit.
-/

/-- Cat control shifts from one comparator's two active control coordinates. -/
def pairShift (k : Nat) (a b : Bool) (i : Nat) : Bool :=
  if i = k then a else if i = k + 1 then b else false

theorem pairShift_eq_false {k i : Nat} (h₁ : i ≠ k) (h₂ : i ≠ k + 1)
    (a b : Bool) : pairShift k a b i = false := by
  simp [pairShift, h₁, h₂]

/-- Comparison scratch changes by the parity of the two cat-control shifts,
even if the scratch is already populated. -/
theorem compareTarget_xor_controls (u v a b t : Bool) :
    compareTarget (Bool.xor u a) (Bool.xor v b) t =
      Bool.xor (compareTarget u v t) (Bool.xor a b) := by
  cases u <;> cases v <;> cases a <;> cases b <;> cases t <;> rfl

theorem pairShift_same_parity_outside {k i : Nat}
    (h : i + 1 < k ∨ k + 1 < i) (a b : Bool) :
    Bool.xor (pairShift k a b i) (pairShift k a b (i + 1)) = false := by
  have ha := pairShift_eq_false (k := k) (i := i) (by omega) (by omega) a b
  have hb := pairShift_eq_false (k := k) (i := i + 1) (by omega) (by omega) a b
  rw [ha, hb]
  rfl

/-- Sample the old word in the prefix and the changed word in the suffix.
Both pieces target the same scratch tape at disjoint addresses. -/
def runCompareCut (pre post : List Nat) (x e r : Nat → Bool) : Nat → Bool :=
  post.foldl (compareStep (fun k => Bool.xor (x k) (e k)))
    (pre.foldl (compareStep x) r)

theorem runCompareCut_apply (pre post : List Nat) (hn : (pre ++ post).Nodup)
    (x e r : Nat → Bool) (i : Nat) :
    runCompareCut pre post x e r i =
      if i ∈ post then
        Bool.xor (compareTarget (x i) (x (i + 1)) (r i)) (Bool.xor (e i) (e (i + 1)))
      else if i ∈ pre then compareTarget (x i) (x (i + 1)) (r i) else r i := by
  rcases List.nodup_append.mp hn with ⟨hp, hs, hd⟩
  unfold runCompareCut
  rw [fold_compareStep _ _ _ hs, fold_compareStep _ _ _ hp]
  by_cases h : i ∈ post
  · have hnot : i ∉ pre := fun hi => hd i hi i h rfl
    simp [h, hnot, compareTarget_xor_controls]
  · simp [h]

theorem runCompareCut_eq_clean_outside (pre post : List Nat)
    (hn : (pre ++ post).Nodup) (x r : Nat → Bool) (k i : Nat) (a b : Bool)
    (h : i ∉ post ∨ i + 1 < k ∨ k + 1 < i) :
    runCompareCut pre post x (pairShift k a b) r i =
      (pre ++ post).foldl (compareStep x) r i := by
  rw [runCompareCut_apply _ _ hn, fold_compareStep _ _ _ hn]
  by_cases hp : i ∈ post
  · have hpar := pairShift_same_parity_outside (k := k) (i := i) (h.resolve_left (fun hn' => hn' hp)) a b
    simp [hp, hpar, List.mem_append]
  · simp [hp, List.mem_append]

/-- For a previously constant cat, every check on a suffix edge must see
equal shift bits. An edge read exclusively before the fault is unconstrained. -/
theorem all_runCompareCut_iff (pre post : List Nat) (hn : (pre ++ post).Nodup)
    (x e : Nat → Bool) (hx : ∀ i ∈ pre ++ post, x i = x (i + 1)) :
    (pre ++ post).all (runCompareCut pre post x e (fun _ => false)) = true ↔
      ∀ i ∈ post, e i = e (i + 1) := by
  rw [List.all_eq_true]
  constructor
  · intro h i hi
    have him : i ∈ pre ++ post := List.mem_append_right _ hi
    have he := h i him
    rw [runCompareCut_apply _ _ hn] at he
    simpa [hi, hx i him, compareTarget_eq] using he
  · intro h i hi
    rw [runCompareCut_apply _ _ hn]
    by_cases hpost : i ∈ post
    · simp [hpost, compareTarget_eq, hx i hi, h i hpost]
    · have hpre : i ∈ pre := (List.mem_append.mp hi).resolve_right hpost
      simp [hpost, hpre, compareTarget_eq, hx i hi]

/-- A single flipped cat control goes undetected exactly when every
comparison incident on that control has already been completed. -/
theorem all_runCompareCut_single_iff (pre post : List Nat)
    (hn : (pre ++ post).Nodup) (x : Nat → Bool)
    (hx : ∀ i ∈ pre ++ post, x i = x (i + 1)) (k : Nat) :
    (pre ++ post).all (runCompareCut pre post x (fun i => i == k) (fun _ => false)) = true ↔
      ∀ i ∈ post, i ≠ k ∧ i + 1 ≠ k := by
  rw [all_runCompareCut_iff _ _ hn _ _ hx]
  constructor
  · intro h i hi
    have he := h i hi
    change (i == k) = (i + 1 == k) at he
    constructor
    · intro heq
      have hn' : i + 1 ≠ k := by omega
      have h₁ : (i == k) = true := by simp [heq]
      have h₂ : (i + 1 == k) = false := by simp [hn']
      rw [h₁, h₂] at he
      contradiction
    · intro heq
      have hn' : i ≠ k := by omega
      have h₁ : (i == k) = false := by simp [hn']
      have h₂ : (i + 1 == k) = true := by simp [heq]
      rw [h₁, h₂] at he
      contradiction
  · intro h i hi
    obtain ⟨hl, hr⟩ := h i hi
    change (i == k) = (i + 1 == k)
    have h₁ : (i == k) = false := by simp [hl]
    have h₂ : (i + 1 == k) = false := by simp [hr]
    exact h₁.trans h₂.symm

/-!
## X shifts between the two native comparison gates

A positive-controlled Toffoli followed by a negative-controlled Toffoli
implements equality only when both gates see the same inputs. This basis
calculation preserves the two surviving cat controls and the existing tape.
It does not include phase faults, nonlinear downstream controls or any
identification of a basis shift with a location in the full noisy factory.
-/

namespace SplitX

structure Wires where
  left : Bool
  right : Bool
  tape : Bool
  deriving DecidableEq

/-- All X bits at a cut denote simultaneous shifts of these three wires. -/
def translate (s x : Wires) : Wires :=
  ⟨s.left ^^ x.left, s.right ^^ x.right, s.tape ^^ x.tape⟩

def positive (s : Wires) : Wires :=
  { s with tape := toffoliTarget s.left s.right s.tape }

def negative (s : Wires) : Wires :=
  { s with tape := toffoliTarget (!s.left) (!s.right) s.tape }

/-- Either control's negative polarity can be implemented by NOT before
and after the ordinary positive-controlled Toffoli. -/
def invertControls (s : Wires) : Wires :=
  { s with left := !s.left, right := !s.right }

theorem negative_eq_conjugated_positive (s : Wires) :
    negative s = invertControls (positive (invertControls s)) := by
  cases s with
  | mk l r t => cases l <;> cases r <;> rfl

/-- A packet of X shifts commutes with the polarity change. This moves a
packet across a NOT layer only, not across the comparator's active gate. -/
theorem translate_invertControls (s x : Wires) :
    translate (invertControls s) x = invertControls (translate s x) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases a <;> cases b <;> rfl

def compare (s : Wires) : Wires := negative (positive s)

theorem compare_tape (s : Wires) :
    (compare s).tape = compareTarget s.left s.right s.tape := rfl

def compareSplit (s x : Wires) : Wires := negative (translate (positive s) x)

/-- Toggle relative to the original scratch, excluding its own shift. -/
def sampledToggle (s x : Wires) : Bool :=
  if x.left then
    if x.right then false else s.left
  else if x.right then s.right else s.left == s.right

theorem compareSplit_eq (s x : Wires) :
    compareSplit s x =
      ⟨s.left ^^ x.left, s.right ^^ x.right, (s.tape ^^ x.tape) ^^ sampledToggle s x⟩ := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl

theorem compareSplit_control (s x : Wires) :
    (compareSplit s x).left = (translate s x).left ∧
      (compareSplit s x).right = (translate s x).right := ⟨rfl, rfl⟩

/-- A control shift has the same output controls at the three placements,
but moving it across either active gate can change the recorded target. -/
theorem compareSplit_tape_eq_late_iff (s x : Wires) :
    (compareSplit s x).tape = (translate (compare s) x).tape ↔
      ((!s.left && !s.right) = (!(s.left ^^ x.left) && !(s.right ^^ x.right))) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> decide

theorem compareSplit_tape_eq_early_iff (s x : Wires) :
    (compareSplit s x).tape = (compare (translate s x)).tape ↔
      ((s.left && s.right) = ((s.left ^^ x.left) && (s.right ^^ x.right))) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> decide

/-- For an initially equal pair and fresh tape, a single middle control
flip passes exactly on the word 11, and leaves unequal final controls.
A two-control middle flip without a tape fault never passes. -/
theorem compareSplit_equal_input (b a c : Bool) :
    (compareSplit ⟨b, b, false⟩ ⟨a, c, false⟩).tape =
      (if a && c then false else if a || c then b else true) := by
  rw [compareSplit_eq]
  cases b <;> cases a <;> cases c <;> rfl

/-- In a native comparison the scratch can be corrupted without changing
either final cat control, even when starting from a populated tape. -/
theorem compareSplit_tape_only (s : Wires) (z : Bool) :
    compareSplit s ⟨false, false, z⟩ = translate (compare s) ⟨false, false, z⟩ := by
  cases s with
  | mk l r t => cases l <;> cases r <;> cases t <;> cases z <;> rfl

/-- The order of the single-wire NOTs is explicit; the two wires are disjoint. -/
def invertLeft (s : Wires) : Wires := { s with left := !s.left }

def invertRight (s : Wires) : Wires := { s with right := !s.right }

/-- Insert a packet at one of the seven cuts of the six-gate realization.
An index beyond the terminal cut also means insertion after all gates. -/
def gateCut (s x : Wires) (k : Nat) : Wires :=
  let inject (i : Nat) (w : Wires) := if k = i then translate w x else w
  let w := positive (inject 0 s)
  let w := invertLeft (inject 1 w)
  let w := invertRight (inject 2 w)
  let w := positive (inject 3 w)
  let w := invertLeft (inject 4 w)
  let w := invertRight (inject 5 w)
  if k ≥ 6 then translate w x else w

theorem gateCut_early (s x : Wires) :
    gateCut s x 0 = compare (translate s x) := by
  cases s with
  | mk l r t => cases x with
    | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl

theorem gateCut_middle (s x : Wires) (k : Nat) (h : 1 ≤ k ∧ k ≤ 3) :
    gateCut s x k = compareSplit s x := by
  have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases hk with rfl | rfl | rfl <;>
    cases s <;> cases x <;>
    rename_i l r t a b z <;>
    cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl

theorem gateCut_late (s x : Wires) (k : Nat) (h : 4 ≤ k) :
    gateCut s x k = translate (compare s) x := by
  have hk : k = 4 ∨ k = 5 ∨ 6 ≤ k := by omega
  rcases hk with rfl | rfl | hk
  · cases s with
    | mk l r t => cases x with
      | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl
  · cases s with
    | mk l r t => cases x with
      | mk a b z => cases l <;> cases r <;> cases t <;> cases a <;> cases b <;> cases z <;> rfl
  · have h₀ : k ≠ 0 := by omega
    have h₁ : k ≠ 1 := by omega
    have h₂ : k ≠ 2 := by omega
    have h₃ : k ≠ 3 := by omega
    have h₄ : k ≠ 4 := by omega
    have h₅ : k ≠ 5 := by omega
    simp only [gateCut, h₀, h₁, h₂, h₃, h₄, h₅, ite_false, hk, ite_true]
    cases s with
    | mk l r t => cases l <;> cases r <;> rfl

end SplitX

namespace Addressed

open SplitX

variable {I : Type} [DecidableEq I]

/-!
## Addressed comparator cuts on one shared cat wire

The local gate map is lifted to a common cat register and separately
addressed scratch cells. The edge and copy indices are not physical fault
identifiers. The present basis map neither expands phase faults nor
bounds errors in the subsequent AND and routing operations.
-/

structure Slot (I : Type) where
  copy : I
  edge : Nat
  cut : Nat
  packet : Wires

def getWires (s : History.State I) (j : I) (e : Nat) : Wires :=
  ⟨s.cat e, s.cat (e + 1), s.tape (j, e)⟩

def putWires (s : History.State I) (j : I) (e : Nat) (w : Wires) : History.State I :=
  ⟨fun i => if i = e then w.left else if i = e + 1 then w.right else s.cat i,
   fun a => if a = (j, e) then w.tape else s.tape a⟩

def step (s : History.State I) (a : Slot I) : History.State I :=
  putWires s a.copy a.edge (gateCut (getWires s a.copy a.edge) a.packet a.cut)

def run (s : History.State I) (xs : List (Slot I)) : History.State I :=
  xs.foldl step s

theorem getWires_putWires (s : History.State I) (j : I) (e : Nat) (w : Wires) :
    getWires (putWires s j e w) j e = w := by
  cases w
  simp [getWires, putWires]

theorem getWires_step (s : History.State I) (a : Slot I) :
    getWires (step s a) a.copy a.edge = gateCut (getWires s a.copy a.edge) a.packet a.cut :=
  getWires_putWires _ _ _ _

theorem step_tape_outside (s : History.State I) (a : Slot I) (key : I × Nat)
    (h : key ≠ (a.copy, a.edge)) : (step s a).tape key = s.tape key := by
  simp [step, putWires, h]

theorem step_cat_outside (s : History.State I) (a : Slot I) (i : Nat)
    (hl : i ≠ a.edge) (hr : i ≠ a.edge + 1) : (step s a).cat i = s.cat i := by
  simp [step, putWires, hl, hr]

/-- At every other copy of the same edge the scratch is untouched, but
there is only one pair of cat wires. Their corruption does not get
confined to the scratch selected by the faulty comparator. -/
theorem step_other_copy (s : History.State I) (a : Slot I) (j : I) (h : j ≠ a.copy) :
    getWires (step s a) j a.edge =
      { gateCut (getWires s a.copy a.edge) a.packet a.cut with tape := s.tape (j, a.edge) } := by
  simp [step, putWires, getWires, h]

theorem gateCut_zero (w : Wires) (k : Nat) :
    gateCut w ⟨false, false, false⟩ k = compare w := by
  have ht (x : Wires) : translate x ⟨false, false, false⟩ = x := by
    cases x with
    | mk l r t => cases l <;> cases r <;> cases t <;> rfl
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [gateCut_early, ht]
  · by_cases hm : k ≤ 3
    · rw [gateCut_middle _ _ _ ⟨hk, hm⟩]
      simp only [compareSplit, ht, SplitX.compare]
    · rw [gateCut_late _ _ _ (by omega), ht]

def cleanSlot (k : Nat) (p : I × Nat) : Slot I :=
  ⟨p.1, p.2, k, ⟨false, false, false⟩⟩

theorem step_cleanSlot (s : History.State I) (k : Nat) (p : I × Nat) :
    step s (cleanSlot k p) = History.step s (.sample p.1 p.2) := by
  simp only [step, cleanSlot, gateCut_zero, History.step, SplitX.compare, positive, negative, getWires,
    putWires, compareTarget]
  congr 1
  funext i
  split
  · rename_i h
    rw [h]
  · split
    · rename_i h
      rw [h]
    · rfl
  · funext key
    split
    · rename_i h
      rw [h]
    · rfl

theorem run_cleanSlots (s : History.State I) (k : Nat) (ps : List (I × Nat)) :
    run s (ps.map (cleanSlot k)) =
      History.run s (ps.map fun p => .sample p.1 p.2) := by
  induction ps generalizing s with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.map_cons, run, History.run, List.foldl_cons]
    rw [step_cleanSlot]
    exact ih _

/-- An isolated addressed record survives every other comparator slot,
even if those slots touch its cat controls. -/
theorem run_tape_outside (s : History.State I) (xs : List (Slot I)) (key : I × Nat)
    (h : ∀ a ∈ xs, key ≠ (a.copy, a.edge)) : (run s xs).tape key = s.tape key := by
  induction xs generalizing s with
  | nil => rfl
  | cons a xs ih =>
    change (run (step s a) xs).tape key = _
    rw [ih _ (fun b hb => h b (List.mem_cons_of_mem _ hb))]
    exact step_tape_outside s a key (h a (List.mem_cons_self ..))

/-- The selected tape uses the actual cat word at its own native cut.
Other comparators can alter this word but do not write the selected tape. -/
theorem run_selected (s : History.State I) (pre post : List (Slot I)) (a : Slot I)
    (hp : ∀ b ∈ pre, (a.copy, a.edge) ≠ (b.copy, b.edge))
    (hq : ∀ b ∈ post, (a.copy, a.edge) ≠ (b.copy, b.edge)) :
    (run s (pre ++ a :: post)).tape (a.copy, a.edge) =
      (gateCut ⟨(run s pre).cat a.edge, (run s pre).cat (a.edge + 1),
          s.tape (a.copy, a.edge)⟩ a.packet a.cut).tape := by
  have hr : run s (pre ++ a :: post) = run (step (run s pre) a) post := by
    simp [run, List.foldl_append]
  rw [hr, run_tape_outside _ _ _ hq]
  have hw := congrArg Wires.tape (getWires_step (run s pre) a)
  change (step (run s pre) a).tape (a.copy, a.edge) = _ at hw
  rw [hw]
  simp only [getWires, run_tape_outside _ _ _ hp]

/-!
## Surviving cat-control support of addressed comparator histories

The tape may report stale parity. In contrast, the cat-control output of
each native comparator cut is exactly a translation. We track the
surviving site flips and separate them from scratch corruption. The
budget counts nonzero control packets, not faults in the whole factory.
-/

theorem gateCut_controls (w p : Wires) (k : Nat) :
    (gateCut w p k).left = (w.left ^^ p.left) ∧
      (gateCut w p k).right = (w.right ^^ p.right) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [gateCut_early]
    exact ⟨rfl, rfl⟩
  · by_cases hm : k ≤ 3
    · rw [gateCut_middle _ _ _ ⟨hk, hm⟩]
      exact compareSplit_control _ _
    · rw [gateCut_late _ _ _ (by omega)]
      exact ⟨rfl, rfl⟩

/-- Entries repeat across slots; repetitions cancel in the word but still
count toward the support bound. Tape-only packets contribute no entry. -/
def flipSites (a : Slot I) : List Nat :=
  (if a.packet.left then [a.edge] else []) ++
    (if a.packet.right then [a.edge + 1] else [])

def flipLedger (xs : List (Slot I)) : List Nat :=
  xs.flatMap flipSites

omit [DecidableEq I] in
theorem mem_flipSites (a : Slot I) (i : Nat) :
    i ∈ flipSites a ↔ (i = a.edge ∧ a.packet.left = true) ∨
      (i = a.edge + 1 ∧ a.packet.right = true) := by
  cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
    simp [flipSites, h₁, h₂]

theorem step_cat_eq_xor (s : History.State I) (a : Slot I) (i : Nat) :
    (step s a).cat i = (s.cat i ^^ decide (i ∈ flipSites a)) := by
  have hc := gateCut_controls (getWires s a.copy a.edge) a.packet a.cut
  by_cases hl : i = a.edge
  · subst i
    simpa [step, putWires, mem_flipSites, getWires] using hc.1
  · by_cases hr : i = a.edge + 1
    · subst i
      simpa [step, putWires, mem_flipSites, getWires] using hc.2
    · simp [step_cat_outside s a i hl hr, mem_flipSites, hl, hr]

/-- Every surviving flip is the parity of its ledger occurrences. -/
def flipParity (i : Nat) (ys : List Nat) : Bool :=
  ys.foldr (fun j b => decide (i = j) ^^ b) false

theorem flipParity_append (i : Nat) (ys zs : List Nat) :
    flipParity i (ys ++ zs) = (flipParity i ys ^^ flipParity i zs) := by
  induction ys with
  | nil => simp [flipParity]
  | cons j ys ih =>
    change (decide (i = j) ^^ flipParity i (ys ++ zs)) = _
    rw [ih]
    simp only [flipParity, List.foldr_cons, Bool.xor_assoc]

omit [DecidableEq I] in
theorem flipParity_slot (i : Nat) (a : Slot I) :
    flipParity i (flipSites a) = decide (i ∈ flipSites a) := by
  by_cases hl : i = a.edge
  · subst i
    cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
      simp [flipParity, flipSites, h₁, h₂]
  · by_cases hr : i = a.edge + 1
    · subst i
      cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
        simp [flipParity, flipSites, h₁, h₂]
    · cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
        simp [flipParity, flipSites, h₁, h₂, hl, hr]

theorem run_cat_eq_xor (s : History.State I) (xs : List (Slot I)) (i : Nat) :
    (run s xs).cat i = (s.cat i ^^ flipParity i (flipLedger xs)) := by
  induction xs generalizing s with
  | nil => simp [run, flipLedger, flipParity]
  | cons a xs ih =>
    change (run (step s a) xs).cat i = (s.cat i ^^ flipParity i
      (flipSites a ++ flipLedger xs))
    rw [ih, step_cat_eq_xor, flipParity_append, flipParity_slot, Bool.xor_assoc]

theorem flipParity_eq_false_of_not_mem (i : Nat) (ys : List Nat) (h : i ∉ ys) :
    flipParity i ys = false := by
  induction ys with
  | nil => rfl
  | cons j ys ih =>
    have hj : i ≠ j := fun e => h (e ▸ List.mem_cons_self ..)
    have hy : i ∉ ys := fun hi => h (List.mem_cons_of_mem _ hi)
    change (decide (i = j) ^^ flipParity i ys) = false
    simp [hj, ih hy]

theorem run_cat_of_not_mem (s : History.State I) (xs : List (Slot I)) (i : Nat)
    (h : i ∉ flipLedger xs) : (run s xs).cat i = s.cat i := by
  rw [run_cat_eq_xor, flipParity_eq_false_of_not_mem _ _ h, Bool.xor_false]

def controlPacketCount (xs : List (Slot I)) : Nat :=
  (xs.filter fun a => a.packet.left || a.packet.right).length

omit [DecidableEq I] in
theorem flipLedger_length_le (xs : List (Slot I)) :
    (flipLedger xs).length ≤ 2 * controlPacketCount xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a xs ih =>
    cases h₁ : a.packet.left <;> cases h₂ : a.packet.right <;>
      simp [flipLedger, flipSites, controlPacketCount, h₁, h₂] at ih ⊢ <;> omega

/-- The mask reports actual surviving changes, not all exposures. It can
be empty even if multiple comparators had nonzero control packets. -/
def survivingSites (xs : List (Slot I)) : List Nat :=
  (flipLedger xs).filter fun i => flipParity i (flipLedger xs)

omit [DecidableEq I] in
theorem survivingSites_length_le (xs : List (Slot I)) :
    (survivingSites xs).length ≤ 2 * controlPacketCount xs :=
  Nat.le_trans (List.length_filter_le _ _) (flipLedger_length_le xs)

theorem mem_survivingSites_iff (s : History.State I) (xs : List (Slot I)) (i : Nat) :
    i ∈ survivingSites xs ↔ (run s xs).cat i ≠ s.cat i := by
  rw [run_cat_eq_xor]
  simp only [survivingSites, List.mem_filter]
  by_cases hm : i ∈ flipLedger xs
  · rw [and_iff_right hm]
    cases s.cat i <;> cases flipParity i (flipLedger xs) <;> decide
  · rw [flipParity_eq_false_of_not_mem _ _ hm]
    simp

/-- A clean, uniquely written sample on two untouched controls reads the
final parity, even though no common fault-free copy was assumed. -/
theorem run_clean_sample_final (s : History.State I) (pre post : List (Slot I))
    (j : I) (e k : Nat)
    (hp : ∀ a ∈ pre, (j, e) ≠ (a.copy, a.edge))
    (hq : ∀ a ∈ post, (j, e) ≠ (a.copy, a.edge))
    (hl : e ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post))
    (hr : e + 1 ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post)) :
    let out := run s (pre ++ cleanSlot k (j, e) :: post)
    out.tape (j, e) = compareTarget (out.cat e) (out.cat (e + 1)) (s.tape (j, e)) := by
  dsimp only
  have hs := run_selected s pre post (cleanSlot k (j, e)) hp hq
  simp only [cleanSlot, gateCut_zero, compare_tape] at hs
  have hs' : (run s (pre ++ cleanSlot k (j, e) :: post)).tape (j, e) =
      compareTarget ((run s pre).cat e) ((run s pre).cat (e + 1)) (s.tape (j, e)) := hs
  rw [hs']
  rw [run_cat_of_not_mem _ _ _ hl, run_cat_of_not_mem _ _ _ hr]
  have liftNotMem (i : Nat) (h : i ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post)) :
      i ∉ flipLedger pre := by
    intro hi
    apply h
    simp only [flipLedger, List.flatMap_append, List.mem_append]
    exact Or.inl hi
  rw [run_cat_of_not_mem _ _ _ (liftNotMem _ hl), run_cat_of_not_mem _ _ _ (liftNotMem _ hr)]

theorem run_clean_sample_pass_iff (s : History.State I) (pre post : List (Slot I))
    (j : I) (e k : Nat) (hf : s.tape (j, e) = false)
    (hp : ∀ a ∈ pre, (j, e) ≠ (a.copy, a.edge))
    (hq : ∀ a ∈ post, (j, e) ≠ (a.copy, a.edge))
    (hl : e ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post))
    (hr : e + 1 ∉ flipLedger (pre ++ cleanSlot k (j, e) :: post)) :
    let out := run s (pre ++ cleanSlot k (j, e) :: post)
    out.tape (j, e) = true ↔ out.cat e = out.cat (e + 1) := by
  dsimp only
  rw [run_clean_sample_final s pre post j e k hp hq hl hr, hf]
  cases (run s (pre ++ cleanSlot k (j, e) :: post)).cat e <;>
    cases (run s (pre ++ cleanSlot k (j, e) :: post)).cat (e + 1) <;> decide

end Addressed

end FTQCLean.AharonovBenOr.CatLocalCheckCopies

/-!
## Multiple location-supported X faults in a native comparator

Each packet is inserted after its own gate; the four one-wire NOTs
cannot insert a packet on the other control or the tape. This is a fixed
binary basis history, not a phase expansion or a model of readout.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX

structure NativeX where
  first : Wires
  notLeftBefore : Bool
  notRightBefore : Bool
  second : Wires
  notLeftAfter : Bool
  notRightAfter : Bool

def NativeX.eval (f : NativeX) (w : Wires) : Wires :=
  let w := translate (positive w) f.first
  let w := translate (invertLeft w) ⟨f.notLeftBefore, false, false⟩
  let w := translate (invertRight w) ⟨false, f.notRightBefore, false⟩
  let w := translate (positive w) f.second
  let w := translate (invertLeft w) ⟨f.notLeftAfter, false, false⟩
  translate (invertRight w) ⟨false, f.notRightAfter, false⟩

def NativeX.leftShift (f : NativeX) : Bool :=
  f.first.left ^^ f.notLeftBefore ^^ f.second.left ^^ f.notLeftAfter

def NativeX.rightShift (f : NativeX) : Bool :=
  f.first.right ^^ f.notRightBefore ^^ f.second.right ^^ f.notRightAfter

/-- Only relative control shifts between the active gates can distinguish
complementary cat inputs. Tape X shifts are common to both inputs. -/
def NativeX.leakBit (f : NativeX) : Bool :=
  f.first.left ^^ f.first.right ^^ f.notLeftBefore ^^ f.notRightBefore

theorem NativeX.eval_controls (f : NativeX) (w : Wires) :
    (f.eval w).left = (w.left ^^ f.leftShift) ∧
      (f.eval w).right = (w.right ^^ f.rightShift) := by
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  rcases w with ⟨x, y, z⟩
  simp only [NativeX.eval, NativeX.leftShift, NativeX.rightShift,
    translate, positive, invertLeft, invertRight]
  constructor
  · cases x <;> cases a <;> cases c <;> cases e <;> cases h <;> rfl
  · cases y <;> cases b <;> cases d <;> cases g <;> cases i <;> rfl

/-- The second Toffoli sees the inter-gate errors; errors on later
NOTs do not change this tape. -/
theorem NativeX.eval_tape (f : NativeX) (w : Wires) :
    (f.eval w).tape =
      (w.tape ^^ f.first.tape ^^ f.second.tape ^^ (w.left && w.right) ^^
        (!(w.left ^^ f.first.left ^^ f.notLeftBefore) &&
          !(w.right ^^ f.first.right ^^ f.notRightBefore))) := by
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  rcases w with ⟨x, y, z⟩
  simp only [NativeX.eval, translate, positive, invertLeft, invertRight, toffoliTarget]
  cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;>
    cases t <;> cases u <;> rfl

theorem NativeX.eval_complement (f : NativeX) (w : Wires) :
    f.eval (invertControls w) =
      { invertControls (f.eval w) with tape := (f.eval w).tape ^^ f.leakBit } := by
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  rcases w with ⟨x, y, z⟩
  simp only [NativeX.eval, NativeX.leakBit, translate, positive, invertLeft,
    invertRight, invertControls, Wires.mk.injEq, toffoliTarget]
  constructor
  · cases x <;> cases a <;> cases c <;> cases e <;> cases h <;> rfl
  · constructor
    · cases y <;> cases b <;> cases d <;> cases g <;> cases i <;> rfl
    · cases x <;> cases y <;> cases z <;> cases a <;> cases b <;> cases c <;> cases d <;>
        cases t <;> cases u <;> rfl

theorem NativeX.tape_different_iff (f : NativeX) (w : Wires) :
    (f.eval (invertControls w)).tape ≠ (f.eval w).tape ↔ f.leakBit = true := by
  rw [f.eval_complement]
  change ((f.eval w).tape ^^ f.leakBit) ≠ (f.eval w).tape ↔ f.leakBit = true
  cases (f.eval w).tape <;> cases f.leakBit <;> decide

def NativeX.controlFlags (f : NativeX) : List Bool :=
  [f.first.left || f.first.right, f.notLeftBefore, f.notRightBefore,
    f.second.left || f.second.right, f.notLeftAfter, f.notRightAfter]

def NativeX.controlFaultCount (f : NativeX) : Nat :=
  (f.controlFlags.filter id).length

theorem NativeX.no_control_faults (f : NativeX) (h : f.controlFaultCount = 0) :
    f.leftShift = false ∧ f.rightShift = false ∧ f.leakBit = false := by
  have hn : true ∉ f.controlFlags := by
    intro ht
    have hm : true ∈ f.controlFlags.filter id := List.mem_filter.mpr ⟨ht, rfl⟩
    have hz : f.controlFlags.filter id = [] := List.length_eq_zero_iff.mp h
    simp [hz] at hm
  rcases f with ⟨⟨a, b, t⟩, c, d, ⟨e, g, u⟩, h, i⟩
  simp only [NativeX.controlFlags, List.mem_cons, List.not_mem_nil, or_false] at hn
  simp only [NativeX.leftShift, NativeX.rightShift, NativeX.leakBit]
  rename_i after
  cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases g <;> cases after <;>
    cases i <;> simp_all

def NativeX.outputChangeCount (f : NativeX) : Nat :=
  (if f.leftShift then 1 else 0) + (if f.rightShift then 1 else 0)

theorem NativeX.outputChangeCount_le (f : NativeX) :
    f.outputChangeCount ≤ 2 * f.controlFaultCount := by
  by_cases h : f.controlFaultCount = 0
  · obtain ⟨hl, hr, _⟩ := f.no_control_faults h
    simp [NativeX.outputChangeCount, hl, hr]
  · have hb : f.outputChangeCount ≤ 2 := by
      cases hl : f.leftShift <;> cases hr : f.rightShift <;>
        simp [NativeX.outputChangeCount, hl, hr]
    omega

end FTQCLean.AharonovBenOr.CatLocalCheckCopies.SplitX
