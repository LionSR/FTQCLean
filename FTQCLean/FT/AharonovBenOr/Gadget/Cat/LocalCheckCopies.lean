import Std

/-!
# Dedicated coherent cat-check bits

The binary comparator and the dedicated per-data-site check registers of
Aharonov–Ben-Or §4.6 (arXiv numbering). These are computational-basis maps,
so arbitrary superpositions are transported by their linear extension.
The independently addressed copy faults below are faults after the checks
have been computed, not a model of faults inside the shared cat verifier.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies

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

end FTQCLean.AharonovBenOr.CatLocalCheckCopies
