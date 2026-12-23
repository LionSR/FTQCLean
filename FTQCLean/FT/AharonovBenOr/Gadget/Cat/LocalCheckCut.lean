import FTQCLean.FT.AharonovBenOr.Gadget.Cat.LocalCheckCopies

/-!
# Shared cat-control faults across a comparison cut

A bit flip on either control of a comparison changes the shared cat word,
not just its scratch tape. The following basis-map calculation tracks the
old word in already completed comparisons and the translated word in later
comparisons. It does not model phase errors or faults within the AND circuit.
-/

namespace FTQCLean.AharonovBenOr.CatLocalCheckCopies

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
  · have hpar := pairShift_same_parity_outside (k := k) (i := i)
      (h.resolve_left (fun hn' => hn' hp)) a b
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

end FTQCLean.AharonovBenOr.CatLocalCheckCopies
