/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Cover

/-!
# Counting fault configurations

Let the faults of a circuit contribute, by exclusive or, to a code word of bits, and let `E` be a
set of code words. The probability of `E` under local stochastic noise of rate `q` is at most
`∑ d < D, N d * q ^ d + n.choose D * q ^ D`, where `n` is the number of locations and `N d` the
number of the assignments of nonzero contributions to `d` locations with total in `E`. The numbers
`N d` are computed by a recursion over the list of locations.

## Main definitions

* `WeightedCover.faultCount`: the number of assignments of `d` nonzero contributions with a total
  in `E`.
* `WeightedCover.faultCode`: the code word of an assignment of faults.

## Main statements

* `WeightedCover.cov_faultCode`: the bound.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV C (counting of the faults of the preparation at level one); D.
Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 11.4 (counting of malignant sets).
-/

open Finset
open scoped ENNReal

namespace WeightedCover

/-- **The number of assignments** of nonzero contributions to `d` of the locations of the list, for
which the total and `x` give a code word in `E`. -/
def faultCount (E : ℕ → Bool) (T : List (List ℕ)) : ℕ → ℕ → ℕ :=
  T.foldr (fun A c d x => match d with
    | 0 => c 0 x
    | d + 1 => A.foldr (fun a s => c d (x ^^^ a) + s) (c (d + 1) x)) fun d x => match d with
    | 0 => bif E x then 1 else 0
    | _ + 1 => 0

section General

variable {σ V : Type*} (E : ℕ → Bool) (A : σ → List ℕ) (c : σ → V → ℕ)

/-- **The code word** of an assignment of faults. -/
def faultCode (F : σ → V) : List σ → ℕ
  | [] => 0
  | s :: T => c s (F s) ^^^ faultCode F T

/-- The sets of locations counted by `WeightedCover.faultCount`. -/
def faultSets : List σ → ℕ → ℕ → List (List σ)
  | [], 0, x => bif E x then [[]] else []
  | [], _ + 1, _ => []
  | _ :: T, 0, x => faultSets T 0 x
  | s :: T, d + 1, x => (A s).foldr (fun a l => (faultSets T d (x ^^^ a)).map (s :: ·) ++ l)
      (faultSets T (d + 1) x)

theorem length_faultSets : ∀ (L : List σ) (d x : ℕ),
    (faultSets E A L d x).length = faultCount E (L.map A) d x
  | [], 0, x => by
    change (bif E x then [[]] else []).length = bif E x then 1 else 0
    cases E x <;> rfl
  | [], _ + 1, _ => rfl
  | _ :: T, 0, x => length_faultSets T 0 x
  | s :: T, d + 1, x => by
    change (List.foldr (fun a l => (faultSets E A T d (x ^^^ a)).map (s :: ·) ++ l)
      (faultSets E A T (d + 1) x) (A s)).length = _
    change _ = (A s).foldr (fun a n => faultCount E (T.map A) d (x ^^^ a) + n)
      (faultCount E (T.map A) (d + 1) x)
    induction A s with
    | nil => exact length_faultSets T (d + 1) x
    | cons a l ih =>
      rw [List.foldr_cons, List.foldr_cons, List.length_append, List.length_map, ih,
        length_faultSets T d]

theorem mem_faultSets : ∀ (L : List σ) (d x : ℕ), ∀ S ∈ faultSets E A L d x,
    S.Sublist L ∧ S.length = d
  | [], 0, x, S, hS => by
    rw [faultSets] at hS
    cases h : E x
    · rw [h] at hS
      exact absurd hS List.not_mem_nil
    · rw [h] at hS
      rw [List.mem_singleton.mp hS]
      exact ⟨List.Sublist.refl _, rfl⟩
  | [], _ + 1, _, S, hS => absurd hS List.not_mem_nil
  | s :: T, 0, x, S, hS => by
    obtain ⟨h1, h2⟩ := mem_faultSets T 0 x S hS
    exact ⟨h1.cons _, h2⟩
  | s :: T, d + 1, x, S, hS => by
    change S ∈ List.foldr _ _ (A s) at hS
    revert hS
    generalize A s = B
    intro hS
    induction B with
    | nil =>
      obtain ⟨h1, h2⟩ := mem_faultSets T (d + 1) x S hS
      exact ⟨h1.cons _, h2⟩
    | cons a l ih =>
      rw [List.foldr_cons, List.mem_append] at hS
      rcases hS with hS | hS
      · obtain ⟨S', hS', rfl⟩ := List.mem_map.mp hS
        obtain ⟨h1, h2⟩ := mem_faultSets T d _ S' hS'
        exact ⟨h1.cons_cons _, by rw [List.length_cons, h2]⟩
      · exact ih hS

variable {E A c}

/-- An assignment of faults whose code word is in `E` has all locations of a counted set faulty. -/
theorem exists_faultSets (hA : ∀ s v, c s v ≠ 0 → c s v ∈ A s) (F : σ → V) :
    ∀ (L : List σ) (x : ℕ), E (x ^^^ faultCode c F L) = true →
      ∃ S ∈ faultSets E A L (L.countP fun s => c s (F s) != 0) x, ∀ s ∈ S, c s (F s) ≠ 0
  | [], x, h => by
    have h' : E x = true := by simpa [faultCode] using h
    exact ⟨[], by simp [faultSets, h'], fun s hs => absurd hs List.not_mem_nil⟩
  | s :: T, x, h => by
    by_cases h0 : c s (F s) = 0
    · have h1 : E (x ^^^ faultCode c F T) = true := by
        simpa only [faultCode, h0, Nat.zero_xor] using h
      obtain ⟨S, hS, h2⟩ := exists_faultSets hA F T x h1
      have h3 : (s :: T).countP (fun s => c s (F s) != 0) = T.countP fun s => c s (F s) != 0 := by
        rw [List.countP_cons_of_neg]
        simp [h0]
      rw [h3]
      refine ⟨S, ?_, h2⟩
      revert hS
      cases T.countP fun s => c s (F s) != 0 with
      | zero => exact id
      | succ d =>
        intro hS
        change S ∈ List.foldr _ _ (A s)
        induction A s with
        | nil => exact hS
        | cons a l ih =>
          rw [List.foldr_cons, List.mem_append]
          exact Or.inr ih
    · have h1 : E ((x ^^^ c s (F s)) ^^^ faultCode c F T) = true := by
        rw [Nat.xor_assoc]
        exact h
      obtain ⟨S, hS, h2⟩ := exists_faultSets hA F T _ h1
      have h3 : (s :: T).countP (fun s => c s (F s) != 0) =
          (T.countP fun s => c s (F s) != 0) + 1 := by
        rw [List.countP_cons_of_pos]
        simp [h0]
      rw [h3]
      refine ⟨s :: S, ?_, fun t ht => ?_⟩
      · have h4 := hA s (F s) h0
        change _ ∈ List.foldr _ _ (A s)
        revert h4
        generalize A s = B
        intro h4
        induction B with
        | nil => exact absurd h4 List.not_mem_nil
        | cons a l ih =>
          rw [List.foldr_cons, List.mem_append]
          rcases List.mem_cons.mp h4 with h5 | h5
          · left
            rw [← h5]
            exact List.mem_map.mpr ⟨S, hS, rfl⟩
          · exact Or.inr (ih h5)
      · rcases List.mem_cons.mp ht with rfl | ht
        · exact h0
        · exact h2 t ht

/-- **The probability of a set of code words** is at most the sum of the numbers of assignments
times the powers of the rate, and a remainder for `D` or more faults. -/
theorem cov_faultCode [Zero V] {L : List σ} (hL : L.Nodup)
    (hA : ∀ s v, c s v ≠ 0 → c s v ∈ A s) (hc : ∀ s, c s 0 = 0) (D : ℕ) (q : ℝ≥0∞) :
    Cov q {F : σ → V | E (faultCode c F L) = true}
      ((∑ d ∈ range D, (faultCount E (L.map A) d 0 : ℝ≥0∞) * q ^ d) +
        (L.length.choose D : ℝ≥0∞) * q ^ D) := by
  classical
  have hcard : ∀ S : List σ, S.Sublist L → #S.toFinset = S.length := fun S hS =>
    List.toFinset_card_of_nodup (hL.sublist hS)
  have h1 : ∀ d, Cov q {F : σ → V | E (faultCode c F L) = true ∧
      (L.countP fun s => c s (F s) != 0) = d} (faultCount E (L.map A) d 0 * q ^ d) := by
    intro d
    refine (Dom.list (faultSets E A L d 0) (F := fun S => {F : σ → V | ∀ s ∈ S.toFinset, F s ≠ 0})
      (u := fun _ => q ^ d) (fun S hS => ?_) fun F hF => ?_).mono subset_rfl (le_of_eq ?_)
    · obtain ⟨h1, h2⟩ := mem_faultSets E A L d 0 S hS
      have := Cov.faulty (V := V) (q := q) S.toFinset
      rwa [hcard S h1, h2] at this
    · obtain ⟨S, hS, h2⟩ := exists_faultSets (x := 0) hA F L (by rw [Nat.zero_xor]; exact hF.1)
      rw [hF.2] at hS
      refine ⟨S, hS, fun s hs h0 => h2 s (List.mem_toFinset.mp hs) ?_⟩
      rw [h0, hc]
    · rw [List.map_const', List.sum_replicate, length_faultSets, nsmul_eq_mul]
  have h2 : Cov q {F : σ → V | D ≤ L.countP fun s => c s (F s) != 0}
      ((L.length.choose D : ℝ≥0∞) * q ^ D) := by
    refine (Dom.list (L.sublistsLen D) (F := fun S => {F : σ → V | ∀ s ∈ S.toFinset, F s ≠ 0})
      (u := fun _ => q ^ D) (fun S hS => ?_) fun F hF => ?_).mono subset_rfl (le_of_eq ?_)
    · obtain ⟨h1, h2⟩ := List.mem_sublistsLen.mp hS
      have := Cov.faulty (V := V) (q := q) S.toFinset
      rwa [hcard S h1, h2] at this
    · refine ⟨(L.filter fun s => c s (F s) != 0).take D, List.mem_sublistsLen.mpr
        ⟨(List.take_sublist _ _).trans List.filter_sublist, ?_⟩, fun s hs h0 => ?_⟩
      · rw [List.length_take, ← List.countP_eq_length_filter]
        exact min_eq_left hF
      · have h3 := List.mem_of_mem_take (List.mem_toFinset.mp hs)
        have h4 := (List.mem_filter.mp h3).2
        rw [h0, hc] at h4
        exact absurd h4 (by decide)
    · rw [List.map_const', List.sum_replicate, List.length_sublistsLen, nsmul_eq_mul]
  refine ((Dom.biUnion (range D) fun d _ => h1 d).union h2).mono (fun F hF => ?_) le_rfl
  by_cases h : D ≤ L.countP fun s => c s (F s) != 0
  · exact Or.inr h
  · exact Or.inl (Set.mem_iUnion₂.mpr ⟨_, mem_range.mpr (not_le.mp h), hF, rfl⟩)

end General

end WeightedCover
