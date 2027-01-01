/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.Decode

/-!
# Tests on disjoint sets of sources

In a stage of the Fibonacci scheme every decoded block has errors that are sums of errors of
independent sources, and different events read disjoint sets of sources. This file gives the
corresponding rules for `FibonacciScheme.Test`.

## Main definitions

* `FibonacciScheme.LocalOn I E`: the event `E` reads only the sources of `I`.

## Main statements

* `FibonacciScheme.test_inter`: events that read disjoint sets of sources have the product of the
  weights.
* `FibonacciScheme.test_block_of_sums`, `FibonacciScheme.test_of_sum`: events of a block whose
  errors are sums of sources.
* `FibonacciScheme.Pat.wt_eq_one_of_match_zero`: a pattern of the absence of errors has weight one.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Section IV (quasi-independence); D. Gottesman, *Surviving as a Quantum Computer in
a Classical World* (draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover
open scoped ENNReal

namespace FibonacciScheme

/-- A pattern matched by the absence of errors has weight one. -/
theorem Pat.wt_eq_one_of_match_zero : ∀ {j : ℕ} {p : Pat j}, p.Match 0 →
    ∀ x : ℕ → ℝ≥0∞, p.wt x = 1
  | 0, p, h, x => by
    cases p
    · rfl
    · exact absurd (h rfl) Bool.false_ne_true
  | _ + 1, none, h, _ => absurd (show false = true from h) Bool.false_ne_true
  | _ + 1, some f, h, x => by
    rw [Pat.wt_some]
    exact prod_eq_one fun k _ => Pat.wt_eq_one_of_match_zero (p := f k) (h k) x

variable {ι : Type*} [Fintype ι] {j : ℕ} {x : ι → ℕ → ℝ≥0∞}

/-- The event `E` reads only the sources of `I`. -/
def LocalOn (I : Finset ι) (E : Set (ι → Noise j)) : Prop :=
  ∀ N N' : ι → Noise j, (∀ i ∈ I, N i = N' i) → N ∈ E → N' ∈ E

/-- An event that reads only the sources of `I` is dominated by the patterns on `I`. -/
theorem Test.dom_local {I : Finset ι} {E : Set (ι → Noise j)} {v : ℝ≥0∞} (h : Test x E v)
    (hE : LocalOn I E) : Dom (fun P : ι → Pat j => {N : ι → Noise j | ∀ i ∈ I, (P i).Match (N i)})
      (fun P => ∏ i ∈ I, (P i).wt (x i)) E v := by
  classical
  refine Dom.mono (Dom.comap' (B' := matchSet) (fun (N : ι → Noise j) i => if i ∈ I then N i else 0)
    (fun P => ?_) h) (fun N hN => hE N _ (fun i hi => by simp [hi]) hN) le_rfl
  by_cases h0 : ∀ i ∉ I, (P i).Match 0
  · refine (Dom.base P).mono (fun N hN i hi => ?_) (le_of_eq ?_)
    · have := hN i
      simpa only [hi, ite_true] using this
    · rw [famWt]
      exact prod_subset (subset_univ I) fun i _ hi =>
        Pat.wt_eq_one_of_match_zero (h0 i hi) _
  · refine Dom.empty.mono (fun N hN => h0 fun i hi => ?_) le_rfl
    have := hN i
    simpa only [hi, ite_false] using this

/-- **Events that read disjoint sets of sources** have the product of the weights. -/
theorem test_inter {κ : Type*} [Fintype κ] (I : κ → Finset ι)
    (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b)) {E : κ → Set (ι → Noise j)} {v : κ → ℝ≥0∞}
    (h : ∀ a, Test x (E a) (v a)) (hE : ∀ a, LocalOn (I a) (E a)) :
    Test x {N | ∀ a, N ∈ E a} (∏ a, v a) := by
  classical
  refine Dom.mono (Dom.trans (fun b => ?_) (Dom.iInter fun a => (h a).dom_local (hE a)))
    (fun N hN => Set.mem_iInter.mpr hN) le_rfl
  let P : ι → Pat j := fun i => if hi : ∃ a, i ∈ I a then b hi.choose i else Pat.triv j
  have hP : ∀ a, ∀ i ∈ I a, P i = b a i := fun a i hia => by
    have hi : ∃ a, i ∈ I a := ⟨a, hia⟩
    have ha : hi.choose = a := by
      by_contra hne
      exact disjoint_left.mp (hI _ _ hne) hi.choose_spec hia
    simp only [P, hi, dite_true, ha]
  refine Dom.mono (Dom.base (B := matchSet) (w := famWt x) P) (fun N hN i => ?_) (le_of_eq ?_)
  · by_cases hi : ∃ a, i ∈ I a
    · obtain ⟨a, ha⟩ := hi
      rw [hP a i ha]
      exact Set.mem_iInter.mp hN a i ha
    · simp only [P, hi, dite_false]
      exact Pat.match_triv _
  · have h2 : famWt x P = ∏ i ∈ univ.biUnion I, (P i).wt (x i) := by
      refine (prod_subset (subset_univ _) fun i _ hi => ?_).symm
      have hi' : ¬ ∃ a, i ∈ I a := by simpa using hi
      simp only [P, hi', dite_false, Pat.wt_triv]
    rw [h2, prod_biUnion fun a _ b _ hab => hI a b hab]
    exact prod_congr rfl fun a _ => prod_congr rfl fun i hi => by rw [hP a i hi]

/-- **An event of a block of level `j`** whose errors are the sum of the sources of `I`. -/
theorem test_of_sum (I : Finset ι) {y : ℕ → ℝ≥0∞} (hy : ∀ l ≤ j, ∑ i ∈ I, x i l ≤ y l)
    {E : Set (Noise j)} {v : ℝ≥0∞} (hE : Test1 y E v) : Test x {N | ∑ i ∈ I, N i ∈ E} v := by
  refine hE.comap (fun N => ∑ i ∈ I, N i) fun p => ?_
  have := test_sums (x := x) (fun _ : Unit => I) (fun a b hab => absurd rfl hab) fun _ => p
  exact this.mono (fun N hN _ => hN) (by simpa using Pat.wt_mono hy p)

/-- **An event of a block of level `j + 1`** whose subblock `k` has the sum of the errors of the
sources of `I k`. -/
theorem test_block_of_sums (I : Fin 4 → Finset ι) (hI : ∀ k l, k ≠ l → Disjoint (I k) (I l))
    {y : ℕ → ℝ≥0∞} (hy : ∀ k, ∀ l ≤ j, ∑ i ∈ I k, x i l ≤ y l) {E : Set (Noise (j + 1))}
    {v : ℝ≥0∞} (hE : Test1 y E v) : Test x {N | Noise.node 0 (fun k => ∑ i ∈ I k, N i) ∈ E} v := by
  refine hE.comap (fun N => Noise.node 0 fun k => ∑ i ∈ I k, N i) fun p => ?_
  cases p with
  | none => exact Dom.empty.mono (fun N hN => Bool.false_ne_true hN) le_rfl
  | some f =>
    exact Dom.mono (test_sums (x := x) I hI f) (fun N hN => hN)
      (prod_le_prod fun k _ => Pat.wt_mono (hy k) (f k))

/-- Patterns on sums of disjoint sets of sources. -/
theorem test_sums_le {κ : Type*} [Fintype κ] (I : κ → Finset ι)
    (hI : ∀ a b, a ≠ b → Disjoint (I a) (I b)) {y : ℕ → ℝ≥0∞}
    (hy : ∀ a, ∀ l ≤ j, ∑ i ∈ I a, x i l ≤ y l) (p : κ → Pat j) :
    Test x {N | ∀ a, (p a).Match (∑ i ∈ I a, N i)} (∏ a, (p a).wt y) :=
  Dom.mono (test_sums (x := x) I hI p) subset_rfl
    (prod_le_prod fun a _ => Pat.wt_mono (hy a) (p a))

theorem leafStr_add (a b : ℝ≥0∞) (l : ℕ) : leafStr (a + b) l = leafStr a l + leafStr b l := by
  rw [leafStr, leafStr, leafStr]
  split_ifs
  · rfl
  · exact (add_zero 0).symm

end FibonacciScheme
