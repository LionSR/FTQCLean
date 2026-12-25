/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.ExRec

/-!
# The malignant pairs of the postselected `[[4, 2, 2]]` `CNOT` exRec

The counts of malignant pairs of locations of the `CNOT` exRec of
`FTQCLean.FT.Threshold.PostSelC4.ExRec`, by kernel computation on the signatures of the faults.

| exRec | locations | correctness | correctness or weak correctness |
|-------|-----------|-------------|---------------------------------|
| full (AGP-PS Fig. 21) | 116 | 758 | 1395 |
| contracted (AGP-PS Fig. 23) | 52 | 356 | 592 |

No single location is malignant. AGP-PS §12.1.3 reports `722`, `1306`, `336` and `550` for the same
four counts; the counts of this file are larger. The difference is recorded in
`docs/paper-gaps/postselection_c4_counts.tex`; the threshold estimate of
`FTQCLean.FT.Threshold.PostSelC4.Recursion` uses the counts proved here.

## Main statements

* `PostSelC4.card_malignant_correctness`, `PostSelC4.card_malignant_all`: the full exRec.
* `PostSelC4.card_malignant_correctness_contracted`, `PostSelC4.card_malignant_all_contracted`:
  the contracted exRec.
* `PostSelC4.malCount_false_correctness`, `PostSelC4.malCount_false_allNotions`,
  `PostSelC4.malCount_true_correctness`, `PostSelC4.malCount_true_allNotions`: the same counts as
  values of `PostSelC4.malCount`.
* `PostSelC4.not_isMalignant_singleton`: no single location is malignant.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0703264, §12.1.3; Gottesman
L8920–8921, L13863.
-/

namespace PostSelC4

open FrameCircuit MaskCount
open AGP (Pic)

/-- The notions of correctness and of weak correctness. -/
def allNotions : List Notion :=
  correctness ++ weakCorrectness

/-! ### The signatures of single faults and the masks of the locations -/

/-- The signatures of the fault components of the exRecs in the `X` picture, each once. -/
def sigsX : List ℕ :=
  [0, 1, 3, 4, 12, 16, 32, 80, 208, 288, 292, 300, 368, 369, 371, 800, 1008, 1665, 1667, 2032,
    2564, 2572, 2848]

/-- The signatures of the fault components of the exRecs in the `Z` picture, each once. -/
def sigsZ : List ℕ :=
  [0, 1, 2, 4, 12, 16, 48, 68, 69, 204, 205, 324, 460, 528, 596, 598, 1584, 1788, 1790, 2576,
    2900, 3632, 4092, 4353, 4420, 4556, 10498, 11092, 12284]

/-- The list of signatures of the picture `p`. -/
def sigsOf : Pic → List ℕ
  | .X => sigsX
  | .Z => sigsZ

/-- The rows of the picture `p`: bit `j` of entry `i` is the test of the notions `ns` on the sum
of the signatures `i` and `j`. -/
def rowsOf (ns : List Notion) (p : Pic) : List ℕ :=
  (sigsOf p).map fun x => rowOf (dec ns p) x (sigsOf p)

/-- The pair masks of a location with the spans `x`: the union of the rows of its signatures, and
the mask of their indices, with the `Z` picture above the bit `32`. -/
def masks (ns : List Notion) (x : List ℕ × List ℕ) : ℕ × ℕ :=
  (rowsOr (rowsOf ns .X) sigsX x.1 ||| rowsOr (rowsOf ns .Z) sigsZ x.2 <<< 32,
    bitsOf sigsX x.1 ||| bitsOf sigsZ x.2 <<< 32)

/-- The test of a pair of locations on their masks. -/
def maskTest (x y : ℕ × ℕ) : Bool :=
  x.1 &&& y.2 != 0

theorem rowsOr_rowsOf_lt (ns : List Notion) (p : Pic) (vs : List ℕ) :
    rowsOr (rowsOf ns p) (sigsOf p) vs < 2 ^ 32 := by
  refine rowsOr_lt fun r hr => ?_
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hr
  exact lt_of_lt_of_le (rowOf_lt _ _ _) (Nat.pow_le_pow_right (by decide) (by cases p <;> decide))

theorem bitsOf_sigsOf_lt {p : Pic} {vs : List ℕ} (h : ∀ v ∈ vs, v ∈ sigsOf p) :
    bitsOf (sigsOf p) vs < 2 ^ 32 :=
  lt_of_lt_of_le (bitsOf_lt h) (Nat.pow_le_pow_right (by decide) (by cases p <;> decide))

/-- **The mask test is the test of the spans**, for spans in the signature lists. -/
theorem maskTest_masks {ns : List Notion} {x y : List ℕ × List ℕ} (hx1 : ∀ v ∈ x.1, v ∈ sigsX)
    (hx2 : ∀ v ∈ x.2, v ∈ sigsZ) (hy1 : ∀ v ∈ y.1, v ∈ sigsX) (hy2 : ∀ v ∈ y.2, v ∈ sigsZ) :
    maskTest (masks ns x) (masks ns y) = pairTest ns x y := by
  have ha : rowsOr (rowsOf ns .X) sigsX x.1 < 2 ^ 32 := rowsOr_rowsOf_lt ns .X x.1
  have hc : bitsOf sigsX y.1 < 2 ^ 32 := bitsOf_sigsOf_lt (p := .X) hy1
  rw [Bool.eq_iff_iff]
  simp only [maskTest, masks, bne_iff_ne]
  rw [and_or_shiftLeft_ne_zero_iff ha hc,
    and_rowsOr_bitsOf_ne_zero_iff (K := sigsX) (R := rowsOf ns .X) (dec ns .X) rfl hx1 hy1,
    and_rowsOr_bitsOf_ne_zero_iff (K := sigsZ) (R := rowsOf ns .Z) (dec ns .Z) rfl hx2 hy2]
  simp [pairTest, List.any_eq_true]

/-- Counting pairs along a map. -/
theorem pairCount_map_congr {α β : Type*} (f : α → β) (g : β → β → Bool) (g' : α → α → Bool) :
    ∀ xs : List α, (∀ x ∈ xs, ∀ y ∈ xs, g (f x) (f y) = g' x y) →
      pairCount g (xs.map f) = pairCount g' xs
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, pairCount]
    rw [List.countP_map, pairCount_map_congr f g g' xs
      fun a ha b hb => h a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)]
    congr 1
    refine List.countP_congr fun y hy => ?_
    simp [h x List.mem_cons_self y (List.mem_cons_of_mem _ hy)]

/-! ### The certificates -/

theorem wf_steps (con : Bool) (p : Pic) : WF 56 (steps con p) := by
  cases con <;> cases p <;> decide +kernel

theorem labels_steps (con : Bool) (p : Pic) :
    labels (steps con p) = List.range (4 * edLen con + 4) := by
  cases con <;> cases p <;> decide +kernel

theorem map_fst_sigSweep_steps (con : Bool) (p : Pic) :
    (sigSweep con p).2.map Prod.fst = List.range (sigSweep con p).2.length :=
  map_fst_sigSweep (labels_steps con p)

theorem inOK_false_X : allNotions.all (fun n => inOK false n .X) = true := by
  decide +kernel

theorem inOK_false_Z : allNotions.all (fun n => inOK false n .Z) = true := by
  decide +kernel

theorem inOK_true_X : allNotions.all (fun n => inOK true n .X) = true := by
  decide +kernel

theorem inOK_true_Z : allNotions.all (fun n => inOK true n .Z) = true := by
  decide +kernel

theorem inOK_allNotions (con : Bool) : ∀ n ∈ allNotions, ∀ p, inOK con n p = true := by
  intro n hn p
  have h : allNotions.all (fun n => inOK con n p) = true := by
    cases con <;> cases p
    · exact inOK_false_X
    · exact inOK_false_Z
    · exact inOK_true_X
    · exact inOK_true_Z
  exact List.all_eq_true.mp h n hn

theorem correctness_subset : ∀ n ∈ correctness, n ∈ allNotions :=
  fun _ hn => List.mem_append_left _ hn

theorem inOK_correctness (con : Bool) : ∀ n ∈ correctness, ∀ p, inOK con n p = true :=
  fun n hn => inOK_allNotions con n (correctness_subset n hn)

theorem members_false :
    (locTab false).all (fun x => x.1.all sigsX.contains && x.2.all sigsZ.contains) = true := by
  decide +kernel

theorem members_true :
    (locTab true).all (fun x => x.1.all sigsX.contains && x.2.all sigsZ.contains) = true := by
  decide +kernel

theorem members (con : Bool) {x : List ℕ × List ℕ} (hx : x ∈ locTab con) :
    (∀ v ∈ x.1, v ∈ sigsX) ∧ ∀ v ∈ x.2, v ∈ sigsZ := by
  have h : (locTab con).all (fun x => x.1.all sigsX.contains && x.2.all sigsZ.contains) = true := by
    cases con
    · exact members_false
    · exact members_true
  have h' := List.all_eq_true.mp h x hx
  simp only [Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem] at h'
  exact h'

theorem pairCount_masks (con : Bool) (ns : List Notion) :
    pairCount maskTest ((locTab con).map (masks ns)) = pairCount (pairTest ns) (locTab con) :=
  pairCount_map_congr _ _ _ _ fun _ hx _ hy =>
    maskTest_masks (members con hx).1 (members con hx).2 (members con hy).1 (members con hy).2

theorem maskCount_correctness_false :
    pairCount maskTest ((locTab false).map (masks correctness)) = 758 := by
  decide +kernel

theorem maskCount_all_false :
    pairCount maskTest ((locTab false).map (masks allNotions)) = 1395 := by
  decide +kernel

theorem maskCount_correctness_true :
    pairCount maskTest ((locTab true).map (masks correctness)) = 356 := by
  decide +kernel

theorem maskCount_all_true :
    pairCount maskTest ((locTab true).map (masks allNotions)) = 592 := by
  decide +kernel

theorem maskSelf_false : ((locTab false).map (masks allNotions)).all (fun x => !maskTest x x) =
    true := by
  decide +kernel

theorem maskSelf_true : ((locTab true).map (masks allNotions)).all (fun x => !maskTest x x) =
    true := by
  decide +kernel

theorem self_of_maskSelf {con : Bool}
    (h : ((locTab con).map (masks allNotions)).all (fun x => !maskTest x x) = true) :
    (locTab con).all (fun x => !pairTest allNotions x x) = true := by
  rw [List.all_map] at h
  refine List.all_eq_true.mpr fun x hx => ?_
  have h' := List.all_eq_true.mp h x hx
  simp only [Function.comp_apply] at h'
  rwa [maskTest_masks (members con hx).1 (members con hx).2 (members con hx).1
    (members con hx).2] at h'

open scoped Classical in
/-- **The malignant pairs of the `CNOT` exRec for correctness** (AGP-PS §12.1.3): `758` of the
`116 · 115 / 2` pairs of locations. -/
theorem card_malignant_correctness :
    ((Finset.range 116 ×ˢ Finset.range 116).filter
      fun q => q.1 < q.2 ∧ IsMalignant false correctness {q.1, q.2}).card = 758 := by
  have h := card_eq_pairCount (wf_steps false) (map_fst_sigSweep_steps false)
    (inOK_correctness false)
  exact h.trans ((pairCount_masks false _).symm.trans maskCount_correctness_false)

open scoped Classical in
/-- **The malignant pairs of the `CNOT` exRec for correctness or weak correctness**
(AGP-PS §12.1.3): `1395`. -/
theorem card_malignant_all :
    ((Finset.range 116 ×ˢ Finset.range 116).filter
      fun q => q.1 < q.2 ∧ IsMalignant false allNotions {q.1, q.2}).card = 1395 := by
  have h := card_eq_pairCount (wf_steps false) (map_fst_sigSweep_steps false)
    (inOK_allNotions false)
  exact h.trans ((pairCount_masks false _).symm.trans maskCount_all_false)

open scoped Classical in
/-- **The malignant pairs of the contracted `CNOT` exRec for correctness** (AGP-PS §12.1.3): `356`
of the `52 · 51 / 2` pairs of locations. -/
theorem card_malignant_correctness_contracted :
    ((Finset.range 52 ×ˢ Finset.range 52).filter
      fun q => q.1 < q.2 ∧ IsMalignant true correctness {q.1, q.2}).card = 356 := by
  have h := card_eq_pairCount (wf_steps true) (map_fst_sigSweep_steps true)
    (inOK_correctness true)
  exact h.trans ((pairCount_masks true _).symm.trans maskCount_correctness_true)

open scoped Classical in
/-- **The malignant pairs of the contracted `CNOT` exRec for correctness or weak correctness**
(AGP-PS §12.1.3): `592`. -/
theorem card_malignant_all_contracted :
    ((Finset.range 52 ×ˢ Finset.range 52).filter
      fun q => q.1 < q.2 ∧ IsMalignant true allNotions {q.1, q.2}).card = 592 := by
  have h := card_eq_pairCount (wf_steps true) (map_fst_sigSweep_steps true)
    (inOK_allNotions true)
  exact h.trans ((pairCount_masks true _).symm.trans maskCount_all_true)

theorem malCount_false_correctness : malCount false correctness = 758 :=
  card_malignant_correctness

theorem malCount_false_allNotions : malCount false allNotions = 1395 :=
  card_malignant_all

theorem malCount_true_correctness : malCount true correctness = 356 :=
  card_malignant_correctness_contracted

theorem malCount_true_allNotions : malCount true allNotions = 592 :=
  card_malignant_all_contracted

/-- **No single location of the exRec is malignant**, for any notion of correctness or weak
correctness: the exRecs are fault-tolerant against one fault. -/
theorem not_isMalignant_singleton (con : Bool) {a : ℕ} (ha : a < 4 * edLen con + 4) :
    ¬ IsMalignant con allNotions {a} :=
  not_isMalignant_singleton_of (wf_steps con) (map_fst_sigSweep_steps con) (inOK_allNotions con)
    (by cases con
        · exact self_of_maskSelf maskSelf_false
        · exact self_of_maskSelf maskSelf_true) ha

end PostSelC4
