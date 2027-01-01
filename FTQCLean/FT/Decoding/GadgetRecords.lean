/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Peierls.BlockPeierls
import FTQCLean.Stabilizer.Expander.QuantumTanner.LTC

/-!
# Decoding with private records at circuit gadgets

Condition the local choices of each gadget on its own private record. For instance,
these choices can be whole histories of a verified cat consistent with its flags.
Only the shared detector bits must then be matched by the decoder. Minimize the
*number of physical fault locations* across these choices.

The local hypothesis compares two histories of the same gadget. It requires a
representative data difference costing at most their union of faulty locations,
after collapsing the detector differences to a final syndrome. Neither a linear
fault alphabet nor individual correction of the gadgets is required. The count of
choices per gadget does not enter the threshold.

The proof builds on the connected-component argument of Gottesman,
arXiv:1310.2984v3, Theorem 3. The physical cost and graph vertices here differ.
-/

open Matrix Finset BlockPeierls

/-- An additive detector and logical readout model with arbitrary local choices.
`I` indexes gadgets, `Ω` their physical locations, and `D` detector bits.
The parameters of the distance problem index final checks, observables and data. -/
structure GadgetRecords {I K O Q : Type} [Fintype K] [Fintype O] [Fintype Q]
    (P : DistProblem K O Q) (A : I → Type) (D Ω : Type) [DecidableEq Ω] where
  /-- The locations of each gadget. -/
  bank : I → Finset Ω
  /-- A physical location is charged to only one gadget. -/
  separate : ∀ i j, i ≠ j → Disjoint (bank i) (bank j)
  /-- The actual locations used by a history. -/
  faults : ∀ i, A i → Finset Ω
  inside : ∀ i a, faults i a ⊆ bank i
  /-- Syndrome change detectors, including measurement errors. -/
  detect : ∀ i, A i → D → F2
  /-- Logical effect. -/
  logical : ∀ i, A i → O → F2
  /-- Sum out time to recover the final data syndrome. -/
  collapse : (D → F2) →ₗ[F2] (K → F2)
  /-- Two clean histories compatible with the same local record have the
  same detector contribution. Their logical contributions agree by `reduce`. -/
  clean : ∀ i a b, faults i a = ∅ → faults i b = ∅ → detect i a = detect i b
  /-- A local difference can be represented on the data at unit cost. -/
  reduce : ∀ i a b, ∃ e : Q → F2, hammingNorm e ≤ #(faults i a ∪ faults i b) ∧
    P.H *ᵥ e = collapse (detect i a + detect i b) ∧ P.L *ᵥ e = logical i a + logical i b

namespace GadgetRecords

variable {I K O Q D Ω : Type} [Fintype K] [Fintype O] [Fintype Q] [DecidableEq Ω]
  {P : DistProblem K O Q} {A : I → Type} (R : GadgetRecords P A D Ω)

/-- A record matrix describes a *possible* influence. Its entries need not give
the actual detector changes, which may depend nonlinearly on a local history. -/
def Local (M : Matrix D I F2) : Prop :=
  ∀ i a b d, M d i = 0 → R.detect i a d = R.detect i b d

/-- All faults claimed by a history lie in the actual physical fault set.
The inclusion allows inactive faults. -/
def Fits (x : ∀ i, A i) (F : Finset Ω) : Prop := ∀ i, R.faults i (x i) ⊆ F

variable [Fintype I]

/-- Shared detector word. -/
def record (x : ∀ i, A i) := ∑ i, R.detect i (x i)

/-- All logical bits, including when their number grows with code size. -/
def label (x : ∀ i, A i) := ∑ i, R.logical i (x i)

/-- Total cost counts locations, including multiple faults in one gadget. -/
def cost (x : ∀ i, A i) := ∑ i, #(R.faults i (x i))

/-- Optimality with the shared detector word fixed. -/
def Minimum (y : ∀ i, A i) : Prop :=
  ∀ z, R.record z = R.record y → R.cost y ≤ R.cost z

/-- Every attainable detector word has a minimum-cost explanation. This depends
only on the supplied record, not on any unknown true history. -/
theorem exists_minimum (z : D → F2) (hz : ∃ x, R.record x = z) :
    ∃ y, R.record y = z ∧ R.Minimum y := by
  classical
  have h : ∃ n : ℕ, ∃ x, R.record x = z ∧ R.cost x = n := by
    obtain ⟨x, hx⟩ := hz
    exact ⟨_, x, hx, rfl⟩
  obtain ⟨y, hy, hcost⟩ := Nat.find_spec h
  refine ⟨y, hy, fun w hw => ?_⟩
  rw [hcost]
  exact Nat.find_min' h ⟨w, hw.trans hy, rfl⟩

/-- A decoder defined on all attainable words, with an arbitrary fixed tie break. -/
noncomputable def decode (z : D → F2) (hz : ∃ x, R.record x = z) : ∀ i, A i :=
  Classical.choose (R.exists_minimum z hz)

theorem decode_spec (z : D → F2) (hz : ∃ x, R.record x = z) :
    R.record (R.decode z hz) = z ∧ R.Minimum (R.decode z hz) :=
  Classical.choose_spec (R.exists_minimum z hz)

omit [Fintype I] in
/-- **Distance transfer on any subset.** If its total detector differences
vanish but some logical difference survives, its physical cost is at least the
original data distance. -/
theorem distance_on {d : ℕ} (hd : P.DistGE d) (x y : ∀ i, A i) (S : Finset I)
    (he : ∑ i ∈ S, (R.detect i (x i) + R.detect i (y i)) = 0)
    (hl : ∑ i ∈ S, (R.logical i (x i) + R.logical i (y i)) ≠ 0) :
    d ≤ ∑ i ∈ S, #(R.faults i (x i) ∪ R.faults i (y i)) := by
  choose e hw hH hL using fun i => R.reduce i (x i) (y i)
  have h : P.IsLogical (∑ i ∈ S, e i) := by
    constructor
    · rw [Matrix.mulVec_sum]
      simp_rw [hH, ← map_sum, he, map_zero]
    · rw [Matrix.mulVec_sum]
      simpa only [hL] using hl
  exact (hd _ h).trans ((hammingNorm_sum_le S e).trans
    (sum_le_sum fun i _ => hw i))

/-- Cost comparison on an isolated set, by splicing the actual histories back
into a minimum-cost explanation. -/
theorem minimum_on {y : ∀ i, A i} (hy : R.Minimum y) (x : ∀ i, A i) (S : Finset I)
    (he : ∑ i ∈ S, (R.detect i (x i) + R.detect i (y i)) = 0) :
    ∑ i ∈ S, #(R.faults i (y i)) ≤ ∑ i ∈ S, #(R.faults i (x i)) := by
  classical
  let z (i : I) := if i ∈ S then x i else y i
  have hS : ∀ i ∈ S, z i = x i := fun i hi => ite_eq_left hi
  have hSc : ∀ i ∈ Sᶜ, z i = y i := fun i hi => ite_eq_right (mem_compl.mp hi)
  rw [sum_add_distrib, F2.vec_add_eq_zero_iff] at he
  have hz : R.record z = R.record y := by
    unfold record
    rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (fun i => R.detect i (y i)),
      sum_congr rfl (fun i hi => congrArg (R.detect i) (hS i hi)), he,
      sum_congr rfl (fun i hi => congrArg (R.detect i) (hSc i hi))]
  have hs := hy z hz
  unfold cost at hs
  rw [← sum_add_sum_compl S, ← sum_add_sum_compl S (fun i => #(R.faults i (z i))),
    sum_congr rfl (fun i hi => congrArg (fun a => #(R.faults i a)) (hS i hi)),
    sum_congr rfl (fun i hi => congrArg (fun a => #(R.faults i a)) (hSc i hi))] at hs
  exact Nat.le_of_add_le_add_right hs

omit [Fintype I] in
theorem local_cost_le {x : ∀ i, A i} {F : Finset Ω} (hx : R.Fits x F) (S : Finset I) :
    ∑ i ∈ S, #(R.faults i (x i)) ≤ #(S.biUnion R.bank ∩ F) := by
  have hdis : (S : Set I).PairwiseDisjoint (fun i => R.faults i (x i)) := by
    intro i _ j _ hij
    exact (R.separate i j hij).mono (R.inside _ _) (R.inside _ _)
  rw [← card_biUnion hdis]
  refine card_le_card fun w hw => ?_
  obtain ⟨i, hi, hw⟩ := mem_biUnion.mp hw
  exact mem_inter.mpr ⟨mem_biUnion.mpr ⟨i, hi, R.inside i _ hw⟩, hx i hw⟩

/-- A minimum explanation corrects every pattern of fewer than half the data
distance in physical faults. -/
theorem correct {d : ℕ} (hd : P.DistGE d) {x y : ∀ i, A i} (hy : R.Minimum y)
    (he : R.record x = R.record y) {F : Finset Ω} (hx : R.Fits x F)
    (hf : 2 * #F < d) : R.label x = R.label y := by
  by_contra hl
  have h : d ≤ ∑ i, #(R.faults i (x i) ∪ R.faults i (y i)) :=
    R.distance_on hd x y univ
      (by rw [sum_add_distrib, F2.vec_add_eq_zero_iff]; exact he)
      (by rw [sum_add_distrib, Ne, F2.vec_add_eq_zero_iff]; exact hl)
  have hu : d ≤ R.cost x + R.cost y := by
    unfold cost
    rw [← sum_add_distrib]
    exact h.trans (sum_le_sum fun i _ => card_union_le _ _)
  have hx' : R.cost x ≤ #F :=
    (R.local_cost_le hx univ).trans (card_le_card inter_subset_right)
  have := hy x he
  omega

/-- A logical failure for a fixed physical fault set, allowing arbitrary
choices compatible with the supplied private records and arbitrary optimal
tie breaking. -/
def Failure (F : Finset Ω) : Prop :=
  ∃ x y, R.Fits x F ∧ R.Minimum y ∧ R.record x = R.record y ∧ R.label x ≠ R.label y

variable [Fintype D]

/-- Gadgets are adjacent if they can affect a common detector. -/
abbrev links (M : Matrix D I F2) : SimpleGraph I :=
  (⟨M, 0⟩ : DistProblem D Empty I).adjGraph

theorem degree_links {M : Matrix D I F2} [DecidableRel (links M).Adj] {r c : ℕ}
    (hrow : ∀ j, hammingNorm (M.row j) ≤ r) (hcol : ∀ i, hammingNorm (M.col i) ≤ c)
    (i : I) : #((links M).neighborFinset i) ≤ (r - 1) * c :=
  (⟨M, 0⟩ : DistProblem D Empty I).degree_adjGraph_le hrow hcol i

omit [Fintype I] [Fintype D] in
theorem logical_clean (i : I) (a b : A i)
    (h : R.faults i a = ∅) (h' : R.faults i b = ∅) : R.logical i a + R.logical i b = 0 := by
  obtain ⟨e, hw, -, he⟩ := R.reduce i a b
  have he0 : e = 0 := hammingNorm_eq_zero.mp (by simpa [h, h'] using hw)
  exact he.symm.trans (by rw [he0, mulVec_zero])

/-- A detector cannot see a difference on both sides of a cut with a
clean external boundary. This works for any superset of the active sites. -/
theorem detector_sum_zero {M : Matrix D I F2} (hm : R.Local M)
    {x y : ∀ i, A i} (he : R.record x = R.record y) (C : Finset I)
    (hclosed : ∀ i ∈ C, ∀ j ∉ C, (links M).Adj i j →
      R.faults j (x j) = ∅ ∧ R.faults j (y j) = ∅) :
    ∑ i ∈ C, (R.detect i (x i) + R.detect i (y i)) = 0 := by
  classical
  let a (i : I) := R.detect i (x i) + R.detect i (y i)
  have ha : ∑ i, a i = 0 := by
    unfold a
    rw [sum_add_distrib, F2.vec_add_eq_zero_iff]
    exact he
  change ∑ i ∈ C, a i = 0
  funext j
  rw [Finset.sum_apply, Pi.zero_apply]
  by_cases hhit : ∃ i ∈ C, a i j ≠ 0
  · obtain ⟨i, hi, hij⟩ := hhit
    have hm' (k : I) (h : a k j ≠ 0) : M j k ≠ 0 := by
      intro h0
      apply h
      simp only [a, Pi.add_apply, hm k _ (y k) j h0, F2.add_self]
    have hopen (k : I) (_ : k ∈ univ) (hk : k ∉ C) : a k j = 0 := by
      by_contra hkj
      have hh := hclosed i hi k hk ⟨fun h => hk (h ▸ hi), j, hm' i hij, hm' k hkj⟩
      exact hkj (by simp only [a, Pi.add_apply, R.clean k _ _ hh.1 hh.2, F2.add_self])
    rw [sum_subset (subset_univ C) hopen, ← Finset.sum_apply, ha, Pi.zero_apply]
  · exact sum_eq_zero fun i hi => not_not.mp fun h => hhit ⟨i, hi, h⟩

/-- **A failure witnesses a connected concentration of physical faults.**
No probability law on the private or shared records is used. -/
theorem witness {M : Matrix D I F2} (hm : R.Local M)
    {d : ℕ} (hd : P.DistGE d) {F : Finset Ω} (hfail : R.Failure F) :
    Witness (links M) R.bank d F := by
  classical
  obtain ⟨x, y, hx, hy, he, hl⟩ := hfail
  let U (i : I) := R.faults i (x i) ∪ R.faults i (y i)
  let S := univ.filter fun i => 0 < #(U i)
  let b (i : I) := R.logical i (x i) + R.logical i (y i)
  have hout (i : I) (hi : i ∉ S) : R.faults i (x i) = ∅ ∧ R.faults i (y i) = ∅ := by
    have hu : U i = ∅ := card_eq_zero.mp (by simpa [S] using hi)
    exact ⟨subset_empty.mp (hu ▸ subset_union_left : R.faults i (x i) ⊆ ∅),
      subset_empty.mp (hu ▸ subset_union_right : R.faults i (y i) ⊆ ∅)⟩
  have hb : ∑ i ∈ S, b i ≠ 0 := by
    rw [sum_subset (subset_univ S) (fun i _ hi =>
      R.logical_clean i _ _ (hout i hi).1 (hout i hi).2)]
    rw [sum_add_distrib, Ne, F2.vec_add_eq_zero_iff]
    exact hl
  obtain ⟨C, hCS, hC, hiso, hbC⟩ :=
    (links M).exists_isolated_connected_sum_ne_zero S b hb
  have haC := R.detector_sum_zero hm he C (fun i hi j hj hadj =>
    hout j fun hs => hiso i hi j (mem_sdiff.mpr ⟨hs,hj⟩) hadj)
  have hc : 1 ≤ #C := by
    apply card_pos.mpr
    by_contra h
    rw [not_nonempty_iff_eq_empty.mp h, sum_empty] at hbC
    exact hbC rfl
  refine ⟨C, hc, hC, ?_⟩
  have hsize : #C ≤ ∑ i ∈ C, #(U i) := by
    simpa using (sum_le_sum (s := C) (f := fun _ => 1) (g := fun i => #(U i))
      (fun i hi => (mem_filter.mp (hCS hi)).2))
  have hdist : d ≤ ∑ i ∈ C, #(U i) := R.distance_on hd x y C haC hbC
  refine (max_le hdist hsize).trans ?_
  have hu := sum_le_sum (s := C) fun i _ =>
    card_union_le (R.faults i (x i)) (R.faults i (y i))
  rw [sum_add_distrib] at hu
  exact hu.trans (by
    have := R.minimum_on hy x C haC
    have := R.local_cost_le hx C
    omega)

/-- **One probability bound uniform over private records.** The records and
fault operators may be adversarial functions of the physical fault set.
The matrix and location banks are fixed before those choices. -/
theorem prob_failure_le [Fintype Ω] {Z : Type} {Acts : Z → I → Type}
    (models : ∀ z, GadgetRecords P (Acts z) D Ω)
    {B : I → Finset Ω} (hb : ∀ z, (models z).bank = B)
    {M : Matrix D I F2} (hm : ∀ z, (models z).Local M)
    {k r c Δ d : ℕ} (hk : ∀ i, #(B i) ≤ k)
    (hrow : ∀ j, hammingNorm (M.row j) ≤ r) (hcol : ∀ i, hammingNorm (M.col i) ≤ c)
    (hΔ : (r - 1) * c ≤ Δ) (hΔ1 : 1 ≤ Δ)
    (hd : P.DistGE d) (hd1 : 1 ≤ d) {w : Finset Ω → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp : 0 ≤ p)
    (hr : (Real.exp 1 * (Δ : ℝ)) ^ 2 * (2 * Real.exp 1 * k * p) < 1)
    [DecidablePred (fun F => ∃ z, (models z).Failure F)] :
    (∑ F with ∃ z, (models z).Failure F, w F) ≤
      bound (Fintype.card I) (Real.exp 1 * Δ) (2 * Real.exp 1 * k * p) d := by
  classical
  refine (hw.sum_le_sum_of_exists_subset _ (bad (links M) B d) ?_).trans
    (enumerator_le (links M) hk (fun i => (degree_links hrow hcol i).trans hΔ)
      hΔ1 hd1 hp hr)
  rintro F ⟨z, hz⟩
  have h := (models z).witness (hm z) hd hz
  rw [hb z, witness_iff] at h
  exact (BadFamily.not_avoiding_iff ..).mp h

end GadgetRecords
