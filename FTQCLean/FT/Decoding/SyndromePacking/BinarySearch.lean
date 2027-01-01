/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.Toric.DKLP
import FTQCLean.FT.Decoding.DecoderFailure
import FTQCLean.FT.Decoding.SyndromePacking.CircuitPacking
import Mathlib.Combinatorics.Colex
import Mathlib.Order.Prod.Lex.Basic

/-!
# Binary minimum-weight decoding by local comparisons

This is a binary variant of the comparison in Zhao, Yuan and Liu,
arXiv:2612.37329, Appendix A.2 and Lemma B.2. The search always compares
complements on the set visited so far. It branches on one odd row of
that set. It tests weight only at leaves, so there is no small-component
case and no need to rule out dense sets outside its own search tree.

A comparison uses two recursive bits per fresh site of a row. For one
choice of complement, collect the sites forced to be one and those
allowed to be one. Checking compatibility with the measured parity takes
just a subset check, an equality check and one parity evaluation. Checks
and their order are fixed before reading the syndrome.
-/

open Finset Matrix
open scoped symmDiff

namespace SyndromePacking

namespace BinarySearch

variable {V X Z : Type*} [Fintype V] [LinearOrder V] [Fintype X] [LinearOrder X]
  [Fintype Z] {H : Matrix X V F2} {σ : X → F2} {C U A B : Finset V} {x : X} {i : V}
  {a t : ℕ}

/-- Weight with colexicographic tie-breaking. -/
def priority (A : Finset V) := toLex (#A, toColex A)

omit [Fintype V] [LinearOrder V] in
theorem priority_inj (h : priority A = priority B) : A = B :=
  toColex.injective (congrArg Prod.snd (toLex.injective h))

omit [Fintype V] in
theorem priority_card (h : priority A ≤ priority B) : #A ≤ #B := by
  rcases Prod.Lex.toLex_le_toLex.mp h with h | h
  · exact h.le
  · exact h.1.le

omit [Fintype V] in
theorem priority_sdiff : priority (A \ B) ≤ priority (B \ A) ↔ priority A ≤ priority B := by
  simp only [priority, Prod.Lex.toLex_le_toLex, Finset.Colex.toColex_sdiff_le_toColex_sdiff']
  have h₁ := card_sdiff_add_card_inter A B
  have h₂ := card_sdiff_add_card_inter B A
  rw [inter_comm] at h₂
  have hlt : #(A \ B) < #(B \ A) ↔ #A < #B := by omega
  have heq : #(A \ B) = #(B \ A) ↔ #A = #B := by omega
  rw [hlt, heq]

omit [Fintype V] in
theorem priority_toggle :
    priority (U ∩ C) ≤ priority (U \ C) ↔ priority C ≤ priority (C ∆ U) := by
  rw [← priority_sdiff (A := C)]
  have h₁ : C \ (C ∆ U) = U ∩ C := by
    ext i; simp only [mem_inter, mem_sdiff, mem_symmDiff]; tauto
  have h₂ : (C ∆ U) \ C = U \ C := by
    ext i; simp only [mem_sdiff, mem_symmDiff]; tauto
  rw [h₁, h₂]

omit [Fintype V] in
theorem sparse_preferred (hs : 2 * #(U ∩ C) < #U) :
    priority (U ∩ C) < priority (U \ C) := by
  refine Prod.Lex.toLex_lt_toLex.mpr (Or.inl ?_)
  change #(U ∩ C) < #(U \ C)
  have := card_sdiff_add_card_inter U C
  omega

/-- Mathematical specification of the chosen representative. -/
def Best (H : Matrix X V F2) (σ : X → F2) (C : Finset V) : Prop :=
  fiber H σ C ∧ ∀ D, fiber H σ D → priority C ≤ priority D

omit [Fintype X] [LinearOrder X] in
theorem Best.preferred (h : Best H σ C) (hu : U.Nonempty) (hU : fiber H 0 U) :
    priority (U ∩ C) < priority (U \ C) := by
  apply lt_of_le_of_ne
  · refine priority_toggle.mpr (h.2 _ ?_)
    rw [fiber, F2.indicator_symmDiff, mulVec_add, show _ = _ from hU, add_zero]
    exact h.1
  · intro he
    have hk := priority_inj he
    obtain ⟨i, hi⟩ := hu
    have hh := Finset.ext_iff.mp hk i
    simp [hi] at hh

omit [Fintype X] [LinearOrder X] in
theorem exists_best [Finite X] (H : Matrix X V F2) (e : V → F2) :
    ∃ C, Best H (H *ᵥ e) C := by
  let := Fintype.ofFinite X
  obtain ⟨C, hC, hm⟩ := exists_min_image (univ.filter (fiber H (H *ᵥ e))) priority
    ⟨F2.support e, mem_filter.mpr ⟨mem_univ _, by rw [fiber, F2.indicator_support]⟩⟩
  exact ⟨C, (mem_filter.mp hC).2, fun D hD => hm _ (mem_filter.mpr ⟨mem_univ _, hD⟩)⟩

/-- The pivot is independent of the syndrome and of the assignments.
It can be selected from the incident checks of the visited set. -/
def pivot (H : Matrix X V F2) (U : Finset V) : Option X :=
  let D := F2.support (H *ᵥ F2.indicator U)
  if h : D.Nonempty then some (D.min' h) else none

/-- Locations that can still contribute to the parity difference. -/
def fresh (H : Matrix X V F2) (U : Finset V) (x : X) := F2.support (H.row x) \ U

theorem pivot_none : pivot H U = none ↔ fiber H 0 U := by
  simp only [pivot]
  split
  next h =>
    refine iff_of_false (by simp) fun hz => ?_
    have he : H *ᵥ F2.indicator U = 0 := hz
    obtain ⟨x, hx⟩ := h
    simp [he] at hx
  next h =>
    refine iff_of_true rfl ?_
    funext x
    by_contra hn
    exact h ⟨x, F2.mem_support.mpr hn⟩

theorem pivot_odd (hx : pivot H U = some x) : (H *ᵥ F2.indicator U) x ≠ 0 := by
  simp only [pivot] at hx
  split at hx
  next h =>
    have he := Option.some.inj hx
    subst x
    exact F2.mem_support.mp (min'_mem _ h)
  next => simp at hx

theorem pivot_hits (hx : pivot H U = some x) : ∃ i ∈ U, H x i ≠ 0 := by
  have h := pivot_odd hx
  rw [row_sum] at h
  exact exists_ne_zero_of_sum_ne_zero h

theorem fresh_card (hH : H.RowWeightLe (a + 1)) (hx : pivot H U = some x) :
    #(fresh H U x) ≤ a := by
  obtain ⟨i, hi, hi'⟩ := pivot_hits hx
  have hm : i ∈ F2.support (H.row x) := F2.mem_support.mpr hi'
  have hs : fresh H U x ⊂ F2.support (H.row x) :=
    ⟨sdiff_subset, fun h => (mem_sdiff.mp (h hm)).2 hi⟩
  exact Nat.le_of_lt_succ ((card_lt_card hs).trans_le ((F2.card_support _).le.trans (hH x)))

omit [Fintype X] [LinearOrder X] in
theorem split_row (H : Matrix X V F2) (U C : Finset V) (x : X) :
    (H *ᵥ F2.indicator (U ∩ C)) x +
      (H *ᵥ F2.indicator (fresh H U x ∩ C)) x = (H *ᵥ F2.indicator C) x := by
  rw [row_sum, row_sum, row_sum]
  have he : (∑ i ∈ fresh H U x ∩ C, H x i) = ∑ i ∈ C \ U, H x i := by
    apply sum_subset
    · intro i hi
      obtain ⟨hi, hc⟩ := mem_inter.mp hi
      exact mem_sdiff.mpr ⟨hc, (mem_sdiff.mp hi).2⟩
    intro i hi hn
    obtain ⟨hc, hu⟩ := mem_sdiff.mp hi
    by_contra hb
    exact hn (mem_inter.mpr ⟨mem_sdiff.mpr ⟨F2.mem_support.mpr hb, hu⟩, hc⟩)
  rw [he, inter_comm, add_comm, ← sum_union
    (disjoint_sdiff.symm.mono_right inter_subset_right), sdiff_union_inter]

/-- A row can be completed using a set between the forced ones `F` and
the allowed ones `G`. Any free site can toggle the remaining parity. -/
def compatible (H : Matrix X V F2) (σ : X → F2) (x : X) (A F G : Finset V) : Bool :=
  decide (F ⊆ G ∧ (F = G → (H *ᵥ F2.indicator A) x + (H *ᵥ F2.indicator F) x = σ x))

omit [Fintype X] [LinearOrder X] in
theorem compatible_left {F G : Finset V} (hc : (H *ᵥ F2.indicator C) x = σ x)
    (hf : F ⊆ fresh H U x ∩ C) (hg : fresh H U x ∩ C ⊆ G) :
    compatible H σ x (U ∩ C) F G = true := by
  rw [compatible, decide_eq_true_eq]
  refine ⟨hf.trans hg, fun he => ?_⟩
  have he' : F = fresh H U x ∩ C := Subset.antisymm hf (hg.trans_eq he.symm)
  rw [he', split_row, hc]

theorem compatible_right {F G : Finset V} (hx : pivot H U = some x)
    (hc : (H *ᵥ F2.indicator C) x = σ x)
    (hf : fresh H U x ∩ C ⊆ F) (hg : G ⊆ fresh H U x ∩ C) :
    compatible H σ x (U \ C) F G = false := by
  rw [compatible, decide_eq_false_iff_not]
  rintro ⟨hle, he⟩
  have hfg := Subset.antisymm hle (hg.trans hf)
  specialize he hfg
  have hF := Subset.antisymm (hle.trans hg) hf
  have hs := (split_row H U C x).trans hc
  rw [hF] at he
  have hd : U \ C = U \ (U ∩ C) := (sdiff_inter_self_left _ _).symm
  rw [hd, indicator_sdiff inter_subset_left, mulVec_add, Pi.add_apply, add_assoc, hs] at he
  exact pivot_odd hx (add_right_cancel (he.trans (zero_add _).symm))

/-- Compare a pair of complementary assignments `A,B` on `U` with
`t` more extensions available. `true` denotes the left assignment.
The inputs to `compatible` are computed once each. -/
def wins (H : Matrix X V F2) (σ : X → F2) : ℕ → Finset V → Finset V → Finset V → Bool
  | 0, _, A, B => decide (priority A ≤ priority B)
  | t + 1, U, A, B =>
    match pivot H U with
    | none => decide (priority A ≤ priority B)
    | some x =>
      let E := fresh H U x
      let F := E.filter fun i => wins H σ t (insert i U) A (insert i B) = false
      let G := E.filter fun i => wins H σ t (insert i U) (insert i A) B = true
      compatible H σ x A F G

/-- Exact local requirements on a reference assignment. Only the
queried row must agree at an internal node. -/
def Safe (H : Matrix X V F2) (σ : X → F2) (C : Finset V) : ℕ → Finset V → Prop
  | 0, U => priority (U ∩ C) < priority (U \ C)
  | t + 1, U =>
    match pivot H U with
    | none => priority (U ∩ C) < priority (U \ C)
    | some x => (H *ᵥ F2.indicator C) x = σ x ∧
      ∀ i ∈ fresh H U x, Safe H σ C t (insert i U)

omit [Fintype V] in
theorem leaf (h : priority (U ∩ C) < priority (U \ C)) :
    decide (priority (U ∩ C) ≤ priority (U \ C)) = true ∧
    decide (priority (U \ C) ≤ priority (U ∩ C)) = false :=
  ⟨decide_eq_true h.le, decide_eq_false (not_le.mpr h)⟩

/-- **Correctness of both orientations of the recursive comparison.**
Compare Zhao, Yuan and Liu, arXiv:2612.37329, Lemma B.2(ii). -/
theorem Safe.wins_both (h : Safe H σ C t U) :
    wins H σ t U (U ∩ C) (U \ C) = true ∧ wins H σ t U (U \ C) (U ∩ C) = false := by
  induction t generalizing U with
  | zero => exact leaf h
  | succ t ih =>
    cases hx : pivot H U with
    | none =>
      simp only [Safe, hx] at h
      simp only [wins, hx]
      exact leaf h
    | some x =>
      simp only [Safe, hx] at h
      simp only [wins, hx]
      have hc := fun i hi => ih (h.2 i hi)
      constructor
      · refine compatible_left h.1 ?_ ?_
        · intro i hi
          obtain ⟨hi, he⟩ := mem_filter.mp hi
          refine mem_inter.mpr ⟨hi, by_contra fun hn => ?_⟩
          have hw := (hc i hi).1
          rw [insert_inter_of_notMem hn, insert_sdiff_of_notMem _ hn, he] at hw
          contradiction
        · intro i hi
          obtain ⟨hi, he⟩ := mem_inter.mp hi
          have hw := (hc i hi).1
          rw [insert_inter_of_mem he, insert_sdiff_of_mem _ he] at hw
          exact mem_filter.mpr ⟨hi, hw⟩
      · refine compatible_right hx h.1 ?_ ?_
        · intro i hi
          obtain ⟨hi, he⟩ := mem_inter.mp hi
          have hw := (hc i hi).2
          rw [insert_inter_of_mem he, insert_sdiff_of_mem _ he] at hw
          exact mem_filter.mpr ⟨hi, hw⟩
        · intro i hi
          obtain ⟨hi, he⟩ := mem_filter.mp hi
          refine mem_inter.mpr ⟨hi, by_contra fun hn => ?_⟩
          have hw := (hc i hi).2
          rw [insert_inter_of_notMem hn, insert_sdiff_of_notMem _ hn, he] at hw
          contradiction

/-- One queried bit. At depth `t` all compared sets have size at most `t+1`. -/
def candidate (H : Matrix X V F2) (t : ℕ) (σ : X → F2) (i : V) : F2 :=
  if wins H σ t {i} ∅ {i} then 0 else 1

theorem Safe.candidate_eq (h : Safe H σ C t {i}) : candidate H t σ i = F2.indicator C i := by
  unfold candidate
  obtain ⟨hl, hr⟩ := h.wins_both
  by_cases hi : i ∈ C
  · simp only [singleton_inter_of_mem hi, show ({i} : Finset V) \ C = ∅ from
      sdiff_eq_empty_iff_subset.mpr (singleton_subset_iff.mpr hi)] at hr
    simp [hi, hr]
  · simp only [singleton_inter_of_notMem hi, show ({i} : Finset V) \ C = {i} from
      sdiff_eq_self_of_disjoint (disjoint_singleton_left.mpr hi)] at hl
    simp [hi, hl]

/-- Distinct leaf supports. Different visits or different assignments
to the same set are counted only once. -/
def leaves (H : Matrix X V F2) : ℕ → Finset V → Finset (Finset V)
  | 0, U => {U}
  | t + 1, U =>
    match pivot H U with
    | none => {U}
    | some x => (fresh H U x).biUnion (fun i => leaves H t (insert i U))

theorem leaf_structure {D : Finset V} (h : D ∈ leaves H t U) :
    U ⊆ D ∧ #D ≤ #U + t ∧ (fiber H 0 D ∨ #D = #U + t) := by
  induction t generalizing U with
  | zero =>
    simp only [leaves, mem_singleton] at h
    subst D
    simp
  | succ t ih =>
    cases hx : pivot H U with
    | none =>
      simp only [leaves, hx, mem_singleton] at h
      subst D
      exact ⟨Subset.rfl, by omega, Or.inl (pivot_none.mp hx)⟩
    | some x =>
      simp only [leaves, hx] at h
      obtain ⟨i, hi, hD⟩ := mem_biUnion.mp h
      obtain ⟨hs, hn, hk⟩ := ih hD
      rw [card_insert_of_notMem (mem_sdiff.mp hi).2, Nat.add_right_comm] at hn hk
      exact ⟨(subset_insert _ _).trans hs, hn, hk⟩

theorem safe_of_leaves (h : fiber H σ C) (hp : ∀ D ∈ leaves H t U,
    priority (D ∩ C) < priority (D \ C)) : Safe H σ C t U := by
  induction t generalizing U with
  | zero => exact hp U (mem_singleton_self _)
  | succ t ih =>
    cases hx : pivot H U with
    | none =>
      simp only [Safe, hx]
      exact hp U (by simp [leaves, hx])
    | some x =>
      simp only [Safe, hx]
      refine ⟨congrFun h x, fun i hi => ih fun D hD => hp _ ?_⟩
      simp only [leaves, hx]
      exact mem_biUnion.mpr ⟨i, hi, hD⟩

/-- With an arbitrary reference, only a half-occupied leaf can account
for a disagreement. No graph-degree assumption or optimality is needed. -/
theorem dense_leaf (h : fiber H σ C) (hn : candidate H t σ i ≠ F2.indicator C i) :
    ∃ D ∈ leaves H t {i}, #D ≤ 2 * #(D ∩ C) := by
  by_contra! hs
  exact hn (safe_of_leaves h fun D hD => sparse_preferred (hs D hD)).candidate_eq

/-- With the preferred representative, a disagreement requires a
full-depth non-kernel leaf. -/
theorem Best.dense_leaf (h : Best H σ C) (hn : candidate H t σ i ≠ F2.indicator C i) :
    ∃ D ∈ leaves H t {i}, ¬fiber H 0 D ∧ #D = t + 1 ∧ #D ≤ 2 * #(D ∩ C) := by
  by_contra! hs
  apply hn
  refine (safe_of_leaves h.1 ?_).candidate_eq
  intro D hD
  have hk := leaf_structure hD
  rcases em (fiber H 0 D) with hf | hf
  · exact h.preferred ((singleton_nonempty i).mono hk.1) hf
  · have hc := hk.2.2.resolve_left hf
    rw [card_singleton, Nat.add_comm] at hc
    exact sparse_preferred (hs D hD hf hc)

theorem Best.exact (h : Best H σ C) (ht : Fintype.card V ≤ t) :
    candidate H t σ = F2.indicator C := by
  funext i
  by_contra hn
  obtain ⟨D, _, _, he, _⟩ := h.dense_leaf hn
  have := card_le_univ D
  omega

/-- The full-depth executable decoder. The depth can be truncated
to any budget via `candidate`. -/
def decoder (P : DistProblem X Z V) : Decoder P :=
  ⟨candidate P.H (Fintype.card V)⟩

theorem best_decoder (P : DistProblem X Z V) (e : V → F2) :
    Best P.H (P.H *ᵥ e) (F2.support ((decoder P).decode (P.H *ᵥ e))) := by
  obtain ⟨C, hc⟩ := exists_best P.H e
  simpa only [decoder, hc.exact le_rfl, F2.support_indicator] using hc

/-- **Exact minimum weight** on every realizable syndrome. -/
theorem decoder_minWeight (P : DistProblem X Z V) : (decoder P).IsMinWeight := by
  constructor
  · intro e
    simpa only [fiber, F2.indicator_support] using (best_decoder P e).1
  · intro e f he
    have h := priority_card ((best_decoder P e).2 (F2.support f)
      (by rw [fiber, F2.indicator_support, he]))
    simpa only [F2.card_support] using h

/-! ## Search size and syndrome dependence -/

/-- Number of comparison nodes, counting both assignments at each site. -/
def calls (H : Matrix X V F2) : ℕ → Finset V → ℕ
  | 0, _ => 1
  | t + 1, U =>
    match pivot H U with
    | none => 1
    | some x => 2 * ∑ i ∈ fresh H U x, calls H t (insert i U) + 1

theorem calls_le (hH : H.RowWeightLe (a + 1)) (t : ℕ) (U : Finset V) :
    calls H t U ≤ ∑ j ∈ range (t + 1), (2 * a) ^ j := by
  induction t generalizing U with
  | zero => simp [calls]
  | succ t ih =>
    rw [geom_sum_succ, calls]
    cases hx : pivot H U with
    | none => exact Nat.le_add_left _ _
    | some x =>
      simp only
      rw [mul_assoc 2 a]
      refine Nat.add_le_add_right (Nat.mul_le_mul_left 2 ?_) _
      exact (sum_le_card_nsmul _ _ _ fun i _ => ih (insert i U)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (fresh_card hH hx))

/-- The list of syndrome locations needed can be fixed before seeing
any bits, sharing both recursive orientations of each child. -/
def queries (H : Matrix X V F2) : ℕ → Finset V → Finset X
  | 0, _ => ∅
  | t + 1, U =>
    match pivot H U with
    | none => ∅
    | some x => insert x ((fresh H U x).biUnion fun i => queries H t (insert i U))

theorem queries_le (hH : H.RowWeightLe (a + 1)) (t : ℕ) (U : Finset V) :
    #(queries H t U) ≤ ∑ j ∈ range t, a ^ j := by
  induction t generalizing U with
  | zero => simp [queries]
  | succ t ih =>
    rw [geom_sum_succ, queries]
    cases hx : pivot H U with
    | none => exact Nat.zero_le _
    | some x =>
      simp only
      refine (card_insert_le _ _).trans (Nat.add_le_add_right (card_biUnion_le.trans ?_) _)
      exact (sum_le_card_nsmul _ _ _ fun i _ => ih (insert i U)).trans
        (by rw [smul_eq_mul]; exact Nat.mul_le_mul_right _ (fresh_card hH hx))

theorem wins_congr {σ' : X → F2} (h : ∀ x ∈ queries H t U, σ x = σ' x) :
    wins H σ t U A B = wins H σ' t U A B := by
  induction t generalizing U A B with
  | zero => rfl
  | succ t ih =>
    cases hx : pivot H U with
    | none => simp only [wins, hx]
    | some x =>
      simp only [queries, hx] at h
      have he (i) (hi : i ∈ fresh H U x) (A B) :
          wins H σ t (insert i U) A B = wins H σ' t (insert i U) A B :=
        ih (fun y hy => h y (mem_insert_of_mem (mem_biUnion.mpr ⟨i, hi, hy⟩)))
      have hF := filter_congr (s := fresh H U x) (p := fun i =>
        wins H σ t (insert i U) A (insert i B) = false)
        (q := fun i => wins H σ' t (insert i U) A (insert i B) = false)
        fun i hi => by rw [he i hi]
      have hG := filter_congr (s := fresh H U x) (p := fun i =>
        wins H σ t (insert i U) (insert i A) B = true)
        (q := fun i => wins H σ' t (insert i U) (insert i A) B = true)
        fun i hi => by rw [he i hi]
      simp only [wins, hx, hF, hG, compatible, h x (mem_insert_self _ _)]

theorem candidate_congr {σ' : X → F2} (h : ∀ x ∈ queries H t {i}, σ x = σ' x) :
    candidate H t σ i = candidate H t σ' i := by
  rw [candidate, candidate, wins_congr h]

/-- Variable-depth leaves satisfy a Kraft bound with branching factor
`a`. A pivot exhausted before the depth limit contributes no leaves. -/
theorem leaf_sum (hH : H.RowWeightLe (a + 1)) (ha : 0 < a) (t : ℕ) (U : Finset V) :
    ∑ D ∈ leaves H t U, ((a : ℝ)⁻¹) ^ #D ≤ ((a : ℝ)⁻¹) ^ #U := by
  induction t generalizing U with
  | zero => simp [leaves]
  | succ t ih =>
    rw [leaves]
    cases hx : pivot H U with
    | none => simp
    | some x =>
      simp only
      refine (sum_biUnion_le_sum_of_nonneg _ _ _ fun _ => by positivity).trans ?_
      calc
        _ ≤ ∑ _i ∈ fresh H U x, ((a : ℝ)⁻¹) ^ (#U + 1) := by
          refine sum_le_sum fun i hi => ?_
          simpa only [card_insert_of_notMem (mem_sdiff.mp hi).2] using ih (insert i U)
        _ ≤ a * ((a : ℝ)⁻¹) ^ (#U + 1) := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (fresh_card hH hx)) (by positivity)
        _ = _ := by rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]

/-! ## Probability of a disagreement -/

open SmallSetFlip

variable {Ω : Type*} [Fintype Ω] {w : Ω → ℝ} {Y : Ω → Finset V}
  {ρ : Finset V → ℝ} {q p : ℝ} {d : ℕ} {P : DistProblem X Z V}

omit [Fintype V] [Fintype X] [LinearOrder X] in
theorem dense_bound [Finite V] (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hY : IsLocalStochasticSet w Y q) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (U : Finset V) :
    ∑ ω with #U ≤ 2 * #(U ∩ Y ω), w ω ≤ (2 * Real.sqrt (q * (1 - q))) ^ #U := by
  let := Fintype.ofFinite V
  let μ := fun D => ∑ ω with Y ω = D, w ω
  have hm : IsLocalStochastic μ (fun _ => q) := hY.isLocalStochastic hw hw'
  rw [sum_filter_eq_sum_fiber w Y (fun D => #U ≤ 2 * #(U ∩ D))]
  rcases hq.eq_or_lt with rfl | hq
  · rcases U.eq_empty_or_nonempty with rfl | hU
    · simpa [μ] using hm.sum_eq_one.le
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hm.nonneg D))
      (hm.sum_nonempty_le.trans ?_)
    · intro D hD
      have h := (mem_filter.mp hD).2
      refine mem_filter.mpr ⟨mem_univ _, ne_empty_iff_nonempty.mp fun he => ?_⟩
      exact hU.ne_empty (by simpa [he] using h)
    · simp [hU.ne_empty]
  exact Toric.prob_half_le hm hq hq' U

/-- Any event witnessed by a dense leaf of size at least `d`. -/
theorem leaf_tail (hH : H.RowWeightLe (a + 1)) (ha : 0 < a)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hY : IsLocalStochasticSet w Y q) (hq : 0 ≤ q) (hq' : q ≤ 1 / 2)
    (hs : a * (2 * Real.sqrt (q * (1 - q))) ≤ 1) (i : V) (t : ℕ) (E : Finset Ω)
    (he : ∀ ω ∈ E, ∃ D ∈ leaves H t {i}, d ≤ #D ∧ #D ≤ 2 * #(D ∩ Y ω)) :
    ∑ ω ∈ E, w ω ≤ (a * (2 * Real.sqrt (q * (1 - q)))) ^ d / a := by
  let r := 2 * Real.sqrt (q * (1 - q))
  have hr : 0 ≤ r := by unfold r; positivity
  let L := (leaves H t {i}).filter fun D => d ≤ #D
  have hsub : E ⊆ univ.filter (fun ω => ∃ D ∈ L, #D ≤ 2 * #(D ∩ Y ω)) := by
    intro ω hω
    obtain ⟨D, hD, hd, hu⟩ := he ω hω
    exact mem_filter.mpr ⟨mem_univ _, D, mem_filter.mpr ⟨hD, hd⟩, hu⟩
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => hw ω)).trans
    ((sum_filter_exists_le L (fun D ω => #D ≤ 2 * #(D ∩ Y ω)) w hw).trans ?_)
  calc
    _ ≤ ∑ D ∈ L, r ^ #D :=
      sum_le_sum fun D _ => dense_bound hw hw' hY hq hq' D
    _ ≤ (a * r) ^ d * ∑ D ∈ L, ((a : ℝ)⁻¹) ^ #D := by
      rw [mul_sum]
      refine sum_le_sum fun D hD => ?_
      have he' : a * r * (a : ℝ)⁻¹ = r := by field_simp
      calc
        _ = (a * r) ^ #D * ((a : ℝ)⁻¹) ^ #D := by rw [← mul_pow, he']
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (pow_le_pow_of_le_one (by positivity) hs (mem_filter.mp hD).2) (by positivity)
    _ ≤ _ := by
      rw [div_eq_mul_inv]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (by intros; positivity)).trans ?_
      simpa only [card_singleton, pow_one] using leaf_sum hH ha t {i}

/-- **Time-limited bit recovery.** The exponent is the smaller of the
bit distance and the number of sites in a full-depth branch. In particular
`t = d-1` gives the same bound as `minWeight_site`. The column weights
and total number of sites do not enter. -/
theorem wrong_bit (hρ : IsLocalStochastic ρ fun _ => p)
    (hH : H.RowWeightLe (a + 1)) (ha : 0 < a) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hs : a * (2 * Real.sqrt (p * (1 - p))) ≤ 1)
    (i : V) (hdist : ∀ C, fiber H 0 C → i ∈ C → d ≤ #C) (t : ℕ) :
    ∑ F with candidate H t (H *ᵥ F2.indicator F) i ≠ F2.indicator F i, ρ F ≤
      (a * (2 * Real.sqrt (p * (1 - p)))) ^ min d (t + 1) / a := by
  refine leaf_tail hH ha hρ.nonneg hρ.sum_eq_one (IsLocalStochastic.isLocalStochasticSet hρ)
    hp hp' hs i t _ fun F hF => ?_
  obtain ⟨D, hD, hd⟩ := dense_leaf (show fiber H _ F from rfl) (mem_filter.mp hF).2
  refine ⟨D, hD, ?_, hd⟩
  obtain ⟨hi, _, h | he⟩ := leaf_structure hD
  · exact min_le_of_left_le (hdist D h (singleton_subset_iff.mp hi))
  · rw [card_singleton, Nat.add_comm] at he
    exact min_le_of_right_le he.ge

/-- Recursion truncated at depth `t` agrees with the preferred minimum
weight even for codes with small stabilizers, except for a tail governed
by the **correction** rate `q`. The statement admits arbitrary syndrome
laws provided that rate holds. -/
theorem truncated_bit {s : Ω → X → F2} (hH : H.RowWeightLe (a + 1)) (ha : 0 < a)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hc : ∀ ω, Best H (s ω) (Y ω)) (hY : IsLocalStochasticSet w Y q)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : a * (2 * Real.sqrt (q * (1 - q))) ≤ 1)
    (t : ℕ) (i : V) :
    ∑ ω with candidate H t (s ω) i ≠ F2.indicator (Y ω) i, w ω ≤
      (a * (2 * Real.sqrt (q * (1 - q)))) ^ (t + 1) / a := by
  refine leaf_tail hH ha hw hw' hY hq hq' hs i t _ fun ω hω => ?_
  obtain ⟨D, hD, _, he, hd⟩ := (hc ω).dense_leaf (mem_filter.mp hω).2
  exact ⟨D, hD, he.ge, hd⟩

/-- Simultaneous full-register comparison, allowing the syndrome law
to arise on any finite sample space. -/
theorem truncated_register {s : Ω → X → F2} (hH : H.RowWeightLe (a + 1)) (ha : 0 < a)
    (hw : ∀ ω, 0 ≤ w ω) (hw' : ∑ ω, w ω = 1)
    (hc : ∀ ω, Best H (s ω) (Y ω)) (hY : IsLocalStochasticSet w Y q)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs : a * (2 * Real.sqrt (q * (1 - q))) ≤ 1) (t : ℕ) :
    ∑ ω with candidate H t (s ω) ≠ F2.indicator (Y ω), w ω ≤
      Fintype.card V * ((a * (2 * Real.sqrt (q * (1 - q)))) ^ (t + 1) / a) := by
  let E := fun i ω => candidate H t (s ω) i ≠ F2.indicator (Y ω) i
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => hw ω))
    ((sum_filter_exists_le univ E w hw).trans ?_)
  · intro ω hω
    obtain ⟨i, hi⟩ := Function.ne_iff.mp (mem_filter.mp hω).2
    exact mem_filter.mpr ⟨mem_univ _, i, mem_univ _, hi⟩
  · simpa only [card_univ, nsmul_eq_mul] using
      sum_le_card_nsmul univ _ _ (fun i _ => truncated_bit hH ha hw hw' hc hY hq hq' hs t i)

/-- A fixed-depth correction. Inconsistency is counted as failure. -/
def truncated (P : DistProblem X Z V) (t : ℕ) : Decoder P := ⟨candidate P.H t⟩

/-- **Time-limited logical recovery for an arbitrary binary detector.**
The first term is the minimum-weight logical risk bound. The second
allows every disagreement with the preferred correction. The input
`q` bounds the local stochastic rate of that correction. In particular,
`minWeight_correction` supplies `q` of order `a p`, giving a decaying
depth term at sufficiently small noise of order `a⁻³`. -/
theorem truncated_fail (hρ : IsLocalStochastic ρ fun _ => p)
    (hH : P.H.RowWeightLe (a + 1)) (ha : 0 < a) (hp : 0 ≤ p) (hp' : p ≤ 1 / 2)
    (hs : a * (2 * Real.sqrt (p * (1 - p))) ≤ 1) (hdist : P.DistGE d) (hd : 0 < d)
    (hC : IsLocalStochasticSet ρ (correction (decoder P)) q)
    (hq : 0 ≤ q) (hq' : q ≤ 1 / 2) (hs' : a * (2 * Real.sqrt (q * (1 - q))) ≤ 1) (t : ℕ) :
    (truncated P t).failProb ρ ≤
      Fintype.card V / (a * (d : ℝ)) * (a * (2 * Real.sqrt (p * (1 - p)))) ^ d +
      Fintype.card V * ((a * (2 * Real.sqrt (q * (1 - q)))) ^ (t + 1) / a) := by
  let e := fun F : Finset V => F2.indicator F
  let s := fun F => P.H *ᵥ e F
  let A := univ.filter fun F => (decoder P).Fails (e F)
  let B := univ.filter fun F => candidate P.H t (s F) ≠ (decoder P).decode (s F)
  have hA : ∑ F ∈ A, ρ F ≤
      Fintype.card V / (a * (d : ℝ)) * (a * (2 * Real.sqrt (p * (1 - p)))) ^ d := by
    change (decoder P).failProb ρ ≤ _
    rw [(decoder_minWeight P).1.failProb_eq]
    exact minWeight_logical (decoder_minWeight P) hρ hH ha hp hp' hs hdist hd
  have hB : ∑ F ∈ B, ρ F ≤
      Fintype.card V * ((a * (2 * Real.sqrt (q * (1 - q)))) ^ (t + 1) / a) := by
    simpa only [B, correction, F2.indicator_support, s, e] using
      truncated_register hH ha hρ.nonneg hρ.sum_eq_one (s := s)
        (fun F => best_decoder P (e F)) hC hq hq' hs' t
  have hle : ∑ F ∈ A ∪ B, ρ F ≤ ∑ F ∈ A, ρ F + ∑ F ∈ B, ρ F :=
    (le_add_of_nonneg_right (sum_nonneg (s := A ∩ B) fun F _ => hρ.nonneg F)).trans_eq
      sum_union_inter
  refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hρ.nonneg _))
    (hle.trans (add_le_add hA hB))
  intro F hF
  by_cases he : candidate P.H t (s F) = (decoder P).decode (s F)
  · refine mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, ?_⟩))
    have hf := (mem_filter.mp hF).2
    have hr : (truncated P t).residual (F2.indicator F) = (decoder P).residual (e F) :=
      congrArg (e F + ·) he
    rwa [Decoder.Fails, hr] at hf
  · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _, he⟩))

/-- A single numerical hypothesis for the two exponents. It can be
checked using just the row bound and the physical noise strength. -/
theorem truncated_fail_of_rate (hρ : IsLocalStochastic ρ fun _ => p)
    (hH : P.H.RowWeightLe (a + 1)) (ha : 0 < a) (hp : 0 ≤ p)
    (hdist : P.DistGE d) (hd : 0 < d) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 1)
    (hs : 4 * (a : ℝ) ^ 2 * ((2 * a + 1) * p) ≤ r ^ 2) (t : ℕ) :
    (truncated P t).failProb ρ ≤
      Fintype.card V / (a * (d : ℝ)) * r ^ d + Fintype.card V * (r ^ (t + 1) / a) := by
  let q := (2 * a + 1 : ℝ) * p
  have hpq : p ≤ q := le_mul_of_one_le_left hp (by simp)
  have ha' : (1 : ℝ) ≤ a := by exact_mod_cast ha
  have ha2 : (1 : ℝ) ≤ (a : ℝ) ^ 2 := one_le_pow₀ ha'
  have hr2 : r ^ 2 ≤ 1 := by nlinarith
  have hq : q ≤ 1 / 2 := by
    change 4 * (a : ℝ) ^ 2 * q ≤ r ^ 2 at hs
    nlinarith [mul_le_mul_of_nonneg_right ha2 (hp.trans hpq)]
  have hsmall (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ q) :
      4 * (a : ℝ) ^ 2 * u * (1 - u) ≤ r ^ 2 := by
    rw [mul_assoc]
    exact le_trans (mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_right hu (by linarith : 1 - u ≤ 1)).trans hu') (by positivity)) hs
  have he (u : ℝ) (hu : 0 ≤ u) (hu' : u ≤ q) :
      a * (2 * Real.sqrt (u * (1 - u))) ≤ r := by
    have hm : 0 ≤ u * (1 - u) := mul_nonneg hu (by linarith)
    refine (sq_le_sq₀ (by positivity) hr).mp ?_
    rw [mul_pow, mul_pow, Real.sq_sqrt hm]
    exact le_trans (le_of_eq (by ring)) (hsmall u hu hu')
  have hp' := hpq.trans hq
  have hC := minWeight_correction_linear (decoder_minWeight P) hρ hH ha hp hp'
    ((hsmall p hp hpq).trans hr2)
  have hq0 := hp.trans hpq
  refine (truncated_fail hρ hH ha hp hp' ((he p hp hpq).trans hr') hdist hd
    hC hq0 hq ((he q hq0 le_rfl).trans hr') t).trans ?_
  exact add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (he p hp hpq) d) (by positivity))
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) (he q hq0 le_rfl) (t + 1))
        (by positivity)) (by positivity))

end BinarySearch

end SyndromePacking
