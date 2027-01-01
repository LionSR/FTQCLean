/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.Weights
import FTQCLean.FT.Surface.FowlerCircuit.Threshold
import FTQCLean.FT.Decoding.DecoderLaw
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Threshold certificates by the kinds of the lines

The matching graphs of the memory experiments on a square patch have the vertices `(t, X, Y)` with
`0 ≤ X ≤ m + 1` and `0 ≤ Y ≤ m`, the boundaries `X = 0` and `X = m + 1`, and lines of seven kinds:

* `h`, `v`: lines between two neighbours of the same round;
* `s`: lines between two rounds;
* `hs`, `vs`, `ds`: diagonal lines;
* `long`: lines from a check in round `t` to the same check in round `t + 2`. They come from wrong
  reports, if the ancillas are not reset (`1009.3686`).

The bounds for the rates and the weights of the decoder are functions `f k s` of the kind `k` of the
line, where `s` says whether the line lies in the first or last row (`Y = 0` or `Y = m`). At a
vertex inside the patch there are two lines of every kind. In the first and last row one of the two
lines of the kinds `v`, `vs`, `ds` is missing. This gives two numerical conditions for a threshold.

The theorem applies to every matching graph with these lines, so it does not depend on the circuit.

## Main definitions

* `LineKind`, `LineKind.dir`: the seven kinds and their directions.
* `lineVal b m f`: the function on lines given by a function `f` of the kind.
* `bulkSum`, `sideSum`: the sums over the lines at a vertex inside the patch and in the first or
  last row.

## Main statements

* `sum_lineVal_le`: the sum over the lines at a vertex.
* `linkRate_le_lineVal`: a bound for the rates of the lines, kind by kind.
* `failProb_le_of_weights`: the threshold theorem for matching with weights by kinds.
* `failProb_le_of_weights'`: the same with the conditions for `ρ = 1`.
* `tendsto_failureBound`: the bounds tend to zero with the size of the code.
-/

open Finset Matrix

namespace FowlerCircuit

/-- The kinds of lines of the matching graphs. -/
inductive LineKind
  /-- From `(t, X, Y)` to `(t, X + 1, Y)`. -/
  | h
  /-- From `(t, X, Y)` to `(t, X, Y + 1)`. -/
  | v
  /-- From `(t, X, Y)` to `(t + 1, X, Y)`. -/
  | s
  /-- From `(t, X, Y)` to `(t + 1, X + 1, Y)`. -/
  | hs
  /-- From `(t, X, Y)` to `(t + 1, X, Y + 1)`. -/
  | vs
  /-- The diagonal in all three coordinates; its direction depends on the basis. -/
  | ds
  /-- From `(t, X, Y)` to `(t + 2, X, Y)`. -/
  | long
  deriving DecidableEq, Fintype

/-- The direction of a kind of lines in the basis `b`. -/
def LineKind.dir (b : CheckBasis) : LineKind → ℤ × ℤ × ℤ
  | .h => (0, 1, 0)
  | .v => (0, 0, 1)
  | .s => (1, 0, 0)
  | .hs => (1, 1, 0)
  | .vs => (1, 0, 1)
  | .ds => match b with
    | .Z => (1, -1, 1)
    | .X => (1, 1, -1)
  | .long => (2, 0, 0)

theorem LineKind.sum_univ (F : LineKind → ℝ) :
    ∑ k, F k = F .h + F .v + F .s + F .hs + F .vs + F .ds + F .long := by
  have : (univ : Finset LineKind) = {.h, .v, .s, .hs, .vs, .ds, .long} := by decide
  rw [this]
  repeat rw [sum_insert (by decide)]
  rw [sum_singleton]
  ring

/-- The directions of the lines, with both signs. -/
def lineDirections (b : CheckBasis) : Finset (ℤ × ℤ × ℤ) :=
  univ.image (LineKind.dir b) ∪ univ.image fun k => -LineKind.dir b k

variable {b : CheckBasis} {m T : ℕ}

theorem neg_mem_lineDirections : ∀ x ∈ lineDirections b, -x ∈ lineDirections b := by
  cases b <;> decide

theorem dir_mem_lineDirections (k : LineKind) : k.dir b ∈ lineDirections b :=
  mem_union_left _ (mem_image_of_mem _ (mem_univ k))

theorem directions_subset_lineDirections : directions b ⊆ lineDirections b := by
  cases b <;> decide

theorem LineKind.dir_injective : Function.Injective (LineKind.dir b) := by
  cases b <;> decide

theorem LineKind.dir_ne_neg : ∀ k k', LineKind.dir b k ≠ -LineKind.dir b k' := by
  cases b <;> decide

theorem sum_lineDirections (f : ℤ × ℤ × ℤ → ℝ) :
    ∑ x ∈ lineDirections b, f x = ∑ k, (f (LineKind.dir b k) + f (-LineKind.dir b k)) := by
  rw [lineDirections, sum_union, sum_image fun _ _ _ _ h => LineKind.dir_injective h,
    sum_image fun _ _ _ _ h => LineKind.dir_injective (neg_injective h), sum_add_distrib]
  rw [disjoint_left]
  simp only [mem_image, mem_univ, true_and, not_exists]
  rintro _ ⟨k, rfl⟩ k' h
  exact LineKind.dir_ne_neg k k' h.symm

/-- **The function on lines** with the value `f k s` on the lines of the kind `k`, where `s` says
whether the line lies in the first or last row. Lines that leave the patch have the value `0`. -/
noncomputable def lineVal (b : CheckBasis) (m : ℕ) (f : LineKind → Bool → ℝ) :
    Sym2 (ℤ × ℤ × ℤ) → ℝ :=
  Sym2.lift ⟨fun u v => ∑ k, if (v - u = LineKind.dir b k ∨ u - v = LineKind.dir b k) ∧
      (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m then
        f k (decide (v.2.2 = u.2.2 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) else 0, fun u v => by
    refine sum_congr rfl fun k _ => ?_
    refine if_congr (and_congr or_comm and_comm) (congrArg _ (decide_eq_decide.2 ?_)) rfl
    constructor <;> rintro ⟨h, h'⟩ <;> exact ⟨h.symm, h ▸ h'⟩⟩

theorem lineVal_mk (f : LineKind → Bool → ℝ) (u v : ℤ × ℤ × ℤ) : lineVal b m f s(u, v) =
    ∑ k, if (v - u = LineKind.dir b k ∨ u - v = LineKind.dir b k) ∧
      (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m then
        f k (decide (v.2.2 = u.2.2 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) else 0 := rfl

theorem lineVal_add (f : LineKind → Bool → ℝ) (u : ℤ × ℤ × ℤ) {x : ℤ × ℤ × ℤ} {k : LineKind}
    (hx : x = LineKind.dir b k ∨ x = -LineKind.dir b k) : lineVal b m f s(u, u + x) =
      if (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ u.2.2 + x.2.2 ∧ u.2.2 + x.2.2 ≤ m then
        f k (decide (x.2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) else 0 := by
  rw [lineVal_mk, sum_eq_single k]
  · simp only [add_sub_cancel_left, sub_add_cancel_left, Prod.snd_add, add_eq_left]
    refine if_congr (and_iff_right ?_) rfl rfl
    rcases hx with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_neg _)
  · intro k' _ hk'
    refine ite_eq_right fun h => hk' ?_
    simp only [add_sub_cancel_left, sub_add_cancel_left] at h
    rcases hx with rfl | rfl <;> rcases h.1 with h | h
    · exact (LineKind.dir_injective h).symm
    · exact absurd h.symm (LineKind.dir_ne_neg k' k)
    · exact absurd h.symm (LineKind.dir_ne_neg k' k)
    · exact (LineKind.dir_injective ((neg_neg _).symm.trans h)).symm
  · simp

theorem lineVal_nonneg {f : LineKind → Bool → ℝ} (hf : ∀ k s, 0 ≤ f k s)
    (e : Sym2 (ℤ × ℤ × ℤ)) : 0 ≤ lineVal b m f e := by
  induction e with
  | _ u v =>
    rw [lineVal_mk]
    refine sum_nonneg fun k _ => ?_
    split_ifs
    · exact hf _ _
    · exact le_rfl

theorem lineVal_mono {f f' : LineKind → Bool → ℝ} (h : ∀ k s, f k s ≤ f' k s)
    (e : Sym2 (ℤ × ℤ × ℤ)) : lineVal b m f e ≤ lineVal b m f' e := by
  induction e with
  | _ u v =>
    rw [lineVal_mk, lineVal_mk]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · exact h _ _
    · exact le_rfl

/-- The value of a line of the patch. -/
theorem exists_lineVal_eq {u v : ℤ × ℤ × ℤ} (hd : v - u ∈ lineDirections b)
    (hu : 0 ≤ u.2.2 ∧ u.2.2 ≤ m) (hv : 0 ≤ v.2.2 ∧ v.2.2 ≤ m) :
    ∃ k s, (k = .long → v - u ∉ directions b) ∧
      ∀ f : LineKind → Bool → ℝ, lineVal b m f s(u, v) = f k s := by
  obtain ⟨k, hk⟩ : ∃ k, v - u = LineKind.dir b k ∨ v - u = -LineKind.dir b k := by
    rcases mem_union.1 hd with h | h <;> obtain ⟨k, -, h⟩ := mem_image.1 h
    · exact ⟨k, Or.inl h.symm⟩
    · exact ⟨k, Or.inr h.symm⟩
  refine ⟨k, decide ((v - u).2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m)), ?_, fun f => ?_⟩
  · rintro rfl
    rcases hk with hk | hk <;> rw [hk] <;> cases b <;> decide
  have h1 := lineVal_add (m := m) f u hk
  rw [add_sub_cancel, ite_eq_left ⟨hu, by simpa using hv⟩] at h1
  exact h1

/-- The sum over the lines at a vertex inside the patch. -/
def bulkSum (w : LineKind → Bool → ℝ) : ℝ :=
  2 * (w .h false + w .v false + w .s false + w .hs false + w .vs false + w .ds false +
    w .long false)

/-- The sum over the lines at a vertex in the first or last row. -/
def sideSum (w : LineKind → Bool → ℝ) : ℝ :=
  2 * (w .h true + w .s true + w .hs true + w .long true) + (w .v false + w .vs false + w .ds false)

/-- **The sum over the lines at a vertex**, for a function `g` of the values of the lines. -/
theorem sum_lineVal_le {f w : LineKind → Bool → ℝ} {g : ℝ → ℝ} {G : ℝ} (hg : g 0 = 0)
    (hw : ∀ k s, 0 ≤ w k s) (hgw : ∀ k s, g (f k s) ≤ w k s) (hbulk : bulkSum w ≤ G)
    (hside : sideSum w ≤ G) (u : ℤ × ℤ × ℤ) :
    ∑ x ∈ lineDirections b, g (lineVal b m f s(u, u + x)) ≤ G := by
  rw [sum_lineDirections, LineKind.sum_univ]
  have key : ∀ k x, (x = LineKind.dir b k ∨ x = -LineKind.dir b k) →
      g (lineVal b m f s(u, u + x)) ≤
        w k (decide (x.2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m))) := by
    intro k x hx
    rw [lineVal_add f u hx]
    split_ifs
    · exact hgw _ _
    · rw [hg]
      exact hw _ _
  have hout : ∀ k x, (x = LineKind.dir b k ∨ x = -LineKind.dir b k) →
      ¬ (0 ≤ u.2.2 + x.2.2 ∧ u.2.2 + x.2.2 ≤ m) →
      g (lineVal b m f s(u, u + x)) = 0 := by
    intro k x hx h
    rw [lineVal_add f u hx, ite_eq_right fun h' => h h'.2, hg]
  have hflat : ∀ k, (k = .h ∨ k = .s ∨ k = .hs ∨ k = .long) →
      g (lineVal b m f s(u, u + LineKind.dir b k)) +
        g (lineVal b m f s(u, u + -LineKind.dir b k)) ≤
          2 * w k (decide (u.2.2 = 0 ∨ u.2.2 = m)) := by
    intro k hk
    have h0 : (LineKind.dir b k).2.2 = 0 := by rcases hk with rfl | rfl | rfl | rfl <;> rfl
    have h1 := key k _ (Or.inl rfl)
    have h2 := key k _ (Or.inr rfl)
    simp only [Prod.snd_neg, h0, neg_zero, true_and] at h1 h2
    linarith
  have hskew : ∀ k, (k = .v ∨ k = .vs ∨ k = .ds) →
      g (lineVal b m f s(u, u + LineKind.dir b k)) +
        g (lineVal b m f s(u, u + -LineKind.dir b k)) ≤
          (if u.2.2 = 0 ∨ u.2.2 = m then 1 else 2) * w k false := by
    intro k hk
    have h0 : (LineKind.dir b k).2.2 = 1 ∨ (LineKind.dir b k).2.2 = -1 := by
      cases b <;> rcases hk with rfl | rfl | rfl <;> decide
    have h1 := key k _ (Or.inl rfl)
    have h2 := key k _ (Or.inr rfl)
    have h3 := hout k _ (Or.inl rfl)
    have h4 := hout k _ (Or.inr rfl)
    have h5 : ¬ (LineKind.dir b k).2.2 = 0 := by omega
    simp only [Prod.snd_neg, neg_eq_zero, h5, false_and, decide_false] at h1 h2 h4
    split_ifs with hu
    · have : g (lineVal b m f s(u, u + LineKind.dir b k)) = 0 ∨
          g (lineVal b m f s(u, u + -LineKind.dir b k)) = 0 := by
        by_cases h : 0 ≤ u.2.2 + (LineKind.dir b k).2.2 ∧ u.2.2 + (LineKind.dir b k).2.2 ≤ m
        · exact Or.inr (h4 (by omega))
        · exact Or.inl (h3 h)
      rcases this with h | h <;> rw [h] <;> linarith
    · linarith
  have a1 := hflat .h (by simp)
  have a2 := hflat .s (by simp)
  have a3 := hflat .hs (by simp)
  have a4 := hflat .long (by simp)
  have a5 := hskew .v (by simp)
  have a6 := hskew .vs (by simp)
  have a7 := hskew .ds (by simp)
  by_cases hu : u.2.2 = 0 ∨ u.2.2 = m
  · simp only [hu, decide_true, ite_true] at a1 a2 a3 a4 a5 a6 a7
    unfold sideSum at hside
    linarith
  · simp only [hu, decide_false, ite_false] at a1 a2 a3 a4 a5 a6 a7
    unfold bulkSum at hbulk
    linarith

/-! ### Matching graphs of a patch -/

section Graph

variable {Con Obs ι : Type*} [Fintype Con] [Fintype Obs] [Fintype ι] {P : DistProblem Con Obs ι}

/-- **The lines of a memory experiment** on a patch with `T + 1` rounds: the matching graph has the
two boundaries `X = 0` and `X = m + 1`, and its lines lie in the patch and have one of the seven
kinds. -/
structure IsPatchGraph (b : CheckBasis) (m T : ℕ) (G : MatchingGraph P (ℤ × ℤ × ℤ)) : Prop where
  /-- The boundary on which the observable is read. -/
  A_eq : G.A = boundaryA
  /-- The other boundary. -/
  B_eq : G.B = boundaryB m
  /-- The directions of the lines. -/
  dir : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ lineDirections b
  /-- The lines lie in the patch. -/
  box : ∀ μ e, G.lab μ = some e → ∀ x ∈ e, (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m

variable {G : MatchingGraph P (ℤ × ℤ × ℤ)}

theorem IsPatchGraph.boundaryFactor_eq (hG : IsPatchGraph b m T G) (κ : ℝ) (u v : ℤ × ℤ × ℤ) :
    G.boundaryFactor κ s(u, v) =
      if (u.2.1 = 0 ∨ u.2.1 = m + 1) ∨ v.2.1 = 0 ∨ v.2.1 = m + 1 then κ else 1 := by
  classical
  unfold MatchingGraph.boundaryFactor
  rw [hG.A_eq, hG.B_eq]
  congr 1
  simp [boundaryA, boundaryB]

/-- A bound with a factor two at the boundary, in the form of the counting theorem. -/
theorem IsPatchGraph.le_boundaryFactor_mul (hG : IsPatchGraph b m T G) {r a ε : ℝ}
    {u v : ℤ × ℤ × ℤ} (c : Prop) [Decidable c] (hr : r ≤ (if c then 2 else 1) * a) (ha : 0 ≤ a)
    (haε : a ≤ ε) (hc : c → (u.2.1 = 0 ∨ u.2.1 = m + 1) ∨ v.2.1 = 0 ∨ v.2.1 = m + 1) :
    r ≤ G.boundaryFactor 2 s(u, v) * ε := by
  rw [hG.boundaryFactor_eq]
  refine hr.trans (mul_le_mul ?_ haε ha (by split_ifs <;> norm_num))
  split_ifs <;> first | (exfalso; tauto) | norm_num

theorem IsPatchGraph.le_boundaryFactor_mul_of_le (hG : IsPatchGraph b m T G) {r a ε : ℝ}
    {u v : ℤ × ℤ × ℤ} (hr : r ≤ a) (ha : 0 ≤ a) (haε : a ≤ ε) :
    r ≤ G.boundaryFactor 2 s(u, v) * ε :=
  hG.le_boundaryFactor_mul False (hr.trans_eq (by simp)) ha haε False.elim

/-- If all lines have the twelve directions of `Threshold.lean`, the long lines have rate zero. -/
theorem linkRate_long_eq_zero (hdir : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (q : ι → ℝ) (u : ℤ × ℤ × ℤ) : linkRate G.lab q s(u, u + LineKind.dir b .long) = 0 := by
  unfold linkRate
  rw [filter_eq_empty_iff.2 fun μ _ h => ?_, sum_empty]
  have := hdir μ _ _ h
  rw [add_sub_cancel_left] at this
  revert this
  cases b <;> decide

theorem boundaryFactor_two_nonneg (e : Sym2 (ℤ × ℤ × ℤ)) : 0 ≤ G.boundaryFactor 2 e := by
  unfold MatchingGraph.boundaryFactor
  split_ifs <;> norm_num

/-- **The rates of the lines, kind by kind.** It is enough to bound the rate of every line of the
patch from `u` to `u + dir b k`. A line at the boundary `X = 0` or `X = m + 1` may have twice the
rate. -/
theorem IsPatchGraph.linkRate_le_lineVal (hG : IsPatchGraph b m T G) {q : ι → ℝ}
    {r : LineKind → Bool → ℝ} (hr : ∀ k s, 0 ≤ r k s)
    (h : ∀ k (u : ℤ × ℤ × ℤ), 0 ≤ u.2.2 → u.2.2 ≤ m → 0 ≤ u.2.2 + (LineKind.dir b k).2.2 →
      u.2.2 + (LineKind.dir b k).2.2 ≤ m → linkRate G.lab q s(u, u + LineKind.dir b k) ≤
        G.boundaryFactor 2 s(u, u + LineKind.dir b k) *
          r k (decide ((LineKind.dir b k).2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m))))
    (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e := by
  by_cases he : ∃ μ, G.lab μ = some e
  swap
  · have h0 : linkRate G.lab q e = 0 := by
      unfold linkRate
      rw [filter_eq_empty_iff.2 fun μ _ h => he ⟨μ, h⟩, sum_empty]
    rw [h0]
    exact mul_nonneg (boundaryFactor_two_nonneg e) (lineVal_nonneg hr e)
  obtain ⟨μ, he⟩ := he
  have hadd : ∀ u k, G.lab μ = some s(u, u + LineKind.dir b k) →
      linkRate G.lab q s(u, u + LineKind.dir b k) ≤
        G.boundaryFactor 2 s(u, u + LineKind.dir b k) *
          lineVal b m r s(u, u + LineKind.dir b k) := by
    intro u k he
    have hu := (hG.box μ _ he _ (Sym2.mem_mk_left _ _)).2
    have hv := (hG.box μ _ he _ (Sym2.mem_mk_right _ _)).2
    simp only [Prod.snd_add] at hv
    rw [lineVal_add r u (Or.inl rfl), ite_eq_left ⟨hu, hv⟩]
    exact h k u hu.1 hu.2 hv.1 hv.2
  induction e with
  | _ u v =>
    rcases mem_union.1 (hG.dir μ u v he) with hk | hk <;> obtain ⟨k, -, hk⟩ := mem_image.1 hk
    · obtain rfl : v = u + LineKind.dir b k := by rw [hk, add_sub_cancel]
      exact hadd u k he
    · obtain rfl : u = v + LineKind.dir b k := by rw [← neg_neg (LineKind.dir b k), hk]; abel
      rw [Sym2.eq_swap] at he ⊢
      exact hadd v k he

variable [DecidableEq ι] [DecidableEq Obs]

/-- **The threshold theorem for matching with weights by kinds.** Let the lines of the kind `k` have
rates at most `r k s` (twice as much at the boundaries) and the cost `-log (y k s)` for the decoder.
The weight of the long lines may be `0` if there are none.
Let `c = r / y + y`. If the sums of `c / (ρ + c)` over the lines at a vertex are at most `1`, with
`ρ < 1` and `c ≤ ρ / 4`, then the decoder fails with probability at most
`5 (T + 2) (m + 1) ρ ^ (m + 1) / (1 - ρ)`. -/
theorem IsPatchGraph.failProb_le_of_weights (hG : IsPatchGraph b m T G)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {r y : LineKind → Bool → ℝ}
    (hr : ∀ k s, 0 ≤ r k s) (hy : ∀ k s, 0 ≤ y k s) (hy1 : ∀ k s, y k s ≤ 1)
    (hy0 : ∀ k s, k ≠ .long → 0 < y k s)
    (hlong : (∀ s, 0 < y .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : ∀ k s, r k s / y k s + y k s ≤ ρ / 4)
    (hbulk : bulkSum (fun k s => (r k s / y k s + y k s) / (ρ + (r k s / y k s + y k s))) ≤ 1)
    (hside : sideSum (fun k s => (r k s / y k s + y k s) / (ρ + (r k s / y k s + y k s))) ≤ 1)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost (lineVal b m y))) :
    ComposableFT.failProb dec w ≤ 5 * (T + 2) * (m + 1) * ρ ^ (m + 1) / (1 - ρ) := by
  classical
  set c : LineKind → Bool → ℝ := fun k s => r k s / y k s + y k s with hcdef
  have hc0 : ∀ k s, 0 ≤ c k s := fun k s => add_nonneg (div_nonneg (hr k s) (hy k s)) (hy k s)
  have hfac : ∀ u, ∀ x ∈ lineDirections b,
      MatchingGraph.linkFactor (lineVal b m r) (lineVal b m y) s(u, u + x) =
        lineVal b m c s(u, u + x) := by
    intro u x hx
    obtain ⟨k, hk⟩ : ∃ k, x = LineKind.dir b k ∨ x = -LineKind.dir b k := by
      rcases mem_union.1 hx with h | h <;> obtain ⟨k, -, h⟩ := mem_image.1 h
      · exact ⟨k, Or.inl h.symm⟩
      · exact ⟨k, Or.inr h.symm⟩
    rw [MatchingGraph.linkFactor, lineVal_add _ u hk, lineVal_add _ u hk, lineVal_add _ u hk]
    split_ifs <;> simp [hcdef]
  have hlab : ∀ μ e, G.lab μ = some e → ∃ k s, lineVal b m y e = y k s ∧ 0 < y k s := by
    intro μ e he
    induction e with
    | _ u v =>
      obtain ⟨k, s, hk, h⟩ := exists_lineVal_eq (m := m) (hG.dir μ u v he)
        (hG.box μ _ he _ (Sym2.mem_mk_left _ _)).2 (hG.box μ _ he _ (Sym2.mem_mk_right _ _)).2
      refine ⟨k, s, h y, ?_⟩
      by_cases hkl : k = .long
      · subst hkl
        exact hlong.elim (fun h => h s) fun h' => absurd (h' μ u v he) (hk rfl)
      · exact hy0 k s hkl
  refine (G.prob_logicalFail_le_of_weight neg_mem_lineDirections hG.dir (lineVal_nonneg hr)
    (lineVal_nonneg hy)
    (fun μ e he => by obtain ⟨k, s, h, -⟩ := hlab μ e he; exact h ▸ hy1 k s)
    (fun μ e he => by obtain ⟨k, s, h, h0⟩ := hlab μ e he; exact h ▸ h0)
    (h := (AddMonoidHom.fst ℤ ℤ).comp (AddMonoidHom.snd ℤ (ℤ × ℤ))) (by cases b <;> decide)
    (d := m + 1) (fun a ha => le_of_eq ?_) (fun b hb => ?_) (by omega) (S := startVertices m T)
    (fun a ha μ e he hae => ?_) hdec hw one_le_two hrate hρ0 hρ1 (K := 5 / 4 * ρ) (fun u => ?_)
    (by positivity) (fun u x hx => ?_)).trans ?_
  · rw [hG.A_eq] at ha
    exact ha
  · rw [hG.B_eq] at hb
    have : b.2.1 = m + 1 := hb
    simp [this]
  · obtain ⟨ht, hY⟩ := hG.box μ e he a hae
    rw [hG.A_eq] at ha
    obtain ⟨t, X, Y⟩ := a
    obtain rfl : X = 0 := ha
    simp only at ht hY
    refine mem_image.2 ⟨(t.toNat, Y.toNat), ?_, ?_⟩
    · refine mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩ <;> simp only <;> omega
    · simp only [Prod.mk.injEq, true_and]
      omega
  · rw [sum_congr rfl fun x hx => by rw [hfac u x hx]]
    exact sum_lineVal_le (g := fun c => c / (ρ + c)) (zero_div _)
      (fun k s => div_nonneg (hc0 k s) (add_nonneg hρ0.le (hc0 k s))) (fun k s => le_rfl)
      hbulk hside u
  · rw [hfac u x hx]
    obtain ⟨k, hk⟩ : ∃ k, x = LineKind.dir b k ∨ x = -LineKind.dir b k := by
      rcases mem_union.1 hx with h | h <;> obtain ⟨k, -, h⟩ := mem_image.1 h
      · exact ⟨k, Or.inl h.symm⟩
      · exact ⟨k, Or.inr h.symm⟩
    rw [lineVal_add _ u hk]
    split_ifs
    · linarith [hc k (decide (x.2.2 = 0 ∧ (u.2.2 = 0 ∨ u.2.2 = m)))]
    · linarith
  · rw [Nat.add_sub_cancel]
    have h1 : 0 < 1 - ρ := by linarith
    calc ((startVertices m T).card : ℝ) * (2 ^ 2 * (5 / 4 * ρ * (ρ ^ m / (1 - ρ))))
        ≤ ((T + 2) * (m + 1) : ℕ) * (2 ^ 2 * (5 / 4 * ρ * (ρ ^ m / (1 - ρ)))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_startVertices_le) (by positivity)
      _ = _ := by push_cast; ring

/-- **The threshold theorem for matching with weights by kinds**, with conditions that do not
contain `ρ` in the sums: the sums of `c / (1 + c)` are at most `ρ`. -/
theorem IsPatchGraph.failProb_le_of_weights' (hG : IsPatchGraph b m T G)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {r y : LineKind → Bool → ℝ}
    (hr : ∀ k s, 0 ≤ r k s) (hy : ∀ k s, 0 ≤ y k s) (hy1 : ∀ k s, y k s ≤ 1)
    (hy0 : ∀ k s, k ≠ .long → 0 < y k s)
    (hlong : (∀ s, 0 < y .long s) ∨ ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e) {ρ : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hc : ∀ k s, r k s / y k s + y k s ≤ ρ / 4)
    (hbulk : bulkSum (fun k s => (r k s / y k s + y k s) / (1 + (r k s / y k s + y k s))) ≤ ρ)
    (hside : sideSum (fun k s => (r k s / y k s + y k s) / (1 + (r k s / y k s + y k s))) ≤ ρ)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost (lineVal b m y))) :
    ComposableFT.failProb dec w ≤ 5 * (T + 2) * (m + 1) * ρ ^ (m + 1) / (1 - ρ) := by
  have hterm : ∀ k s, (r k s / y k s + y k s) / (ρ + (r k s / y k s + y k s)) ≤
      ρ⁻¹ * ((r k s / y k s + y k s) / (1 + (r k s / y k s + y k s))) := by
    intro k s
    have h0 : 0 ≤ r k s / y k s + y k s := add_nonneg (div_nonneg (hr k s) (hy k s)) (hy k s)
    rw [inv_mul_eq_div, div_div]
    exact div_le_div_of_nonneg_left h0 (by positivity) (by nlinarith)
  refine hG.failProb_le_of_weights hw hr hy hy1 hy0 hlong hrate hρ0 hρ1 hc ?_ ?_ hdec
  · have h1 := mul_le_mul_of_nonneg_left hbulk (inv_nonneg.2 hρ0.le)
    rw [inv_mul_cancel₀ hρ0.ne'] at h1
    unfold bulkSum at h1 ⊢
    linarith [hterm .h false, hterm .v false, hterm .s false, hterm .hs false, hterm .vs false,
      hterm .ds false, hterm .long false]
  · have h1 := mul_le_mul_of_nonneg_left hside (inv_nonneg.2 hρ0.le)
    rw [inv_mul_cancel₀ hρ0.ne'] at h1
    unfold sideSum at h1 ⊢
    linarith [hterm .h true, hterm .v false, hterm .s true, hterm .hs true, hterm .vs false,
      hterm .ds false, hterm .long true]

/-- **The threshold theorem for matching with the costs `-log (r k s)`**, where `r k s` is the bound
for the rate of the line: the factors are `c = 2 √r`, the least possible. Let `r k s = a k s p`. If
`2 √(a k s / N) ≤ W k s` for numbers `W k s ≤ 1/4` that satisfy the two conditions, then `1 / N` is
a lower bound for the threshold. -/
theorem IsPatchGraph.failProb_le_of_scaled (hG : IsPatchGraph b m T G)
    (hdir : ∀ μ u v, G.lab μ = some s(u, v) → v - u ∈ directions b)
    {w : Finset ι → ℝ} {q : ι → ℝ} (hw : IsLocalStochastic w q) {r W : LineKind → Bool → ℝ}
    (hr1 : ∀ k s, r k s ≤ 1) (hr0 : ∀ k s, k ≠ .long → 0 < r k s) (hr2 : ∀ s, r .long s = 0)
    (hrate : ∀ e, linkRate G.lab q e ≤ G.boundaryFactor 2 e * lineVal b m r e) {p N : ℝ}
    (hp : 0 < p) (hN : 0 < N) (hpN : p < 1 / N) (hW0 : ∀ k s, 0 ≤ W k s)
    (hW1 : ∀ k s, W k s ≤ 1 / 4) (hW : ∀ k s, r k s ≤ W k s ^ 2 / 4 * (N * p))
    (hbulk : bulkSum (fun k s => W k s / (1 + W k s)) ≤ 1)
    (hside : sideSum (fun k s => W k s / (1 + W k s)) ≤ 1)
    {dec : Decoder P} (hdec : dec.IsMinCost (G.linkCost (lineVal b m r))) :
    ComposableFT.failProb dec w ≤
      5 * (T + 2) * (m + 1) * √(p * N) ^ (m + 1) / (1 - √(p * N)) := by
  have hr : ∀ k s, 0 ≤ r k s := fun k s => by
    by_cases hk : k = .long
    · subst hk; exact (hr2 s).ge
    · exact (hr0 k s hk).le
  have hpN' : p * N < 1 := (lt_div_iff₀ hN).1 hpN
  set ρ := √(p * N) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using hpN')
  have hρ2 : ρ ^ 2 = N * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have hval : lineVal b m (fun k s => √(r k s)) = fun e => √(lineVal b m r e) := by
    funext e
    induction e with
    | _ u v =>
      rw [lineVal_mk, lineVal_mk]
      by_cases h : ∃ k, (v - u = LineKind.dir b k ∨ u - v = LineKind.dir b k) ∧
          (0 ≤ u.2.2 ∧ u.2.2 ≤ m) ∧ 0 ≤ v.2.2 ∧ v.2.2 ≤ m
      · obtain ⟨k, hk, hu, hv⟩ := h
        have hx : v - u = LineKind.dir b k ∨ v - u = -LineKind.dir b k :=
          hk.imp_right fun h => by rw [← h, neg_sub]
        have h1 := lineVal_add (m := m) r u hx
        have h2 := lineVal_add (m := m) (fun k s => √(r k s)) u hx
        rw [add_sub_cancel, ite_eq_left ⟨hu, by simpa using hv⟩] at h1 h2
        exact h2.trans (congrArg _ h1.symm)
      · push Not at h
        rw [sum_eq_zero fun k _ => ite_eq_right fun h' => ?_,
          sum_eq_zero fun k _ => ite_eq_right fun h' => ?_, Real.sqrt_zero]
        all_goals exact absurd h'.2.2.2 (not_le.2 (h k h'.1 h'.2.1 h'.2.2.1))
  have hcost : G.linkCost (lineVal b m fun k s => √(r k s)) =
      fun μ => 1 / 2 * G.linkCost (lineVal b m r) μ := by
    funext μ
    unfold MatchingGraph.linkCost
    cases G.lab μ with
    | none => simp
    | some e =>
      simp only [Option.elim_some, hval, Real.log_sqrt (lineVal_nonneg hr e)]
      ring
  have hc : ∀ k s, r k s / √(r k s) + √(r k s) = 2 * √(r k s) := fun k s => by
    rw [Real.div_sqrt]; ring
  have hterm := fun k s => step_term_le hρ0 (hW0 k s) (hρ2 ▸ hW k s)
  refine hG.failProb_le_of_weights hw hr (y := fun k s => √(r k s)) (fun k s => Real.sqrt_nonneg _)
    (fun k s => Real.sqrt_le_one.2 (hr1 k s)) (fun k s hk => Real.sqrt_pos.2 (hr0 k s hk))
    (Or.inr hdir) hrate hρ0 hρ1 (fun k s => ?_) ?_ ?_ ?_
  · rw [hc]
    have := mul_le_mul_of_nonneg_right (hW1 k s) hρ0.le
    linarith [(hterm k s).1]
  · simp only [hc]
    unfold bulkSum at hbulk ⊢
    linarith [(hterm .h false).2, (hterm .v false).2, (hterm .s false).2, (hterm .hs false).2,
      (hterm .vs false).2, (hterm .ds false).2, (hterm .long false).2]
  · simp only [hc]
    unfold sideSum at hside ⊢
    linarith [(hterm .h true).2, (hterm .v false).2, (hterm .s true).2, (hterm .hs true).2,
      (hterm .vs false).2, (hterm .ds false).2, (hterm .long true).2]
  · rw [hcost]
    exact hdec.const_mul (by norm_num)

end Graph

/-- The bounds for the failure probability tend to zero for the codes of distance `n + 2` with
`n + 2` rounds. -/
theorem tendsto_failureBound {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    Filter.Tendsto (fun n : ℕ => 5 * (((n + 1 : ℕ) : ℝ) + 2) * (((n + 1 : ℕ) : ℝ) + 1) *
      ρ ^ (n + 1 + 1) / (1 - ρ)) Filter.atTop (nhds 0) := by
  have h (k : ℕ) := (tendsto_pow_const_mul_const_pow_of_abs_lt_one k
    (abs_lt.2 ⟨by linarith, hρ1⟩ : |ρ| < 1)).comp (Filter.tendsto_add_atTop_nat 2)
  have h2 := ((h 2).add (h 1)).const_mul (5 / (1 - ρ))
  rw [add_zero, mul_zero] at h2
  refine h2.congr fun n => ?_
  simp only [Function.comp_apply]
  push_cast
  ring

end FowlerCircuit
