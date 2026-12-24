/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.LayeredThreshold
import FTQCLean.FT.FowlerCircuit.VertexWeight
import FTQCLean.FT.FowlerCircuit.WeightedThreshold

/-!
# The matching graph with lines over two rounds

If the measurement of an ancilla reports the wrong eigenstate but leaves the ancilla in the right
one, the outcomes of the check in this round and in the next round are both wrong, because the
outcome of a check is the change of the measured value. The detection events at the times `r` and
`r + 2` are then triggered. This file adds the corresponding lines to the two matching graphs of
the planar surface code and extends the threshold theorem to the larger graphs. In the last round
the new line joins the times `T - 1` and `T`, like the line of a wrong projection.

The additional lines have one weight `- log z`. At every vertex there are at most two of them, so
they add `2 b / (1 + b)` to the sum over the lines at a vertex, with `b = q / z + z` for the rate
`q` of the additional lines. They stay in their column, and every path from the left to the right
boundary still has at least `C + 1` lines.

## Main definitions

* `PlanarCode.LongLine`, `PlanarCode.FullLine`: the additional lines, and all lines.
* `PlanarCode.fullEnds`, `PlanarCode.fullCost`: the ends and the weights of all lines.
* `PlanarCode.IsAdmissibleFull`: the condition for exponentially small failure probabilities.

## Main results

* `PlanarCode.prob_decodingFailure_full_le`: **the threshold theorem for the graph with lines over
  two rounds**, for any distribution of the errors.
* `PlanarCode.isLeastWeightMatching_fullEnds`: a decoder that finds a matching of least weight
  without the additional lines also finds one of least weight in the larger graph, if the weight of
  an additional line is at least twice the weight of a line between successive times.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ}

/-- The additional lines: `(b, r)` joins the times `r` and `r + 2` at the check `b`, and the times
`T - 1` and `T` if `r` is the last round. -/
abbrev LongLine (m C T : ℕ) : Type := ZCheck m C × Fin T

/-- The lines of the larger matching graph. -/
abbrev FullLine (m C T : ℕ) : Type := Line m C T ⊕ LongLine m C T

/-- The ends of the additional lines. -/
def longEnds (x : LongLine m C T) : Vertex m C T × Vertex m C T :=
  (vtx (x.2.castSucc, x.1),
    vtx (⟨min (x.2.val + 2) T, Nat.lt_succ_of_le (min_le_right _ _)⟩, x.1))

/-- The ends of all lines, if `E` gives the ends of the lines of the smaller graph. -/
def fullEnds (E : Line m C T → Vertex m C T × Vertex m C T) :
    FullLine m C T → Vertex m C T × Vertex m C T :=
  Sum.elim E longEnds

/-- The weights of all lines: `- log y` for the lines of the smaller graph, with a number `y` that
depends on the type of the line, and `- log z` for the additional lines. -/
noncomputable def fullCost (y : LineKind → Bool → ℝ) (z : ℝ) : FullLine m C T → ℝ :=
  Sum.elim (fun e => -Real.log (y e.kind e.extreme)) fun _ => -Real.log z

/-! ### The lines at a vertex -/

/-- There are at most two additional lines at every vertex. -/
theorem card_longEnds_le (u : Vertex m C T) :
    (univ.filter fun x : LongLine m C T => (longEnds x).1 = u).card +
      (univ.filter fun x : LongLine m C T => (longEnds x).2 = u).card ≤ 2 := by
  have hu : ∀ {x x' : LongLine m C T} {t t' : Fin (T + 1)}, vtx (t, x.1) = u →
      vtx (t', x'.1) = u → x.1 = x'.1 := by
    intro x x' t t' h h'
    have h1 := h.trans h'.symm
    simp only [vtx, Prod.mk.injEq, Fin.succ_inj, Fin.castSucc_inj] at h1
    exact Prod.ext h1.1 h1.2.1
  have h1 : ∀ x : LongLine m C T, (longEnds x).1 = u → x.2.val = u.2.2.val := fun x h =>
    congrArg (fun v : Vertex m C T => v.2.2.val) h
  have h2 : ∀ x : LongLine m C T, (longEnds x).2 = u → min (x.2.val + 2) T = u.2.2.val :=
    fun x h => congrArg (fun v : Vertex m C T => v.2.2.val) h
  by_cases ht : u.2.2.val = T
  · have h3 : (univ.filter fun x : LongLine m C T => (longEnds x).1 = u) = ∅ :=
      filter_eq_empty_iff.2 fun x _ h => by
        have h4 := h1 x h
        have h5 := x.2.isLt
        omega
    have h4 : (univ.filter fun x : LongLine m C T => (longEnds x).2 = u).card ≤
        ({T - 2, T - 1} : Finset ℕ).card := by
      refine card_le_card_of_injOn (fun x => x.2.val) (fun x hx => ?_) fun x hx x' hx' h => ?_
      · have h5 := h2 x (mem_filter.1 (mem_coe.1 hx)).2
        have h6 := x.2.isLt
        simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
      · exact Prod.ext (hu (mem_filter.1 (mem_coe.1 hx)).2 (mem_filter.1 (mem_coe.1 hx')).2)
          (Fin.ext h)
    rw [h3, card_empty, zero_add]
    exact h4.trans card_le_two
  · refine add_le_add (b := 1) (d := 1) (card_le_one.2 fun x hx x' hx' => ?_)
      (card_le_one.2 fun x hx x' hx' => ?_)
    · have hx := (mem_filter.1 hx).2
      have hx' := (mem_filter.1 hx').2
      exact Prod.ext (hu hx hx') (Fin.ext ((h1 x hx).trans (h1 x' hx').symm))
    · have hx := (mem_filter.1 hx).2
      have hx' := (mem_filter.1 hx').2
      have h5 := h2 x hx
      have h6 := h2 x' hx'
      have h7 := u.2.2.isLt
      exact Prod.ext (hu hx hx') (Fin.ext (by omega))

/-- **The total weight of the lines at any vertex of the larger graph.** -/
theorem sum_stepsFrom_fullEnds_le {E : Line m C T → Vertex m C T × Vertex m C T}
    {φ : Line m C T → ℝ} (hφ : ∀ e, 0 ≤ φ e) {β K : ℝ} (hβ : 0 ≤ β) (u : Vertex m C T)
    (h : ∑ p ∈ Fowler.stepsFrom E u, φ p.1 ≤ K) :
    ∑ p ∈ Fowler.stepsFrom (fullEnds E) u, Sum.elim φ (fun _ => β) p.1 ≤ K + 2 * β := by
  have h1 : Fowler.stepsFrom (fullEnds E) u ⊆
      (Fowler.stepsFrom E u).image (fun p => ((Sum.inl p.1 : FullLine m C T), p.2)) ∪
        (Fowler.stepsFrom longEnds u).image fun p => ((Sum.inr p.1 : FullLine m C T), p.2) := by
    rintro ⟨e | x, v⟩ hp
    · exact mem_union_left _ (mem_image.2 ⟨(e, v), mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hp).2⟩, rfl⟩)
    · exact mem_union_right _ (mem_image.2 ⟨(x, v), mem_filter.2 ⟨mem_univ _,
        (mem_filter.1 hp).2⟩, rfl⟩)
  have h0 : ∀ e : FullLine m C T, 0 ≤ Sum.elim φ (fun _ => β) e := by
    rintro (e | x)
    exacts [hφ e, hβ]
  have h2 : ∑ p ∈ Fowler.stepsFrom (longEnds (m := m) (C := C) (T := T)) u, β ≤ 2 * β := by
    refine (Fowler.sum_stepsFrom_le u (φ := fun _ => β) fun _ => hβ).trans ?_
    rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, ← add_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_longEnds_le u) hβ
  refine (sum_le_sum_of_subset_of_nonneg h1 fun p _ _ => h0 p.1).trans ?_
  have h3 := sum_union_inter
    (s₁ := (Fowler.stepsFrom E u).image fun p => ((Sum.inl p.1 : FullLine m C T), p.2))
    (s₂ := (Fowler.stepsFrom longEnds u).image fun p => ((Sum.inr p.1 : FullLine m C T), p.2))
    (f := fun p => Sum.elim φ (fun _ => β) p.1)
  have h4 := sum_nonneg fun p (_ : p ∈
    (Fowler.stepsFrom E u).image (fun p => ((Sum.inl p.1 : FullLine m C T), p.2)) ∩
      (Fowler.stepsFrom longEnds u).image fun p => ((Sum.inr p.1 : FullLine m C T), p.2)) => h0 p.1
  rw [sum_image fun p _ p' _ h => by
      simp only [Prod.mk.injEq, Sum.inl.injEq] at h; exact Prod.ext h.1 h.2,
    sum_image fun p _ p' _ h => by
      simp only [Prod.mk.injEq, Sum.inr.injEq] at h; exact Prod.ext h.1 h.2] at h3
  simp only [Sum.elim_inl, Sum.elim_inr] at h3
  linarith

/-- A path from the left to the right boundary of the larger graph has at least `C + 1` lines. -/
theorem le_of_isCrossing_fullEnds {E : Line m C T → Vertex m C T × Vertex m C T}
    (hE : E = ends ∨ E = endsX) {k : ℕ} {v : Fin (k + 1) → Vertex m C T}
    {e : Fin k → FullLine m C T} (h : Fowler.IsCrossing (fullEnds E) IsLeft IsRight v e) :
    C + 1 ≤ k := by
  have h1 : ∀ l : FullLine m C T, (fullEnds E l).2.2.1.val ≤ (fullEnds E l).1.2.1.val + 1 ∧
      (fullEnds E l).1.2.1.val ≤ (fullEnds E l).2.2.1.val + 1 := by
    rintro (l | x)
    · rcases hE with rfl | rfl <;> cases l <;>
        simp only [fullEnds, Sum.elim_inl, endsX, ends, Fin.val_castSucc, Fin.val_succ] <;> omega
    · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  have hstep : ∀ i : Fin k, (v i.succ).2.1.val ≤ (v i.castSucc).2.1.val + 1 := by
    intro i
    rcases Sym2.eq_iff.1 (h.step i) with ⟨h2, h3⟩ | ⟨h2, h3⟩
    · rw [← h2, ← h3]
      exact (h1 _).1
    · rw [← h2, ← h3]
      exact (h1 _).2
  have key : ∀ j : ℕ, ∀ hj : j < k + 1, (v ⟨j, hj⟩).2.1.val ≤ j := by
    intro j
    induction j with
    | zero => exact fun _ => (congrArg Fin.val h.left_first).le
    | succ j ih => exact fun hj => (hstep ⟨j, by omega⟩).trans (Nat.succ_le_succ (ih (by omega)))
  have h4 := key k (by omega)
  have h5 : (v (Fin.last k)).2.1.val = C + 1 := congrArg Fin.val h.right_last
  change (v (Fin.last k)).2.1.val ≤ k at h4
  omega

/-! ### The threshold theorem -/

/-- The contribution of a line of rate `r` and weight `- log y` to the sum over the paths. -/
noncomputable def lineTerm (r y : ℝ) : ℝ := (r / y + y) / (1 + (r / y + y))

theorem lineTerm_nonneg {r y : ℝ} (hr : 0 ≤ r) (hy : 0 < y) : 0 ≤ lineTerm r y := by
  unfold lineTerm
  positivity

/-- **The condition for exponentially small failure probabilities**: the lines of type `k` have
rates at most `R k x` and weights `- log (y k x)`, the additional lines have rate at most `q` and
weight `- log z`, and the sum over the lines at every vertex is at most `G < 1`. -/
structure IsAdmissibleFull (R y : LineKind → Bool → ℝ) (q z G : ℝ) : Prop where
  /-- The numbers `y` are positive. -/
  pos : ∀ k x, 0 < y k x
  /-- The weights `- log y` are not negative. -/
  le_one : ∀ k x, y k x ≤ 1
  /-- The number `z` is positive. -/
  long_pos : 0 < z
  /-- The rates are not negative. -/
  nonneg : ∀ k x, 0 ≤ R k x
  /-- The rate of the additional lines is not negative. -/
  long_nonneg : 0 ≤ q
  /-- Every line contributes a factor of at most one to the weight of a path. -/
  cost_le_one : ∀ k x, R k x / y k x + y k x ≤ 1
  /-- Every additional line contributes a factor of at most one to the weight of a path. -/
  long_cost_le_one : q / z + z ≤ 1
  /-- The growth rate is less than one. -/
  lt_one : G < 1
  /-- The sum over the lines at a vertex in the middle. -/
  bulk : bulkSum (fun k x => lineTerm (R k x) (y k x)) + 2 * lineTerm q z ≤ G
  /-- The sum over the lines at a vertex in the first or in the last row. -/
  edge : edgeSum (fun k x => lineTerm (R k x) (y k x)) + 2 * lineTerm q z ≤ G

/-- **The threshold theorem for the matching graph with lines over two rounds.** The errors `Φ` are
distributed according to `ν`, the error `μ` has rate `ρ μ` and triggers the detection events at the
ends of the line `f μ`. The rates of the errors on a line of type `k` sum to at most `R k x`, and to
at most four times this number at the boundary, and those of the errors on an additional line to at
most `q`. Under the condition `IsAdmissibleFull` a decoder that finds a matching of least weight
fails with probability at most `32 (m + 1) (T + 1) G ^ (C + 1) / (1 - G)`. -/
theorem prob_decodingFailure_full_le {D Fault : Type*} [Fintype Fault] [DecidableEq Fault]
    {R y : LineKind → Bool → ℝ} {q z G : ℝ} (hW : IsAdmissibleFull R y q z G)
    {E : Line m C T → Vertex m C T × Vertex m C T} (hE : E = ends ∨ E = endsX)
    {vt : D → Vertex m C T} (hcov : ∀ v, IsLeft v ∨ IsRight v ∨ ∃ d, vt d = v)
    (hl : ∀ d, ¬ IsLeft (vt d)) (hr : ∀ d, ¬ IsRight (vt d))
    {ν : Finset Fault → ℝ} {ρ : Fault → ℝ} (hν : IsLocalStochastic ν ρ) (hρ : ∀ μ, 0 ≤ ρ μ)
    {f : Fault → Option (FullLine m C T)}
    (hf : ∀ e : Line m C T, (Fowler.IsInterior E IsLeft IsRight e →
        ∑ μ with f μ = some (Sum.inl e), ρ μ ≤ R e.kind e.extreme) ∧
      ∑ μ with f μ = some (Sum.inl e), ρ μ ≤ 4 * R e.kind e.extreme)
    (hlong : ∀ x : LongLine m C T, ∑ μ with f μ = some (Sum.inr x), ρ μ ≤ q)
    {dec : (D → F2) → Finset (FullLine m C T)}
    (hdec : Fowler.IsLeastWeightMatching (fullEnds E) vt (fullCost y z) dec)
    (fails : Finset Fault → Prop) [DecidablePred fails]
    (hfails : ∀ Φ, fails Φ →
      Fowler.leftParity (fullEnds E) IsLeft
          (dec (Fowler.lineSyndrome (fullEnds E) vt (Fowler.oddLines f Φ))) ≠
        Fowler.leftParity (fullEnds E) IsLeft (Fowler.oddLines f Φ)) :
    ∑ Φ with fails Φ, ν Φ ≤ 32 * ((m + 1) * (T + 1)) * G ^ (C + 1) / (1 - G) := by
  have hterm : ∀ k x, 0 ≤ lineTerm (R k x) (y k x) := fun k x =>
    lineTerm_nonneg (hW.nonneg k x) (hW.pos k x)
  have hlt : 0 ≤ lineTerm q z := lineTerm_nonneg hW.long_nonneg hW.long_pos
  have hG0 : 0 ≤ G := by
    refine le_trans ?_ hW.bulk
    unfold bulkSum
    linarith [hterm .h false, hterm .v false, hterm .s false, hterm .hs false, hterm .vs false,
      hterm .ds false]
  have hz1 : z ≤ 1 := by
    have h := div_nonneg hW.long_nonneg hW.long_pos.le
    linarith [hW.long_cost_le_one]
  have h := Fowler.prob_decodingFailure_le (ends := fullEnds E) (vtx := vt) (left := IsLeft)
    (right := IsRight) (f := f) (κ := 4) (L := C + 1) (G := G)
    (r := Sum.elim (fun e => R e.kind e.extreme) fun _ => q)
    (y := Sum.elim (fun e => y e.kind e.extreme) fun _ => z) hν hρ
    (by rintro (e | x); exacts [hW.pos _ _, hW.long_pos])
    (by rintro (e | x); exacts [hW.le_one _ _, hz1])
    (dec := dec) (by convert hdec using 1; funext e; rcases e with e | x <;> rfl) hcov hl hr
    (by rintro (e | x); exacts [hW.nonneg _ _, hW.long_nonneg])
    (by rintro (e | x) he; exacts [(hf e).1 he, hlong x]) (by norm_num)
    (by
      rintro (e | x)
      · exact (hf e).2
      · refine (hlong x).trans ?_
        change q ≤ 4 * q
        linarith [hW.long_nonneg])
    (by rintro (e | x); exacts [hW.cost_le_one _ _, hW.long_cost_le_one]) hW.lt_one
    (fun u => by
      have h1 := sum_stepsFrom_fullEnds_le (E := E)
        (φ := fun e => lineTerm (R e.kind e.extreme) (y e.kind e.extreme))
        (fun e => hterm _ _) hlt u (K := G - 2 * lineTerm q z)
        (sum_stepsFrom_le_max hE (φ := fun k x => lineTerm (R k x) (y k x)) hterm
          (by linarith [hW.bulk]) (by linarith [hW.edge]) u)
      rw [sub_add_cancel] at h1
      refine le_trans (le_of_eq (sum_congr rfl ?_)) h1
      rintro ⟨e | x, v⟩ _ <;> rfl)
    (fun n v e hc => le_of_isCrossing_fullEnds hE hc.toIsCrossing)
    fails (fun Φ hΦ => ⟨_, Fowler.oddLines_subset_hitLines f Φ, hfails Φ hΦ⟩)
  refine h.trans ?_
  have h1 : 0 < 1 - G := by linarith [hW.lt_one]
  have h2 : (0 : ℝ) ≤ G ^ (C + 1) := pow_nonneg hG0 _
  rw [div_le_div_iff_of_pos_right h1]
  refine mul_le_mul_of_nonneg_right ?_ h2
  have h3 := card_isLeft_le (m := m) (C := C) (T := T)
  linarith

/-! ### Decoders that do not use the additional lines -/

/-- **The ends of an additional line** are those of the two lines between successive times that
follow each other, or of the last line. -/
theorem lineInc_longLine {E : Line m C T → Vertex m C T × Vertex m C T} (hE : E = ends ∨ E = endsX)
    (b : ZCheck m C) (r : Fin T) (v : Vertex m C T) :
    Fowler.lineInc (fullEnds E) (Sum.inr (b, r)) v =
      Fowler.lineInc E (.s b.1 b.2 r) v +
        if h : r.val + 1 < T then Fowler.lineInc E (.s b.1 b.2 ⟨r.val + 1, h⟩) v else 0 := by
  have hs : ∀ t : Fin T, E (.s b.1 b.2 t) = (vtx (t.castSucc, b), vtx (t.succ, b)) := fun t => by
    rcases hE with rfl | rfl <;> rfl
  have hc : ∀ x : F2, x + x = 0 := CharTwo.add_self_eq_zero
  let F : Vertex m C T → F2 := fun w => if w = v then 1 else 0
  have h1 : ∀ e, Fowler.lineInc E e v = F (E e).1 + F (E e).2 := fun _ => rfl
  have h2 : Fowler.lineInc (fullEnds E) (Sum.inr (b, r)) v = F (vtx (r.castSucc, b)) +
      F (vtx (⟨min (r.val + 2) T, Nat.lt_succ_of_le (min_le_right _ _)⟩, b)) := rfl
  rw [h2, h1, hs]
  by_cases h : r.val + 1 < T
  · have h3 : (⟨min (r.val + 2) T, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (T + 1)) =
        (⟨r.val + 1, h⟩ : Fin T).succ := Fin.ext (by simp only [Fin.val_succ]; omega)
    have h4 : (⟨r.val + 1, h⟩ : Fin T).castSucc = r.succ := rfl
    rw [dite_eq_left h, h1, hs, h3, h4, add_assoc, ← add_assoc (F (vtx (r.succ, b))), hc, zero_add]
  · have h3 : (⟨min (r.val + 2) T, Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (T + 1)) =
        r.succ := Fin.ext (by have := r.isLt; simp only [Fin.val_succ]; omega)
    rw [dite_eq_right h, h3, add_zero]

/-- **A decoder without the additional lines.** If a decoder finds matchings of least weight in the
smaller graph, and the weight of an additional line is at least twice the weight of every line
between successive times, then it finds matchings of least weight in the larger graph. -/
theorem isLeastWeightMatching_fullEnds {D : Type*}
    {E : Line m C T → Vertex m C T × Vertex m C T} (hE : E = ends ∨ E = endsX)
    {vt : D → Vertex m C T} {y : LineKind → Bool → ℝ} (hy0 : ∀ k x, 0 < y k x)
    (hy1 : ∀ k x, y k x ≤ 1) {z : ℝ} (hz : 0 < z) (hzy : ∀ x, z ≤ y .s x ^ 2)
    {dec : (D → F2) → Finset (Line m C T)}
    (hdec : Fowler.IsLeastWeightMatching E vt (fun e => -Real.log (y e.kind e.extreme)) dec) :
    Fowler.IsLeastWeightMatching (fullEnds E) vt (fullCost y z)
      fun s => (dec s).map Function.Embedding.inl := by
  have hc : ∀ x : F2, x + x = 0 := CharTwo.add_self_eq_zero
  have hw : ∀ e : Line m C T, 0 ≤ -Real.log (y e.kind e.extreme) := fun e =>
    neg_nonneg.2 (Real.log_nonpos (hy0 _ _).le (hy1 _ _))
  -- adding a line to a set, or removing it from the set
  have toggle : ∀ (A : Finset (Line m C T)) (e : Line m C T), ∃ A' : Finset (Line m C T),
      (∀ d, Fowler.lineSyndrome E vt A' d =
        Fowler.lineSyndrome E vt A d + Fowler.lineInc E e (vt d)) ∧
      ∑ l ∈ A', -Real.log (y l.kind l.extreme) ≤
        ∑ l ∈ A, -Real.log (y l.kind l.extreme) + -Real.log (y e.kind e.extreme) := by
    intro A e
    by_cases he : e ∈ A
    · refine ⟨A.erase e, fun d => ?_, ?_⟩
      · rw [Fowler.lineSyndrome, Fowler.lineSyndrome, ← sum_erase_add A _ he, add_assoc, hc,
          add_zero]
      · rw [← sum_erase_add A _ he]
        linarith [hw e]
    · refine ⟨insert e A, fun d => ?_, ?_⟩
      · rw [Fowler.lineSyndrome, Fowler.lineSyndrome, sum_insert he, add_comm]
      · rw [sum_insert he, add_comm]
  have key : ∀ B : Finset (FullLine m C T), ∃ A : Finset (Line m C T),
      Fowler.lineSyndrome E vt A = Fowler.lineSyndrome (fullEnds E) vt B ∧
      ∑ l ∈ A, -Real.log (y l.kind l.extreme) ≤ ∑ l ∈ B, fullCost y z l := by
    intro B
    induction B using Finset.induction_on with
    | empty => exact ⟨∅, rfl, le_rfl⟩
    | insert x B hx ih =>
      obtain ⟨A, h1, h2⟩ := ih
      have h3 : ∀ d, Fowler.lineSyndrome (fullEnds E) vt (insert x B) d =
          Fowler.lineSyndrome E vt A d + Fowler.lineInc (fullEnds E) x (vt d) := fun d => by
        rw [h1, Fowler.lineSyndrome, Fowler.lineSyndrome, sum_insert hx, add_comm]
      rw [sum_insert hx]
      rcases x with e | ⟨b, r⟩
      · obtain ⟨A', h4, h5⟩ := toggle A e
        refine ⟨A', funext fun d => (h4 d).trans (h3 d).symm, h5.trans ?_⟩
        change _ ≤ -Real.log (y e.kind e.extreme) + _
        linarith
      · obtain ⟨A', h4, h5⟩ := toggle A (.s b.1 b.2 r)
        have h6 : 2 * -Real.log (y .s (decide (b.1.val = 0 ∨ b.1.val = m))) ≤ -Real.log z := by
          have h7 := Real.log_le_log hz (hzy (decide (b.1.val = 0 ∨ b.1.val = m)))
          rw [Real.log_pow] at h7
          push_cast at h7
          linarith
        have h8 := hw (.s b.1 b.2 r)
        by_cases h : r.val + 1 < T
        · obtain ⟨A'', h9, h10⟩ := toggle A' (.s b.1 b.2 ⟨r.val + 1, h⟩)
          refine ⟨A'', funext fun d => ?_, ?_⟩
          · rw [h9, h4, h3, lineInc_longLine hE, dite_eq_left h, add_assoc]
          · change _ ≤ _ + -Real.log (y .s (decide (b.1.val = 0 ∨ b.1.val = m))) at h5 h10
            change _ ≤ -Real.log z + _
            linarith
        · refine ⟨A', funext fun d => ?_, ?_⟩
          · rw [h4, h3, lineInc_longLine hE, dite_eq_right h, add_zero]
          · change _ ≤ _ + -Real.log (y .s (decide (b.1.val = 0 ∨ b.1.val = m))) at h5
            change 0 ≤ -Real.log (y .s (decide (b.1.val = 0 ∨ b.1.val = m))) at h8
            change _ ≤ -Real.log z + _
            linarith
  have hsyn : ∀ A : Finset (Line m C T), Fowler.lineSyndrome (fullEnds E) vt
      (A.map Function.Embedding.inl) = Fowler.lineSyndrome E vt A := fun A => funext fun d => by
    rw [Fowler.lineSyndrome, sum_map]
    rfl
  intro B
  obtain ⟨A, h1, h2⟩ := key B
  obtain ⟨h3, h4⟩ := hdec A
  rw [h1] at h3 h4
  refine ⟨(hsyn _).trans h3, le_trans (le_of_eq ?_) (h4.trans h2)⟩
  rw [sum_map]
  rfl

/-- The lines found by a decoder without the additional lines have the same parity on the left
boundary in both graphs. -/
theorem leftParity_map_inl (E : Line m C T → Vertex m C T × Vertex m C T)
    (A : Finset (Line m C T)) :
    Fowler.leftParity (fullEnds E) IsLeft (A.map Function.Embedding.inl) =
      Fowler.leftParity E IsLeft A := by
  rw [Fowler.leftParity, sum_map]
  rfl

end PlanarCode
