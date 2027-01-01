/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SeamRates

/-!
# Separate rounds, merge, and separate rounds: the measured basis

The checks of the measured basis `a ≠ b` in `seamCircuit`. The checks on the seam exist only during
the merge. So the vertices of the seam at the times `t ≤ t₁` and `t ≥ t₂` are boundary vertices of
the matching graph: the first ones are the **past** of the seam, where the outcome of the joint
measurement is read, and the last ones its **future**.

* `windowFail_le`: the failure probabilities of the logical operators of the two patches and of the
  outcome.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {a b : CheckBasis} {k t₁ t₂ : ℕ}

/-- **The detectors of the measured basis**: those of the memory experiment, without the checks on
the seam up to the start and from the end of the merge. -/
abbrev WindowDet (m T k t₁ t₂ : ℕ) : Type :=
  {d : Det m T // ¬ (d.2.1.val = k ∧ (d.1.val ≤ t₁ ∨ t₂ ≤ d.1.val))}

/-- The past of the seam. -/
def seamPast (k t₁ : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.2.1 = k + 1 ∧ v.1 ≤ t₁}

/-- The part of the boundary on which an observable is read: the sides of the two patches, and the
past of the seam for the outcome. -/
def windowSet (m k t₁ : ℕ) (j : Fin 3) : Set (ℤ × ℤ × ℤ) :=
  ![boundaryA, boundaryB m, seamPast k t₁] j

/-- All boundary vertices. -/
def windowBoundary (m k t₁ t₂ : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | v.2.1 = 0 ∨ v.2.1 = m + 1 ∨ (v.2.1 = k + 1 ∧ (v.1 ≤ t₁ ∨ (t₂ : ℤ) ≤ v.1))}

open Classical in
/-- **The decoding problem of the measured basis.** A fault flips the detectors and the observables
at the ends of its link. The observables are the logical operators of the two patches (`0`, `1`) and
the outcome of the joint measurement (`2`). -/
noncomputable def windowProblem (a b : CheckBasis) (m T k t₁ t₂ : ℕ) :
    DistProblem (WindowDet m T k t₁ t₂) (Fin 3) (seamCircuit b m T k t₁ t₂).Mech where
  H := of fun d μ => (seamLab b m T k t₁ t₂ a μ).elim 0 (Sym2.incidence {detPos d.val})
  L := of fun j μ => (seamLab b m T k t₁ t₂ a μ).elim 0 (Sym2.incidence (windowSet m k t₁ j))

/-- The decoding problem with only the observable `j`. -/
noncomputable def windowPart (a b : CheckBasis) (m T k t₁ t₂ : ℕ) (j : Fin 3) :
    DistProblem (WindowDet m T k t₁ t₂) (Fin 1) (seamCircuit b m T k t₁ t₂).Mech where
  H := (windowProblem a b m T k t₁ t₂).H
  L _ := (windowProblem a b m T k t₁ t₂).L j

theorem mem_box_of_seamLab {μ : (seamCircuit b m T k t₁ t₂).Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (h : seamLab b m T k t₁ t₂ a μ = some e) {x : ℤ × ℤ × ℤ} (hx : x ∈ e) :
    (0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧ 0 ≤ x.2.2 ∧ x.2.2 ≤ m := by
  obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 h
  exact mem_box_of_link he hx

theorem windowSet_subset (j : Fin 3) : windowSet m k t₁ j ⊆ windowBoundary m k t₁ t₂ := by
  intro v hv
  fin_cases j
  · exact Or.inl hv
  · exact Or.inr (Or.inl hv)
  · exact Or.inr (Or.inr ⟨hv.1, Or.inl hv.2⟩)

/-- **The matching graph of the measured basis** for the observable `j`. -/
noncomputable def windowGraph (a b : CheckBasis) (m T k t₁ t₂ : ℕ) (j : Fin 3) :
    MatchingGraph (windowPart a b m T k t₁ t₂ j) (ℤ × ℤ × ℤ) where
  pos d := detPos d.val
  A := windowSet m k t₁ j
  B := windowBoundary m k t₁ t₂ \ windowSet m k t₁ j
  lab := seamLab b m T k t₁ t₂ a
  H_eq d μ := by
    classical
    change (seamLab b m T k t₁ t₂ a μ).elim 0 _ = _
    congr!
  L_eq o μ := by
    classical
    change (seamLab b m T k t₁ t₂ a μ).elim 0 _ = _
    congr!
  interior μ e he x hx hA hB := by
    have hno : x ∉ windowBoundary m k t₁ t₂ := fun h => hB ⟨h, hA⟩
    obtain ⟨h1, h2, h3⟩ := mem_box_of_seamLab he hx
    obtain ⟨d, hd⟩ := exists_detPos h1 h2 h3 (fun h => hno (Or.inl h))
      fun h => hno (Or.inr (Or.inl h))
    refine ⟨⟨d, fun h => hno (Or.inr (Or.inr ?_))⟩, hd⟩
    rw [← hd]
    simp only [detPos]
    omega
  pos_notMem d := by
    have h2 := d.property
    have h3 := d.val.2.1.isLt
    have h5 : detPos d.val ∉ windowBoundary m k t₁ t₂ := by
      simp only [detPos, windowBoundary, Set.mem_ofPred_eq]
      omega
    rintro (h | h)
    · exact h5 (windowSet_subset j h)
    · exact h5 h.1

/-- A matching decoder, with the costs of the memory experiment. -/
def IsWindowDecoder (p : ℝ) (dec : Decoder (windowProblem a b m T k t₁ t₂)) : Prop :=
  dec.IsMinCost fun μ => (seamLab b m T k t₁ t₂ a μ).elim 0 fun e => -Real.log (lineRate a m p p e)

theorem exists_isWindowDecoder (p : ℝ) :
    ∃ dec : Decoder (windowProblem a b m T k t₁ t₂), IsWindowDecoder p dec :=
  ⟨_, (windowProblem a b m T k t₁ t₂).isMinCost_minCostDecoder _⟩

/-! ### Rates -/

/-- Coordinates of the ends of a link, for a given basis. -/
local macro "link_coords" "at" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [link_h_eq_some, link_v_eq_some, link_za_eq_some, link_xa_Z_eq_some,
    link_xa_X_eq_some, lag, Nat.reduceSub, Nat.reduceAdd, Sym2.eq_iff, Prod.mk.injEq] at $hs*)

/-- A link with an additional rate has an end on the seam before or after the merge, and none on a
side of the patches. -/
theorem IsExtraWire.mem_seam_boundary (hab : a ≠ b) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) {n : ℕ}
    {q : Qubit m T} (h : IsExtraWire a b k t₁ t₂ n q) {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : link a (n + 1) q = some e) :
    (∃ x ∈ e, x.2.1 = k + 1 ∧ (x.1 ≤ t₁ ∨ (t₂ : ℤ) ≤ x.1)) ∧
      ∀ x ∈ e, x.2.1 ≠ 0 ∧ x.2.1 ≠ m + 1 := by
  induction e with
  | _ u v =>
    suffices h : ((u.2.1 = k + 1 ∧ (u.1 ≤ t₁ ∨ (t₂ : ℤ) ≤ u.1)) ∨
        (v.2.1 = k + 1 ∧ (v.1 ≤ t₁ ∨ (t₂ : ℤ) ≤ v.1))) ∧
        (u.2.1 ≠ 0 ∧ u.2.1 ≠ m + 1) ∧ v.2.1 ≠ 0 ∧ v.2.1 ≠ m + 1 by
      refine ⟨h.1.elim (fun h1 => ⟨u, Sym2.mem_mk_left u v, h1⟩)
        fun h1 => ⟨v, Sym2.mem_mk_right u v, h1⟩, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact h.2.1
      · exact h.2.2
    obtain ⟨u₁, u₂, u₃⟩ := u
    obtain ⟨v₁, v₂, v₃⟩ := v
    cases a <;> cases b <;> try exact absurd rfl hab
    all_goals
      cases q <;> simp only [IsExtraWire, lag, ite_false, reduceCtorEq] at h <;>
        link_coords at he <;> simp only <;> omega

theorem lineRate_ge {p : ℝ} (hp : 0 ≤ p) {n : ℕ} {q : Qubit m T} {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : link a n q = some e) : 8 * p / 15 ≤ lineRate a m p p e := by
  induction e with
  | _ u v =>
    have hu := (mem_box_of_link he (Sym2.mem_mk_left u v)).2.2
    have hv := (mem_box_of_link he (Sym2.mem_mk_right u v)).2.2
    rw [lineRate_mk]
    unfold dirRate
    split_ifs <;> first | linarith | (exfalso; tauto)

/-- **The rates of the links in the measured basis**: at most the bounds of the memory experiment,
times two at the boundary. -/
theorem window_rate_le (hab : a ≠ b) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) (ht : t₁ < t₂)
    (j : Fin 3) {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (windowGraph a b m T k t₁ t₂ j).lab
      ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)) e ≤
        (windowGraph a b m T k t₁ t₂ j).boundaryFactor 2 e * lineRate a m p p e := by
  have hrate := rate_le (b := a) (T := T) hp hp (by omega : 1 ≤ m) e
  have h0 := lineRate_nonneg (b := a) (m := m) hp hp e
  -- the boundary of the graph
  have hbd : ∀ x ∈ e, x ∈ windowBoundary m k t₁ t₂ →
      (windowGraph a b m T k t₁ t₂ j).boundaryFactor 2 e = 2 := by
    intro x hx hxb
    unfold MatchingGraph.boundaryFactor
    refine ite_eq_left ⟨x, hx, ?_⟩
    by_cases hA : x ∈ windowSet m k t₁ j
    · exact Or.inl hA
    · exact Or.inr ⟨hxb, hA⟩
  have h1 : 1 ≤ (windowGraph a b m T k t₁ t₂ j).boundaryFactor 2 e := by
    unfold MatchingGraph.boundaryFactor
    split_ifs <;> norm_num
  by_cases h : ∃ n, ∃ q : Qubit m T, IsExtraWire a b k t₁ t₂ n q ∧ link a (n + 1) q = some e
  · obtain ⟨n, q, hw, hl⟩ := h
    obtain ⟨⟨x, hx, hx1⟩, hside⟩ := hw.mem_seam_boundary hab hk1 hk2 hl
    rw [hbd x hx (Or.inr (Or.inr hx1))]
    have h2 : (matchingGraph a m T).boundaryFactor 2 e = 1 := by
      unfold MatchingGraph.boundaryFactor
      refine ite_eq_right ?_
      rintro ⟨y, hy, hy1 | hy1⟩
      · exact (hside y hy).1 hy1
      · exact (hside y hy).2 hy1
    rw [h2, one_mul] at hrate
    have h3 := linkRate_seamLab_le (a := a) (b := b) (m := m) (T := T) (k := k) ht hp (e := e)
      (x := 6) (by norm_num) fun n q _ _ => by
        unfold wireBoost
        split <;> (try split_ifs) <;> norm_num
    have h4 := lineRate_ge hp hl
    refine h3.trans ?_
    linarith
  · push Not at h
    have h3 := linkRate_seamLab_le (a := a) (b := b) (m := m) (T := T) (k := k) ht hp (e := e)
      (x := 0) le_rfl fun n q hw hl => absurd hl (h n q hw)
    refine h3.trans ?_
    rw [zero_mul, zero_div, add_zero]
    refine hrate.trans (mul_le_mul_of_nonneg_right ?_ h0)
    unfold MatchingGraph.boundaryFactor
    split_ifs with h4 h5 h5
    · exact le_rfl
    · obtain ⟨y, hy, hy1⟩ := h4
      refine absurd ⟨y, hy, ?_⟩ h5
      have h6 : y ∈ windowBoundary m k t₁ t₂ := hy1.elim Or.inl fun h => Or.inr (Or.inl h)
      by_cases hA : y ∈ windowSet m k t₁ j
      · exact Or.inl hA
      · exact Or.inr ⟨h6, hA⟩
    · exact one_le_two
    · exact le_rfl

/-! ### Failure probabilities -/

/-- Every link has one of the twelve directions. -/
theorem seam_sub_mem_directions_of_link {n : ℕ} {q : Qubit m T} {u v : ℤ × ℤ × ℤ}
    (h : link a n q = some s(u, v)) : v - u ∈ directions a := by
  have key : ∀ x y : ℤ × ℤ × ℤ, y - x ∈ directions a → s(x, y) = s(u, v) →
      v - u ∈ directions a := by
    intro x y hxy he
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hxy
    · exact neg_sub y x ▸ neg_mem_directions _ hxy
  have hd : ∀ x ∈ ({(0, 1, 0), (1, 1, 0), (0, 0, 1), (1, 0, 1), (1, 0, 0)} : Finset (ℤ × ℤ × ℤ)),
      x ∈ directions a := by cases a <;> decide
  have hl := lag_mem a
  cases q with
  | h X Y =>
    refine key _ _ (hd _ ?_) (link_h_eq_some.1 h).2
    rcases (by omega : (n + (7 - lag a)) / 8 = (n + lag a) / 8 ∨
      (n + (7 - lag a)) / 8 = (n + lag a) / 8 + 1) with h | h <;> simp [h]
  | v i Y =>
    refine key _ _ (hd _ ?_) (link_v_eq_some.1 h).2
    rcases (by omega : (n + (2 + lag a)) / 8 = (n + (5 - lag a)) / 8 ∨
      (n + (2 + lag a)) / 8 = (n + (5 - lag a)) / 8 + 1) with h | h <;> simp [h]
  | za r i Y => exact key _ _ (hd _ (by simp [Prod.ext_iff])) (link_za_eq_some.1 h).2
  | xa r X Y =>
    cases a
    · rcases link_xa_X_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact key _ _ (by simp [directions, positiveDirections, orient]) h
    · rcases link_xa_Z_eq_some.1 h with ⟨-, h⟩ | ⟨-, h⟩ | ⟨-, h⟩ <;>
        exact key _ _ (by simp [directions, positiveDirections, orient]) h

theorem sub_mem_directions_of_seamLab {μ : (seamCircuit b m T k t₁ t₂).Mech} {u v : ℤ × ℤ × ℤ}
    (h : seamLab b m T k t₁ t₂ a μ = some s(u, v)) : v - u ∈ directions a := by
  obtain ⟨w, -, h⟩ := Option.bind_eq_some_iff.1 h
  exact seam_sub_mem_directions_of_link h

/-- The boundary vertices on which the observable `j` is read. -/
def windowVertices (m T t₁ k : ℕ) (j : Fin 3) : Finset (ℤ × ℤ × ℤ) :=
  ![startVertices m T,
    (range (T + 2) ×ˢ range (m + 1)).image fun a => ((a.1 : ℤ), m + 1, (a.2 : ℤ)),
    (range (t₁ + 1) ×ˢ range (m + 1)).image fun a => ((a.1 : ℤ), (k : ℤ) + 1, (a.2 : ℤ))] j

theorem card_windowVertices_le (j : Fin 3) :
    #(windowVertices m T t₁ k j) ≤
      ![(T + 2) * (m + 1), (T + 2) * (m + 1), (t₁ + 1) * (m + 1)] j := by
  fin_cases j
  · exact card_startVertices_le
  · exact card_image_le.trans (by simp)
  · exact card_image_le.trans (by simp)

theorem mem_windowVertices {j : Fin 3} {x : ℤ × ℤ × ℤ} (hx : x ∈ windowSet m k t₁ j)
    {μ : (seamCircuit b m T k t₁ t₂).Mech} {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : seamLab b m T k t₁ t₂ a μ = some e) (hxe : x ∈ e) : x ∈ windowVertices m T t₁ k j := by
  obtain ⟨ht, -, hY⟩ := mem_box_of_seamLab he hxe
  obtain ⟨t, X, Y⟩ := x
  simp only at ht hY
  fin_cases j
  · obtain rfl : X = 0 := hx
    refine mem_image.2 ⟨(t.toNat, Y.toNat), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq, true_and]; omega
  · obtain rfl : X = m + 1 := hx
    refine mem_image.2 ⟨(t.toNat, Y.toNat), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq, true_and]; omega
  · obtain ⟨h1, h2⟩ : X = k + 1 ∧ t ≤ t₁ := hx
    subst h1
    refine mem_image.2 ⟨(t.toNat, Y.toNat), mem_product.2 ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq, true_and]; omega

/-- The distance from the vertices on which the observable `j` is read to the rest of the
boundary. For the outcome this is the least of the number of merged rounds and the distances of the
patches. -/
def windowDist (m k t₁ t₂ : ℕ) (j : Fin 3) : ℕ :=
  ![k + 1, m - k, min (t₂ - t₁) (min (k + 1) (m - k))] j

theorem windowDist_le (hk : k < m) {j : Fin 3} {x : ℤ × ℤ × ℤ}
    (hx : x ∈ windowVertices m T t₁ k j) {l : List (ℤ × ℤ × ℤ)} (hl : ∀ y ∈ l, y ∈ directions a)
    (hend : x + l.sum ∈ (windowGraph a b m T k t₁ t₂ j).B) :
    windowDist m k t₁ t₂ j ≤ l.length := by
  have h := sum_bounds hl
  obtain ⟨h1, h2⟩ := hend
  fin_cases j
  · obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 hx
    change k + 1 ≤ l.length
    simp only [windowBoundary, windowSet, boundaryA, Fin.zero_eta, Matrix.cons_val_zero,
      Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2
    omega
  · obtain ⟨⟨t, Y⟩, -, rfl⟩ := mem_image.1 hx
    change m - k ≤ l.length
    simp only [windowBoundary, windowSet, boundaryB, Fin.mk_one, Matrix.cons_val_one,
      Matrix.cons_val_zero, Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2
    omega
  · obtain ⟨⟨t, Y⟩, ht, rfl⟩ := mem_image.1 hx
    have ht1 := mem_range.1 (mem_product.1 ht).1
    change min (t₂ - t₁) (min (k + 1) (m - k)) ≤ l.length
    simp only [windowBoundary, windowSet, seamPast, Fin.reduceFinMk, Matrix.cons_val,
      Set.mem_ofPred_eq, Prod.fst_add, Prod.snd_add] at h1 h2 ht1
    omega

/-- The bound of `windowFail_le` with the distance `D v` of every first vertex `v` of a walk to the
rest of the boundary. -/
theorem windowFail_sum_le (hab : a ≠ b) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) (ht : t₁ < t₂) {p : ℝ}
    (hp : 0 < p) (hp0 : p < 1 / 980) {w : Finset (seamCircuit b m T k t₁ t₂).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)))
    {dec : Decoder (windowProblem a b m T k t₁ t₂)} (hdec : IsWindowDecoder p dec) (j : Fin 3)
    {D : ℤ × ℤ × ℤ → ℕ} (hD1 : ∀ v ∈ windowVertices m T t₁ k j, 1 ≤ D v)
    (hD : ∀ x ∈ windowVertices m T t₁ k j, ∀ l : List (ℤ × ℤ × ℤ), (∀ y ∈ l, y ∈ directions a) →
      x + l.sum ∈ (windowGraph a b m T k t₁ t₂ j).B → D x ≤ l.length) :
    (eventProb w fun Φ => ((windowProblem a b m T k t₁ t₂).L *ᵥ (F2.indicator Φ +
      dec.decode ((windowProblem a b m T k t₁ t₂).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      ∑ v ∈ windowVertices m T t₁ k j, 5 * √(p * 980) ^ D v / (1 - √(p * 980)) := by
  classical
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 < ρ := Real.sqrt_pos.2 (by positivity)
  have hρ1 : ρ < 1 := (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hρ2 : ρ ^ 2 = 980 * p := by rw [hρ, Real.sq_sqrt (by positivity), mul_comm]
  have s₁ := step_term_le (ε := (52 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.13998)
    (by rw [hρ2]; linarith)
  have s₂ := step_term_le (ε := (28 * p + 20 * p) / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.11429)
    (by rw [hρ2]; linarith)
  have s₃ := step_term_le (ε := 16 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.06599)
    (by rw [hρ2]; linarith)
  have s₄ := step_term_le (ε := 8 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.04666)
    (by rw [hρ2]; linarith)
  have s₅ := step_term_le (ε := 22 * p / 15) hρ0 (by norm_num : (0 : ℝ) ≤ 0.0774)
    (by rw [hρ2]; linarith)
  have hK : ∀ e, ρ + 2 * √(lineRate a m p p e) ≤ 5 / 4 * ρ := by
    intro e
    have h1 : √(lineRate a m p p e) ≤ √((52 * p + 20 * p) / 15) :=
      Real.sqrt_le_sqrt ((injLineRate_le hp e).trans (by linarith))
    linarith [s₁.1]
  have hsum := sum_lineRate_le (b := a) (m := m) (p := p) (h := p) (ρ := 1)
    (g := fun ε => 2 * √ε / (ρ + 2 * √ε)) (by simp) (by positivity) (by positivity) (by positivity)
    (by positivity) s₁.2 s₂.2 s₃.2 s₄.2 s₅.2 (by norm_num) (by norm_num)
  let dec' : Decoder (windowPart a b m T k t₁ t₂ j) := ⟨dec.decode⟩
  have hdec' : dec'.IsMinCost ((windowGraph a b m T k t₁ t₂ j).linkCost (lineRate a m p p)) := hdec
  have hpos : ∀ μ e, seamLab b m T k t₁ t₂ a μ = some e → 0 < lineRate a m p p e := by
    intro μ e he
    obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 he
    exact lt_of_lt_of_le (by positivity) (lineRate_ge hp.le he)
  have key := (windowGraph a b m T k t₁ t₂ j).prob_and_logicalFail_le (ε := lineRate a m p p)
    (steps := directions a) (S := windowVertices m T t₁ k j)
    (D := D) (M := 1)
    (Acc := fun _ => True) (Bad := fun _ => False)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions
    (fun μ u v h => sub_mem_directions_of_seamLab h) hpos (fun v h1 h2 => h2.2 h1)
    (fun x hx μ e he hxe => mem_windowVertices hx he hxe)
    hD le_rfl
    (fun Φ _ a _ l _ hlt h => absurd h.pos (by omega)) hdec' hw
    one_le_two (window_rate_le hab hk1 hk2 ht j hp.le) hρ0 hρ1 hsum (by positivity)
    (fun u x _ => hK _)
  rw [eventProb_eq_zero (R := fun _ => False) fun _ => not_false, zero_add] at key
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, fun h0 => h (congrFun h0 0)⟩).trans
    (key.trans_eq (sum_congr rfl fun v hv => ?_))
  obtain ⟨n, hn⟩ : ∃ n, D v = n + 1 := ⟨_, (Nat.sub_add_cancel (hD1 v hv)).symm⟩
  rw [hn, max_eq_left (by omega), Nat.add_sub_cancel, pow_succ]
  ring

/-- **The measured basis in the circuit with separate rounds, merge, and separate rounds**, for
every local stochastic distribution `w` of the faults with the rates of the circuit. -/
theorem windowFail_le (hab : a ≠ b) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m) (ht : t₁ < t₂) {p : ℝ}
    (hp : 0 < p) (hp0 : p < 1 / 980) {w : Finset (seamCircuit b m T k t₁ t₂).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)))
    {dec : Decoder (windowProblem a b m T k t₁ t₂)} (hdec : IsWindowDecoder p dec) (j : Fin 3) :
    (eventProb w fun Φ => ((windowProblem a b m T k t₁ t₂).L *ᵥ (F2.indicator Φ +
      dec.decode ((windowProblem a b m T k t₁ t₂).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      #(windowVertices m T t₁ k j) *
        (5 * √(p * 980) ^ windowDist m k t₁ t₂ j / (1 - √(p * 980))) := by
  have hD : 1 ≤ windowDist m k t₁ t₂ j := by
    fin_cases j
    · exact Nat.succ_le_succ (Nat.zero_le k)
    · change 1 ≤ m - k; omega
    · change 1 ≤ min (t₂ - t₁) (min (k + 1) (m - k)); omega
  refine (windowFail_sum_le hab hk1 hk2 ht hp hp0 hw hdec j (fun _ _ => hD)
    fun x hx l hl hend => windowDist_le (by omega) hx hl hend).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

end FowlerCircuit
