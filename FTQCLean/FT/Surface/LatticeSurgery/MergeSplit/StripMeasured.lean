/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.StripPreserved

/-!
# Several merges in one circuit: the measured basis

The checks of the measured basis `a ≠ b` in `Strip.seamCircuit`. The checks on a seam exist only
during its merge. So the vertices of every seam up to the start and from the end of its merge are
boundary vertices of the matching graph.

An observable is read on a set `A` of vertices. Only the boundary vertices in `A` matter for a
decoder (`mulVec_eq_of_syndrome`). The observables are the outcomes of the merges and the logical
operators of the patches.

* `stripFail_sum_le`: the failure probability of an observable, by the distances of its boundary
  vertices to the rest of the boundary.
* `sideFail_le`: the logical operator of a patch.
* `pastFail_le`: the outcome of a merge.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit.Strip

variable {m T : ℕ} {a b : CheckBasis} {W : Windows} {R : Type} {A : Set (ℤ × ℤ × ℤ)}

/-! ### Seams and distances -/

/-- **The distances of the strip**: all patches between two seams, and between a seam and a side,
have the distance at least `d`, and every seam is merged once, for at least one round. -/
structure Windows.Spaced (W : Windows) (m T d : ℕ) : Prop where
  /-- The strip. -/
  total : d ≤ m + 1
  /-- The first patch. -/
  first : ∀ k, W.cut k → d ≤ k + 1
  /-- The last patch. -/
  last : ∀ k, W.cut k → k + d ≤ m
  /-- The patches between two seams. -/
  between : ∀ k k', W.cut k → W.cut k' → k < k' → k + d ≤ k'
  /-- The merges. -/
  lt : ∀ k, W.cut k → W.t₁ k < W.t₂ k
  /-- The merges end before the last round. -/
  le : ∀ k, W.cut k → W.t₂ k ≤ T + 1

theorem Windows.Spaced.apart {d : ℕ} (h : W.Spaced m T d) (hd : 2 ≤ d) : W.Apart where
  apart k hk hk' := by
    have := h.between k (k + 1) hk hk' (Nat.lt_succ_self k)
    omega
  lt := h.lt

theorem Windows.Spaced.valid {d : ℕ} (h : W.Spaced m T d) : W.Valid T :=
  fun k hk => ⟨h.lt k hk, h.le k hk⟩

/-- **The detectors of the measured basis**: those of the memory experiment, without the checks on
every seam up to the start and from the end of its merge. -/
abbrev StripDet (m T : ℕ) (W : Windows) : Type :=
  {d : Det m T // ¬ (W.cut d.2.1 ∧ (d.1.val ≤ W.t₁ d.2.1 ∨ W.t₂ d.2.1 ≤ d.1.val))}

noncomputable instance : Fintype (StripDet m T W) := by
  classical
  exact Subtype.fintype _

/-- All boundary vertices. -/
def stripBoundary (m : ℕ) (W : Windows) : Set (ℤ × ℤ × ℤ) :=
  {v | v.2.1 = 0 ∨ v.2.1 = m + 1 ∨
    ∃ k, W.cut k ∧ v.2.1 = k + 1 ∧ (v.1 ≤ W.t₁ k ∨ (W.t₂ k : ℤ) ≤ v.1)}

theorem detPos_notMem (d : StripDet m T W) : detPos d.val ∉ stripBoundary m W := by
  have h3 := d.val.2.1.isLt
  rintro (h | h | ⟨k, hk, h, h'⟩)
  · simp only [detPos] at h
    omega
  · simp only [detPos] at h
    omega
  · simp only [detPos] at h h'
    obtain rfl : d.val.2.1.val = k := by omega
    exact d.property ⟨hk, by omega⟩

open Classical in
/-- **The decoding problem of the measured basis.** A fault flips the detectors and the observables
at the ends of its link. The observable `j` is read on the vertices in `A j`. -/
noncomputable def stripProblem [Fintype R] (a b : CheckBasis) (m T : ℕ) (W : Windows)
    (A : R → Set (ℤ × ℤ × ℤ)) : DistProblem (StripDet m T W) R (seamCircuit b m T W).Mech where
  H := of fun d μ => (seamLab b m T W a μ).elim 0 (Sym2.incidence {detPos d.val})
  L := of fun j μ => (seamLab b m T W a μ).elim 0 (Sym2.incidence (A j))

/-- **The matching graph of the measured basis** for an observable on boundary vertices. -/
noncomputable def stripGraph (a b : CheckBasis) (m T : ℕ) (W : Windows)
    (hA : A ⊆ stripBoundary m W) :
    MatchingGraph (stripProblem a b m T W fun _ : Fin 1 => A) (ℤ × ℤ × ℤ) where
  pos d := detPos d.val
  A := A
  B := stripBoundary m W \ A
  lab := seamLab b m T W a
  H_eq d μ := by
    classical
    change (seamLab b m T W a μ).elim 0 _ = _
    congr!
  L_eq o μ := by
    classical
    change (seamLab b m T W a μ).elim 0 _ = _
    congr!
  interior μ e he x hx hA hB := by
    have hno : x ∉ stripBoundary m W := fun h => hB ⟨h, hA⟩
    obtain ⟨h1, h2, h3⟩ := mem_box_of_seamLab he hx
    obtain ⟨d, hd⟩ := exists_detPos h1 h2 h3 (fun h => hno (Or.inl h))
      fun h => hno (Or.inr (Or.inl h))
    refine ⟨⟨d, fun h => hno (Or.inr (Or.inr ⟨d.2.1, h.1, ?_⟩))⟩, hd⟩
    rw [← hd]
    exact ⟨rfl, h.2.imp Int.ofNat_le.2 Int.ofNat_le.2⟩
  pos_notMem d := by
    have h5 := detPos_notMem d
    rintro (h | h)
    · exact h5 (hA h)
    · exact h5 h.1

/-- A matching decoder, with the costs of the memory experiment. -/
def IsStripDecoder [Fintype R] {A : R → Set (ℤ × ℤ × ℤ)} (p : ℝ)
    (dec : Decoder (stripProblem a b m T W A)) : Prop :=
  dec.IsMinCost fun μ => (seamLab b m T W a μ).elim 0 fun e => -Real.log (lineRate a m p p e)

theorem exists_isStripDecoder [Fintype R] {A : R → Set (ℤ × ℤ × ℤ)} (p : ℝ) :
    ∃ dec : Decoder (stripProblem a b m T W A), IsStripDecoder p dec :=
  ⟨_, (stripProblem a b m T W A).isMinCost_minCostDecoder _⟩

/-! ### Observables and boundary vertices -/

open Classical in
/-- A set of vertices is the union of its boundary vertices and of detectors. -/
theorem vertexFun_eq (A : Set (ℤ × ℤ × ℤ)) {v : ℤ × ℤ × ℤ} (ht : 0 ≤ v.1 ∧ v.1 ≤ T + 1)
    (hX : 0 ≤ v.2.1 ∧ v.2.1 ≤ m + 1) (hY : 0 ≤ v.2.2 ∧ v.2.2 ≤ m) :
    vertexFun A v = vertexFun (A ∩ stripBoundary m W) v +
      ∑ d : StripDet m T W with detPos d.val ∈ A, vertexFun {detPos d.val} v := by
  by_cases hB : v ∈ stripBoundary m W
  · rw [sum_eq_zero, add_zero]
    · unfold vertexFun
      simp only [Set.mem_inter_iff, hB, and_true]
    · intro d _
      refine ite_eq_right fun h => ?_
      rw [Set.mem_singleton_iff.1 h] at hB
      exact detPos_notMem d hB
  · have h0 : vertexFun (A ∩ stripBoundary m W) v = 0 := ite_eq_right fun h => hB h.2
    rw [h0, zero_add]
    obtain ⟨d, hd⟩ := exists_detPos ht hX hY (fun h => hB (Or.inl h))
      fun h => hB (Or.inr (Or.inl h))
    have hd' : ¬ (W.cut d.2.1 ∧ (d.1.val ≤ W.t₁ d.2.1 ∨ W.t₂ d.2.1 ≤ d.1.val)) := by
      refine fun h => hB (Or.inr (Or.inr ⟨d.2.1, h.1, ?_⟩))
      rw [← hd]
      exact ⟨rfl, h.2.imp Int.ofNat_le.2 Int.ofNat_le.2⟩
    have h1 : ∀ d' : StripDet m T W, vertexFun {detPos d'.val} v =
        if d' = ⟨d, hd'⟩ then 1 else 0 := by
      intro d'
      have h2 : v ∈ ({detPos d'.val} : Set (ℤ × ℤ × ℤ)) ↔ d' = ⟨d, hd'⟩ := by
        rw [Set.mem_singleton_iff, ← hd]
        exact ⟨fun h => Subtype.ext (by
          rcases d with ⟨t₁, i₁, Y₁⟩; rcases d' with ⟨⟨t₂, i₂, Y₂⟩, _⟩
          simp only [detPos, Prod.mk.injEq] at h
          simp only [Prod.mk.injEq, Fin.ext_iff]
          omega), fun h => by rw [h]⟩
      unfold vertexFun
      simp only [h2]
    simp only [h1]
    rw [sum_ite_eq']
    unfold vertexFun
    simp only [mem_filter, mem_univ, true_and, hd]

open Classical in
/-- **Only the boundary vertices of an observable matter** for errors without syndrome. -/
theorem mulVec_eq_of_syndrome [Fintype R] {A : R → Set (ℤ × ℤ × ℤ)}
    {x : (seamCircuit b m T W).Mech → F2} (hx : (stripProblem a b m T W A).H *ᵥ x = 0) (j : R) :
    ((stripProblem a b m T W A).L *ᵥ x) j =
      ((stripProblem a b m T W fun _ : Fin 1 => A j ∩ stripBoundary m W).L *ᵥ x) 0 := by
  have h1 : ∀ μ, (stripProblem a b m T W A).L j μ =
      (stripProblem a b m T W fun _ : Fin 1 => A j ∩ stripBoundary m W).L 0 μ +
        ∑ d : StripDet m T W with detPos d.val ∈ A j, (stripProblem a b m T W A).H d μ := by
    intro μ
    change (seamLab b m T W a μ).elim 0 _ = (seamLab b m T W a μ).elim 0 _ +
      ∑ d : StripDet m T W with detPos d.val ∈ A j, (seamLab b m T W a μ).elim 0 _
    cases he : seamLab b m T W a μ with
    | none => simp
    | some e =>
      simp only [Option.elim_some]
      induction e with
      | _ u v =>
        obtain ⟨h1, h2, h3⟩ := mem_box_of_seamLab he (Sym2.mem_mk_left u v)
        obtain ⟨h1', h2', h3'⟩ := mem_box_of_seamLab he (Sym2.mem_mk_right u v)
        have h4 := vertexFun_eq (W := W) (A j) h1 h2 h3
        have h5 := vertexFun_eq (W := W) (A j) h1' h2' h3'
        have h6 : ∀ B : Set (ℤ × ℤ × ℤ), Sym2.incidence B s(u, v) =
          vertexFun B u + vertexFun B v := fun B => rfl
        simp only [h6]
        rw [h4, h5, sum_add_distrib]
        abel
  have h2 : ∀ d, ∑ μ, (stripProblem a b m T W A).H d μ * x μ = 0 := fun d => congrFun hx d
  change ∑ μ, (stripProblem a b m T W A).L j μ * x μ = ∑ μ, _ * x μ
  simp only [h1, add_mul, sum_mul]
  rw [sum_add_distrib, sum_comm (s := univ), sum_eq_zero fun d _ => h2 d, add_zero]

/-! ### Rates -/

/-- Coordinates of the ends of a link, for a given basis. -/
local macro "link_coords" "at" hs:(ppSpace colGt ident)+ : tactic =>
  `(tactic| simp only [link_h_eq_some, link_v_eq_some, link_za_eq_some, link_xa_Z_eq_some,
    link_xa_X_eq_some, lag, Nat.reduceSub, Nat.reduceAdd, Sym2.eq_iff, Prod.mk.injEq] at $hs*)

/-- A link with an additional rate has an end on a seam before or after the merge, and none on a
side of the strip. -/
theorem IsExtraWire.mem_seam_boundary (hab : a ≠ b) {d : ℕ} (hW : W.Spaced m T d) (hd : 2 ≤ d)
    {n : ℕ} {q : Qubit m T} (h : IsExtraWire a b W n q) {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : link a (n + 1) q = some e) :
    (∃ x ∈ e, x ∈ stripBoundary m W) ∧ ∀ x ∈ e, x.2.1 ≠ 0 ∧ x.2.1 ≠ m + 1 := by
  induction e with
  | _ u v =>
    suffices h : ∃ k, W.cut k ∧ ((u.2.1 = k + 1 ∧ (u.1 ≤ W.t₁ k ∨ (W.t₂ k : ℤ) ≤ u.1)) ∨
        (v.2.1 = k + 1 ∧ (v.1 ≤ W.t₁ k ∨ (W.t₂ k : ℤ) ≤ v.1))) ∧
        (u.2.1 ≠ 0 ∧ u.2.1 ≠ m + 1) ∧ v.2.1 ≠ 0 ∧ v.2.1 ≠ m + 1 by
      obtain ⟨k, hk, h⟩ := h
      refine ⟨h.1.elim (fun h1 => ⟨u, Sym2.mem_mk_left u v, Or.inr (Or.inr ⟨k, hk, h1⟩)⟩)
        fun h1 => ⟨v, Sym2.mem_mk_right u v, Or.inr (Or.inr ⟨k, hk, h1⟩)⟩, fun x hx => ?_⟩
      rcases Sym2.mem_iff.1 hx with rfl | rfl
      · exact h.2.1
      · exact h.2.2
    obtain ⟨u₁, u₂, u₃⟩ := u
    obtain ⟨v₁, v₂, v₃⟩ := v
    cases a <;> cases b <;> try exact absurd rfl hab
    all_goals
      cases q <;> simp only [IsExtraWire, lag, ite_false, reduceCtorEq] at h <;>
        obtain ⟨k, hk, h⟩ := h <;> have h1 := hW.first k hk <;> have h2 := hW.last k hk <;>
        link_coords at he <;> refine ⟨k, hk, ?_⟩ <;> simp only <;> omega

/-- **The rates of the links in the measured basis**: at most the bounds of the memory experiment,
times two at the boundary. -/
theorem strip_rate_le (hab : a ≠ b) {d : ℕ} (hW : W.Spaced m T d) (hd : 2 ≤ d)
    (hA : A ⊆ stripBoundary m W) {p : ℝ} (hp : 0 ≤ p) (e : Sym2 (ℤ × ℤ × ℤ)) :
    linkRate (stripGraph a b m T W hA).lab
      ((seamCircuit b m T W).faultRate (strength p p)) e ≤
        (stripGraph a b m T W hA).boundaryFactor 2 e * lineRate a m p p e := by
  have hm := hW.total
  have hrate := rate_le (b := a) (T := T) hp hp (by omega : 1 ≤ m) e
  have h0 := lineRate_nonneg (b := a) (m := m) hp hp e
  -- the boundary of the graph
  have hbd : ∀ x ∈ e, x ∈ stripBoundary m W →
      (stripGraph a b m T W hA).boundaryFactor 2 e = 2 := by
    intro x hx hxb
    unfold MatchingGraph.boundaryFactor
    refine ite_eq_left ⟨x, hx, ?_⟩
    by_cases hA : x ∈ A
    · exact Or.inl hA
    · exact Or.inr ⟨hxb, hA⟩
  have h1 : 1 ≤ (stripGraph a b m T W hA).boundaryFactor 2 e := by
    unfold MatchingGraph.boundaryFactor
    split_ifs <;> norm_num
  by_cases h : ∃ n, ∃ q : Qubit m T, IsExtraWire a b W n q ∧ link a (n + 1) q = some e
  · obtain ⟨n, q, hw, hl⟩ := h
    obtain ⟨⟨x, hx, hx1⟩, hside⟩ := hw.mem_seam_boundary hab hW hd hl
    rw [hbd x hx hx1]
    have h2 : (matchingGraph a m T).boundaryFactor 2 e = 1 := by
      unfold MatchingGraph.boundaryFactor
      refine ite_eq_right ?_
      rintro ⟨y, hy, hy1 | hy1⟩
      · exact (hside y hy).1 hy1
      · exact (hside y hy).2 hy1
    rw [h2, one_mul] at hrate
    have h3 := linkRate_seamLab_le (a := a) (b := b) (m := m) (T := T) (hW.apart hd) hp (e := e)
      (x := 6) (by norm_num) fun n q _ _ => by
        unfold wireBoost
        split <;> (try split_ifs) <;> norm_num
    have h4 := lineRate_ge hp hl
    refine h3.trans ?_
    linarith
  · push Not at h
    have h3 := linkRate_seamLab_le (a := a) (b := b) (m := m) (T := T) (hW.apart hd) hp (e := e)
      (x := 0) le_rfl fun n q hw hl => absurd hl (h n q hw)
    refine h3.trans ?_
    rw [zero_mul, zero_div, add_zero]
    refine hrate.trans (mul_le_mul_of_nonneg_right ?_ h0)
    unfold MatchingGraph.boundaryFactor
    split_ifs with h4 h5 h5
    · exact le_rfl
    · obtain ⟨y, hy, hy1⟩ := h4
      refine absurd ⟨y, hy, ?_⟩ h5
      have h6 : y ∈ stripBoundary m W := hy1.elim Or.inl fun h => Or.inr (Or.inl h)
      by_cases hA : y ∈ A
      · exact Or.inl hA
      · exact Or.inr ⟨h6, hA⟩
    · exact one_le_two
    · exact le_rfl

/-! ### Failure probabilities -/

/-- **The failure probability of an observable** in the circuit with several merges, for every local
stochastic distribution `w` of the faults with the rates of the circuit. The set `S` contains the
boundary vertices of the observable, and `D v` is at most the distance of `v` to the other boundary
vertices. -/
theorem stripFail_sum_le [Fintype R] (hab : a ≠ b) {d : ℕ} (hW : W.Spaced m T d) (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) {w : Finset (seamCircuit b m T W).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T W).faultRate (strength p p)))
    {A : R → Set (ℤ × ℤ × ℤ)} {dec : Decoder (stripProblem a b m T W A)}
    (hdec : IsStripDecoder p dec) (j : R) {S : Finset (ℤ × ℤ × ℤ)}
    (hS : ∀ x ∈ A j ∩ stripBoundary m W, 0 ≤ x.1 ∧ x.1 ≤ T + 1 → 0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1 →
      0 ≤ x.2.2 ∧ x.2.2 ≤ m → x ∈ S)
    {D : ℤ × ℤ × ℤ → ℕ} (hD1 : ∀ v ∈ S, 1 ≤ D v)
    (hD : ∀ x ∈ S, ∀ l : List (ℤ × ℤ × ℤ), (∀ y ∈ l, y ∈ directions a) →
      x + l.sum ∈ stripBoundary m W → x + l.sum ∉ A j → D x ≤ l.length) :
    (eventProb w fun Φ => ((stripProblem a b m T W A).L *ᵥ (F2.indicator Φ +
      dec.decode ((stripProblem a b m T W A).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      ∑ v ∈ S, 5 * √(p * 980) ^ D v / (1 - √(p * 980)) := by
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
  have hA : A j ∩ stripBoundary m W ⊆ stripBoundary m W := Set.inter_subset_right
  let dec' : Decoder (stripProblem a b m T W fun _ : Fin 1 => A j ∩ stripBoundary m W) :=
    ⟨dec.decode⟩
  have hdec' : dec'.IsMinCost ((stripGraph a b m T W hA).linkCost (lineRate a m p p)) := hdec
  have hpos : ∀ μ e, seamLab b m T W a μ = some e → 0 < lineRate a m p p e := by
    intro μ e he
    obtain ⟨w, -, he⟩ := Option.bind_eq_some_iff.1 he
    exact lt_of_lt_of_le (by positivity) (lineRate_ge hp.le he)
  have key := (stripGraph a b m T W hA).prob_and_logicalFail_le (ε := lineRate a m p p)
    (steps := directions a) (S := S)
    (D := D) (M := 1)
    (Acc := fun _ => True) (Bad := fun _ => False)
    (κ := 2) (ρ := ρ) (K := 5 / 4 * ρ) neg_mem_directions
    (fun μ u v h => sub_mem_directions_of_seamLab h) hpos (fun v h1 h2 => h2.2 h1)
    (fun x hx μ e he hxe => by
      obtain ⟨h1, h2, h3⟩ := mem_box_of_seamLab he hxe
      exact hS x hx h1 h2 h3)
    (fun x hx l hl hend => hD x hx l hl hend.1 fun h => hend.2 ⟨h, hend.1⟩) le_rfl
    (fun Φ _ a _ l _ hlt h => absurd h.pos (by omega)) hdec' hw
    one_le_two (strip_rate_le hab hW hd hA hp.le) hρ0 hρ1 hsum (by positivity)
    (fun u x _ => hK _)
  rw [eventProb_eq_zero (R := fun _ => False) fun _ => not_false, zero_add] at key
  refine (eventProb_mono hw.nonneg fun Φ h => ⟨trivial, fun h0 => h ?_⟩).trans
    (key.trans_eq (sum_congr rfl fun v hv => ?_))
  · obtain ⟨n, hn⟩ : ∃ n, D v = n + 1 := ⟨_, (Nat.sub_add_cancel (hD1 v hv)).symm⟩
    rw [hn, max_eq_left (by omega), Nat.add_sub_cancel, pow_succ]
    ring
  · refine (mulVec_eq_of_syndrome ?_ j).trans (congrFun h0 0)
    rw [mulVec_add, hdec.1]
    exact F2.vec_add_self _

/-! ### The observables -/

/-- **The logical operator of a patch**, by the last column of qubits `h c Y` of the patch: all
vertices up to this column. -/
def sideSet (c : ℕ) : Set (ℤ × ℤ × ℤ) := {v | v.2.1 ≤ c}

/-- The last column of the patch after the seam `c`. -/
noncomputable def Windows.next (W : Windows) (m c : ℕ) : ℕ := sInf {e | c < e ∧ (e = m ∨ W.cut e)}

theorem Windows.next_spec (W : Windows) {m c : ℕ} (hc : c < m) :
    (c < W.next m c ∧ (W.next m c = m ∨ W.cut (W.next m c))) ∧ W.next m c ≤ m ∧
      ∀ k, c < k → W.cut k → W.next m c ≤ k :=
  ⟨Nat.sInf_mem (s := {e | c < e ∧ (e = m ∨ W.cut e)}) ⟨m, hc, Or.inl rfl⟩,
    Nat.sInf_le ⟨hc, Or.inl rfl⟩, fun _ h1 h2 => Nat.sInf_le ⟨h1, Or.inr h2⟩⟩

/-- **The outcome of the merge at the seam `c`**: the vertices of the seam up to the start of the
merge, and the vertices of the next patch before the first round. -/
def pastSet (m : ℕ) (W : Windows) (c : ℕ) : Set (ℤ × ℤ × ℤ) :=
  {v | (v.2.1 = c + 1 ∧ v.1 ≤ W.t₁ c) ∨ ((c : ℤ) + 1 < v.2.1 ∧ v.2.1 ≤ W.next m c ∧ v.1 ≤ 0)}

/-- A geometric sum over the columns of a strip. -/
theorem sum_columns_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {c d : ℕ} (hd : d ≤ c + 1) :
    ∑ X ∈ range (c + 2 - d), ρ ^ (c + 1 - X) ≤ ρ ^ d / (1 - ρ) := by
  have h1 : ∀ X ∈ range (c + 2 - d), ρ ^ (c + 1 - X) = ρ ^ d * ρ ^ (c + 2 - d - 1 - X) := by
    intro X hX
    have := mem_range.1 hX
    rw [← pow_add]
    congr 1
    omega
  rw [sum_congr rfl h1, ← mul_sum, sum_range_reflect (fun i => ρ ^ i), div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [range_eq_Ico]
  exact (geom_sum_Ico_le_of_lt_one hρ0 hρ1).trans_eq (by rw [pow_zero, one_div])

/-- **The logical operator of a patch** in the circuit with several merges. The bound depends only
on the distance `d` and not on the number of patches. -/
theorem sideFail_le [Fintype R] (hab : a ≠ b) {d : ℕ} (hW : W.Spaced m T d) (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) {w : Finset (seamCircuit b m T W).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T W).faultRate (strength p p)))
    {A : R → Set (ℤ × ℤ × ℤ)} {dec : Decoder (stripProblem a b m T W A)}
    (hdec : IsStripDecoder p dec) (j : R) {c : ℕ} (hc : c = m ∨ W.cut c) (hA : A j = sideSet c) :
    (eventProb w fun Φ => ((stripProblem a b m T W A).L *ᵥ (F2.indicator Φ +
      dec.decode ((stripProblem a b m T W A).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      5 * (T + 2) * (m + 1) * √(p * 980) ^ d / (1 - √(p * 980)) ^ 2 := by
  have hρ1 : √(p * 980) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h0 : 0 < 1 - ρ := by linarith
  have hcd : d ≤ c + 1 := hc.elim (fun h => h ▸ hW.total) (hW.first c)
  set S : Finset (ℤ × ℤ × ℤ) := ((range (T + 2) ×ˢ range (m + 1)) ×ˢ range (c + 2 - d)).image
    fun x => ((x.1.1 : ℤ), (x.2 : ℤ), (x.1.2 : ℤ)) with hS
  refine (stripFail_sum_le hab hW hd hp hp0 hw hdec j (S := S)
    (D := fun v => ((c : ℤ) + 1 - v.2.1).toNat) (fun x hx ht hX hY => ?_) (fun v hv => ?_)
    fun x hx l hl h1 h2 => ?_).trans ?_
  · rw [hA] at hx
    obtain ⟨t, X, Y⟩ := x
    obtain ⟨hx1, hx2⟩ := hx
    simp only [sideSet, stripBoundary, Set.mem_ofPred_eq] at hx1 hx2 ht hX hY
    have h3 : X + d ≤ c + 1 := by
      rcases hx2 with h | h | ⟨k, hk, h, -⟩
      · omega
      · rcases hc with rfl | hc
        · omega
        · have := hW.last c hc
          omega
      · rcases hc with rfl | hc
        · have := hW.last k hk
          omega
        · have := hW.between k c hk hc (by omega)
          omega
    refine mem_image.2 ⟨((t.toNat, Y.toNat), X.toNat), mem_product.2 ⟨mem_product.2
      ⟨mem_range.2 ?_, mem_range.2 ?_⟩, mem_range.2 ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq]; omega
  · obtain ⟨⟨⟨t, Y⟩, X⟩, hx, rfl⟩ := mem_image.1 hv
    have h3 := mem_range.1 (mem_product.1 hx).2
    simp only at h3 ⊢
    omega
  · have h3 := sum_bounds hl
    rw [hA] at h2
    simp only [sideSet, Set.mem_ofPred_eq, not_le, Prod.snd_add, Prod.fst_add] at h2 ⊢
    omega
  · have hinj : Set.InjOn (fun x : (ℕ × ℕ) × ℕ => ((x.1.1 : ℤ), (x.2 : ℤ), (x.1.2 : ℤ)))
        ((range (T + 2) ×ˢ range (m + 1)) ×ˢ range (c + 2 - d) : Finset ((ℕ × ℕ) × ℕ)) := by
      rintro ⟨⟨x, y⟩, z⟩ - ⟨⟨x', y'⟩, z'⟩ - h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    rw [hS, sum_image hinj, sum_product]
    have hrow : ∀ x ∈ range (T + 2) ×ˢ range (m + 1), ∑ X ∈ range (c + 2 - d),
        5 * ρ ^ ((c : ℤ) + 1 - (X : ℤ)).toNat / (1 - ρ) ≤ 5 / (1 - ρ) * (ρ ^ d / (1 - ρ)) := by
      intro x _
      have h4 : ∀ X ∈ range (c + 2 - d), 5 * ρ ^ ((c : ℤ) + 1 - (X : ℤ)).toNat / (1 - ρ) =
          5 / (1 - ρ) * ρ ^ (c + 1 - X) := by
        intro X _
        rw [show ((c : ℤ) + 1 - (X : ℤ)).toNat = c + 1 - X by omega]
        ring
      rw [sum_congr rfl h4, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_columns_le hρ0 hρ1 hcd) (by positivity)
    refine (sum_le_sum hrow).trans_eq ?_
    rw [sum_const, card_product, card_range, card_range, nsmul_eq_mul]
    push_cast
    field_simp

/-- A geometric sum over the rounds before a merge. -/
theorem sum_past_le {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) {s₁ s₂ d : ℕ} (ht : s₁ < s₂) :
    ∑ t ∈ range (s₁ + 1), ρ ^ min (s₂ - t) d ≤ ρ ^ (s₂ - s₁) / (1 - ρ) + (s₁ + 1) * ρ ^ d := by
  have h1 : ∀ t ∈ range (s₁ + 1), ρ ^ min (s₂ - t) d ≤
      ρ ^ (s₂ - s₁) * ρ ^ (s₁ + 1 - 1 - t) + ρ ^ d := by
    intro t ht'
    have := mem_range.1 ht'
    rw [← pow_add, show s₂ - s₁ + (s₁ + 1 - 1 - t) = s₂ - t by omega]
    rcases min_choice (s₂ - t) d with h | h <;> rw [h]
    · exact le_add_of_nonneg_right (by positivity)
    · exact le_add_of_nonneg_left (by positivity)
  refine (sum_le_sum h1).trans ?_
  rw [sum_add_distrib, ← mul_sum, sum_range_reflect (fun i => ρ ^ i), sum_const, card_range,
    nsmul_eq_mul, div_eq_mul_inv]
  push_cast
  refine add_le_add_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) _
  rw [range_eq_Ico]
  exact (geom_sum_Ico_le_of_lt_one hρ0 hρ1).trans_eq (by rw [pow_zero, one_div])

/-- **The outcome of a merge** in the circuit with several merges. The time-like term does not
depend on the number of rounds before the merge. -/
theorem pastFail_le [Fintype R] (hab : a ≠ b) {d : ℕ} (hW : W.Spaced m T d) (hd : 2 ≤ d)
    {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) {w : Finset (seamCircuit b m T W).Mech → ℝ}
    (hw : IsLocalStochastic w ((seamCircuit b m T W).faultRate (strength p p)))
    {A : R → Set (ℤ × ℤ × ℤ)} {dec : Decoder (stripProblem a b m T W A)}
    (hdec : IsStripDecoder p dec) (j : R) {c : ℕ} (hc : W.cut c) (hA : A j = pastSet m W c) :
    (eventProb w fun Φ => ((stripProblem a b m T W A).L *ᵥ (F2.indicator Φ +
      dec.decode ((stripProblem a b m T W A).H *ᵥ F2.indicator Φ))) j ≠ 0) ≤
      5 * (m + 1) * √(p * 980) ^ (W.t₂ c - W.t₁ c) / (1 - √(p * 980)) ^ 2 +
        5 * (W.t₁ c + 1) * (m + 1) * √(p * 980) ^ d / (1 - √(p * 980)) := by
  have hρ1 : √(p * 980) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  set ρ := √(p * 980) with hρ
  have hρ0 : 0 ≤ ρ := Real.sqrt_nonneg _
  have h0 : 0 < 1 - ρ := by linarith
  have hlt := hW.lt c hc
  have hlast := hW.last c hc
  have hfirst := hW.first c hc
  obtain ⟨-, hn1, hn2⟩ := W.next_spec (m := m) (c := c) (by omega)
  set S : Finset (ℤ × ℤ × ℤ) := (range (m + 1) ×ˢ range (W.t₁ c + 1)).image
    fun x => ((x.2 : ℤ), (c : ℤ) + 1, (x.1 : ℤ)) with hS
  refine (stripFail_sum_le hab hW hd hp hp0 hw hdec j (S := S)
    (D := fun v => min ((W.t₂ c : ℤ) - v.1).toNat d) (fun x hx ht hX hY => ?_) (fun v hv => ?_)
    fun x hx l hl h1 h2 => ?_).trans ?_
  · rw [hA] at hx
    obtain ⟨t, X, Y⟩ := x
    obtain ⟨hx1, hx2⟩ := hx
    simp only [pastSet, stripBoundary, Set.mem_ofPred_eq] at hx1 hx2 ht hX hY
    have h3 : X = c + 1 ∧ t ≤ W.t₁ c := by
      refine hx1.resolve_right fun h => ?_
      rcases hx2 with h' | h' | ⟨k, hk, h', -⟩
      · omega
      · omega
      · have := hn2 k (by omega) hk
        omega
    refine mem_image.2 ⟨(Y.toNat, t.toNat), mem_product.2
      ⟨mem_range.2 ?_, mem_range.2 ?_⟩, ?_⟩
    · simp only; omega
    · simp only; omega
    · simp only [Prod.mk.injEq]; omega
  · obtain ⟨⟨Y, t⟩, hx, rfl⟩ := mem_image.1 hv
    have h3 := mem_range.1 (mem_product.1 hx).2
    simp only at h3 ⊢
    omega
  · have h3 := sum_bounds hl
    rw [hA] at h2
    obtain ⟨⟨Y, t⟩, hx', rfl⟩ := mem_image.1 hx
    have h4 := mem_range.1 (mem_product.1 hx').2
    simp only [pastSet, stripBoundary, Set.mem_ofPred_eq, Prod.snd_add, Prod.fst_add] at h1 h2 h4 ⊢
    rcases h1 with h1 | h1 | ⟨k, hk, h1, h1'⟩
    · omega
    · omega
    · rcases lt_trichotomy k c with h5 | rfl | h5
      · have := hW.between k c hk hc h5
        omega
      · omega
      · have := hW.between c k hc hk h5
        omega
  · have hinj : Set.InjOn (fun x : ℕ × ℕ => ((x.2 : ℤ), (c : ℤ) + 1, (x.1 : ℤ)))
        (range (m + 1) ×ˢ range (W.t₁ c + 1) : Finset (ℕ × ℕ)) := by
      rintro ⟨x, y⟩ - ⟨x', y'⟩ - h
      simp only [Prod.mk.injEq] at h ⊢
      omega
    rw [hS, sum_image hinj, sum_product]
    have hrow : ∀ x ∈ range (m + 1), ∑ t ∈ range (W.t₁ c + 1),
        5 * ρ ^ min ((W.t₂ c : ℤ) - (t : ℤ)).toNat d / (1 - ρ) ≤
          5 / (1 - ρ) * (ρ ^ (W.t₂ c - W.t₁ c) / (1 - ρ) + (W.t₁ c + 1) * ρ ^ d) := by
      intro x _
      have h4 : ∀ t ∈ range (W.t₁ c + 1),
          5 * ρ ^ min ((W.t₂ c : ℤ) - (t : ℤ)).toNat d / (1 - ρ) =
            5 / (1 - ρ) * ρ ^ min (W.t₂ c - t) d := by
        intro t _
        rw [show ((W.t₂ c : ℤ) - (t : ℤ)).toNat = W.t₂ c - t by omega]
        ring
      rw [sum_congr rfl h4, ← mul_sum]
      exact mul_le_mul_of_nonneg_left (sum_past_le hρ0 hρ1 hlt) (by positivity)
    refine (sum_le_sum hrow).trans_eq ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    field_simp

end FowlerCircuit.Strip
