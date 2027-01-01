/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.FowlerCircuit.OutputLaw
import FTQCLean.FT.Decoding.UnionFind.LocationNoise
import FTQCLean.FT.Decoding.UnionFind.MatchingGraph

/-!
# The detector graph of Fowler's circuit as input of the union-find decoder

The general theorems for the union-find decoder need four facts on the detector graph: the distance,
the degree, the number of edges, and the rate of an edge. For the memory experiment on the printed
syndrome-extraction circuit (`FTQCLean/FT/Surface/FowlerCircuit/Circuit.lean`) with code distance
`d = m + 1` and `T + 1` rounds they are proved here from the circuit, in both bases `b`:

* `mem_trivialSpace`: a relative cycle that flips the logical operator has at least `d` links;
* `card_neighborFinset_le`: a link is adjacent to at most `22` others;
* `card_links_le`: there are at most `6 (T + 2) (d + 1) d` links;
* `linkRate_le`: for depolarizing noise of strength `p` a link has rate at most `48 p / 5`;
* `card_linkLocations_le`: at most `36` operations of the circuit can fail on a given link. So for
  local stochastic noise of rate `p` on the operations of the circuit, the links that occur are
  local stochastic with rate `36 p` (`isLocalStochastic_pushWeight_of_isLocationStochastic`).
-/

open Finset Matrix

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### Distance, degree and number of links -/

theorem height_le {x : ℤ × ℤ × ℤ} (hx : x ∈ directions b) : x.2.1 ≤ 1 := by
  revert x; cases b <;> decide

theorem card_directions (b : CheckBasis) : #(directions b) = 12 := by cases b <;> decide

/-- **The distance of the detector graph**: a relative cycle with at most `m` links does not flip
the logical operator. -/
theorem mem_trivialSpace (x : (matchingGraph b m T).Edge → F2)
    (hx : Peeling.relBd (matchingGraph b m T).ends (matchingGraph b m T).IsOpen x = 0)
    (hcard : #(univ.filter (x · ≠ 0)) < m + 1) : x ∈ (matchingGraph b m T).trivialSpace := by
  refine MatchingGraph.mem_trivialSpace_of_card_lt (h := fun v => v.2.1) (fun μ u v h => ?_)
    (fun a ha => le_of_eq ha) (fun c hc => ?_) x hx hcard
  · have := height_le (sub_mem_directions h)
    simp only [Prod.snd_sub, Prod.fst_sub] at this
    omega
  · have : c.2.1 = m + 1 := hc
    simp [this]

/-- **The degree of the detector graph**: every link is adjacent to at most `22` others. -/
theorem card_neighborFinset_le (e : (matchingGraph b m T).Edge) :
    #((UnionFind.edgeGraph (matchingGraph b m T).ends
      (matchingGraph b m T).IsOpen).neighborFinset e) ≤ 22 :=
  (MatchingGraph.card_neighborFinset_le (fun _ _ _ h => sub_mem_directions h) e).trans_eq
    (by rw [card_directions])

/-- **The number of links** is at most `6 (T + 2) (m + 2) (m + 1)`. -/
theorem card_links_le : #(matchingGraph b m T).links ≤ 6 * ((T + 2) * ((m + 2) * (m + 1))) := by
  let box : Finset (ℤ × ℤ × ℤ) := Icc 0 ((T : ℤ) + 1) ×ˢ Icc 0 ((m : ℤ) + 1) ×ˢ Icc 0 (m : ℤ)
  have hbox : #box = (T + 2) * ((m + 2) * (m + 1)) := by
    simp only [box, card_product, Int.card_Icc]
    congr 1
  have hsub : (matchingGraph b m T).links ⊆ (positiveDirections ×ˢ box).image
      fun a => s(a.2, a.2 + orient b a.1) := by
    intro e he
    obtain ⟨μ, hμ⟩ := MatchingGraph.mem_links.1 he
    induction e with
    | _ u v =>
      have hu := mem_box_of_lab hμ (Sym2.mem_mk_left u v)
      have hv := mem_box_of_lab hμ (Sym2.mem_mk_right u v)
      have hmem : ∀ {x : ℤ × ℤ × ℤ}, ((0 ≤ x.1 ∧ x.1 ≤ T + 1) ∧ (0 ≤ x.2.1 ∧ x.2.1 ≤ m + 1) ∧
          0 ≤ x.2.2 ∧ x.2.2 ≤ m) → x ∈ box := fun h => by
        simp only [box, mem_product, mem_Icc]; exact h
      obtain ⟨x, hx, hxv⟩ := mem_image.1 (sub_mem_directions hμ)
      rcases mem_union.1 hx with hx | hx
      · exact mem_image.2 ⟨(x, u), mem_product.2 ⟨hx, hmem hu⟩, by
          simp only [hxv, add_sub_cancel]⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
        refine mem_image.2 ⟨(y, v), mem_product.2 ⟨hy, hmem hv⟩, ?_⟩
        rw [orient_neg] at hxv
        have : v + orient b y = u := by
          rw [← neg_neg (orient b y), hxv, neg_sub, add_sub_cancel]
        simp only [this, Sym2.eq_swap]
  refine (card_le_card hsub).trans (card_image_le.trans_eq ?_)
  rw [card_product, hbox]
  rfl

/-! ### The rate of a link -/

/-- **The rate of a link** for depolarizing noise of strength `p`, and strength `h ≤ p` in the steps
with Hadamard gates. -/
theorem linkRate_le {p h : ℝ} (hp : 0 ≤ p) (hh : 0 ≤ h) (hhp : h ≤ p) (hm : 1 ≤ m)
    {e : Sym2 (ℤ × ℤ × ℤ)} (he : e ∈ (matchingGraph b m T).links) :
    linkRate (matchingGraph b m T).lab ((circuit b m T).faultRate (strength p h)) e ≤
      48 / 5 * p := by
  obtain ⟨μ, hμ⟩ := MatchingGraph.mem_links.1 he
  have h1 : lineRate b m p h e ≤ 24 / 5 * p := by
    rcases lineRate_of_lab (p := p) (h := h) hμ with h1 | ⟨x, h1⟩ <;> rw [h1]
    · linarith
    · unfold dirRate
      split_ifs <;> linarith
  have h2 : (matchingGraph b m T).boundaryFactor 2 e ≤ 2 := by
    unfold MatchingGraph.boundaryFactor
    split_ifs <;> norm_num
  refine (rate_le hp hh hm e).trans ((mul_le_mul h2 h1 (lineRate_nonneg hp hh e)
    zero_le_two).trans_eq (by ring))

/-! ### Local stochastic noise on the operations of the circuit -/

/-- The location of a fault: the step and the operation. -/
def location (μ : (circuit b m T).Mech) : Fin (circuit b m T).N × TimedOp (Qubit m T) :=
  (μ.1, μ.2.1)

/-- The operations of the circuit that can fail on the link `e`. -/
noncomputable def linkLocations (b : CheckBasis) (m T : ℕ) (e : Sym2 (ℤ × ℤ × ℤ)) :
    Finset (Fin (circuit b m T).N × TimedOp (Qubit m T)) :=
  (univ.filter fun μ => (matchingGraph b m T).lab μ = some e).image location

/-- A preparation that is seen on a link is in the frame of the regions. -/
theorem frame_of_prep {n : ℕ} {b' : CheckBasis} {q : Qubit m T} (h : HasOp b n (.prep b' q))
    {e : Sym2 (ℤ × ℤ × ℤ)} (he : link b (n + 1) (q.role b) = some e) :
    frame b (n + 1) q = b' := by
  cases b
  · cases q with
    | za r i Y =>
      have hn : n = 8 * r := h.2
      rcases link_xa_X_eq_some.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    | xa r X Y =>
      have hn : n = 8 * r := h.2
      exact (ite_eq_right (by omega)).trans h.1.symm
    | _ => exact h.1.symm
  · cases q <;> exact h.1.symm

/-- A measurement that is seen on a link is in the frame of the regions. -/
theorem frame_of_meas {n : ℕ} {b' : CheckBasis} {q : Qubit m T} (h : HasOp b n (.meas b' q))
    {e : Sym2 (ℤ × ℤ × ℤ)} (he : link b n (q.role b) = some e) : frame b n q = b' := by
  cases b
  · cases q with
    | za r i Y =>
      have hn : n = 8 * r + 7 := h.2
      rcases link_xa_X_eq_some.1 he with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega
    | xa r X Y =>
      have hn : n = 8 * r + 7 := h.2
      exact (ite_eq_right (by omega)).trans h.1.symm
    | _ => exact h.1.symm
  · cases q <;> exact h.1.symm

/-- The errors of one operation on a wire that has a link have probability at least `4/15`. -/
theorem le_sum_errorProb {n : ℕ} {op : TimedOp (Qubit m T)} (hop : HasOp b n op)
    {P : (F2 × F2) × (F2 × F2)} {w : ℕ × Qubit m T}
    (hw : op.wire (frame b n) (frame b (n + 1)) n P = some w) {e : Sym2 (ℤ × ℤ × ℤ)}
    (he : link b w.1 (w.2.role b) = some e) :
    4 / 15 ≤ ∑ P', if op.wire (frame b n) (frame b (n + 1)) n P' = some w then
      op.errorProb P' else 0 := by
  obtain ⟨k, q⟩ := w
  rw [TimedOp.sum_errorProb_wire (fun c t h => by subst h; exact HasCNOT.ne (n := n) hop)]
  have hn : ¬ n = n + 1 := by omega
  have hn' : ¬ n + 1 = n := by omega
  cases op with
  | prep b' q' =>
    simp only [TimedOp.wire, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at hw
    obtain ⟨-, rfl, rfl⟩ := hw
    simp only [ite_true, hn', ite_false, TimedOp.rateAfter, frame_of_prep hop he, and_self]
    norm_num
  | meas b' q' =>
    simp only [TimedOp.wire, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at hw
    obtain ⟨-, rfl, rfl⟩ := hw
    simp only [ite_true, hn, ite_false, TimedOp.rateBefore, frame_of_meas hop he, and_self]
    norm_num
  | idle q' | had q' =>
    simp only [TimedOp.wire, Option.ite_none_right_eq_some, Option.some.injEq,
      Prod.mk.injEq] at hw
    obtain ⟨-, rfl, rfl⟩ := hw
    simp only [ite_true, hn', ite_false, TimedOp.rateAfter]
    norm_num
  | cnot c t =>
    simp only [TimedOp.wire] at hw
    split_ifs at hw <;> simp only [Option.some.injEq, Prod.mk.injEq] at hw <;>
      obtain ⟨rfl, rfl⟩ := hw <;>
      simp only [ite_true, ite_false, TimedOp.rateAfter, TimedOp.rateBefore, true_or,
        or_true, *] <;> norm_num

/-- **At most `36` operations of the circuit can fail on a given link.** -/
theorem card_linkLocations_le (hm : 1 ≤ m) (e : Sym2 (ℤ × ℤ × ℤ)) :
    #(linkLocations b m T e) ≤ 36 := by
  by_cases he : e ∈ (matchingGraph b m T).links
  swap
  · have : linkLocations b m T e = ∅ := by
      unfold linkLocations
      rw [filter_eq_empty_iff.2 fun μ _ h => he (MatchingGraph.mem_links.2 ⟨μ, h⟩), image_empty]
    rw [this]
    exact Nat.zero_le _
  have h1 := linkRate_le (b := b) (m := m) (T := T) zero_le_one zero_le_one le_rfl hm he
  have h2 : #(linkLocations b m T e) • (4 / 15 : ℝ) ≤
      linkRate (matchingGraph b m T).lab ((circuit b m T).faultRate (strength 1 1)) e := by
    unfold linkRate
    rw [← sum_fiberwise_of_maps_to (t := linkLocations b m T e) (g := location)
      fun μ hμ => mem_image_of_mem _ hμ]
    refine card_nsmul_le_sum _ _ _ fun l hl => ?_
    obtain ⟨⟨n, op, P⟩, hμ, rfl⟩ := mem_image.1 hl
    obtain ⟨w, hw, he⟩ := Option.bind_eq_some_iff.1 (mem_filter.1 hμ).2
    have hop : op ∈ (circuit b m T).ops n := by
      by_contra h
      simp [TimedCircuit.wire, h] at hw
    simp only [TimedCircuit.wire, hop, ite_true] at hw
    refine (le_sum_errorProb (mem_ops.1 hop) hw he).trans ?_
    have hinj : Function.Injective fun P' : (F2 × F2) × (F2 × F2) =>
        ((n, op, P') : (circuit b m T).Mech) := fun _ _ h => congrArg (fun x => x.2.2) h
    rw [← sum_filter]
    have h3 : ∀ P', op.errorProb P' = (circuit b m T).faultRate (strength 1 1) (n, op, P') := by
      intro P'
      simp [TimedCircuit.faultRate, hop, strength]
    rw [sum_congr rfl fun P' _ => h3 P', ← sum_image (f := (circuit b m T).faultRate (strength 1 1))
      hinj.injOn]
    refine sum_le_sum_of_subset_of_nonneg (fun μ hμ => ?_) fun μ _ _ =>
      (circuit b m T).faultRate_nonneg (strength_nonneg zero_le_one zero_le_one) μ
    obtain ⟨P', hP', rfl⟩ := mem_image.1 hμ
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, Option.bind_eq_some_iff.2 ⟨w, ?_, he⟩⟩, rfl⟩
    simp only [TimedCircuit.wire, hop, ite_true]
    exact (mem_filter.1 hP').2
  rw [nsmul_eq_mul] at h2
  have h3 : (#(linkLocations b m T e) : ℝ) ≤ 36 := by linarith
  exact_mod_cast h3

/-- **The links that occur are local stochastic** with rate `36 p`, for local stochastic noise of
rate `p` on the operations of the circuit. -/
theorem isLocalStochastic_pushWeight_of_isLocationStochastic (hm : 1 ≤ m)
    {w : Finset (circuit b m T).Mech → ℝ} {p : ℝ} (hw : IsLocationStochastic location w p)
    (hp : 0 ≤ p) :
    IsLocalStochastic (pushWeight (matchingGraph b m T).edgeLab w) (fun _ => 36 * p) := by
  have hL : ∀ (μ : (circuit b m T).Mech) (e : (matchingGraph b m T).Edge),
      (matchingGraph b m T).edgeLab μ = some e → location μ ∈ linkLocations b m T e.val := by
    intro μ e h
    exact mem_image_of_mem _
      (mem_filter.2 ⟨mem_univ _, (matchingGraph b m T).edgeLab_eq_some.1 h⟩)
  have h := hw.pushWeight hp (matchingGraph b m T).edgeLab (fun e => linkLocations b m T e.val) hL
    (N := 36) fun e => card_linkLocations_le hm e.val
  exact_mod_cast h

end FowlerCircuit
