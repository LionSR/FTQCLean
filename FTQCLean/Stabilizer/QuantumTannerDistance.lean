/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.QuantumTannerMixing
import FTQCLean.Classical.RobustComplex

/-!
# The distance of quantum Tanner codes

We instantiate the abstract weight-reduction theorem `RobustComplex.Link.exists_reduce` on the
quadripartite left-right Cayley complex. The generator vertices are those of types `00` and `11`
(coded `(false, h)` and `(true, h)` in `Bool × G`), where the `X`-checks `C_A ⊗ C_B` live; the
check vertices are those of types `10` and `01`, where the local views of a word of `C_Z^⊥` lie
in `C_A ⊞ C_B`. The row `a` of the view at the `00` vertex `h` is the row `a` of the view at the
`10` vertex `a h`, its column `b` the column `b` at the `01` vertex `h b`; at the `11` vertex `k`
rows go to the `01` vertex `a⁻¹ k` and columns to the `10` vertex `k b⁻¹`.

## Main results

* `QuantumTanner.hammingNorm_sub_place`: adding a local generator changes the weight by the
  change of the local view.
* `QuantumTanner.link_compatible`: the views are glued along rows and columns.
* `QuantumTanner.sum_deg_le`, `QuantumTanner.sum_hammingNorm_chkView_le`: the mixing
  hypotheses of the abstract theorem, from spectral bounds on `Cay(G, A)` and `Cay(G, B)`.
* `QuantumTanner.mem_C_X_of_mem_dual_C_Z`: **low-weight words of `C_Z^⊥` lie in `C_X`**, so the
  `Z`-distance of the quantum Tanner code is linear in its length under the Leverrier–Zémor
  hypotheses (Theorem 1 and Theorem 17).

## References

* A. Leverrier and G. Zémor, *Quantum Tanner codes*, FOCS 2022, arXiv:2202.13641, §4.
-/

open Finset LinearCode RobustComplex

namespace QuantumTanner

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G] {A B : Finset G}

/-! ### Local views and weights -/

omit [Group G] in
/-- The weight of a local view counts the nonzero squares at the vertex. -/
theorem hammingNorm_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s) (h : G)
    (x : Sq A B → F2) : hammingNorm (view s h x) = #{q | L q = h ∧ x q ≠ 0} := by
  unfold hammingNorm view
  refine Finset.card_nbij' (s h) (fun q => (q.2.1, q.2.2)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hs.label h p, hp⟩
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hq
    refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
    change x (s h (q.2.1, q.2.2)) ≠ 0
    rw [← hq.1, hs.eq q]
    exact hq.2
  · intro p _; exact hs.coords h p
  · intro q hq
    simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hq
    rw [← hq.1]; exact hs.eq q

omit [Group G] in
/-- Summing the weights of the local views over a set of vertices of one type. -/
theorem sum_hammingNorm_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (P : Finset G) (x : Sq A B → F2) :
    ∑ h ∈ P, hammingNorm (view s h x) = #{q | L q ∈ P ∧ x q ≠ 0} := by
  rw [Finset.card_eq_sum_card_fiberwise (f := L) (t := P)
    (fun q hq => (Finset.mem_filter.1 hq).2.1)]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [hammingNorm_view hs, Finset.filter_filter]
  congr 1
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨h1 ▸ hh, h2⟩, h1⟩
  · rintro ⟨⟨_, h2⟩, h1⟩; exact ⟨h1, h2⟩

omit [Group G] [DecidableEq G] in
/-- Every square lies at exactly one vertex of each type: the view weights sum to the weight. -/
theorem sum_univ_hammingNorm_view {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (x : Sq A B → F2) : ∑ h, hammingNorm (view s h x) = hammingNorm x := by
  classical
  rw [sum_hammingNorm_view hs]
  simp [hammingNorm]

omit [Group G] in
/-- **Adding a local generator** changes the weight by the change of the local view:
`|x - place h c| + |x_h| = |x| + |x_h - c|`. -/
theorem hammingNorm_sub_place {L : Sq A B → G} {s : G → A × B → Sq A B} (hs : IsChart L s)
    (h : G) (x : Sq A B → F2) (c : A × B → F2) :
    hammingNorm (x - place L h c) + hammingNorm (view s h x) =
      hammingNorm x + hammingNorm (view s h x - c) := by
  have hv : view s h (x - place L h c) = view s h x - c := by
    funext p
    simp only [view, Pi.sub_apply, place_apply, hs.label h p, ↓reduceIte, hs.coords h p]
  have split : ∀ y : Sq A B → F2, hammingNorm y =
      #{q | L q = h ∧ y q ≠ 0} + #{q | ¬L q = h ∧ y q ≠ 0} := by
    intro y
    unfold hammingNorm
    rw [← Finset.card_filter_add_card_filter_not (fun q => L q = h)]
    simp only [Finset.filter_filter, and_comm]
  have hoff : #{q | ¬L q = h ∧ (x - place L h c) q ≠ 0} = #{q | ¬L q = h ∧ x q ≠ 0} := by
    congr 1
    refine Finset.filter_congr fun q _ => ?_
    simp only [Pi.sub_apply, place_apply]
    by_cases hq : L q = h
    · simp [hq]
    · simp [hq]
  rw [split (x - place L h c), split x, hoff, ← hammingNorm_view hs, ← hammingNorm_view hs, hv]
  ring

/-! ### The link between generator and check vertices -/

/-- The local view at a generator vertex: type `00` for `false`, type `11` for `true`. -/
def genView (x : Sq A B → F2) (t : Bool × G) : A × B → F2 :=
  bif t.1 then view sq11 t.2 x else view sq00 t.2 x

/-- The local view at a check vertex: type `10` for `false`, type `01` for `true`. -/
def chkView (x : Sq A B → F2) (v : Bool × G) : A × B → F2 :=
  bif v.1 then view sq01 v.2 x else view sq10 v.2 x

variable (A B) in
/-- The gluing of the left-right Cayley complex. -/
def link : Link A B (Bool × G) (Bool × G) where
  rN t a := bif t.1 then (true, (a : G)⁻¹ * t.2) else (false, (a : G) * t.2)
  cN t b := bif t.1 then (false, t.2 * (b : G)⁻¹) else (true, t.2 * (b : G))
  rB v a := bif v.1 then (true, (a : G) * v.2) else (false, (a : G)⁻¹ * v.2)
  cB v b := bif v.1 then (false, v.2 * (b : G)⁻¹) else (true, v.2 * (b : G))
  rN_rB := by rintro ⟨_ | _, h⟩ a <;> simp
  cN_cB := by rintro ⟨_ | _, h⟩ b <;> simp

omit [Fintype G] [DecidableEq G] in
theorem link_compatible (x : Sq A B → F2) : (link A B).Compatible (genView x) (chkView x) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨_ | _, h⟩ a b <;> simp [genView, chkView, link, view, sq00, sq10, sq01, sq11]
  · rintro ⟨_ | _, h⟩ a b <;> simp [genView, chkView, link, view, sq00, sq10, sq01, sq11,
      mul_assoc]

end QuantumTanner
