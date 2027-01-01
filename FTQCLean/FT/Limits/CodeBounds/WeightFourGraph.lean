/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Limits.CodeBounds.LevelBound
import FTQCLean.ForMathlib.Fintype.Enumeration
import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Codes of weight 4 on a graph: `d = O(√n)`

The main theorem is `WeightFour.sq_le_of_graph`; see its docstring for the hypotheses and for its
relation to the conjecture of Wei, Han, He, Li and Liu (arXiv:2601.19848) that every code with
generators of weight at most `4` has `d = O(√n)`.

The qubits are the edges of a multigraph of degree at most `4`. A breadth-first search from a
vertex `o` has spheres that grow by at most `4` per step when, at every vertex with at least three
edges, every edge is linked to two others (`card_sphere_succ_le`); the level lemma
`StabCode.exists_level_card_ge` turns this into a distance bound.
-/

open Finset

namespace WeightFour

variable {ι V : Type*} (s t : ι → V)

/-! ## A multigraph whose edges are the qubits -/

/-- The edge `e` joins `x` and `y`. -/
def Joins (e : ι) (x y : V) : Prop := (s e = x ∧ t e = y) ∨ (s e = y ∧ t e = x)

/-- The edges at the vertex `v`. -/
def star [Fintype ι] [DecidableEq V] (v : V) : Finset ι := univ.filter fun e => s e = v ∨ t e = v

/-- The other end of the edge `e` seen from `v`. -/
def other [DecidableEq V] (e : ι) (v : V) : V := if s e = v then t e else s e

/-- The edges `a` and `b` at `v` are *linked*: they are consecutive edges of a closed walk of length
`2`, `3` or `4` through `v` (`v —a— u … w —b— v`), whose other edges differ from `a` and `b`. -/
def Linked [Fintype ι] [DecidableEq V] (v : V) (a b : ι) : Prop :=
  a ∈ star s t v ∧ b ∈ star s t v ∧ a ≠ b ∧
    (other s t a v = other s t b v ∨ (∃ c, Joins s t c (other s t a v) (other s t b v)) ∨
      ∃ x c c', Joins s t c (other s t a v) x ∧ Joins s t c' x (other s t b v) ∧ c ≠ a ∧ c' ≠ b)

variable {s t}

section Basic

variable [Fintype ι] [DecidableEq V]

omit [Fintype ι] [DecidableEq V] in
theorem Joins.symm {e : ι} {x y : V} (h : Joins s t e x y) : Joins s t e y x := by
  unfold Joins at *
  tauto

theorem mem_star_of_joins {e : ι} {x y : V} (h : Joins s t e x y) : e ∈ star s t x := by
  simp only [star, mem_filter, mem_univ, true_and]
  unfold Joins at h
  tauto

theorem joins_other {e : ι} {v : V} (h : e ∈ star s t v) : Joins s t e v (other s t e v) := by
  simp only [star, mem_filter, mem_univ, true_and] at h
  unfold Joins other
  by_cases hs : s e = v
  · simp [hs]
  · simp only [hs, ite_false]
    tauto

omit [Fintype ι] in
theorem other_eq_of_joins (hst : ∀ e, s e ≠ t e) {e : ι} {x y : V} (h : Joins s t e x y) :
    other s t e x = y := by
  unfold other
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [h1, h2]
  · have hsx : s e ≠ x := fun h => hst e (h.trans h2.symm)
    rw [ite_eq_right hsx]
    exact h1

theorem Linked.symm {v : V} {a b : ι} (h : Linked s t v a b) :
    Linked s t v b a := by
  obtain ⟨ha, hb, hab, h⟩ := h
  refine ⟨hb, ha, Ne.symm hab, ?_⟩
  rcases h with h | ⟨c, hc⟩ | ⟨x, c, c', hc, hc', hca, hcb⟩
  · exact Or.inl h.symm
  · exact Or.inr (Or.inl ⟨c, hc.symm⟩)
  · exact Or.inr (Or.inr ⟨x, c', c, hc'.symm, hc.symm, hcb, hca⟩)

end Basic

/-! ## Breadth-first distances -/

section BFS

variable [Fintype ι] [DecidableEq V]

/-- `D` is the breadth-first distance from `o` in the multigraph: `0` only at `o`, changing by at
most `1` along every edge, and every other vertex has a neighbour one step closer. -/
structure IsBFS (s t : ι → V) (D : V → ℕ) (o : V) : Prop where
  zero : D o = 0
  eq_of_zero : ∀ v, D v = 0 → v = o
  edge : ∀ e, D (s e) ≤ D (t e) + 1 ∧ D (t e) ≤ D (s e) + 1
  parent : ∀ w, 0 < D w → ∃ e ∈ star s t w, D (other s t e w) + 1 = D w

variable {D : V → ℕ} {o : V}

theorem IsBFS.joins (h : IsBFS s t D o) {e : ι} {x y : V} (hj : Joins s t e x y) :
    D x ≤ D y + 1 ∧ D y ≤ D x + 1 := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h.edge e
  · exact (h.edge e).symm

/-- The parent edges of `w`. -/
def par (s t : ι → V) (D : V → ℕ) (w : V) : Finset ι :=
  (star s t w).filter fun e => D (other s t e w) + 1 = D w

/-- The child edges of `v`. -/
def chi (s t : ι → V) (D : V → ℕ) (v : V) : Finset ι :=
  (star s t v).filter fun e => D (other s t e v) = D v + 1

/-- **The key step.** If `a` and `b` are linked at `v`, `a` leads closer to `o` and `b` leads to a
vertex `w` one step farther than `v`, then `w` has a parent edge other than `b`. -/
theorem exists_par_ne (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o) {v : V} {a b : ι}
    (hl : Linked s t v a b) (ha : D (other s t a v) + 1 ≤ D v)
    (hb : D (other s t b v) = D v + 1) :
    ∃ c ∈ par s t D (other s t b v), c ≠ b := by
  obtain ⟨-, -, -, hl⟩ := hl
  rcases hl with h2 | ⟨c, hc⟩ | ⟨x, c, c', hc, hc', -, hcb⟩
  · rw [h2] at ha
    omega
  · have := h.joins hc
    omega
  · have h1 := h.joins hc
    have h2 := h.joins hc'
    have hx : D x = D v := by omega
    refine ⟨c', ?_, hcb⟩
    have hxw : x ≠ other s t b v := fun e => by rw [e] at hx; omega
    simp only [par, mem_filter]
    refine ⟨mem_star_of_joins hc'.symm, ?_⟩
    rw [other_eq_of_joins hst hc'.symm]
    omega

omit [Fintype ι] [DecidableEq V] in
/-- Five distinct elements do not fit in a set of at most four. -/
theorem false_of_five {A : Finset ι} (hA : A.card ≤ 4) {a b c d e : ι}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A) (he : e ∈ A) (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hae : a ≠ e) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e) (hcd : c ≠ d)
    (hce : c ≠ e) (hde : d ≠ e) : False := by
  classical
  have hsub : ({a, b, c, d, e} : Finset ι) ⊆ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have h5 : ({a, b, c, d, e} : Finset ι).card = 5 := by
    simp [card_insert_of_notMem, *]
  have := card_le_card hsub
  omega

omit [Fintype ι] [DecidableEq V] in
/-- Three distinct elements give a set of at least three. -/
theorem three_le_card {A : Finset ι} {a b c : ι} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ A.card := by
  classical
  have hsub : ({a, b, c} : Finset ι) ⊆ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h3 : ({a, b, c} : Finset ι).card = 3 := card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩
  have := card_le_card hsub
  omega

theorem mem_star_of_mem_par {w : V} {e : ι} (he : e ∈ par s t D w) : e ∈ star s t w :=
  (mem_filter.1 he).1

theorem mem_star_of_mem_chi {w : V} {e : ι} (he : e ∈ chi s t D w) : e ∈ star s t w :=
  (mem_filter.1 he).1


theorem card_par_add_card_chi_le (hdeg : ∀ v, (star s t v).card ≤ 4) (v : V) :
    (par s t D v).card + (chi s t D v).card ≤ 4 := by
  classical
  have hdisj : Disjoint (par s t D v) (chi s t D v) := by
    refine disjoint_left.2 fun e h1 h2 => ?_
    simp only [par, chi, mem_filter] at h1 h2
    omega
  rw [← card_union_of_disjoint hdisj]
  exact (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans (hdeg v)

/-- **A single-parent child has a single-parent parent.** -/
theorem card_par_eq_one_of_child (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o)
    (hdeg : ∀ v, (star s t v).card ≤ 4)
    (hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b)
    {w : V} {f : ι} (hw : par s t D w = {f}) (hv : 0 < D (other s t f w)) :
    (par s t D (other s t f w)).card = 1 := by
  classical
  set v := other s t f w
  have hf : f ∈ par s t D w := by rw [hw]; exact mem_singleton_self f
  have hfw : f ∈ star s t w := mem_star_of_mem_par hf
  have hDw : D v + 1 = D w := (mem_filter.1 hf).2
  have hj : Joins s t f v w := (joins_other hfw).symm
  have hfv : f ∈ star s t v := mem_star_of_joins hj
  have hov : other s t f v = w := other_eq_of_joins hst hj
  have hfpar : f ∉ par s t D v := fun h' => by
    have := (mem_filter.1 h').2
    rw [hov] at this
    omega
  obtain ⟨e0, he0, he0'⟩ := h.parent v hv
  by_contra hne
  have hlt : 1 < (par s t D v).card := by
    have : (par s t D v).Nonempty := ⟨e0, mem_filter.2 ⟨he0, he0'⟩⟩
    have := this.card_pos
    omega
  obtain ⟨p1, hp1, p2, hp2, hp12⟩ := one_lt_card.1 hlt
  obtain ⟨a, b, hab, hla, hlb⟩ := hlink v (three_le_card hfv (mem_star_of_mem_par hp1)
    (mem_star_of_mem_par hp2) (fun e => hfpar (e ▸ hp1)) (fun e => hfpar (e ▸ hp2)) hp12) f hfv
  -- a linked partner that is a parent edge gives `w` a second parent
  have hnot (x : ι) (hx : Linked s t v f x) : x ∉ par s t D v := by
    intro hxp
    have hD : D (other s t f v) = D v + 1 := by rw [hov]; omega
    obtain ⟨c, hc, hcf⟩ := exists_par_ne hst h (hx.symm) (mem_filter.1 hxp).2.le hD
    rw [hov, hw, mem_singleton] at hc
    exact hcf hc
  have ha := hnot a hla
  have hb := hnot b hlb
  exact false_of_five (hdeg v) hfv (mem_star_of_mem_par hp1) (mem_star_of_mem_par hp2)
    hla.2.1 hlb.2.1 (fun e => hfpar (e ▸ hp1)) (fun e => hfpar (e ▸ hp2))
    hla.2.2.1 hlb.2.2.1 hp12 (fun e => ha (e ▸ hp1)) (fun e => hb (e ▸ hp1))
    (fun e => ha (e ▸ hp2)) (fun e => hb (e ▸ hp2)) hab

/-- **A vertex with one parent edge has at most one single-parent child edge.** -/
theorem eq_of_single_children (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o)
    (hdeg : ∀ v, (star s t v).card ≤ 4)
    (hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b)
    {v : V} {e f f' : ι} (hv : par s t D v = {e}) (hf : f ∈ chi s t D v) (hf' : f' ∈ chi s t D v)
    (hw : par s t D (other s t f v) = {f}) (hw' : par s t D (other s t f' v) = {f'}) :
    f = f' := by
  classical
  have he : e ∈ par s t D v := by rw [hv]; exact mem_singleton_self e
  have hDe : D (other s t e v) + 1 ≤ D v := (mem_filter.1 he).2.le
  have hnot {g : ι} (hg : g ∈ chi s t D v) (hg1 : par s t D (other s t g v) = {g}) {x : ι}
      (hx : Linked s t v e x) : x ≠ g := by
    rintro rfl
    obtain ⟨c, hc, hcx⟩ := exists_par_ne hst h hx hDe (mem_filter.1 hg).2
    rw [hg1, mem_singleton] at hc
    exact hcx hc
  have hef (g : ι) (hg : g ∈ chi s t D v) : e ≠ g := by
    rintro rfl
    have h1 := (mem_filter.1 he).2
    have h2 := (mem_filter.1 hg).2
    omega
  by_contra hne
  obtain ⟨a, b, hab, hla, hlb⟩ := hlink v (three_le_card (mem_star_of_mem_par he)
    (mem_star_of_mem_chi hf) (mem_star_of_mem_chi hf') (hef f hf) (hef f' hf') hne) e
    (mem_star_of_mem_par he)
  exact false_of_five (hdeg v) (mem_star_of_mem_par he) (mem_star_of_mem_chi hf)
    (mem_star_of_mem_chi hf') hla.2.1 hlb.2.1 (hef f hf) (hef f' hf') hla.2.2.1 hlb.2.2.1 hne
    (hnot hf hw hla).symm (hnot hf hw hlb).symm (hnot hf' hw' hla).symm
    (hnot hf' hw' hlb).symm hab

/-! ## Linear growth of spheres -/

theorem joins_of_mem_star (hst : ∀ e, s e ≠ t e) {e : ι} {w : V} (he : e ∈ star s t w) :
    Joins s t e (other s t e w) w ∧ other s t e (other s t e w) = w :=
  ⟨(joins_other he).symm, other_eq_of_joins hst (joins_other he).symm⟩

variable [Fintype V]

/-- The vertices of the sphere of radius `r` with exactly one parent edge. -/
def single (s t : ι → V) (D : V → ℕ) (r : ℕ) : Finset V :=
  (Fintype.fiber D r).filter fun w => (par s t D w).card = 1

theorem sphere_zero (h : IsBFS s t D o) : Fintype.fiber D 0 = {o} := by
  ext v
  simp only [Fintype.mem_fiber, mem_singleton]
  exact ⟨h.eq_of_zero v, fun hv => hv ▸ h.zero⟩

theorem card_sphere_one_le (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o)
    (hdeg : ∀ v, (star s t v).card ≤ 4) : (Fintype.fiber D 1).card ≤ 4 := by
  have hsub : Fintype.fiber D 1 ⊆ (star s t o).image fun e => other s t e o := by
    intro w hw
    rw [Fintype.mem_fiber] at hw
    obtain ⟨e, he, hDe⟩ := h.parent w (by omega)
    have ho : other s t e w = o := h.eq_of_zero _ (by omega)
    obtain ⟨hj, hoo⟩ := joins_of_mem_star hst he
    rw [ho] at hj hoo
    exact mem_image.2 ⟨e, mem_star_of_joins hj, hoo⟩
  exact (card_le_card hsub).trans (card_image_le.trans (hdeg o))

theorem card_single_succ_le (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o)
    (hdeg : ∀ v, (star s t v).card ≤ 4)
    (hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b)
    {r : ℕ} (hr : 0 < r) : (single s t D (r + 1)).card ≤ (single s t D r).card := by
  classical
  let φ : V → V := fun w => if hne : (par s t D w).Nonempty then other s t hne.choose w else w
  have hφ {w : V} {f : ι} (hw : par s t D w = {f}) : φ w = other s t f w := by
    have hne : (par s t D w).Nonempty := by rw [hw]; exact singleton_nonempty f
    have hc : ∀ hne' : (par s t D w).Nonempty, hne'.choose = f := fun hne' =>
      mem_singleton.1 ((Finset.ext_iff.1 hw hne'.choose).1 hne'.choose_spec)
    simp only [φ]
    rw [dite_eq_left_of_eq_true (eq_true hne), hc]
  have hsingle {w : V} {r' : ℕ} (hw : w ∈ (single s t D r' : Set V)) :
      D w = r' ∧ ∃ f, par s t D w = {f} := by
    rw [mem_coe] at hw
    simp only [single, mem_filter, Fintype.mem_fiber] at hw
    exact ⟨hw.1, card_eq_one.1 hw.2⟩
  refine card_le_card_of_injOn φ (fun w hw => ?_) (fun w1 hw1 w2 hw2 h12 => ?_)
  · obtain ⟨hDw, f, hf⟩ := hsingle hw
    have hfp : f ∈ par s t D w := by rw [hf]; exact mem_singleton_self f
    have hD := (mem_filter.1 hfp).2
    rw [mem_coe, hφ hf]
    simp only [single, mem_filter, Fintype.mem_fiber]
    exact ⟨by omega, card_par_eq_one_of_child hst h hdeg hlink hf (by omega)⟩
  · obtain ⟨hDw1, f1, hf1⟩ := hsingle hw1
    obtain ⟨hDw2, f2, hf2⟩ := hsingle hw2
    rw [hφ hf1, hφ hf2] at h12
    have hf1p : f1 ∈ par s t D w1 := by rw [hf1]; exact mem_singleton_self f1
    have hf2p : f2 ∈ par s t D w2 := by rw [hf2]; exact mem_singleton_self f2
    obtain ⟨hj1, ho1⟩ := joins_of_mem_star hst (mem_star_of_mem_par hf1p)
    obtain ⟨hj2, ho2⟩ := joins_of_mem_star hst (mem_star_of_mem_par hf2p)
    have hD1 := (mem_filter.1 hf1p).2
    have hD2 := (mem_filter.1 hf2p).2
    set v := other s t f1 w1
    rw [← h12] at hj2 ho2 hD2
    have hv1 : (par s t D v).card = 1 :=
      card_par_eq_one_of_child hst h hdeg hlink hf1 (show 0 < D v by omega)
    obtain ⟨e, he⟩ := card_eq_one.1 hv1
    have hc1 : f1 ∈ chi s t D v := mem_filter.2 ⟨mem_star_of_joins hj1, by rw [ho1]; omega⟩
    have hc2 : f2 ∈ chi s t D v := mem_filter.2 ⟨mem_star_of_joins hj2, by rw [ho2]; omega⟩
    have := eq_of_single_children hst h hdeg hlink he hc1 hc2 (by rw [ho1]; exact hf1)
      (by rw [ho2]; exact hf2)
    rw [← ho1, ← ho2, this]

theorem card_single_le_four (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o)
    (hdeg : ∀ v, (star s t v).card ≤ 4)
    (hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b) :
    ∀ r, 0 < r → (single s t D r).card ≤ 4
  | 0, h0 => absurd h0 (lt_irrefl 0)
  | 1, _ => ((card_le_card (filter_subset _ _)).trans (card_sphere_one_le hst h hdeg))
  | r + 2, _ => (card_single_succ_le hst h hdeg hlink (by omega)).trans
      (card_single_le_four hst h hdeg hlink (r + 1) (by omega))

/-- Both sides count the edges between the spheres `r` and `r + 1`. -/
theorem sum_card_par_eq (hst : ∀ e, s e ≠ t e) (r : ℕ) :
    ∑ w ∈ Fintype.fiber D (r + 1), (par s t D w).card = ∑ v ∈ Fintype.fiber D r, (chi s t D v).card
        := by
  classical
  have h1 (w : V) (hw : w ∈ Fintype.fiber D (r + 1)) : (par s t D w).card =
      ∑ v ∈ Fintype.fiber D r, ((par s t D w).filter fun e => other s t e w = v).card :=
    card_eq_sum_card_fiberwise fun e he => by
      have := (mem_filter.1 (mem_coe.1 he)).2
      rw [Fintype.mem_fiber] at hw
      rw [mem_coe, Fintype.mem_fiber]
      omega
  have h2 (v : V) (hv : v ∈ Fintype.fiber D r) : (chi s t D v).card =
      ∑ w ∈ Fintype.fiber D (r + 1), ((chi s t D v).filter fun e => other s t e v = w).card :=
    card_eq_sum_card_fiberwise fun e he => by
      have := (mem_filter.1 (mem_coe.1 he)).2
      rw [Fintype.mem_fiber] at hv
      rw [mem_coe, Fintype.mem_fiber]
      omega
  rw [sum_congr rfl h1, sum_congr rfl h2, sum_comm]
  refine sum_congr rfl fun v hv => sum_congr rfl fun w hw => congrArg card ?_
  rw [Fintype.mem_fiber] at hv hw
  ext e
  simp only [mem_filter, par, chi]
  constructor
  · rintro ⟨⟨he, -⟩, rfl⟩
    obtain ⟨hj, ho⟩ := joins_of_mem_star hst he
    exact ⟨⟨mem_star_of_joins hj, by rw [ho]; omega⟩, ho⟩
  · rintro ⟨⟨he, -⟩, rfl⟩
    obtain ⟨hj, ho⟩ := joins_of_mem_star hst he
    exact ⟨⟨mem_star_of_joins hj, by rw [ho]; omega⟩, ho⟩

/-- **Linear growth of spheres.** -/
theorem card_sphere_succ_le (hst : ∀ e, s e ≠ t e) (h : IsBFS s t D o)
    (hdeg : ∀ v, (star s t v).card ≤ 4)
    (hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b)
    (r : ℕ) : (Fintype.fiber D (r + 1)).card ≤ (Fintype.fiber D r).card + 4 := by
  classical
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact (card_sphere_one_le hst h hdeg).trans (Nat.le_add_left _ _)
  have hpar (w : V) (hw : 0 < D w) : 1 ≤ (par s t D w).card := by
    obtain ⟨e, he, hDe⟩ := h.parent w hw
    exact card_pos.2 ⟨e, mem_filter.2 ⟨he, hDe⟩⟩
  have hA : 2 * (Fintype.fiber D (r + 1)).card ≤
      ∑ w ∈ Fintype.fiber D (r + 1), (par s t D w).card + (single s t D (r + 1)).card := by
    rw [single, card_filter, ← sum_add_distrib, mul_comm, ← smul_eq_mul, ← sum_const]
    refine sum_le_sum fun w hw => ?_
    have := hpar w (by rw [Fintype.mem_fiber] at hw; omega)
    split_ifs <;> omega
  have hB : ∑ v ∈ Fintype.fiber D r, (chi s t D v).card ≤
      2 * (Fintype.fiber D r).card + (single s t D r).card := by
    rw [single, card_filter, mul_comm, ← smul_eq_mul, ← sum_const, ← sum_add_distrib]
    refine sum_le_sum fun v hv => ?_
    have h1 := hpar v (by rw [Fintype.mem_fiber] at hv; omega)
    have h2 := card_par_add_card_chi_le (D := D) hdeg v
    split_ifs <;> omega
  have h1 := card_single_le_four hst h hdeg hlink r hr
  have h2 := card_single_le_four hst h hdeg hlink (r + 1) (by omega)
  rw [sum_card_par_eq hst r] at hA
  omega

/-- `|V| ≤ n + 1`: every vertex other than `o` has a parent edge, and different vertices have
different parent edges. -/
theorem card_vertices_le (h : IsBFS s t D o) : Fintype.card V ≤ Fintype.card ι + 1 := by
  let up : ι → V := fun e => if D (s e) ≤ D (t e) then t e else s e
  have hsub : univ.erase o ⊆ univ.image up := by
    intro w hw
    have hwo : w ≠ o := ne_of_mem_erase hw
    have hpos : 0 < D w := Nat.pos_of_ne_zero fun h0 => hwo (h.eq_of_zero w h0)
    obtain ⟨e, he, hDe⟩ := h.parent w hpos
    refine mem_image.2 ⟨e, mem_univ e, ?_⟩
    simp only [star, mem_filter, mem_univ, true_and] at he
    simp only [up, other] at hDe ⊢
    rcases he with hs | ht
    · rw [ite_eq_left hs] at hDe
      rw [hs, ite_eq_right (by omega)]
    · by_cases hs : s e = w
      · rw [ite_eq_left hs] at hDe
        rw [hs, ite_eq_right (by rw [ht] at hDe; omega)]
      · rw [ite_eq_right hs] at hDe
        rw [ht, ite_eq_left (by omega)]
  have := card_le_card hsub
  rw [card_erase_of_mem (mem_univ o), card_univ] at this
  have h2 := card_image_le (s := (univ : Finset ι)) (f := up)
  rw [card_univ] at h2
  omega

omit [Fintype ι] [DecidableEq V] in
theorem sum_card_sphere_le (j : ℕ) :
    ∑ i ∈ range (j + 1), (Fintype.fiber D i).card ≤ Fintype.card V := by
  classical
  have hdisj : (range (j + 1) : Set ℕ).PairwiseDisjoint (Fintype.fiber D) := by
    intro i _ i' _ hii'
    refine disjoint_left.2 fun p hp hp' => hii' ?_
    rw [Fintype.mem_fiber] at hp hp'
    rw [← hp, ← hp']
  rw [← card_biUnion hdisj, ← card_univ]
  exact card_le_card (subset_univ _)

/-- The level of an edge: the distance of its nearer end. -/
def edgeLevel (s t : ι → V) (D : V → ℕ) (e : ι) : ℕ := min (D (s e)) (D (t e))

omit [Fintype ι] [Fintype V] [DecidableEq V] in
theorem edgeLevel_of_joins {e : ι} {x y : V} (hj : Joins s t e x y) :
    edgeLevel s t D e = min (D x) (D y) := by
  rcases hj with ⟨hs, ht⟩ | ⟨hs, ht⟩
  · rw [edgeLevel, hs, ht]
  · rw [edgeLevel, hs, ht, min_comm]

theorem card_level_le (hdeg : ∀ v, (star s t v).card ≤ 4) (j : ℕ) :
    (Fintype.fiber (edgeLevel s t D) j).card ≤ 4 * (Fintype.fiber D j).card := by
  classical
  have hsub : Fintype.fiber (edgeLevel s t D) j ⊆ (Fintype.fiber D j).biUnion (star s t) := by
    intro e he
    have he' : edgeLevel s t D e = j := by simpa [Fintype.fiber] using he
    rw [edgeLevel] at he'
    refine mem_biUnion.2 ?_
    by_cases hle : D (s e) ≤ D (t e)
    · rw [min_eq_left hle] at he'
      exact ⟨s e, Fintype.mem_fiber.2 he', by simp [star]⟩
    · rw [min_eq_right (by omega)] at he'
      exact ⟨t e, Fintype.mem_fiber.2 he', by simp [star]⟩
  calc _ ≤ _ := card_le_card hsub
    _ ≤ ∑ v ∈ Fintype.fiber D j, (star s t v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ Fintype.fiber D j, 4 := sum_le_sum fun v _ => hdeg v
    _ = 4 * (Fintype.fiber D j).card := by rw [sum_const, smul_eq_mul, mul_comm]

/-! ## Generators on stars and short closed walks -/

/-- `x` and `y` are equal or joined by an edge. -/
def Near (s t : ι → V) (x y : V) : Prop := x = y ∨ ∃ e, Joins s t e x y

/-- The set `A` of edges lies on a closed walk `w₀ w₁ w₂ w₃ w₀` of length at most `4` (steps
between equal vertices are allowed, so cycles of length `2` and `3` are included). -/
def OnShortWalk (s t : ι → V) (A : Finset ι) : Prop :=
  ∃ w₀ w₁ w₂ w₃ : V, Near s t w₀ w₁ ∧ Near s t w₁ w₂ ∧ Near s t w₂ w₃ ∧ Near s t w₃ w₀ ∧
    ∀ e ∈ A, Joins s t e w₀ w₁ ∨ Joins s t e w₁ w₂ ∨ Joins s t e w₂ w₃ ∨ Joins s t e w₃ w₀

omit [Fintype V] in
theorem IsBFS.near (h : IsBFS s t D o) {x y : V} (hn : Near s t x y) :
    D x ≤ D y + 1 ∧ D y ≤ D x + 1 := by
  rcases hn with rfl | ⟨e, he⟩
  · omega
  · exact h.joins he

omit [Fintype V] in
/-- **The edge level changes by at most one across every generator** acting on the edges at one
vertex or on the edges of a closed walk of length at most `4`. -/
theorem isLevelFunction_edgeLevel (h : IsBFS s t D o) {G : Set (Pauli ι)}
    (hgen : ∀ g ∈ G, (∃ v, g.support ⊆ star s t v) ∨ OnShortWalk s t g.support) :
    StabCode.IsLevelFunction G (edgeLevel s t D) := by
  intro g hg p hp q hq
  rcases hgen g hg with ⟨v, hv⟩ | ⟨w₀, w₁, w₂, w₃, n₀, n₁, n₂, n₃, hw⟩
  · have hjp := joins_other (hv hp)
    have hjq := joins_other (hv hq)
    rw [edgeLevel_of_joins hjp, edgeLevel_of_joins hjq]
    have := h.joins hjp
    have := h.joins hjq
    omega
  · have c₀ := h.near n₀
    have c₁ := h.near n₁
    have c₂ := h.near n₂
    have c₃ := h.near n₃
    rcases hw p hp with h1 | h1 | h1 | h1 <;> rcases hw q hq with h2 | h2 | h2 | h2 <;>
      rw [edgeLevel_of_joins h1, edgeLevel_of_joins h2] <;> omega

end BFS

/-! ## Breadth-first search in a connected multigraph -/

section Graph

variable [Fintype ι] [DecidableEq V]

/-- The simple graph of the multigraph: two vertices are adjacent when an edge joins them. -/
def graph (s t : ι → V) : SimpleGraph V := SimpleGraph.fromRel fun x y => ∃ e, s e = x ∧ t e = y

omit [Fintype ι] [DecidableEq V] in
theorem exists_adj_dist_le {W : Type*} {Γ : SimpleGraph W} {u v : W} (q : Γ.Walk u v)
    (huv : u ≠ v) : ∃ x, Γ.Adj u x ∧ Γ.dist x v + 1 ≤ q.length := by
  cases q with
  | nil => exact absurd rfl huv
  | cons hadj q' =>
    refine ⟨_, hadj, ?_⟩
    rw [SimpleGraph.Walk.length_cons]
    exact Nat.succ_le_succ (SimpleGraph.dist_le q')

omit [Fintype ι] [DecidableEq V] in
theorem joins_of_adj {x y : V} (hadj : (graph s t).Adj x y) : ∃ e, Joins s t e x y := by
  rw [graph, SimpleGraph.fromRel_adj] at hadj
  rcases hadj.2 with ⟨e, h1, h2⟩ | ⟨e, h1, h2⟩
  · exact ⟨e, Or.inl ⟨h1, h2⟩⟩
  · exact ⟨e, Or.inr ⟨h1, h2⟩⟩

/-- **The graph distance from `o` is a breadth-first distance.** -/
theorem isBFS_dist (hst : ∀ e, s e ≠ t e) (hconn : (graph s t).Connected) (o : V) :
    IsBFS s t (fun v => (graph s t).dist o v) o := by
  refine ⟨SimpleGraph.dist_self, fun v hv => ?_, fun e => ?_, fun w hw => ?_⟩
  · rcases SimpleGraph.dist_eq_zero_iff_eq_or_not_reachable.1 hv with h | h
    · exact h.symm
    · exact absurd (hconn.preconnected o v) h
  · have hadj : (graph s t).Adj (s e) (t e) := by
      rw [graph, SimpleGraph.fromRel_adj]
      exact ⟨hst e, Or.inl ⟨e, rfl, rfl⟩⟩
    have := hadj.diff_dist_adj (u := o)
    omega
  · have hwo : w ≠ o := fun h => by rw [h, SimpleGraph.dist_self] at hw; omega
    obtain ⟨p, -, hp⟩ := hconn.exists_path_of_dist o w
    obtain ⟨x, hadj, hx⟩ := exists_adj_dist_le p.reverse hwo
    rw [SimpleGraph.Walk.length_reverse, hp, SimpleGraph.dist_comm] at hx
    obtain ⟨e, hj⟩ := joins_of_adj hadj
    have := hadj.diff_dist_adj (u := o)
    refine ⟨e, mem_star_of_joins hj, ?_⟩
    rw [other_eq_of_joins hst hj]
    omega

end Graph

/-! ## The distance bound -/

/-- **Weight-4 codes on a graph have `d = O(√n)`.** Let the qubits `ι` be the edges of a connected
multigraph on the vertices `V` (`s e ≠ t e` are the two ends of `e`), with at most `4` edges at
every vertex. Suppose that at every vertex `v` with at least three edges, every edge at `v` is
linked at `v` (`Linked`: consecutive on a closed walk of length at most `4`) to two different edges
(vertices with one or two edges need nothing), and every generator of the code acts on
the edges at one vertex or on the edges of a closed walk of length at most `4`. If the code encodes
a qubit and has distance at least `d`, then `d² ≤ 128 n + 384`.

The proof: in a breadth-first search, a vertex with one parent edge has at most one child with one
parent edge, and a vertex with several parent edges has none (`card_single_succ_le`). So the spheres
grow by at most `4` per step (`card_sphere_succ_le`), and `StabCode.exists_level_card_ge` applied to
the distance of the nearer end of each edge concludes. The argument was proposed by the coordinating
session of this project; the formal version uses the link of the parent edge.

**Relation to the conjecture** of Wei, Han, He, Li and Liu (arXiv:2601.19848, Section "Distance
limitations at low weight"), that every code with generators of weight at most `4` has `d = O(√n)`.
In a CSS code with checks of weight at most `4` in which every qubit lies in exactly two `X` checks,
the `X` checks are the vertices of such a multigraph, and a `Z` check of weight at most `4` meets
every vertex in an even number of edges, so it is a closed walk of length at most `4` or two
disjoint cycles of length `2`. This theorem covers that case under three further hypotheses: the
graph is connected, the `Z` generators are single closed walks, and at vertices with three or four
edges every edge is linked to two others. Edges with fewer link partners at such vertices, and
qubits in fewer or more than two `X` checks, are not covered. For the class of Wang et al.
(arXiv:2601.15446: every qubit in exactly two `X` and two `Z` checks, a cellulated closed surface)
the link of a vertex of degree `3` or `4` is a cycle, so the link hypothesis holds when every face
passes each vertex at most once; this containment is argued on paper and not formalized. -/
theorem sq_le_of_graph {ι V : Type*} [Fintype ι] [Finite V] [DecidableEq V]
    {S : StabCode ι} {G : Set (Pauli ι)} (hG : Subgroup.closure G = S.toSubgroup) {d : ℕ}
    (hd : S.DistGE d) (hk : 0 < S.numLogical) (s t : ι → V) (hst : ∀ e, s e ≠ t e)
    (hconn : (graph s t).Connected) (hdeg : ∀ v, (star s t v).card ≤ 4)
    (hlink : ∀ v, 3 ≤ (star s t v).card → ∀ e ∈ star s t v,
      ∃ a b, a ≠ b ∧ Linked s t v e a ∧ Linked s t v e b)
    (hgen : ∀ g ∈ G, (∃ v, g.support ⊆ star s t v) ∨ OnShortWalk s t g.support) :
    (d : ℝ) ^ 2 ≤ 128 * Fintype.card ι + 384 := by
  classical
  have := Fintype.ofFinite V
  obtain ⟨o⟩ := hconn.nonempty
  have h := isBFS_dist hst hconn o
  set D : V → ℕ := fun v => (graph s t).dist o v
  obtain ⟨j, hj⟩ := StabCode.exists_level_card_ge hG hd hk (isLevelFunction_edgeLevel h hgen)
  have hdj : (d : ℝ) ≤ 4 * (Fintype.fiber D j).card := by
    exact_mod_cast hj.trans (card_level_le (D := D) hdeg j)
  have hgr := StabCode.sq_sub_le_of_growth (C := 4) (by norm_num)
    (a := fun i => ((Fintype.fiber D i).card : ℝ)) (fun i => by positivity)
    (by rw [sphere_zero h, card_singleton]; norm_num)
    (fun i => by exact_mod_cast card_sphere_succ_le hst h hdeg hlink i) j ((d : ℝ) / 4)
    (by positivity) (by linarith)
  have hsum : ∑ i ∈ range (j + 1), ((Fintype.fiber D i).card : ℝ) ≤ Fintype.card ι + 1 := by
    have h1 := sum_card_sphere_le (D := D) j
    have h2 := card_vertices_le h
    have : ∑ i ∈ range (j + 1), (Fintype.fiber D i).card ≤ Fintype.card ι + 1 := h1.trans h2
    exact_mod_cast this
  nlinarith

end WeightFour
