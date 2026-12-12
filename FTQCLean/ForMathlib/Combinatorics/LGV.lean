/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Fintype.Perm

/-!
# The Lindström–Gessel–Viennot lemma

Let `V` be a finite linearly ordered set of vertices, and let `w : V → V → R` be edge weights in a
commutative ring. Any acyclic weighted digraph fits this setting: order the vertices
topologically and give non-edges weight `0`. A *path* from `a` to `b` is a strictly increasing
sequence of vertices from `a` to `b`, which we record as its vertex set `S` (with `a = min S`,
`b = max S`). Its weight `wt w S` is the product of `w x y` over consecutive vertices `x < y` of
`S`. Let `e a b` be the total weight of the paths from `a` to `b`.

**LGV lemma.** For sources `a : Fin n → V` and sinks `b : Fin n → V`,
`det (e (a i) (b j)) = ∑_σ sign σ ∑_P ∏_i wt (P i)`, where `P` ranges over the
*non-intersecting* path systems (pairwise disjoint vertex sets) with `P i` a path from `a i` to
`b (σ i)`.

The proof expands the determinant into signed path systems and cancels the intersecting ones
with the tail-swapping involution: take the least vertex `v` shared by two paths, the two least
indices `i < j` of paths through `v`, and exchange the parts of `P i` and `P j` after `v`. This
preserves the weight and the vertices shared by two paths, and flips the sign of `σ`.

## Main results

* `LGV.wt_split`: the weight of a path is multiplicative under cutting at a vertex.
* `LGV.det_eq`: the Lindström–Gessel–Viennot lemma.
* `LGV.det_eq_of_unique`: when only the identity admits non-intersecting systems, the determinant
  is the total weight of the non-intersecting systems from `a i` to `b i`.

## References

* B. Lindström, *On the vector representations of induced matroids*, Bull. London Math. Soc. 5
  (1973), 85–90.
* I. Gessel, G. Viennot, *Binomial determinants, paths, and hook length formulae*, Adv. Math. 58
  (1985), 300–321.
-/

open Finset Equiv

namespace LGV

variable {V : Type*} [LinearOrder V] {R : Type*} [CommRing R]

/-! ### Paths as vertex sets -/

/-- Consecutive pairs `x < y` of `T`, with no vertex of `T` strictly between. -/
def cov (T : Finset V) : Finset (V × V) :=
  (T ×ˢ T).filter fun p => p.1 < p.2 ∧ ∀ y ∈ T, ¬(p.1 < y ∧ y < p.2)

/-- The weight of a path: the product of the weights of its steps. -/
def wt (w : V → V → R) (T : Finset V) : R := ∏ p ∈ cov T, w p.1 p.2

/-- `S` is the vertex set of a path from `a` to `b`. -/
def IsPath (a b : V) (S : Finset V) : Prop := a ∈ S ∧ b ∈ S ∧ ∀ x ∈ S, a ≤ x ∧ x ≤ b

instance (a b : V) : DecidablePred (IsPath a b) := fun _ => by unfold IsPath; infer_instance

lemma mem_cov {T : Finset V} {p : V × V} :
    p ∈ cov T ↔ p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 < p.2 ∧ ∀ y ∈ T, ¬(p.1 < y ∧ y < p.2) := by
  simp [cov, and_assoc]

lemma cov_split {T : Finset V} {v : V} (hv : v ∈ T) :
    cov T = cov (T.filter (· ≤ v)) ∪ cov (T.filter (v ≤ ·)) := by
  ext ⟨x, y⟩
  simp only [mem_union, mem_cov, mem_filter]
  constructor
  · rintro ⟨hx, hy, hxy, hb⟩
    rcases le_or_gt y v with hyv | hvy
    · exact Or.inl ⟨⟨hx, hxy.le.trans hyv⟩, ⟨hy, hyv⟩, hxy, fun z hz => hb z hz.1⟩
    · have hvx : v ≤ x := not_lt.1 fun hxv => hb v hv ⟨hxv, hvy⟩
      exact Or.inr ⟨⟨hx, hvx⟩, ⟨hy, hvx.trans hxy.le⟩, hxy, fun z hz => hb z hz.1⟩
  · rintro (⟨⟨hx, -⟩, ⟨hy, hyv⟩, hxy, hb⟩ | ⟨⟨hx, hvx⟩, ⟨hy, -⟩, hxy, hb⟩)
    · exact ⟨hx, hy, hxy, fun z hz hz' => hb z ⟨hz, hz'.2.le.trans hyv⟩ hz'⟩
    · exact ⟨hx, hy, hxy, fun z hz hz' => hb z ⟨hz, hvx.trans hz'.1.le⟩ hz'⟩

lemma disjoint_cov (T : Finset V) (v : V) :
    Disjoint (cov (T.filter (· ≤ v))) (cov (T.filter (v ≤ ·))) := by
  refine disjoint_left.2 fun p h1 h2 => ?_
  have h1 := mem_cov.1 h1
  have h2 := mem_cov.1 h2
  have := (mem_filter.1 h1.2.1).2
  have := (mem_filter.1 h2.1).2
  exact absurd h1.2.2.1 (not_lt.2 (by order))

/-- Cutting a path at one of its vertices. -/
theorem wt_split (w : V → V → R) {T : Finset V} {v : V} (hv : v ∈ T) :
    wt w T = wt w (T.filter (· ≤ v)) * wt w (T.filter (v ≤ ·)) := by
  rw [wt, cov_split hv, prod_union (disjoint_cov T v)]
  rfl

/-- Follow `S` up to `v`, then `T` after `v`. -/
def sw (v : V) (S T : Finset V) : Finset V := S.filter (· ≤ v) ∪ T.filter (v < ·)

lemma mem_sw {v u : V} {S T : Finset V} : u ∈ sw v S T ↔ (u ≤ v ∧ u ∈ S) ∨ (v < u ∧ u ∈ T) := by
  simp [sw, and_comm]

lemma sw_self (v : V) (S : Finset V) : sw v S S = S := by
  ext u
  rw [mem_sw]
  rcases le_or_gt u v with h | h
  · simp [h, not_lt.2 h]
  · simp [h, not_le.2 h]

lemma sw_sw (v : V) (S T : Finset V) : sw v (sw v S T) (sw v T S) = S := by
  ext u
  simp only [mem_sw]
  rcases le_or_gt u v with h | h
  · simp [h, not_lt.2 h]
  · simp [h, not_le.2 h]

lemma wt_sw (w : V → V → R) {v : V} {S T : Finset V} (hS : v ∈ S) (hT : v ∈ T) :
    wt w (sw v S T) = wt w (S.filter (· ≤ v)) * wt w (T.filter (v ≤ ·)) := by
  have hv : v ∈ sw v S T := mem_sw.2 (Or.inl ⟨le_rfl, hS⟩)
  rw [wt_split w hv]
  congr 2
  · ext u
    simp only [mem_filter, mem_sw]
    constructor
    · rintro ⟨⟨h, hu⟩ | ⟨h, -⟩, h'⟩
      · exact ⟨hu, h⟩
      · exact absurd h' (not_le.2 h)
    · rintro ⟨hu, h⟩
      exact ⟨Or.inl ⟨h, hu⟩, h⟩
  · ext u
    simp only [mem_filter, mem_sw]
    constructor
    · rintro ⟨⟨h, hu⟩ | ⟨h, hu⟩, h'⟩
      · exact ⟨le_antisymm h h' ▸ hT, h'⟩
      · exact ⟨hu, h'⟩
    · rintro ⟨hu, h⟩
      rcases h.eq_or_lt with rfl | h
      · exact ⟨Or.inl ⟨le_rfl, hS⟩, le_rfl⟩
      · exact ⟨Or.inr ⟨h, hu⟩, h.le⟩

lemma isPath_sw {a b a' b' v : V} {S T : Finset V} (hS : IsPath a b S) (hT : IsPath a' b' T)
    (hvS : v ∈ S) (hvT : v ∈ T) : IsPath a b' (sw v S T) := by
  have hav := (hS.2.2 v hvS).1
  have hvb := (hT.2.2 v hvT).2
  refine ⟨mem_sw.2 (Or.inl ⟨hav, hS.1⟩), ?_, fun x hx => ?_⟩
  · rcases hvb.eq_or_lt with h | h
    · exact mem_sw.2 (Or.inl ⟨h.ge, h ▸ hvS⟩)
    · exact mem_sw.2 (Or.inr ⟨h, hT.2.1⟩)
  · rcases mem_sw.1 hx with ⟨h, hx⟩ | ⟨h, hx⟩
    · exact ⟨(hS.2.2 x hx).1, h.trans hvb⟩
    · exact ⟨hav.trans h.le, (hT.2.2 x hx).2⟩

/-! ### Path systems and the tail-swapping involution -/

variable {n : ℕ}

/-- The indices of the paths through `u`. -/
def idx (P : Fin n → Finset V) (u : V) : Finset (Fin n) := univ.filter fun k => u ∈ P k

/-- The vertices lying on at least two paths. -/
def bad [Fintype V] (P : Fin n → Finset V) : Finset V := univ.filter fun u => 1 < #(idx P u)

/-- The paths are pairwise vertex-disjoint. -/
def NonInt (P : Fin n → Finset V) : Prop := ∀ k l, k ≠ l → Disjoint (P k) (P l)

instance : DecidablePred (NonInt (V := V) (n := n)) := fun _ => by
  unfold NonInt; infer_instance

lemma bad_nonempty_iff [Fintype V] (P : Fin n → Finset V) : (bad P).Nonempty ↔ ¬NonInt P := by
  constructor
  · rintro ⟨u, hu⟩ hP
    obtain ⟨k, hk, l, hl, hkl⟩ := one_lt_card.1 (mem_filter.1 hu).2
    exact disjoint_left.1 (hP k l hkl) (mem_filter.1 hk).2 (mem_filter.1 hl).2
  · intro hP
    simp only [NonInt, not_forall] at hP
    obtain ⟨k, l, hkl, hd⟩ := hP
    obtain ⟨u, hk, hl⟩ := not_disjoint_iff.1 hd
    exact ⟨u, mem_filter.2 ⟨mem_univ _, one_lt_card.2
      ⟨k, mem_filter.2 ⟨mem_univ _, hk⟩, l, mem_filter.2 ⟨mem_univ _, hl⟩, hkl⟩⟩⟩

/-- The least of a finset with at least two elements. -/
def fst (s : Finset (Fin n)) (hs : 1 < #s) : Fin n := s.min' (card_pos.1 (by omega))

/-- The second least of a finset with at least two elements. -/
def snd (s : Finset (Fin n)) (hs : 1 < #s) : Fin n :=
  (s.erase (fst s hs)).min' (card_pos.1 (by
    unfold fst; rw [card_erase_of_mem (min'_mem _ _)]; omega))

lemma fst_mem (s : Finset (Fin n)) (hs : 1 < #s) : fst s hs ∈ s := min'_mem _ _

lemma snd_mem_erase (s : Finset (Fin n)) (hs : 1 < #s) : snd s hs ∈ s.erase (fst s hs) :=
  min'_mem _ _

lemma fst_congr {s t : Finset (Fin n)} (h : s = t) (hs : 1 < #s) (ht : 1 < #t) :
    fst s hs = fst t ht := by subst h; rfl

lemma snd_congr {s t : Finset (Fin n)} (h : s = t) (hs : 1 < #s) (ht : 1 < #t) :
    snd s hs = snd t ht := by subst h; rfl

variable [Fintype V]

/-- The least vertex on two paths. -/
def piv (P : Fin n → Finset V) (h : (bad P).Nonempty) : V := (bad P).min' h

lemma one_lt_card_idx (P : Fin n → Finset V) (h : (bad P).Nonempty) :
    1 < #(idx P (piv P h)) := (mem_filter.1 (min'_mem _ h)).2

/-- The least index of a path through the pivot. -/
def ii (P : Fin n → Finset V) (h : (bad P).Nonempty) : Fin n :=
  fst (idx P (piv P h)) (one_lt_card_idx P h)

/-- The second least index of a path through the pivot. -/
def jj (P : Fin n → Finset V) (h : (bad P).Nonempty) : Fin n :=
  snd (idx P (piv P h)) (one_lt_card_idx P h)

lemma jj_ne_ii (P : Fin n → Finset V) (h : (bad P).Nonempty) : jj P h ≠ ii P h :=
  (mem_erase.1 (snd_mem_erase _ _)).1

lemma piv_mem_ii (P : Fin n → Finset V) (h : (bad P).Nonempty) : piv P h ∈ P (ii P h) := by
  have := fst_mem (idx P (piv P h)) (one_lt_card_idx P h)
  simp only [idx, mem_filter] at this
  exact this.2

lemma piv_mem_jj (P : Fin n → Finset V) (h : (bad P).Nonempty) : piv P h ∈ P (jj P h) := by
  have := (mem_erase.1 (snd_mem_erase (idx P (piv P h)) (one_lt_card_idx P h))).2
  simp only [idx, mem_filter] at this
  exact this.2

/-- The tail-swapped path system. -/
def swP (P : Fin n → Finset V) (h : (bad P).Nonempty) : Fin n → Finset V :=
  fun k => sw (piv P h) (P k) (P (swap (ii P h) (jj P h) k))

lemma swP_apply (P : Fin n → Finset V) (h : (bad P).Nonempty) (k : Fin n) :
    swP P h k = sw (piv P h) (P k) (P (swap (ii P h) (jj P h) k)) := rfl

lemma eq_or_eq_of_swap_ne {i j k : Fin n} (h : swap i j k ≠ k) : k = i ∨ k = j := by
  by_contra hk
  push Not at hk
  exact h (swap_apply_of_ne_of_ne hk.1 hk.2)

lemma piv_mem_of_swap_ne (P : Fin n → Finset V) (h : (bad P).Nonempty) {k : Fin n}
    (hk : swap (ii P h) (jj P h) k ≠ k) :
    piv P h ∈ P k ∧ piv P h ∈ P (swap (ii P h) (jj P h) k) := by
  rcases eq_or_eq_of_swap_ne hk with rfl | rfl
  · rw [swap_apply_left]
    exact ⟨piv_mem_ii P h, piv_mem_jj P h⟩
  · rw [swap_apply_right]
    exact ⟨piv_mem_jj P h, piv_mem_ii P h⟩

lemma idx_swP_of_le (P : Fin n → Finset V) (h : (bad P).Nonempty) {u : V} (hu : u ≤ piv P h) :
    idx (swP P h) u = idx P u := by
  ext k
  simp [idx, swP_apply, mem_sw, hu, not_lt.2 hu]

lemma idx_swP_of_lt (P : Fin n → Finset V) (h : (bad P).Nonempty) {u : V} (hu : piv P h < u) :
    idx (swP P h) u = (idx P u).map (swap (ii P h) (jj P h)).toEmbedding := by
  ext k
  simp only [idx, swP_apply, mem_sw, mem_map_equiv, mem_filter, mem_univ, true_and, hu,
    not_le.2 hu, false_and, true_and, false_or, symm_swap]

lemma bad_swP (P : Fin n → Finset V) (h : (bad P).Nonempty) : bad (swP P h) = bad P := by
  refine filter_congr fun u _ => ?_
  rcases le_or_gt u (piv P h) with hu | hu
  · rw [idx_swP_of_le P h hu]
  · rw [idx_swP_of_lt P h hu, card_map]

lemma piv_swP (P : Fin n → Finset V) (h : (bad P).Nonempty) (h' : (bad (swP P h)).Nonempty) :
    piv (swP P h) h' = piv P h := by
  unfold piv
  congr 1
  exact bad_swP P h

lemma ii_swP (P : Fin n → Finset V) (h : (bad P).Nonempty) (h' : (bad (swP P h)).Nonempty) :
    ii (swP P h) h' = ii P h :=
  fst_congr (by rw [piv_swP, idx_swP_of_le P h le_rfl]) _ _

lemma jj_swP (P : Fin n → Finset V) (h : (bad P).Nonempty) (h' : (bad (swP P h)).Nonempty) :
    jj (swP P h) h' = jj P h :=
  snd_congr (by rw [piv_swP, idx_swP_of_le P h le_rfl]) _ _

lemma swP_swP (P : Fin n → Finset V) (h : (bad P).Nonempty) (h' : (bad (swP P h)).Nonempty) :
    swP (swP P h) h' = P := by
  funext k
  rw [swP_apply, piv_swP, ii_swP, jj_swP, swP_apply, swP_apply, swap_apply_self, sw_sw]

lemma isPath_swP {a b : Fin n → V} {σ : Perm (Fin n)} (P : Fin n → Finset V)
    (h : (bad P).Nonempty) (hP : ∀ k, IsPath (a k) (b (σ k)) (P k)) (k : Fin n) :
    IsPath (a k) (b ((σ * swap (ii P h) (jj P h)) k)) (swP P h k) := by
  rw [Perm.mul_apply, swP_apply]
  by_cases hk : swap (ii P h) (jj P h) k = k
  · rw [hk, sw_self]
    exact hP k
  · have := piv_mem_of_swap_ne P h hk
    exact isPath_sw (hP k) (hP _) this.1 this.2

lemma prod_wt_swP (w : V → V → R) (P : Fin n → Finset V) (h : (bad P).Nonempty) :
    ∏ k, wt w (swP P h k) = ∏ k, wt w (P k) := by
  set i := ii P h
  set j := jj P h
  set v := piv P h
  have hij : j ≠ i := jj_ne_ii P h
  have hj : j ∈ univ.erase i := mem_erase.2 ⟨hij, mem_univ _⟩
  rw [← mul_prod_erase _ _ (mem_univ i), ← mul_prod_erase _ _ hj,
    ← mul_prod_erase _ (fun k => wt w (P k)) (mem_univ i),
    ← mul_prod_erase _ (fun k => wt w (P k)) hj]
  have hrest : ∏ k ∈ (univ.erase i).erase j, wt w (swP P h k) =
      ∏ k ∈ (univ.erase i).erase j, wt w (P k) := by
    refine prod_congr rfl fun k hk => ?_
    obtain ⟨hkj, hk⟩ := mem_erase.1 hk
    rw [swP_apply, swap_apply_of_ne_of_ne (mem_erase.1 hk).1 hkj, sw_self]
  rw [hrest, swP_apply, swP_apply, swap_apply_left, swap_apply_right,
    wt_sw w (piv_mem_ii P h) (piv_mem_jj P h), wt_sw w (piv_mem_jj P h) (piv_mem_ii P h),
    wt_split w (piv_mem_ii P h), wt_split w (piv_mem_jj P h)]
  ring

/-! ### The lemma -/

/-- The paths from `a` to `b`. -/
def paths (a b : V) : Finset (Finset V) := univ.filter (IsPath a b)

/-- The total weight of the paths from `a` to `b`. -/
def e (w : V → V → R) (a b : V) : R := ∑ S ∈ paths a b, wt w S

/-- **Lindström–Gessel–Viennot.** The determinant of the path matrix is the signed total weight
of the non-intersecting path systems. -/
theorem det_eq (w : V → V → R) (a b : Fin n → V) :
    (Matrix.of fun i j => e w (a i) (b j)).det =
      ∑ σ : Perm (Fin n), Perm.sign σ •
        ∑ P ∈ (Fintype.piFinset fun i => paths (a i) (b (σ i))).filter NonInt,
          ∏ i, wt w (P i) := by
  rw [← Matrix.det_transpose, Matrix.det_apply]
  simp only [Matrix.transpose_apply, Matrix.of_apply, e, prod_univ_sum, smul_sum]
  set X : Finset (Perm (Fin n) × (Fin n → Finset V)) :=
    univ.filter fun x => ∀ k, IsPath (a k) (b (x.1 k)) (x.2 k)
  have hX : ∀ x : Perm (Fin n) × (Fin n → Finset V),
      x ∈ X ↔ x.1 ∈ univ ∧ x.2 ∈ Fintype.piFinset fun i => paths (a i) (b (x.1 i)) := by
    intro x
    simp [X, paths]
  have hXg : ∀ x : Perm (Fin n) × (Fin n → Finset V),
      x ∈ X.filter (fun x => NonInt x.2) ↔ x.1 ∈ univ ∧
        x.2 ∈ (Fintype.piFinset fun i => paths (a i) (b (x.1 i))).filter NonInt := by
    intro x
    rw [mem_filter, hX, mem_filter, and_assoc]
  set f : Perm (Fin n) × (Fin n → Finset V) → R := fun x => Perm.sign x.1 • ∏ i, wt w (x.2 i)
  have h1 : ∑ x ∈ X, f x = ∑ σ : Perm (Fin n),
      ∑ P ∈ Fintype.piFinset (fun i => paths (a i) (b (σ i))), Perm.sign σ • ∏ i, wt w (P i) :=
    sum_finset_product X _ _ hX
  have h2 : ∑ x ∈ X.filter (fun x => NonInt x.2), f x = ∑ σ : Perm (Fin n),
      ∑ P ∈ (Fintype.piFinset (fun i => paths (a i) (b (σ i)))).filter NonInt,
        Perm.sign σ • ∏ i, wt w (P i) :=
    sum_finset_product _ _ _ hXg
  rw [← h1, ← h2, ← sum_filter_add_sum_filter_not X (fun x => NonInt x.2), add_eq_left]
  have hbad : ∀ x ∈ X.filter (fun x => ¬NonInt x.2), (bad x.2).Nonempty := fun x hx =>
    (bad_nonempty_iff _).2 (mem_filter.1 hx).2
  refine sum_involution (fun x hx => (x.1 * swap (ii x.2 (hbad x hx)) (jj x.2 (hbad x hx)),
    swP x.2 (hbad x hx))) ?_ ?_ ?_ ?_
  · intro x hx
    dsimp only [f]
    rw [prod_wt_swP, Perm.sign_mul, Perm.sign_swap (jj_ne_ii _ _).symm, mul_neg, mul_one,
      Units.neg_smul, add_neg_cancel]
  · intro x hx _ heq
    have := congrArg Prod.fst heq
    simp only [mul_eq_left] at this
    have h2 := congrArg (· (ii x.2 (hbad x hx))) this
    simp only [swap_apply_left, Perm.one_apply] at h2
    exact jj_ne_ii _ _ h2
  · intro x hx
    obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
    refine mem_filter.2 ⟨mem_filter.2 ⟨mem_univ _, isPath_swP _ _ (mem_filter.1 hx1).2⟩, ?_⟩
    rw [← bad_nonempty_iff, bad_swP]
    exact hbad x hx
  · intro x hx
    rw [ii_swP, jj_swP, swP_swP, mul_assoc, swap_mul_self, mul_one]

/-- **Lindström–Gessel–Viennot, non-permutable case.** If only the identity permutation admits
non-intersecting path systems, the determinant of the path matrix is the total weight of the
non-intersecting systems with `P i` a path from `a i` to `b i`. -/
theorem det_eq_of_unique (w : V → V → R) (a b : Fin n → V)
    (h : ∀ σ : Perm (Fin n), ∀ P : Fin n → Finset V, (∀ i, IsPath (a i) (b (σ i)) (P i)) →
      NonInt P → σ = 1) :
    (Matrix.of fun i j => e w (a i) (b j)).det =
      ∑ P ∈ (Fintype.piFinset fun i => paths (a i) (b i)).filter NonInt, ∏ i, wt w (P i) := by
  rw [det_eq, sum_eq_single (1 : Perm (Fin n))]
  · simp
  · intro σ _ hσ
    rw [sum_eq_zero, smul_zero]
    intro P hP
    obtain ⟨hP, hnon⟩ := mem_filter.1 hP
    exact absurd (h σ P (fun i => (mem_filter.1 (Fintype.mem_piFinset.1 hP i)).2) hnon) hσ
  · simp

end LGV
