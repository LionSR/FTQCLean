/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.EquivFin

/-!
# The Havel–Hakimi theorem

A (loopless, simple) graph on a finite vertex set `V` is a finset `E` of non-diagonal unordered
pairs. A function `d : V → ℕ` is **graphic** if some graph has degree `d y` at every vertex.

* `HavelHakimi.deg_swap`: replacing the edges `vw, ux` by `vu, wx` (four distinct vertices,
  `vu, wx` previously absent) preserves every degree.
* `HavelHakimi.exists_nbr_eq` (Havel–Hakimi exchange lemma): if `d` is graphic and `S` is a
  set of `d v` vertices other than `v` whose degrees dominate those of all remaining vertices,
  then some realization of `d` has neighbourhood of `v` exactly `S`.
* `HavelHakimi.havel_hakimi` (Havel 1955, Hakimi 1962): `d` is graphic iff the sequence
  obtained by isolating `v` and lowering the degrees of `S` by one is graphic. Iterating this
  gives the classical recursive test for graphic sequences.

## References

* V. Havel, *A remark on the existence of finite graphs*, Časopis Pěst. Mat. 80 (1955).
* S. L. Hakimi, *On realizability of a set of integers as degrees of the vertices of a linear
  graph I*, J. SIAM 10 (1962).
-/

namespace HavelHakimi

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The degree of `y` in the edge set `E`. -/
def deg (E : Finset (Sym2 V)) (y : V) : ℕ := (E.filter fun e => y ∈ e).card

/-- No loops. -/
def Loopless (E : Finset (Sym2 V)) : Prop := ∀ e ∈ E, ¬ e.IsDiag

/-- `E` realizes the degree function `d`. -/
def Realizes (E : Finset (Sym2 V)) (d : V → ℕ) : Prop := Loopless E ∧ ∀ y, deg E y = d y

/-- `d` is a graphic degree function. -/
def Graphic (d : V → ℕ) : Prop := ∃ E, Realizes E d

/-- The neighbourhood of `y`. -/
def nbr (E : Finset (Sym2 V)) (y : V) : Finset V := univ.filter fun z => s(y, z) ∈ E

theorem mem_nbr {E : Finset (Sym2 V)} {y z : V} : z ∈ nbr E y ↔ s(y, z) ∈ E := by
  simp [nbr]

theorem deg_eq_card_nbr (E : Finset (Sym2 V)) (y : V) :
    deg E y = (nbr E y).card := by
  symm
  refine card_bij (fun z _ => s(y, z)) ?_ ?_ ?_
  · intro z hz
    rw [mem_nbr] at hz
    exact mem_filter.2 ⟨hz, Sym2.mem_mk_left _ _⟩
  · intro z _ z' _ h
    exact Sym2.congr_right.1 h
  · intro e he
    rw [mem_filter] at he
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.1 he.2
    exact ⟨z, mem_nbr.2 he.1, rfl⟩

omit [Fintype V] in
theorem card_filter_pair {a b : Sym2 V} (hab : a ≠ b) (y : V) :
    (({a, b} : Finset (Sym2 V)).filter fun e => y ∈ e).card =
      (if y ∈ a then 1 else 0) + (if y ∈ b then 1 else 0) := by
  rw [filter_insert, filter_singleton]
  split_ifs with h1 h2 h2
  · rw [card_insert_of_notMem (by simpa using hab), card_singleton]
  · simp
  · simp
  · simp

omit [Fintype V] in
/-- **Edge swaps preserve degrees.** -/
theorem deg_swap {E : Finset (Sym2 V)} {v u w x : V} (hvw : s(v, w) ∈ E) (hux : s(u, x) ∈ E)
    (hvu : s(v, u) ∉ E) (hwx : s(w, x) ∉ E) (h1 : v ≠ u) (h2 : v ≠ w) (h3 : v ≠ x)
    (h4 : u ≠ w) (h5 : u ≠ x) (h6 : w ≠ x) (y : V) :
    deg ((E \ {s(v, w), s(u, x)}) ∪ {s(v, u), s(w, x)}) y = deg E y := by
  have hR : s(v, w) ≠ s(u, x) := by
    rw [Ne, Sym2.eq_iff]; tauto
  have hA : s(v, u) ≠ s(w, x) := by
    rw [Ne, Sym2.eq_iff]; tauto
  have hsub : ({s(v, w), s(u, x)} : Finset (Sym2 V)) ⊆ E := by
    intro e he; simp only [mem_insert, mem_singleton] at he; rcases he with rfl | rfl <;> assumption
  have hdisj : Disjoint (E \ {s(v, w), s(u, x)}) {s(v, u), s(w, x)} := by
    rw [disjoint_left]
    intro e he he'
    simp only [mem_insert, mem_singleton] at he'
    rcases he' with rfl | rfl
    · exact hvu (mem_sdiff.1 he).1
    · exact hwx (mem_sdiff.1 he).1
  unfold deg
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj), card_filter_pair hA]
  have hsd : (E \ {s(v, w), s(u, x)}).filter (fun e => y ∈ e) =
      E.filter (fun e => y ∈ e) \ ({s(v, w), s(u, x)} : Finset (Sym2 V)).filter
        (fun e => y ∈ e) := by
    ext e; simp only [mem_filter, mem_sdiff]; tauto
  have hsub' : ({s(v, w), s(u, x)} : Finset (Sym2 V)).filter (fun e => y ∈ e) ⊆
      E.filter (fun e => y ∈ e) := filter_subset_filter _ hsub
  rw [hsd, card_sdiff_of_subset hsub', card_filter_pair hR]
  have hle := card_le_card hsub'
  rw [card_filter_pair hR] at hle
  simp only [Sym2.mem_iff] at hle ⊢
  by_cases hv : y = v <;> by_cases hu : y = u <;> by_cases hw : y = w <;>
    by_cases hx : y = x <;> subst_vars <;> simp_all

/-- **The Havel–Hakimi exchange lemma.** -/
theorem exists_nbr_eq {d : V → ℕ} (hd : Graphic d) {v : V} {S : Finset V} (hvS : v ∉ S)
    (hcard : S.card = d v) (hmax : ∀ u ∈ S, ∀ w, w ∉ S → w ≠ v → d w ≤ d u) :
    ∃ E, Realizes E d ∧ nbr E v = S := by
  suffices h : ∀ k E, Realizes E d → (S.filter fun y => s(v, y) ∉ E).card = k →
      ∃ E', Realizes E' d ∧ nbr E' v = S by
    obtain ⟨E, hE⟩ := hd
    exact h _ E hE rfl
  intro k
  induction k with
  | zero =>
    intro E hE hk
    refine ⟨E, hE, ?_⟩
    have hsub : S ⊆ nbr E v := by
      intro y hy
      rw [mem_nbr]
      by_contra hn
      have : y ∈ S.filter fun y => s(v, y) ∉ E := mem_filter.2 ⟨hy, hn⟩
      rw [card_eq_zero.1 hk] at this
      exact notMem_empty _ this
    refine (eq_of_subset_of_card_le hsub ?_).symm
    rw [← deg_eq_card_nbr E, hE.2, hcard]
  | succ k ih =>
    intro E hE hk
    obtain ⟨hL, hdeg⟩ := hE
    have hcn : ∀ y, (nbr E y).card = d y := fun y => by rw [← deg_eq_card_nbr E, hdeg]
    obtain ⟨u, hu⟩ : (S.filter fun y => s(v, y) ∉ E).Nonempty := by
      rw [← card_pos, hk]; omega
    rw [mem_filter] at hu
    obtain ⟨huS, hvu⟩ := hu
    obtain ⟨w, hw, hwS⟩ : ∃ w ∈ nbr E v, w ∉ S := by
      by_contra hn
      push Not at hn
      have : nbr E v = S := eq_of_subset_of_card_le hn (by rw [hcn, hcard])
      exact hvu (mem_nbr.1 (this ▸ huS))
    rw [mem_nbr] at hw
    have hwv : w ≠ v := fun h => hL _ hw (by rw [h, Sym2.mk_isDiag_iff])
    have huv : u ≠ v := fun h => hvS (h ▸ huS)
    have huw : u ≠ w := fun h => hwS (h ▸ huS)
    have hdu := hmax u huS w hwS hwv
    have hvu' : s(u, v) ∉ E := by rwa [Sym2.eq_swap]
    obtain ⟨x, hux, hxw, hwx⟩ : ∃ x, s(u, x) ∈ E ∧ x ≠ w ∧ s(w, x) ∉ E := by
      by_contra hn
      push Not at hn
      have hvnu : v ∉ nbr E u := fun h => hvu' (mem_nbr.1 h)
      have hunu : u ∉ nbr E u := fun h => hL _ (mem_nbr.1 h) (Sym2.mk_isDiag_iff.2 rfl)
      by_cases huw' : s(u, w) ∈ E
      · have hsub : insert v (insert u ((nbr E u).erase w)) ⊆ nbr E w := by
          intro z hz
          simp only [mem_insert, mem_erase] at hz
          rw [mem_nbr]
          rcases hz with rfl | rfl | ⟨hzw, hz⟩
          · rwa [Sym2.eq_swap]
          · rwa [Sym2.eq_swap]
          · exact hn z (mem_nbr.1 hz) hzw
        have := card_le_card hsub
        rw [card_insert_of_notMem, card_insert_of_notMem, card_erase_of_mem (mem_nbr.2 huw'),
          hcn, hcn] at this
        · have : 0 < d u := by rw [← hcn]; exact card_pos.2 ⟨w, mem_nbr.2 huw'⟩
          omega
        · exact fun h => hunu (mem_of_mem_erase h)
        · simp only [mem_insert, mem_erase, not_or]
          exact ⟨huv.symm, fun h => hvnu h.2⟩
      · have hsub : insert v (nbr E u) ⊆ nbr E w := by
          intro z hz
          rw [mem_insert] at hz
          rw [mem_nbr]
          rcases hz with rfl | hz
          · rwa [Sym2.eq_swap]
          · exact hn z (mem_nbr.1 hz) (fun h => huw' (h ▸ mem_nbr.1 hz))
        have := card_le_card hsub
        rw [card_insert_of_notMem hvnu, hcn, hcn] at this
        omega
    have hxv : x ≠ v := fun h => hvu' (h ▸ hux)
    have hxu : u ≠ x := fun h => hL _ hux (by rw [h, Sym2.mk_isDiag_iff])
    set E' := (E \ {s(v, w), s(u, x)}) ∪ {s(v, u), s(w, x)}
    have hE' : Realizes E' d := by
      refine ⟨?_, fun y => ?_⟩
      · intro e he
        simp only [E', mem_union, mem_sdiff, mem_insert, mem_singleton] at he
        rcases he with ⟨he, -⟩ | rfl | rfl
        · exact hL e he
        · rw [Sym2.mk_isDiag_iff]; exact huv.symm
        · rw [Sym2.mk_isDiag_iff]; exact fun h => hxw h.symm
      · rw [deg_swap hw hux hvu hwx huv.symm hwv.symm hxv.symm huw hxu (fun h => hxw h.symm),
          hdeg]
    refine ih E' hE' ?_
    have hmemE' : ∀ y ∈ S, (s(v, y) ∈ E' ↔ s(v, y) ∈ E ∨ y = u) := by
      intro y hy
      have hyw : y ≠ w := fun h => hwS (h ▸ hy)
      simp only [E', mem_union, mem_sdiff, mem_insert, mem_singleton]
      constructor
      · rintro (⟨h, -⟩ | h | h)
        · exact Or.inl h
        · exact Or.inr (Sym2.congr_right.1 h)
        · exfalso
          rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
          · exact hwv h1.symm
          · exact hxv h1.symm
      · rintro (h | rfl)
        · refine Or.inl ⟨h, ?_⟩
          rintro (h' | h')
          · exact hyw (Sym2.congr_right.1 h')
          · rcases Sym2.eq_iff.1 h' with ⟨h1, -⟩ | ⟨h1, -⟩
            · exact huv h1.symm
            · exact hxv h1.symm
        · exact Or.inr (Or.inl rfl)
    have : (S.filter fun y => s(v, y) ∉ E') = (S.filter fun y => s(v, y) ∉ E).erase u := by
      ext y
      simp only [mem_filter, mem_erase]
      constructor
      · rintro ⟨hy, hn⟩
        rw [hmemE' y hy, not_or] at hn
        exact ⟨hn.2, hy, hn.1⟩
      · rintro ⟨hyu, hy, hn⟩
        refine ⟨hy, ?_⟩
        rw [hmemE' y hy, not_or]
        exact ⟨hn, hyu⟩
    rw [this, card_erase_of_mem (mem_filter.2 ⟨huS, hvu⟩), hk]
    rfl

omit [Fintype V] in
theorem deg_filter_add {E : Finset (Sym2 V)} {v y : V} (hyv : y ≠ v) :
    deg (E.filter fun e => v ∉ e) y + (if s(v, y) ∈ E then 1 else 0) = deg E y := by
  unfold deg
  rw [← card_filter_add_card_filter_not (s := E.filter fun e => y ∈ e) (fun e => v ∈ e),
    add_comm]
  congr 1
  · split_ifs with h
    · refine (card_eq_one.2 ⟨s(v, y), ?_⟩).symm
      ext e
      simp only [mem_filter, mem_singleton]
      constructor
      · rintro ⟨⟨-, hy⟩, hv⟩; exact (Sym2.mem_and_mem_iff hyv.symm).1 ⟨hv, hy⟩
      · rintro rfl; exact ⟨⟨h, Sym2.mem_mk_right _ _⟩, Sym2.mem_mk_left _ _⟩
    · refine (card_eq_zero.2 ?_).symm
      ext e
      simp only [mem_filter, notMem_empty, iff_false, not_and]
      rintro ⟨he, hy⟩ hv
      exact h ((Sym2.mem_and_mem_iff hyv.symm).1 ⟨hv, hy⟩ ▸ he)
  · congr 1
    ext e; simp only [mem_filter]; tauto

omit [Fintype V] in
/-- **The Havel–Hakimi theorem.** Let `S` be a set of `d v` vertices other than `v`, of
positive degree, whose degrees dominate those of all other vertices. Then `d` is graphic iff
the degree function obtained by isolating `v` and lowering the degrees in `S` by one is. -/
theorem havel_hakimi [Finite V] {d : V → ℕ} {v : V} {S : Finset V} (hvS : v ∉ S)
    (hcard : S.card = d v)
    (hmax : ∀ u ∈ S, ∀ w, w ∉ S → w ≠ v → d w ≤ d u) (hpos : ∀ y ∈ S, 0 < d y) :
    Graphic d ↔ Graphic fun y => if y = v then 0 else if y ∈ S then d y - 1 else d y := by
  have := Fintype.ofFinite V
  constructor
  · intro hd
    obtain ⟨E, ⟨hL, hdeg⟩, hN⟩ := exists_nbr_eq hd hvS hcard hmax
    refine ⟨E.filter fun e => v ∉ e, fun e he => hL e (mem_filter.1 he).1, fun y => ?_⟩
    beta_reduce
    split_ifs with hyv hyS
    · subst hyv
      refine card_eq_zero.2 (filter_eq_empty_iff.2 fun e he hv => ?_)
      exact (mem_filter.1 he).2 hv
    · have := deg_filter_add (E := E) hyv
      simp only [show s(v, y) ∈ E from mem_nbr.1 (hN ▸ hyS), ↓reduceIte, hdeg] at this
      omega
    · have := deg_filter_add (E := E) hyv
      simpa [show s(v, y) ∉ E from fun h => hyS (hN ▸ mem_nbr.2 h), hdeg] using this
  · rintro ⟨E', hL, hdeg⟩
    have hv0 : ∀ e ∈ E', v ∉ e := by
      intro e he hv
      have h0 : (E'.filter fun e => v ∈ e).card = 0 := by
        have := hdeg v; simpa [deg] using this
      have : e ∈ E'.filter fun e => v ∈ e := mem_filter.2 ⟨he, hv⟩
      rw [card_eq_zero.1 h0] at this
      exact notMem_empty _ this
    set A := S.image fun y => s(v, y)
    have hdisj : Disjoint E' A := by
      rw [disjoint_left]
      intro e he heA
      obtain ⟨y, -, rfl⟩ := mem_image.1 heA
      exact hv0 _ he (Sym2.mem_mk_left _ _)
    refine ⟨E' ∪ A, ?_, fun y => ?_⟩
    · intro e he
      rcases mem_union.1 he with he | he
      · exact hL e he
      · obtain ⟨z, hz, rfl⟩ := mem_image.1 he
        rw [Sym2.mk_isDiag_iff]
        exact fun h => hvS (h ▸ hz)
    · unfold deg
      rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hdisj)]
      have h1 := hdeg y
      unfold deg at h1
      rw [h1]
      by_cases hyv : y = v
      · subst hyv
        simp only [↓reduceIte, zero_add]
        rw [filter_true_of_mem (fun e he => by
          obtain ⟨z, -, rfl⟩ := mem_image.1 he; exact Sym2.mem_mk_left _ _),
          card_image_of_injective _ (fun a b h => Sym2.congr_right.1 h), hcard]
      · have hA : A.filter (fun e => y ∈ e) = if y ∈ S then {s(v, y)} else ∅ := by
          ext e
          simp only [A, mem_filter, mem_image]
          constructor
          · rintro ⟨⟨z, hz, rfl⟩, hy⟩
            rw [Sym2.mem_iff] at hy
            rcases hy with rfl | rfl
            · exact absurd rfl hyv
            · simp [hz]
          · intro h
            split_ifs at h with hyS
            · rw [mem_singleton] at h
              subst h
              exact ⟨⟨y, hyS, rfl⟩, Sym2.mem_mk_right _ _⟩
            · exact absurd h (notMem_empty _)
        rw [hA]
        simp only [hyv, ↓reduceIte]
        split_ifs with hyS
        · have := hpos y hyS
          rw [card_singleton]; omega
        · simp

end HavelHakimi
