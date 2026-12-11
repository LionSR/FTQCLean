/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.ZMod.Defs


/-!
# Small Ramsey numbers: `R(3, 3) = 6`, `R(3, 4) = 9`, `R(3, 5) = 14`, `R(4, 4) = 18`

`SmallRamsey.Rams G k l n` says that every set of at least `n` vertices of `G` contains a
`k`-clique or an independent `l`-set; `R(k, l) ≤ n` means this holds for every graph.

**Upper bounds.**
* The Erdős–Szekeres recursion `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)`
  (`SmallRamsey.rams_rec`): split the other vertices by adjacency to a fixed vertex. With
  `R(2, l) = l` it gives `R(3, 3) ≤ 6` and `R(3, 4) ≤ 10`.
* `R(3, 4) ≤ 9` (`SmallRamsey.rams34`): in a counterexample on `9` vertices each vertex has at
  most `3` neighbours (neighbourhoods are independent) and at most `5` non-neighbours (by
  `R(3, 3) ≤ 6`), hence exactly `3` neighbours; a `3`-regular graph on `9` vertices contradicts the
  handshake lemma.
* Then `R(4, 4) ≤ R(3, 4) + R(4, 3) = 18` and `R(3, 5) ≤ R(2, 5) + R(3, 4) = 14`.

**Lower bounds** are circulant graphs `SmallRamsey.circ n C` on `ℤ/n` (`x ~ y` iff `±(x - y) ∈ C`):
the pentagon, the Wagner graph `C₈(1, 4)`, `C₁₃(1, 5)` and the Paley graph on `𝔽₁₇`. By translation
invariance a clique or independent set can be moved to contain `0`
(`SmallRamsey.exists_zero_mem`), and the remaining finite check is done by `decide`.

Main results: `SmallRamsey.ramsey33`, `SmallRamsey.ramsey34`, `SmallRamsey.ramsey35`,
`SmallRamsey.ramsey44`.

## References

* R. E. Greenwood and A. M. Gleason, *Combinatorial relations and chromatic graphs*, Canad. J.
  Math. 7 (1955).
* S. P. Radziszowski, *Small Ramsey numbers*, Electron. J. Combin., Dynamic Survey DS1.
-/

open Finset

namespace SmallRamsey

section General

variable {V : Type*} (G : SimpleGraph V)

/-- `S` contains a `k`-clique of `G`. -/
def HasClq (S : Finset V) (k : ℕ) : Prop :=
  ∃ t ⊆ S, #t = k ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → G.Adj x y

/-- `S` contains an independent `k`-set of `G`. -/
def HasInd (S : Finset V) (k : ℕ) : Prop :=
  ∃ t ⊆ S, #t = k ∧ ∀ x ∈ t, ∀ y ∈ t, x ≠ y → ¬ G.Adj x y

/-- Every set of at least `n` vertices of `G` contains a `k`-clique or an independent `l`-set. -/
def Rams (k l n : ℕ) : Prop := ∀ S : Finset V, n ≤ #S → HasClq G S k ∨ HasInd G S l

variable {G}

theorem HasClq.mono {S T : Finset V} {k : ℕ} (h : HasClq G T k) (hTS : T ⊆ S) : HasClq G S k :=
  let ⟨t, ht, hc, hcl⟩ := h
  ⟨t, ht.trans hTS, hc, hcl⟩

theorem HasInd.mono {S T : Finset V} {k : ℕ} (h : HasInd G T k) (hTS : T ⊆ S) : HasInd G S k :=
  let ⟨t, ht, hc, hcl⟩ := h
  ⟨t, ht.trans hTS, hc, hcl⟩

theorem hasClq_insert [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) {k : ℕ}
    (h : HasClq G (S.filter (G.Adj v)) k) : HasClq G S (k + 1) := by
  classical
  obtain ⟨t, ht, hc, hcl⟩ := h
  have hvt : v ∉ t := fun h => G.loopless.irrefl v (mem_filter.1 (ht h)).2
  refine ⟨insert v t, insert_subset hv (ht.trans (filter_subset _ _)),
    by rw [card_insert_of_notMem hvt, hc], ?_⟩
  intro x hx y hy hxy
  rw [mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact (mem_filter.1 (ht hy)).2
  · exact ((mem_filter.1 (ht hx)).2).symm
  · exact hcl x hx y hy hxy

theorem hasInd_insert [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S)
    {k : ℕ}
    (h : HasInd G ((S.erase v).filter fun w => ¬ G.Adj v w) k) : HasInd G S (k + 1) := by
  obtain ⟨t, ht, hc, hcl⟩ := h
  have hvt : v ∉ t := fun h => (mem_erase.1 (mem_filter.1 (ht h)).1).1 rfl
  refine ⟨insert v t, insert_subset hv (ht.trans ((filter_subset _ _).trans (erase_subset _ _))),
    by rw [card_insert_of_notMem hvt, hc], ?_⟩
  intro x hx y hy hxy
  rw [mem_insert] at hx hy
  rcases hx with rfl | hx <;> rcases hy with rfl | hy
  · exact absurd rfl hxy
  · exact (mem_filter.1 (ht hy)).2
  · exact fun h => (mem_filter.1 (ht hx)).2 h.symm
  · exact hcl x hx y hy hxy

theorem card_split [DecidableEq V] [DecidableRel G.Adj] {S : Finset V} {v : V} (hv : v ∈ S) :
    #(S.filter (G.Adj v)) + #((S.erase v).filter fun w => ¬ G.Adj v w) + 1 = #S := by
  have h1 : S.filter (G.Adj v) = (S.erase v).filter (G.Adj v) := by
    ext w
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hw, hadj⟩; exact ⟨⟨G.ne_of_adj hadj |>.symm, hw⟩, hadj⟩
    · rintro ⟨⟨-, hw⟩, hadj⟩; exact ⟨hw, hadj⟩
  rw [h1, card_filter_add_card_filter_not, card_erase_add_one hv]

/-- **The Erdős–Szekeres recursion** `R(k + 1, l + 1) ≤ R(k, l + 1) + R(k + 1, l)`. -/
theorem rams_rec {k l a b : ℕ} (h1 : Rams G k (l + 1) a) (h2 : Rams G (k + 1) l b)
    (hab : 0 < a + b) : Rams G (k + 1) (l + 1) (a + b) := by
  classical
  intro S hS
  obtain ⟨v, hv⟩ : S.Nonempty := card_pos.1 (by omega)
  have hsplit := card_split (G := G) hv
  by_cases hN : a ≤ #(S.filter (G.Adj v))
  · rcases h1 _ hN with h | h
    · exact Or.inl (hasClq_insert hv h)
    · exact Or.inr (h.mono (filter_subset _ _))
  · rcases h2 ((S.erase v).filter fun w => ¬ G.Adj v w) (by omega) with h | h
    · exact Or.inl (h.mono ((filter_subset _ _).trans (erase_subset _ _)))
    · exact Or.inr (hasInd_insert hv h)

theorem rams_two (l : ℕ) : Rams G 2 l l := by
  classical
  intro S hS
  by_cases h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy, hadj⟩ := h
    refine Or.inl ⟨{x, y}, by simp [insert_subset_iff, hx, hy], card_pair hxy, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl) w (rfl | rfl) huw
    exacts [absurd rfl huw, hadj, hadj.symm, absurd rfl huw]
  · push Not at h
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hS
    exact Or.inr ⟨t, hts, htc, fun x hx y hy hxy => h x (hts hx) y (hts hy) hxy⟩

theorem rams_two' (k : ℕ) : Rams G k 2 k := by
  classical
  intro S hS
  by_cases h : ∃ x ∈ S, ∃ y ∈ S, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x, hx, y, hy, hxy, hadj⟩ := h
    refine Or.inr ⟨{x, y}, by simp [insert_subset_iff, hx, hy], card_pair hxy, ?_⟩
    simp only [mem_insert, mem_singleton]
    rintro u (rfl | rfl) w (rfl | rfl) huw
    exacts [absurd rfl huw, hadj, fun h => hadj h.symm, absurd rfl huw]
  · push Not at h
    obtain ⟨t, hts, htc⟩ := exists_subset_card_eq hS
    exact Or.inl ⟨t, hts, htc, fun x hx y hy hxy => h x (hts hx) y (hts hy) hxy⟩

theorem hasClq_compl {S : Finset V} {k : ℕ} : HasClq Gᶜ S k ↔ HasInd G S k := by
  simp only [HasClq, HasInd, SimpleGraph.compl_adj]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun x _ => forall₂_congr fun y _ => ⟨fun h hxy => (h hxy).2,
      fun h hxy => ⟨hxy, h hxy⟩⟩

theorem hasInd_compl {S : Finset V} {k : ℕ} : HasInd Gᶜ S k ↔ HasClq G S k := by
  simp only [HasClq, HasInd, SimpleGraph.compl_adj, not_and, not_not]
  exact exists_congr fun t => and_congr_right fun _ => and_congr_right fun _ =>
    forall₂_congr fun x _ => forall₂_congr fun y _ => ⟨fun h hxy => h hxy hxy,
      fun h hxy _ => h hxy⟩

theorem rams_of_compl {k l n : ℕ} (h : Rams Gᶜ l k n) : Rams G k l n := by
  intro S hS
  rcases h S hS with h | h
  · exact Or.inr (hasClq_compl.1 h)
  · exact Or.inl (hasInd_compl.1 h)

/-- `R(3, 3) ≤ 6`. -/
theorem rams33 : Rams G 3 3 6 := rams_rec (rams_two 3) (rams_two' 3) (by omega)

theorem rams34_ten : Rams G 3 4 10 := rams_rec (rams_two 4) rams33 (by omega)

/-- **`R(3, 4) ≤ 9`.** In a counterexample on `9` vertices every vertex would have exactly `3`
neighbours (at most `3` since neighbourhoods are independent, at most `5` non-neighbours by
`R(3, 3) ≤ 6`), contradicting the handshake lemma. -/
theorem rams34 [Finite V] : Rams G 3 4 9 := by
  classical
  have := Fintype.ofFinite V
  intro S hS
  rcases Nat.lt_or_ge #S 10 with h10 | h10
  swap
  · exact rams34_ten S h10
  by_contra hcon
  push Not at hcon
  obtain ⟨hC, hI⟩ := hcon
  have hdeg : ∀ v ∈ S, #(S.filter (G.Adj v)) = 3 := by
    intro v hv
    have hsplit := card_split (G := G) hv
    have hN : #(S.filter (G.Adj v)) ≤ 3 := by
      by_contra h
      rcases rams_two (G := G) 4 _ (show 4 ≤ #(S.filter (G.Adj v)) by omega) with h | h
      · exact hC (hasClq_insert hv h)
      · exact hI (h.mono (filter_subset _ _))
    have hM : #((S.erase v).filter fun w => ¬ G.Adj v w) ≤ 5 := by
      by_contra h
      rcases rams33 (G := G) _ (show 6 ≤ #((S.erase v).filter fun w => ¬ G.Adj v w) by omega)
        with h | h
      · exact hC (h.mono ((filter_subset _ _).trans (erase_subset _ _)))
      · exact hI (hasInd_insert hv h)
    omega
  let H : SimpleGraph V :=
    { Adj := fun x y => x ∈ S ∧ y ∈ S ∧ G.Adj x y
      symm := ⟨fun x y h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩
      loopless := ⟨fun x h => G.loopless.irrefl x h.2.2⟩ }
  classical
  have hH : ∀ v, H.degree v = if v ∈ S then 3 else 0 := by
    intro v
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
    split_ifs with hv
    · rw [← hdeg v hv]
      congr 1
      ext w
      simp [H, hv]
    · rw [card_eq_zero, filter_eq_empty_iff]
      intro w _ h
      exact hv h.1
  have hsum := H.sum_degrees_eq_twice_card_edges
  simp only [hH, sum_ite_mem, univ_inter, sum_const, smul_eq_mul] at hsum
  omega

/-- `R(4, 3) ≤ 9`, by complementation. -/
theorem rams43 [Finite V] : Rams G 4 3 9 := rams_of_compl rams34

/-- **`R(4, 4) ≤ 18`.** -/
theorem rams44 [Finite V] : Rams G 4 4 18 := rams_rec rams34 rams43 (by omega)

/-- **`R(3, 5) ≤ 14`.** -/
theorem rams35 [Finite V] : Rams G 3 5 14 := rams_rec (rams_two 5) rams34 (by omega)

end General

section Circulant

variable {n : ℕ} [NeZero n]

/-- The circulant graph on `ℤ/n` with connection set `±C`. -/
def circ (n : ℕ) [NeZero n] (C : Finset ℕ) : SimpleGraph (Fin n) where
  Adj a b := a ≠ b ∧ ((b - a).val ∈ C ∨ (a - b).val ∈ C)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (C : Finset ℕ) : DecidableRel (circ n C).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ ((b - a).val ∈ C ∨ (a - b).val ∈ C)))

theorem circ_adj_sub {C : Finset ℕ} (a b c : Fin n) :
    (circ n C).Adj (a - c) (b - c) ↔ (circ n C).Adj a b := by
  simp only [circ, ne_eq, sub_left_inj, sub_sub_sub_cancel_right]

/-- A `k`-set with property `P` (invariant under translation) can be moved to contain `0`. -/
theorem exists_zero_mem {C : Finset ℕ} {k : ℕ} (P : Prop → Prop)
    (t : Finset (Fin n)) (ht : #t = k) (htne : t.Nonempty)
    (hP : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → P ((circ n C).Adj x y)) :
    ∃ s : Finset (Fin n), #s = k ∧ (0 : Fin n) ∈ s ∧
      ∀ x ∈ s, ∀ y ∈ s, x ≠ y → P ((circ n C).Adj x y) := by
  obtain ⟨a, ha⟩ := htne
  refine ⟨t.image (· - a), by rw [card_image_of_injective _ (sub_left_injective), ht],
    mem_image.2 ⟨a, ha, sub_self a⟩, ?_⟩
  simp only [mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy
  rw [circ_adj_sub]
  exact hP x hx y hy fun h => hxy (h ▸ rfl)

/-- Elements of a `(k + 1)`-set containing `0`. -/
theorem exists_three {s : Finset (Fin n)} (hs : #s = 3) (h0 : (0 : Fin n) ∈ s) :
    ∃ b c, b ∈ s ∧ c ∈ s ∧ b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c := by
  have : #(s.erase 0) = 2 := by rw [card_erase_of_mem h0, hs]
  obtain ⟨b, c, hbc, hs'⟩ := card_eq_two.1 this
  have hb : b ∈ s.erase 0 := hs' ▸ mem_insert_self b {c}
  have hc : c ∈ s.erase 0 := hs' ▸ mem_insert_of_mem (mem_singleton_self c)
  exact ⟨b, c, mem_of_mem_erase hb, mem_of_mem_erase hc, ne_of_mem_erase hb, ne_of_mem_erase hc,
    hbc⟩

theorem exists_four {s : Finset (Fin n)} (hs : #s = 4) (h0 : (0 : Fin n) ∈ s) :
    ∃ b c d, b ∈ s ∧ c ∈ s ∧ d ∈ s ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d := by
  have : #(s.erase 0) = 3 := by rw [card_erase_of_mem h0, hs]
  obtain ⟨b, c, d, hbc, hbd, hcd, hs'⟩ := card_eq_three.1 this
  have hb : b ∈ s.erase 0 := hs' ▸ by simp
  have hc : c ∈ s.erase 0 := hs' ▸ by simp
  have hd : d ∈ s.erase 0 := hs' ▸ by simp
  exact ⟨b, c, d, mem_of_mem_erase hb, mem_of_mem_erase hc, mem_of_mem_erase hd,
    ne_of_mem_erase hb, ne_of_mem_erase hc, ne_of_mem_erase hd, hbc, hbd, hcd⟩

theorem exists_five {s : Finset (Fin n)} (hs : #s = 5) (h0 : (0 : Fin n) ∈ s) :
    ∃ b c d e, b ∈ s ∧ c ∈ s ∧ d ∈ s ∧ e ∈ s ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧
      b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e := by
  have h4 : #(s.erase 0) = 4 := by rw [card_erase_of_mem h0, hs]
  obtain ⟨e, he⟩ : (s.erase 0).Nonempty := card_pos.1 (by omega)
  have : #((s.erase 0).erase e) = 3 := by rw [card_erase_of_mem he, h4]
  obtain ⟨b, c, d, hbc, hbd, hcd, hs'⟩ := card_eq_three.1 this
  have hb : b ∈ (s.erase 0).erase e := hs' ▸ by simp
  have hc : c ∈ (s.erase 0).erase e := hs' ▸ by simp
  have hd : d ∈ (s.erase 0).erase e := hs' ▸ by simp
  simp only [mem_erase] at hb hc hd he
  exact ⟨b, c, d, e, hb.2.2, hc.2.2, hd.2.2, he.2, hb.2.1, hc.2.1, hd.2.1, he.1, hbc, hbd, hb.1,
    hcd, hc.1, hd.1⟩

end Circulant

section Checkers

variable {n : ℕ} [NeZero n]

/-- Boolean adjacency of the circulant graph. -/
def adjB (n : ℕ) [NeZero n] (C : Finset ℕ) (a b : Fin n) : Bool := decide ((circ n C).Adj a b)

/-- No triangle through `0` for the relation `f`. -/
def chk3 (f : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun b => (List.finRange n).all fun c =>
    !(decide (b ≠ 0 ∧ c ≠ 0 ∧ b ≠ c) && f 0 b && f 0 c && f b c)

/-- No `4`-clique through `0` for the relation `f`. -/
def chk4 (f : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun b => (List.finRange n).all fun c => (List.finRange n).all fun d =>
    !(decide (b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d) && f 0 b && f 0 c && f 0 d &&
      f b c && f b d && f c d)

/-- No `5`-clique through `0` for the relation `f`. -/
def chk5 (f : Fin n → Fin n → Bool) : Bool :=
  (List.finRange n).all fun b => (List.finRange n).all fun c => (List.finRange n).all fun d =>
    (List.finRange n).all fun e =>
    !(decide (b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧ e ≠ 0 ∧ b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ c ≠ d ∧ c ≠ e ∧ d ≠ e) &&
      f 0 b && f 0 c && f 0 d && f 0 e && f b c && f b d && f b e && f c d && f c e && f d e)

theorem chk3_spec {f : Fin n → Fin n → Bool} (h : chk3 f = true) {b c : Fin n} (hb : b ≠ 0)
    (hc : c ≠ 0) (hbc : b ≠ c) (h1 : f 0 b = true) (h2 : f 0 c = true) (h3 : f b c = true) :
    False := by
  simp only [chk3, List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h b c
  simp [hb, hc, hbc, h1, h2, h3] at this

theorem chk4_spec {f : Fin n → Fin n → Bool} (h : chk4 f = true) {b c d : Fin n} (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (h1 : f 0 b = true)
    (h2 : f 0 c = true) (h3 : f 0 d = true) (h4 : f b c = true) (h5 : f b d = true)
    (h6 : f c d = true) : False := by
  simp only [chk4, List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h b c d
  simp [hb, hc, hd, hbc, hbd, hcd, h1, h2, h3, h4, h5, h6] at this

theorem chk5_spec {f : Fin n → Fin n → Bool} (h : chk5 f = true) {b c d e : Fin n} (hb : b ≠ 0)
    (hc : c ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hbc : b ≠ c) (hbd : b ≠ d) (hbe : b ≠ e)
    (hcd : c ≠ d) (hce : c ≠ e) (hde : d ≠ e) (h1 : f 0 b = true) (h2 : f 0 c = true)
    (h3 : f 0 d = true) (h4 : f 0 e = true) (h5 : f b c = true) (h6 : f b d = true)
    (h7 : f b e = true) (h8 : f c d = true) (h9 : f c e = true) (h10 : f d e = true) : False := by
  simp only [chk5, List.all_eq_true, List.mem_finRange, true_implies] at h
  have := h b c d e
  simp [hb, hc, hd, he, hbc, hbd, hbe, hcd, hce, hde, h1, h2, h3, h4, h5, h6, h7, h8, h9,
    h10] at this

variable {C : Finset ℕ}

theorem not_hasClq3 (h : chk3 (adjB n C) = true) : ¬ HasClq (circ n C) univ 3 := by
  rintro ⟨t, -, ht, hcl⟩
  obtain ⟨s, hs, h0, hcl⟩ := exists_zero_mem id t ht (card_pos.1 (by omega)) hcl
  obtain ⟨b, c, hb, hc, hb0, hc0, hbc⟩ := exists_three hs h0
  have A : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adjB n C x y = true := fun x hx y hy hxy => by
    simpa [adjB] using hcl x hx y hy hxy
  exact chk3_spec h hb0 hc0 hbc (A 0 h0 b hb hb0.symm) (A 0 h0 c hc hc0.symm) (A b hb c hc hbc)

theorem not_hasInd3 (h : chk3 (fun a b => !adjB n C a b) = true) :
    ¬ HasInd (circ n C) univ 3 := by
  rintro ⟨t, -, ht, hcl⟩
  obtain ⟨s, hs, h0, hcl⟩ := exists_zero_mem Not t ht (card_pos.1 (by omega)) hcl
  obtain ⟨b, c, hb, hc, hb0, hc0, hbc⟩ := exists_three hs h0
  have A : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (!adjB n C x y) = true := fun x hx y hy hxy => by
    simpa [adjB] using hcl x hx y hy hxy
  exact chk3_spec h hb0 hc0 hbc (A 0 h0 b hb hb0.symm) (A 0 h0 c hc hc0.symm) (A b hb c hc hbc)

theorem not_hasClq4 (h : chk4 (adjB n C) = true) : ¬ HasClq (circ n C) univ 4 := by
  rintro ⟨t, -, ht, hcl⟩
  obtain ⟨s, hs, h0, hcl⟩ := exists_zero_mem id t ht (card_pos.1 (by omega)) hcl
  obtain ⟨b, c, d, hb, hc, hd, hb0, hc0, hd0, hbc, hbd, hcd⟩ := exists_four hs h0
  have A : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → adjB n C x y = true := fun x hx y hy hxy => by
    simpa [adjB] using hcl x hx y hy hxy
  exact chk4_spec h hb0 hc0 hd0 hbc hbd hcd (A 0 h0 b hb hb0.symm) (A 0 h0 c hc hc0.symm)
    (A 0 h0 d hd hd0.symm) (A b hb c hc hbc) (A b hb d hd hbd) (A c hc d hd hcd)

theorem not_hasInd4 (h : chk4 (fun a b => !adjB n C a b) = true) :
    ¬ HasInd (circ n C) univ 4 := by
  rintro ⟨t, -, ht, hcl⟩
  obtain ⟨s, hs, h0, hcl⟩ := exists_zero_mem Not t ht (card_pos.1 (by omega)) hcl
  obtain ⟨b, c, d, hb, hc, hd, hb0, hc0, hd0, hbc, hbd, hcd⟩ := exists_four hs h0
  have A : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (!adjB n C x y) = true := fun x hx y hy hxy => by
    simpa [adjB] using hcl x hx y hy hxy
  exact chk4_spec h hb0 hc0 hd0 hbc hbd hcd (A 0 h0 b hb hb0.symm) (A 0 h0 c hc hc0.symm)
    (A 0 h0 d hd hd0.symm) (A b hb c hc hbc) (A b hb d hd hbd) (A c hc d hd hcd)

theorem not_hasInd5 (h : chk5 (fun a b => !adjB n C a b) = true) :
    ¬ HasInd (circ n C) univ 5 := by
  rintro ⟨t, -, ht, hcl⟩
  obtain ⟨s, hs, h0, hcl⟩ := exists_zero_mem Not t ht (card_pos.1 (by omega)) hcl
  obtain ⟨b, c, d, e, hb, hc, hd, he, hb0, hc0, hd0, he0, hbc, hbd, hbe, hcd, hce, hde⟩ :=
    exists_five hs h0
  have A : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → (!adjB n C x y) = true := fun x hx y hy hxy => by
    simpa [adjB] using hcl x hx y hy hxy
  exact chk5_spec h hb0 hc0 hd0 he0 hbc hbd hbe hcd hce hde (A 0 h0 b hb hb0.symm)
    (A 0 h0 c hc hc0.symm) (A 0 h0 d hd hd0.symm) (A 0 h0 e he he0.symm) (A b hb c hc hbc)
    (A b hb d hd hbd) (A b hb e he hbe) (A c hc d hd hcd) (A c hc e he hce) (A d hd e he hde)

theorem not_rams {k l : ℕ} (h1 : ¬ HasClq (circ n C) univ k) (h2 : ¬ HasInd (circ n C) univ l) :
    ¬ Rams (circ n C) k l n := fun h => by
  rcases h univ (by simp) with h | h
  exacts [h1 h, h2 h]

end Checkers

/-- **`R(3, 3) = 6`.** -/
theorem ramsey33 :
    (∀ (V : Type) (G : SimpleGraph V), Rams G 3 3 6) ∧ ¬ Rams (circ 5 {1}) 3 3 5 :=
  ⟨fun _ _ => rams33, not_rams (not_hasClq3 (by decide)) (not_hasInd3 (by decide))⟩

/-- **`R(3, 4) = 9`.** The circulant graph `C₈(1, 4)` (the Wagner graph) is triangle-free with no
independent `4`-set. -/
theorem ramsey34 :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), Rams G 3 4 9) ∧
      ¬ Rams (circ 8 {1, 4}) 3 4 8 :=
  ⟨fun _ _ _ => rams34, not_rams (not_hasClq3 (by decide)) (not_hasInd4 (by decide))⟩

/-- **`R(3, 5) = 14`.** The circulant graph `C₁₃(1, 5)` is triangle-free with no independent
`5`-set. -/
theorem ramsey35 :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), Rams G 3 5 14) ∧
      ¬ Rams (circ 13 {1, 5}) 3 5 13 :=
  ⟨fun _ _ _ => rams35, not_rams (not_hasClq3 (by decide)) (not_hasInd5 (by decide))⟩

/-- **`R(4, 4) = 18`** (Greenwood and Gleason). The Paley graph on `𝔽₁₇` (connection set the
squares `±{1, 2, 4, 8}`) has neither a `4`-clique nor an independent `4`-set. -/
theorem ramsey44 :
    (∀ (V : Type) [Finite V] (G : SimpleGraph V), Rams G 4 4 18) ∧
      ¬ Rams (circ 17 {1, 2, 4, 8}) 4 4 17 :=
  ⟨fun _ _ _ => rams44, not_rams (not_hasClq4 (by decide)) (not_hasInd4 (by decide))⟩

end SmallRamsey
