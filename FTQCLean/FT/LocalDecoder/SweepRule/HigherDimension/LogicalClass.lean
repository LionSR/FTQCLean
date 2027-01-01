/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Filling
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Lift

/-!
# The logical class does not change while the syndrome has small components

`Trivial A s E`: after closing every component of the syndrome of the errors `E` inside a small box,
they are the boundary of a chain of 3-cells. `A` is a set that contains the syndrome.

* `Trivial.step`: **this is preserved by a round**, if the components of the vertices that are
  active before or after the round are small.
* `Trivial.isBoundary`: without a syndrome the errors are a boundary, so a stabilizer.
-/

open Finset

namespace SweepRule.Dim

variable {d L : ℕ}

/-- The vertices differ by at most `k` in every coordinate. -/
def Near (k : ℕ) (x y : Vertex d L) : Prop :=
  ∃ z : Fin d → ℤ, (∀ i, |z i| ≤ k) ∧ y = x + proj L z

theorem Near.symm {k : ℕ} {x y : Vertex d L} (h : Near k x y) : Near k y x := by
  obtain ⟨z, h1, rfl⟩ := h
  refine ⟨-z, fun i => by simpa using h1 i, ?_⟩
  funext i
  simp [proj]

theorem Near.trans {k l : ℕ} {x y w : Vertex d L} (h : Near k x y) (h' : Near l y w) :
    Near (k + l) x w := by
  obtain ⟨z, h1, rfl⟩ := h
  obtain ⟨z', h1', rfl⟩ := h'
  refine ⟨z + z', fun i => ?_, ?_⟩
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add (h1 i) (h1' i))
  · funext i
    simp [proj, add_assoc]

theorem Near.mono {k l : ℕ} {x y : Vertex d L} (h : Near k x y) (hkl : k ≤ l) : Near l x y := by
  obtain ⟨z, h1, h2⟩ := h
  exact ⟨z, fun i => (h1 i).trans (by exact_mod_cast hkl), h2⟩

theorem near_self (k : ℕ) (x : Vertex d L) : Near k x x :=
  ⟨0, fun i => by simp, by funext i; simp [proj]⟩

theorem near_e (x : Vertex d L) (i : Fin d) : Near 1 x (x + e i) := by
  refine ⟨Pi.single i 1, fun j => ?_, ?_⟩
  · by_cases h : j = i
    · subst h; simp
    · simp [h]
  · congr 1
    funext j
    by_cases h : j = i
    · subst h; simp [proj, e]
    · simp [proj, e, h]

/-- The lower corner of the box around a vertex. -/
def corner (k : ℕ) (r : Vertex d L) : Vertex d L := fun i => r i - (k + 1 : ℕ)

theorem Near.inBox {k : ℕ} (hL : 2 * k + 1 < L) {r x : Vertex d L} (h : Near k r x) :
    InBox (corner k r) (2 * k + 1) x := by
  obtain ⟨z, h1, rfl⟩ := h
  intro i
  have h2 := abs_le.1 (h1 i)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ z i + k + 1 by omega)
  have h3 : (r + proj L z) i - corner k r i = (n : ZMod L) := by
    have : ((z i + k + 1 : ℤ) : ZMod L) = ((n : ℤ) : ZMod L) := by rw [hn]
    push_cast at this
    simp only [Pi.add_apply, proj, corner]
    push_cast
    rw [← this]
    ring
  rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

theorem near_of_inBox [NeZero L] {k : ℕ} {r x : Vertex d L}
    (h : InBox (corner k r) (2 * k + 1) x) : Near k r x := by
  refine ⟨fun i => ((x i - corner k r i).val : ℤ) - (k + 1), fun i => ?_, ?_⟩
  · have := h i
    beta_reduce
    rw [abs_le]
    omega
  · funext i
    simp only [Pi.add_apply, proj]
    push_cast
    rw [ZMod.natCast_zmod_val]
    simp only [corner]
    push_cast
    ring

/-! ### Components -/

/-- Neighbours in the set `U`, also across a diagonal. -/
def Nb (U : Set (Vertex d L)) (x y : Vertex d L) : Prop := x ∈ U ∧ y ∈ U ∧ Near 1 x y

/-- The components of `U`. Vertices outside `U` are alone. -/
def comp (U : Set (Vertex d L)) : Setoid (Vertex d L) where
  r := Relation.ReflTransGen (Nb U)
  iseqv := ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.2.1, h.1, h.2.2.symm⟩ ih, fun h h' => h.trans h'⟩

/-- A representative of the component. -/
noncomputable def root (U : Set (Vertex d L)) (x : Vertex d L) : Vertex d L :=
  (Quotient.mk (comp U) x).out

theorem root_eq_iff {U : Set (Vertex d L)} {x y : Vertex d L} :
    root U x = root U y ↔ Relation.ReflTransGen (Nb U) x y := by
  unfold root
  rw [Quotient.out_inj]
  exact Quotient.eq (r := comp U)

theorem conn_root (U : Set (Vertex d L)) (x : Vertex d L) :
    Relation.ReflTransGen (Nb U) (root U x) x := Quotient.mk_out (s := comp U) x

theorem conn_mono {A U : Set (Vertex d L)} (hA : A ⊆ U) {x y : Vertex d L}
    (h : Relation.ReflTransGen (Nb A) x y) : Relation.ReflTransGen (Nb U) x y :=
  Relation.ReflTransGen.mono (fun _ _ h' => ⟨hA h'.1, hA h'.2.1, h'.2.2⟩) _ _ h

theorem root_eq_of_nb {U : Set (Vertex d L)} {x y : Vertex d L} (h : Nb U x y) :
    root U x = root U y := root_eq_iff.2 (.single h)

/-- All components have a size of at most `s`. -/
def Spread (U : Set (Vertex d L)) (s : ℕ) : Prop :=
  ∀ x y, x ∈ U → Relation.ReflTransGen (Nb U) x y → Near s x y

theorem Spread.near_root {U : Set (Vertex d L)} {s : ℕ} (h : Spread U s) (x : Vertex d L) :
    Near s (root U x) x := by
  by_cases hx : root U x ∈ U
  · exact h _ _ hx (conn_root U x)
  · rcases Relation.ReflTransGen.cases_head (conn_root U x) with h' | ⟨c, hc, -⟩
    exacts [by rw [h']; exact near_self s x, absurd hc.1 hx]

theorem Spread.mono {U A : Set (Vertex d L)} {s : ℕ} (h : Spread U s) (hA : A ⊆ U) :
    Spread A s := fun x y hx hxy => h x y (hA hx) (conn_mono hA hxy)

/-- The part of a chain on the component of `r`. -/
noncomputable def part (A : Set (Vertex d L)) (σ : Cell d L → F2) (r : Vertex d L)
    (c : Cell d L) : F2 := open Classical in if root A c.1 = r then σ c else 0

/-- Both ends of all edges of `σ` are in `A`. -/
def EndsIn (σ : Cell d L → F2) (A : Set (Vertex d L)) : Prop :=
  ∀ v i, σ (v, {i}) ≠ 0 → v ∈ A ∧ v + e i ∈ A

theorem boundary_part {A : Set (Vertex d L)} {σ : Cell d L → F2} (hσ : IsChain 1 σ)
    (hc : boundary σ = 0) (hA : EndsIn σ A) (r : Vertex d L) : boundary (part A σ r) = 0 := by
  funext ⟨v, S⟩
  have h : ∀ i ∈ Sᶜ, part A σ r (v, insert i S) + part A σ r (v - e i, insert i S) =
      if root A v = r then σ (v, insert i S) + σ (v - e i, insert i S) else 0 := by
    intro i hi
    have h1 : part A σ r (v - e i, insert i S) =
        if root A v = r then σ (v - e i, insert i S) else 0 := by
      by_cases h2 : σ (v - e i, insert i S) = 0
      · simp [part, h2]
      · have h5 : S = ∅ := by
          have := hσ _ h2
          rw [card_insert_of_notMem (mem_compl.1 hi)] at this
          exact card_eq_zero.1 (by omega)
        subst h5
        have h3 := hA (v - e i) i (by simpa using h2)
        rw [sub_add_cancel] at h3
        have h4 : root A (v - e i) = root A v := root_eq_of_nb ⟨h3.1, h3.2, by
          have := near_e (v - e i) i
          rwa [sub_add_cancel] at this⟩
        simp only [part, h4]
    rw [h1]
    simp only [part]
    split_ifs <;> simp
  rw [boundary, sum_congr rfl h]
  split_ifs
  · exact congrFun hc (v, S)
  · simp

/-! ### Boundaries -/

/-- The chains of faces that are the boundary of a chain of 3-cells: the stabilizers. -/
def boundaries (d L : ℕ) : AddSubgroup (Cell d L → F2) where
  carrier := {E | ∃ C, IsChain 3 C ∧ boundary C = E}
  zero_mem' := ⟨0, fun _ h => absurd rfl h, boundary_zero⟩
  add_mem' := by
    rintro _ _ ⟨C, h, rfl⟩ ⟨C', h', rfl⟩
    exact ⟨C + C', h.add h', boundary_add _ _⟩
  neg_mem' := by
    rintro _ ⟨C, h, rfl⟩
    have hn : ∀ x : F2, -x = x := by decide
    exact ⟨C, h, funext fun c => (hn _).symm⟩

variable [NeZero L]

/-- The syndrome of `E` is on `A`, and with the components closed in small boxes `E` is a
boundary. -/
def Trivial (A : Set (Vertex d L)) (s : ℕ) (E : Cell d L → F2) : Prop :=
  ∃ D : Vertex d L → Cell d L → F2, (∀ r, IsChain 2 (D r)) ∧ (∀ r c, D r c ≠ 0 → Near s r c.1) ∧
    (∀ r, boundary (D r) = part A (boundary E) r) ∧ E + ∑ r, D r ∈ boundaries d L

theorem sum_part (A : Set (Vertex d L)) (σ : Cell d L → F2) : ∑ r, part A σ r = σ := by
  funext c
  have : (∑ r, part A σ r) c = ∑ r, part A σ r c := map_sum (Pi.evalAddMonoidHom _ c) _ _
  rw [this]
  simp [part]

omit [NeZero L] in
theorem part_zero (A : Set (Vertex d L)) (r : Vertex d L) :
    part A (0 : Cell d L → F2) r = 0 := by
  funext c
  simp [part]

theorem trivial_zero (A : Set (Vertex d L)) (s : ℕ) : Trivial A s (0 : Cell d L → F2) :=
  ⟨0, fun _ _ h => absurd rfl h, fun _ _ h => absurd rfl h, fun r => by
    rw [boundary_zero, part_zero]; exact boundary_zero, by
      rw [show (0 : Cell d L → F2) + ∑ r, (0 : Vertex d L → Cell d L → F2) r = 0 by simp]
      exact (boundaries d L).zero_mem⟩

/-- Faces near a vertex without a syndrome are a boundary. -/
theorem mem_boundaries_of_near {k : ℕ} (hL : 2 * k + 1 < L) {E : Cell d L → F2}
    {r : Vertex d L} (h2 : IsChain 2 E) (hE : ∀ c, E c ≠ 0 → Near k r c.1)
    (h0 : boundary E = 0) : E ∈ boundaries d L := by
  obtain ⟨C, -, hC, hC'⟩ := exists_filling (k := 1) (by omega)
    (fun c hc => (hE c hc).inBox hL) h2 h0
  exact ⟨C, hC, hC'⟩

/-- **Without a syndrome the errors are a stabilizer.** -/
theorem Trivial.isBoundary {A : Set (Vertex d L)} {s : ℕ} (hL : 2 * s + 1 < L)
    {E : Cell d L → F2} (h : Trivial A s E) (h0 : boundary E = 0) : E ∈ boundaries d L := by
  obtain ⟨D, hD, h1, h2, h3⟩ := h
  have h4 : ∑ r, D r ∈ boundaries d L := sum_mem fun r _ =>
    mem_boundaries_of_near hL (hD r) (h1 r) (by rw [h2, h0, part_zero])
  have h5 := (boundaries d L).sub_mem h3 h4
  rwa [add_sub_cancel_right] at h5

omit [NeZero L] in
theorem sum_apply' {ι : Type} (s : Finset ι) (f : ι → Cell d L → F2) (c : Cell d L) :
    (∑ i ∈ s, f i) c = ∑ i ∈ s, f i c := map_sum (Pi.evalAddMonoidHom _ c) _ _

omit [NeZero L] in
theorem IsChain.sum {ι : Type} (s : Finset ι) {k : ℕ} {f : ι → Cell d L → F2}
    (h : ∀ i, IsChain k (f i)) : IsChain k (∑ i ∈ s, f i) := fun c hc => by
  rw [sum_apply'] at hc
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hc
  exact h i c hi

/-- **The logical class is preserved by a round.** `U` contains the ends of the syndromes before and
after, and for every changed face its corner and the two corners next to it. -/
theorem Trivial.step {A A' U : Set (Vertex d L)} {s : ℕ} (hL : 4 * s + 3 < L)
    {E X : Cell d L → F2} (hE2 : IsChain 2 E) (hX2 : IsChain 2 X) (hU : Spread U s) (hA : A ⊆ U)
    (hA' : A' ⊆ U) (hE : EndsIn (boundary E) A) (hE' : EndsIn (boundary (E + X)) A')
    (hX : ∀ v S, X (v, S) ≠ 0 → v ∈ U ∧ ∀ j ∈ S, v + e j ∈ U)
    (h : Trivial A s E) : Trivial A' s (E + X) := by
  classical
  obtain ⟨D, hD, h1, h2, h3⟩ := h
  -- close the components after the round
  have hfill : ∀ r, ∃ D' : Cell d L → F2, IsChain 2 D' ∧ (∀ c, D' c ≠ 0 → Near s r c.1) ∧
      boundary D' = part A' (boundary (E + X)) r := by
    intro r
    have hch : IsChain 1 (boundary (E + X)) := (hE2.add hX2).boundary
    obtain ⟨D', e1, e2, e3⟩ := exists_filling (m := corner s r) (b := 2 * s + 1) (k := 0)
      (by omega) (E := part A' (boundary (E + X)) r) (fun c hc => by
        have h4 : root A' c.1 = r := by
          by_contra h5
          exact hc (by simp [part, h5])
        exact (h4 ▸ (hU.mono hA').near_root c.1).inBox (by omega))
      (fun c hc => hch c fun h0 => hc (by simp [part, h0]))
      (boundary_part hch (boundary_boundary _) hE' r)
    exact ⟨D', e2, fun c hc => near_of_inBox (e1 c hc), e3⟩
  choose D' hD' h1' h2' using hfill
  refine ⟨D', hD', h1', h2', ?_⟩
  -- the change, by components
  let Xq : Vertex d L → Cell d L → F2 := fun q c => if root U c.1 = q then X c else 0
  let Z : Vertex d L → Cell d L → F2 := fun q => Xq q + ∑ r with root U r = q, (D r + D' r)
  have hZsum : ∑ q, Z q = X + ∑ r, (D r + D' r) := by
    have e1 : ∑ q, Xq q = X := by
      funext c
      rw [sum_apply']
      simp [Xq]
    rw [sum_add_distrib, e1]
    congr 1
    exact sum_fiberwise univ (root U) fun r => D r + D' r
  have hsyn : ∀ q, boundary (Z q) = boundary (Xq q) +
      ∑ r with root U r = q, (part A (boundary E) r + part A' (boundary (E + X)) r) := by
    intro q
    have : boundary (∑ r with root U r = q, (D r + D' r)) =
        ∑ r with root U r = q, boundary (D r + D' r) := map_sum boundaryHom _ _
    rw [boundary_add, this]
    congr 1
    exact sum_congr rfl fun r _ => by rw [boundary_add, h2, h2']
  have hZ2 : ∀ q, IsChain 2 (Z q) := fun q =>
    IsChain.add (fun c hc => hX2 c fun h0 => hc (by simp [Xq, h0]))
      (IsChain.sum _ fun r => (hD r).add (hD' r))
  -- an edge in the syndrome of `Z q` has an end in the component of `q`
  have hend : ∀ (q w : Vertex d L) (i : Fin d), boundary (Z q) (w, {i}) ≠ 0 →
      (w ∈ U ∧ root U w = q) ∨ (w + e i ∈ U ∧ root U (w + e i) = q) := by
    intro q w i hne
    have hpart : ∀ (B : Set (Vertex d L)) (τ : Cell d L → F2) (r : Vertex d L), B ⊆ U →
        EndsIn τ B → root U r = q → part B τ r (w, {i}) ≠ 0 → w ∈ U ∧ root U w = q := by
      intro B τ r hB hτ hr hp
      unfold part at hp
      split_ifs at hp with hroot
      · refine ⟨hB (hτ w i hp).1, ?_⟩
        rw [← hr, ← hroot]
        exact (root_eq_iff.2 (conn_mono hB (conn_root B _))).symm
      · exact absurd rfl hp
    rw [hsyn, Pi.add_apply] at hne
    by_cases hx : boundary (Xq q) (w, {i}) = 0
    · left
      rw [hx, zero_add, sum_apply'] at hne
      obtain ⟨r, hr, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
      by_cases h5 : part A (boundary E) r (w, {i}) = 0
      · rw [Pi.add_apply, h5, zero_add] at hne
        exact hpart A' _ r hA' hE' (mem_filter.1 hr).2 hne
      · exact hpart A _ r hA hE (mem_filter.1 hr).2 h5
    · left
      rw [boundary_edge] at hx
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero hx
      by_cases h5 : Xq q (w, insert j {i}) = 0
      · rw [h5, zero_add] at hj
        simp only [Xq] at hj
        split_ifs at hj with hroot
        · obtain ⟨g1, g2⟩ := hX _ _ hj
          have g3 := g2 j (mem_insert_self _ _)
          rw [sub_add_cancel] at g3
          refine ⟨g3, ?_⟩
          rw [← hroot]
          refine (root_eq_of_nb ⟨g1, g3, ?_⟩).symm
          have := near_e (w - e j) j
          rwa [sub_add_cancel] at this
        · exact absurd rfl hj
      · simp only [Xq] at h5
        split_ifs at h5 with hroot
        · exact ⟨(hX _ _ h5).1, hroot⟩
        · exact absurd rfl h5
  -- so all these syndromes vanish
  have hzero : ∀ q, boundary (Z q) = 0 := by
    intro q
    funext ⟨w, S⟩
    by_contra hne
    obtain ⟨i, rfl⟩ := card_eq_one.1 ((hZ2 q).boundary _ hne)
    have htot : ∑ q', boundary (Z q') (w, {i}) = 0 := by
      have e1 : ∑ q', boundary (Z q') = 0 := by
        have : ∑ q', boundary (Z q') = boundary (∑ q', Z q') := (map_sum boundaryHom _ _).symm
        have e2 : boundary (∑ r, (D r + D' r)) = ∑ r, boundary (D r + D' r) :=
          map_sum boundaryHom _ _
        rw [this, hZsum, boundary_add, e2, sum_congr rfl fun r _ => by
          rw [boundary_add, h2, h2'], sum_add_distrib, sum_part, sum_part, boundary_add]
        funext x
        have key : ∀ a b : F2, a + (b + (b + a)) = 0 := by decide
        exact key _ _
      rw [← sum_apply', e1]
      rfl
    rw [sum_eq_single_of_mem q (mem_univ q) fun q' _ hq' => ?_] at htot
    · exact hne htot
    · by_contra hne'
      refine hq' ?_
      have hs : w ∈ U → w + e i ∈ U → root U w = root U (w + e i) :=
        fun a b => root_eq_of_nb ⟨a, b, near_e w i⟩
      rcases hend q w i hne with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases hend q' w i hne' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [← a2, ← b2]
      exacts [(hs a1 b1).symm, hs b1 a1]
  have hbd : ∀ q, Z q ∈ boundaries d L := fun q => by
    refine mem_boundaries_of_near (k := 2 * s + 1) (by omega) (r := q) (hZ2 q) (fun c hc => ?_)
      (hzero q)
    by_cases h5 : Xq q c = 0
    · simp only [Z, Pi.add_apply, h5, zero_add, sum_apply'] at hc
      obtain ⟨r, hr, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
      have h6 : Near s q r := (mem_filter.1 hr).2 ▸ hU.near_root r
      have h7 : Near s r c.1 := by
        by_cases h8 : D r c = 0
        · exact h1' r c fun h9 => hne (by rw [h8, h9, add_zero])
        · exact h1 r c h8
      exact (h6.trans h7).mono (by omega)
    · have h6 : root U c.1 = q := by
        by_contra h7
        exact h5 (by simp [Xq, h7])
      exact (h6 ▸ hU.near_root c.1).mono (by omega)
  have hall : ∑ q, Z q ∈ boundaries d L := sum_mem fun q _ => hbd q
  have := (boundaries d L).add_mem h3 hall
  rw [hZsum, sum_add_distrib] at this
  have e1 : E + X + ∑ r, D' r = E + ∑ r, D r + (X + (∑ r, D r + ∑ r, D' r)) := by
    funext x
    have key : ∀ a b c d : F2, c + d + b = c + a + (d + (a + b)) := by decide
    exact key _ _ _ _
  rw [e1]
  exact this

end SweepRule.Dim
