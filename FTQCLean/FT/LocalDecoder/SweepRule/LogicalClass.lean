/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.Filling
import FTQCLean.FT.LocalDecoder.SweepRule.Lift

/-!
# The logical class does not change while the syndrome has small components

`Trivial A s E`: after closing every component of the syndrome of the errors `E` inside a small box,
they are a boundary of cubes. `A` is a set that contains the syndrome.

* `Trivial.step`: **this is preserved by a round**, if the components of the vertices that are
  active before or after the round are small.
* `Trivial.isBoundary`: without a syndrome the errors are a boundary, so a stabilizer.
-/

open Finset

namespace SweepRule

variable {L : ℕ}

/-- The vertices differ by at most `k` in every coordinate. -/
def Near (k : ℕ) (x y : Vertex L) : Prop :=
  ∃ d : Fin 3 → ℤ, (∀ i, |d i| ≤ k) ∧ y = x + proj L d

theorem Near.symm {k : ℕ} {x y : Vertex L} (h : Near k x y) : Near k y x := by
  obtain ⟨d, h1, rfl⟩ := h
  refine ⟨-d, fun i => by simpa using h1 i, ?_⟩
  funext i
  simp [proj]

theorem Near.trans {k l : ℕ} {x y z : Vertex L} (h : Near k x y) (h' : Near l y z) :
    Near (k + l) x z := by
  obtain ⟨d, h1, rfl⟩ := h
  obtain ⟨d', h1', rfl⟩ := h'
  refine ⟨d + d', fun i => ?_, ?_⟩
  · push_cast
    exact (abs_add_le _ _).trans (add_le_add (h1 i) (h1' i))
  · funext i
    simp [proj, add_assoc]

theorem Near.mono {k l : ℕ} {x y : Vertex L} (h : Near k x y) (hkl : k ≤ l) : Near l x y := by
  obtain ⟨d, h1, h2⟩ := h
  exact ⟨d, fun i => (h1 i).trans (by exact_mod_cast hkl), h2⟩

theorem near_self (k : ℕ) (x : Vertex L) : Near k x x :=
  ⟨0, fun i => by simp, by funext i; simp [proj]⟩

/-- The lower corner of the box around a vertex. -/
def corner (k : ℕ) (r : Vertex L) : Vertex L := fun i => r i - (k + 1 : ℕ)

theorem Near.inBox {k : ℕ} (hL : 2 * k + 1 < L) {r x : Vertex L} (h : Near k r x) (j : Fin 3) :
    InBox (corner k r) (2 * k + 1) (x, j) := by
  obtain ⟨d, h1, rfl⟩ := h
  intro i
  have h2 := abs_le.1 (h1 i)
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d i + k + 1 by omega)
  have h3 : (r + proj L d) i - corner k r i = (n : ZMod L) := by
    have : ((d i + k + 1 : ℤ) : ZMod L) = ((n : ℤ) : ZMod L) := by rw [hn]
    push_cast at this
    simp only [Pi.add_apply, proj, corner]
    push_cast
    rw [← this]
    ring
  rw [h3, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega)]
  omega

theorem near_of_inBox [NeZero L] {k : ℕ} {r : Vertex L} {c : Cell L}
    (h : InBox (corner k r) (2 * k + 1) c) : Near k r c.1 := by
  refine ⟨fun i => ((c.1 i - corner k r i).val : ℤ) - (k + 1), fun i => ?_, ?_⟩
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
def Nb (U : Set (Vertex L)) (x y : Vertex L) : Prop := x ∈ U ∧ y ∈ U ∧ Near 1 x y

/-- The components of `U`. Vertices outside `U` are alone. -/
def comp (U : Set (Vertex L)) : Setoid (Vertex L) where
  r := Relation.ReflTransGen (Nb U)
  iseqv := ⟨fun _ => .refl, fun h => by
    induction h with
    | refl => exact .refl
    | tail _ h ih => exact .head ⟨h.2.1, h.1, h.2.2.symm⟩ ih, fun h h' => h.trans h'⟩

/-- A representative of the component. -/
noncomputable def root (U : Set (Vertex L)) (x : Vertex L) : Vertex L :=
  (Quotient.mk (comp U) x).out

theorem root_eq_iff {U : Set (Vertex L)} {x y : Vertex L} :
    root U x = root U y ↔ Relation.ReflTransGen (Nb U) x y := by
  unfold root
  rw [Quotient.out_inj]
  exact Quotient.eq (r := comp U)

theorem conn_root (U : Set (Vertex L)) (x : Vertex L) :
    Relation.ReflTransGen (Nb U) (root U x) x := Quotient.mk_out (s := comp U) x

theorem conn_mono {A U : Set (Vertex L)} (hA : A ⊆ U) {x y : Vertex L}
    (h : Relation.ReflTransGen (Nb A) x y) : Relation.ReflTransGen (Nb U) x y :=
  Relation.ReflTransGen.mono (fun _ _ h' => ⟨hA h'.1, hA h'.2.1, h'.2.2⟩) _ _ h

theorem root_eq_of_nb {U : Set (Vertex L)} {x y : Vertex L} (h : Nb U x y) :
    root U x = root U y := root_eq_iff.2 (.single h)

/-- All components have a size of at most `s`. -/
def Spread (U : Set (Vertex L)) (s : ℕ) : Prop :=
  ∀ x y, x ∈ U → Relation.ReflTransGen (Nb U) x y → Near s x y

theorem Spread.near_root {U : Set (Vertex L)} {s : ℕ} (h : Spread U s) (x : Vertex L) :
    Near s (root U x) x := by
  by_cases hx : root U x ∈ U
  · exact h _ _ hx (conn_root U x)
  · rcases Relation.ReflTransGen.cases_head (conn_root U x) with h' | ⟨c, hc, -⟩
    exacts [by rw [h']; exact near_self s x, absurd hc.1 hx]

theorem Spread.mono {U A : Set (Vertex L)} {s : ℕ} (h : Spread U s) (hA : A ⊆ U) : Spread A s :=
  fun x y hx hxy => h x y (hA hx) (conn_mono hA hxy)

/-- The part of a chain of edges on the component of `r`. -/
noncomputable def part (A : Set (Vertex L)) (σ : Cell L → F2) (r : Vertex L) (c : Cell L) : F2 :=
  open Classical in if root A c.1 = r then σ c else 0

/-- Both ends of all edges of `σ` are in `A`. -/
def EndsIn (σ : Cell L → F2) (A : Set (Vertex L)) : Prop :=
  ∀ c, σ c ≠ 0 → c.1 ∈ A ∧ c.1 + e c.2 ∈ A

theorem proj_single (i : Fin 3) (a : ℤ) :
    proj L (Pi.single i a) = Pi.single i (a : ZMod L) := by
  funext j
  by_cases h : j = i
  · subst h; simp [proj]
  · simp [proj, h]

theorem near_e (x : Vertex L) (i : Fin 3) : Near 1 x (x + e i) := by
  refine ⟨Pi.single i 1, fun j => ?_, by rw [proj_single, e, Int.cast_one]⟩
  by_cases h : j = i
  · subst h; simp
  · simp [h]

theorem closed_part {A : Set (Vertex L)} {σ : Cell L → F2} (hσ : Closed σ) (hA : EndsIn σ A)
    (r : Vertex L) : Closed (part A σ r) := by
  intro v
  have h : ∀ i, part A σ r (v, i) + part A σ r (v - e i, i) =
      if root A v = r then σ (v, i) + σ (v - e i, i) else 0 := by
    intro i
    have h1 : part A σ r (v - e i, i) = if root A v = r then σ (v - e i, i) else 0 := by
      by_cases h2 : σ (v - e i, i) = 0
      · simp [part, h2]
      · have h3 := hA _ h2
        simp only [sub_add_cancel] at h3
        have h4 : root A (v - e i) = root A v := root_eq_of_nb ⟨h3.1, h3.2, by
          have := near_e (v - e i) i
          rwa [sub_add_cancel] at this⟩
        simp only [part, h4]
    rw [h1]
    simp only [part]
    split_ifs <;> simp
  rw [sum_congr rfl fun i _ => h i]
  split_ifs
  · exact hσ v
  · simp

/-! ### Boundaries -/

/-- The syndrome as a homomorphism. -/
def syndromeHom : (Cell L → F2) →+ (Cell L → F2) where
  toFun := syndrome
  map_zero' := by funext c; simp [syndrome]
  map_add' := syndrome_add

/-- The boundary of cubes as a homomorphism. -/
def cubeBoundaryHom : (Vertex L → F2) →+ (Cell L → F2) where
  toFun := cubeBoundary
  map_zero' := by funext c; simp [cubeBoundary]
  map_add' C C' := by funext c; simp only [cubeBoundary, Pi.add_apply]; ring

/-- The errors are a stabilizer. -/
def IsBoundary (E : Cell L → F2) : Prop := E ∈ (cubeBoundaryHom (L := L)).range

theorem isBoundary_iff {E : Cell L → F2} : IsBoundary E ↔ ∃ C, E = cubeBoundary C :=
  ⟨fun ⟨C, h⟩ => ⟨C, h.symm⟩, fun ⟨C, h⟩ => ⟨C, h.symm⟩⟩

variable [NeZero L]

/-- The syndrome of `E` is on `A`, and with the components closed in small boxes `E` is a
boundary. -/
def Trivial (A : Set (Vertex L)) (s : ℕ) (E : Cell L → F2) : Prop :=
  ∃ D : Vertex L → Cell L → F2, (∀ r c, D r c ≠ 0 → Near s r c.1) ∧
    (∀ r, syndrome (D r) = part A (syndrome E) r) ∧ IsBoundary (E + ∑ r, D r)

theorem sum_part (A : Set (Vertex L)) (σ : Cell L → F2) : ∑ r, part A σ r = σ := by
  funext c
  have : (∑ r, part A σ r) c = ∑ r, part A σ r c := map_sum (Pi.evalAddMonoidHom _ c) _ _
  rw [this]
  simp [part]

theorem trivial_zero (A : Set (Vertex L)) (s : ℕ) : Trivial A s (0 : Cell L → F2) :=
  ⟨0, fun _ _ h => absurd rfl h, fun r => by
    funext c
    simp [part, syndrome], by
      rw [show (0 : Cell L → F2) + ∑ r, (0 : Vertex L → Cell L → F2) r = 0 by simp]
      exact (cubeBoundaryHom (L := L)).range.zero_mem⟩

/-- Faces near a vertex without a syndrome are a boundary. -/
theorem isBoundary_of_near {k : ℕ} (hL : 2 * k + 1 < L) {E : Cell L → F2} {r : Vertex L}
    (hE : ∀ c, E c ≠ 0 → Near k r c.1) (h0 : syndrome E = 0) : IsBoundary E :=
  isBoundary_iff.2 (exists_cubes (by omega) (fun c hc => (hE c hc).inBox hL c.2) h0)

/-- **Without a syndrome the errors are a stabilizer.** -/
theorem Trivial.isBoundary {A : Set (Vertex L)} {s : ℕ} (hL : 2 * s + 1 < L) {E : Cell L → F2}
    (h : Trivial A s E) (h0 : syndrome E = 0) : IsBoundary E := by
  obtain ⟨D, h1, h2, h3⟩ := h
  have h4 : IsBoundary (∑ r, D r) := sum_mem fun r _ => isBoundary_of_near hL (h1 r) (by
    rw [h2, h0]
    funext c
    simp [part])
  have h5 := (cubeBoundaryHom (L := L)).range.sub_mem h3 h4
  rwa [add_sub_cancel_right] at h5

omit [NeZero L] in
theorem faceAt_owner (ω : Fin 3 → Bool) (c : Cell L) : faceAt ω (owner ω c) c.2 = c := by
  have key : ∀ a b : Vertex L, c.1 + a + b - a - b = c.1 := fun a b => by abel
  exact Prod.ext (key _ _) rfl

omit [NeZero L] in
theorem near_st (ω : Fin 3 → Bool) (x : Vertex L) (i : Fin 3) : Near 1 x (x + st ω i) := by
  unfold st
  split_ifs
  · exact near_e x i
  · have := (near_e (x - e i) i).symm
    rwa [sub_add_cancel, sub_eq_add_neg] at this

omit [NeZero L] in
theorem near_faceAt (ω : Fin 3 → Bool) (v : Vertex L) (k : Fin 3) : Near 1 v (faceAt ω v k).1 := by
  have h12 : k + 1 ≠ k + 2 := by revert k; decide
  refine ⟨fun i => if (i = k + 1 ∨ i = k + 2) ∧ ω i = false then -1 else 0, fun i => ?_, ?_⟩
  · beta_reduce
    split_ifs <;> simp
  · funext i
    simp only [faceAt, proj, Pi.add_apply, Pi.sub_apply, e]
    by_cases h1 : i = k + 1
    · subst h1
      cases ω (k + 1) <;> cases ω (k + 2) <;> simp [h12, sub_eq_add_neg]
    · by_cases h2 : i = k + 2
      · subst h2
        cases ω (k + 1) <;> cases ω (k + 2) <;> simp [h12.symm, sub_eq_add_neg]
      · cases ω (k + 1) <;> cases ω (k + 2) <;> simp [h1, h2]

/-- **The logical class is preserved by a round.** `U` contains the ends of the syndromes before and
after, and for every changed face its first corner and the two corners next to it. -/
theorem Trivial.step {A A' U : Set (Vertex L)} {s : ℕ} (hL : 4 * s + 3 < L) {E X : Cell L → F2}
    (ω : Fin 3 → Bool) (hU : Spread U s) (hA : A ⊆ U) (hA' : A' ⊆ U)
    (hE : EndsIn (syndrome E) A) (hE' : EndsIn (syndrome (E + X)) A')
    (hX : ∀ v k, X (faceAt ω v k) ≠ 0 → v ∈ U ∧ ∀ j ≠ k, v + st ω j ∈ U)
    (h : Trivial A s E) : Trivial A' s (E + X) := by
  classical
  obtain ⟨D, h1, h2, h3⟩ := h
  -- close the components after the round
  have hfill : ∀ r, ∃ D' : Cell L → F2, (∀ c, D' c ≠ 0 → Near s r c.1) ∧
      syndrome D' = part A' (syndrome (E + X)) r := by
    intro r
    obtain ⟨D', e1, e2⟩ := exists_filling (m := corner s r) (b := 2 * s + 1) (by omega)
      (s := part A' (syndrome (E + X)) r) (fun c hc => by
        have h4 : root A' c.1 = r := by
          by_contra h5
          exact hc (by simp [part, h5])
        exact ((h4 ▸ (hU.mono hA').near_root c.1).inBox (by omega) c.2))
      (closed_part (closed_syndrome _) hE' r)
    exact ⟨D', fun c hc => near_of_inBox (e1 c hc), e2⟩
  choose D' h1' h2' using hfill
  refine ⟨D', h1', h2', ?_⟩
  -- the change, by components
  let Xq : Vertex L → Cell L → F2 := fun q c => if root U (owner ω c) = q then X c else 0
  let Z : Vertex L → Cell L → F2 := fun q => Xq q + ∑ r with root U r = q, (D r + D' r)
  have hZsum : ∑ q, Z q = X + ∑ r, (D r + D' r) := by
    have e1 : ∑ q, Xq q = X := by
      funext c
      have : (∑ q, Xq q) c = ∑ q, Xq q c := map_sum (Pi.evalAddMonoidHom _ c) _ _
      rw [this]
      simp [Xq]
    rw [sum_add_distrib, e1]
    congr 1
    exact sum_fiberwise univ (root U) fun r => D r + D' r
  have hsyn : ∀ q, syndrome (Z q) = syndrome (Xq q) +
      ∑ r with root U r = q, (part A (syndrome E) r + part A' (syndrome (E + X)) r) := by
    intro q
    have : syndrome (∑ r with root U r = q, (D r + D' r)) =
        ∑ r with root U r = q, syndrome (D r + D' r) := map_sum syndromeHom _ _
    rw [syndrome_add, this]
    congr 1
    exact sum_congr rfl fun r _ => by rw [syndrome_add, h2, h2']
  -- an edge in the syndrome of `Z q` has an end in the component of `q`
  have hend : ∀ (q w : Vertex L) (i : Fin 3), syndrome (Z q) (fwd ω w i) ≠ 0 →
      (w ∈ U ∧ root U w = q) ∨ (w + st ω i ∈ U ∧ root U (w + st ω i) = q) := by
    intro q w i hne
    have hpart : ∀ (B : Set (Vertex L)) (τ : Cell L → F2) (r : Vertex L), B ⊆ U → EndsIn τ B →
        root U r = q → part B τ r (fwd ω w i) ≠ 0 →
          (w ∈ U ∧ root U w = q) ∨ (w + st ω i ∈ U ∧ root U (w + st ω i) = q) := by
      intro B τ r hB hτ hr hp
      unfold part at hp
      split_ifs at hp with hroot
      · have h5 := (hτ _ hp).1
        have h6 : root U (fwd ω w i).1 = q := by
          rw [← hr, ← hroot]
          exact (root_eq_iff.2 (conn_mono hB (conn_root B _))).symm
        unfold fwd st at *
        cases hω : ω i <;> simp only [hω, Bool.false_eq_true, ite_true, ite_false] at h5 h6 ⊢
        · rw [sub_eq_add_neg] at h5 h6
          exact .inr ⟨hB h5, h6⟩
        · exact .inl ⟨hB h5, h6⟩
      · exact absurd rfl hp
    rw [hsyn, Pi.add_apply] at hne
    by_cases hx : syndrome (Xq q) (fwd ω w i) = 0
    · rw [hx, zero_add] at hne
      have : (∑ r with root U r = q, (part A (syndrome E) r + part A' (syndrome (E + X)) r))
          (fwd ω w i) = ∑ r with root U r = q, (part A (syndrome E) r (fwd ω w i) +
            part A' (syndrome (E + X)) r (fwd ω w i)) := map_sum (Pi.evalAddMonoidHom _ _) _ _
      rw [this] at hne
      obtain ⟨r, hr, hne⟩ := exists_ne_zero_of_sum_ne_zero hne
      by_cases h5 : part A (syndrome E) r (fwd ω w i) = 0
      · rw [h5, zero_add] at hne
        exact hpart A' _ r hA' hE' (mem_filter.1 hr).2 hne
      · exact hpart A _ r hA hE (mem_filter.1 hr).2 h5
    · left
      have hown : ∀ v k, k ≠ i → (v = w ∨ ∃ j ≠ k, v + st ω j = w) →
          Xq q (faceAt ω v k) ≠ 0 → w ∈ U ∧ root U w = q := by
        intro v k _ hv hq
        simp only [Xq, owner_faceAt] at hq
        split_ifs at hq with hroot
        · obtain ⟨g1, g2⟩ := hX v k hq
          rcases hv with rfl | ⟨j, hj, rfl⟩
          · exact ⟨g1, hroot⟩
          · exact ⟨g2 j hj, by rw [← hroot]
                               exact (root_eq_of_nb ⟨g1, g2 j hj, near_st ω v j⟩).symm⟩
        · exact absurd rfl hq
      have n1 : i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 2 ≠ i + 1 := by clear * -; revert i; decide
      rw [syndrome_fwd] at hx
      by_contra hc
      refine hx ?_
      have g : ∀ v k, k ≠ i → (v = w ∨ ∃ j ≠ k, v + st ω j = w) → Xq q (faceAt ω v k) = 0 :=
        fun v k hk hv => by
          by_contra h5
          exact hc (hown v k hk hv h5)
      rw [g _ _ n1.1 (.inl rfl), g _ _ n1.1 (.inr ⟨i + 2, n1.2.2, sub_add_cancel _ _⟩),
        g _ _ n1.2.1 (.inl rfl), g _ _ n1.2.1 (.inr ⟨i + 1, n1.2.2.symm, sub_add_cancel _ _⟩)]
      simp
  -- so all these syndromes vanish
  have hzero : ∀ q, syndrome (Z q) = 0 := by
    intro q
    funext c
    obtain ⟨w, hw⟩ : ∃ w, c = fwd ω w c.2 := by
      refine ⟨if ω c.2 then c.1 else c.1 + e c.2, ?_⟩
      unfold fwd
      cases ω c.2 <;> simp
    rw [hw]
    by_contra hne
    have htot : ∑ q', syndrome (Z q') (fwd ω w c.2) = 0 := by
      have e1 : ∑ q', syndrome (Z q') = 0 := by
        have : ∑ q', syndrome (Z q') = syndrome (∑ q', Z q') := (map_sum syndromeHom _ _).symm
        have e2 : syndrome (∑ r, (D r + D' r)) = ∑ r, syndrome (D r + D' r) :=
          map_sum syndromeHom _ _
        rw [this, hZsum, syndrome_add, e2, sum_congr rfl fun r _ => by
          rw [syndrome_add, h2, h2'], sum_add_distrib, sum_part, sum_part, syndrome_add]
        funext x
        have key : ∀ a b : F2, a + (b + (b + a)) = 0 := by decide
        exact key _ _
      have := congrFun e1 (fwd ω w c.2)
      rw [show (∑ q', syndrome (Z q')) (fwd ω w c.2) = ∑ q', syndrome (Z q') (fwd ω w c.2) from
        map_sum (Pi.evalAddMonoidHom _ _) _ _] at this
      exact this
    rw [sum_eq_single_of_mem q (mem_univ q) fun q' _ hq' => ?_] at htot
    · exact hne htot
    · by_contra hne'
      refine hq' ?_
      have hs : w ∈ U → w + st ω c.2 ∈ U → root U w = root U (w + st ω c.2) :=
        fun a b => root_eq_of_nb ⟨a, b, near_st ω w c.2⟩
      rcases hend q w c.2 hne with ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
        rcases hend q' w c.2 hne' with ⟨b1, b2⟩ | ⟨b1, b2⟩ <;> rw [← a2, ← b2]
      exacts [(hs a1 b1).symm, hs b1 a1]
  have hbd : ∀ q, IsBoundary (Z q) := fun q => by
    refine isBoundary_of_near (k := 2 * s + 1) (by omega) (r := q) (fun c hc => ?_) (hzero q)
    by_cases h5 : Xq q c = 0
    · simp only [Z, Pi.add_apply, h5, zero_add] at hc
      rw [show (∑ r with root U r = q, (D r + D' r)) c = ∑ r with root U r = q, (D r c + D' r c)
        from map_sum (Pi.evalAddMonoidHom _ _) _ _] at hc
      obtain ⟨r, hr, hne⟩ := exists_ne_zero_of_sum_ne_zero hc
      have h6 : Near s q r := (mem_filter.1 hr).2 ▸ hU.near_root r
      have h7 : Near s r c.1 := by
        by_cases h8 : D r c = 0
        · exact h1' r c fun h9 => hne (by rw [h8, h9, add_zero])
        · exact h1 r c h8
      exact (h6.trans h7).mono (by omega)
    · have h6 : root U (owner ω c) = q := by
        by_contra h7
        exact h5 (by simp [Xq, h7])
      have h7 := near_faceAt ω (owner ω c) c.2
      rw [faceAt_owner] at h7
      exact ((h6 ▸ hU.near_root (owner ω c)).trans h7).mono (by omega)
  have hall : IsBoundary (∑ q, Z q) := sum_mem fun q _ => hbd q
  have := (cubeBoundaryHom (L := L)).range.add_mem h3 hall
  rw [hZsum, sum_add_distrib] at this
  have e1 : E + X + ∑ r, D' r = E + ∑ r, D r + (X + (∑ r, D r + ∑ r, D' r)) := by
    funext x
    have key : ∀ a b c d : F2, c + d + b = c + a + (d + (a + b)) := by decide
    exact key _ _ _ _
  rw [e1]
  exact this

end SweepRule
