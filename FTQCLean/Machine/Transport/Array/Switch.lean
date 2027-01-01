/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Program

/-!
# An address switch by six selective, noncrossing translations

Place the atoms at the centres of disjoint three-by-three cells. For a horizontal switch,
atoms going right enter the upper lane, atoms going left the lower lane. Each lane moves
by a common offset. Returning to the centres is safe by injectivity of the destination.
Vertical switches exchange the two coordinates. All six moves are translations of a
selected subset, including when clocks are shared across many rows.
-/

open Finset

namespace AtomArray.Transport

variable {A : Type} {params : Params}
  {u T L d : ℕ} {F : ℕ → ℕ} {W : Finset Point} {x y x' : A → ℤ}

/-- Put the main direction first in a horizontal switch, second in a vertical switch. -/
def orient (h : Bool) (a b : ℤ) : Point := if h then (a, b) else (b, a)

/-- Positions in the three parallel lanes, with signed lane labels. -/
def lane (h : Bool) (x y s : A → ℤ) (i : A) : Point :=
  orient h (3 * x i + 1) (3 * y i + 1 + s i)

/-- Distinct cell addresses in a square of side `L` cells. -/
structure Cells (L : ℕ) (x y : A → ℤ) : Prop where
  xBound : ∀ i, 0 ≤ x i ∧ x i < L
  yBound : ∀ i, 0 ≤ y i ∧ y i < L
  inj : Function.Injective fun i ↦ (x i, y i)

private theorem lane_mem (h : Bool) {s : A → ℤ} (hW : square 0 (3 * L) ⊆ W)
    (hx : ∀ i, 0 ≤ x i ∧ x i < L) (hy : ∀ i, 0 ≤ y i ∧ y i < L)
    (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) (i : A) : lane h x y s i ∈ W := by
  apply hW
  have := hx i
  have := hy i
  have := hs i
  cases h <;> simp [lane, orient, square] <;> omega

private theorem crossing_test (h : Bool) {a b c e f g j k : ℤ} :
    nonCrossingPairB 1 (orient h a b) (orient h c e) (orient h f g) (orient h j k) = true ↔
      (a < f ∧ c < j) ∨ (f < a ∧ j < c) ∨ (b < g ∧ e < k) ∨ (g < b ∧ k < e) := by
  cases h <;> simp [nonCrossingPairB, orient] <;> omega

private theorem span_orient (h : Bool) (a b c e : ℤ) :
    span (orient h a b, orient h c e) = max (a - c).natAbs (b - e).natAbs := by
  cases h <;> simp [orient, span, max_comm]

/-- Move in or out of one lane. During this operation the column stays fixed. -/
private theorem change_lane (h : Bool) (hW : square 0 (3 * L) ⊆ W) (hp : Cells L x y)
    {s t : A → ℤ} (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1) (ht : ∀ i, -1 ≤ t i ∧ t i ≤ 1)
    {z : ℤ} (hz : ∀ i, t i = s i ∨ t i = s i + z)
    (hsep : params.minSep = 1) (hT : params.tMove ≤ T) (hc : 2 * u * 2 ≤ F T) :
    ∃ a : Leg params u F W (lane h x y s) (lane h x y t), a.ns = T := by
  refine ⟨⟨T, lane_mem _ hW hp.xBound hp.yBound hs,
    lane_mem _ hW hp.xBound hp.yBound ht, hT, ?_, ?_, ?_⟩, rfl⟩
  · intro i j hij
    have hne : x i = x j → y i ≠ y j :=
      fun h₁ h₂ ↦ hij (hp.inj (Prod.ext h₁ h₂))
    rw [hsep, lane, lane, lane, lane, crossing_test]
    have := hs i
    have := hs j
    have := ht i
    have := ht j
    omega
  · intro i
    refine (Nat.mul_le_mul_left _ ?_).trans hc
    rw [lane, lane, span_orient]
    have := hs i
    have := ht i
    omega
  · refine ⟨orient h 0 z, by cases h <;> simp [orient], fun i ↦ ?_⟩
    rcases hz i with hi | hi
    · left
      simp [lane, hi]
    · right
      cases h <;> simp [lane, hi, orient, add_assoc]

/-- Translate just one lane by `d` cells, in either direction. All other lanes are parked. -/
private theorem along_lane (h : Bool) (hW : square 0 (3 * L) ⊆ W) (hp : Cells L x y)
    {m s : A → ℤ} (hm : ∀ i, 0 ≤ m i ∧ m i < L) (hs : ∀ i, -1 ≤ s i ∧ s i ≤ 1)
    (z : ℤ) (hmov : ∀ i, m i = x i + if s i = z then d else 0)
    (hsep : params.minSep = 1) (hT : params.tMove ≤ T) (hc : 2 * u * (3 * d) ≤ F T) :
    ∃ a : Leg params u F W (lane h x y s) (lane h m y s), a.ns = T := by
  refine ⟨⟨T, lane_mem _ hW hp.xBound hp.yBound hs,
    lane_mem _ hW hm hp.yBound hs, hT, ?_, ?_, ?_⟩, rfl⟩
  · intro i j hij
    have hne : x i = x j → y i ≠ y j :=
      fun h₁ h₂ ↦ hij (hp.inj (Prod.ext h₁ h₂))
    rw [hsep, lane, lane, lane, lane, crossing_test]
    have := hs i
    have := hs j
    by_cases he : s i = s j
    · rw [hmov, hmov, he]
      omega
    · omega
  · intro i
    refine (Nat.mul_le_mul_left _ ?_).trans hc
    rw [lane, lane, span_orient, hmov]
    split <;> omega
  · refine ⟨orient h (3 * d) 0, by cases h <;> simp [orient], fun i ↦ ?_⟩
    by_cases he : s i = z
    · right
      cases h <;> simp [lane, orient, hmov, he, Prod.ext_iff] <;> omega
    · left
      simp [lane, hmov, he]

/-- A switch keeps any set of passengers with a common displacement
together on **each** of its six moves. The conclusion works for any
property of routes closed under concatenation and synchronized legs. -/
theorem switch_together (h : Bool) (hW : square 0 (3 * L) ⊆ W)
    (hp : Cells L x y) (hq : Cells L x' y)
    (hd : 0 < d) (hgap : ∀ i, x' i = x i ∨ x' i = x i + d ∨ x i = x' i + d)
    (hsep : params.minSep = 1) (hT : params.tMove ≤ T) (hc : 2 * u * (3 * d) ≤ F T)
    (R : A → A → Prop) (hr : ∀ i j, R i j → x i - x' i = x j - x' j)
    (P : (A → Point) → (A → Point) → ℕ → ℕ → Prop)
    (hleg : ∀ {p q} (a : Leg params u F W p q), a.ns = T →
      (∀ i j, R i j → p i - q i = p j - q j) → P p q 1 T)
    (hadd : ∀ {p q r d e t v}, P p q d t → P q r e v → P p r (d + e) (t + v)) :
    P (lane h x y 0) (lane h x' y 0) 6 (6 * T) := by
  let s := fun i ↦ if x i < x' i then (1 : ℤ) else if x' i < x i then -1 else 0
  let t := fun i ↦ if x i < x' i then (1 : ℤ) else 0
  let m := fun i ↦ max (x i) (x' i)
  have hs (i) : -1 ≤ s i ∧ s i ≤ 1 := by unfold s; split_ifs <;> omega
  have ht (i) : -1 ≤ t i ∧ t i ≤ 1 := by unfold t; split <;> omega
  have h0 (i : A) : (-1 : ℤ) ≤ 0 ∧ (0 : ℤ) ≤ 1 := by decide
  have h1 (i) : t i = 0 ∨ t i = 0 + 1 := by unfold t; split <;> omega
  have h2 (i) : s i = t i ∨ s i = t i + (-1) := by unfold t s; split_ifs <;> omega
  have hm (i) : 0 ≤ m i ∧ m i < L :=
    ⟨(hp.xBound i).1.trans (le_max_left ..), max_lt (hp.xBound i).2 (hq.xBound i).2⟩
  have offsets (i) :
      m i = x i + (if s i = 1 then d else 0) ∧
      m i = x' i + (if s i = -1 then d else 0) := by
    rcases hgap i with he | he | he
    · simp [m, s, he]
    · have hi : x i < x' i := by omega
      simpa [m, s, hi, max_eq_right hi.le] using he
    · have hi : x' i < x i := by omega
      simpa [m, s, hi, not_lt_of_ge hi.le, max_eq_left hi.le] using he
  have hc' : 2 * u * 2 ≤ F T := (Nat.mul_le_mul_left _ (by omega : 2 ≤ 3 * d)).trans hc
  obtain ⟨a,ha⟩ := change_lane h hW hp (s := 0) h0 ht (z := 1) h1 hsep hT hc'
  obtain ⟨b,hb⟩ := change_lane h hW hp ht hs h2 hsep hT hc'
  obtain ⟨c,hc₁⟩ := along_lane h hW hp hm hs 1 (fun i ↦ (offsets i).1) hsep hT hc
  obtain ⟨e,he⟩ := along_lane h hW hq hm hs (-1) (fun i ↦ (offsets i).2) hsep hT hc
  obtain ⟨f,hf⟩ := change_lane h hW hq ht hs h2 hsep hT hc'
  obtain ⟨g,hg⟩ := change_lane h hW hq (s := 0) h0 ht (z := 1) h1 hsep hT hc'
  have pair (i j) (hij : R i j) :
      s i = s j ∧ t i = t j ∧ x i - m i = x j - m j ∧ m i - x' i = m j - x' j := by
    have := hr i j hij
    unfold s t m
    split_ifs <;> omega
  rw [show 6 * T = T + T + T + T + T + T by omega]
  refine hadd (hadd (hadd (hadd (hadd (hleg a ha ?_) (hleg b hb ?_)) (hleg c hc₁ ?_))
    (hleg e.reverse he ?_)) (hleg f.reverse hf ?_)) (hleg g.reverse hg ?_)
  all_goals
    intro i j hij
    have := pair i j hij
    cases h <;> simp only [lane, orient, Pi.zero_apply, Bool.false_eq_true, ite_false, ite_true,
      Prod.mk_sub_mk, Prod.mk.injEq] <;> omega

variable [Fintype A] [DecidableEq A]

/-- **One switch.** Injective source and destination addresses differ, along one axis,
by either zero or exactly `d` cells. Six translations suffice with maximum displacement
`3 d` lattice spacings, regardless of the number of rows in use. -/
theorem switch (h : Bool) (hW : square 0 (3 * L) ⊆ W) (hp : Cells L x y) (hq : Cells L x' y)
    (hd : 0 < d) (hgap : ∀ i, x' i = x i ∨ x' i = x i + d ∨ x i = x' i + d)
    (hsep : params.minSep = 1) (hT : params.tMove ≤ T) (hc : 2 * u * (3 * d) ≤ F T) :
    Implements params u F W (lane h x y 0) (lane h x' y 0) [] 6 (6 * T) := by
  exact switch_together h hW hp hq hd hgap hsep hT hc (fun _ _ => False)
    (fun _ _ h => h.elim) (fun p q D T => Implements params u F W p q [] D T)
    (fun a ha _ => a.implements.mono le_rfl ha.le) (fun a b => a.append b)

end AtomArray.Transport
