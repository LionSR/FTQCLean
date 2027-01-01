/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.BalancedPlane
import FTQCLean.FT.LocalDecoder.SweepRule.Probability

/-!
# Balanced sweep directions have no threshold for local stochastic noise

The sweep rule on the periodic cubic lattice, with directions that change in time. If opposite
directions are used for equal times, up to a bounded difference, then large loops of the syndrome do
not shrink, and an adversary with local stochastic noise of any rate destroys the memory quickly.

* `no_threshold`: any sequence of directions for which the displacements `disp` and `disp'` are at
  most `m`. After `T` rounds the errors are a complete plane with a probability of at least
  `1 - L² (1 - p^(16 m + 8))^T`, for a suitable local stochastic noise of rate `p`.
* `no_threshold_periodic`: **the eight directions in any fixed order, each for `τ` rounds**. The
  life time is at most `p^(-(32 τ + 8)) (2 log L + log (1/ε))`, logarithmic in `L` for constant `τ`.
* `no_threshold_sublog`: so for periods `τ = o(log L)` the life time is less than every power of
  `L`, at every rate `p`. **A period of order `log L` is necessary.**

## The proof

The noise uses independent candidates of rate `p`, but only complete tiles of them in one plane.
A tile is the *boundary* of an octagon, one or two faces thick, so it has only `16 m + 8` faces.
By `Covers.step` a complete tile stays forever. So after a time of order `log L` the tiles
cover the plane.

## Sources and comparison

* A. Kubica and J. Preskill, arXiv:1809.10145, define the rule. M. Vasmer, D. E. Browne and
  A. Kubica, arXiv:2004.07247, use the eight directions `(±1, ±1, ±1)` in turn and find a threshold
  numerically, for *independent* noise. **This is not in contradiction with the theorem here**: the
  noise here is chosen by an adversary, who withholds errors. Nothing is proved for independent
  noise.
* `SweepRule.sweep_threshold` is a threshold theorem for one *fixed* direction and all local
  stochastic noise. So the change of directions matters.
* `SweepRule.slow_threshold`: if every direction is used for at least `τ` rounds, with `τ` of order
  `log (L T)`, there is a threshold, for a life time `T` that is a power of `L`. Here the life time
  is at most `p^(-(32 τ + 8)) (2 log L + log (1/ε))`. So the order `log L` of the period is optimal
  for the eight directions in turn; the constants in front of `log L` are far apart.
* The lattice is periodic. Lattices with boundaries are not treated here.
-/

open Finset

namespace SweepRule.Balanced

/-! ### Independent noise and disjoint sets -/

section Law

variable {Loc ι : Type*} [Fintype Loc] [DecidableEq Loc]

/-- For independent noise the probability that none of some disjoint sets is completely faulty. -/
theorem sum_faultWeight_forall_not (p : ℝ) (I : Finset ι) (A : ι → Finset Loc)
    (hA : (I : Set ι).PairwiseDisjoint A) [DecidablePred fun Φ : Finset Loc => ∀ i ∈ I, ¬ A i ⊆ Φ] :
    ∑ Φ with ∀ i ∈ I, ¬ A i ⊆ Φ, faultWeight (fun _ => p) Φ = ∏ i ∈ I, (1 - p ^ #(A i)) := by
  classical
  have h1 : ∀ Φ : Finset Loc, (if ∀ i ∈ I, ¬ A i ⊆ Φ then faultWeight (fun _ => p) Φ else 0) =
      ∑ J ∈ I.powerset, (-1) ^ #J *
        if J.biUnion A ⊆ Φ then faultWeight (fun _ => p) Φ else 0 := by
    intro Φ
    have h2 : (if ∀ i ∈ I, ¬ A i ⊆ Φ then (1 : ℝ) else 0) =
        ∏ i ∈ I, (1 - if A i ⊆ Φ then 1 else 0) := by
      split_ifs with h
      · exact (prod_eq_one fun i hi => by simp [h i hi]).symm
      · push Not at h
        obtain ⟨i, hi, h⟩ := h
        exact (prod_eq_zero hi (by simp [h])).symm
    have h3 : ∀ J : Finset ι, (∏ i ∈ J, if A i ⊆ Φ then (1 : ℝ) else 0) =
        if J.biUnion A ⊆ Φ then 1 else 0 := by
      intro J
      simp only [prod_ite_zero, prod_const_one, biUnion_subset]
    rw [← one_mul (faultWeight _ Φ), ← ite_zero_mul, h2, prod_sub, sum_mul]
    refine sum_congr rfl fun J _ => ?_
    rw [h3, prod_const_one, mul_one, mul_assoc, ite_zero_mul]
  rw [sum_filter, sum_congr rfl fun Φ _ => h1 Φ, sum_comm]
  simp only [← mul_sum, ← sum_filter, sum_faultWeight_superset]
  rw [prod_sub]
  refine sum_congr rfl fun J hJ => ?_
  rw [prod_const_one, mul_one, prod_biUnion (hA.subset (coe_subset.2 (mem_powerset.1 hJ)))]
  simp only [prod_const]

open Classical in
theorem sum_fiberwise_filter (w : Finset Loc → ℝ) (g : Finset Loc → Finset Loc)
    (E : Finset Loc → Prop) :
    ∑ Ψ with E Ψ, ∑ Φ with g Φ = Ψ, w Φ = ∑ Φ with E (g Φ), w Φ := by
  simp only [sum_filter]
  rw [← sum_filter, sum_comm]
  refine sum_congr rfl fun Φ _ => ?_
  rw [sum_ite_eq]
  simp only [mem_filter, mem_univ, true_and]

/-- An adversary who uses only a part of the faults keeps the noise local stochastic. -/
theorem isLocalStochastic_of_subset {w : Finset Loc → ℝ}
    {p : Loc → ℝ} (h : IsLocalStochastic w p) {g : Finset Loc → Finset Loc} (hg : ∀ Φ, g Φ ⊆ Φ) :
    IsLocalStochastic (fun Ψ => ∑ Φ with g Φ = Ψ, w Φ) p where
  nonneg Ψ := sum_nonneg fun Φ _ => h.nonneg Φ
  sum_eq_one := (sum_fiberwise _ _ _).trans h.sum_eq_one
  sum_superset_le S := by
    refine le_trans (le_of_eq ?_) ((sum_le_sum_of_subset_of_nonneg (monotone_filter_right _
      fun Φ _ (h : S ⊆ g Φ) => h.trans (hg Φ)) fun Φ _ _ => h.nonneg Φ).trans
        (h.sum_superset_le S))
    convert sum_fiberwise_filter w g (S ⊆ ·)

end Law

/-! ### The tiles and the adversary -/

variable {T L : ℕ}

/-- The displacement of the first pair of diagonal sides before the round `t`. -/
def disp (ω : ℕ → Fin 3 → Bool) (t : ℕ) : ℤ := ∑ s ∈ range t, inc (ω s)

/-- The displacement of the second pair of diagonal sides before the round `t`. -/
def disp' (ω : ℕ → Fin 3 → Bool) (t : ℕ) : ℤ := ∑ s ∈ range t, inc' (ω s)

open Classical in
/-- The faces of the octagon at the place `u`. -/
noncomputable def tile (m d d' : ℤ) (u : Site L) : Finset (Site L) :=
  ((Icc 0 (4 * m + 1) ×ˢ Icc 0 (4 * m + 1)).filter fun q => Oct m d d' q.1 q.2).image
    fun q => (u.1 + (q.1 : ZMod L), u.2 + (q.2 : ZMod L))

theorem mem_tile {m d d' x y : ℤ} (h : Oct m d d' x y) (u : Site L) :
    (u.1 + (x : ZMod L), u.2 + (y : ZMod L)) ∈ tile m d d' u := by
  classical
  exact mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨mem_Icc.2 ⟨h.1.1, h.1.2.1⟩,
    mem_Icc.2 ⟨h.1.2.2.1, h.1.2.2.2⟩⟩, h⟩, rfl⟩

/-- A vertical segment of the plane. -/
def col (a b c : ℤ) : Finset (ℤ × ℤ) := (Icc a b).image fun z => (c, z)

/-- The graph of a function over a segment. -/
def row (a b : ℤ) (g : ℤ → ℤ) : Finset (ℤ × ℤ) := (Icc a b).image fun z => (z, g z)

theorem mem_col {a b c x y : ℤ} : (x, y) ∈ col a b c ↔ x = c ∧ a ≤ y ∧ y ≤ b := by
  simp only [col, mem_image, mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨z, h, h1, h2⟩ => h2 ▸ ⟨h1.symm, h⟩, fun ⟨h1, h⟩ => ⟨y, h, h1.symm, rfl⟩⟩

theorem mem_row {a b x y : ℤ} {g : ℤ → ℤ} :
    (x, y) ∈ row a b g ↔ y = g x ∧ a ≤ x ∧ x ≤ b := by
  simp only [row, mem_image, mem_Icc, Prod.mk.injEq]
  exact ⟨fun ⟨z, h, h1, h2⟩ => h1 ▸ ⟨h2.symm, h⟩, fun ⟨h1, h⟩ => ⟨x, h, rfl, h1.symm⟩⟩

theorem card_col_le (a b c : ℤ) : #(col a b c) ≤ (b + 1 - a).toNat :=
  card_image_le.trans (Int.card_Icc a b).le

theorem card_row_le (a b : ℤ) (g : ℤ → ℤ) : #(row a b g) ≤ (b + 1 - a).toNat :=
  card_image_le.trans (Int.card_Icc a b).le

open Classical in
/-- The faces of a tile lie on twelve segments. -/
theorem tile_subset (m d d' : ℤ) : ((Icc (0 : ℤ) (4 * m + 1) ×ˢ Icc (0 : ℤ) (4 * m + 1)).filter
      fun q => Oct m d d' q.1 q.2) ⊆
      col (m + d) (3 * m + 1 - d') 0 ∪ (
      col (m - d') (3 * m + 1 + d) (4 * m + 1) ∪ (
      (row (m + d) (3 * m + 1 + d') fun _ => 0) ∪ (
      (row (m + d') (3 * m + 1 + d) fun _ => 4 * m + 1) ∪ (
      (row 1 (m + d - 1) fun x => m + d - x) ∪ (
      (row 1 (m + d) fun x => m + d + 1 - x) ∪ (
      (row (3 * m + 2 + d) (4 * m) fun x => 7 * m + 2 + d - x) ∪ (
      (row (3 * m + 1 + d) (4 * m) fun x => 7 * m + 1 + d - x) ∪ (
      (row 1 (m + d' - 1) fun x => x - d' + 3 * m + 1) ∪ (
      (row 1 (m + d') fun x => x - d' + 3 * m) ∪ (
      (row (3 * m + 2 + d') (4 * m) fun x => x - 3 * m - 1 - d') ∪ (
      (row (3 * m + 1 + d') (4 * m) fun x => x - 3 * m - d')))))))))))) := by
  rintro ⟨x, y⟩ hq
  have h := (mem_filter.1 hq).2
  simp only [mem_union, mem_col, mem_row]
  obtain ⟨⟨a1, a2, a3, a4⟩, ⟨b1, b2⟩, ⟨c1, c2⟩, h⟩ := h
  by_cases h1 : x = 0
  · exact .inl (by omega)
  refine .inr ?_
  by_cases h2 : x = 4 * m + 1
  · exact .inl (by omega)
  refine .inr ?_
  by_cases h3 : y = 0
  · exact .inl (by omega)
  refine .inr ?_
  by_cases h4 : y = 4 * m + 1
  · exact .inl (by omega)
  refine .inr ?_
  replace h := ((h.resolve_left h1).resolve_left h2 |>.resolve_left h3).resolve_left h4
  rcases h with h | h | h | h
  · by_cases h5 : x + y = m + d
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
  · refine .inr (.inr ?_)
    by_cases h5 : x + y = 7 * m + 2 + d
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
  · refine .inr (.inr (.inr (.inr ?_)))
    by_cases h5 : x - y = d' - 3 * m - 1
    · exact .inl (by omega)
    · exact .inr (.inl (by omega))
  · refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
    by_cases h5 : x - y = 3 * m + 1 + d'
    · exact .inl (by omega)
    · exact .inr (by omega)

theorem card_union_le_add {A B : Finset (ℤ × ℤ)} {a b : ℕ} (h : #A ≤ a) (h' : #B ≤ b) :
    #(A ∪ B) ≤ a + b := (card_union_le _ _).trans (add_le_add h h')

/-- **A tile has at most `16 m + 8` faces.** -/
theorem card_tile_le {m : ℕ} {d d' : ℤ} (hd : |d| ≤ m) (hd' : |d'| ≤ m) (u : Site L) :
    #(tile m d d' u) ≤ 16 * m + 8 := by
  classical
  rw [abs_le] at hd hd'
  refine card_image_le.trans ((card_le_card (tile_subset m d d')).trans (le_trans (
    card_union_le_add (card_col_le _ _ _) (
    card_union_le_add (card_col_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_union_le_add (card_row_le _ _ _) (
    card_row_le _ _ _)))))))))))) ?_))
  have h1 : (3 * m + 1 - d' + 1 - (m + d)).toNat +
      (3 * m + 1 + d + 1 - (m - d')).toNat ≤ 4 * m + 4 := by omega
  have h2 : (3 * m + 1 + d' + 1 - (m + d)).toNat +
      (3 * m + 1 + d + 1 - (m + d')).toNat ≤ 4 * m + 4 := by omega
  have h3 : (m + d - 1 + 1 - 1).toNat +
      (m + d + 1 - 1).toNat +
      (4 * m + 1 - (3 * m + 2 + d)).toNat +
      (4 * m + 1 - (3 * m + 1 + d)).toNat ≤ 4 * m := by omega
  have h4 : (m + d' - 1 + 1 - 1).toNat +
      (m + d' + 1 - 1).toNat +
      (4 * m + 1 - (3 * m + 2 + d')).toNat +
      (4 * m + 1 - (3 * m + 1 + d')).toNat ≤ 4 * m := by omega
  linarith

/-- A face of the plane in the round `t` as a location of a fault. -/
def loc (t : Fin T) (f : Site L) : Loc T L := (t, false, (![f.1, f.2, 0], 2))

theorem loc_injective (t : Fin T) : Function.Injective (loc t : Site L → Loc T L) := by
  intro f g h
  have h1 : (![f.1, f.2, 0] : Vertex L) = ![g.1, g.2, 0] :=
    congrArg (fun l : Loc T L => l.2.2.1) h
  exact Prod.ext (congrFun h1 0) (congrFun h1 1)

variable (ω : ℕ → Fin 3 → Bool) (m : ℕ)

/-- The face `f` is in a tile whose faces are all candidates in the round `t`. -/
def Placed (Φ : Finset (Loc T L)) (t : ℕ) (f : Site L) : Prop :=
  ∃ (ht : t < T) (u : Site L), f ∈ tile m (disp ω t) (disp' ω t) u ∧
    ∀ g ∈ tile m (disp ω t) (disp' ω t) u, loc ⟨t, ht⟩ g ∈ Φ

open Classical in
/-- The errors in the plane after the new errors of the round. -/
noncomputable def fill (Φ : Finset (Loc T L)) (t : ℕ) (X : Site L → F2) (f : Site L) : F2 :=
  if Placed ω m Φ t f then 1 else X f

/-- The errors in the plane after `t` rounds. -/
noncomputable def state (Φ : Finset (Loc T L)) : ℕ → Site L → F2
  | 0 => 0
  | t + 1 => step (ω t) (fill ω m Φ t (state Φ t))

variable [NeZero L]

open Classical in
/-- **The noise of the adversary**: of the candidates `Φ` it uses the faces of complete tiles that
have no error yet. -/
noncomputable def used (Φ : Finset (Loc T L)) : Finset (Loc T L) :=
  univ.filter fun l => ∃ f, l = loc l.1 f ∧ Placed ω m Φ l.1 f ∧ state ω m Φ l.1 f = 0

theorem mem_used {Φ : Finset (Loc T L)} {l : Loc T L} : l ∈ used ω m Φ ↔
    ∃ f, l = loc l.1 f ∧ Placed ω m Φ l.1 f ∧ state ω m Φ l.1 f = 0 := by
  classical
  exact mem_filter.trans (and_iff_right (mem_univ _))

theorem used_subset (Φ : Finset (Loc T L)) : used ω m Φ ⊆ Φ := by
  intro l hl
  obtain ⟨f, h, ⟨_, u, hf, hu⟩, -⟩ := (mem_used ω m).1 hl
  rw [h]
  exact hu f hf

theorem measurementErrors_used (Φ : Finset (Loc T L)) (t : ℕ) :
    measurementErrors (used ω m Φ) t = 0 := by
  funext c
  refine ite_eq_right ?_
  rintro ⟨ht, h⟩
  obtain ⟨f, h, -⟩ := (mem_used ω m).1 h
  simp [loc] at h

theorem add_newErrors_used (Φ : Finset (Loc T L)) (t : ℕ) :
    plane (state ω m Φ t) + newErrors (used ω m Φ) t = plane (fill ω m Φ t (state ω m Φ t)) := by
  funext ⟨v, k⟩
  have hv : ∀ f : Site L, ((v, k) : Cell L) = (![f.1, f.2, 0], 2) → k = 2 ∧ v 2 = 0 ∧
      f = (v 0, v 1) := by
    rintro f h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    exact ⟨rfl, rfl, rfl⟩
  have key : (∃ h : t < T, ((⟨t, h⟩, false, (v, k)) : Loc T L) ∈ used ω m Φ) ↔
      (k = 2 ∧ v 2 = 0) ∧ Placed ω m Φ t (v 0, v 1) ∧ state ω m Φ t (v 0, v 1) = 0 := by
    constructor
    · rintro ⟨h, hu⟩
      obtain ⟨f, h1, h2, h3⟩ := (mem_used ω m).1 hu
      obtain ⟨rfl, h4, rfl⟩ := hv f (congrArg (fun l : Loc T L => l.2.2) h1)
      exact ⟨⟨rfl, h4⟩, h2, h3⟩
    · rintro ⟨⟨rfl, h4⟩, h2, h3⟩
      refine ⟨h2.1, (mem_used ω m).2 ⟨(v 0, v 1), ?_, h2, h3⟩⟩
      have : v = ![v 0, v 1, 0] := by
        funext i
        fin_cases i
        exacts [rfl, rfl, h4]
      exact congrArg (fun w : Vertex L => ((⟨t, h2.1⟩, false, (w, 2)) : Loc T L)) this
  change plane _ (v, k) + newErrors _ t (v, k) = _
  classical
  have e1 : newErrors (used ω m Φ) t (v, k) = if (k = 2 ∧ v 2 = 0) ∧
      Placed ω m Φ t (v 0, v 1) ∧ state ω m Φ t (v 0, v 1) = 0 then 1 else 0 :=
    ite_congr (propext key) (fun _ => rfl) fun _ => rfl
  rw [e1]
  unfold plane fill
  by_cases h : k = 2 ∧ v 2 = 0
  · by_cases h1 : Placed ω m Φ t (v 0, v 1)
    · rcases F2.eq_zero_or_eq_one (state ω m Φ t (v 0, v 1)) with h2 | h2 <;> simp [h, h1, h2]
    · simp [h, h1]
  · simp [h]

/-- The errors of the sweep rule with the noise of the adversary. -/
theorem errors_used {φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2}
    (hφ : ∀ t, IsSweep (ω t) (φ t)) (Φ : Finset (Loc T L)) (t : ℕ) :
    errors ω φ (newErrors (used ω m Φ)) (measurementErrors (used ω m Φ)) t =
      plane (state ω m Φ t) := by
  induction t with
  | zero =>
    funext c
    simp [errors, plane, state]
  | succ t ih =>
    have h : errors ω φ (newErrors (used ω m Φ)) (measurementErrors (used ω m Φ)) (t + 1) =
        fun c => (plane (state ω m Φ t) + newErrors (used ω m Φ) t) c +
          φ t (syndrome (plane (state ω m Φ t) + newErrors (used ω m Φ) t) + 0)
            (owner (ω t) c) c.2 := by
      rw [← ih, ← measurementErrors_used ω m Φ t]
      rfl
    rw [h, add_newErrors_used, add_zero, sweep_plane (hφ t)]
    rfl

/-! ### The tiles stay -/

variable {ω m}

omit [NeZero L] in
/-- **A tile that is once complete stays.** -/
theorem covers_state (hd : ∀ t, |disp ω t| ≤ m) (hd' : ∀ t, |disp' ω t| ≤ m) {Φ : Finset (Loc T L)}
    {t : ℕ} {u : Site L} (ht : t < T)
    (hu : ∀ g ∈ tile m (disp ω t) (disp' ω t) u, loc ⟨t, ht⟩ g ∈ Φ) {s : ℕ} (hs : t < s) :
    Covers (state ω m Φ s) u m (disp ω s) (disp' ω s) := by
  have key : ∀ s, Covers (fill ω m Φ s (state ω m Φ s)) u m (disp ω s) (disp' ω s) →
      Covers (state ω m Φ (s + 1)) u m (disp ω (s + 1)) (disp' ω (s + 1)) := by
    intro s h
    have e1 : disp ω (s + 1) = disp ω s + inc (ω s) := sum_range_succ _ _
    have e2 : disp' ω (s + 1) = disp' ω s + inc' (ω s) := sum_range_succ _ _
    have := hd (s + 1)
    have := hd' (s + 1)
    rw [e1, e2] at *
    exact h.step (hd s) (hd' s) ‹_› ‹_›
  induction s, hs using Nat.le_induction with
  | base => exact key t fun x y h => ite_eq_left ⟨ht, u, mem_tile h u, hu⟩
  | succ s _ ih =>
    refine key s fun x y h => ?_
    unfold fill
    split_ifs
    exacts [rfl, ih x y h]

/-- The middle of one side is always a face of the tile. -/
theorem oct_side {d d' : ℤ} (hd : |d| ≤ m) (hd' : |d'| ≤ m) : Oct m d d' 0 (2 * m) := by
  rw [abs_le] at *
  unfold Oct
  omega

omit [NeZero L] in
/-- If every tile was complete in some round, the plane is full from then on. -/
theorem state_eq_one (hd : ∀ t, |disp ω t| ≤ m) (hd' : ∀ t, |disp' ω t| ≤ m)
    {Φ : Finset (Loc T L)}
    (h : ∀ u : Site L, ∃ t : Fin T, ∀ g ∈ tile m (disp ω t) (disp' ω t) u, loc t g ∈ Φ) (R : ℕ) :
    state ω m Φ (T + R) = 1 := by
  funext f
  obtain ⟨t, ht⟩ := h (f.1 - ((0 : ℤ) : ZMod L), f.2 - ((2 * m : ℤ) : ZMod L))
  have := covers_state hd hd' t.isLt ht (show (t : ℕ) < T + R by omega) _ _
    (oct_side (hd _) (hd' _))
  rw [sub_add_cancel, sub_add_cancel] at this
  exact this

/-! ### The logical operator -/

omit [NeZero L] in
/-- A full plane has no syndrome. -/
theorem syndrome_plane_one : syndrome (plane (1 : Site L → F2)) = 0 := by
  funext ⟨v, k⟩
  have hk : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  obtain ⟨h0, h1, h2⟩ := syndrome_plane (1 : Site L → F2) v
  rcases hk with rfl | rfl | rfl
  · rw [h0]
    simp only [Pi.one_apply, F2.add_self, ite_self, Pi.zero_apply]
  · rw [h1]
    simp only [Pi.one_apply, F2.add_self, ite_self, Pi.zero_apply]
  · exact h2

/-- **A full plane is not a stabilizer.** -/
theorem plane_one_ne_cubeBoundary (C : Vertex L → F2) :
    plane (1 : Site L → F2) ≠ cubeBoundary C := by
  intro h
  have h1 : ∑ z : ZMod L, plane (1 : Site L → F2) (![0, 0, z], 2) = 1 := by
    simp [plane]
  have h2 : ∑ z : ZMod L, cubeBoundary C (![0, 0, z], 2) = 0 := by
    have h3 : ∀ z : ZMod L, (![0, 0, z] : Vertex L) - e 2 = ![0, 0, z - 1] := by
      intro z
      funext i
      fin_cases i <;> simp [e]
    simp only [cubeBoundary, h3, sum_add_distrib]
    have h4 := (Equiv.subRight (1 : ZMod L)).sum_comp fun z => C ![0, 0, z]
    simp only [Equiv.subRight_apply] at h4
    rw [h4]
    exact F2.add_self _
  rw [h, h2] at h1
  exact zero_ne_one h1

/-! ### The theorem -/

open Classical in
/-- **No threshold.** -/
theorem no_threshold (hd : ∀ t, |disp ω t| ≤ m) (hd' : ∀ t, |disp' ω t| ≤ m) {p : ℝ}
    (hp : 0 ≤ p) (hp1 : p ≤ 1) (T : ℕ) :
    ∃ P : Finset (Loc T L) → ℝ, IsLocalStochastic P (fun _ => p) ∧
      (∀ Φ, P Φ ≠ 0 → ∀ t, measurementErrors Φ t = 0) ∧
      ∀ φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2, (∀ t, IsSweep (ω t) (φ t)) →
        1 - L ^ 2 * (1 - p ^ (16 * m + 8)) ^ T ≤
          ∑ Φ with ∀ R, errors ω φ (newErrors Φ) (measurementErrors Φ) (T + R) = plane 1, P Φ := by
  have hw := isLocalStochastic_faultWeight (Loc := Loc T L) (p := fun _ => p)
    (fun _ => hp) (fun _ => hp1)
  refine ⟨_, isLocalStochastic_of_subset hw (used_subset ω m), ?_, ?_⟩
  · intro Ψ hΨ t
    obtain ⟨Φ, hΦ, -⟩ := exists_ne_zero_of_sum_ne_zero hΨ
    rw [← (mem_filter.1 hΦ).2]
    exact measurementErrors_used ω m Φ t
  · intro φ hφ
    let A : Site L → Fin T → Finset (Loc T L) := fun u t =>
      (tile m (disp ω t) (disp' ω t) u).image (loc t)
    have h1 : ∀ u, ∑ Φ with ∀ t ∈ (univ : Finset (Fin T)), ¬ A u t ⊆ Φ,
        faultWeight (fun _ => p) Φ ≤ (1 - p ^ (16 * m + 8)) ^ T := by
      intro u
      rw [sum_faultWeight_forall_not]
      · calc _ ≤ ∏ _t : Fin T, (1 - p ^ (16 * m + 8)) := by
              refine prod_le_prod₀ (fun t _ => sub_nonneg.2 (pow_le_one₀ hp hp1)) fun t _ => ?_
              refine sub_le_sub_left (pow_le_pow_of_le_one hp hp1 ?_) _
              rw [card_image_of_injective _ (loc_injective t)]
              exact card_tile_le (hd _) (hd' _) u
          _ = _ := by rw [prod_const, card_univ, Fintype.card_fin]
      · intro t _ t' _ h
        refine disjoint_left.2 fun l hl hl' => h ?_
        obtain ⟨f, -, rfl⟩ := mem_image.1 hl
        obtain ⟨g, -, h⟩ := mem_image.1 hl'
        exact (congrArg Prod.fst h).symm
    have h2 : ∑ Φ with ∃ u, ∀ t ∈ (univ : Finset (Fin T)), ¬ A u t ⊆ Φ,
        faultWeight (fun _ => p) Φ ≤ L ^ 2 * (1 - p ^ (16 * m + 8)) ^ T := by
      calc _ ≤ ∑ Φ ∈ univ.biUnion fun u => univ.filter fun Φ =>
              ∀ t ∈ (univ : Finset (Fin T)), ¬ A u t ⊆ Φ, faultWeight (fun _ => p) Φ := by
            refine sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hw.nonneg Φ
            obtain ⟨u, hu⟩ := (mem_filter.1 hΦ).2
            exact mem_biUnion.2 ⟨u, mem_univ _, mem_filter.2 ⟨mem_univ _, hu⟩⟩
        _ ≤ ∑ u, _ := sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
        _ ≤ ∑ _u : Site L, (1 - p ^ (16 * m + 8)) ^ T := sum_le_sum fun u _ => h1 u
        _ = _ := by
          rw [sum_const, card_univ, Fintype.card_prod, ZMod.card, nsmul_eq_mul, Nat.cast_mul, ← sq]
    have h3 := hw.sum_eq_one
    rw [← sum_filter_add_sum_filter_not univ
      fun Φ => ∃ u, ∀ t ∈ (univ : Finset (Fin T)), ¬ A u t ⊆ Φ] at h3
    refine (sub_le_iff_le_add'.2 (h3.ge.trans (add_le_add_left h2 _))).trans ?_
    rw [sum_fiberwise_filter]
    refine sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun Φ _ h R => ?_)
      fun Φ _ _ => hw.nonneg Φ
    rw [errors_used ω m hφ, state_eq_one hd hd']
    intro u
    push Not at h
    obtain ⟨t, -, ht⟩ := h u
    exact ⟨t, fun g hg => ht (mem_image_of_mem _ hg)⟩

/-! ### Eight directions in turn -/

/-- The eight directions in the order `σ`, each for `τ` rounds, periodically. -/
def periodic (σ : Fin 8 ≃ (Fin 3 → Bool)) (τ t : ℕ) : Fin 3 → Bool :=
  σ ⟨t / τ % 8, Nat.mod_lt _ (by norm_num)⟩

/-- A sum over whole cycles vanishes, and the rest of a cycle has at most `2 τ` steps of each
sign. -/
theorem abs_sum_periodic_le (σ : Fin 8 ≃ (Fin 3 → Bool)) {τ : ℕ} (hτ : 0 < τ)
    (f : (Fin 3 → Bool) → ℤ) (h0 : ∑ w, f w = 0) (h1 : ∑ w, |f w| = 4) (t : ℕ) :
    |∑ s ∈ range t, f (periodic σ τ s)| ≤ 2 * τ := by
  have hn : ∀ (g : (Fin 3 → Bool) → ℤ) (n : ℕ), ∑ s ∈ range (n * τ), g (periodic σ τ s) =
      τ * ∑ i ∈ range n, g (σ ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩) := by
    intro g n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ _ n, mul_add]
      congr 1
      rw [sum_congr rfl fun x hx => show g (periodic σ τ (n * τ + x)) =
          g (σ ⟨n % 8, Nat.mod_lt _ (by norm_num)⟩) by
        unfold periodic
        simp only [show (n * τ + x) / τ = n by
          rw [mul_comm, Nat.mul_add_div hτ, Nat.div_eq_of_lt (mem_range.1 hx), add_zero]],
        sum_const, card_range, nsmul_eq_mul]
  have hc : ∀ g : (Fin 3 → Bool) → ℤ,
      ∑ s ∈ range (8 * τ), g (periodic σ τ s) = τ * ∑ w, g w := by
    intro g
    rw [hn, ← σ.sum_comp g, ← Fin.sum_univ_eq_sum_range
      fun i => g (σ ⟨i % 8, Nat.mod_lt _ (by norm_num)⟩)]
    refine congrArg _ (sum_congr rfl fun i _ => ?_)
    exact congrArg (fun j => g (σ j)) (Fin.ext (Nat.mod_eq_of_lt i.isLt))
  have hper : ∀ s, periodic σ τ (8 * τ + s) = periodic σ τ s := by
    intro s
    refine congrArg σ (Fin.ext ?_)
    change (8 * τ + s) / τ % 8 = s / τ % 8
    rw [mul_comm, Nat.mul_add_div hτ, Nat.add_mod_left]
  induction t using Nat.strong_induction_on with
  | _ t ih =>
    rcases le_or_gt (8 * τ) t with h | h
    · obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le h
      rw [sum_range_add, hc, h0, mul_zero, zero_add, sum_congr rfl fun s _ => by rw [hper s]]
      exact ih r (by omega)
    · have key : ∀ g : (Fin 3 → Bool) → ℤ, (∀ w, 0 ≤ g w) →
          ∑ s ∈ range t, g (periodic σ τ s) ≤ τ * ∑ w, g w := fun g hg => by
        rw [← hc]
        exact sum_le_sum_of_subset_of_nonneg (range_subset_range.2 h.le) fun s _ _ => hg _
      have k1 := key (fun w => |f w| + f w) fun w => by linarith [neg_abs_le (f w)]
      have k2 := key (fun w => |f w| - f w) fun w => by linarith [le_abs_self (f w)]
      simp only [sum_add_distrib, sum_sub_distrib, h0, h1] at k1 k2
      have k3 := abs_sum_le_sum_abs (fun s => f (periodic σ τ s)) (range t)
      rcases abs_cases (∑ s ∈ range t, f (periodic σ τ s)) with h | h <;>
        linarith

open Classical in
/-- **A constant period has no threshold.** On the torus the eight sweep directions are used in any
fixed order `σ`, each for `τ` rounds, periodically. For every rate `p > 0` there is a local
stochastic noise of rate `p`, without measurement errors, such that after
`T ≥ p^(-(32 τ + 8)) (2 log L + log (1/ε))` noisy rounds, with a probability of at least `1 - ε`,
the errors are not a stabilizer, and remain so in all later rounds without noise. In fact they are a
logical operator without syndrome (`no_threshold`). The noise does not depend on the rules `φ`, and
these may do anything at vertices with an odd number of marked edges.

Compare `SweepRule.sweep_threshold`: for one fixed direction the same rule has a threshold, with a
failure probability that decreases exponentially with `L`. -/
theorem no_threshold_periodic (σ : Fin 8 ≃ (Fin 3 → Bool)) {τ : ℕ} (hτ : 0 < τ) {p ε : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) {T : ℕ}
    (hT : (2 * Real.log L + Real.log (1 / ε)) / p ^ (32 * τ + 8) ≤ T) :
    ∃ P : Finset (Loc T L) → ℝ, IsLocalStochastic P (fun _ => p) ∧
      (∀ Φ, P Φ ≠ 0 → ∀ t, measurementErrors Φ t = 0) ∧
      ∀ φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2,
        (∀ t, IsSweep (periodic σ τ t) (φ t)) →
          1 - ε ≤ ∑ Φ with ∀ R, ¬ ∃ C, errors (periodic σ τ) φ (newErrors Φ)
            (measurementErrors Φ) (T + R) = cubeBoundary C, P Φ := by
  have hd : ∀ t, |disp (periodic σ τ) t| ≤ ((2 * τ : ℕ) : ℤ) := fun t => by
    push_cast
    exact abs_sum_periodic_le σ hτ inc (by decide) (by decide) t
  have hd' : ∀ t, |disp' (periodic σ τ) t| ≤ ((2 * τ : ℕ) : ℤ) := fun t => by
    push_cast
    exact abs_sum_periodic_le σ hτ inc' (by decide) (by decide) t
  obtain ⟨P, hP, hM, h⟩ := no_threshold (L := L) hd hd' hp.le hp1 T
  refine ⟨P, hP, hM, fun φ hφ => le_trans ?_ ((h φ hφ).trans
    (sum_le_sum_of_subset_of_nonneg (monotone_filter_right _ fun Φ _ h R ⟨C, hC⟩ =>
      plane_one_ne_cubeBoundary C ((h R).symm.trans hC)) fun Φ _ _ => hP.nonneg Φ))⟩
  rw [show 16 * (2 * τ) + 8 = 32 * τ + 8 by ring]
  set q := p ^ (32 * τ + 8) with hq
  have hq0 : 0 < q := by positivity
  have hq1 : q ≤ 1 := pow_le_one₀ hp.le hp1
  have hL : (0 : ℝ) < L := by exact_mod_cast NeZero.pos L
  refine sub_le_sub_left ?_ _
  rw [div_le_iff₀ hq0] at hT
  calc (L : ℝ) ^ 2 * (1 - q) ^ T ≤ L ^ 2 * Real.exp (-q) ^ T := by
        gcongr
        linarith [Real.add_one_le_exp (-q)]
    _ = Real.exp (2 * Real.log L - T * q) := by
        rw [sub_eq_add_neg, Real.exp_add, ← Real.exp_natCast_mul, two_mul, Real.exp_add,
          Real.exp_log hL, sq, mul_neg]
    _ ≤ Real.exp (-Real.log (1 / ε)) := Real.exp_le_exp.2 (by linarith)
    _ = ε := by rw [one_div, Real.log_inv, neg_neg, Real.exp_log hε]

open Classical in
/-- **A period of order `log L` is necessary.** If `(32 τ + 8) log (1/p) ≤ a log L`, for example for
fixed `p` and `a` and any `τ = o(log L)` with `L` large, the memory is lost after
`T ≥ L^a (2 log L + log (1/ε))` rounds, for some local stochastic noise of rate `p`. By
`SweepRule.slow_threshold_log` a period of order `log L` is sufficient for a life time that is any
given power of `L`. -/
theorem no_threshold_sublog (σ : Fin 8 ≃ (Fin 3 → Bool)) {τ : ℕ} (hτ : 0 < τ) {p ε a : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ha : (32 * τ + 8 : ℕ) * Real.log (1 / p) ≤ a * Real.log L) {T : ℕ}
    (hT : (L : ℝ) ^ a * (2 * Real.log L + Real.log (1 / ε)) ≤ T) :
    ∃ P : Finset (Loc T L) → ℝ, IsLocalStochastic P (fun _ => p) ∧
      (∀ Φ, P Φ ≠ 0 → ∀ t, measurementErrors Φ t = 0) ∧
      ∀ φ : ℕ → (Cell L → F2) → Vertex L → Fin 3 → F2,
        (∀ t, IsSweep (periodic σ τ t) (φ t)) →
          1 - ε ≤ ∑ Φ with ∀ R, ¬ ∃ C, errors (periodic σ τ) φ (newErrors Φ)
            (measurementErrors Φ) (T + R) = cubeBoundary C, P Φ := by
  refine no_threshold_periodic σ hτ hp hp1 hε (le_trans ?_ hT)
  have hL : (1 : ℝ) ≤ L := by exact_mod_cast NeZero.pos L
  have h0 : 0 ≤ 2 * Real.log L + Real.log (1 / ε) :=
    add_nonneg (mul_nonneg zero_le_two (Real.log_nonneg hL))
      (Real.log_nonneg ((one_le_div hε).2 hε1))
  rw [div_eq_mul_inv, mul_comm]
  refine mul_le_mul_of_nonneg_right ?_ h0
  rw [← inv_pow, ← one_div, ← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity),
    Real.rpow_def_of_pos (by linarith)]
  exact Real.exp_le_exp.2 (by linarith)

end SweepRule.Balanced
