/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The probability of many noise points along a short walk, in dimension `d`

The faults of `T` rounds are new errors on faces and measurement errors on edges, with a joint local
stochastic distribution of the rate `p`.

* `placeCount d`: the number of places, relative to a vertex, of the faults that make it a noise
  point.
* `sum_noisy_le`: given `r` points of space-time are all noise points with probability at most
  `(K p^(1/K))^r`, `K = placeCount d`.
* `sum_crowded_le`: the probability of a piece of a walk with many noise points.
-/

open Finset

namespace SweepRule.Dim

variable {d L T : ℕ}

/-- The locations of faults in one round: a cell with one direction stands for the measurement of
this edge, a cell with two directions for the qubit on this face. -/
abbrev Loc (T d L : ℕ) := Fin T × Cell d L

/-- The new errors for the set `Φ` of faults. There are none after `T` rounds. -/
noncomputable def newErrors (Φ : Finset (Loc T d L)) (t : ℕ) (c : Cell d L) : F2 :=
  open Classical in if #c.2 = 2 ∧ ∃ h : t < T, (⟨t, h⟩, c) ∈ Φ then 1 else 0

/-- The measurement errors for the set `Φ` of faults. -/
noncomputable def measurementErrors (Φ : Finset (Loc T d L)) (t : ℕ) (c : Cell d L) : F2 :=
  open Classical in if #c.2 = 1 ∧ ∃ h : t < T, (⟨t, h⟩, c) ∈ Φ then 1 else 0

theorem isChain_newErrors (Φ : Finset (Loc T d L)) (t : ℕ) : IsChain 2 (newErrors Φ t) :=
  fun c hc => by
    by_contra h
    exact hc (ite_eq_right fun h' => h h'.1)

/-- A place relative to a vertex: two displacements and the directions of the cell. -/
abbrev Place (d : ℕ) := Finset (Fin d) × Finset (Fin d) × Finset (Fin d)

/-- The relative places of the faults that make a vertex a noise point. -/
def places (d : ℕ) : Finset (Place d) :=
  univ.filter fun q => #q.1 ≤ 2 ∧ q.2.1 ⊆ q.2.2 ∧ (#q.2.2 = 1 ∨ #q.2.2 = 2)

/-- The number of relative places. -/
def placeCount (d : ℕ) : ℕ := #(places d)

/-- For the three- and the four-dimensional lattice. -/
theorem placeCount_eq : placeCount 3 = 126 ∧ placeCount 4 = 352 := by
  constructor <;> decide +kernel

/-- The location at a relative place. -/
def locAt (z : Fin T × Vertex d L) (q : Place d) : Loc T d L :=
  (z.1, z.2 - shift q.1 - shift q.2.1, q.2.2)

/-- A noise point has a fault at one of the places. -/
theorem exists_place {Φ : Finset (Loc T d L)} {n : ℕ} {w : Vertex d L}
    (h : w ∈ noiseSet (newErrors Φ) (measurementErrors Φ) n) :
    ∃ t : Fin T, n = t + 1 ∧ ∃ q ∈ places d, locAt (t, w) q ∈ Φ := by
  cases n with
  | zero => exact absurd h (Set.notMem_empty _)
  | succ t =>
    obtain ⟨I, hI, h⟩ := h
    have key : ∀ c : Cell d L, measurementErrors Φ t c ≠ 0 ∨ newErrors Φ t c ≠ 0 →
        (#c.2 = 1 ∨ #c.2 = 2) ∧ ∃ h : t < T, (⟨t, h⟩, c) ∈ Φ := by
      rintro c (hc | hc)
      · unfold measurementErrors at hc
        split_ifs at hc with h'
        exacts [⟨.inl h'.1, h'.2⟩, absurd rfl hc]
      · unfold newErrors at hc
        split_ifs at hc with h'
        exacts [⟨.inr h'.1, h'.2⟩, absurd rfl hc]
    rcases h with ⟨i, h | h⟩ | ⟨S, J, hS, hJ, h⟩
    · obtain ⟨h1, ht, h2⟩ := key _ (.inl h)
      exact ⟨⟨t, ht⟩, rfl, (I, ∅, {i}), mem_filter.2 ⟨mem_univ _, hI, empty_subset _, h1⟩, by
        simpa only [locAt, shift_empty, sub_zero] using h2⟩
    · obtain ⟨h1, ht, h2⟩ := key _ (.inl h)
      exact ⟨⟨t, ht⟩, rfl, (I, {i}, {i}), mem_filter.2 ⟨mem_univ _, hI, subset_rfl, h1⟩, by
        simpa only [locAt, shift_singleton] using h2⟩
    · obtain ⟨h1, ht, h2⟩ := key _ (.inr h)
      exact ⟨⟨t, ht⟩, rfl, (I, J, S), mem_filter.2 ⟨mem_univ _, hI, hJ, h1⟩, h2⟩

variable [NeZero L] {P : Finset (Loc T d L) → ℝ} {p : ℝ}

open Classical in
/-- **The probability that given points are noise points.** -/
theorem sum_noisy_le (hd : 0 < placeCount d) (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hp1 : p ≤ 1) (R : Finset (Fin T × Vertex d L)) :
    ∑ Φ with ∀ z ∈ R, ∃ q ∈ places d, locAt z q ∈ Φ, P Φ ≤
      (placeCount d * p ^ (1 / placeCount d : ℝ)) ^ #R := by
  let S : ((z : Fin T × Vertex d L) → z ∈ R → Place d) → Finset (Loc T d L) := fun g =>
    R.attach.image fun z : {z // z ∈ R} => locAt z.val (g z.val z.property)
  have h1 := hP.sum_le_sum_of_exists_subset
    (fun Φ => ∀ z ∈ R, ∃ q ∈ places d, locAt z q ∈ Φ) ((R.pi fun _ => places d).image S)
    fun Φ hΦ => by
      choose g hg hg' using hΦ
      refine ⟨S g, mem_image_of_mem _ (mem_pi.2 hg), fun l hl => ?_⟩
      obtain ⟨z, -, rfl⟩ := mem_image.1 hl
      exact hg' _ _
  refine h1.trans ?_
  have hd' : (0 : ℝ) < placeCount d := by exact_mod_cast hd
  have h2 : ∀ A ∈ (R.pi fun _ => places d).image S, ∏ l ∈ A, p ≤
      (p ^ (1 / placeCount d : ℝ)) ^ #R := by
    intro A hA
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hA
    have hg := mem_pi.1 hg
    let g' : Fin T × Vertex d L → Place d := fun z => if h : z ∈ R then g z h else (∅, ∅, ∅)
    have hg' : ∀ z (h : z ∈ R), g' z = g z h := fun z h => dite_eq_left h
    have hS : S g = R.image fun z => locAt z (g' z) := by
      ext l
      simp only [S, mem_image, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, by rw [hg' z hz]; exact h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, by rw [← hg' z hz]; exact h⟩⟩
    have hc : #R ≤ placeCount d * #(S g) := by
      rw [hS]
      refine card_le_mul_card_image _ _ fun l _ => card_le_card_of_injOn g' (fun z hz => ?_)
        fun z hz z' hz' h => ?_
      · have hz := (mem_filter.1 hz).1
        rw [hg' z hz]
        exact hg z hz
      · have h3 := (mem_filter.1 hz).2.trans (mem_filter.1 hz').2.symm
        simp only [locAt, h, Prod.mk.injEq, sub_left_inj] at h3
        exact Prod.ext h3.1 h3.2.1
    rw [prod_const, ← Real.rpow_natCast p, ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp.le]
    refine Real.rpow_le_rpow_of_exponent_ge hp hp1 ?_
    have : (#R : ℝ) ≤ placeCount d * #(S g) := by exact_mod_cast hc
    rw [one_div_mul_eq_div, div_le_iff₀ hd']
    linarith
  have h3 : (#((R.pi fun _ => places d).image S) : ℝ) ≤ placeCount d ^ #R := by
    have : #((R.pi fun _ => places d).image S) ≤ placeCount d ^ #R :=
      card_image_le.trans (le_of_eq (by rw [card_pi, prod_const, placeCount]))
    exact_mod_cast this
  calc _ ≤ #((R.pi fun _ => places d).image S) • (p ^ (1 / placeCount d : ℝ)) ^ #R :=
        sum_le_card_nsmul _ _ _ h2
    _ ≤ _ := by
        rw [nsmul_eq_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)

open Classical in
/-- **The probability of a piece of a walk with many noise points**, for random sets `S ω` such that
`r` given points are all in them with probability at most `q^r`. -/
theorem sum_crowded_le_of {Ω : Type*} [Fintype Ω] {W : Ω → ℝ} (hW : ∀ ω, 0 ≤ W ω)
    {S : Ω → ℕ → Set (Vertex d L)} (hS : ∀ ω n w, w ∈ S ω n → ∃ t : Fin T, n = t + 1) {q : ℝ}
    (hq0 : 0 < q) (hq : q ≤ 1) (h : ∀ R : Finset (Fin T × Vertex d L),
      ∑ ω with ∀ z ∈ R, z.2 ∈ S ω (z.1 + 1), W ω ≤ q ^ #R) {α : ℕ} (hα : 0 < α) (m : ℕ) :
    ∑ ω with Crowded (S ω) α m, W ω ≤
      T * L ^ d * (6 * 5 ^ d * q ^ (1 / (2 * α) : ℝ)) ^ m := by
  have hα' : (0 : ℝ) < α := by exact_mod_cast hα
  let X := (Fin T × Vertex d L) × (Fin m → Stp d) × Finset (Fin m)
  let R : X → Finset (Fin T × Vertex d L) := fun x =>
    univ.filter fun y => ∃ j ∈ x.2.2, pos ((x.1.1 : ℕ) + 1, x.1.2) x.2.1 j = ((y.1 : ℕ) + 1, y.2)
  let A : X → Finset Ω := fun x => univ.filter fun ω => ∀ z ∈ R x, z.2 ∈ S ω (z.1 + 1)
  let Y : Finset X := univ.filter fun x => m ≤ 2 * α * #(R x)
  have hsub : (univ.filter fun ω => Crowded (S ω) α m) ⊆ Y.biUnion A := by
    intro ω hω
    obtain ⟨z, δ, J, hz, hJ, hinj, hn⟩ := (mem_filter.1 hω).2
    obtain ⟨t, ht⟩ := hS ω _ _ hz
    have hz' : z = ((t : ℕ) + 1, z.2) := Prod.ext ht rfl
    have : Nonempty (Fin T) := ⟨t⟩
    choose! g hg using fun j (hj : j ∈ J) => hS ω _ _ (hn j hj)
    refine mem_biUnion.2 ⟨((t, z.2), δ, J), mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_filter.2 ⟨mem_univ _, fun y hy => ?_⟩⟩
    · refine hJ.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
        (fun j => (g j, (pos z δ j).2)) (fun j hj => ?_) fun j hj j' hj' h => ?_))
      · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, j, hj, ?_⟩)
        change pos ((t : ℕ) + 1, z.2) δ j = _
        rw [← hz']
        exact Prod.ext (hg j hj) rfl
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine hinj hj hj' (Prod.ext ?_ h2)
        change (pos z δ j).1 = (pos z δ j').1
        rw [hg j hj, hg j' hj', show g j = g j' from h1]
    · obtain ⟨j, hj, h⟩ := (mem_filter.1 hy).2
      change pos ((t : ℕ) + 1, z.2) δ j = _ at h
      rw [← hz'] at h
      have h1 := hn j hj
      rwa [h] at h1
  calc _ ≤ ∑ ω ∈ Y.biUnion A, W ω :=
        sum_le_sum_of_subset_of_nonneg hsub fun ω _ _ => hW ω
    _ ≤ ∑ x ∈ Y, ∑ ω ∈ A x, W ω := sum_biUnion_le_sum_of_nonneg Y _ _ hW
    _ ≤ ∑ _x ∈ Y, (q ^ (1 / (2 * α) : ℝ)) ^ m := by
        refine sum_le_sum fun x hx => (h (R x)).trans ?_
        have h1 : (m : ℝ) ≤ 2 * α * #(R x) := by exact_mod_cast (mem_filter.1 hx).2
        rw [← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq0.le]
        refine Real.rpow_le_rpow_of_exponent_ge hq0 hq ?_
        rw [one_div_mul_eq_div, div_le_iff₀ (by positivity)]
        linarith
    _ ≤ Fintype.card X * (q ^ (1 / (2 * α) : ℝ)) ^ m := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ Y) (by positivity)
    _ = _ := by
        have : Fintype.card X = T * L ^ d * ((3 * 5 ^ d) ^ m * 2 ^ m) := by
          simp only [X, Vertex, Stp, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
            ZMod.card, prod_const, card_univ, Fintype.card_finset]
        rw [this, ← mul_pow, mul_pow (6 * 5 ^ d : ℝ)]
        push_cast
        rw [show (3 * 5 ^ d * 2 : ℝ) = 6 * 5 ^ d by ring]
        ring

open Classical in
/-- The probability of a piece of a walk with many noise points, for local stochastic faults. -/
theorem sum_crowded_le (hd : 0 < placeCount d) (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hq : placeCount d * p ^ (1 / placeCount d : ℝ) ≤ 1) {α : ℕ} (hα : 0 < α) (m : ℕ) :
    ∑ Φ with Crowded (noiseSet (newErrors Φ) (measurementErrors Φ)) α m, P Φ ≤
      T * L ^ d * (6 * 5 ^ d * (placeCount d * p ^ (1 / placeCount d : ℝ)) ^
        (1 / (2 * α) : ℝ)) ^ m := by
  have hd' : (1 : ℝ) ≤ placeCount d := by exact_mod_cast hd
  have hp1 : p ≤ 1 := by
    by_contra! h
    have h1 := Real.one_lt_rpow h (show (0 : ℝ) < 1 / placeCount d by positivity)
    have h2 := mul_le_mul_of_nonneg_right hd' (show 0 ≤ p ^ (1 / placeCount d : ℝ) by positivity)
    linarith
  refine sum_crowded_le_of hP.nonneg (fun Φ n w h => ?_) (by positivity) hq (fun R => ?_) hα m
  · obtain ⟨t, ht, -⟩ := exists_place h
    exact ⟨t, ht⟩
  · refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => hP.nonneg Φ).trans
      (sum_noisy_le hd hP hp hp1 R)
    refine mem_filter.2 ⟨mem_univ _, fun z hz => ?_⟩
    obtain ⟨t, ht, q, hq, h⟩ := exists_place ((mem_filter.1 hΦ).2 z hz)
    obtain rfl : z.1 = t := Fin.ext (Nat.succ_injective ht)
    exact ⟨q, hq, h⟩

end SweepRule.Dim
