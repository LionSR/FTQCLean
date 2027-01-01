/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.LocalStochastic
import FTQCLean.FT.LocalDecoder.SweepRule.Window
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The probability of many noise points along a short walk

The faults of `T` rounds are new errors on faces and measurement errors on edges, with a local
stochastic distribution of the rate `p`.

* `sum_noisy_le`: given `r` points of space-time are all noise points with probability at most
  `126^r p^(r / 28)`: a noise point has a fault at one of `126` places, and a fault makes at most
  `28` noise points.
* `sum_crowded_le`: **a piece of a walk with `m` steps and at least `m / 100` noise points exists
  with probability at most `T L³ (750 (126 p^(1/28))^(1/100))^m`.**
-/

open Finset

namespace SweepRule

variable {L T : ℕ}

/-- The locations of faults: `false` for a new error on a face, `true` for a measurement error on an
edge. -/
abbrev Loc (T L : ℕ) := Fin T × Bool × Cell L

/-- The new errors for the set `Φ` of faults. There are none after `T` rounds. -/
noncomputable def newErrors (Φ : Finset (Loc T L)) (t : ℕ) (c : Cell L) : F2 :=
  open Classical in if ∃ h : t < T, (⟨t, h⟩, false, c) ∈ Φ then 1 else 0

/-- The measurement errors for the set `Φ` of faults. -/
noncomputable def measurementErrors (Φ : Finset (Loc T L)) (t : ℕ) (c : Cell L) : F2 :=
  open Classical in if ∃ h : t < T, (⟨t, h⟩, true, c) ∈ Φ then 1 else 0

/-- The relative places of a fault near a vertex. -/
abbrev Place := Finset (Fin 3) × (Fin 3 × Bool ⊕ Finset (Fin 3) × Fin 3)

/-- The place can occur. -/
def Place.ok (q : Place) : Bool :=
  decide (#q.1 ≤ 2) && q.2.elim (fun _ => true) fun a => decide (a.2 ∉ a.1)

/-- The place belongs to a location of the kind `b` and the direction `k`. -/
def Place.fits (b : Bool) (k : Fin 3) (q : Place) : Bool :=
  q.2.elim (fun a => decide (b = true ∧ a.1 = k)) fun a => decide (b = false ∧ a.2 = k)

/-- The `126` relative places. -/
def places : Finset Place := univ.filter fun q => q.ok = true

theorem card_places : #places = 126 := by decide +kernel

/-- The location at a relative place. -/
def locAt (ω : Fin 3 → Bool) (z : Fin T × Vertex L) (q : Place) : Loc T L :=
  (z.1, q.2.elim
    (fun a => (true, if a.2 then z.2 - shift ω q.1 else z.2 - shift ω q.1 - e a.1, a.1))
    fun a => (false, faceAt ω (z.2 - shift ω q.1 - shift ω a.1) a.2))

/-- The vertex for a location and a relative place. -/
def vertexOf (ω : Fin 3 → Bool) (l : Loc T L) (q : Place) : Fin T × Vertex L :=
  (l.1, q.2.elim (fun a => (if a.2 then l.2.2.1 else l.2.2.1 + e a.1) + shift ω q.1)
    fun a => owner ω l.2.2 + shift ω a.1 + shift ω q.1)

theorem vertexOf_locAt (ω : Fin 3 → Bool) (z : Fin T × Vertex L) (q : Place) :
    vertexOf ω (locAt ω z q) q = z := by
  obtain ⟨I, ⟨i, b⟩ | ⟨J, k⟩⟩ := q
  · cases b <;> simp [vertexOf, locAt]
  · simp [vertexOf, locAt, owner_faceAt]

/-- A fault makes at most `28` noise points. -/
theorem card_vertices_le [NeZero L] (ω : Fin 3 → Bool) (l : Loc T L)
    (R : Finset (Fin T × Vertex L)) (g : Fin T × Vertex L → Place) (hg : ∀ z ∈ R, g z ∈ places) :
    #{z ∈ R | locAt ω z (g z) = l} ≤ 28 := by
  classical
  obtain ⟨t, b, v, k⟩ := l
  let Q : Finset Place := places.filter fun q => q.fits b k = true
  have hQ : #Q ≤ 28 := by
    have : ∀ (b : Bool) (k : Fin 3), #(places.filter fun q => q.fits b k = true) ≤ 28 := by
      decide +kernel
    exact this b k
  refine le_trans (card_le_card_of_injOn g (fun z hz => ?_) fun z hz z' hz' h => ?_) hQ
  · obtain ⟨h1, h2⟩ := mem_filter.1 hz
    refine mem_coe.2 (mem_filter.2 ⟨hg z h1, ?_⟩)
    generalize g z = q at h2 ⊢
    obtain ⟨I, ⟨i, b'⟩ | ⟨J, k'⟩⟩ := q <;>
      simp only [locAt, Sum.elim_inl, Sum.elim_inr, faceAt, Prod.mk.injEq, Place.fits,
        decide_eq_true_eq] at h2 ⊢
    exacts [⟨h2.2.1.symm, h2.2.2.2⟩, ⟨h2.2.1.symm, h2.2.2.2⟩]
  · rw [← vertexOf_locAt ω z (g z), ← vertexOf_locAt ω z' (g z'), (mem_filter.1 hz).2,
      (mem_filter.1 hz').2, h]

/-- The same, with a direction that depends on the time. -/
theorem card_vertices_le' [NeZero L] (ω : ℕ → Fin 3 → Bool) (l : Loc T L)
    (R : Finset (Fin T × Vertex L)) (g : Fin T × Vertex L → Place) (hg : ∀ z ∈ R, g z ∈ places) :
    #{z ∈ R | locAt (ω z.1) z (g z) = l} ≤ 28 := by
  refine le_trans (card_le_card fun z hz => ?_) (card_vertices_le (ω l.1) l R g hg)
  obtain ⟨h1, h2⟩ := mem_filter.1 hz
  refine mem_filter.2 ⟨h1, ?_⟩
  rw [← h2]
  exact h2.symm ▸ h2

/-- A noise point has a fault at one of the places. -/
theorem exists_place {ω : ℕ → Fin 3 → Bool} {Φ : Finset (Loc T L)} {n : ℕ} {w : Vertex L}
    (h : w ∈ noiseSet ω (newErrors Φ) (measurementErrors Φ) n) :
    ∃ t : Fin T, n = t + 1 ∧ ∃ q ∈ places, locAt (ω t) (t, w) q ∈ Φ := by
  cases n with
  | zero => exact absurd h (Set.notMem_empty _)
  | succ t =>
    obtain ⟨I, hI, h | ⟨J, k, hk, h⟩⟩ := h
    · obtain ⟨i, h | h⟩ := h <;> unfold measurementErrors at h <;> split_ifs at h with h'
      · obtain ⟨ht, h'⟩ := h'
        exact ⟨⟨t, ht⟩, rfl, (I, .inl (i, true)),
          mem_filter.2 ⟨mem_univ _, by simp [Place.ok, hI]⟩, h'⟩
      · exact absurd rfl h
      · obtain ⟨ht, h'⟩ := h'
        exact ⟨⟨t, ht⟩, rfl, (I, .inl (i, false)),
          mem_filter.2 ⟨mem_univ _, by simp [Place.ok, hI]⟩, h'⟩
      · exact absurd rfl h
    · unfold newErrors at h
      split_ifs at h with h'
      · obtain ⟨ht, h'⟩ := h'
        exact ⟨⟨t, ht⟩, rfl, (I, .inr (J, k)),
          mem_filter.2 ⟨mem_univ _, by simp [Place.ok, hI, hk]⟩, h'⟩
      · exact absurd rfl h

variable [NeZero L] {P : Finset (Loc T L) → ℝ} {p : ℝ}

open Classical in
/-- **The probability that given points are noise points.** -/
theorem sum_noisy_le (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p) (hp1 : p ≤ 1)
    (ω : ℕ → Fin 3 → Bool) (R : Finset (Fin T × Vertex L)) :
    ∑ Φ with ∀ z ∈ R, ∃ q ∈ places, locAt (ω z.1) z q ∈ Φ, P Φ ≤ (126 * p ^ (1 / 28 : ℝ)) ^ #R := by
  let S : ((z : Fin T × Vertex L) → z ∈ R → Place) → Finset (Loc T L) := fun g =>
    R.attach.image fun z : {z // z ∈ R} => locAt (ω z.val.1.val) z.val (g z.val z.property)
  have h1 := hP.sum_le_sum_of_exists_subset
    (fun Φ => ∀ z ∈ R, ∃ q ∈ places, locAt (ω z.1) z q ∈ Φ) ((R.pi fun _ => places).image S)
    fun Φ hΦ => by
      choose g hg hg' using hΦ
      refine ⟨S g, mem_image_of_mem _ (mem_pi.2 hg), fun l hl => ?_⟩
      obtain ⟨z, -, rfl⟩ := mem_image.1 hl
      exact hg' _ _
  refine h1.trans ?_
  have h2 : ∀ A ∈ (R.pi fun _ => places).image S, ∏ l ∈ A, p ≤ (p ^ (1 / 28 : ℝ)) ^ #R := by
    intro A hA
    obtain ⟨g, hg, rfl⟩ := mem_image.1 hA
    have hg := mem_pi.1 hg
    let g' : Fin T × Vertex L → Place := fun z => if h : z ∈ R then g z h else (∅, .inl (0, true))
    have hg' : ∀ z (h : z ∈ R), g' z = g z h := fun z h => dite_eq_left h
    have hS : S g = R.image fun z => locAt (ω z.1) z (g' z) := by
      ext l
      simp only [S, mem_image, mem_attach, true_and, Subtype.exists]
      exact ⟨fun ⟨z, hz, h⟩ => ⟨z, hz, by rw [hg' z hz]; exact h⟩,
        fun ⟨z, hz, h⟩ => ⟨z, hz, by rw [← hg' z hz]; exact h⟩⟩
    have hc : #R ≤ 28 * #(S g) := by
      rw [hS]
      exact card_le_mul_card_image _ _ fun l _ =>
        card_vertices_le' ω l R g' fun z hz => by rw [hg' z hz]; exact hg z hz
    rw [prod_const, ← Real.rpow_natCast p, ← Real.rpow_natCast (p ^ _), ← Real.rpow_mul hp.le]
    refine Real.rpow_le_rpow_of_exponent_ge hp hp1 ?_
    have : (#R : ℝ) ≤ 28 * #(S g) := by exact_mod_cast hc
    linarith
  have h3 : (#((R.pi fun _ => places).image S) : ℝ) ≤ 126 ^ #R := by
    have : #((R.pi fun _ => places).image S) ≤ 126 ^ #R := card_image_le.trans (le_of_eq (by
      rw [card_pi, prod_const, card_places]))
    exact_mod_cast this
  calc _ ≤ #((R.pi fun _ => places).image S) • (p ^ (1 / 28 : ℝ)) ^ #R := sum_le_card_nsmul _ _ _ h2
    _ ≤ _ := by
        rw [nsmul_eq_mul, mul_pow]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)

open Classical in
/-- **The probability of a piece of a walk with many noise points.** -/
theorem sum_crowded_le (hP : IsLocalStochastic P fun _ => p) (hp : 0 < p)
    (hq : 126 * p ^ (1 / 28 : ℝ) ≤ 1) (ω : ℕ → Fin 3 → Bool) {A : ℕ} (hA : 0 < A) (m : ℕ) :
    ∑ Φ with Crowded (noiseSet ω (newErrors Φ) (measurementErrors Φ)) A m, P Φ ≤
      T * L ^ 3 * (750 * (126 * p ^ (1 / 28 : ℝ)) ^ (1 / (2 * A) : ℝ)) ^ m := by
  set q := 126 * p ^ (1 / 28 : ℝ) with hqdef
  have hq0 : 0 < q := by positivity
  have hp1 : p ≤ 1 := by
    by_contra! h
    have := Real.one_lt_rpow h (show (0 : ℝ) < 1 / 28 by norm_num)
    linarith
  let X := (Fin T × Vertex L) × (Fin m → Stp) × Finset (Fin m)
  let R : X → Finset (Fin T × Vertex L) := fun x =>
    univ.filter fun y => ∃ j ∈ x.2.2, pos ((x.1.1 : ℕ) + 1, x.1.2) x.2.1 j = ((y.1 : ℕ) + 1, y.2)
  let B : X → Finset (Finset (Loc T L)) := fun x =>
    univ.filter fun Φ => ∀ z ∈ R x, ∃ q ∈ places, locAt (ω z.1) z q ∈ Φ
  let Y : Finset X := univ.filter fun x => m ≤ 2 * A * #(R x)
  have hsub : (univ.filter fun Φ => Crowded (noiseSet ω (newErrors Φ)
      (measurementErrors Φ)) A m) ⊆ Y.biUnion B := by
    intro Φ hΦ
    obtain ⟨z, d, J, hz, hJ, hinj, hn⟩ := (mem_filter.1 hΦ).2
    obtain ⟨t, ht, -⟩ := exists_place hz
    have hz' : z = ((t : ℕ) + 1, z.2) := Prod.ext ht rfl
    have : Nonempty (Fin T) := ⟨t⟩
    choose! g hg _ using fun j (hj : j ∈ J) => exists_place (hn j hj)
    refine mem_biUnion.2 ⟨((t, z.2), d, J), mem_filter.2 ⟨mem_univ _, ?_⟩,
      mem_filter.2 ⟨mem_univ _, fun y hy => ?_⟩⟩
    · refine hJ.trans (Nat.mul_le_mul_left _ (card_le_card_of_injOn
        (fun j => (g j, (pos z d j).2)) (fun j hj => ?_) fun j hj j' hj' h => ?_))
      · refine mem_coe.2 (mem_filter.2 ⟨mem_univ _, j, hj, ?_⟩)
        change pos ((t : ℕ) + 1, z.2) d j = _
        rw [← hz']
        exact Prod.ext (hg j hj) rfl
      · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
        refine hinj hj hj' (Prod.ext ?_ h2)
        change (pos z d j).1 = (pos z d j').1
        rw [hg j hj, hg j' hj', show g j = g j' from h1]
    · obtain ⟨j, hj, h⟩ := (mem_filter.1 hy).2
      change pos ((t : ℕ) + 1, z.2) d j = _ at h
      rw [← hz'] at h
      have h1 := hn j hj
      rw [h] at h1
      obtain ⟨t', ht', q', hq', hl⟩ := exists_place h1
      have : (t', y.2) = y := Prod.ext (Fin.ext (Nat.succ_injective ht').symm) rfl
      exact ⟨q', hq', this ▸ hl⟩
  calc _ ≤ ∑ Φ ∈ Y.biUnion B, P Φ :=
        sum_le_sum_of_subset_of_nonneg hsub fun Φ _ _ => hP.nonneg Φ
    _ ≤ ∑ x ∈ Y, ∑ Φ ∈ B x, P Φ := sum_biUnion_le_sum_of_nonneg Y _ _ hP.nonneg
    _ ≤ ∑ _x ∈ Y, (q ^ (1 / (2 * A) : ℝ)) ^ m := by
        refine sum_le_sum fun x hx => (sum_noisy_le hP hp hp1 ω (R x)).trans ?_
        have h1 : (m : ℝ) ≤ 2 * A * #(R x) := by exact_mod_cast (mem_filter.1 hx).2
        rw [← hqdef, ← Real.rpow_natCast q, ← Real.rpow_natCast (q ^ _), ← Real.rpow_mul hq0.le]
        refine Real.rpow_le_rpow_of_exponent_ge hq0 hq ?_
        have hA' : (0 : ℝ) < 2 * A := by positivity
        rwa [one_div_mul_eq_div, div_le_iff₀' hA']
    _ ≤ Fintype.card X * (q ^ (1 / (2 * A) : ℝ)) ^ m := by
        rw [sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_univ Y) (by positivity)
    _ = _ := by
        have : Fintype.card X = T * L ^ 3 * (375 ^ m * 2 ^ m) := by
          simp only [X, Vertex, Stp, Fintype.card_prod, Fintype.card_fin, Fintype.card_pi,
            ZMod.card, prod_const, card_univ, Fintype.card_finset]
          norm_num
        rw [this, ← mul_pow]
        push_cast
        rw [mul_pow 750]
        norm_num
        ring

end SweepRule
