/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.AdaptiveWork

/-!
# A multiscale cut inequality with a cap on every link

Start with side `2^t`. Below that scale a link must pay only where its
source lies in a square containing at least `d` data qubits. Every link
can be capped at one. This last point matters for concentration when
a single surviving trajectory can be arbitrarily long.
-/

open Finset

namespace AtomArray.Transport

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {pos : ι → Point} {d k t : ℕ}
  {E : List Link} {U : Finset Point} {μ : LinkMeasure} {z : Link → ℝ}

/-- A link pays its length in units of the initial tile size. Inside
a crowded tile it pays in units of the next smaller side length. -/
structure LocalScale (pos : ι → Point) (d t : ℕ) (z : Link → ℝ) : Prop where
  base (e : Link) : min 1 (((2 : ℝ) ^ t)⁻¹ * length e) ≤ z e
  dense (j : ℕ) (hj : j < t) (p : Point) (hd : d ≤ (sites pos (square p (2 ^ (j + 1)))).card)
    (e : Link) (he : e.1 ∈ square p (2 ^ (j + 1))) :
      min 1 (((2 : ℝ) ^ j)⁻¹ * length e) ≤ z e

namespace LinkMeasure

/-- Sum a statistic over links originating in `U`. -/
noncomputable def sourced (μ : LinkMeasure) (U : Finset Point) (f : Link → ℝ) : ℝ :=
  μ (fun e => if e.1 ∈ U then f e else 0)

private theorem sourced_sum (P : Finpartition U) (f : Link → ℝ) :
    ∑ V ∈ P.parts, μ.sourced V f = μ.sourced U f := by
  unfold sourced
  rw [← map_sum]
  congr 1
  ext e
  rw [Finset.sum_apply]
  by_cases he : e.1 ∈ U
  · rw [sum_eq_single_of_mem (P.part e.1) (P.part_mem.mpr he),
      ite_eq_left (P.mem_part he), ite_eq_left he]
    exact fun V hV hne => ite_eq_right fun h => hne (P.part_eq_of_mem hV h).symm
  rw [ite_eq_right he]
  exact sum_eq_zero fun _ hV => ite_eq_right fun h => he (P.le hV h)

private theorem Covers.sourced (P : Finpartition U) (f : Link → ℝ)
    (h : ∀ V ∈ P.parts,
      Covers pos μ d V (d * (μ.boundary V + μ.sourced V f))) :
    Covers pos μ d U (d * ((∑ V ∈ P.parts, μ.boundary V) + μ.sourced U f)) := by
  have hc := Covers.combine (pos := pos) (μ := μ)
    (m := fun V => d * (μ.boundary V + μ.sourced V f)) P h
  rwa [← mul_sum, sum_add_distrib, sourced_sum] at hc

private noncomputable def reserve (z : Link → ℝ) (j : ℕ) (e : Link) : ℝ :=
  4 * max 0 (z e - ((2 : ℝ) ^ j)⁻¹ * length e)

private def BelowCap (μ : LinkMeasure) (z : Link → ℝ) : Prop :=
  ∀ ⦃a b : Link → ℝ⦄, (∀ e, z e < 1 → a e ≤ b e) → μ a ≤ μ b

private theorem BelowCap.mono (h : BelowCap μ z) : Monotone μ :=
  fun _ _ hab => h (fun e _ => hab e)

private theorem reserve_nonneg (hm : Monotone μ) (U : Finset Point) (j : ℕ) :
    0 ≤ μ.sourced U (reserve z j) := by
  unfold sourced
  refine (μ.map_zero).symm.le.trans (hm ?_)
  intro e
  change 0 ≤ if e.1 ∈ U then reserve z j e else 0
  split
  · unfold reserve
    positivity
  exact le_rfl

private theorem release (h : BelowCap μ z) (j : ℕ)
    (hdense : ∀ e : Link, e.1 ∈ U → min 1 (((2 : ℝ) ^ j)⁻¹ * length e) ≤ z e) :
    2 * ((2 : ℝ) ^ j)⁻¹ * μ.outgoing U + μ.sourced U (reserve z j) ≤
      μ.sourced U (reserve z (j + 1)) := by
  rw [outgoing, cost, sourced, sourced, ← smul_eq_mul, ← map_smul, ← map_add]
  apply h
  intro e he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fromRegion]
  by_cases hu : e.1 ∈ U
  · simp only [hu, ↓reduceIte, reserve]
    have ha := (min_le_iff.mp (hdense e hu)).resolve_left (not_le.mpr he)
    rw [max_eq_right (sub_nonneg.mpr ha)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right ..) (by norm_num : (0:ℝ) ≤ 4))
    rw [pow_succ, mul_inv]
    linarith
  simp [hu]

private theorem grid_price (hm : Monotone μ) (U : Finset Point) (j : ℕ) :
    ∃ s, (∑ V ∈ (tileParts U (2 ^ j) s).parts, μ.boundary V) ≤
      μ.boundary U + 2 * ((2 : ℝ) ^ j)⁻¹ * μ.outgoing U := by
  obtain ⟨s, hs⟩ := split_grid hm (show 0 < 2 ^ j by positivity) U
  refine ⟨s, ?_⟩
  push_cast at hs
  apply le_of_mul_le_mul_left _ (by positivity : (0 : ℝ) < 2 ^ j)
  rw [mul_add, ← mul_assoc _ (2 * _), mul_left_comm _ 2, mul_inv_cancel₀ (by positivity),
    mul_one]
  exact hs

private theorem subdivide (hz : LocalScale pos d t z) (hp : Function.Injective pos)
    (hd : 2 ≤ d) (h : BelowCap μ z) {j : ℕ} (hj : j ≤ t)
    (hu : ∃ p, U ⊆ square p (2 ^ j)) :
    Covers pos μ d U (d * (μ.boundary U + μ.sourced U (reserve z j))) := by
  induction j generalizing U with
  | zero =>
    obtain ⟨p, hU⟩ := hu
    have hc := (card_sites_le hp _).trans ((card_le_card hU).trans_eq (card_square ..))
    norm_num at hc
    rw [mul_add]
    exact .single h.mono (by omega) (mul_nonneg (Nat.cast_nonneg _) (reserve_nonneg h.mono ..))
  | succ j ih =>
    by_cases hs : (sites pos U).card < d
    · rw [mul_add]
      exact .single h.mono hs (mul_nonneg (Nat.cast_nonneg _) (reserve_nonneg h.mono ..))
    obtain ⟨p, hU⟩ := hu
    have hc : d ≤ (sites pos (square p (2 ^ (j + 1)))).card :=
      (le_of_not_gt hs).trans (card_le_card fun i hi =>
        mem_sites.mpr (hU (mem_sites.mp hi)))
    have hstep := release (U := U) h j fun e he => hz.dense j hj p hc e (hU he)
    obtain ⟨s, hs⟩ := grid_price h.mono U j
    have hv := Covers.sourced (pos := pos) (μ := μ)
      (tileParts U (2 ^ j) s) (reserve z j)
      (fun _ hV => ih (by omega) (tileParts_subset (by positivity) s hV))
    exact hv.mono (mul_le_mul_of_nonneg_left (by linarith only [hstep, hs]) (Nat.cast_nonneg _))

omit [DecidableEq ι] in
private theorem base_release (hz : LocalScale pos d t z) (h : BelowCap μ z)
    (U : Finset Point) :
    2 * ((2 : ℝ) ^ t)⁻¹ * μ.outgoing U + μ.sourced U (reserve z t) ≤ 4 * μ z := by
  rw [outgoing, cost, sourced, ← smul_eq_mul, ← map_smul, ← map_add,
    ← smul_eq_mul (4 : ℝ), ← map_smul]
  apply h
  intro e he
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, fromRegion]
  have ha := (min_le_iff.mp (hz.base e)).resolve_left (not_le.mpr he)
  have hp : 0 ≤ ((2 : ℝ) ^ t)⁻¹ * length e := by positivity
  by_cases hu : e.1 ∈ U
  · simp only [hu, ↓reduceIte, reserve, max_eq_right (sub_nonneg.mpr ha)]
    linarith
  simp only [hu, ↓reduceIte, Nat.cast_zero, mul_zero, add_zero]
  linarith

private theorem light_cover (hz : LocalScale pos d t z) (hp : Function.Injective pos)
    (hd : 2 ≤ d) (h : BelowCap μ z) (hb : μ.boundary U = 0) :
    ∃ P : Finpartition U, Light pos d P.parts (sites pos U) ∧ μ.cost (incidences P) ≤ 4 * μ z := by
  obtain ⟨s, hs⟩ := grid_price h.mono U t
  have hv := Covers.sourced (pos := pos) (μ := μ)
    (tileParts U (2 ^ t) s) (reserve z t)
    (fun _ hV => subdivide hz hp hd h le_rfl (tileParts_subset (by positivity) s hV))
  obtain ⟨P, hl, hP⟩ := hv
  refine ⟨P, hl, ?_⟩
  rw [incidence_cost]
  have ht := le_of_mul_le_mul_left hP (by exact_mod_cast (show 0 < d by omega))
  linarith only [base_release hz h U, hs, hb, ht]

private noncomputable def short (z : Link → ℝ) (E : List Link) : LinkMeasure :=
  (E.map fun e => if z e < 1 then LinearMap.proj (R := ℝ) (φ := fun _ : Link => ℝ) e else 0).sum

private theorem short_apply (z : Link → ℝ) (E : List Link) (f : Link → ℝ) :
    short z E f = (E.map fun e => if z e < 1 then f e else 0).sum := by
  induction E with
  | nil => rfl
  | cons e E ih =>
    simp only [short, List.map_cons, List.sum_cons, LinearMap.add_apply] at ih ⊢
    rw [ih]
    split <;> rfl

private theorem short_cap (z : Link → ℝ) (E : List Link) : BelowCap (short z E) z := by
  intro f g h
  rw [short_apply, short_apply]
  refine List.sum_le_sum fun e _ => ?_
  split
  · exact h e ‹_›
  exact le_rfl

private theorem restore (z : Link → ℝ) (P : Finpartition U) (E : List Link) :
    ((E.map (incidences P)).sum : ℝ) + 4 * short z E z ≤
      4 * (E.map z).sum + (short z E).cost (incidences P) := by
  rw [cost, short_apply, short_apply]
  induction E with
  | nil => simp
  | cons e E ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    by_cases he : z e < 1
    · simp only [he, ↓reduceIte]
      linarith only [ih]
    simp only [he, ↓reduceIte]
    have hb : (incidences P e : ℝ) ≤ 2 := by exact_mod_cast incidences_le P e
    linarith only [ih, hb, le_of_not_gt he]

end LinkMeasure

open LinkMeasure

/-- **Clipped multiscale inequality.** No assumption about the geometry
or number of auxiliary vertices is needed. Each edge is counted once
even if it traverses many scales. -/
theorem CutDemand.local_scale (h : CutDemand pos E d k) (hp : Function.Injective pos)
    (hd : 2 ≤ d) (hz : LocalScale pos d t z) :
    (k : ℝ) ≤ 4 * (E.map z).sum := by
  let U := univ.image pos ∪ (E.toFinset.image Prod.fst ∪ E.toFinset.image Prod.snd)
  have hu : sites pos U = univ := by
    ext i
    exact iff_of_true (mem_sites.mpr (mem_union_left _ (mem_image_of_mem _ (mem_univ _))))
      (mem_univ _)
  have hb : (short z E).boundary U = 0 := by
    rw [boundary, cost, short_apply]
    apply List.sum_eq_zero
    intro v hv
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hv
    have h₁ : e.1 ∈ U :=
      mem_union_right _ (mem_union_left _ (mem_image_of_mem _ (List.mem_toFinset.mpr he)))
    have h₂ : e.2 ∈ U :=
      mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (List.mem_toFinset.mpr he)))
    simp [crosses, h₁, h₂]
  obtain ⟨P, hl, hv⟩ := light_cover hz hp hd (short_cap z E) hb
  rw [hu] at hl
  have hc := h _ hl
  rw [sum_crossings_eq] at hc
  refine (Nat.cast_le.mpr hc).trans ?_
  linarith only [restore z P E, hv]

end AtomArray.Transport
