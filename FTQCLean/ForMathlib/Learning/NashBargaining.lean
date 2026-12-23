/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Order.Compact

/-!
# The Nash bargaining solution

A two-player bargaining problem (with disagreement point normalized to `0`) is a convex compact
set `S ⊆ ℝ≥0²` of feasible utility pairs containing a strictly positive point. Nash's
solution picks the maximizer of the Nash product `x₁ x₂` over `S`.

* `NashBargaining.eq_of_isMaxOn`: the maximizer of the Nash product is unique;
* `NashBargaining.axioms_nash`: Nash's solution is Pareto optimal, symmetric, scale covariant
  and independent of irrelevant alternatives;
* `NashBargaining.eq_nash`: **Nash's theorem** — it is the only solution with these properties.
-/

namespace NashBargaining

open Set

/-- A bargaining problem: convex, compact, inside the nonnegative quadrant, with a strictly
positive point. -/
def IsProblem (S : Set (ℝ × ℝ)) : Prop :=
  Convex ℝ S ∧ IsCompact S ∧ (∀ x ∈ S, 0 ≤ x.1 ∧ 0 ≤ x.2) ∧ ∃ x ∈ S, 0 < x.1 ∧ 0 < x.2

/-- The Nash product. -/
def nashProd (x : ℝ × ℝ) : ℝ := x.1 * x.2

/-- Rescaling the two utilities. -/
def scale (a b : ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ :=
  LinearMap.prodMap (a • LinearMap.id) (b • LinearMap.id)

@[simp] theorem scale_apply (a b : ℝ) (x : ℝ × ℝ) : scale a b x = (a * x.1, b * x.2) := rfl

/-- Nash's axioms for a bargaining solution `f`. -/
structure Axioms (f : Set (ℝ × ℝ) → ℝ × ℝ) : Prop where
  mem : ∀ S, IsProblem S → f S ∈ S
  pareto : ∀ S, IsProblem S → ∀ y ∈ S, (f S).1 ≤ y.1 → (f S).2 ≤ y.2 → y = f S
  symm : ∀ S, IsProblem S → Prod.swap '' S = S → (f S).1 = (f S).2
  scale : ∀ S, IsProblem S → ∀ a b : ℝ, 0 < a → 0 < b → f (scale a b '' S) = scale a b (f S)
  iia : ∀ S T, IsProblem S → IsProblem T → S ⊆ T → f T ∈ S → f S = f T

variable {S : Set (ℝ × ℝ)}

theorem exists_isMaxOn (hS : IsProblem S) : ∃ p ∈ S, IsMaxOn nashProd S p := by
  obtain ⟨-, hc, -, x, hx, -⟩ := hS
  exact hc.exists_isMaxOn ⟨x, hx⟩ (continuous_fst.mul continuous_snd).continuousOn

theorem pos_of_isMaxOn (hS : IsProblem S) {p : ℝ × ℝ} (hp : p ∈ S)
    (hmax : IsMaxOn nashProd S p) : 0 < p.1 ∧ 0 < p.2 := by
  obtain ⟨-, -, hQ, x, hx, hx1, hx2⟩ := hS
  have h := hmax hx
  simp only [mem_ofPred_eq, nashProd] at h
  have hp0 := hQ p hp
  have : 0 < p.1 * p.2 := lt_of_lt_of_le (mul_pos hx1 hx2) h
  constructor
  · rcases hp0.1.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, zero_mul] at this; exact absurd this (lt_irrefl 0)
  · rcases hp0.2.lt_or_eq with h1 | h1
    · exact h1
    · rw [← h1, mul_zero] at this; exact absurd this (lt_irrefl 0)

/-- First-order optimality: `S` lies below the tangent line of the hyperbola through the
maximizer `p`. -/
theorem support (hS : IsProblem S) {p : ℝ × ℝ} (hp : p ∈ S) (hmax : IsMaxOn nashProd S p)
    {x : ℝ × ℝ} (hx : x ∈ S) : x.1 * p.2 + p.1 * x.2 ≤ 2 * (p.1 * p.2) := by
  by_contra hlt
  push Not at hlt
  set A := x.1 * p.2 + p.1 * x.2 - 2 * (p.1 * p.2)
  set B := (x.1 - p.1) * (x.2 - p.2)
  have hA : 0 < A := by simp only [A]; linarith
  set t := min 1 (A / (2 * |B| + 1))
  have ht0 : 0 < t := lt_min one_pos (div_pos hA (by positivity))
  have ht1 : t ≤ 1 := min_le_left _ _
  have htB : t * |B| < A := by
    have h1 : t ≤ A / (2 * |B| + 1) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h1
    nlinarith [abs_nonneg B]
  have hmem : (1 - t) • p + t • x ∈ S := hS.1 hp hx (by linarith) ht0.le (by ring)
  have h := hmax hmem
  simp only [mem_ofPred_eq, nashProd, Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] at h
  have hexp : ((1 - t) * p.1 + t * x.1) * ((1 - t) * p.2 + t * x.2) =
      p.1 * p.2 + t * A + t ^ 2 * B := by simp only [A, B]; ring
  rw [hexp] at h
  have hB : -|B| ≤ B := neg_abs_le B
  nlinarith

/-- The maximizer of the Nash product is unique. -/
theorem eq_of_isMaxOn (hS : IsProblem S) {p q : ℝ × ℝ} (hp : p ∈ S)
    (hpm : IsMaxOn nashProd S p) (hq : q ∈ S) (hqm : IsMaxOn nashProd S q) : p = q := by
  obtain ⟨hp1, hp2⟩ := pos_of_isMaxOn hS hp hpm
  obtain ⟨hq1, hq2⟩ := pos_of_isMaxOn hS hq hqm
  have hv : p.1 * p.2 = q.1 * q.2 := le_antisymm (hqm hp) (hpm hq)
  have h1 := support hS hp hpm hq
  have h2 := support hS hq hqm hp
  have hsq : (q.1 * p.2 - p.1 * q.2) ^ 2 ≤ 0 := by
    have hs0 : 0 ≤ q.1 * p.2 + p.1 * q.2 := by positivity
    have hsq' := mul_le_mul h1 h1 hs0 (by positivity)
    have e : (q.1 * p.2 - p.1 * q.2) ^ 2 =
        (q.1 * p.2 + p.1 * q.2) ^ 2 - 4 * (p.1 * p.2) * (q.1 * q.2) := by ring
    rw [e, ← hv]
    nlinarith
  have heq : q.1 * p.2 = p.1 * q.2 := by nlinarith [sq_nonneg (q.1 * p.2 - p.1 * q.2)]
  have a1 : q.1 ≤ p.1 := by nlinarith
  have a2 : p.1 ≤ q.1 := by nlinarith
  have b1 : q.2 ≤ p.2 := by nlinarith
  have b2 : p.2 ≤ q.2 := by nlinarith
  exact Prod.ext (le_antisymm a2 a1) (le_antisymm b2 b1)

open Classical in
/-- Nash's bargaining solution: the maximizer of the Nash product. -/
noncomputable def nash (S : Set (ℝ × ℝ)) : ℝ × ℝ :=
  if h : IsProblem S then (exists_isMaxOn h).choose else 0

theorem nash_mem (hS : IsProblem S) : nash S ∈ S := by
  simp only [nash, hS, ↓reduceDIte]; exact (exists_isMaxOn hS).choose_spec.1

theorem nash_isMaxOn (hS : IsProblem S) : IsMaxOn nashProd S (nash S) := by
  simp only [nash, hS, ↓reduceDIte]; exact (exists_isMaxOn hS).choose_spec.2

theorem nash_eq (hS : IsProblem S) {p : ℝ × ℝ} (hp : p ∈ S) (hm : IsMaxOn nashProd S p) :
    nash S = p :=
  eq_of_isMaxOn hS (nash_mem hS) (nash_isMaxOn hS) hp hm

theorem isProblem_scale (hS : IsProblem S) {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProblem (scale a b '' S) := by
  obtain ⟨hc, hk, hQ, x, hx, hx1, hx2⟩ := hS
  refine ⟨hc.linear_image _, hk.image (scale a b).continuous_of_finiteDimensional, ?_,
    ⟨_, mem_image_of_mem _ hx, by simp only [scale_apply]; positivity,
      by simp only [scale_apply]; positivity⟩⟩
  rintro _ ⟨y, hy, rfl⟩
  have := hQ y hy
  simp only [scale_apply]
  exact ⟨mul_nonneg ha.le this.1, mul_nonneg hb.le this.2⟩

/-- Nash's solution satisfies Nash's axioms. -/
theorem axioms_nash : Axioms nash where
  mem _ hS := nash_mem hS
  pareto S hS y hy h1 h2 := by
    obtain ⟨hp1, hp2⟩ := pos_of_isMaxOn hS (nash_mem hS) (nash_isMaxOn hS)
    refine (nash_eq hS hy fun z hz => ?_).symm
    have := nash_isMaxOn hS hz
    simp only [mem_ofPred_eq, nashProd] at this ⊢
    nlinarith
  symm S hS hsw := by
    have hmem : (nash S).swap ∈ S := by
      have := mem_image_of_mem Prod.swap (nash_mem hS)
      rwa [hsw] at this
    have hm : IsMaxOn nashProd S (nash S).swap := fun z hz => by
      have := nash_isMaxOn hS hz
      simp only [mem_ofPred_eq, nashProd, Prod.fst_swap, Prod.snd_swap] at this ⊢
      linarith [mul_comm (nash S).1 (nash S).2]
    have := nash_eq hS hmem hm
    rw [Prod.ext_iff] at this
    simp only [Prod.fst_swap, Prod.snd_swap] at this
    exact this.2.symm
  scale S hS a b ha hb := by
    refine nash_eq (isProblem_scale hS ha hb) (mem_image_of_mem _ (nash_mem hS)) ?_
    rintro _ ⟨z, hz, rfl⟩
    have := nash_isMaxOn hS hz
    simp only [mem_ofPred_eq, nashProd, scale_apply] at this ⊢
    have hab : 0 < a * b := mul_pos ha hb
    nlinarith
  iia S T hS hT hST hmem :=
    nash_eq hS hmem fun z hz => nash_isMaxOn hT (hST hz)

/-- The symmetric triangle `x₁ + x₂ ≤ 2`. -/
def tri : Set (ℝ × ℝ) := {x | 0 ≤ x.1 ∧ 0 ≤ x.2 ∧ x.1 + x.2 ≤ 2}

theorem isProblem_tri : IsProblem tri := by
  refine ⟨?_, ?_, fun x hx => ⟨hx.1, hx.2.1⟩, ⟨(1, 1), ⟨by norm_num, by norm_num, by norm_num⟩,
    one_pos, one_pos⟩⟩
  · intro x hx y hy s t hs ht hst
    simp only [tri, mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul] at hx hy ⊢
    refine ⟨add_nonneg (mul_nonneg hs hx.1) (mul_nonneg ht hy.1),
      add_nonneg (mul_nonneg hs hx.2.1) (mul_nonneg ht hy.2.1), ?_⟩
    nlinarith
  · have hsub : tri ⊆ Icc (0, 0) (2, 2) := fun x hx => by
      simp only [tri, mem_ofPred_eq] at hx
      exact ⟨⟨hx.1, hx.2.1⟩, ⟨by linarith, by linarith⟩⟩
    refine isCompact_Icc.of_isClosed_subset ?_ hsub
    exact (isClosed_le continuous_const continuous_fst).inter
      ((isClosed_le continuous_const continuous_snd).inter
        (isClosed_le (continuous_fst.add continuous_snd) continuous_const))

theorem swap_tri : Prod.swap '' tri = tri := by
  ext x
  rw [image_swap_eq_preimage_swap]
  simp only [tri, mem_preimage, mem_ofPred_eq, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨h2, h1, by linarith⟩

/-- **Nash's bargaining theorem**: a solution satisfying Nash's axioms is the Nash solution. -/
theorem eq_nash {f : Set (ℝ × ℝ) → ℝ × ℝ} (hf : Axioms f) (hS : IsProblem S) :
    f S = nash S := by
  set p := nash S
  obtain ⟨hp1, hp2⟩ := pos_of_isMaxOn hS (nash_mem hS) (nash_isMaxOn hS)
  set a := 1 / p.1
  set b := 1 / p.2
  have ha : 0 < a := by positivity
  have hb : 0 < b := by positivity
  set S' := scale a b '' S
  have hS' := isProblem_scale hS ha hb
  -- `S'` lies in the triangle
  have hsub : S' ⊆ tri := by
    rintro _ ⟨x, hx, rfl⟩
    have h := support hS (nash_mem hS) (nash_isMaxOn hS) hx
    have hx0 := hS.2.2.1 x hx
    simp only [tri, mem_ofPred_eq, scale_apply, a, b]
    refine ⟨mul_nonneg (by positivity) hx0.1, mul_nonneg (by positivity) hx0.2, ?_⟩
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, one_mul, one_mul, div_add_div _ _ hp1.ne'
      hp2.ne', div_le_iff₀ (by positivity)]
    linarith
  -- the solution of the triangle is `(1, 1)`
  have htri : f tri = (1, 1) := by
    have hs := hf.symm tri isProblem_tri swap_tri
    obtain ⟨hm1, hm2, hm3⟩ := hf.mem tri isProblem_tri
    have h11 : ((1 : ℝ), (1 : ℝ)) ∈ tri := ⟨by norm_num, by norm_num, by norm_num⟩
    exact (hf.pareto tri isProblem_tri _ h11 (by simp only; linarith) (by simp only; linarith)).symm
  have hone : scale a b p = (1, 1) := by
    simp only [scale_apply, a, b]
    rw [one_div_mul_cancel hp1.ne', one_div_mul_cancel hp2.ne']
  have hmem : f tri ∈ S' := htri ▸ hone ▸ mem_image_of_mem _ (nash_mem hS)
  have h := hf.iia S' tri hS' isProblem_tri hsub hmem
  rw [htri, hf.scale S hS a b ha hb, ← hone] at h
  have hinj : Function.Injective (scale a b) := by
    intro x y hxy
    simp only [scale_apply, Prod.ext_iff] at hxy
    exact Prod.ext (mul_left_cancel₀ ha.ne' hxy.1) (mul_left_cancel₀ hb.ne' hxy.2)
  exact hinj h

/-- Nash's axioms characterize a unique solution. -/
theorem axioms_iff {f : Set (ℝ × ℝ) → ℝ × ℝ} :
    Axioms f ↔ ∀ S, IsProblem S → f S = nash S := by
  refine ⟨fun hf S hS => eq_nash hf hS, fun h => ?_⟩
  have := axioms_nash
  constructor
  · intro S hS; rw [h S hS]; exact this.mem S hS
  · intro S hS; rw [h S hS]; exact this.pareto S hS
  · intro S hS; rw [h S hS]; exact this.symm S hS
  · intro S hS a b ha hb
    rw [h S hS, h _ (isProblem_scale hS ha hb)]; exact this.scale S hS a b ha hb
  · intro S T hS hT hST
    rw [h S hS, h T hT]; exact this.iia S T hS hT hST

end NashBargaining
