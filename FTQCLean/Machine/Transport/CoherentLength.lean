/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.ContactLength
import FTQCLean.Machine.Transport.NetworkScore

/-!
# Maximum coherent travel per interaction

The relevant motion parameter is the largest product of allowed
displacement and survival probability. For a power law of exponent
`e` this product peaks at `e T₂`. The optimization is over continuous
time, so the result also covers the machine's integer clock.
-/

open Finset Real

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]
  {params : Params} {c : Conf A} {σ : List (Op A)} {o : Op A}
  {u v e l : ℕ} {s T₂ D : ℝ} {H : ℕ → ℕ}

/-- The coherence length for the travel model `2 u span ≤ v t^e`.
Manhattan distance is at most twice the span. -/
noncomputable def coherentLength (u v e : ℕ) (T₂ : ℝ) : ℝ :=
  (v / (u : ℝ)) * (e * T₂ * exp (-1)) ^ e

theorem power_envelope (hu : 0 < u) (he : 0 < e) (hT : 0 < T₂) (t : ℕ) :
    ((v * t ^ e : ℕ) : ℝ) * exp (-(t / T₂)) ≤ u * coherentLength u v e T₂ := by
  let x := (t : ℝ) / (e * T₂)
  have h₁ : (t : ℝ) * exp (-x) ≤ e * T₂ * exp (-1) := by
    have h := mul_le_mul_of_nonneg_left (mul_exp_neg_le_exp_neg_one x)
      (by positivity : 0 ≤ (e : ℝ) * T₂)
    rwa [← mul_assoc, show (e : ℝ) * T₂ * x = t from mul_div_cancel₀ _ (by positivity)] at h
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (t : ℝ) * exp (-x)) h₁ e
  have hx : (e : ℝ) * -x = -(t / T₂) := by
    unfold x
    field_simp
  rw [mul_pow, ← exp_natCast_mul, hx] at h₂
  rw [Nat.cast_mul, Nat.cast_pow, mul_assoc, coherentLength, ← mul_assoc (u : ℝ),
    mul_div_cancel₀ _ (by positivity)]
  exact mul_le_mul_of_nonneg_left h₂ (by positivity)

namespace PhaseNoise

variable {κ : SiteLaw A}

private theorem separation {p : Link} (hl : 0 < l) :
    (separated l p : ℝ) / (l : ℝ) ^ 2 ≤ 1 ∧
    (separated l p : ℝ) / (l : ℝ) ^ 2 ≤ length p / (l : ℝ) := by
  have hh := separated_le l p
  constructor
  · rw [div_le_one (by positivity)]
    exact_mod_cast hh.trans (by rw [sq]; exact Nat.mul_le_mul_left _ (min_le_left _ _))
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hb : separated l p ≤ l * length p := hh.trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  have hc : separated l p * l ≤ length p * l ^ 2 :=
    (Nat.mul_le_mul_right l hb).trans_eq (by ring)
  exact_mod_cast hc

private theorem chord (hs : 0 ≤ s) (hl : 0 < l) (p : Link) :
    tileWeight l s p - 1 ≤ (exp (2 * s) - 1) * (length p / (l : ℝ)) := by
  let y := (separated l p : ℝ) / (l : ℝ) ^ 2
  obtain ⟨h₀, h₁⟩ := separation (p := p) hl
  have hy : 0 ≤ y := by unfold y; positivity
  have hz : 0 ≤ exp (2 * s) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h₁ hz)
  have hx := convexOn_exp.2 (Set.mem_univ (2 * s)) (Set.mem_univ 0) hy
    (sub_nonneg.mpr h₀) (by unfold y; ring)
  have he : tileWeight l s p = exp (y * (2 * s) + (1 - y) * 0) := by
    rw [tileWeight]
    unfold y
    congr 1
    ring
  simp only [smul_eq_mul, exp_zero] at hx
  rw [he]
  change _ ≤ _ * y
  change exp (y * (2 * s) + (1 - y) * 0) ≤ y * exp (2 * s) + (1 - y) * 1 at hx
  linarith only [hx]

theorem linkFactor_bound (hm : MovesWithin params c (o :: σ) u H)
    (hu : 0 < u) (hH : ∀ a b, H a + H b ≤ H (a + b)) (hκ : κ.OnMovers T₂)
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hs : 0 ≤ s) (hl : 0 < l) {i : A} (hi : i ∈ coupled o) :
    κ.linkFactor params c (tileWeight l s) o σ i ≤ exp ((exp (2 * s) - 1) * D / l) := by
  let q := nextContact params ((Machine params A).next c o) σ
  let p := (c.pos i, q i)
  obtain ⟨t, ht, hk⟩ := hm.segment hH hκ hi
  have hh : (u : ℝ) * length p ≤ H t := by exact_mod_cast ht
  have hv : (length p : ℝ) * κ.survival params c o σ i ≤ D := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (u : ℝ))
    rw [← mul_assoc]
    exact (mul_le_mul hh hk (κ.survival_nonneg ..) (by positivity)).trans (hD t)
  have hz : 0 ≤ exp (2 * s) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  refine le_trans ?_ (add_one_le_exp _)
  rw [SiteLaw.linkFactor, add_comm, add_le_add_iff_right]
  refine (mul_le_mul_of_nonneg_right (chord hs hl p) (κ.survival_nonneg ..)).trans ?_
  refine le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hv hz) (by positivity))
  change _ * κ.survival params c o σ i ≤ _
  exact le_of_eq (by ring)

private theorem contact_product (hv : (Machine params A).valid c o = true)
    (hs : 0 ≤ s) (hl : 0 < l) :
    let P := ((contacts c.pos o).map (tileWeight l s)).prod
    0 ≤ P ∧ P ≤ exp (czCount o * (2 * s * contactLength params / l)) := by
  have he : czCount o = (contacts c.pos o).length := by
    cases o <;> simp [czCount, contacts, pulseLinks]
  have hh (p : Link) (hp : p ∈ contacts c.pos o) :
      tileWeight l s p ≤ exp (2 * s * contactLength params / l) := by
    have hx : (separated l p : ℝ) / (l : ℝ) ^ 2 ≤ contactLength params / (l : ℝ) :=
      (separation hl).2.trans (div_le_div_of_nonneg_right
        (Nat.cast_le.mpr (contacts_length hv hp)) (by positivity))
    apply exp_le_exp.mpr
    convert mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2 * s) using 1 <;> ring
  rw [he]
  generalize contacts c.pos o = E at hh ⊢
  induction E with
  | nil => simp
  | cons p E ih =>
    obtain ⟨h₁, h₂⟩ := ih fun q hq => hh q (List.mem_cons_of_mem _ hq)
    simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine ⟨mul_nonneg (exp_pos _).le h₁, ?_⟩
    rw [add_mul, one_mul, add_comm, exp_add]
    exact mul_le_mul (hh p (List.mem_cons_self ..)) h₂ h₁ (exp_pos _).le

/-- **Uniform price per CZ.** If `D` bounds coherent link length,
a gate pays its contact and at most two outgoing intervals. All
other operations contribute through the exposure, never the count. -/
theorem network_bound {tr : Trace (Machine params A)}
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u H) (hu : 0 < u)
    (hH : ∀ a b, H a + H b ≤ H (a + b)) (hκ : κ.OnMovers T₂)
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hs : 0 ≤ s) (hl : 0 < l) :
    κ.networkProduct params c (tileWeight l s) σ ≤
      exp ((σ.map czCount).sum * ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * D) /
        l)) := by
  induction σ generalizing c tr with
  | nil => simp [SiteLaw.networkProduct]
  | cons o r ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    have htail := ih hr' fun i => hm i.succ
    obtain ⟨h₁, hc⟩ := contact_product hv hs hl
    let F := κ.linkFactor params c (tileWeight l s) o r
    have hf (i : A) (_ : i ∈ coupled o) : 0 ≤ F i := by
      apply add_nonneg zero_le_one
      exact mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity)))
        (κ.survival_nonneg ..)
    have hw := Finset.prod_le_prod₀ hf fun i hi => linkFactor_bound hm hu hH hκ hD hs hl hi
    rw [prod_const, ← exp_natCast_mul, card_coupled hv, Nat.cast_mul, Nat.cast_ofNat] at hw
    have h₂ := Finset.prod_nonneg hf
    rw [SiteLaw.networkProduct]
    refine (mul_le_mul_of_nonneg_left htail (mul_nonneg h₁ h₂)).trans ?_
    have hh := mul_le_mul hc hw h₂ (exp_pos _).le
    refine (mul_le_mul_of_nonneg_right hh (exp_pos _).le).trans_eq ?_
    rw [← exp_add, ← exp_add, List.map_cons, List.sum_cons, Nat.cast_add]
    congr 1
    ring

end PhaseNoise

end AtomArray.Transport
