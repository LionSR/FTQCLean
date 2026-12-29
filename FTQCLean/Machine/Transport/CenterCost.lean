/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.HistoryLaw

/-!
# Selecting a center after the experiment

For a center `p`, let `X` be the exponential of its transport surplus
and `b` its predictable log charge. Then `X - 1 + b` is nonnegative,
with mean at most the mean charge. Summing these excesses gives one
upper bound for every center. Its expectation is controlled by the total
charge of the gates, independently of the number of possible outputs.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω : Type} [Fintype A] [DecidableEq A] {params : Params} {c : Conf A}
  {κ : SiteLaw A} {ν : Conf A → PhaseNoise A} {K : κ.Split ν params} {prog : Feedback A Ω}
  {T₂ D : ℝ} {u B : ℕ} {H : ℕ → ℕ}

/-- Every path ends in a finite set of sites. Its cardinality will not
enter the estimate. -/
theorem finite_outputs (K : κ.Split ν params) (c : Conf A) (prog : Feedback A Ω) :
    ∃ U : Finset Point, ∀ ω σ R r, Path K c prog ω σ R r →
      ∀ tr : Trace (Machine params A), Schedule.run (Machine params A) c σ = some tr →
        ∀ i, Conf.pos tr.finalConf i ∈ U := by
  classical
  induction prog generalizing c with
  | stop ω =>
    refine ⟨univ.image c.pos, fun _ _ _ _ hpath tr hr i => ?_⟩
    cases hpath
    cases hr
    exact mem_image_of_mem _ (mem_univ _)
  | act o next ih =>
    let d := (Machine params A).next c o
    choose V hV using fun j r => ih j r d
    refine ⟨univ.biUnion (fun j =>
      univ.biUnion (fun a : Fin (K.layer c o j).gates.numMeas → F2 => V j (List.ofFn a))), ?_⟩
    intro ω σ R r hpath tr hr i
    cases hpath with
    | act j a tail =>
      obtain ⟨hv, tr', hr', rfl⟩ := Schedule.run_cons_eq_some hr
      exact mem_biUnion.mpr ⟨j, mem_univ _, mem_biUnion.mpr
        ⟨a, mem_univ _, hV j _ _ _ _ _ tail tr' hr' i⟩⟩

private noncomputable def expense (params : Params) (c : Conf A)
    (a : Point → ℝ) : Statistic A Ω := fun _ σ _ _ => launches params a c σ

private noncomputable def excess (params : Params) (D : ℝ) (c : Conf A)
    (a : Point → ℝ) : Statistic A Ω :=
  (fun _ σ R _ => exp (log 2 * surplus params D a c σ R)) - (fun _ _ _ _ => 1) +
    (log 2 * transportRange params D) • expense params c a

private theorem excess_nonneg (params : Params) (D : ℝ) (c : Conf A)
    (a : Point → ℝ) (ha : ∀ p, 0 ≤ a p) (ω : Ω) (σ : List (Op A)) (R : List (MaskedLayer A))
    (r : List F2) : 0 ≤ excess params D c a ω σ R r := by
  have he := add_one_le_exp (log 2 * surplus params D a c σ R)
  have h₀ : 0 ≤ ((wireNetwork params c σ R).map (clipped a)).sum := by
    apply List.sum_nonneg
    intro z hz
    obtain ⟨e, _, rfl⟩ := List.mem_map.mp hz
    exact clipped_nonneg ha e
  simp only [excess, expense, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, surplus]
    at he ⊢
  linarith only [he, mul_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2)) h₀]

private theorem excess_mean (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (a : Point → ℝ) (ha : ∀ p, 0 ≤ a p) (x : A → F2) :
    mean K c prog x (excess params D c a) ≤
      log 2 * transportRange params D * mean K c prog x (expense params c a) := by
  rw [excess, map_add, map_sub, mean_const, map_smul, smul_eq_mul]
  refine add_le_of_nonpos_left (sub_nonpos.mpr ?_)
  exact spatial_moment hl hk hu hH hD hD' ha (log_nonneg (by norm_num)) le_rfl x

/-- A common upper bound for a posteriori choices of the center in `U`. -/
noncomputable def envelope (params : Params) (D : ℝ) (c : Conf A) (U : Finset Point)
    (t : ℕ) : Statistic A Ω :=
  (fun _ _ _ _ => 1) + ∑ p ∈ U, excess params D c (radial t p)

theorem envelope_ge_one (params : Params) (D : ℝ) (c : Conf A) (U : Finset Point)
    (t : ℕ) (ω : Ω) (σ : List (Op A)) (R : List (MaskedLayer A)) (r : List F2) :
    1 ≤ envelope params D c U t ω σ R r := by
  simp only [envelope, Pi.add_apply, Finset.sum_apply]
  exact le_add_of_nonneg_right (sum_nonneg fun p _ =>
    excess_nonneg params D c _ (radial_nonneg t p) ω σ R r)

theorem envelope_ge (params : Params) (hD : 0 ≤ D) (c : Conf A)
    {U : Finset Point} {p : Point} (hp : p ∈ U)
    (t : ℕ) (ω : Ω) (σ : List (Op A)) (R : List (MaskedLayer A)) (r : List F2) :
    exp (log 2 * surplus params D (radial t p) c σ R) ≤ envelope params D c U t ω σ R r := by
  simp only [envelope, Pi.add_apply, Finset.sum_apply]
  refine le_trans ?_ (add_le_add le_rfl (single_le_sum (f := fun z =>
    excess params D c (radial t z) ω σ R r)
      (fun z _ => excess_nonneg params D c _ (radial_nonneg t z) ω σ R r) hp))
  simp only [excess, expense, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  linarith only [mul_nonneg (mul_nonneg (log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    (range_nonneg params hD)) (launches_nonneg params (radial_nonneg t p) c σ)]

/-- The cost of maximizing over candidate centers grows linearly with
the gate budget and radius, even in an unbounded plane. -/
theorem envelope_mean (hl : Legal K u H c prog)
    (hk : κ.OnMovers T₂) (hu : 0 < u) (hH : ∀ i j, H i + H j ≤ H (i + j))
    (hD : ∀ j : ℕ, H j * exp (-(j / T₂)) ≤ u * D) (hD' : 0 ≤ D)
    (hB : ∀ ω σ R r, Path K c prog ω σ R r → (σ.map czCount).sum ≤ B)
    (x : A → F2) (U : Finset Point) (t : ℕ) :
    mean K c prog x (envelope params D c U t) ≤
      1 + log 2 * transportRange params D * (16 * B * ((2 : ℝ) ^ t - 1)) := by
  rw [envelope, map_add, mean_const, map_sum]
  refine add_le_add le_rfl ((sum_le_sum fun p _ =>
    excess_mean hl hk hu hH hD hD' _ (radial_nonneg t p) x).trans ?_)
  rw [← mul_sum, ← map_sum]
  refine mul_le_mul_of_nonneg_left (mean_le_const ?_)
    (mul_nonneg (log_nonneg (by norm_num)) (range_nonneg params hD'))
  intro ω σ R r hpath
  obtain ⟨tr, hr⟩ := hpath.run hl
  simp only [Finset.sum_apply, expense]
  refine (launches_centers hr U t).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hB ω σ R r hpath)) (by norm_num)) ?_)
  exact sub_nonneg.mpr (one_le_pow₀ (by norm_num))

end AtomArray.Transport.PhaseNoise.Feedback
