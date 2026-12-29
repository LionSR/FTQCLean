/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CoherentLength

/-!
# Entangling-gate count without a space or time budget

For a checked schedule the score has an exponentially small upper
bound when there are too few individual CZs. The physical assumptions
are a motion cap, finite coherence length and distinct final data sites.
Dephasing need only occur on sites whose positions change.
No assumption on separation of intermediate sites enters the result.
The measured checks and the sparse generating family can be different.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise

variable {A δ B J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : Conf A → PhaseNoise A} {κ : SiteLaw A} {T₂ D s : ℝ} {H : ℕ → ℕ}
  {C : StabCode δ} {M : B → Pauli δ} {G : J → Pauli δ} {w d l u v e : ℕ}

/-- **Entangling-gate converse.** Any tilt satisfying `0 ≤ m s ≤ log 2`
can be used, where `m` is the effective block width. In particular, the
constant per gate approaches `2 (contactLength + 2 D)` after division
of the exponent by `s` and multiplication by `l` at small positive tilt. -/
theorem SiteLaw.Split.cz_limit (K : κ.Split ν params) (hκ : κ.OnMovers T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u H) (hu : 0 < u)
    (hH : ∀ a b, H a + H b ≤ H (a + b))
    (hD : ∀ t : ℕ, H t * exp (-(t / T₂)) ≤ u * D)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (hs : 0 ≤ s) (hs' : blockWidth (Fintype.card δ) d w * s ≤ log 2)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    evolve ν params c σ (wordScore M g f a r F) ≤
      exp ((σ.map czCount).sum * ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * D) /
        l) - survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) := by
  rw [exp_sub, le_div_iff₀ (exp_pos _), mul_comm]
  exact (K.network_tiles hr hM hd hG hw hl hl' hs hs' g f hp a r F).trans
    (network_bound hr hm hu hH hκ hD hs hl)

/-- Power-law motion. Dephasing only on moves suffices, even when other
layers have arbitrary spatially correlated phase errors. -/
theorem SiteLaw.Split.power_limit (K : κ.Split ν params) (hκ : κ.OnMovers T₂)
    (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (hs : 0 ≤ s) (hs' : blockWidth (Fintype.card δ) d w * s ≤ log 2)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    evolve ν params c σ (wordScore M g f a r F) ≤
      exp ((σ.map czCount).sum *
        ((2 * s * contactLength params + 2 * (exp (2 * s) - 1) * coherentLength u v e T₂) / l)
        - survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) := by
  have hH (x y : ℕ) : v * x ^ e + v * y ^ e ≤ v * (x + y) ^ e := by
    rw [← mul_add]
    exact Nat.mul_le_mul_left _ (pow_add_pow_le (Nat.zero_le _) (Nat.zero_le _) he.ne')
  exact K.cz_limit hκ hr hm hu hH
    (power_envelope hu he hT) hM hd hG hw hl hl' hs hs' g f hp a r F

private theorem exp_small (hs : 0 ≤ s) (h : 2 * s ≤ log 2) :
    exp (2 * s) - 1 ≤ 3 * s := by
  let a := 2 * s / log 2
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ha : 0 ≤ a := by unfold a; positivity
  have ha' : a ≤ 1 := (div_le_one hlog).mpr h
  have ht := convexOn_exp.2 (Set.mem_univ (log 2)) (Set.mem_univ 0) ha
    (sub_nonneg.mpr ha') (by ring)
  have he : a * log 2 = 2 * s := div_mul_cancel₀ _ hlog.ne'
  rw [smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul, he, mul_zero, add_zero, exp_zero,
    exp_log (by norm_num)] at ht
  have hu : a ≤ 3 * s := by
    apply (div_le_iff₀ hlog).mpr
    linarith only [mul_le_mul_of_nonneg_right log_two_gt_d9.le hs, hs]
  linarith only [ht, hu]

private theorem cost_exponent {x D m k g l t : ℝ}
    (hD : 0 ≤ D) (hm : 2 ≤ m) (hg : 0 ≤ g) (hl : 0 < l)
    (h : 2 * g * (x + 3 * D) + m * t * l ≤ k * l) :
    let s := log 2 / m
    g * ((2 * s * x + 2 * (exp (2 * s) - 1) * D) / l) - k * s ≤ -(t * log 2) := by
  intro s
  have hm' : 0 < m := by linarith
  have hs : 0 ≤ s := div_nonneg (log_nonneg (by norm_num)) hm'.le
  have he : m * s = log 2 := mul_div_cancel₀ _ hm'.ne'
  have ht := exp_small hs ((mul_le_mul_of_nonneg_right hm hs).trans_eq he)
  have hp : 2 * s * x + 2 * (exp (2 * s) - 1) * D ≤ 2 * s * (x + 3 * D) := by
    linarith only [mul_le_mul_of_nonneg_right ht hD]
  refine (sub_le_sub (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hp hl.le) hg) le_rfl).trans ?_
  rw [← mul_div_assoc, sub_le_iff_le_add, div_le_iff₀ hl, ← he]
  linarith only [mul_le_mul_of_nonneg_right h hs]

omit [DecidableEq δ] in
private theorem width_pos (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w) :
    3 ≤ blockWidth (Fintype.card δ) d w := by
  refine le_min ?_ (le_max_of_le_right ((Nat.le_div_iff_mul_le (by omega : 0 < d)).mpr ?_))
  · by_contra! h
    have hd₂ : C.DistGE 2 := fun P hp hP => hd P hp (lt_of_lt_of_le hP hd')
    have hi := hG.weight_rate hd₂ (w := 2) (fun j => (hw j).trans (by omega))
    norm_num at hi
    omega
  · obtain ⟨d', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0)
    have h := StabCode.singleton_bound hk hd
    omega

/-- For every deficit of `m·l` in the weighted budget, even the
corrected syndrome score is reduced by a factor of two. -/
theorem SiteLaw.Split.few_cz_failure (K : κ.Split ν params) (hκ : κ.OnMovers T₂)
    (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hmoves : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    {t : ℝ} (hcost : 2 * ((σ.map czCount).sum : ℝ) *
        (contactLength params + 3 * coherentLength u v e T₂) +
      blockWidth (Fintype.card δ) d w * t * l ≤
      survivingDemand (Fintype.card δ) C.numLogical d w 0 * (l : ℝ)) :
    evolve ν params c σ (wordScore M g f a r F) ≤ exp (-(t * log 2)) := by
  let m := blockWidth (Fintype.card δ) d w
  have hl₂ : 0 < l ^ 2 := by positivity
  have hm₃ : 3 ≤ m := width_pos hd (by omega) hk hG hw
  have hm : 2 ≤ (m : ℝ) := by exact_mod_cast (show 2 ≤ m by omega)
  have hm' : 0 < (m : ℝ) := by linarith
  let s := log 2 / m
  have hs : 0 ≤ s := div_nonneg (log_nonneg (by norm_num)) hm'.le
  have heq : (m : ℝ) * s = log 2 := mul_div_cancel₀ _ hm'.ne'
  exact (K.power_limit hκ hT hr hmoves hu he hM hd hG hw hl hl' hs heq.le g f hp a r F).trans
    (exp_le_exp.mpr (cost_exponent (by unfold coherentLength; positivity) hm
      (by positivity) (by positivity) hcost))

/-- **Exponential strong converse.** The threshold is proportional
to `k·l`. The exponent is linear in `k` whenever either generator
weight or `n/d` stays bounded. No bound on ancillary atoms is needed. -/
theorem SiteLaw.Split.below_cz_threshold (K : κ.Split ν params) (hκ : κ.OnMovers T₂)
    (hT : 0 < T₂)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hm : MovesWithin params c σ u (fun t => v * t ^ e)) (hu : 0 < u) (he : 0 < e)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w) (hl : 0 < l) (hl' : l ^ 2 < d)
    (g f : δ ↪ A) (hp : Function.Injective (Conf.pos tr.finalConf ∘ f))
    (a : A → F2) (r : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (hcost : 4 * ((σ.map czCount).sum : ℝ) *
      (contactLength params + 3 * coherentLength u v e T₂) ≤ C.numLogical * (l : ℝ)) :
    evolve ν params c σ (wordScore M g f a r F) ≤
      exp (-(C.numLogical / (2 * (blockWidth (Fintype.card δ) d w : ℝ)) * log 2)) := by
  apply K.few_cz_failure hκ hT hr hm hu he hM hd hk hG hw hl hl' g f hp a r F
  let m := blockWidth (Fintype.card δ) d w
  have hl₂ : 0 < l ^ 2 := by positivity
  have hm₃ : 3 ≤ m := width_pos hd (by omega) hk hG hw
  have hk' : C.numLogical ≤ survivingDemand (Fintype.card δ) C.numLogical d w 0 := by
    change _ ≤ (m * C.numLogical + (m - 2) - 1) / (m - 2) - m * 0
    rw [mul_zero, Nat.sub_zero, Nat.le_div_iff_mul_le (by omega : 0 < m - 2), mul_comm]
    have h := Nat.mul_le_mul_right C.numLogical (Nat.sub_le m 2)
    omega
  have he : (m : ℝ) * (C.numLogical / (2 * (m : ℝ))) = C.numLogical / (2 : ℝ) := by
    have hm' : 0 < m := by omega
    field_simp
  rw [he]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (Nat.cast_le.mpr hk' : (C.numLogical : ℝ) ≤ _) (Nat.cast_nonneg l))
  linarith only [hcost]

end AtomArray.Transport.PhaseNoise
