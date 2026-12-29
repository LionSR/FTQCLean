/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.SiteCZ

/-!
# Joint gate and pulse cost

Contact positions occupy an integer lattice with at most one atom per
site. The schedule may have unlimited time for local gates, readout,
and motion. For a positive-rate, linear-distance code with fixed
coherence length, a successful extraction needs a product of gate
and pulse counts of order at least the square of its block length.
-/

open Finset Real

namespace AtomArray.Transport.PhaseNoise.SiteLaw

variable {A δ B J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {ν : Conf A → PhaseNoise A} {κ : SiteLaw A} {s D k : ℝ}
  {C : StabCode δ} {M : B → Pauli δ} {G : J → Pauli δ} {w d : ℕ}
  {g f : δ ↪ A} {a : A → F2} {r : List F2 → Outside f → B → F2}
  {F : List F2 → Outside f → Pauli δ}

/-- **Gate-pulse tradeoff at every admissible tilt.** One mean
coherent length bound suffices for arbitrarily long trajectories.
A reported syndrome and frame may use all terminal bits. -/
theorem Split.gate_pulse (K : κ.Split ν params)
    (hlk : κ.BoundedLinks params c D σ) (hD : 0 ≤ D)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hs : 0 ≤ s) (hs' : blockWidth (Fintype.card δ) d w * s ≤ log 2)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hk : 0 ≤ k)
    (hscore : exp k ≤ exp (survivingDemand (Fintype.card δ) C.numLogical d w 0 * s) *
      evolve ν params c σ (wordScore M g f a r F)) :
    k ^ 2 * d ≤ 36 * ((σ.map czCount).sum : ℝ) * (σ.map pulsing).sum * Fintype.card δ *
      (s * contactLength params + (exp (2 * s) - 1) * D) ^ 2 := by
  let pos := Conf.pos tr.finalConf ∘ f
  have hpos : Function.Injective pos := (run_spec hp hsep hr).1.comp f.injective
  obtain ⟨V, hV⟩ := κ.finite_traffic params c s σ
  let U := V ∪ univ.image pos
  have hu : sites pos U = univ := by
    ext i
    exact iff_of_true (mem_sites.mpr (mem_union_right _ (mem_image_of_mem _ (mem_univ i))))
      (mem_univ _)
  have hwk := K.requires hr hs hs' hM hd (by omega) hG hw hscore U
  have h₁ := κ.traffic_mono params c hs σ
  have h₂ := perAtom_nonneg params hs hD
  have hc := hwk.work_bound hd' hpos h₁ hk
    (mul_nonneg (Nat.cast_nonneg _) h₂) (hlk.local_work hr hp hsep hs hD)
    hu (hV U subset_union_left)
  refine hc.trans ((mul_le_mul_of_nonneg_left (hlk.total hr hs) (by positivity)).trans_eq ?_)
  unfold perAtom slope
  ring

private theorem price_le (params : Params) (hD : 0 ≤ D) (hs : 0 ≤ s) (hs' : 2 * s ≤ log 2) :
    (s * contactLength params + (exp (2 * s) - 1) * D) ^ 2 ≤
      s ^ 2 * (contactLength params + 3 * D) ^ 2 := by
  have he : 0 ≤ exp (2 * s) - 1 := sub_nonneg.mpr (one_le_exp_iff.mpr (by positivity))
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity)
    (by linarith only [mul_le_mul_of_nonneg_right (exp_small hs hs') hD]) _

/-- If the joint budget can meet an incidence demand of at most `k`,
every further deficit of `m` costs one bit of score. -/
theorem Split.gate_pulse_score (K : κ.Split ν params)
    (hlk : κ.BoundedLinks params c D σ) (hD : 0 ≤ D)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hk' : 0 ≤ k)
    (hbudget : 36 * ((σ.map czCount).sum : ℝ) * (σ.map pulsing).sum * Fintype.card δ *
      (contactLength params + 3 * D) ^ 2 ≤ k ^ 2 * d)
    (g f : δ ↪ A) (a : A → F2) (r : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    evolve ν params c σ (wordScore M g f a r F) ≤
      exp ((k - survivingDemand (Fintype.card δ) C.numLogical d w 0) *
        (log 2 / blockWidth (Fintype.card δ) d w)) := by
  let m := blockWidth (Fintype.card δ) d w
  let R := survivingDemand (Fintype.card δ) C.numLogical d w 0
  let s := log 2 / m
  have hw' : 3 ≤ m := width_pos hd hd' hk hG hw
  have hm : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  have hs : 0 < s := div_pos (log_pos (by norm_num)) hm
  have heq : (m : ℝ) * s = log 2 := mul_div_cancel₀ _ hm.ne'
  have hlog : 2 * s ≤ log 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast (show 2 ≤ m by omega) : 2 ≤ (m : ℝ))
      hs.le).trans_eq heq
  let S := evolve ν params c σ (wordScore M g f a r F)
  by_contra! h
  have hS : 0 < S := (exp_pos _).trans h
  let x := R * s + log S
  have hx : k * s < x := by
    have h' : exp ((k - R) * s) < S := h
    rw [← lt_log_iff_exp_lt hS] at h'
    unfold x
    linarith only [h']
  have hx' := mul_nonneg hk' hs.le
  have hscore : exp x ≤ exp (R * s) * S := by
    unfold x
    rw [exp_add, exp_log hS]
  have ht := K.gate_pulse hlk hD hr hp hsep hs.le heq.le hM hd hd' hG hw
    (hx'.trans hx.le) hscore
  have ht' := ht.trans (mul_le_mul_of_nonneg_left (price_le params hD hs.le hlog)
    (by positivity))
  have hd₀ : 0 < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
  have hlt := mul_lt_mul_of_pos_right (pow_lt_pow_left₀ hx hx' (by decide : 2 ≠ 0)) hd₀
  linarith only [hlt, ht', mul_le_mul_of_nonneg_right hbudget (sq_nonneg s)]

/-- **Pulse strong converse.** At fixed coherence length, the threshold
for the number of nonempty matchings is proportional to
`k √(d/(n N))` for `N` atoms. For good codes this is order `n/√N`,
including regimes with superlinear space. -/
theorem Split.below_pulse_threshold (K : κ.Split ν params)
    (hlk : κ.BoundedLinks params c D σ) (hD : 0 ≤ D)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w)
    (hbudget : 72 * (Fintype.card A : ℝ) * Fintype.card δ *
      ((σ.map pulsing).sum : ℝ) ^ 2 * (contactLength params + 3 * D) ^ 2 ≤
        (C.numLogical : ℝ) ^ 2 * d)
    (g f : δ ↪ A) (a : A → F2) (r : List F2 → Outside f → B → F2)
    (F : List F2 → Outside f → Pauli δ) :
    evolve ν params c σ (wordScore M g f a r F) ≤
      exp (-(C.numLogical / (2 * (blockWidth (Fintype.card δ) d w : ℝ)) * log 2)) := by
  have hi : 2 * ((σ.map czCount).sum : ℝ) ≤ Fintype.card A * ((σ.map pulsing).sum : ℝ) := by
    exact_mod_cast gate_count_le_pulses hr
  have hb : 36 * ((σ.map czCount).sum : ℝ) * (σ.map pulsing).sum * Fintype.card δ *
      (contactLength params + 3 * D) ^ 2 ≤ (C.numLogical / (2 : ℝ)) ^ 2 * d := by
    linarith only [hbudget, mul_le_mul_of_nonneg_right hi
      (by positivity : 0 ≤ ((σ.map pulsing).sum : ℝ) * Fintype.card δ *
        (contactLength params + 3 * D) ^ 2)]
  refine (K.gate_pulse_score hlk hD hr hp hsep hM hd hd' hk hG hw (by positivity)
    hb g f a r F).trans (exp_le_exp.mpr ?_)
  have hh : (C.numLogical : ℝ) ≤ survivingDemand (Fintype.card δ) C.numLogical d w 0 := by
    exact_mod_cast surviving_lower (k := C.numLogical) (width_pos hd hd' hk hG hw)
  have hs : 0 ≤ log 2 / (blockWidth (Fintype.card δ) d w : ℝ) :=
    div_nonneg (log_nonneg (by norm_num)) (Nat.cast_nonneg _)
  refine (mul_le_mul_of_nonneg_right (sub_le_sub le_rfl hh) hs).trans_eq ?_
  ring

end AtomArray.Transport.PhaseNoise.SiteLaw
