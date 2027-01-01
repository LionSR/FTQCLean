/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Spatial.CutSlack
import FTQCLean.Machine.Transport.Dephasing.Noisy
import FTQCLean.Codes.Quantum.ExtractionLimits.CutScore

/-!
# Space and transport for noisy framed syndrome extraction

The free classical computer may read every measured and discarded bit,
choose a reported syndrome and specify the full Pauli correction.
There is no constraint on record length. Each spatial cut pays for the
same score, even though the code input columns and accepted outcomes
that certify the bound may differ from one cut to the next.
-/

open Finset

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {M : B → Pauli δ} {C : StabCode δ} {η : ℝ}
  {ν : PhaseNoise A} {g f : δ ↪ A} {a : A → F2} {t d : ℕ}
  {s : List F2 → Outside f → B → F2} {F : List F2 → Outside f → Pauli δ}

/-- A score bound at each cut of a checked trajectory, including under
spatially correlated phase patterns. -/
theorem PhaseNoise.cut_score (ν : PhaseNoise A)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ)
    (U : Finset Point) :
    2 ^ C.cutEbits (sites (Conf.pos tr.finalConf ∘ f) U) *
      ν.average params c σ (wordScore M g f a s F) ≤ 2 ^ crossings (links params c σ) U := by
  obtain ⟨m, hm, _, hx, h⟩ := ν.realized_with_links hr (wordScore M g f a s F)
  refine (mul_le_mul_of_nonneg_left hx (by positivity)).trans ?_
  apply (dataFamily_isTP hm.hermitian g f a).cut_score hM
  exact fun i x => ((h hp hsep i.1.val).dataColumn g f a (pad f i.2) x) U

/-- A threshold on one observable statistic gives simultaneous control
of the missing ebits on all spatial cuts. -/
theorem PhaseNoise.cut_slack (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hη : 1 < 2 ^ (t + 1) * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    CutSlack (Conf.pos tr.finalConf ∘ f) (links params c σ) C t := by
  intro U
  by_contra! he
  have h := ν.cut_score hp hsep hr hM g f a s F U
  have hn : 0 ≤ η := nonneg_of_mul_nonneg_right (zero_lt_one.trans hη).le (by positivity)
  refine h.not_gt ?_
  calc
    _ < 2 ^ crossings (links params c σ) U * (2 ^ (t + 1) * η) :=
      lt_mul_of_one_lt_right (by positivity) hη
    _ ≤ _ := by
      rw [← mul_assoc, ← pow_add]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega)) hs hn (by positivity)

/-- Distance-only effective dimension after paying for approximation.
For score strictly above one half one can take `t = 0`. -/
noncomputable def retained (C : StabCode δ) (d t : ℕ) : ℕ :=
  C.numLogical - max 1 (2 * Fintype.card δ / d) * t

/-- **Space versus parallel displacement.** A free Pauli frame,
arbitrarily many measurements, hidden phase noise and different input
and output carriers are all permitted simultaneously. -/
theorem framed_budget (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hη : 1 < 2 ^ (t + 1) * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    retained C d t ^ 2 * d ≤
      108 * Fintype.card δ * Fintype.card A * budget params c σ ^ 2 := by
  obtain ⟨hf, hb, _⟩ := run_spec hp hsep hr
  have h := PhaseNoise.cut_slack hp hsep hr hM hη hs
  exact hb.cut_budget (h.demand hd (by omega)) hd' (hf.comp f.injective)

/-- **Low-weight tradeoff.** The generating family witnessing low weight
may differ from the one the machine is asked to measure. The number of
colors `b` can be optimized separately for each target score. -/
theorem low_weight_budget {J : Type*} {G : J → Pauli δ} {b w : ℕ}
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : Schedule.run (Machine params A) c σ = some tr)
    (hM : C.IsGeneratedBy M) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hb : 0 < b)
    (hη : 1 < 2 ^ (t + 1) * η)
    (hs : η ≤ ν.average params c σ (wordScore M g f a s F)) :
    (((b - 2 * w) * C.numLogical + b - 1) / b - b * t) ^ 2 * d ≤
      108 * Fintype.card δ * Fintype.card A * budget params c σ ^ 2 := by
  obtain ⟨hf, hc, _⟩ := run_spec hp hsep hr
  have h := PhaseNoise.cut_slack hp hsep hr hM hη hs
  exact hc.cut_budget (h.low_weight hd hG hw hb) hd' (hf.comp f.injective)

end AtomArray.Transport
