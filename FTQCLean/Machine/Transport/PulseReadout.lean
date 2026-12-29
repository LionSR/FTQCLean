/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.PulseThreshold

/-!
# Tests below the pulse threshold

The first test is reference-assisted syndrome extraction with a Pauli
frame. The second asks for a state in the entire coherent error ball on
a computational basis input. Both scores include all heralding losses.
The controller can use all masks, measurement results and outside bits.
-/

open Real Finset KrausFamily

namespace AtomArray.Transport.PhaseNoise.Feedback

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {prog : Feedback A Ω} {ok : Ω → Prop}
  {C : StabCode δ} {M : I → Pauli δ} {u v e d P : ℕ} {T₂ : ℝ}

/-- **Operational adaptive pulse converse.** For positive rate and
relative distance, fixed physical parameters and polynomially many
atoms, both probabilities are exponentially small in the block length
below a constant times `n / sqrt N` nonempty pulses. The coherent
test allows a linear error radius in this regime. The concrete law
`SiteLaw.movingOnly` gives all stationary atoms perfect memory. -/
theorem pulse_tests (hT : 0 < T₂) (hκ : κ.OnMovers T₂)
    (hl : Legal K u (fun t => v * t ^ e) c prog) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hd : C.DistGE d) (hd' : 2 ≤ d) (hk : 0 < C.numLogical) (hM : C.IsGeneratedBy M)
    (hP : ∀ ω σ R s, Path K c prog ω σ R s → ok ω → (σ.map pulsing).sum ≤ P)
    (h : BelowThreshold params (coherentLength u v e T₂)
      (Fintype.card A) (Fintype.card δ) C.numLogical d P)
    (g : δ ↪ A) (f : Ω → δ ↪ A) (a : A → F2)
    (report : ∀ ω, List F2 → Outside (f ω) → I → F2)
    (F : ∀ ω, List F2 → Outside (f ω) → Pauli δ) :
    let n : ℝ := Fintype.card δ
    let k : ℝ := C.numLogical
    let b := placementFactor (Fintype.card A) (Fintype.card δ) C.numLogical d
    accepted K c prog ok (extractionTest M g f a report F) ≤
      b * exp (-(k * d / (16 * n) * log 2)) ∧
    ∀ (x : δ → F2) (r : ℕ), r * log (192 * n ^ 2 / (k * d)) ≤ k * d / (96 * n) →
      accepted K c prog ok (observe g f a F fun J => J.errorProbability C r x) ≤
        b * exp (-(k * d / (64 * n))) := by
  intro n k b
  have hh := pulse_deficit (f := f) hl hκ hu (travel_power_add v he) (power_envelope hu he hT)
    (by unfold coherentLength; positivity) hp hsep hd hd' hk hP h
  have hb : 1 ≤ b := factor_ge ..
  have hb' := zero_lt_one.trans_le hb
  constructor
  · refine (hh.extraction hM g a report F).trans_eq ?_
    change exp (-((k * d / (16 * n) - log b / log 2) * log 2)) = _
    rw [sub_mul, div_mul_cancel₀ _ (log_pos (by norm_num : (1 : ℝ) < 2)).ne',
      neg_sub, sub_eq_add_neg, exp_add, exp_log hb']
  intro x r hr
  have hw : ∀ i, (M i).support.card ≤ Fintype.card δ := fun _ => card_le_univ _
  have h₀ := ((hh.ball hM hw r g a F x).rescale hb).distance_cost hd hd' hk
    (by norm_num : (1 : ℝ) ≤ 16) rfl (by norm_num; exact hr)
  rw [← inv_mul_le_iff₀ hb']
  norm_num at h₀ ⊢
  exact h₀

end AtomArray.Transport.PhaseNoise.Feedback
