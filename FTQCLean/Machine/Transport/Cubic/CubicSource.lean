/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.CubicScale
import FTQCLean.Machine.Transport.Cubic.LaunchWork

/-!
# Charging nontrivial links to the pulse that produced them

Each gate contributes one contact and at most two nontrivial wires.
A contact uses one of the endpoints as source. Its unit charge can be
split equally, while its extra spatial weight is counted at both sites.
-/

open Finset Real AtomArray.Transport.MaskedLayer

namespace AtomArray.Transport.PhaseNoise.Feedback

open Cubic

variable {A : Type} [Fintype A] [DecidableEq A] {params : Params}
  {c : Conf A} {σ : List (Op A)} {tr : Trace (Machine params A)}
  {o : Op A} {χ : Point → ℝ}

private theorem contact_source (hv : (Machine params A).valid c o = true)
    (hn : ∀ p, 0 ≤ χ p) :
    ((contacts c.pos o).map (source (fun p => 1 + χ p))).sum ≤
      ∑ i ∈ coupled o, (1 / 2 + χ (c.pos i)) := by
  rw [← charge_contacts hv (fun p => 1 / 2 + χ p)]
  refine List.sum_le_sum fun e _ => ?_
  unfold source
  split <;> linarith only [hn e.1, hn e.2]

private theorem outgoing_source (hn : ∀ p, 0 ≤ χ p)
    (params : Params) (c : Conf A) (o : Op A) (σ : List (Op A))
    (B : MaskedLayer A) (R : List (MaskedLayer A)) :
    let p := nextContact params c (o :: σ)
    let q := nextContact params ((Machine params A).next c o) σ
    ((moveLinks p (intactEnd B R p q)).map (source (fun p => 1 + χ p))).sum ≤
      ∑ i ∈ coupled o, (1 + χ (c.pos i)) := by
  intro p q
  rw [moveLinks, List.map_map, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset,
    ← univ_inter (coupled o), ← filter_mem_eq_inter, sum_filter]
  refine sum_le_sum fun i _ => ?_
  change source _ (p i, intactEnd B R p q i) ≤ _
  by_cases hi : i ∈ coupled o
  · simp only [source, p, nextContact, hi, ↓reduceIte]
    split <;> linarith only [hn (c.pos i)]
  simp [source, intactEnd, p, nextContact, hi, q]

private theorem charge_sources (hr : Schedule.run (Machine params A) c σ = some tr)
    (hn : ∀ p, 0 ≤ χ p) (R : List (MaskedLayer A)) :
    ((wireNetwork params c σ R).map (source (fun p => 1 + χ p))).sum ≤
      launches params (fun p => 1 / 2 + χ p) c σ +
        launches params (fun p => 1 + χ p) c σ := by
  induction σ generalizing c tr R with
  | nil => simp [wireNetwork, launches]
  | cons o σ ih =>
    obtain ⟨hv, tr', hr', _⟩ := Schedule.run_cons_eq_some hr
    cases R with
    | nil =>
      simp only [wireNetwork, List.map_nil, List.sum_nil]
      exact add_nonneg (launches_nonneg params (fun p => by linarith only [hn p]) _ _)
        (launches_nonneg params (fun p => by linarith only [hn p]) _ _)
    | cons B R =>
      simp only [wireNetwork, List.map_append, List.sum_append, launches]
      have h := outgoing_source hn params c o σ B R
      dsimp only at h
      linarith only [contact_source hv hn, h, ih hr' R]

/-- The uniform charge counts at most three links per gate. Each
additional spatial weight appears at most twice per paired site. -/
theorem source_bound (hr : Schedule.run (Machine params A) c σ = some tr)
    (hn : ∀ p, 0 ≤ χ p) (R : List (MaskedLayer A)) :
    ((wireNetwork params c σ R).map (source (fun p => 1 + χ p))).sum ≤
      3 * (σ.map czCount).sum + 2 * launches params χ c σ := by
  refine (charge_sources hr hn R).trans_eq ?_
  rw [launches_add params (fun _ => 1 / 2) χ, launches_add params (fun _ => 1) χ,
    launches_const hr, launches_const hr]
  ring

end AtomArray.Transport.PhaseNoise.Feedback
