/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Cubic.GroupedWork
import FTQCLean.Machine.Transport.Adaptive.InstrumentRoute

/-!
# A single affine test bound on each resolved history

Extract a lower bound on the traffic across every light partition of
the actual outputs. Mean resource inequalities with different shapes
can then use the same witness without revisiting the test.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u w d : ℕ} {H : ℕ → ℕ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {C : StabCode δ} {G : J → Pauli δ}

/-- Each run has a crossing witness paying `z` bits per unit score
above the floor `ε`. The lower bound need not be integral. -/
def LinearDemand (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (f : Ω → δ ↪ A) (T : Result f I → ℝ) (X : Matrix (A → F2) I ℂ)
    (d : ℕ) (z ε : ℝ) : Prop :=
  let f' := fun t : List (Op A) × Ω => f t.2
  let P := Branch (κ.reference params) f' (record p.refineFlags []) c X
  let V := conditional (logged (fun _ => T))
  ∀ y σ R, P y σ R → Aligned params c σ R →
    ∀ tr, Schedule.run (Machine params A) c σ = some tr →
      ∃ j : ℕ, CutDemand (tr.finalConf.pos ∘ f' y.out) (wireNetwork params c σ R) d j ∧
        z * (V y - ε) ≤ (j : ℝ) * r

/-- Demand using the two group counts at the full cut exponent. -/
theorem grouped (p : Protocol params Ω r u H c) (κ : JointLaw A)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed 0 X)
    (hT : ∀ ω i, MatrixScore C (log 2) 1 (fun Y => T ⟨ω, i, Y⟩)) :
    p.LinearDemand κ f T X d ((C.numLogical - 8 * w : ℕ) : ℝ) (scoreFloor C.numLogical w) := by
  let k := C.numLogical
  unfold LinearDemand
  intro f' P V y σ R hy ha tr htr
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have hy' : V y ≤ 1 := by
    simpa only [pow_zero, div_one] using conditional_le (β := 0) hlog
      (T := logged (fun _ => T)) (fun z i => hT z.2 i) y
  refine grouped_demand hr hw' hy' ?_
  intro hv a ha'
  let m := (a : ℝ) / r
  let Z := ((a : ℝ) - 2 * w) * k / a / r
  have hZ : Z * (r * log 2) ≤ ((a : ℝ) - 2 * w) * C.numLogical * log 2 / a := by
    unfold Z k
    apply le_of_eq
    field_simp
  have hm : (a : ℝ) ≤ m * r := by unfold m; rw [div_mul_cancel₀ _ hr'.ne']
  have hh := (p.valid.recorded []).charge (κ.reference params) hX hr
    (T := logged (fun _ => T)) (fun z i => hT z.2 i)
    (fun _ _ _ => ScoreDemand.of_groups hlog hr hd hG hw ha' hZ
      (by unfold m; positivity : 0 < m) hm)
  simpa only [pow_zero, div_one] using hh y σ R hy hv ha tr htr

end AtomArray.Transport.PhaseNoise.Protocol
