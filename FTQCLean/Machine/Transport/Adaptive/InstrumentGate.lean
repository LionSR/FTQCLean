/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentTime
import FTQCLean.Machine.Transport.Trial.Gate

/-!
# Logical-rate suppression below a gate budget

A low-weight generating family allows many disjoint light regions to
share the penalty for a small score. It is immaterial how many different
carriers the controller might choose or how deep its rejected paths are.
The only count in this estimate is the number of pair operations.
-/

open Finset Matrix Real ManyBody
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e L l w : ℕ} {H : ℕ → ℕ}
  {f : Ω → δ ↪ A} {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {η Z x T₂ m : ℝ}

/-- Charge only successful paths in a bounded-weight code experiment.
The passive classical log handles pulses, pair gates and other costs
in the same way. -/
theorem Valid.sparse_cost (hv : Valid params r u H c p) (κ : JointLaw A)
    (cost : Op A → ℕ) (L : ℕ)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hm : 0 < m) (hm' : 4 * w ≤ m * r)
    (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩)) :
    let K := κ.reference params
    let g := fun z : List (Op A) × Ω => f z.2
    let V := conditional (early cost L T)
    let P := Branch K g (record p []) c X
    Trial K u H V c P (byCost cost κ params f T L p c X) ∧
    Trial.Demands params c P V (fun y => g y.out) d Z (2 ^ β / x) m ∧
    ∀ y σ R, P y σ R → 0 < V y → (σ.map cost).sum ≤ L := by
  intro K g V P
  have ht (z : List (Op A) × Ω) (a : Outside (g z)) :
      MatrixScore C η x (fun Y => early cost L T ⟨z, a, Y⟩) :=
    (hT z.2 a).accept ((z.1.map cost).sum ≤ L)
  refine ⟨(hv.recorded []).trial K ?_ hx,
    (hv.recorded []).charge K hX hr ht (fun _ _ _ =>
      ScoreDemand.of_weight hη hr hd hG hw hw' hZ hm hm'), ?_⟩
  · rintro ⟨ω, a, Y⟩ rfl
    exact (ht ω a).zero
  intro y σ R hy hy'
  exact hy.cost_le (T := T) (lt_of_not_ge fun h =>
    hy'.not_ge (div_nonpos_of_nonpos_of_nonneg h (sq_nonneg _)))

/-- **Early success versus pair gates.** With one ebit per gate and
a perfect extraction test one may set `Z = k/2` and `m = 4w`, giving
an exponent linear in the number of logical qubits at fixed weight
and a threshold proportional to `k √d` at fixed coherent range. -/
theorem Valid.byGate_le (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hm : 2 ≤ m) (hm' : 4 * w ≤ m * r)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hl : 0 < l) (hs : l ^ 2 < d) :
    let D := coherentLength u v e T₂
    exp ((Z - 4 * Feedback.transportRange params D * L / l) / m * log 2) *
      byCost czCount κ params f T L p c X ≤ 2 ^ β / x := by
  obtain ⟨ht, hc, hb⟩ := hv.sparse_cost κ czCount L hX hx hr hd hG hw hw' hη hZ
    (by linarith : 0 < m) hm' hT
  exact ht.gates hκ hu (travel_power_add v he) (power_envelope hu he hτ)
    (by unfold coherentLength; positivity) hp hsep hl hs
    (fun _ _ _ hp hv _ => hb _ _ _ hp hv) hm (by positivity) hc

end AtomArray.Transport.PhaseNoise.InstrumentTree
