/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Adaptive.InstrumentGate
import FTQCLean.Machine.Transport.Trial.Joint

/-!
# A pulse bound with an exponent independent of distance

Use the bounded-weight certificate in the joint gate and pulse
converse. Every matching is bounded by the actual available space.
A smaller gate budget can be supplied independently. The test may
use any finite reference.
-/

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {κ : JointLaw A} {r β d u v e L l w : ℕ} {M B : ℕ}
  {f : Ω → δ ↪ A} {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {η Z x T₂ m y : ℝ}

/-- Any additive budget implying the two resource bounds suffices.
For example, count a weighted combination of pair gates and pulses. -/
theorem Valid.byCost_joint (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hd' : 2 ≤ d) (hm : 4 ≤ m) (hm' : 4 * w ≤ m * r)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (cost : Op A → ℕ) (hcost : ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
      (σ.map cost).sum ≤ B → 2 * (σ.map czCount).sum ≤ M ∧ (σ.map pulsing).sum ≤ L)
    (hy : 0 < y) (hcap : 144 * (spatialCharge params (coherentLength u v e T₂) m) ^ 2 *
      M * L * ((Fintype.card δ / d : ℕ) : ℝ) ≤ y ^ 2) :
    exp ((Z - y) / m * log 2) * byCost cost κ params f T B p c X ≤ 2 ^ β / x := by
  obtain ⟨ht, hc, hb⟩ := hv.sparse_cost κ cost B hX hx hr hd hG hw hw' hη hZ
    (by linarith : 0 < m) hm' hT
  refine ht.joint ?_ hκ hu (travel_power_add v he) (power_envelope hu he hτ)
    (by unfold coherentLength; positivity) hp hsep hd' ?_ hm (by positivity) hc hy hcap
  · intro z
    exact div_nonneg (((hT z.out.2 z.bits).accept ((z.out.1.map cost).sum ≤ B)).nonneg _)
      (sq_nonneg _)
  rintro z σ R hp hz ⟨tr, hr⟩
  exact hcost σ tr hr (hb z σ R hp hz)

/-- **Pulse suppression for bounded checks.** A bit penalty of
`4w/r` (at least four) suffices for generators of weight `w + 1`.
The placement and all classical responses are unrestricted. -/
theorem Valid.byPulse_sparse (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d)
    (hG : C.IsGeneratedBy G) (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η / 2)
    (hd' : 2 ≤ d) (hm : 4 ≤ m) (hm' : 4 * w ≤ m * r)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hy : 0 < y) (hcap : 144 * (spatialCharge params (coherentLength u v e T₂) m) ^ 2 *
      Fintype.card A * L ^ 2 * ((Fintype.card δ / d : ℕ) : ℝ) ≤ y ^ 2) :
    exp ((Z - y) / m * log 2) * byPulse κ params f T L p c X ≤ 2 ^ β / x := by
  refine hv.byCost_joint hτ hκ hu he hp hsep hX hx hr hd hG hw hw' hη hZ hd' hm hm'
    hdisc hT pulsing (L := L) (M := Fintype.card A * L) ?_ hy ?_
  · intro σ tr hr hl
    exact ⟨(gate_count_le_pulses hr).trans (Nat.mul_le_mul_left _ hl), hl⟩
  rw [Nat.cast_mul]
  linarith only [hcap]

end AtomArray.Transport.PhaseNoise.InstrumentTree
