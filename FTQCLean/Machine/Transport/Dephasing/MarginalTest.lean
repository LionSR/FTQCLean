/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Network.LinearDemand
import FTQCLean.Machine.Transport.Pricing.WorkPrice

/-!
# Pair throughput from single-atom visibilities

A high-score history must carry substantial spatial traffic even if all
other histories use different layouts. The two group counts control the
large- and small-score ends separately. The linear witness combines with
mean traffic without a concentration hypothesis on simultaneous moves.
-/

open Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u v e w d : ℕ} {T₂ : ℝ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {C : StabCode δ} {G : J → Pauli δ} {g : List (Op A) → ℝ}

/-- An affine cut requirement gives a mean pair-count law independent
of the choice of grouped, ungrouped or tolerant matrix test. -/
theorem LinearDemand.uniform {z ε : ℝ} {p : Protocol params Ω r u (fun t => v * t ^ e) c}
    {κ : JointLaw A} (h : p.LinearDemand κ f T X d z ε)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep) (hr : 1 ≤ r)
    (hd' : 2 ≤ d) (hx : X ≠ 0) (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hg : ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
      ((σ.map czCount).sum : ℝ) ≤ g σ) :
    let D := coherentLength u v e T₂
    (Nat.sqrt (d - 1) * z / (2 * r)) * (p.score κ f T X - ε) ≤
      (contactLength params + 2 * D) * p.expected κ X g := by
  intro D
  apply p.work_price κ hk hu (travel_power_add _ he) (power_envelope hu he hτ)
    (by unfold coherentLength; positivity) hx ht hg
  intro f' P V y σ R hy ha tr htr
  have hl : 0 < Nat.sqrt (d - 1) := Nat.sqrt_pos.mpr (by omega)
  have hs : (Nat.sqrt (d - 1)) ^ 2 < d :=
    lt_of_le_of_lt (Nat.le_sqrt'.mp le_rfl) (by omega)
  exact demand_work ((run_spec hp hsep htr).1.comp (f' y.out).injective)
    hl hs hr (h y σ R hy ha tr htr)

/-- **Mean interaction cost under arbitrary correlations among movers.**
The seed may be entangled with a reference. Each column must be a product
across spatial cuts. Use any pathwise upper estimate of the gate count. -/
theorem marginal_test (p : Protocol params Ω r u (fun t => v * t ^ e) c) (κ : JointLaw A)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hX : Seed 0 X) (hx : X ≠ 0)
    (hT : ∀ ω i, MatrixScore C (log 2) 1 (fun Y => T ⟨ω, i, Y⟩))
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩))
    (hg : ∀ σ tr, Schedule.run (Machine params A) c σ = some tr →
      ((σ.map czCount).sum : ℝ) ≤ g σ) :
    let D := coherentLength u v e T₂
    let k := C.numLogical
    (Nat.sqrt (d - 1) * ((k - 8 * w : ℕ) : ℝ) / (2 * r)) *
      (p.score κ f T X - scoreFloor k w) ≤
        (contactLength params + 2 * D) * p.expected κ X g := by
  exact (p.grouped κ hr hd hG hw hw' hX hT).uniform hτ hk hu he hp hsep hr hd' hx ht hg

end AtomArray.Transport.PhaseNoise.Protocol
