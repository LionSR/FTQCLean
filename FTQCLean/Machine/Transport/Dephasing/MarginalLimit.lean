/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MarginalTest
import FTQCLean.Machine.Transport.Cubic.CubicRate

/-!
# Two mean prices for one affine lower bound

The prices refer to the same distribution over physical attempts.
Either may be chosen after the experiment, even with arbitrarily
correlated dephasing masks within every command.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise

open InstrumentTree

/-- The cheaper of a uniform mesh or a grid adapted to crowded
output squares. The arguments `B,L` are unconditional means. -/
noncomputable def marginalLimit (params : Params) (u v e r n d : ℕ) (T₂ B L : ℝ) : ℝ :=
  let R : ℝ := contactLength params
  let D := coherentLength u v e T₂
  let G := max R (coherentLength u v e (3 * T₂))
  min (r * (R + 2 * D) * B / Nat.sqrt (d - 1))
    (60 * r * G * √(n / (d : ℝ) * B * L))

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ] [Fintype I]
  {params : Params} {c : Conf A} {r u v e d : ℕ} {T₂ z ε : ℝ}
  {f : Ω → δ ↪ A} {T : Result f I → ℝ} {X : Matrix (A → F2) I ℂ}
  {κ : JointLaw A} {p : Protocol params Ω r u (fun t => v * t ^ e) c}
  {B L : List (Op A) → ℝ}

theorem Protocol.LinearDemand.counts (h : p.LinearDemand κ f T X d z ε)
    (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : 2 ≤ d) (hx : X ≠ 0)
    (ht : ∀ ω i, BornTest (fun Y => T ⟨ω, i, Y⟩)) (hres : Resources params c B L) :
    z * (p.score κ f T X - ε) ≤ marginalLimit params u v e r (Fintype.card δ) d T₂
      (p.expected κ X B) (p.expected κ X L) := by
  refine le_min ?_ (h.tradeoff hτ hk hu he hp hsep hr hd hx ht hres)
  have hm := h.uniform hτ hk hu he hp hsep hr hd hx ht
    (g := fun σ => 1 / 2 * B σ) (fun σ tr h => by linarith only [(hres σ tr h).1])
  have hl : 0 < Nat.sqrt (d - 1) := Nat.sqrt_pos.mpr (by omega)
  dsimp only at hm
  rw [p.expected_mul, div_mul_eq_mul_div, div_le_iff₀ (by positivity : 0 < (2 : ℝ) * r)] at hm
  rw [le_div_iff₀ (by positivity)]
  linarith only [hm]

end AtomArray.Transport.PhaseNoise
