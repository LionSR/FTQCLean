/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.MarginalTest
import FTQCLean.Machine.Transport.Cubic.CubicRate
import FTQCLean.Machine.Transport.Pricing.MeanReadout

/-!
# A throughput law for correlated dephasing

For each attempt, compare logical throughput with the total number of
launched gate endpoints. Neither test success nor the identity of the
carriers needs to be known when an operation is chosen. No upper bound
on the space available for routing enters the gate-count guarantee.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I J : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {r u v e w d : ℕ} {T₂ : ℝ}
  {C : StabCode δ} {G : J → Pauli δ} {M : I → Pauli δ} {B L : List (Op A) → ℝ}

/-- **Marginal-visibility converse.** Use `Resources.active` to count
each pair twice or `Resources.capacity` to charge one endpoint per
available atom per nonempty pulse. The score uses the framed Bell
test. The mean is over all attempts, with no success conditioning. -/
theorem extraction_marginal (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → I → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hres : Resources params c B L) :
    let X := initAncilla g a
    let D := coherentLength u v e T₂
    let k := C.numLogical
    Nat.sqrt (d - 1) * ((k - 8 * w : ℕ) : ℝ) *
        (p.score κ f (extraction M f s F) X - scoreFloor k w) ≤
      r * (contactLength params + 2 * D) * p.expected κ X B := by
  have hh := p.marginal_test κ hτ hk hu he hp hsep hr hd hd' hG hw hw'
    (Seed.bell g a) (bell_ne_zero g a) (T := extraction M f s F)
    (fun ω i => MatrixScore.frame hM (s ω i) (F ω i))
    (fun ω i => BornTest.line (Pauli.frameLine M (s ω i) (F ω i)))
    (g := fun σ => 1 / 2 * B σ) (fun σ tr h => by linarith only [(hres σ tr h).1])
  dsimp only at hh ⊢
  rw [p.expected_mul] at hh
  simp only [div_mul_eq_mul_div] at hh
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * r)] at hh
  exact hh.trans_eq (by ring)

/-- **Mean endpoint and pulse tradeoff from single-site visibilities.**
The hardware factor measures the larger of the contact radius and the
cube root of the single-wire cubic displacement budget. No hard control
over the pulse count or the number of atoms is needed. -/
theorem extraction_tradeoff (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hG : C.IsGeneratedBy G)
    (hw : ∀ j, (G j).support.card ≤ w + 1) (hw' : 0 < w)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → I → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hres : Resources params c B L) :
    let X := initAncilla g a
    let R := max (contactLength params : ℝ) (coherentLength u v e (3 * T₂))
    let k := C.numLogical
    ((k - 8 * w : ℕ) : ℝ) * (p.score κ f (extraction M f s F) X - scoreFloor k w) ≤
      60 * r * R * √(Fintype.card δ / (d : ℝ) * p.expected κ X B * p.expected κ X L) := by
  have h := p.grouped κ hr hd hG hw hw' (Seed.bell g a) (T := extraction M f s F)
    (fun ω i => MatrixScore.frame hM (s ω i) (F ω i))
  exact h.tradeoff hτ hk hu he hp hsep hr hd' (bell_ne_zero g a)
    (fun ω i => BornTest.line (Pauli.frameLine M (s ω i) (F ω i))) hres

end AtomArray.Transport.PhaseNoise.Protocol
