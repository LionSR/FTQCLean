/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CodeTests.TestCeiling
import FTQCLean.Machine.Transport.Pricing.SecantPrice
import FTQCLean.Machine.Transport.Dephasing.MarginalLimit
import FTQCLean.Machine.Transport.Adaptive.InstrumentExtraction

/-!
# Extraction with unrestricted check weights

For every stabilizer code the affine lower bound reaches the full
logical dimension at perfect test score. The residual probability
depends on distance and rate alone. This form complements the
bounded-weight estimate, which can give a much smaller residual.
-/

open Matrix Real

namespace AtomArray.Transport.PhaseNoise.Protocol

open InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {r u v e d : ℕ} {T₂ : ℝ}
  {C : StabCode δ} {M : I → Pauli δ} {B L : List (Op A) → ℝ}

/-- **Distance-only converse.** No bounded-weight presentation of the
code, minimum rate or gate cap is needed. The reported generators
may be redundant and the output may depend on the measurement record. -/
theorem extraction_distance (p : Protocol params Ω r u (fun t => v * t ^ e) c)
    (κ : JointLaw A) (hτ : 0 < T₂) (hk : κ.marginal.OnMovers T₂)
    (hu : 0 < u) (he : 0 < e) (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d) (hk' : 0 < C.numLogical)
    (hM : C.IsGeneratedBy M) (g : δ ↪ A) (a : A → F2) (f : Ω → δ ↪ A)
    (s : ∀ ω, Outside (f ω) → I → F2) (F : ∀ ω, Outside (f ω) → Pauli δ)
    (hres : Resources params c B L) :
    let X := initAncilla g a
    let k : ℝ := C.numLogical
    let m : ℝ := (max 1 (2 * Fintype.card δ / d) : ℕ)
    let ε := residualScore m k
    k / (1 - ε) * (p.score κ f (extraction M f s F) X - ε) ≤
      marginalLimit params u v e r (Fintype.card δ) d T₂ (p.expected κ X B) (p.expected κ X L) := by
  intro X k m ε
  have hlog : 0 ≤ log 2 := log_nonneg (by norm_num)
  have h := p.distance_secant κ hr hd (by omega) (Seed.bell g a) hlog
    (T := extraction M f s F) (fun ω i => MatrixScore.frame hM (s ω i) (F ω i))
    (fun ω i => (MatrixScore.frame hM (s ω i) (F ω i)).ceiling hlog)
    (z := k) (Nat.cast_pos.mpr hk') (m := m) le_rfl (by simp [scorePenalty, k])
  exact h.counts hτ hk hu he hp hsep hr hd' (bell_ne_zero g a)
    (fun ω i => BornTest.line (Pauli.frameLine M (s ω i) (F ω i))) hres

end AtomArray.Transport.PhaseNoise.Protocol
