/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.SparseResponse

/-!
# The normalization of a sparse linear term on a pure source
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

variable {a : J → Labels m r} {u : Net G J start B}
    {L : Pull Q (region S r start) (region S r B)}

theorem Corrects.pure_mass [Nonempty Q] (hc : Corrects c q v) (hr : RecoveryRange c v)
    (hk : ρ ≤ q) (hp : P.LocalRule (cut c ρ) k) (hu : u.Simple)
    (ha : ∀ j, Labels.Sparse k (a j))
    (hl : L ∈ (P.compile r u).response (flatten m r a)) (M : Act Q B B) :
    (L ((repeatedRead c v r B).adjoint.map M)).trace =
      (L 1).trace * (u.ideal.adjoint.map M).trace := by
  obtain ⟨z, hz⟩ := hc.pure hk hp (Classical.arbitrary Q) hu ha hl
  have he (N : Act Q B B) :
      (L ((repeatedRead c v r B).adjoint.map N)).trace = z * (u.ideal.adjoint.map N).trace := by
    have hs := LinearMap.congr_fun hz N
    rw [← encode_trace c r, ← smul_eq_mul, ← Matrix.trace_smul]
    exact congrArg Matrix.trace hs
  have hh := he 1
  rw [pull_one _ (hr.repeatedRead_tp r B), pull_one _ u.ideal_tp, closed_identity, mul_one] at hh
  rw [hh, he]

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
