/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Names

/-!
# When a stream of acceptable tapes cannot be computed

Even after the finite address book and program are fixed, a
Definition 19 set need not allow its own input data to be
computed from the requested precision.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.GateNames

noncomputable section

variable {N : Type} [Fintype N] [DecidableEq N]

local notation "Mat" => Matrix N N ℂ
local notation "Un" => Matrix.unitaryGroup N ℂ

variable {K : Subgroup (Matrix.unitaryGroup N ℂ)} {i j k : N}

open ClosedSubgroupTangent
open scoped Matrix.Norms.L2Operator

open PolynomialDensity Filter Topology

variable {Γ : Type} {G : Γ → Matrix.unitaryGroup N ℂ}

open FinitePrecision

theorem no_computable_tapes :
    ∃ (n : ℕ) (H : Fin n → Gates), (library H).Valid ∧
      ∀ (m d : ℕ) (e : Fin d ≃ States) (q : Data (Fin m) d)
        (g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ)
        (A : Fin m → Gates) (on : Fin m → Bool),
        Ready q g → Addresses (Set.range H) e g A on →
        ∀ u : ℕ → Tape m d, Computable u →
          ¬∀ k, (u k).1 = k ∧ ValidFor q e g fixedSwap (u k) := by
  obtain ⟨n, H, hv, hh⟩ := theorem8_obstruction
  refine ⟨n, H, hv, ?_⟩
  intro m d e q g A on hq ha u hc h
  obtain ⟨w, hw, he⟩ := computable_of_description hq ha hc h
  exact hh w hw he

end

end FTQCLean.AharonovBenOr.GateNames
