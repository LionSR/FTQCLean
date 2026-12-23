/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Algebraic.Program

/-!
# Polynomial Turing time for Theorem 8 with algebraic gate catalogues

The conclusion uses projective distance as required by Definition 19.
In particular no tape of real approximations is provided at runtime.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

open Turing BitTime

def Compiles (S : Set Un) (A : Fin m → Un) (B f : ℕ) :=
  ∀ {l : ℕ} (V : Fin l → Un), (∀ i, Algebraic (V i).val) →
    ∃ (w : Fin l → ℕ → List (Fin m)) (M : BitTime.Block) (p : Polynomial ℕ),
      Fast₂ (index l) unary (word m) w ∧
      ∀ i k, Nonempty (TM2OutputsInTime M.bundle (requestCode l (i, k))
          (some (word m (w i k))) (p.eval k)) ∧
        (∀ u ∈ (w i k).map A, u ∈ S) ∧
        (w i k).length ≤ B * (k + 1) ^ f ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ ‖z • ((w i k).map A).prod.val - (V i).val‖ < radius k

theorem Addresses.compiles [Nonempty E] (ha : Addresses S e g A on)
    (hq : Ready q g) (hs : AlgebraicSet S) : Compiles S A q.baseline (3 * q.fan + 1) := by
  intro l V hv
  obtain ⟨t, M, p, _, hf, h⟩ := ha.run (V := V) hq hs hv
  refine ⟨fun i k => emit q on (t i k), M, p, hf, fun i k => ?_⟩
  obtain ⟨hk, hv, hp⟩ := h i k
  refine ⟨hp, ha.mem _, ?_, ?_⟩
  · have hl := (clean_length on (machine q (t i k))).trans (hq.machine_length _)
    rw [hk] at hl
    exact hl
  have he := ha.correct hq hv
  rw [hk] at he
  exact he

theorem theorem8_algebraic [Nonempty E] (hu : Universal S) (hs : AlgebraicSet S) :
    ∃ (m : ℕ) (A : Fin m → Un) (B f : ℕ), Compiles S A B f := by
  obtain ⟨m, q, _, A, _, hq, ha⟩ := install hu (Fintype.equivFin E).symm
  exact ⟨m, A, _, _, ha.compiles hq hs⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
