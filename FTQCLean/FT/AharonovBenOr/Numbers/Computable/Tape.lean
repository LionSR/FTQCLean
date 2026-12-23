/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Numbers.Computable.Lift

/-!
# Computing the full compiler tape from names of scalar entries
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

variable {E : Type} [Fintype E] [DecidableEq E] {m d k l : ℕ}

local notation "Mat" => Matrix E E ℂ
local notation "Un" => Matrix.unitaryGroup E ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "FMat" => Matrix (Fin d) (Fin d) ℂ

open scoped Matrix.Norms.L2Operator
open SolovayKitaev PolynomialDensity

variable {S : Set (Matrix.unitaryGroup E ℂ)} {e : Fin d ≃ E}
    {g : Fin m → Matrix.specialUnitaryGroup (Fin d) ℂ} {q : Data (Fin m) d}
    {A : Fin m → Matrix.unitaryGroup E ℂ} {on : Fin m → Bool}

open BitTime Turing

theorem describe_poly {U : SU} (q : Data (Fin m) d)
    (hg : ∀ i, PolyEntries (g i).val) (hu : PolyEntries U.val) :
    ∃ t : ℕ → Tape m d, Fast unary (tape m d) t ∧
      ∀ k, (t k).1 = k ∧ Valid q g U (t k) := by
  choose v hv hv' hb using fun i => (hg i).names
  obtain ⟨y, hy, hy', hc⟩ := hu.names
  let x : Input (Fin m) d := fun k i => v i k
  refine ⟨_, packet_fast (x := x) (Fast.array hv) hy q, fun k => ⟨rfl, ?_⟩⟩
  constructor
  · exact List.length_ofFn
  · exact List.length_ofFn
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [packet_x _ _ _ hi]
    exact hv' a i
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [packet_y _ _ _ hi]
    exact hy' i
  · intro i hi a
    change i ≤ q.cutoff k at hi
    rw [packet_x _ _ _ hi]
    exact hb a i
  · intro i hi
    change i ≤ q.cutoff k at hi
    rw [packet_y _ _ _ hi]
    exact hc i

theorem Addresses.tape_poly [Nonempty E] (ha : Addresses S e g A on)
    (q : Data (Fin m) d) (hs : PolySet S) {V : Un} (h : PolyEntries V.val) :
    ∃ t : ℕ → Tape m d, Fast unary (tape m d) t ∧
      ∀ k, (t k).1 = k ∧ ValidFor q e g V (t k) := by
  obtain ⟨U, μ, hμ, he, hu⟩ := lift_poly (V := V) e h
  obtain ⟨t, ht, hv⟩ := describe_poly q (ha.poly hs) hu
  exact ⟨t, ht, fun k => ⟨(hv k).1, U, μ, hμ, he, (hv k).2⟩⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
