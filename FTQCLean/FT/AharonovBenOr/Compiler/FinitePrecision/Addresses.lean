/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Output
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Finite
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Basis
import FTQCLean.FT.AharonovBenOr.Density.Universal.Relabel
import FTQCLean.FT.AharonovBenOr.Density.Polynomial.Lifts

/-!
# A finite address book for a projectively universal gate set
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

theorem emit_primrec (q : Data (Fin m) d) (on : Fin m → Bool) : Primrec (emit q on) := by
  unfold emit clean
  refine Primrec.list_flatMap (Effective.machine_primrec q) ?_
  apply Primrec₂.mk
  exact (Primrec.dom_finite (fun i => if on i then [i] else [])).comp Primrec.snd

structure Addresses (S : Set Un) (e : Fin d ≃ E) (g : Fin m → SU) (A : Fin m → Un)
    (on : Fin m → Bool) : Prop where
  active : ∀ i, on i = true → A i ∈ S
  idle : ∀ i, on i = false → A i = 1
  letter : ∀ i, ∃ z : ℂ, ‖z‖ = 1 ∧ (g i).val = z • (relabel e (A i)).val

theorem address_exists (h : Set.range g ⊆ lifts (relabel e '' S)) :
    ∃ A on, Addresses S e g A on := by
  have aux (i : Fin m) :
      ∃ (u : Un) (b : Bool), (b = true → u ∈ S) ∧ (b = false → u = 1) ∧
        ∃ z : ℂ, ‖z‖ = 1 ∧ (g i).val = z • (relabel e u).val := by
    obtain ⟨v, hv, z, hz, he⟩ := h ⟨i, rfl⟩
    rcases hv with rfl | ⟨u, hu, rfl⟩
    · exact ⟨1, false, by simp, by simp, z, hz, by rw [map_one]; exact he⟩
    · exact ⟨u, true, fun _ => hu, by simp, z, hz, he⟩
  choose A on h₁ h₂ h₃ using aux
  exact ⟨A, on, h₁, h₂, h₃⟩

theorem install [Nonempty E] (hs : Universal S) (e : Fin d ≃ E) :
    ∃ (m : ℕ) (q : Data (Fin m) d) (g : Fin m → SU)
      (A : Fin m → Un) (on : Fin m → Bool),
      Ready q g ∧ Addresses S e g A on := by
  let : Nonempty (Fin d) := Nonempty.map e.symm inferInstance
  have h := hs.relabeling e
  obtain ⟨m, g, q, hg, hq⟩ := finite_ready h.lift_inverse h.lift_dense
  obtain ⟨A, on, ha⟩ := address_exists hg
  exact ⟨m, q, g, A, on, hq, ha⟩

end

end FTQCLean.AharonovBenOr.FinitePrecision
