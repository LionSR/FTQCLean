/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Timed.Pairs.Quiet

/-!
# Two uses of the spectator recovery law

The register needs equality of probabilities under arbitrary
homogeneous continuations. The factory only needs a comparison
branch with the right support. Both statements follow from physical
trace preservation, including on a zero vector.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Prepared

open Logical Initialization
open Memory.Extraction (Stamp)
open Relay.Ledger (restrict)
open Bell (Mask pa)

namespace Timed

open Bell (EndDraw Frame Live MemTape)
open Relay (Packet Follows)
variable {m n w : ℕ}
variable {R : Type} {D : R → EndDraw m}

namespace Quiet

variable {P : Run n m Unit}

theorem follows (h : Quiet D P) {Q : Run n m Unit}
    (lands : ∀ ψ ∈ surfRegCode n m, Q.Lands ψ ψ) : Follows D P Q := by
  intro a ha ψ enc r nz
  obtain ⟨b, hb, c, hc⟩ := h a ha ψ enc r
  have nzψ : mass ψ ≠ 0 := fun e => nz (by
    rw [hc, (mass_eq_zero_iff ψ).mp e, Matrix.mulVec_zero, smul_zero])
  obtain ⟨t, _, nt⟩ := exists_ne_zero_of_sum_ne_zero ((Q.total ψ).trans_ne nzψ)
  obtain ⟨d, hd⟩ := lands ψ enc t
  have ne : d ≠ 0 := fun e => nt (by rw [hd, e, zero_smul, mass_zero])
  refine ⟨t, Subsingleton.elim .., hd.symm ▸ Submodule.smul_mem _ d enc, b, hb, c / d, ?_⟩
  rw [hc, hd, Matrix.mulVec_smul, smul_smul, div_mul_cancel₀ _ ne]

theorem average (h : Quiet D P) {a : Frame n m} (ha : Live D a)
    {C : (SurfReg n m → ℂ) → ℝ} (hom : ∀ (c : ℂ) ψ, C (c • ψ) = Complex.normSq c * C ψ)
    {u : ℝ} {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m)
    (next : ∀ b, Live D b → C (b.op *ᵥ ψ) = u) :
    ∑ t, C (P.run (a.op *ᵥ ψ) t) = u := by
  by_cases z : ψ = 0
  · subst ψ
    have e : C 0 = 0 := by simpa using hom 0 0
    have g := next _ ha
    simp only [Matrix.mulVec_zero, e] at g
    simp [Process.run, e, ← g]
  choose b hb c hc using h a ha ψ enc
  have total := P.total (a.op *ᵥ ψ)
  simp only [hc, mass_smul, Frame.mass_op, ← Finset.sum_mul] at total
  have ne : mass ψ ≠ 0 := mt (mass_eq_zero_iff _).mp z
  have one : ∑ t, Complex.normSq (c t) = 1 :=
    mul_right_cancel₀ ne (total.trans (one_mul _).symm)
  simp only [hc, hom, fun t => next _ (hb t), ← Finset.sum_mul, one, one_mul]

end Quiet

end Timed

end LatticeSurgery.Seam.Parallel.Register.Factory.Prepared
