/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Seam.Named

/-!
# The same lane bounds hold for every Kraus operator of every replacement
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Seam

variable {W : Target.SetUp Q} {c : Code Q S}

theorem fixed_stripes (u : Net G (Fin m) S S) (n : ℕ) :
    Fixed u.forget (Panel.stripes u n (fun _ _ => ())).net := by
  induction n with
  | zero => exact fixed_one u
  | succ n ih => exact ih.pair (fixed_one u)

theorem fixed_all (u : Net G (Fin m) S S) (A : Ports) [Nonempty A] :
    Fixed u.forget (Panel.assemble u (B := A) (fun _ _ => ())).net := by
  intro r e a
  let f := stripeOrder A
  simp only [Panel.assemble, Panel.changeOrder]
  obtain ⟨w, hw, hL⟩ := fixed_stripes u (Fintype.card A - 1) e a
  refine ⟨w ∘ f, (Equiv.sum_comp f w).trans hw, ?_⟩
  intro d j
  obtain ⟨L, hl, he⟩ := hL d j
  refine ⟨L ∘ f, fun i => hl (f i), ?_⟩
  exact (congrArg (rename f f) he).trans (rename_bank (Q := words S Q) (X := words S Q) f L)

theorem fixed_parallel (u : Script G S S) (A : Ports) [Nonempty A] :
    Fixed u (parallelRecovery u A) := by
  have h : Fixed (Script.place u le_rfl).forget (parallelRecovery u A) :=
    fixed_all (Script.place u le_rfl) A
  rw [Script.place_forget] at h
  exact @h

end Seam

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
