/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.StateMeasurement
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.NoisyBlank
import FTQCLean.FT.AharonovBenOr.Network.Induction.UniformLine
import FTQCLean.FT.AharonovBenOr.Network.Read.Install

/-!
# A clock tick on a live block with a charge for every wait
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

def delaySymbol (G : Alphabet Q) : Script G.clocked one one :=
  Net.gate (G := G.clocked) () none

def delayBlock (G : Alphabet Q) (S : Ports) [Nonempty S] : Script G.clocked S S :=
  (parallelRecovery (delaySymbol G) S).wires (loneColumn S).symm (loneColumn S).symm

theorem delaySymbol_clean {M : Act Q one one} (hm : Branch (delaySymbol G) 0 M) :
    M = 1 := by
  obtain ⟨i, rfl⟩ := clean_branch hm
  rfl

variable [Nonempty S]

theorem delayBlock_timed (G : Alphabet Q) (S : Ports) [Nonempty S] :
    (delayBlock G S).Timed :=
  parallel_timed (u := delaySymbol G) trivial S

theorem delayBlock_ticks (G : Alphabet Q) (S : Ports) [Nonempty S] :
    (delayBlock G S).ticks = 1 :=
  parallel_time (delaySymbol G) S

theorem delayBlock_bank {M : Act Q S S} (hm : Branch (delayBlock G S) n M) :
    ∃ (v : S → ℕ) (L : S → Mat Q Q), ∑ i, v i = n ∧ (∀ i, v i = 0 → L i = 1) ∧
      M = bank L := by
  obtain ⟨N, hn, rfl⟩ := hm
  obtain ⟨v, H, hv, hh, he⟩ := (parallel_runs (delaySymbol G) S).split hn
  let e := (oneBasis Q).symm
  refine ⟨v, fun i => (H i).submatrix e e, hv, ?_, ?_⟩
  · intro i hi
    have hb := hh i
    rw [hi] at hb
    change (H i).submatrix e e = _
    rw [delaySymbol_clean hb, Matrix.submatrix_one_equiv]
  ext x y
  exact congrArg (fun T : Act (words one Q) S S => T (e ∘ x) (e ∘ y)) he

omit [Nonempty S] in
theorem charged_sites (v : S → ℕ) :
    (univ.filter (fun i => v i ≠ 0)).card ≤ ∑ i, v i := by
  rw [← expense_sum]
  refine sum_le_sum fun i _ => ?_
  by_cases hi : v i = 0
  · simp [expense, hi]
  simpa [expense, hi] using (show 1 ≤ v i by omega)

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
