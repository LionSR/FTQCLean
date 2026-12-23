/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Procedure.VariableBudget

/-!
# Filling out the duration on every output block
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable [Nonempty S] [Nonempty B]

def padOutput (u : Script G.clocked A (grid B S)) :
    ℕ → Script G.clocked A (grid B S)
  | 0 => u
  | t + 1 => u.thenDo (parallelRecovery (passes (delayBlock G S) t) B)

variable {u : Script G.clocked A (grid B S)}

theorem pad_output_timed (hu : u.Timed) (t : ℕ) : (padOutput u t).Timed := by
  cases t with
  | zero => exact hu
  | succ t => exact ⟨hu, parallel_timed (passes_timed (delayBlock_timed G S) t) B⟩

theorem trailing_ticks (u : Script G.clocked A (grid B S)) (t : ℕ) :
    (padOutput u t).ticks = u.ticks + t := by
  cases t with
  | zero => rfl
  | succ t => rw [padOutput, Net.ticks, parallel_time, passes_time, delayBlock_ticks, mul_one]

omit [Nonempty S] [Nonempty B] in
theorem trailing_writes {w : B → ℕ} {H : B → Act Q S S} {c : Code Q S}
    (hh : ∀ i, LimitedSites (H i) (w i)) (hk : n + ∑ i, w i ≤ k)
    {Y : Space Q B A} {M : Act (words S Q) B A} (hm : M ∈ rectangleSpace c k n Y) :
    bank (Q := words S Q) (X := words S Q) H * M ∈
      (cut c k).through (Clean A) (Clean B) Y := by
  let V := (cut c k).through (Clean A) (Clean B) Y
  refine Submodule.span_induction (p := fun Z _ => bank (Q := words S Q)
    (X := words S Q) H * Z ∈ V) ?_ ?_ ?_ ?_ hm
  · rintro _ ⟨L, T, G', hl, ht, hg, rfl⟩
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stacked_apply]
    refine (cut c k).factor (Allows.clean fun i => ⟨_, hl i, rfl⟩)
      (Allows.clean fun i => ⟨_, (hh i).act (ht i) ?_, rfl⟩) hg
    have hi := single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
    omega
  · simp
  · intro x y _ _ hx hy
    rw [Matrix.mul_add]
    exact V.add_mem hx hy
  intro a x _ hx
  rw [Matrix.mul_smul]
  exact V.smul_mem a hx

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
