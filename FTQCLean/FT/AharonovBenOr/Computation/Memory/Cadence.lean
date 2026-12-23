/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.TailFlags

/-!
# Clock plans and a polynomial bound on pins, workspace and occurrences
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Stored

variable {x a : Q}

/-- The nonzero duration is written in bijective base three. Each step
triples the previous duration, then adds a tail of one to three ticks. -/
inductive Plan : ℕ → Type
  | start (k : Fin 3) : Plan (k.val + 1)
  | more {t : ℕ} (p : Plan t) (k : Fin 3) : Plan (t * 3 + (k.val + 1))

theorem plan_at (t : ℕ) (ht : 0 < t) : Nonempty (Plan t) := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    let k : Fin 3 := ⟨(t - 1) % 3, by omega⟩
    let n := (t - 1) / 3
    have eq : n * 3 + (k.val + 1) = t := by unfold n k; dsimp; omega
    by_cases hn : n = 0
    · exact (show k.val + 1 = t by omega) ▸ (⟨Plan.start k⟩ : Nonempty (Plan (k.val + 1)))
    obtain ⟨p⟩ := ih n (by omega) (by omega)
    exact eq ▸ (⟨Plan.more p k⟩ : Nonempty (Plan (n * 3 + (k.val + 1))))

def allowance (t : ℕ) := 5 * t ^ 4

theorem allowance_start (k : Fin 3) : 5 ≤ allowance (k.val + 1) := by
  fin_cases k <;> decide

theorem allowance_more (t : ℕ) (k : Fin 3) :
    allowance t * 55 + 3 ≤ allowance (t * 3 + (k.val + 1)) := by
  unfold allowance
  apply le_trans _ (Nat.mul_le_mul_left 5
    (Nat.pow_le_pow_left (show t * 3 + 1 ≤ t * 3 + (k.val + 1) by omega) 4))
  ring_nf
  omega

/-- A raw repeated classical input and one output pin. The event test
also certifies all exact subpaths of a passing physical fault set. -/
structure Relay (x : Q) (t : ℕ) where
  names : Ports
  pins : Ports
  used : Nonempty pins
  circuit : Circuit x names pins one
  once : circuit.events.Nodup
  timed : circuit.Timed
  clock : circuit.ticks = t
  slots : Fintype.card names ≤ allowance t
  copies : Fintype.card pins ≤ allowance t
  width : circuit.space ≤ allowance t
  bad : Finset names → Prop
  works : ∀ F, ¬ bad F → ∀ d, Hits F d → pass d circuit (fun _ => True) ()

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
