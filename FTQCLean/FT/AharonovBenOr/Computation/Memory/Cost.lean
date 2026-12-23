/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Either
import FTQCLean.FT.AharonovBenOr.Computation.Memory.Relay

/-!
# A contraction for signed weights on the clock of the memory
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

open SignedClock RecordChronology

variable {Z : Type} [AddCommGroup Z] {g : Gauge Z} {c δ ρ σ : ℝ}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {W : Finset I → Z} {P : Finset J → Prop}

theorem Charge.raise (h : Charge P δ ρ) (hr : ρ ≤ σ) : Charge P δ σ :=
  fun V _ g W _ hb hw => (h V g W hb hw).trans (mul_le_mul_of_nonneg_right hr hb)

theorem Charge.rows (hδ : 0 ≤ δ) (h1 : δ ≤ 1) (hm : 4 ^ m * δ ^ 2 ≤ σ)
    (h : Charge P σ ρ) : Charge (fun F : Finset (J × Fin m) => P (promote 1 F)) δ ρ := by
  classical
  intro V _ g W b hb hw
  rw [← push_sum (promote 1) W P]
  refine h _ g _ hb fun S => ((hw.promote hb hδ h1 1) S).trans ?_
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hm _) hb

/-- Only the last, unprotected digit has a linear contribution. -/
theorem tails (hδ : 0 ≤ δ) (h1 : δ ≤ 1) :
    Charge (Finset.Nonempty (α := Fin 3)) δ (64 * δ) := by
  intro V _ g W b hb hw
  have hh := hw.restricted hb hδ h1 univ 1 Finset.Nonempty
    (by intro; rw [inter_univ]) (fun _ hf => card_pos.mpr hf)
  norm_num only [card_univ, Fintype.card_fin, pow_one, Nat.reducePow] at hh
  convert hh using 1
  congr 2
  ext
  simp

def ceiling : ℝ := 1 / (4 * 4 ^ 55)

theorem ceiling_pos : 0 < ceiling := by unfold ceiling; positivity

theorem ceiling_le : 64 * ceiling ≤ 1 := by unfold ceiling; norm_num

theorem shrink_rate (hδ : 0 ≤ δ) (h : δ ≤ ceiling) :
    4 ^ 55 * δ ^ 2 ≤ δ / 4 := by
  have h₁ := (le_div_iff₀ (show (0 : ℝ) < 4 * 4 ^ 55 by positivity)).mp h
  calc
    _ = (δ * (4 * 4 ^ 55)) * (δ / 4) := by ring
    _ ≤ 1 * (δ / 4) := mul_le_mul_of_nonneg_right h₁ (by positivity)
    _ = _ := one_mul _

theorem Plan.stable (x : Q) (p : Plan t) (hδ : 0 ≤ δ) (h : δ ≤ ceiling) :
    Charge (p.relay x).bad δ (128 * δ) := by
  have ht := (mul_le_mul_of_nonneg_left h (by norm_num : (0 : ℝ) ≤ 64)).trans ceiling_le
  have h1 : δ ≤ 1 := by linarith
  induction p generalizing δ with
  | start k =>
    apply Charge.raise (tails hδ h1)
    linarith
  | more p k ih =>
    have h₀ := ih (δ := δ / 4) (by positivity) (by linarith) (by linarith) (by linarith)
    have h₂ := Charge.rows hδ h1 (shrink_rate hδ h) h₀
    apply (h₂.join (tails hδ h1) hδ (by positivity)).raise
    linarith [mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 128 * (δ / 4))]

end Stored

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
