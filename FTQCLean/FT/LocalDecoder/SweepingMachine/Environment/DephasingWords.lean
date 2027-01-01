/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepingMachine.Circuit.HistoryCircuit
import FTQCLean.FT.LocalDecoder.SweepingMachine.Environment.DephasingPeriods
import FTQCLean.FT.Hamiltonian.BosonicBath.WeylHistory
import FTQCLean.FT.Hamiltonian.BosonicBath.WeylClassical

/-!
# Pure dephasing on histories

A letter `(t, k, τ)` records that the path has the signs `τ` (`true` is `−1`) of `Z` at the slots
of the noise period `k` of the round `t` (`patBits`). Its pattern is the vector of these signs
`z_s = ±1` (`pat`); its coupling is `∑_s z_s f_(t,s)` (`letterCoupling`). A word has the sum of the
patterns of its letters (`signs`), and its coupling is the combination of the `f_l` with these
signs (`wordSum_eq`).

The noise period `(t, k)` of the circuit of histories is the system operator times the diagonal
matrix of the letters (`histU`). Evaluating the letters to the Weyl operators of their couplings
gives the periods `e^{-iθ} W(f_z)` of `dephasingSym`; evaluating them to `1` gives the system
operator alone (`docs/research/baths/noncommuting_bath_proof.md`, Lemmas 1–2).
-/

open Finset Matrix Complex HistoryState WeylDephasing
open scoped InnerProductSpace

namespace LocalDecoder.Sweep.Circuit

open Torus Memory Memory.Invariant
open Toric.Extraction (Anc Bits Slot)

variable {L T : ℕ}

/-- A letter: the round, the period and the signs of `Z` at its slots. -/
abbrev Letter (L T : ℕ) := Fin T × ℕ × (Slot L → Bool)

/-- **The signs of the basis state `b` at the slots of the period `k`** (`true` is `−1`). -/
noncomputable def patBits (k : ℕ) (b : Bits L) (s : Slot L) : Bool :=
  decide (stepOf s = k ∧ zsign s b < 0)

/-- The period of a letter. -/
def letterPer (a : Letter L T) : Fin T × ℕ := (a.1, a.2.1)

/-- **The pattern of a letter**: the signs `z_s = ±1` at the slots of its period `k < 6`. -/
noncomputable def pat (a : Letter L T) (l : Fin T × Slot L) : ℝ :=
  if l.1 = a.1 ∧ stepOf l.2 = a.2.1 ∧ a.2.1 < 6 then (if a.2.2 l.2 then -1 else 1) else 0

/-- **The signs of a word**: the sum of the patterns of its letters. -/
noncomputable def signs : FreeMonoid (Letter L T) →* Multiplicative (Fin T × Slot L → ℝ) :=
  FreeMonoid.lift fun a => Multiplicative.ofAdd (pat a)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The coupling of a letter: `∑_s z_s(b) f_(t,s)` over the slots of its period. -/
noncomputable def letterCoupling (f : Fin T × Slot L → H) (a : Letter L T) : H := comb f (pat a)

/-- **The coupling of a word is the combination with its signs.** -/
theorem wordSum_eq (f : Fin T × Slot L → H) (w : FreeMonoid (Letter L T)) :
    wordSum (letterCoupling f) w = comb f (Multiplicative.toAdd (signs w)) := by
  induction w using FreeMonoid.inductionOn' with
  | one => simp [wordSum, comb_zero]
  | of_mul a w ih =>
    rw [map_mul, toAdd_mul, comb_add, ← ih]
    simp [wordSum, signs, letterCoupling]

/-- The diagonal matrix of the letters of the period `(t, k)`. -/
noncomputable def letterMat (t : Fin T) (k : ℕ) :
    Matrix (Bits L × Unit) (Bits L × Unit) (Hist (Letter L T)) :=
  diagonal fun q => MonoidAlgebra.of ℂ _ (FreeMonoid.of (t, k, patBits k q.1))

/-- **The noise period of the circuit of histories**: the system operator, then the letters. -/
noncomputable def histU (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) ℂ) (t : Fin T)
    (k : ℕ) : Matrix (Bits L × Unit) (Bits L × Unit) (Hist (Letter L T)) :=
  (U t k).map (algebraMap ℂ _) * letterMat t k

theorem msupp_letterMat (t : Fin T) (k : ℕ) :
    MSupp letterPer [(t, k)] (letterMat (L := L) t k) := by
  classical
  intro i j w hw
  by_cases hij : i = j
  · subst hij
    have h1 : (letterMat (L := L) t k i i).coeff =
        Finsupp.single (FreeMonoid.of (t, k, patBits k i.1)) 1 :=
      by simp [letterMat]
    rw [h1] at hw
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hw)]
    rfl
  · simp [letterMat, hij] at hw

theorem msupp_histU (U : Fin T → ℕ → Matrix (Bits L × Unit) (Bits L × Unit) ℂ) (t : Fin T)
    (k : ℕ) : MSupp letterPer [(t, k)] (histU U t k) := by
  have hA : MSupp letterPer [] ((U t k).map (algebraMap ℂ (Hist (Letter L T)))) :=
    fun i j => supp_algebraMap _
  exact msupp_mul hA (msupp_letterMat t k)

end LocalDecoder.Sweep.Circuit
