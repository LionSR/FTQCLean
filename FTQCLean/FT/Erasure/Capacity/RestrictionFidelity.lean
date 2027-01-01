/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Capacity.ReadChannel

/-!
# A variational formula for correlated erasures with stabilizer codes

Maximize K − E g over all stabilizers on the array, where K is the
number of encoded qubits and g counts independent logical Pauli bits
supported on the erased region. For monotone loss rules, the direct
and converse bounds have the same center and the same exponent.
The optimum may be attained by an inner code with substantial leakage.
Random restrictions convert its net logical count to reliable qubits.
-/

open Finset Real

namespace PatternLoss

section Optimum

variable {ι Ω : Type} [Fintype ι] [Fintype Ω] (loss : Ω → Finset ι) (w : Ω → ℝ)

/-- The best net logical count on a single array, before rounding. -/
noncomputable def stabilizerOptimum : ℝ := sSup (Set.range fun S => netLogical loss S w)

theorem exists_optimum : ∃ S, netLogical loss S w = stabilizerOptimum loss w := by
  exact (Set.range_nonempty (fun S => netLogical loss S w)).csSup_mem (Set.finite_range _)

theorem le_stabilizerOptimum (S : StabCode ι) :
    netLogical loss S w ≤ stabilizerOptimum loss w :=
  le_csSup (Set.finite_range _).bddAbove ⟨S, rfl⟩

theorem stabilizerOptimum_nonneg : 0 ≤ stabilizerOptimum loss w := by
  obtain ⟨⟨S, hs⟩⟩ := Nat.card_pos_iff.1 (Nat.pos_of_ne_zero
    (StabCode.card_numLogical_ne_zero (Nat.zero_le (Fintype.card ι))))
  have he (E) : S.logicalCount E = 0 := by
    have h := S.logicalCount_le_two_mul_numLogical E
    omega
  simpa [netLogical, meanLogical, hs, he] using le_stabilizerOptimum loss w S

variable {w}

theorem stabilizerOptimum_le (hw : ∀ a, 0 ≤ w a) :
    stabilizerOptimum loss w ≤ Fintype.card ι := by
  obtain ⟨S, he⟩ := exists_optimum loss w
  rw [← he]
  exact (netLogical_le loss S hw).trans (Nat.cast_le.2 (Nat.sub_le _ _))

end Optimum

namespace Reads

variable {ι β : Type} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  {loss : Finset β → Finset ι} {H : β → Finset ι} {b : ι → ℝ}
  {p : β → ℝ} (h : Reads loss H b) (hm : Monotone loss)
  (hp : ∀ j, 0 ≤ p j) (hp' : ∀ j, p j ≤ 1)

include h hm hp hp'

/-- **Direct part.** A margin L below the variational optimum suffices. -/
theorem exists_error_le_of_optimum {k : ℕ} {L : ℝ} (hL : 0 ≤ L)
    (hgap : (k : ℝ) + L ≤ stabilizerOptimum loss (faultWeight p)) :
    ∃ (S : StabCode ι) (_ : S.numLogical = k) (U : Encoder S.codeSpace (Fin (2 ^ k)))
      (D : KrausFamily (ι → Option F2) (Fin (2 ^ k))),
      D.IsTP ∧ 1 - fidelity loss (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
        exp (-(4 * L ^ 2) / (9 * ∑ i, b i)) := by
  obtain ⟨T, he⟩ := exists_optimum loss (faultWeight p)
  obtain ⟨S, _, hs, U, D, hd, hf⟩ := h.exists_refinement_le_exp T hm hp hp' hL
    (hgap.trans_eq he.symm)
  exact ⟨S, hs, U, D, hd, hf⟩

/-- **Converse part.** A margin L above the same optimum forces
exponentially small fidelity for any decoder. -/
theorem fidelity_le_of_optimum {K : Type} [Fintype K] [DecidableEq K]
    {S : StabCode ι} {L : ℝ} (hL : 0 ≤ L)
    (hgap : stabilizerOptimum loss (faultWeight p) + L ≤ S.numLogical)
    (U : Encoder S.codeSpace K) {D : KrausFamily (ι → Option F2) K} (hd : D.IsTP) :
    fidelity loss (faultWeight p) (KrausFamily.single U.toMatrix) D ≤
      exp (-(4 * L ^ 2) / (9 * ∑ i, b i)) := by
  have hn : (S.numLogical : ℝ) ≤ Fintype.card ι := Nat.cast_le.2 (Nat.sub_le _ _)
  have hs := le_stabilizerOptimum loss (faultWeight p) S
  unfold netLogical at hs
  exact h.fidelity_le_of_mean hm hp hp' hL
    (by linarith only [hn, hgap, stabilizerOptimum_nonneg loss (faultWeight p)])
    (by linarith only [hs, hgap]) U hd

end Reads

end PatternLoss
