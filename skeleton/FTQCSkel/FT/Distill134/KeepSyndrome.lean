/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.DistillationHilbert

/-!
# Protocol 13.3 keeping every outcome of the `Z`-type generators

Gottesman, Section 13.5.1, the remark after eq. (13.26) (p. 239): in the second version of the
distillation protocol the state need not be rejected when the `Z`-type generators of the 15-qubit
code report a nontrivial syndrome; it is kept after additional Clifford group gates.

For a bit-flip pattern `c`, the branch of the measurement of the `Z`-type generators with the
syndrome of `c` is `Π_Z^{(c)} = X^c Π_Z X^c`. On the 15 magic states with phase errors the Clifford
gate `T^{⊗ 15} X^c T^{† ⊗ 15}` maps this branch to the branch with trivial syndrome, up to a sign.
Hence the remaining steps of Protocol 13.3 give the same output for every syndrome, and no magic
state is lost to the `Z`-type generators: the acceptance of Protocol 13.2 is recovered.

## Results

* `projZShift`, `syndromeCorr`: the branch with the syndrome of `c` and its Clifford correction.
* `syndromeCorr_mem_clifford`: the correction is a Clifford gate.
* `syndromeCorr_mul_projZShift_mulVec`: the corrected branch is the trivial branch up to a sign.
* `protocol133Kraus_keep_mulVec`: the kept branch of Protocol 13.3.
* `sum_projZShift`: the branches are complete, every syndrome being counted `2 ^ 5` times.
* `protocol133_keep_output`: keeping all the syndromes gives the output of Protocol 13.2, without
  the factor `2 ^ (-10)` of Protocol 13.3.
-/

open Finset Matrix

namespace DistillationHilbert

open MagicTwirl GateTeleportation QRM15

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-- **The branch of the measurement of the `Z`-type generators with the syndrome of the bit-flip
pattern `c`**: the projector `X^c Π_Z X^c`. -/
noncomputable def projZShift (c : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Pauli.toMatrix (Pauli.ofX c) * QRM15.projZ * Pauli.toMatrix (Pauli.ofX c)

/-- **The Clifford correction after the syndrome of `c`**: `T^{⊗ 15} X^c T^{† ⊗ 15}`. -/
noncomputable def syndromeCorr (c : Q15 → F2) : Matrix (Q15 → F2) (Q15 → F2) ℂ :=
  Clifford.transversalT Q15 * Pauli.toMatrix (Pauli.ofX c) * (Clifford.transversalT Q15)ᴴ

-- SKEL unit=g13.protocol133_syndrome size=M route=T is in the third level; conjugate of a Pauli
/-- **The correction is a Clifford group gate.** -/
theorem syndromeCorr_mem_clifford (c : Q15 → F2) :
    ∃ U : Matrix.unitaryGroup (Q15 → F2) ℂ, U ∈ _root_.Clifford Q15 ∧
      (U : Matrix (Q15 → F2) (Q15 → F2) ℂ) = syndromeCorr c := by
  sorry

-- SKEL unit=g13.protocol133_syndrome size=M route=diagonal matrices commute; X^c fixes |+⟩^{⊗15}
/-- **The corrected branch is the branch with trivial syndrome, up to a sign**: on the 15 magic
states with the phase errors `Z^e`, the correction after the syndrome of `c` gives `(-1)^{e · c}`
times the projection `Π_Z`. -/
theorem syndromeCorr_mul_projZShift_mulVec (c e : Q15 → F2) :
    (syndromeCorr c * projZShift c) *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15)) =
      (-1 : ℂ) ^ (e ⬝ᵥ c).val • (QRM15.projZ *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) := by
  sorry

-- SKEL unit=g13.protocol133_syndrome size=S route=previous; projector = Π_X Π_Z and Π_Z² = Π_Z
/-- **Protocol 13.3 keeping the syndrome of `c`**: after the correction, the remaining steps give
the output of the branch with trivial syndrome, up to a sign. -/
theorem protocol133Kraus_keep_mulVec (c e : Q15 → F2) :
    protocol133Kraus *ᵥ ((syndromeCorr c * projZShift c) *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) =
      (-1 : ℂ) ^ (e ⬝ᵥ c).val • (protocol133Kraus *ᵥ
        (Pauli.toMatrix (Pauli.ofZ e) *ᵥ magicState (Clifford.transversalT Q15))) := by
  sorry

-- SKEL unit=g13.protocol133_syndrome size=S route=Π_Z is the indicator of C_Z^⊥, of 2^5 words
/-- **The branches are complete**: every syndrome of the ten `Z`-type generators is the syndrome
of `2 ^ 5` bit-flip patterns. -/
theorem sum_projZShift : ∑ c : Q15 → F2, projZShift c = (32 : ℂ) • 1 := by
  sorry

-- SKEL unit=g13.protocol133_syndrome size=M route=as protocol133_output with the kept branches
/-- **Keeping every syndrome of the `Z`-type generators recovers Protocol 13.2**: summed over
the bit-flip patterns (every syndrome is counted `32` times), the kept branches of Protocol 13.3
on 15 twirled magic states of error `ε` give `32` times the output of Protocol 13.2, without the
factor `2 ^ (-10)` lost by rejecting the nontrivial syndromes. -/
theorem protocol133_keep_output {ρ : Matrix F2 F2 ℂ} (hρ : ρ.trace = 1) {ε : ℝ}
    (hε : star magicStateT ⬝ᵥ (ρ *ᵥ magicStateT) = 1 - ε) :
    ∑ c : Q15 → F2, (protocol133Kraus * (syndromeCorr c * projZShift c)) *
        Matrix.piKron (fun _ : Q15 => twirlT ρ) *
        (protocol133Kraus * (syndromeCorr c * projZShift c))ᴴ =
      (32 : ℂ) • (((QRM15.acceptProb ε - QRM15.logicalZErrProb ε : ℝ) : ℂ) •
        ketBra magicStateT + (QRM15.logicalZErrProb ε : ℂ) • ketBra magicStateTPerp) := by
  sorry

end DistillationHilbert
