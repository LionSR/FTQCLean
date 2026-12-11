/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.OutputLaw
import FTQCSkel.FT.Universal.Polylog

/-!
# Circuits over a finite gate set as Clifford + `T` words

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.1.1 (an ideal
circuit over other gates is first approximated by a circuit over the gates the protocol
implements, the errors of the approximations adding up) and Theorem 15.1 (Solovay–Kitaev, which
the book states without proof; `FTQCLean.FT.SolovayKitaev` proves it for one qubit and
`FTQCLean.FT.CompilingMultiQubit` extends it to registers).

A gate set is a finite family of unitaries `U g` on the qubits `κ g`; a circuit on the register
`ι` is a list of gates, each placed on distinct qubits of the register. The target of this file
is the approximation statement in the form used by the threshold theorem: a Clifford + `T` word
of length `O(n log (2 + n / ε) ^ 4)` whose measurement distribution on `|0…0⟩` is within `ε` of
that of the circuit of `n` gates, with a constant depending on the gate set only.

## Main definitions

* `FProg.wordLaw`: the measurement distribution of a Clifford + `T` word on `|0…0⟩`.
* `FProg.gateSetMat`, `FProg.gateSetLaw`: the unitary of a circuit over a gate set and its
  measurement distribution on `|0…0⟩`.

## Main statements

* `FProg.isProbDist_wordLaw`, `FProg.isProbDist_gateSetLaw`.
* `FProg.exists_word_approx`: the approximation of a circuit over a finite gate set by a
  Clifford + `T` word.
-/

open Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open MagicRealize CompilingBudget

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The measurement distribution of a Clifford + `T` word**: the word, its first gate acting
first, is applied to `|0…0⟩` and every qubit is measured in the computational basis. -/
noncomputable def wordLaw (gl : List (RGate ι)) : (ι → F2) → ℝ :=
  born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))

/-- The measurement distribution of a word is a probability distribution. -/
theorem isProbDist_wordLaw (gl : List (RGate ι)) : IsProbDist (wordLaw gl) := by
  have hM : (gl.reverse.map RGate.mat).prod ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
    Submonoid.list_prod_mem _ fun g hg => by
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hg
      exact RGate.mat_mem_unitaryGroup g
  refine isProbDist_born ?_
  rw [norm_circuitOut_of_unitary hM]
  simp

variable {G : Type} {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]

/-- **The unitary of a circuit over a gate set**: the gate set is the family of unitaries `U g`
on the qubits `κ g`; the circuit `c` lists its gates in the order in which they act, each with
the distinct qubits of the register `ι` it is placed on. -/
noncomputable def gateSetMat (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) : Matrix (ι → F2) (ι → F2) ℂ :=
  (c.reverse.map fun x =>
    ((CompilingEmbedded.embU x.snd.injective (U x.fst) : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ)).prod

/-- **The measurement distribution of a circuit over a gate set**: the circuit is applied to
`|0…0⟩` and every qubit is measured in the computational basis. -/
noncomputable def gateSetLaw (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) : (ι → F2) → ℝ :=
  born (circuitOut (gateSetMat U c) (EuclideanSpace.single 0 1))

/-- The measurement distribution of a circuit over a gate set is a probability distribution. -/
theorem isProbDist_gateSetLaw (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) : IsProbDist (gateSetLaw U c) := by
  have hM : gateSetMat U c ∈ Matrix.unitaryGroup (ι → F2) ℂ :=
    Submonoid.list_prod_mem _ fun M hM => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp hM
      exact (CompilingEmbedded.embU x.snd.injective (U x.fst)).property
  refine isProbDist_born ?_
  rw [norm_circuitOut_of_unitary hM]
  simp

-- SKEL unit=g10.cp_book_form size=M route=K_g from exists_cliffordT_register_approx (κ g), K
--   from their maximum over the finite G (K = 0 when G is empty). For 1 ≤ ε or c = [] take
--   gl = [] (statDist_le_one, statDist_self). Otherwise compiled_budget on the T = c.length
--   gates of c.reverse with exists_embedded_compile at δ = ε / (2 T) ≤ 1 / 2, then
--   exists_rgate_word on the flattened words as in CDist.compiled_distilled_of_compiler;
--   length ≤ T K log (2 T / ε) ^ skExponent, skExponent ≤ 4 (5 ≤ (3 / 2) ^ 4) and
--   log (2 T / ε) ≤ 2 log (2 + T / ε) with log (2 + T / ε) ≥ 1
/-- **A circuit over a finite gate set is approximated by a Clifford + `T` word of
polylogarithmic length** (Gottesman, Section 15.1.1 with Theorem 15.1). For a finite family of
unitary gates, each on at least one qubit, there is a constant `K` such that for every register,
every circuit `c` of gates of the family and every `ε > 0` there is a word over `H`, `T`, `T†`
and `CNOT` of at most `K n log (2 + n / ε) ^ 4` gates, `n` the number of gates of `c`, whose
measurement distribution on `|0…0⟩` is within `ε` of that of `c`. The family need not be
universal. -/
theorem exists_word_approx [Finite G] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, κ g ↪ ι))
      {ε : ℝ}, 0 < ε → ∃ gl : List (RGate ι),
        (gl.length : ℝ) ≤ polyBound K 4 c.length ε ∧
        statDist (wordLaw gl) (gateSetLaw U c) ≤ ε := by
  sorry

end FProg

end MemTower

end HilbertMB
