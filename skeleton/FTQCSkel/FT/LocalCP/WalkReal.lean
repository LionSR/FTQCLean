/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.ParAbsorb
import FTQCSkel.FT.LocalCP.Walk

/-!
# Noise on the circuit on two lines is noise on the original circuit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): the `SWAP`s that move a qubit next to its partner are locations
like any other, and a fault in them counts as a fault of the gate they serve. With
Definitions 10.2, 10.3 (faults are CP maps with an environment) and Lemma 14.5 (block-local
faults).

The conversion to two lines `QSpec.lconv` (`FTQCSkel.FT.LocalCP.Walk`) is a refinement of
block-local noise: a realization of the converted circuit with block-local faults seeing the
selected gate is a realization of the original circuit, the location `j` being the composite of
its block, with the same outcome distribution (`QSpec.exists_real_lconv`). The data qubit `q`
keeps its register; the lanes of `q`, their registers and environments, and the environment of
`(q, none)` together form the environment of the block `q` (`lregEquiv`). The ideal walk is the
`CNOT` on the data qubits times the preparation of the lane, which acts on the environment only.
The preparations of the prefix act on lane qubits only; their effect, faulty or not, is absorbed
into the initial state of the environment, which the class of noise leaves arbitrary.

**Scope restriction (class of noise):** every qubit, lane qubits included, has its own
environment, as in Definitions 10.2, 10.3 and Lemma 14.5; the lanes of a data qubit are its
own. A model in which the environment is attached to a site of the lines, and passes from one
qubit to the next one placed there, is not covered: it would let a fault carry quantum
information between blocks (compare `FTQCLean.FT.ExRec.HilbertSharedEnv`).

## Main definitions

* `LEb`, `lregEquiv`: the environment of a block of the original circuit, and the regrouping of
  the register and environments of the converted circuit.

## Main statements

* `isBlockLocal_lreg`: an operator local on qubits `(q, o)` with `q ∈ T` is block-local on `T`
  after the regrouping.
* `QSpec.exists_real_lconv`, `QSpec.exists_advNoise_lconv`: realizations and adversarial noise of
  the converted circuit are realizations and noise of the original circuit; the rate of a
  location is at most the sum of the rates of its block.
* `QSpec.profileReduces_lconv`: the two rates; a location stands for at most `7 R + 1`
  locations, an injection for itself.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip

/-- **The environment of a block of the original circuit**: the registers of the lane qubits of
a data qubit, and the environments of the data qubit and of its lane qubits. -/
abbrev LEb (R : ℕ) (Eb : Type) : Type := (Lane R → F2) × (Option (Lane R) → Eb)

/-- **The regrouping of the converted circuit by data qubit**: the register of `(q, none)` stays
in the register; the registers of the lanes of `q` and all the environments of `(q, o)` form the
environment of `q`. -/
def lregEquiv (Q : Type) (R : ℕ) (Eb : Type) :
    (LQ Q R → F2) × (LQ Q R → Eb) ≃ (Q → F2) × (Q → LEb R Eb) where
  toFun x := (fun q => x.1 (q, none), fun q => (fun l => x.1 (q, some l), fun o => x.2 (q, o)))
  invFun y := (fun p => p.2.elim (y.1 p.1) fun l => (y.2 p.1).1 l, fun p => (y.2 p.1).2 p.2)
  left_inv x := by
    obtain ⟨x1, x2⟩ := x
    ext ⟨q, o⟩ <;> cases o <;> rfl
  right_inv y := by
    obtain ⟨y1, y2⟩ := y
    rfl

variable {Q : Type} [Fintype Q] [DecidableEq Q] {R : ℕ}

omit [Fintype Q] [DecidableEq Q] in
-- SKEL unit=g15.lcp_real size=S route=regroupOp and IsSupportedOn through the product of blocks
/-- **Locality survives the regrouping**: an operator block-local on qubits `(q, o)` with
`q ∈ T` is, regrouped by data qubit, block-local on `T`. -/
theorem isBlockLocal_lreg {Eb : Type}
    {M : Matrix ((LQ Q R → F2) × (LQ Q R → Eb)) ((LQ Q R → F2) × (LQ Q R → Eb)) ℂ}
    {S : Finset (LQ Q R)} {T : Finset Q} (hM : IsBlockLocal M S) (hST : ∀ x ∈ S, x.1 ∈ T) :
    IsBlockLocal (M.submatrix (lregEquiv Q R Eb).symm (lregEquiv Q R Eb).symm) T := by
  sorry

namespace QSpec

variable {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out]

omit [Fintype Out] in
-- SKEL unit=g15.lcp_real size=L route=env: prefix ∘ (lanes in |0⟩ ⊗ env); op j: block composite
/-- **A realization of the circuit on two lines is a realization of the original circuit**
(Section 15.2.2 as a refinement of block-local noise): the location `j` is the composite of its
block, regrouped by `lregEquiv`; the environment of a block is `LEb R Eb`; its initial state is
the effect of the prefix on the lanes in `|0⟩` and the initial environment. A location of the
original circuit is faulty only if a location of its block is (`lbad`); the faults of the prefix
are absorbed into the initial state.

**Scope restriction (class of noise):** as the module docstring. -/
theorem exists_real_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ)
    {F' : Finset (Fin (A.ln col R + 2))}
    (r : (A.lconv col R).circuit.AnyViewRealization (A.lconv col R).blk F') :
    ∃ r0 : A.circuit.AnyViewRealization A.blk (A.lbad col R F'),
      r0.real.toViewRealization.out = r.real.toViewRealization.out := by
  sorry

-- SKEL unit=g15.lcp_real size=M route=LevelReduction as exists_advNoise_wfill, key lpar
/-- **Adversarial noise on the circuit on two lines is adversarial noise on the original
circuit**: same outcome distribution, the rate of a location at most the sum of the rates of its
block. The preparations of the prefix cost nothing. -/
theorem exists_advNoise_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) {I : Type}
    [Fintype I]
    (ν : AdvNoise ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk) I) :
    ∃ ν₀ : AdvNoise (A.circuit.noisyViewAny A.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ ∑ y with A.lpar col R y = some L, ν.rate y := by
  sorry

-- SKEL unit=g15.lcp_real size=S route=as profileReduces_wfill; card_lpar_le, lpar_of_isInj
/-- **The two rates after the conversion to two lines**: noise with the rates `r` on the
converted circuit is noise on the original circuit with the rate `r true` at the injections and
`(7 R + 1) r false` at the other locations. -/
theorem profileReduces_lconv (A : QSpec Q n Out) (col : Q → ℕ) (R : ℕ) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I ((A.lconv col R).circuit.noisyViewAny (A.lconv col R).layout.blk)
      (A.circuit.noisyViewAny A.layout.blk) (A.lconv col R).injKind A.injKind r
      (fun b => if b then r true else (7 * R + 1 : ℕ) * r false) := by
  sorry

end QSpec

end MemTower

end HilbertMB
