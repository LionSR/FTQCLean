/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PostselectedPrep
import FTQCLean.FT.Gadgets

/-!
# The verified cat state as a postselected preparation, without hypotheses

`FT.CatCheck.isFTPrepPost` (`FTQCLean.FT.Gadget.PostselectedPrep`) proves that the verification
of a cat state is a fault-tolerant postselected preparation for one fault, for every stabilizer
code whose code space is the line of the cat state, under three hypotheses: the checked pairs
connect the qubits (`hconn`), the code space is the line of the encoded `|0̄⟩` (`h0`) and contains
the cat state (`hcat`), with a distance hypothesis `S.DistGE 3`. This file discharges them for
the stabilizer of the cat state (Trivedi, NAT3045 (2026), Part 3, §2.2: the stabilizers
`X^{⊗n}`, `Z₁Z₂, …, Z_{n−1}Z_n`), `Gadget.catStab (n + 1)`, with the chain of checks
`(i, i + 1)` (`FT.CatCheck.chainPairs`).

**Stabilizer states.** A stabilizer that encodes no qubit (`S.numLogical = 0`) has distance
`DistGE d` for every `d` (`StabCode.distGE_of_numLogical_eq_zero`: its normalizer is the
stabilizer up to phases), its logical frames have no logical qubit, the code space is the line of
any encoded `|0̄⟩` (`StabCode.Frame.codeSpace_eq_span_encoderMatrix`), and every Kraus operator of
the ideal decoder sends every state to a multiple of the logical state, since the logical space
is one-dimensional. Hence a postselected preparation of such a code needs only propagation
(`FT.isFTPrepPost_of_numLogical_eq_zero`), for every number `t` of faults.

Source: R. Trivedi, NAT3045 lecture notes (2026), Part 3, §2.2 (verification of the cat state)
and §2.3 (preparation with verification and postselection); D. Gottesman, *Surviving as a
Quantum Computer in a Classical World* (draft of 31 March 2026), Section 12.1.3.

## Main definitions

* `FT.CatCheck.catFrame`, `FT.CatCheck.catZero`: a frame of least weight of the cat stabilizer
  and its encoded `|0̄⟩`.

## Main statements

* `StabCode.distGE_of_numLogical_eq_zero`, `StabCode.Frame.codeSpace_eq_span_encoderMatrix`.
* `FT.isFTPrepPost_of_numLogical_eq_zero`: postselected preparation of a stabilizer state from
  propagation alone.
* `FT.CatCheck.isFTPrepPost_chainPairs`: the verified cat state with the chain of checks, for
  every frame of least weight of the cat stabilizer.
* `FT.CatCheck.verifiedCat_isFTPrepPost`: the same for the chosen frame, with no hypothesis.
-/

open Matrix Finset Pauli

namespace StabCode

variable {ι lam κ : Type*} [Fintype ι] [Fintype lam]

/-- **A stabilizer state has every distance** (Gottesman, Theorem 3.4, p. 50, for `k = 0`): when
`S` encodes no qubit, its normalizer is `S` up to phases, so `S.DistGE d` for every `d`. -/
theorem distGE_of_numLogical_eq_zero {S : StabCode ι} (hk : S.numLogical = 0) (d : ℕ) :
    S.DistGE d := by
  rw [distGE_iff_symp, S.numLogical_eq_zero_iff.1 hk]
  exact fun v hv _ => hv

/-- A logical frame of a stabilizer encoding no qubit has no logical qubit. -/
theorem LogicalFrame.isEmpty_of_numLogical_eq_zero {S : StabCode ι} (L : S.LogicalFrame lam)
    (hk : S.numLogical = 0) : IsEmpty lam :=
  Fintype.card_eq_zero_iff.1 (L.card_eq.trans hk)

namespace Frame

variable [DecidableEq ι] [DecidableEq lam] {S : StabCode ι} (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState)

/-- **The code space of a stabilizer state is the line of its encoded `|0̄⟩`** (Gottesman,
Definition 3.6, p. 49, for `k = 0`). -/
theorem codeSpace_eq_span_encoderMatrix (hk : S.numLogical = 0) :
    S.codeSpace = ℂ ∙ (F.encoderMatrix z *ᵥ Pi.single 0 1) := by
  have hcol : F.encoderMatrix z *ᵥ Pi.single 0 1 = z.vec := by
    rw [F.toLogicalFrame.encoderMatrix_mulVec_single z 0,
      show (ofX (0 : lam → F2) : Pauli lam) = 1 from rfl, map_one]
    simp
  rw [hcol]
  have hz : z.vec ≠ 0 := by
    intro h
    have h1 := z.norm_eq
    simp [h] at h1
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_singleton_le_iff_mem]
    exact z.mem_codeSpace
  · rw [finrank_span_singleton hz, S.finrank_codeSpace_eq_one_iff.2 hk]

/-- For a stabilizer encoding no qubit, every Kraus operator of the ideal decoder sends every
state to a multiple of the logical state `|0⟩`: the logical space is one-dimensional. -/
theorem exists_decodeKraus_mulVec_eq_smul_of_numLogical_eq_zero
    (hk : S.numLogical = 0) (w : (ι → F2) → ℂ) (k : κ → F2) :
    ∃ α : ℂ, F.decodeKraus z k *ᵥ w = α • Pi.single 0 1 := by
  have := F.toLogicalFrame.isEmpty_of_numLogical_eq_zero hk
  refine ⟨(F.decodeKraus z k *ᵥ w) 0, funext fun x => ?_⟩
  rw [Subsingleton.elim x 0]
  simp

end Frame

end StabCode

namespace FT

variable {ι lam κ B : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] [Fintype B]

/-- **Postselected preparation of a stabilizer state from propagation** (Trivedi, NAT3045
(2026), Part 3, §2.3). Let `S` encode no qubit. If, with `s ≤ t` faults, every accepted output
of the gadget has at most `s` errors with respect to `S`, the gadget is a `t`-fault-tolerant
postselected preparation of the encoded state: condition (2) follows from condition (1), since
the ideal decoder of a stabilizer state returns multiples of the unique logical state. -/
theorem isFTPrepPost_of_numLogical_eq_zero {S : StabCode ι} (F : S.Frame lam κ)
    (z : F.toLogicalFrame.ZeroState) (hk : S.numLogical = 0) {t : ℕ}
    {P : Gadget ℕ Unit (ι → F2) B} {acc : B → Prop} [DecidablePred acc]
    (hacc : ∀ s ≤ t, ∀ W ∈ P s, ∀ c, acc c → W c *ᵥ (fun _ => 1) ∈ S.errorSpace s) :
    IsFTPrepPost t (F.codeReg z) (Pi.single 0 1) P acc :=
  IsFTPrepPost.of_line (fun s => S.errorSpace s) (fun _ _ => le_rfl)
    (F.sum_conjTranspose_decodeKraus_mul_self z) (by simp [dotProduct, Pi.single_apply])
    (fun _ _ w _ k => F.exists_decodeKraus_mulVec_eq_smul_of_numLogical_eq_zero z hk w k) hacc

namespace CatCheck

/-- A frame of least weight of the stabilizer of the `(n + 1)`-qubit cat state (Trivedi, NAT3045
(2026), Part 3, §2.2: generators `X^{⊗(n+1)}` and `Z₀Z_i`), with the generators `Gadget.catGen`. -/
noncomputable def catFrame (n : ℕ) :
    (Gadget.catStab (n + 1)).Frame (Fin (Gadget.catStab (n + 1)).numLogical) (Fin (n + 1)) :=
  (StabCode.exists_frame (Gadget.catStab_isBasis (n + 1))
    (Classical.choice (Gadget.catStab (n + 1)).exists_logicalFrame)).choose

theorem catFrame_isMinWeight (n : ℕ) : (catFrame n).IsMinWeight :=
  (StabCode.exists_frame (Gadget.catStab_isBasis (n + 1))
    (Classical.choice (Gadget.catStab (n + 1)).exists_logicalFrame)).choose_spec.2.2

/-- The encoded `|0̄⟩` of the frame `catFrame n`: a unit vector of the line of the cat state. -/
noncomputable def catZero (n : ℕ) : (catFrame n).toLogicalFrame.ZeroState :=
  Classical.choice (catFrame n).toLogicalFrame.nonempty_zeroState

/-- **The verified cat state with the chain of checks is a fault-tolerant postselected
preparation for one fault** (Trivedi, NAT3045 (2026), Part 3, §2.2, cases (1)–(3), and §2.3;
Gottesman, Section 12.1.3, eq. (12.6)): `FT.CatCheck.isFTPrepPost` with all its hypotheses
discharged, for the stabilizer of the `(n + 1)`-qubit cat state, the checks of the consecutive
pairs `(i, i + 1)` and every frame of least weight. -/
theorem isFTPrepPost_chainPairs (n : ℕ)
    (F : (Gadget.catStab (n + 1)).Frame lam κ) (z : F.toLogicalFrame.ZeroState)
    (hmin : F.IsMinWeight) :
    IsFTPrepPost 1 (F.codeReg z) (Pi.single 0 1) (gadget (chainPairs n)) (fun o => o = 0) :=
  isFTPrepPost (eq_zero_or_eq_one_of_chainPairs n) F z hmin
    (StabCode.distGE_of_numLogical_eq_zero (Gadget.numLogical_catStab (n + 1)) 3)
    (F.codeSpace_eq_span_encoderMatrix z (Gadget.numLogical_catStab (n + 1)))
    (Gadget.catState_mem_codeSpace (n + 1))

/-- **The verified cat state, with no remaining hypothesis** (Trivedi, NAT3045 (2026), Part 3,
§2.2 and §2.3): the verification of the `(n + 1)`-qubit cat state by the parity checks of the
consecutive pairs, accepting the runs whose checks all report even parity, is a fault-tolerant
postselected preparation with `t = 1` for the register of the cat stabilizer.

**Scope restriction:** frame model (Pauli faults recorded by `FT.CatCheck.Run`); the gate-level
statement is `PauliFrame.CatPrepCircuit.verifiedCat_isFTPrepPost`. -/
theorem verifiedCat_isFTPrepPost (n : ℕ) :
    IsFTPrepPost 1 ((catFrame n).codeReg (catZero n)) (Pi.single 0 1)
      (gadget (chainPairs n)) (fun o => o = 0) :=
  isFTPrepPost_chainPairs n (catFrame n) (catZero n) (catFrame_isMinWeight n)

end CatCheck

end FT
