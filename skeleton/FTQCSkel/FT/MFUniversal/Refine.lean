/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertCompiledECLevel
import FTQCSkel.FT.MFUniversal.Gadget

/-!
# Theorem 12.5 for the measurement-free Steane EC gadget (Section 15.3.1, Figure 15.5)

The measurement-free gadget of `FTQCSkel.FT.MFUniversal.Gadget` refines the Steane EC gadget with
verified ancillas location by location: the locations replacing a location act on its qubits and
compose to combinations of its Kraus operators. Products of one operator per location of the
refined gadget, ideal outside a fault path `F` and arbitrary on the qubits of the faulty
locations, are therefore combinations of such products for the gadget with measurements, with
the fault path `F.image mfGrp`: a group of locations containing a fault composes to an operator
on the qubits of the refined location. The ECRP and ECCP of the gadget with measurements
(`SteaneCh.ftSl_mem`, `Stab.steaneEC_envExt_isECb`) are linear in the operator, so they pass to
the measurement-free gadget, with as many faults as faulty locations: a fault in a reset or in a
`CNOT` onto a copy of a record, which may also flip the qubit read by the later copies, counts
as one faulty measurement.

## Main statements

* `prodSet_flatMap_subset`: products along a refined list of locations.
* `prodSet_mfLocSet_subset`: the measurement-free gadget against the gadget with measurements.
* `isECb_mfChain` (**Theorem 12.5 for the measurement-free Steane EC gadget, arbitrary
  block-local CP faults, `t = 1`**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figure 15.5), Definitions 10.2, 10.3, 10.17, 10.18,
Theorem 12.5.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MFSteane

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice SteaneCh
  BlockCode Stab EnvCode DepthOne CompiledEC

section Generic

variable {L : Type} [Fintype L] [DecidableEq L]

-- SKEL unit=g15.mu_refine size=M route=induction on N; Submodule.span_mul_span; prodUpTo of append
/-- **Products along a refined list of locations**: if every product of one operator per
location of the group `sub l` is a combination of operators of `S l`, every product of one
operator per location of the concatenation of the groups is a combination of products of one
operator of `S l` per group. -/
theorem prodSet_flatMap_subset (N : ℕ) (sub : ℕ → List (Set (Matrix L L ℂ)))
    (S : ℕ → Set (Matrix L L ℂ))
    (h : ∀ l < N, ∀ Y : ℕ → Matrix L L ℂ, (∀ i, ∀ hi : i < (sub l).length, Y i ∈ (sub l)[i]) →
      prodUpTo Y (sub l).length ∈ Submodule.span ℂ (S l)) :
    prodSet (fun p => ((List.range N).flatMap sub).getD p ∅)
        ((List.range N).flatMap sub).length ⊆ Submodule.span ℂ (prodSet S N) := by
  sorry

end Generic

-- SKEL unit=g15.mu_refine size=M route=no fault: listProds_mfSub; else supported on ftSupp l
/-- **A group of locations of the measurement-free gadget composes to an operator allowed at the
location it refines**: a combination of ideal Kraus operators if no location of the group is
faulty, an operator on the qubits of the location otherwise. -/
theorem prodUpTo_group_mem (F : Finset ℕ) {l : ℕ} (hl : l < 118) (Y : ℕ → Matrix Reg2 Reg2 ℂ)
    (hY : ∀ i < mlen l, Y i ∈ mfLocSet F (mfStart l + i)) :
    prodUpTo Y (mlen l) ∈ Submodule.span ℂ (ftLocSet (F.image mfGrp) l) := by
  sorry

-- SKEL unit=g15.mu_refine size=M route=prodSet_flatMap_subset with the groups of mfLocSet F
/-- **The measurement-free gadget against the gadget with measurements**: every product of one
operator per location of the measurement-free gadget, ideal outside `F` and arbitrary on the
qubits of the locations of `F`, is a combination of such products for the Steane EC gadget with
verified ancillas and the fault path `F.image mfGrp`. -/
theorem prodSet_mfLocSet_subset (F : Finset ℕ) :
    prodSet (mfLocSet F) mfN ⊆ Submodule.span ℂ (prodSet (ftLocSet (F.image mfGrp)) 118) := by
  sorry

theorem card_image_mfGrp_le (F : Finset ℕ) : (F.image mfGrp).card ≤ F.card :=
  Finset.card_image_le

-- SKEL unit=g15.mu_refine size=M route=as CompiledEC.isECb_chain: esl_chain_mem, ftSl_mem, mono
/-- **Theorem 12.5 for the measurement-free Steane EC gadget, as any chain of maps on the qubits
of one block** (Gottesman, Section 15.3.1, Figure 15.5; Definitions 10.17, 10.18, `t = 1`, plain
location count): if the maps at the faulty locations `F` act on the qubits of their locations
and their environments and the others are ideal Kraus operators times environment operators,
every Kraus operator of the chain satisfies the decoded ECRP and ECCP of the Steane code, the
ancillas, the record bits, the verification qubits and the environments in the syndrome
register, with `#F` faults. -/
theorem isECb_mfChain {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE2 Eb)
    (f : ℕ → KFam (Reg2 × (ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l < mfN, l ∈ F → ∀ k, IsBlockLocal ((f (a0 + l)).op k) (mfSupp l))
    (hid : ∀ l < mfN, l ∉ F → ∀ k, ∃ g A, (f (a0 + l)).op k = (mfGate l).op g ⊗ₖ A)
    (p : (KFam.chain f a0 mfN).idx) :
    (sCode.envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 ((KFam.chain f a0 mfN).op p)) F.card := by
  sorry

end MFSteane

end HilbertMB
