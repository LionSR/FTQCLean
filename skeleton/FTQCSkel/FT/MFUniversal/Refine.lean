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

/-- A combination of operators of `S m` times a combination of products of one operator of `S l`
for each of the first `m` steps is a combination of such products for the first `m + 1` steps. -/
theorem mul_mem_span_prodSet {S : ℕ → Set (Matrix L L ℂ)} {m : ℕ} {A B : Matrix L L ℂ}
    (hA : A ∈ Submodule.span ℂ (S m)) (hB : B ∈ Submodule.span ℂ (prodSet S m)) :
    A * B ∈ Submodule.span ℂ (prodSet S (m + 1)) := by
  have h := Submodule.mul_mem_mul hA hB
  rw [Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨X, hX, _, ⟨Y, hY, rfl⟩, rfl⟩
  refine ⟨Function.update Y m X, fun l hl => ?_, ?_⟩
  · by_cases h : l = m
    · subst h
      simpa using hX
    · rw [Function.update_of_ne h]
      exact hY l (by omega)
  · rw [prodUpTo_succ, Function.update_self]
    congr 1
    exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm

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
  induction N with
  | zero =>
    rintro _ ⟨Y, -, rfl⟩
    exact Submodule.subset_span ⟨Y, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
  | succ N ih =>
    rintro _ ⟨Y, hY, rfl⟩
    have hsplit : (List.range (N + 1)).flatMap sub = (List.range N).flatMap sub ++ sub N := by
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    simp only [hsplit] at hY ⊢
    rw [List.length_append, prodUpTo_add]
    refine mul_mem_span_prodSet (h N (by omega) _ fun i hi => ?_)
      (ih (fun l hl => h l (by omega)) ⟨Y, fun p hp => ?_, rfl⟩)
    · have hi' := hY (((List.range N).flatMap sub).length + i) (by
        rw [List.length_append]
        omega)
      rwa [List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
        List.getD_eq_getElem _ _ hi] at hi'
    · have hp' := hY p (by
        rw [List.length_append]
        omega)
      rwa [List.getD_append _ _ _ _ hp] at hp'

/-- The total lengths of the first `a` and of the first `b ≥ a` groups. -/
theorem sum_map_range_le (g : ℕ → ℕ) {a b : ℕ} (h : a ≤ b) :
    ((List.range a).map g).sum ≤ ((List.range b).map g).sum := by
  induction b, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    rw [List.sum_range_succ]
    omega

/-- **The entries of a concatenation of groups**: the entry `start l + i` of the concatenation of
the groups `sub 0, …, sub (N - 1)` is the entry `i` of the group `sub l`, where `start l` is the
total length of the groups before `l`. -/
theorem getD_flatMap_range {α : Type} (sub : ℕ → List α) (len : ℕ → ℕ)
    (hlen : ∀ l, (sub l).length = len l) (d : α) :
    ∀ N, ∀ l < N, ∀ i < len l,
      ((List.range N).flatMap sub).getD (((List.range l).map len).sum + i) d = (sub l).getD i d
  | 0, _, hl, _, _ => absurd hl (Nat.not_lt_zero _)
  | N + 1, l, hl, i, hi => by
    have hflat : ((List.range N).flatMap sub).length = ((List.range N).map len).sum := by
      rw [List.length_flatMap]
      simp only [hlen]
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hl with hl | rfl
    · have hle := sum_map_range_le len (Nat.succ_le_of_lt hl)
      rw [List.sum_range_succ] at hle
      rw [List.getD_append _ _ _ _ (by omega)]
      exact getD_flatMap_range sub len hlen d N l hl i hi
    · rw [List.getD_append_right _ _ _ _ (by omega), hflat, Nat.add_sub_cancel_left]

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
