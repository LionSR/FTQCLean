/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.UnencodeTower
import FTQCLean.ForMathlib.Probability.UnionBound

/-!
# Ancilla pairs from the unencoding tower as injected errors

The unencoding tower prepares an encoded ancilla pair whose residual Pauli error is, outside a
failure event, supported in a random region modulo the stabilizer subspace `Sp` of the ideal
pair (`CircuitMemory.AncillaQuality`; for the Steane tower `Steane.steane_ancillaQuality_lev`;
Gottesman `arXiv:1310.2984v3`, Section 6, lines 441–502; Fawzi–Grospellier–Leverrier
`arXiv:1808.03821`, Lemma 5). An error-tracking theorem on the blocks of the memory consumes an
error *vector* supported in a region (`SingleShotCirc.CompositeFailBound.inject`). This file
turns the first into the second:

* a representative `supportedRep Sp A J` of `A` modulo `Sp`, supported in `J` whenever `A` is
  supported in `J` modulo `Sp`, and zero otherwise; it is always supported in `J`, and it differs
  from `A` by an element of `Sp` when `A` is supported in `J` modulo `Sp`;
* the injected error of the two sectors: the `X` part (`pairInjX`) and the `Z` part
  (`pairInjZ`) of a Pauli error on the two blocks of the pair, in the coordinates of
  `CircuitMemory.pairSymp`, placed along a map `pl` of the qubits of the pair to the elementary
  locations of one sector of the memory; supported in the image of the region under `pl`;
* the injected errors of a family of pairs `k : Fin N` (`towerInjX`, `towerInjZ`) and the union
  bound on their failure events (`supply_of_fail_le`).

The joint law of the injected regions with the faults of the circuit is the subject of
`FTQCLean/FT/Noise/JointLaw.lean`; for it the enumerator bound of the bad families of the Steane
unencoding gadget is recorded here (`Steane.enumerator_unencodeGadget_bad_le`).

**Scope restriction (frame level; representative modulo `Sp`):** the injected error is the
representative, not the residual itself: the two differ by an element of the stabilizer
subspace `Sp` of the ideal pair, which may contain logical operators of the blocks (such as
`Z̄ ⊗ Z̄` for an encoded Bell pair). That such a difference does not change the outcome law of the
protocol is a statement about the ideal ancilla state, not proved here
(`docs/paper-gaps/gottesman_unencoding.tex`).
-/

open Finset

namespace CircuitMemory

open SmallSetFlip

/-! ### A representative supported in the region -/

section Rep

variable {ι : Type*}

/-- **A representative of `A` modulo `S` supported in `J`**: `A + x` for a witness `x ∈ S` of
`IsSupportedMod S A J`, and `0` if there is none. -/
noncomputable def supportedRep (S : Submodule F2 (ι → F2)) (A : ι → F2) (J : Finset ι) :
    ι → F2 :=
  open Classical in
  if h : IsSupportedMod S A J then A + h.choose else 0

/-- The representative is always supported in the region. -/
theorem supportedRep_ne_zero {S : Submodule F2 (ι → F2)} {A : ι → F2} {J : Finset ι} {q : ι}
    (hq : supportedRep S A J q ≠ 0) : q ∈ J := by
  unfold supportedRep at hq
  split_ifs at hq with h
  · exact h.choose_spec.2 q hq
  · exact absurd rfl hq

/-- When `A` is supported in `J` modulo `S`, the representative differs from `A` by an element
of `S`. -/
theorem add_supportedRep_mem {S : Submodule F2 (ι → F2)} {A : ι → F2} {J : Finset ι}
    (h : IsSupportedMod S A J) : A + supportedRep S A J ∈ S := by
  have e : A + supportedRep S A J = h.choose := by
    simp only [supportedRep, h, ↓reduceDIte]
    rw [← add_assoc]
    funext q
    simp [CharTwo.add_self_eq_zero]
  rw [e]
  exact h.choose_spec.1

end Rep

/-! ### The injected errors of a pair -/

section Pair

variable {Q E : Type*} [Fintype Q] [DecidableEq E]

/-- The coordinate of the `X` part of the qubit `o` of the pair in the coordinates of
`pairSymp`. -/
def xCoord (o : Q ⊕ Q) : (Q ⊕ Q) ⊕ (Q ⊕ Q) := Equiv.sumSumSumComm Q Q Q Q (Sum.inl o)

/-- The coordinate of the `Z` part of the qubit `o` of the pair in the coordinates of
`pairSymp`. -/
def zCoord (o : Q ⊕ Q) : (Q ⊕ Q) ⊕ (Q ⊕ Q) := Equiv.sumSumSumComm Q Q Q Q (Sum.inr o)

omit [Fintype Q] in
theorem xCoord_mem_pairRegion {J : Finset (Q ⊕ Q)} {o : Q ⊕ Q}
    (h : xCoord o ∈ pairRegion J) : o ∈ J := by
  rw [pairRegion, mem_map_equiv, xCoord, Equiv.symm_apply_apply] at h
  simpa [sympRegion] using h

omit [Fintype Q] in
theorem zCoord_mem_pairRegion {J : Finset (Q ⊕ Q)} {o : Q ⊕ Q}
    (h : zCoord o ∈ pairRegion J) : o ∈ J := by
  rw [pairRegion, mem_map_equiv, zCoord, Equiv.symm_apply_apply] at h
  simpa [sympRegion] using h

/-- **The injected `X` error of a pair**: the `X` part of the Pauli error `v` of the pair, in
the coordinates of `pairSymp`, placed along `pl` (the qubit `o` of the pair sits at the
elementary location `pl o` of the memory). -/
def pairInjX (pl : Q ⊕ Q → E) (v : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) : E → F2 :=
  fun e => ∑ o with pl o = e, v (xCoord o)

/-- **The injected `Z` error of a pair**: the `Z` part of the Pauli error `v` of the pair placed
along `pl`. -/
def pairInjZ (pl : Q ⊕ Q → E) (v : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2) : E → F2 :=
  fun e => ∑ o with pl o = e, v (zCoord o)

/-- The injected `X` error of an error supported in `pairRegion J` is supported in the image of
`J`. -/
theorem pairInjX_ne_zero {pl : Q ⊕ Q → E} {v : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2} {J : Finset (Q ⊕ Q)}
    (hv : ∀ c, v c ≠ 0 → c ∈ pairRegion J) {e : E} (he : pairInjX pl v e ≠ 0) :
    e ∈ J.image pl := by
  obtain ⟨o, ho, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  exact mem_image.2 ⟨o, xCoord_mem_pairRegion (hv _ hne), (mem_filter.1 ho).2⟩

/-- The injected `Z` error of an error supported in `pairRegion J` is supported in the image of
`J`. -/
theorem pairInjZ_ne_zero {pl : Q ⊕ Q → E} {v : (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2} {J : Finset (Q ⊕ Q)}
    (hv : ∀ c, v c ≠ 0 → c ∈ pairRegion J) {e : E} (he : pairInjZ pl v e ≠ 0) :
    e ∈ J.image pl := by
  obtain ⟨o, ho, hne⟩ := exists_ne_zero_of_sum_ne_zero he
  exact mem_image.2 ⟨o, zCoord_mem_pairRegion (hv _ hne), (mem_filter.1 ho).2⟩

end Pair

/-! ### The injected errors of a family of pairs -/

section Towers

variable {Q E : Type*} [Fintype Q] [DecidableEq Q] [DecidableEq E] {N : ℕ}

/-- The injected region of a family of pairs: the image of the regions `J k` of the pairs under
their placements `pl k`. -/
def towerInjReg (pl : Fin N → Q ⊕ Q → E) (J : Fin N → Finset (Q ⊕ Q)) : Finset E :=
  (univ.sigma J).image fun ko => pl ko.1 ko.2

/-- **The injected `X` error of a family of pairs**: the sum of the injected `X` errors of the
representatives of the residuals `A k` modulo `Sp k` supported in the regions `J k`. -/
noncomputable def towerInjX (pl : Fin N → Q ⊕ Q → E)
    (Sp : Fin N → Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)) (A : Fin N → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)
    (J : Fin N → Finset (Q ⊕ Q)) : E → F2 :=
  ∑ k, pairInjX (pl k) (supportedRep (Sp k) (A k) (pairRegion (J k)))

/-- **The injected `Z` error of a family of pairs.** -/
noncomputable def towerInjZ (pl : Fin N → Q ⊕ Q → E)
    (Sp : Fin N → Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)) (A : Fin N → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)
    (J : Fin N → Finset (Q ⊕ Q)) : E → F2 :=
  ∑ k, pairInjZ (pl k) (supportedRep (Sp k) (A k) (pairRegion (J k)))

omit [DecidableEq Q] in
/-- The injected `X` error of a family of pairs is supported in the injected region. -/
theorem towerInjX_ne_zero {pl : Fin N → Q ⊕ Q → E}
    {Sp : Fin N → Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)} {A : Fin N → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2}
    {J : Fin N → Finset (Q ⊕ Q)} {e : E} (he : towerInjX pl Sp A J e ≠ 0) :
    e ∈ towerInjReg pl J := by
  unfold towerInjX at he
  rw [Finset.sum_apply] at he
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨o, ho, rfl⟩ := mem_image.1 (pairInjX_ne_zero (fun c hc => supportedRep_ne_zero hc) hk)
  exact mem_image.2 ⟨⟨k, o⟩, mem_sigma.2 ⟨mem_univ _, ho⟩, rfl⟩

omit [DecidableEq Q] in
/-- The injected `Z` error of a family of pairs is supported in the injected region. -/
theorem towerInjZ_ne_zero {pl : Fin N → Q ⊕ Q → E}
    {Sp : Fin N → Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)} {A : Fin N → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2}
    {J : Fin N → Finset (Q ⊕ Q)} {e : E} (he : towerInjZ pl Sp A J e ≠ 0) :
    e ∈ towerInjReg pl J := by
  unfold towerInjZ at he
  rw [Finset.sum_apply] at he
  obtain ⟨k, -, hk⟩ := exists_ne_zero_of_sum_ne_zero he
  obtain ⟨o, ho, rfl⟩ := mem_image.1 (pairInjZ_ne_zero (fun c hc => supportedRep_ne_zero hc) hk)
  exact mem_image.2 ⟨⟨k, o⟩, mem_sigma.2 ⟨mem_univ _, ho⟩, rfl⟩

omit [DecidableEq Q] in
open Classical in
/-- **A family of ancilla pairs with bounded failure events supplies injected errors**
(Gottesman `arXiv:1310.2984v3`, Section 6; Fawzi–Grospellier–Leverrier `arXiv:1808.03821`,
Lemma 5). Let the residual of the pair `k` fail to be supported in its region
`pairRegion (R k ω)` modulo `Sp k` with probability at most `δ k` (the failure bound of
`AncillaQuality`). Then, outside the event that some residual is not supported in its region
modulo `Sp k`, of probability at most `∑ k, δ k`, the representative of every pair differs from
its residual by an element of `Sp k`; and always, the injected errors of both sectors are
supported in the injected region. These are the hypotheses on the injected errors of
`SingleShotCirc.CompositeFailBound.inject`. -/
theorem supply_of_fail_le {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Sp : Fin N → Submodule F2 ((Q ⊕ Q) ⊕ (Q ⊕ Q) → F2)}
    {A : Fin N → Ω → (Q ⊕ Q) ⊕ (Q ⊕ Q) → F2} {R : Fin N → Ω → Finset (Q ⊕ Q)}
    {δ : Fin N → ℝ}
    (h : ∀ k, ∑ ω with ¬ IsSupportedMod (Sp k) (A k ω) (pairRegion (R k ω)), μ ω ≤ δ k)
    (pl : Fin N → Q ⊕ Q → E) :
    ∑ ω with (∃ k, ¬ IsSupportedMod (Sp k) (A k ω) (pairRegion (R k ω))), μ ω ≤ ∑ k, δ k ∧
      (∀ ω, (∀ k, IsSupportedMod (Sp k) (A k ω) (pairRegion (R k ω))) →
        ∀ k, A k ω + supportedRep (Sp k) (A k ω) (pairRegion (R k ω)) ∈ Sp k) ∧
      (∀ ω e, towerInjX pl Sp (fun k => A k ω) (fun k => R k ω) e ≠ 0 →
        e ∈ towerInjReg pl fun k => R k ω) ∧
      (∀ ω e, towerInjZ pl Sp (fun k => A k ω) (fun k => R k ω) e ≠ 0 →
        e ∈ towerInjReg pl fun k => R k ω) := by
  refine ⟨?_, fun ω hω k => add_supportedRep_mem (hω k), fun ω e he => towerInjX_ne_zero he,
    fun ω e he => towerInjZ_ne_zero he⟩
  have hex := Finset.sum_filter_exists_le univ
    (fun k ω => ¬ IsSupportedMod (Sp k) (A k ω) (pairRegion (R k ω))) μ hμ0
  simp only [mem_univ, true_and] at hex
  exact hex.trans (sum_le_sum fun k _ => h k)

end Towers

end CircuitMemory

namespace FTQCLean.Tower.Steane

open CircuitMemory SmallSetFlip

/-- **The bad families of the Steane unencoding gadget** have enumerator at most `40 p` at rate
`p`, below the threshold `levelRatio 1 p ≤ 1/2` (Gottesman `arXiv:1310.2984v3`, Section 6, line
455; FGL `arXiv:1808.03821`, Lemma 5): the decoding gadget has `20` locations. -/
theorem enumerator_unencodeGadget_bad_le {Out O : Type} [Fintype O] [DecidableEq O]
    (X : OutCirc Out O) (n : ℕ) (o : O) {p : ℝ} (hp : 0 ≤ p)
    (hc : steane.levelRatio 1 p ≤ 1 / 2) :
    ((steaneUnenc.unencodeGadget 1 X n).bad o).enumerator (fun _ => p) ≤ 40 * p := by
  have h := steaneUnenc.enumerator_regFam_le_two_mul 1 X n o hp hc
  rw [card_steaneUnenc_loc] at h
  exact h.trans_eq (by norm_num)

end FTQCLean.Tower.Steane
