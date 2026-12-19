/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Meas146Lead
import FTQCSkel.FT.ExRec.Meas146Rect

/-!
# Theorem 14.6 with measurement gadgets

Gottesman's Theorem 14.6: let `C` be a circuit starting with preparations and ending with
measurements and `FT(C)` a fault-tolerant simulation of it by a code with one logical system per
block. Adversarial stochastic noise on `FT(C)` with rates `p_M` is equivalent to adversarial
stochastic noise on `C` whose rate at a location `L` is at most the sum over the minimal
malignant sets `S` of the exRec of `L` of `∏_{M ∈ S} p_M` (eq. (14.42)).

Here `C` and `FT(C)` are circuits with measurements, classical memory and feed-forward
(`HilbertStrip.CMCircuit`), `FT(C)` is compiled from the gadgets of a protocol
(`HilbertMB.SegLevel`), and the gadgets are fault tolerant in the sense of `SegLevel.IsFTM`:
preparation, gate, **measurement** and error correction gadgets with the properties of
Definitions 10.10–10.18, the measurement gadgets with a classical outcome and no condition on
the measured blocks. The \*-decoder is the unitary one of Section 14.4.2.

## Main statements

* `SegLevel.IsFTF.isFTM`: the earlier hypothesis (every gadget outputs filtered states on all
  its blocks) implies the present one.
* `SegLevel.correctAt_meas`, `SegLevel.decSim_correctBy_meas` (**Theorem 14.1**): the exRecs
  with at most `t` faults are correct, measurement exRecs included.
* `SegLevel.exists_reduced_noise_meas` (**Theorem 14.6**, eq. (14.42)): the reduced noise, its
  rates, the size and the place of the minimal malignant sets; at a measurement location
  these are malignant sets of the untruncated exRec, as printed.
* `Compile.read_dec_of_const`: for a circuit ending with measurements, whose output is read in
  the classical memory, the readout hypothesis `SegLevel.read_dec` holds.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.1, 14.4–14.8, Procedure 14.1, Theorem 14.1,
Lemma 14.5, Theorem 14.6 (eq. (14.42)).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y]
  [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb] (Q : BlockCode Y Lb Rb)

/-- The states passing the filters of the blocks of `S` pass the filters, at least as large, of
the blocks of a subset of `S`. -/
theorem gFilt_mul_gFilt_of_subset {T S : Finset B} (hTS : T ⊆ S) {r r' : B → ℕ}
    (h : ∀ b ∈ T, r b ≤ r' b) : Q.gFilt T r' * Q.gFilt S r = Q.gFilt S r := by
  rw [gFilt, gFilt, piKron_mul]
  congr 1
  funext b
  by_cases hT : b ∈ T
  · simp only [hT, hTS hT, ↓reduceIte]
    exact Q.filt_mono _ _ (h b hT)
  · simp only [hT, ↓reduceIte]
    exact Matrix.one_mul _

end BlockCode

namespace Compile

variable {B B' W Lb Lb' Rb Out : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']
  [Fintype W] [DecidableEq W] [Fintype Lb] [DecidableEq Lb] [Fintype Lb'] [DecidableEq Lb']
  [Fintype Rb] [DecidableEq Rb] [DecidableEq Out]

omit [DecidableEq B'] in
/-- **The readout of a circuit ending with measurements** (Gottesman, Theorem 14.6: the circuit
ends with measurements): when the output is a function of the classical memory alone, the
readout of the compiled circuit is the readout of the decoded register, whatever the code. -/
theorem read_dec_of_const (Q : BlockCode (W → Lb') Lb Rb) (eb : B' ≃ B × W) (a o : Out) :
    Matrix.diagonal (fun _ : B' → Lb' => if a = o then (1 : ℂ) else 0) =
      (gd Q eb)ᴴ *
        (Matrix.diagonal (fun _ : B → Lb => if a = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B → Rb) (B → Rb) ℂ)) * gd Q eb := by
  have hgd : (gd Q eb)ᴴ * gd Q eb = 1 := by
    rw [gd, conjTranspose_submatrix, ← Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Q.gDec_isometry, submatrix_one_equiv]
  by_cases h : a = o
  · simp [h, hgd]
  · simp [h]

end Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
  (r : C'.ViewLocalRealization blk' Eb F') (e₀ : W → Eb) {t : ℕ}

open scoped Classical in
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **Gadgets with filtered outputs on all their blocks are fault tolerant in the present
sense**: the hypothesis `SegLevel.IsFT` implies `SegLevel.IsFTM`. -/
theorem IsFTF.isFTM {H : SegLevel C Λ C' blk' W Le Lg Rb} (hft : H.IsFT t) : H.IsFTM t where
  ec := hft.isECFT
  gad r e₀ j m ρ h :=
    (hft.gad r e₀ j m ρ (fun _ ha => absurd ha (Finset.notMem_empty _)) h).mono_out
      (BlockCode.gFilt_mul_gFilt_of_subset _ (Λ.outBlk_subset j) fun _ _ => le_rfl)

omit [Fintype Out] in
/-- **Theorem 14.1 for a level with measurement gadgets** (Gottesman, Theorem 14.1): the
rectangle of a location that Procedure 14.1 leaves good is correct. -/
theorem correctAt_meas (hft : H.IsFTM t) {j : Fin (n + 2)} (hj : j ∉ H.bad t F') :
    (H.decWitness r e₀ (H.bad t F')).CorrectAt j := by
  obtain ⟨G, hG⟩ := H.exists_goodLoc_meas r e₀ hft hj
  refine ⟨G, fun m => ?_⟩
  rw [hG]
  exact H.decRect_state_filt_ec r e₀ hft.ec hj m

omit [Fintype Out] in
/-- **Theorem 14.1 for the decoded simulation of a level with measurement gadgets**
(Gottesman, Theorem 14.1 with Definition 10.5): the exRecs with at most `t` faults, measurement
exRecs included, are correct. -/
theorem decSim_correctBy_meas [Nonempty B'] (hft : H.IsFTM t) :
    H.decSim.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
  fun r _ hj => H.correctAt_meas r.real _ hft hj

/-- **Theorem 14.6 with measurement gadgets** (Gottesman, Theorem 14.6, eq. (14.42)). Let `C'`
be compiled from `C` by gadgets that are fault tolerant for a code correcting `t` errors,
measurement gadgets included (`SegLevel.IsFTM`). Every adversarial stochastic noise `ν` on `C'`
(block-local faults) is simulated, with the same outcome distribution, by an adversarial
stochastic noise on `C` whose rate at a location `j` is the sum over the minimal malignant sets
of the exRec of `j` of the products of the rates of their locations. These sets have more than
`t` locations and lie in the exRec of `j`; they are the minimal sets malignant for the exRec
truncated in some way, and at a location with no outgoing link (a measurement) each is
malignant for the untruncated exRec. -/
theorem exists_reduced_noise_meas [Nonempty B'] (hft : H.IsFTM t) {I : Type*} [Fintype I]
    (ν : AdvNoise (C'.noisyViewAny blk') I) :
    ∃ ν' : AdvNoise (C.noisyViewAny Λ.blk) I, ν'.out = ν.out ∧
      (∀ j, ν'.rate j = ∑ T ∈ H.decSim.pre (H.decSim.minMal t j), ∏ x ∈ T, ν.rate x) ∧
      (∀ j, ∀ U ∈ H.decSim.minMal t j, t + 1 ≤ #U ∧ U ⊆ Λ.W.exRec j fun _ => false) ∧
      ∀ j, (∀ k, Λ.W.prod k ≠ j) → ∀ U ∈ H.decSim.minMal t j,
        H.decSim.MalAt t j (fun _ => false) U := by
  have hc : H.decSim.CorrectBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) :=
    H.decSim_correctBy_meas hft
  refine ⟨(H.decSim.malLevelReduction t hc).reduce ν,
    (H.decSim.malLevelReduction t hc).reduce_out ν, fun _ => rfl,
    fun j U hU => ⟨DecSim.lt_card_of_mem_minMal hc hU, DecSim.minMal_subset_exRec hU⟩,
    fun j hj U hU => (DecSim.anyMal_iff_of_forall_prod_ne hj).mp (DecSim.mem_minMal.mp hU).2.1⟩

end SegLevel

end HilbertMB
