/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotSlotMagicTower
import FTQCLean.FT.Tower.CSSSlotFrame
import FTQCLean.FT.SingleShotPairDelivers
import FTQCLean.FT.Tower.Steane.CSSTowerPrepares
import FTQCLean.FT.Tower.CSSInputDensity
import FTQCLean.FT.HGPSingleShotTowerLawUpTo

/-!
# The measured slots of the slot tower

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95), teleports a logical gate through the ancilla `(1 ⊗ U)|Φ⟩` (Section 6,
l.441–449), prepares that ancilla for the `π/8` gate in a concatenated code (l.449), and states
that the tower leaves "a small probability of complete failure of the ancilla, plus local
stochastic noise" (Section 7, l.573). In this library's construction a circuit `X'` prepares a CSS
state on the pair and the slots, every slot is measured once by a one-qubit non-Clifford
measurement, and only the decoded class of the outcomes is kept (`FTQCLean.Tower.slotTail`). In
the circuit type of the tower the slot measurements are placeholders. This file gives the
physical output of that construction and compares it with the ideal output of the tower.

The physical output `slotMeasured X' fr A F s'` at faults `F` and noisy record `s'` is `0` unless
the waits of the slots and the preparation of the placeholder record `0`; otherwise it is the sum,
over the slot outcomes `σ` of the decoded class `decBit X' s'` (read after the tracked `Z` frame
on the slots is added), of the state left on the pair by the measurement of the slots in the basis
adapted to the tracked `X` frame (`SlotCode.slotProjFr`), applied to the output of the faulted
circuit `X'` after the Pauli faults at the slot measurements (`slotErr`).

## Scope restrictions

* The basis of every slot measurement is chosen from the record of `X'` (the tracked `X` frame on
  that slot).
* A fault at the measurement of a slot is a Pauli fault on that slot before the measurement.
* The record keeps the decoded class of the slot outcomes and not the raw outcomes; the two
  locations of the placeholder of the decoded class carry no physical fault.
* The qubits of the pair have no wait location during the slot measurements.

## Main definitions

* `FTQCLean.Tower.slotErr`: the Pauli operator of the faults at the slot measurements.
* `FTQCLean.Tower.slotMeasured`: the physical output.

## Main statements

* `FTQCLean.Tower.conj_slotErr_towerOut`: if `X'` prepares `ρ`, the faulted output of `X'` after the
  faults at the slots is the probability of the ideal record times a Pauli conjugate of `ρ`.
* `FTQCLean.Tower.posSemidef_slotMeasured`, `FTQCLean.Tower.sum_trace_slotMeasured`,
  `FTQCLean.Tower.slotMagicPT_isOutput`: the physical outputs form a family of outputs.
* `FTQCLean.Tower.slotMeasured_eq_ideal`: outside the failure event the physical output of the
  slot tower is its ideal output for the encoded `T` pair.
* `FTQCLean.Tower.slotMagicPT_agreeUpTo`: the two families agree up to the failure bound of the
  slot tower.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory SingleShotBlocks.BlockCSS
open scoped ComplexOrder

namespace FTQCLean.Tower

/-! ### Two sums and two conjugations -/

section Aux

/-- A sum over the functions on `α ⊕ β` is a double sum over their two parts. -/
private theorem sum_sumElim {α β M : Type} [Fintype α] [DecidableEq α] [Fintype β]
    [DecidableEq β] [AddCommMonoid M] (f : (α ⊕ β → F2) → M) :
    ∑ s, f s = ∑ u : α → F2, ∑ v : β → F2, f (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow α β F2) _ _ fun σ => by
    simp [Equiv.sumArrowEquivProdArrow]

/-- A sum over the records of the tail that vanishes unless every wait and the preparation record
`0` is a sum over the outcome of the placeholder. -/
private theorem sum_tail_records {S M : Type} [Fintype S] [DecidableEq S] [AddCommMonoid M]
    (K : F2 → M) :
    ∑ v : S ⊕ Fin 2 → F2,
        (if (∀ j, v (Sum.inl j) = 0) ∧ v (Sum.inr 0) = 0 then K (v (Sum.inr 1)) else 0) =
      ∑ b, K b := by
  refine ((sum_sumElim _).trans (rfl : _ = ∑ u : S → F2, ∑ w : Fin 2 → F2,
    if (∀ j, u j = 0) ∧ w 0 = 0 then K (w 1) else 0)).trans ?_
  rw [Fintype.sum_eq_single 0 fun (a : S → F2) (ha : a ≠ 0) => sum_eq_zero fun c _ =>
    ite_eq_right_iff.2 fun h => absurd (funext h.1) ha]
  rw [← (piFinTwoEquiv fun _ => F2).symm.sum_comp, Fintype.sum_prod_type]
  simp

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **A Pauli conjugation keeps the trace.** -/
private theorem trace_pauli_conj (v : Symp ι F2) (M : Matrix (ι → F2) (ι → F2) ℂ) :
    (Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι) * M *
      (Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι))ᴴ).trace = M.trace := by
  rw [trace_eq_sum_ppCoef, trace_eq_sum_ppCoef]
  simp only [ppCoef_pauli_conj]
  exact sum_sum_add_right (fun x z => ppCoef M x z) _ _

/-- **A stabilizer of the state may be added to a Pauli conjugation of it.** -/
private theorem pauli_conj_add_stab {ρ : Matrix (ι → F2) (ι → F2) ℂ} (v : Symp ι F2)
    {y : Symp ι F2} (hy : y ∈ stateStab ρ) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι) * ρ *
        (Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι))ᴴ =
      Pauli.toMatrix (GenPauli.ofSymp (v + y) : Pauli ι) * ρ *
        (Pauli.toMatrix (GenPauli.ofSymp (v + y) : Pauli ι))ᴴ := by
  obtain ⟨P, hP, hPρ⟩ := hy
  conv_lhs => rw [← hPρ]
  rw [pauli_conj_conj]
  refine pauli_conj_eq_of_toSymp_eq ?_ ρ
  simp [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, hP]

end Aux

/-- **The frame-adapted measurement is linear** in the measured state. -/
private theorem SlotCode.slotProjFr_smul {S R : Type} [Fintype S] [DecidableEq S]
    (A : SlotCode S) (g σ : S → F2) (c : ℂ) (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProjFr g σ (c • ρ) = c • A.slotProjFr g σ ρ := by
  refine Matrix.ext fun u v => ?_
  simp only [SlotCode.slotProjFr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-! ### The physical output -/

section Physical

variable {Out O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
  (X' : OutCirc Out (O ⊕ S))

/-- **The Pauli operator of the faults at the slot measurements** (scope restriction of this
library's construction: a fault at the measurement of a slot is a Pauli fault on that slot before
the measurement): on the slot `j`, the fault at the wait of `j` read on the qubit of `j`; `0` on
`O`. -/
noncomputable def slotErr (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) :
    Symp (O ⊕ S) F2 :=
  Symp.mk (Sum.elim 0 fun j => Symp.x (slotFaults X' F (.inl j)) (.inl j))
    (Sum.elim 0 fun j => Symp.z (slotFaults X' F (.inl j)) (.inl j))

/-- **The physical output of the slot construction** (Gottesman `arXiv:1310.2984v3`, l.95, l.573),
for a tracking rule `fr` of `X'` and a slot code `A`, with faults `F` at the noisy record `s'`:
`0` unless the waits of the slots and the preparation of the placeholder record `0`; otherwise
the sum, over the outcomes `σ` whose decoded class, read after the tracked `Z` frame on the slots
is added, is the recorded bit `decBit X' s'`, of the state left on `O` by the measurement of the
slots in the basis adapted to the tracked `X` frame, applied to the faulted output of `X'` after
the faults at the slot measurements. -/
noncomputable def slotMeasured (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s' : (slotTail X').circ.Loc → F2) : Matrix (O → F2) (O → F2) ℂ :=
  if (∀ j, s' (Sum.inr (Sum.inl j)) = 0) ∧ s' (Sum.inr (Sum.inr 0)) = 0 then
    ∑ σ with A.dec (σ + fun j => Symp.z (fr fun l => s' (Sum.inl l)) (Sum.inr j)) =
        decBit X' s',
      A.slotProjFr (fun j => Symp.x (fr fun l => s' (Sum.inl l)) (Sum.inr j)) σ
        (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)) *
          X'.towerOut (headFaults X' F) (fun l => s' (Sum.inl l)) *
          (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)))ᴴ)
  else 0

variable {X'}

omit [Fintype O] [DecidableEq O] in
/-- **A slot without a faulty measurement carries no fault**: if the fault at the wait of the
slot `j` is `0`, the Pauli operator of the faults at the slot measurements is `0` on `j`. -/
theorem slotErr_slot_eq_zero {F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2} {j : S}
    (h : F (Sum.inr (Sum.inl j)) = 0) :
    slotErr X' F (.inl (.inr j)) = 0 ∧ slotErr X' F (.inr (.inr j)) = 0 := by
  have h0 : slotFaults X' F (.inl j) = 0 := by
    unfold slotFaults
    rw [h]
    exact map_zero _
  simp [slotErr, h0]

/-- **The faulted output of a preparing circuit after the faults at the slots** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.449–502): if `fr` prepares `ρ`, the output of `X'` with the
faults of the composite on `X'`, at the noisy record `s₁'`, after the faults at the slot
measurements, is the probability of the ideal record `s₁' + flip` times `ρ` conjugated by the
frame `fr s₁'`, the residual of `X'` and the faults at the slots. -/
theorem conj_slotErr_towerOut {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) (s₁' : X'.circ.Loc → F2) :
    Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)) *
        X'.towerOut (headFaults X' F) s₁' *
        (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)))ᴴ =
      (X'.circ.frag.recLaw (s₁' + X'.circ.frag.flip (headFaults X' F)) : ℂ) •
        (Pauli.toMatrix (GenPauli.ofSymp (fr s₁' + X'.residual fr (headFaults X' F)
            (s₁' + X'.circ.frag.flip (headFaults X' F)) + slotErr X' F) : Pauli (O ⊕ S)) * ρ *
          (Pauli.toMatrix (GenPauli.ofSymp (fr s₁' + X'.residual fr (headFaults X' F)
            (s₁' + X'.circ.frag.flip (headFaults X' F)) + slotErr X' F) : Pauli (O ⊕ S)))ᴴ) := by
  set P := (GenPauli.ofSymp (fr s₁') : Pauli (O ⊕ S))
  have e : X'.towerOut (headFaults X' F) s₁' =
      Pauli.toMatrix P⁻¹ * (Pauli.toMatrix P * X'.towerOut (headFaults X' F) s₁' *
        (Pauli.toMatrix P)ᴴ) * (Pauli.toMatrix P⁻¹)ᴴ := by
    rw [pauli_conj_conj, inv_mul_cancel, map_one]
    simp
  rw [e, X'.towerOut_of_prepares h, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.smul_mul, pauli_conj_conj, pauli_conj_conj]
  refine congrArg (fun M => (X'.circ.frag.recLaw (s₁' + X'.circ.frag.flip (headFaults X' F)) :
    ℂ) • M) (pauli_conj_eq_of_toSymp_eq ?_ ρ)
  simp only [GenPauli.toSymp_mul, GenPauli.toSymp_inv, GenPauli.toSymp_ofSymp,
    ZModModule.neg_eq_self, P]
  abel

open Classical in
/-- **The physical outputs are positive semidefinite** when `X'` prepares a density matrix. -/
theorem posSemidef_slotMeasured {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ) (hρ : MTower.IsDensity ρ)
    (A : SlotCode S) (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s' : (slotTail X').circ.Loc → F2) : (slotMeasured X' fr A F s').PosSemidef := by
  unfold slotMeasured
  split_ifs
  · refine posSemidef_sum _ fun σ _ => SlotCode.posSemidef_slotProjFr A _ σ ?_
    rw [conj_slotErr_towerOut h]
    refine (hρ.psd.mul_mul_conjTranspose_same _).smul ?_
    rw [X'.circ.frag.recLaw_eq_nsq]
    exact_mod_cast Noiseless.nsq_nonneg _
  · exact PosSemidef.zero

/-- **The traces of the physical outputs sum to `1`** when `X'` prepares a density matrix: the
outcomes of all decoded classes together are all the outcomes of the slot measurement, which is
complete, and the record of `X'` has total probability `1`. -/
theorem sum_trace_slotMeasured {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ) (hρ : MTower.IsDensity ρ)
    (A : SlotCode S) (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) :
    ∑ s', (slotMeasured X' fr A F s').trace = 1 := by
  have ht : ∀ s₁' : X'.circ.Loc → F2, ∑ b : F2, ∑ σ with
      A.dec (σ + fun j => Symp.z (fr s₁') (Sum.inr j)) = b,
        (A.slotProjFr (fun j => Symp.x (fr s₁') (Sum.inr j)) σ
          (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)) *
            X'.towerOut (headFaults X' F) s₁' *
            (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)))ᴴ)).trace =
        (X'.circ.frag.recLaw (s₁' + X'.circ.frag.flip (headFaults X' F)) : ℂ) := fun s₁' => by
    rw [sum_fiberwise, SlotCode.sum_trace_slotProjFr, conj_slotErr_towerOut h, trace_smul,
      trace_pauli_conj, hρ.trace_eq, smul_eq_mul, mul_one]
  refine (sum_sumElim (α := X'.circ.Loc) (β := S ⊕ Fin 2) _).trans ?_
  refine (sum_congr rfl fun s₁' _ => ?_).trans
    (X'.circ.frag.sum_recLaw_add_right (X'.circ.frag.flip (headFaults X' F)))
  refine (sum_congr rfl fun v _ => ?_).trans ((sum_tail_records _).trans (ht s₁'))
  unfold slotMeasured
  split_ifs with h1 h2 h2 <;>
    first | exact absurd h1 h2 | exact absurd h2 h1 | (rw [trace_sum]; rfl) | simp

end Physical

/-! ### The slot tower -/

section Tower

open Steane

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The physical outputs of the slot tower form a family of outputs**: they are positive
semidefinite and their traces over the noisy records sum to `1`. -/
theorem slotMagicPT_isOutput :
    (slotMagicPT C q A n).IsOutput
      (slotMeasured _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A) where
  psd F s' := posSemidef_slotMeasured
    (Steane.steane_cssState_prepares_lev (slotChoiCode (bellXCode C) (pairLogZ C q) A) n)
    (isDensity_cssRho _) A F s'
  sum_trace F _ := sum_trace_slotMeasured
    (Steane.steane_cssState_prepares_lev (slotChoiCode (bellXCode C) (pairLogZ C q) A) n)
    (isDensity_cssRho _) A F

/-- **The physical output of the slot tower is its ideal output outside the failure event**
(Gottesman `arXiv:1310.2984v3`, Section 6, l.441–449, and Section 7, l.573). For faults `F` on a
fault path `Φ` outside `slotFail C q A n`, at every noisy record `s'`, the physical output is the
probability of the ideal record `s' + flip F` times the encoded `T` pair conjugated by the frame
`decFr` at `s'` plus the residual `slotRes` of the tower at the ideal record. When the part of the
ideal record in the Steane tower has probability `0`, both sides vanish. -/
theorem slotMeasured_eq_ideal {Φ : Finset (slotMagicPT C q A n).out.circ.Loc}
    {F : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2}
    (hF : (slotMagicPT C q A n).out.circ.frag.Adm Φ F) (hf : ¬ slotFail C q A n Φ)
    (s' : (slotMagicPT C q A n).out.circ.Loc → F2) :
    slotMeasured _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A F s' =
      (slotMagicPT C q A n).ideal (cssPairInRho C (teleState (Clifford.tGate q))) F s' := by
  unfold slotMeasured PairTower.ideal
  set X' := steaneUnenc.lev (slotPrep C q A) n with hX'
  set fr₁ := steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n with hfr₁
  set V := slotChoiCode (bellXCode C) (pairLogZ C q) A with hV
  set G := headFaults X' F with hG
  set s := s' + (slotMagicPT C q A n).out.circ.frag.flip F with hsdef
  have hP : X'.Prepares fr₁ (cssRho V) := steane_cssState_prepares_lev V n
  have hs₁ : (fun l => s (Sum.inl l)) = (fun l => s' (Sum.inl l)) + X'.circ.frag.flip G :=
    funext fun l => congrArg (s' (Sum.inl l) + ·) (flip_slotTail_inl X' F l)
  have hw : ∀ j, s (Sum.inr (Sum.inl j)) = s' (Sum.inr (Sum.inl j)) := fun j =>
    (congrArg (s' (Sum.inr (Sum.inl j)) + ·) (flip_slotTail_gate X' F j)).trans (add_zero _)
  have hp : s (Sum.inr (Sum.inr 0)) = s' (Sum.inr (Sum.inr 0)) :=
    (congrArg (s' (Sum.inr (Sum.inr 0)) + ·) (flip_slotTail_prep X' F)).trans (add_zero _)
  have hrec : (slotMagicPT C q A n).out.circ.frag.recLaw s =
      (if (∀ j, s' (Sum.inr (Sum.inl j)) = 0) ∧ s' (Sum.inr (Sum.inr 0)) = 0 then 2⁻¹ else 0) *
        X'.circ.frag.recLaw ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) := by
    refine (Frag.recLaw_glue_tailFrag X'.circ.frag (slotIn X') s).trans ?_
    rw [hs₁]
    simp only [hw, hp]
  have hr : slotBaseRes C q A n F s =
      X'.residual fr₁ G ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) := by
    unfold slotBaseRes
    rw [hs₁]
  rw [hrec]
  by_cases hc : (∀ j, s' (Sum.inr (Sum.inl j)) = 0) ∧ s' (Sum.inr (Sum.inr 0)) = 0
  swap
  · rw [ite_eq_right hc, ite_eq_right hc, zero_mul, Complex.ofReal_zero, zero_smul]
  rw [ite_eq_left hc, ite_eq_left hc]
  by_cases hs : X'.circ.frag.recLaw ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) = 0
  · rw [hs, mul_zero, Complex.ofReal_zero, zero_smul]
    refine sum_eq_zero fun σ _ => ?_
    refine (congrArg (A.slotProjFr _ σ) (conj_slotErr_towerOut hP F _)).trans ?_
    rw [hs, Complex.ofReal_zero, SlotCode.slotProjFr_smul, zero_smul]
  obtain ⟨y, hy, hres, -, hav⟩ := slotRes_spec C q A n hF hf (s := s) (by rwa [hs₁])
  set r := slotBaseRes C q A n F s with hrdef
  set e := r + y + slotErr X' F with he
  have hav' : A.mal.Avoiding (univ.filter fun i => e (.inl (.inr i)) ≠ 0 ∨
      e (.inr (.inr i)) ≠ 0) := hav.mono fun i hi => by
    have hi := ((@mem_filter _ _ _ _ _).1 hi).2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hΦ : (Sum.inr (Sum.inl i) : (slotMagicPT C q A n).out.circ.Loc) ∈ Φ
    · exact Or.inr (Or.inr hΦ)
    · obtain ⟨h1, h2⟩ := slotErr_slot_eq_zero (X' := X') (hF.1 _ hΦ)
      rcases hi with hi | hi
      · left
        simpa [he, h1] using hi
      · right; left
        simpa [he, h2] using hi
  have hterm : ∀ σ, A.slotProjFr (fun j => Symp.x (fr₁ fun l => s' (Sum.inl l)) (Sum.inr j)) σ
      (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli ((Q ⊕ Q) ⊕ S)) *
        X'.towerOut G (fun l => s' (Sum.inl l)) *
        (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) =
      (X'.circ.frag.recLaw ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) : ℂ) •
        A.slotProjFr (fun j => Symp.x (fr₁ fun l => s' (Sum.inl l)) (Sum.inr j)) σ
          (Pauli.toMatrix (GenPauli.ofSymp ((fr₁ fun l => s' (Sum.inl l)) + e) :
              Pauli ((Q ⊕ Q) ⊕ S)) * cssRho V *
            (Pauli.toMatrix (GenPauli.ofSymp ((fr₁ fun l => s' (Sum.inl l)) + e) :
              Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) := fun σ => by
    refine (congrArg (A.slotProjFr _ σ) (conj_slotErr_towerOut hP F _)).trans ?_
    have hv : ∀ a : Symp ((Q ⊕ Q) ⊕ S) F2, a + r + slotErr X' F + y = a + e := fun a => by
      rw [he]
      abel_nf
    rw [← hr, pauli_conj_add_stab _ (mem_stateStab_cssRho hy), hv, SlotCode.slotProjFr_smul]
  rw [sum_congr rfl fun σ _ => hterm σ, ← smul_sum,
    sum_slotProjFr_frame_magicPair C q A _ e hav' (decBit X' s'), smul_smul]
  have hres' : (slotMagicPT C q A n).res F s = Symp.comap Sum.inl (r + y) := hres
  have hfr : (slotMagicPT C q A n).fr s' = Symp.comap Sum.inl (fr₁ fun l => s' (Sum.inl l)) +
      Symp.mk 0 (decBit X' s' • pairLogZ C q) := rfl
  have he0 : Symp.comap Sum.inl (slotErr X' F) = 0 := by
    funext i
    rcases i with i | i <;> simp [slotErr]
  rw [hres', hfr, map_add, map_add, map_add, he0, add_zero, mul_comm, Complex.ofReal_mul]
  push_cast
  congr 3 <;> abel_nf

/-- **The physical outputs of the slot tower agree with its ideal outputs up to the failure
bound** (Gottesman `arXiv:1310.2984v3`, Section 7, l.573: "a small probability of complete
failure of the ancilla, plus local stochastic noise"). Let `b` bound the enumerator of the bad
sets of the slot code at every rate `x ≥ 0`. Below `pairThreshold`, the fault paths on which the
two families differ have probability at most the failure bound of `slotMagicPT_quality`. -/
theorem slotMagicPT_agreeUpTo {b : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ x → A.mal.enumerator (fun _ => x) ≤ b x) :
    (slotMagicPT C q A n).AgreeUpTo
      (slotMeasured _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A)
      ((slotMagicPT C q A n).ideal (cssPairInRho C (teleState (Clifford.tGate q))))
      pairThreshold (fun p => Fintype.card (slotPrep C q A).circ.Loc *
        (p * steane.levelRatio 1 p ^ (2 ^ n - 1)) + b (41 * p)) :=
  PairTower.AgreeUpTo.of_fail (fail := slotFail C q A n)
    (fun _ _ hF hf s' => slotMeasured_eq_ideal C q A n hF hf s')
    (slotMagicPT_quality C q A n hb).fail_le

end Tower

end FTQCLean.Tower
