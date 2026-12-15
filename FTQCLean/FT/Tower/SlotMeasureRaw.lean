/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.SlotMeasurePhysical
import FTQCLean.FT.HGPSingleShotTowerLawRefine

/-!
# The raw slot outcomes in the record of the slot tower

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95), allows classical computation in zero time (l.125), and states that the
tower of an ancilla leaves "a small probability of complete failure of the ancilla, plus local
stochastic noise" (Section 7, l.573). In this library's construction the slot tower
(`FTQCLean.Tower.slotMagicPT`) prepares a CSS state on the pair and the slots and measures every
slot once by a one-qubit non-Clifford measurement; the physical output of
`FTQCLean/FT/Tower/SlotMeasurePhysical.lean` keeps only the decoded class of the outcomes. This
file records the raw outcomes as well.

The record of the slot tower has one location for every slot, the location of its measurement.
In the raw physical output `slotMeasuredRaw X' fr A F s'` the outcome of slot `j` is the value of
the record `s'` at the location of the measurement of `j`, and the output is `0` unless the
recorded class bit is the decoded class of these outcomes (read after the tracked `Z` frame on
the slots is added). Summing the raw outputs over the outcomes gives the physical output with the
decoded class only (`sum_slotMeasuredRaw_fibre`). A `Z` fault on a slot before its measurement
flips the recorded outcome of that slot (`slotMeasuredRaw_of_slotErr_eq_add`).

Outside the failure event every raw outcome leaves a nonnegative multiple of the same Pauli
conjugate of the encoded `T` pair (`slotMeasuredRaw_eq_smul`). So the raw family is the ideal
family of the tower spread over the raw records with weights `slotWeight`, the ratio of the
trace of a raw output to the trace of its class (`slotMeasuredRaw_eq_idealRaw`), and this
spread family refines the ideal family (`slotIdealRaw_refines`).

## Conventions that remain

* The location of the measurement of a slot has the operation `wait` in the circuit type of the
  tower: the type of operations has no non-Clifford measurement. Its record carries the raw
  outcome of the measurement, and a fault there is a Pauli fault on the slot before the
  measurement.
* The class bit sits at the two placeholder locations of the tail (`FTQCLean.Tower.tailFrag`),
  which carry no physical fault. With the raw outcomes in the record, the class bit is a function
  of the record computed in zero time (l.125).
* The basis of every slot measurement is chosen from the record of the Steane tower (the tracked
  `X` frame on that slot).

## Main definitions

* `FTQCLean.Tower.slotSet`, `FTQCLean.Tower.slotCoarse`: a record with given slot coordinates,
  and with the slot coordinates set to `0`.
* `FTQCLean.Tower.slotMeasuredRaw`: the physical output with the raw slot outcomes.
* `FTQCLean.Tower.slotWeight`: the weight of a raw record inside its class.
* `FTQCLean.Tower.slotIdealRaw`: the ideal family of the slot tower spread over the raw records.
* `FTQCLean.Tower.slotIdealRaw_refines`: the spread family refines the ideal family.

## Main statements

* `FTQCLean.Tower.sum_slotMeasuredRaw_fibre`: summing over the raw outcomes gives `slotMeasured`.
* `FTQCLean.Tower.slotMeasuredRaw_of_slotErr_eq_add`: a `Z` fault on a slot flips its outcome.
* `FTQCLean.Tower.slotMagicPT_isOutput_raw`: the raw outputs form a family of outputs.
* `FTQCLean.Tower.slotMeasuredRaw_eq_smul`: outside the failure event every raw outcome leaves a
  nonnegative multiple of the Pauli conjugate of the encoded `T` pair in the ideal output.
* `FTQCLean.Tower.slotMeasuredRaw_eq_idealRaw`, `FTQCLean.Tower.slotMagicPT_agreeUpTo_raw`: outside
  the failure event the raw output is the spread ideal output, and the two families agree up to
  the failure bound of the slot tower.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory SingleShotBlocks.BlockCSS
open scoped ComplexOrder

namespace FTQCLean.Tower

/-! ### Auxiliary facts on matrices -/

section Aux

/-- **A positive semidefinite matrix whose trace has real part `0` is `0`.** -/
private theorem PosSemidef.eq_zero_of_trace_re {ι : Type} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) (h : M.trace.re = 0) : M = 0 :=
  hM.trace_eq_zero_iff.1 (Complex.ext h (Complex.le_def.1 hM.trace_nonneg).2.symm)

/-- **The trace of a positive semidefinite matrix has nonnegative real part.** -/
private theorem PosSemidef.trace_re_nonneg {ι : Type} [Fintype ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) : 0 ≤ M.trace.re :=
  (Complex.le_def.1 hM.trace_nonneg).1

/-- **The frame-adapted measurement is linear** in the measured state. -/
private theorem SlotCode.slotProjFr_smul' {S R : Type} [Fintype S] [DecidableEq S]
    (A : SlotCode S) (g σ : S → F2) (c : ℂ) (ρ : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProjFr g σ (c • ρ) = c • A.slotProjFr g σ ρ := by
  refine Matrix.ext fun u v => ?_
  simp only [SlotCode.slotProjFr, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-- **A stabilizer of the state may be added to a Pauli conjugation of it.** -/
private theorem pauli_conj_add_stab' {ι : Type} [Fintype ι] [DecidableEq ι]
    {ρ : Matrix (ι → F2) (ι → F2) ℂ} (v : Symp ι F2) {y : Symp ι F2} (hy : y ∈ stateStab ρ) :
    Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι) * ρ *
        (Pauli.toMatrix (GenPauli.ofSymp v : Pauli ι))ᴴ =
      Pauli.toMatrix (GenPauli.ofSymp (v + y) : Pauli ι) * ρ *
        (Pauli.toMatrix (GenPauli.ofSymp (v + y) : Pauli ι))ᴴ := by
  obtain ⟨P, hP, hPρ⟩ := hy
  conv_lhs => rw [← hPρ]
  rw [pauli_conj_conj]
  refine pauli_conj_eq_of_toSymp_eq ?_ ρ
  simp [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, hP]

/-- **Two Pauli conjugations commute.** -/
private theorem pauli_conj_comm {ι : Type} [Fintype ι] [DecidableEq ι] (P P' : Pauli ι)
    (M : Matrix (ι → F2) (ι → F2) ℂ) :
    Pauli.toMatrix P * (Pauli.toMatrix P' * M * (Pauli.toMatrix P')ᴴ) * (Pauli.toMatrix P)ᴴ =
      Pauli.toMatrix P' * (Pauli.toMatrix P * M * (Pauli.toMatrix P)ᴴ) *
        (Pauli.toMatrix P')ᴴ := by
  rw [pauli_conj_conj, pauli_conj_conj]
  refine pauli_conj_eq_of_toSymp_eq ?_ M
  rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul]
  exact add_comm _ _

end Aux

/-! ### A `Z` operator on the slots and the frame-adapted measurement -/

section Flip

variable {R S : Type} [Fintype R] [DecidableEq R] [Fintype S] [DecidableEq S]

/-- **A `Z` operator on the slots flips the frame-adapted outcomes** (Gottesman
`arXiv:1310.2984v3`, l.95: a fault before a one-qubit measurement): measuring the slots of a
state with the further Pauli operator `Z^f` on the slots, at the outcomes `σ`, leaves what
measuring the slots without it leaves at `σ + f`. -/
theorem SlotCode.slotProjFr_pauli_conj_add_slotZ (A : SlotCode S) (g σ f : S → F2)
    (v : Symp (R ⊕ S) F2) (M : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    A.slotProjFr g σ
        (Pauli.toMatrix (GenPauli.ofSymp (v + Symp.mk 0 (Sum.elim 0 f)) : Pauli (R ⊕ S)) * M *
          (Pauli.toMatrix (GenPauli.ofSymp (v + Symp.mk 0 (Sum.elim 0 f)) :
            Pauli (R ⊕ S)))ᴴ) =
      A.slotProjFr g (σ + f)
        (Pauli.toMatrix (GenPauli.ofSymp v : Pauli (R ⊕ S)) * M *
          (Pauli.toMatrix (GenPauli.ofSymp v : Pauli (R ⊕ S)))ᴴ) := by
  have hf : pmat 0 (Sum.elim 0 f) = Pauli.toMatrix
      (GenPauli.ofSymp (Symp.mk 0 (Sum.elim 0 f)) : Pauli (R ⊕ S)) := by
    rw [toMatrix_ofSymp, Symp.x_mk, Symp.z_mk]
  have hg : pmat (Sum.elim 0 g) 0 = Pauli.toMatrix
      (GenPauli.ofSymp (Symp.mk (Sum.elim 0 g) 0) : Pauli (R ⊕ S)) := by
    rw [toMatrix_ofSymp, Symp.x_mk, Symp.z_mk]
  have e1 : Pauli.toMatrix (GenPauli.ofSymp (v + Symp.mk 0 (Sum.elim 0 f)) : Pauli (R ⊕ S)) * M *
      (Pauli.toMatrix (GenPauli.ofSymp (v + Symp.mk 0 (Sum.elim 0 f)) : Pauli (R ⊕ S)))ᴴ =
        pmat 0 (Sum.elim 0 f) * (Pauli.toMatrix (GenPauli.ofSymp v : Pauli (R ⊕ S)) * M *
          (Pauli.toMatrix (GenPauli.ofSymp v : Pauli (R ⊕ S)))ᴴ) *
          (pmat 0 (Sum.elim 0 f))ᴴ := by
    rw [hf, pauli_conj_conj]
    refine pauli_conj_eq_of_toSymp_eq ?_ M
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp]
    exact add_comm _ _
  rw [e1, SlotCode.slotProjFr_eq_slotProj_pmat_conj, SlotCode.slotProjFr_eq_slotProj_pmat_conj,
    hg, hf, pauli_conj_comm, ← hf, SlotCode.slotProj_pmat_conj_zero]

end Flip

/-! ### The raw physical output -/

section Physical

variable {Out O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
  (X' : OutCirc Out (O ⊕ S))

/-- **The record `s` with the slot coordinates `σ`**: the outcome `σ j` at the location of the
measurement of the slot `j`, and `s` elsewhere. -/
def slotSet (s : (slotTail X').circ.Loc → F2) (σ : S → F2) : (slotTail X').circ.Loc → F2 :=
  fun l => match l with
    | Sum.inl l => s (Sum.inl l)
    | Sum.inr (Sum.inl j) => σ j
    | Sum.inr (Sum.inr i) => s (Sum.inr (Sum.inr i))

/-- **The coarse record**: the record `s` with the slot coordinates set to `0`, the record of
the slot tower when only the decoded class of the slot outcomes is kept. -/
def slotCoarse (s : (slotTail X').circ.Loc → F2) : (slotTail X').circ.Loc → F2 :=
  slotSet X' s 0

/-- **The raw physical output of the slot construction** (Gottesman `arXiv:1310.2984v3`, l.95,
l.125, l.573), for a tracking rule `fr` of `X'` and a slot code `A`, with faults `F` at the noisy
record `s'`: the outcome of the slot `j` is recorded at the location of the measurement of `j`.
The output is `0` unless the preparation of the placeholder records `0` and the recorded bit
`decBit X' s'` is the decoded class of the recorded outcomes, read after the tracked `Z` frame on
the slots is added; otherwise it is the state left on `O` at these outcomes by the measurement of
the slots in the basis adapted to the tracked `X` frame, applied to the faulted output of `X'`
after the faults at the slot measurements. -/
noncomputable def slotMeasuredRaw (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s' : (slotTail X').circ.Loc → F2) : Matrix (O → F2) (O → F2) ℂ :=
  if s' (Sum.inr (Sum.inr 0)) = 0 ∧
      A.dec ((fun j => s' (Sum.inr (Sum.inl j))) +
        fun j => Symp.z (fr fun l => s' (Sum.inl l)) (Sum.inr j)) = decBit X' s' then
    A.slotProjFr (fun j => Symp.x (fr fun l => s' (Sum.inl l)) (Sum.inr j))
      (fun j => s' (Sum.inr (Sum.inl j)))
      (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)) *
        X'.towerOut (headFaults X' F) (fun l => s' (Sum.inl l)) *
        (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)))ᴴ)
  else 0

/-- **The weight of a raw record inside its class**: the trace of the raw output divided by the
trace of the physical output at the coarse record; where the latter has real part `0`, the point
mass at the coarse record. -/
noncomputable def slotWeight (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s' : (slotTail X').circ.Loc → F2) : ℝ :=
  if (slotMeasured X' fr A F (slotCoarse X' s')).trace.re = 0 then
    if slotCoarse X' s' = s' then 1 else 0
  else (slotMeasuredRaw X' fr A F s').trace.re /
    (slotMeasured X' fr A F (slotCoarse X' s')).trace.re

variable {X'}

omit [Fintype O] [DecidableEq O] in
/-- **A record is coarse** exactly when its slot coordinates are `0`. -/
theorem slotCoarse_eq_self_iff {s : (slotTail X').circ.Loc → F2} :
    slotCoarse X' s = s ↔ ∀ j, s (Sum.inr (Sum.inl j)) = 0 := by
  refine ⟨fun h j => (congrFun h (Sum.inr (Sum.inl j))).symm, fun h => funext fun l => ?_⟩
  rcases l with l | j | i
  · rfl
  · exact (h j).symm
  · rfl

omit [Fintype O] [DecidableEq O] in
/-- **The coarse record of a coarse record is itself.** -/
theorem slotCoarse_slotCoarse (s : (slotTail X').circ.Loc → F2) :
    slotCoarse X' (slotCoarse X' s) = slotCoarse X' s :=
  slotCoarse_eq_self_iff.2 fun _ => rfl

omit [Fintype O] [DecidableEq O] in
/-- **The records of a coarse record** are the records with its coordinates off the slots and any
slot coordinates. -/
private theorem sum_slotCoarse_fibre {M : Type} [AddCommMonoid M] {s : (slotTail X').circ.Loc → F2}
    (hs : slotCoarse X' s = s) (f : ((slotTail X').circ.Loc → F2) → M) :
    ∑ s' with slotCoarse X' s' = s, f s' = ∑ σ, f (slotSet X' s σ) := by
  refine sum_nbij' (fun s' j => s' (Sum.inr (Sum.inl j))) (slotSet X' s) (fun _ _ => mem_univ _)
    (fun σ _ => mem_filter.2 ⟨mem_univ _, ?_⟩) (fun s' hs' => ?_) (fun _ _ => rfl)
    (fun s' hs' => ?_)
  · refine hs.symm.trans (funext fun l => ?_) |>.symm
    rcases l with l | j | i <;> rfl
  · have hc := (mem_filter.1 hs').2
    refine funext fun l => ?_
    rcases l with l | j | i
    · exact congrFun hc (Sum.inl l) |>.symm
    · rfl
    · exact congrFun hc (Sum.inr (Sum.inr i)) |>.symm
  · have hc := (mem_filter.1 hs').2
    refine congrArg f (funext fun l => ?_)
    rcases l with l | j | i
    · exact congrFun hc (Sum.inl l)
    · rfl
    · exact congrFun hc (Sum.inr (Sum.inr i))

/-- **The raw outputs of a class sum to its physical output** (Gottesman `arXiv:1310.2984v3`,
l.125: the class bit is a function of the raw outcomes): the sum of the raw outputs over the
records whose coarse record is `s` is the physical output `slotMeasured` at `s`; both are `0` if
`s` is not coarse. -/
theorem sum_slotMeasuredRaw_fibre (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) (s : (slotTail X').circ.Loc → F2) :
    ∑ s' with slotCoarse X' s' = s, slotMeasuredRaw X' fr A F s' = slotMeasured X' fr A F s := by
  by_cases hs : slotCoarse X' s = s
  · rw [sum_slotCoarse_fibre hs]
    have h0 := slotCoarse_eq_self_iff.1 hs
    unfold slotMeasuredRaw slotMeasured
    by_cases hp : s (Sum.inr (Sum.inr 0)) = 0
    · rw [ite_eq_left ⟨h0, hp⟩, sum_filter]
      refine sum_congr rfl fun σ _ => ?_
      exact if_congr (and_iff_right hp) rfl rfl
    · rw [ite_eq_right fun h => hp h.2]
      exact sum_eq_zero fun σ _ => ite_eq_right fun h => hp h.1
  · rw [filter_false_of_mem fun s' _ (h : slotCoarse X' s' = s) => hs (by
      rw [← h, slotCoarse_slotCoarse]), sum_empty]
    unfold slotMeasured
    rw [ite_eq_right fun h => hs (slotCoarse_eq_self_iff.2 h.1)]

/-- **A `Z` fault on a slot before its measurement flips its recorded outcome** (Gottesman
`arXiv:1310.2984v3`, l.95; `SlotCode.slotProj_pmat_conj_zero`): if the faults `F'` differ from
`F` only by the further Pauli operator `Z^f` on the slots at the slot measurements, the raw output
with `F'` at the recorded outcomes `σ` is the state that `F` leaves at the outcomes `σ + f`; the
class test still reads the recorded outcomes. -/
theorem slotMeasuredRaw_of_slotErr_eq_add (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2)
    (A : SlotCode S) {F F' : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2}
    (hG : headFaults X' F' = headFaults X' F) (f : S → F2)
    (he : slotErr X' F' = slotErr X' F + Symp.mk 0 (Sum.elim 0 f))
    (s' : (slotTail X').circ.Loc → F2) :
    slotMeasuredRaw X' fr A F' s' =
      if s' (Sum.inr (Sum.inr 0)) = 0 ∧
          A.dec ((fun j => s' (Sum.inr (Sum.inl j))) +
            fun j => Symp.z (fr fun l => s' (Sum.inl l)) (Sum.inr j)) = decBit X' s' then
        A.slotProjFr (fun j => Symp.x (fr fun l => s' (Sum.inl l)) (Sum.inr j))
          ((fun j => s' (Sum.inr (Sum.inl j))) + f)
          (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)) *
            X'.towerOut (headFaults X' F) (fun l => s' (Sum.inl l)) *
            (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli (O ⊕ S)))ᴴ)
      else 0 := by
  unfold slotMeasuredRaw
  rw [hG, he, SlotCode.slotProjFr_pauli_conj_add_slotZ]

open Classical in
/-- **The raw outputs are positive semidefinite** when `X'` prepares a density matrix. -/
theorem posSemidef_slotMeasuredRaw {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ) (hρ : MTower.IsDensity ρ)
    (A : SlotCode S) (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s' : (slotTail X').circ.Loc → F2) : (slotMeasuredRaw X' fr A F s').PosSemidef := by
  unfold slotMeasuredRaw
  split_ifs
  · refine SlotCode.posSemidef_slotProjFr A _ _ ?_
    rw [conj_slotErr_towerOut h]
    refine (hρ.psd.mul_mul_conjTranspose_same _).smul ?_
    rw [X'.circ.frag.recLaw_eq_nsq]
    exact_mod_cast Noiseless.nsq_nonneg _
  · exact PosSemidef.zero

/-- **The traces of the raw outputs sum to `1`** when `X'` prepares a density matrix. -/
theorem sum_trace_slotMeasuredRaw {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ) (hρ : MTower.IsDensity ρ)
    (A : SlotCode S) (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) :
    ∑ s', (slotMeasuredRaw X' fr A F s').trace = 1 := by
  refine (sum_fiberwise univ (slotCoarse X') _).symm.trans ?_
  refine (sum_congr rfl fun s _ => ?_).trans (sum_trace_slotMeasured h hρ A F)
  rw [← trace_sum, sum_slotMeasuredRaw_fibre]

/-- **A raw output vanishes where its class has trace `0`** (when `X'` prepares a density
matrix): the raw outputs of the class are positive semidefinite and sum to the physical output
of the class. -/
theorem slotMeasuredRaw_eq_zero_of_trace {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ) (hρ : MTower.IsDensity ρ)
    (A : SlotCode S) (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    {s' : (slotTail X').circ.Loc → F2}
    (hD : (slotMeasured X' fr A F (slotCoarse X' s')).trace.re = 0) :
    slotMeasuredRaw X' fr A F s' = 0 := by
  have hsum : ∑ t with slotCoarse X' t = slotCoarse X' s', (slotMeasuredRaw X' fr A F t).trace.re
      = 0 := by
    rw [← Complex.re_sum, ← trace_sum, sum_slotMeasuredRaw_fibre, hD]
  have ht := (sum_eq_zero_iff_of_nonneg fun t _ =>
    PosSemidef.trace_re_nonneg (posSemidef_slotMeasuredRaw h hρ A F t)).1 hsum s'
      (mem_filter.2 ⟨mem_univ _, rfl⟩)
  exact PosSemidef.eq_zero_of_trace_re (posSemidef_slotMeasuredRaw h hρ A F s') ht

/-- **The weights are nonnegative** when `X'` prepares a density matrix, for all faults. -/
theorem slotWeight_nonneg {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2}
    {ρ : Matrix (O ⊕ S → F2) (O ⊕ S → F2) ℂ} (h : X'.Prepares fr ρ) (hρ : MTower.IsDensity ρ)
    (A : SlotCode S) (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s' : (slotTail X').circ.Loc → F2) : 0 ≤ slotWeight X' fr A F s' := by
  unfold slotWeight
  split_ifs
  · exact zero_le_one
  · exact le_rfl
  · exact div_nonneg (PosSemidef.trace_re_nonneg (posSemidef_slotMeasuredRaw h hρ A F s'))
      (PosSemidef.trace_re_nonneg (posSemidef_slotMeasured h hρ A F _))

/-- **The weights of a class sum to `1`**, for all faults: over the records whose coarse record is
a coarse record `s`. -/
theorem sum_slotWeight (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    {s : (slotTail X').circ.Loc → F2} (hs : slotCoarse X' s = s) :
    ∑ s' with slotCoarse X' s' = s, slotWeight X' fr A F s' = 1 := by
  have e : ∀ s' ∈ univ.filter fun s' => slotCoarse X' s' = s, slotWeight X' fr A F s' =
      if (slotMeasured X' fr A F s).trace.re = 0 then (if s' = s then 1 else 0)
      else (slotMeasuredRaw X' fr A F s').trace.re / (slotMeasured X' fr A F s).trace.re :=
    fun s' hs' => by
      have hc := (mem_filter.1 hs').2
      unfold slotWeight
      rw [hc]
      exact if_congr Iff.rfl (if_congr eq_comm rfl rfl) rfl
  rw [sum_congr rfl e]
  split_ifs with hD
  · have hmem : s ∈ univ.filter fun s' => slotCoarse X' s' = s := mem_filter.2 ⟨mem_univ _, hs⟩
    rw [sum_eq_single_of_mem s hmem fun b _ hb => ite_eq_right hb]
    exact ite_eq_left rfl
  · rw [← sum_div, ← Complex.re_sum, ← trace_sum, sum_slotMeasuredRaw_fibre, div_self hD]

end Physical

/-! ### The slot tower -/

section Tower

open Steane

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The ideal family of the slot tower spread over the raw records** (Gottesman
`arXiv:1310.2984v3`, Section 7, l.573): at a raw record, its weight `slotWeight` inside its class
times the ideal output for the encoded `T` pair at the coarse record. -/
noncomputable def slotIdealRaw
    (F : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2)
    (s' : (slotMagicPT C q A n).out.circ.Loc → F2) : Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ :=
  (slotWeight _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A F s' : ℂ) •
    (slotMagicPT C q A n).ideal (cssPairInRho C (teleState (Clifford.tGate q))) F
      (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s')

/-- **The raw physical outputs of the slot tower form a family of outputs**: they are positive
semidefinite and their traces over the noisy records sum to `1`. -/
theorem slotMagicPT_isOutput_raw :
    (slotMagicPT C q A n).IsOutput
      (slotMeasuredRaw _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A) where
  psd F s' := posSemidef_slotMeasuredRaw
    (Steane.steane_cssState_prepares_lev (slotChoiCode (bellXCode C) (pairLogZ C q) A) n)
    (isDensity_cssRho _) A F s'
  sum_trace F _ := sum_trace_slotMeasuredRaw
    (Steane.steane_cssState_prepares_lev (slotChoiCode (bellXCode C) (pairLogZ C q) A) n)
    (isDensity_cssRho _) A F

/-- **The ideal output of the slot tower vanishes at a record that is not coarse**: the slot
measurement locations have the operation `wait` in the circuit type, so the ideal record is `0`
there with probability `1`. -/
theorem slotMagicPT_ideal_eq_zero (ρ : Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ)
    (F : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2)
    {s : (slotMagicPT C q A n).out.circ.Loc → F2}
    (hs : slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s ≠ s) :
    (slotMagicPT C q A n).ideal ρ F s = 0 := by
  set X' := steaneUnenc.lev (slotPrep C q A) n
  obtain ⟨j, hj⟩ : ∃ j, s (Sum.inr (Sum.inl j)) ≠ 0 := by
    by_contra h
    push Not at h
    exact hs (slotCoarse_eq_self_iff.2 h)
  have hrec : (slotMagicPT C q A n).out.circ.frag.recLaw
      (s + (slotMagicPT C q A n).out.circ.frag.flip F) = 0 := by
    refine (Frag.recLaw_glue_tailFrag X'.circ.frag (slotIn X') _).trans ?_
    rw [ite_eq_right fun h => hj ?_, zero_mul]
    have h1 : s (Sum.inr (Sum.inl j)) + (slotMagicPT C q A n).out.circ.frag.flip F
        (Sum.inr (Sum.inl j)) = 0 := h.1 j
    have h2 : (slotMagicPT C q A n).out.circ.frag.flip F (Sum.inr (Sum.inl j)) = 0 :=
      flip_slotTail_gate X' F j
    rwa [h2, add_zero] at h1
  unfold PairTower.ideal
  rw [hrec, Complex.ofReal_zero, zero_smul]

/-- **Every raw outcome leaves a nonnegative multiple of the ideal state** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.441–449, and Section 7, l.573;
`slotProj_pauli_conj_cssRho_magicPair`). For faults `F` on a fault path `Φ` outside
`slotFail C q A n`, at every raw record `s'`, the raw physical output is a nonnegative multiple of
the encoded `T` pair conjugated by the frame of the tower at the coarse record plus the residual
of the tower at the ideal coarse record: the Pauli conjugate in the ideal output at the coarse
record. -/
theorem slotMeasuredRaw_eq_smul {Φ : Finset (slotMagicPT C q A n).out.circ.Loc}
    {F : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2}
    (hF : (slotMagicPT C q A n).out.circ.frag.Adm Φ F) (hf : ¬ slotFail C q A n Φ)
    (s' : (slotMagicPT C q A n).out.circ.Loc → F2) :
    ∃ c : ℝ, 0 ≤ c ∧
      slotMeasuredRaw _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A F s' =
        (c : ℂ) • (Pauli.toMatrix (GenPauli.ofSymp
            ((slotMagicPT C q A n).fr (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s') +
              (slotMagicPT C q A n).res F
                (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s' +
                  (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.frag.flip F)) :
              Pauli (Q ⊕ Q)) *
          cssPairInRho C (teleState (Clifford.tGate q)) *
          (Pauli.toMatrix (GenPauli.ofSymp
            ((slotMagicPT C q A n).fr (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s') +
              (slotMagicPT C q A n).res F
                (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s' +
                  (slotTail (steaneUnenc.lev (slotPrep C q A) n)).circ.frag.flip F)) :
              Pauli (Q ⊕ Q)))ᴴ) := by
  unfold slotMeasuredRaw
  set X' := steaneUnenc.lev (slotPrep C q A) n with hX'
  set fr₁ := steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n with hfr₁
  set V := slotChoiCode (bellXCode C) (pairLogZ C q) A with hV
  set G := headFaults X' F with hG
  set s := slotCoarse X' s' + (slotTail X').circ.frag.flip F with hsdef
  split_ifs with hc
  swap
  · exact ⟨0, le_rfl, by rw [Complex.ofReal_zero, zero_smul]⟩
  have hP : X'.Prepares fr₁ (cssRho V) := steane_cssState_prepares_lev V n
  have hs₁ : (fun l => s (Sum.inl l)) = (fun l => s' (Sum.inl l)) + X'.circ.frag.flip G :=
    funext fun l => congrArg (s' (Sum.inl l) + ·) (flip_slotTail_inl X' F l)
  set σ : S → F2 := fun j => s' (Sum.inr (Sum.inl j)) with hσ
  by_cases hs : X'.circ.frag.recLaw ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) = 0
  · refine ⟨0, le_rfl, ?_⟩
    rw [conj_slotErr_towerOut hP F, hs, Complex.ofReal_zero, SlotCode.slotProjFr_smul',
      zero_smul, zero_smul]
  obtain ⟨y, hy, hres, -, hav⟩ := slotRes_spec C q A n hF hf (s := s) (by rwa [hs₁])
  set r := slotBaseRes C q A n F s with hrdef
  set e := r + y + slotErr X' F with he
  have hr : r = X'.residual fr₁ G ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) := by
    rw [hrdef]
    unfold slotBaseRes
    rw [hs₁]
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
  set f := fr₁ fun l => s' (Sum.inl l) with hfdef
  have hterm : A.slotProjFr (fun j => Symp.x f (Sum.inr j)) σ
      (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli ((Q ⊕ Q) ⊕ S)) *
        X'.towerOut G (fun l => s' (Sum.inl l)) *
        (Pauli.toMatrix (GenPauli.ofSymp (slotErr X' F) : Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) =
      (X'.circ.frag.recLaw ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) : ℂ) •
        A.slotProjFr (fun j => Symp.x f (Sum.inr j)) σ
          (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)) * cssRho V *
            (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) := by
    refine (congrArg (A.slotProjFr _ σ) (conj_slotErr_towerOut hP F _)).trans ?_
    have hv : ∀ a : Symp ((Q ⊕ Q) ⊕ S) F2, a + r + slotErr X' F + y = a + e := fun a => by
      rw [he]
      abel_nf
    rw [← hr, pauli_conj_add_stab' _ (mem_stateStab_cssRho hy), hv, SlotCode.slotProjFr_smul']
  rw [hterm]
  set eR : Q ⊕ Q → F2 := fun r => (f + e) (.inl (.inl r)) with heR
  set fR : Q ⊕ Q → F2 := fun r => (f + e) (.inr (.inl r)) with hfR
  set eS : S → F2 := fun i => e (.inl (.inr i)) with heS
  set fS : S → F2 := fun i => e (.inr (.inr i)) with hfS
  set zS : S → F2 := fun i => Symp.z f (.inr i) with hzS
  have hsplit : A.slotProjFr (fun j => Symp.x f (Sum.inr j)) σ
      (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)) * cssRho V *
        (Pauli.toMatrix (GenPauli.ofSymp (f + e) : Pauli ((Q ⊕ Q) ⊕ S)))ᴴ) =
      A.slotProj (σ + zS) (pmat (Sum.elim eR eS) (Sum.elim fR fS) * cssRho V *
        (pmat (Sum.elim eR eS) (Sum.elim fR fS))ᴴ) := by
    have hg : pmat (Sum.elim 0 fun j => Symp.x f (Sum.inr j)) 0 = Pauli.toMatrix
        (GenPauli.ofSymp (Symp.mk (Sum.elim 0 fun j => Symp.x f (Sum.inr j)) 0) :
          Pauli ((Q ⊕ Q) ⊕ S)) := by
      rw [toMatrix_ofSymp, Symp.x_mk, Symp.z_mk]
    have hz : pmat 0 (Sum.elim 0 zS) = Pauli.toMatrix
        (GenPauli.ofSymp (Symp.mk 0 (Sum.elim 0 zS)) : Pauli ((Q ⊕ Q) ⊕ S)) := by
      rw [toMatrix_ofSymp, Symp.x_mk, Symp.z_mk]
    have he' : pmat (Sum.elim eR eS) (Sum.elim fR fS) = Pauli.toMatrix
        (GenPauli.ofSymp (Symp.mk (Sum.elim eR eS) (Sum.elim fR fS)) : Pauli ((Q ⊕ Q) ⊕ S)) := by
      rw [toMatrix_ofSymp, Symp.x_mk, Symp.z_mk]
    rw [SlotCode.slotProjFr_eq_slotProj_pmat_conj, ← SlotCode.slotProj_pmat_conj_zero, hg, hz,
      he', pauli_conj_conj, pauli_conj_conj]
    refine congrArg (A.slotProj σ) (pauli_conj_eq_of_toSymp_eq ?_ _)
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp]
    funext t
    rcases t with (r | i) | (r | i)
    · simp [heR]
    · simp only [Pi.add_apply, Symp.mk_inl, Sum.elim_inr, Symp.x_apply, Pi.zero_apply, zero_add,
        heS]
      rw [← add_assoc, F2.add_self, zero_add]
    · simp [hfR]
    · simp [hzS, hfS]
  obtain ⟨c, hc0, hcσ⟩ :=
    slotProj_pauli_conj_cssRho_magicPair C q A eR fR eS fS (σ + zS) hav'
  have hrec0 : 0 ≤ X'.circ.frag.recLaw ((fun l => s' (Sum.inl l)) + X'.circ.frag.flip G) := by
    rw [X'.circ.frag.recLaw_eq_nsq]
    exact Noiseless.nsq_nonneg _
  refine ⟨_ * c, mul_nonneg hrec0 hc0, ?_⟩
  rw [hsplit, hcσ, hc.2, smul_smul, ← Complex.ofReal_mul]
  have hres' : (slotMagicPT C q A n).res F s = Symp.comap Sum.inl (r + y) := hres
  have hfr : (slotMagicPT C q A n).fr (slotCoarse X' s') = Symp.comap Sum.inl f +
      Symp.mk 0 (decBit X' s' • pairLogZ C q) := rfl
  have hP' : pmat eR (fR + decBit X' s' • pairLogZ C q) = Pauli.toMatrix (GenPauli.ofSymp
      ((slotMagicPT C q A n).fr (slotCoarse X' s') + (slotMagicPT C q A n).res F s) :
        Pauli (Q ⊕ Q)) := by
    rw [hres', hfr, toMatrix_ofSymp]
    congr 1 <;> funext t <;> simp [heR, hfR, he, slotErr]
    abel
  rw [hP']

/-- **Outside the failure event the raw output is the spread ideal output** (Gottesman
`arXiv:1310.2984v3`, Section 6, l.441–449, and Section 7, l.573). For faults `F` on a fault path
`Φ` outside `slotFail C q A n`, at every raw record `s'`, the raw physical output of the slot
tower is its weight `slotWeight` inside its class times the ideal output for the encoded `T` pair
at the coarse record. -/
theorem slotMeasuredRaw_eq_idealRaw {Φ : Finset (slotMagicPT C q A n).out.circ.Loc}
    {F : (slotMagicPT C q A n).out.circ.Loc → Symp (slotMagicPT C q A n).out.circ.Q F2}
    (hF : (slotMagicPT C q A n).out.circ.frag.Adm Φ F) (hf : ¬ slotFail C q A n Φ)
    (s' : (slotMagicPT C q A n).out.circ.Loc → F2) :
    slotMeasuredRaw _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A F s' =
      slotIdealRaw C q A n F s' := by
  have hP := steane_cssState_prepares_lev (slotChoiCode (bellXCode C) (pairLogZ C q) A) n
  have hρ := isDensity_cssRho (slotChoiCode (bellXCode C) (pairLogZ C q) A)
  obtain ⟨c, -, hc⟩ := slotMeasuredRaw_eq_smul C q A n hF hf s'
  obtain ⟨r, N, hc, hid⟩ : ∃ (r : ℝ) (N : Matrix (Q ⊕ Q → F2) (Q ⊕ Q → F2) ℂ),
      slotMeasuredRaw _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A F s' =
        (c : ℂ) • N ∧
      (slotMagicPT C q A n).ideal (cssPairInRho C (teleState (Clifford.tGate q))) F
        (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s') = (r : ℂ) • N :=
    ⟨_, _, hc, rfl⟩
  have hsm := slotMeasured_eq_ideal C q A n hF hf
    (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s')
  unfold slotIdealRaw slotWeight
  rw [hsm, hid]
  by_cases hD : ((r : ℂ) • N).trace.re = 0
  · have hD' : (slotMeasured _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A F
        (slotCoarse (steaneUnenc.lev (slotPrep C q A) n) s')).trace.re = 0 := by
      rw [hsm, hid]
      exact hD
    have h0 : (r : ℂ) • N = 0 := by
      rw [← hid, ← hsm]
      exact PosSemidef.eq_zero_of_trace_re (posSemidef_slotMeasured hP hρ A F _) hD'
    rw [h0, smul_zero]
    exact slotMeasuredRaw_eq_zero_of_trace hP hρ A F hD'
  · rw [ite_eq_right hD]
    rw [trace_smul, smul_eq_mul, Complex.re_ofReal_mul] at hD
    obtain ⟨hr, hτ⟩ := mul_ne_zero_iff.1 hD
    rw [hc, trace_smul, trace_smul, smul_eq_mul, smul_eq_mul, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, smul_smul]
    congr 1
    push_cast
    field_simp

/-- **The raw physical outputs of the slot tower agree with the spread ideal outputs up to the
failure bound** (Gottesman `arXiv:1310.2984v3`, Section 7, l.573: "a small probability of
complete failure of the ancilla, plus local stochastic noise"). Let `b` bound the enumerator of
the bad sets of the slot code at every rate `x ≥ 0`. Below `pairThreshold`, the fault paths on
which the two families differ have probability at most the failure bound of
`slotMagicPT_quality`, the bound of `slotMagicPT_agreeUpTo`. -/
theorem slotMagicPT_agreeUpTo_raw {b : ℝ → ℝ}
    (hb : ∀ x, 0 ≤ x → A.mal.enumerator (fun _ => x) ≤ b x) :
    (slotMagicPT C q A n).AgreeUpTo
      (slotMeasuredRaw _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A)
      (slotIdealRaw C q A n)
      pairThreshold (fun p => Fintype.card (slotPrep C q A).circ.Loc *
        (p * steane.levelRatio 1 p ^ (2 ^ n - 1)) + b (41 * p)) :=
  PairTower.AgreeUpTo.of_fail (fail := slotFail C q A n)
    (fun _ _ hF hf s' => slotMeasuredRaw_eq_idealRaw C q A n hF hf s')
    (slotMagicPT_quality C q A n hb).fail_le

/-- **The spread ideal family refines the ideal family of the slot tower** (Gottesman
`arXiv:1310.2984v3`, l.95, l.125 and l.573): the coarse record sets the slot coordinates to `0`,
the weights are `slotWeight`, nonnegative and summing to `1` over every class for all faults; the
ideal output vanishes at a record that is not coarse (`slotMagicPT_ideal_eq_zero`), and the frame
reads only the record of the Steane tower and the class bit. -/
noncomputable def slotIdealRaw_refines :
    (slotMagicPT C q A n).Refines (slotIdealRaw C q A n)
      ((slotMagicPT C q A n).ideal (cssPairInRho C (teleState (Clifford.tGate q)))) where
  coarse := slotCoarse (steaneUnenc.lev (slotPrep C q A) n)
  coarse_coarse := slotCoarse_slotCoarse
  q := slotWeight _ (steaneUnenc.frLev (slotPrep C q A) decTrX decTrZ n) A
  q_nonneg := slotWeight_nonneg
    (steane_cssState_prepares_lev (slotChoiCode (bellXCode C) (pairLogZ C q) A) n)
    (isDensity_cssRho _) A
  sum_q F _ hs := sum_slotWeight _ A F hs
  out_eq _ _ := rfl
  out₀_eq_zero F _ hs := slotMagicPT_ideal_eq_zero C q A n _ F hs
  fr_coarse _ := rfl

end Tower

end FTQCLean.Tower
