/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.SlotMeasureRaw
import FTQCLean.FT.Tower.CSS.Inputs.BranchOps
import FTQCLean.FT.Tower.Magic.JunctionFaulty

/-!
# The slot measurement as branch operators

Gottesman (`arXiv:1310.2984v3`) takes measurements from a finite universal set (l.95); a
measurement with outcome `σ` acts on the register by an operator. The raw output of the slot
construction (`FTQCLean.Tower.slotMeasuredRaw`) is written as a formula on the output of the head
tower: the frame-adapted measurement `SlotCode.slotProjFr` of the slots. This file writes it as
the partial trace of the branch states of operators on the qubits of the slot construction: the
branch `(p, σ)` of a branch `p` of the head tower and outcomes `σ` of the slots acts by the
operator `A_p` of `p`, then the Pauli operator of the faults at the slot measurements, then the
rank-one projector `|φ_σ⟩⟨φ_σ|` on the slots (`SlotCode.slotMeasOp`), where
`φ_σ(c) = 2^{-|S|/2} conj (a_σ(c))` for the amplitude `a_σ = SlotCode.slotAmpFr`, so that
`slotProjFr` is the partial inner product with `φ_σ`
(`outTrace_inl_placeAlong_inr_slotMeasOp`). The record of the branch is that of `p`, the
outcomes `σ` at the slot locations, `0` at the preparation of the placeholder and the decoded
class at the placeholder measurement (`slotRec`). These branches realize the raw output
(`realizes_slotBranches`), and with the waits of the pair qubits the raw outputs of the slot
tower (`realizes_slotRawBranches`).

## Main definitions

* `FTQCLean.Tower.SlotCode.slotMeasOp`: the projector on the vector of the outcome `σ`.
* `FTQCLean.Tower.slotRec`, `FTQCLean.Tower.slotBranches`: the records and the branch operators
  of the slot construction.
* `FTQCLean.Tower.OutCirc.Branches.pad`: the branches of a circuit padded with waits.
* `FTQCLean.Tower.slotRawBranches`: the branches of the slot tower.

## Main statements

* `FTQCLean.Tower.outTrace_placeAlong_conj`: an operator on the kept qubits commutes with the
  partial trace.
* `FTQCLean.Tower.outTrace_inl_placeAlong_inr_slotMeasOp`: the frame-adapted slot measurement is
  the partial trace after the projector on the slots.
* `FTQCLean.Tower.realizes_slotBranches`, `FTQCLean.Tower.OutCirc.Branches.realizes_pad`,
  `FTQCLean.Tower.realizes_slotRawBranches`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, l.95, l.125, l.573.
-/

open Matrix Finset CSSTower CSSInput

namespace FTQCLean.Tower

/-! ### Operators on kept and traced qubits -/

section Placed

variable {T O : Type} [Fintype T] [DecidableEq T] [Fintype O] [DecidableEq O]

/-- **An operator on the kept qubits commutes with the partial trace**: tracing out the qubits
outside `e` after conjugating by `K` placed along `e` is conjugating the reduced state by `K`. -/
theorem outTrace_placeAlong_conj (e : O ↪ T) (K : Matrix (O → F2) (O → F2) ℂ)
    (M : Matrix (T → F2) (T → F2) ℂ) :
    outTrace e (ManyBody.placeAlong (X := fun _ => F2) e K * M *
        (ManyBody.placeAlong (X := fun _ => F2) e K)ᴴ) = K * outTrace e M * Kᴴ := by
  refine Matrix.ext fun a b => ?_
  rw [← Noiseless.trace_single_mul (outTrace e _), ← Noiseless.trace_single_mul (K * _ * Kᴴ),
    ← Noiseless.trace_placeAlong_mul, ← ManyBody.placeAlong_conjTranspose, ← Matrix.mul_assoc,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    ← ManyBody.placeAlong_mul, ← ManyBody.placeAlong_mul, Noiseless.trace_placeAlong_mul]
  simp only [Matrix.mul_assoc]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

end Placed

/-! ### The projector of a slot outcome -/

namespace SlotCode

variable {S : Type} [Fintype S] [DecidableEq S]

omit [DecidableEq S] in
/-- The frame-adapted amplitudes have modulus `1`. -/
theorem norm_slotAmpFr (A : SlotCode S) (g σ c : S → F2) : ‖A.slotAmpFr g σ c‖ = 1 := by
  rw [slotAmpFr, norm_mul, F2.norm_sign, one_mul, norm_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [norm_pow]
  split_ifs <;> simp [norm_slotPhase]

/-- **The vector of the outcome `σ`** of the frame-adapted slot measurement:
`φ_σ(c) = 2^{-|S|/2} conj (a_σ(c))`, with `a_σ = slotAmpFr g σ`. -/
noncomputable def slotVecFr (A : SlotCode S) (g σ : S → F2) : (S → F2) → ℂ :=
  fun c => ((Real.sqrt 2 ^ Fintype.card S)⁻¹ : ℝ) * star (A.slotAmpFr g σ c)

/-- **The projector of the outcome `σ`** of the frame-adapted slot measurement (Gottesman
`arXiv:1310.2984v3`, l.95: a measurement from a finite universal set): `|φ_σ⟩⟨φ_σ|` on the
slots, for the vector `φ_σ = slotVecFr g σ` of norm `1`. -/
noncomputable def slotMeasOp (A : SlotCode S) (g σ : S → F2) : Matrix (S → F2) (S → F2) ℂ :=
  vecMulVec (A.slotVecFr g σ) (star (A.slotVecFr g σ))

/-- The vector of an outcome has norm `1`. -/
theorem sum_star_slotVecFr_mul (A : SlotCode S) (g σ : S → F2) :
    ∑ c, star (A.slotVecFr g σ c) * A.slotVecFr g σ c = 1 := by
  have hc : ∀ c, star (A.slotVecFr g σ c) * A.slotVecFr g σ c =
      (((2 : ℝ) ^ Fintype.card S)⁻¹ : ℝ) := fun c => by
    rw [Complex.star_def, Complex.conj_mul', slotVecFr, norm_mul, Complex.norm_real, norm_star,
      norm_slotAmpFr, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    norm_cast
    rw [inv_pow, ← pow_mul, mul_comm, pow_mul, Real.sq_sqrt zero_le_two]
    push_cast
    rfl
  simp only [hc, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card, nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- **The frame-adapted slot measurement is the partial trace after the projector**: tracing out
the slots of `P_σ N P_σ†`, with `P_σ = slotMeasOp g σ` on the slots, gives `slotProjFr g σ N`. -/
theorem outTrace_inl_placeAlong_inr_slotMeasOp {R : Type} [Fintype R] [DecidableEq R]
    (A : SlotCode S) (g σ : S → F2) (N : Matrix (R ⊕ S → F2) (R ⊕ S → F2) ℂ) :
    outTrace (Function.Embedding.inl : R ↪ R ⊕ S)
        (ManyBody.placeAlong (X := fun _ : R ⊕ S => F2) Function.Embedding.inr
            (A.slotMeasOp g σ) * N *
          (ManyBody.placeAlong (X := fun _ : R ⊕ S => F2) Function.Embedding.inr
            (A.slotMeasOp g σ))ᴴ) =
      A.slotProjFr g σ N := by
  have hκ : ((((Real.sqrt 2 ^ Fintype.card S)⁻¹ : ℝ) : ℂ)) *
      (((Real.sqrt 2 ^ Fintype.card S)⁻¹ : ℝ) : ℂ) = ((2 : ℂ) ^ Fintype.card S)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, ← mul_pow, Real.mul_self_sqrt zero_le_two]
    push_cast
    rfl
  have hm : ∀ r' r'' : S → F2, ((A.slotMeasOp g σ)ᴴ * A.slotMeasOp g σ) r'' r' =
      ((2 : ℂ) ^ Fintype.card S)⁻¹ * A.slotAmpFr g σ r' * star (A.slotAmpFr g σ r'') := by
    intro r' r''
    have e : ((A.slotMeasOp g σ)ᴴ * A.slotMeasOp g σ) r'' r' =
        (∑ s, star (A.slotVecFr g σ s) * A.slotVecFr g σ s) *
          (A.slotVecFr g σ r'' * star (A.slotVecFr g σ r')) := by
      simp only [slotMeasOp, Matrix.mul_apply, conjTranspose_apply, vecMulVec_apply,
        Pi.star_apply, star_mul', star_star, Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      ring
    rw [e, sum_star_slotVecFr_mul, one_mul, slotVecFr, slotVecFr, star_mul', star_star,
      Complex.star_def, Complex.conj_ofReal, ← hκ]
    ring
  ext u v
  rw [outTrace_inl_placeAlong_inr_conj]
  simp only [hm, slotProjFr, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  ring

end SlotCode

/-! ### The branches of the slot construction -/

section Slot

variable {Out O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]
  (X' : OutCirc Out (O ⊕ S)) (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)

/-- **The record of a branch of the slot construction** (Gottesman `arXiv:1310.2984v3`, l.95,
l.125): the record `s` of `X'`, the outcome `σ j` at the measurement of the slot `j`, `0` at the
preparation of the placeholder, and at its measurement the decoded class of `σ` read after the
tracked `Z` frame on the slots is added. -/
def slotRec (s : X'.circ.Loc → F2) (σ : S → F2) : (slotTail X').circ.Loc → F2 :=
  fun l => match l with
    | Sum.inl l => s l
    | Sum.inr (Sum.inl j) => σ j
    | Sum.inr (Sum.inr i) =>
        if i = 0 then 0 else A.dec (σ + fun j => Symp.z (fr s) (Sum.inr j))

omit [Fintype O] [DecidableEq O] in
/-- **The branches with a record**: `slotRec s σ = s'` exactly when `s` and `σ` are read off
`s'` and `s'` passes the test of the raw output `slotMeasuredRaw`. -/
theorem slotRec_eq_iff (s : X'.circ.Loc → F2) (σ : S → F2) (s' : (slotTail X').circ.Loc → F2) :
    slotRec X' fr A s σ = s' ↔ (s = fun l => s' (Sum.inl l)) ∧
      (σ = fun j => s' (Sum.inr (Sum.inl j))) ∧
      (s' (Sum.inr (Sum.inr 0)) = 0 ∧
        A.dec ((fun j => s' (Sum.inr (Sum.inl j))) +
          fun j => Symp.z (fr fun l => s' (Sum.inl l)) (Sum.inr j)) = decBit X' s') := by
  constructor
  · rintro rfl
    refine ⟨rfl, rfl, rfl, ?_⟩
    simp only [decBit, slotRec]
    rfl
  · rintro ⟨rfl, rfl, h0, h1⟩
    funext l
    rcases l with l | j | i
    · rfl
    · rfl
    · fin_cases i
      · exact h0.symm
      · exact h1

/-- **The operator of the slot measurement** at the tracking record `s` and outcomes `σ`
(Gottesman `arXiv:1310.2984v3`, l.95, l.573), on the qubits of `X'`: the Pauli operator of the
faults at the slot measurements, then the projector of `σ` (`SlotCode.slotMeasOp`) on the slots
in the basis adapted to the tracked `X` frame. -/
noncomputable def slotOp (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (s : X'.circ.Loc → F2) (σ : S → F2) : Matrix (X'.circ.Q → F2) (X'.circ.Q → F2) ℂ :=
  ManyBody.placeAlong (X := fun _ => F2) (slotIn X')
      (A.slotMeasOp (fun j => Symp.x (fr s) (Sum.inr j)) σ) *
    Pauli.toMatrix (GenPauli.ofSymp (X'.extendOut (slotErr X' F)) : Pauli X'.circ.Q)

/-- **The branches of the slot construction** (Gottesman `arXiv:1310.2984v3`, l.95, l.125,
l.573), from branches `R` of `X'`: a branch `(p, σ)` is a branch `p` of `X'`, at the faults of
the composite on `X'`, followed by the operator `slotOp` of the outcomes `σ` at the record of
`p`, placed on the qubits of `X'`; its record is `slotRec` of the record of `p` and `σ`. -/
noncomputable def slotBranches (R : X'.Branches) : (slotTail X').Branches where
  J := R.J × (S → F2)
  op F jp := ManyBody.placeAlong (X := fun _ => F2) Function.Embedding.inl
    (slotOp X' fr A F (R.record (headFaults X' F) jp.1) jp.2 * R.op (headFaults X' F) jp.1)
  record F jp := slotRec X' fr A (R.record (headFaults X' F) jp.1) jp.2

/-- **The branches of the slot construction realize its raw output**: if the branches `R` realize
the output `towerOut` of `X'`, the branches `slotBranches` realize `slotMeasuredRaw`. -/
theorem realizes_slotBranches {R : X'.Branches} (hR : R.Realizes X'.towerOut) :
    (slotBranches X' fr A R).Realizes (slotMeasuredRaw X' fr A) := by
  intro F s'
  have hst : (slotBranches X' fr A R).state F s' =
      if s' (Sum.inr (Sum.inr 0)) = 0 ∧
          A.dec ((fun j => s' (Sum.inr (Sum.inl j))) +
            fun j => Symp.z (fr fun l => s' (Sum.inl l)) (Sum.inr j)) = decBit X' s' then
        CSSInput.outExt Function.Embedding.inl
          (slotOp X' fr A F (fun l => s' (Sum.inl l)) (fun j => s' (Sum.inr (Sum.inl j))) *
            R.state (headFaults X' F) (fun l => s' (Sum.inl l)) *
            (slotOp X' fr A F (fun l => s' (Sum.inl l)) (fun j => s' (Sum.inr (Sum.inl j))))ᴴ)
      else 0 := by
    simp only [OutCirc.Branches.state, Finset.sum_filter, slotBranches, slotRec_eq_iff]
    split_ifs with hc
    · refine (Fintype.sum_prod_type _).trans ?_
      simp only [Finset.mul_sum, Finset.sum_mul, CSSInput.outExt_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_eq_single_of_mem (fun j => s' (Sum.inr (Sum.inl j))) (mem_univ _)
        fun b _ hb => ite_eq_right_iff.2 fun h => absurd h.2.1 hb]
      split_ifs with h1 h2 h2
      · rw [h2]
        refine (CSSInput.outExt_conj_ρ₀ Function.Embedding.inl _).symm.trans (congrArg _ ?_)
        rw [conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      · exact absurd h1.1 h2
      · exact absurd ⟨h2, rfl, hc⟩ h1
      · simp only [mul_zero, zero_mul]
        ext u v
        simp only [CSSInput.outExt, Matrix.zero_apply, ite_self]
        rfl
    · refine Finset.sum_eq_zero fun a _ => ite_eq_right_iff.2 fun h => absurd h.2.2 hc
  rw [hst, slotMeasuredRaw]
  split_ifs with hc
  · refine Eq.symm ((Noiseless.outTrace_trans (Function.Embedding.inl.trans X'.out)
      Function.Embedding.inl _).trans ?_)
    refine (congrArg (outTrace _) (CSSInput.outTrace_outExt Function.Embedding.inl _)).trans ?_
    have e : ∀ P E N : Matrix (X'.circ.Q → F2) (X'.circ.Q → F2) ℂ,
        P * E * N * (P * E)ᴴ = P * (E * N * Eᴴ) * Pᴴ := fun P E N => by
      rw [conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [Noiseless.outTrace_trans, slotOp, slotIn, ← ManyBody.placeAlong_placeAlong, e,
      outTrace_placeAlong_conj,
      outTrace_conj, GenPauli.toSymp_ofSymp, OutCirc.comap_extendOut, ← hR,
      SlotCode.outTrace_inl_placeAlong_inr_slotMeasOp]
  · ext a b
    exact (Finset.sum_const_zero).symm

end Slot

/-! ### Padding with waits -/

namespace OutCirc.Branches

variable {Out O : Type} [Fintype O] [DecidableEq O] {Y : OutCirc Out O} (R : Y.Branches)
  (W : Type) [Fintype W] [DecidableEq W] (own : W → Y.circ.Loc) (wq : W → Y.circ.Q)
  (key : W → ℕ)

/-- **The branches of a circuit padded with waits** (Gottesman `arXiv:1310.2984v3`, l.95: a wait
is a location): the branches of the circuit at the faults absorbed into their owners
(`Frag.absorb`), recording `0` at every wait. -/
noncomputable def pad : (Y.pad W own wq key).Branches where
  J := R.J
  op F' j := R.op (Y.circ.frag.absorb W own F') j
  record F' j := Sum.elim (R.record (Y.circ.frag.absorb W own F') j) 0

variable {R W own wq key}

omit [DecidableEq O] in
/-- **The branches of the padded circuit realize the padded outputs**: the output of the circuit
at the faults absorbed into their owners and the record of the original locations if every wait
records `0`, and `0` otherwise. -/
theorem realizes_pad {outs : (Y.circ.Loc → Symp Y.circ.Q F2) → (Y.circ.Loc → F2) →
    Matrix (O → F2) (O → F2) ℂ} (h : R.Realizes outs) :
    (R.pad W own wq key).Realizes fun F' s' =>
      if ∀ w, s' (.inr w) = 0 then outs (Y.circ.frag.absorb W own F') (s' ∘ Sum.inl) else 0 := by
  intro F' s'
  have hiff : ∀ j, (Sum.elim (R.record (Y.circ.frag.absorb W own F') j) 0 = s') ↔
      (∀ w, s' (.inr w) = 0) ∧ R.record (Y.circ.frag.absorb W own F') j = s' ∘ Sum.inl := by
    intro j
    constructor
    · rintro rfl
      exact ⟨fun _ => rfl, rfl⟩
    · rintro ⟨hw, hr⟩
      funext l
      rcases l with l | w
      · exact congrFun hr l
      · exact (hw w).symm
  simp only [state, pad, hiff]
  split_ifs with hw
  · simp only [hw, implies_true, true_and]
    exact h _ _
  · simp only [hw, false_and, Finset.filter_false, Finset.sum_empty]
    refine Matrix.ext fun a b => (Finset.sum_const_zero).symm

end OutCirc.Branches

/-! ### The slot tower -/

section Tower

open Steane

variable {Q S : Type} [Fintype Q] [DecidableEq Q] [Fintype S] [DecidableEq S]
  (C : CSSCode Q) (q : cssLogPiv C) (A : SlotCode S) (n : ℕ)

/-- **The branches of the slot tower** (Gottesman `arXiv:1310.2984v3`, l.95, l.125, l.573): the
branches of the noisy Steane tower (`OutCirc.Branches.ofCirc`), followed by the slot measurement
(`slotBranches`), padded with the waits of the pair qubits (`OutCirc.Branches.pad`). -/
noncomputable def slotRawBranches : (slotMagicPT C q A n).out.Branches :=
  ((slotBranches _ (towerFr (slotPrep C q A) n) A
    (OutCirc.Branches.ofCirc (tower (slotPrep C q A) n))).pad (slotWait C q A n)
      (slotSched C q A n).own (slotSched C q A n).wq (slotSched C q A n).wt)

/-- **The branches of the slot tower realize its raw outputs** `slotOutRaw`
(`OutCirc.realizes_ofCirc`, `realizes_slotBranches`, `OutCirc.Branches.realizes_pad`). -/
theorem realizes_slotRawBranches : (slotRawBranches C q A n).Realizes (slotOutRaw C q A n) :=
  OutCirc.Branches.realizes_pad (realizes_slotBranches _ _ _ (OutCirc.realizes_ofCirc _))

end Tower

end FTQCLean.Tower
