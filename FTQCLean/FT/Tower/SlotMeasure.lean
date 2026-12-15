/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicJunctionLaw
import FTQCLean.FT.Tower.SlotCode
import FTQCLean.FT.Tower.CSSGateState
import FTQCLean.FT.Tower.CSSPhase
import FTQCLean.FT.Tower.Steane.UnencodeTower

/-!
# A circuit followed by one measurement on every slot

Gottesman (`arXiv:1310.2984v3`) takes gates, preparations and measurements from a finite
universal set (l.95) and teleports a logical gate `U` through the ancilla `(1 ⊗ U)|Φ⟩`
(Section 6, l.441–449); for the `π/8` gate this ancilla is not a stabilizer state, and the source
prepares it in a concatenated code (l.449, l.573). In this library's construction a circuit `X'`
prepares a CSS state on output qubits `O` (the pair) and slots `S`, every slot is then measured
once by a one-qubit non-Clifford measurement, and the outcomes are decoded by a slot code
(`FTQCLean.Tower.SlotCode`). Only the decoded class of the outcomes is kept. This file is the
circuit and Pauli-frame side of that construction; the measured state is described elsewhere.

## The composite

The composite `slotTail X'` is `X'` followed by the fragment `tailFrag S` (`Frag.glue`), with
output qubits `O`. The fragment has one wait on every slot, the placeholder of its measurement in
the circuit type of the tower, and two locations on one new qubit: a preparation of `|+⟩` and a
measurement of `Z`. These two locations are **not physical locations**. They are the placeholder
of the decoded class of the slot outcomes: in the circuit type their outcome is a uniform bit,
independent of the record of `X'` (`recLaw_slotTail`), and that bit stands for the decoded class.
The tracking rule `decFr X' fr w` keeps the frame of `X'` on `O` and adds `Z^{b w}`, with `b` the
recorded bit (`decBit`).

The flip of a location of `X'` in the composite is its flip in `X'` with the restricted faults
(`flip_slotTail_inl`); a wait and a preparation record nothing (`flip_slotTail_gate`,
`flip_slotTail_prep`).

## Failure

The gadget of the slots (`slotGadget`) gives the slot `j` the locations of the unencoding of `j`
in `X'` and the wait of `j`; its bad sets are those of the unencoding of `j` and the wait of `j`
alone (`enumerator_slotGadget_bad_le`). The failure event `slotTailFail` of the composite is that
the part of the fault path in `X'` meets a bad family `𝒮` of `X'`, or that the bad region of the
slots meets a bad set of the slot code. It is monotone in the fault path (`slotTailFail_mono`),
and its probability under local stochastic faults is at most the enumerator of `𝒮` plus that of
the bad sets of the slot code at the rate of the slot gadget (`sum_slotTailFail_le`).

## The Steane tower of a CSS state

The images of the `Z`-type input errors of `cssState V` have `X` part in `V` and `Z` part in
`V^⊥` (`cssState_mem`); the `X` part is not zero in general, since the preparation of `|+⟩` on a
pivot carries a `Z` input error to `X`. So the Steane tower of a CSS state is sound modulo
`cssPhase V` (`steane_cssState_isUnencodingSound`), and not modulo its `Z`-type operators.

## Main definitions

* `FTQCLean.Tower.tailFrag`: a wait on every slot, and the two locations of the decoded-class
  placeholder.
* `FTQCLean.Tower.slotTail`: a circuit with output qubits `O ⊕ S` followed by `tailFrag S`.
* `FTQCLean.Tower.decBit`, `FTQCLean.Tower.decFr`: the decoded-class bit and the tracking rule.
* `FTQCLean.Tower.headFaults`, `FTQCLean.Tower.slotFaults`: the faults of the composite
  restricted to `X'` and to the tail.
* `FTQCLean.Tower.slotGadget`, `FTQCLean.Tower.slotTailFail`: the gadget of the slots and the
  failure event of the composite.

## Main statements

* `FTQCLean.Tower.hadamard_inr_mulVec_zeroExt`, `FTQCLean.Tower.nsq_measProj_hadamard_zeroExt`:
  preparation of `|+⟩` and measurement of `Z` on a fresh qubit give either outcome with
  probability `1/2`.
* `FTQCLean.Tower.locOp_tailFrag`, `FTQCLean.Tower.Frag.recLaw_glue_tailFrag`,
  `FTQCLean.Tower.recLaw_slotTail`: the branch operator of the tail and the record law of the
  composite.
* `FTQCLean.Tower.flip_slotTail_inl`, `FTQCLean.Tower.flip_slotTail_gate`,
  `FTQCLean.Tower.flip_slotTail_prep`: the flips of the composite.
* `FTQCLean.Tower.adm_headFaults`, `FTQCLean.Tower.adm_slotFaults`: restricted faults.
* `FTQCLean.Tower.enumerator_slotGadget_bad_le`, `FTQCLean.Tower.slotTailFail_mono`,
  `FTQCLean.Tower.sum_slotTailFail_le`: the failure event.
* `FTQCLean.Tower.steane_cssState_isUnencodingSound`: the Steane tower of a CSS state is sound
  modulo `cssPhase V`.
-/

open Finset Matrix CircuitMemory SingleShotBlocks.BlockCSS SmallSetFlip

namespace FTQCLean.Tower

/-! ### The Hadamard gate on a fresh qubit -/

section Fresh

open Noiseless

variable {Q R : Type} [Fintype Q] [DecidableEq Q] [Fintype R] [DecidableEq R]

/-- **The Hadamard gate on a fresh qubit**: on a vector extended by `0` on the fresh qubits `R`,
the Hadamard gate on the fresh qubit `r` leaves `2^{-1/2} ψ(τ)` at every configuration `τ ⊕ μ`
with `μ(u) = 0` for `u ≠ r`, whatever the bit of `r`. -/
theorem hadamard_inr_mulVec_zeroExt (ψ : (Q → F2) → ℂ) (r : R) (σ : Q ⊕ R → F2) :
    (Clifford.hadamard (Sum.inr r : Q ⊕ R) *ᵥ (zeroExt (Z₂ := R) *ᵥ ψ)) σ =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ *
        if ∀ u, u ≠ r → σ (Sum.inr u) = 0 then ψ (fun q => σ (Sum.inl q)) else 0 := by
  rw [mulVec, dotProduct]
  simp only [Clifford.hadamard, Qubit.onSite_apply]
  rw [Finset.sum_eq_single (Function.update σ (Sum.inr r) 0)]
  · rw [ite_eq_left fun i hi => (Function.update_of_ne hi _ _).symm, zeroExt_mulVec_apply]
    have hc : (∀ u, Function.update σ (Sum.inr r) 0 (Sum.inr u) = 0) ↔
        ∀ u, u ≠ r → σ (Sum.inr u) = 0 := by
      constructor
      · intro h u hu
        have h' := h u
        rwa [Function.update_of_ne (fun e => hu (Sum.inr_injective e))] at h'
      · intro h u
        by_cases hu : u = r
        · subst hu
          simp
        · rw [Function.update_of_ne (fun e => hu (Sum.inr_injective e))]
          exact h u hu
    have hq : (fun q => Function.update σ (Sum.inr r) 0 (Sum.inl q)) = fun q => σ (Sum.inl q) :=
      funext fun q => Function.update_of_ne Sum.inl_ne_inr _ _
    simp only [hc, hq, Function.update_self, Qubit.hadamard, Matrix.smul_apply, of_apply,
      ZMod.val_zero, mul_zero, pow_zero, smul_eq_mul, mul_one]
  · intro τ _ hτ
    split_ifs with h
    · have h0 : τ (Sum.inr r) ≠ 0 := fun h0 => hτ (by
        funext i
        by_cases hi : i = Sum.inr r
        · subst hi
          simp [h0]
        · rw [Function.update_of_ne hi]
          exact (h i hi).symm)
      rw [zeroExt_mulVec_apply, ite_eq_right fun h' => absurd (h' r) h0, mul_zero]
    · rw [zero_mul]
  · simp

/-- **Preparation of `|+⟩` and measurement of `Z` on a fresh qubit**: either outcome of the
measurement of `Z` on the fresh qubit `r`, after the Hadamard gate there, has probability `1/2`,
whatever the vector `ψ` of the other qubits. -/
theorem nsq_measProj_hadamard_zeroExt (ψ : (Q → F2) → ℂ) (r : R) (b : F2) :
    nsq (Pauli.measProj (Pauli.Z (Sum.inr r : Q ⊕ R)) b *ᵥ
        (Clifford.hadamard (Sum.inr r : Q ⊕ R) *ᵥ (zeroExt (Z₂ := R) *ᵥ ψ))) = 2⁻¹ * nsq ψ := by
  have hs : ∀ f : (Q ⊕ R → F2) → ℝ, ∑ σ, f σ = ∑ u : Q → F2, ∑ v : R → F2, f (Sum.elim u v) :=
    fun f => by
      rw [← Fintype.sum_prod_type']
      exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Q R F2) _ _ fun σ => by
        simp [Equiv.sumArrowEquivProdArrow]
  have hn : Complex.normSq ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 2⁻¹ := by
    rw [Complex.normSq_inv, Complex.normSq_ofReal, Real.mul_self_sqrt zero_le_two]
  rw [GateTeleportation.measProj_Z_eq_diagonal, nsq, hs, nsq, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  simp only [mulVec_diagonal, hadamard_inr_mulVec_zeroExt, Sum.elim_inr, Sum.elim_inl]
  rw [Finset.sum_eq_single (Pi.single r b)]
  · simp [Complex.normSq_mul, hn]
  · intro v _ hv
    have hv' : ¬ (v r = b ∧ ∀ u', u' ≠ r → v u' = 0) := fun ⟨h1, h2⟩ => hv (by
      funext u'
      by_cases hu : u' = r
      · subst hu
        rw [h1, Pi.single_eq_same]
      · rw [h2 u' hu, Pi.single_eq_of_ne hu])
    by_cases h1 : v r = b
    · have h2 : ¬ ∀ u', u' ≠ r → v u' = 0 := fun h2 => hv' ⟨h1, h2⟩
      simp [h1, h2]
    · simp [h1]
  · simp

end Fresh

/-! ### The tail: a wait on every slot and the placeholder of the decoded class -/

section Tail

variable {S : Type} [Fintype S] [DecidableEq S]

/-- A qubit of the tail, as the qubit of a one-qubit operation. -/
def tailQubit (q : S ⊕ Unit) : Fin 1 ↪ S ⊕ Unit := ⟨fun _ => q, fun a b _ => Subsingleton.elim a b⟩

/-- The operations of the tail on the slots and one new qubit: a wait on the slot `j` at the
location `inl j`; the preparation of `|+⟩` and the measurement of `Z` on the new qubit at the
locations `inr 0` and `inr 1`. -/
def tailOp : S ⊕ Fin 2 → Op (S ⊕ Unit)
  | .inl j => ⟨.wait, tailQubit (.inl j)⟩
  | .inr 0 => ⟨.prepPlus, tailQubit (.inr ())⟩
  | .inr 1 => ⟨.measZ, tailQubit (.inr ())⟩

variable (S) in
/-- **The tail** (this library's construction; Gottesman `arXiv:1310.2984v3`, l.95, l.573): a wait
on every slot, the placeholder of its measurement, in the order of `univ.toList`; then a
preparation of `|+⟩` and a measurement of `Z` on a new qubit, the placeholder of the decoded class
of the slot outcomes. These last two locations are not physical locations. -/
noncomputable abbrev tailFrag : Frag (S ⊕ Unit) where
  Loc := S ⊕ Fin 2
  op := tailOp
  order := (univ : Finset S).toList.map Sum.inl ++ [Sum.inr 0, Sum.inr 1]
  nodup := by
    refine List.nodup_append.2 ⟨(nodup_toList _).map Sum.inl_injective, by simp, ?_⟩
    intro a ha b hb
    obtain ⟨_, _, rfl⟩ := List.mem_map.1 ha
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact Sum.inl_ne_inr
  mem_order
    | .inl j => List.mem_append_left _ (List.mem_map_of_mem (mem_toList.2 (mem_univ j)))
    | .inr i => List.mem_append_right _ (by fin_cases i <;> simp)

open Noiseless in
/-- **The branch operator of the tail**: `0` unless every wait and the preparation record `0`,
and otherwise the projection for the outcome of `Z` on the new qubit after the Hadamard gate
there. -/
theorem locOp_tailFrag (s₂ : S ⊕ Fin 2 → F2) :
    (tailFrag S).locOp s₂ =
      if (∀ j, s₂ (Sum.inl j) = 0) ∧ s₂ (Sum.inr 0) = 0 then
        Pauli.measProj (Pauli.Z (Sum.inr () : S ⊕ Unit)) (s₂ (Sum.inr 1)) *
          Clifford.hadamard (Sum.inr () : S ⊕ Unit)
      else 0 := by
  have hord : (tailFrag S).order =
      (univ : Finset S).toList.map Sum.inl ++ [Sum.inr 0, Sum.inr 1] := rfl
  have hw : (((univ : Finset S).toList.map Sum.inl).map fun l =>
      instrMat ((tailFrag S).op l).instr (s₂ l)).reverse.prod =
        if ∀ j, s₂ (Sum.inl j) = 0 then 1 else 0 := by
    split_ifs with h
    · refine List.prod_eq_one fun x hx => ?_
      obtain ⟨_, hl, rfl⟩ := List.mem_map.1 (List.mem_reverse.1 hx)
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
      simp [h j, instrMat, tailOp, Op.instr, CliffordGate.toMatrix]
    · push Not at h
      obtain ⟨j, hj⟩ := h
      refine List.prod_eq_zero (List.mem_reverse.2 (List.mem_map.2
        ⟨Sum.inl j, List.mem_map_of_mem (mem_toList.2 (mem_univ j)), ?_⟩))
      simp [hj, instrMat, tailOp, Op.instr]
  rw [Frag.locOp, hord, List.map_append, List.reverse_append, List.prod_append, hw]
  simp only [List.map_cons, List.map_nil, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.cons_append, List.prod_cons, List.prod_nil, mul_one]
  simp only [tailOp, Op.instr, instrMat, CliffordGate.toMatrix]
  by_cases h1 : ∀ j, s₂ (Sum.inl j) = 0
  · by_cases h0 : s₂ (Sum.inr 0) = 0
    · simp [h1, h0]
      rfl
    · simp [h1, h0]
  · simp [h1]

open Noiseless in
/-- **The record law of a fragment followed by the tail**: a record has probability `0` unless
every wait and the preparation of the placeholder record `0`; otherwise it has probability `1/2`
times that of its part in the first fragment, whatever the outcome of the placeholder. -/
theorem Frag.recLaw_glue_tailFrag {Q₁ : Type} [Fintype Q₁] [DecidableEq Q₁] (P₁ : Frag Q₁)
    (ι₁ : S ↪ Q₁) (s : (P₁.glue (tailFrag S) ι₁ Function.Embedding.inl).Loc → F2) :
    (P₁.glue (tailFrag S) ι₁ Function.Embedding.inl).recLaw s =
      (if (∀ j, s (Sum.inr (Sum.inl j)) = 0) ∧ s (Sum.inr (Sum.inr 0)) = 0 then 2⁻¹ else 0) *
        P₁.recLaw fun l => s (Sum.inl l) := by
  have hm : Frag.glueMap ι₁ (Function.Embedding.inl : S ↪ S ⊕ Unit) (Sum.inr ()) =
      Sum.inr (Sum.inr ()) :=
    Frag.glueFun_of_notMem _ _ fun _ => Sum.inl_ne_inr
  have hP : ManyBody.placeAlong (X := fun _ : Q₁ ⊕ (S ⊕ Unit) => F2)
      (Frag.glueMap ι₁ Function.Embedding.inl) ((tailFrag S).locOp fun l => s (Sum.inr l)) =
        if (∀ j, s (Sum.inr (Sum.inl j)) = 0) ∧ s (Sum.inr (Sum.inr 0)) = 0 then
          Pauli.measProj (Pauli.Z (Sum.inr (Sum.inr ()) : Q₁ ⊕ (S ⊕ Unit)))
              (s (Sum.inr (Sum.inr 1))) *
            Clifford.hadamard (Sum.inr (Sum.inr ()) : Q₁ ⊕ (S ⊕ Unit))
        else 0 := by
    rw [locOp_tailFrag, apply_ite (ManyBody.placeAlong _), ManyBody.placeAlong_zero,
      ManyBody.placeAlong_mul, Op.placeAlong_measProj _ _ _ (Op.placeAlong_toMatrix_Z _ _)]
    simp only [Clifford.hadamard, Qubit.onSite, Op.placeAlong_placeAt, hm]
  rw [Frag.recLaw_eq_nsq, Frag.locOp_glue, ← mulVec_mulVec, placeAlong_inl_mulVec_vac, hP,
    Frag.recLaw_eq_nsq]
  split_ifs
  · rw [← mulVec_mulVec, nsq_measProj_hadamard_zeroExt]
  · rw [zero_mulVec, nsq_zero, zero_mul]

end Tail

/-! ### The composite -/

section Composite

variable {Out O S : Type} [Fintype S] [DecidableEq S] (X' : OutCirc Out (O ⊕ S))

/-- The slots as qubits of `X'`, the inputs of the tail. -/
def slotIn : S ↪ X'.circ.Q := Function.Embedding.inr.trans X'.out

/-- **The composite** (this library's construction; Gottesman `arXiv:1310.2984v3`, l.95, l.573):
the circuit `X'`, whose output qubits are `O` and the slots `S`, followed by the tail
`tailFrag S`, whose slots are those of `X'` and whose new qubit carries the placeholder of the
decoded class; the output qubits are `O` and the classical output is that of `X'`. -/
noncomputable def slotTail : OutCirc Out O where
  circ :=
    { Q := X'.circ.Q ⊕ (S ⊕ Unit)
      frag := X'.circ.frag.glue (tailFrag S) (slotIn X') Function.Embedding.inl
      post := fun s => X'.circ.post fun l => s (Sum.inl l) }
  out := (Function.Embedding.inl.trans X'.out).trans Function.Embedding.inl

/-- **The decoded-class bit**: the outcome of the measurement of `Z` of the placeholder. -/
def decBit (s : (slotTail X').circ.Loc → F2) : F2 := s (Sum.inr (Sum.inr 1))

/-- **The tracking rule of the composite**, from a tracking rule `fr` of `X'` and a logical
`Z`-type vector `w` on `O`: the frame of `X'` on `O` plus `Z^{b w}`, with `b` the decoded-class
bit. -/
def decFr (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (w : O → F2)
    (s : (slotTail X').circ.Loc → F2) : Symp O F2 :=
  Symp.comap Sum.inl (fr fun l => s (Sum.inl l)) + Symp.mk 0 (decBit X' s • w)

/-- The faults of the composite at the locations of `X'`, restricted to the qubits of `X'`. -/
def headFaults (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) :
    X'.circ.Loc → Symp X'.circ.Q F2 :=
  fun l => Symp.comap Sum.inl (F (Sum.inl l))

/-- The faults of the composite at the locations of the tail, restricted to its qubits. -/
noncomputable def slotFaults (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) :
    S ⊕ Fin 2 → Symp (S ⊕ Unit) F2 :=
  fun j => Symp.comap (Frag.glueMap (slotIn X') Function.Embedding.inl) (F (Sum.inr j))

variable {X'}

/-- **The faults of the composite at the locations of `X'`**, on the part of the fault path in
`X'`, act on the qubits of their locations. -/
theorem adm_headFaults {Φ : Finset (slotTail X').circ.Loc}
    {F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2}
    (h : (slotTail X').circ.frag.Adm Φ F) :
    X'.circ.frag.Adm (Φ.preimage Sum.inl Sum.inl_injective.injOn) (headFaults X' F) :=
  Frag.adm_glue_inl h

/-- **The faults of the composite at the tail** vanish off the part of the fault path in the tail
and act on the qubits of their locations. -/
theorem adm_slotFaults {Φ : Finset (slotTail X').circ.Loc}
    {F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2}
    (h : (slotTail X').circ.frag.Adm Φ F) :
    (tailFrag S).Adm (Φ.preimage Sum.inr Sum.inr_injective.injOn) (slotFaults X' F) :=
  Frag.adm_glue_inr h

variable (X')

/-- **The flip at a location of `X'`** in the composite is its flip in `X'` with the restricted
faults. -/
theorem flip_slotTail_inl (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2)
    (l : X'.circ.Loc) :
    (slotTail X').circ.frag.flip F (Sum.inl l) = X'.circ.frag.flip (headFaults X' F) l :=
  Frag.flip_glue_inl X'.circ.frag (tailFrag S) (slotIn X') Function.Embedding.inl F l

/-- **A wait records nothing**: the flip at the wait of a slot is `0`. -/
theorem flip_slotTail_gate (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) (j : S) :
    (slotTail X').circ.frag.flip F (Sum.inr (Sum.inl j)) = 0 := by
  refine (congrFun (Frag.flipIn_zero _ F) _).symm.trans
    ((Frag.flipIn_eq _ _ _ _).trans (Op.bit_of_not_isMeas ?_ _))
  exact fun h => h

/-- **A preparation records nothing**: the flip at the preparation of the placeholder is `0`. -/
theorem flip_slotTail_prep (F : (slotTail X').circ.Loc → Symp (slotTail X').circ.Q F2) :
    (slotTail X').circ.frag.flip F (Sum.inr (Sum.inr 0)) = 0 := by
  refine (congrFun (Frag.flipIn_zero _ F) _).symm.trans
    ((Frag.flipIn_eq _ _ _ _).trans (Op.bit_of_not_isMeas ?_ _))
  exact fun h => h

/-- **The record law of the composite**: a record of the composite has probability `0` unless
every wait and the preparation of the placeholder record `0`; otherwise it has probability `1/2`
times that of its part in `X'`. The placeholder bit is uniform and independent of the record of
`X'`. -/
theorem recLaw_slotTail (s₁ : X'.circ.Loc → F2) (s₂ : S ⊕ Fin 2 → F2) :
    (slotTail X').circ.frag.recLaw (Sum.elim s₁ s₂) =
      (if (∀ j, s₂ (Sum.inl j) = 0) ∧ s₂ (Sum.inr 0) = 0 then 2⁻¹ else 0) *
        X'.circ.frag.recLaw s₁ :=
  Frag.recLaw_glue_tailFrag X'.circ.frag (slotIn X') (Sum.elim s₁ s₂)

/-! ### The gadget of the slots and the failure event -/

/-- **The gadget of the slots** (this library's construction): the slot `j` has the locations of
the unencoding of `j` in `X'` and the wait of `j`; its bad sets are the bad sets of the unencoding
of `j` and the wait of `j` alone. -/
noncomputable def slotGadget (G : UnencodeGadget X'.circ.Loc (O ⊕ S)) :
    UnencodeGadget (slotTail X').circ.Loc S where
  loc j := (G.loc (Sum.inr j)).map Function.Embedding.inl ∪
    {(Sum.inr (Sum.inl j) : (slotTail X').circ.Loc)}
  bad j := (G.bad (Sum.inr j)).image (fun f => f.map Function.Embedding.inl) ∪
    {{(Sum.inr (Sum.inl j) : (slotTail X').circ.Loc)}}
  bad_subset j f hf := by
    rcases mem_union.1 hf with hf | hf
    · obtain ⟨g, hg, rfl⟩ := mem_image.1 hf
      exact (map_subset_map.2 (G.bad_subset _ g hg)).trans subset_union_left
    · rw [mem_singleton.1 hf]
      exact subset_union_right
  disjoint j j' h := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_union.1 hx with hx | hx <;> rcases mem_union.1 hx' with hx' | hx'
    · obtain ⟨a, ha, rfl⟩ := mem_map.1 hx
      obtain ⟨b, hb, hab⟩ := mem_map.1 hx'
      have hba : b = a := Sum.inl_injective hab
      subst hba
      exact disjoint_left.1 (G.disjoint _ _ fun e => h (Sum.inr_injective e)) ha hb
    · obtain ⟨a, -, rfl⟩ := mem_map.1 hx
      exact Sum.inl_ne_inr (mem_singleton.1 hx')
    · obtain ⟨a, -, ha⟩ := mem_map.1 hx'
      rw [mem_singleton.1 hx] at ha
      exact Sum.inl_ne_inr ha
    · rw [mem_singleton.1 hx] at hx'
      exact h (Sum.inl_injective (Sum.inr_injective (mem_singleton.1 hx')))

/-- **The bad sets of a slot**: at a constant rate `p ≥ 0` their enumerator is at most that of the
unencoding of the slot in `X'` plus `p`, for the wait of the slot. -/
theorem enumerator_slotGadget_bad_le (G : UnencodeGadget X'.circ.Loc (O ⊕ S)) (j : S) {p : ℝ}
    (hp : 0 ≤ p) :
    ((slotGadget X' G).bad j).enumerator (fun _ => p) ≤
      (G.bad (Sum.inr j)).enumerator (fun _ => p) + p := by
  refine (BadFamily.enumerator_sum_le _ _ fun _ => hp).trans (add_le_add
    (BadFamily.enumerator_image_map_le _ _ hp) (le_of_eq ?_))
  rw [BadFamily.enumerator_singleton]
  exact prod_singleton (fun _ => p) _

/-- **The failure event of the composite**, for a bad family `𝒮` of `X'` and a slot code `A`:
the part of the fault path in `X'` contains a member of `𝒮`, or the bad region of the slots
contains a bad set of the slot code. -/
def slotTailFail (G : UnencodeGadget X'.circ.Loc (O ⊕ S)) (𝒮 : BadFamily X'.circ.Loc)
    (A : SlotCode S) (Φ : Finset (slotTail X').circ.Loc) : Prop :=
  ¬ 𝒮.Avoiding (Φ.preimage Sum.inl Sum.inl_injective.injOn) ∨
    ¬ A.mal.Avoiding ((slotGadget X' G).region Φ)

/-- **The failure event is monotone** in the fault path. -/
theorem slotTailFail_mono {G : UnencodeGadget X'.circ.Loc (O ⊕ S)} {𝒮 : BadFamily X'.circ.Loc}
    {A : SlotCode S} {Φ Φ' : Finset (slotTail X').circ.Loc} (h : Φ ⊆ Φ') :
    slotTailFail X' G 𝒮 A Φ → slotTailFail X' G 𝒮 A Φ' := by
  rintro (h1 | h2)
  · exact Or.inl fun h' => h1 (h'.mono fun l hl => mem_preimage.2 (h (mem_preimage.1 hl)))
  · refine Or.inr fun h' => h2 (h'.mono fun j hj => ?_)
    simp only [UnencodeGadget.region, mem_filter, mem_univ, true_and] at hj ⊢
    exact fun h'' => hj (h''.mono h)

/-- **The probability of failure** (Gottesman `arXiv:1310.2984v3`, l.573: a small probability of
complete failure of the ancilla): for fault paths with a local stochastic law of rate `p ≥ 0`, if
the bad family of every output of the unencoding gadget of `X'` has enumerator at most `c p`,
the failure event has probability at most the enumerator of `𝒮` at rate `p` plus that of the bad
sets of the slot code at rate `(c + 1) p`. -/
theorem sum_slotTailFail_le (G : UnencodeGadget X'.circ.Loc (O ⊕ S))
    (𝒮 : BadFamily X'.circ.Loc) (A : SlotCode S) [DecidablePred (slotTailFail X' G 𝒮 A)]
    {Ω : Type} [Fintype Ω] {μ : Ω → ℝ} {Φ : Ω → Finset (slotTail X').circ.Loc} {p c : ℝ}
    (hμ : ∀ ω, 0 ≤ μ ω) (hp : 0 ≤ p) (hΦ : IsLocalStochasticSet μ Φ p)
    (hG : ∀ o, (G.bad o).enumerator (fun _ => p) ≤ c * p) :
    ∑ ω with slotTailFail X' G 𝒮 A (Φ ω), μ ω ≤
      𝒮.enumerator (fun _ => p) + A.mal.enumerator fun _ => (c + 1) * p := by
  classical
  set Φ₁ : Ω → Finset X'.circ.Loc :=
    fun ω => (Φ ω).preimage Sum.inl Sum.inl_injective.injOn with hΦ₁
  have hΦ₁s : IsLocalStochasticSet μ Φ₁ p := by
    intro B
    refine le_of_eq_of_le (Finset.sum_congr (Finset.filter_congr fun ω _ => ?_)
      fun _ _ => rfl) (hΦ.comap hμ Function.Embedding.inl B)
    simp only [Finset.subset_iff, mem_filter, mem_univ, true_and, hΦ₁]
    exact forall_congr' fun x => imp_congr_right fun _ => mem_preimage
  have hR : IsLocalStochasticSet μ (fun ω => (slotGadget X' G).region (Φ ω)) ((c + 1) * p) :=
    (slotGadget X' G).isLocalStochasticSet_region hμ hp hΦ fun j =>
      (enumerator_slotGadget_bad_le X' G j hp).trans (by linarith [hG (Sum.inr j)])
  have h1 := hΦ₁s.sum_not_avoiding_le hμ 𝒮
  have h2 := hR.sum_not_avoiding_le hμ A.mal
  calc ∑ ω with slotTailFail X' G 𝒮 A (Φ ω), μ ω
      ≤ ∑ ω ∈ (univ.filter fun ω => ¬ 𝒮.Avoiding (Φ₁ ω)) ∪
          univ.filter fun ω => ¬ A.mal.Avoiding ((slotGadget X' G).region (Φ ω)), μ ω := by
        refine sum_le_sum_of_subset_of_nonneg (fun ω hω => ?_) fun ω _ _ => hμ ω
        rcases (mem_filter.1 hω).2 with h | h
        · exact mem_union_left _ (mem_filter.2 ⟨mem_univ _, h⟩)
        · exact mem_union_right _ (mem_filter.2 ⟨mem_univ _, h⟩)
    _ ≤ ∑ ω with ¬ 𝒮.Avoiding (Φ₁ ω), μ ω +
          ∑ ω with ¬ A.mal.Avoiding ((slotGadget X' G).region (Φ ω)), μ ω := by
        rw [← sum_union_inter]
        exact le_add_of_nonneg_right (sum_nonneg fun ω _ => hμ ω)
    _ ≤ _ := add_le_add h1 h2

end Composite

/-! ### The Steane tower of a CSS state -/

section Steane

open Steane

variable {R : Type} [Fintype R] [DecidableEq R]

/-- **The Steane tower of a CSS state is sound modulo its stabilizers** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 449–502; FGL `arXiv:1808.03821`, Lemma 5): for every code
`V` on `R`, the Steane tower of level `n` over `cssState V` is sound modulo `cssPhase V`, with the
bad region of its unencoding gadget. The images of the `Z`-type input errors of `cssState V` lie
in `cssPhase V` (`cssState_mem`) and have nonzero `X` part in general, so `cssPhase V` cannot be
replaced by its `Z`-type operators in this argument. -/
theorem steane_cssState_isUnencodingSound (V : LinearCode F2 R) (n : ℕ) :
    Gadgets.Unenc.IsUnencodingSound (steaneUnenc.lev (cssState V) n)
      (steaneUnenc.frLev (cssState V) decTrX decTrZ n)
      (steaneUnenc.unencodeGadget 1 (cssState V) n).region
      (steaneUnenc.fail 1 (cssState V) n) (cssPhase V) :=
  (steaneUnenc.isUnencodingSound_lev_of_base 1 (cssState V) steaneCertificate.isFT
    steaneCertificate.dist steaneCertificate.frameLogical steaneCertificate.tracked
    steaneUnenc_isDecoding steaneCertificate.wellFormed steaneUnenc_isWellFormed
    (cssState_wellFormed _) (cssState_out_mem _) steaneLogical
    (steaneCertificate.cert.supportedIn_of steaneCertificate.tracked steaneCertificate.R
      steaneCertificate.Rec steaneCertificate.cert_R steaneCertificate.cert_Rec)
    steaneLogical_supportedIn (cssState_not_isMeas _) n le_rfl
    fun v hv => mem_cssPhase.2 (cssState_mem _ v hv)).mono
    (steaneUnenc.region_subset 1 (cssState V) n)

end Steane

end FTQCLean.Tower
