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
prepares a CSS state on output qubits `O` (the pair) and slots `S`, and every slot is then
measured once by a one-qubit non-Clifford measurement; the slot outcomes are decoded by a slot
code `A` (`FTQCLean.Tower.SlotCode`, the concatenated 15-bit code on which the `π/8` gate is
transversal). This file is the Pauli-frame side of that construction. In the circuit type of the
tower the slot measurement is the placeholder `measX`, as the preparation of `|+⟩` stands for the
raw magic preparation in `FTQCLean.Tower.magicOut`; the measured state is described elsewhere.

The composite `measTail X'` is `X'` followed by one `measX` location on every slot (`Frag.glue`
with `measFrag S`); its output qubits are `O`. A measurement of `X` is flipped by the `Z` part of
the error on its qubit, and the `X` part there is not recorded. The tracking rule
`slotFr X' fr A w` keeps the frame `fr` of `X'` on `O` and adds the logical `Z`-type vector `w`
times the decoded class `A.dec σ` of the slot outcomes corrected by the tracked `Z` part on the
slots, `σ_j = s_j + (fr)_z(j)` (`slotSyn`).

For faults on the qubits of their locations, the residual of the composite
(`residual_measTail`) is the residual `r` of `X'` on `O` plus `Z^{(dec (σ + e) + dec σ) w}`, with
`e_j` the `Z` part of `r` at the slot `j` plus the flip of the measurement of `j` by its own fault.

## The residual subspace

The images of the `Z`-type input errors of `cssState V` have `X` part in `V` and `Z` part in
`V^⊥` (`cssState_mem`); the `X` part is not zero in general, since the preparation of `|+⟩` on a
pivot carries a `Z` input error to `X`. So the hypothesis of
`Gadgets.Unenc.isUnencodingSound_lev_of_base` holds for `cssPhase V` and not for the subspace of
`Z`-type operators, and the Steane tower of a CSS state is sound modulo `cssPhase V`
(`steane_cssState_isUnencodingSound`). For the CSS state of the pair and the slots
(`slotChoiCode V w A`), a stabilizer `y` of that state contributes to the composite residual its
part on `O` plus `Z^{(one · y_z|S) w}`; its `X` part on the slots is dropped by the measurements of
`X`. The composite is therefore sound modulo `cssPhase V`, the stabilizers of the encoded `|+⟩`
state, which contain the logical `X` operators `u ∈ V` with `w · u = 1`
(`isUnencodingSound_measTail`). This needs the decoder hypothesis on the ideal slot outcomes:
`σ` orthogonal to the codewords of class `0`, at every record of nonzero probability.

## Main definitions

* `FTQCLean.Tower.measFrag`: one measurement of `X` on every slot.
* `FTQCLean.Tower.measTail`: a circuit with output qubits `O ⊕ S` followed by `measFrag S`.
* `FTQCLean.Tower.slotSyn`, `FTQCLean.Tower.slotFr`: the corrected slot outcomes and the
  tracking rule of the composite.
* `FTQCLean.Tower.headFaults`, `FTQCLean.Tower.slotFaults`: the faults of the composite
  restricted to `X'` and to the slot measurements.
* `FTQCLean.Tower.badSlots`, `FTQCLean.Tower.measTailFail`: the slots in the bad region or with
  a faulty measurement, and the failure event of the composite.

## Main statements

* `FTQCLean.Tower.residual_measTail`, `FTQCLean.Tower.residual_measTail_of_notMem`: the residual
  of the composite.
* `FTQCLean.Tower.sum_recLaw_measTail`, `FTQCLean.Tower.recLaw_measTail_ne_zero`,
  `FTQCLean.Tower.adm_headFaults`, `FTQCLean.Tower.adm_slotFaults`: record law and faults.
* `FTQCLean.Tower.steane_cssState_isUnencodingSound`: the Steane tower of a CSS state is sound
  modulo `cssPhase V`.
* `FTQCLean.Tower.isUnencodingSound_measTail`,
  `FTQCLean.Tower.steane_measTail_isUnencodingSound`: the composite is sound modulo
  `cssPhase V`.
-/

open Finset Matrix CircuitMemory SingleShotBlocks.BlockCSS

namespace FTQCLean.Tower

/-! ### One measurement of `X` on every slot -/

section MeasFrag

variable {S : Type} [Fintype S] [DecidableEq S]

/-- A slot, as the qubit of a one-qubit operation. -/
def slotQubit (j : S) : Fin 1 ↪ S := ⟨fun _ => j, fun a b _ => Subsingleton.elim a b⟩

/-- The measurement of `X` on the slot `j`. -/
def slotMeasOp (j : S) : Op S := ⟨.measX, slotQubit j⟩

variable (S) in
/-- **One measurement of `X` on every slot**, in the order of `univ.toList`. -/
noncomputable abbrev measFrag : Frag S where
  Loc := S
  op := slotMeasOp
  order := (univ : Finset S).toList
  nodup := nodup_toList _
  mem_order j := mem_toList.2 (mem_univ j)

omit [Fintype S] in
/-- The only qubit of the measurement of the slot `a` is `a`. -/
theorem eq_of_mem_support_slotMeasOp {a j : S} (h : j ∈ (slotMeasOp a).support) : a = j := by
  obtain ⟨_, _, h⟩ := Finset.mem_map.1 h
  exact h

/-- **The flip of a slot measurement**: the `Z` part of the input error on the slot plus that of
the fault of its own location, for faults on the qubits of their locations. -/
theorem measFrag_flipIn (u : Symp S F2) {E : S → Symp S F2}
    (hE : ∀ l, Symp.support (E l) ⊆ ((measFrag S).op l).support) (j : S) :
    (measFrag S).flipIn u E j = u (.inr j) + E j (.inr j) := by
  rw [Frag.flipIn_eq]
  have h := comap_foldl_errStep_of_disjoint (measFrag S).op E
    ((measFrag S).order.takeWhile (· ≠ j)) (κ := fun _ : Unit => j)
    (fun a ha _ hj => List.not_mem_takeWhile_ne _ j (eq_of_mem_support_slotMeasOp hj ▸ ha))
    (fun a _ => hE a) u
  exact congrArg (· + E j (.inr j)) (congrFun h (.inr ()))

end MeasFrag

/-! ### The composite -/

section Composite

variable {Out O S : Type} [Fintype S] [DecidableEq S] (X' : OutCirc Out (O ⊕ S))

/-- The slots as qubits of `X'`, the inputs of the slot measurements. -/
def slotIn : S ↪ X'.circ.Q := Function.Embedding.inr.trans X'.out

/-- **The composite**: the circuit `X'`, whose output qubits are `O` and the slots `S`, followed
by one measurement of `X` on every slot; the output qubits are `O` and the classical output is
that of `X'`. -/
noncomputable def measTail : OutCirc Out O where
  circ :=
    { Q := X'.circ.Q ⊕ S
      frag := X'.circ.frag.glue (measFrag S) (slotIn X') (Function.Embedding.refl S)
      post := fun s => X'.circ.post fun l => s (Sum.inl l) }
  out := (Function.Embedding.inl.trans X'.out).trans Function.Embedding.inl

/-- **The corrected slot outcomes**: the outcome of the measurement of the slot `j` plus the `Z`
part at `j` of the frame of `X'` read from its record. -/
def slotSyn (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (s : (measTail X').circ.Loc → F2) :
    S → F2 :=
  fun j => s (Sum.inr j) + fr (fun l => s (Sum.inl l)) (.inr (.inr j))

/-- **The tracking rule of the composite**, from a tracking rule `fr` of `X'`, a slot code `A`
and a logical `Z`-type vector `w` on `O`: the frame of `X'` on `O` plus `Z^{A.dec σ • w}`, with
`σ` the corrected slot outcomes. -/
def slotFr (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S) (w : O → F2)
    (s : (measTail X').circ.Loc → F2) : Symp O F2 :=
  Symp.comap Sum.inl (fr fun l => s (Sum.inl l)) + Symp.mk 0 (A.dec (slotSyn X' fr s) • w)

/-- The faults of the composite at the locations of `X'`, restricted to the qubits of `X'`. -/
def headFaults (F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2) :
    X'.circ.Loc → Symp X'.circ.Q F2 :=
  fun l => Symp.comap Sum.inl (F (Sum.inl l))

/-- The faults of the composite at the slot measurements, restricted to the slots. -/
noncomputable def slotFaults (F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2) :
    S → Symp S F2 :=
  fun j => Symp.comap (Frag.glueMap (slotIn X') (Function.Embedding.refl S)) (F (Sum.inr j))

omit [Fintype S] [DecidableEq S] in
/-- The slot `j` of the slot measurements is the qubit `X'.out (inr j)` of `X'`. -/
theorem glueMap_slot (j : S) :
    Frag.glueMap (slotIn X') (Function.Embedding.refl S) j = Sum.inl (X'.out (Sum.inr j)) :=
  Frag.glueFun_inp (slotIn X') (Function.Embedding.refl S) j

variable {X'}

/-- The error after `X'` in the composite, on the qubits of `X'`, is the final error of `X'`
with the restricted faults. -/
theorem comap_inl_foldl_measTail (F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2) :
    Symp.comap Sum.inl
      ((X'.circ.frag.order.map Sum.inl).foldl (errStep (measTail X').circ.frag.op F) 0) =
        X'.circ.frag.outFrame 0 (headFaults X' F) := by
  have h := Frag.comap_foldl_embed (measTail X').circ.frag X'.circ.frag
    Function.Embedding.inl Sum.inl (fun _ => rfl) F 0
  rw [map_zero] at h
  exact h

/-- **The flip of the measurement of a slot**: the `Z` part at the slot of the final error of
`X'` plus the `Z` part of the fault of the slot measurement. -/
theorem flip_measTail_slot {F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((measTail X').circ.frag.op l).support) (j : S) :
    (measTail X').circ.frag.flip F (Sum.inr j) =
      X'.circ.frag.outFrame 0 (headFaults X' F) (.inr (X'.out (.inr j))) +
        slotFaults X' F j (.inr j) := by
  have hE : ∀ l, Symp.support (slotFaults X' F l) ⊆ ((measFrag S).op l).support := fun l =>
    Gadgets.support_comap_subset ((measFrag S).op l) _ (hF (Sum.inr l))
  rw [← Frag.flipIn_zero]
  refine (Frag.flipIn_glue_inr X'.circ.frag (measFrag S) (slotIn X')
    (Function.Embedding.refl S) 0 F j).trans ?_
  refine (measFrag_flipIn _ hE j).trans (congrArg (· + slotFaults X' F j (.inr j)) ?_)
  rw [Symp.comap_apply_inr, glueMap_slot]
  exact congrFun (comap_inl_foldl_measTail F) (.inr (X'.out (.inr j)))

/-- **The final error of the composite on `O`** is the final error of `X'` there: the slot
measurements touch only the slots. -/
theorem comap_outFrame_measTail
    {F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((measTail X').circ.frag.op l).support) :
    Symp.comap (measTail X').out ((measTail X').circ.frag.outFrame 0 F) =
      Symp.comap (fun o => X'.out (Sum.inl o)) (X'.circ.frag.outFrame 0 (headFaults X' F)) := by
  refine (congrArg _ (Frag.outFrame_glue X'.circ.frag (measFrag S) (slotIn X')
    (Function.Embedding.refl S) 0 F)).trans ?_
  have h := congrArg (Symp.comap fun o => X'.out (Sum.inl o)) (comap_inl_foldl_measTail F)
  refine (comap_foldl_errStep_of_disjoint _ F _ (fun a ha b hb => ?_) (fun a _ => hF a) _).trans
    (Eq.trans ?_ h)
  swap
  · funext x
    rcases x with a | a <;> rfl
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q, hq, hqb⟩ := Finset.mem_map.1 ((((measFrag S).op j).support_map
    (Frag.glueMap (slotIn X') (Function.Embedding.refl S))).subst
      (motive := fun t => Sum.inl (X'.out (Sum.inl b)) ∈ t) hb)
  rw [← eq_of_mem_support_slotMeasOp hq, glueMap_slot] at hqb
  exact Sum.inl_ne_inr (X'.out.injective (Sum.inl_injective hqb)).symm

/-- **The residual of the composite** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic ancilla in a concatenated code).
For faults on the qubits of their locations, the residual of the composite at the ideal record
`s` is the residual `r` of `X'` on `O` at the restricted record plus `Z^{b w}`, with
`b = A.dec (σ + e) + A.dec σ`, `σ` the corrected slot outcomes and `e_j` the `Z` part of `r` at
the slot `j` plus the `Z` part of the fault of the measurement of `j`. -/
theorem residual_measTail (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2) (A : SlotCode S)
    (w : O → F2) (F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ ((measTail X').circ.frag.op l).support)
    (s : (measTail X').circ.Loc → F2) :
    (measTail X').residual (slotFr X' fr A w) F s =
      Symp.comap Sum.inl (X'.residual fr (headFaults X' F) fun l => s (Sum.inl l)) +
        Symp.mk 0 ((A.dec (slotSyn X' fr s + fun j =>
            X'.residual fr (headFaults X' F) (fun l => s (Sum.inl l)) (.inr (.inr j)) +
              slotFaults X' F j (.inr j)) +
          A.dec (slotSyn X' fr s)) • w) := by
  have hrec : (fun l => (s + (measTail X').circ.frag.flip F) (Sum.inl l)) =
      (fun l => s (Sum.inl l)) + X'.circ.frag.flip (headFaults X' F) := by
    funext l
    exact congrArg (s (Sum.inl l) + ·)
      (Frag.flip_glue_inl X'.circ.frag (measFrag S) (slotIn X') (Function.Embedding.refl S) F l)
  have hsyn : slotSyn X' fr (s + (measTail X').circ.frag.flip F) = slotSyn X' fr s + fun j =>
      X'.residual fr (headFaults X' F) (fun l => s (Sum.inl l)) (.inr (.inr j)) +
        slotFaults X' F j (.inr j) := by
    funext j
    have h2 : (2 : F2) = 0 := rfl
    have hj : (s + (measTail X').circ.frag.flip F) (Sum.inr j) = s (Sum.inr j) +
        (X'.circ.frag.outFrame 0 (headFaults X' F) (.inr (X'.out (.inr j))) +
          slotFaults X' F j (.inr j)) := congrArg (s (Sum.inr j) + ·) (flip_measTail_slot hF j)
    simp only [slotSyn, Pi.add_apply]
    rw [hj, hrec]
    simp only [OutCirc.residual, Pi.add_apply, Symp.comap_apply_inr]
    linear_combination (-fr (fun l => s (Sum.inl l)) (.inr (.inr j))) * h2
  rw [OutCirc.residual, slotFr, slotFr, comap_outFrame_measTail hF, hrec, hsyn]
  have h2 : (2 : F2) = 0 := rfl
  funext x
  rcases x with o | o <;>
    simp only [OutCirc.residual, Pi.add_apply, Symp.comap_apply_inl, Symp.comap_apply_inr,
      Symp.mk_inl, Symp.mk_inr, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, add_zero]
  ring

/-! ### Record law and faults of the composite -/

variable (X') in
/-- **The record law of `X'` is a marginal of that of the composite**: summing over the outcomes
of the slot measurements gives the ideal law of `X'`. -/
theorem sum_recLaw_measTail (s₁ : X'.circ.Loc → F2) :
    ∑ s₂ : S → F2, (measTail X').circ.frag.recLaw (Sum.elim s₁ s₂) = X'.circ.frag.recLaw s₁ :=
  Frag.sum_recLaw_glue X'.circ.frag (measFrag S) (slotIn X') (Function.Embedding.refl S) s₁

/-- A record of the composite of nonzero probability restricts to a record of `X'` of nonzero
probability. -/
theorem recLaw_measTail_ne_zero {s : (measTail X').circ.Loc → F2}
    (hs : (measTail X').circ.frag.recLaw s ≠ 0) :
    X'.circ.frag.recLaw (fun l => s (Sum.inl l)) ≠ 0 :=
  Frag.recLaw_inl_ne_zero_of_glue X'.circ.frag (measFrag S) (slotIn X')
    (Function.Embedding.refl S) hs

/-- **The faults of the composite at the locations of `X'`**, on the part of the fault path in
`X'`, act on the qubits of their locations. -/
theorem adm_headFaults {Φ : Finset (measTail X').circ.Loc}
    {F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2}
    (h : (measTail X').circ.frag.Adm Φ F) :
    X'.circ.frag.Adm (Φ.preimage Sum.inl Sum.inl_injective.injOn) (headFaults X' F) :=
  Frag.adm_glue_inl h

/-- **The faults of the composite at the slot measurements** vanish off the part of the fault
path in them and act on the slot of their location. -/
theorem adm_slotFaults {Φ : Finset (measTail X').circ.Loc}
    {F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2}
    (h : (measTail X').circ.frag.Adm Φ F) :
    (measFrag S).Adm (Φ.preimage Sum.inr Sum.inr_injective.injOn) (slotFaults X' F) :=
  Frag.adm_glue_inr h

/-- **The residual of the composite when no slot measurement is faulty**: for faults on a fault
path `Φ` without slot measurement, acting on the qubits of their locations, the residual is that
of `residual_measTail` with `e_j` the `Z` part at the slot `j` of the residual of `X'`. -/
theorem residual_measTail_of_notMem (fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2)
    (A : SlotCode S) (w : O → F2) {Φ : Finset (measTail X').circ.Loc}
    {F : (measTail X').circ.Loc → Symp (measTail X').circ.Q F2}
    (hF : (measTail X').circ.frag.Adm Φ F)
    (hΦ : ∀ j : S, (Sum.inr j : (measTail X').circ.Loc) ∉ Φ)
    (s : (measTail X').circ.Loc → F2) :
    (measTail X').residual (slotFr X' fr A w) F s =
      Symp.comap Sum.inl (X'.residual fr (headFaults X' F) fun l => s (Sum.inl l)) +
        Symp.mk 0 ((A.dec (slotSyn X' fr s + fun j =>
            X'.residual fr (headFaults X' F) (fun l => s (Sum.inl l)) (.inr (.inr j))) +
          A.dec (slotSyn X' fr s)) • w) := by
  have h0 : slotFaults X' F = 0 :=
    funext fun j => (adm_slotFaults hF).1 j fun hj => hΦ j (mem_preimage.1 hj)
  rw [residual_measTail fr A w F hF.2 s, h0]
  simp only [Pi.zero_apply, add_zero]

/-! ### Soundness of the composite -/

variable [Fintype O]

open Classical in
variable (X') in
/-- **The bad slots** of a fault path `Φ` of the composite, for a bad region `reg` of `X'`: the
slots in the bad region of the part of `Φ` in `X'`, and the slots whose measurement is on `Φ`. -/
noncomputable def badSlots (reg : Finset X'.circ.Loc → Finset (O ⊕ S))
    (Φ : Finset (measTail X').circ.Loc) : Finset S :=
  univ.filter fun j => Sum.inr j ∈ reg (Φ.preimage Sum.inl Sum.inl_injective.injOn) ∨
    (Sum.inr j : (measTail X').circ.Loc) ∈ Φ

variable (X') in
/-- **The failure event of the composite**: the failure event of `X'` on the part of the fault
path in it, or the bad slots contain a bad set of the slot code. -/
def measTailFail (reg : Finset X'.circ.Loc → Finset (O ⊕ S))
    (fail : Finset X'.circ.Loc → Prop) (A : SlotCode S) (Φ : Finset (measTail X').circ.Loc) :
    Prop :=
  fail (Φ.preimage Sum.inl Sum.inl_injective.injOn) ∨ ¬ A.mal.Avoiding (badSlots X' reg Φ)

/-- **Soundness of the composite** (this library's construction; Gottesman `arXiv:1310.2984v3`,
Section 6, lines 441–449 and Section 7, l.573). Let `X'` be sound modulo the stabilizers of the
CSS state of the pair and the slots (`cssPhase (slotChoiCode V w A)`), for a bad region `reg`
and a failure event `fail`, and let the corrected slot outcomes of every record of the composite
of nonzero probability be orthogonal to the codewords of class `0`. Then the composite with the
tracking rule `slotFr X' fr A w` is sound modulo `cssPhase V`, the stabilizers of the encoded
`|+⟩` state, with the bad region of `X'` on `O` and the failure event `measTailFail`. The
logical `X` operators `u ∈ V` with `w · u = 1` lie in `cssPhase V`: they come from stabilizers
whose `X` part on the slots, a codeword of class `1`, is not recorded by the measurements. -/
theorem isUnencodingSound_measTail {V : LinearCode F2 O} {w : O → F2} {A : SlotCode S}
    {fr : (X'.circ.Loc → F2) → Symp (O ⊕ S) F2} {reg : Finset X'.circ.Loc → Finset (O ⊕ S)}
    {fail : Finset X'.circ.Loc → Prop}
    (h : Gadgets.Unenc.IsUnencodingSound X' fr reg fail (cssPhase (slotChoiCode V w A)))
    (hσ : ∀ s, (measTail X').circ.frag.recLaw s ≠ 0 → ∀ c ∈ A.code, A.cls ⬝ᵥ c = 0 →
      c ⬝ᵥ slotSyn X' fr s = 0) :
    Gadgets.Unenc.IsUnencodingSound (measTail X') (slotFr X' fr A w)
      (fun Φ => (reg (Φ.preimage Sum.inl Sum.inl_injective.injOn)).preimage Sum.inl
        Sum.inl_injective.injOn)
      (measTailFail X' reg fail A) (cssPhase V) := by
  intro Φ F hF hfail s hs
  simp only [measTailFail, not_or, not_not] at hfail
  obtain ⟨hA, hB⟩ := hfail
  obtain ⟨y, hy, hP⟩ := h _ (headFaults X' F) (adm_headFaults hF) hA
    (fun l => s (Sum.inl l)) (recLaw_measTail_ne_zero hs)
  set r := X'.residual fr (headFaults X' F) fun l => s (Sum.inl l) with hr
  set σ := slotSyn X' fr s
  set y' : S → F2 := fun j => y (.inr (.inr j))
  set e : S → F2 := fun j => (r + y) (.inr (.inr j)) + slotFaults X' F j (.inr j)
  obtain ⟨hyx, hyz⟩ := mem_cssPhase.1 hy
  obtain ⟨hyx₁, -, -⟩ := mem_slotChoiCode.1 hyx
  obtain ⟨hyz₁, hyz₂⟩ := mem_dual_slotChoiCode.1 hyz
  have h2 : (2 : F2) = 0 := rfl
  -- the error on the slots avoids the bad sets
  have he : A.mal.Avoiding (univ.filter fun j => e j ≠ 0) := by
    refine hB.mono fun j hj => ?_
    simp only [badSlots, mem_filter, mem_univ, true_and]
    by_cases h1 : (r + y) (.inr (.inr j)) = 0
    · refine Or.inr (by_contra fun hjΦ => (mem_filter.1 hj).2 ?_)
      have hf : slotFaults X' F j = 0 :=
        (adm_slotFaults hF).1 j fun h' => hjΦ (mem_preimage.1 h')
      simp only [e, h1, hf, Pi.zero_apply, add_zero]
    · exact Or.inl (mem_sympRegion_iff.1 (hP _ h1))
  -- the `Z` part of `y` on the slots is orthogonal to the codewords of class `0`
  have hy' : ∀ c ∈ A.code, A.cls ⬝ᵥ c = 0 → c ⬝ᵥ y' = 0 := by
    intro c hc hc0
    have h' := LinearCode.mem_dual.1 hyz₂ c hc
    rw [dotProduct_add, dotProduct_smul, dotProduct_comm c A.cls, hc0, smul_zero,
      add_zero] at h'
    exact h'
  have hσy : ∀ c ∈ A.code, A.cls ⬝ᵥ c = 0 → c ⬝ᵥ (σ + y') = 0 := fun c hc hc0 => by
    rw [dotProduct_add, hσ s hs c hc hc0, hy' c hc hc0, add_zero]
  have hdec₁ : A.dec (σ + fun j => r (.inr (.inr j)) + slotFaults X' F j (.inr j)) =
      A.one ⬝ᵥ (σ + y') := by
    have hsum : (σ + fun j => r (.inr (.inr j)) + slotFaults X' F j (.inr j)) =
        σ + y' + e := by
      funext j
      simp only [σ, y', e, Pi.add_apply]
      linear_combination (-y (.inr (.inr j))) * h2
    rw [hsum]
    exact A.dec_add _ hσy e he
  have hdec₀ : A.dec σ = A.one ⬝ᵥ σ := by
    have h' := A.dec_add σ (hσ s hs) 0 (he.mono fun j hj => by simp at hj)
    rwa [add_zero] at h'
  refine ⟨Symp.comap Sum.inl y + Symp.mk 0 ((A.one ⬝ᵥ y') • w),
    mem_cssPhase.2 ⟨?_, ?_⟩, fun i hi => ?_⟩
  · have hx : Symp.x (Symp.comap Sum.inl y + Symp.mk 0 ((A.one ⬝ᵥ y') • w)) =
        fun o => Symp.x y (Sum.inl o) := by
      funext o
      simp
    rw [hx]
    exact hyx₁
  · have hz : Symp.z (Symp.comap Sum.inl y + Symp.mk 0 ((A.one ⬝ᵥ y') • w)) =
        (fun o => Symp.z y (Sum.inl o)) + (A.one ⬝ᵥ fun j => Symp.z y (Sum.inr j)) • w := by
      funext o
      simp [y']
    rw [hz]
    exact hyz₁
  · have key : (measTail X').residual (slotFr X' fr A w) F s +
        (Symp.comap Sum.inl y + Symp.mk 0 ((A.one ⬝ᵥ y') • w)) = Symp.comap Sum.inl (r + y) := by
      rw [residual_measTail fr A w F hF.2 s, ← hr, hdec₁, hdec₀, dotProduct_add]
      funext x
      rcases x with o | o <;>
        simp only [Pi.add_apply, Symp.comap_apply_inl, Symp.comap_apply_inr, Symp.mk_inl,
          Symp.mk_inr, Pi.zero_apply, Pi.smul_apply, smul_eq_mul, add_zero]
      linear_combination ((A.one ⬝ᵥ σ) * w o + (A.one ⬝ᵥ y') * w o) * h2
    rw [key] at hi
    rw [mem_sympRegion_iff, mem_preimage]
    rcases i with o | o
    · exact mem_sympRegion_iff.1 (hP (.inl (.inl o)) hi)
    · exact mem_sympRegion_iff.1 (hP (.inr (.inl o)) hi)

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

variable {O S : Type} [Fintype O] [DecidableEq O] [Fintype S] [DecidableEq S]

/-- **The Steane tower of the CSS state of the pair and the slots, followed by the slot
measurements, is sound modulo `cssPhase V`** (this library's construction; Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449): `isUnencodingSound_measTail` for the Steane tower
of level `n` over `cssState (slotChoiCode V w A)`, with the bad region of its unencoding gadget,
under the hypothesis that the corrected slot outcomes of every record of nonzero probability are
orthogonal to the codewords of class `0`. -/
theorem steane_measTail_isUnencodingSound (V : LinearCode F2 O) (w : O → F2) (A : SlotCode S)
    (n : ℕ)
    (hσ : ∀ s, (measTail (steaneUnenc.lev (cssState (slotChoiCode V w A)) n)).circ.frag.recLaw
        s ≠ 0 → ∀ c ∈ A.code, A.cls ⬝ᵥ c = 0 →
      c ⬝ᵥ slotSyn _ (steaneUnenc.frLev (cssState (slotChoiCode V w A)) decTrX decTrZ n) s =
        0) :
    Gadgets.Unenc.IsUnencodingSound (measTail (steaneUnenc.lev (cssState (slotChoiCode V w A)) n))
      (slotFr _ (steaneUnenc.frLev (cssState (slotChoiCode V w A)) decTrX decTrZ n) A w)
      (fun Φ => ((steaneUnenc.unencodeGadget 1 (cssState (slotChoiCode V w A)) n).region
        (Φ.preimage Sum.inl Sum.inl_injective.injOn)).preimage Sum.inl Sum.inl_injective.injOn)
      (measTailFail _ (steaneUnenc.unencodeGadget 1 (cssState (slotChoiCode V w A)) n).region
        (steaneUnenc.fail 1 (cssState (slotChoiCode V w A)) n) A)
      (cssPhase V) :=
  isUnencodingSound_measTail (steane_cssState_isUnencodingSound _ n) hσ

end Steane

end FTQCLean.Tower
