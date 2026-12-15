/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Locality
import FTQCLean.FT.Tower.UnencodeOutput

/-!
# The junction producing an encoded magic pair

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate `U` through
the encoded ancilla `(1 ⊗ U)|Φ⟩`; for the `T` gate this ancilla is a magic state, which is not a
stabilizer state, and the source prepares it in a concatenated code (l.447–449). This file gives
the circuit and Pauli-frame side of a different preparation, which is this library's construction
and not the source's (its state-level identity is `FTQCLean.Tower.sum_ppCoef_magicPair`).

A circuit `X'` with output qubits `O ⊕ {a'}` prepares a CSS state (the Choi state of a logical
qubit, `FTQCLean.Tower.choiCode`). The **junction** acts on two new qubits, `0` (the raw qubit
`m`) and `1`, which is identified with `a'`: the preparation of `m` (`prepPlus`, the placeholder
of the raw one-qubit preparation, which the state-level statement replaces by the raw magic
state), a controlled-NOT from `m` to `a'`, a measurement of `X` on `m` and of `Z` on `a'`. The
composite `magicOut X'` is `X'` followed by the junction (`Frag.glue`), with output qubits `O`.

The tracking rule `magicFr X' fr ℓ w` reads the frame `fr` of `X'` from the record of `X'`; its
part on `O` is kept, and its part on `a'` shifts the two junction outcomes: with `t` the outcome
of `Z` on `a'` and `s` that of `X` on `m`, the frame on `O` is the frame of `X'` on `O` plus the
logical Pauli operator `X^{(t + f_x(a')) ℓ} Z^{(s + f_z(a')) w}`. For the pair code these are
the corrections of `sum_ppCoef_magicPair` with `ℓ = pairLogX C q` and `w = pairLogZ C q`.

The residual of the composite (`residual_magicOut`) is, for faults on the qubits of their
locations, the residual of `X'` on `O` plus the logical Pauli operator whose exponents are the
residual of `X'` at `a'` (its `X` part for `ℓ`, its `Z` part for `w`) plus the flips of the two
junction measurements caused by the junction faults alone.

## Main definitions

* `FTQCLean.Tower.junctionFrag`: the four locations of the junction.
* `FTQCLean.Tower.magicOut`: a circuit with output qubits `O ⊕ {a'}` followed by the junction.
* `FTQCLean.Tower.magicFr`: the tracking rule of the composite.
* `FTQCLean.Tower.choiFaults`, `FTQCLean.Tower.junctionFaults`: the faults of the composite
  restricted to the first circuit and to the junction.

## Main statements

* `FTQCLean.Tower.Frag.flipIn_glue_inl`, `FTQCLean.Tower.Frag.flipIn_glue_inr`,
  `FTQCLean.Tower.Frag.outFrame_glue`: flips and final error of a glued fragment.
* `FTQCLean.Tower.residual_magicOut`: the residual of the composite.
-/

open Finset

namespace FTQCLean.Tower

namespace Frag

section Glue

variable {Q₁ Q₂ I : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
  (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)

/-- **The flip at a location of the first fragment of a glued pair** is the flip of the first
fragment, with the restricted input error and faults. -/
theorem flipIn_glue_inl (v : Symp (Q₁ ⊕ Q₂) F2) (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2)
    (l : P₁.Loc) :
    (P₁.glue P₂ ι₁ ι₂).flipIn v F (Sum.inl l) =
      P₁.flipIn (Symp.comap Sum.inl v) (fun l => Symp.comap Sum.inl (F (Sum.inl l))) l := by
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P₁.mem_order l)
  refine flipIn_embed (P₁.glue P₂ ι₁ ι₂) P₁ Function.Embedding.inl Sum.inl (fun _ => rfl) [] v F l
    ?_
  refine List.takeWhile_ne_of_eq_append (B := B.map Sum.inl ++ P₂.order.map Sum.inr) ?_ ?_
  · have h : (P₁.order.map Sum.inl ++ P₂.order.map Sum.inr : List (P₁.Loc ⊕ P₂.Loc)) =
        (P₁.order.takeWhile fun x => decide (x ≠ l)).map Sum.inl ++
          Sum.inl l :: (B.map Sum.inl ++ P₂.order.map Sum.inr) := by
      conv_lhs => rw [hB]
      simp
    exact h
  · intro h
    obtain ⟨x, hx, hxl⟩ := List.mem_map.1 h
    exact List.not_mem_takeWhile_ne _ _ (Sum.inl_injective hxl ▸ hx)

/-- **The flip at a location of the second fragment of a glued pair** is the flip of the second
fragment, with input the error after the first fragment and the faults, both restricted to the
qubits of the second fragment. -/
theorem flipIn_glue_inr (v : Symp (Q₁ ⊕ Q₂) F2) (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2)
    (l : P₂.Loc) :
    (P₁.glue P₂ ι₁ ι₂).flipIn v F (Sum.inr l) =
      P₂.flipIn (Symp.comap (glueMap ι₁ ι₂)
          ((P₁.order.map Sum.inl).foldl (errStep (P₁.glue P₂ ι₁ ι₂).op F) v))
        (fun l => Symp.comap (glueMap ι₁ ι₂) (F (Sum.inr l))) l := by
  obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P₂.mem_order l)
  refine flipIn_embed (P₁.glue P₂ ι₁ ι₂) P₂ (glueMap ι₁ ι₂) Sum.inr (fun _ => rfl)
    (P₁.order.map Sum.inl) v F l ?_
  refine List.takeWhile_ne_of_eq_append (B := B.map Sum.inr) ?_ ?_
  · have h : (P₁.order.map Sum.inl ++ P₂.order.map Sum.inr : List (P₁.Loc ⊕ P₂.Loc)) =
        (P₁.order.map Sum.inl ++ (P₂.order.takeWhile fun x => decide (x ≠ l)).map Sum.inr) ++
          Sum.inr l :: B.map Sum.inr := by
      conv_lhs => rw [hB]
      simp
    exact h
  · intro h
    rcases List.mem_append.1 h with h | h
    · obtain ⟨x, -, hx⟩ := List.mem_map.1 h
      exact Sum.inl_ne_inr hx
    · obtain ⟨x, hx, hxl⟩ := List.mem_map.1 h
      exact List.not_mem_takeWhile_ne _ _ (Sum.inr_injective hxl ▸ hx)

/-- **The final error of a glued pair**: the propagation through the locations of the second
fragment of the error after those of the first. -/
theorem outFrame_glue (v : Symp (Q₁ ⊕ Q₂) F2)
    (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2) :
    (P₁.glue P₂ ι₁ ι₂).outFrame v F = (P₂.order.map Sum.inr).foldl
      (errStep (P₁.glue P₂ ι₁ ι₂).op F)
        ((P₁.order.map Sum.inl).foldl (errStep (P₁.glue P₂ ι₁ ι₂).op F) v) := by
  rw [outFrame_eq]
  exact List.foldl_append

/-- The flip of the faults at a location of the first fragment of a glued pair. -/
theorem flip_glue_inl (F : (P₁.glue P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2) (l : P₁.Loc) :
    (P₁.glue P₂ ι₁ ι₂).flip F (Sum.inl l) =
      P₁.flip (fun l => Symp.comap Sum.inl (F (Sum.inl l))) l := by
  rw [← flipIn_zero, flipIn_glue_inl, map_zero, flipIn_zero]

end Glue

end Frag

/-! ### The junction -/

/-- A qubit of the junction, as the qubit of a one-qubit operation. -/
def junctionQubit (i : Fin 2) : Fin 1 ↪ Fin 2 := ⟨fun _ => i, fun a b _ => Subsingleton.elim a b⟩

/-- The operations of the junction on its qubits `0` (the raw qubit `m`) and `1` (the extra
qubit `a'` of the Choi state). -/
def junctionOp : Fin 4 → Op (Fin 2)
  | 0 => ⟨.prepPlus, junctionQubit 0⟩
  | 1 => ⟨.cnot, Function.Embedding.refl _⟩
  | 2 => ⟨.measX, junctionQubit 0⟩
  | 3 => ⟨.measZ, junctionQubit 1⟩

/-- **The junction**: preparation of `|+⟩` on the raw qubit `0` (the placeholder of the raw
one-qubit preparation), a controlled-NOT from `0` to `1`, a measurement of `X` on `0` and a
measurement of `Z` on `1`. -/
abbrev junctionFrag : Frag (Fin 2) where
  Loc := Fin 4
  op := junctionOp
  order := List.finRange 4
  nodup := List.nodup_finRange 4
  mem_order := List.mem_finRange

/-- The preparation of the raw qubit acts as the Hadamard gate on it. -/
theorem junction_act_zero (v : Symp (Fin 2) F2) : (junctionOp 0).act v = hAct 0 v := rfl

/-- The controlled-NOT of the junction. -/
theorem junction_act_one (v : Symp (Fin 2) F2) : (junctionOp 1).act v = cnotAct 0 1 v := rfl

/-- The measurement of `X` does not change the error. -/
theorem junction_act_two (v : Symp (Fin 2) F2) : (junctionOp 2).act v = v := rfl

/-- The measurement of `X` on the raw qubit records the `Z` part there. -/
theorem junction_bit_two (v : Symp (Fin 2) F2) : (junctionOp 2).bit v = v (.inr 0) := rfl

/-- The measurement of `Z` on the qubit `1` records the `X` part there. -/
theorem junction_bit_three (v : Symp (Fin 2) F2) : (junctionOp 3).bit v = v (.inl 1) := rfl

/-- **The flip of the measurement of `X` by an input error**: for an input error without `X`
part on the raw qubit, it is the `Z` part on the qubit `1`, carried to the raw qubit by the
controlled-NOT. -/
theorem junction_flipIn_two (u : Symp (Fin 2) F2) (h0 : u (.inl 0) = 0) :
    junctionFrag.flipIn u 0 (2 : Fin 4) = u (.inr 1) := by
  have hw : (List.finRange 4).takeWhile (fun x => decide (x ≠ (2 : Fin 4))) = [0, 1] := by
    decide
  rw [Frag.flipIn_eq]
  simp only [Frag.errBefore, hw, List.foldl_cons, List.foldl_nil, errStep, Pi.zero_apply,
    add_zero, junction_act_zero, junction_act_one, junction_bit_two]
  simp [cnotAct, hAct, h0]

/-- **The flip of the measurement of `Z` by an input error**: for an input error without `Z`
part on the raw qubit, it is the `X` part on the qubit `1`. -/
theorem junction_flipIn_three (u : Symp (Fin 2) F2) (h0 : u (.inr 0) = 0) :
    junctionFrag.flipIn u 0 (3 : Fin 4) = u (.inl 1) := by
  have hw : (List.finRange 4).takeWhile (fun x => decide (x ≠ (3 : Fin 4))) = [0, 1, 2] := by
    decide
  rw [Frag.flipIn_eq]
  simp only [Frag.errBefore, hw, List.foldl_cons, List.foldl_nil, errStep, Pi.zero_apply,
    add_zero, junction_act_zero, junction_act_one, junction_act_two, junction_bit_three]
  simp [cnotAct, hAct, h0]

/-! ### A fragment followed by the junction -/

section GlueJunction

variable {Q₁ : Type} (ι₁ : Unit ↪ Q₁)

/-- The qubit `1` of the junction, identified with the extra qubit of the Choi state. -/
def junctionIn : Unit ↪ Fin 2 := ⟨fun _ => 1, fun a b _ => Subsingleton.elim a b⟩

/-- The raw qubit of the junction is a new qubit of the glued fragment. -/
theorem glueMap_junction_zero : Frag.glueMap ι₁ junctionIn 0 = Sum.inr 0 :=
  Frag.glueFun_of_notMem _ _ fun i => by cases i; decide

/-- The qubit `1` of the junction is the qubit `ι₁ ()` of the first fragment. -/
theorem glueMap_junction_one : Frag.glueMap ι₁ junctionIn 1 = Sum.inl (ι₁ ()) :=
  Frag.glueFun_inp ι₁ junctionIn ()

variable [Fintype Q₁] [DecidableEq Q₁] {P₁ : Frag Q₁} {ι₁}

/-- For faults on the qubits of their locations, the error after the first fragment vanishes on
the new qubits. -/
theorem comap_inr_foldl_glue_junction
    {F : (P₁.glue junctionFrag ι₁ junctionIn).Loc → Symp (Q₁ ⊕ Fin 2) F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((P₁.glue junctionFrag ι₁ junctionIn).op l).support) :
    Symp.comap Sum.inr
      ((P₁.order.map Sum.inl).foldl (errStep (P₁.glue junctionFrag ι₁ junctionIn).op F) 0) =
        0 := by
  refine (comap_foldl_errStep_of_disjoint _ F _ (fun a ha b hb => ?_) (fun a _ => hF a) 0).trans
    (map_zero _)
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q, -, hq⟩ := Finset.mem_map.1 (((P₁.op l).support_map Function.Embedding.inl).subst
    (motive := fun t => Sum.inr b ∈ t) hb)
  exact Sum.inl_ne_inr hq

/-- The error after the first fragment, on its qubits, is its final error with the restricted
faults. -/
theorem comap_inl_foldl_glue_junction
    (F : (P₁.glue junctionFrag ι₁ junctionIn).Loc → Symp (Q₁ ⊕ Fin 2) F2) :
    Symp.comap Sum.inl
      ((P₁.order.map Sum.inl).foldl (errStep (P₁.glue junctionFrag ι₁ junctionIn).op F) 0) =
        P₁.outFrame 0 fun l => Symp.comap Sum.inl (F (Sum.inl l)) := by
  have h := Frag.comap_foldl_embed (P₁.glue junctionFrag ι₁ junctionIn) P₁
    Function.Embedding.inl Sum.inl (fun _ => rfl) F 0
  rw [map_zero] at h
  exact h

/-- **The flip of the measurement of `X` of the junction**: the `Z` part at `ι₁ ()` of the final
error of the first fragment plus the flip caused by the junction faults. -/
theorem flip_glue_junction_two
    {F : (P₁.glue junctionFrag ι₁ junctionIn).Loc → Symp (Q₁ ⊕ Fin 2) F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((P₁.glue junctionFrag ι₁ junctionIn).op l).support) :
    (P₁.glue junctionFrag ι₁ junctionIn).flip F (Sum.inr 2) =
      P₁.outFrame 0 (fun l => Symp.comap Sum.inl (F (Sum.inl l))) (.inr (ι₁ ())) +
        junctionFrag.flip (fun j => Symp.comap (Frag.glueMap ι₁ junctionIn) (F (Sum.inr j))) 2 := by
  set e₁ := (P₁.order.map Sum.inl).foldl (errStep (P₁.glue junctionFrag ι₁ junctionIn).op F) 0
    with he₁
  have hu0 : Symp.comap (Frag.glueMap ι₁ junctionIn) e₁ (.inl 0) = 0 := by
    rw [Symp.comap_apply_inl, glueMap_junction_zero]
    exact congrFun (comap_inr_foldl_glue_junction hF) (.inl 0)
  have hu1 : Symp.comap (Frag.glueMap ι₁ junctionIn) e₁ (.inr 1) =
      P₁.outFrame 0 (fun l => Symp.comap Sum.inl (F (Sum.inl l))) (.inr (ι₁ ())) := by
    rw [Symp.comap_apply_inr, glueMap_junction_one]
    exact congrFun (comap_inl_foldl_glue_junction F) (.inr (ι₁ ()))
  rw [← junction_flipIn_two _ hu0] at hu1
  rw [← hu1, ← Frag.flipIn_zero]
  refine (Frag.flipIn_glue_inr P₁ junctionFrag ι₁ junctionIn 0 F 2).trans ?_
  rw [Frag.flipIn_eq_add_flip]
  rfl

/-- **The flip of the measurement of `Z` of the junction**: the `X` part at `ι₁ ()` of the final
error of the first fragment plus the flip caused by the junction faults. -/
theorem flip_glue_junction_three
    {F : (P₁.glue junctionFrag ι₁ junctionIn).Loc → Symp (Q₁ ⊕ Fin 2) F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((P₁.glue junctionFrag ι₁ junctionIn).op l).support) :
    (P₁.glue junctionFrag ι₁ junctionIn).flip F (Sum.inr 3) =
      P₁.outFrame 0 (fun l => Symp.comap Sum.inl (F (Sum.inl l))) (.inl (ι₁ ())) +
        junctionFrag.flip (fun j => Symp.comap (Frag.glueMap ι₁ junctionIn) (F (Sum.inr j))) 3 := by
  set e₁ := (P₁.order.map Sum.inl).foldl (errStep (P₁.glue junctionFrag ι₁ junctionIn).op F) 0
    with he₁
  have hu0 : Symp.comap (Frag.glueMap ι₁ junctionIn) e₁ (.inr 0) = 0 := by
    rw [Symp.comap_apply_inr, glueMap_junction_zero]
    exact congrFun (comap_inr_foldl_glue_junction hF) (.inr 0)
  have hu1 : Symp.comap (Frag.glueMap ι₁ junctionIn) e₁ (.inl 1) =
      P₁.outFrame 0 (fun l => Symp.comap Sum.inl (F (Sum.inl l))) (.inl (ι₁ ())) := by
    rw [Symp.comap_apply_inl, glueMap_junction_one]
    exact congrFun (comap_inl_foldl_glue_junction F) (.inl (ι₁ ()))
  rw [← junction_flipIn_three _ hu0] at hu1
  rw [← hu1, ← Frag.flipIn_zero]
  refine (Frag.flipIn_glue_inr P₁ junctionFrag ι₁ junctionIn 0 F 3).trans ?_
  rw [Frag.flipIn_eq_add_flip]
  rfl

/-- **The final error on qubits that the junction does not touch** is the final error of the
first fragment there. -/
theorem comap_outFrame_glue_junction {A : Type} (κ : A → Q₁) (hκ : ∀ a, κ a ≠ ι₁ ())
    {F : (P₁.glue junctionFrag ι₁ junctionIn).Loc → Symp (Q₁ ⊕ Fin 2) F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((P₁.glue junctionFrag ι₁ junctionIn).op l).support) :
    Symp.comap (fun a => Sum.inl (κ a)) ((P₁.glue junctionFrag ι₁ junctionIn).outFrame 0 F) =
      Symp.comap κ (P₁.outFrame 0 fun l => Symp.comap Sum.inl (F (Sum.inl l))) := by
  rw [Frag.outFrame_glue]
  have h := congrArg (Symp.comap κ) (comap_inl_foldl_glue_junction F)
  refine (comap_foldl_errStep_of_disjoint _ F _ (fun a ha b hb => ?_) (fun a _ => hF a) _).trans
    (Eq.trans ?_ h)
  swap
  · funext x
    rcases x with a | a <;> rfl
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  obtain ⟨q, -, hq⟩ := Finset.mem_map.1 (((junctionOp j).support_map
    (Frag.glueMap ι₁ junctionIn)).subst (motive := fun t => Sum.inl (κ b) ∈ t) hb)
  have hq' : q = 0 ∨ q = 1 := by fin_cases q <;> simp
  rcases hq' with rfl | rfl
  · rw [glueMap_junction_zero] at hq
    exact Sum.inr_ne_inl hq
  · rw [glueMap_junction_one] at hq
    exact hκ b (Sum.inl_injective hq).symm

end GlueJunction

/-! ### The composite circuit -/

section Composite

variable {Out O : Type} (X' : OutCirc Out (O ⊕ Unit))

/-- The extra qubit `a'` of the Choi state, as the input of the junction. -/
def choiIn : Unit ↪ X'.circ.Q := Function.Embedding.inr.trans X'.out

/-- **The composite**: the circuit `X'`, whose output qubits are `O` and the extra qubit `a'`,
followed by the junction on `a'` and a new raw qubit; the output qubits are `O` and the classical
output is that of `X'`. -/
noncomputable def magicOut : OutCirc Out O where
  circ :=
    { Q := X'.circ.Q ⊕ Fin 2
      frag := X'.circ.frag.glue junctionFrag (choiIn X') junctionIn
      post := fun s => X'.circ.post fun l => s (Sum.inl l) }
  out := (Function.Embedding.inl.trans X'.out).trans Function.Embedding.inl

/-- The logical Pauli operator `X^{a ℓ} Z^{b w}` on `O`. -/
def junctionPauli (ℓ w : O → F2) (a b : F2) : Symp O F2 := Symp.mk (a • ℓ) (b • w)

/-- **The tracking rule of the composite**, from a tracking rule `fr` of `X'`: the frame of `X'`
on `O` plus the logical Pauli operator `X^{t ℓ} Z^{s w}`, where `t` is the outcome of `Z` on `a'`
plus the `X` part of the frame of `X'` at `a'`, and `s` the outcome of `X` on the raw qubit plus
the `Z` part of that frame at `a'`. -/
def magicFr (fr : (X'.circ.Loc → F2) → Symp (O ⊕ Unit) F2) (ℓ w : O → F2)
    (s : (magicOut X').circ.Loc → F2) : Symp O F2 :=
  Symp.comap Sum.inl (fr fun l => s (Sum.inl l)) +
    junctionPauli ℓ w (s (Sum.inr (3 : Fin 4)) + fr (fun l => s (Sum.inl l)) (.inl (.inr ())))
      (s (Sum.inr (2 : Fin 4)) + fr (fun l => s (Sum.inl l)) (.inr (.inr ())))

/-- The faults of the composite at the locations of `X'`, restricted to the qubits of `X'`. -/
def choiFaults (F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2) :
    X'.circ.Loc → Symp X'.circ.Q F2 :=
  fun l => Symp.comap Sum.inl (F (Sum.inl l))

/-- The faults of the composite at the junction, restricted to the two junction qubits. -/
noncomputable def junctionFaults (F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2) :
    Fin 4 → Symp (Fin 2) F2 :=
  fun j => Symp.comap (Frag.glueMap (choiIn X') junctionIn) (F (Sum.inr j))

/-- **The residual of the composite** (this library's construction; the source, Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic ancilla in a concatenated code).
For faults on the qubits of their locations, the residual of the composite at the ideal record
`s` is the residual of `X'` on `O` at the restricted record, plus the logical Pauli operator
`X^{a ℓ} Z^{b w}`, where `a` is the `X` part at `a'` of that residual plus the flip of the
measurement of `Z` caused by the junction faults, and `b` its `Z` part at `a'` plus the flip of
the measurement of `X`. -/
theorem residual_magicOut (fr : (X'.circ.Loc → F2) → Symp (O ⊕ Unit) F2) (ℓ w : O → F2)
    (F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2)
    (hF : ∀ l, Symp.support (F l) ⊆ ((magicOut X').circ.frag.op l).support)
    (s : (magicOut X').circ.Loc → F2) :
    (magicOut X').residual (magicFr X' fr ℓ w) F s =
      Symp.comap Sum.inl (X'.residual fr (choiFaults X' F) fun l => s (Sum.inl l)) +
        junctionPauli ℓ w
          (X'.residual fr (choiFaults X' F) (fun l => s (Sum.inl l)) (.inl (.inr ())) +
            junctionFrag.flip (junctionFaults X' F) 3)
          (X'.residual fr (choiFaults X' F) (fun l => s (Sum.inl l)) (.inr (.inr ())) +
            junctionFrag.flip (junctionFaults X' F) 2) := by
  have hflip : ∀ l, (magicOut X').circ.frag.flip F (Sum.inl l) =
      X'.circ.frag.flip (choiFaults X' F) l := fun l =>
    Frag.flip_glue_inl X'.circ.frag junctionFrag (choiIn X') junctionIn F l
  have h2 : (magicOut X').circ.frag.flip F (Sum.inr 2) =
      X'.circ.frag.outFrame 0 (choiFaults X' F) (.inr (X'.out (.inr ()))) +
        junctionFrag.flip (junctionFaults X' F) 2 :=
    flip_glue_junction_two (P₁ := X'.circ.frag) (ι₁ := choiIn X') hF
  have h3 : (magicOut X').circ.frag.flip F (Sum.inr 3) =
      X'.circ.frag.outFrame 0 (choiFaults X' F) (.inl (X'.out (.inr ()))) +
        junctionFrag.flip (junctionFaults X' F) 3 :=
    flip_glue_junction_three (P₁ := X'.circ.frag) (ι₁ := choiIn X') hF
  have hout : Symp.comap (magicOut X').out ((magicOut X').circ.frag.outFrame 0 F) =
      Symp.comap (fun o => X'.out (Sum.inl o)) (X'.circ.frag.outFrame 0 (choiFaults X' F)) :=
    comap_outFrame_glue_junction (P₁ := X'.circ.frag) (ι₁ := choiIn X')
      (fun o => X'.out (Sum.inl o)) (fun o h => Sum.inl_ne_inr (X'.out.injective h)) hF
  have hrec : (fun l => (s + (magicOut X').circ.frag.flip F) (Sum.inl l)) =
      (fun l => s (Sum.inl l)) + X'.circ.frag.flip (choiFaults X' F) := by
    funext l
    exact congrArg (s (Sum.inl l) + ·) (hflip l)
  have h2' : (s + (magicOut X').circ.frag.flip F) (Sum.inr 2) = s (Sum.inr 2) +
      (X'.circ.frag.outFrame 0 (choiFaults X' F) (.inr (X'.out (.inr ()))) +
        junctionFrag.flip (junctionFaults X' F) 2) := congrArg (s (Sum.inr 2) + ·) h2
  have h3' : (s + (magicOut X').circ.frag.flip F) (Sum.inr 3) = s (Sum.inr 3) +
      (X'.circ.frag.outFrame 0 (choiFaults X' F) (.inl (X'.out (.inr ()))) +
        junctionFrag.flip (junctionFaults X' F) 3) := congrArg (s (Sum.inr 3) + ·) h3
  rw [OutCirc.residual, OutCirc.residual, magicFr, magicFr, hout, hrec, h2', h3']
  have two_eq_zero : (2 : F2) = 0 := rfl
  funext x
  rcases x with o | o <;>
    simp only [junctionPauli, Pi.add_apply, Symp.comap_apply_inl, Symp.comap_apply_inr, Symp.mk_inl,
      Symp.mk_inr, Pi.smul_apply, smul_eq_mul, map_add]
  · linear_combination (s (Sum.inr 3) * ℓ o) * two_eq_zero
  · linear_combination (s (Sum.inr 2) * w o) * two_eq_zero

end Composite

end FTQCLean.Tower
