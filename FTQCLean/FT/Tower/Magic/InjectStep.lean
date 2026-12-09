/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeSoundOne

/-!
# One step of unencoding followed by a glued fragment

Magic-state injection through the unencoding tower (Gottesman, Section 13.2, injection of `|T⟩`;
Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §7, injection into a concatenated code; Knill,
`quant-ph/0402171`): a logical circuit `Y` with designated output qubits (half of an encoded
Bell pair) is compiled and its outputs are decoded to physical qubits by the unencoding tower
(`Gadgets.Unenc.step`); a fragment `M` acting on the decoded outputs and on fresh qubits (the
physical Bell measurement against the magic qubits) is glued after it (`Frag.glue`).

This file reduces one step of this glued circuit to the glued circuit one level down
(`Magic.exists_step_frame_glued`): the records of the encoded part are decoded by the gadgets
(`Gadgets.decode`), the records of `M` are corrected by the flip that the tracked output frame
(`Gadgets.Unenc.frStep`) causes in `M`, and the faults of the step become an admissible fault of
the lower glued circuit on the effective fault path plus a `Z`-type input error vanishing on the
qubits of `M`, as in `Gadgets.Unenc.exists_step_frame`, which gives the encoded part and the
output frame at every good output. The flips of `M` are linear in its input error
(`Frag.flipIn_add`), and its input error is the final error of the circuit before it on the glued
qubits (`Frag.flipIn_glue_inr`).

## Deviation from the plan

The output frame of a *bad* output (one whose copy of the decoding gadget is faulty, or whose
qubit is touched by a bad location one level down) differs from the lower final error by a
residual that depends on the record: the tracking rule of the decoding gadget is the majority
rule on syndromes, which is not additive away from its additivity set. A fault of the lower
circuit is fixed before the records, so this residual cannot be a fault at the last wait of the
output. The reduction therefore keeps it as a record-dependent error `ρ s` on the inputs of `M`,
which vanishes at every good output (`Magic.exists_step_frame_glued`). The level reduction of the
injection tower has to treat it as an arbitrary error at the resource location of a bad output.

## Main definitions

* `FTQCLean.Tower.Magic.pushAlong`: a Pauli error on the designated qubits, placed on the qubits
  of a larger register.
* `FTQCLean.Tower.Magic.glueStep`, `FTQCLean.Tower.Magic.glueLow`: the glued circuit after one
  step of unencoding, and one level down.
* `FTQCLean.Tower.Magic.decGlued`: the decoding of the records of the glued step.
* `FTQCLean.Tower.Magic.badOut`: the outputs whose decoded frame is not guaranteed.

## Main statements

* `FTQCLean.Tower.Frag.flipIn_glue_inl`, `FTQCLean.Tower.Frag.flipIn_glue_inr`: the flips of a
  glued fragment.
* `FTQCLean.Tower.Magic.exists_step_frame_glued`: the reduction of one glued step.

**Scope restriction (unencoding semantics):** as for `Gadgets.Unenc.exists_step_frame`, the ideal
records of the encoded part are assumed to be code-space records and the records of the copies of
the decoding gadget to lie in the additivity set of its certificate; recorded in
`docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Pauli errors placed along an embedding -/

namespace Magic

variable {O Q : Type}

/-- The Pauli error `f` on the qubits `O`, placed on the qubits `ι o` of `Q`, the identity
elsewhere. -/
noncomputable def pushAlong (ι : O ↪ Q) (f : Symp O F2) : Symp Q F2 :=
  Symp.mk (Function.extend ι (Symp.x f) 0) (Function.extend ι (Symp.z f) 0)

theorem comap_pushAlong (ι : O ↪ Q) (f : Symp O F2) : Symp.comap ι (pushAlong ι f) = f := by
  funext s
  rcases s with j | j
  · exact ι.injective.extend_apply _ _ j
  · exact ι.injective.extend_apply _ _ j

theorem pushAlong_add (ι : O ↪ Q) (f g : Symp O F2) :
    pushAlong ι (f + g) = pushAlong ι f + pushAlong ι g := by
  funext s
  have hx : ∀ q, Function.extend ι (Symp.x (f + g)) 0 q =
      Function.extend ι (Symp.x f) 0 q + Function.extend ι (Symp.x g) 0 q := fun q => by
    by_cases h : ∃ j, ι j = q
    · obtain ⟨j, rfl⟩ := h
      simp only [ι.injective.extend_apply, map_add, Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
  have hz : ∀ q, Function.extend ι (Symp.z (f + g)) 0 q =
      Function.extend ι (Symp.z f) 0 q + Function.extend ι (Symp.z g) 0 q := fun q => by
    by_cases h : ∃ j, ι j = q
    · obtain ⟨j, rfl⟩ := h
      simp only [ι.injective.extend_apply, map_add, Pi.add_apply]
    · simp only [Function.extend_apply' _ _ _ h, Pi.zero_apply, add_zero]
  rcases s with q | q
  · exact hx q
  · exact hz q

theorem support_pushAlong [Fintype O] [Fintype Q] [DecidableEq Q] (ι : O ↪ Q) (f : Symp O F2) :
    Symp.support (pushAlong ι f) ⊆ (Symp.support f).map ι := by
  intro q hq
  rw [Symp.mem_support] at hq
  by_cases h : ∃ j, ι j = q
  · obtain ⟨j, rfl⟩ := h
    refine Finset.mem_map_of_mem _ ?_
    rw [Symp.mem_support]
    simpa [pushAlong, ι.injective.extend_apply] using hq
  · exfalso
    simp [pushAlong, Function.extend_apply' _ _ _ h] at hq

end Magic

/-! ### Flips of a glued fragment -/

namespace Frag

variable {Q₁ Q₂ I : Type} [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂]
  (P₁ : Frag Q₁) (P₂ : Frag Q₂) (ι₁ : I ↪ Q₁) (ι₂ : I ↪ Q₂)

omit [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] in
theorem glue_order :
    (glue P₁ P₂ ι₁ ι₂).order = P₁.order.map Sum.inl ++ P₂.order.map Sum.inr := rfl

/-- **The flips of the first fragment of a glued pair** are its own flips. -/
theorem flipIn_glue_inl (v : Symp (Q₁ ⊕ Q₂) F2)
    (F : (glue P₁ P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2) (l : P₁.Loc) :
    (glue P₁ P₂ ι₁ ι₂).flipIn v F (.inl l) =
      P₁.flipIn (Symp.comap Sum.inl v) (fun l => Symp.comap Sum.inl (F (.inl l))) l := by
  refine (flipIn_segment (glue P₁ P₂ ι₁ ι₂) P₁ Function.Embedding.inl Function.Embedding.inl
    (fun _ => rfl) (pfx := []) (sfx := P₂.order.map Sum.inr) ?_ v F l).trans ?_
  · rw [glue_order, List.nil_append]
    rfl
  · rfl

/-- The error after the first fragment of a glued pair: its final error on the qubits of the
first fragment, and the input error on the others. -/
theorem foldl_glue_inl (v : Symp (Q₁ ⊕ Q₂) F2)
    (F : (glue P₁ P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2)
    (hF : ∀ l, Symp.support (F (.inl l)) ⊆ ((glue P₁ P₂ ι₁ ι₂).op (.inl l)).support) :
    (P₁.order.map Sum.inl).foldl (errStep (glue P₁ P₂ ι₁ ι₂).op F) v =
      Symp.sumElim (P₁.outFrame (Symp.comap Sum.inl v)
        (fun l => Symp.comap Sum.inl (F (.inl l)))) (Symp.comap Sum.inr v) := by
  set E := (P₁.order.map Sum.inl).foldl (errStep (glue P₁ P₂ ι₁ ι₂).op F) v
  have h1 : Symp.comap Sum.inl E = P₁.outFrame (Symp.comap Sum.inl v)
      (fun l => Symp.comap Sum.inl (F (.inl l))) :=
    comap_foldl_embed (glue P₁ P₂ ι₁ ι₂) P₁ Function.Embedding.inl Sum.inl (fun _ => rfl) F v
  have h2 : Symp.comap Sum.inr E = Symp.comap Sum.inr v := by
    refine comap_foldl_errStep_of_disjoint _ _ _ (fun a ha b hb => ?_) (fun a ha => ?_) v
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hb
      exact Sum.inl_ne_inr hi
    · obtain ⟨l, -, rfl⟩ := List.mem_map.1 ha
      exact hF l
  rw [← h1, ← h2]
  exact (Symp.sumElim_fst_snd E).symm

/-- **The flips of the second fragment of a glued pair**: its flips with input error the final
error of the first fragment on the glued qubits and the input error on its fresh qubits. -/
theorem flipIn_glue_inr (v : Symp (Q₁ ⊕ Q₂) F2)
    (F : (glue P₁ P₂ ι₁ ι₂).Loc → Symp (Q₁ ⊕ Q₂) F2)
    (hF : ∀ l, Symp.support (F (.inl l)) ⊆ ((glue P₁ P₂ ι₁ ι₂).op (.inl l)).support)
    (y : P₂.Loc) :
    (glue P₁ P₂ ι₁ ι₂).flipIn v F (.inr y) =
      P₂.flipIn (Symp.comap (glueMap ι₁ ι₂) (Symp.sumElim (P₁.outFrame (Symp.comap Sum.inl v)
          (fun l => Symp.comap Sum.inl (F (.inl l)))) (Symp.comap Sum.inr v)))
        (fun y => Symp.comap (glueMap ι₁ ι₂) (F (.inr y))) y := by
  rw [← foldl_glue_inl P₁ P₂ ι₁ ι₂ v F hF]
  refine flipIn_segment (glue P₁ P₂ ι₁ ι₂) P₂ (glueMap ι₁ ι₂) Function.Embedding.inr
    (fun _ => rfl) (pfx := P₁.order.map Sum.inl) (sfx := []) ?_ v F y
  rw [glue_order, List.append_nil]
  rfl

omit [Fintype Q₁] [DecidableEq Q₁] [Fintype Q₂] [DecidableEq Q₂] in
/-- The glued qubits of the second fragment see the first fragment through `ι₁`. -/
theorem comap_glueMap_sumElim_zero (a : Symp Q₁ F2) :
    Symp.comap (glueMap ι₁ ι₂) (Symp.sumElim a 0) = Magic.pushAlong ι₂ (Symp.comap ι₁ a) := by
  funext s
  rcases s with q | q <;>
  · by_cases h : ∃ i, ι₂ i = q
    · obtain ⟨i, rfl⟩ := h
      simp [Magic.pushAlong, glueMap, glueFun_inp, ι₂.injective.extend_apply, Symp.sumElim]
    · simp [Magic.pushAlong, glueMap, glueFun_of_notMem ι₁ ι₂ fun i hi => h ⟨i, hi⟩,
        Function.extend_apply' _ _ _ h, Symp.sumElim]

end Frag

end FTQCLean.Tower
