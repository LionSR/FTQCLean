/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRoutedCalcMap

/-!
# The Pauli frame of a circuit with classical control, location by location

A circuit with classical control whose gates are routed CSS locations (`CMCircuit.RView`) can
carry a Pauli frame in its classical memory (Gottesman, Section 12.5.2; the frame of
Section 14.3.3). The frame moves through a location as a Pauli operator does (`RLoc.push`), and a
measurement stores its bit corrected by the frame, `b + flip`, in the part of the frame of its
qubit that it does not read: the `Z` part for a measurement of `Z`, the `X` part for one of `X`.
After a measurement this part is not read again before the qubit is prepared anew, which clears
both parts.

## Main definitions

* `CSSTower.measStore`: a measurement stores a bit in its qubit.
* `CSSTower.frLoc`: **the frame after a location with an outcome bit.**
* `CSSTower.frPath`: the frame after a list of locations with outcome bits.

## Main statements

* `CSSTower.measStore_map`, `CSSTower.frLoc_map`, `CSSTower.frPath_map`: the rules along an
  embedding of qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.5.2 and 14.3.3; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §8.2.
-/

namespace CSSTower

section Frame

variable {Q : Type} [DecidableEq Q]

/-- **A measurement stores the bit `c`** in the part of the Pauli operator of its qubit that it
does not read: the `Z` part for a measurement of `Z` (basis `false`), the `X` part for one of `X`
(basis `true`). Other locations store nothing. -/
def measStore (i : RLoc Q) (c : Bool) (v : SP Q) : SP Q :=
  match i.op with
  | .meas q => if i.β then (Function.update v.1 q (F2.ofBool c), v.2)
      else (v.1, Function.update v.2 q (F2.ofBool c))
  | _ => v

/-- **The Pauli frame after a location with the outcome bit `b`**: the frame moved through the
location, a measurement storing its bit corrected by the frame. -/
def frLoc (i : RLoc Q) (b : Bool) (v : SP Q) : SP Q :=
  measStore i (xor b (i.flip v)) (i.push v)

/-- **The Pauli frame after a list of locations with outcome bits.** -/
def frPath : List (RLoc Q × Bool) → SP Q → SP Q
  | [], v => v
  | (i, b) :: L, v => frPath L (frLoc i b v)

theorem frPath_nil (v : SP Q) : frPath [] v = v :=
  rfl

theorem frPath_cons (x : RLoc Q × Bool) (L : List (RLoc Q × Bool)) (v : SP Q) :
    frPath (x :: L) v = frPath L (frLoc x.1 x.2 v) := by
  obtain ⟨i, b⟩ := x
  rfl

theorem frPath_append (L L' : List (RLoc Q × Bool)) (v : SP Q) :
    frPath (L ++ L') v = frPath L' (frPath L v) := by
  induction L generalizing v with
  | nil => rfl
  | cons x L ih =>
    obtain ⟨i, b⟩ := x
    exact ih _

end Frame

section Map

variable {Q Q' : Type} [DecidableEq Q] [DecidableEq Q'] (κ : Q ↪ Q')

/-- **A measurement moved along an embedding stores its bit on the image of the embedding.** -/
theorem measStore_map (i : RLoc Q) (c : Bool) (v : SP Q') :
    measStore (i.map κ) c v = extSP κ (measStore i c (comapSP κ v)) v := by
  obtain ⟨β, op, sw⟩ := i
  cases op with
  | meas q =>
    have hu : ∀ x : Q' → F2, Function.update x (κ q) (F2.ofBool c) =
        Function.extend κ (Function.update (x ∘ κ) q (F2.ofBool c)) x := fun x =>
      eq_extend_of_forall κ (fun a => by
          simp only [Function.update_apply, κ.injective.eq_iff, Function.comp_apply])
        fun q' hq' => Function.update_of_ne (fun h => hq' q h.symm) _ _
    have he : ∀ x : Q' → F2, x = Function.extend κ (x ∘ κ) x := fun x =>
      eq_extend_of_forall κ (fun _ => rfl) fun _ _ => rfl
    cases β
    · exact Prod.ext (he v.1) (hu v.2)
    · exact Prod.ext (hu v.1) (he v.2)
  | prep q => exact (extSP_comapSP κ v).symm
  | cnot a c h => exact (extSP_comapSP κ v).symm
  | wait q => exact (extSP_comapSP κ v).symm

/-- **The frame after a location moved along an embedding** is computed on the image of the
embedding. -/
theorem frLoc_map (i : RLoc Q) (b : Bool) (v : SP Q') :
    frLoc (i.map κ) b v = extSP κ (frLoc i b (comapSP κ v)) v := by
  rw [frLoc, RLoc.flip_map, RLoc.push_map, measStore_map, comapSP_extSP, extSP_extSP]
  rfl

/-- **The frame after a list of locations moved along an embedding** is computed on the image
of the embedding. -/
theorem frPath_map (L : List (RLoc Q × Bool)) (v : SP Q') :
    frPath (L.map (Prod.map (RLoc.map κ) id)) v = extSP κ (frPath L (comapSP κ v)) v := by
  induction L generalizing v with
  | nil => exact (extSP_comapSP κ v).symm
  | cons x L ih =>
    rw [List.map_cons, frPath_cons, frPath_cons]
    simp only [Prod.map_fst, Prod.map_snd, id_eq]
    rw [frLoc_map, ih, comapSP_extSP, extSP_extSP]

end Map

end CSSTower
