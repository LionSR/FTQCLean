/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.WireSpec
import FTQCLean.FT.ExRec.HilbertSteaneECChannel

/-!
# Circuits with classical wires whose locations are replaced by segments (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 286–291) with Section 13.5: in a measurement-free protocol the
preparation of a good magic state is itself a circuit without measurement, on ancilla wires.
This file holds what the constructions of that kind share: every location of a circuit is
replaced by a segment of `K` locations on the wires `W × A`, the wire `w` of the circuit being
`(w, a₀)` and the wires `(w, a)`, `a ≠ a₀`, its ancillas.

## Main definitions

* `MFGad.slotN`, `MFGad.slotIx`, `MFGad.slotKind`: the locations of the segments, in time order.
* `MFGad.ancInput`: the input state with the ancillas in `|0⟩`.
* `MFGad.locSet`, `MFGad.listProds`: the operators of a location that is ideal or faulty, and
  the products of one operator per location of a list.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–291), Section 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-- **The number of locations, minus two, of a circuit of `n + 2` segments of `K` locations.** -/
def slotN (n K : ℕ) : ℕ := (n + 2) * K - 2

theorem slotN_add_two (n K : ℕ) [NeZero K] : slotN n K + 2 = (n + 2) * K := by
  have hK : 1 ≤ K := Nat.one_le_iff_ne_zero.2 (NeZero.ne K)
  have h : 2 ≤ (n + 2) * K := (Nat.le_add_left 2 n).trans (Nat.le_mul_of_pos_right _ hK)
  exact Nat.sub_add_cancel h

/-- **The location of the slot `s` of the segment `j`**: the segments follow each other in
time order. -/
def slotIx (n K : ℕ) [NeZero K] : Fin (n + 2) × Fin K ≃ Fin (slotN n K + 2) :=
  finProdFinEquiv.trans (finCongr (slotN_add_two n K).symm)

/-- The time of the slot `s` of the segment `j`. -/
theorem slotIx_val (n K : ℕ) [NeZero K] (j : Fin (n + 2)) (s : Fin K) :
    (slotIx n K (j, s)).val = s.val + K * j.val :=
  rfl

/-- The segments are in time order, and so are the slots of a segment. -/
theorem slotIx_lt_iff (n K : ℕ) [NeZero K] (j j' : Fin (n + 2)) (s s' : Fin K) :
    slotIx n K (j, s) < slotIx n K (j', s') ↔ j < j' ∨ j = j' ∧ s < s' := by
  rw [Fin.lt_def, slotIx_val, slotIx_val, Fin.lt_def, Fin.lt_def, Fin.ext_iff]
  have hs := s.isLt
  have hs' := s'.isLt
  constructor
  · intro h
    by_contra hc
    rcases lt_trichotomy j.val j'.val with h1 | h1 | h1
    · exact hc (Or.inl h1)
    · rw [h1] at h
      exact hc (Or.inr ⟨h1, by omega⟩)
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h1)
      rw [Nat.mul_succ] at this
      omega
  · rintro (h | ⟨h, h'⟩)
    · have := Nat.mul_le_mul_left K (Nat.succ_le_of_lt h)
      rw [Nat.mul_succ] at this
      omega
    · rw [h]
      omega

variable {W' : Type}

/-- **The locations of a circuit made of segments**: the location of the slot `s` of the
segment `j` is `seg j s`. -/
def slotKind {n K : ℕ} [NeZero K] (seg : Fin (n + 2) → ℕ → WLoc W')
    (p : Fin (slotN n K + 2)) : WLoc W' :=
  seg ((slotIx n K).symm p).1 ((slotIx n K).symm p).2.val

theorem slotKind_slotIx {n K : ℕ} [NeZero K] (seg : Fin (n + 2) → ℕ → WLoc W')
    (j : Fin (n + 2)) (s : Fin K) : slotKind seg (slotIx n K (j, s)) = seg j s.val := by
  rw [slotKind, Equiv.symm_apply_apply]

variable {W A : Type}

/-- **The input state with the ancillas in `|0⟩`**: the wire `w` is `(w, a₀)`, the wires
`(w, a)` with `a ≠ a₀` are its ancillas. -/
noncomputable def ancInput [DecidableEq A] [Fintype W] [Fintype A] (a₀ : A)
    (input : (W → F2) → ℂ) (σ : W × A → F2) : ℂ :=
  input (fun w => σ (w, a₀)) * if ∀ w a, a ≠ a₀ → σ (w, a) = 0 then 1 else 0

-- SKEL unit=g15.md_merge size=S route=split σ into its values at a₀ and elsewhere; one term
/-- The input state with the ancillas in `|0⟩` is normalized. -/
theorem ancInput_norm [DecidableEq A] [Fintype W] [Fintype A] [DecidableEq W] (a₀ : A)
    {input : (W → F2) → ℂ} (h : star input ⬝ᵥ input = 1) :
    star (ancInput a₀ input) ⬝ᵥ ancInput a₀ input = 1 := by
  sorry

variable [Fintype W] [DecidableEq W]

/-- **The operators of a location**: its ideal Kraus operators, or, when it is faulty, every
operator on its wires. -/
noncomputable def locSet (k : WLoc W) (faulty : Prop) [Decidable faulty] :
    Set (Matrix (W → F2) (W → F2) ℂ) :=
  if faulty then {M | Matrix.IsSupportedOn (X := fun _ : W => F2) M k.supp}
  else Set.range k.fam.op

/-- **The products, in time order, of one operator per location of a list** whose locations
at the positions of `F` are faulty. -/
noncomputable def listProds (L : List (WLoc W)) (F : Finset ℕ) : Set (Matrix (W → F2) (W → F2) ℂ) :=
  prodSet (fun l => locSet (L.getD l (WLoc.idle ∅)) (l ∈ F)) L.length

-- SKEL unit=g15.md_merge size=M route=liftI_eraseOp, liftI_mul_projOn, liftI_ctl1 per constructor
/-- **Products of operators of a list placed on other wires**: every product of one operator
per location of the list `L` placed on the wires `e w`, ideal or arbitrary on the wires of the
location, is such a product for `L`, placed on the wires `e w`. -/
theorem exists_liftI_of_mem_listProds_map {W' : Type} [Fintype W'] [DecidableEq W']
    (e : W ↪ W') (L : List (WLoc W)) (F : Finset ℕ) {P : Matrix (W' → F2) (W' → F2) ℂ}
    (hP : P ∈ listProds (L.map (WLoc.map e)) F) : ∃ P₀ ∈ listProds L F, P = liftI e P₀ := by
  sorry

end MFGad

end HilbertMB
