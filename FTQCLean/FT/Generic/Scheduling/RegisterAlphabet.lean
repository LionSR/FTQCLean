/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Base

/-!
# The alphabet of registers (Section 3.4, Definition 10.1)

A block of a code with several logical qubits encodes a register. The locations of a circuit on such
blocks are the locations of the given alphabet on the systems of the registers: a gate on one
system of a register, a gate on two systems of one register, a gate between systems of two
registers. This file defines this alphabet, `Kit.Alphabet.reg`. A shape consists of a shape `σ` of
the given alphabet, a number `a` of registers and an embedding of the systems of `σ` into the
systems of the registers that meets every register. The registers of a location are its blocks, so a
fault of the location may be any operator on all their systems.

## Main definitions

* `Kit.Alphabet.RegSh`: the shapes; `Kit.Alphabet.reg`: the alphabet.

## Main statements

* `Kit.Alphabet.reg_ar_pos`, `reg_ar_le`: the number of registers of a location is positive and at
  most the number of systems of the shape.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 3.4, 12.4, 13.4, Definition 10.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip

namespace Kit

/-- A projective instrument with relabelled configurations is a projective instrument. -/
theorem isProj_submatrix {X Y I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    [Fintype I] (e : Y ≃ X) {G : I → Matrix X X ℂ} (hG : (KFam.mk I G).IsProj) :
    (KFam.mk I fun o => (G o).submatrix e e).IsProj := by
  have h1 : ∀ o, ((G o).submatrix e e)ᴴ * (G o).submatrix e e =
      ((G o)ᴴ * G o).submatrix e e := fun o => by
    rw [conjTranspose_submatrix, submatrix_mul_equiv]
  refine ⟨?_, fun o h0 => hG.ne o ?_, fun o o' h => ?_⟩
  · change ∑ o, ((G o).submatrix e e)ᴴ * (G o).submatrix e e = 1
    have h2 : ∑ o, ((G o)ᴴ * G o).submatrix e e = (∑ o, (G o)ᴴ * G o).submatrix e e := by
      ext x y
      simp only [Matrix.sum_apply, submatrix_apply]
    rw [sum_congr rfl fun o _ => h1 o, h2, show ∑ o, (G o)ᴴ * G o = 1 from hG.tp,
      submatrix_one_equiv]
  · ext x y
    have := congrFun (congrFun h0 (e.symm x)) (e.symm y)
    simpa using this
  · change ((G o).submatrix e e)ᴴ * (G o).submatrix e e *
      (((G o').submatrix e e)ᴴ * (G o').submatrix e e) = 0
    rw [h1, h1, submatrix_mul_equiv, show (G o)ᴴ * G o * ((G o')ᴴ * G o') = 0 from hG.orth o o' h]
    rfl

namespace Alphabet

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] (A : Alphabet Lb) (lam : Type) [Fintype lam]
  [DecidableEq lam]

/-- **The shapes of the locations on registers** with the systems `lam`: a shape of `A`, a number of
registers, and the systems of the registers on which the shape acts; it acts on every register. -/
def RegSh : Type :=
  Σ σ : A.Sh, Σ a : ℕ, {e : Fin (A.ar σ) ↪ Fin a × lam // ∀ b, ∃ i, (e i).1 = b}

variable [Nonempty Lb]

/-- **The alphabet of registers** (Gottesman, Definition 10.1): the locations of `A` on the systems
of registers with the systems `lam`. The outcomes, the parameters and the visible outcomes are those
of `A`; of a basis state of a register the final readout shows the readable part of every system. -/
noncomputable def reg : Alphabet (lam → Lb) where
  Sh := A.RegSh lam
  ar σ := σ.2.1
  O σ := A.O σ.1
  P σ := A.P σ.1
  gate σ p o := (lift σ.2.2.val (A.gate σ.1 p o)).submatrix
    (Equiv.curry (Fin σ.2.1) lam Lb).symm (Equiv.curry (Fin σ.2.1) lam Lb).symm
  gate_proj σ p := isProj_submatrix _ (isProj_lift σ.2.2.val (A.gate_proj σ.1 p))
  gate_inj σ p p' h := A.gate_inj σ.1 (funext fun o => lift_injective σ.2.2.val (by
    have h1 := congrFun h o
    ext x y
    have h2 := congrFun (congrFun h1 (Equiv.curry _ _ _ x)) (Equiv.curry _ _ _ y)
    exact h2))
  Ov σ := A.Ov σ.1
  vis σ := A.vis σ.1
  rep σ := A.rep σ.1
  vis_rep σ := A.vis_rep σ.1
  Rd := lam → A.Rd
  rdL l j := A.rdL (l j)

variable {A lam}

/-- A location on registers acts on at least one register. -/
theorem reg_ar_pos (h : ∀ σ, 0 < A.ar σ) (σ : (A.reg lam).Sh) : 0 < (A.reg lam).ar σ :=
  (Nat.zero_le _).trans_lt (σ.2.2.val ⟨0, h σ.1⟩).1.isLt

/-- A location acts on at most as many registers as systems. -/
theorem reg_ar_le {m : ℕ} (h : ∀ σ, A.ar σ ≤ m) (σ : (A.reg lam).Sh) :
    (A.reg lam).ar σ ≤ m := by
  have h1 := Fintype.card_le_of_surjective (fun i => (σ.2.2.val i).1) σ.2.2.property
  rw [Fintype.card_fin, Fintype.card_fin] at h1
  exact h1.trans (h σ.1)

end Alphabet

end Kit

end HilbertMB
