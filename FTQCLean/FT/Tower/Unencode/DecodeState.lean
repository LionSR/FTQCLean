/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Criteria

/-!
# The decoding gadget on encoded states

A decoding gadget for one block (`Gadgets.Unenc`) maps the encoded state of its block to its
output ancilla (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502;
Aliferis–Gottesman–Preskill, `quant-ph/0504218`, the decoding of a block to the physical level).
This file states that property as an identity of matrices, with no freedom left in the state or
its signs (`Gadgets.Unenc.IsLogicalDecoding`): for logical gadgets `H` and every Pauli frame `f`
of the block, the branch operator of every record `r` of the gadget maps the block encoded by
`H.enc f`, with fresh ancillas, to

* the logical qubit on the output ancilla (`Gadgets.Unenc.outEnc`), with the Pauli operator of
  the frame-aware rule `(trackX trX f r, trackZ trZ f r)` applied to it
  (`Gadgets.Unenc.decFrame`),
* every other qubit of the gadget discarded in a junk state that depends on `f` and `r` only.

The amplitude of the branch is part of the junk state. Correcting the output qubit by the frame
read from the record therefore leaves exactly the logical qubit.

When the encoders of `H` are the encoder of frame `0` with the Pauli frame applied, it suffices to
check the frame `0` (`Gadgets.Unenc.IsLogicalDecoding.of_zero`): there the branch operator must
factor through the decoded output with the junk state, and every branch that does not annihilate
the encoded input must have rules `0`. The Pauli frame is carried through the gadget by the
covariance of the branch operators (`Frag.locOp_mul_toMatrix`), and its part on the output
qubit is the propagated frame `outX f`, `outZ f` of the frame-aware rule.

## Main definitions

* `FTQCLean.Tower.Gadgets.Unenc.JunkQ`, `FTQCLean.Tower.Gadgets.Unenc.junkEmb`: the qubits of
  the decoding gadget other than its output ancilla.
* `FTQCLean.Tower.Gadgets.Unenc.outEnc`: the decoded output.
* `FTQCLean.Tower.Gadgets.Unenc.decFrame`: the frame of the output qubit read from a record.
* `FTQCLean.Tower.Gadgets.Unenc.IsLogicalDecoding`: the decoding gadget on encoded states.

## Main statements

* `FTQCLean.Tower.Gadgets.Unenc.ofSymp_mul_junkMat_outEnc`: a Pauli operator on the decoded
  output acts on the junk state and on the output qubit separately.
* `FTQCLean.Tower.Gadgets.Unenc.IsLogicalDecoding.of_zero`: the certificate from the frame `0`.
-/

open Finset Matrix FTQCLean.Semantics FTQCLean.Tower.Noiseless FTQCLean.Tower.Tableau

namespace FTQCLean.Tower

/-- **The entries of a matrix times a Pauli operator**: `(A P_v) y x = A y (x + v_x)
(-1)^{v_z ⬝ x}`. -/
theorem mul_ofSymp_apply {Q Y : Type} [Fintype Q] [DecidableEq Q] (v : Symp Q F2)
    (A : Matrix Y (Q → F2) ℂ) (y : Y) (x : Q → F2) :
    (A * Pauli.toMatrix (GenPauli.ofSymp v)) y x = A y (x + Symp.x v) * F2.sign ℂ (Symp.z v ⬝ᵥ x) :=
      by
  rw [Matrix.mul_apply, Finset.sum_eq_single (x + Symp.x v)]
  · rw [Pauli.toMatrix_apply]
    simp [F2.neg_one_pow_val_eq_sign]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, ite_eq_right fun h => hs (by simpa using h)]
    simp
  · simp

namespace Gadgets.Unenc

variable {G : Gadgets} (U : G.Unenc)

/-- The qubits of the decoding gadget other than its output ancilla. -/
abbrev JunkQ : Type := {q : G.B ⊕ U.UAnc // q ≠ .inr U.out}

/-- The embedding of the qubits other than the output ancilla. -/
def junkEmb : U.JunkQ ↪ G.B ⊕ U.UAnc := Function.Embedding.subtype _

/-- **The decoded output**: the logical qubit on the output ancilla, every other qubit of the
decoding gadget in `|0⟩`. -/
noncomputable def outEnc : Matrix (G.B ⊕ U.UAnc → F2) (Unit → F2) ℂ :=
  fun y w => if (∀ q, q ≠ .inr U.out → y q = 0) ∧ y (.inr U.out) = w () then 1 else 0

/-- **The frame of the output qubit** read from the record `r` of the decoding gadget, for the
tracked frame `f` of its input block: the frame-aware rules `trackX`, `trackZ`. -/
def decFrame (trX trZ : (U.frag.Loc → F2) → F2) (f : Symp G.B F2) (r : U.frag.Loc → F2) :
    Symp Unit F2 :=
  Symp.mk (fun _ => U.trackX trX f r) (fun _ => U.trackZ trZ f r)

/-- **A Pauli operator on the decoded output** with a junk state: its part on the qubits other
than the output ancilla acts on the junk state, its part on the output ancilla on the logical
qubit. -/
theorem ofSymp_mul_junkMat_outEnc (v : Symp (G.B ⊕ U.UAnc) F2) (χ : (U.JunkQ → F2) → ℂ) :
    Pauli.toMatrix (GenPauli.ofSymp v) * junkMat U.junkEmb χ U.outEnc =
      junkMat U.junkEmb (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap U.junkEmb v)) *ᵥ χ)
        (U.outEnc * Pauli.toMatrix
          (GenPauli.ofSymp (Symp.comap (fun _ : Unit => (.inr U.out : G.B ⊕ U.UAnc)) v))) := by
  classical
  ext y x
  rw [ofSymp_mul_apply]
  simp only [junkMat, ofSymp_mulVec_apply, mul_ofSymp_apply]
  set o : G.B ⊕ U.UAnc := .inr U.out
  set e : Symp Unit F2 := Symp.comap (fun _ : Unit => o) v
  have hmem : ∀ q : G.B ⊕ U.UAnc, q ∈ univ.map U.junkEmb ↔ q ≠ o := fun q => by
    simp only [mem_map, mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ => hj ▸ j.property, fun hq => ⟨⟨q, hq⟩, rfl⟩⟩
  have hzo : ∀ u : G.B ⊕ U.UAnc → F2, Finset.piecewise (univ.map U.junkEmb) 0 u o = u o := fun u
      => by
    simp [Finset.piecewise, hmem]
  have hzj : ∀ (u : G.B ⊕ U.UAnc → F2) q, q ≠ o → Finset.piecewise (univ.map U.junkEmb) 0 u q = 0 :=
    fun u q hq => by simp [Finset.piecewise, (hmem q).2 hq]
  have hdot : Symp.z v ⬝ᵥ (y + Symp.x v) =
      Symp.z (Symp.comap U.junkEmb v) ⬝ᵥ (y ∘ U.junkEmb + Symp.x (Symp.comap U.junkEmb v)) +
        Symp.z e ⬝ᵥ (fun _ => (y + Symp.x v) o) := by
    have hsplit : ∀ g : G.B ⊕ U.UAnc → F2,
        ∑ q, g q = ∑ j : U.JunkQ, g (U.junkEmb j) + g o := by
      intro g
      rw [Finset.sum_eq_sum_sdiff_singleton_add (mem_univ o),
        Finset.sum_subtype (univ \ {o}) (p := fun q => q ≠ o) (by simp)]
      rfl
    rw [dotProduct, hsplit]
    simp only [dotProduct, Fintype.sum_unique]
    rfl
  have hout : (U.outEnc (Finset.piecewise (univ.map U.junkEmb) 0 (y + Symp.x v)) x : ℂ) =
      U.outEnc (Finset.piecewise (univ.map U.junkEmb) 0 y) (x + Symp.x e) := by
    simp only [outEnc]
    refine if_congr ⟨fun ⟨_, h⟩ => ⟨fun q hq => hzj y q hq, ?_⟩,
      fun ⟨_, h⟩ => ⟨fun q hq => hzj _ q hq, ?_⟩⟩ rfl rfl
    · rw [hzo] at h ⊢
      rw [Pi.add_apply, ← h]
      change _ = _ + v (Sum.inl o) + v (Sum.inl o)
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
    · rw [hzo] at h ⊢
      rw [Pi.add_apply, h]
      change _ + v (Sum.inl o) + v (Sum.inl o) = _
      rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  have hsgn : U.outEnc (Finset.piecewise (univ.map U.junkEmb) 0 y) (x + Symp.x e) *
      F2.sign ℂ (Symp.z e ⬝ᵥ (fun _ => (y + Symp.x v) o)) =
      U.outEnc (Finset.piecewise (univ.map U.junkEmb) 0 y) (x + Symp.x e) * F2.sign ℂ (Symp.z e ⬝ᵥ
        x) := by
    by_cases h : U.outEnc (Finset.piecewise (univ.map U.junkEmb) 0 y) (x + Symp.x e) = 0
    · rw [h, zero_mul, zero_mul]
    · have h' : y o = (x + Symp.x e) () := by
        by_contra hc
        refine h ?_
        simp only [outEnc]
        exact ite_eq_right_iff.2 fun hh => absurd ((hzo y).symm.trans hh.2) hc
      congr 3
      funext u
      rw [Pi.add_apply, h', Pi.add_apply, add_assoc]
      change _ + (v (Sum.inl o) + v (Sum.inl o)) = _
      rw [CharTwo.add_self_eq_zero, add_zero]
  have hcomp : (y + Symp.x v) ∘ U.junkEmb =
      y ∘ U.junkEmb + Symp.x (Symp.comap U.junkEmb v) := rfl
  rw [hdot, F2.sign_add, hcomp, hout, ← hsgn]
  ring

/-- **The decoding gadget on encoded states** (Gottesman `1310.2984v3`, Section 6, lines 449–502;
AGP `quant-ph/0504218`, the decoding of a block to the physical level): for the logical gadgets
`H`, every frame `f` of the block and every record `r` of the gadget, the branch operator of `r`
maps the block encoded by `H.enc f`, with fresh ancillas, to the logical qubit on the output
ancilla with the Pauli operator of the frame `decFrame trX trZ f r` applied, and the other qubits
of the gadget discarded in a junk state. It is an identity of matrices: the state of the output
qubit and its signs are fixed. -/
structure IsLogicalDecoding (H : G.IsLogical) (trX trZ : (U.frag.Loc → F2) → F2) : Prop where
  /-- The branch operators factor through the decoded output with the frame of the record. -/
  exists_junk : ∀ f r, ∃ χ : (U.JunkQ → F2) → ℂ,
    U.frag.locOp r * U.inEnc (H.enc f) =
      junkMat U.junkEmb χ U.outEnc * Pauli.toMatrix (GenPauli.ofSymp (U.decFrame trX trZ f r))

variable {U}

/-- The part of the propagated input frame on the output qubit is the frame `outX f`, `outZ f`
of the frame-aware rule. -/
theorem comap_outFrame_extendInl (f : Symp G.B F2) :
    Symp.comap (fun _ : Unit => (.inr U.out : G.B ⊕ U.UAnc))
        (U.frag.outFrame (extendInl f) 0) =
      Symp.mk (fun _ => U.outX f) (fun _ => U.outZ f) := by
  funext i
  rcases i with _ | _ <;> rfl

/-- **The certificate from the frame `0`** (Gottesman `1310.2984v3`, Section 6,
lines 449–502). If the encoders of `H` are the encoder of frame `0` with the Pauli frame applied,
every branch operator maps the block encoded with frame `0` to the decoded output with a junk
state, and the rules vanish at every record whose branch does not annihilate that input, then the
decoding gadget has the certificate `IsLogicalDecoding`. -/
theorem IsLogicalDecoding.of_zero (H : G.IsLogical) {trX trZ : (U.frag.Loc → F2) → F2}
    (henc : ∀ f, H.enc f = Pauli.toMatrix (GenPauli.ofSymp f) * H.enc 0)
    (χ₀ : (U.frag.Loc → F2) → (U.JunkQ → F2) → ℂ)
    (h₀ : ∀ r, U.frag.locOp r * U.inEnc (H.enc 0) = junkMat U.junkEmb (χ₀ r) U.outEnc)
    (htr : ∀ r, U.frag.locOp r * U.inEnc (H.enc 0) ≠ 0 → trX r = 0 ∧ trZ r = 0) :
    U.IsLogicalDecoding H trX trZ where
  exists_junk f r := by
    set r' := r + U.frag.flipIn (extendInl f) 0
    obtain ⟨c, hc⟩ := U.frag.locOp_mul_toMatrix (extendInl f) r
    have hL : U.frag.locOp r * U.inEnc (H.enc f) =
        c • (Pauli.toMatrix (GenPauli.ofSymp (U.frag.outFrame (extendInl f) 0)) *
          junkMat U.junkEmb (χ₀ r') U.outEnc) := by
      rw [henc, inEnc_ofSymp_mul, ← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc,
        h₀]
    by_cases h0 : U.frag.locOp r' * U.inEnc (H.enc 0) = 0
    · refine ⟨0, ?_⟩
      rw [hL, ← h₀, h0, Matrix.mul_zero, smul_zero, junkMat_zero, Matrix.zero_mul]
    · obtain ⟨hX, hZ⟩ := htr r' h0
      refine ⟨c • (Pauli.toMatrix (GenPauli.ofSymp
        (Symp.comap U.junkEmb (U.frag.outFrame (extendInl f) 0))) *ᵥ χ₀ r'), ?_⟩
      have hfr : U.decFrame trX trZ f r =
          Symp.comap (fun _ : Unit => (.inr U.out : G.B ⊕ U.UAnc))
            (U.frag.outFrame (extendInl f) 0) := by
        rw [comap_outFrame_extendInl, decFrame, trackX, trackZ, hX, hZ, add_zero, add_zero]
      rw [hL, ofSymp_mul_junkMat_outEnc, smul_junkMat, junkMat_mul, hfr]

end Gadgets.Unenc

end FTQCLean.Tower
