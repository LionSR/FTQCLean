/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadControlled

/-!
# The transversal phase gate and its bitwise control are correct (Section 15.3.1)

Gottesman, Section 15.3.1 (pp. 288–289): a Clifford gate conditioned on a classical result is
performed transversally, the copy `i` of the repetition code of the result controlling the
gate on the qubit `i`. For the 7-qubit code the transversal phase gate is the inverse of the
logical one (Section 13.1), so the gadget of the power `S^j` of the phase gate, controlled by
at most one bit, is the power `S^{-j}` on every qubit of the block, the qubit `i` controlled
by the copy `i` of the bit.

## The argument

Every column of the gadget applies to the qubit `i` of the target the gate read from the copy `i`
of the control (`MFGad.ctl_col_op`), and the power `S^{-j}` on the seven qubits is the logical
`S^j` of the 7-qubit code (`MemTower.hU_phaseM`). So the gadget is a gate of the 7-qubit code
controlled bitwise by a block of bits, which is correct with at most one fault
(`MFGad.gadOK_of_ctl`).

## Main statements

* `MFGad.gadL_cphase`, `MFGad.mfGad_gad_cphase`: the locations of the gadget.
* `MFGad.gadOK_cphase_ctl`: the gadget of a power of the phase gate, controlled by at most one
  bit, is correct with at most one fault.
* `MFGad.gadOK_phase`: the transversal phase gate is correct with at most one fault.
* `MFGad.gadOK_cphaseBit`: so is the phase gate controlled bitwise by a block of bits.
* `MFGad.gadOK_cphase`: both cases.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Section 13.1, Definitions 10.10, 10.11, 10.17,
10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [Fintype W] [DecidableEq W]

omit [Fintype W] [DecidableEq W] in
/-- **The gadget of a power of the phase gate** (Gottesman, Sections 13.1, 15.3.1): the inverse
power on the qubit `i` of the block, controlled by the copy `i` of the bit, for every `i`. -/
theorem gadL_cphase (c : Option W) (q : W) (j : ZMod 4) :
    gadL (WLoc.cphase c q j) =
      (List.finRange 7).map fun i => WLoc.cphase (c.map (col i)) (q, dW i) (-j) :=
  rfl

omit [Fintype W] [DecidableEq W] in
/-- The location `l` of the gadget of a power of the phase gate, for `l < 7`: the inverse
power on the qubit `l` of the block, controlled by the copy `l` of the bit. -/
theorem mfGad_gad_cphase (c : Option W) (q : W) (j : ZMod 4) (l : Fin 7) :
    (mfGad W).gad (WLoc.cphase c q j) l = WLoc.cphase (c.map (col l)) (q, dW l) (-j) := by
  change (gadL (WLoc.cphase c q j)).getD l (WLoc.idle ∅) = _
  rw [gadL_cphase, List.getD_eq_getElem _ _ (by simp)]
  simp

/-! ### The columns of the controlled phase gate -/

section Phase

/-- **The power of the phase gate read from the controls `S`**: `j` if every control has the
value `1`, `0` otherwise. -/
def phExp (S : Finset W) (j : ZMod 4) (s : Lab S) : ZMod 4 :=
  if ∀ w ∈ S, s.val w = 1 then j else 0

omit [Fintype W] [DecidableEq W] in
/-- The power of the phase gate of the wires is the power of the phase gate of the memory. -/
theorem phaseM_eq_memEC (j : ZMod 4) : phaseM j = MemEC.phaseM j := by
  ext x y
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> simp [phaseM, MemEC.phaseM, diagonal_apply]

omit [Fintype W] [DecidableEq W] in
/-- The locations of the gadget of a power of the phase gate after its seven columns act on no
wire. -/
theorem mfGad_gad_cphase_pad (c : Option W) (q : W) (j : ZMod 4) {l : ℕ}
    (hl : 7 ≤ l) : (mfGad W).gad (WLoc.cphase c q j) l = WLoc.idle ∅ := by
  change (gadL (WLoc.cphase c q j)).getD l (WLoc.idle ∅) = _
  rw [gadL_cphase]
  exact List.getD_eq_default _ _ (by simpa using hl)

/-- **The power of the phase gate controlled by at most one bit is correct with at most one
fault** (Gottesman, Sections 13.1 and 15.3.1): the copy `i` of the control, if any, controls the
power `S^{-j}` on the qubit `i` of the block of the target, and these powers implement the
logical `S^j`. -/
theorem gadOK_cphase_ctl {bit : W → Bool} (c : Option W) (q : W) (j : ZMod 4)
    (h : (WLoc.cphase c q j).Ok bit) : GadOK bit (WLoc.cphase c q j) := by
  have hT : ∀ i : Fin 7, (c.map (col i)).toFinset = c.toFinset.map (col i) := fun i =>
    toFinset_optionMap (col i) c
  intro Eb _ _
  refine gadOK_of_ctl h.1 h.2 (P := fun l => phaseM (-phExp c.toFinset j l))
    (fun _ => conjTranspose_phaseM_mul_self _)
    (PL := fun l => MemTower.phaseL (phExp c.toFinset j l)) (fun l => ?_)
    (P₀ := fun l => phaseM (phExp c.toFinset j l)) (fun l => ?_) (fun _ => 0)
    (fun l => by simp [phaseM]) rfl rfl (g := fun i => (WLoc.cphase c q (-j)).map (col i))
    (fun i => mfGad_gad_cphase c q j i) (fun i => WLoc.supp_map _ _)
    (fun l hl => mfGad_gad_cphase_pad c q j hl) _
    fun i a => ctl_col_op (hT i) (fun σ => ?_) a
  · simp only [phaseM_eq_memEC]
    exact MemTower.hU_phaseM _
  · rw [MemTower.phaseL_submatrix_eF, phaseM_eq_memEC]
  · have hv : ∀ w ∈ c.toFinset, (labOf (c.map (col i)).toFinset σ).val (col i w) =
        (labOf c.toFinset (σ ∘ col i)).val w := fun w hw =>
      (ite_eq_left (by rw [hT i]; exact mem_map_of_mem _ hw)).trans (ite_eq_left hw).symm
    have hp : (∀ x ∈ (c.map (col i)).toFinset, (labOf (c.map (col i)).toFinset σ).val x = 1) ↔
        ∀ w ∈ c.toFinset, (labOf c.toFinset (σ ∘ col i)).val w = 1 := by
      refine ⟨fun h w hw => ?_, fun h x hx => ?_⟩
      · exact (hv w hw).symm.trans (h _ (by rw [hT i]; exact mem_map_of_mem _ hw))
      · obtain ⟨w, hw, rfl⟩ := mem_map.1 (hT i ▸ hx)
        exact (hv w hw).trans (h w hw)
    rw [phExp]
    split_ifs with h1 h2 h2
    · rfl
    · exact absurd (hp.1 h1) h2
    · exact absurd (hp.2 h2) h1
    · rw [neg_zero]

end Phase

/-- **The transversal phase gate is correct with at most one fault** (Gottesman, Section 13.1):
the power `S^{-j}` on the seven qubits of the block is the logical power `S^j`. -/
theorem gadOK_phase {bit : W → Bool} (q : W) (j : ZMod 4)
    (h : (WLoc.cphase none q j).Ok bit) : GadOK bit (WLoc.cphase none q j) :=
  gadOK_cphase_ctl none q j h

/-- **The phase gate controlled bitwise by a block of bits is correct with at most one fault**
(Gottesman, Section 15.3.1, pp. 288–289): the copy `i` of the bit controls the power `S^{-j}`
on the qubit `i`; a wrong copy leaves an error on one qubit. -/
theorem gadOK_cphaseBit {bit : W → Bool} (c q : W) (j : ZMod 4)
    (h : (WLoc.cphase (some c) q j).Ok bit) : GadOK bit (WLoc.cphase (some c) q j) :=
  gadOK_cphase_ctl (some c) q j h

/-- **The gadget of a power of the phase gate, controlled by at most one bit, is correct with
at most one fault.** -/
theorem gadOK_cphase {bit : W → Bool} (c : Option W) (q : W) (j : ZMod 4)
    (h : (WLoc.cphase c q j).Ok bit) : GadOK bit (WLoc.cphase c q j) := by
  cases c with
  | none => exact gadOK_phase q j h
  | some c => exact gadOK_cphaseBit c q j h

end MFGad

end HilbertMB
