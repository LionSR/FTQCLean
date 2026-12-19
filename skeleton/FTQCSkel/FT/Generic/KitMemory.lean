/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitBase

/-!
# The classical memory of the circuit compiled from a kit

The memory of the compiled circuit is the memory of the circuit together with a scratch memory
per block. Its first component follows the circuit: the EC gadgets keep it, the gadget of a
location updates it by the decoded outcome of the gadget, and the instruments of a gadget
depend on it only through the instrument of the location.

## Main definitions and statements

* `Kit.dlab`: the decoded outcome of the gadget of a location.
* `Kit.mem_comm`, `Kit.ec_mdec`, `Kit.gad_upd`, `Kit.rect_gate`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

-- SKEL unit=g14.tk_memory size=M route=y is a gadget location of a location strictly between
--   the producer and the consumer of k (Layout.lblk_between) or an EC location of another
--   link live with k (other block); x reads and writes the scratch of the block of k only,
--   y neither (Function.extend_apply' off the blocks of its location, Function.update_of_ne)
/-- The EC locations of a link are independent through the memory of the later locations before
the consumer of the link. -/
theorem mem_comm (x y : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (hx : IsEC (K.ce C) x k)
    (hxy : x < y) (hy : segOf (K.ce C) C.layout y < C.layout.W.cons k)
    (hyk : ¬ IsEC (K.ce C) y k) : (K.compile C).cm.MemIndep x y := by
  sorry

-- SKEL unit=g14.tk_memory size=S route=cupd of an EC location keeps the first component
/-- The EC locations do not change the memory of `C`. -/
theorem ec_mdec (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (h : IsEC (K.ce C) x k)
    (m : M × (B → Sc)) (o : (K.compile C).cm.O x) : ((K.compile C).cm.upd x m o).1 = m.1 := by
  sorry

/-- **The decoded outcome of the gadget of `j`**: an outcome whose visible part is read by
`fin` off the scratch of the blocks of `j` after the gadget, run from the initial memory with
the given outcomes. -/
noncomputable def dlab (j : Fin (n + 2))
    (o : (K.compile C).cm.OPath (gadList (K.ce C) j)) : C.cm.O j :=
  A.rep (C.prog.sh j) (K.fin (C.prog.sh j) fun c =>
    ((K.compile C).cm.runMem (gadList (K.ce C) j) (C.m0, fun _ => K.s0) o).2 (C.prog.pos j c))

-- SKEL unit=g14.tk_memory size=L route=gadList j is the list of the locations
--   locE.symm (inl ⟨j, i⟩), i increasing (ckey_locE_lt); along it the first component of the
--   memory is constant up to the last location and the scratch of the blocks of j is
--   (K.gadAt σ p).runTo of the visible outcomes (Function.Injective.extend_apply), p the
--   parameter of j at the first component; conclude by fin_indep and vis_rep
/-- The gadget of `j` updates the memory of `C` as `j` with its decoded outcome. -/
theorem gad_upd (j : Fin (n + 2)) (m : M × (B → Sc))
    (o : (K.compile C).cm.OPath (gadList (K.ce C) j)) :
    ((K.compile C).cm.runMem (gadList (K.ce C) j) m o).1 = C.cm.upd j m.1 (K.dlab C j o) := by
  sorry

-- SKEL unit=g14.tk_memory size=L route=equal instruments at j give equal parameters
--   (lift_injective, gate_inj); SameGates along an append; along the EC gadget of a link the
--   parameters read the scratch of its block, equal by ec_self whatever the two scratches;
--   along the gadget of j by gad_self; the EC gadgets of different links of the list are on
--   different blocks and do not read the first component
/-- The instruments selected along a rectangle depend on the initial memory only through the
instrument it selects at `j`. -/
theorem rect_gate (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m₁ m₂ : M × (B → Sc))
    (h : C.cm.gate j m₁.1 = C.cm.gate j m₂.1)
    (o : (K.compile C).cm.OPath (rectList (K.ce C) C.layout Bd j)) :
    (K.compile C).cm.SameGates (rectList (K.ce C) C.layout Bd j) m₁ m₂ o := by
  sorry

end Kit

end HilbertMB
