/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.KitBase

/-!
# The layout of the circuit compiled from a kit

The locations of the circuit compiled from a kit of gadgets, in the order of `Kit.locE`, are
laid out as `HilbertMB.SegLevel` asks: the gadget of each location and the EC gadgets of the
links it produces are consecutive, in the time order of the circuit, and act on the blocks of
their location.

## Main statements

* `Kit.seg_mono`, `Kit.blk_sub`, `Kit.fb_ec`, `Kit.fb_gad`, `Kit.ec_last`, `Kit.ec_sep`.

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

-- SKEL unit=g14.tk_layout size=S route=segOf of a location is the first component of its
--   ckey (cases on locE x; the producer of a link is its first component); ckey_locE_lt
/-- The segments of the compiled circuit are in time order. -/
theorem seg_mono (x y : Fin (K.nc C + 2)) (h : x ≤ y) :
    segOf (K.ce C) C.layout x ≤ segOf (K.ce C) C.layout y := by
  sorry

-- SKEL unit=g14.tk_layout size=S route=blk x = univ.map (cpos (locE x)); cases on locE x
/-- A location of the compiled circuit acts on systems of its blocks. -/
theorem blk_sub (x : Fin (K.nc C + 2)) :
    ∀ p ∈ (K.compile C).blk x, p.1 ∈ K.cfb C (K.locE C x) := by
  sorry

-- SKEL unit=g14.tk_layout size=S route=IsEC gives locE x = inr (k, a) by csite_injective
/-- An EC location acts on the block of its link. -/
theorem fb_ec (x : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (h : IsEC (K.ce C) x k) :
    K.cfb C (K.locE C x) = {C.layout.lblk k} := by
  sorry

-- SKEL unit=g14.tk_layout size=S route=IsGad gives locE x = inl ⟨j, i⟩; blk j = univ.map (pos j)
/-- A gadget location acts on blocks of its location. -/
theorem fb_gad (x : Fin (K.nc C + 2)) (j : Fin (n + 2)) (h : IsGad (K.ce C) x j) :
    K.cfb C (K.locE C x) ⊆ C.layout.blk j := by
  sorry

-- SKEL unit=g14.tk_layout size=M route=y is in the segment of the producer of k and after an
--   EC location of k, so by ckey it is an EC location of another link with the same producer,
--   on another block (Layout.lblk_inj)
/-- After the first location of the EC gadget of a link, the rest of the segment outside this
EC gadget acts on other blocks. -/
theorem ec_last (x y : Fin (K.nc C + 2)) (k : Layout.ULink C.blk) (hx : IsEC (K.ce C) x k)
    (hxy : x < y) (hy : segOf (K.ce C) C.layout y = C.layout.W.prod k)
    (hyk : ¬ IsEC (K.ce C) y k) : C.layout.lblk k ∉ K.cfb C (K.locE C y) := by
  sorry

-- SKEL unit=g14.tk_layout size=S route=the second components of the three ckeys: bidx of the
--   block of k' lies between two equal numbers, and bidx is injective on the blocks of a
--   location
/-- The EC gadgets of two links leaving one location do not interleave. -/
theorem ec_sep (x y z : Fin (K.nc C + 2)) (k k' : Layout.ULink C.blk) (hx : IsEC (K.ce C) x k)
    (hy : IsEC (K.ce C) y k') (hz : IsEC (K.ce C) z k)
    (hp : C.layout.W.prod k = C.layout.W.prod k') (hxy : x < y) (hyz : y < z) : k = k' := by
  sorry

end Kit

end HilbertMB
