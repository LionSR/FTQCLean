/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Layout
import FTQCLean.FT.Generic.Kit.Memory
import FTQCLean.FT.Generic.Kit.Code
/-!
# The circuit compiled from a kit is a level compiled from gadgets

For a kit `K` of gadgets over a gate alphabet and a circuit `C` over the alphabet, the compiled
circuit `K.compile C` with its locations laid out as the gadgets of the locations of `C` and
the EC gadgets of its links is a `HilbertMB.SegLevel`.

## Main definitions

* `Kit.level`: **the compiled circuit as a level compiled from gadgets**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.2, 14.3, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb' Lb : Type} [Fintype Lb'] [DecidableEq Lb'] [Fintype Lb] [DecidableEq Lb]
  {A' : Alphabet Lb'} {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A' A W Sc Rb)
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] (C : ACircuit A' n B M Out)

/-- **The circuit compiled from a kit is a level compiled from gadgets** (Gottesman,
Definitions 10.5, 10.6): the layout, memory, input and readout data of `HilbertMB.SegLevel` for
`K.compile C`, the locations of the gadget of `j` and of the EC gadget of each link being those
of the kit. -/
noncomputable def level [DecidableEq Out] :
    SegLevel C.cm C.layout (K.compile C).cm (K.compile C).blk W (Fin (K.ne + 2)) (Fin K.glen)
      Rb where
  eb := Equiv.refl _
  e := K.ce C
  seg_mono := K.seg_mono C
  fb x := K.cfb C (K.locE C x)
  blk_sub := K.blk_sub C
  fb_ec := K.fb_ec C
  fb_gad := K.fb_gad C
  ec_last := K.ec_last C
  ec_sep x y z k k' hx hy hz hp hxy hyz := K.ec_sep C x y z k k' hx hy hz hp hxy hyz
  mdec := Prod.fst
  mdec_surj d := ⟨(d, fun _ => K.s0), rfl⟩
  mdec_m0 := rfl
  dlab := K.dlab C
  mem_comm := K.mem_comm C
  ec_mdec := K.ec_mdec C
  gad_upd := K.gad_upd C
  rect_gate Bd j m₁ m₂ h o := K.rect_gate C Bd j m₁ m₂ h o
  code := K.code
  syn0 := K.code.synZeroG B
  syn0_psd := posSemidef_vecMulVec_self_star _
  syn0_trace := K.code.synZeroG_trace
  syn0_filt b _ := K.syn0_filt b
  input_eq := K.input_eq C
  rd d σ := C.read d fun b => K.rdW fun w => A.rdL (σ (b, w))
  read_eq _ _ := rfl
  read_dec d o := K.read_dec C d o
  gateLocal := Kit.gateLocal C
  fed := Layout.ofUses_fedOrFresh _

end Kit

end HilbertMB
