/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146EnvLayout

/-!
# A level with environment blocks: memory, input and readout

For a level compiled from gadgets and environment blocks `X` in the state `φ`
(`FTQCSkel.FT.ExRec.Shared146EnvLayout`), the compiled circuit with the physical systems of the
environment blocks is `C'.addEnv (X × W)` on the encoded state of the environment blocks. Its
memory is that of `C'`, so the memory fields of `SegLevel` are those of the level; its input
and readout are decoded block by block, the environment blocks with trivial syndromes.

## Main definitions

* `SegLevel.envC'`: the compiled circuit with the systems of the environment blocks.
* `CMCircuit.opathOfEnv`: the outcomes along a list of locations, read in the circuit without
  environment blocks.
* `SegLevel.envDlab`: the decoded outcome of a gadget.
* `SegLevel.envSyn0`: the syndromes of the encoded input, trivial on the environment blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) {X : Type} [Fintype X] [DecidableEq X]
  {φ : (X → Lb) → ℂ} {hφ : star φ ⬝ᵥ φ = 1}

/-- The outcomes along a list of locations of the circuit with environment blocks, as outcomes
of the circuit. -/
def opathOfEnv : ∀ l : List (Fin (n + 2)), (C.addEnv X φ hφ).OPath l → C.OPath l
  | [], _ => ()
  | _ :: l, o => (o.1, opathOfEnv l o.2)

/-- The outcomes along a list of locations, read along an equal list. -/
def opathCast {l l' : List (Fin (n + 2))} (h : l = l') (o : C.OPath l) : C.OPath l' :=
  h ▸ o

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace SegLevel

variable {Out : Type} [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)
  (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb) → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
  (T : Finset (Fin (n + 2)))

/-- **The compiled circuit with the physical systems of the environment blocks**, in the
encoded state of the environment blocks. -/
noncomputable def envC' : CMCircuit n' (B' ⊕ X × W → Lb') M' Out :=
  C'.addEnv (X × W) (encEnv H.code X φ) (encEnv_norm H.code hφ)

/-- The decoded outcome of the gadget of `j` in the level with environment blocks. -/
noncomputable def envDlab (j : Fin (n + 2))
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j)) : C.O j :=
  H.dlab j (C'.opathCast (H.gadList_envE j) (C'.opathOfEnv _ o))

/-- **The syndromes of the encoded input of the level with environment blocks**: those of the
level, and the trivial syndrome on every environment block. -/
noncomputable def envSyn0 : Matrix (B ⊕ X → Rb) (B ⊕ X → Rb) ℂ :=
  (H.syn0 ⊗ₖ H.code.synZeroG X).submatrix (Equiv.sumArrowEquivProdArrow B X Rb)
    (Equiv.sumArrowEquivProdArrow B X Rb)

variable {X φ hφ T}

/-! ### Memory -/

-- SKEL unit=g14.s6_mem size=S route=k = inl k₀, H.mem_comm; gates are lifts, upd is C'.upd
/-- The EC locations of a link are independent through the memory of the later locations
before the consumer of the link. -/
theorem env_mem_comm (x y : Fin (n' + 2)) (k : Lk ⊕ EnvLink T X)
    (hx : IsEC (H.envE X T) x k) (hxy : x < y)
    (hy : segOf (H.envE X T) (Λ.addEnv X T) y < (Λ.addEnv X T).W.cons k)
    (hyk : ¬ IsEC (H.envE X T) y k) : (H.envC' X φ hφ).MemIndep x y := by
  sorry

-- SKEL unit=g14.s6_mem size=S route=k = inl k₀, H.ec_mdec
/-- The EC locations do not change the decoded memory. -/
theorem env_ec_mdec (x : Fin (n' + 2)) (k : Lk ⊕ EnvLink T X) (hx : IsEC (H.envE X T) x k)
    (m : M') (o : (H.envC' X φ hφ).O x) : H.mdec ((H.envC' X φ hφ).upd x m o) = H.mdec m := by
  sorry

-- SKEL unit=g14.s6_mem size=M route=runMem of addEnv is runMem of C' on opathOfEnv; H.gad_upd
/-- The gadget of `j` updates the decoded memory as `j` with its decoded outcome. -/
theorem env_gad_upd (j : Fin (n + 2)) (m : M')
    (o : (H.envC' X φ hφ).OPath (gadList (H.envE X T) j)) :
    H.mdec ((H.envC' X φ hφ).runMem (gadList (H.envE X T) j) m o) =
      (C.addEnv X φ hφ).upd j (H.mdec m) (H.envDlab X φ hφ T j o) := by
  sorry

-- SKEL unit=g14.s6_mem size=M route=addEnv_gate_eq_iff, H.rect_gate, rectList_envE
/-- The instruments selected along a rectangle depend on the initial memory only through the
instrument it selects at its location. -/
theorem env_rect_gate (Bd : Finset (Fin (n + 2))) (j : Fin (n + 2)) (m₁ m₂ : M')
    (h : (C.addEnv X φ hφ).gate j (H.mdec m₁) = (C.addEnv X φ hφ).gate j (H.mdec m₂))
    (o : (H.envC' X φ hφ).OPath (rectList (H.envE X T) (Λ.addEnv X T) Bd j)) :
    (H.envC' X φ hφ).SameGates (rectList (H.envE X T) (Λ.addEnv X T) Bd j) m₁ m₂ o := by
  sorry

/-! ### Input and readout -/

-- SKEL unit=g14.s6_mem size=S route=PosSemidef of a Kronecker product, submatrix by an equivalence
theorem envSyn0_psd : (H.envSyn0 X).PosSemidef := by
  sorry

-- SKEL unit=g14.s6_mem size=S route=trace_kronecker, H.syn0_trace, synZeroG_trace
theorem envSyn0_trace : (H.envSyn0 X).trace = 1 := by
  sorry

-- SKEL unit=g14.s6_mem size=M route=place1 at inl b is place1 ⊗ 1, at inr x is 1 ⊗ place1
/-- The syndromes of the encoded input pass the `0`-filter of every block. -/
theorem envSyn0_filt (b : B ⊕ X) :
    BlockCode.place1 b (H.code.filt 0) * H.envSyn0 X = H.envSyn0 X := by
  sorry

-- SKEL unit=g14.s6_mem size=L route=gd for envEb is gd ⊗ gd of X × W; H.input_eq; encEnv
/-- The input of the compiled circuit with environment blocks is the encoded input. -/
theorem env_input_eq :
    (H.envC' X φ hφ).inState =
      (gd H.code (H.envEb X))ᴴ * ((C.addEnv X φ hφ).inState ⊗ₖ H.envSyn0 X) *
        gd H.code (H.envEb X) := by
  sorry

-- SKEL unit=g14.s6_mem size=L route=gd for envEb is gd ⊗ gd of X × W; H.read_dec; D_isometry
/-- The readout of the compiled circuit with environment blocks is that of the circuit with
environment blocks on the decoded register. -/
theorem env_read_dec (d : M) (o : Out) :
    Matrix.diagonal (fun σ : B' ⊕ X × W → Lb' =>
        if H.rd d (σ ∘ Sum.inl) = o then (1 : ℂ) else 0) =
      (gd H.code (H.envEb X))ᴴ *
        (Matrix.diagonal (fun σ : B ⊕ X → Lb =>
            if (C.addEnv X φ hφ).read d σ = o then (1 : ℂ) else 0) ⊗ₖ
          (1 : Matrix (B ⊕ X → Rb) (B ⊕ X → Rb) ℂ)) * gd H.code (H.envEb X) := by
  sorry

end SegLevel

end HilbertMB
