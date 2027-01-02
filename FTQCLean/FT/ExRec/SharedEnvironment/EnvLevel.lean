/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.EnvMemory
/-!
# A level with environment blocks

Every level compiled from gadgets (`HilbertMB.SegLevel`) extends to a level with environment
blocks `X` (`FTQCLean.FT.ExRec.SharedEnvironment.Base`): the simulated circuit gets the idle blocks
`X`, reached by its locations of a set `T`; the compiled circuit gets their physical systems
`X × W`, reached by the locations of the gadgets of the locations of `T`. The EC gadgets reach
no environment block, and no EC gadget stands on an environment block.

## Main definitions and statements

* `SegLevel.addEnv`: the level with environment blocks.
* `SegLevel.envSys_addEnv`: its physical systems of the environment blocks are `X × W`.
* `SegLevel.isEnvLayout_addEnv`: the blocks of `X` are environment blocks of the level.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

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
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)
  (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb) → ℂ) (hφ : star φ ⬝ᵥ φ = 1)
  (T : Finset (Fin (n + 2)))

/-- **The level with environment blocks `X`** (Gottesman, Definitions 10.5, 10.6 with the
environment of Definition 14.1 as environment blocks): the circuit `C` with the idle blocks
`X` in the state `φ`, reached by the locations of `T`, is simulated by the compiled circuit
with the physical systems `X × W` of the environment blocks in the encoded state, reached by
the locations of the gadgets of the locations of `T`. The gadgets, the EC gadgets, the memory,
the frames and the code are those of the level; the environment blocks are in the default frame
and their input passes no projection. -/
noncomputable def addEnv :
    SegLevel (C.addEnv X φ hφ) (Λ.addEnv X T) (H.envC' X φ hφ)
      (envBlk (X × W) blk' (gadT H.e T)) W Le Lg Rb Fr where
  eb := H.envEb X
  e := H.envE X T
  seg_mono := H.envE_seg_mono
  fb := H.envFb X T
  blk_sub := H.envFb_blk_sub
  fb_ec := H.envFb_ec
  fb_gad := H.envFb_gad
  ec_last := H.envFb_ec_last
  ec_sep := H.envE_ec_sep
  mdec := H.mdec
  mdec_surj := H.mdec_surj
  mdec_m0 := H.mdec_m0
  dlab := H.envDlab X φ hφ T
  mem_comm := H.env_mem_comm
  ec_mdec := H.env_ec_mdec
  fr := H.envFr X
  fr_m0 := H.envFr_m0
  fr_local := H.envFr_local
  fr_upd := H.envFr_upd
  frU := H.frU
  frU_mem := H.frU_mem
  frU_default := H.frU_default
  frIn := H.envFrIn X
  frRaw := H.frRaw
  frRaw_default := H.frRaw_default
  dlabF := H.envDlabF X φ hφ T
  dlabF_local j f₁ f₂ o := H.envDlabF_local j f₁ f₂ o
  dlab_eq := H.envDlabF_default
  gad_upd := H.env_gad_upd
  rect_gate := H.env_rect_gate
  code := H.code
  syn0 := H.envSyn0 X
  syn0_psd := H.envSyn0_psd
  syn0_trace := H.envSyn0_trace
  syn0_filt := H.envSyn0_filt
  input_eq := H.env_input_eq
  inP := H.envInP X
  inP_herm b := by
    rcases b with b | x
    · exact H.inP_herm b
    · exact Matrix.isHermitian_one
  inP_idem b := by
    rcases b with b | x
    · exact H.inP_idem b
    · exact Matrix.mul_one 1
  inP_in := H.envInP_in
  rd d σ := H.rd d (σ ∘ Sum.inl)
  read_eq m σ := H.read_eq m (σ ∘ Sum.inl)
  read_dec := H.env_read_dec
  read_frame := H.env_read_frame
  gateLocal := gateLocal_addEnv_envBlk H.gateLocal T
  fed := Λ.addEnv_fedOrFresh H.fed

/-- **The physical systems of the environment blocks** of the level with environment blocks
are the systems `X × W`. -/
theorem envSys_addEnv :
    (H.addEnv X φ hφ T).envSys (univ.map Function.Embedding.inr) =
      univ.map Function.Embedding.inr := by
  ext (p | p)
  · simp [envSys, addEnv]
  · simp [envSys, addEnv]

/-- **The blocks of `X` are environment blocks of the level with environment blocks**: no EC
gadget stands on them and the instruments of the simulated circuit do not act on them. -/
theorem isEnvLayout_addEnv :
    (H.addEnv X φ hφ T).IsEnvLayout (univ.map Function.Embedding.inr) where
  no_ec := by
    rintro x (k | p) h
    · simp
    · exact absurd h H.not_isEC_envE_inr
  gate_off := gateLocal_addEnv_sdiff H.gateLocal T
  fr_off := by
    rintro m (b | x) hb
    · simp at hb
    · rfl

end SegLevel

end HilbertMB
