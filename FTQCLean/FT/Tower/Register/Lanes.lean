/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Compile

/-!
# The lanes of register gadgets

A block of a code with the logical qubits `μ` carries one logical qubit on every lane `a ∈ μ`.
Register gadgets (`RGadgets μ`) act uniformly on all lanes: the fragments and the frame rules do
not depend on the lane, and only the readout of an encoded measurement has one outcome per lane
(`RGadgets.lread`). The *gadgets of the lane `a`* (`RGadgets.lane`) are the gadgets of one logical
qubit per block with the same fragments and frame rules and the readout of the lane `a`.

The decoder of the register circuit reads every lane through the gadgets of that lane
(`RGadgets.decodeLane_eq_decode_lane`): the tracked frames of the blocks do not depend on the lane,
and the decoded record of the lane `a` is the decoded record of the gadgets of the lane `a`.
Hence the frame side of fault tolerance of register gadgets is the frame side of the gadgets of
every lane, and it is proved once, by the argument for one logical qubit per block
(`Gadgets.hframe_of_isFT`), applied lane by lane with one fault path
(`RGadgets.frame_of_lanes`). The logical frame of the lane `a` is read by the logical
coordinates `lx a`, `lz a` of that lane (for a CSS code with a logical basis, the commutation
bits with the logical operators of the lane, `CSSCode.LogicalBasis`).

The *ideal records* of the encoded circuit (`Gadgets.RecordsIdeal`) do not depend on the readout,
so one statement serves every lane (`RGadgets.recordsIdeal_lane_iff`).

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, the registers of eq. `k_Q_l` and the fault-tolerance conditions
of the gadget section (each logical qubit of a block of `Q_r` is protected by the same gadgets);
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §§3–5 and §9.

## Main definitions

* `FTQCLean.Tower.RGadgets.lane`: the gadgets of one lane.

## Main statements

* `FTQCLean.Tower.RGadgets.decodeLane_eq_decode_lane`: the decoder of a register circuit, lane by
  lane.
* `FTQCLean.Tower.RGadgets.recordsIdeal_lane_iff`: the ideal records do not depend on the lane.
* `FTQCLean.Tower.RGadgets.frame_of_lanes`: frame covariance of register gadgets from the frame
  side of fault tolerance of every lane.
* `FTQCLean.Tower.RGadgets.frame_of_lanes_of_recordsIdeal`: the same with records of additivity
  depending on the lane.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace RGadgets

variable {μ : Type} (G : RGadgets μ)

/-- **The gadgets of the lane `a`** (Yamasaki–Koashi, arXiv:2207.08826v3, the `a`-th logical
qubit of a block of `Q_r`): the fragments and frame rules of the register gadgets, with the
readout of the lane `a`. -/
abbrev lane (a : μ) : Gadgets :=
  { G.toGadgets with readout := fun k f ρ => G.lread k f ρ a }

@[simp] theorem lane_readout (a : μ) (k : Kind) (f : Symp (Fin k.arity × G.toGadgets.B) F2)
    (ρ : (G.toGadgets.gate k).Loc → F2) : (G.lane a).readout k f ρ = G.lread k f ρ a := rfl

theorem lane_embGate (a : μ) {Out : Type} (C : Circ Out) (L : C.Loc) :
    (G.lane a).embGate C L = G.toGadgets.embGate C L := by
  ext x
  rcases x with ⟨j, b⟩ | x <;> rfl

theorem lane_embEC (a : μ) {Out : Type} (C : Circ Out) (L : C.Loc)
    (j : Fin (C.frag.op L).kind.outArity) : (G.lane a).embEC C L j = G.toGadgets.embEC C L j := by
  ext x
  rcases x with b | x <;> rfl

theorem lane_encOp (a : μ) {Out : Type} (C : Circ Out) :
    (G.lane a).encOp C = G.toGadgets.encOp C := by
  funext x
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · simp only [Gadgets.encOp, lane_embGate]
  · simp only [Gadgets.encOp, lane_embEC]

/-- The encoded fragment of the gadgets of a lane is the encoded fragment of the register gadgets.
-/
theorem lane_encFrag (a : μ) {Out : Type} (C : Circ Out) :
    (G.lane a).encFrag C = G.toGadgets.encFrag C := by
  unfold Gadgets.encFrag
  rw [lane_encOp]
  rfl

/-! ### Transport along equal fragments -/

theorem _root_.FTQCLean.Tower.Frag.recLaw_heq {Q : Type} [Fintype Q] [DecidableEq Q]
    {P P' : Frag Q} (h : P = P') {s : P.Loc → F2} {s' : P'.Loc → F2} (hs : HEq s s') :
    P.recLaw s = P'.recLaw s' := by
  subst h
  rw [eq_of_heq hs]

theorem _root_.FTQCLean.Tower.Frag.adm_heq {Q : Type} [Fintype Q] [DecidableEq Q]
    {P P' : Frag Q} (h : P = P') {Φ : Finset P.Loc} {Φ' : Finset P'.Loc} (hΦ : HEq Φ Φ')
    {F : P.Loc → Symp Q F2} {F' : P'.Loc → Symp Q F2} (hF : HEq F F') :
    P.Adm Φ F ↔ P'.Adm Φ' F' := by
  subst h
  rw [eq_of_heq hΦ, eq_of_heq hF]

theorem _root_.FTQCLean.Tower.Frag.flip_heq {Q : Type} [Fintype Q] [DecidableEq Q]
    {P P' : Frag Q} (h : P = P') {F : P.Loc → Symp Q F2} {F' : P'.Loc → Symp Q F2}
    (hF : HEq F F') : HEq (P.flip F) (P'.flip F') := by
  subst h
  rw [eq_of_heq hF]

variable {κ Out : Type}

/-- **The decoder of a register circuit, lane by lane**: the decoded record of the lane `a` is
the decoded record of the gadgets of the lane `a`, on the fragment of the register circuit. -/
theorem decodeLane_eq_decode_lane (C : RCirc (μ × κ) Out) (s : G.toGadgets.EncLoc C.base → F2)
    (a : μ) : G.decodeLane C s a = (G.lane a).decode C.base s := by
  unfold RGadgets.decodeLane Gadgets.decode
  funext L
  let f : (C.Q → Symp G.toGadgets.B F2) × (C.Loc → μ → F2) →
      (C.Q → Symp G.toGadgets.B F2) × (C.Loc → F2) :=
    fun st => (st.1, fun L => st.2 L a)
  have hstep : ∀ st L, (G.lane a).decodeStep C.base s (f st) L =
      f (G.decodeStep C s st L) := by
    intro st L
    simp only [f, RGadgets.decodeStep, Gadgets.decodeStep]
    refine Prod.ext rfl (funext fun L' => ?_)
    dsimp only [Function.update]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have := List.foldl_hom f (g₁ := G.decodeStep C s) (g₂ := (G.lane a).decodeStep C.base s)
    (l := C.frag.order) (init := (fun _ => 0, fun _ => 0)) hstep
  exact (congrFun (congrArg Prod.snd this) L).symm

/-- **The ideal records do not depend on the lane**: they are read off the tracked frames, which
the readout does not enter. -/
theorem recordsIdeal_lane_iff (a : μ) {Out : Type} (C : Circ Out)
    (R : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2)) (Rec : Set (G.toGadgets.ec.Loc → F2))
    (s : G.toGadgets.EncLoc C → F2) :
    (G.lane a).RecordsIdeal R Rec C s ↔ G.toGadgets.RecordsIdeal R Rec C s := by
  have h : ∀ L, Gadgets.decFin (G := G.lane a) s L = Gadgets.decFin (G := G.toGadgets) s L := by
    intro L
    unfold Gadgets.decFin Gadgets.decState
    rw [Gadgets.foldl_decodeStep_fst (G := G.lane a) s,
      Gadgets.foldl_decodeStep_fst (G := G.toGadgets) s]
    rfl
  exact ⟨fun H L => by have := H L; rwa [h L] at this,
    fun H L => by have := H L; rwa [h L]⟩

/-- **Frame covariance of register gadgets from the lanes, with records of every lane**: the
form of `RGadgets.frame_of_lanes` in which the records of additivity `R a`, `Rec a` depend on the
logical qubit `a` and the ideal records are given on the compiled fragment of each lane. -/
theorem frame_of_lanes_of_recordsIdeal {t : ℕ} (C : RCirc (μ × κ) Out) (hC : C.frag.WellFormed)
    (V : μ → Submodule F2 (Symp G.toGadgets.B F2))
    (w : μ → (k : Kind) → Symp (Fin k.arity × G.toGadgets.B) F2 →
      Symp (Fin k.arity × G.toGadgets.B) F2)
    (T : μ → (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.toGadgets.B) F2))
    (lx lz : μ → Symp G.toGadgets.B F2 →ₗ[F2] F2)
    (R : μ → (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2))
    (Rec : μ → Set (G.toGadgets.ec.Loc → F2))
    (hFT : ∀ a, (G.lane a).IsFT t (V a) (w a) (T a) (fun k ρ l => G.lread k l ρ a))
    (hd : ∀ a, DistGE (V a) (2 * t + 1))
    (hlog : ∀ a, (G.lane a).IsFrameLogical (V a) (w a) (T a) (fun k ρ l => G.lread k l ρ a)
      (lx a) (lz a))
    (hT : ∀ a, (G.lane a).IsTracked (R a) (Rec a))
    (hR : ∀ a s, ((G.lane a).compile C.base).frag.recLaw s ≠ 0 →
      (G.lane a).RecordsIdeal (R a) (Rec a) C.base s)
    (Φ : Finset (G.toGadgets.EncLoc C.base)) (F₁ : G.toGadgets.EncLoc C.base →
      Symp (G.toGadgets.EncQ C.base) F2) (hF₁ : (G.toGadgets.encFrag C.base).Adm Φ F₁) :
    ∃ (F₀ : μ → C.Loc → Symp C.Q F2) (v : μ → Symp C.Q F2),
      (∀ a, C.frag.Adm (FT.truncBad (G.toGadgets.exRec C.base) t C.frag.order Φ) (F₀ a)) ∧
      (∀ a, Symp.x (v a) = 0) ∧
      ∀ s₁, (G.toGadgets.encFrag C.base).recLaw s₁ ≠ 0 →
        G.decodeLane C (s₁ + (G.toGadgets.encFrag C.base).flip F₁) =
          G.decodeLane C s₁ + fun a => C.frag.flipIn (v a) (F₀ a) := by
  have hC' : C.base.frag.WellFormed := hC
  have he : ∀ a, ((G.lane a).compile C.base).frag = G.toGadgets.encFrag C.base :=
    fun a => G.lane_encFrag a C.base
  have h := fun a => Gadgets.hframe_of_isFT (G := G.lane a) (hFT a) (hd a) (hlog a) (hT a) hC'
    (hR a) Φ F₁ ((Frag.adm_heq (he a) HEq.rfl HEq.rfl).2 hF₁)
  choose F₀ v hF₀ hv hcov using h
  refine ⟨F₀, v, hF₀, hv, fun s₁ hs₁ => funext fun a => ?_⟩
  have hfl : (G.toGadgets.encFrag C.base).flip F₁ = Gadgets.encFlip (G := G.lane a) F₁ :=
    eq_of_heq (Frag.flip_heq (he a).symm HEq.rfl)
  have hc := hcov a s₁ fun h0 => hs₁ ((Frag.recLaw_heq (he a) HEq.rfl).symm.trans h0)
  refine (congrArg
    (fun x : (G.toGadgets.encFrag C.base).Loc → F2 => G.decodeLane C (s₁ + x) a)
    hfl).trans ?_
  exact (G.decodeLane_eq_decode_lane C _ a).trans (hc.trans
    (congrArg (· + _) (G.decodeLane_eq_decode_lane C s₁ a).symm))

/-- **Frame covariance of register gadgets from their lanes** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §5 and §9; Yamasaki–Koashi, arXiv:2207.08826v3, the fault-tolerance
conditions of the gadget section, for every logical qubit of a block). Suppose the gadgets of
every lane `a` are fault tolerant for `t` errors of a code of distance at least `2 t + 1`, with
the logical action `Gadgets.IsFrameLogical` for the logical coordinates `lx a`, `lz a` of the lane
and frame-aware rules (`Gadgets.IsTracked`), and the ideal records of the encoded fragment are
code-space records (`Gadgets.RecordsIdeal`). Then the field `frame` of `RGadgets.IsLaneFT` holds
for `C`: every fault on a fault path `Φ` decodes, on every lane, to faults of `C` on the locations
whose truncated exRec has more than `t` faults and an input error of `Z` type. -/
theorem frame_of_lanes {t : ℕ} (C : RCirc (μ × κ) Out) (hC : C.frag.WellFormed)
    (V : μ → Submodule F2 (Symp G.toGadgets.B F2))
    (w : μ → (k : Kind) → Symp (Fin k.arity × G.toGadgets.B) F2 →
      Symp (Fin k.arity × G.toGadgets.B) F2)
    (T : μ → (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.toGadgets.B) F2))
    (lx lz : μ → Symp G.toGadgets.B F2 →ₗ[F2] F2)
    (R : (k : Kind) → Set ((G.toGadgets.gate k).Loc → F2)) (Rec : Set (G.toGadgets.ec.Loc → F2))
    (hFT : ∀ a, (G.lane a).IsFT t (V a) (w a) (T a) (fun k ρ l => G.lread k l ρ a))
    (hd : ∀ a, DistGE (V a) (2 * t + 1))
    (hlog : ∀ a, (G.lane a).IsFrameLogical (V a) (w a) (T a) (fun k ρ l => G.lread k l ρ a)
      (lx a) (lz a))
    (hT : ∀ a, (G.lane a).IsTracked R Rec)
    (hR : ∀ s₁, (G.toGadgets.encFrag C.base).recLaw s₁ ≠ 0 →
      G.toGadgets.RecordsIdeal R Rec C.base s₁)
    (Φ : Finset (G.toGadgets.EncLoc C.base)) (F₁ : G.toGadgets.EncLoc C.base →
      Symp (G.toGadgets.EncQ C.base) F2) (hF₁ : (G.toGadgets.encFrag C.base).Adm Φ F₁) :
    ∃ (F₀ : μ → C.Loc → Symp C.Q F2) (v : μ → Symp C.Q F2),
      (∀ a, C.frag.Adm (FT.truncBad (G.toGadgets.exRec C.base) t C.frag.order Φ) (F₀ a)) ∧
      (∀ a, Symp.x (v a) = 0) ∧
      ∀ s₁, (G.toGadgets.encFrag C.base).recLaw s₁ ≠ 0 →
        G.decodeLane C (s₁ + (G.toGadgets.encFrag C.base).flip F₁) =
          G.decodeLane C s₁ + fun a => C.frag.flipIn (v a) (F₀ a) :=
  G.frame_of_lanes_of_recordsIdeal C hC V w T lx lz (fun _ => R) (fun _ => Rec) hFT hd hlog hT
    (fun a s hs => (G.recordsIdeal_lane_iff a C.base R Rec s).2
      (hR s fun h0 => hs ((Frag.recLaw_heq (G.lane_encFrag a C.base) HEq.rfl).trans h0)))
    Φ F₁ hF₁

end RGadgets

end FTQCLean.Tower
