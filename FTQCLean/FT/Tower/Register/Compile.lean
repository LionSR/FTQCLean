/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Circuit
import FTQCLean.FT.Tower.Gadgets.LevelTower.Tower

/-!
# One level of encoding into registers

A code block of Yamasaki and Koashi's level-`l` code `Q_{r_l}` carries `K_{r_l}` logical qubits.
A level-`l` register has the lanes `μ × κ`: the logical qubit `a ∈ μ` of the code, in the block
formed by the lane `λ ∈ κ` of the `N_{r_l}` level-`(l - 1)` registers of the block
(arXiv:2207.08826v3, the interleaving of eq. `k_Q_l`: the `a`-th logical qubit of every lane is
encoded in the lane `λ` of the lower registers). One level of encoding therefore sends a register
circuit with lanes `μ × κ` to a register circuit with lanes `κ`.

`RGadgets μ` is a set of gadgets (`Gadgets`: the fragments of the gates and of error correction
on one block, and the classical rules of the Pauli frame) whose code carries the logical qubits
`μ`: an encoded measurement reads one logical outcome for every `a ∈ μ` (`RGadgets.lread`). Its
compile map `RGadgets.compile` keeps the fragment of `Gadgets.compile` (every location of the
register circuit replaced by its rectangle, acting on every lane of the lower registers) and
decodes the record of each lane `λ` into the records of the logical lanes `(a, λ)`
(`RGadgets.decode`). The extended rectangles and their size bound are those of the fragments
(`Gadgets.exRec`, `Gadgets.exRecBound`).

The level reduction (`RGadgets.levelReduces_compile_of_frame`) needs two properties of the
gadgets on one lane, the `K`-qubit versions of the hypotheses of
`Gadgets.levelReduces_compile_of_frame`:

* *noiseless simulation*: the decoder pushes the ideal record law of the encoded fragment to the
  product of the ideal record laws of the logical lanes (the logical qubits of a block evolve as
  independent copies of the logical circuit);
* *frame covariance*: every fault of the encoded fragment on a fault path `Φ` decodes, on every
  logical lane `a`, to faults of the logical circuit on the locations whose truncated exRec
  contains `t + 1` faults, and an input error of `Z` type.

Both are statements about one lane, and they give the reduction for all lanes `κ` at once, with
faults correlated arbitrarily across lanes. For one logical qubit per block (`Gadgets.toReg`,
`μ = Unit`) both follow from a certificate (`Gadgets.CertificateT.levelReduces_regCompile`), for
every number of lanes; on one lane the register decoder is the decoder of the gadgets
(`Gadgets.decodeLane_toReg`), and a register circuit with one lane is a circuit
(`RCirc.out_ofCirc`).

**Scope restriction (Yamasaki–Koashi, registers):** non-adaptive stabilizer gadgets with Pauli
faults; every location acts uniformly on all logical qubits of its registers (transversal
gadgets of a code with a logical basis in which they act lane by lane, as for `Q_r`); for more
than one logical qubit per block (`μ` not a singleton) the two properties above are hypotheses,
not yet derived from a certificate. Documented in `docs/paper-gaps/yk22_registers.tex`.

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, registers and interleaving (eq. `k_Q_l`), the gadget section
and the proof of the threshold theorem; Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 10.1.3 and Theorem 14.6.

## Main definitions

* `FTQCLean.Tower.RGadgets`: gadgets whose blocks carry the logical qubits `μ`.
* `FTQCLean.Tower.RGadgets.compile`: one level of encoding of register circuits.
* `FTQCLean.Tower.RGadgets.decodeLane`, `FTQCLean.Tower.RGadgets.decode`: the decoders.
* `FTQCLean.Tower.Gadgets.toReg`: gadgets with one logical qubit per block as register gadgets.

## Main statements

* `FTQCLean.Tower.RGadgets.levelReduces_compile_of_frame`: the level reduction.
* `FTQCLean.Tower.RGadgets.IsLaneFT`, `FTQCLean.Tower.RGadgets.IsLaneFT.levelReduces`: the lane
  hypotheses of fault tolerance and the level reduction they give.
* `FTQCLean.Tower.Gadgets.CertificateT.isLaneFT_toReg`: a certificate gives the lane hypotheses
  for one logical qubit per block.
* `FTQCLean.Tower.RGadgets.card_compile_loc_le`: the size of one level of encoding.
* `FTQCLean.Tower.Gadgets.CertificateT.levelReduces_regCompile`,
  `FTQCLean.Tower.Gadgets.Certificate.levelReduces_regCompile`: the level reduction of register
  circuits from a certificate, for one logical qubit per block and every number of lanes.
* `FTQCLean.Tower.Gadgets.decodeLane_toReg`: for one logical qubit per block, the decoder of a
  lane is `Gadgets.decode`.
-/

open Finset

namespace FTQCLean.Tower

/-- **Gadgets whose blocks carry the logical qubits `μ`** (Yamasaki–Koashi, arXiv:2207.08826v3,
the `K_{r_l}` logical qubits of a block of `Q_{r_l}`): the fragments and Pauli-frame rules of
`Gadgets`, and the readout of an encoded measurement on every logical qubit of its block. The
field `readout` of `toGadgets` is not used. -/
structure RGadgets (μ : Type) where
  /-- The fragments and the frame rules. -/
  toGadgets : Gadgets
  /-- The logical outcomes of an encoded measurement, one for every logical qubit of its block,
  from the tracked frame and the record of its fragment. -/
  lread : (k : Kind) → Symp (Fin k.arity × toGadgets.B) F2 → ((toGadgets.gate k).Loc → F2) →
    μ → F2

namespace RGadgets

variable {μ : Type} (G : RGadgets μ) {κ Out : Type} (C : RCirc (μ × κ) Out)

/-- One step of the decoder of one lane: process the rectangle of `L` with the record `s` of the
lane, updating the tracked frames of the blocks and the decoded records of the logical qubits. -/
noncomputable def decodeStep (s : G.toGadgets.EncLoc C.base → F2)
    (st : (C.Q → Symp G.toGadgets.B F2) × (C.Loc → μ → F2)) (L : C.Loc) :
    (C.Q → Symp G.toGadgets.B F2) × (C.Loc → μ → F2) :=
  let o := C.frag.op L
  let fin : Symp (Fin o.kind.arity × G.toGadgets.B) F2 := gatherFrame fun j => st.1 (o.qubit j)
  let g : (G.toGadgets.gate o.kind).Loc → F2 := fun x => s ⟨L, .inl x⟩
  let mid := G.toGadgets.track o.kind fin g
  let fout : Fin o.kind.arity → Symp G.toGadgets.B F2 := fun j =>
    if h : j.val < o.kind.outArity then
      G.toGadgets.ecTrack (blockFrame mid j) fun e => s ⟨L, .inr (⟨j.val, h⟩, e)⟩
    else blockFrame mid j
  (Function.extend o.qubit fout st.1,
    Function.update st.2 L (if o.kind.IsMeas then G.lread o.kind fin g else 0))

/-- **The decoder of one lane**: the decoded records of the logical qubits `a ∈ μ`, computed from
the record of the lane of the encoded circuit, processing the rectangles in time order from
untracked frames. -/
noncomputable def decodeLane (s : G.toGadgets.EncLoc C.base → F2) (a : μ) : C.Loc → F2 :=
  fun L => (C.frag.order.foldl (G.decodeStep C s) (fun _ => 0, fun _ => 0)).2 L a

/-- **The decoder of a register circuit**: the record of the logical lane `(a, λ)` is the record
of the logical qubit `a` decoded from the lane `λ`. -/
noncomputable def decode (s : κ → G.toGadgets.EncLoc C.base → F2) : μ × κ → C.Loc → F2 :=
  fun p => G.decodeLane C (s p.2) p.1

/-- **One level of encoding of register circuits** (Yamasaki–Koashi, arXiv:2207.08826v3, a
level-`l` register encoded in `N_{r_l}` level-`(l - 1)` registers, its logical qubit `(a, λ)` in
the lane `λ` of the lower registers): the fragment of `Gadgets.compile`, acting on every lane, and
the output of `C` after the decoder. -/
noncomputable def compile : RCirc κ Out where
  Q := G.toGadgets.EncQ C.base
  frag := G.toGadgets.encFrag C.base
  post s := C.post (G.decode C s)

@[simp] theorem compile_post (s : κ → (G.compile C).Loc → F2) :
    (G.compile C).post s = C.post (G.decode C s) := rfl

/-- **One level of encoding multiplies the number of locations by at most `rectBound`.** -/
theorem card_compile_loc_le :
    Fintype.card (G.compile C).Loc ≤ G.toGadgets.rectBound * Fintype.card C.Loc :=
  G.toGadgets.card_compile_loc_le C.base

/-- Well-formed gadgets compile well-formed register circuits to well-formed ones. -/
theorem wellFormed_compile (hG : G.toGadgets.IsWellFormed) (hC : C.frag.WellFormed) :
    (G.compile C).frag.WellFormed :=
  hG.wellFormed_compile (C := C.base) hC

variable [Fintype μ] [Fintype κ] [DecidableEq κ]

/-- The product law of the logical lanes, decoded lane by lane: noiseless simulation on one lane
gives noiseless simulation of the product laws. -/
theorem sum_decode_lawProd
    (hlaw : ∀ s₀ : μ → C.Loc → F2, ∑ s₁ with G.decodeLane C s₁ = s₀,
      (G.toGadgets.encFrag C.base).recLaw s₁ = ∏ a, C.frag.recLaw (s₀ a))
    (s₀ : μ × κ → C.Loc → F2) :
    ∑ s₁ with G.decode C s₁ = s₀, (G.compile C).lawProd s₁ = C.lawProd s₀ := by
  set t : κ → Finset (G.toGadgets.EncLoc C.base → F2) := fun i =>
    {x | G.decodeLane C x = fun a => s₀ (a, i)}
  have hset : ({s₁ | G.decode C s₁ = s₀} : Finset (κ → G.toGadgets.EncLoc C.base → F2)) =
      Fintype.piFinset t := by
    ext s₁
    simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset, t]
    constructor
    · rintro rfl i
      rfl
    · intro h
      funext p
      exact congrFun (h p.2) p.1
  rw [hset]
  unfold RCirc.lawProd
  change ∑ s₁ ∈ Fintype.piFinset t, ∏ i, (G.toGadgets.encFrag C.base).recLaw (s₁ i) = _
  rw [← Finset.prod_univ_sum t fun _ x => (G.toGadgets.encFrag C.base).recLaw x]
  simp only [t]
  rw [Fintype.prod_prod_type_right]
  exact prod_congr rfl fun i _ => hlaw _

/-- **The level reduction of one level of encoding into registers** (Yamasaki–Koashi,
arXiv:2207.08826v3, the reduction `p_l ≤ A(l) p_{l-1}²` of the threshold proof, for `t + 1`
faults; Gottesman, Theorem 14.6 with eq. (14.49)). Suppose, on one lane:

* the decoder pushes the ideal record law of the encoded fragment to the product of the ideal
  record laws of the logical qubits (`hlaw`);
* every fault of the encoded fragment on a fault path `Φ` decodes, on each logical qubit `a`, to
  faults of `C` confined to the locations whose truncated exRec contains `t + 1` faults and an
  input error of `Z` type (`hframe`).

Then adversarial noise of rate `q` per register location of `G.compile C` is simulated by
adversarial noise of rate `C(exRecBound, t + 1) q ^ (t + 1)` per register location of `C`, for
every number of lanes `κ`, with a constant independent of `C`. -/
theorem levelReduces_compile_of_frame [DecidableEq μ] [Fintype Out] [DecidableEq Out] (t : ℕ)
    {I : Type*} [Fintype I]
    (hlaw : ∀ s₀ : μ → C.Loc → F2, ∑ s₁ with G.decodeLane C s₁ = s₀,
      (G.toGadgets.encFrag C.base).recLaw s₁ = ∏ a, C.frag.recLaw (s₀ a))
    (hframe : ∀ Φ F₁, (G.toGadgets.encFrag C.base).Adm Φ F₁ →
      ∃ (F₀ : μ → C.Loc → Symp C.Q F2) (v : μ → Symp C.Q F2),
        (∀ a, C.frag.Adm (FT.truncBad (G.toGadgets.exRec C.base) t C.frag.order Φ) (F₀ a)) ∧
        (∀ a, Symp.x (v a) = 0) ∧
        ∀ s₁, (G.toGadgets.encFrag C.base).recLaw s₁ ≠ 0 →
          G.decodeLane C (s₁ + (G.toGadgets.encFrag C.base).flip F₁) =
            G.decodeLane C s₁ + fun a => C.frag.flipIn (v a) (F₀ a))
    {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (RCirc.regModel (G.compile C)) (RCirc.regModel C) q
      (G.toGadgets.exRecBound.choose (t + 1) * q ^ (t + 1)) := by
  refine RCirc.levelReduces_of_frame t (G.decode C) (fun _ => rfl) (G.sum_decode_lawProd C hlaw)
    (G.toGadgets.exRec C.base) (fun Φ F₁ hF₁ => ?_) (G.toGadgets.card_exRec_le C.base) hq
  have h := fun i => hframe Φ (F₁ i) (hF₁ i)
  choose F₀ v hF₀ hv hcov using h
  refine ⟨fun p => F₀ p.2 p.1, fun p => v p.2 p.1, fun p => hF₀ p.2 p.1, fun p => hv p.2 p.1,
    fun s₁ hs₁ => ?_⟩
  have hs : ∀ i, (G.toGadgets.encFrag C.base).recLaw (s₁ i) ≠ 0 := fun i =>
    (prod_ne_zero_iff.mp hs₁) i (mem_univ i)
  funext p
  have h := congrFun (hcov p.2 (s₁ p.2) (hs p.2)) p.1
  exact h

/-- **The lane hypotheses of fault tolerance** of register gadgets for `t` errors: the gadgets
are well formed, and for every well-formed register circuit the two hypotheses of
`RGadgets.levelReduces_compile_of_frame` hold on one lane (noiseless simulation of the product of
the logical record laws, and frame covariance on every logical qubit with the faults confined to
the locations whose truncated exRec contains `t + 1` faults). For one logical qubit per block they
follow from a certificate (`Gadgets.CertificateT.isLaneFT_toReg`). -/
structure IsLaneFT [Fintype μ] (t : ℕ) : Prop where
  /-- The gadgets are well formed. -/
  wellFormed : G.toGadgets.IsWellFormed
  /-- Noiseless simulation on one lane. -/
  law : ∀ {κ Out : Type} (C : RCirc (μ × κ) Out), C.frag.WellFormed →
    ∀ s₀ : μ → C.Loc → F2, ∑ s₁ with G.decodeLane C s₁ = s₀,
      (G.toGadgets.encFrag C.base).recLaw s₁ = ∏ a, C.frag.recLaw (s₀ a)
  /-- Frame covariance on one lane. -/
  frame : ∀ {κ Out : Type} (C : RCirc (μ × κ) Out), C.frag.WellFormed →
    ∀ Φ F₁, (G.toGadgets.encFrag C.base).Adm Φ F₁ →
      ∃ (F₀ : μ → C.Loc → Symp C.Q F2) (v : μ → Symp C.Q F2),
        (∀ a, C.frag.Adm (FT.truncBad (G.toGadgets.exRec C.base) t C.frag.order Φ) (F₀ a)) ∧
        (∀ a, Symp.x (v a) = 0) ∧
        ∀ s₁, (G.toGadgets.encFrag C.base).recLaw s₁ ≠ 0 →
          G.decodeLane C (s₁ + (G.toGadgets.encFrag C.base).flip F₁) =
            G.decodeLane C s₁ + fun a => C.frag.flipIn (v a) (F₀ a)

variable {G C} in
/-- **The level reduction from the lane hypotheses**: register gadgets satisfying the lane
hypotheses of fault tolerance for `t` errors reduce, for every well-formed register circuit with
any lanes, the rate `q` per register location to `C(exRecBound, t + 1) q ^ (t + 1)`. -/
theorem IsLaneFT.levelReduces [DecidableEq μ] {t : ℕ} (hG : G.IsLaneFT t) [Fintype Out]
    [DecidableEq Out] {I : Type*} [Fintype I] (hC : C.frag.WellFormed) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (RCirc.regModel (G.compile C)) (RCirc.regModel C) q
      (G.toGadgets.exRecBound.choose (t + 1) * q ^ (t + 1)) :=
  G.levelReduces_compile_of_frame C t (hG.law C hC) (hG.frame C hC) hq

end RGadgets

/-! ### One logical qubit per block -/

namespace Gadgets

/-- **Gadgets with one logical qubit per block as register gadgets** (`μ = Unit`): the readout of
the unique logical qubit is the readout of the gadgets. -/
abbrev toReg (G : Gadgets) : RGadgets Unit := ⟨G, fun k f ρ _ => G.readout k f ρ⟩

variable (G : Gadgets) {κ Out : Type}

/-- **On one logical qubit per block the decoder of a lane is the decoder of the gadgets.** -/
theorem decodeLane_toReg (C : RCirc (Unit × κ) Out) (s : G.EncLoc C.base → F2) :
    G.toReg.decodeLane C s () = G.decode C.base s := by
  unfold RGadgets.decodeLane decode
  funext L
  let f : (C.Q → Symp G.B F2) × (C.Loc → Unit → F2) → (C.Q → Symp G.B F2) × (C.Loc → F2) :=
    fun st => (st.1, fun L => st.2 L ())
  have hstep : ∀ st L, G.decodeStep C.base s (f st) L = f (G.toReg.decodeStep C s st L) := by
    intro st L
    simp only [f, RGadgets.decodeStep, decodeStep, toReg]
    refine Prod.ext rfl (funext fun L' => ?_)
    dsimp only [Function.update]
    split_ifs <;> first | rfl | (subst_vars; rfl)
  have := List.foldl_hom f (g₁ := G.toReg.decodeStep C s) (g₂ := G.decodeStep C.base s)
    (l := C.frag.order) (init := (fun _ => 0, fun _ => 0)) hstep
  exact (congrFun (congrArg Prod.snd this) L).symm

end Gadgets

namespace Gadgets.CertificateT

variable {G : Gadgets} {t : ℕ} (Γ : G.CertificateT t)
include Γ

/-- **A certificate gives the lane hypotheses** for one logical qubit per block (Gottesman,
Theorem 14.6; Yamasaki–Koashi, arXiv:2207.08826v3, the reduction `p_l ≤ A(l) p_{l-1}²` with one
logical qubit per block): noiseless simulation is `Gadgets.SimRel.sum_decode_recLaw` and frame
covariance is `Gadgets.hframe_of_isFT`, on the fragment of the register circuit. -/
theorem isLaneFT_toReg : G.toReg.IsLaneFT t where
  wellFormed := Γ.wellFormed
  law {κ Out} C hC s₀ := by
    have hC' : C.base.frag.WellFormed := hC
    have key : ∀ s₁, G.toReg.decodeLane C s₁ = s₀ ↔ G.decode C.base s₁ = s₀ () := by
      intro s₁
      constructor
      · rintro rfl
        exact (G.decodeLane_toReg C s₁).symm
      · intro h
        funext a
        cases a
        rw [G.decodeLane_toReg C s₁, h]
    rw [filter_congr fun s₁ _ => key s₁, Fintype.prod_unique]
    exact ((Γ.cert.isLogical Γ.tracked).simRel hC').sum_decode_recLaw (s₀ ())
  frame {κ Out} C hC Φ F₁ hF₁ := by
    have hC' : C.base.frag.WellFormed := hC
    have hS := Γ.cert.supportedIn_of Γ.tracked Γ.R Γ.Rec Γ.cert_R Γ.cert_Rec
    obtain ⟨F₀, v, hF₀, hv, hcov⟩ := hframe_of_isFT Γ.isFT Γ.dist Γ.frameLogical Γ.tracked hC'
      (fun s hs => hS.recordsIdeal (Γ.cert.isLogical Γ.tracked) hC' s hs) Φ F₁ hF₁
    refine ⟨fun _ => F₀, fun _ => v, fun _ => hF₀, fun _ => hv, fun s₁ hs₁ => ?_⟩
    funext a
    cases a
    exact (G.decodeLane_toReg C _).trans ((hcov s₁ hs₁).trans
      (congrArg (· + _) (G.decodeLane_toReg C s₁).symm))

variable {κ Out : Type} [Fintype κ] [DecidableEq κ] [Fintype Out] [DecidableEq Out] {I : Type*}
  [Fintype I]

/-- **The level reduction of register circuits from a certificate** (Gottesman, Theorem 14.6;
Yamasaki–Koashi, arXiv:2207.08826v3, the reduction `p_l ≤ A(l) p_{l-1}²` with one logical qubit
per block): for gadgets with a certificate for `t` errors, one level of encoding of a well-formed
register circuit with any number of lanes `κ` reduces the rate `q` per register location to
`C(exRecBound, t + 1) q ^ (t + 1)`. The faults of one location may be correlated across the lanes:
the hypotheses on one lane apply lane by lane with one set of bad locations. -/
theorem levelReduces_regCompile (C : RCirc (Unit × κ) Out) (hC : C.frag.WellFormed) {q : ℝ}
    (hq : 0 ≤ q) :
    LevelReduces I (RCirc.regModel (G.toReg.compile C)) (RCirc.regModel C) q
      (G.exRecBound.choose (t + 1) * q ^ (t + 1)) :=
  Γ.isLaneFT_toReg.levelReduces hC hq

end Gadgets.CertificateT

namespace Gadgets.Certificate

variable {G : Gadgets} (Γ : G.Certificate) {κ Out : Type} [Fintype κ] [DecidableEq κ]
  [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]
include Γ

/-- **The level reduction of register circuits from a certificate, `t = 1`**
(`Gadgets.CertificateT.levelReduces_regCompile` of `Gadgets.Certificate.toCertificateT`): rate
`C(exRecBound, 2) q ²` per register location, for every number of lanes. -/
theorem levelReduces_regCompile (C : RCirc (Unit × κ) Out) (hC : C.frag.WellFormed) {q : ℝ}
    (hq : 0 ≤ q) :
    LevelReduces I (RCirc.regModel (G.toReg.compile C)) (RCirc.regModel C) q
      (G.exRecBound.choose 2 * q ^ 2) :=
  Γ.toCertificateT.levelReduces_regCompile C hC hq

end Gadgets.Certificate

end FTQCLean.Tower
