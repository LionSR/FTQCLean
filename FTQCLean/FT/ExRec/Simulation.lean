/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Generic
import FTQCLean.FT.ExRec.BadRectangles
import FTQCLean.FT.Threshold.LevelReduction

/-!
# Level reduction from generic gadget properties

This file proves Gottesman's Lemma 14.5 and Theorem 14.6 (level reduction) for the fault-tolerant
simulation `FT(C)` (Definition 10.6) of a one-block circuit `C` by an arbitrary *located* one-block
fault-tolerant protocol in the Pauli-frame model, for any stabilizer code of distance at least
`2 t + 1`. The result is an instance of the library's abstract interface `LevelReduction` between
two `NoisyCircuit`s, the noisy `FT(C)` and the noisy logical circuit `C`, so the threshold
theorems of `FTQCLean.FT.Threshold.Threshold` apply to it. The proof uses only the generic gadget
properties (ECRP, ECCP, GPP, GCP, PPP, PCP, MCP), through Theorem 14.1 of
`FTQCLean.FT.ExRec.Generic`, and the combinatorics of Procedure 14.1 of
`FTQCLean.FT.ExRec.BadRectangles`.

## The model

* **Protocol.** A `PauliFrame.LocatedProtocol` consists of an EC gadget (ECRP + ECCP), a
  preparation gadget (PPP + PCP for a target stabilizer space `T` with `V ≤ T ≤ N(S)`), a gate
  gadget for every label of a gate set `Gt` (GPP + GCP for a frame action `act g`), and a
  measurement gadget for a logical Pauli operator `P` (MCP), each with **located faults**
  (`PauliFrame.Located`): the faults of a branch sit at a set of locations of a finite type, at
  least as many locations as faults. The gadget interface of `FTQCLean.FT.FrameGadgets` and
  `PauliFrame.FTProtocol` only counts faults; where they sit is the extra datum that the
  fault-path picture of Chapter 14 needs, and it is an explicit part of the hypothesis here.
* **Circuit.** `C` is a one-block circuit: preparation, `n` gates with labels `c : Fin n → Gt`,
  measurement of `P`. This is the shape of every circuit built from one-block gadgets, which are
  the only gadgets `PauliFrame.FTProtocol` provides.
* **Noisy `FT(C)`** (`LocatedProtocol.ftCircuit`): a realization confined to the fault path `Φ`
  is a choice of branch for every gadget of `FT(C)` whose faulty locations lie in `Φ`, together
  with the randomness of the ideal measurement. Its outcome is the flip of the measured bit with
  respect to the ideal outcome on the same branch (the frame-model convention of
  `FTQCLean.FT.FrameGadgets`).
* **Noisy `C`** (`LocatedProtocol.logCircuit`): the logical circuit in the frame model. Its state
  is a logical Pauli frame; a faulty location outputs an arbitrary logical frame (a faulty
  measurement an arbitrary bit) and the other locations act ideally. Its outcome is again the
  flip of the measured bit.
* **Determinism.** The flip is a meaningful outcome when the ideal outcome of `C` is
  deterministic: `LocatedProtocol.IsDeterministic` asks that `P` commutes with the image of the
  target stabilizer space `T` under the gates of `C`. It holds for every circuit when `T = V`
  (`isDeterministic_of_prepTarget_eq`). For the threshold theorem the statistical distance of the
  flip from `0` bounds the statistical distance of the measured bit from its ideal distribution.

## Main definitions

* `PauliFrame.LocatedProtocol`: a located one-block fault-tolerant protocol (Definition 10.5,
  restricted to one-block gadgets, with locations).
* `PauliFrame.LocatedProtocol.ftCircuit`, `PauliFrame.LocatedProtocol.logCircuit`: the noisy
  fault-tolerant simulation `FT(C)` and the noisy logical circuit `C`.
* `PauliFrame.LocatedProtocol.levelReduction`: the instance of `LevelReduction`.

## Main statements

* `PauliFrame.LocatedProtocol.exists_logFlip_eqBy` (**Lemma 14.5**, for any criterion of
  badness in Procedure 14.1 whose good exRecs are correct, `LocatedProtocol.GoodCorrect`): the
  logical circuit with the bad exRecs replaced by faulty locations has the outcome of `FT(C)`.
* `PauliFrame.LocatedProtocol.goodCorrect_count` (Theorem 14.1 inside `FT(C)`) and
  `PauliFrame.LocatedProtocol.exists_logFlip_eq` (**Lemma 14.5** with the bad exRecs of
  Definition 14.4): for every fault path and every branch of `FT(C)` confined to it.
* `PauliFrame.LocatedProtocol.flip_eq_zero_of_good` (**Theorem 14.2**): if every exRec is good,
  the outcome is the ideal one.
* `PauliFrame.LocatedProtocol.reduce_rate` (**Theorem 14.6**, eq. (14.42) with the malignant sets
  of `t + 1` locations): the simulating noise on `C` has rates
  `∑_{S ⊆ exRec, #S = t + 1} ∏_{l ∈ S} p_l`.
* `PauliFrame.LocatedProtocol.levelReduces` (eq. (14.49)): rate `q` on `FT(C)` becomes rate at
  most `A.choose (t + 1) * q ^ (t + 1)` on `C`, for exRecs of at most `A` locations.
* `PauliFrame.LocatedProtocol.tvDist_out_le`: one level of fault tolerance, the
  outcome of
  `FT(C)` under noise of rate `q` is within `(n + 2) * A.choose (t + 1) * q ^ (t + 1)` of ideal.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Theorem 14.2, Lemma 14.5, Theorem 14.6 and
eqs. (14.42), (14.49).
-/

open Finset StripExRec

namespace PauliFrame

/-! ### Located one-block protocols -/

/-- **A located one-block fault-tolerant protocol** for the stabilizer space `V` of a code of
distance at least `2 t + 1` (Gottesman, Definition 10.5, restricted to one-block gadgets, with
the locations of the faults): an EC gadget with ECRP and ECCP, a preparation gadget with PPP and
PCP for the target stabilizer space `prepTarget`, a gate gadget with GPP and GCP for the frame
action `act g` of every gate label `g`, and a measurement gadget of the logical Pauli operator
`measOp` with MCP. Every gadget has located faults: the EC gadget at locations of type `Le`, the
preparation at `Lp`, the gate `g` at `Lg g` and the measurement at `Lm`. -/
structure LocatedProtocol (ι : Type) [Fintype ι] (V : Submodule F2 (Symp ι F2)) (t : ℕ)
    (Gt Le Lp Lm : Type) (Lg : Gt → Type) where
  /-- The stabilizer space is isotropic. -/
  iso : V ≤ Symp.dual V
  /-- The code has distance at least `2 t + 1`. -/
  dist : DistGE V (2 * t + 1)
  /-- Branches of the EC gadget. -/
  Φe : Type
  /-- The EC gadget. -/
  ec : ECGadget ι Φe
  ec_ftec : ec.IsFTEC V t
  /-- The locations of the faults of the EC gadget. -/
  ecLoc : Located ec.faults Le
  /-- Branches of the preparation gadget. -/
  Φp : Type
  /-- The preparation gadget. -/
  prep : PrepGadget ι Φp
  /-- The stabilizer space of the prepared logical state. -/
  prepTarget : Submodule F2 (Symp ι F2)
  hat_le_prepTarget : V ≤ prepTarget
  prepTarget_le_dual : prepTarget ≤ Symp.dual V
  prep_ppp : prep.IsPPP V t
  prep_pcp : prep.IsPCP prepTarget t
  /-- The locations of the faults of the preparation gadget. -/
  prepLoc : Located prep.faults Lp
  /-- Branches of the gate gadgets. -/
  Φg : Gt → Type
  /-- The gate gadgets. -/
  gate : (g : Gt) → GateGadget ι (Φg g)
  /-- The action of the logical gates on logical frames. -/
  act : Gt → (Symp ι F2 →+ Symp ι F2)
  act_frame : ∀ g, IsFrameAction V (act g)
  gate_ft : ∀ g, (gate g).IsFTGate V t (act g)
  /-- The locations of the faults of the gate gadgets. -/
  gateLoc : (g : Gt) → Located (gate g).faults (Lg g)
  /-- The randomness of the ideal measurement. -/
  R : Type
  /-- Branches of the measurement gadget. -/
  Φm : Type
  /-- The measured logical Pauli operator. -/
  measOp : Symp ι F2
  measOp_mem : measOp ∈ Symp.dual V
  /-- The ideal record of the measurement: the ideal outcome for the logical frame `l` is
  `form (base ρ + l) measOp`. -/
  base : R → Symp ι F2
  /-- The measurement gadget. -/
  meas : MeasGadget ι R Φm F2
  meas_mcp : meas.IsMCP V t fun ρ l => Symp.form (base ρ + l) measOp
  /-- The locations of the faults of the measurement gadget. -/
  measLoc : Located meas.faults Lm

/-- The faults recorded on the logical circuit: the output frame of every faulty preparation or
gate location (a logical frame) and the outcome flip of a faulty measurement location. -/
structure LogicalFaults {ι : Type} [Fintype ι] (V : Submodule F2 (Symp ι F2)) (n : ℕ) where
  /-- The output frame of a faulty location. -/
  frame : Fin (n + 2) → Symp ι F2
  frame_mem : ∀ j, frame j ∈ Symp.dual V
  /-- The outcome flip of a faulty measurement. -/
  bit : F2

/-- The point distribution at `b` on `F2`. -/
def pointDist (b : F2) (x : F2) : ℝ :=
  if x = b then 1 else 0

theorem isProbDist_pointDist (b : F2) : IsProbDist (pointDist b) where
  nonneg x := by
    unfold pointDist
    split_ifs <;> norm_num
  sum_eq_one := by simp [pointDist]

/-- The exRecs of a protocol with EC, preparation, gate and measurement locations of the types
`Le`, `Lp`, `Lg g` and `Lm` have at most `A` locations: the preparation exRec (preparation and
trailing EC), every gate exRec (two ECs and the gate gadget) and the measurement exRec (leading EC
and measurement). -/
def ExRecSizeLE {Gt : Type} (Le Lp Lm : Type) (Lg : Gt → Type) [Fintype Le] [Fintype Lp]
    [Fintype Lm] [∀ g, Fintype (Lg g)] (A : ℕ) : Prop :=
  Fintype.card Le + Fintype.card Lp ≤ A ∧ (∀ g, 2 * Fintype.card Le + Fintype.card (Lg g) ≤ A) ∧
    Fintype.card Le + Fintype.card Lm ≤ A

/-- The size of the largest exRec, for a finite gate set. -/
noncomputable def exRecSize {Gt : Type} [Fintype Gt] (Le Lp Lm : Type) (Lg : Gt → Type)
    [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)] : ℕ :=
  max (Fintype.card Le + Fintype.card Lp)
    (max (Finset.univ.sup fun g => 2 * Fintype.card Le + Fintype.card (Lg g))
      (Fintype.card Le + Fintype.card Lm))

theorem exRecSizeLE_exRecSize {Gt : Type} [Fintype Gt] (Le Lp Lm : Type) (Lg : Gt → Type)
    [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)] :
    ExRecSizeLE Le Lp Lm Lg (exRecSize Le Lp Lm Lg) :=
  ⟨le_max_left _ _, fun g => (le_sup (f := fun g => 2 * Fintype.card Le + Fintype.card (Lg g))
    (mem_univ g)).trans ((le_max_left _ _).trans (le_max_right _ _)),
    (le_max_right _ _).trans (le_max_right _ _)⟩

/-- The ideal decoder of the stabilizer space `V` used in the proofs (Definition 10.8): all of
`V` as generators and the minimum-weight decoder. It is a proof device: nothing in the noisy
circuits uses it. -/
noncomputable def vDec {ι : Type} [Fintype ι] (V : Submodule F2 (Symp ι F2)) :
    Symp ι F2 → Symp ι F2 :=
  idealDec (Subtype.val : V → Symp ι F2) (minWeightSympDecoder Subtype.val)

theorem vDec_mem_dual {ι : Type} [Fintype ι] (V : Submodule F2 (Symp ι F2)) (e : Symp ι F2) :
    vDec V e ∈ Symp.dual V :=
  idealDec_mem_dual (t := 0) (span_range_subtype_val V) (isSympDecoder_minWeightSympDecoder _ 0) e

namespace LocatedProtocol

variable {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ}
  {Gt Le Lp Lm : Type} {Lg : Gt → Type} (P : LocatedProtocol ι V t Gt Le Lp Lm Lg)

theorem decoderSpec (P : LocatedProtocol ι V t Gt Le Lp Lm Lg) :
    DecoderSpec (Subtype.val : V → Symp ι F2) (minWeightSympDecoder Subtype.val) V t :=
  ⟨P.iso, span_range_subtype_val V, P.dist, isSympDecoder_minWeightSympDecoder _ t⟩

/-! ### The one-block circuit and its ideal behaviour -/

variable {n : ℕ} (c : Fin n → Gt)

/-- The logical action of the first `k` gates of `C`. -/
def compAct : ℕ → (Symp ι F2 →+ Symp ι F2)
  | 0 => AddMonoidHom.id _
  | k + 1 => if h : k < n then (P.act (c ⟨k, h⟩)).comp (compAct k) else compAct k

theorem compAct_zero (v : Symp ι F2) : P.compAct c 0 v = v :=
  rfl

theorem compAct_succ {k : ℕ} (h : k < n) (v : Symp ι F2) :
    P.compAct c (k + 1) v = P.act (c ⟨k, h⟩) (P.compAct c k v) := by
  rw [compAct, dite_eq_left h]
  rfl

/-- **The ideal outcome of `C` is deterministic**: the measured operator commutes with the image
of the stabilizer space of the prepared state under the gates of `C`. Then the measured bit of the
ideal circuit is fixed, and its flip is a faithful description of the outcome. -/
def IsDeterministic : Prop :=
  ∀ τ ∈ P.prepTarget, Symp.form (P.compAct c n τ) P.measOp = 0

theorem compAct_mem (k : ℕ) {v : Symp ι F2} (hv : v ∈ V) : P.compAct c k v ∈ V := by
  induction k with
  | zero => exact hv
  | succ k ih =>
    by_cases h : k < n
    · rw [compAct_succ P c h]
      exact (P.act_frame _).map_mem _ ih
    · rw [compAct, dite_eq_right h]
      exact ih

/-- When the preparation target is the code itself, every circuit has a deterministic ideal
outcome in the frame model. -/
theorem isDeterministic_of_prepTarget_eq (h : P.prepTarget = V) : P.IsDeterministic c := by
  intro τ hτ
  rw [h] at hτ
  rw [Symp.form_comm]
  exact Symp.mem_dual'.mp P.measOp_mem _ (P.compAct_mem c n hτ)

/-! ### The noisy logical circuit -/

/-- The frame of the noisy logical circuit after the location `k` (`k ≤ n`), when the locations
of `B` are faulty with the faults `o`. -/
def logFrame (B : Finset (Fin (n + 2))) (o : LogicalFaults V n) : ℕ → Symp ι F2
  | 0 => if (⟨0, by omega⟩ : Fin (n + 2)) ∈ B then o.frame ⟨0, by omega⟩ else 0
  | k + 1 =>
    if h : k < n then
      if (⟨k + 1, by omega⟩ : Fin (n + 2)) ∈ B then o.frame ⟨k + 1, by omega⟩
      else P.act (c ⟨k, h⟩) (logFrame B o k)
    else 0

/-- The outcome flip of the noisy logical circuit. -/
def logFlip (B : Finset (Fin (n + 2))) (o : LogicalFaults V n) : F2 :=
  if Fin.last (n + 1) ∈ B then o.bit else Symp.form (P.logFrame c B o n) P.measOp

theorem logFrame_empty (o : LogicalFaults V n) (k : ℕ) : P.logFrame c ∅ o k = 0 := by
  induction k with
  | zero => simp [logFrame]
  | succ k ih =>
    unfold logFrame
    split_ifs <;> simp_all

theorem logFlip_empty (o : LogicalFaults V n) : P.logFlip c ∅ o = 0 := by
  simp [logFlip, logFrame_empty]

/-- **The noisy logical circuit `C`** in the frame model: a realization confined to `B` is a
choice of faults at the locations of `B`, and its outcome is the outcome flip. Without faults the
flip is `0`. -/
def logCircuit : NoisyCircuit (Fin (n + 2)) F2 where
  Real _ := LogicalFaults V n
  out {B} o := pointDist (P.logFlip c B o)
  ideal := pointDist 0
  isProbDist_out _ := isProbDist_pointDist _
  isProbDist_ideal := isProbDist_pointDist _
  out_empty o := by
    change pointDist (P.logFlip c ∅ o) = pointDist 0
    rw [logFlip_empty]

/-! ### The noisy fault-tolerant simulation -/

variable (Le Lp Lm Lg) in
/-- The physical locations of `FT(C)`. -/
abbrev Sites : Type :=
  Site n Le Lp Lm (fun i => Lg (c i))

set_option hygiene false in
/-- The physical locations of `FT(C)`, for the protocol and circuit in context. -/
local notation "𝕊" => Sites Le Lp Lm Lg c

/-- A branch of `FT(C)`: a branch of every gadget and the randomness of the ideal
measurement. -/
structure Branches where
  /-- The branch of the preparation gadget. -/
  prep : P.Φp
  /-- The branch of the EC gadget on every link. -/
  ec : Fin (n + 1) → P.Φe
  /-- The branch of every gate gadget. -/
  gate : (i : Fin n) → P.Φg (c i)
  /-- The branch of the measurement gadget. -/
  meas : P.Φm
  /-- The randomness of the ideal measurement. -/
  ρ : P.R

variable {P c}

/-- The branch is confined to the fault path `Φ`: every faulty location of every gadget lies in
`Φ`. -/
def Branches.Confined (b : P.Branches c) (Φ : Finset (𝕊)) : Prop :=
  (∀ a ∈ P.prepLoc.supp b.prep, (Site.prep a : 𝕊) ∈ Φ) ∧
  (∀ k, ∀ a ∈ P.ecLoc.supp (b.ec k), (Site.ec k a : 𝕊) ∈ Φ) ∧
  (∀ i, ∀ a ∈ (P.gateLoc (c i)).supp (b.gate i),
    (Site.gate (Lg := fun i => Lg (c i)) i a : 𝕊) ∈ Φ) ∧
  (∀ a ∈ P.measLoc.supp b.meas, (Site.meas a : 𝕊) ∈ Φ)

/-- The frame leaving the EC gadget of the link `k`. -/
def Branches.outFrame (b : P.Branches c) : ℕ → Symp ι F2
  | 0 => P.ec.out (P.prep.out b.prep) (b.ec 0)
  | k + 1 =>
    if h : k < n then
      P.ec.out ((P.gate (c ⟨k, h⟩)).out (b.outFrame k) (b.gate ⟨k, h⟩)) (b.ec ⟨k + 1, by omega⟩)
    else 0

/-- The frame entering the EC gadget of the link `k`. -/
def Branches.inFrame (b : P.Branches c) : ℕ → Symp ι F2
  | 0 => P.prep.out b.prep
  | k + 1 => if h : k < n then (P.gate (c ⟨k, h⟩)).out (b.outFrame k) (b.gate ⟨k, h⟩) else 0

theorem Branches.outFrame_eq (b : P.Branches c) {k : ℕ} (hk : k < n + 1) :
    b.outFrame k = P.ec.out (b.inFrame k) (b.ec ⟨k, hk⟩) := by
  cases k with
  | zero => rfl
  | succ k =>
    have h : k < n := by omega
    rw [Branches.outFrame, Branches.inFrame, dite_eq_left h, dite_eq_left h]

theorem Branches.inFrame_succ (b : P.Branches c) {k : ℕ} (h : k < n) :
    b.inFrame (k + 1) = (P.gate (c ⟨k, h⟩)).out (b.outFrame k) (b.gate ⟨k, h⟩) := by
  rw [Branches.inFrame, dite_eq_left h]

/-- The outcome flip of `FT(C)`: the outcome of the measurement gadget relative to the ideal
outcome `form (base ρ) measOp` on the same branch. -/
def Branches.flip (b : P.Branches c) : F2 :=
  P.meas.outcome b.ρ (b.outFrame n) b.meas + Symp.form (P.base b.ρ) P.measOp

/-! ### Fault counting -/

section Counting

omit [Fintype ι] in
theorem card_add_le_of_injective {α β S : Type*} {A : Finset α} {B : Finset β} {T : Finset S}
    (f : α ⊕ β → S) (hf : Function.Injective f) (hA : ∀ a ∈ A, f (Sum.inl a) ∈ T)
    (hB : ∀ b ∈ B, f (Sum.inr b) ∈ T) : A.card + B.card ≤ T.card := by
  have h := card_le_card_of_injOn f (s := A.disjSum B) (t := T) (fun x hx => ?_) hf.injOn
  · rwa [card_disjSum] at h
  · rcases x with a | b
    · exact hA a (inl_mem_disjSum.mp hx)
    · exact hB b (inr_mem_disjSum.mp hx)

omit [Fintype ι] in
theorem card_add_add_le_of_injective {α β γ S : Type*} {A : Finset α} {B : Finset β}
    {C : Finset γ} {T : Finset S} (f : α ⊕ β ⊕ γ → S) (hf : Function.Injective f)
    (hA : ∀ a ∈ A, f (Sum.inl a) ∈ T) (hB : ∀ b ∈ B, f (Sum.inr (Sum.inl b)) ∈ T)
    (hC : ∀ x ∈ C, f (Sum.inr (Sum.inr x)) ∈ T) : A.card + B.card + C.card ≤ T.card := by
  have h := card_le_card_of_injOn f (s := A.disjSum (B.disjSum C)) (t := T) (fun x hx => ?_)
    hf.injOn
  · rw [card_disjSum, card_disjSum] at h
    omega
  · rcases x with a | b | x
    · exact hA a (inl_mem_disjSum.mp hx)
    · exact hB b (inl_mem_disjSum.mp (inr_mem_disjSum.mp hx))
    · exact hC x (inr_mem_disjSum.mp (inr_mem_disjSum.mp hx))

variable {Φ : Finset (𝕊)}

/-- The faults of a good preparation exRec, truncated or not, number at most `t`. -/
theorem prep_faults_le {b : P.Branches c} (hb : b.Confined Φ)
    (hgood : (⟨0, by omega⟩ : Fin (n + 2)) ∉ bad t Φ) :
    P.prep.faults b.prep + (if flag t Φ 1 = true then 0 else P.ec.faults (b.ec 0)) ≤ t := by
  rw [mem_bad_iff] at hgood
  have hcut : cutOf t Φ (⟨0, by omega⟩ : Fin (n + 2)) = flag t Φ 1 := rfl
  rw [hcut] at hgood
  have hp := P.prepLoc.faults_le b.prep
  by_cases hf : flag t Φ 1 = true
  · rw [ite_eq_left hf]
    have : (P.prepLoc.supp b.prep).card ≤ (faultsIn Φ ⟨0, by omega⟩ (flag t Φ 1)).card :=
      card_le_card_of_injOn (fun a => (Site.prep a : 𝕊)) (fun a ha => mem_filter.mpr
        ⟨hb.1 a ha, by simp⟩) (Site.prep_injective.injOn)
    omega
  · rw [ite_eq_right hf]
    have he := P.ecLoc.faults_le (b.ec 0)
    have : (P.prepLoc.supp b.prep).card + (P.ecLoc.supp (b.ec 0)).card ≤
        (faultsIn Φ ⟨0, by omega⟩ (flag t Φ 1)).card := by
      refine card_add_le_of_injective (Sum.elim (fun a => (Site.prep a : 𝕊))
        (fun a => (Site.ec 0 a : 𝕊))) ?_ (fun a ha => mem_filter.mpr ⟨hb.1 a ha, by simp⟩)
        (fun a ha => mem_filter.mpr ⟨hb.2.1 0 a ha, ?_⟩)
      · exact Site.prep_injective.sumElim (Site.ec_injective 0) fun a a' h => by
          simp [Site.prep, Site.ec] at h
      · simp only [Sum.elim_inr]
        rw [inExRec_ec]
        simp only [Bool.not_eq_true] at hf
        exact Or.inr ⟨rfl, hf⟩
    omega

/-- The faults of a good gate exRec, truncated or not, number at most `t`. -/
theorem gate_faults_le {b : P.Branches c} (hb : b.Confined Φ) {k : ℕ} (hk : k < n)
    (hgood : (⟨k + 1, by omega⟩ : Fin (n + 2)) ∉ bad t Φ) :
    P.ec.faults (b.ec ⟨k, by omega⟩) + (P.gate (c ⟨k, hk⟩)).faults (b.gate ⟨k, hk⟩) +
      (if flag t Φ (k + 2) = true then 0 else P.ec.faults (b.ec ⟨k + 1, by omega⟩)) ≤ t := by
  rw [mem_bad_iff] at hgood
  have hcut : cutOf t Φ (⟨k + 1, by omega⟩ : Fin (n + 2)) = flag t Φ (k + 2) := rfl
  rw [hcut] at hgood
  have h1 := P.ecLoc.faults_le (b.ec ⟨k, by omega⟩)
  have h2 := (P.gateLoc (c ⟨k, hk⟩)).faults_le (b.gate ⟨k, hk⟩)
  have hlead : ∀ a ∈ P.ecLoc.supp (b.ec ⟨k, by omega⟩),
      (Site.ec ⟨k, by omega⟩ a : 𝕊) ∈ faultsIn Φ ⟨k + 1, by omega⟩ (flag t Φ (k + 2)) :=
    fun a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, by rw [inExRec_ec]; exact Or.inl rfl⟩
  have hgate : ∀ a ∈ (P.gateLoc (c ⟨k, hk⟩)).supp (b.gate ⟨k, hk⟩),
      (Site.gate (Lg := fun i => Lg (c i)) ⟨k, hk⟩ a : 𝕊) ∈
        faultsIn Φ ⟨k + 1, by omega⟩ (flag t Φ (k + 2)) :=
    fun a ha => mem_filter.mpr ⟨hb.2.2.1 _ a ha, by rw [inExRec_gate]⟩
  by_cases hf : flag t Φ (k + 2) = true
  · rw [ite_eq_left hf]
    have : (P.ecLoc.supp (b.ec ⟨k, by omega⟩)).card +
        ((P.gateLoc (c ⟨k, hk⟩)).supp (b.gate ⟨k, hk⟩)).card ≤
          (faultsIn Φ ⟨k + 1, by omega⟩ (flag t Φ (k + 2))).card := by
      refine card_add_le_of_injective (Sum.elim (fun a => (Site.ec ⟨k, by omega⟩ a : 𝕊))
        (fun a => (Site.gate (Lg := fun i => Lg (c i)) ⟨k, hk⟩ a : 𝕊))) ?_ hlead hgate
      exact (Site.ec_injective _).sumElim (Site.gate_injective (Lg := fun i => Lg (c i)) _)
        fun a a' h => by
        simp [Site.gate, Site.ec] at h
    omega
  · rw [ite_eq_right hf]
    have h3 := P.ecLoc.faults_le (b.ec ⟨k + 1, by omega⟩)
    have : (P.ecLoc.supp (b.ec ⟨k, by omega⟩)).card +
        ((P.gateLoc (c ⟨k, hk⟩)).supp (b.gate ⟨k, hk⟩)).card +
          (P.ecLoc.supp (b.ec ⟨k + 1, by omega⟩)).card ≤
            (faultsIn Φ ⟨k + 1, by omega⟩ (flag t Φ (k + 2))).card := by
      refine card_add_add_le_of_injective (Sum.elim
        (fun a => (Site.ec ⟨k, by omega⟩ a : 𝕊)) (Sum.elim
          (fun a => (Site.gate (Lg := fun i => Lg (c i)) ⟨k, hk⟩ a : 𝕊))
          (fun a => (Site.ec ⟨k + 1, by omega⟩ a : 𝕊)))) ?_ hlead hgate
        (fun a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, ?_⟩)
      · refine (Site.ec_injective _).sumElim
          ((Site.gate_injective (Lg := fun i => Lg (c i)) _).sumElim
          (Site.ec_injective _) fun a a' h => by simp [Site.gate, Site.ec] at h) ?_
        rintro a (a' | a') h <;> simp [Site.gate, Site.ec] at h
      · simp only [Sum.elim_inr]
        rw [inExRec_ec]
        simp only [Bool.not_eq_true] at hf
        exact Or.inr ⟨rfl, hf⟩
    omega

/-- The faults of a good measurement exRec number at most `t`. -/
theorem meas_faults_le {b : P.Branches c} (hb : b.Confined Φ)
    (hgood : Fin.last (n + 1) ∉ bad t Φ) :
    P.ec.faults (b.ec (Fin.last n)) + P.meas.faults b.meas ≤ t := by
  rw [mem_bad_iff] at hgood
  have h1 := P.ecLoc.faults_le (b.ec (Fin.last n))
  have h2 := P.measLoc.faults_le b.meas
  have : (P.ecLoc.supp (b.ec (Fin.last n))).card + (P.measLoc.supp b.meas).card ≤
      (faultsIn Φ (Fin.last (n + 1)) (cutOf t Φ (Fin.last (n + 1)))).card := by
    refine card_add_le_of_injective (Sum.elim (fun a => (Site.ec (Fin.last n) a : 𝕊))
      (fun a => (Site.meas a : 𝕊))) ?_
      (fun a ha => mem_filter.mpr ⟨hb.2.1 _ a ha, by
        simp only [Sum.elim_inl]
        rw [inExRec_ec]
        exact Or.inl (by simp)⟩)
      (fun a ha => mem_filter.mpr ⟨hb.2.2.2 a ha, by
        simp only [Sum.elim_inr]
        rw [inExRec_meas]
        simp⟩)
    exact (Site.ec_injective _).sumElim Site.meas_injective fun a a' h => by
      simp [Site.meas, Site.ec] at h
  omega

end Counting

/-! ### Lemma 14.5 -/

section Lemma145

variable (Bad : Fin (n + 2) → Bool → Finset (𝕊) → Prop) [∀ j cut S, Decidable (Bad j cut S)]

/-- The logical frame carried by the link `k` in the proof of Lemma 14.5, for Procedure 14.1 with
the criterion `Bad`: the ideal decoder applied after the EC gadget of the link, or before it when
the exRec of the consumer `k + 1` is bad (then the EC belongs to that exRec and the exRec of `k` is
truncated). -/
noncomputable def logicalBy (Φ : Finset (𝕊)) (b : P.Branches c) (k : ℕ) : Symp ι F2 :=
  if flagBy Bad Φ (k + 1) = true then vDec V (b.inFrame k) else vDec V (b.outFrame k)

/-- The faults of the logical circuit read off a branch of `FT(C)`: at a bad exRec the logical
frame the exRec actually produces, at a bad measurement exRec the actual flip. -/
noncomputable def logicalFaultsBy (Φ : Finset (𝕊)) (b : P.Branches c) : LogicalFaults V n where
  frame j := logicalBy Bad Φ b j.val
  frame_mem j := by
    unfold logicalBy
    split_ifs <;> exact vDec_mem_dual V _
  bit := b.flip

/-- **What the good exRecs provide in Lemma 14.5**: each exRec that Procedure 14.1 (with the
criterion `Bad`) does not mark bad is correct, truncated or not as Procedure 14.1 decides
(Definitions 14.5 and 14.6): the preparation exRec yields a logical frame of the target, a gate
exRec acts as the ideal gate on the decoded frame, and the measurement exRec yields the ideal
outcome of the decoded frame. For the criterion of Definition 14.4 this is Theorem 14.1
(`goodCorrect_count`); for malignant sets it is Definition 14.7. -/
structure GoodCorrect (Φ : Finset (𝕊)) (b : P.Branches c) : Prop where
  prep : (⟨0, by omega⟩ : Fin (n + 2)) ∉ badBy Bad Φ → logicalBy Bad Φ b 0 ∈ P.prepTarget
  gate : ∀ k (hk : k < n), (⟨k + 1, by omega⟩ : Fin (n + 2)) ∉ badBy Bad Φ →
    logicalBy Bad Φ b (k + 1) + P.act (c ⟨k, hk⟩) (vDec V (b.outFrame k)) ∈ V
  meas : Fin.last (n + 1) ∉ badBy Bad Φ → b.flip = Symp.form (vDec V (b.outFrame n)) P.measOp

variable {Bad}

/-- **The invariant of Lemma 14.5.** Along the circuit, the logical frame of `FT(C)` agrees with
the frame of the noisy logical circuit up to the image of an element of the target stabilizer
space (a logical frame acting trivially on the ideal state) and an element of `V`. -/
theorem invariantBy {Φ : Finset (𝕊)} {b : P.Branches c} (hok : P.GoodCorrect Bad Φ b) :
    ∀ k, k ≤ n → ∃ τ ∈ P.prepTarget,
      logicalBy Bad Φ b k + P.logFrame c (badBy Bad Φ) (logicalFaultsBy Bad Φ b) k +
        P.compAct c k τ ∈ V := by
  intro k
  induction k with
  | zero =>
    intro _
    by_cases h0 : (⟨0, by omega⟩ : Fin (n + 2)) ∈ badBy Bad Φ
    · refine ⟨0, P.prepTarget.zero_mem, ?_⟩
      rw [logFrame, ite_eq_left h0, map_zero, add_zero]
      change logicalBy Bad Φ b 0 + logicalBy Bad Φ b 0 ∈ V
      rw [f2_add_self]
      exact V.zero_mem
    · refine ⟨logicalBy Bad Φ b 0, hok.prep h0, ?_⟩
      rw [logFrame, ite_eq_right h0, add_zero, compAct_zero, f2_add_self]
      exact V.zero_mem
  | succ k ih =>
    intro hk
    have hkn : k < n := by omega
    obtain ⟨τ, hτ, hinv⟩ := ih (by omega)
    by_cases hbad : (⟨k + 1, by omega⟩ : Fin (n + 2)) ∈ badBy Bad Φ
    · refine ⟨0, P.prepTarget.zero_mem, ?_⟩
      rw [logFrame, dite_eq_left hkn, ite_eq_left hbad, map_zero, add_zero]
      change logicalBy Bad Φ b (k + 1) + logicalBy Bad Φ b (k + 1) ∈ V
      rw [f2_add_self]
      exact V.zero_mem
    · have hflag : flagBy Bad Φ (k + 1) = false := by
        rw [mem_badBy_iff_flagBy] at hbad
        simpa using hbad
      have hlk : logicalBy Bad Φ b k = vDec V (b.outFrame k) := by
        rw [logicalBy, hflag]
        rfl
      have hcorr : logicalBy Bad Φ b (k + 1) + P.act (c ⟨k, hkn⟩) (logicalBy Bad Φ b k) ∈ V := by
        rw [hlk]
        exact hok.gate k hkn hbad
      refine ⟨τ, hτ, ?_⟩
      rw [logFrame, dite_eq_left hkn, ite_eq_right hbad, compAct_succ P c hkn]
      have hmap := (P.act_frame (c ⟨k, hkn⟩)).map_mem _ hinv
      rw [map_add, map_add] at hmap
      have : logicalBy Bad Φ b (k + 1) +
          P.act (c ⟨k, hkn⟩) (P.logFrame c (badBy Bad Φ) (logicalFaultsBy Bad Φ b) k) +
          P.act (c ⟨k, hkn⟩) (P.compAct c k τ) =
          (logicalBy Bad Φ b (k + 1) + P.act (c ⟨k, hkn⟩) (logicalBy Bad Φ b k)) +
            (P.act (c ⟨k, hkn⟩) (logicalBy Bad Φ b k) +
              P.act (c ⟨k, hkn⟩) (P.logFrame c (badBy Bad Φ) (logicalFaultsBy Bad Φ b) k) +
              P.act (c ⟨k, hkn⟩) (P.compAct c k τ)) := by f2_abel
      rw [this]
      exact V.add_mem hcorr hmap

/-- **Lemma 14.5** (Gottesman, p. 266) for one-block circuits in the Pauli-frame model, for
Procedure 14.1 with any criterion whose good exRecs are correct. Let the ideal outcome of `C` be
deterministic. For every fault path `Φ` of `FT(C)` and every branch of `FT(C)`, the noisy logical
circuit `C` in which the locations whose exRecs are bad are replaced by faulty locations, and all
other locations are ideal, has the same outcome flip. The faults of the logical circuit are read
off the branch (`logicalFaultsBy`): this is the replacement of bad exRecs by noisy locations of
Section 14.4.3, and the good exRecs are removed by their correctness. -/
theorem exists_logFlip_eqBy (hdet : P.IsDeterministic c) {Φ : Finset (𝕊)} {b : P.Branches c}
    (hok : P.GoodCorrect Bad Φ b) :
    ∃ o : LogicalFaults V n, P.logFlip c (badBy Bad Φ) o = b.flip := by
  refine ⟨logicalFaultsBy Bad Φ b, ?_⟩
  unfold logFlip
  split_ifs with hlast
  · rfl
  · obtain ⟨τ, hτ, hinv⟩ := invariantBy hok n le_rfl
    have hflag : flagBy Bad Φ (n + 1) = false := by
      simpa [mem_badBy_iff_flagBy] using hlast
    have hln : logicalBy Bad Φ b n = vDec V (b.outFrame n) := by
      rw [logicalBy, hflag]
      rfl
    rw [hok.meas hlast, ← hln]
    have h0 := Symp.mem_dual'.mp P.measOp_mem _ hinv
    rw [map_add, map_add] at h0
    have hd : Symp.form P.measOp (P.compAct c n τ) = 0 := by
      rw [Symp.form_comm]
      exact hdet τ hτ
    rw [hd, add_zero] at h0
    rw [Symp.form_comm, Symp.form_comm (logicalBy Bad Φ b n), ← sub_eq_zero, f2_sub, add_comm]
    exact h0

end Lemma145

/-- **Theorem 14.1 inside `FT(C)`**: with the criterion of Definition 14.4, every exRec that
Procedure 14.1 does not mark bad has at most `t` faults, hence is correct. -/
theorem goodCorrect_count {Φ : Finset (𝕊)} {b : P.Branches c} (hb : b.Confined Φ) :
    P.GoodCorrect (countBad t) Φ b := by
  have hD := P.decoderSpec
  refine ⟨fun h0 => ?_, fun k hkn hbad => ?_, fun hlast => ?_⟩
  · have hcount := prep_faults_le hb h0
    unfold logicalBy
    split_ifs with hf
    · rw [ite_eq_left hf] at hcount
      exact PrepGadget.truncCorrect_of_good hD P.hat_le_prepTarget P.prepTarget_le_dual
        P.prep_ppp P.prep_pcp (by omega)
    · rw [ite_eq_right hf] at hcount
      exact PrepGadget.exRecCorrect_of_good (φ := (b.prep, b.ec 0)) hD P.hat_le_prepTarget
        P.prepTarget_le_dual P.prep_ppp P.prep_pcp P.ec_ftec hcount
  · have hcount := gate_faults_le hb hkn hbad
    have hout := b.outFrame_eq (k := k) (by omega)
    rw [hout]
    unfold logicalBy
    split_ifs with hf
    · rw [ite_eq_left hf] at hcount
      rw [b.inFrame_succ hkn, hout]
      exact GateGadget.truncCorrect_of_good (φ := (b.ec ⟨k, by omega⟩, b.gate ⟨k, hkn⟩)) hD
        P.ec_ftec (P.gate_ft _) (P.act_frame _) (by exact hcount) (b.inFrame k)
    · rw [ite_eq_right hf] at hcount
      rw [Branches.outFrame, dite_eq_left hkn, hout]
      exact GateGadget.exRecCorrect_of_good
        (φ := (b.ec ⟨k, by omega⟩, b.gate ⟨k, hkn⟩, b.ec ⟨k + 1, by omega⟩)) hD P.ec_ftec
        (P.gate_ft _) (P.act_frame _) P.ec_ftec (by exact hcount) (b.inFrame k)
  · have hcount := meas_faults_le hb hlast
    have hmeas := MeasGadget.exRecCorrect_of_good (φ := (b.ec (Fin.last n), b.meas)) hD P.ec_ftec
      P.meas_mcp (fun ρ l l' h => form_ideal_congr P.measOp_mem P.base ρ l l' h) b.ρ
      (by exact hcount) (b.inFrame n)
    have hout := b.outFrame_eq (k := n) (by omega)
    rw [Branches.flip, hout]
    change P.meas.outcome b.ρ (P.ec.out (b.inFrame n) (b.ec (Fin.last n))) b.meas + _ = _
    rw [show P.meas.outcome b.ρ (P.ec.out (b.inFrame n) (b.ec (Fin.last n))) b.meas =
      Symp.form (P.base b.ρ + vDec V (P.ec.out (b.inFrame n) (b.ec (Fin.last n)))) P.measOp
      from hmeas]
    rw [map_add, LinearMap.add_apply, add_comm, ← add_assoc, f2_add_self, zero_add]
    rfl

/-- **Lemma 14.5** (Gottesman, p. 266) for one-block circuits in the Pauli-frame model, with the
bad exRecs of Definition 14.4. Let the ideal outcome of `C` be deterministic. For every fault path
`Φ` of `FT(C)` and every branch of `FT(C)` confined to `Φ`, the noisy logical circuit `C` in which
the locations whose exRecs are bad (Procedure 14.1) are replaced by faulty locations, and all other
locations are ideal, has the same outcome flip. -/
theorem exists_logFlip_eq (hdet : P.IsDeterministic c) {Φ : Finset (𝕊)}
    {b : P.Branches c} (hb : b.Confined Φ) :
    ∃ o : LogicalFaults V n, P.logFlip c (bad t Φ) o = b.flip :=
  exists_logFlip_eqBy hdet (goodCorrect_count hb)

/-- **Theorem 14.2** (Gottesman, p. 253) for one-block circuits in the Pauli-frame model: if every
exRec of `FT(C)` contains at most `t` faults of the fault path, the outcome is the ideal one. -/
theorem flip_eq_zero_of_good (hdet : P.IsDeterministic c) {Φ : Finset (𝕊)}
    {b : P.Branches c} (hb : b.Confined Φ) (hgood : ∀ j, (faultsIn Φ j false).card ≤ t) :
    b.flip = 0 := by
  obtain ⟨o, ho⟩ := exists_logFlip_eq hdet hb
  rw [← ho, bad_eq_empty_of_faultsIn hgood, logFlip_empty]

variable (P c)

/-- **The noisy fault-tolerant simulation `FT(C)`** (Definition 10.6) in the Pauli-frame model, as
a `NoisyCircuit`: a realization confined to the fault path `Φ` is a branch of `FT(C)` confined to
`Φ`, and its outcome is the outcome flip. A realization without faults has the ideal outcome by
Theorem 14.2. -/
noncomputable def ftCircuit (hdet : P.IsDeterministic c) : NoisyCircuit (𝕊) F2 where
  Real Φ := {b : P.Branches c // b.Confined Φ}
  out b := pointDist b.val.flip
  ideal := pointDist 0
  isProbDist_out _ := isProbDist_pointDist _
  isProbDist_ideal := isProbDist_pointDist _
  out_empty b := by
    change pointDist b.val.flip = pointDist 0
    rw [flip_eq_zero_of_good hdet b.property fun j => by simp [faultsIn]]

variable [Fintype Le] [Fintype Lp] [Fintype Lm] [∀ g, Fintype (Lg g)]

/-- **Level reduction for one-block circuits** (Gottesman, Lemma 14.5 and Theorem 14.6, with the
malignant sets of the location `j` all sets of `t + 1` locations of its exRec): an instance of the
library's interface `LevelReduction` between the noisy `FT(C)` and the noisy logical circuit `C`,
derived from the generic gadget properties of a located protocol. -/
noncomputable def levelReduction (hdet : P.IsDeterministic c) :
    LevelReduction (P.ftCircuit c hdet) (P.logCircuit c) where
  bad := bad t
  malignant j := (exRec j false).powersetCard (t + 1)
  sim r := by
    obtain ⟨o, ho⟩ := exists_logFlip_eq hdet r.property
    exact ⟨o, by change pointDist _ = pointDist _; rw [ho]⟩
  exists_disjoint_witness Φ := exists_disjoint_witness_full Φ

omit [Fintype ι] in
theorem card_exRec_le_of_exRecSizeLE {A : ℕ} (hA : ExRecSizeLE Le Lp Lm Lg A) (j : Fin (n + 2))
    (cut : Bool) : (exRec (Le := Le) (Lp := Lp) (Lm := Lm) (Lg := fun i => Lg (c i)) j cut).card
      ≤ A :=
  card_exRec_le j cut hA.1 (fun i => hA.2.1 (c i)) hA.2.2

/-- **Theorem 14.6** (Gottesman, p. 267, eq. (14.42)): noise `ν` on `FT(C)` is simulated by the
noise `reduce ν` on `C`, whose rate at the location `j` is the sum, over the sets `S` of `t + 1`
locations of the exRec of `j`, of `∏_{l ∈ S} p_l`. -/
theorem reduce_rate (hdet : P.IsDeterministic c) [DecidableEq Le] [DecidableEq Lp]
    [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] {I : Type*} [Fintype I]
    (ν : AdvNoise (P.ftCircuit c hdet) I) (j : Fin (n + 2)) :
    ((P.levelReduction c hdet).reduce ν).out = ν.out ∧
      ((P.levelReduction c hdet).reduce ν).rate j =
        ∑ S ∈ (exRec (Lg := fun i => Lg (c i)) j false).powersetCard (t + 1), ∏ l ∈ S, ν.rate l :=
  ⟨(P.levelReduction c hdet).reduce_out ν, rfl⟩

/-- **Level reduction with uniform rates** (Gottesman, eq. (14.49)): noise of rate at most `q`
on `FT(C)` is simulated by noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`, when the
exRecs have at most `A` locations. -/
theorem levelReduces (hdet : P.IsDeterministic c) [DecidableEq Le] [DecidableEq Lp]
    [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] (I : Type*) [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg A) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (P.ftCircuit c hdet) (P.logCircuit c) q (A.choose (t + 1) * q ^ (t + 1)) :=
  (P.levelReduction c hdet).levelReduces_choose (fun j => exRec j false) (fun _ => subset_rfl)
    (fun j => card_exRec_le_of_exRecSizeLE c hA j false) hq

/-- **One level of fault tolerance**: under noise of rate at most `q` on `FT(C)`, the outcome
flip is `0` except with probability at most `(n + 2) * A.choose (t + 1) * q ^ (t + 1)`, where
`n + 2` is the number of locations of `C` (Gottesman, Section 14.6.2, eqs. (14.49) and (14.59)
for one level). -/
theorem totalVariationDistance_out_le (hdet : P.IsDeterministic c) [DecidableEq Le] [DecidableEq Lp]
    [DecidableEq Lm] [∀ g, DecidableEq (Lg g)] {I : Type*} [Fintype I] {A : ℕ}
    (hA : ExRecSizeLE Le Lp Lm Lg A) {q : ℝ} (hq : 0 ≤ q) (ν : AdvNoise (P.ftCircuit c hdet) I)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) * (A.choose (t + 1) * q ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := P.levelReduces c hdet I hA hq ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  simpa [logCircuit] using h

end LocatedProtocol

end PauliFrame
