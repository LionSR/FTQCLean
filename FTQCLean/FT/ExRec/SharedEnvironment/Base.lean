/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Meas146
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass

/-!
# Theorem 14.6 with an environment shared by the gadgets: the interface

Gottesman's Definition 14.1 lets the faulty locations interact with one persistent environment.
With one environment shared by all the locations of `FT(C)`, Lemma 14.5 fails
(`FTQCLean.FT.ExRec.SharedEnvironment.Env146Order`): the faults of the EC gadgets of two blocks in
one EC layer may communicate through the environment, in an order that the pieces of Procedure 14.1
do not respect. What the argument of the book needs is that an EC gadget reaches no environment that
the faults of another block reach; the faults of the gadgets may share one.

In the framework of levels compiled from gadgets (`HilbertMB.SegLevel`) every physical system
has its own environment. A shared environment is brought in as **environment blocks**: a set
`En` of blocks of the simulated circuit, whose physical systems carry no information and whose
environments are the shared environment. A location acts on an environment block when it may
interact with the shared environment; its faults reach the environments of the systems of the
block and leave their registers alone (`HilbertMB.RegOff`). The EC gadget of a link acts on the
block of its link only (`SegLevel.fb_ec`), so it reaches the environments of the systems of its
block and nothing else; an environment block has no EC gadget (`SegLevel.IsEnvLayout.no_ec`).
The filters of the code are not asked of the environment blocks.

## Main definitions

* `HilbertMB.RegOff`: an operator on a register of blocks and their environments leaves the
  registers of the blocks of a set alone.
* `CMCircuit.envCond`: the condition of a location, given the environment blocks.
* `CMCircuit.EnvRealization`, `CMCircuit.AnyEnvRealization`, `CMCircuit.noisyEnvAny`: the
  realizations with block-local faults seeing the selected gate that reach the environment
  blocks through their environments only, as the class of `envCond` and as a `NoisyCircuit`.
* `SegLevel.envSys`: the physical systems of the environment blocks.
* `SegLevel.IsEnvLayout`: no EC gadget on an environment block; the ideal gates of the simulated
  circuit do not act on the environment blocks.
* `SegLevel.IsFTEF`, `SegLevel.IsFTE`: the gadgets are fault tolerant for a code correcting `t`
  errors, with or without fragile locations, inside every realization of the class, the filters
  being those of the blocks outside `En`;
  `SegLevel.IsFTM.isFTE`: for `En = ∅` it follows from `SegLevel.IsFTM`.
* `SegLevel.IsFTEFr`: the same in the frames of the level, the inputs of a location with fresh
  blocks passing their logical filter; `SegLevel.IsFTE.isFTEFr`: for the trivial frame it
  follows from `SegLevel.IsFTE`.
* `SegLevel.EMalAt`, `SegLevel.eMinMal`, `SegLevel.eBadMal`, `SegLevel.ECorrectBy`: malignant
  sets (Definition 14.7), bad locations and Theorem 14.1 for the realizations of the class.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.10–10.18, 14.1, 14.2–14.8, Procedure 14.1, Lemma 14.5,
Theorems 14.1, 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

/-- **The operator `M` leaves the registers of the blocks of `T` alone**: every slice of `M`
between two configurations of the environments is supported on the registers of the blocks
outside `T`. The operator may act on the environments of all the blocks. -/
def RegOff {B Lb Eb : Type} [Fintype B] [DecidableEq B]
    (M : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) (T : Finset B) : Prop :=
  ∀ ε ε' : B → Eb,
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => M (σ, ε) (τ, ε')) Tᶜ

end HilbertMB

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)

/-- **The block-local location with environment blocks `En`**: every Kraus operator acts on the
blocks of the location and their environments only, and leaves the registers of the blocks of
`En` alone. -/
def envCond (En : Finset B) (Eb : Type) : C.LocCond (B → Eb) :=
  fun j _ K _ => ∀ k, HilbertMB.IsBlockLocal (K.op k) (blk j) ∧ HilbertMB.RegOff (K.op k) En

variable {C blk}

/-- An environment block may be treated as an ordinary block. -/
theorem envCond_mono {En En' : Finset B} (h : En' ⊆ En) {Eb : Type} {j : Fin (n + 2)} {m : M}
    {K : KFam ((B → Lb) × (B → Eb))} {cl : K.idx → C.O j} (hK : C.envCond blk En Eb j m K cl) :
    C.envCond blk En' Eb j m K cl :=
  fun k => ⟨(hK k).1, fun ε ε' => ((hK k).2 ε ε').mono (compl_subset_compl.2 h)⟩

/-- Without environment blocks the condition is block-locality. -/
theorem envCond_empty_iff {Eb : Type} {j : Fin (n + 2)} {m : M}
    {K : KFam ((B → Lb) × (B → Eb))} {cl : K.idx → C.O j} :
    C.envCond blk ∅ Eb j m K cl ↔ C.blockCond blk Eb j m K cl :=
  ⟨fun h k => (h k).1, fun h k => ⟨h k, fun ε ε' => by
    rw [compl_empty]
    exact Matrix.isSupportedOn_univ _⟩⟩

variable (C blk)

/-- **A realization with block-local faults seeing the selected gate, the blocks of `En` being
environment blocks** (Gottesman, Definition 14.1): a realization `CMCircuit.ViewRealization` with
ideal locations outside `F` in which every location acts on its blocks and their environments
only, and reaches a block of `En` through its environment only (`envCond`). The environments of
the blocks of `En` are an environment shared by the locations that act on them. -/
abbrev EnvRealization (En : Finset B) (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (F : Finset (Fin (n + 2))) : Type 1 :=
  {r : C.ViewRealization (B → Eb) univ // r.Meets F (C.idealCond _) (C.envCond blk En Eb)}

/-- **A realization of the class, environment of any type.** -/
abbrev AnyEnvRealization (En : Finset B) (F : Finset (Fin (n + 2))) : Type 1 :=
  (i : FinEnv) × C.EnvRealization blk En i.1 F

variable {C blk} {En : Finset B} {F : Finset (Fin (n + 2))}

namespace EnvRealization

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- A block-local realization confined to `F` in which no location acts on the register of an
environment block, as a realization of the class. -/
def ofLocal (r : C.ViewLocalRealization blk Eb F)
    (h : ∀ j m k, HilbertMB.RegOff (r.op j (C.gate j m) k) En) : C.EnvRealization blk En Eb F :=
  ⟨r.toViewRealization.toUniv, fun j hj m => r.ideal j hj m,
    fun j m k => ⟨r.loc_local j m k, h j m k⟩⟩

/-- A realization of the class as a realization with block-local faults confined to `F`. -/
abbrev toViewLocalRealization (r : C.EnvRealization blk En Eb F) :
    C.ViewLocalRealization blk Eb F :=
  { r.val.ofMeets r.property with loc_local := fun j m k => (r.property.2 j m k).1 }

/-- A realization of the class as a realization confined to `F`. -/
abbrev toViewRealization (r : C.EnvRealization blk En Eb F) : C.ViewRealization (B → Eb) F :=
  r.toViewLocalRealization.toViewRealization

/-- No location acts on the register of an environment block. -/
theorem reg_off (r : C.EnvRealization blk En Eb F) (j : Fin (n + 2)) (m : M)
    (k : r.toViewRealization.I j) :
    HilbertMB.RegOff (r.toViewRealization.op j (C.gate j m) k) En :=
  (r.property.2 j m k).2

end EnvRealization

namespace AnyEnvRealization

/-- The environment of a block. -/
abbrev Eb (r : C.AnyEnvRealization blk En F) : Type :=
  r.1.1

/-- The realization. -/
abbrev real (r : C.AnyEnvRealization blk En F) : C.EnvRealization blk En r.Eb F :=
  r.2

/-- A realization of the class is a realization with block-local faults. -/
def toAny (r : C.AnyEnvRealization blk En F) : C.AnyViewRealization blk F :=
  ⟨r.Eb, r.real.toViewLocalRealization⟩

end AnyEnvRealization

section Noisy

variable (C blk En) [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit with block-local faults seeing the selected gate and environment blocks
`En`**, environments of any type: the class of ideal locations outside the fault path with the
condition `envCond` everywhere. For `En = ∅` this is `CMCircuit.noisyViewAny`. -/
noncomputable def noisyEnvAny : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.noisyMeets (fun i => B → i.1) (fun _ => C.idealCond _) (fun i => C.envCond blk En i.1)
    fun _ r hr => r.out_eq_ideal_of_meets hr

/-- **Every statement about block-local noise holds with environment blocks.** -/
theorem noisyEnvAny_realizedIn_noisyViewAny :
    (C.noisyEnvAny blk En).RealizedIn (C.noisyViewAny blk) :=
  fun _ r => ⟨AnyEnvRealization.toAny r, rfl⟩

/-- **Without environment blocks the two classes agree**: block-local noise is noise with the
empty set of environment blocks. -/
theorem noisyViewAny_realizedIn_noisyEnvAny :
    (C.noisyViewAny blk).RealizedIn (C.noisyEnvAny blk ∅) :=
  (C.noisyViewAny_realizedIn blk).trans (noisyMeets_mono (fun _ _ _ _ _ h => h)
    fun _ _ _ _ _ h => envCond_empty_iff.2 h)

end Noisy

end CMCircuit

end HilbertStrip

namespace HilbertMB

open HilbertStrip Compile

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

/-- The physical systems of the blocks of `En`. -/
def envSys (En : Finset B) : Finset B' :=
  univ.filter fun p => (H.eb p).1 ∈ En

/-- **The blocks of `En` are environment blocks of the level**: no EC gadget has a location on
a link of a block of `En`, the ideal instruments of the simulated circuit do not act on the
blocks of `En`, and the frames of the blocks of `En` stay the default ones (automatic for the
trivial frame). -/
structure IsEnvLayout (En : Finset B) : Prop where
  no_ec : ∀ x k, IsEC H.e x k → Λ.lblk k ∉ En
  gate_off : C.GateLocal fun j => Λ.blk j \ En
  fr_off : ∀ m, ∀ b ∈ En, H.fr m b = default := by intros; rfl

open scoped Classical in
/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors in the frames
of the level, the blocks of `En` being environment blocks, the gadget locations `frag j` being
fragile** (`SegLevel.IsFTEF` with the decoder of the frames, Section 12.5.2; Definition 10.5
with Definitions 10.10–10.18, inside every realization of the class; Section 13.5 for the
fragile locations).

* `ec` (ECRP and ECCP): `SegLevel.ECMeetsF` for the EC gadget of every link on a block outside
  `En`.
* `gad` (GPP and GCP, PPP and PCP, MCP): the Kraus operators of the gadget of `j` with `s`
  faults, in the frames before and after them, on the inputs passing the logical filter
  `H.inF j` of the fresh blocks of `j` and the filters `ρ b` of the blocks of `j` outside `En`
  whose input is filtered (`SegLevel.inBlk`: all but the fresh blocks with a raw input), with
  `ρ b = 0` on the fresh blocks and `∑ b, ρ b + s ≤ t`, act as an ideal location of `j`, branch
  by branch of the outcomes of the gadget decoded in the frames before it, with outputs passing
  the `(∑ b, ρ b + s)`-filters of the blocks outside `En` leaving `j` through a link
  (`Compile.ChanIdealL`). A preparation gadget takes no input (Definitions 10.12–10.14): its
  fresh blocks are asked to be in the state in which the input leaves them, with any syndromes
  if the input is raw. `gad` is only required of the fault paths that avoid the fragile
  locations. -/
structure IsFTEFrF (t : ℕ) (frag : Fin (n + 2) → Finset Lg) (En : Finset B) : Prop where
  ec : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb) (k : Lk),
    Λ.lblk k ∉ En → H.ECMeetsF r.toViewLocalRealization e₀ t k
  gad : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb) (j : Fin (n + 2)) (m : M')
    (ρ : B → ℕ), (∀ b ∈ Λ.blk j, Λ.Fresh j b → ρ b = 0) →
    (∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a) →
    ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j) ≤ t →
    ChanIdealL C Λ j (H.mdec m) (H.inF j)
      ((H.code.envExt (W → Eb) e₀).gFilt (H.inBlk j \ En) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j \ En)
        fun _ => ∑ b ∈ H.inBlk j \ En, ρ b + nFaults F' (gadList H.e j))
      (fun p => H.dPath r.toViewRealization e₀ (gadList H.e j) m p)
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlabF j (H.fr m))

/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors in the frames
of the level, the blocks of `En` being environment blocks**: `SegLevel.IsFTEFrF` without fragile
location. -/
def IsFTEFr (t : ℕ) (En : Finset B) : Prop :=
  H.IsFTEFrF t (fun _ => ∅) En

end SegLevel

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] (H : SegLevel C Λ C' blk' W Le Lg Rb)

open scoped Classical in
/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors, the blocks
of `En` being environment blocks** (Gottesman, Definition 10.5 with Definitions 10.10–10.18, in
the decoded coordinates of all the blocks, inside every realization of `C'` with block-local
faults seeing the selected gate that reach the systems of the blocks of `En` through their
environments only).

* `ec` (ECRP and ECCP): `SegLevel.ECMeets` for the EC gadget of every link on a block outside
  `En`.
* `gad` (GPP and GCP, PPP and PCP, MCP): the Kraus operators of the gadget of `j` with `s`
  faults, on the inputs passing the filters `ρ b` of the blocks of `j` outside `En` with
  `∑ b, ρ b + s ≤ t`, act as an ideal location of `j`, branch by branch of the outcomes of the
  gadget, with outputs passing the `(∑ b, ρ b + s)`-filters of the blocks outside `En` leaving
  `j` through a link. Nothing is asked of the state of the environment blocks.

The gadget locations `frag j` are fragile: `gad` is only required of the fault paths that avoid
them (Section 13.5; the preparation of a magic state without a fault-tolerant gadget). -/
structure IsFTEF (t : ℕ) (frag : Fin (n + 2) → Finset Lg) (En : Finset B) : Prop where
  ec : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb) (k : Lk),
    Λ.lblk k ∉ En → H.ECMeets r.toViewLocalRealization e₀ t k
  gad : ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (n' + 2))}
    (r : C'.EnvRealization blk' (H.envSys En) Eb F') (e₀ : W → Eb) (j : Fin (n + 2)) (m : M')
    (ρ : B → ℕ),
    (∀ a ∈ frag j, ∀ x ∈ F', H.e x ≠ DagExRec.Site.gad (Lg := fun _ => Lg) j a) →
    ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j) ≤ t →
    ChanIdeal C Λ j (H.mdec m) ((H.code.envExt (W → Eb) e₀).gFilt (Λ.blk j \ En) ρ)
      ((H.code.envExt (W → Eb) e₀).gFilt (Λ.outBlk j \ En)
        fun _ => ∑ b ∈ Λ.blk j \ En, ρ b + nFaults F' (gadList H.e j))
      (fun p => dconj H.code H.eb e₀ (r.toViewRealization.pOp (gadList H.e j) m p))
      (fun p => r.toViewRealization.pOut (gadList H.e j) m p) (H.dlab j)

/-- **The gadgets of the level are fault tolerant for a code correcting `t` errors, the blocks
of `En` being environment blocks**: `SegLevel.IsFTEF` without fragile location. For `En = ∅` this
is `SegLevel.IsFTM`. -/
def IsFTE (t : ℕ) (En : Finset B) : Prop :=
  H.IsFTEF t (fun _ => ∅) En

variable {H} in
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **Without environment blocks the hypothesis is that of `SegLevel.IsFTM`**: a level with
fault-tolerant gadgets is fault tolerant with no environment block. -/
theorem IsFTM.isFTE {t : ℕ} (hft : H.IsFTM t) : H.IsFTE t ∅ where
  ec r e₀ k _ := hft.ec r.toViewLocalRealization e₀ k
  gad r e₀ j m ρ _ h := by
    simp only [sdiff_empty] at h ⊢
    exact hft.gad r.toViewLocalRealization e₀ j m ρ h

open scoped Classical in
variable {H} in
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **With the trivial frame, `SegLevel.IsFTEF` gives `SegLevel.IsFTEFrF`**: the logical filter
of the fresh blocks only shrinks the inputs asked of the gadgets. -/
theorem IsFTEF.isFTEFrF {t : ℕ} {frag : Fin (n + 2) → Finset Lg} {En : Finset B}
    (h : H.IsFTEF t frag En) : H.IsFTEFrF t frag En where
  ec r e₀ k hk := (H.ecMeetsF_iff_unit _ e₀ t k).2 (h.ec r e₀ k hk)
  gad r e₀ j m ρ _ hfr hs := by
    simp only [dPath_unit, dlabF_fr_unit, inBlk_unit] at hs ⊢
    exact (h.gad r e₀ j m ρ hfr hs).chanIdealL (BlockCode.gFilt_mul_self _ _ _) _

variable {H} in
omit [Fintype Out] [Fintype M] [DecidableEq M] [Fintype M'] [DecidableEq M'] in
/-- **With the trivial frame, `SegLevel.IsFTE` gives `SegLevel.IsFTEFr`.** -/
theorem IsFTE.isFTEFr {t : ℕ} {En : Finset B} (h : H.IsFTE t En) : H.IsFTEFr t En :=
  IsFTEF.isFTEFrF h

end SegLevel

/-! ### Malignant sets for the realizations of the class -/

namespace SegLevel

variable {Out : Type} [Fintype Out] [DecidableEq Out]
  {n : ℕ} {B Lb M : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  [Fintype M] [DecidableEq M]
  {Lk : Type} [Fintype Lk] [DecidableEq Lk]
  {n' : ℕ} {B' Lb' M' : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb'] [DecidableEq Lb']
  [Fintype M'] [DecidableEq M']
  {C : CMCircuit n (B → Lb) M Out} {Λ : Layout n B Lk}
  {C' : CMCircuit n' (B' → Lb') M' Out} {blk' : Fin (n' + 2) → Finset B'}
  {W Le Lg Rb : Type} [Fintype W] [DecidableEq W] [Fintype Le] [DecidableEq Le] [Fintype Lg]
  [DecidableEq Lg] [Fintype Rb] [DecidableEq Rb] {Fr : Type} [Fintype Fr] [DecidableEq Fr]
  [Inhabited Fr] (H : SegLevel C Λ C' blk' W Le Lg Rb Fr)

variable [Nonempty B']

/-- **Theorem 14.1 for the realizations of the class**: for every fault path and every
realization reaching the environment blocks through their environments only, the rectangles of
the locations that Procedure 14.1 leaves good are correct. -/
def ECorrectBy (En : Finset B) (t : ℕ) : Prop :=
  ∀ {F' : Finset (Fin (n' + 2))} (r : C'.AnyEnvRealization blk' (H.envSys En) F')
    (j : Fin (n + 2)), j ∉ H.bad t F' → (H.decSim.dec r.toAny (H.bad t F')).CorrectAt j

/-- **Malignant sets of locations** (Gottesman, Definition 14.7) of the exRec of `j` truncated
by `cut`, for the realizations of the class: for some fault path which Procedure 14.1
truncates at `j` as `cut` and whose faults in the truncated exRec of `j` are exactly `S`, and
some realization of the class, the exRec of `j` is not correct. -/
def EMalAt (En : Finset B) (t : ℕ) (j : Fin (n + 2)) (cut : Lk → Bool)
    (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ (F' : Finset (Fin (n' + 2))) (r : C'.AnyEnvRealization blk' (H.envSys En) F'),
    Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e) j = cut ∧
    Λ.W.faultsIn (F'.map H.e) j cut = S ∧
    ¬ (H.decSim.dec r.toAny (H.bad t F')).CorrectAt j

/-- Malignant for the exRec of `j`, truncated in some way. -/
def EAnyMal (En : Finset B) (t : ℕ) (j : Fin (n + 2)) (S : Finset (Site n Lk Le Lg)) : Prop :=
  ∃ cut : Lk → Bool, H.EMalAt En t j cut S

open scoped Classical in
/-- **The minimal malignant sets** of the location `j` (Gottesman, Definition 14.7 and
eq. (14.42)) for the realizations of the class: the sets of locations of its exRec that are
malignant for the exRec, truncated in some way, and contain no smaller such set. -/
noncomputable def eMinMal (En : Finset B) (t : ℕ) (j : Fin (n + 2)) :
    Finset (Finset (Site n Lk Le Lg)) :=
  (Λ.W.exRec j fun _ => false).powerset.filter fun U =>
    H.EAnyMal En t j U ∧ ∀ U' ⊂ U, ¬ H.EAnyMal En t j U'

open scoped Classical in
/-- **The bad locations of Procedure 14.1, kept when their faults are malignant** for the
realizations of the class. -/
noncomputable def eBadMal (En : Finset B) (t : ℕ) (F' : Finset (Fin (n' + 2))) :
    Finset (Fin (n + 2)) :=
  (H.bad t F').filter fun j => H.EMalAt En t j
    (Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e) j)
    (Λ.W.faultsIn (F'.map H.e) j
      (Λ.W.cutBy (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) (F'.map H.e) j))

variable {H}

omit [Fintype Out] in
theorem mem_eMinMal {En : Finset B} {t : ℕ} {j : Fin (n + 2)}
    {U : Finset (Site n Lk Le Lg)} :
    U ∈ H.eMinMal En t j ↔ U ⊆ (Λ.W.exRec j fun _ => false) ∧ H.EAnyMal En t j U ∧
      ∀ U' ⊂ U, ¬ H.EAnyMal En t j U' := by
  classical
  unfold eMinMal
  rw [mem_filter, mem_powerset]

omit [Fintype Out] in
/-- **The exRecs that are not malignant are correct.** -/
theorem correctAt_of_notMem_eBadMal {En : Finset B} {t : ℕ} (hc : H.ECorrectBy En t)
    {F' : Finset (Fin (n' + 2))} (r : C'.AnyEnvRealization blk' (H.envSys En) F')
    {j : Fin (n + 2)} (hj : j ∉ H.eBadMal En t F') :
    (H.decSim.dec r.toAny (H.bad t F')).CorrectAt j := by
  classical
  by_contra h
  by_cases hb : j ∈ H.bad t F'
  · exact hj (mem_filter.mpr ⟨hb, F', r, rfl, rfl, h⟩)
  · exact h (hc r j hb)

omit [Fintype Out] in
/-- **Malignant sets have more than `t` locations** when the good exRecs are correct
(Theorem 14.1 rephrased). -/
theorem EMalAt.lt_card {En : Finset B} {t : ℕ} (hc : H.ECorrectBy En t) {j : Fin (n + 2)}
    {cut : Lk → Bool} {S : Finset (Site n Lk Le Lg)} (h : H.EMalAt En t j cut S) :
    t + 1 ≤ #S := by
  obtain ⟨F', r, hcut, hS, hn⟩ := h
  by_contra hlt
  refine hn (hc r j fun hj => hlt ?_)
  have h := Λ.W.mem_badBy_iff.mp hj
  rwa [hcut, hS] at h

omit [Fintype Out] in
/-- A malignant set lies in the untruncated exRec of its location. -/
theorem EMalAt.subset {En : Finset B} {t : ℕ} {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : H.EMalAt En t j cut S) :
    S ⊆ Λ.W.exRec j fun _ => false := by
  obtain ⟨F', r, -, rfl, -⟩ := h
  exact fun x hx => Λ.W.mem_exRec.mpr (Λ.W.inExRec_mono (mem_filter.mp hx).2)

omit [Fintype Out] in
/-- Every malignant set contains a minimal malignant set of the exRec. -/
theorem exists_eMinMal_subset {En : Finset B} {t : ℕ} {j : Fin (n + 2)} {cut : Lk → Bool}
    {S : Finset (Site n Lk Le Lg)} (h : H.EMalAt En t j cut S) :
    ∃ U ∈ H.eMinMal En t j, U ⊆ S := by
  obtain ⟨U, hUS, hU, hmin⟩ :=
    PauliFrame.LocatedProtocol.exists_minimal_subset (H.EAnyMal En t j) ⟨cut, h⟩
  exact ⟨U, mem_eMinMal.mpr ⟨hUS.trans h.subset, hU, hmin⟩, hUS⟩

omit [Fintype Out] in
/-- **Minimal malignant sets have more than `t` locations** when the good exRecs are correct. -/
theorem lt_card_of_mem_eMinMal {En : Finset B} {t : ℕ} (hc : H.ECorrectBy En t)
    {j : Fin (n + 2)} {U : Finset (Site n Lk Le Lg)} (hU : U ∈ H.eMinMal En t j) :
    t + 1 ≤ #U := by
  obtain ⟨cut, h⟩ := (mem_eMinMal.mp hU).2.1
  exact h.lt_card hc

omit [Fintype Out] in
/-- **Disjoint minimal malignant witnesses** (Procedure 14.1 with Definition 14.7): the
locations of `eBadMal` have pairwise disjoint witnesses in the fault path, each the preimage of
a minimal malignant set of its location. -/
theorem exists_disjoint_witness_eMinMal (H : SegLevel C Λ C' blk' W Le Lg Rb Fr) (En : Finset B)
    (t : ℕ) (F' : Finset (Fin (n' + 2))) :
    ∃ g : Fin (n + 2) → Finset (Fin (n' + 2)),
      (∀ j ∈ H.eBadMal En t F', g j ∈ H.decSim.pre (H.eMinMal En t j) ∧ g j ⊆ F') ∧
      ∀ j ∈ H.eBadMal En t F', ∀ j' ∈ H.eBadMal En t F', j ≠ j' → Disjoint (g j) (g j') := by
  classical
  exact H.decSim.exists_disjoint_pullback F' (filter_subset _ _) fun j hj =>
    exists_eMinMal_subset (mem_filter.mp hj).2

end SegLevel

end HilbertMB
