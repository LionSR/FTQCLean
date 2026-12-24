/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Shared146Base
import FTQCLean.FT.ExRec.ViewClass

/-!
# Environment blocks as a class of realizations

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 14.1: the faulty
locations interact with one persistent environment. `CMCircuit.EnvRealization` carries a shared
environment in a set `En` of blocks whose registers no location touches. Its realizations are the
realizations `CMCircuit.ViewRealization` with ideal locations outside the fault path and the
condition `CMCircuit.envCond` everywhere: every location acts on its blocks and their environments
only, and reaches the blocks of `En` through their environments only. The set `En` is a parameter
of the condition; for `En = ∅` the class is that of block-local noise.

## Main definitions

* `CMCircuit.envCond`: the condition of a location, given the environment blocks.
* `CMCircuit.envClass`: the class of ideal locations outside the fault path with `envCond`.

## Main statements

* `CMCircuit.envCond_mono`: fewer environment blocks give a weaker condition.
* `CMCircuit.noisyEnvAny_realizedIn`, `CMCircuit.envClass_realizedIn`: the noisy circuit with
  environment blocks is the class.
* `CMCircuit.noisyEnvAny_realizedIn_noisyViewAny`, `CMCircuit.noisyViewAny_realizedIn_noisyEnvAny`:
  it is contained in the block-local noise, and equal to it without environment blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 14.1.
-/

open Finset Matrix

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

variable (C blk) [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **The class of the noise with environment blocks `En`**: ideal locations outside the fault
path, `envCond` everywhere. -/
noncomputable def envClass (En : Finset B) : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.noisyMeets (fun i => B → i.1) (fun _ => C.idealCond _) (fun i => C.envCond blk En i.1)
    fun _ r hr => r.out_eq_ideal_of_meets hr

variable {C blk} {En : Finset B} {F : Finset (Fin (n + 2))}

/-- A realization with environment blocks as a realization of the class. -/
def AnyEnvRealization.toClass (r : C.AnyEnvRealization blk En F) : (C.envClass blk En).Real F :=
  ⟨⟨r.Eb, r.instFintype, r.instDecEq⟩, r.real.toViewRealization.toUniv,
    fun j hj m => r.real.ideal j hj m, fun j m k => ⟨r.real.loc_local j m k, r.real.reg_off j m k⟩⟩

/-- A realization of the class as a realization with environment blocks. -/
def AnyEnvRealization.ofClass (r : (C.envClass blk En).Real F) : C.AnyEnvRealization blk En F :=
  ⟨r.1.1, { r.2.val.ofMeets r.2.property with
    loc_local := fun j m k => (r.2.property.2 j m k).1
    reg_off := fun j m k => (r.2.property.2 j m k).2 }⟩

variable (C blk En)

/-- **The noise with environment blocks is the class `envClass`**: every realization is in the
class. -/
theorem noisyEnvAny_realizedIn : (C.noisyEnvAny blk En).RealizedIn (C.envClass blk En) :=
  fun _ r => ⟨AnyEnvRealization.toClass r, rfl⟩

/-- **The noise with environment blocks is the class `envClass`**: the class has no other
realization. -/
theorem envClass_realizedIn : (C.envClass blk En).RealizedIn (C.noisyEnvAny blk En) :=
  fun _ r => ⟨AnyEnvRealization.ofClass r, rfl⟩

/-- **Every statement about block-local noise holds with environment blocks.** -/
theorem noisyEnvAny_realizedIn_noisyViewAny :
    (C.noisyEnvAny blk En).RealizedIn (C.noisyViewAny blk) :=
  fun _ r => ⟨AnyEnvRealization.toAny r, rfl⟩

/-- **Without environment blocks the two classes agree**: block-local noise is noise with the
empty set of environment blocks. -/
theorem noisyViewAny_realizedIn_noisyEnvAny :
    (C.noisyViewAny blk).RealizedIn (C.noisyEnvAny blk ∅) :=
  ((C.noisyViewAny_realizedIn blk).trans (noisyMeets_mono (fun _ _ _ _ _ h => h)
    fun _ _ _ _ _ h => envCond_empty_iff.2 h)).trans (C.envClass_realizedIn blk ∅)

end CMCircuit

end HilbertStrip
