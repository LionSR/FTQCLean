/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146KitCut
import FTQCLean.FT.Generic.KitEmbed

/-!
# The levels compiled from a fault-tolerant kit are fault tolerant with environment blocks

For a kit of gadgets that is fault tolerant in the sense of Definition 10.5 for the gadgets
alone (`HilbertMB.Kit.IsFT`: in every realization of a gadget with any persistent
environment), the level compiled from the kit, extended by environment blocks
(`SegLevel.addEnv`), has fault-tolerant gadgets inside every realization that reaches the
environment blocks through their environments only (`SegLevel.IsFTE`): the gadget of a
location is a realization of the gadget alone whose environment contains the shared one.

## Main statement

* `Kit.isFTE_level_addEnv`: `K.IsFT t` gives `IsFTE t` for the level with environment blocks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, 10.10–10.18, 14.1, Section 14.4.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] (K : Kit A W Sc Rb) [Inhabited Lb]
  {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B] [DecidableEq Out]
  (C : ACircuit A n B M Out) (X : Type) [Fintype X] [DecidableEq X] (φ : (X → Lb) → ℂ)
  (hφ : star φ ⬝ᵥ φ = 1) (T : Finset (Fin (n + 2)))

-- SKEL unit=g14.s6_kfte size=L route=exists_alone_ec_env, exists_alone_gad_env; as Kit.level_ec
/-- **A fault-tolerant kit compiles every circuit into a level that is fault tolerant with
environment blocks** (Gottesman, Definitions 10.5, 10.6, with the environment of
Definition 14.1 shared by the gadgets): the gadget properties of Definitions 10.10–10.18 for
the gadgets alone, in every realization with a persistent environment, give them inside every
realization of the compiled circuit that reaches the physical systems of the environment
blocks through their environments only. -/
theorem isFTE_level_addEnv {t : ℕ} (hK : K.IsFT t) :
    ((K.level C).addEnv X φ hφ T).IsFTE t (univ.map Function.Embedding.inr) where
  ec := by
    sorry
  gad := by
    sorry

end Kit

end HilbertMB
