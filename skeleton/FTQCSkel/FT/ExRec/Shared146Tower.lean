/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.ExRec.Shared146
import FTQCSkel.FT.ExRec.Shared146KitFTE
import FTQCLean.FT.Generic.KitProtocol

/-!
# Theorem 14.7 with an environment shared by the gadgets of all levels

Gottesman's Theorems 14.6 and 14.7 are stated for the noise of Definition 14.1, in which the
faulty locations interact with one persistent environment. With an environment shared by the
EC gadgets of different blocks, Lemma 14.5 fails (`FTQCSkel.FT.ExRec.Env146Order`). This file
proves the threshold theorem for the noise in which one environment is shared by the gadget
locations of all the levels of concatenation, while an EC gadget of any level reaches the
environments of the physical systems of its own block only.

The shared environment is the family of environment blocks of the level `0`, with all their
physical systems at the higher levels (`SegLevel.addEnv`). At the level `0` it is reached by
the locations of a set `T`; at the level `k + 1` by the locations of the gadgets of the
locations that reach it at the level `k`, that is by every location that is in no EC gadget of
any level.

## Main definitions and statements

* `toleratesRate_envTower`: a tower of levels with environment blocks, fault tolerant inside
  the realizations of the class, tolerates every rate below the threshold of eq. (14.61).
* `Kit.ESpec`, `Kit.eft`, `Kit.elevel`, `Kit.envLvl`: the circuits over an alphabet with
  environment blocks, and the tower compiled from a kit.
* `Kit.toleratesRate_shared`: **Theorem 14.7** for a fault-tolerant kit and the noise with an
  environment shared by the gadget locations of all levels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 14.1, Lemma 14.5, Theorems 14.6, 14.7, eq. (14.61).
-/

open Finset

namespace HilbertMB

open HilbertStrip Compile

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg W Rb : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, DecidableEq (Lk k)] [∀ k, Fintype (Le k)]
  [∀ k, DecidableEq (Le k)] [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]
  [∀ k, Fintype (W k)] [∀ k, DecidableEq (W k)] [∀ k, Fintype (Rb k)] [∀ k, DecidableEq (Rb k)]
  [∀ k, Nonempty (B (k + 1))]

-- SKEL unit=g14.s6_tower size=M route=as toleratesRate_decTower_minMal, with envLevelReduction
/-- **Theorem 14.7 for towers with environment blocks** (Gottesman, Theorem 14.7, p. 273, with
Theorem 14.6 for an environment shared by the gadgets). Let `C k` be circuits laid out in
blocks `Λ k`, each `C (k + 1)` compiled from `C k` by gadgets (`SegLevel`), with environment
blocks `En k` whose physical systems are the environment blocks of the next level, the gadgets
being fault tolerant for a code correcting `t ≥ 1` errors inside the realizations that reach
the environment blocks through their environments only. If the exRec of every location of
every level contains at most `A` locations of the compiled circuit, the tower tolerates, for
the noise with block-local faults reaching the environment blocks through their environments
only, every rate below the threshold of eq. (14.61) for the numbers `A.choose r`. -/
theorem toleratesRate_envTower (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) (En : ∀ k, Finset (B k))
    (H : ∀ k, SegLevel (C k) (Λ k) (C (k + 1)) (Λ (k + 1)).blk (W k) (Le k) (Lg k) (Rb k))
    (hEn : ∀ k, (H k).envSys (En k) = En (k + 1)) {t : ℕ} (ht : 1 ≤ t)
    (hft : ∀ k, (H k).IsFTE t (En k)) (hlay : ∀ k, (H k).IsEnvLayout (En k)) {A : ℕ}
    (hA : ∀ k j, #(univ.filter fun x =>
      (Λ k).W.inExRec (Le := Le k) (Lg := fun _ => Lg k) j (fun _ => false) ((H k).e x) = true)
        ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => (A.choose r : ℝ)) t A) :
    ToleratesRate I (fun k => (C k).noisyEnvAny (Λ k).blk (En k)) p := by
  sorry

end Tower

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

/-- **A circuit over the alphabet `A` with environment blocks**: a circuit, environment blocks
`X` in the state `φ`, and the set `T` of its locations that may reach the environment blocks. -/
structure ESpec (A : Alphabet Lb) (Out : Type) where
  /-- The circuit. -/
  spec : KSpec A Out
  /-- The environment blocks. -/
  X : Type
  [fX : Fintype X]
  [dX : DecidableEq X]
  /-- The state of the environment blocks. -/
  φ : (X → Lb) → ℂ
  hφ : star φ ⬝ᵥ φ = 1
  /-- The locations that may reach the environment blocks. -/
  T : Finset (Fin (spec.n + 2))

attribute [instance] ESpec.fX ESpec.dX

namespace ESpec

variable {A : Alphabet Lb} {Out : Type} (e : ESpec A Out)

/-- The circuit with its environment blocks. -/
noncomputable def circ : CMCircuit e.spec.n (e.spec.B ⊕ e.X → Lb) e.spec.M Out :=
  e.spec.circ.cm.addEnv e.X e.φ e.hφ

/-- The layout with the links of the environment blocks. -/
def layout :
    Layout e.spec.n (e.spec.B ⊕ e.X) (Layout.ULink e.spec.circ.blk ⊕ EnvLink e.T e.X) :=
  e.spec.circ.layout.addEnv e.X e.T

end ESpec

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  (K : Kit A W Sc Rb) {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

/-- **The simulation of a circuit with environment blocks**: the circuit compiled from the
kit, with the physical systems of the environment blocks in the encoded state, reached by the
locations of the gadgets of the locations that reach the environment blocks. -/
noncomputable def eft (e : ESpec A Out) : ESpec A Out where
  spec := K.ftSpec e.spec
  X := e.X × W
  φ := encEnv K.code e.X e.φ
  hφ := encEnv_norm K.code e.hφ
  T := gadT (K.ce e.spec.circ) e.T

/-- The level `k` of concatenation of a circuit with environment blocks. -/
noncomputable def elevel (e : ESpec A Out) : ℕ → ESpec A Out
  | 0 => e
  | k + 1 => K.eft (elevel e k)

omit [Inhabited Lb] [Fintype Out] [DecidableEq Out] in
/-- The level `k + 1` is the simulation of the level `k`. -/
theorem elevel_succ (e : ESpec A Out) (k : ℕ) : K.elevel e (k + 1) = K.eft (K.elevel e k) :=
  rfl

/-- **The simulation of a circuit with environment blocks is a level with environment
blocks.** -/
noncomputable def envLvl (e : ESpec A Out) :
    SegLevel e.circ e.layout (K.eft e).circ (K.eft e).layout.blk W (Fin (K.ne + 2))
      (Fin K.glen) Rb :=
  (K.level e.spec.circ).addEnv e.X e.φ e.hφ e.T

/-- **Theorem 14.7 for a fault-tolerant kit, with an environment shared by the gadget
locations of all levels** (Gottesman, Theorem 14.7, p. 274, with the noise of Definition 14.1
for an environment that the EC gadgets of different blocks do not share). For a kit of gadgets
over a gate alphabet, fault tolerant for a code correcting `t ≥ 1` errors (`Kit.IsFT`), with
gadgets of at most `glen` locations on at most `amax` blocks and an EC gadget of `ne + 2`
locations, let the circuit of the level `0` have environment blocks reached by its locations
of `T`. Every tower of compiled circuits tolerates every rate below the threshold of
eq. (14.61) for `A = 2 * amax * (ne + 2) + glen`, for the noise in which every location acts
on its systems and their environments, and the locations in no EC gadget of any level
(at the level `0`, the locations of `T`) also on the environments of all the physical systems
of the environment blocks, one environment shared by them.

**Book erratum:** Theorems 14.6 and 14.7 with one environment for all the locations, EC
gadgets included. Lemma 14.5 then fails (`FTQCSkel.FT.ExRec.Env146Order`); here the EC gadgets
of different blocks, of every level, have separate environments. -/
theorem toleratesRate_shared (hK : K.IsFT t) (ht : 1 ≤ t) (e : ESpec A Out) (I : Type*)
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold
      (fun r => ((2 * K.amax * (K.ne + 2) + K.glen).choose r : ℝ)) t
      (2 * K.amax * (K.ne + 2) + K.glen)) :
    ToleratesRate I
      (fun k => (K.elevel e k).circ.noisyEnvAny (K.elevel e k).layout.blk
        (univ.map Function.Embedding.inr)) p := by
  have hA : ∀ (s : KSpec A Out) (j : Fin (s.n + 2)),
      #(s.circ.layout.W.exRec (Le := Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) j
        fun _ => false) ≤ 2 * K.amax * (K.ne + 2) + K.glen := fun s j => by
    have hm : ∀ j, #(s.circ.layout.blk j) ≤ K.amax := fun j => by
      change #(univ.map (s.circ.prog.pos j)) ≤ _
      rw [card_map, card_univ, Fintype.card_fin]
      exact K.ar_le _
    have h := s.circ.layout.card_exRec_le_of_card_blk (Le := Fin (K.ne + 2))
      (Lg := Fin K.glen) hm j fun _ => false
    rwa [Fintype.card_fin, Fintype.card_fin] at h
  have : ∀ k, Nonempty ((K.elevel e (k + 1)).spec.B ⊕ (K.elevel e (k + 1)).X) :=
    fun k => ⟨Sum.inl (Classical.arbitrary _)⟩
  exact toleratesRate_envTower (n := fun k => (K.elevel e k).spec.n)
    (B := fun k => (K.elevel e k).spec.B ⊕ (K.elevel e k).X) (Lb := fun _ => Lb)
    (M := fun k => (K.elevel e k).spec.M)
    (Lk := fun k => Layout.ULink (K.elevel e k).spec.circ.blk ⊕
      EnvLink (K.elevel e k).T (K.elevel e k).X)
    (Le := fun _ => Fin (K.ne + 2)) (Lg := fun _ => Fin K.glen) (W := fun _ => W)
    (Rb := fun _ => Rb) (fun k => (K.elevel e k).circ) (fun k => (K.elevel e k).layout)
    (fun _ => univ.map Function.Embedding.inr) (fun k => K.envLvl (K.elevel e k))
    (fun k => SegLevel.envSys_addEnv _ _ _ _ _) ht
    (fun k => K.isFTE_level_addEnv _ _ _ _ _ hK)
    (fun k => SegLevel.isEnvLayout_addEnv _ _ _ _ _)
    (fun k j => ((K.level _).card_filter_envE_exRec_le j).trans (hA _ j)) I hp0 hp

end Kit

end HilbertMB
