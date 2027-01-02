/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Shared146
import FTQCLean.FT.ExRec.SharedEnvironment.KitFTE
import FTQCLean.FT.Generic.Kit.Protocol
import FTQCLean.FT.Generic.Kit.UnivFrag

/-!
# Theorem 14.7 with an environment shared by the gadgets of all levels

Gottesman's Theorems 14.6 and 14.7 are stated for the noise of Definition 14.1, in which the
faulty locations interact with one persistent environment. With an environment shared by the
EC gadgets of different blocks, Lemma 14.5 fails
(`FTQCLean.FT.ExRec.SharedEnvironment.Env146Order`). This file proves the threshold theorem for the
noise in which one environment is shared by the gadget locations of all the levels of concatenation,
while an EC gadget of any level reaches the environments of the physical systems of its own block
only.

The shared environment is the family of environment blocks of the level `0`, with all their
physical systems at the higher levels (`SegLevel.addEnv`). At the level `0` it is reached by
the locations of a set `T`; at the level `k + 1` by the locations of the gadgets of the
locations that reach it at the level `k`, that is by every location that is in no EC gadget of
any level.

## Main definitions and statements

* `toleratesRate_envTowerFr`: a tower of levels with environment blocks and frames, fault
  tolerant in their frames inside the realizations of the class, tolerates every rate below the
  threshold of eq. (14.61); `toleratesRate_envTower`: the same without frames.
* `Kit.ESpec`, `Kit.ESpec.noisy`: the circuits over an alphabet with environment blocks, and their
  noise.
* `Kit.eft`, `Kit.elevel`, `Kit.envLvl`: the simulation by a kit between two alphabets, and the
  tower compiled from a kit.
* `Kit.toleratesRate_shared`: **Theorem 14.7** for a fault-tolerant kit and the noise with an
  environment shared by the gadget locations of all levels.

Sequences of kits, fragile shapes and the explicit thresholds are in
`FTQCLean.FT.Generic.NoiseThresholds.SharedThreshold` and
`FTQCLean.FT.Generic.NoiseThresholds.SharedUniv`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 14.1, Lemma 14.5, Theorems 14.6, 14.7, eq. (14.61).
-/

open Finset

namespace LevelReduction

variable {Loc₁ Loc₀ Out : Type*} [Fintype Out] {N₁ N₁' : NoisyCircuit Loc₁ Out}
  {N₀ : NoisyCircuit Loc₀ Out}

/-- **A level reduction to an equal simulating noisy circuit**: a level reduction of `N₁` to `N₀`
is one of `N₁'` to `N₀` when `N₁ = N₁'`, with the same bad locations and malignant sets. -/
def ofEqLeft (h : N₁ = N₁') (R : LevelReduction N₁ N₀) : LevelReduction N₁' N₀ where
  bad := R.bad
  malignant := R.malignant
  sim := h ▸ R.sim
  exists_disjoint_witness := R.exists_disjoint_witness

end LevelReduction

namespace MalignantEnumerator

/-- **The enumerator of sets of more than `t` elements of a set of at most `A` elements**
(Gottesman, Theorem 14.7, eq. (14.61) with `M_r ≤ A.choose r`): for a family of subsets of
`P`, `#P ≤ A`, each with more than `t` elements, `∑_S q ^ #S ≤ ∑_{r = t + 1}^{A} A.choose r q ^ r`
at every `q ≥ 0`. -/
theorem sum_pow_card_le_poly_choose {α : Type*} {F : Finset (Finset α)} {P : Finset α}
    {t A : ℕ} (hP : #P ≤ A) (hF : ∀ S ∈ F, S ⊆ P ∧ t + 1 ≤ #S) {q : ℝ} (hq : 0 ≤ q) :
    ∑ S ∈ F, q ^ #S ≤ poly (fun r => (A.choose r : ℝ)) t A q := by
  unfold poly
  rw [← sum_fiberwise_of_maps_to (g := fun S : Finset α => #S) (t := Icc (t + 1) A)
    fun S hS => mem_Icc.mpr ⟨(hF S hS).2, (card_le_card (hF S hS).1).trans hP⟩]
  refine sum_le_sum fun r _ => ?_
  rw [sum_congr rfl fun S hS => by rw [(mem_filter.mp hS).2], sum_const, nsmul_eq_mul]
  have h : #(F.filter fun S => #S = r) ≤ A.choose r :=
    calc #(F.filter fun S => #S = r) ≤ #(P.powersetCard r) := card_le_card fun S hS =>
          mem_powersetCard.mpr ⟨(hF S (mem_filter.mp hS).1).1, (mem_filter.mp hS).2⟩
      _ = (#P).choose r := card_powersetCard _ _
      _ ≤ A.choose r := Nat.choose_le_choose r hP
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) (pow_nonneg hq r)

end MalignantEnumerator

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

/-- **Theorem 14.7 for towers with environment blocks and frames** (Gottesman, Theorem 14.7,
p. 273, with Theorem 14.6 for an environment shared by the gadgets). Let `C k` be circuits laid
out in blocks `Λ k`, each `C (k + 1)` compiled from `C k` by gadgets (`SegLevel`) with frames,
with environment blocks `En k` whose physical systems are the environment blocks of the next
level, the gadgets being fault tolerant in the frames of the level (`SegLevel.IsFTEFr`) for a
code correcting `t ≥ 1` errors inside the realizations that reach the environment blocks
through their environments only. If the exRec of every location of
every level contains at most `A` locations of the compiled circuit, the tower tolerates, for
the noise with block-local faults reaching the environment blocks through their environments
only, every rate below the threshold of eq. (14.61) for the numbers `A.choose r`. -/
theorem toleratesRate_envTowerFr {Fr : ℕ → Type} [∀ k, Fintype (Fr k)]
    [∀ k, DecidableEq (Fr k)] [∀ k, Inhabited (Fr k)]
    (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) (En : ∀ k, Finset (B k))
    (H : ∀ k, SegLevel (C k) (Λ k) (C (k + 1)) (Λ (k + 1)).blk (W k) (Le k) (Lg k) (Rb k)
      (Fr k))
    (hEn : ∀ k, (H k).envSys (En k) = En (k + 1)) {t : ℕ} (ht : 1 ≤ t)
    (hft : ∀ k, (H k).IsFTEFr t (En k)) (hlay : ∀ k, (H k).IsEnvLayout (En k)) {A : ℕ}
    (hA : ∀ k j, #(univ.filter fun x =>
      (Λ k).W.inExRec (Le := Le k) (Lg := fun _ => Lg k) j (fun _ => false) ((H k).e x) = true)
        ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold (fun r => (A.choose r : ℝ)) t A) :
    ToleratesRate I (fun k => (C k).noisyEnvAny (Λ k).blk (En k)) p := by
  have hc : ∀ k, (H k).ECorrectBy (En k) t := fun k => (H k).eCorrectByFr (hft k) (hlay k)
  have hmal : ∀ k j, ∀ S ∈ (H k).decSim.pre ((H k).eMinMal (En k) t j), t + 1 ≤ #S :=
    fun k j S hS => by
      simpa using SegLevel.lt_card_of_mem_eMinMal (hc k) ((H k).decSim.mem_pre.mp hS)
  refine MalignantEnumerator.toleratesRate_of_nonneg_of_lt_fixedThreshold _
    (fun k => ((H k).envLevelReduction (hlay k) (hc k)).ofEqLeft
      (congrArg (fun E => (C (k + 1)).noisyEnvAny (Λ (k + 1)).blk E) (hEn k)))
    (fun (_ : Unit) r => (A.choose r : ℝ)) (fun _ _ => Nat.cast_nonneg _) ht hmal
    (fun k j => ⟨(), fun q hq => ?_⟩) hp0 fun _ => hp
  refine MalignantEnumerator.sum_pow_card_le_poly_choose (hA k j)
    (fun S hS => ⟨fun x hx => ?_, hmal k j S hS⟩) hq
  exact mem_filter.mpr ⟨mem_univ x, (Λ k).W.mem_exRec.mp
    ((SegLevel.mem_eMinMal.mp ((H k).decSim.mem_pre.mp hS)).1 (mem_map_of_mem _ hx))⟩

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
    ToleratesRate I (fun k => (C k).noisyEnvAny (Λ k).blk (En k)) p :=
  toleratesRate_envTowerFr C Λ En H hEn ht (fun k => (hft k).isFTEFr) hlay hA I hp0 hp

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

/-- **A circuit with environment blocks under the noise of the class** (Gottesman,
Definition 14.1): every location acts on its systems and their environments, and the locations of
`T` also on the environments of all the environment blocks, one environment shared by them. -/
noncomputable def noisy [Fintype Out] [DecidableEq Out] :
    NoisyCircuit.{0, 0, 1} (Fin (e.spec.n + 2)) Out :=
  e.circ.noisyEnvAny e.layout.blk (univ.map Function.Embedding.inr)

end ESpec

section Level

variable {Lb' : Type} [Fintype Lb'] [DecidableEq Lb'] {A' : Alphabet Lb'} {A : Alphabet Lb}
  {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  (K : Kit A' A W Sc Rb) {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

/-- **The simulation of a circuit with environment blocks**: the circuit compiled from the
kit, with the physical systems of the environment blocks in the encoded state, reached by the
locations of the gadgets of the locations that reach the environment blocks. -/
noncomputable def eft (e : ESpec A' Out) : ESpec A Out where
  spec := K.ftSpec e.spec
  X := e.X × W
  φ := encEnv K.code e.X e.φ
  hφ := encEnv_norm K.code e.hφ
  T := gadT (K.ce e.spec.circ) e.T

/-- **The simulation of a circuit with environment blocks is a level with environment
blocks.** -/
noncomputable def envLvl (e : ESpec A' Out) :
    SegLevel e.circ e.layout (K.eft e).circ (K.eft e).layout.blk W (Fin (K.ne + 2))
      (Fin K.glen) Rb :=
  (K.level e.spec.circ).addEnv e.X e.φ e.hφ e.T

end Level

variable {A : Alphabet Lb} {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
  [DecidableEq Rb] [Inhabited Lb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
  (K : Kit A A W Sc Rb) {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

/-- The level `k` of concatenation of a circuit with environment blocks. -/
noncomputable def elevel (e : ESpec A Out) : ℕ → ESpec A Out
  | 0 => e
  | k + 1 => K.eft (elevel e k)

omit [Inhabited Lb] [Fintype Out] [DecidableEq Out] in
/-- The level `k + 1` is the simulation of the level `k`. -/
theorem elevel_succ (e : ESpec A Out) (k : ℕ) : K.elevel e (k + 1) = K.eft (K.elevel e k) :=
  rfl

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
gadgets included. Lemma 14.5 then fails (`FTQCLean.FT.ExRec.SharedEnvironment.Env146Order`); here
the EC gadgets of different blocks, of every level, have separate environments. -/
theorem toleratesRate_shared (hK : K.IsFT t) (ht : 1 ≤ t) (e : ESpec A Out) (I : Type*)
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < MalignantEnumerator.fixedThreshold
      (fun r => ((2 * K.amax * (K.ne + 2) + K.glen).choose r : ℝ)) t
      (2 * K.amax * (K.ne + 2) + K.glen)) :
    ToleratesRate I (fun k => (K.elevel e k).noisy) p := by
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
    (fun k j => ((K.level _).card_filter_envE_exRec_le j).trans (K.card_exRec_layout_le _ j))
    I hp0 hp

end Kit

end HilbertMB
