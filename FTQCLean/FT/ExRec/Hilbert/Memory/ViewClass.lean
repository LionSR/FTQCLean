/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewNoise
import FTQCLean.FT.Threshold.Noise.RealizedIn

/-!
# Classes of realizations of a circuit with noiseless classical memory

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.2, 10.3, 14.1:
a noisy run applies the ideal location outside the fault path and an arbitrary operation inside
it, jointly with a persistent environment. The library uses several readings of "ideal" (the
ideal instrument, or a coherent sum over its labels) and of "arbitrary" (block-local, reaching
some blocks through their environments only, classical on a register). All of them are classes
of one family, `CMCircuit.ViewRealization` with every location possibly faulty:

* a condition `P` on the locations outside the fault path, and
* a condition `Q` on every location.

A condition (`CMCircuit.LocCond`) speaks about the family of Kraus operators of a location at a
value of the memory and the outcomes they report. `ViewRealization.Meets F P Q` is the class, and
`CMCircuit.noisyMeets` the noisy circuit of a class whose fault-free realizations have the ideal
outcome distribution.

## Main definitions

* `CMCircuit.LocCond`, `CMCircuit.idealCond`, `CMCircuit.blockCond`: conditions on a location, the
  ideal location of the selected instrument, action on the blocks of the location only.
* `ViewRealization.Meets`, `ViewRealization.toUniv`, `ViewRealization.ofMeets`.
* `CMCircuit.FinEnv`, `CMCircuit.noisyMeets`: the noisy circuit of a class, environments of any
  finite type.
* `CMCircuit.regCond`, `CMCircuit.noisySharedAny`: the noise with one environment shared by all
  locations.

## Main statements

* `ViewRealization.meets_toUniv`, `ViewRealization.out_toUniv`, `ViewRealization.out_ofMeets`: the
  realizations confined to `F` are the realizations with `idealCond` outside `F`.
* `CMCircuit.noisyMeets_mono`: a stronger condition gives a smaller class.
* `CMCircuit.noisyViewAny_realizedIn`, `CMCircuit.viewClass_realizedIn`: block-local noise seeing
  the selected gate is the class of `idealCond` and `blockCond`.
* `CMCircuit.noisyViewAny_realizedIn_noisySharedAny`: block-local noise is noise with one shared
  environment.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1.
-/

open Finset Matrix

namespace HilbertMB

/-- **The slices of a block-local operator**: between two configurations of the environments of the
blocks, an operator on the blocks of `S` and their environments acts on the registers of `S`. -/
theorem IsBlockLocal.isSupportedOn_slice {B Lb Eb : Type}
    {N : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} {S : Finset B}
    (h : IsBlockLocal N S) (u u' : B → Eb) :
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => N (σ, u) (τ, u')) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · exact h.1 (fun b => (σ b, u b)) (fun b => (τ b, u' b))
      ⟨v, hv, fun he => hne (congrArg Prod.fst he)⟩
  · by_cases hu : ∀ v ∉ S, u v = u' v
    · exact h.2 (fun b => (σ b, u b)) (fun b => (τ b, u' b)) (fun b => (σ' b, u b))
        (fun b => (τ' b, u' b)) (fun v hv => congrArg (·, u v) (h1 v hv))
        (fun v hv => congrArg (·, u' v) (h2 v hv)) (fun v hv => Prod.ext (h3 v hv) (hu v hv))
        fun v hv => Prod.ext (h4 v hv) (hu v hv)
    · push Not at hu
      obtain ⟨v, hv, hne⟩ := hu
      exact (h.1 (fun b => (σ b, u b)) (fun b => (τ b, u' b))
        ⟨v, hv, fun he => hne (congrArg Prod.snd he)⟩).trans
        (h.1 (fun b => (σ' b, u b)) (fun b => (τ' b, u' b))
          ⟨v, hv, fun he => hne (congrArg Prod.snd he)⟩).symm

end HilbertMB

namespace HilbertStrip

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-! ### Conditions on the locations -/

/-- **A condition on the noisy locations of `C`** with the environment `R`: for every location and
every value of the memory, a property of the family of Kraus operators applied and of the
outcomes they report. -/
abbrev LocCond (R : Type) : Type 1 :=
  ∀ j : Fin (n + 2), M → (K : KFam (L × R)) → (K.idx → C.O j) → Prop

/-- **The ideal location**: an ideal location, with the outcomes reported, of the instrument the
controller selects. -/
def idealCond (R : Type) [Fintype R] [DecidableEq R] : C.LocCond R :=
  fun j m K cl => IdealCM (C.gateK j m) K cl

/-- No condition. -/
def anyCond (R : Type) : C.LocCond R :=
  fun _ _ _ _ => True

/-- **The location acting on the registers of its blocks**: every slice of a Kraus operator,
between two states of the environment, acts on the registers of the blocks of the location only.
The environment is one system `R`, which every location may reach (Definition 14.1). -/
def regCond {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
    (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B) (R : Type) : C.LocCond R :=
  fun j _ K _ => ∀ k, ∀ u u' : R,
    Matrix.IsSupportedOn (X := fun _ : B => Lb) (fun σ τ => K.op k (σ, u) (τ, u')) (blk j)

/-- **The block-local location**: every Kraus operator acts on the blocks of the location and
their environments only. -/
def blockCond {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
    (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B) (Eb : Type) :
    C.LocCond (B → Eb) :=
  fun j _ K _ => ∀ k, HilbertMB.IsBlockLocal (K.op k) (blk j)

namespace ViewRealization

variable {C} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The class of a condition off the fault path and a condition everywhere**: the locations of
`r` outside `F` satisfy `P`, and all of them satisfy `Q`. -/
def Meets (r : C.ViewRealization R univ) (F : Finset (Fin (n + 2))) (P Q : C.LocCond R) : Prop :=
  (∀ j ∉ F, ∀ m, P j m ((r.loc j).fam m) (r.outc j (C.gate j m))) ∧
    ∀ j m, Q j m ((r.loc j).fam m) (r.outc j (C.gate j m))

theorem Meets.mono {r : C.ViewRealization R univ} {F F' : Finset (Fin (n + 2))}
    {P P' Q Q' : C.LocCond R} (h : r.Meets F P Q) (hF : F ⊆ F')
    (hP : ∀ j m K cl, P j m K cl → P' j m K cl) (hQ : ∀ j m K cl, Q j m K cl → Q' j m K cl) :
    r.Meets F' P' Q' :=
  ⟨fun j hj m => hP _ _ _ _ (h.1 j (fun hj' => hj (hF hj')) m), fun j m => hQ _ _ _ _ (h.2 j m)⟩

/-- A realization confined to `F` as a realization in which every location may be faulty. -/
def toUniv (r : C.ViewRealization R F) : C.ViewRealization R univ :=
  { r with ideal := fun j hj => absurd (mem_univ j) hj }

/-- A realization whose locations outside `F` are ideal, as a realization confined to `F`. -/
def ofMeets (r : C.ViewRealization R univ) {Q : C.LocCond R} (h : r.Meets F (C.idealCond R) Q) :
    C.ViewRealization R F :=
  { r with ideal := fun j hj m => h.1 j hj m }

/-- **The locations of a realization confined to `F` are ideal outside `F`.** -/
theorem meets_toUniv (r : C.ViewRealization R F) :
    r.toUniv.Meets F (C.idealCond R) (C.anyCond R) :=
  ⟨fun j hj m => r.ideal j hj m, fun _ _ => trivial⟩

section Out

variable [Fintype M] [DecidableEq M] [DecidableEq Out]

theorem out_toUniv (r : C.ViewRealization R F) : r.toUniv.out = r.out :=
  rfl

theorem out_ofMeets (r : C.ViewRealization R univ) {Q : C.LocCond R}
    (h : r.Meets F (C.idealCond R) Q) : (r.ofMeets h).out = r.out :=
  rfl

/-- **A realization with ideal locations has the ideal outcome distribution.** -/
theorem out_eq_ideal_of_meets (r : C.ViewRealization R univ) {Q : C.LocCond R}
    (h : r.Meets ∅ (C.idealCond R) Q) : r.out = C.ideal :=
  (r.ofMeets h).out_eq_ideal_of_empty

/-- **A statement about the class of ideal locations is the statement about the realizations
confined to `F`.** -/
theorem forall_iff_forall_meets {p : (Out → ℝ) → Prop} :
    (∀ r : C.ViewRealization R F, p r.out) ↔
      ∀ r : C.ViewRealization R univ, r.Meets F (C.idealCond R) (C.anyCond R) → p r.out :=
  ⟨fun h r hr => h (r.ofMeets hr), fun h r => h r.toUniv r.meets_toUniv⟩

end Out

end ViewRealization

/-! ### The noisy circuit of a class -/

/-- **A finite environment**: a type with its finiteness data. -/
abbrev FinEnv : Type 1 :=
  (E : Type) × Fintype E × DecidableEq E

instance FinEnv.instFintype (i : FinEnv) : Fintype i.1 := i.2.1

instance FinEnv.instDecEq (i : FinEnv) : DecidableEq i.1 := i.2.2

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit of a class of realizations**: the environment is `ℰ i` for any finite `i`,
the locations outside the fault path satisfy `P` and all of them satisfy `Q`. The class must
have the ideal outcome distribution without faults. -/
noncomputable def noisyMeets (ℰ : FinEnv → Type) [∀ i, Fintype (ℰ i)] [∀ i, DecidableEq (ℰ i)]
    (P Q : ∀ i, C.LocCond (ℰ i))
    (h : ∀ i (r : C.ViewRealization (ℰ i) univ), r.Meets ∅ (P i) (Q i) → r.out = C.ideal) :
    NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out where
  Real F := (i : FinEnv) × {r : C.ViewRealization (ℰ i) univ // r.Meets F (P i) (Q i)}
  out r := r.2.val.out
  ideal := C.ideal
  isProbDist_out r := r.2.val.isProbDist_out
  isProbDist_ideal := C.isProbDist_ideal
  out_empty r := h r.1 r.2.val r.2.property

variable {C}

/-- **Stronger conditions give a smaller class.** -/
theorem noisyMeets_mono {ℰ : FinEnv → Type} [∀ i, Fintype (ℰ i)] [∀ i, DecidableEq (ℰ i)]
    {P P' Q Q' : ∀ i, C.LocCond (ℰ i)}
    {h : ∀ i (r : C.ViewRealization (ℰ i) univ), r.Meets ∅ (P i) (Q i) → r.out = C.ideal}
    {h' : ∀ i (r : C.ViewRealization (ℰ i) univ), r.Meets ∅ (P' i) (Q' i) → r.out = C.ideal}
    (hP : ∀ i j m K cl, P i j m K cl → P' i j m K cl)
    (hQ : ∀ i j m K cl, Q i j m K cl → Q' i j m K cl) :
    (C.noisyMeets ℰ P Q h).RealizedIn (C.noisyMeets ℰ P' Q' h') :=
  fun _ r => ⟨⟨r.1, r.2.val, r.2.property.mono Subset.rfl (hP r.1) (hQ r.1)⟩, rfl⟩

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  (C : CMCircuit n (B → Lb) M Out) (blk : Fin (n + 2) → Finset B)

/-- **The class of the block-local noise seeing the selected gate**: ideal locations outside the
fault path, block-local locations everywhere, an environment per block. -/
noncomputable def viewClass : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.noisyMeets (fun i => B → i.1) (fun _ => C.idealCond _) (fun i => C.blockCond blk i.1)
    fun _ r hr => r.out_eq_ideal_of_meets hr

variable {C blk}

/-- A block-local realization seeing the selected gate as a realization of the class. -/
def AnyViewRealization.toClass {F : Finset (Fin (n + 2))} (r : C.AnyViewRealization blk F) :
    (C.viewClass blk).Real F :=
  ⟨⟨r.Eb, r.instFintype, r.instDecEq⟩, r.real.toViewRealization.toUniv,
    fun j hj m => r.real.ideal j hj m, fun j m k => r.real.loc_local j m k⟩

/-- A realization of the class as a block-local realization seeing the selected gate. -/
def AnyViewRealization.ofClass {F : Finset (Fin (n + 2))} (r : (C.viewClass blk).Real F) :
    C.AnyViewRealization blk F :=
  ⟨r.1.1, { r.2.val.ofMeets r.2.property with
    loc_local := fun j m k => r.2.property.2 j m k }⟩

variable (C blk)

/-- **Block-local noise seeing the selected gate is the class `viewClass`**: every realization is
in the class. -/
theorem noisyViewAny_realizedIn : (C.noisyViewAny blk).RealizedIn (C.viewClass blk) :=
  fun _ r => ⟨AnyViewRealization.toClass r, rfl⟩

/-- **Block-local noise seeing the selected gate is the class `viewClass`**: the class has no
other realization. -/
theorem viewClass_realizedIn : (C.viewClass blk).RealizedIn (C.noisyViewAny blk) :=
  fun _ r => ⟨AnyViewRealization.ofClass r, rfl⟩

/-! ### One environment shared by all locations -/

/-- **The noise with one environment shared by all locations** (Gottesman, Definition 14.1): the
locations outside the fault path are ideal, every location acts on the registers of its blocks and
on one persistent environment of any finite type, and sees the selected gate. -/
noncomputable def noisySharedAny : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out :=
  C.noisyMeets (fun i => i.1) (fun _ => C.idealCond _) (fun i => C.regCond blk i.1)
    fun _ r hr => r.out_eq_ideal_of_meets hr

/-- **Block-local noise is noise with one shared environment**, the environments of all the
blocks. -/
theorem noisyViewAny_realizedIn_noisySharedAny :
    (C.noisyViewAny blk).RealizedIn (C.noisySharedAny blk) :=
  fun _ (r : C.AnyViewRealization blk _) =>
    ⟨⟨⟨B → r.Eb, inferInstance, inferInstance⟩, r.real.toViewRealization.toUniv,
      fun j hj m => r.real.ideal j hj m,
      fun j m k => (r.real.loc_local j m k).isSupportedOn_slice⟩, rfl⟩

end Local

end CMCircuit

end HilbertStrip
