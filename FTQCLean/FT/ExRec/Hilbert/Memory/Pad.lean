/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.SharedEnvironment.Base

/-!
# Padding a circuit with idle systems

A circuit `C` with a noiseless classical memory on the systems `B` is placed along an injection
`ι : B ↪ B₂` into a larger set of systems: `CMCircuit.pad ι C` acts as `C` on the image of `ι`,
the other systems (the padding systems) start in `|0⟩` and no location acts on them, and the
readout does not read them. The padded circuit has the same locations, outcomes, memory and
readout as `C`.

For the noise of Definition 14.1 with environment blocks (`CMCircuit.noisyEnvAny`), with the
blocks of the locations and the environment blocks carried along `ι`, the two circuits have the
same realizations up to the padding systems and their environments: no fault reaches a padding
system, since a location acts on its blocks and their environments only. So each class is
realized in the other with the same fault paths.

## Main definitions

* `Pad.Sys ι`: the padding systems; `Pad.cfg`: a configuration of `B₂` as its part along `ι` and
  its part on the padding systems.
* `Pad.op`, `Pad.res`: an operator on `B` placed on the image of `ι` with the identity on the
  padding systems, and an operator on `B₂` read on the image of `ι` at a configuration of the
  padding systems; `Pad.opE`, `Pad.resE` the same with environments.
* `Pad.down`, `Pad.downEnv`: the partial trace over the padding systems and their environments.
* `CMCircuit.pad ι C`: **the padded circuit**.
* `CMCircuit.ViewRealization.padR`, `CMCircuit.ViewRealization.unpad`: a realization of the
  circuit placed on the image of `ι`, and a realization of the padded circuit read there.

## Main statements

* `Pad.op_res`, `Pad.opE_resE`: an operator acting on the image of `ι` is the placement of its
  reading.
* `CMCircuit.ViewRealization.out_pad`: two realizations whose Kraus operators are related by
  `Pad.opE`, with compatible initial states, have the same outcome distribution.
* `CMCircuit.ideal_pad`: padding does not change the ideal outcome distribution.
* `CMCircuit.GateLocal.pad`: the gates of the padded circuit act on the images of the blocks.
* `CMCircuit.noisyEnvAny_pad_realizedIn`, `CMCircuit.realizedIn_noisyEnvAny_pad`: **the
  realizations of the padded circuit are those of the circuit**, in both directions, with the
  same fault paths. The second direction assumes `B` nonempty, so that the environments of the
  padding systems have a state.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace Pad

variable {B B₂ : Type} (ι : B ↪ B₂)

/-- **The padding systems**: the systems of `B₂` outside the image of `ι`. -/
abbrev Sys : Type :=
  {b : B₂ // ∀ a, ι a ≠ b}

variable {ι}

/-- A system of `B₂` is in the image of `ι` or a padding system. -/
theorem emb_or_sys (b : B₂) : (∃ i, ι i = b) ∨ ∃ p : Sys ι, p.val = b := by
  by_cases h : ∃ i, ι i = b
  · exact Or.inl h
  · exact Or.inr ⟨⟨b, fun i hi => h ⟨i, hi⟩⟩, rfl⟩

variable [Fintype B] [DecidableEq B₂]

variable (ι) in
/-- A configuration of the systems `B₂` as its part along `ι` and its part on the padding
systems. -/
def cfg (X : Type) : (B₂ → X) ≃ (B → X) × (Sys ι → X) where
  toFun σ := (σ ∘ ι, fun p => σ p.val)
  invFun a b := if h : ∃ i, ι i = b then a.1 (ι.invOfMemRange ⟨b, h⟩) else
    a.2 ⟨b, fun i hi => h ⟨i, hi⟩⟩
  left_inv σ := by
    funext b
    dsimp only
    split_ifs with h
    · exact congrArg σ (ι.left_inv_of_invOfMemRange ⟨b, h⟩)
    · rfl
  right_inv a := by
    refine Prod.ext (funext fun i => ?_) (funext fun p => ?_)
    · dsimp only [Function.comp_apply]
      split_ifs with h
      · exact congrArg a.1 (ι.right_inv_of_invOfMemRange i)
      · exact absurd ⟨i, rfl⟩ h
    · dsimp only
      split_ifs with h
      · exact absurd h fun ⟨j, hj⟩ => p.property j hj
      · rfl

@[simp]
theorem cfg_apply_fst {X : Type} (σ : B₂ → X) : (cfg ι X σ).1 = σ ∘ ι :=
  rfl

@[simp]
theorem cfg_apply_snd {X : Type} (σ : B₂ → X) : (cfg ι X σ).2 = fun p => σ p.val :=
  rfl

@[simp]
theorem cfg_symm_apply_emb {X : Type} (a : (B → X) × (Sys ι → X)) (i : B) :
    (cfg ι X).symm a (ι i) = a.1 i :=
  congrFun (congrArg Prod.fst ((cfg ι X).apply_symm_apply a)) i

@[simp]
theorem cfg_symm_apply_sys {X : Type} (a : (B → X) × (Sys ι → X)) (p : Sys ι) :
    (cfg ι X).symm a p.val = a.2 p :=
  congrFun (congrArg Prod.snd ((cfg ι X).apply_symm_apply a)) p

@[simp]
theorem cfg_symm_comp {X : Type} (a : (B → X) × (Sys ι → X)) : (cfg ι X).symm a ∘ ι = a.1 :=
  congrArg Prod.fst ((cfg ι X).apply_symm_apply a)

theorem cfg_symm_sys {X : Type} (a : (B → X) × (Sys ι → X)) :
    (fun p : Sys ι => (cfg ι X).symm a p.val) = a.2 :=
  congrArg Prod.snd ((cfg ι X).apply_symm_apply a)

/-- A map of the basis applied system by system commutes with the cut along `ι`. -/
theorem comp_cfg_symm {X Y : Type} (f : X → Y) (a : B → X) (y : Sys ι → X) :
    f ∘ (cfg ι X).symm (a, y) = (cfg ι Y).symm (f ∘ a, f ∘ y) := by
  funext b
  rcases emb_or_sys (ι := ι) b with ⟨i, rfl⟩ | ⟨p, rfl⟩
  · simp
  · simp

/-! ### Operators placed on the image of `ι` -/

section Op

variable [Fintype B₂] {X : Type} [DecidableEq X]

variable (ι) in
/-- **An operator placed on the image of `ι`**: `A` on the systems along `ι`, the identity on
the padding systems. -/
def op (A : Matrix (B → X) (B → X) ℂ) : Matrix (B₂ → X) (B₂ → X) ℂ :=
  (A ⊗ₖ (1 : Matrix (Sys ι → X) (Sys ι → X) ℂ)).submatrix (cfg ι X) (cfg ι X)

omit [Fintype B₂] [DecidableEq X] in
variable (ι) in
/-- **An operator read on the image of `ι`** at the configuration `y` of the padding systems. -/
def res (A : Matrix (B₂ → X) (B₂ → X) ℂ) (y : Sys ι → X) : Matrix (B → X) (B → X) ℂ :=
  of fun σ τ => A ((cfg ι X).symm (σ, y)) ((cfg ι X).symm (τ, y))

theorem op_apply (A : Matrix (B → X) (B → X) ℂ) (σ τ : B₂ → X) :
    op ι A σ τ = A (σ ∘ ι) (τ ∘ ι) *
      (1 : Matrix (Sys ι → X) (Sys ι → X) ℂ) (fun p => σ p.val) (fun p => τ p.val) :=
  rfl

theorem op_cfg_symm_apply (A : Matrix (B → X) (B → X) ℂ) (σ τ : B → X) (y z : Sys ι → X) :
    op ι A ((cfg ι X).symm (σ, y)) ((cfg ι X).symm (τ, z)) = if y = z then A σ τ else 0 := by
  simp only [op, submatrix_apply, Equiv.apply_symm_apply, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero]

omit [Fintype B₂] [DecidableEq X] in
@[simp]
theorem res_apply (A : Matrix (B₂ → X) (B₂ → X) ℂ) (y : Sys ι → X) (σ τ : B → X) :
    res ι A y σ τ = A ((cfg ι X).symm (σ, y)) ((cfg ι X).symm (τ, y)) :=
  rfl

omit [Fintype B₂] [DecidableEq X] in
@[simp]
theorem res_zero (y : Sys ι → X) : res ι (0 : Matrix (B₂ → X) (B₂ → X) ℂ) y = 0 :=
  rfl

/-- Reading a placed operator gives it back. -/
@[simp]
theorem res_op (A : Matrix (B → X) (B → X) ℂ) (y : Sys ι → X) : res ι (op ι A) y = A := by
  ext σ τ
  simp [op_cfg_symm_apply]

@[simp]
theorem op_one : op ι (1 : Matrix (B → X) (B → X) ℂ) = 1 := by
  simp [op]

@[simp]
theorem op_zero : op ι (0 : Matrix (B → X) (B → X) ℂ) = 0 := by
  simp [op]

theorem op_mul [DecidableEq B] [Fintype X] (A A' : Matrix (B → X) (B → X) ℂ) :
    op ι (A * A') = op ι A * op ι A' := by
  simp only [op, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem op_conjTranspose (A : Matrix (B → X) (B → X) ℂ) : op ι Aᴴ = (op ι A)ᴴ := by
  simp [op, conjTranspose_kronecker]

theorem op_add (A A' : Matrix (B → X) (B → X) ℂ) : op ι (A + A') = op ι A + op ι A' := by
  rw [op, op, op, add_kronecker]
  rfl

theorem op_sum {I : Type} (s : Finset I) (A : I → Matrix (B → X) (B → X) ℂ) :
    op ι (∑ i ∈ s, A i) = ∑ i ∈ s, op ι (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, op_add, ih]

theorem op_injective (y : Sys ι → X) :
    Function.Injective (op ι : Matrix (B → X) (B → X) ℂ → Matrix (B₂ → X) (B₂ → X) ℂ) :=
  fun A A' h => by simpa using congrArg (fun Z => res ι Z y) h

theorem res_one (y : Sys ι → X) : res ι (1 : Matrix (B₂ → X) (B₂ → X) ℂ) y = 1 := by
  rw [← op_one (ι := ι), res_op]

/-- **An operator acting on the image of `ι` is the placement of its reading.** -/
theorem op_res {A : Matrix (B₂ → X) (B₂ → X) ℂ}
    (hA : Matrix.IsSupportedOn (X := fun _ : B₂ => X) A (univ.map ι)) (y : Sys ι → X) :
    op ι (res ι A y) = A := by
  ext σ τ
  rw [op_apply, res_apply, Matrix.one_apply]
  have hmem : ∀ v, v ∈ univ.map ι ↔ ∃ i, ι i = v := fun v => by simp
  split_ifs with h
  · rw [mul_one]
    refine (hA.apply_eq (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_).symm
    · obtain ⟨i, rfl⟩ := (hmem v).1 hv
      simp
    · obtain ⟨i, rfl⟩ := (hmem v).1 hv
      simp
    · obtain ⟨p, rfl⟩ := (emb_or_sys (ι := ι) v).resolve_left fun h' => hv ((hmem v).2 h')
      rw [cfg_symm_apply_sys, cfg_symm_apply_sys]
      exact ⟨fun _ => rfl, fun _ => congrFun h p⟩
  · rw [mul_zero]
    obtain ⟨p, hp⟩ : ∃ p : Sys ι, σ p.val ≠ τ p.val := by
      by_contra hc
      push Not at hc
      exact h (funext hc)
    refine (hA.1 σ τ ⟨p.val, fun hv => ?_, hp⟩).symm
    obtain ⟨i, hi⟩ := (hmem _).1 hv
    exact p.property i hi

/-- **A placed operator acts on the image of its support.** -/
theorem IsSupportedOn.op {A : Matrix (B → X) (B → X) ℂ} {S : Finset B}
    (hA : Matrix.IsSupportedOn (X := fun _ : B => X) A S) :
    Matrix.IsSupportedOn (X := fun _ : B₂ => X) (op ι A) (S.map ι) := by
  have hmap : ∀ i, ι i ∈ S.map ι ↔ i ∈ S := fun i => Finset.mem_map' ι
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [op_apply]
    rcases emb_or_sys (ι := ι) v with ⟨i, rfl⟩ | ⟨p, rfl⟩
    · rw [hA.1 (σ ∘ ι) (τ ∘ ι) ⟨i, fun hi => hv ((hmap i).2 hi), hne⟩, zero_mul]
    · rw [Matrix.one_apply_ne fun h => hne (congrFun h p), mul_zero]
  · have hsys : ∀ p : Sys ι, p.val ∉ S.map ι := fun p hp => by
      obtain ⟨i, -, hi⟩ := Finset.mem_map.1 hp
      exact p.property i hi
    have e1 : (fun p : Sys ι => σ p.val) = fun p => τ p.val := funext fun p => h3 _ (hsys p)
    have e2 : (fun p : Sys ι => σ' p.val) = fun p => τ' p.val := funext fun p => h4 _ (hsys p)
    rw [op_apply, op_apply, e1, e2, Matrix.one_apply_eq, Matrix.one_apply_eq, mul_one, mul_one]
    exact hA.2 _ _ _ _ (fun i hi => h1 _ ((hmap i).2 hi)) (fun i hi => h2 _ ((hmap i).2 hi))
      (fun i hi => h3 _ fun h => hi ((hmap i).1 h)) fun i hi => h4 _ fun h => hi ((hmap i).1 h)

omit [Fintype B₂] [DecidableEq X] in
/-- **An operator read on the image of its support.** -/
theorem IsSupportedOn.res {A : Matrix (B₂ → X) (B₂ → X) ℂ} {T : Finset B₂}
    (hA : Matrix.IsSupportedOn (X := fun _ : B₂ => X) A T) (y : Sys ι → X) :
    Matrix.IsSupportedOn (X := fun _ : B => X) (res ι A y) (univ.filter fun i => ι i ∈ T) := by
  have hmem : ∀ i, i ∈ univ.filter (fun i => ι i ∈ T) ↔ ι i ∈ T := fun i => by simp
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · refine hA.1 _ _ ⟨ι v, fun h => hv ((hmem v).2 h), ?_⟩
    rwa [cfg_symm_apply_emb, cfg_symm_apply_emb]
  · refine hA.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) fun v hv => ?_ <;>
      rcases emb_or_sys (ι := ι) v with ⟨i, rfl⟩ | ⟨p, rfl⟩ <;>
      simp only [cfg_symm_apply_emb, cfg_symm_apply_sys]
    · exact h1 i ((hmem i).2 hv)
    · exact h2 i ((hmem i).2 hv)
    · exact h3 i fun h => hv ((hmem i).1 h)
    · exact h4 i fun h => hv ((hmem i).1 h)

end Op

/-! ### Operators on the registers and the environments -/

section OpE

variable [Fintype B₂] {Lb Eb : Type} [DecidableEq Lb] [DecidableEq Eb]

variable (ι) in
/-- The configurations of the registers and the environments of `B₂`, cut along `ι`. -/
def cfgE (Lb Eb : Type) :
    (B₂ → Lb) × (B₂ → Eb) ≃ ((B → Lb) × (B → Eb)) × ((Sys ι → Lb) × (Sys ι → Eb)) :=
  (Equiv.prodCongr (cfg ι Lb) (cfg ι Eb)).trans (Equiv.prodProdProdComm _ _ _ _)

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
@[simp]
theorem cfgE_apply (x : (B₂ → Lb) × (B₂ → Eb)) :
    cfgE ι Lb Eb x = ((x.1 ∘ ι, x.2 ∘ ι), (fun p => x.1 p.val, fun p => x.2 p.val)) :=
  rfl

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
@[simp]
theorem cfgE_symm_apply (a : (B → Lb) × (B → Eb)) (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    (cfgE ι Lb Eb).symm (a, y) = ((cfg ι Lb).symm (a.1, y.1), (cfg ι Eb).symm (a.2, y.2)) :=
  rfl

variable (ι) in
/-- **An operator on the registers and the environments placed on the image of `ι`**: the
identity on the padding systems and their environments. -/
def opE (K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ :=
  (K ⊗ₖ (1 : Matrix ((Sys ι → Lb) × (Sys ι → Eb)) ((Sys ι → Lb) × (Sys ι → Eb)) ℂ)).submatrix
    (cfgE ι Lb Eb) (cfgE ι Lb Eb)

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
variable (ι) in
/-- **An operator on the registers and the environments read on the image of `ι`** at the
configuration `y` of the padding systems and their environments. -/
def resE (K : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ)
    (y : (Sys ι → Lb) × (Sys ι → Eb)) : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ :=
  of fun x x' => K ((cfgE ι Lb Eb).symm (x, y)) ((cfgE ι Lb Eb).symm (x', y))

theorem opE_apply (K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (x x' : (B₂ → Lb) × (B₂ → Eb)) :
    opE ι K x x' = K (cfgE ι Lb Eb x).1 (cfgE ι Lb Eb x').1 *
      (1 : Matrix ((Sys ι → Lb) × (Sys ι → Eb)) ((Sys ι → Lb) × (Sys ι → Eb)) ℂ)
        (cfgE ι Lb Eb x).2 (cfgE ι Lb Eb x').2 :=
  rfl

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
@[simp]
theorem resE_apply (K : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ)
    (y : (Sys ι → Lb) × (Sys ι → Eb)) (x x' : (B → Lb) × (B → Eb)) :
    resE ι K y x x' = K ((cfgE ι Lb Eb).symm (x, y)) ((cfgE ι Lb Eb).symm (x', y)) :=
  rfl

@[simp]
theorem resE_opE (K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (y : (Sys ι → Lb) × (Sys ι → Eb)) : resE ι (opE ι K) y = K := by
  ext x x'
  rw [resE_apply, opE_apply, Equiv.apply_symm_apply, Equiv.apply_symm_apply, Matrix.one_apply_eq,
    mul_one]

@[simp]
theorem opE_one : opE ι (1 : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) = 1 := by
  simp [opE]

theorem opE_mul [DecidableEq B] [Fintype Lb] [Fintype Eb]
    (K K' : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    opE ι (K * K') = opE ι K * opE ι K' := by
  simp only [opE, submatrix_mul_equiv, ← mul_kronecker_mul, Matrix.one_mul]

theorem opE_conjTranspose (K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    opE ι Kᴴ = (opE ι K)ᴴ := by
  simp [opE, conjTranspose_kronecker]

theorem opE_add (K K' : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    opE ι (K + K') = opE ι K + opE ι K' := by
  rw [opE, opE, opE, add_kronecker]
  rfl

theorem opE_sum {I : Type} (s : Finset I)
    (K : I → Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    opE ι (∑ i ∈ s, K i) = ∑ i ∈ s, opE ι (K i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [opE]
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, opE_add, ih]

theorem resE_one (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    resE ι (1 : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ) y = 1 := by
  rw [← opE_one (ι := ι), resE_opE]

/-- **A product of a register and an environment operator, placed on the image of `ι`.** -/
theorem opE_kronecker (G : Matrix (B → Lb) (B → Lb) ℂ) (A : Matrix (B → Eb) (B → Eb) ℂ) :
    opE ι (G ⊗ₖ A) = op ι G ⊗ₖ op ι A := by
  ext ⟨σ, ε⟩ ⟨τ, ε'⟩
  simp only [opE_apply, op_apply, cfgE_apply, kroneckerMap_apply, Matrix.one_apply,
    Prod.mk.injEq]
  split_ifs <;> simp_all

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
/-- **A product of a register and an environment operator, read on the image of `ι`.** -/
theorem resE_kronecker (G : Matrix (B₂ → Lb) (B₂ → Lb) ℂ) (A : Matrix (B₂ → Eb) (B₂ → Eb) ℂ)
    (y : (Sys ι → Lb) × (Sys ι → Eb)) : resE ι (G ⊗ₖ A) y = res ι G y.1 ⊗ₖ res ι A y.2 :=
  rfl

/-- Regrouped block by block, a placed operator is the placed regrouped operator. -/
theorem regroupOp_opE (K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ) :
    HilbertMB.regroupOp (opE ι K) = op ι (HilbertMB.regroupOp K) := by
  ext σ τ
  rw [HilbertMB.regroupOp_apply, opE_apply, op_apply, HilbertMB.regroupOp_apply]
  congr 1
  simp only [cfgE_apply, Matrix.one_apply, funext_iff, Prod.ext_iff, forall_and]

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
/-- Regrouped block by block, a read operator is the read regrouped operator. -/
theorem regroupOp_resE (K : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ)
    (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    HilbertMB.regroupOp (resE ι K y) =
      res ι (HilbertMB.regroupOp K) (fun p => (y.1 p, y.2 p)) := by
  ext σ τ
  rw [HilbertMB.regroupOp_apply, resE_apply, res_apply, HilbertMB.regroupOp_apply,
    cfgE_symm_apply, cfgE_symm_apply]
  have h : ∀ σ : B → Lb × Eb,
      (fun b => ((cfg ι (Lb × Eb)).symm (σ, fun p => (y.1 p, y.2 p)) b).1) =
        (cfg ι Lb).symm (fun b => (σ b).1, y.1) ∧
      (fun b => ((cfg ι (Lb × Eb)).symm (σ, fun p => (y.1 p, y.2 p)) b).2) =
        (cfg ι Eb).symm (fun b => (σ b).2, y.2) := fun σ =>
    ⟨comp_cfg_symm Prod.fst σ _, comp_cfg_symm Prod.snd σ _⟩
  rw [(h σ).1, (h σ).2, (h τ).1, (h τ).2]

/-- **A placed operator acts on the image of the blocks of the operator.** -/
theorem IsBlockLocal.opE {K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ}
    {S : Finset B} (h : HilbertMB.IsBlockLocal K S) :
    HilbertMB.IsBlockLocal (opE ι K) (S.map ι) := by
  unfold HilbertMB.IsBlockLocal at h ⊢
  rw [regroupOp_opE]
  exact IsSupportedOn.op h

omit [Fintype B₂] [DecidableEq Lb] [DecidableEq Eb] in
/-- **A read operator acts on the blocks whose images the operator acts on.** -/
theorem IsBlockLocal.resE {K : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ}
    {T : Finset B₂} (h : HilbertMB.IsBlockLocal K T) (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    HilbertMB.IsBlockLocal (resE ι K y) (univ.filter fun i => ι i ∈ T) := by
  unfold HilbertMB.IsBlockLocal at h ⊢
  rw [regroupOp_resE]
  exact IsSupportedOn.res h _

/-- **An operator acting on the image of `ι` and its environments is the placement of its
reading.** -/
theorem opE_resE {K : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ}
    (h : HilbertMB.IsBlockLocal K (univ.map ι)) (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    opE ι (resE ι K y) = K := by
  refine HilbertMB.EnvCode.submatrix_equiv_inj (HilbertMB.BlockCode.pairEquiv B₂ Lb Eb) ?_
  change HilbertMB.regroupOp _ = HilbertMB.regroupOp _
  rw [regroupOp_opE, regroupOp_resE]
  exact op_res h _

/-- **A placed operator leaves the registers of the images of the blocks of `En` alone** when the
operator leaves those of `En` alone. -/
theorem RegOff.opE [DecidableEq B] {K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ}
    {En : Finset B}
    (h : HilbertMB.RegOff K En) : HilbertMB.RegOff (opE ι K) (En.map ι) := by
  intro ε ε'
  have hsub : Enᶜ.map ι ⊆ (En.map ι)ᶜ := fun v hv => by
    obtain ⟨i, hi, rfl⟩ := Finset.mem_map.1 hv
    rw [Finset.mem_compl, Finset.mem_map' ι]
    exact Finset.mem_compl.1 hi
  by_cases he : (fun p : Sys ι => ε p.val) = fun p => ε' p.val
  · have hs : (fun σ τ => Pad.opE ι K (σ, ε) (τ, ε')) =
        op ι (Matrix.of fun σ τ => K (σ, ε ∘ ι) (τ, ε' ∘ ι)) := by
      ext σ τ
      simp only [opE_apply, op_apply, cfgE_apply, Matrix.one_apply, Prod.mk.injEq, he, and_true,
        Matrix.of_apply]
    rw [hs]
    exact (IsSupportedOn.op (h (ε ∘ ι) (ε' ∘ ι))).mono hsub
  · have hs : (fun σ τ => Pad.opE ι K (σ, ε) (τ, ε')) =
        (0 : Matrix (B₂ → Lb) (B₂ → Lb) ℂ) := by
      ext σ τ
      simp only [opE_apply, cfgE_apply, Matrix.one_apply, Prod.mk.injEq, he, and_false,
        ite_false, mul_zero, Matrix.zero_apply]
    rw [hs]
    exact Matrix.IsSupportedOn.zero _

omit [DecidableEq Lb] [DecidableEq Eb] in
/-- **A read operator leaves the registers of the blocks of `En` alone** when the operator leaves
those of their images alone. -/
theorem RegOff.resE [DecidableEq B] {K : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ}
    {En : Finset B} (h : HilbertMB.RegOff K (En.map ι)) (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    HilbertMB.RegOff (resE ι K y) En := by
  intro ε ε'
  have hT : (univ.filter fun i => ι i ∈ (En.map ι)ᶜ) = Enᶜ := by
    ext i
    simp
  have h' := IsSupportedOn.res (h ((cfg ι Eb).symm (ε, y.2)) ((cfg ι Eb).symm (ε', y.2))) y.1
  rw [hT] at h'
  exact h'

/-! ### The partial trace over the padding systems -/

variable [Fintype Lb] [Fintype Eb]

variable (ι Lb Eb) in
/-- **The partial trace over the padding systems and their environments.** -/
noncomputable def down :
    Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ →ₗ[ℂ]
      Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ :=
  partialTraceRightLM.comp (reindexLinearEquiv ℂ ℂ (cfgE ι Lb Eb) (cfgE ι Lb Eb)).toLinearMap

omit [DecidableEq Lb] [DecidableEq Eb] in
theorem down_apply (ρ : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ) :
    down ι Lb Eb ρ = partialTraceRight (ρ.submatrix (cfgE ι Lb Eb).symm (cfgE ι Lb Eb).symm) :=
  rfl

omit [Fintype Lb] [DecidableEq Lb] in
variable (ι) in
/-- **The partial trace over the environments of the padding systems.** -/
noncomputable def downEnv (E : Matrix (B₂ → Eb) (B₂ → Eb) ℂ) : Matrix (B → Eb) (B → Eb) ℂ :=
  partialTraceRight (E.submatrix (cfg ι Eb).symm (cfg ι Eb).symm)

/-- **The partial trace over the padding systems undoes a placed conjugation.** -/
theorem down_conj [DecidableEq B] (K : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ)
    (ρ : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ) :
    down ι Lb Eb (opE ι K * ρ * (opE ι K)ᴴ) = K * down ι Lb Eb ρ * Kᴴ := by
  set e := cfgE ι Lb Eb
  have hρ : ρ = (ρ.submatrix e.symm e.symm).submatrix e e := by
    simp [submatrix_submatrix]
  rw [down_apply, down_apply, opE]
  conv_lhs => rw [hρ]
  rw [conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_submatrix,
    Equiv.self_comp_symm, submatrix_id_id]
  exact partialTraceRight_kronecker_conj_of_right_isometry K 1 (by simp) _

omit [DecidableEq Lb] [DecidableEq Eb] in
/-- **The diagonal of a state summed over a readout event**, before and after the partial trace
over the padding systems. -/
theorem sum_down_diag [DecidableEq B]
    (ρ : Matrix ((B₂ → Lb) × (B₂ → Eb)) ((B₂ → Lb) × (B₂ → Eb)) ℂ) (P : (B → Lb) → Prop)
    [DecidablePred P] :
    ∑ x with P x, ∑ e, (down ι Lb Eb ρ (x, e) (x, e)).re =
      ∑ x with P (x ∘ ι), ∑ e, (ρ (x, e) (x, e)).re := by
  set c := cfgE ι Lb Eb
  have hR : ∑ x with P (x ∘ ι), ∑ e, (ρ (x, e) (x, e)).re =
      ∑ p : (B₂ → Lb) × (B₂ → Eb), if P (p.1 ∘ ι) then (ρ p p).re else 0 := by
    rw [Finset.sum_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    split_ifs <;> simp
  have key : ∀ f : (B₂ → Lb) × (B₂ → Eb) → ℝ, ∑ p, f p =
      ∑ x : B → Lb, ∑ e : B → Eb, ∑ y : (Sys ι → Lb) × (Sys ι → Eb), f (c.symm ((x, e), y)) :=
    fun f => (c.symm.sum_comp f).symm.trans (by rw [Fintype.sum_prod_type, Fintype.sum_prod_type])
  rw [hR, key, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [c, cfgE_symm_apply, cfg_symm_comp, down_apply, partialTraceRight_apply,
    submatrix_apply, Complex.re_sum]
  split_ifs <;> simp
omit [Fintype Lb] [DecidableEq Lb] in
/-- The partial trace over the padding environments of a state equal to `|y⟩⟨y|` there. -/
theorem downEnv_kronecker (E : Matrix (B → Eb) (B → Eb) ℂ) (y : Sys ι → Eb) :
    downEnv ι ((E ⊗ₖ vecMulVec (Pi.single y 1) (star (Pi.single y 1))).submatrix (cfg ι Eb)
      (cfg ι Eb)) = E := by
  rw [downEnv, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id,
    partialTraceRight_kronecker]
  simp [trace, vecMulVec_apply, Pi.single_apply]

omit [Fintype Lb] [DecidableEq Lb] [DecidableEq Eb] in
theorem posSemidef_downEnv {E : Matrix (B₂ → Eb) (B₂ → Eb) ℂ}
    (hE : E.PosSemidef) : (downEnv ι E).PosSemidef :=
  (hE.submatrix _).partialTraceRight

omit [Fintype Lb] [DecidableEq Lb] [DecidableEq Eb] in
theorem trace_downEnv [DecidableEq B] (E : Matrix (B₂ → Eb) (B₂ → Eb) ℂ) :
    (downEnv ι E).trace = E.trace := by
  rw [downEnv, trace_partialTraceRight, trace_submatrix_equiv]

end OpE

/-- A matrix of trace one has a nonempty index type. -/
theorem nonempty_of_trace_eq_one {X : Type} [Fintype X] {E : Matrix X X ℂ} (h : E.trace = 1) :
    Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  simp [Matrix.trace] at h

/-! ### Ideal locations -/

section Ideal

variable [Fintype B₂] {Lb Eb : Type} [DecidableEq B] [Fintype Lb] [DecidableEq Lb] [Fintype Eb]
  [DecidableEq Eb]

omit [Fintype Lb] in
variable (ι) in
/-- **An ideal location, placed on the image of `ι`, is an ideal location of the placed
instrument.** -/
theorem idealCM_opE {G : KFam (B → Lb)} {K : KFam ((B → Lb) × (B → Eb))} {cl : K.idx → G.idx}
    (h : IdealCM G K cl) :
    IdealCM ⟨G.idx, fun a => op ι (G.op a)⟩ ⟨K.idx, fun k => opE ι (K.op k)⟩ cl := by
  obtain ⟨A, hA, hs⟩ := h
  refine ⟨fun k => op ι (A k), fun k => ?_, fun a => ?_⟩
  · change opE ι (K.op k) = op ι (G.op (cl k)) ⊗ₖ op ι (A k)
    rw [hA k, opE_kronecker]
  · rw [← op_one (ι := ι), ← hs a, Pad.op_sum]
    simp only [op_mul, op_conjTranspose]

omit [Fintype Lb] in
variable (ι) in
/-- **An ideal location of a placed instrument, acting on the image of `ι` and its environments,
read on the image of `ι` is an ideal location of the instrument.** -/
theorem idealCM_resE {G : KFam (B → Lb)} (hG : ∀ a, G.op a ≠ 0)
    {K : KFam ((B₂ → Lb) × (B₂ → Eb))} {cl : K.idx → G.idx}
    (h : IdealCM ⟨G.idx, fun a => op ι (G.op a)⟩ K cl)
    (hK : ∀ k, HilbertMB.IsBlockLocal (K.op k) (univ.map ι)) (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    IdealCM G ⟨K.idx, fun k => resE ι (K.op k) y⟩ cl := by
  obtain ⟨A, hA, hs⟩ := h
  have hAk : ∀ k, op ι (res ι (A k) y.2) = A k := fun k => by
    refine op_res ?_ _
    refine HilbertMB.IsBlockLocal.of_kronecker (X := op ι (G.op (cl k))) ?_
      (IsSupportedOn.op (Matrix.isSupportedOn_univ _)) fun h0 => hG (cl k) ?_
    · have h := hK k
      rw [hA k] at h
      exact h
    · simpa using congrArg (fun X => res ι X y.1) h0
  refine ⟨fun k => res ι (A k) y.2, fun k => ?_, fun a => ?_⟩
  · change resE ι (K.op k) y = G.op (cl k) ⊗ₖ res ι (A k) y.2
    rw [hA k]
    change resE ι (op ι (G.op (cl k)) ⊗ₖ A k) y = _
    rw [resE_kronecker, res_op]
  · apply op_injective (ι := ι) y.2
    rw [Pad.op_sum]
    simp only [op_mul, op_conjTranspose, hAk]
    rw [hs a, op_one]

end Ideal

end Pad

/-! ### The padded circuit -/

namespace CMCircuit

open Pad

variable {n : ℕ} {B B₂ Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype B₂] [DecidableEq B₂]
  [Fintype Lb] [DecidableEq Lb] [Zero Lb] (ι : B ↪ B₂) (C : CMCircuit n (B → Lb) M Out)

/-- **The padded circuit** (used for the levels of Definition 14.1 with environment blocks): the
circuit `C` on the systems `B`, placed along `ι : B ↪ B₂`. Each location acts as the location of
`C` on the image of `ι` and as the identity on the padding systems; the padding systems start in
`|0⟩`; the memory and its processing are those of `C`, and the readout reads the image of `ι`
only.

It is reducible, so that the outcomes of the padded circuit are those of `C` at every
transparency. -/
@[reducible]
def pad : CMCircuit n (B₂ → Lb) M Out where
  O := C.O
  gate j m o := Pad.op ι (C.gate j m o)
  gate_proj j m :=
    { tp := by
        have h : ∑ o, (C.gate j m o)ᴴ * C.gate j m o = 1 := (C.gate_proj j m).tp
        change ∑ o, (Pad.op ι (C.gate j m o))ᴴ * Pad.op ι (C.gate j m o) = 1
        rw [← op_one (ι := ι), ← h, Pad.op_sum]
        simp only [op_mul, op_conjTranspose]
      ne := fun a ha => (C.gate_proj j m).ne a (by
        have h : Pad.op ι (C.gate j m a) = 0 := ha
        simpa using congrArg (fun X => res ι X 0) h)
      orth := fun a b hab => by
        change (Pad.op ι (C.gate j m a))ᴴ * Pad.op ι (C.gate j m a) *
          ((Pad.op ι (C.gate j m b))ᴴ * Pad.op ι (C.gate j m b)) = 0
        have h : (C.gate j m a)ᴴ * C.gate j m a * ((C.gate j m b)ᴴ * C.gate j m b) = 0 :=
          (C.gate_proj j m).orth a b hab
        rw [← op_conjTranspose, ← op_conjTranspose, ← op_mul, ← op_mul, ← op_mul, h, op_zero] }
  upd := C.upd
  input σ := if (fun p : Sys ι => σ p.val) = 0 then C.input (σ ∘ ι) else 0
  input_norm := by
    have h := C.input_norm
    simp only [dotProduct, Pi.star_apply] at h ⊢
    rw [← (cfg ι Lb).symm.sum_comp, Fintype.sum_prod_type]
    simp only [cfg_symm_comp, cfg_symm_sys]
    rw [← h]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single (0 : Sys ι → Lb)]
    · simp
    · intro y _ hy
      simp [hy]
    · simp
  m0 := C.m0
  read m σ := C.read m (σ ∘ ι)

theorem pad_gate (j : Fin (n + 2)) (m : M) (o : C.O j) :
    (C.pad ι).gate j m o = Pad.op ι (C.gate j m o) :=
  rfl

theorem pad_upd : (C.pad ι).upd = C.upd :=
  rfl

theorem pad_m0 : (C.pad ι).m0 = C.m0 :=
  rfl

theorem pad_read (m : M) (σ : B₂ → Lb) : (C.pad ι).read m σ = C.read m (σ ∘ ι) :=
  rfl

/-- **The gates of the padded circuit act on the images of the blocks.** -/
theorem GateLocal.pad {blk : Fin (n + 2) → Finset B} (h : C.GateLocal blk) :
    (C.pad ι).GateLocal fun j => (blk j).map ι :=
  fun j m o => IsSupportedOn.op (h j m o)

/-- The instrument of a location of the padded circuit read on the image of `ι`, the padding
systems in `|0⟩`. -/
def unpadGate {O : Type} (g : O → Matrix (B₂ → Lb) (B₂ → Lb) ℂ) : O → Matrix (B → Lb) (B → Lb) ℂ :=
  fun o => res ι (g o) 0

@[simp]
theorem unpadGate_pad (j : Fin (n + 2)) (m : M) : unpadGate ι ((C.pad ι).gate j m) = C.gate j m :=
  funext fun _ => res_op _ _

/-- **The input state of the padded circuit, traced over the padding systems.** -/
theorem down_inState_pad {Eb : Type} [Fintype Eb]
    (E : Matrix (B₂ → Eb) (B₂ → Eb) ℂ) :
    down ι Lb Eb ((C.pad ι).inState ⊗ₖ E) = C.inState ⊗ₖ downEnv ι E := by
  ext ⟨x, e⟩ ⟨x', e'⟩
  rw [down_apply, partialTraceRight_apply, Fintype.sum_prod_type]
  simp only [submatrix_apply, cfgE_symm_apply, kroneckerMap_apply, inState, vecMulVec_apply,
    Pi.star_apply, downEnv, partialTraceRight_apply]
  change ∑ y : Sys ι → Lb, ∑ z : Sys ι → Eb,
      (if (fun p : Sys ι => (cfg ι Lb).symm (x, y) p.val) = 0 then
        C.input ((cfg ι Lb).symm (x, y) ∘ ι) else 0) *
      star (if (fun p : Sys ι => (cfg ι Lb).symm (x', y) p.val) = 0 then
        C.input ((cfg ι Lb).symm (x', y) ∘ ι) else 0) *
      E ((cfg ι Eb).symm (e, z)) ((cfg ι Eb).symm (e', z)) = _
  simp only [cfg_symm_comp, cfg_symm_sys]
  rw [Finset.sum_eq_single (0 : Sys ι → Lb), Finset.mul_sum]
  · simp
  · intro y _ hy
    simp [hy]
  · simp

namespace ViewRealization

variable {C} [Fintype M] [DecidableEq M] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

omit [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb] in
/-- The state of a realization before the first location. -/
theorem state_zero_apply {L : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
    {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
    (r : C.ViewRealization R F) (m : M) :
    r.toRealization.state 0 m = if m = C.m0 then C.inState ⊗ₖ r.env else 0 := by
  rw [Realization.state, CKFam.chain, CKFam.step_one]
  exact Pi.single_apply _ _ _

/-- **Realizations with placed Kraus operators evolve alike**: if the Kraus operators of a
realization of the padded circuit are those of a realization of the circuit placed on the image
of `ι`, with the same outcomes, and the initial states agree after the partial trace over the
padding systems, so do the states after every number of locations. -/
theorem state_pad {F F' : Finset (Fin (n + 2))} (r : C.ViewRealization (B → Eb) F)
    (r' : (C.pad ι).ViewRealization (B₂ → Eb) F') (eI : ∀ j, r.I j ≃ r'.I j)
    (hop : ∀ j m k, r'.op j ((C.pad ι).gate j m) (eI j k) = opE ι (r.op j (C.gate j m) k))
    (hout : ∀ j m k, r'.outc j ((C.pad ι).gate j m) (eI j k) = r.outc j (C.gate j m) k)
    (h0 : down ι Lb Eb ((C.pad ι).inState ⊗ₖ r'.env) = C.inState ⊗ₖ r.env) (t : ℕ) (m : M) :
    down ι Lb Eb (r'.toRealization.state t m) = r.toRealization.state t m := by
  induction t generalizing m with
  | zero =>
    rw [state_zero_apply, state_zero_apply]
    by_cases h : m = C.m0
    · rw [ite_eq_left h, ite_eq_left h]
      exact h0
    · rw [ite_eq_right h, ite_eq_right h]
      exact map_zero _
  | succ t ih =>
    rw [Realization.state_succ, Realization.state_succ]
    simp only [Realization.locN]
    split_ifs with ht
    · simp only [CKFam.step, map_sum]
      refine Finset.sum_congr rfl fun m₀ _ => ?_
      refine (Fintype.sum_equiv (eI ⟨t, ht⟩) _ _ fun k => ?_).symm
      change (if C.upd _ m₀ (r.outc _ (C.gate _ m₀) k) = m then
          r.op _ (C.gate _ m₀) k * r.toRealization.state t m₀ * (r.op _ (C.gate _ m₀) k)ᴴ
        else 0) =
        down ι Lb Eb (if C.upd _ m₀ (r'.outc _ ((C.pad ι).gate _ m₀) (eI _ k)) = m then
          r'.op _ ((C.pad ι).gate _ m₀) (eI _ k) * r'.toRealization.state t m₀ *
            (r'.op _ ((C.pad ι).gate _ m₀) (eI _ k))ᴴ else 0)
      rw [hout ⟨t, ht⟩ m₀ k, hop ⟨t, ht⟩ m₀ k]
      split_ifs
      · rw [down_conj, ih m₀]
      · exact (map_zero _).symm
    · rw [CKFam.step_one, CKFam.step_one]
      exact ih m

/-- **Realizations with placed Kraus operators have the same outcome distribution.** -/
theorem out_pad {F F' : Finset (Fin (n + 2))} [DecidableEq Out] (r : C.ViewRealization (B → Eb) F)
    (r' : (C.pad ι).ViewRealization (B₂ → Eb) F') (eI : ∀ j, r.I j ≃ r'.I j)
    (hop : ∀ j m k, r'.op j ((C.pad ι).gate j m) (eI j k) = opE ι (r.op j (C.gate j m) k))
    (hout : ∀ j m k, r'.outc j ((C.pad ι).gate j m) (eI j k) = r.outc j (C.gate j m) k)
    (h0 : down ι Lb Eb ((C.pad ι).inState ⊗ₖ r'.env) = C.inState ⊗ₖ r.env) :
    r'.out = r.out := by
  funext o
  simp only [ViewRealization.out, Realization.out]
  refine Finset.sum_congr rfl fun m _ => ?_
  exact (sum_down_diag (ι := ι) (r'.toRealization.state (n + 2) m)
    fun x => C.read m x = o).symm.trans
      (congrArg (fun X : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ =>
        ∑ x with C.read m x = o, ∑ e, (X (x, e) (x, e)).re)
        (state_pad ι r r' eI hop hout h0 (n + 2) m))

/-- **A realization of the circuit as a realization of the padded circuit**: the Kraus operators
placed on the image of `ι`, the environments of the padding systems in the state `|y⟩⟨y|`. -/
noncomputable def padR {F : Finset (Fin (n + 2))} (r : C.ViewRealization (B → Eb) F)
    (y : Sys ι → Eb) : (C.pad ι).ViewRealization (B₂ → Eb) F where
  env := (r.env ⊗ₖ vecMulVec (Pi.single y 1) (star (Pi.single y 1))).submatrix (cfg ι Eb)
    (cfg ι Eb)
  env_psd := (r.env_psd.kronecker (posSemidef_vecMulVec_self_star _)).submatrix _
  env_trace := by
    rw [trace_submatrix_equiv, trace_kronecker, r.env_trace]
    simp [trace, vecMulVec_apply, Pi.single_apply]
  I := r.I
  op j g k := opE ι (r.op j (unpadGate ι g) k)
  outc j g k := r.outc j (unpadGate ι g) k
  tp j m := by
    rw [unpadGate_pad ι C j m, ← opE_one (ι := ι), ← r.tp j m, opE_sum]
    simp only [opE_mul, opE_conjTranspose]
  ideal j hj m := by
    change IdealCM ((C.pad ι).gateK j m)
      ⟨r.I j, fun k => opE ι (r.op j (unpadGate ι ((C.pad ι).gate j m)) k)⟩
      (r.outc j (unpadGate ι ((C.pad ι).gate j m)))
    rw [unpadGate_pad]
    exact idealCM_opE ι (r.ideal j hj m)

omit [Fintype M] [DecidableEq M] in
theorem padR_op_gate {F : Finset (Fin (n + 2))} (r : C.ViewRealization (B → Eb) F)
    (y : Sys ι → Eb) (j : Fin (n + 2)) (m : M) (k : r.I j) :
    (((r.padR ι y).loc j).fam m).op k = opE ι (r.op j (C.gate j m) k) := by
  change opE ι (r.op j (unpadGate ι ((C.pad ι).gate j m)) k) = _
  rw [unpadGate_pad]

/-- **Placing a realization does not change its outcome distribution.** -/
theorem out_padR {F : Finset (Fin (n + 2))} [DecidableEq Out] (r : C.ViewRealization (B → Eb) F)
    (y : Sys ι → Eb) : (r.padR ι y).out = r.out :=
  out_pad ι r (r.padR ι y) (fun _ => Equiv.refl _) (fun j m k => padR_op_gate ι r y j m k)
    (fun j m k => by
      change r.outc j (unpadGate ι ((C.pad ι).gate j m)) k = _
      rw [unpadGate_pad])
    (by rw [down_inState_pad]; exact congrArg _ (downEnv_kronecker (ι := ι) r.env y))

/-- **A realization of the padded circuit read on the image of `ι`**, when its Kraus operators act
on the image of `ι` and its environments: the Kraus operators read at the configuration `y` of
the padding systems and their environments, the environment traced over the environments of the
padding systems. -/
noncomputable def unpad {F : Finset (Fin (n + 2))} (r' : (C.pad ι).ViewRealization (B₂ → Eb) F)
    (hloc : ∀ j m k, HilbertMB.IsBlockLocal (r'.op j ((C.pad ι).gate j m) k) (univ.map ι))
    (y : (Sys ι → Lb) × (Sys ι → Eb)) : C.ViewRealization (B → Eb) F where
  env := downEnv ι r'.env
  env_psd := posSemidef_downEnv r'.env_psd
  env_trace := by rw [trace_downEnv, r'.env_trace]
  I := r'.I
  op j g k := resE ι (r'.op j (fun o => Pad.op ι (g o)) k) y
  outc j g k := r'.outc j (fun o => Pad.op ι (g o)) k
  tp j m := by
    change ∑ k, (resE ι (r'.op j ((C.pad ι).gate j m) k) y)ᴴ *
      resE ι (r'.op j ((C.pad ι).gate j m) k) y = 1
    rw [← resE_opE (ι := ι) (∑ k, _) y, opE_sum]
    simp only [opE_mul, opE_conjTranspose, opE_resE (hloc j m _)]
    rw [r'.tp j m, resE_one]
  ideal j hj m := idealCM_resE ι (G := C.gateK j m) (C.gate_proj j m).ne (r'.ideal j hj m)
    (hloc j m) y

/-- **Reading a realization on the image of `ι` does not change its outcome distribution.** -/
theorem out_unpad {F : Finset (Fin (n + 2))} [DecidableEq Out]
    (r' : (C.pad ι).ViewRealization (B₂ → Eb) F)
    (hloc : ∀ j m k, HilbertMB.IsBlockLocal (r'.op j ((C.pad ι).gate j m) k) (univ.map ι))
    (y : (Sys ι → Lb) × (Sys ι → Eb)) : (r'.unpad ι hloc y).out = r'.out :=
  (out_pad ι (r'.unpad ι hloc y) r' (fun _ => Equiv.refl _)
    (fun j m k => (opE_resE (hloc j m k) y).symm) (fun _ _ _ => rfl)
    (down_inState_pad ι C r'.env)).symm

omit [Fintype M] [DecidableEq M] in
/-- **Placing a realization keeps it in the class with environment blocks**, the blocks and the
environment blocks carried along `ι`. -/
theorem meets_padR {r : C.ViewRealization (B → Eb) univ} {Φ : Finset (Fin (n + 2))}
    {blk : Fin (n + 2) → Finset B} {En : Finset B}
    (hr : r.Meets Φ (C.idealCond _) (C.envCond blk En Eb)) (y : Sys ι → Eb) :
    (r.padR ι y).Meets Φ ((C.pad ι).idealCond _)
      ((C.pad ι).envCond (fun j => (blk j).map ι) (En.map ι) Eb) := by
  refine ⟨fun j hj m => ?_, fun j m => ?_⟩
  · change IdealCM ((C.pad ι).gateK j m)
      ⟨r.I j, fun k => opE ι (r.op j (unpadGate ι ((C.pad ι).gate j m)) k)⟩
      (r.outc j (unpadGate ι ((C.pad ι).gate j m)))
    rw [unpadGate_pad]
    exact idealCM_opE ι (hr.1 j hj m)
  · intro (k : r.I j)
    rw [padR_op_gate ι r y j m k]
    exact ⟨IsBlockLocal.opE (hr.2 j m k).1, RegOff.opE (hr.2 j m k).2⟩

omit [Fintype M] [DecidableEq M] in
/-- A realization of the padded circuit in the class with the blocks and the environment blocks
carried along `ι` acts on the image of `ι` and its environments. -/
theorem Meets.isBlockLocal_univ {r' : (C.pad ι).ViewRealization (B₂ → Eb) univ}
    {Φ : Finset (Fin (n + 2))} {blk : Fin (n + 2) → Finset B} {En : Finset B}
    (hr' : r'.Meets Φ ((C.pad ι).idealCond _)
      ((C.pad ι).envCond (fun j => (blk j).map ι) (En.map ι) Eb)) (j : Fin (n + 2)) (m : M)
    (k : r'.I j) : HilbertMB.IsBlockLocal (r'.op j ((C.pad ι).gate j m) k) (univ.map ι) :=
  Matrix.IsSupportedOn.mono (hr'.2 j m k).1 (Finset.map_subset_map.2 (subset_univ _))

omit [Fintype M] [DecidableEq M] in
/-- **Reading a realization of the padded circuit on the image of `ι` keeps it in the class with
environment blocks.** -/
theorem meets_unpad {r' : (C.pad ι).ViewRealization (B₂ → Eb) univ} {Φ : Finset (Fin (n + 2))}
    {blk : Fin (n + 2) → Finset B} {En : Finset B}
    (hr' : r'.Meets Φ ((C.pad ι).idealCond _)
      ((C.pad ι).envCond (fun j => (blk j).map ι) (En.map ι) Eb))
    (y : (Sys ι → Lb) × (Sys ι → Eb)) :
    (r'.unpad ι (hr'.isBlockLocal_univ ι) y).Meets Φ (C.idealCond _) (C.envCond blk En Eb) := by
  refine ⟨fun j hj m => idealCM_resE ι (G := C.gateK j m) (C.gate_proj j m).ne (hr'.1 j hj m)
    (hr'.isBlockLocal_univ ι j m) y, fun j m k => ⟨?_, RegOff.resE (hr'.2 j m k).2 y⟩⟩
  have h : HilbertMB.IsBlockLocal (resE ι (r'.op j ((C.pad ι).gate j m) k) y)
      (univ.filter fun i => ι i ∈ (blk j).map ι) := IsBlockLocal.resE (hr'.2 j m k).1 y
  have hb : (univ.filter fun i => ι i ∈ (blk j).map ι) = blk j := by
    ext i
    simp
  rw [hb] at h
  exact h

end ViewRealization

/-- **Padding does not change the ideal outcome distribution.** -/
theorem ideal_pad [Fintype M] [DecidableEq M] [DecidableEq Out] : (C.pad ι).ideal = C.ideal := by
  have h := (C.trivialViewRealization (B → Unit) fun _ => ()).out_padR ι fun _ => ()
  rwa [ViewRealization.out_eq_ideal_of_empty, ViewRealization.out_eq_ideal_of_empty] at h

section Noisy

variable [Fintype M] [DecidableEq M] [Fintype Out] [DecidableEq Out]
  (blk : Fin (n + 2) → Finset B) (En : Finset B)

/-- **Every realization of the padded circuit is a realization of the circuit**, for the noise of
Definition 14.1 with environment blocks, the blocks of the locations and the environment blocks
carried along `ι`, with the same fault path. -/
theorem noisyEnvAny_pad_realizedIn :
    ((C.pad ι).noisyEnvAny (fun j => (blk j).map ι) (En.map ι)).RealizedIn
      (C.noisyEnvAny blk En) := by
  rintro Φ ⟨i, r', hr'⟩
  obtain ⟨ε⟩ := nonempty_of_trace_eq_one r'.env_trace
  have hr'' : r'.Meets Φ ((C.pad ι).idealCond _)
      ((C.pad ι).envCond (fun j => (blk j).map ι) (En.map ι) i.1) := hr'
  have hloc := ViewRealization.Meets.isBlockLocal_univ ι hr''
  exact ⟨⟨i, r'.unpad ι hloc (0, fun p => ε p.val), ViewRealization.meets_unpad ι hr'' _⟩,
    ViewRealization.out_unpad ι r' hloc _⟩

/-- **Every realization of the circuit is a realization of the padded circuit**, for the noise of
Definition 14.1 with environment blocks, the blocks of the locations and the environment blocks
carried along `ι`, with the same fault path.

The systems `B` are nonempty: otherwise an environment of the circuit may be a single state while
the padded circuit needs a state of the environments of the padding systems. -/
theorem realizedIn_noisyEnvAny_pad [Nonempty B] :
    (C.noisyEnvAny blk En).RealizedIn
      ((C.pad ι).noisyEnvAny (fun j => (blk j).map ι) (En.map ι)) := by
  rintro Φ ⟨i, r, hr⟩
  obtain ⟨ε⟩ := nonempty_of_trace_eq_one r.env_trace
  have hr' : r.Meets Φ (C.idealCond _) (C.envCond blk En i.1) := hr
  exact ⟨⟨i, _, ViewRealization.meets_padR ι hr' fun _ => ε (Classical.arbitrary B)⟩,
    ViewRealization.out_padR ι r _⟩

end Noisy

end CMCircuit

end HilbertStrip
