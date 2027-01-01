/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Memory
import Mathlib.Algebra.Algebra.Operations

/-!
# Lemma 15.7 for a general protocol: fault runs of a circuit over an alphabet

Gottesman, Section 15.8.3. The fault-path operators of eq. (15.59) perform the ideal operation of
every location outside the fault path `Φ` and any operation on the qubits of the locations of `Φ`.
This file describes, for a circuit over a gate alphabet (`HilbertMB.Kit.ACircuit`) and a fixed
record of the outcomes of its locations, the space of the operators that such a run performs on
the register: the span of the products, in time order, of any operators on the systems of the
locations of `Φ` and of the Kraus operators of the outcomes in the record at the other
locations. The record fixes the memory of the classical controller, so it fixes the gate at every
location. Of an outcome only its visible part enters the memory; an ideal location with a given
visible outcome performs any combination of the Kraus operators with this visible part.

The locations are indexed by any type, so that the same definition serves for a circuit, for a
gadget alone and for the compiled circuit with its locations named by gadgets.

## Main definitions

* `Kit.liftA`: placing an operator along an embedding, as an algebra homomorphism.
* `Kit.LocData`: the shapes, positions, parameters and memory updates of a family of locations.
* `Kit.locSp`: the operators a location may perform.
* `Kit.LocData.ops`: **the operators of the runs through a list of locations.**
* `Kit.LocData.memL`: the memory after a list of locations.
* `Kit.ACircuit.runV`, `Kit.ACircuit.runSpan`: **the amplitude vectors of the fault runs on `Φ`.**

## Main statements

* `Kit.LocData.ops_append`, `Kit.LocData.ops_comap`: the runs through two lists in sequence, and
  through locations named differently.
* `Kit.mem_locSp_map_iff_of_fault`: at a faulty location every operator supported on its systems
  is allowed.
* `Kit.LocData.ops_mono`: more faults allow more operators.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, eqs. (15.55)-(15.60).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section LiftA

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- **Placing an operator along an embedding**, as a homomorphism of algebras. -/
noncomputable def liftA (ι : α ↪ β) :
    Matrix (α → Lb) (α → Lb) ℂ →ₐ[ℂ] Matrix (β → Lb) (β → Lb) ℂ where
  toFun := lift ι
  map_one' := lift_one ι
  map_mul' := lift_mul ι
  map_zero' := lift_zero ι
  map_add' N N' := by
    ext σ τ
    simp only [lift_apply, Matrix.add_apply]
    split_ifs <;> simp
  commutes' c := by
    have h : lift ι (c • (1 : Matrix (α → Lb) (α → Lb) ℂ)) = c • lift ι 1 := by
      ext σ τ
      simp only [lift_apply, Matrix.smul_apply]
      split_ifs <;> simp
    rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, h, lift_one]

theorem liftA_apply (ι : α ↪ β) (N : Matrix (α → Lb) (α → Lb) ℂ) : liftA ι N = lift ι N := rfl

/-- Placing along two embeddings in succession. -/
theorem liftA_trans {γ : Type} [Fintype γ] [DecidableEq γ] (κ : γ ↪ α) (ι : α ↪ β) :
    liftA (Lb := Lb) (κ.trans ι) = (liftA ι).comp (liftA κ) :=
  AlgHom.ext fun N => lift_trans κ ι N

end LiftA

/-! ### Locations with a memory -/

/-- **The data of a family of locations** `I` over the alphabet `A`, on the systems `V` with the
memory `Mm`: the shape, the systems, the parameter chosen from the memory, and the update of the
memory by the visible outcome. -/
structure LocData (A : Alphabet Lb) (V Mm I : Type) where
  /-- The shape of each location. -/
  sh : I → A.Sh
  /-- The systems of each location. -/
  pos : ∀ i, Fin (A.ar (sh i)) ↪ V
  /-- The parameter chosen from the memory. -/
  sel : ∀ i, Mm → A.P (sh i)
  /-- The update of the memory. -/
  upd : ∀ i, Mm → A.Ov (sh i) → Mm

/-- The locations of a program. -/
def Prog.data {A : Alphabet Lb} {V Mm : Type} {n : ℕ} (P : Prog A V Mm n) :
    LocData A V Mm (Fin (n + 2)) :=
  ⟨P.sh, P.pos, P.sel, P.upd⟩

/-- **The operators that a location of the shape `σ` may perform** when its visible outcome is
`v`, on its own systems: any operator if it is faulty, and otherwise the combinations of the Kraus
operators of its instrument with the visible outcome `v`. -/
def locSp {A : Alphabet Lb} (σ : A.Sh) (F : Prop) (p : A.P σ) (v : A.Ov σ) :
    Submodule ℂ (Matrix (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) ℂ) :=
  Submodule.span ℂ {N | F ∨ ∃ o, A.vis σ o = v ∧ N = A.gate σ p o}

theorem locSp_of_fault {A : Alphabet Lb} {σ : A.Sh} {F : Prop} (h : F) (p : A.P σ)
    (v : A.Ov σ) : locSp σ F p v = ⊤ :=
  eq_top_iff.2 fun _ _ => Submodule.subset_span (Or.inl h)

theorem locSp_mono {A : Alphabet Lb} {σ : A.Sh} {F F' : Prop} (h : F → F') (p : A.P σ)
    (v : A.Ov σ) : locSp σ F p v ≤ locSp σ F' p v :=
  Submodule.span_mono fun _ hN => hN.imp_left h

/-- **A faulty location performs any operator supported on its systems**, and no other. -/
theorem mem_locSp_map_iff_of_fault {A : Alphabet Lb} {σ : A.Sh} {V : Type} [Fintype V]
    [DecidableEq V] (pos : Fin (A.ar σ) ↪ V) {F : Prop} (h : F) (p : A.P σ) (v : A.Ov σ)
    (N : Matrix (V → Lb) (V → Lb) ℂ) :
    N ∈ (locSp σ F p v).map (liftA pos).toLinearMap ↔
      Matrix.IsSupportedOn (X := fun _ : V => Lb) N (univ.map pos) := by
  rw [locSp_of_fault h]
  constructor
  · rintro ⟨N', -, rfl⟩
    exact isSupportedOn_lift pos N'
  · intro hN
    obtain ⟨M, rfl⟩ := Matrix.isSupportedOn_iff_exists_placeOn.1 hN
    refine ⟨M.submatrix (Equiv.ofBijective _ (liftRestr_bijective pos)).symm
      (Equiv.ofBijective _ (liftRestr_bijective pos)).symm, trivial, ?_⟩
    change lift pos _ = _
    rw [lift_eq_placeOn]
    congr 1
    ext c c'
    simp only [submatrix_apply]
    congr 1
    · exact (Equiv.ofBijective _ (liftRestr_bijective pos)).symm_apply_apply c
    · exact (Equiv.ofBijective _ (liftRestr_bijective pos)).symm_apply_apply c'

namespace LocData

variable {A : Alphabet Lb} {V Mm I : Type} (D : LocData A V Mm I)

/-- The memory after the locations of a list with the visible outcomes `v`. -/
def memL (v : ∀ i, A.Ov (D.sh i)) (l : List I) (m : Mm) : Mm :=
  l.foldl (fun m i => D.upd i m (v i)) m

theorem memL_append (v : ∀ i, A.Ov (D.sh i)) (l₁ l₂ : List I) (m : Mm) :
    D.memL v (l₁ ++ l₂) m = D.memL v l₂ (D.memL v l₁ m) :=
  List.foldl_append

variable [Fintype V] [DecidableEq V]

/-- **The operators of the runs through a list of locations** with the visible outcomes `v`, the
memory being `m` before the first one and the locations in `F` being faulty: the span of the
products, in time order, of the operators the locations may perform. -/
noncomputable def ops (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) :
    List I → Mm → Submodule ℂ (Matrix (V → Lb) (V → Lb) ℂ)
  | [], _ => 1
  | i :: l, m => ops F v l (D.upd i m (v i)) *
      (locSp (D.sh i) (F i) (D.sel i m) (v i)).map (liftA (D.pos i)).toLinearMap

theorem ops_nil (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (m : Mm) : D.ops F v [] m = 1 := rfl

theorem ops_cons (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (i : I) (l : List I) (m : Mm) :
    D.ops F v (i :: l) m = D.ops F v l (D.upd i m (v i)) *
      (locSp (D.sh i) (F i) (D.sel i m) (v i)).map (liftA (D.pos i)).toLinearMap := rfl

/-- **The runs through two lists in sequence.** -/
theorem ops_append (F : I → Prop) (v : ∀ i, A.Ov (D.sh i)) (l₁ l₂ : List I) (m : Mm) :
    D.ops F v (l₁ ++ l₂) m = D.ops F v l₂ (D.memL v l₁ m) * D.ops F v l₁ m := by
  induction l₁ generalizing m with
  | nil => exact (mul_one _).symm
  | cons i l ih =>
    rw [List.cons_append, ops_cons, ops_cons, ih, mul_assoc]
    rfl

/-- **More faults allow more operators.** -/
theorem ops_mono {F F' : I → Prop} (h : ∀ i, F i → F' i) (v : ∀ i, A.Ov (D.sh i)) (l : List I)
    (m : Mm) : D.ops F v l m ≤ D.ops F' v l m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons i l ih =>
    exact Submodule.mul_le.2 fun N hN N' hN' => Submodule.mul_mem_mul (ih _ hN)
      (Submodule.map_mono (locSp_mono (h i) _ _) hN')

/-- The locations named by another type. -/
def comap {I' : Type} (e : I' → I) : LocData A V Mm I' :=
  ⟨fun i => D.sh (e i), fun i => D.pos (e i), fun i => D.sel (e i), fun i => D.upd (e i)⟩

omit [Fintype V] [DecidableEq V] in
theorem memL_comap {I' : Type} (e : I' → I) (v : ∀ i, A.Ov (D.sh i)) (l : List I') (m : Mm) :
    (D.comap e).memL (fun i => v (e i)) l m = D.memL v (l.map e) m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih => exact ih _

/-- **The runs do not depend on the names of the locations.** -/
theorem ops_comap {I' : Type} (e : I' → I) {F : I → Prop} {F' : I' → Prop}
    (hF : ∀ i, F' i ↔ F (e i)) (v : ∀ i, A.Ov (D.sh i)) (l : List I') (m : Mm) :
    (D.comap e).ops F' (fun i => v (e i)) l m = D.ops F v (l.map e) m := by
  induction l generalizing m with
  | nil => rfl
  | cons i l ih =>
    refine congrArg₂ (· * ·) (ih _) ?_
    have h : F' i = F (e i) := propext (hF i)
    change (locSp (D.sh (e i)) (F' i) _ _).map _ = _
    rw [h]
    rfl

end LocData

/-! ### The fault runs of a circuit -/

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- **The records of a circuit**: an outcome for every location. -/
abbrev Rec : Type := ∀ j, A.O (C.prog.sh j)

/-- The visible parts of the outcomes of a record. -/
def visR (o : C.Rec) (j : Fin (n + 2)) : A.Ov (C.prog.sh j) := A.vis _ (o j)

/-- Applying an operator to the input state, as a linear map. -/
noncomputable def onInput : Matrix (B → Lb) (B → Lb) ℂ →ₗ[ℂ] (B → Lb) → ℂ :=
  (Matrix.mulVecBilin ℂ ℂ).flip C.input

theorem onInput_apply (N : Matrix (B → Lb) (B → Lb) ℂ) : C.onInput N = N *ᵥ C.input := rfl

/-- **The vectors of the register reached by the fault runs on `Φ` with the visible outcomes
`v`**, from the input state of the circuit. -/
noncomputable def runV (Φ : Finset (Fin (n + 2))) (v : ∀ j, A.Ov (C.prog.sh j)) :
    Submodule ℂ ((B → Lb) → ℂ) :=
  (C.prog.data.ops (· ∈ Φ) v (List.finRange (n + 2)) C.m0).map C.onInput

/-- **The amplitude vectors of the fault runs on `Φ`** (Gottesman, eqs. (15.59), (15.60)): the
vectors on the records and the configurations of the register whose slice at every record is a
combination of fault runs with the outcomes of this record. -/
noncomputable def runSpan (Φ : Finset (Fin (n + 2))) : Submodule ℂ (C.Rec × (B → Lb) → ℂ) where
  carrier := {ξ | ∀ o, (fun q => ξ (o, q)) ∈ C.runV Φ (C.visR o)}
  add_mem' h h' o := Submodule.add_mem _ (h o) (h' o)
  zero_mem' _ := Submodule.zero_mem _
  smul_mem' c _ h o := Submodule.smul_mem _ c (h o)

theorem mem_runSpan {Φ : Finset (Fin (n + 2))} {ξ : C.Rec × (B → Lb) → ℂ} :
    ξ ∈ C.runSpan Φ ↔ ∀ o, (fun q => ξ (o, q)) ∈ C.runV Φ (C.visR o) := Iff.rfl

theorem runV_mono {Φ Φ' : Finset (Fin (n + 2))} (h : Φ ⊆ Φ') (v : ∀ j, A.Ov (C.prog.sh j)) :
    C.runV Φ v ≤ C.runV Φ' v :=
  Submodule.map_mono (LocData.ops_mono _ (fun _ hi => h hi) _ _ _)

/-- **The readout of a record and a configuration**: the readout of the circuit at the memory
reached with the outcomes of the record. -/
def readR (x : C.Rec × (B → Lb)) : Out :=
  C.read (C.prog.data.memL (C.visR x.1) (List.finRange (n + 2)) C.m0) (A.rdL ∘ x.2)

end ACircuit

end Kit

end HilbertMB
