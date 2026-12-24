/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitKraus
import FTQCLean.FT.Generic.Lemma157Pure
import FTQCLean.FT.Hamiltonian.General157Cells
import FTQCLean.FT.Hamiltonian.General157Model
import FTQCLean.FT.Noise.Hamiltonian

/-!
# The Hamiltonian noise model on a circuit over any alphabet of gates

Definition 15.2 describes the noise of a quantum computer by a Hamiltonian `H_S + H_B + H_SB`. This
file states the model for a circuit over a gate alphabet (`HilbertMB.Kit.ACircuit`), hence for the
simulations by any kit of gadgets, with a bath on any Hilbert space `H`. The computer has the
systems of the circuit and a noiseless classical cell for the outcome of every location, initially
blank. The model is `HamNoise.HamModel` on the data `HamNoise.kitData` of the circuit, with terms
continuous during each time step. During its time step a location is performed by a Hermitian
matrix on its own systems and its own cell, chosen by the noiseless classical computer from the
outcomes of the earlier time steps, whose evolution over the step is the ideal instrument of the
location with the outcome written into the cell. The coupling to the bath is a sum of terms, each
acting during a time step at one location of the step.

The main result of the companion file `KitHamiltonianFamily` is that such a model gives a locally
bounded family of fault-path operators with the rate `m η`.

## Main definitions

* `Kit.ACircuit.locCell`, `Kit.ACircuit.locAlg`: the operators of the computer at a location.
* `HamNoise.kitData C b`: the data of a circuit over an alphabet, with the initial cells `b`.
* `Kit.ACircuit.HamModel C H r`: **a Hamiltonian model of the circuit `C`** with the bath `H` and
  `r + 1` coupling terms.
* `Kit.ACircuit.HamModel.evolution`: the evolution of computer and bath;
  `Kit.ACircuit.HamModel.initI`: the initial states.

## Main statements

* `Kit.ACircuit.sysB_mem_tensAlg`: an operator on the systems of a location and the bath, as in
  Definition 15.2, is allowed as a coupling term at this location.
* `HamNoise.ideal_kitData`: the ideal instrument of a location is that of its letter.
* `Kit.ACircuit.HamModel.norm_evolution`: the evolution preserves the norm.

**Scope restriction (schedule and idle systems):** as for `QHam.HamModel`, the terms are continuous
during each time step, and the coupling acts on a system only during the time steps in which a
location acts on it; a waiting system is coupled to the bath by a wait location of the circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset

namespace HilbertMB

open HilbertStrip Compile QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb]

section Place

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The systems of an embedding as a part of the configurations, without control. -/
noncomputable def placeCell (ι : α ↪ β) : Cell (β → Lb) (α → Lb) Unit where
  get σ := σ ∘ ι
  set σ y := Function.extend ι y σ
  ctl _ := ()
  get_set _ _ := funext fun a => ι.injective.extend_apply _ _ a
  set_get σ := by
    funext b
    by_cases h : ∃ a, ι a = b
    · obtain ⟨a, rfl⟩ := h
      exact ι.injective.extend_apply _ _ a
    · exact Function.extend_apply' _ _ _ h
  set_set σ y y' := by
    funext b
    by_cases h : ∃ a, ι a = b
    · obtain ⟨a, rfl⟩ := h
      rw [ι.injective.extend_apply, ι.injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h,
        Function.extend_apply' _ _ _ h]
  ctl_set _ _ := rfl

/-- **The action of an operator placed on the systems of an embedding.** -/
theorem lift_mulVec (ι : α ↪ β) (N : Matrix (α → Lb) (α → Lb) ℂ) (ξ : (β → Lb) → ℂ)
    (σ : β → Lb) : (lift ι N *ᵥ ξ) σ = ∑ y, N (σ ∘ ι) y * ξ (Function.extend ι y σ) := by
  have h : lift ι N = (placeCell ι).op fun _ => N := by
    ext σ τ
    rw [lift_apply, Cell.op_apply]
    refine if_congr ⟨fun h => ?_, fun h b hb => ?_⟩ rfl rfl
    · funext b
      by_cases hb : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hb
        exact ι.injective.extend_apply _ _ a
      · exact (Function.extend_apply' _ _ _ hb).trans (h b fun a ha => hb ⟨a, ha⟩)
    · rw [← h]
      exact (Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hb a ha).symm
  rw [h, Cell.op_mulVec]
  rfl

end Place

namespace ACircuit

variable {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
  (C : ACircuit A n B M Out)

/-- The configurations of the systems and the cell of a location. -/
abbrev LocSp (i : Fin (n + 2)) : Type :=
  A.O (C.prog.sh i) × (Fin (A.ar (C.prog.sh i)) → Lb)

/-- The record of the outcomes of the time steps before that of the location `i`, with blank cells
from this step on. -/
def earlier (time : Fin (n + 2) → ℕ) (blank : C.Rec) (i : Fin (n + 2)) (o : C.Rec) : C.Rec :=
  fun j => if time j < time i then o j else blank j

/-- The parameter of a location for the outcomes of a record: the classical computer reads the
memory before the location. -/
def selAt (i : Fin (n + 2)) (o : C.Rec) : A.P (C.prog.sh i) :=
  C.prog.sel i (C.prog.runTo C.m0 (C.visR o) i)

/-- The parameter depends only on the outcomes of the locations before. -/
theorem selAt_congr {i : Fin (n + 2)} {o o' : C.Rec} (h : ∀ j < i, o j = o' j) :
    C.selAt i o = C.selAt i o' := by
  refine congrArg (C.prog.sel i) (C.prog.data.memL_congr (fun j hj => ?_) C.m0)
  refine congrArg (A.vis _) (h j ?_)
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 hj
  rw [List.getElem_take, List.getElem_finRange] at e
  rw [← e]
  rw [List.length_take] at hk
  exact Fin.lt_def.2 (lt_of_lt_of_le hk (min_le_left _ _))

/-- **The systems and the cell of a location**, controlled by the outcomes of the earlier time
steps. -/
noncomputable def locCell (time : Fin (n + 2) → ℕ) (blank : C.Rec) (i : Fin (n + 2)) :
    Cell (C.Rec × (B → Lb)) (C.LocSp i) C.Rec where
  get p := (p.1 i, p.2 ∘ C.prog.pos i)
  set p y := (Function.update p.1 i y.1, Function.extend (C.prog.pos i) y.2 p.2)
  ctl p := C.earlier time blank i p.1
  get_set p y := Prod.ext (Function.update_self _ _ _) ((placeCell (C.prog.pos i)).get_set p.2 y.2)
  set_get p := Prod.ext (Function.update_eq_self _ _) ((placeCell (C.prog.pos i)).set_get p.2)
  set_set p y y' := Prod.ext (Function.update_idem _ _ _)
    ((placeCell (C.prog.pos i)).set_set p.2 y.2 y'.2)
  ctl_set p y := by
    funext j
    by_cases h : time j < time i
    · have hj : j ≠ i := fun e => absurd h (by rw [e]; exact lt_irrefl _)
      simp [earlier, h, hj]
    · simp [earlier, h]

/-- **Two locations of one time step on disjoint systems are independent.** -/
theorem indep_locCell {time : Fin (n + 2) → ℕ} (blank : C.Rec) {i j : Fin (n + 2)} (hij : i ≠ j)
    (ht : time i = time j) (hd : Disjoint (C.blk i) (C.blk j)) :
    (C.locCell time blank i).Indep (C.locCell time blank j) := by
  have hpos : ∀ a b, C.prog.pos i a ≠ C.prog.pos j b := fun a b h =>
    Finset.disjoint_left.1 hd (mem_map_of_mem _ (mem_univ a)) (h ▸ mem_map_of_mem _ (mem_univ b))
  have hget : ∀ (x : B → Lb) y, Function.extend (C.prog.pos j) y x ∘ C.prog.pos i =
      x ∘ C.prog.pos i := fun x y => funext fun a =>
    Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hpos a b hb.symm
  have hget' : ∀ (x : B → Lb) y, Function.extend (C.prog.pos i) y x ∘ C.prog.pos j =
      x ∘ C.prog.pos j := fun x y => funext fun a =>
    Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hpos b a hb
  refine ⟨fun p y => Prod.ext (Function.update_of_ne hij _ _) (hget _ _),
    fun p y => Prod.ext (Function.update_of_ne hij.symm _ _) (hget' _ _), fun p y => ?_,
    fun p y => ?_, fun p y y' => Prod.ext (Function.update_comm hij _ _ _).symm ?_⟩
  · funext k
    by_cases h : time k < time i
    · have hk : k ≠ j := fun e => absurd h (by rw [e, ht]; exact lt_irrefl _)
      simp [locCell, earlier, h, hk]
    · simp [locCell, earlier, h]
  · funext k
    by_cases h : time k < time j
    · have hk : k ≠ i := fun e => absurd h (by rw [e, ht]; exact lt_irrefl _)
      simp [locCell, earlier, h, hk]
    · simp [locCell, earlier, h]
  · funext b
    change Function.extend _ y.2 (Function.extend _ y'.2 p.2) b =
      Function.extend _ y'.2 (Function.extend _ y.2 p.2) b
    by_cases h : ∃ a, C.prog.pos i a = b
    · obtain ⟨a, rfl⟩ := h
      rw [(C.prog.pos i).injective.extend_apply,
        Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => hpos a b hb.symm,
        (C.prog.pos i).injective.extend_apply]
    · rw [Function.extend_apply' _ _ _ h]
      by_cases h' : ∃ a, C.prog.pos j a = b
      · obtain ⟨a, rfl⟩ := h'
        rw [(C.prog.pos j).injective.extend_apply, (C.prog.pos j).injective.extend_apply]
      · rw [Function.extend_apply' _ _ _ h', Function.extend_apply' _ _ _ h',
          Function.extend_apply' _ _ _ h]

/-- **The operators of the computer at a location**: the matrices on its systems and its cell,
chosen by the outcomes of the earlier time steps. -/
noncomputable def locAlg (time : Fin (n + 2) → ℕ) (blank : C.Rec) (i : Fin (n + 2)) :
    Subalgebra ℂ (Matrix (C.Rec × (B → Lb)) (C.Rec × (B → Lb)) ℂ) :=
  (C.locCell time blank i).op.range

open Kronecker in
/-- **The coupling of Definition 15.2 is local**: an operator on the systems of a location and the
bath, which does not touch the classical register, is an operator at this location and on the
bath. -/
theorem sysB_mem_tensAlg {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (time : Fin (n + 2) → ℕ) (blank : C.Rec) (i : Fin (n + 2))
    (N : Matrix (Fin (A.ar (C.prog.sh i)) → Lb) (Fin (A.ar (C.prog.sh i)) → Lb) ℂ)
    (E : H →L[ℂ] H) :
    matB ((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ lift (C.prog.pos i) N) E ∈
      tensAlg H (C.locAlg time blank i) := by
  suffices hM : (1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ lift (C.prog.pos i) N =
      (C.locCell time blank i).op fun _ =>
        (1 : Matrix (A.O (C.prog.sh i)) (A.O (C.prog.sh i)) ℂ) ⊗ₖ N by
    rw [hM]
    exact matB_mem_tensAlg (AlgHom.mem_range_self _ _) E
  refine Matrix.ext_of_mulVec_single fun p' => funext fun p => ?_
  have h : ∀ ξ : C.Rec × (B → Lb) → ℂ,
      (((1 : Matrix C.Rec C.Rec ℂ) ⊗ₖ lift (C.prog.pos i) N) *ᵥ ξ) p =
        (lift (C.prog.pos i) N *ᵥ fun q => ξ (p.1, q)) p.2 := by
    intro ξ
    simp only [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]
    rw [sum_eq_single p.1 (fun o _ ho => by simp [Ne.symm ho]) (by simp)]
    simp
  rw [h, lift_mulVec, Cell.op_mulVec, Fintype.sum_prod_type, sum_eq_single (p.1 i)
    (fun o _ ho => sum_eq_zero fun y _ => ?_) (by simp)]
  · refine sum_congr rfl fun y _ => ?_
    simp [locCell, kroneckerMap_apply]
  · simp [locCell, kroneckerMap_apply, Ne.symm ho]

end ACircuit

end Kit

end HilbertMB

/-! ### The data of a circuit over an alphabet -/

namespace HamNoise

open HilbertMB HilbertMB.Kit CoherentTower

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B Mm Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B Mm Out)

/-- **The data of a circuit over an alphabet**, with the initial cells `b`: a location applies the
instrument of its letter for the parameter that the classical computer reads from the outcomes of
the earlier time steps. -/
noncomputable abbrev kitData (b : C.Rec) : Interface where
  X := C.Rec × (B → Lb)
  Loc := Fin (n + 2)
  prog := List.finRange (n + 2)
  Sys := B
  supp := C.blk
  P i := A.P (C.prog.sh i)
  O i := A.O (C.prog.sh i)
  Y i := Fin (A.ar (C.prog.sh i)) → Lb
  gate i := A.gate (C.prog.sh i)
  blank := b
  cell time i := (C.locCell time b i).mapCtl (C.selAt i)
  IsTerm _ _ := True
  coup time i := C.locAlg time b i
  Reads i S := ∀ o o' : C.Rec, (∀ j ∈ S, o j = o' j) → C.selAt i o = C.selAt i o'

/-- **The ideal instrument of a location is the Kraus family of its letter.** -/
theorem ideal_kitData (b : C.Rec) (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) :
    (kitData C b).ideal i p = A.kraus (C.prog.sh i) p :=
  rfl

/-- A schedule respects the order of the locations exactly when it is monotone. -/
theorem pairwise_finRange_le_iff {N : ℕ} {time : Fin N → ℕ} :
    ((List.finRange N).Pairwise fun i j => time i ≤ time j) ↔ Monotone time := by
  refine ⟨fun h i j hij => ?_, fun h => (List.pairwise_lt_finRange N).imp fun hij => h hij.le⟩
  rcases hij.eq_or_lt with rfl | hij
  · exact le_rfl
  · simpa using List.pairwise_iff_getElem.1 h i j (by simp) (by simp) hij

/-- A symmetric relation holds between distinct locations exactly when it holds between the
locations of the program. -/
theorem pairwise_finRange_iff {N : ℕ} {R : Fin N → Fin N → Prop} (hR : ∀ i j, R i j → R j i) :
    (List.finRange N).Pairwise R ↔ ∀ i j, i ≠ j → R i j := by
  refine ⟨fun h i j hij => ?_, fun h => (List.nodup_finRange N).imp fun hij => h _ _ hij⟩
  have : Std.Symm R := ⟨hR⟩
  exact h.forall (List.mem_finRange i) (List.mem_finRange j) hij

end HamNoise

namespace HilbertMB

open HilbertStrip Compile QHam CoherentTower NonMarkovianModel NonMarkovianLimit

namespace Kit.ACircuit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {n : ℕ} {B M Out : Type}
  [Fintype B] [DecidableEq B] (C : ACircuit A n B M Out)

/-- **A Hamiltonian model of a circuit over an alphabet** (Definition 15.2), with the bath `H` and
`r + 1` coupling terms: an initial value of the cells and a model `HamNoise.HamModel` on the data of
the circuit whose terms are continuous during each time step. Time is measured in time steps; the
step `j` is `[j, j + 1)`. -/
abbrev HamModel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℕ) : Type _ :=
  (b : C.Rec) × {Mh : HamNoise.HamModel (HamNoise.kitData C b) H r // Mh.IsStepwise}

namespace HamModel

variable {C} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  (Mh : C.HamModel H r)

/-- The number of time steps. -/
abbrev steps : ℕ := Mh.2.val.steps

/-- The time step of every location. -/
abbrev time : Fin (n + 2) → ℕ := Mh.2.val.time

/-- The schedule respects the order of the program. -/
theorem time_mono : Monotone Mh.time := HamNoise.pairwise_finRange_le_iff.1 Mh.2.val.time_sorted

/-- The locations of one time step act on disjoint systems. -/
theorem disjoint : ∀ i j, i ≠ j → Mh.time i = Mh.time j → Disjoint (C.blk i) (C.blk j) :=
  (HamNoise.pairwise_finRange_iff fun _ _ h e => (h e.symm).symm).1 Mh.2.val.disjoint

/-- **The control is causal**: the parameter of a location depends only on the outcomes of the
earlier time steps. -/
theorem causal (i : Fin (n + 2)) (o o' : C.Rec) (h : ∀ j, Mh.time j < Mh.time i → o j = o' j) :
    C.selAt i o = C.selAt i o' :=
  Mh.2.val.causal i o o' h

/-- The initial value of the cells. -/
abbrev blank : C.Rec := Mh.1

/-- The term of the system Hamiltonian of every location and parameter, a matrix on the cell and
the systems of the location, as a function of the time since the beginning of its step. -/
abbrev k (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) : ℝ → Matrix (C.LocSp i) (C.LocSp i) ℂ :=
  Mh.2.val.k i p

/-- The terms of the system Hamiltonian are continuous during the step. -/
theorem k_continuousOn (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) :
    ContinuousOn (Mh.k i p) (Set.Icc 0 1) :=
  Mh.2.property.k_continuousOn i p

/-- **The system Hamiltonian performs the ideal circuit**: from a blank cell, the evolution of a
term over the step applies the Kraus operator of the outcome and writes the outcome into the
cell, coherently. -/
theorem k_ideal (i : Fin (n + 2)) (p : A.P (C.prog.sh i)) (a : A.O (C.prog.sh i))
    (x y : Fin (A.ar (C.prog.sh i)) → Lb) :
    cellEvol (Mh.k i p) (a, x) (Mh.blank i, y) = A.gate (C.prog.sh i) p a x y := by
  rw [← cellDyson_eq_cellEvol (Mh.k_continuousOn i p)]
  exact Mh.2.val.k_ideal i p a x y

/-- The Hamiltonian of the bath. -/
abbrev HB : ℝ → H →L[ℂ] H := Mh.2.val.HB

/-- The terms of the coupling of computer and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (C.Rec × (B → Lb)) H := Mh.2.val.hSB

/-- The location to which a coupling term belongs during a time step, if any. -/
abbrev cloc : ℕ → Fin (r + 1) → Option (Fin (n + 2)) := Mh.2.val.cloc

/-- The model as a Hamiltonian model on the configurations of the records and the systems: the
term of a location is chosen by the noiseless classical computer from the record. -/
noncomputable def toSpan : SpanHam (C.Rec × (B → Lb)) (n + 2) H r where
  steps := Mh.steps
  one_le_steps := Mh.2.val.one_le_steps
  time := Mh.time
  time_lt := Mh.2.val.time_lt
  time_mono := Mh.time_mono
  alg := C.locAlg Mh.time Mh.blank
  alg_comm i j hij ht := by
    rintro _ ⟨N, rfl⟩ _ ⟨N', rfl⟩
    exact Cell.commute_op (C.indep_locCell Mh.blank hij ht (Mh.disjoint i j hij ht)) N N'
  k i s := (C.locCell Mh.time Mh.blank i).op fun o => Mh.k i (C.selAt i o) s
  k_mem _ _ := ⟨_, rfl⟩
  k_isHermitian i s := Cell.isHermitian_op _ fun _ => Mh.2.val.k_isHermitian i _ s
  k_continuousOn i := (LinearMap.continuous_of_finiteDimensional
    (C.locCell Mh.time Mh.blank i).op.toLinearMap).comp_continuousOn
      (continuousOn_pi.2 fun _ => Mh.k_continuousOn i _)
  HB := Mh.HB
  HB_isSelfAdjoint := Mh.2.val.HB_isSelfAdjoint
  HB_stepwise := Mh.2.property.HB_stepwise
  hSB := Mh.hSB
  hSB_isSelfAdjoint := Mh.2.val.hSB_isSelfAdjoint
  hSB_stepwise := Mh.2.property.hSB_stepwise
  cloc := Mh.cloc
  cloc_some := Mh.2.val.cloc_some
  cloc_none := Mh.2.val.cloc_none

/-- **The evolution of computer and bath** (`HamNoise.HamModel.evolution`). -/
noncomputable def evolution : CoherentTower.Op (C.Rec × (B → Lb)) H :=
  Mh.2.val.evolution

/-- The evolution is that of the model on the configurations of the records and the systems: the
time-ordered product over the time steps of the time-ordered exponentials of `H_S + H_B + H_SB`. -/
theorem evolution_eq_toSpan : Mh.evolution = Mh.toSpan.evolution := by
  rw [evolution, Mh.2.property.evolution_eq]
  have hHS : ∀ s, Mh.2.val.HS s = Mh.toSpan.HS s := fun s => by
    rw [HamNoise.HamModel.HS, SpanHam.HS]
    refine sum_congr rfl fun i _ => ?_
    rw [HamNoise.HamModel.term, Cell.op_mapCtl]
    rfl
  simp only [hHS]
  rfl

/-- **The evolution preserves the norm.** -/
theorem norm_evolution (Ψ : StateSp (C.Rec × (B → Lb)) H) : ‖Mh.evolution Ψ‖ = ‖Ψ‖ := by
  rw [evolution_eq_toSpan]
  exact Mh.toSpan.norm_evolution Ψ

/-- The amplitudes of the initial state: blank cells and the input state of the circuit. -/
def initA (p : C.Rec × (B → Lb)) : ℂ :=
  if p.1 = Mh.blank then C.input p.2 else 0

/-- **The initial states**: blank cells, the input state of the circuit and any state of the bath,
as an isometry. -/
noncomputable def initI : H →ₗᵢ[ℂ] StateSp (C.Rec × (B → Lb)) H where
  toFun := QCoh.tensV Mh.initA
  map_add' h h' := by
    ext p
    simp [QCoh.tensV_apply]
  map_smul' c h := (QCoh.smul_tensV c Mh.initA h).symm
  norm_map' h := by
    have h1 : ‖QCoh.tensV Mh.initA h‖ ^ 2 = ‖h‖ ^ 2 := by
      have h2 : ∑ q, ‖C.input q‖ ^ 2 = 1 := by
        have h3 := C.input_norm
        simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.conj_mul'] at h3
        exact_mod_cast h3
      rw [PiLp.norm_sq_eq_of_L2]
      simp only [QCoh.tensV_apply, norm_smul, mul_pow, ← sum_mul]
      rw [Fintype.sum_prod_type, sum_eq_single Mh.blank
        (fun o _ ho => sum_eq_zero fun q _ => by simp [initA, ho]) (by simp)]
      simp only [initA, ite_true, h2, one_mul]
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 h1

theorem initI_apply (h : H) : Mh.initI h = QCoh.tensV Mh.initA h := rfl

end HamModel

end Kit.ACircuit

end HilbertMB
