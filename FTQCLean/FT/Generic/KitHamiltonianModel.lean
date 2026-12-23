/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Pure
import FTQCLean.FT.Hamiltonian.General157Cells
import FTQCLean.FT.Hamiltonian.General157Model

/-!
# The Hamiltonian noise model on a circuit over any alphabet of gates

Definition 15.2 describes the noise of a quantum computer by a Hamiltonian `H_S + H_B + H_SB`. This
file states the model for a circuit over a gate alphabet (`HilbertMB.Kit.ACircuit`), hence for the
simulations by any kit of gadgets, with a bath on any Hilbert space `H`. The computer has the
systems of the circuit and a noiseless classical cell for the outcome of every location, initially
blank. During its time step a location is performed by a Hermitian matrix on its own systems and its
own cell, chosen by the noiseless classical computer from the outcomes of the earlier time steps,
whose evolution over the step is the ideal instrument of the location with the outcome written into
the cell. The coupling to the bath is a sum of terms, each acting during a time step at one
location of the step.

The main result of the companion file `KitHamiltonianFamily` is that such a model gives a locally
bounded family of fault-path operators with the rate `m η`.

## Main definitions

* `Kit.ACircuit.locCell`, `Kit.ACircuit.locAlg`: the operators of the computer at a location.
* `Kit.ACircuit.HamModel C H r`: **a Hamiltonian model of the circuit `C`** with the bath `H` and
  `r + 1` coupling terms.
* `Kit.ACircuit.HamModel.evolution`: the evolution of computer and bath;
  `Kit.ACircuit.HamModel.initI`: the initial states.

## Main statements

* `Kit.ACircuit.sysB_mem_tensAlg`: an operator on the systems of a location and the bath, as in
  Definition 15.2, is allowed as a coupling term at this location.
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

/-- **A Hamiltonian model of a circuit over an alphabet** (Definition 15.2), with the bath `H` and
`r + 1` coupling terms. Time is measured in time steps; the step `j` is `[j, j + 1)`. -/
structure HamModel (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : Fin (n + 2) → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ i, time i < steps
  /-- The schedule respects the order of the program. -/
  time_mono : Monotone time
  /-- The locations of one time step act on disjoint systems. -/
  disjoint : ∀ i j, i ≠ j → time i = time j → Disjoint (C.blk i) (C.blk j)
  /-- **The control is causal**: the parameter of a location depends only on the outcomes of the
  earlier time steps. -/
  causal : ∀ i (o o' : C.Rec), (∀ j, time j < time i → o j = o' j) → C.selAt i o = C.selAt i o'
  /-- The initial value of the cells. -/
  blank : C.Rec
  /-- The term of the system Hamiltonian of every location and parameter, a matrix on the cell and
  the systems of the location, as a function of the time since the beginning of its step. -/
  k : ∀ i, A.P (C.prog.sh i) → ℝ → Matrix (C.LocSp i) (C.LocSp i) ℂ
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ i p s, (k i p s).IsHermitian
  /-- They are continuous during the step. -/
  k_continuousOn : ∀ i p, ContinuousOn (k i p) (Set.Icc 0 1)
  /-- **The system Hamiltonian performs the ideal circuit**: from a blank cell, the evolution of a
  term over the step applies the Kraus operator of the outcome and writes the outcome into the
  cell, coherently. -/
  k_ideal : ∀ i p a x y, cellEvol (k i p) (a, x) (blank i, y) = A.gate (C.prog.sh i) p a x y
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → H →L[ℂ] H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It is continuous during each time step. -/
  HB_stepwise : IsStepwiseContinuous HB steps
  /-- The terms of the coupling of computer and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (C.Rec × (B → Lb)) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are continuous during each time step. -/
  hSB_stepwise : ∀ a, IsStepwiseContinuous (hSB a) steps
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option (Fin (n + 2))
  /-- **The coupling is local**: during a time step a coupling term with a location, performed in
  this step, acts on the systems of the location and the bath, as in Definition 15.2
  (`Kit.ACircuit.sysB_mem_tensAlg`); it may also act on the cell of this location and depend on the
  outcomes of the earlier time steps. -/
  cloc_some : ∀ j < steps, ∀ a i, cloc j a = some i →
    time i = j ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ tensAlg H (C.locAlg time blank i)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace HamModel

variable {C} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
  (Mh : C.HamModel H r)

/-- The model as a Hamiltonian model on the configurations of the records and the systems: the
term of a location is chosen by the noiseless classical computer from the record. -/
noncomputable def toSpan : SpanHam (C.Rec × (B → Lb)) (n + 2) H r where
  steps := Mh.steps
  one_le_steps := Mh.one_le_steps
  time := Mh.time
  time_lt := Mh.time_lt
  time_mono := Mh.time_mono
  alg := C.locAlg Mh.time Mh.blank
  alg_comm i j hij ht := by
    rintro _ ⟨N, rfl⟩ _ ⟨N', rfl⟩
    exact Cell.commute_op (C.indep_locCell Mh.blank hij ht (Mh.disjoint i j hij ht)) N N'
  k i s := (C.locCell Mh.time Mh.blank i).op fun o => Mh.k i (C.selAt i o) s
  k_mem _ _ := ⟨_, rfl⟩
  k_isHermitian i s := Cell.isHermitian_op _ fun _ => Mh.k_isHermitian i _ s
  k_continuousOn i := (LinearMap.continuous_of_finiteDimensional
    (C.locCell Mh.time Mh.blank i).op.toLinearMap).comp_continuousOn
      (continuousOn_pi.2 fun _ => Mh.k_continuousOn i _)
  HB := Mh.HB
  HB_isSelfAdjoint := Mh.HB_isSelfAdjoint
  HB_stepwise := Mh.HB_stepwise
  hSB := Mh.hSB
  hSB_isSelfAdjoint := Mh.hSB_isSelfAdjoint
  hSB_stepwise := Mh.hSB_stepwise
  cloc := Mh.cloc
  cloc_some := Mh.cloc_some
  cloc_none := Mh.cloc_none

/-- **The evolution of computer and bath**: the time-ordered product over the time steps of the
time-ordered exponentials of `H_S + H_B + H_SB`. -/
noncomputable def evolution : CoherentTower.Op (C.Rec × (B → Lb)) H :=
  Mh.toSpan.evolution

/-- **The evolution preserves the norm.** -/
theorem norm_evolution (Ψ : StateSp (C.Rec × (B → Lb)) H) : ‖Mh.evolution Ψ‖ = ‖Ψ‖ :=
  Mh.toSpan.norm_evolution Ψ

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

end ACircuit

end Kit

end HilbertMB
