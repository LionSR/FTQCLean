/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Coherent.General157Cells
import FTQCLean.FT.Hamiltonian.Model.RegularityTimeOrdered
import FTQCLean.FT.Hamiltonian.Model.StepIntegral

/-!
# The Hamiltonian noise model

Definition 15.2 describes the noise of a quantum computer by a Hamiltonian `H_S + H_B + H_SB` of
the computer and a bath: `H_S` performs the ideal circuit, `H_B` acts on the bath, and `H_SB` is a
sum of coupling terms, each acting at one location of the circuit during a time step. This file
states the model once, for the data of a circuit that it uses.

These data (`HamNoise.Interface`) are the locations in the order of the program, the systems each
of them acts on, its ideal instrument for every value of the parameter chosen by the noiseless
classical computer (`HamNoise.Interface.ideal`), and the place of the location in the
configurations of the computer: a cell for its outcome together with its systems, controlled by
the parameter (`QHam.Cell`). A model (`HamNoise.HamModel I H r`) gives the times of the locations,
the Hermitian terms of `H_S`, whose evolution during a time step is the ideal instrument with the
outcome written into the cell, the Hamiltonian of the bath on the Hilbert space `H`, and `r + 1`
coupling terms with their locations. The evolution is the Dyson series (eq. (15.43)).

Definition 15.2 assumes nothing about the dependence on time. The two conditions used are
predicates on the model: the terms are integrable (`HamNoise.HamModel.IsRegular`), or continuous
during each time step (`HamNoise.HamModel.IsStepwise`), in which case the evolution is the product
over the time steps of the time-ordered exponentials.

## Main definitions

* `HamNoise.Interface`: the data of a circuit used by the model.
* `HamNoise.HamModel I H r`: a Hamiltonian model on these data.
* `HamNoise.HamModel.evolution`: the evolution of computer and bath.
* `HamNoise.HamModel.IsRegular`, `HamNoise.HamModel.IsStepwise`: the conditions on the dependence
  on time.

## Main statements

* `NonMarkovianModel.map_dysonExp`: a continuous homomorphism commutes with the Dyson series.
* `QHam.Cell.dysonExp_matB_op`: the evolution of a controlled term.
* `HamNoise.HamModel.IsStepwise.isRegular`: continuity during each step implies integrability.
* `HamNoise.HamModel.IsStepwise.evolution_eq`: the evolution as a product over the time steps.
* `HamNoise.HamModel.IsRegular.evolution_mem_unitary`: the evolution is unitary.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and eq. (15.43) (p. 309).
-/

open Matrix Finset MeasureTheory

namespace NonMarkovianModel

variable {A B : Type*} [NormedRing A] [NormedAlgebra ℂ A] [NormOneClass A] [CompleteSpace A]
  [NormedRing B] [NormedAlgebra ℂ B] [CompleteSpace B]

omit [NormOneClass A] in
/-- A continuous homomorphism of algebras commutes with the terms of the Dyson series. -/
theorem map_dysonTerm (φ : A →ₐ[ℂ] B) (hφ : Continuous φ) {X : ℝ → A} {T : ℝ}
    (hX : IntervalIntegrable X volume 0 T) (n : ℕ) {t : ℝ} (ht : t ∈ Set.uIcc 0 T) :
    φ (dysonTerm X n t) = dysonTerm (fun s => φ (X s)) n t := by
  let ψ : A →L[ℂ] B := ⟨φ.toLinearMap, hφ⟩
  induction n generalizing t with
  | zero => exact map_one φ
  | succ n ih =>
    have ht' : Set.uIcc 0 t ⊆ Set.uIcc 0 T := Set.uIcc_subset_uIcc Set.left_mem_uIcc ht
    have hint := ((intervalIntegrable_mul_dysonTerm hX n).mono_set ht').smul (-Complex.I)
    rw [dysonTerm_succ, dysonTerm_succ]
    refine (ψ.intervalIntegral_comp_comm hint).symm.trans
      (intervalIntegral.integral_congr fun s hs => ?_)
    change φ ((-Complex.I) • (X s * dysonTerm X n s)) = _
    rw [map_smul, map_mul, ih (ht' hs)]

/-- **A continuous homomorphism of algebras commutes with the Dyson series.** -/
theorem map_dysonExp (φ : A →ₐ[ℂ] B) (hφ : Continuous φ) {X : ℝ → A} {T : ℝ} (hT : 0 ≤ T)
    (hX : IntervalIntegrable X volume 0 T) :
    φ (dysonExp X T) = dysonExp (fun s => φ (X s)) T := by
  let ψ : A →L[ℂ] B := ⟨φ.toLinearMap, hφ⟩
  refine (ψ.map_tsum (summable_dysonTerm hX ⟨hT, le_rfl⟩).of_norm).trans (tsum_congr fun n => ?_)
  exact map_dysonTerm φ hφ hX n Set.right_mem_uIcc

end NonMarkovianModel

namespace QHam

open CoherentTower NonMarkovianModel NonMarkovianLimit

section CellDyson

variable {Y : Type} [Fintype Y] [DecidableEq Y]

/-- **The evolution over one time step of a matrix-valued generator** with integrable entries: the
Dyson series. -/
noncomputable def cellDyson (k : ℝ → Matrix Y Y ℂ) : Matrix Y Y ℂ :=
  (toEuclideanCLM (n := Y) (𝕜 := ℂ)).symm
    (dysonExp (fun s => toEuclideanCLM (n := Y) (𝕜 := ℂ) (k s)) 1)

/-- For a continuous generator the Dyson series is the time-ordered exponential. -/
theorem cellDyson_eq_cellEvol {k : ℝ → Matrix Y Y ℂ} (hk : ContinuousOn k (Set.Icc 0 1)) :
    cellDyson k = cellEvol k := by
  rcases isEmpty_or_nonempty Y with hY | hY
  · exact Subsingleton.elim _ _
  have he : Continuous (toEuclideanCLM (n := Y) (𝕜 := ℂ)) :=
    LinearMap.continuous_of_finiteDimensional
      (toEuclideanCLM (n := Y) (𝕜 := ℂ)).toAlgEquiv.toLinearMap
  have h := dysonExp_eq_timeOrderedExp zero_le_one (he.comp_continuousOn hk)
  simp only [Function.comp_def] at h
  rw [cellDyson, cellEvol, h]

/-- A matrix-valued function with integrable entries is integrable as an operator on the finite
space. -/
theorem integrableOn_of_entries {X : Type} [Finite X] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] (φ : Matrix X X ℂ →ₗ[ℂ] E)
    {N : ℝ → Matrix X X ℂ} {s : Set ℝ} (hN : ∀ x y, IntegrableOn (fun t => N t x y) s) :
    IntegrableOn (fun t => φ (N t)) s := by
  classical
  cases nonempty_fintype X
  have h : (fun t => φ (N t)) = fun t => ∑ x, ∑ y, N t x y • φ (Matrix.single x y 1) := by
    funext t
    conv_lhs => rw [Matrix.matrix_eq_sum_single (N t)]
    simp only [map_sum, ← map_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h]
  exact integrable_finsetSum _ fun x _ => integrable_finsetSum _ fun y _ => (hN x y).smul_const _

/-- An integrable Hamiltonian of the bath is integrable as an operator on computer and bath. -/
theorem integrableOn_matB_one {X : Type} [Fintype X] [DecidableEq X] {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {f : ℝ → H →L[ℂ] H} {s : Set ℝ}
    (hf : IntegrableOn f s) :
    IntegrableOn (fun t => (matB 1 (f t) : CoherentTower.Op X H)) s := by
  let ψ : (H →L[ℂ] H) →L[ℂ] CoherentTower.Op X H :=
    ⟨⟨⟨matB 1, matB_add_right 1⟩, fun c E => matB_smul_right c 1 E⟩, continuous_matB_right 1⟩
  exact ψ.integrable_comp hf

end CellDyson

namespace Cell

variable {X Y R : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] (c : Cell X Y R)

omit [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] in
/-- The cell with a function of its control as control. -/
def mapCtl {R' : Type} (f : R → R') : Cell X Y R' where
  get := c.get
  set := c.set
  ctl x := f (c.ctl x)
  get_set := c.get_set
  set_get := c.set_get
  set_set := c.set_set
  ctl_set x y := congrArg f (c.ctl_set x y)

/-- The operator at a cell with a function of the control as control. -/
theorem op_mapCtl {R' : Type} (f : R → R') (N : R' → Matrix Y Y ℂ) :
    (c.mapCtl f).op N = c.op fun r => N (f r) := by
  ext x x'
  rw [op_apply, op_apply]
  rfl

/-- The components of the operator of a family of matrices, with an operator of the bath. -/
theorem matB_op_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (N : R → Matrix Y Y ℂ) (E : H →L[ℂ] H) (Ψ : StateSp X H) (x : X) :
    matB (c.op N) E Ψ x = ∑ y, N (c.ctl x) (c.get x) y • E (Ψ (c.set x y)) := by
  simp only [matB_apply, op_apply, ite_smul, zero_smul, ← sum_filter]
  exact sum_nbij' c.get (c.set x) (fun _ _ => mem_univ _) (fun y _ => by simp [c.get_set])
    (fun x' hx' => (mem_filter.1 hx').2) (fun y _ => c.get_set x y)
    fun x' hx' => by rw [(mem_filter.1 hx').2]

/-- The entries of the operator of a family of matrices with integrable entries are integrable. -/
theorem integrableOn_op {N : R → ℝ → Matrix Y Y ℂ} {s : Set ℝ}
    (hN : ∀ r a b, IntegrableOn (fun t => N r t a b) s) (x x' : X) :
    IntegrableOn (fun t => c.op (fun r => N r t) x x') s := by
  simp only [op_apply]
  split_ifs
  · exact hN _ _ _
  · exact integrableOn_zero

/-- The operator of a family of continuous matrices is continuous. -/
theorem continuousOn_op {N : R → ℝ → Matrix Y Y ℂ} {s : Set ℝ}
    (hN : ∀ r, ContinuousOn (N r) s) : ContinuousOn (fun t => c.op fun r => N r t) s := by
  refine continuousOn_pi.2 fun x => continuousOn_pi.2 fun x' => ?_
  simp only [op_apply]
  split_ifs
  · exact (continuous_apply_apply _ _).comp_continuousOn (hN _)
  · exact continuousOn_const

/-- **The evolution of a controlled term** with integrable entries over one time step is the
controlled evolution of the terms of the values of the control, each computed on the finite space
of `Y`. -/
theorem dysonExp_matB_op [Finite R] {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N : R → ℝ → Matrix Y Y ℂ}
    (hN : ∀ r a b, IntegrableOn (fun t => N r t a b) (Set.Icc 0 1)) :
    dysonExp (fun s => (matB (c.op fun r => N r s) 1 : CoherentTower.Op X H)) 1 =
      matB (c.op fun r => cellDyson (N r)) 1 := by
  rcases isEmpty_or_nonempty X with hX | ⟨⟨x₀⟩⟩
  · exact ContinuousLinearMap.ext fun Ψ => PiLp.ext fun x => hX.elim x
  cases nonempty_fintype R
  have : Nonempty X := ⟨x₀⟩
  have : Nonempty Y := ⟨c.get x₀⟩
  have : Nonempty R := ⟨c.ctl x₀⟩
  let e : Matrix Y Y ℂ ≃⋆ₐ[ℂ] (EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y) :=
    toEuclideanCLM (n := Y) (𝕜 := ℂ)
  let φ : (R → EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y) →ₐ[ℂ] CoherentTower.Op X H :=
    (matA X H).comp (c.op.comp (e.symm.toAlgEquiv.toAlgHom.compLeft R))
  have hφ : Continuous φ := LinearMap.continuous_of_finiteDimensional φ.toLinearMap
  have hr : ∀ r, IntervalIntegrable (fun s => e (N r s)) volume 0 1 := fun r =>
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (integrableOn_of_entries e.toAlgEquiv.toLinearMap (hN r))
  have hc : IntervalIntegrable (fun s r => e (N r s)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      (Integrable.of_eval fun r =>
        (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).1 (hr r))
  have h := map_dysonExp φ hφ zero_le_one hc
  have h1 : ∀ s, φ (fun r => e (N r s)) = matB (c.op fun r => N r s) 1 := fun s => by
    change matB (c.op fun r => e.symm (e (N r s))) 1 = _
    simp only [StarAlgEquiv.symm_apply_apply]
  have h2 : φ (dysonExp (fun s r => e (N r s)) 1) = matB (c.op fun r => cellDyson (N r)) 1 := by
    have h3 : ∀ r, dysonExp (fun s r => e (N r s)) 1 r = dysonExp (fun s => e (N r s)) 1 :=
      fun r => map_dysonExp (Pi.evalAlgHom ℂ (fun _ : R =>
        EuclideanSpace ℂ Y →L[ℂ] EuclideanSpace ℂ Y) r) (continuous_apply r) zero_le_one hc
    change matB (c.op fun r => e.symm (dysonExp (fun s r => e (N r s)) 1 r)) 1 = _
    simp only [h3]
    rfl
  simp only [h1] at h
  rw [← h, h2]

end Cell

end QHam

namespace HamNoise

open QHam CoherentTower NonMarkovianModel NonMarkovianLimit

/-- **The data of a circuit used by the Hamiltonian noise model** (Definition 15.2). The
configurations of the computer consist of those of the systems and of a noiseless classical cell
for the outcome of every location. -/
structure Interface where
  /-- The configurations of the computer: its systems and the cells of the outcomes. -/
  X : Type
  [instFintypeX : Fintype X]
  [instDecEqX : DecidableEq X]
  /-- The locations. -/
  Loc : Type
  [instFintypeLoc : Fintype Loc]
  [instDecEqLoc : DecidableEq Loc]
  /-- The locations in the order of the program. -/
  prog : List Loc
  /-- The systems. -/
  Sys : Type
  /-- The systems a location acts on. -/
  supp : Loc → Finset Sys
  /-- The parameters among which the classical computer chooses at a location. -/
  P : Loc → Type
  /-- The outcomes of a location. -/
  O : Loc → Type
  [instFintypeO : ∀ l, Fintype (O l)]
  [instDecEqO : ∀ l, DecidableEq (O l)]
  /-- The configurations of the systems on which the operators of a location are written. -/
  Y : Loc → Type
  [instFintypeY : ∀ l, Fintype (Y l)]
  [instDecEqY : ∀ l, DecidableEq (Y l)]
  /-- The Kraus operator of each outcome of the ideal location. -/
  gate : ∀ l, P l → O l → Matrix (Y l) (Y l) ℂ
  /-- The initial value of the cells. -/
  blank : ∀ l, O l
  /-- The cell and the systems of a location as a part of the configurations, controlled by the
  parameter; it may depend on the times of the locations. -/
  cell : (Loc → ℕ) → ∀ l, Cell X (O l × Y l) (P l)
  /-- The matrices allowed as a term of the system Hamiltonian at a location. -/
  IsTerm : ∀ l, Matrix (O l × Y l) (O l × Y l) ℂ → Prop
  /-- The operators of the computer through which a location is coupled to the bath. -/
  coup : (Loc → ℕ) → Loc → Subalgebra ℂ (Matrix X X ℂ)
  /-- The outcomes of a set of locations determine the parameter of a location. -/
  Reads : Loc → Set Loc → Prop

namespace Interface

attribute [instance] instFintypeX instDecEqX instFintypeLoc instDecEqLoc instFintypeO instDecEqO
  instFintypeY instDecEqY

/-- **The ideal instrument of a location** for a value of its parameter. -/
def ideal (I : Interface) (l : I.Loc) (p : I.P l) : KrausFamily (I.Y l) (I.Y l) :=
  ⟨I.O l, I.gate l p⟩

end Interface

/-- **The Hamiltonian noise model** (Definition 15.2) on the data `I` of a circuit, with the bath
`H` and `r + 1` coupling terms. Time is measured in time steps; the step `j` is `[j, j + 1)`. -/
@[ext] structure HamModel (I : Interface) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : I.Loc → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ l, time l < steps
  /-- The schedule respects the order of the program. -/
  time_sorted : I.prog.Pairwise fun l l' => time l ≤ time l'
  /-- The locations of one time step act on disjoint systems. -/
  disjoint : I.prog.Pairwise fun l l' => time l = time l' → Disjoint (I.supp l) (I.supp l')
  /-- **The control is causal**: the parameter of a location is determined by the outcomes of the
  earlier time steps. -/
  causal : ∀ l, I.Reads l {l' | time l' < time l}
  /-- The term of the system Hamiltonian of every location and parameter, a matrix on the cell and
  the systems of the location, as a function of the time since the beginning of its step. -/
  k : ∀ l, I.P l → ℝ → Matrix (I.O l × I.Y l) (I.O l × I.Y l) ℂ
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ l p s, (k l p s).IsHermitian
  /-- The term of a location acts only on the systems of the location (and its cell). -/
  k_isTerm : ∀ l p s, I.IsTerm l (k l p s)
  /-- **The system Hamiltonian performs the ideal circuit**: from a blank cell, the evolution of a
  term over the step applies the Kraus operator of the outcome and writes the outcome into the
  cell, coherently. -/
  k_ideal : ∀ l p a x y, cellDyson (k l p) (a, x) (I.blank l, y) = I.gate l p a x y
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → H →L[ℂ] H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- The terms of the coupling of computer and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op I.X H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option I.Loc
  /-- **The coupling is local**: during a time step a coupling term with a location acts at this
  location, performed in this step, and on the bath. -/
  cloc_some : ∀ j < steps, ∀ a l, cloc j a = some l →
    time l = j ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ tensAlg H (I.coup time l)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace HamModel

variable {I : Interface} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel I H r)

/-- The term of a location in the system Hamiltonian: the parameter is read from the configuration
by the noiseless classical computer. -/
noncomputable def term (l : I.Loc) (s : ℝ) : Matrix I.X I.X ℂ :=
  (I.cell M.time l).op fun p => M.k l p s

/-- **The system Hamiltonian**: at a time of the step `j`, the sum of the terms of the locations
of the step. -/
noncomputable def HS (s : ℝ) : CoherentTower.Op I.X H :=
  ∑ l with M.time l = ⌊s⌋₊, matB (M.term l (Int.fract s)) 1

/-- **The evolution of computer and bath**: the Dyson series of `H_S + H_B + H_SB` over the
`steps` time steps. -/
noncomputable def evolution : CoherentTower.Op I.X H :=
  dysonExp (fun s => M.HS s + matB 1 (M.HB s) + ∑ a, M.hSB a s) M.steps

/-- The system Hamiltonian during the time step `j`: the sum of the terms of its locations. -/
theorem HS_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    M.HS (j + s) = ∑ l with M.time l = j, matB (M.term l s) 1 := by
  rw [HS, (floor_fract_natCast_add j hs).1, (floor_fract_natCast_add j hs).2]

/-- The system Hamiltonian is self-adjoint. -/
theorem HS_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HS s) :=
  isSelfAdjoint_sum _ fun l _ =>
    isSelfAdjoint_matB (Cell.isHermitian_op _ fun _ => M.k_isHermitian l _ _) (IsSelfAdjoint.one _)

/-- **A model with integrable terms**: the terms of the system Hamiltonian during their time step,
the Hamiltonian of the bath and the coupling terms over the computation. -/
structure IsRegular : Prop where
  /-- The entries of the terms of the system Hamiltonian are integrable during the step. -/
  k_integrable : ∀ l p a b, IntegrableOn (fun s => M.k l p s a b) (Set.Icc 0 1)
  /-- The Hamiltonian of the bath is integrable over the computation. -/
  HB_integrable : IntegrableOn M.HB (Set.Icc 0 (M.steps : ℝ))
  /-- The coupling terms are integrable over the computation. -/
  hSB_integrable : ∀ a, IntegrableOn (M.hSB a) (Set.Icc 0 (M.steps : ℝ))

/-- **A model with terms continuous during each time step**; they may jump at the integer
times. -/
structure IsStepwise : Prop where
  /-- The terms of the system Hamiltonian are continuous during the step. -/
  k_continuousOn : ∀ l p, ContinuousOn (M.k l p) (Set.Icc 0 1)
  /-- The Hamiltonian of the bath is continuous during each time step. -/
  HB_stepwise : IsStepwiseContinuous M.HB M.steps
  /-- The coupling terms are continuous during each time step. -/
  hSB_stepwise : ∀ a, IsStepwiseContinuous (M.hSB a) M.steps

variable {M}

namespace IsRegular

/-- The system Hamiltonian is integrable over the computation. -/
theorem intervalIntegrable_HS (hM : M.IsRegular) : IntervalIntegrable M.HS volume 0 M.steps := by
  refine (intervalIntegrable_of_steps
    (g := fun j s => ∑ l with M.time l = j, matB (M.term l s) 1) (fun j _ => ?_)
    fun j _ _ hs => M.HS_add j hs).1
  refine (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    (integrable_finsetSum _ fun l _ => ?_)
  exact integrableOn_of_entries (matA I.X H).toLinearMap
    (Cell.integrableOn_op _ fun p => hM.k_integrable l p)

/-- The generator `H_S + H_B + H_SB` of the evolution is integrable over the computation. -/
theorem intervalIntegrable_generator (hM : M.IsRegular) :
    IntervalIntegrable (fun s => M.HS s + matB 1 (M.HB s) + ∑ a, M.hSB a s) volume 0 M.steps := by
  have hII : ∀ {f : ℝ → CoherentTower.Op I.X H},
      IntegrableOn f (Set.Icc 0 (M.steps : ℝ)) → IntervalIntegrable f volume 0 M.steps :=
    fun hf => (intervalIntegrable_iff_integrableOn_Icc_of_le (Nat.cast_nonneg _)).2 hf
  exact (hM.intervalIntegrable_HS.add (hII (integrableOn_matB_one hM.HB_integrable))).add
    (intervalIntegrable_sum fun a => hII (hM.hSB_integrable a))

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary (hM : M.IsRegular) :
    M.evolution ∈ unitary (CoherentTower.Op I.X H) :=
  dysonExp_mem_unitary M.steps hM.intervalIntegrable_generator fun s _ =>
    ((M.HS_isSelfAdjoint s).add (isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s))).add
      (isSelfAdjoint_sum _ fun a _ => M.hSB_isSelfAdjoint a s)

end IsRegular

namespace IsStepwise

/-- **A model continuous during each time step has integrable terms.** -/
theorem isRegular (hM : M.IsStepwise) : M.IsRegular where
  k_integrable l p a b :=
    ((continuous_apply_apply a b).comp_continuousOn (hM.k_continuousOn l p)).integrableOn_Icc
  HB_integrable := hM.HB_stepwise.integrableOn
  hSB_integrable a := (hM.hSB_stepwise a).integrableOn

/-- The system Hamiltonian is continuous during each time step. -/
theorem HS_stepwise (hM : M.IsStepwise) : IsStepwiseContinuous M.HS M.steps := fun j _ =>
  ⟨fun s => ∑ l with M.time l = j, matB (M.term l s) 1,
    continuousOn_finsetSum _ fun l _ => (continuous_matB_left 1).comp_continuousOn
      (Cell.continuousOn_op _ fun p => hM.k_continuousOn l p), fun _ hs => M.HS_add j hs⟩

/-- The generator `H_S + H_B + H_SB` is continuous during each time step. -/
theorem generator_stepwise (hM : M.IsStepwise) :
    IsStepwiseContinuous (fun s => M.HS s + matB 1 (M.HB s) + ∑ a, M.hSB a s) M.steps := by
  refine (hM.HS_stepwise.add fun j hj => ?_).add (.sum hM.hSB_stepwise)
  obtain ⟨g, hg, h⟩ := hM.HB_stepwise j hj
  exact ⟨fun s => matB 1 (g s), (continuous_matB_right 1).comp_continuousOn hg,
    fun s hs => congrArg (matB 1) (h hs)⟩

/-- **The evolution of a model continuous during each time step** is the time-ordered product over
the time steps of the time-ordered exponentials of `H_S + H_B + H_SB`. -/
theorem evolution_eq (hM : M.IsStepwise) :
    M.evolution = tprod (fun j => timeOrderedExp
      (fun s => M.HS (j + s) + matB 1 (M.HB (j + s)) + ∑ a, M.hSB a (j + s)) 1) M.steps := by
  rcases subsingleton_or_nontrivial (CoherentTower.Op I.X H) with h | h
  · exact Subsingleton.elim _ _
  exact dysonExp_eq_tprod_timeOrderedExp hM.generator_stepwise

end IsStepwise

end HamModel

end HamNoise
