/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.CellLocal
import FTQCLean.FT.Noise.Hamiltonian
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# The data of the Hamiltonian noise model for circuits on register and qubits

The Hamiltonian noise model of Definition 15.2 (`HamNoise.HamModel`) is stated on the data of a
circuit. This file gives these data for the circuits of the Clifford tower, in which the computer
has a one-bit cell for the outcome of every location and the qubits of the circuit. The operators
of a location are written on its cell and all qubits, and act on the qubits of the location only;
the coupling terms act on qubits and bath, not on the cells. The conditions of a model are
restated along the program of the circuit and on states.

## Main definitions

* `HamNoise.regCell`: a cell of the register and the qubits, controlled by a function of the
  register that does not see the cell.
* `HamNoise.qubitAlg`: the operators on the qubits of a set, on the configurations of register and
  qubits.
* `HamNoise.cfgData`: the data of a circuit on register and qubits, with controlled locations.
* `HamNoise.cliffordData D`: the data of a circuit of the Clifford tower.
* `HamNoise.HamModel.cfgHB`: the Hamiltonian of the bath, on register, qubits and bath.

## Main statements

* `HamNoise.tensAlg_qubitAlg`: the operators on the qubits of a set and the bath.
* `HamNoise.ideal_iff`: the ideal evolution of a term, on states or entrywise.
* `HamNoise.HamModel.dysonExp_cellMat_apply`: the terms of a model perform the ideal locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308).
-/

open Matrix Finset MeasureTheory

namespace HamNoise

open QHam QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit QFF

/-! ### The configurations of register and qubits -/

section Cells

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- **The cell `l` and the qubits as a part of the configurations**, controlled by a function of
the register that does not see the cell. -/
def regCell {K : Type} {l : L} {g : (L → Bool) → K} (hg : CellInv g l) :
    Cell (Cfg L Q) (Bool × (Q → F2)) K where
  get p := (p.1 l, p.2)
  set p c := (Function.update p.1 l c.1, c.2)
  ctl p := g p.1
  get_set p c := by simp
  set_get p := by simp
  set_set p c c' := by simp
  ctl_set p c := hg p.1 c.1

/-- **A controlled choice of matrices on a cell and the qubits** is the operator of the family at
the controlled cell. -/
theorem selOp_cellMat {K : Type} {l : L} {g : (L → Bool) → K} (hg : CellInv g l)
    (k : K → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    selOp g (fun κ => cellMat (H := H) l (k κ)) = matB ((regCell hg).op k) 1 := by
  ext Ψ p
  rw [selOp_apply, cellMat_apply, Cell.matB_op_apply]
  rfl

/-- The operator of a matrix on a cell and the qubits. -/
theorem cellMat_eq_matB {K : Type} {l : L} {g : (L → Bool) → K} (hg : CellInv g l)
    (k : Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ) :
    cellMat (H := H) l k = matB ((regCell hg).op fun _ => k) 1 := by
  ext Ψ p
  rw [cellMat_apply, Cell.matB_op_apply]
  rfl

/-- The qubits as a part of the configurations. -/
def qubitCell (L Q : Type) : Cell (Cfg L Q) (Q → F2) Unit where
  get p := p.2
  set p y := (p.1, y)
  ctl _ := ()
  get_set _ _ := rfl
  set_get _ := rfl
  set_set _ _ _ := rfl
  ctl_set _ _ := rfl

/-- The operator of a matrix on the qubits and an operator of the bath. -/
theorem matB_qubitCell (N : Matrix (Q → F2) (Q → F2) ℂ) (E : H →L[ℂ] H) :
    matB ((qubitCell L Q).op fun _ => N) E = qbOp L N E := by
  ext Ψ p
  rw [qbOp_apply, Cell.matB_op_apply]
  rfl

/-- The matrices acting on the qubits of `S` only. -/
def localMat (S : Finset Q) : Subalgebra ℂ (Matrix (Q → F2) (Q → F2) ℂ) where
  carrier := {N | IsLocalMat S N}
  mul_mem' h h' := h.mul h'
  add_mem' h h' := h.add h'
  algebraMap_mem' c := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (isLocalMat_one S).smul c

variable (L) in
/-- **The operators of the computer on the qubits of `S`**, the identity on the register. -/
noncomputable def qubitAlg (S : Finset Q) : Subalgebra ℂ (Matrix (Cfg L Q) (Cfg L Q) ℂ) :=
  (localMat S).map ((qubitCell L Q).op.comp (Pi.constAlgHom ℂ Unit _))

/-- **The operators on the qubits of `S` and the bath** are the combinations of products of an
operator of the computer on the qubits of `S` and an operator of the bath. -/
theorem tensAlg_qubitAlg (S : Finset Q) : tensAlg H (qubitAlg L S) = qloc L H S := by
  ext O
  constructor
  · intro hO
    refine Submodule.span_induction (p := fun O _ => O ∈ qloc L H S) ?_ (zero_mem _)
      (fun _ _ _ _ h h' => add_mem h h') (fun c _ _ h => Subalgebra.smul_mem _ h c) hO
    rintro _ ⟨_, ⟨N, hN, rfl⟩, E, rfl⟩
    change matB ((qubitCell L Q).op fun _ => N) E ∈ _
    rw [matB_qubitCell]
    exact qbOp_mem_qloc hN E
  · intro hO
    obtain ⟨W, hW, rfl⟩ := mem_qloc.1 hO
    rw [qbW_eq_sum hW]
    refine sum_mem fun u _ => sum_mem fun v _ => ?_
    rw [← matB_qubitCell]
    exact matB_mem_tensAlg (𝒴 := qubitAlg L S) (M := (qubitCell L Q).op fun _ => unitM S u v)
      ⟨unitM S u v, isLocalMat_unitM S u v, rfl⟩ _

/-! ### The operators of the bath -/

/-- An operator on the bath is recovered from any diagonal entry. -/
theorem entW_matB_one (E : H →L[ℂ] H) (x : Q → F2) : entW L (matB 1 E) x x = E := by
  ext h
  change matB 1 E (injP (0, x) h) (0, x) = E h
  rw [matB_apply, sum_eq_single (0, x) (fun y _ hy => by simp [Matrix.one_apply_ne hy.symm])
    (by simp), Matrix.one_apply_eq, one_smul, injP_apply, ite_eq_left rfl]

/-- **An operator that acts on no qubit is an operator of the bath.** -/
theorem matB_one_entW {O : CoherentTower.Op (Cfg L Q) H} (hO : O ∈ qloc L H (∅ : Finset Q)) :
    matB 1 (entW L O 0 0) = O := by
  ext Ψ p
  obtain ⟨h1, h2, h3⟩ := mem_qloc_iff.1 hO
  rw [h1, matB_apply, sum_eq_single p (fun y _ hy => by simp [Matrix.one_apply_ne hy.symm])
    (by simp), Matrix.one_apply_eq, one_smul, sum_eq_single p.2 (fun y _ hy => ?_) (by simp)]
  · have h := h3 0 0 p.2 (by simp)
    rw [zero_add] at h
    rw [h]
  · obtain ⟨q, hq⟩ := Function.ne_iff.1 hy
    rw [h2 p.2 y ⟨q, notMem_empty q, hq.symm⟩, _root_.zero_apply]

/-- An operator of the bath acts on no qubit. -/
theorem matB_one_mem_qloc (E : H →L[ℂ] H) :
    (matB 1 E : CoherentTower.Op (Cfg L Q) H) ∈ qloc L H (∅ : Finset Q) := by
  rw [← tensAlg_qubitAlg]
  exact matB_mem_tensAlg (one_mem _) E

/-- The entry of an operator of the bath that is self-adjoint is self-adjoint. -/
theorem isSelfAdjoint_entW [CompleteSpace H] {O : CoherentTower.Op (Cfg L Q) H}
    (hO : IsSelfAdjoint O) (x : Q → F2) : IsSelfAdjoint (entW L O x x) := by
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  have hi : ∀ (h : H) (Ψ : StateSp (Cfg L Q) H),
      inner ℂ (injP ((0 : L → Bool), x) h) Ψ = inner ℂ h (Ψ (0, x)) := fun h Ψ => by
    rw [PiLp.inner_apply, sum_eq_single ((0 : L → Bool), x)
      (fun y _ hy => by rw [injP_apply, ite_eq_right hy, inner_zero_left]) (by simp),
      injP_apply, ite_eq_left rfl]
  intro h h'
  have h1 := ContinuousLinearMap.adjoint_inner_left O (injP ((0 : L → Bool), x) h')
    (injP (0, x) h)
  rw [← ContinuousLinearMap.star_eq_adjoint, hO.star_eq, hi, ← inner_conj_symm, hi,
    inner_conj_symm] at h1
  exact h1

/-- The entry of an integrable operator is integrable. -/
theorem integrableOn_entW {O : ℝ → CoherentTower.Op (Cfg L Q) H} {s : Set ℝ}
    (hO : IntegrableOn O s) (x : Q → F2) : IntegrableOn (fun t => entW L (O t) x x) s :=
  (ContinuousLinearMap.mk (⟨⟨fun O => entW L O x x, fun O O' => by
    simp [entW, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]⟩, fun c O => by
    simp [entW, ContinuousLinearMap.smul_comp]⟩ :
      CoherentTower.Op (Cfg L Q) H →ₗ[ℂ] H →L[ℂ] H) (continuous_entW x x)).integrable_comp hO

/-! ### The ideal evolution of a term -/

variable [CompleteSpace H]

/-- The evolution of a term on a cell and the qubits over one time step. -/
theorem dysonExp_cellMat (l : L) {K : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hK : ∀ a b, IntegrableOn (fun t => K t a b) (Set.Icc 0 1)) :
    dysonExp (fun s => (cellMat l (K s) : CoherentTower.Op (Cfg L Q) H)) 1 =
      cellMat l (cellDyson K) := by
  have hg : CellInv (fun _ : L → Bool => ()) l := fun _ _ => rfl
  simp only [cellMat_eq_matB hg]
  exact Cell.dysonExp_matB_op _ fun _ => hK

/-- For a continuous term the time-ordered exponential over one time step is the Dyson series. -/
theorem timeOrderedExp_cellMat [Nontrivial H] (l : L)
    {K : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hK : ContinuousOn K (Set.Icc 0 1)) :
    timeOrderedExp (fun s => (cellMat l (K s) : CoherentTower.Op (Cfg L Q) H)) 1 =
      dysonExp (fun s => (cellMat l (K s) : CoherentTower.Op (Cfg L Q) H)) 1 :=
  (dysonExp_eq_timeOrderedExp zero_le_one ((continuous_cellMat l).comp_continuousOn hK)).symm

/-- **The ideal evolution of a term on states**: if its entries from the clear cell are those of
the Kraus operators, the evolution applies, on the states whose cell is clear, the Kraus operators
and writes the outcome into the cell. -/
theorem dysonExp_cellMat_apply_of_entries (l : L)
    {K : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hK : ∀ a b, IntegrableOn (fun t => K t a b) (Set.Icc 0 1))
    {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (h : ∀ a x y, cellDyson K (a, x) (false, y) = N a x y) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : ∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) :
    dysonExp (fun s => (cellMat l (K s) : CoherentTower.Op (Cfg L Q) H)) 1 Ψ =
      slotOp l N (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  rw [dysonExp_cellMat l hK]
  ext p
  rw [cellMat_apply, slotOp_apply, Fintype.sum_prod_type, Fintype.sum_bool,
    sum_eq_zero fun y _ => by rw [hΨ _ (Function.update_self _ _ _), smul_zero], zero_add]
  exact sum_congr rfl fun y _ => by rw [h]; rfl

/-- **The ideal evolution of a term**: on the states whose cell is clear the evolution applies the
Kraus operators and writes the outcome into the cell exactly when its entries from the clear cell
are those of the Kraus operators. -/
theorem ideal_iff [Nontrivial H] (l : L)
    {K : ℝ → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ}
    (hK : ∀ a b, IntegrableOn (fun t => K t a b) (Set.Icc 0 1))
    (N : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    (∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 l = true → Ψ p = 0) →
      dysonExp (fun s => (cellMat l (K s) : CoherentTower.Op (Cfg L Q) H)) 1 Ψ =
        slotOp l N (fun _ => ContinuousLinearMap.id ℂ H) Ψ) ↔
      ∀ a x y, cellDyson K (a, x) (false, y) = N a x y := by
  constructor
  · intro h a x y
    rw [dysonExp_cellMat l hK] at h
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h0 : ∀ b, Function.update (0 : L → Bool) l b = 0 ↔ b = false := fun b =>
        ⟨fun e => by have h := congrFun e l; rw [Function.update_self] at h; exact h,
        fun e => by rw [e]; exact Function.update_eq_self l 0⟩
    have h1 := h (injP ((0 : L → Bool), y) v) fun p hp => by
      rw [injP_apply, ite_eq_right]
      rintro rfl
      exact Bool.false_ne_true hp
    have h2 := congrArg (fun Ψ : StateSp (Cfg L Q) H => Ψ (Function.update 0 l a, x)) h1
    simp only [cellMat_apply, slotOp_apply, Function.update_self, Function.update_idem, injP_apply,
      Prod.mk.injEq, h0, true_and, ContinuousLinearMap.id_apply, smul_ite, smul_zero,
      sum_ite_eq', mem_univ, ite_true] at h2
    rw [sum_eq_single (false, y) (fun c _ hc => ite_eq_right fun e => hc (Prod.ext e.1 e.2))
      (by simp), ite_eq_left ⟨rfl, rfl⟩] at h2
    exact smul_left_injective ℂ hv h2
  · exact fun h Ψ hΨ => dysonExp_cellMat_apply_of_entries l hK h hΨ

end Cells

/-! ### The data of a circuit -/

section Data

variable {Out : Type} (D : STower.Circuit Out)

/-- **The data of a circuit on register and qubits**, with the operators `K l p` of the ideal
location `l` for the value `p` of its parameter, read by `g l` from the register. -/
noncomputable abbrev cfgData (P : D.L → Type) {g : ∀ l, (D.L → Bool) → P l}
    (hg : ∀ l, CellInv (g l) l) (K : ∀ l, P l → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (reads : D.L → Set D.L → Prop) : Interface where
  X := Cfg D.L D.Q
  Loc := D.L
  prog := D.prog.map Prod.fst
  Sys := D.Q
  supp l := opSupp (opOf D l)
  P := P
  O _ := Bool
  Y _ := D.Q → F2
  gate := K
  blank _ := false
  cell _ l := regCell (hg l)
  IsTerm l k := ∀ b b', IsLocalMat (opSupp (opOf D l)) (cellBlock k b b')
  coup _ l := qubitAlg D.L (opSupp (opOf D l))
  Reads := reads

/-- **The data of a circuit of the Clifford tower**: every location applies its ideal
instrument, without control. -/
noncomputable abbrev cliffordData : Interface :=
  cfgData D (fun _ => Unit) (g := fun _ _ => ()) (fun _ _ _ => rfl)
    (fun l _ => idealK D (l, opOf D l)) fun _ _ => True

variable {D}

/-- A condition on the locations of the program is a condition on the labels. -/
theorem forall_prog_iff {p : D.L × CSSTower.Op D.Q → Prop} :
    (∀ x ∈ D.prog, p x) ↔ ∀ l, p (l, opOf D l) := by
  refine ⟨fun h l => ?_, fun h x hx => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (D.complete l)
    rw [opOf_eq D hx]
    exact h x hx
  · rw [← opOf_eq D hx]
    exact h x.1

/-- The condition that the locations of one time step act on disjoint qubits, on the labels. -/
theorem pairwise_disjoint_iff {time : D.L → ℕ} :
    (D.prog.Pairwise fun x y => time x.1 = time y.1 → Disjoint (opSupp x.2) (opSupp y.2)) ↔
      (D.prog.map Prod.fst).Pairwise fun l l' => time l = time l' →
        Disjoint (opSupp (opOf D l)) (opSupp (opOf D l')) := by
  rw [List.pairwise_map]
  exact List.Pairwise.iff_of_mem fun hx hy => by rw [opOf_eq' D hx, opOf_eq' D hy]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The locality of a coupling term, on the labels. -/
theorem coupling_iff {time : D.L → ℕ} {j : ℕ} {l : D.L}
    {f : ℝ → CoherentTower.Op (Cfg D.L D.Q) H} :
    (∃ x ∈ D.prog, x.1 = l ∧ time l = j ∧
        ∀ s ∈ Set.Ico (0 : ℝ) 1, f (j + s) ∈ qloc D.L H (opSupp x.2)) ↔
      time l = j ∧
        ∀ s ∈ Set.Ico (0 : ℝ) 1, f (j + s) ∈ tensAlg H (qubitAlg D.L (opSupp (opOf D l))) := by
  simp only [tensAlg_qubitAlg]
  constructor
  · rintro ⟨x, hx, rfl, h⟩
    rwa [opOf_eq' D hx]
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (D.complete l)
    exact ⟨x, hx, rfl, by rwa [opOf_eq' D hx] at h⟩

end Data

/-- A continuous map keeps continuity during each time step. -/
theorem isStepwiseContinuous_comp {A B : Type*} [CStarAlgebra A] [CStarAlgebra B] {X : ℝ → A}
    {n : ℕ} (hX : IsStepwiseContinuous X n) {φ : A → B} (hφ : Continuous φ) :
    IsStepwiseContinuous (fun s => φ (X s)) n := fun j hj =>
  let ⟨g, hg, h⟩ := hX j hj
  ⟨fun s => φ (g s), hφ.comp_continuousOn hg, fun _ hs => congrArg φ (h hs)⟩

/-- The entry of an operator continuous during each time step is continuous during each step. -/
theorem isStepwiseContinuous_entW {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q]
    [DecidableEq Q] {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {O : ℝ → CoherentTower.Op (Cfg L Q) H} {n : ℕ} (hO : IsStepwiseContinuous O n) (x : Q → F2) :
    IsStepwiseContinuous (fun s => entW L (O s) x x) n :=
  isStepwiseContinuous_comp (φ := fun O => entW L O x x) hO (continuous_entW x x)

/-! ### Models on these data, along the program -/

namespace HamModel

variable {Out : Type} {D : STower.Circuit Out} {P : D.L → Type} {g : ∀ l, (D.L → Bool) → P l}
  {hg : ∀ l, CellInv (g l) l} {K : ∀ l, P l → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
  {reads : D.L → Set D.L → Prop} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] {r : ℕ} (M : HamModel (cfgData D P hg K reads) H r)

/-- The schedule respects the order of the program. -/
theorem pairwise_time : D.prog.Pairwise fun x y => M.time x.1 ≤ M.time y.1 :=
  (List.pairwise_map (f := Prod.fst)).1 M.time_sorted

/-- The locations of one time step act on disjoint qubits. -/
theorem pairwise_disjoint : D.prog.Pairwise fun x y =>
    M.time x.1 = M.time y.1 → Disjoint (opSupp x.2) (opSupp y.2) :=
  pairwise_disjoint_iff.2 M.disjoint

/-- The coupling term of a location acts on the qubits of the location and the bath. -/
theorem exists_mem_qloc {j : ℕ} (hj : j < M.steps) {a : Fin (r + 1)} {l : D.L}
    (h : M.cloc j a = some l) : ∃ x ∈ D.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, M.hSB a (j + s) ∈ qloc D.L H (opSupp x.2) :=
  coupling_iff.2 (M.cloc_some j hj a l h)

/-- **The terms of a model perform the ideal locations**: on the states whose cell of the location
is clear, the evolution of the term over the step is the ideal location, written coherently into
the cell. -/
theorem dysonExp_cellMat_apply (l : D.L) (p : P l)
    (hk : ∀ a b, IntegrableOn (fun s => M.k l p s a b) (Set.Icc 0 1))
    {Ψ : StateSp (Cfg D.L D.Q) H} (hΨ : ∀ q : Cfg D.L D.Q, q.1 l = true → Ψ q = 0) :
    dysonExp (fun s => (cellMat l (M.k l p s) : CoherentTower.Op (Cfg D.L D.Q) H)) 1 Ψ =
      slotOp l (K l p) (fun _ => ContinuousLinearMap.id ℂ H) Ψ :=
  dysonExp_cellMat_apply_of_entries l hk (M.k_ideal l p) hΨ

/-- **The Hamiltonian of the bath** of a model, as an operator on register, qubits and bath. -/
noncomputable def cfgHB (s : ℝ) : CoherentTower.Op (Cfg D.L D.Q) H :=
  matB 1 (M.HB s)

/-- The Hamiltonian of the bath is self-adjoint. -/
theorem isSelfAdjoint_cfgHB (s : ℝ) : IsSelfAdjoint (M.cfgHB s) :=
  isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)

/-- The Hamiltonian of the bath acts on no qubit. -/
theorem cfgHB_mem (s : ℝ) : M.cfgHB s ∈ qloc D.L H (∅ : Finset D.Q) :=
  matB_one_mem_qloc (M.HB s)

variable {M}

/-- The Hamiltonian of the bath of a model with integrable terms is integrable. -/
theorem IsRegular.integrableOn_cfgHB (hM : M.IsRegular) :
    IntegrableOn M.cfgHB (Set.Icc 0 (M.steps : ℝ)) :=
  integrableOn_matB_one hM.HB_integrable

/-- The Hamiltonian of the bath of a model continuous during each step is continuous during each
step. -/
theorem IsStepwise.cfgHB_stepwise (hM : M.IsStepwise) : IsStepwiseContinuous M.cfgHB M.steps :=
  isStepwiseContinuous_comp (X := M.HB) (n := M.steps) (φ := matB 1) hM.HB_stepwise
    (continuous_matB_right 1)

end HamModel

end HamNoise
