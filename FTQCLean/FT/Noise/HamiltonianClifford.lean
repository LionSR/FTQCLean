/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Hamiltonian
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# The Hamiltonian noise model on Clifford circuits

The models `QHam.HamModel D H r` and `QHam.HamModelReg D H r` of a circuit `D` of the Clifford
tower are the general model `HamNoise.HamModel` of Definition 15.2 on the data of `D`: the first
with terms continuous during each time step, the second with integrable terms. Both statements are
equivalences that keep the evolution of computer and bath.

The computer has a one-bit cell for the outcome of every location and the qubits of the circuit;
the operators of a location are written on its cell and all qubits, and act on the qubits of the
location only. The coupling terms act on qubits and bath, not on the cells.

## Main definitions

* `HamNoise.regCell`: a cell of the register and the qubits, controlled by a function of the
  register that does not see the cell.
* `HamNoise.qubitAlg`: the operators on the qubits of a set, on the configurations of register and
  qubits.
* `HamNoise.cliffordData D`: the data of a circuit of the Clifford tower.
* `HamNoise.ofSTower`: **the equivalence** of `QHam.HamModel D H r` with the models on these data
  continuous during each time step.
* `HamNoise.ofSTowerReg`: **the equivalence** of `QHam.HamModelReg D H r` with the models on these
  data with integrable terms.

## Main statements

* `HamNoise.tensAlg_qubitAlg`: the operators on the qubits of a set and the bath.
* `HamNoise.ideal_iff`: the ideal evolution of a term, on states or entrywise.
* `HamNoise.evolution_ofSTower`, `HamNoise.evolution_ofSTowerReg`: the evolutions agree.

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
  rw [dysonExp_cellMat l hK]
  constructor
  · intro h a x y
    obtain ⟨v, hv⟩ := exists_ne (0 : H)
    have h0 : ∀ b, Function.update (0 : L → Bool) l b = 0 ↔ b = false := fun b =>
      ⟨fun e => by simpa using congrFun e l, fun e => by rw [e]; exact Function.update_eq_self l 0⟩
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
  · intro h Ψ hΨ
    ext p
    rw [cellMat_apply, slotOp_apply, Fintype.sum_prod_type, Fintype.sum_bool,
      sum_eq_zero fun y _ => by rw [hΨ _ (Function.update_self _ _ _), smul_zero], zero_add]
    exact sum_congr rfl fun y _ => by rw [h]; rfl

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

/-! ### The equivalences -/

section Equivalence

attribute [ext] QHam.HamModelReg QHam.HamModel

variable {Out : Type} {D : STower.Circuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}

/-- **A model with integrable terms of a circuit of the Clifford tower as a model on the data of
the circuit.** -/
noncomputable def cliffordModel [Nontrivial H] (M : HamModelReg D H r) :
    HamModel (cliffordData D) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := List.pairwise_map.2 M.time_sorted
  disjoint := pairwise_disjoint_iff.1 M.disjoint
  causal _ := trivial
  k l _ := M.k l
  k_isHermitian l _ := M.k_isHermitian l
  k_isTerm l _ := forall_prog_iff.1 M.k_local l
  k_ideal l _ := (ideal_iff l (M.k_integrable l) _).1 (forall_prog_iff.1 M.k_ideal l)
  HB s := entW D.L (M.HB s) 0 0
  HB_isSelfAdjoint s := isSelfAdjoint_entW (M.HB_isSelfAdjoint s) 0
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  cloc := M.cloc
  cloc_some j hj a l h := coupling_iff.1 (M.cloc_some j hj a l h)
  cloc_none := M.cloc_none

/-- **A model with integrable terms on the data of a circuit of the Clifford tower as a model of
the circuit.** -/
noncomputable def cliffordReg [Nontrivial H] (M : HamModel (cliffordData D) H r)
    (hM : M.IsRegular) : HamModelReg D H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := (List.pairwise_map (f := Prod.fst)).1 M.time_sorted
  disjoint := pairwise_disjoint_iff.2 M.disjoint
  k l := M.k l ()
  k_isHermitian l := M.k_isHermitian l ()
  k_integrable l := hM.k_integrable l ()
  k_local := forall_prog_iff.2 fun l => M.k_isTerm l ()
  k_ideal := forall_prog_iff.2 fun l => (ideal_iff l (hM.k_integrable l ()) _).2 (M.k_ideal l ())
  HB s := matB 1 (M.HB s)
  HB_isSelfAdjoint s := isSelfAdjoint_matB isHermitian_one (M.HB_isSelfAdjoint s)
  HB_mem s := matB_one_mem_qloc (M.HB s)
  HB_integrable := integrableOn_matB_one hM.HB_integrable
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  hSB_integrable := hM.hSB_integrable
  cloc := M.cloc
  cloc_some j hj a l h := coupling_iff.2 (M.cloc_some j hj a l h)
  cloc_none := M.cloc_none

variable (D H r) in
/-- **The models with integrable terms of a circuit of the Clifford tower** (`QHam.HamModelReg`)
are the models with integrable terms on the data of the circuit. -/
noncomputable def ofSTowerReg [Nontrivial H] :
    HamModelReg D H r ≃ {M : HamModel (cliffordData D) H r // M.IsRegular} where
  toFun M := ⟨cliffordModel M,
    { k_integrable := fun l _ => M.k_integrable l
      HB_integrable := integrableOn_entW M.HB_integrable 0
      hSB_integrable := M.hSB_integrable }⟩
  invFun M := cliffordReg M.val M.property
  left_inv M :=
    HamModelReg.ext rfl rfl rfl (funext fun s => matB_one_entW (M.HB_mem s)) rfl rfl
  right_inv M := Subtype.ext
    (HamModel.ext rfl rfl rfl (funext fun s => entW_matB_one (M.val.HB s) 0) rfl rfl)

/-- The system Hamiltonian is the same. -/
theorem HS_cliffordModel [Nontrivial H] (M : HamModelReg D H r) (s : ℝ) :
    (cliffordModel M).HS s = M.HS s := by
  rw [HamModel.HS, HamModelReg.HS]
  refine sum_congr rfl fun l _ => ?_
  exact (cellMat_eq_matB (g := fun _ => ()) (fun _ _ => rfl) (M.k l (Int.fract s))).symm

/-- **The evolution of computer and bath is the same.** -/
theorem evolution_ofSTowerReg [Nontrivial H] (M : HamModelReg D H r) :
    (ofSTowerReg D H r M).val.evolution = M.evolution := by
  change (cliffordModel M).evolution = M.evolution
  have hB : ∀ s, matB 1 ((cliffordModel M).HB s) = M.HB s := fun s => matB_one_entW (M.HB_mem s)
  rw [HamModel.evolution, HamModelReg.evolution]
  simp only [HS_cliffordModel, hB]
  rfl

/-- The Hamiltonian of the bath of a model continuous during each step, as a model with integrable
terms. -/
theorem toReg_HB (M : QHam.HamModel D H r) : M.toReg.HB = M.HB :=
  (Classical.choose_spec M.exists_noise_eq).1

/-- The coupling terms of a model continuous during each step, as a model with integrable
terms. -/
theorem toReg_hSB (M : QHam.HamModel D H r) : M.toReg.hSB = M.hSB :=
  (Classical.choose_spec M.exists_noise_eq).2.1

variable (D H r) in
/-- **The Hamiltonian models of a circuit of the Clifford tower** (`QHam.HamModel`) are the models
continuous during each time step on the data of the circuit. -/
noncomputable def ofSTower [Nontrivial H] :
    QHam.HamModel D H r ≃ {M : HamModel (cliffordData D) H r // M.IsStepwise} where
  toFun M := ⟨cliffordModel M.toReg,
    { k_continuousOn := fun l _ => M.k_continuousOn l
      HB_stepwise := isStepwiseContinuous_comp (X := M.toReg.HB) (n := M.steps)
        (φ := fun O => entW D.L O 0 0) (by rw [toReg_HB]; exact M.HB_stepwise)
        (continuous_entW 0 0)
      hSB_stepwise := fun a => by
        change IsStepwiseContinuous (M.toReg.hSB a) M.steps
        rw [toReg_hSB]
        exact M.hSB_stepwise a }⟩
  invFun M :=
    { cliffordReg M.val M.property.isRegular with
      k_continuousOn := fun l => M.property.k_continuousOn l ()
      k_ideal := fun x hx Ψ hΨ =>
        (congrArg (fun O : CoherentTower.Op (Cfg D.L D.Q) H => O Ψ)
          (timeOrderedExp_cellMat x.1 (M.property.k_continuousOn x.1 ()))).trans
            ((cliffordReg M.val M.property.isRegular).k_ideal x hx Ψ hΨ)
      HB_stepwise := isStepwiseContinuous_comp (X := M.val.HB) (n := M.val.steps) (φ := matB 1)
        M.property.HB_stepwise (continuous_matB_right 1)
      hSB_stepwise := M.property.hSB_stepwise }
  left_inv M := QHam.HamModel.ext rfl rfl rfl
    ((funext fun s => matB_one_entW (M.toReg.HB_mem s)).trans (toReg_HB M)) (toReg_hSB M) rfl
  right_inv M := by
    refine Subtype.ext (HamModel.ext rfl rfl rfl (funext fun s => ?_) (toReg_hSB _) rfl)
    change entW D.L (QHam.HamModel.toReg _ |>.HB s) 0 0 = _
    rw [toReg_HB]
    exact entW_matB_one (M.val.HB s) 0

/-- **The evolution of computer and bath is the same.** -/
theorem evolution_ofSTower [Nontrivial H] (M : QHam.HamModel D H r) :
    (ofSTower D H r M).val.evolution = M.evolution :=
  (evolution_ofSTowerReg M.toReg).trans M.evolution_toReg

end Equivalence

end HamNoise
