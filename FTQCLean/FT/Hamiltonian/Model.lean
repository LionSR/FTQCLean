/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.NonMarkovianStepwise
import FTQCLean.FT.Hamiltonian.CellLocal
import FTQCLean.FT.Hamiltonian.TimeOrdered
import FTQCLean.FT.Noise.HamiltonianClifford
import FTQCLean.FT.Noise.HamiltonianPaths
import FTQCLean.FT.Tower.CoherentClifford

/-!
# The Hamiltonian model on a circuit with a schedule

Definition 15.2 describes the noise of a quantum computer by a Hamiltonian
`H = H_S + H_B + H_SB`: the system Hamiltonian `H_S` performs the ideal circuit (measurements
made coherently, with noiseless qubits for the classical bits), `H_B` is any Hamiltonian of the
bath, and the coupling `H_SB` is a sum of terms, each on one qubit and the bath, of norm at most
`η`. For a circuit of the tower `STower.Circuit` this is the model `HamNoise.HamModel` on the data
`HamNoise.cliffordData` of the circuit, with terms continuous during each time step: every location
is performed during one time step by a Hermitian matrix on its cell and its qubits, the locations
of a step act on disjoint qubits, and during a step a coupling term acts on the qubits of a
location of the step, or vanishes.

## Main definitions

* `QHam.HamModel D H r`: a Hamiltonian model of the circuit `D` with bath `H` and `r + 1`
  coupling terms.
* `QHam.HamModel.HS`: the system Hamiltonian; `QHam.HamModel.evolution`: the evolution;
  `QHam.HamModel.stepEvol`: the evolution of one step with the coupling switched off outside a
  set of locations; `QHam.HamModel.W`: the fault-path operators (`HamNoise.HamModel.W`).

## Main statements

* `QHam.HamModel.evolution_eq_tprod`: the evolution is the time-ordered product over the time
  steps.
* `QHam.HamModel.sum_W`, `QHam.HamModel.isLocallyBounded_W`: the fault-path expansion of the
  evolution and its bound.
* `QHam.HamModel.exists_stepEvol_eq`: the evolution of a step is the product of the ideal
  locations of the step outside the set and an operator on the cells and qubits of the others.
* `QHam.HamModel.stepEvol_apply_clear`: on states whose cells of the step are clear, it is a sum
  of products of location operators, ideal outside the set and local inside, times bath operators.

The coupling acts on a qubit only during the time steps in which a location acts on it
(`cloc_some`), as in the proof of Lemma 15.6 (pp. 309-310), where every qubit and fine time at which
`H_SB` acts lie in a location. A qubit idle during a step is a wait location (Definition 10.1,
item 3), so in a circuit with a wait location at every idle step of its qubits each qubit is coupled
at every step from its first location to its last one; a theorem on a circuit that leaves qubits
idle without wait locations says so in its own docstring. See the design note of the item
`g15.thm155_hamiltonian`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and the proof of Theorem 15.5 (p. 309).
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model of a circuit with a schedule** (Definition 15.2), with bath `H` and
`r + 1` coupling terms: a model `HamNoise.HamModel` on the data of the circuit whose terms are
continuous during each time step. Time is measured in time steps; the step `j` is `[j, j + 1)`. -/
abbrev HamModel (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) : Type _ :=
  {M : HamNoise.HamModel (HamNoise.cliffordData D) H r // M.IsStepwise}

section Clear

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [CompleteSpace H] in
/-- A location operator on the cell `l` keeps another cell `c` clear. -/
theorem slotOp_apply_eq_zero_of_clear {l c : L} (hc : c ≠ l)
    (N : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : ∀ p : Cfg L Q, p.1 c = true → Ψ p = 0) (p : Cfg L Q) (hp : p.1 c = true) :
    slotOp l N E Ψ p = 0 := by
  rw [slotOp_apply]
  refine sum_eq_zero fun y _ => ?_
  rw [hΨ _ (by simp only [Function.update_of_ne hc]; exact hp), map_zero, smul_zero]

omit [CompleteSpace H] in
/-- A product of a qubit matrix and a bath operator keeps every cell clear. -/
theorem qbOp_apply_eq_zero_of_clear {c : L} (N : Matrix (Q → F2) (Q → F2) ℂ) (E : H →L[ℂ] H)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 c = true → Ψ p = 0) (p : Cfg L Q)
    (hp : p.1 c = true) : qbOp L N E Ψ p = 0 := by
  rw [qbOp_apply]
  exact sum_eq_zero fun y _ => by rw [hΨ (p.1, y) hp, map_zero, smul_zero]

omit [CompleteSpace H] in
/-- A product of operators that keep the cell `c` clear keeps it clear. -/
theorem list_prod_apply_eq_zero_of_clear {c : L} (Os : List (CoherentTower.Op (Cfg L Q) H))
    (hOs : ∀ O ∈ Os, ∀ Ψ : StateSp (Cfg L Q) H, (∀ p : Cfg L Q, p.1 c = true → Ψ p = 0) →
      ∀ p : Cfg L Q, p.1 c = true → O Ψ p = 0)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : ∀ p : Cfg L Q, p.1 c = true → Ψ p = 0) (p : Cfg L Q)
    (hp : p.1 c = true) : Os.prod Ψ p = 0 := by
  induction Os generalizing p with
  | nil => exact hΨ p hp
  | cons O Os ih =>
    rw [List.prod_cons, mul_apply_eq_comp]
    exact hOs O List.mem_cons_self _ (fun p' hp' => ih (fun O' hO' => hOs O'
      (List.mem_cons_of_mem _ hO')) p' hp') p hp

omit [Fintype Q] [DecidableEq Q] in
/-- The blocks of the matrix of a location operator with local matrices are local. -/
theorem isLocalMat_cellBlock_slotMat {S : Finset Q} {N : Bool → Matrix (Q → F2) (Q → F2) ℂ}
    (hN : ∀ b, IsLocalMat S (N b)) (b b' : Bool) : IsLocalMat S (cellBlock (slotMat N) b b') := by
  rw [cellBlock_slotMat]
  split_ifs
  · exact hN b
  · exact isLocalMat_zero S

omit [CompleteSpace H] in
/-- **Location operators on different cells with local matrices on disjoint qubits commute.** -/
theorem commute_slotOp {l l' : L} (hl : l ≠ l') {S S' : Finset Q} (hS : Disjoint S S')
    {N N' : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hN : ∀ b, IsLocalMat S (N b))
    (hN' : ∀ b, IsLocalMat S' (N' b)) :
    Commute (slotOp l N fun _ => ContinuousLinearMap.id ℂ H)
      (slotOp l' N' fun _ => ContinuousLinearMap.id ℂ H) := by
  rw [slotOp_eq_cellMat, slotOp_eq_cellMat]
  exact commute_cellMat_of_mem_cqloc (C := {l'}) (Finset.notMem_singleton.2 hl) hS
    (isLocalMat_cellBlock_slotMat hN)
    (cellMat_mem_cqloc (Finset.mem_singleton_self l') (isLocalMat_cellBlock_slotMat hN'))

omit [CompleteSpace H] in
/-- **A bath operator commutes with every location operator** with the identity on the bath. -/
theorem commute_slotOp_qbOp (l : L) (N : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : H →L[ℂ] H) :
    Commute (slotOp l N fun _ => ContinuousLinearMap.id ℂ H) (qbOp L 1 E) := by
  rw [slotOp_eq_cellMat]
  exact commute_cellMat_of_mem_cqloc (C := ∅) (S := univ) (Finset.notMem_empty l)
    (disjoint_empty_right _) (isLocalMat_cellBlock_slotMat fun b =>
      ⟨fun x y ⟨q, hq, _⟩ => absurd (mem_univ q) hq, fun x y z hz => by
        rw [show z = 0 from funext fun q => hz q (mem_univ q), add_zero, add_zero]⟩)
    (qloc_le_cqloc ∅ ∅ (qbOp_mem_qloc (isLocalMat_one ∅) E))

end Clear

namespace HamModel

variable {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r)

/-- The number of time steps. -/
abbrev steps : ℕ := M.val.steps

/-- There is at least one time step. -/
theorem one_le_steps : 1 ≤ M.steps := M.val.one_le_steps

/-- The time step of every location. -/
abbrev time : D.L → ℕ := M.val.time

/-- Every location is performed during the computation. -/
theorem time_lt (l : D.L) : M.time l < M.steps := M.val.time_lt l

/-- The schedule respects the order of the program. -/
theorem time_sorted : D.prog.Pairwise fun x y => M.time x.1 ≤ M.time y.1 := M.val.pairwise_time

/-- The locations of one time step act on disjoint qubits. -/
theorem disjoint : D.prog.Pairwise fun x y =>
    M.time x.1 = M.time y.1 → Disjoint (opSupp x.2) (opSupp y.2) :=
  M.val.pairwise_disjoint

/-- The term of the system Hamiltonian of every location, a matrix on the cell of the location
and the qubits, as a function of the time since the beginning of its step. -/
abbrev k (l : D.L) : ℝ → Matrix (Bool × (D.Q → F2)) (Bool × (D.Q → F2)) ℂ := M.val.k l ()

/-- The terms of the system Hamiltonian are Hermitian. -/
theorem k_isHermitian (l : D.L) (s : ℝ) : (M.k l s).IsHermitian := M.val.k_isHermitian l () s

/-- They are continuous during the step. -/
theorem k_continuousOn (l : D.L) : ContinuousOn (M.k l) (Set.Icc 0 1) :=
  M.property.k_continuousOn l ()

/-- The entries of the terms of the system Hamiltonian are integrable during the step. -/
theorem k_integrable (l : D.L) (a b : Bool × (D.Q → F2)) :
    IntegrableOn (fun s => M.k l s a b) (Set.Icc 0 1) :=
  M.property.isRegular.k_integrable l () a b

/-- The term of a location acts only on the qubits of the location (and its cell). -/
theorem k_local : ∀ x ∈ D.prog, ∀ s b b', IsLocalMat (opSupp x.2) (cellBlock (M.k x.1 s) b b') :=
  HamNoise.forall_prog_iff.2 fun l => M.val.k_isTerm l ()

/-- **The system Hamiltonian performs the ideal circuit**: on the states whose cell of the
location is clear, the evolution of its term over the step is the ideal location, written
coherently into the cell. -/
theorem k_ideal (x : D.L × CSSTower.Op D.Q) (hx : x ∈ D.prog) (Ψ : StateSp (Cfg D.L D.Q) H)
    (hΨ : ∀ p : Cfg D.L D.Q, p.1 x.1 = true → Ψ p = 0) :
    timeOrderedExp (fun s => (cellMat x.1 (M.k x.1 s) : CoherentTower.Op (Cfg D.L D.Q) H)) 1 Ψ =
      slotOp x.1 (idealK D x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · ext p
    exact Subsingleton.elim _ _
  have h : _ = slotOp x.1 (idealK D (x.1, opOf D x.1)) (fun _ => ContinuousLinearMap.id ℂ H) Ψ :=
    M.val.dysonExp_cellMat_apply x.1 () (M.k_integrable x.1) hΨ
  rwa [HamNoise.timeOrderedExp_cellMat x.1 (M.k_continuousOn x.1), ← opOf_eq D hx]

/-- The Hamiltonian of the bath, as an operator on register, qubits and bath. -/
noncomputable abbrev HB : ℝ → CoherentTower.Op (Cfg D.L D.Q) H := M.val.cfgHB

/-- The Hamiltonian of the bath is self-adjoint. -/
theorem HB_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HB s) := M.val.isSelfAdjoint_cfgHB s

/-- The Hamiltonian of the bath acts on the bath only. -/
theorem HB_mem (s : ℝ) : M.HB s ∈ qloc D.L H (∅ : Finset D.Q) := M.val.cfgHB_mem s

/-- The Hamiltonian of the bath is continuous during each time step. -/
theorem HB_stepwise : IsStepwiseContinuous M.HB M.steps := M.property.cfgHB_stepwise

/-- The terms of the coupling of system and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg D.L D.Q) H := M.val.hSB

/-- The coupling terms are self-adjoint. -/
theorem hSB_isSelfAdjoint (a : Fin (r + 1)) (s : ℝ) : IsSelfAdjoint (M.hSB a s) :=
  M.val.hSB_isSelfAdjoint a s

/-- The coupling terms are continuous during each time step. -/
theorem hSB_stepwise (a : Fin (r + 1)) : IsStepwiseContinuous (M.hSB a) M.steps :=
  M.property.hSB_stepwise a

/-- The location to which a coupling term belongs during a time step, if any. -/
abbrev cloc : ℕ → Fin (r + 1) → Option D.L := M.val.cloc

/-- **The coupling is local**: during a time step a coupling term with a location acts on the
qubits of this location, performed in this step, and the bath. A term on one qubit of the
location and the bath, as in Definition 15.2, is a special case (`QCoh.qloc_mono`). -/
theorem cloc_some (j : ℕ) (hj : j < M.steps) (a : Fin (r + 1)) (l : D.L)
    (h : M.cloc j a = some l) : ∃ x ∈ D.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, M.hSB a (j + s) ∈ qloc D.L H (opSupp x.2) :=
  M.val.exists_mem_qloc hj h

/-- A coupling term without a location vanishes during the time step. -/
theorem cloc_none (j : ℕ) (hj : j < M.steps) (a : Fin (r + 1)) (h : M.cloc j a = none) (s : ℝ)
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : M.hSB a (j + s) = 0 :=
  M.val.cloc_none j hj a h s hs

/-- **The system Hamiltonian** (`HamNoise.HamModel.HS`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg D.L D.Q) H := M.val.HS s

/-- The system Hamiltonian at a time of the step `j` is the sum of the terms of the locations of
the step. -/
theorem HS_eq (s : ℝ) :
    M.HS s = ∑ l with M.time l = ⌊s⌋₊, cellMat l (M.k l (Int.fract s)) :=
  sum_congr rfl fun l _ =>
    (HamNoise.cellMat_eq_matB (g := fun _ => ()) (fun _ _ => rfl) (M.k l (Int.fract s))).symm

/-- The locations of a time step, in the order of the program. -/
def layer (j : ℕ) : List (D.L × CSSTower.Op D.Q) :=
  D.prog.filter fun x => M.time x.1 = j

/-- The cells and the sets of qubits of the locations of a time step that lie in `Ξ`. -/
def faulty (Ξ : Finset (Option D.L)) (j : ℕ) : List (D.L × Finset D.Q) :=
  ((M.layer j).filter fun x => some x.1 ∈ Ξ).map fun x => (x.1, opSupp x.2)

/-- **The evolution of one time step with the coupling switched off outside `Ξ`**: the
time-ordered exponential of `H_S + H_B` and the coupling terms that belong to `Ξ` in the step. -/
noncomputable def stepEvol (Ξ : Finset (Option D.L)) (j : ℕ) : CoherentTower.Op (Cfg D.L D.Q) H :=
  timeOrderedExp (fun s => ∑ i, blockTerms M.HS M.HB M.hSB M.cloc Ξ j i s) 1

/-- **The evolution of computer and bath** (`HamNoise.HamModel.evolution`). -/
noncomputable def evolution : CoherentTower.Op (Cfg D.L D.Q) H := M.val.evolution

/-- **The evolution of a Hamiltonian model is the Dyson series** of `H_S + H_B + H_SB` over the
`steps` time steps. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps :=
  rfl

/-- **The evolution is the time-ordered product** over the time steps of the time-ordered
exponentials of `H_S + H_B + H_SB`. -/
theorem evolution_eq_tprod : M.evolution = tprod (fun j => timeOrderedExp
    (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1) M.steps :=
  M.property.evolution_eq

/-- **The fault-path operators of the model** (eq. (15.34), `HamNoise.HamModel.W`): the coupling at
the locations of `Ω`, with the ideal evolution subtracted at each of them. -/
noncomputable def W (Ω : Finset D.L) : CoherentTower.Op (Cfg D.L D.Q) H := M.val.W Ω

/-- The fault-path operators are combinations of the evolutions with the coupling switched off
outside a set of locations, each the product of its steps. -/
theorem W_eq_limitW (Ω : Finset D.L) : M.W Ω =
    limitW M.HS M.HB M.hSB M.cloc M.steps (Ω.map Function.Embedding.some) :=
  M.property.W_eq_limitW Ω

/-- **The fault-path expansion of the evolution** (eq. (15.33)): the fault-path operators sum to
the evolution of the model. -/
theorem sum_W : ∑ Ω, M.W Ω = M.evolution := M.val.sum_W

/-- **The fault-path operators are locally bounded** (the hypothesis of Lemma 15.6): the sum of
the fault paths through the locations of `S` has norm at most the product over `S` of `η` times
the number of coupling terms of the location. -/
theorem isLocallyBounded_W {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun l => locCount M.cloc M.steps (some l) * η :=
  M.property.isRegular.isLocallyBounded_W hη

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary : M.evolution ∈ unitary (CoherentTower.Op (Cfg D.L D.Q) H) :=
  M.property.isRegular.evolution_mem_unitary

/-- The evolution with the coupling switched off outside `Ξ` is the product of the steps. -/
theorem switchedEvolution_eq (Ξ : Finset (Option D.L)) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ = tprod (M.stepEvol Ξ) M.steps :=
  rfl

/-- The locations of the time step `j` are those of the program performed at `j`. -/
theorem mem_layer {j : ℕ} {x : D.L × CSSTower.Op D.Q} :
    x ∈ M.layer j ↔ x ∈ D.prog ∧ M.time x.1 = j := by
  simp [layer]

/-- The labels of the locations of a time step are distinct. -/
theorem nodup_layer (j : ℕ) : ((M.layer j).map Prod.fst).Nodup :=
  D.nodup.sublist ((List.filter_sublist).map _)

/-- The labels of the locations of the time step `j` are the labels of time `j`. -/
theorem toFinset_layer (j : ℕ) :
    ((M.layer j).map Prod.fst).toFinset = univ.filter fun l => M.time l = j := by
  ext l
  simp only [List.mem_toFinset, List.mem_map, mem_layer, Finset.mem_filter, mem_univ, true_and]
  constructor
  · rintro ⟨x, ⟨_, hx⟩, rfl⟩
    exact hx
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (D.complete l)
    exact ⟨x, ⟨hx, h⟩, rfl⟩

/-- The system Hamiltonian during the time step `j`: the sum of the terms of its locations. -/
theorem HS_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    M.HS (j + s) = ((M.layer j).map fun x => cellMat x.1 (M.k x.1 s)).sum := by
  have hfl : ⌊(j : ℝ) + s⌋₊ = j := by
    rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    constructor <;> linarith [hs.1, hs.2]
  have hfr : Int.fract ((j : ℝ) + s) = s := by
    rw [Int.fract_natCast_add, Int.fract_eq_self.mpr hs]
  rw [HS_eq, hfl, hfr, ← toFinset_layer, List.sum_toFinset _ (M.nodup_layer j), List.map_map]
  rfl

/-- The system Hamiltonian is self-adjoint. -/
theorem HS_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HS s) := M.val.HS_isSelfAdjoint s

/-- The system Hamiltonian is continuous during each time step. -/
theorem HS_stepwise : IsStepwiseContinuous M.HS M.steps := M.property.HS_stepwise

/-- The locations of a time step have distinct labels and act on disjoint qubits. -/
theorem pairwise_layer (j : ℕ) : (M.layer j).Pairwise fun x y =>
    x.1 ≠ y.1 ∧ Disjoint (opSupp x.2) (opSupp y.2) := by
  rw [layer, List.pairwise_filter]
  refine ((List.pairwise_map.mp D.nodup).and M.disjoint).imp fun ⟨hne, hd⟩ hx hy => ⟨hne, hd ?_⟩
  simp only [decide_eq_true_eq] at hx hy
  rw [hx, hy]

/-- Two locations of a time step with different labels act on disjoint qubits. -/
theorem disjoint_of_mem_layer {j : ℕ} {x y : D.L × CSSTower.Op D.Q} (hx : x ∈ M.layer j)
    (hy : y ∈ M.layer j) (hxy : x.1 ≠ y.1) : Disjoint (opSupp x.2) (opSupp y.2) := by
  have : Std.Symm fun x y : D.L × CSSTower.Op D.Q =>
      x.1 ≠ y.1 ∧ Disjoint (opSupp x.2) (opSupp y.2) := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  exact ((M.pairwise_layer j).forall hx hy fun h => hxy (h ▸ rfl)).2

/-- A list sum splits into the sums over the elements that satisfy a predicate and the others. -/
theorem _root_.List.sum_map_eq_filter_add_filter {α β : Type*} [AddCommMonoid β] (l : List α)
    (p : α → Bool) (f : α → β) :
    (l.map f).sum = ((l.filter p).map f).sum + ((l.filter fun x => !p x).map f).sum := by
  rw [← List.sum_append, ← List.map_append, ((List.filter_append_perm p l).map f).sum_eq]

/-- **The evolution of a step factors**: it is the product of the evolutions of the terms of the
locations of the step outside `Ξ` and an operator acting only on the cells and the qubits of the
locations of the step in `Ξ`, and the bath. -/
theorem exists_stepEvol_eq (Ξ : Finset (Option D.L)) {j : ℕ} (hj : j < M.steps) :
    ∃ Y ∈ cqloc D.L H ((M.faulty Ξ j).map Prod.fst).toFinset
        ((M.faulty Ξ j).toFinset.biUnion Prod.snd),
      M.stepEvol Ξ j = (((M.layer j).filter fun x => some x.1 ∉ Ξ).map fun x =>
        timeOrderedExp (fun s => (cellMat x.1 (M.k x.1 s) :
          CoherentTower.Op (Cfg D.L D.Q) H)) 1).prod * Y := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · refine ⟨0, zero_mem _, ?_⟩
    ext Ψ p
    exact Subsingleton.elim _ _
  set good := (M.layer j).filter fun x => some x.1 ∉ Ξ with hgood
  set bad := (M.layer j).filter fun x => some x.1 ∈ Ξ with hbad
  set C := ((M.faulty Ξ j).map Prod.fst).toFinset with hC
  set S := (M.faulty Ξ j).toFinset.biUnion Prod.snd with hS
  have hmemC : ∀ {l}, l ∈ C ↔ ∃ y ∈ bad, y.1 = l := by
    intro l
    rw [hC, List.mem_toFinset, faulty, List.map_map]
    simp only [List.mem_map, Function.comp_apply]
    exact Iff.rfl
  have hsubS : ∀ y ∈ bad, opSupp y.2 ⊆ S := fun y hy _ hq =>
    Finset.mem_biUnion.2 ⟨(y.1, opSupp y.2), List.mem_toFinset.2 (List.mem_map_of_mem hy), hq⟩
  have hnotC : ∀ x ∈ good, x.1 ∉ C := by
    intro x hx hxC
    obtain ⟨y, hy, hyx⟩ := hmemC.1 hxC
    have h1 := (List.mem_filter.1 hx).2
    have h2 := (List.mem_filter.1 hy).2
    simp only [decide_eq_true_eq] at h1 h2
    exact h1 (hyx ▸ h2)
  have hdisjS : ∀ x ∈ good, Disjoint (opSupp x.2) S := by
    intro x hx
    rw [hS, Finset.disjoint_biUnion_right]
    intro i hi
    rw [List.mem_toFinset, faulty, List.mem_map] at hi
    obtain ⟨y, hy, rfl⟩ := hi
    exact M.disjoint_of_mem_layer (List.mem_of_mem_filter hx) (List.mem_of_mem_filter hy)
      fun h => hnotC x hx (hmemC.2 ⟨y, hy, h.symm⟩)
  obtain ⟨gB, hgBc, hgB⟩ := M.HB_stepwise j hj
  choose g hgc hg using fun a => M.hSB_stepwise a j hj
  let kt : D.L × CSSTower.Op D.Q → ℝ → CoherentTower.Op (Cfg D.L D.Q) H :=
    fun x s => cellMat x.1 (M.k x.1 s)
  let X : ℝ → CoherentTower.Op (Cfg D.L D.Q) H := fun s => (good.map fun x => kt x s).sum
  let Y : ℝ → CoherentTower.Op (Cfg D.L D.Q) H := fun s => (bad.map fun x => kt x s).sum + gB s +
    ∑ a, if M.cloc j a ∈ Ξ then g a s else 0
  have hkt : ∀ x, ContinuousOn (kt x) (Set.Icc 0 1) := fun x =>
    (continuous_cellMat x.1).comp_continuousOn (M.k_continuousOn x.1)
  have hloc : ∀ x ∈ D.prog, ∀ s b b', IsLocalMat (opSupp x.2) (cellBlock (M.k x.1 s) b b') :=
    M.k_local
  have hXc : ContinuousOn X (Set.Icc 0 1) := continuousOn_list_sum good fun x _ => hkt x
  have hYc : ContinuousOn Y (Set.Icc 0 1) := by
    refine ((continuousOn_list_sum bad fun x _ => hkt x).add hgBc).add
      (continuousOn_finsetSum _ fun a _ => ?_)
    by_cases h : M.cloc j a ∈ Ξ
    · simp only [h, ite_true]
      exact hgc a
    · simp only [h, ite_false]
      exact continuousOn_const
  have hYmem : ∀ s ∈ Set.Ico (0 : ℝ) 1, Y s ∈ cqloc D.L H C S := by
    intro s hs
    refine add_mem (add_mem (Subalgebra.list_sum_mem _ ?_) ?_) (sum_mem fun a _ => ?_)
    · rintro _ hm
      obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hm
      exact cellMat_mem_cqloc (hmemC.2 ⟨y, hy, rfl⟩) fun b b' =>
        (hloc y (M.mem_layer.1 (List.mem_of_mem_filter hy)).1 s b b').mono (hsubS y hy)
    · rw [← hgB hs]
      exact cqloc_mono subset_rfl (Finset.empty_subset S) (qloc_le_cqloc C ∅ (M.HB_mem _))
    · split_ifs with ha
      · rw [← hg a hs]
        cases hc : M.cloc j a with
        | none =>
          simp only [M.cloc_none j hj a hc s hs]
          exact zero_mem _
        | some l =>
          obtain ⟨x, hx, rfl, ht, hmem⟩ := M.cloc_some j hj a l hc
          have hxb : x ∈ bad := List.mem_filter.2 ⟨M.mem_layer.2 ⟨hx, ht⟩, by simpa [hc] using ha⟩
          exact cqloc_mono subset_rfl (hsubS x hxb) (qloc_le_cqloc C _ (hmem s hs))
      · exact zero_mem _
  have hXY : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (X s) (Y s') := by
    intro s _ s' hs'
    refine Commute.list_sum_left _ _ fun _ hm => ?_
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
    exact commute_cellMat_of_mem_cqloc (hnotC x hx) (hdisjS x hx)
      (hloc x (M.mem_layer.1 (List.mem_of_mem_filter hx)).1 s) (hYmem s' hs')
  have hgen : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ∑ i, blockTerms M.HS M.HB M.hSB M.cloc Ξ j i s = X s + Y s := by
    intro s hs
    have hsplit := List.sum_map_eq_filter_add_filter (M.layer j)
      (fun x => decide (some x.1 ∉ Ξ))
      (fun x => (cellMat x.1 (M.k x.1 s) : CoherentTower.Op (Cfg D.L D.Q) H))
    have hbad' : ((M.layer j).filter fun x => !decide (some x.1 ∉ Ξ)) = bad := by
      rw [hbad]
      exact List.filter_congr fun x _ => by simp
    rw [hbad'] at hsplit
    simp only [blockTerms, sum_fullTerms]
    rw [M.HS_add j hs, show M.HB (j + s) = gB s from hgB hs]
    have hsum : (∑ a, if M.cloc j a ∈ Ξ then M.hSB a (j + s) else 0) =
        ∑ a, if M.cloc j a ∈ Ξ then g a s else 0 :=
      sum_congr rfl fun a _ => by rw [show M.hSB a (j + s) = g a s from hg a hs]
    rw [hsum]
    rw [hsplit]
    simp only [X, Y]
    abel
  have hX : timeOrderedExp X 1 = (good.map fun x => timeOrderedExp (kt x) 1).prod := by
    have hpw : (good.map kt).Pairwise fun X Y =>
        ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (X s) (Y s') := by
      rw [List.pairwise_map]
      refine ((M.pairwise_layer j).sublist List.filter_sublist).imp_of_mem
        fun {x y} hx hy hxy s _ s' _ => ?_
      exact commute_cellMat_of_mem_cqloc (C := {y.1}) (Finset.notMem_singleton.2 hxy.1) hxy.2
        (hloc _ (M.mem_layer.1 (List.mem_of_mem_filter hx)).1 s)
        (cellMat_mem_cqloc (Finset.mem_singleton_self _)
          (hloc _ (M.mem_layer.1 (List.mem_of_mem_filter hy)).1 s'))
    have h := timeOrderedExp_list_sum_of_commute zero_le_one (good.map kt)
      (fun _ hm => by obtain ⟨x, _, rfl⟩ := List.mem_map.1 hm; exact hkt x) hpw
    simp only [List.map_map, Function.comp_def] at h
    exact h
  refine ⟨timeOrderedExp Y 1, timeOrderedExp_mem (isClosed_cqloc C S) zero_le_one hYc hYmem, ?_⟩
  rw [stepEvol, timeOrderedExp_congr_Ico (G := fun s => X s + Y s) hgen,
    timeOrderedExp_add_of_commute zero_le_one hXc hYc hXY, hX]

/-- **Ideal locations on clear cells**: on a vector whose cells of a list of locations with
distinct labels are clear, the product of the evolutions of their terms is the product of their
ideal location operators. -/
theorem prod_map_timeOrderedExp_apply (l : List (D.L × CSSTower.Op D.Q))
    (hl : ∀ x ∈ l, x ∈ D.prog) (hnd : (l.map Prod.fst).Nodup) (φ : StateSp (Cfg D.L D.Q) H)
    (hφ : ∀ x ∈ l, ∀ p : Cfg D.L D.Q, p.1 x.1 = true → φ p = 0) :
    (l.map fun x => timeOrderedExp (fun s => (cellMat x.1 (M.k x.1 s) :
        CoherentTower.Op (Cfg D.L D.Q) H)) 1).prod φ =
      (l.map fun x => slotOp x.1 (idealK D x) fun _ => ContinuousLinearMap.id ℂ H).prod φ := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    rw [List.map_cons, List.map_cons, List.nodup_cons] at *
    rw [List.prod_cons, List.prod_cons, mul_apply_eq_comp,
      mul_apply_eq_comp, ih (fun y hy => hl y (List.mem_cons_of_mem _ hy)) hnd.2
        fun y hy => hφ y (List.mem_cons_of_mem _ hy)]
    refine M.k_ideal x (hl x List.mem_cons_self) _ fun p hp => ?_
    refine list_prod_apply_eq_zero_of_clear _ (fun O hO Ψ hΨ p' hp' => ?_)
      (hφ x List.mem_cons_self) p hp
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hO
    exact slotOp_apply_eq_zero_of_clear (fun h => hnd.1 (by rw [h]; exact List.mem_map_of_mem hy))
      _ _ hΨ p' hp'

/-- **A time step on states with clear cells** (the form of the faulty locations in the proof of
Theorem 15.5). On the states whose cells of the step `j` are clear, the evolution of the step
with the coupling switched off outside `Ξ` is a finite sum of products of location operators of
the locations of the step, followed by bath operators: the ideal operator at every location
outside `Ξ` and local matrices at the locations of `Ξ`. -/
theorem stepEvol_apply_clear (Ξ : Finset (Option D.L)) {j : ℕ} (hj : j < M.steps) :
    ∃ (ι : Type) (_ : Fintype ι) (E : ι → H →L[ℂ] H)
      (N : ι → D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      (∀ i, ∀ x ∈ M.layer j, some x.1 ∉ Ξ → N i x.1 = idealK D x) ∧
      (∀ i, ∀ x ∈ M.layer j, ∀ b, IsLocalMat (opSupp x.2) (N i x.1 b)) ∧
      ∀ Ψ : StateSp (Cfg D.L D.Q) H,
        (∀ p : Cfg D.L D.Q, (∃ x ∈ M.layer j, p.1 x.1 = true) → Ψ p = 0) →
        M.stepEvol Ξ j Ψ = ∑ i, qbOp D.L 1 (E i)
          (((M.layer j).map fun x => slotOp x.1 (N i x.1) fun _ =>
            ContinuousLinearMap.id ℂ H).reverse.prod Ψ) := by
  obtain ⟨Y, hY, hstep⟩ := M.exists_stepEvol_eq Ξ hj
  set good := (M.layer j).filter fun x => some x.1 ∉ Ξ with hgood
  set bad := (M.layer j).filter fun x => some x.1 ∈ Ξ with hbad
  have hgl : ∀ x ∈ good, x ∈ M.layer j := fun x hx => List.mem_of_mem_filter hx
  have hbl : ∀ x ∈ bad, x ∈ M.layer j := fun x hx => List.mem_of_mem_filter hx
  have hgΞ : ∀ x ∈ good, some x.1 ∉ Ξ := fun x hx => by
    simpa using (List.mem_filter.1 hx).2
  have hbΞ : ∀ x ∈ bad, some x.1 ∈ Ξ := fun x hx => by
    simpa using (List.mem_filter.1 hx).2
  have hlabel : ∀ x ∈ good, ∀ y ∈ bad, x.1 ≠ y.1 := fun x hx y hy h =>
    hgΞ x hx (h ▸ hbΞ y hy)
  have hcases : ∀ x ∈ M.layer j, x ∈ good ∨ x ∈ bad := fun x hx => by
    by_cases h : some x.1 ∈ Ξ
    · exact Or.inr (List.mem_filter.2 ⟨hx, by simpa using h⟩)
    · exact Or.inl (List.mem_filter.2 ⟨hx, by simpa using h⟩)
  have hndf : ((M.faulty Ξ j).map Prod.fst).Nodup := by
    rw [faulty, List.map_map]
    exact (M.nodup_layer j).sublist (List.filter_sublist.map _)
  have hdf : (M.faulty Ξ j).Pairwise fun x y => Disjoint x.2 y.2 := by
    rw [faulty, List.pairwise_map]
    exact ((M.pairwise_layer j).sublist List.filter_sublist).imp fun h => h.2
  obtain ⟨ι, hι, E, N', hN'loc, hYeq⟩ := exists_sum_slotOp_of_mem_cqloc _ hndf hdf hY
  classical
  let N : ι → D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ := fun i l =>
    if h : ∃ x ∈ good, x.1 = l then idealK D h.choose else N' i l
  have hNgood : ∀ i, ∀ x ∈ good, N i x.1 = idealK D x := by
    intro i x hx
    have h : ∃ y ∈ good, y.1 = x.1 := ⟨x, hx, rfl⟩
    simp only [N, h, ↓reduceDIte]
    rw [List.inj_on_of_nodup_map (M.nodup_layer j) (hgl _ h.choose_spec.1) (hgl x hx)
      h.choose_spec.2]
  have hNbad : ∀ i, ∀ x ∈ bad, N i x.1 = N' i x.1 := by
    intro i x hx
    have h : ¬ ∃ y ∈ good, y.1 = x.1 := fun ⟨y, hy, hyx⟩ => hlabel y hy x hx hyx
    simp only [N, h, ↓reduceDIte]
  have hNloc : ∀ i, ∀ x ∈ M.layer j, ∀ b, IsLocalMat (opSupp x.2) (N i x.1 b) := by
    intro i x hx b
    rcases hcases x hx with hg | hb
    · rw [hNgood i x hg]
      exact isLocalMat_skraus _ _ _ _ x.2 b
    · rw [hNbad i x hb]
      exact hN'loc i (x.1, opSupp x.2) (List.mem_map_of_mem hb) b
  refine ⟨ι, hι, E, N, fun i x hx hxΞ => hNgood i x (List.mem_filter.2 ⟨hx, by simpa using hxΞ⟩),
    hNloc, fun Ψ hΨ => ?_⟩
  let Sl : ι → D.L × CSSTower.Op D.Q → CoherentTower.Op (Cfg D.L D.Q) H := fun i x =>
    slotOp x.1 (N i x.1) fun _ => ContinuousLinearMap.id ℂ H
  have hfΨ : ∀ p : Cfg D.L D.Q, (∃ x ∈ M.faulty Ξ j, p.1 x.1 = true) → Ψ p = 0 := by
    rintro p ⟨x, hx, hp⟩
    rw [faulty, List.mem_map] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    exact hΨ p ⟨y, hbl y hy, hp⟩
  have hfaulty : ∀ i, ((M.faulty Ξ j).map fun x => slotOp x.1 (N' i x.1) fun _ =>
      ContinuousLinearMap.id ℂ H) = bad.map (Sl i) := by
    intro i
    rw [faulty, List.map_map]
    exact List.map_congr_left fun x hx => by simp only [Function.comp_apply, Sl, hNbad i x hx]
  have hcommL : ∀ i, (M.layer j).Pairwise fun x y => Commute (Sl i x) (Sl i y) := fun i =>
    (M.pairwise_layer j).imp_of_mem fun hx hy h =>
      commute_slotOp h.1 h.2 (hNloc i _ hx) (hNloc i _ hy)
  have hperm : (good ++ bad).Perm (M.layer j) := by
    have hbad' : ((M.layer j).filter fun x => !decide (some x.1 ∉ Ξ)) = bad := by
      rw [hbad]
      exact List.filter_congr fun x _ => by simp
    rw [← hbad']
    exact List.filter_append_perm _ _
  have hop : ∀ i, (good.map (Sl i)).prod * qbOp D.L 1 (E i) * (bad.map (Sl i)).prod =
      qbOp D.L 1 (E i) * ((M.layer j).map (Sl i)).reverse.prod := by
    intro i
    rw [(Commute.list_prod_left _ _ fun O hO => by
      obtain ⟨x, _, rfl⟩ := List.mem_map.1 hO
      exact commute_slotOp_qbOp _ _ _).eq, mul_assoc, ← List.prod_append, ← List.map_append]
    congr 1
    refine ((hperm.map (Sl i)).trans (List.reverse_perm _).symm).symm.prod_eq' ?_ |>.symm
    rw [List.pairwise_reverse, List.pairwise_map]
    exact (hcommL i).imp fun h => h.symm
  rw [hstep, mul_apply_eq_comp, hYeq Ψ hfΨ, map_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [hfaulty i, M.prod_map_timeOrderedExp_apply good (fun x hx => (M.mem_layer.1 (hgl x hx)).1)
    ((M.nodup_layer j).sublist (List.filter_sublist.map _))]
  · rw [List.map_congr_left fun x hx => (show slotOp x.1 (idealK D x) (fun _ =>
      ContinuousLinearMap.id ℂ H) = Sl i x by simp only [Sl, hNgood i x hx])]
    exact congrArg (fun O : CoherentTower.Op (Cfg D.L D.Q) H => O Ψ) (hop i)
  · intro x hx p hp
    refine qbOp_apply_eq_zero_of_clear _ _ (fun p' hp' => ?_) p hp
    refine list_prod_apply_eq_zero_of_clear _ (fun O hO Φ hΦ p'' hp'' => ?_)
      (fun q hq => hΨ q ⟨x, hgl x hx, hq⟩) p' hp'
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hO
    exact slotOp_apply_eq_zero_of_clear (hlabel x hx y hy) _ _ hΦ p'' hp''

end HamModel

end QHam
