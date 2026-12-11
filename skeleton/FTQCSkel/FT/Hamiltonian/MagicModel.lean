/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# The Hamiltonian model on a circuit with classical feed-forward

A circuit with magic states applies Clifford corrections that depend on earlier measurement
outcomes. In the Hamiltonian model of Definition 15.2 the system Hamiltonian then depends on the
record: the term of a location is chosen by the decision of a noiseless controller, which reads
the cells of the record written in earlier time steps. This file states the model for a level
`lv : MTower.ILevel A` of a tower with feed-forward, on the state space of register, qubits and
bath, with a schedule given as data as in `QHam.HamModel`.

## Main definitions

* `QHam.FFHamModel lv H r`: a Hamiltonian model with feed-forward of the level `lv`, with bath
  `H` and `r + 1` coupling terms.
* `QHam.FFHamModel.slice`: the Hamiltonian model (`QHam.HamModel`) of the circuit of one logical
  record.
* `QHam.FFHamModel.HS`, `QHam.FFHamModel.evolution`, `QHam.FFHamModel.W`: the controlled system
  Hamiltonian, the evolution and the fault-path operators.

## Main statements

* `QHam.FFHamModel.sum_W`: the fault-path expansion (eq. (15.33)).
* `QHam.FFHamModel.isLocallyBounded_W`: the hypothesis of Lemma 15.6.
* `QHam.FFHamModel.evolution_mem_unitary`: the evolution is unitary.
* `QHam.exists_ffHamModel`: models exist, with one location per time step.

**Scope restriction (controller and schedule):** the controller is noiseless and instantaneous,
as the classical computer of Definition 15.2; a location is scheduled after every location of
smaller rank (`time_rank`), so that the outcomes read by its control are written in earlier time
steps. The other restrictions are those of `QHam.HamModel`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and Theorem 15.5 (p. 309); Section 13.2 for gates by
magic-state injection with corrections that depend on measurement outcomes.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model with feed-forward of a level of a tower** (Definition 15.2 for circuits
with classically controlled gates), with bath `H` and `r + 1` coupling terms. The term of the
system Hamiltonian of a location depends on the logical record; the model applies the term of
the record decoded from the register (`QHam.FFHamModel.HS`). -/
structure FFHamModel (lv : ILevel A) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : lv.B.L → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ l, time l < steps
  /-- The schedule respects the order of the program. -/
  time_sorted : lv.B.prog.Pairwise fun x y => time x.1 ≤ time y.1
  /-- The locations of one time step act on disjoint qubits. -/
  disjoint : lv.B.prog.Pairwise fun x y =>
    time x.1 = time y.1 → Disjoint (opSupp x.2) (opSupp y.2)
  /-- A location is performed after the locations of smaller rank, whose outcomes its control
  may read. -/
  time_rank : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → time l < time l'
  /-- The term of the system Hamiltonian of every location on every logical record, a matrix on
  the cell of the location and the qubits, as a function of the time since the beginning of its
  step. -/
  k : (A.C.L → Bool) → lv.B.L → ℝ → Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ κ l s, (k κ l s).IsHermitian
  /-- They are continuous during the step. -/
  k_continuousOn : ∀ κ l, ContinuousOn (k κ l) (Set.Icc 0 1)
  /-- The term of a location acts only on the qubits of the location (and its cell). -/
  k_local : ∀ κ, ∀ x ∈ lv.B.prog, ∀ s b b',
    IsLocalMat (opSupp x.2) (cellBlock (k κ x.1 s) b b')
  /-- **The system Hamiltonian performs the ideal circuit of every logical record**: on the
  states whose cell of the location is clear, the evolution of its term over the step is the
  ideal location of the circuit of the record, written coherently into the cell. -/
  k_ideal : ∀ κ, ∀ x ∈ lv.B.prog, ∀ Ψ : StateSp (Cfg lv.B.L lv.B.Q) H,
    (∀ p : Cfg lv.B.L lv.B.Q, p.1 x.1 = true → Ψ p = 0) →
      timeOrderedExp (fun s => (cellMat x.1 (k κ x.1 s) :
        CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) 1 Ψ =
          slotOp x.1 (idealK (lv.slice κ) x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ
  /-- **The control is causal**: the term of a location depends only on the outcomes of smaller
  rank than its owner. -/
  k_causal : ∀ κ κ' l, (∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) → k κ l = k κ' l
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It acts on the bath only. -/
  HB_mem : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)
  /-- It is continuous during each time step. -/
  HB_stepwise : IsStepwiseContinuous HB steps
  /-- The terms of the coupling of system and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are continuous during each time step. -/
  hSB_stepwise : ∀ a, IsStepwiseContinuous (hSB a) steps
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option lv.B.L
  /-- **The coupling is local**: during a time step a coupling term with a location acts on the
  qubits of this location, performed in this step, and the bath. -/
  cloc_some : ∀ j < steps, ∀ a l, cloc j a = some l →
    ∃ x ∈ lv.B.prog, x.1 = l ∧ time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ qloc lv.B.L H (opSupp x.2)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

section Sel

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] {K : Type*}

/-- **A register-controlled choice of Hermitian matrices on a cell is self-adjoint**, when the
label does not see the cell: the exchange of the value of the cell keeps the label. -/
theorem isSelfAdjoint_selOp_cellMat {g : (L → Bool) → K} {l : L} (hg : CellInv g l)
    {k : K → Matrix (Bool × (Q → F2)) (Bool × (Q → F2)) ℂ} (hk : ∀ κ, (k κ).IsHermitian) :
    IsSelfAdjoint (selOp g fun κ => cellMat (H := H) l (k κ)) := by
  have hk' : ∀ κ i j, star (k κ j i) = k κ i j := fun κ => (hk κ).apply
  rw [IsSelfAdjoint, ContinuousLinearMap.star_eq_adjoint, eq_comm,
    ContinuousLinearMap.eq_adjoint_iff]
  intro Ψ Φ
  simp only [PiLp.inner_apply, selOp_apply, cellMat_apply, sum_inner, inner_sum, inner_smul_left,
    inner_smul_right, starRingEnd_apply, hk']
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  refine Eq.trans ?_ (Equiv.sum_comp
    (Function.Involutive.toPerm (cellSwap l) (cellSwap_involutive l))
    (fun x : Cfg L Q × (Bool × (Q → F2)) => k (g x.1.1) (x.1.1 l, x.1.2) x.2 *
      inner ℂ (Ψ x.1) (Φ (Function.update x.1.1 l x.2.1, x.2.2))))
  refine Fintype.sum_congr _ _ fun x => ?_
  have hgx : g (Function.update x.1.1 l x.2.1) = g x.1.1 := hg _ _
  simp [cellSwap, hgx]

omit [CompleteSpace H] in
/-- **A register-controlled choice is a finite sum**: the operator of each label followed by the
projection onto the configurations of this label. -/
theorem selOp_eq_sum [Fintype K] [DecidableEq K] (g : (L → Bool) → K)
    (X : K → CoherentTower.Op (Cfg L Q) H) :
    selOp g X = ∑ κ, selOp g (fun κ' => if κ' = κ then 1 else 0) * X κ := by
  ext Ψ p
  simp only [selOp_apply, FunLike.coe_sum, Finset.sum_apply, WithLp.ofLp_sum, mul_apply_eq_comp]
  rw [sum_eq_single (g p.1) (fun κ _ hκ => by simp [Ne.symm hκ]) (by simp)]
  simp

end Sel

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- **The model of one logical record**: the Hamiltonian model of the circuit of the record `κ`,
with the same schedule, bath and coupling. -/
def slice (κ : A.C.L → Bool) : HamModel (lv.slice κ) H r where
  steps := M.steps
  one_le_steps := M.one_le_steps
  time := M.time
  time_lt := M.time_lt
  time_sorted := M.time_sorted
  disjoint := M.disjoint
  k := M.k κ
  k_isHermitian := M.k_isHermitian κ
  k_continuousOn := M.k_continuousOn κ
  k_local := M.k_local κ
  k_ideal := M.k_ideal κ
  HB := M.HB
  HB_isSelfAdjoint := M.HB_isSelfAdjoint
  HB_mem := M.HB_mem
  HB_stepwise := M.HB_stepwise
  hSB := M.hSB
  hSB_isSelfAdjoint := M.hSB_isSelfAdjoint
  hSB_stepwise := M.hSB_stepwise
  cloc := M.cloc
  cloc_some := M.cloc_some
  cloc_none := M.cloc_none

/-- **The system Hamiltonian with feed-forward**: at a time of the step `j`, the sum over the
locations of the step of their terms, each chosen by the decision of the controller read from
the register (`QFF.sel`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  ∑ l with M.time l = ⌊s⌋₊, selOp (sel lv l) fun κ => cellMat l (M.k κ l (Int.fract s))

/-- **The evolution of computer and bath**: the time-ordered product over the time steps of the
time-ordered exponentials of `H_S + H_B + H_SB`. -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  tprod (fun j => timeOrderedExp
    (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1) M.steps

/-- **The fault-path operators of the model** (eq. (15.34)): the coupling at the locations of
`Ω`, with the ideal evolution subtracted at each of them. -/
noncomputable def W (Ω : Finset lv.B.L) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  limitW M.HS M.HB M.hSB M.cloc M.steps (Ω.map Function.Embedding.some)

/-- The system Hamiltonian with feed-forward is self-adjoint: the decision at a location does
not read the cell of the location, so its controlled term is a direct sum, over the registers
of the other cells, of Hermitian terms. -/
theorem HS_isSelfAdjoint (hg : IGood A lv) (s : ℝ) : IsSelfAdjoint (M.HS s) :=
  isSelfAdjoint_sum _ fun l _ =>
    isSelfAdjoint_selOp_cellMat (cellInv_sel hg l) fun κ => M.k_isHermitian κ l _

/-- The system Hamiltonian with feed-forward is continuous during each time step. -/
theorem HS_stepwise : IsStepwiseContinuous M.HS M.steps := by
  classical
  intro j _
  refine ⟨fun s => ∑ l with M.time l = j, ∑ κ,
    selOp (sel lv l) (fun κ' => if κ' = κ then 1 else 0) * cellMat l (M.k κ l s),
    continuousOn_finsetSum _ fun l _ => continuousOn_finsetSum _ fun κ _ =>
      continuousOn_const.mul ((continuous_cellMat l).comp_continuousOn (M.k_continuousOn κ l)),
    fun s hs => ?_⟩
  have hfl : ⌊(j : ℝ) + s⌋₊ = j := by
    rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    constructor <;> linarith [hs.1, hs.2]
  have hfr : Int.fract ((j : ℝ) + s) = s := by
    rw [Int.fract_natCast_add, Int.fract_eq_self.mpr hs]
  simp only [HS, hfl, hfr]
  exact sum_congr rfl fun l _ => selOp_eq_sum _ _

/-- Adding the coupling terms without location to the switched-on terms does not change the
evolution: these terms vanish during every time step. -/
theorem switchedEvolution_insert_none (Ξ : Finset (Option lv.B.L)) :
    switchedEvolution M.HS M.HB M.hSB M.cloc M.steps (insert none Ξ) =
      switchedEvolution M.HS M.HB M.hSB M.cloc M.steps Ξ := by
  refine tprod_congr fun j hj => timeOrderedExp_congr_Ico fun s hs => ?_
  simp only [blockTerms, sum_fullTerms]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : M.cloc j a = none
  · rw [M.cloc_none j hj a ha s hs]
    simp
  · simp [mem_insert, ha]

/-- A fault path through the coupling terms without location vanishes. -/
theorem limitW_eq_zero_of_none_mem {Ω : Finset (Option lv.B.L)} (h : none ∈ Ω) :
    limitW M.HS M.HB M.hSB M.cloc M.steps Ω = 0 := by
  rw [limitW, ← insert_erase h, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have ht' := mem_powerset.mp ht
  have hn : none ∉ t := fun h' => notMem_erase none Ω (ht' h')
  rw [card_insert_of_notMem (notMem_erase _ _), card_insert_of_notMem hn,
    switchedEvolution_insert_none, Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card ht'),
    pow_succ]
  simp

/-- **The fault-path expansion of the evolution** (eq. (15.33)): the fault-path operators sum to
the evolution of the model. -/
theorem sum_W : ∑ Ω, M.W Ω = M.evolution := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · ext Ψ p
    exact Subsingleton.elim _ _
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (limitW M.HS M.HB M.hSB M.cloc M.steps) fun _ => M.limitW_eq_zero_of_none_mem
  simp only [filter_true] at h
  rw [evolution, ← sum_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps M.HS_stepwise
    M.HB_stepwise M.hSB_stepwise, h]
  rfl

/-- **The fault-path operators are locally bounded** (the hypothesis of Lemma 15.6): the sum of
the fault paths through the locations of `S` has norm at most the product over `S` of `η` times
the number of coupling terms of the location. -/
theorem isLocallyBounded_W (hg : IGood A lv) {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun l => locCount M.cloc M.steps (some l) * η := by
  intro S
  rcases subsingleton_or_nontrivial H with hH | hH
  · have hη0 : 0 ≤ η := (norm_nonneg _).trans
      (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
    have h0 : ∑ Φ with S ⊆ Φ, M.W Φ = 0 := by
      ext Ψ p
      exact Subsingleton.elim _ _
    rw [h0, norm_zero]
    exact prod_nonneg fun l _ => by positivity
  have h := isLocallyBounded_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps
    (M.HS_isSelfAdjoint hg) M.HB_isSelfAdjoint M.hSB_isSelfAdjoint M.HS_stepwise M.HB_stepwise
    M.hSB_stepwise hη (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ => M.limitW_eq_zero_of_none_mem, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The evolution with feed-forward is unitary.** -/
theorem evolution_mem_unitary (hg : IGood A lv) :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [Unitary.mem_iff]
    constructor <;> ext Ψ p <;> exact Subsingleton.elim _ _
  have key : ∀ j < M.steps, timeOrderedExp
      (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1 ∈
        unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) := by
    intro j hj
    obtain ⟨gS, hgS, hS⟩ := M.HS_stepwise j hj
    obtain ⟨gB, hgB, hB⟩ := M.HB_stepwise j hj
    choose g hg' hh using fun a => M.hSB_stepwise a j hj
    have heq : Set.EqOn (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s))
        (fun s => gS s + gB s + ∑ a, g a s) (Set.Ico 0 1) := fun s hs => by
      simp only [hS hs, hB hs, fun a => hh a hs]
    rw [timeOrderedExp_congr_Ico heq]
    refine timeOrderedExp_mem_unitary zero_le_one
      ((hgS.add hgB).add (continuousOn_finsetSum _ fun a _ => hg' a)) fun s hs => ?_
    have hs' := heq hs
    simp only at hs'
    rw [← hs']
    exact ((M.HS_isSelfAdjoint hg _).add (M.HB_isSelfAdjoint _)).add
      (isSelfAdjoint_sum _ fun a _ => M.hSB_isSelfAdjoint a _)
  have : ∀ N ≤ M.steps, tprod (fun j : ℕ => timeOrderedExp
      (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1) N ∈
        unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) := by
    intro N
    induction N with
    | zero => exact fun _ => one_mem _
    | succ N ih =>
      intro hN
      rw [tprod_succ]
      exact mul_mem (key N (by omega)) (ih (by omega))
  exact this M.steps le_rfl

end FFHamModel

-- SKEL unit=g15.magic_model size=M route=generators of exists_ideal_generator at trunc lv l κ
/-- **Hamiltonian models with feed-forward exist** (non-vacuity of `QHam.FFHamModel`). For every
good level with a nonempty program, every bounded self-adjoint continuous Hamiltonian of the bath
and every family of couplings of the qubits to the bath of norm at most `η`, there is a model
with one location per time step, this bath Hamiltonian and two coupling terms of norm at most
`η`, at most two of them at each location. -/
theorem exists_ffHamModel {lv : ILevel A} (hg : IGood A lv) (hD : lv.B.prog ≠ [])
    (HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q)) (hBc : Continuous HB)
    (g : lv.B.Q → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc lv.B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ M : FFHamModel lv H 1, M.steps = lv.B.prog.length ∧ M.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) ∧
      ∀ l, locCount M.cloc M.steps (some l) ≤ 2 := by
  sorry

end QHam
