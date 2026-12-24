/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Instance
import FTQCLean.FT.Hamiltonian.Threshold
import FTQCLean.FT.Noise.HamiltonianLevel
import FTQCLean.FT.Tower.CoherentFeedForward

/-!
# The Hamiltonian model on a circuit with classical feed-forward

A circuit with magic states applies Clifford corrections that depend on earlier measurement
outcomes. In the Hamiltonian model of Definition 15.2 the system Hamiltonian then depends on the
record: the term of a location is chosen by the decision of a noiseless controller, which reads
the cells of the record written in earlier time steps. This file states the model for a level
`lv : MTower.ILevel A` of a tower with feed-forward, on the state space of register, qubits and
bath, with a schedule given as data as in `QHam.HamModel`: it is the model `HamNoise.HamModel` on
the data `HamNoise.levelData` of the level.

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
* `QHam.exists_ffHamModel_of_hamModel`: a model of the circuit of a good level gives a model with
  feed-forward.
* `QHam.exists_ffHamModel`: models exist, with one location per time step.

**Scope restriction (controller and schedule):** the controller is noiseless and instantaneous,
as the classical computer of Definition 15.2; a location is scheduled after every location of
smaller rank (`time_rank`), so that the outcomes read by its control are written in earlier time
steps. The other restrictions are those of `QHam.HamModel`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308) and Theorem 15.5 (p. 309); Section 13.2 for gates by
magic-state injection with corrections that depend on measurement outcomes.
-/

open Matrix Finset MeasureTheory

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit MTower QFF

variable {Out : Type} {A : FCircuit Out} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H]

/-- **A Hamiltonian model with feed-forward of a level of a tower** (Definition 15.2 for circuits
with classically controlled gates), with bath `H` and `r + 1` coupling terms: a model
`HamNoise.HamModel` on the data of the level whose terms are continuous during each time step. The
term of the system Hamiltonian of a location depends on the logical outcomes of smaller rank,
decoded from the register. -/
abbrev FFHamModel (lv : ILevel A) (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) : Type _ :=
  {M : HamNoise.HamModel (HamNoise.levelData lv) H r // M.IsStepwise}

namespace FFHamModel

variable {lv : ILevel A} {r : ℕ} (M : FFHamModel lv H r)

/-- The number of time steps. -/
abbrev steps : ℕ := M.val.steps

/-- There is at least one time step. -/
theorem one_le_steps : 1 ≤ M.steps := M.val.one_le_steps

/-- The time step of every location. -/
abbrev time : lv.B.L → ℕ := M.val.time

/-- Every location is performed during the computation. -/
theorem time_lt (l : lv.B.L) : M.time l < M.steps := M.val.time_lt l

/-- The schedule respects the order of the program. -/
theorem time_sorted : lv.B.prog.Pairwise fun x y => M.time x.1 ≤ M.time y.1 := M.val.pairwise_time

/-- The locations of one time step act on disjoint qubits. -/
theorem disjoint : lv.B.prog.Pairwise fun x y =>
    M.time x.1 = M.time y.1 → Disjoint (opSupp x.2) (opSupp y.2) :=
  M.val.pairwise_disjoint

/-- A location is performed after the locations of smaller rank, whose outcomes its control
may read. -/
theorem time_rank (l l' : lv.B.L) (h : A.rk (lv.own l) < A.rk (lv.own l')) :
    M.time l < M.time l' :=
  (M.val.causal l').2 l h

/-- The term of the system Hamiltonian of every location on every logical record, a matrix on
the cell of the location and the qubits, as a function of the time since the beginning of its
step. -/
abbrev k (κ : A.C.L → Bool) (l : lv.B.L) :
    ℝ → Matrix (Bool × (lv.B.Q → F2)) (Bool × (lv.B.Q → F2)) ℂ :=
  M.val.k l fun i => κ i.val

/-- The terms of the system Hamiltonian are Hermitian. -/
theorem k_isHermitian (κ : A.C.L → Bool) (l : lv.B.L) (s : ℝ) : (M.k κ l s).IsHermitian :=
  M.val.k_isHermitian l _ s

/-- They are continuous during the step. -/
theorem k_continuousOn (κ : A.C.L → Bool) (l : lv.B.L) : ContinuousOn (M.k κ l) (Set.Icc 0 1) :=
  M.property.k_continuousOn l _

/-- The entries of the terms of the system Hamiltonian are integrable during the step. -/
theorem k_integrable (κ : A.C.L → Bool) (l : lv.B.L) (a b : Bool × (lv.B.Q → F2)) :
    IntegrableOn (fun s => M.k κ l s a b) (Set.Icc 0 1) :=
  M.property.isRegular.k_integrable l _ a b

/-- **The control is causal**: the term of a location depends only on the outcomes of smaller
rank than its owner. -/
theorem k_causal (κ κ' : A.C.L → Bool) (l : lv.B.L)
    (h : ∀ i, A.rk i < A.rk (lv.own l) → κ i = κ' i) : M.k κ l = M.k κ' l :=
  congrArg (M.val.k l) (funext fun i => h i.val i.property)

/-- **The model of one logical record**: the Hamiltonian model of the circuit of the record `κ`,
with the same schedule, bath and coupling (`HamNoise.HamModel.slice`). -/
def slice (κ : A.C.L → Bool) : HamModel (lv.slice κ) H r :=
  ⟨M.val.slice κ, M.property.slice κ⟩

/-- **The system Hamiltonian performs the ideal circuit of every logical record**: on the
states whose cell of the location is clear, the evolution of its term over the step is the
ideal location of the circuit of the record, written coherently into the cell. -/
theorem k_ideal (κ : A.C.L → Bool) (x : lv.B.L × CSSTower.Op lv.B.Q) (hx : x ∈ lv.B.prog)
    (Ψ : StateSp (Cfg lv.B.L lv.B.Q) H) (hΨ : ∀ p : Cfg lv.B.L lv.B.Q, p.1 x.1 = true → Ψ p = 0) :
    timeOrderedExp (fun s => (cellMat x.1 (M.k κ x.1 s) :
      CoherentTower.Op (Cfg lv.B.L lv.B.Q) H)) 1 Ψ =
        slotOp x.1 (idealK (lv.slice κ) x) (fun _ => ContinuousLinearMap.id ℂ H) Ψ :=
  (M.slice κ).k_ideal x hx Ψ hΨ

/-- The Hamiltonian of the bath, as an operator on register, qubits and bath. -/
noncomputable abbrev HB : ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.cfgHB

/-- The Hamiltonian of the bath is self-adjoint. -/
theorem HB_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HB s) := M.val.isSelfAdjoint_cfgHB s

/-- The Hamiltonian of the bath acts on the bath only. -/
theorem HB_mem (s : ℝ) : M.HB s ∈ qloc lv.B.L H (∅ : Finset lv.B.Q) := M.val.cfgHB_mem s

/-- The Hamiltonian of the bath is continuous during each time step. -/
theorem HB_stepwise : IsStepwiseContinuous M.HB M.steps := M.property.cfgHB_stepwise

/-- The terms of the coupling of system and bath. -/
abbrev hSB : Fin (r + 1) → ℝ → CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.hSB

/-- The coupling terms are self-adjoint. -/
theorem hSB_isSelfAdjoint (a : Fin (r + 1)) (s : ℝ) : IsSelfAdjoint (M.hSB a s) :=
  M.val.hSB_isSelfAdjoint a s

/-- The coupling terms are continuous during each time step. -/
theorem hSB_stepwise (a : Fin (r + 1)) : IsStepwiseContinuous (M.hSB a) M.steps :=
  M.property.hSB_stepwise a

/-- The location to which a coupling term belongs during a time step, if any. -/
abbrev cloc : ℕ → Fin (r + 1) → Option lv.B.L := M.val.cloc

/-- **The coupling is local**: during a time step a coupling term with a location acts on the
qubits of this location, performed in this step, and the bath. -/
theorem cloc_some (j : ℕ) (hj : j < M.steps) (a : Fin (r + 1)) (l : lv.B.L)
    (h : M.cloc j a = some l) : ∃ x ∈ lv.B.prog, x.1 = l ∧ M.time l = j ∧
      ∀ s ∈ Set.Ico (0 : ℝ) 1, M.hSB a (j + s) ∈ qloc lv.B.L H (opSupp x.2) :=
  M.val.exists_mem_qloc hj h

/-- A coupling term without a location vanishes during the time step. -/
theorem cloc_none (j : ℕ) (hj : j < M.steps) (a : Fin (r + 1)) (h : M.cloc j a = none) (s : ℝ)
    (hs : s ∈ Set.Ico (0 : ℝ) 1) : M.hSB a (j + s) = 0 :=
  M.val.cloc_none j hj a h s hs

/-- **The system Hamiltonian with feed-forward** (`HamNoise.HamModel.HS`). -/
noncomputable def HS (s : ℝ) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.HS s

/-- The system Hamiltonian with feed-forward at a time of the step `j` is the sum over the
locations of the step of their terms, each chosen by the decision of the controller read from
the register (`QFF.sel`). -/
theorem HS_eq (hg : IGood A lv) (s : ℝ) : M.HS s =
    ∑ l with M.time l = ⌊s⌋₊, selOp (sel lv l) fun κ => cellMat l (M.k κ l (Int.fract s)) :=
  (M.val.HS_eq_sum_selOp s).trans (sum_congr rfl fun l _ => by rw [HamNoise.selClear_eq hg l])

/-- **The evolution of computer and bath** (`HamNoise.HamModel.evolution`). -/
noncomputable def evolution : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H := M.val.evolution

/-- **The evolution of a Hamiltonian model with feed-forward is the Dyson series** of
`H_S + H_B + H_SB` over the `steps` time steps. -/
theorem evolution_eq_dysonExp :
    M.evolution = dysonExp (fun s => M.HS s + M.HB s + ∑ a, M.hSB a s) M.steps :=
  rfl

/-- **The evolution is the time-ordered product** over the time steps of the time-ordered
exponentials of `H_S + H_B + H_SB`. -/
theorem evolution_eq_tprod : M.evolution = tprod (fun j => timeOrderedExp
    (fun s => M.HS (j + s) + M.HB (j + s) + ∑ a, M.hSB a (j + s)) 1) M.steps :=
  M.property.evolution_eq

/-- **The fault-path operators of the model** (eq. (15.34)): the coupling at the locations of
`Ω`, with the ideal evolution subtracted at each of them. -/
noncomputable def W (Ω : Finset lv.B.L) : CoherentTower.Op (Cfg lv.B.L lv.B.Q) H :=
  limitW M.HS M.HB M.hSB M.cloc M.steps (Ω.map Function.Embedding.some)

/-- The system Hamiltonian with feed-forward is self-adjoint. -/
theorem HS_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HS s) := M.val.HS_isSelfAdjoint s

/-- The system Hamiltonian with feed-forward is continuous during each time step. -/
theorem HS_stepwise : IsStepwiseContinuous M.HS M.steps := M.property.HS_stepwise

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
  rw [evolution_eq_tprod, ← sum_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps M.HS_stepwise
    M.HB_stepwise M.hSB_stepwise, h]
  rfl

/-- **The fault-path operators are locally bounded** (the hypothesis of Lemma 15.6): the sum of
the fault paths through the locations of `S` has norm at most the product over `S` of `η` times
the number of coupling terms of the location. -/
theorem isLocallyBounded_W {η : ℝ}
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
    M.HS_isSelfAdjoint M.HB_isSelfAdjoint M.hSB_isSelfAdjoint M.HS_stepwise M.HB_stepwise
    M.hSB_stepwise hη (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ => M.limitW_eq_zero_of_none_mem, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The evolution with feed-forward is unitary.** -/
theorem evolution_mem_unitary :
    M.evolution ∈ unitary (CoherentTower.Op (Cfg lv.B.L lv.B.Q) H) :=
  M.property.isRegular.evolution_mem_unitary

end FFHamModel

/-- **A Hamiltonian model of the circuit of a good level gives a model with feed-forward** with
the same schedule, bath and coupling, when the rank of the owner of a location is a monotone
function of its time step: the term of a location on a logical record is an ideal generator of
the location in the circuit of the record cut to the decisions before the location. -/
theorem exists_ffHamModel_of_hamModel {lv : ILevel A} (hg : IGood A lv) {r : ℕ}
    (M₀ : HamModel lv.B H r)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → M₀.time l < M₀.time l') :
    ∃ M : FFHamModel lv H r, M.steps = M₀.steps ∧ M.time = M₀.time ∧ M.HB = M₀.HB ∧
      M.hSB = M₀.hSB ∧ M.cloc = M₀.cloc := by
  choose k hkH hkloc hkid using fun κ : A.C.L → Bool => exists_ideal_terms (lv.slice κ)
  exact ⟨⟨{
    steps := M₀.val.steps
    one_le_steps := M₀.val.one_le_steps
    time := M₀.val.time
    time_lt := M₀.val.time_lt
    time_sorted := M₀.val.time_sorted
    disjoint := M₀.val.disjoint
    causal := fun l => ⟨fun κ κ' h => hg.flags κ κ' l h, fun l' h => hrk l' l h⟩
    k := fun l p _ => k (HamNoise.pastExt l p) l
    k_isHermitian := fun l _ _ => hkH _ l
    k_isTerm := fun l _ _ => hkloc _ l
    k_ideal := fun l _ => hkid _ l
    HB := M₀.val.HB
    HB_isSelfAdjoint := M₀.val.HB_isSelfAdjoint
    hSB := M₀.val.hSB
    hSB_isSelfAdjoint := M₀.val.hSB_isSelfAdjoint
    cloc := M₀.val.cloc
    cloc_some := M₀.val.cloc_some
    cloc_none := M₀.val.cloc_none },
  { k_continuousOn := fun _ _ => continuousOn_const
    HB_stepwise := M₀.property.HB_stepwise
    hSB_stepwise := M₀.property.hSB_stepwise }⟩, rfl, rfl, rfl, rfl, rfl⟩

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
  obtain ⟨M₀, h1, h2, h3, h4, h5, -⟩ :=
    exists_hamModel_seqTime lv.B hD HB hB hBm hBc g hgs hgm hgc hη hgη
  obtain ⟨M, e1, -, e3, e4, e5⟩ := exists_ffHamModel_of_hamModel hg M₀ fun l l' hlt => by
    rw [h2]
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 (lv.B.complete l)
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (lv.B.complete l')
    by_contra hle
    rcases (not_lt.1 hle).lt_or_eq with h | h
    · have h' := List.pairwise_iff_getElem.1 hg.sorted _ _ (seqTime_lt lv.B _)
        (seqTime_lt lv.B _) h
      rw [getElem_seqTime lv.B hx, getElem_seqTime lv.B hy] at h'
      omega
    · have hxy := getElem_seqTime lv.B hy
      simp only [h, getElem_seqTime lv.B hx] at hxy
      rw [hxy] at hlt
      exact lt_irrefl _ hlt
  exact ⟨M, e1.trans h1, e3.trans h3, by rw [e1, e4]; exact h4, by rw [e1, e5]; exact h5⟩

end QHam
