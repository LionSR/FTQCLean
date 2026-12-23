/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.General157Ops
import FTQCLean.FT.Hamiltonian.Threshold

/-!
# The Hamiltonian model on a computer with any configurations

Definition 15.2 describes the noise by a Hamiltonian `H_S + H_B + H_SB`: the system Hamiltonian
performs the ideal circuit, `H_B` acts on the bath, and the terms of the coupling `H_SB` act each on
one location and the bath and have norm at most `η`. This file states the model for a computer with
a finite set `X` of configurations and `N` locations in time order, without reference to a gate set
or to a code: each location has an algebra of matrices on the configurations, the operators on its
systems and on the classical register it writes and reads, and the algebras of the locations of one
time step commute. The bath is any Hilbert space.

The fault-path expansion (eqs. (15.33), (15.34)) and the bound of Lemma 15.6 hold as for the towers.
The main result is the form of the fault paths (eq. (15.59)): a step with the coupling switched off
outside `Ξ` is the product of the ideal evolutions of its locations outside `Ξ` and an operator on
the locations of the step in `Ξ` and the bath, so the amplitudes can be followed one location at a
time.

## Main definitions

* `QHam.SpanHam X N H r`: a Hamiltonian model with `N` locations and `r + 1` coupling terms.
* `QHam.SpanHam.evolution`, `QHam.SpanHam.W`: the evolution and the fault-path operators.

## Main statements

* `QHam.SpanHam.sum_W`: the fault-path expansion.
* `QHam.SpanHam.isLocallyBounded_W`: **the bound of Lemma 15.6**, with the rate `m η`.
* `QHam.SpanHam.evolution_mem_unitary`: the evolution is unitary.
* `QHam.SpanHam.W_mem_tensSp`: **the form of the fault paths.**

**Scope restriction (schedule and idle systems):** as for `QHam.HamModel`, the terms are continuous
during each time step, and the coupling acts on a system only during the time steps in which a
location acts on it; a waiting system is coupled to the bath by a wait location.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.6, eqs. (15.33)-(15.42), (15.59)-(15.61).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

/-- **A Hamiltonian model** (Definition 15.2) of a computer with the configurations `X`, with `N`
locations in time order, the bath `H` and `r + 1` coupling terms. Time is measured in time steps;
the step `j` is `[j, j + 1)`. -/
structure SpanHam (X : Type) [Fintype X] [DecidableEq X] (N : ℕ) (H : Type*)
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (r : ℕ) where
  /-- The number of time steps. -/
  steps : ℕ
  /-- There is at least one time step. -/
  one_le_steps : 1 ≤ steps
  /-- The time step of every location. -/
  time : Fin N → ℕ
  /-- Every location is performed during the computation. -/
  time_lt : ∀ i, time i < steps
  /-- The schedule respects the order of the locations. -/
  time_mono : Monotone time
  /-- The operators of the computer at a location. -/
  alg : Fin N → Subalgebra ℂ (Matrix X X ℂ)
  /-- The operators at two locations of one time step commute. -/
  alg_comm : ∀ i j, i ≠ j → time i = time j → ∀ M ∈ alg i, ∀ M' ∈ alg j, Commute M M'
  /-- The term of the system Hamiltonian of every location, as a function of the time since the
  beginning of its step. -/
  k : Fin N → ℝ → Matrix X X ℂ
  /-- The term of a location is an operator at this location. -/
  k_mem : ∀ i s, k i s ∈ alg i
  /-- The terms of the system Hamiltonian are Hermitian. -/
  k_isHermitian : ∀ i s, (k i s).IsHermitian
  /-- They are continuous during the step. -/
  k_continuousOn : ∀ i, ContinuousOn (k i) (Set.Icc 0 1)
  /-- The Hamiltonian of the bath. -/
  HB : ℝ → H →L[ℂ] H
  /-- The Hamiltonian of the bath is self-adjoint. -/
  HB_isSelfAdjoint : ∀ s, IsSelfAdjoint (HB s)
  /-- It is continuous during each time step. -/
  HB_stepwise : IsStepwiseContinuous HB steps
  /-- The terms of the coupling of computer and bath. -/
  hSB : Fin (r + 1) → ℝ → CoherentTower.Op X H
  /-- The coupling terms are self-adjoint. -/
  hSB_isSelfAdjoint : ∀ a s, IsSelfAdjoint (hSB a s)
  /-- They are continuous during each time step. -/
  hSB_stepwise : ∀ a, IsStepwiseContinuous (hSB a) steps
  /-- The location to which a coupling term belongs during a time step, if any. -/
  cloc : ℕ → Fin (r + 1) → Option (Fin N)
  /-- **The coupling is local**: during a time step a coupling term with a location, performed in
  this step, is an operator at this location and on the bath. -/
  cloc_some : ∀ j < steps, ∀ a i, cloc j a = some i →
    time i = j ∧ ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) ∈ tensAlg H (alg i)
  /-- A coupling term without a location vanishes during the time step. -/
  cloc_none : ∀ j < steps, ∀ a, cloc j a = none → ∀ s ∈ Set.Ico (0 : ℝ) 1, hSB a (j + s) = 0

namespace SpanHam

variable {X : Type} [Fintype X] [DecidableEq X] {N : ℕ} {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ} (M : SpanHam X N H r)

/-- **The system Hamiltonian**: at a time of the step `j`, the sum of the terms of the locations
of the step. -/
noncomputable def HS (s : ℝ) : CoherentTower.Op X H :=
  ∑ i with M.time i = ⌊s⌋₊, matB (M.k i (Int.fract s)) 1

/-- The Hamiltonian of the bath, on computer and bath. -/
noncomputable def HBX (s : ℝ) : CoherentTower.Op X H :=
  matB 1 (M.HB s)

/-- **The evolution of computer and bath**: the time-ordered product over the time steps of the
time-ordered exponentials of `H_S + H_B + H_SB`. -/
noncomputable def evolution : CoherentTower.Op X H :=
  tprod (fun j => timeOrderedExp
    (fun s => M.HS (j + s) + M.HBX (j + s) + ∑ a, M.hSB a (j + s)) 1) M.steps

/-- **The fault-path operators of the model** (eq. (15.34)): the coupling at the locations of
`Φ`, with the ideal evolution subtracted at each of them. -/
noncomputable def W (Φ : Finset (Fin N)) : CoherentTower.Op X H :=
  limitW M.HS M.HBX M.hSB M.cloc M.steps (Φ.map Function.Embedding.some)

/-- The locations of a time step, in their order. -/
def layer (j : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun i => M.time i = j

theorem mem_layer {j : ℕ} {i : Fin N} : i ∈ M.layer j ↔ M.time i = j := by
  simp [layer]

theorem nodup_layer (j : ℕ) : (M.layer j).Nodup :=
  (List.nodup_finRange N).filter _

/-- The locations performed from the time step `j` on, in their order. -/
def rest (j : ℕ) : List (Fin N) :=
  (List.finRange N).filter fun i => j ≤ M.time i

theorem rest_zero : M.rest 0 = List.finRange N :=
  List.filter_eq_self.2 fun _ _ => by simp

theorem rest_steps : M.rest M.steps = [] :=
  List.filter_eq_nil_iff.2 fun i _ => by simpa using M.time_lt i

/-- The locations from the step `j` on are those of the step `j` followed by those after it. -/
theorem rest_eq_append (j : ℕ) : M.rest j = M.layer j ++ M.rest (j + 1) := by
  have key : ∀ l : List (Fin N), l.Pairwise (· ≤ ·) →
      l.filter (fun i => j ≤ M.time i) =
        l.filter (fun i => M.time i = j) ++ l.filter fun i => j + 1 ≤ M.time i := by
    intro l hl
    induction l with
    | nil => rfl
    | cons i l ih =>
      rw [List.pairwise_cons] at hl
      rw [List.filter_cons, List.filter_cons, List.filter_cons, ih hl.2]
      rcases lt_trichotomy (M.time i) j with h | h | h
      · simp [h.ne, h.not_ge, show ¬ j + 1 ≤ M.time i by omega]
      · simp [h]
      · have h0 : l.filter (fun i => decide (M.time i = j)) = [] :=
          List.filter_eq_nil_iff.2 fun i' hi' => by
            have := M.time_mono (hl.1 i' hi')
            simp only [decide_eq_true_eq]
            omega
        simp [h.le, h.ne', show j + 1 ≤ M.time i by omega, h0]
  exact key _ (List.pairwise_le_finRange N)

/-! ### Regularity of the terms -/

theorem HS_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HS s) :=
  isSelfAdjoint_sum _ fun i _ => isSelfAdjoint_matB (M.k_isHermitian i _) (IsSelfAdjoint.one _)

theorem HBX_isSelfAdjoint (s : ℝ) : IsSelfAdjoint (M.HBX s) :=
  isSelfAdjoint_matB Matrix.isHermitian_one (M.HB_isSelfAdjoint s)

theorem HBX_stepwise : IsStepwiseContinuous M.HBX M.steps := by
  intro j hj
  obtain ⟨g, hg, h⟩ := M.HB_stepwise j hj
  exact ⟨fun s => matB 1 (g s), (continuous_matB_right _).comp_continuousOn hg,
    fun s hs => congrArg (matB 1) (h hs)⟩

/-- The system Hamiltonian during the time step `j`. -/
theorem HS_add (j : ℕ) {s : ℝ} (hs : s ∈ Set.Ico (0 : ℝ) 1) :
    M.HS (j + s) = ((M.layer j).map fun i => (matB (M.k i s) 1 : CoherentTower.Op X H)).sum := by
  have hfl : ⌊(j : ℝ) + s⌋₊ = j := by
    rw [Nat.floor_eq_iff (by linarith [hs.1, (Nat.cast_nonneg j : (0 : ℝ) ≤ j)])]
    constructor <;> linarith [hs.1, hs.2]
  have hfr : Int.fract ((j : ℝ) + s) = s := by
    rw [Int.fract_natCast_add, Int.fract_eq_self.mpr hs]
  have hl : (M.layer j).toFinset = univ.filter fun i => M.time i = j := by
    ext i
    simp [mem_layer]
  rw [HS, hfl, hfr, ← hl, List.sum_toFinset _ (M.nodup_layer j)]

theorem continuousOn_matB_k (i : Fin N) :
    ContinuousOn (fun s => (matB (M.k i s) 1 : CoherentTower.Op X H)) (Set.Icc 0 1) :=
  (continuous_matB_left 1).comp_continuousOn (M.k_continuousOn i)

theorem HS_stepwise : IsStepwiseContinuous M.HS M.steps := fun j _ =>
  ⟨_, continuousOn_list_sum (M.layer j) fun i _ => M.continuousOn_matB_k i,
    fun _ hs => M.HS_add j hs⟩

/-! ### The fault-path expansion -/

/-- Adding the coupling terms without location to the switched-on terms does not change the
evolution: these terms vanish during every time step. -/
theorem switchedEvolution_insert_none (Ξ : Finset (Option (Fin N))) :
    switchedEvolution M.HS M.HBX M.hSB M.cloc M.steps (insert none Ξ) =
      switchedEvolution M.HS M.HBX M.hSB M.cloc M.steps Ξ := by
  refine tprod_congr fun j hj => timeOrderedExp_congr_Ico fun s hs => ?_
  simp only [blockTerms, sum_fullTerms]
  congr 1
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : M.cloc j a = none
  · rw [M.cloc_none j hj a ha s hs]
    simp
  · simp [mem_insert, ha]

/-- A fault path through the coupling terms without location vanishes. -/
theorem limitW_eq_zero_of_none_mem {Ω : Finset (Option (Fin N))} (h : none ∈ Ω) :
    limitW M.HS M.HBX M.hSB M.cloc M.steps Ω = 0 := by
  rw [limitW, ← insert_erase h, sum_powerset_insert (notMem_erase _ _), ← sum_add_distrib]
  refine sum_eq_zero fun t ht => ?_
  have ht' := mem_powerset.mp ht
  have hn : none ∉ t := fun h' => notMem_erase none Ω (ht' h')
  rw [card_insert_of_notMem (notMem_erase _ _), card_insert_of_notMem hn,
    switchedEvolution_insert_none, Nat.add_sub_add_right, Nat.sub_add_comm (card_le_card ht'),
    pow_succ]
  simp

/-- **The fault-path expansion of the evolution** (eq. (15.33)). -/
theorem sum_W [Nontrivial H] [Nonempty X] : ∑ Φ, M.W Φ = M.evolution := by
  have h := sum_filter_eq_sum_map_some (fun _ => True)
    (limitW M.HS M.HBX M.hSB M.cloc M.steps) fun _ => M.limitW_eq_zero_of_none_mem
  simp only [filter_true] at h
  rw [evolution, ← sum_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps M.HS_stepwise
    M.HBX_stepwise M.hSB_stepwise, h]
  rfl

/-- **The fault-path operators are locally bounded** (Lemma 15.6): with coupling terms of norm at
most `η`, the sum of the fault paths through the locations of `S` has norm at most the product over
`S` of `η` times the number of coupling terms of the location. -/
theorem isLocallyBounded_W [Nontrivial H] [Nonempty X] {η : ℝ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η) :
    IsLocallyBounded M.W fun i => locCount M.cloc M.steps (some i) * η := by
  intro S
  have h := isLocallyBounded_limitW_of_stepwise (cloc := M.cloc) M.one_le_steps
    M.HS_isSelfAdjoint M.HBX_isSelfAdjoint M.hSB_isSelfAdjoint M.HS_stepwise M.HBX_stepwise
    M.hSB_stepwise hη (S.map Function.Embedding.some)
  rw [sum_filter_eq_sum_map_some _ _ fun _ => M.limitW_eq_zero_of_none_mem, prod_map] at h
  simp only [map_subset_map, Function.Embedding.some_apply] at h
  exact h

/-- **The evolution is unitary.** -/
theorem evolution_mem_unitary [Nontrivial H] [Nonempty X] :
    M.evolution ∈ unitary (CoherentTower.Op X H) := by
  refine tprod_mem (M := unitary (CoherentTower.Op X H)) fun j hj => ?_
  obtain ⟨gS, hgS, hS⟩ := M.HS_stepwise j hj
  obtain ⟨gB, hgB, hB⟩ := M.HBX_stepwise j hj
  choose g hg hh using fun a => M.hSB_stepwise a j hj
  have heq : Set.EqOn (fun s => M.HS (j + s) + M.HBX (j + s) + ∑ a, M.hSB a (j + s))
      (fun s => gS s + gB s + ∑ a, g a s) (Set.Ico 0 1) := fun s hs => by
    simp only [hS hs, hB hs, fun a => hh a hs]
  rw [timeOrderedExp_congr_Ico heq]
  refine timeOrderedExp_mem_unitary zero_le_one
    ((hgS.add hgB).add (continuousOn_finsetSum _ fun a _ => hg a)) fun s hs => ?_
  have hs' := heq hs
  simp only at hs'
  rw [← hs']
  exact ((M.HS_isSelfAdjoint _).add (M.HBX_isSelfAdjoint _)).add
    (isSelfAdjoint_sum _ fun a _ => M.hSB_isSelfAdjoint a _)

/-- The evolution preserves the norm. -/
theorem norm_evolution (Ψ : StateSp X H) : ‖M.evolution Ψ‖ = ‖Ψ‖ := by
  rcases isEmpty_or_nonempty X with hX | hX
  · rw [show M.evolution Ψ = Ψ from PiLp.ext fun x => hX.elim x]
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [show M.evolution Ψ = Ψ from PiLp.ext fun _ => Subsingleton.elim _ _]
  · exact ContinuousLinearMap.norm_map_of_mem_unitary M.evolution_mem_unitary Ψ

/-! ### The form of the fault paths -/

section Form

variable (Ξ : Finset (Option (Fin N))) (ev : Fin N → Matrix X X ℂ)

/-- The algebra generated by the operators at the locations of a list that lie in `Ξ`. -/
def badAlg : List (Fin N) → Subalgebra ℂ (Matrix X X ℂ)
  | [] => ⊥
  | i :: l => (if some i ∈ Ξ then M.alg i else ⊥) ⊔ badAlg l

/-- The product of the ideal evolutions of the locations of a list outside `Ξ`. -/
def goodEv (l : List (Fin N)) : Matrix X X ℂ :=
  (l.map fun i => if some i ∈ Ξ then 1 else ev i).prod

theorem alg_le_badAlg {l : List (Fin N)} {i : Fin N} (hi : i ∈ l) (h : some i ∈ Ξ) :
    M.alg i ≤ M.badAlg Ξ l := by
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rcases List.mem_cons.1 hi with rfl | hi
    · rw [badAlg, ite_eq_left h]
      exact le_sup_left
    · exact (ih hi).trans le_sup_right

/-- The operators at a location commute with those at the other locations of its step. -/
theorem commute_badAlg {i : Fin N} {A : Matrix X X ℂ} (hA : A ∈ M.alg i) {l : List (Fin N)}
    (hl : ∀ k ∈ l, some k ∈ Ξ → i ≠ k ∧ M.time i = M.time k) {Y : Matrix X X ℂ}
    (hY : Y ∈ M.badAlg Ξ l) :
    Commute A Y := by
  have key : M.badAlg Ξ l ≤ Subalgebra.centralizer ℂ {A} := by
    clear hY
    induction l with
    | nil => exact bot_le
    | cons k l ih =>
      refine sup_le ?_ (ih fun k' hk' => hl k' (List.mem_cons_of_mem _ hk'))
      split_ifs with hk
      · intro B hB
        rw [Subalgebra.mem_centralizer_iff]
        rintro _ rfl
        obtain ⟨h1, h2⟩ := hl k List.mem_cons_self hk
        exact M.alg_comm i k h1 h2 _ hA B hB
      · exact bot_le
  exact (Subalgebra.mem_centralizer_iff ℂ).1 (key hY) A rfl

variable {Ξ ev}

/-- **The amplitudes of a run, one location at a time.** Let `S l` be the amplitudes before the
last locations `l`, let the ideal evolution of a location outside `Ξ`, and every operator at a
location of `Ξ`, map `S (i :: l)` into `S l`. Then the product of the ideal evolutions of the
locations of a list of one time step outside `Ξ` and an operator at the others maps the amplitudes
before the list to those after it. -/
theorem goodEv_mul_mulVec_mem (hev : ∀ i, ev i ∈ M.alg i) {S : List (Fin N) → Submodule ℂ (X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = List.finRange N → some i ∉ Ξ → ∀ ξ ∈ S (i :: l),
      ev i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = List.finRange N → some i ∈ Ξ → ∀ A ∈ M.alg i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {l₁ l₂ pre : List (Fin N)}
    (hl : pre ++ (l₁ ++ l₂) = List.finRange N)
    (ht : ∀ i ∈ l₁, ∀ k ∈ l₁, M.time i = M.time k) {Y : Matrix X X ℂ} (hY : Y ∈ M.badAlg Ξ l₁)
    {ξ : X → ℂ} (hξ : ξ ∈ S (l₁ ++ l₂)) : (goodEv Ξ ev l₁ * Y) *ᵥ ξ ∈ S l₂ := by
  induction l₁ generalizing pre Y ξ with
  | nil =>
    obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hY
    rw [goodEv, List.map_nil, List.prod_nil, one_mul, Algebra.algebraMap_eq_smul_one, smul_mulVec,
      one_mulVec]
    exact Submodule.smul_mem _ c hξ
  | cons i l ih =>
    have hnd := List.nodup_finRange N
    rw [← hl, List.nodup_append, List.cons_append, List.nodup_cons] at hnd
    have hil : ∀ k ∈ l, i ≠ k ∧ M.time i = M.time k := fun k hk =>
      ⟨fun h => hnd.2.1.1 (h ▸ List.mem_append_left _ hk),
        ht i List.mem_cons_self k (List.mem_cons_of_mem _ hk)⟩
    set A₀ : Subalgebra ℂ (Matrix X X ℂ) := if some i ∈ Ξ then M.alg i else ⊥ with hA₀
    set e₀ : Matrix X X ℂ := if some i ∈ Ξ then 1 else ev i with he₀
    have hA₀i : A₀ ≤ M.alg i := by
      rw [hA₀]
      split_ifs
      exacts [le_rfl, bot_le]
    have he₀i : e₀ ∈ M.alg i := by
      rw [he₀]
      split_ifs
      exacts [(M.alg i).one_mem, hev i]
    have hstep : ∀ A ∈ A₀, ∀ ξ ∈ S (i :: (l ++ l₂)), (e₀ * A) *ᵥ ξ ∈ S (l ++ l₂) := by
      intro A hA ξ hξ
      by_cases h : some i ∈ Ξ
      · rw [he₀, ite_eq_left h, one_mul]
        rw [hA₀, ite_eq_left h] at hA
        exact hbad pre i _ hl h A hA ξ hξ
      · rw [hA₀, ite_eq_right h] at hA
        obtain ⟨c, rfl⟩ := Algebra.mem_bot.1 hA
        rw [he₀, ite_eq_right h, Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one,
          smul_mulVec]
        exact Submodule.smul_mem _ c (hgood pre i _ hl h ξ hξ)
    have hG : Commute e₀ (goodEv Ξ ev l) := by
      refine Commute.list_prod_right _ _ fun B hB => ?_
      obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hB
      split_ifs
      · exact Commute.one_right _
      · exact M.alg_comm i k (hil k hk).1 (hil k hk).2 _ he₀i _ (hev k)
    have hY' := mem_mul_of_mem_sup
      (fun a ha b hb => M.commute_badAlg Ξ (hA₀i ha) (fun k hk _ => hil k hk) hb) hY
    have hl' : (pre ++ [i]) ++ (l ++ l₂) = List.finRange N := by
      rw [← hl]
      simp
    have ht' : ∀ i ∈ l, ∀ k ∈ l, M.time i = M.time k := fun i hi k hk =>
      ht i (List.mem_cons_of_mem _ hi) k (List.mem_cons_of_mem _ hk)
    refine Submodule.mul_induction_on (C := fun Y => (goodEv Ξ ev (i :: l) * Y) *ᵥ ξ ∈ S l₂) hY'
      (fun B hB A hA => ?_) fun Y Y' h h' => ?_
    · have e : goodEv Ξ ev (i :: l) * (B * A) = goodEv Ξ ev l * B * (e₀ * A) := by
        rw [show goodEv Ξ ev (i :: l) = e₀ * goodEv Ξ ev l from List.prod_cons, hG.eq,
          mul_assoc, ← mul_assoc e₀ B A, (M.commute_badAlg Ξ he₀i (fun k hk _ => hil k hk) hB).eq]
        simp only [mul_assoc]
      rw [e, ← mulVec_mulVec]
      exact ih hl' ht' hB (hstep A hA ξ hξ)
    · rw [mul_add, add_mulVec]
      exact Submodule.add_mem _ h h'

variable (Ξ)

/-- **The evolution of one time step with the coupling switched off outside `Ξ`** is the product of
the ideal evolutions of the locations of the step outside `Ξ` and an operator at the locations of
the step in `Ξ` and on the bath. -/
theorem exists_stepEvol_eq [Nontrivial H] [Nonempty X]
    (hexp : ∀ i, timeOrderedExp (fun s => (matB (M.k i s) 1 : CoherentTower.Op X H)) 1 =
      matB (ev i) 1) {j : ℕ} (hj : j < M.steps) :
    ∃ Y ∈ tensAlg H (M.badAlg Ξ (M.layer j)),
      timeOrderedExp (fun s => ∑ i, blockTerms M.HS M.HBX M.hSB M.cloc Ξ j i s) 1 =
        matB (goodEv Ξ ev (M.layer j)) 1 * Y := by
  set 𝒴 := tensAlg H (M.badAlg Ξ (M.layer j)) with h𝒴
  obtain ⟨gB, hgBc, hgB⟩ := M.HBX_stepwise j hj
  choose g hgc hg using fun a => M.hSB_stepwise a j hj
  let kt : Fin N → ℝ → CoherentTower.Op X H := fun i s => matB (M.k i s) 1
  let X₁ : Fin N → ℝ → CoherentTower.Op X H := fun i s => if some i ∈ Ξ then 0 else kt i s
  let Y₁ : Fin N → ℝ → CoherentTower.Op X H := fun i s => if some i ∈ Ξ then kt i s else 0
  let G : ℝ → CoherentTower.Op X H := fun s => ((M.layer j).map fun i => X₁ i s).sum
  let Y : ℝ → CoherentTower.Op X H := fun s => ((M.layer j).map fun i => Y₁ i s).sum + gB s +
    ∑ a, if M.cloc j a ∈ Ξ then g a s else 0
  have hX₁c : ∀ i, ContinuousOn (X₁ i) (Set.Icc 0 1) := fun i => by
    by_cases h : some i ∈ Ξ
    · simp only [X₁, h, ite_true]
      exact continuousOn_const
    · simp only [X₁, h, ite_false]
      exact M.continuousOn_matB_k i
  have hY₁c : ∀ i, ContinuousOn (Y₁ i) (Set.Icc 0 1) := fun i => by
    by_cases h : some i ∈ Ξ
    · simp only [Y₁, h, ite_true]
      exact M.continuousOn_matB_k i
    · simp only [Y₁, h, ite_false]
      exact continuousOn_const
  have hGc : ContinuousOn G (Set.Icc 0 1) := continuousOn_list_sum _ fun i _ => hX₁c i
  have hYc : ContinuousOn Y (Set.Icc 0 1) := by
    refine ((continuousOn_list_sum _ fun i _ => hY₁c i).add hgBc).add
      (continuousOn_finsetSum _ fun a _ => ?_)
    by_cases h : M.cloc j a ∈ Ξ
    · simp only [h, ite_true]
      exact hgc a
    · simp only [h, ite_false]
      exact continuousOn_const
  have hYmem : ∀ s ∈ Set.Ico (0 : ℝ) 1, Y s ∈ 𝒴 := by
    intro s hs
    refine add_mem (add_mem (Subalgebra.list_sum_mem _ ?_) ?_) (sum_mem fun a _ => ?_)
    · rintro _ hm
      obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
      by_cases h : some i ∈ Ξ
      · simp only [Y₁, h, ite_true]
        exact matB_mem_tensAlg (M.alg_le_badAlg Ξ hi h (M.k_mem i s)) 1
      · simp only [Y₁, h, ite_false]
        exact zero_mem _
    · rw [← hgB hs]
      exact matB_mem_tensAlg (one_mem _) _
    · split_ifs with ha
      · rw [← hg a hs]
        cases hc : M.cloc j a with
        | none =>
          simp only [M.cloc_none j hj a hc s hs]
          exact zero_mem _
        | some i =>
          obtain ⟨ht, hmem⟩ := M.cloc_some j hj a i hc
          exact tensAlg_mono (M.alg_le_badAlg Ξ (M.mem_layer.2 ht) (hc ▸ ha)) (hmem s hs)
      · exact zero_mem _
  have hne : ∀ i ∈ M.layer j, ∀ k ∈ M.layer j, M.time i = M.time k := fun i hi k hk =>
    (M.mem_layer.1 hi).trans (M.mem_layer.1 hk).symm
  have hcomm : ∀ i ∈ M.layer j, some i ∉ Ξ → ∀ s, ∀ T ∈ 𝒴, Commute (kt i s) T := by
    intro i hi h s T hT
    exact commute_matB_tensAlg (fun Y hY => M.commute_badAlg Ξ (M.k_mem i s)
      (fun k hk hkΞ => ⟨fun e => h (e ▸ hkΞ), hne i hi k hk⟩) hY) hT
  have hGY : ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (G s) (Y s') := by
    intro s _ s' hs'
    refine Commute.list_sum_left _ _ fun _ hm => ?_
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hm
    by_cases h : some i ∈ Ξ
    · simp only [X₁, h, ite_true]
      exact Commute.zero_left _
    · simp only [X₁, h, ite_false]
      exact hcomm i hi h s _ (hYmem s' hs')
  have hgen : ∀ s ∈ Set.Ico (0 : ℝ) 1,
      ∑ i, blockTerms M.HS M.HBX M.hSB M.cloc Ξ j i s = G s + Y s := by
    intro s hs
    simp only [blockTerms, sum_fullTerms]
    have hsplit : ((M.layer j).map fun i => (matB (M.k i s) 1 : CoherentTower.Op X H)).sum =
        ((M.layer j).map fun i => X₁ i s).sum + ((M.layer j).map fun i => Y₁ i s).sum := by
      rw [← List.sum_map_add]
      refine congrArg List.sum (List.map_congr_left fun i _ => ?_)
      by_cases h : some i ∈ Ξ <;> simp [X₁, Y₁, kt, h]
    have hsum : (∑ a, if M.cloc j a ∈ Ξ then M.hSB a (j + s) else 0) =
        ∑ a, if M.cloc j a ∈ Ξ then g a s else 0 :=
      sum_congr rfl fun a _ => by rw [show M.hSB a (j + s) = g a s from hg a hs]
    rw [M.HS_add j hs, show M.HBX (j + s) = gB s from hgB hs, hsum, hsplit]
    simp only [G, Y]
    abel
  have hG : timeOrderedExp G 1 = matB (goodEv Ξ ev (M.layer j)) 1 := by
    have hpw : ((M.layer j).map X₁).Pairwise fun X Y =>
        ∀ s ∈ Set.Ico (0 : ℝ) 1, ∀ s' ∈ Set.Ico (0 : ℝ) 1, Commute (X s) (Y s') := by
      rw [List.pairwise_map]
      refine (M.nodup_layer j).imp_of_mem fun {i k} hi hk hik s _ s' _ => ?_
      by_cases h : some i ∈ Ξ
      · simp only [X₁, h, ite_true]
        exact Commute.zero_left _
      by_cases h' : some k ∈ Ξ
      · simp only [X₁, h', ite_true]
        exact Commute.zero_right _
      · simp only [X₁, h, h', ite_false]
        exact commute_matB (M.alg_comm i k hik (hne i hi k hk) _ (M.k_mem i s) _
          (M.k_mem k s')) 1
    have h := timeOrderedExp_list_sum_of_commute zero_le_one ((M.layer j).map X₁)
      (fun _ hm => by obtain ⟨i, _, rfl⟩ := List.mem_map.1 hm; exact hX₁c i) hpw
    simp only [List.map_map, Function.comp_def] at h
    refine h.trans ?_
    rw [goodEv, ← matA_apply, map_list_prod, List.map_map]
    refine congrArg List.prod (List.map_congr_left fun i _ => ?_)
    by_cases h : some i ∈ Ξ
    · simp only [Function.comp_apply, X₁, h, ite_true, map_one]
      rw [timeOrderedExp_const _ zero_le_one]
      simp [stepExp]
    · simp only [Function.comp_apply, X₁, h, ite_false]
      exact hexp i
  refine ⟨timeOrderedExp Y 1, timeOrderedExp_mem (isClosed_tensAlg _) zero_le_one hYc hYmem, ?_⟩
  rw [timeOrderedExp_congr_Ico (G := fun s => G s + Y s) hgen,
    timeOrderedExp_add_of_commute zero_le_one hGc hYc hGY, hG]

/-- **The form of the evolution with the coupling switched off outside `Ξ`**: it maps the states
with amplitudes before all locations to the states with amplitudes after them. -/
theorem switchedEvolution_mem_tensSp [Nontrivial H] [Nonempty X] (hev : ∀ i, ev i ∈ M.alg i)
    (hexp : ∀ i, timeOrderedExp (fun s => (matB (M.k i s) 1 : CoherentTower.Op X H)) 1 =
      matB (ev i) 1) {S : List (Fin N) → Submodule ℂ (X → ℂ)}
    (hgood : ∀ pre i l, pre ++ i :: l = List.finRange N → some i ∉ Ξ → ∀ ξ ∈ S (i :: l),
      ev i *ᵥ ξ ∈ S l)
    (hbad : ∀ pre i l, pre ++ i :: l = List.finRange N → some i ∈ Ξ → ∀ A ∈ M.alg i,
      ∀ ξ ∈ S (i :: l), A *ᵥ ξ ∈ S l) {Ψ : StateSp X H}
    (hΨ : Ψ ∈ tensSp H (S (List.finRange N))) :
    switchedEvolution M.HS M.HBX M.hSB M.cloc M.steps Ξ Ψ ∈ tensSp H (S []) := by
  have hpre : ∀ j, ∃ pre, pre ++ M.rest j = List.finRange N := by
    intro j
    induction j with
    | zero => exact ⟨[], M.rest_zero⟩
    | succ j ih =>
      obtain ⟨pre, h⟩ := ih
      exact ⟨pre ++ M.layer j, by rw [← h, M.rest_eq_append j, List.append_assoc]⟩
  have key : ∀ n ≤ M.steps, tprod (fun j => timeOrderedExp
      (fun s => ∑ i, blockTerms M.HS M.HBX M.hSB M.cloc Ξ j i s) 1) n Ψ ∈
        tensSp H (S (M.rest n)) := by
    intro n
    induction n with
    | zero =>
      intro _
      rw [M.rest_zero]
      exact hΨ
    | succ n ih =>
      intro hn
      obtain ⟨Y, hY, e⟩ := M.exists_stepEvol_eq Ξ hexp (Nat.lt_of_succ_le hn)
      obtain ⟨pre, hpre⟩ := hpre n
      rw [M.rest_eq_append n] at hpre
      have h := ih (by omega)
      rw [M.rest_eq_append n] at h
      rw [tprod_succ, mul_apply_eq_comp, e]
      exact matB_mul_mem_tensSp (fun B hB ξ hξ => M.goodEv_mul_mulVec_mem hev hgood hbad hpre
        (fun i hi k hk => (M.mem_layer.1 hi).trans (M.mem_layer.1 hk).symm) hB hξ) hY h
  have h := key M.steps le_rfl
  rwa [M.rest_steps] at h

end Form

/-- **The form of the fault paths of the model** (eq. (15.59)): let `S Φ l` be the amplitudes of the
fault runs on `Φ` before the last locations `l`, growing with `Φ`, such that the ideal evolution of
a location outside `Φ`, and every operator at a location of `Φ`, map `S Φ (i :: l)` into `S Φ l`.
Then the fault-path operator of `Φ` maps the states with amplitudes before all locations to the
states with the amplitudes of the complete fault runs on `Φ`. -/
theorem W_mem_tensSp [Nontrivial H] [Nonempty X] {ev : Fin N → Matrix X X ℂ}
    (hev : ∀ i, ev i ∈ M.alg i)
    (hexp : ∀ i, timeOrderedExp (fun s => (matB (M.k i s) 1 : CoherentTower.Op X H)) 1 =
      matB (ev i) 1) {S : Finset (Fin N) → List (Fin N) → Submodule ℂ (X → ℂ)}
    (hmono : ∀ Φ Φ', Φ ⊆ Φ' → S Φ [] ≤ S Φ' [])
    (hgood : ∀ Φ pre i l, pre ++ i :: l = List.finRange N → i ∉ Φ → ∀ ξ ∈ S Φ (i :: l),
      ev i *ᵥ ξ ∈ S Φ l)
    (hbad : ∀ Φ pre i l, pre ++ i :: l = List.finRange N → i ∈ Φ → ∀ A ∈ M.alg i,
      ∀ ξ ∈ S Φ (i :: l), A *ᵥ ξ ∈ S Φ l) {Ψ : StateSp X H}
    (hΨ : ∀ Φ, Ψ ∈ tensSp H (S Φ (List.finRange N))) (Φ : Finset (Fin N)) :
    M.W Φ Ψ ∈ tensSp H (S Φ []) := by
  rw [W, limitW, _root_.sum_apply]
  refine Submodule.sum_mem _ fun Ξ hΞ => ?_
  have hΞ' := mem_powerset.1 hΞ
  have hmem : ∀ i, i ∈ Finset.eraseNone Ξ ↔ some i ∈ Ξ := fun i => Finset.mem_eraseNone
  have hsub : Finset.eraseNone Ξ ⊆ Φ := fun i hi => by
    simpa using hΞ' ((hmem i).1 hi)
  have h := M.switchedEvolution_mem_tensSp Ξ hev hexp (S := S (Finset.eraseNone Ξ))
    (fun pre i l hl hi => hgood _ pre i l hl fun h => hi ((hmem i).1 h))
    (fun pre i l hl hi => hbad _ pre i l hl ((hmem i).2 hi)) (hΨ _)
  exact tensSp_mono (hmono _ _ hsub) (zsmul_mem h _)

end SpanHam

end QHam
