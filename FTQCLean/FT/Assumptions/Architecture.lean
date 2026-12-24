/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Threshold
import FTQCLean.FT.Location.Kind
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Pauli.Weight

/-!
# Architectural assumptions: short-range gates and parallelism

The basic model of fault tolerance allows a two-qubit gate between any two qubits and as many
gates in parallel as there are qubits. This file formalizes what Gottesman's Sections 15.2 and
15.5 say about relaxing these assumptions.

**Short-range gates (Section 15.2).** A circuit of two-qubit gates on a line of `n` qubits is
converted into one with nearest-neighbour gates only, by SWAP chains that bring the qubits of
each gate together and take them back (Proposition 15.3): the matrices agree, every gate of the
result acts on adjacent qubits, and the number of gates grows by at most `2 n - 3`. SWAP gates
move Pauli errors without spreading them (eq. (15.4)), unlike CNOT gates, and the safe SWAP of
Figure 11.2, three SWAPs through an ancilla, exchanges two data qubits so that a single fault
never damages both. The safe SWAP needs a triangle of neighbours: one line and a square grid
have none, two offset lines do. On the side of the threshold, a *location refinement* attributes
the locations of a circuit (for instance the SWAPs of the chains) to the locations of a coarser
circuit whose faults they act as. It is a level reduction with singleton malignant sets, and it
composes with the level reductions of a concatenated code (`LevelReduction.refine`). When each
location is refined into at most `A`, the threshold of the concatenated tower drops from
`p_th = 1 / A₀.choose 2` to at least `p_th / A ^ 2` (`toleratesRate_of_refine_of_lt`); refining
only the physical level gives `p_th / A` (`accuracy_of_refinement_of_lt`).

**Parallelism (Section 15.5).** If at most `c` qubits can be acted on per time step, some qubit of
an `n`-qubit computer waits at least `⌈n / c⌉ - 1` time steps; with storage errors of rate
`pS > 0` its probability of surviving the wait without a fault becomes arbitrarily small as `n`
grows, and the probability that a waiting block has no more faults than its code corrects tends
to zero: there is no threshold without parallelism. A constant fraction `1 / k` of parallelism
costs at most `k - 1` waits per gate, which turns into the effective rates `pG + (k - 1) pS` and
`k pS` (the book's `pG + 2 pS` and `3 pS` for `k = 3`). Finally, ancilla preparations that take
longer than the period of the gadgets that consume them overlap (Section 15.5.3).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2024),
Sections 15.2 (Proposition 15.3, eq. (15.4), Figures 11.2, 15.1-15.3), 15.5.1 and 15.5.3;
Section 14.3 for the level reductions.

## Main definitions

* `LocationRefinement M N`: the locations of `M` act as locations of `N`.
* `LocationRefinement.toLevelReduction`, `LevelReduction.refine`: refinements as level
  reductions, and refined level reductions.
* `NearestNeighbor.twoSite`, `NearestNeighbor.Gate2`, `NearestNeighbor.circuitMatrix`: two-qubit
  gates and circuits on a line, with their matrices.
* `NearestNeighbor.downBlock`, `NearestNeighbor.compile`: the SWAP-chain compilation.
* `Geometry.LineAdj`, `Geometry.GridAdj`, `Geometry.StripAdj`, `Geometry.HasTriangle`.
* `Parallelism.atMostFaults`: the lower binomial tail; `Pipelining.inProgress`.

## Main statements

* `LocationRefinement.levelReduces`, `LocationRefinement.enumerator_refine_le`: rates of
  refinements.
* `toleratesRate_of_refine`, `toleratesRate_of_refine_of_lt`: the threshold of a refined tower.
* `accuracy_of_refinement`, `accuracy_of_refinement_of_lt`: the threshold `p_th / A`.
* `reduced_rates_of_less_parallelism`: the effective rates with a fraction `1 / k` of
  parallelism.
* `NearestNeighbor.circuitMatrix_compile`, `NearestNeighbor.isNN_of_mem_compile`,
  `NearestNeighbor.length_compile_le`, `NearestNeighbor.locations_compile_le`: Proposition 15.3.
* `NearestNeighbor.twoSite_swap4`, `NearestNeighbor.swap_mul_twoSite_mul_swap`: SWAPs move gates.
* `SafeSwap.weight_perm`, `SafeSwap.weight_cnot_X_control`: eq. (15.4) and its failure for CNOT.
* `SafeSwap.safeSwap_perm`, `SafeSwap.safeSwap_single_fault`: the safe SWAP.
* `Geometry.not_hasTriangle_line`, `Geometry.not_hasTriangle_grid`, `Geometry.hasTriangle_strip`.
* `Parallelism.exists_late_qubit`, `Parallelism.no_fault_prob_small`,
  `Parallelism.tendsto_atMostFaults`: no threshold without parallelism.
* `Pipelining.le_card_inProgress`, `Pipelining.steane_overlap`: overlapping preparations.
-/

open Finset

/-! ## Location refinements -/

section Refinement

variable {LocM LocN Loc₀ Out : Type*} [Fintype Out]

/-- A *location refinement* of the noisy circuit `N` by the noisy circuit `M`: every location of
`M` is attributed to a location of `N` (its `parent`), and every realization of `M` whose faults
are confined to `Φ` has the outcome distribution of a realization of `N` whose faults are confined
to the parents of `Φ`. This is what the conversion of a circuit to nearest-neighbour gates
provides when the SWAP gates that move a qubit next to its partner are attributed to the gate
they serve and a fault in them acts as a fault of that gate (Gottesman, Section 15.2.1); it is
also what a schedule with less parallelism provides when the wait locations inserted before a
gate are attributed to that gate (Section 15.5.1). -/
structure LocationRefinement [DecidableEq LocN] (M : NoisyCircuit LocM Out)
    (N : NoisyCircuit LocN Out) where
  /-- The location of `N` a location of `M` is attributed to. -/
  parent : LocM → LocN
  /-- Faults of `M` act as faults of their parents. -/
  sim : ∀ {Φ : Finset LocM} (r : M.Real Φ), ∃ r' : N.Real (Φ.image parent), N.out r' = M.out r

namespace LocationRefinement

variable [DecidableEq LocN] [Fintype LocM] {M : NoisyCircuit LocM Out}
  {N : NoisyCircuit LocN Out}

/-- The locations of `M` attributed to the location `L` of `N`. -/
def fiber (F : LocationRefinement M N) (L : LocN) : Finset LocM :=
  univ.filter fun x => F.parent x = L

theorem mem_fiber {F : LocationRefinement M N} {L : LocN} {x : LocM} :
    x ∈ F.fiber L ↔ F.parent x = L := by
  simp [fiber]

/-- A location refinement as a level reduction: a location of `N` is bad when one of the
locations attributed to it is faulty, and its malignant sets are the singletons of these
locations. -/
def toLevelReduction (F : LocationRefinement M N) : LevelReduction M N where
  bad Φ := Φ.image F.parent
  malignant L := (F.fiber L).map ⟨fun x => {x}, singleton_injective⟩
  sim r := F.sim r
  exists_disjoint_witness Φ := by
    classical
    refine ⟨fun L => if h : L ∈ Φ.image F.parent then {Classical.choose (mem_image.mp h)}
      else ∅, fun L hL => ?_, fun L hL L' hL' hne => ?_⟩
    · simp only [hL, ↓reduceDIte]
      obtain ⟨hx, hpx⟩ := Classical.choose_spec (mem_image.mp hL)
      exact ⟨mem_map.mpr ⟨_, mem_fiber.mpr hpx, rfl⟩, singleton_subset_iff.mpr hx⟩
    · simp only [hL, hL', ↓reduceDIte, disjoint_singleton]
      intro heq
      apply hne
      rw [← (Classical.choose_spec (mem_image.mp hL)).2,
        ← (Classical.choose_spec (mem_image.mp hL')).2, heq]

/-- The error rate of a location of `N` after reduction is the sum of the rates of the locations
attributed to it (the union bound of Gottesman, Section 15.5.1). -/
theorem rate_toLevelReduction (F : LocationRefinement M N) (p : LocM → ℝ) (L : LocN) :
    F.toLevelReduction.rate p L = ∑ x ∈ F.fiber L, p x := by
  simp [LevelReduction.rate, toLevelReduction, sum_map]

theorem enumerator_toLevelReduction (F : LocationRefinement M N) (L : LocN) (q : ℝ) :
    F.toLevelReduction.enumerator L q = #(F.fiber L) * q := by
  simp [LevelReduction.enumerator, toLevelReduction, sum_map]

variable [DecidableEq LocM] {I : Type*} [Fintype I]

/-- Noise on a refinement is simulated by noise on the refined circuit whose rate at a location
is the sum of the rates of the locations attributed to it, with the same outcome
distribution. -/
theorem exists_reduce (F : LocationRefinement M N) (ν : AdvNoise M I) :
    ∃ ν' : AdvNoise N I, ν'.out = ν.out ∧ ∀ L, ν'.rate L = ∑ x ∈ F.fiber L, ν.rate x :=
  ⟨F.toLevelReduction.reduce ν, F.toLevelReduction.reduce_out ν,
    fun L => F.rate_toLevelReduction ν.rate L⟩

/-- If at most `A` locations are attributed to each location, noise of rate `q` on the refinement
is simulated by noise of rate `A * q` on the refined circuit. -/
theorem levelReduces (F : LocationRefinement M N) {A : ℕ} (hA : ∀ L, #(F.fiber L) ≤ A)
    {q : ℝ} (hq : 0 ≤ q) : LevelReduces I M N q (A * q) :=
  F.toLevelReduction.levelReduces fun L => by
    rw [enumerator_toLevelReduction]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hA L) hq

/-! ### Refining a level of simulation -/

/-- The *lifts* of a set `S` of locations of `N`: the sets obtained by choosing one location of
`M` attributed to each element of `S`. -/
def lifts (F : LocationRefinement M N) (S : Finset LocN) : Finset (Finset LocM) :=
  (S.pi fun l => F.fiber l).image fun f => S.attach.image fun l => f l.val l.property

theorem image_parent_of_mem_lifts {F : LocationRefinement M N} {S : Finset LocN}
    {S' : Finset LocM} (h : S' ∈ F.lifts S) : S'.image F.parent = S := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp h
  rw [image_image]
  conv_rhs => rw [← attach_image_val (s := S)]
  refine image_congr fun l _ => ?_
  exact mem_fiber.mp (mem_pi.mp hf l.val l.property)

theorem card_of_mem_lifts {F : LocationRefinement M N} {S : Finset LocN} {S' : Finset LocM}
    (h : S' ∈ F.lifts S) : #S' = #S := by
  obtain ⟨f, hf, rfl⟩ := mem_image.mp h
  rw [card_image_of_injective, card_attach]
  intro l l' hll'
  have h1 := mem_fiber.mp (mem_pi.mp hf l.val l.property)
  have h2 := mem_fiber.mp (mem_pi.mp hf l'.val l'.property)
  exact Subtype.ext (h1.symm.trans ((congrArg F.parent hll').trans h2))

theorem card_lifts_le (F : LocationRefinement M N) {A : ℕ} (hA : ∀ L, #(F.fiber L) ≤ A)
    (S : Finset LocN) : #(F.lifts S) ≤ A ^ #S :=
  calc #(F.lifts S) ≤ #(S.pi fun l => F.fiber l) := card_image_le
    _ = ∏ l ∈ S, #(F.fiber l) := card_pi _ _
    _ ≤ ∏ _l ∈ S, A := prod_le_prod fun l _ => hA l
    _ = A ^ #S := prod_const A

/-- The refinement of a level of simulation: if `N` simulates `N₀` with the level reduction `R`,
and `M` refines `N`, then `M` simulates `N₀`. A location of `N₀` is bad when its extended
rectangle is bad for the parents of the faults; its malignant sets are the lifts of the
malignant sets of `R`. -/
def _root_.LevelReduction.refine {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N N₀)
    (F : LocationRefinement M N) : LevelReduction M N₀ where
  bad Φ := R.bad (Φ.image F.parent)
  malignant L := (R.malignant L).biUnion F.lifts
  sim r := by
    obtain ⟨r₁, h₁⟩ := F.sim r
    obtain ⟨r₀, h₀⟩ := R.sim r₁
    exact ⟨r₀, h₀.trans h₁⟩
  exists_disjoint_witness Φ := by
    classical
    obtain ⟨g, hg, hd⟩ := R.exists_disjoint_witness (Φ.image F.parent)
    let pick : ∀ L ∈ R.bad (Φ.image F.parent), ∀ l ∈ g L, LocM := fun L hL l hl =>
      Classical.choose (mem_image.mp ((hg L hL).2 hl))
    have hpick : ∀ L hL l hl, pick L hL l hl ∈ Φ ∧ F.parent (pick L hL l hl) = l :=
      fun L hL l hl => Classical.choose_spec (mem_image.mp ((hg L hL).2 hl))
    refine ⟨fun L => if hL : L ∈ R.bad (Φ.image F.parent) then
      (g L).attach.image fun l => pick L hL l.val l.property else ∅, fun L hL => ?_,
      fun L hL L' hL' hne => ?_⟩
    · simp only [hL, ↓reduceDIte]
      refine ⟨mem_biUnion.mpr ⟨g L, (hg L hL).1, mem_image.mpr ⟨fun l hl => pick L hL l hl,
        mem_pi.mpr fun l hl => mem_fiber.mpr (hpick L hL l hl).2, rfl⟩⟩, fun x hx => ?_⟩
      obtain ⟨l, -, rfl⟩ := mem_image.mp hx
      exact (hpick L hL l.val l.property).1
    · simp only [hL, hL', ↓reduceDIte]
      rw [disjoint_left]
      intro x hx hx'
      obtain ⟨l, -, rfl⟩ := mem_image.mp hx
      obtain ⟨l', -, hl'⟩ := mem_image.mp hx'
      have h1 := (hpick L hL l.val l.property).2
      have h2 := (hpick L' hL' l'.val l'.property).2
      rw [hl'] at h2
      exact disjoint_left.mp (hd L hL L' hL' hne) l.property (h2.symm.trans h1 ▸ l'.property)

/-- The enumerator of the refined level reduction at `q` is at most the enumerator of the
original one at `A * q`, when at most `A` locations are attributed to each location: a
malignant set of `k` locations of `N` has at most `A ^ k` lifts. -/
theorem enumerator_refine_le {N₀ : NoisyCircuit Loc₀ Out} (R : LevelReduction N N₀)
    (F : LocationRefinement M N) {A : ℕ} (hA : ∀ L, #(F.fiber L) ≤ A) {q : ℝ} (hq : 0 ≤ q)
    (L : Loc₀) : (R.refine F).enumerator L q ≤ R.enumerator L (A * q) := by
  have hdisj : (R.malignant L : Set (Finset LocN)).PairwiseDisjoint F.lifts := by
    intro S _ S' _ hne
    rw [Function.onFun, disjoint_left]
    intro T hT hT'
    exact hne ((image_parent_of_mem_lifts hT).symm.trans (image_parent_of_mem_lifts hT'))
  unfold LevelReduction.enumerator
  change ∑ T ∈ (R.malignant L).biUnion F.lifts, q ^ #T ≤ _
  rw [sum_biUnion hdisj]
  refine sum_le_sum fun S _ => ?_
  rw [sum_congr rfl fun T hT => by rw [card_of_mem_lifts hT], sum_const, nsmul_eq_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast F.card_lifts_le hA S) (pow_nonneg hq _)

omit [DecidableEq LocM] in
/-- The union bound for a refinement whose locations have kinds: if the locations attributed to
`L` comprise at most `g` locations that are not waits, each of rate at most `pG`, and at most `w`
wait locations, each of rate at most `pS`, then the rate of `L` after reduction is at most
`g * pG + w * pS` (Gottesman, Section 15.5.1). -/
theorem sum_fiber_rate_le (F : LocationRefinement M N) (kind : LocM → LocKind) {p : LocM → ℝ}
    {pG pS : ℝ} (hpG : ∀ x, kind x ≠ .wait → p x ≤ pG) (hpS : ∀ x, kind x = .wait → p x ≤ pS)
    {L : LocN} {g w : ℕ} (hg : #((F.fiber L).filter fun x => kind x ≠ .wait) ≤ g)
    (hw : #((F.fiber L).filter fun x => kind x = .wait) ≤ w) (hpG0 : 0 ≤ pG) (hpS0 : 0 ≤ pS) :
    ∑ x ∈ F.fiber L, p x ≤ g * pG + w * pS := by
  rw [← sum_filter_not_add_sum_filter (F.fiber L) (fun x => kind x = .wait)]
  refine add_le_add ?_ ?_
  · calc ∑ x ∈ (F.fiber L).filter (fun x => ¬kind x = .wait), p x
        ≤ ∑ _x ∈ (F.fiber L).filter (fun x => ¬kind x = .wait), pG :=
          sum_le_sum fun x hx => hpG x (mem_filter.mp hx).2
      _ = #((F.fiber L).filter fun x => kind x ≠ .wait) * pG := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ g * pG := mul_le_mul_of_nonneg_right (by exact_mod_cast hg) hpG0
  · calc ∑ x ∈ (F.fiber L).filter (fun x => kind x = .wait), p x
        ≤ ∑ _x ∈ (F.fiber L).filter (fun x => kind x = .wait), pS :=
          sum_le_sum fun x hx => hpS x (mem_filter.mp hx).2
      _ = #((F.fiber L).filter fun x => kind x = .wait) * pS := by rw [sum_const, nsmul_eq_mul]
      _ ≤ w * pS := mul_le_mul_of_nonneg_right (by exact_mod_cast hw) hpS0

end LocationRefinement

end Refinement

/-! ## Threshold rescaling -/

section Rescaling

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I]

/-- **Threshold of a refined tower** (Gottesman, Sections 15.2.2 and 15.2.3). Let `M` be a
tower of circuits in which the level `k + 1` circuit `M (k + 1)` refines a simulation `S k` of
`M k` (for instance, `S k` is the fault-tolerant simulation with arbitrary two-qubit gates and
`M (k + 1)` the same simulation with every gate preceded by the SWAP gates that make it
nearest-neighbour), with at most `A` locations attributed to each location of `S k`. If the
malignant sets of `S k` are sets of `t + 1` locations of extended rectangles of at most `A₀`
locations, then `M` tolerates every rate `p` with `A₀.choose (t + 1) * A ^ (t + 1) * p ^ t < 1`.
For `t = 1` this is the threshold `p_th / A ^ 2` with `p_th = 1 / A₀.choose 2` the threshold
without the geometric constraint: refining every gadget by a factor `A` lowers the threshold
by at most `A ^ 2`. -/
theorem toleratesRate_of_refine [∀ k, Fintype (Loc k)] {LocS : ℕ → Type*}
    [∀ k, DecidableEq (LocS k)] (M : ∀ k, NoisyCircuit (Loc k) Out)
    (S : ∀ k, NoisyCircuit (LocS k) Out) (R : ∀ k, LevelReduction (S k) (M k))
    (F : ∀ k, LocationRefinement (M (k + 1)) (S k)) {t A₀ A : ℕ}
    (E : ∀ k, Loc k → Finset (LocS k))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard (t + 1)) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    (hA : ∀ k L, #((F k).fiber L) ≤ A) {p : ℝ} (hp : 0 ≤ p)
    (hθ : (A₀.choose (t + 1) : ℝ) * (A : ℝ) ^ (t + 1) * p ^ t < 1) : ToleratesRate I M p := by
  refine toleratesRate_of_levelReduces M (by positivity) hp hθ fun k q hq _ => ?_
  refine ((R k).refine (F k)).levelReduces fun L => ?_
  calc ((R k).refine (F k)).enumerator L q ≤ (R k).enumerator L (A * q) :=
        LocationRefinement.enumerator_refine_le (R k) (F k) (hA k) hq L
    _ ≤ A₀.choose (t + 1) * (A * q) ^ (t + 1) :=
        (R k).enumerator_le_choose_mul (hE k L) (hA₀ k L) (by positivity)
    _ = A₀.choose (t + 1) * (A : ℝ) ^ (t + 1) * q ^ (t + 1) := by ring

/-- The case `t = 1` of `toleratesRate_of_refine`: below `p_th / A ^ 2`, with
`p_th = 1 / A₀.choose 2`, the refined tower tolerates the rate `p`. -/
theorem toleratesRate_of_refine_of_lt [∀ k, Fintype (Loc k)] {LocS : ℕ → Type*}
    [∀ k, DecidableEq (LocS k)] (M : ∀ k, NoisyCircuit (Loc k) Out)
    (S : ∀ k, NoisyCircuit (LocS k) Out) (R : ∀ k, LevelReduction (S k) (M k))
    (F : ∀ k, LocationRefinement (M (k + 1)) (S k)) {A₀ A : ℕ} (hA₀2 : 2 ≤ A₀) (hA1 : 1 ≤ A)
    (E : ∀ k, Loc k → Finset (LocS k))
    (hE : ∀ k L, (R k).malignant L ⊆ (E k L).powersetCard 2) (hA₀ : ∀ k L, #(E k L) ≤ A₀)
    (hA : ∀ k L, #((F k).fiber L) ≤ A) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < (A₀.choose 2 : ℝ)⁻¹ / (A : ℝ) ^ 2) : ToleratesRate I M p := by
  have hc : (0 : ℝ) < A₀.choose 2 := by exact_mod_cast Nat.choose_pos hA₀2
  have hA' : (0 : ℝ) < (A : ℝ) ^ 2 := by positivity
  refine toleratesRate_of_refine (t := 1) M S R F E hE hA₀ hA hp ?_
  rw [lt_div_iff₀ hA'] at hlt
  calc (A₀.choose 2 : ℝ) * (A : ℝ) ^ 2 * p ^ 1 = A₀.choose 2 * (p * (A : ℝ) ^ 2) := by ring
    _ < A₀.choose 2 * (A₀.choose 2 : ℝ)⁻¹ := mul_lt_mul_of_pos_left hlt hc
    _ = 1 := mul_inv_cancel₀ hc.ne'

/-- **Threshold `p_th / A` for a refinement of the physical level** (Gottesman, Section 15.2.3
and Section 15.5.1). Let the tower `N` tolerate the rate `A * p`, and let every level `N l` be
refined by a circuit `P l` with at most `A` locations attributed to each location of `N l`. Then
for every accuracy `ε > 0`, all sufficiently high levels of `P`, under any adversarial local
stochastic noise of rate at most `p`, have an outcome distribution within `ε` of the ideal one.
In particular, if `N` tolerates every rate below `p_th`, the refinements tolerate every rate
below `p_th / A`. -/
theorem accuracy_of_refinement {LocP : ℕ → Type*} [∀ k, Fintype (LocP k)]
    [∀ k, DecidableEq (LocP k)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (P : ∀ k, NoisyCircuit (LocP k) Out) (F : ∀ k, LocationRefinement (P k) (N k)) {A : ℕ}
    (hA : ∀ k L, #((F k).fiber L) ≤ A) {p : ℝ} (hp : 0 ≤ p) (htol : ToleratesRate I N (A * p)) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (P l) I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out (N 0).ideal ≤ ε := by
  intro ε hε
  obtain ⟨l₀, hl₀⟩ := htol ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  obtain ⟨ν', hout, hrate⟩ := (F l).levelReduces (I := I) (hA l) hp ν hν
  rw [← hout]
  exact hl₀ l hl ν' hrate

/-- The threshold `p_th / A` in closed form for `t = 1`: if every level of `N` reduces the rate
`q ≤ A * p` to `c * q ^ 2` and `A * p < 1 / c`, the refinements of the levels of `N` with at most
`A` locations per location reach every accuracy at the rate `p`. -/
theorem accuracy_of_refinement_of_lt [Finite (Loc 0)] {LocP : ℕ → Type*}
    [∀ k, Fintype (LocP k)] [∀ k, DecidableEq (LocP k)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (P : ∀ k, NoisyCircuit (LocP k) Out) (F : ∀ k, LocationRefinement (P k) (N k)) {A : ℕ}
    (hA0 : 0 < A) (hA : ∀ k L, #((F k).fiber L) ≤ A) {c p : ℝ} (hc : 0 < c) (hp : 0 ≤ p)
    (hred : ∀ k q, 0 ≤ q → q ≤ A * p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ 2))
    (hlt : p < 1 / c / A) :
    ∀ ε : ℝ, 0 < ε → ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ ν : AdvNoise (P l) I,
      (∀ x, ν.rate x ≤ p) → statDist ν.out (N 0).ideal ≤ ε := by
  have hA' : (0 : ℝ) < A := by exact_mod_cast hA0
  refine accuracy_of_refinement N P F hA hp
    (toleratesRate_of_levelReduces N (t := 1) hc.le (by positivity) ?_ (by simpa using hred))
  rw [lt_div_iff₀ hA', lt_div_iff₀ hc] at hlt
  linarith

/-- **Less parallelism** (Gottesman, Section 15.5.1). Suppose gates can only be performed on a
fraction `1 / k` of the qubits at a time, so that every location of a circuit `N` with maximal
parallelism becomes, in the circuit `P` that is actually run, the same location preceded by up to
`k - 1` wait locations. Then the rate of a gate (or other non-wait) location of `N` after
reduction is at most `pG + (k - 1) * pS`, and the rate of a wait location at most `k * pS`, where
`pG` and `pS` bound the rates of the non-wait and the wait locations of `P`. For `k = 3` these
are the book's `pG + 2 pS` and `3 pS`. -/
theorem reduced_rates_of_less_parallelism {LocP LocN : Type*} [Fintype LocP] [DecidableEq LocP]
    [DecidableEq LocN] {P : NoisyCircuit LocP Out} {N : NoisyCircuit LocN Out}
    (F : LocationRefinement P N) (kindP : LocP → LocKind) (kindN : LocN → LocKind) {k : ℕ}
    (hgate : ∀ L, kindN L ≠ .wait →
      #((F.fiber L).filter fun x => kindP x ≠ .wait) ≤ 1 ∧
        #((F.fiber L).filter fun x => kindP x = .wait) ≤ k - 1)
    (hwait : ∀ L, kindN L = .wait →
      #((F.fiber L).filter fun x => kindP x ≠ .wait) = 0 ∧
        #((F.fiber L).filter fun x => kindP x = .wait) ≤ k)
    (ν : AdvNoise P I) {pG pS : ℝ} (hpG0 : 0 ≤ pG) (hpS0 : 0 ≤ pS)
    (hpG : ∀ x, kindP x ≠ .wait → ν.rate x ≤ pG) (hpS : ∀ x, kindP x = .wait → ν.rate x ≤ pS) :
    ∃ ν' : AdvNoise N I, ν'.out = ν.out ∧
      (∀ L, kindN L ≠ .wait → ν'.rate L ≤ pG + (k - 1 : ℕ) * pS) ∧
      ∀ L, kindN L = .wait → ν'.rate L ≤ k * pS := by
  obtain ⟨ν', hout, hrate⟩ := F.exists_reduce ν
  refine ⟨ν', hout, fun L hL => ?_, fun L hL => ?_⟩
  · rw [hrate]
    have h := F.sum_fiber_rate_le kindP hpG hpS (hgate L hL).1 (hgate L hL).2 hpG0 hpS0
    simpa using h
  · rw [hrate]
    have h := F.sum_fiber_rate_le kindP hpG hpS (g := 0) (hwait L hL).1.le (hwait L hL).2 hpG0
      hpS0
    simpa using h

end Rescaling

/-! ## Nearest-neighbour circuits on a line: Proposition 15.3 -/

namespace NearestNeighbor

open Matrix

section TwoSite

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A two-qubit matrix `G` (on the basis `F2 × F2`, the first factor for the qubit `a`) acting on
the qubits `a` and `b` of the register `ι`, with the identity on the other qubits. -/
def twoSite (a b : ι) (G : Matrix (F2 × F2) (F2 × F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ :=
  Matrix.of fun s' s => if ∀ k, k ≠ a → k ≠ b → s' k = s k then G (s' a, s' b) (s a, s b) else 0

/-- The SWAP gate as a two-qubit matrix. -/
def swap4 : Matrix (F2 × F2) (F2 × F2) ℂ :=
  Matrix.of fun x' x => if x' = x.swap then 1 else 0

/-- The two-qubit matrix of the same gate with the roles of the two qubits exchanged. -/
def flipQubits (G : Matrix (F2 × F2) (F2 × F2) ℂ) : Matrix (F2 × F2) (F2 × F2) ℂ :=
  G.submatrix Prod.swap Prod.swap

/-- A gate on `a, b` is the gate with the qubits exchanged on `b, a`. -/
theorem twoSite_comm (a b : ι) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    twoSite a b G = twoSite b a (flipQubits G) := by
  ext s' s
  simp only [twoSite, flipQubits, of_apply, submatrix_apply, Prod.swap_prod_mk]
  have : (∀ k, k ≠ a → k ≠ b → s' k = s k) ↔ ∀ k, k ≠ b → k ≠ a → s' k = s k :=
    ⟨fun h k hb ha => h k ha hb, fun h k ha hb => h k hb ha⟩
  simp only [this]

/-- The SWAP gate as a two-qubit gate is the swap of the register
(`FTQCLean.Clifford.Matrix.Gates`), which is also a product of three CNOT gates
(`Clifford.swap_eq`). -/
theorem twoSite_swap4 {u v : ι} (h : u ≠ v) : twoSite u v swap4 = Clifford.swap u v := by
  ext s' s
  simp only [twoSite, swap4, Clifford.swap, of_apply, Prod.swap_prod_mk, Prod.mk.injEq]
  by_cases hs : s' = s ∘ Equiv.swap u v
  · subst hs
    simp only [Function.comp_apply, Equiv.swap_apply_left, Equiv.swap_apply_right, and_self,
      ↓reduceIte]
    rw [ite_eq_left_of_eq_true]
    exact eq_true fun k hu hv => by rw [Equiv.swap_apply_of_ne_of_ne hu hv]
  · simp only [hs, ↓reduceIte]
    split_ifs with hk h12
    · exfalso
      apply hs
      funext k
      by_cases hku : k = u
      · subst hku; simp [h12.1]
      · by_cases hkv : k = v
        · subst hkv; simp [h12.2]
        · simp [Equiv.swap_apply_of_ne_of_ne hku hkv, hk k hku hkv]
    · rfl
    · rfl

/-- Conjugating a matrix by the swap of two qubits relabels its rows and columns. -/
theorem swap_mul_mul_swap_apply (u v : ι) (X : Matrix (ι → F2) (ι → F2) ℂ) (s' s : ι → F2) :
    (Clifford.swap u v * X * Clifford.swap u v) s' s =
      X (s' ∘ Equiv.swap u v) (s ∘ Equiv.swap u v) := by
  have hS : ∀ w x : ι → F2, Clifford.swap u v w x = if x = w ∘ Equiv.swap u v then 1 else 0 := by
    intro w x
    simp only [Clifford.swap, of_apply]
    congr 1
    apply propext
    constructor <;> rintro rfl <;> funext k <;> simp
  have hcc : ∀ w : ι → F2, (w ∘ Equiv.swap u v) ∘ Equiv.swap u v = w := fun w => by
    funext k; simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (s ∘ Equiv.swap u v), Matrix.mul_apply,
    Finset.sum_eq_single (s' ∘ Equiv.swap u v)]
  · simp [hS, hcc]
  · intro x _ hx
    rw [hS]
    simp [hx]
  · simp
  · intro w _ hw
    simp [Clifford.swap, hw]
  · simp

/-- **Conjugating a gate by a SWAP moves the gate** (Gottesman, Section 15.2.1): conjugation by
the swap `τ` of `u` and `v` turns a gate on `a, b` into the same gate on `τ a, τ b`. -/
theorem swap_mul_twoSite_mul_swap (u v a b : ι) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    Clifford.swap u v * twoSite a b G * Clifford.swap u v =
      twoSite (Equiv.swap u v a) (Equiv.swap u v b) G := by
  ext s' s
  rw [swap_mul_mul_swap_apply]
  simp only [twoSite, of_apply, Function.comp_apply]
  congr 1
  apply propext
  constructor
  · intro h k ha hb
    have := h (Equiv.swap u v k) (fun e => ha (by simpa using congrArg (Equiv.swap u v) e))
      (fun e => hb (by simpa using congrArg (Equiv.swap u v) e))
    simpa using this
  · intro h k ha hb
    exact h (Equiv.swap u v k)
      (fun e => ha (by rw [← Equiv.swap_apply_self u v k, e, Equiv.swap_apply_self]))
      (fun e => hb (by rw [← Equiv.swap_apply_self u v k, e, Equiv.swap_apply_self]))

end TwoSite

/-! ### Circuits of two-qubit gates on a line -/

/-- A two-qubit gate on the qubits `ι`: the matrix `G` acting on the qubits `a` and `b`. A line of
`n` qubits is `ι = Fin n`. -/
structure Gate2 (ι : Type*) where
  /-- The first qubit. -/
  a : ι
  /-- The second qubit. -/
  b : ι
  /-- The two-qubit matrix. -/
  G : Matrix (F2 × F2) (F2 × F2) ℂ

namespace Gate2

/-- The matrix of a gate on the register. -/
def toMatrix {ι : Type*} [Fintype ι] [DecidableEq ι] (g : Gate2 ι) :
    Matrix (ι → F2) (ι → F2) ℂ := twoSite g.a g.b g.G

/-- A gate is nearest-neighbour when its two qubits are adjacent on the line. -/
def IsNN {n : ℕ} (g : Gate2 (Fin n)) : Prop := g.a.val + 1 = g.b.val ∨ g.b.val + 1 = g.a.val

/-- The SWAP of two qubits, as a gate. -/
def swapGate {ι : Type*} (u v : ι) : Gate2 ι := ⟨u, v, swap4⟩

end Gate2

variable {n : ℕ}

/-- The matrix of a circuit, the first gate first. -/
def circuitMatrix : List (Gate2 (Fin n)) → Matrix (Fin n → F2) (Fin n → F2) ℂ
  | [] => 1
  | g :: C => circuitMatrix C * g.toMatrix

@[simp] theorem circuitMatrix_nil : circuitMatrix ([] : List (Gate2 (Fin n))) = 1 := rfl

@[simp] theorem circuitMatrix_cons (g : Gate2 (Fin n)) (C : List (Gate2 (Fin n))) :
    circuitMatrix (g :: C) = circuitMatrix C * g.toMatrix := rfl

theorem circuitMatrix_append (C D : List (Gate2 (Fin n))) :
    circuitMatrix (C ++ D) = circuitMatrix D * circuitMatrix C := by
  induction C with
  | nil => simp
  | cons g C ih => simp [ih, Matrix.mul_assoc]

/-- The block that performs the gate `G` on the qubits `a < b` with nearest-neighbour gates only:
the SWAPs `(b, b - 1), (b - 1, b - 2), …, (a + 2, a + 1)` bring the qubit `b` next to `a`, the
gate is applied to `a, a + 1`, and the SWAPs are undone (Gottesman, proof of Proposition 15.3).
-/
def downBlock (a : Fin n) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    (b : ℕ) → b < n → List (Gate2 (Fin n))
  | b, hb =>
    if h : b ≤ a.val + 1 then [⟨a, ⟨b, hb⟩, G⟩]
    else Gate2.swapGate ⟨b, hb⟩ ⟨b - 1, by omega⟩ ::
      (downBlock a G (b - 1) (by omega) ++ [Gate2.swapGate ⟨b, hb⟩ ⟨b - 1, by omega⟩])

theorem downBlock_matrix (a : Fin n) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    ∀ (b : ℕ) (hb : b < n), a.val < b → circuitMatrix (downBlock a G b hb) = twoSite a ⟨b, hb⟩ G
  | b, hb, hab => by
    rw [downBlock]
    split_ifs with h
    · simp [Gate2.toMatrix]
    · have ih := downBlock_matrix a G (b - 1) (by omega) (by omega)
      rw [circuitMatrix_cons, circuitMatrix_append, ih]
      simp only [circuitMatrix_cons, circuitMatrix_nil, Matrix.one_mul, Gate2.toMatrix,
        Gate2.swapGate]
      have hne : (⟨b, hb⟩ : Fin n) ≠ ⟨b - 1, by omega⟩ := by
        intro e; have := congrArg Fin.val e; simp at this; omega
      rw [twoSite_swap4 hne, swap_mul_twoSite_mul_swap]
      have ha1 : Equiv.swap (⟨b, hb⟩ : Fin n) ⟨b - 1, by omega⟩ a = a := by
        refine Equiv.swap_apply_of_ne_of_ne ?_ ?_ <;> intro e <;>
          have := congrArg Fin.val e <;> simp at this <;> omega
      rw [ha1, Equiv.swap_apply_right]

theorem downBlock_isNN (a : Fin n) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    ∀ (b : ℕ) (hb : b < n), a.val < b → ∀ g ∈ downBlock a G b hb, g.IsNN
  | b, hb, hab => by
    rw [downBlock]
    split_ifs with h
    · simp only [List.mem_singleton]
      rintro g rfl
      left; simp; omega
    · intro g hg
      simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | hg | rfl
      · right; simp [Gate2.swapGate]; omega
      · exact downBlock_isNN a G (b - 1) (by omega) (by omega) g hg
      · right; simp [Gate2.swapGate]; omega

theorem length_downBlock (a : Fin n) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    ∀ (b : ℕ) (hb : b < n), a.val < b → (downBlock a G b hb).length = 2 * (b - a.val) - 1
  | b, hb, hab => by
    rw [downBlock]
    split_ifs with h
    · simp; omega
    · have ih := length_downBlock a G (b - 1) (by omega) (by omega)
      simp only [List.length_cons, List.length_append, List.length_nil, ih]
      omega

/-- The nearest-neighbour block for one gate of a circuit. -/
def compileGate (g : Gate2 (Fin n)) : List (Gate2 (Fin n)) :=
  if g.a.val < g.b.val then downBlock g.a g.G g.b.val g.b.isLt
  else if g.b.val < g.a.val then downBlock g.b (flipQubits g.G) g.a.val g.a.isLt
  else [g]

/-- The nearest-neighbour version of a circuit (Gottesman, Proposition 15.3). -/
def compile (C : List (Gate2 (Fin n))) : List (Gate2 (Fin n)) := C.flatMap compileGate

theorem compileGate_matrix (g : Gate2 (Fin n)) : circuitMatrix (compileGate g) = g.toMatrix := by
  unfold compileGate
  split_ifs with h h'
  · rw [downBlock_matrix _ _ _ _ h]; rfl
  · rw [downBlock_matrix _ _ _ _ h', Gate2.toMatrix, twoSite_comm g.a g.b]
  · simp

/-- **Proposition 15.3 (correctness)**: the nearest-neighbour version of a circuit has the same
matrix as the circuit, hence the same output on every input. -/
theorem circuitMatrix_compile (C : List (Gate2 (Fin n))) :
    circuitMatrix (compile C) = circuitMatrix C := by
  induction C with
  | nil => rfl
  | cons g C ih =>
    rw [compile, List.flatMap_cons, circuitMatrix_append, ← compile, ih, compileGate_matrix,
      circuitMatrix_cons]

/-- **Proposition 15.3 (locality)**: every gate of the nearest-neighbour version of a circuit of
two-qubit gates (on distinct qubits) acts on adjacent qubits of the line. -/
theorem isNN_of_mem_compile {C : List (Gate2 (Fin n))} (hC : ∀ g ∈ C, g.a ≠ g.b) :
    ∀ g ∈ compile C, g.IsNN := by
  intro g hg
  obtain ⟨g₀, hg₀, hg⟩ := List.mem_flatMap.mp hg
  unfold compileGate at hg
  split_ifs at hg with h h'
  · exact downBlock_isNN _ _ _ _ h g hg
  · exact downBlock_isNN _ _ _ _ h' g hg
  · exact absurd (Fin.ext (by omega)) (hC g₀ hg₀)

theorem length_compileGate_le (g : Gate2 (Fin n)) :
    (compileGate g).length ≤ 2 * n - 3 ∨ n ≤ 1 := by
  unfold compileGate
  split_ifs with h h'
  · rw [length_downBlock _ _ _ _ h]; have := g.b.isLt; omega
  · rw [length_downBlock _ _ _ _ h']; have := g.a.isLt; omega
  · simp; omega

/-- **Proposition 15.3 (overhead)**: on a line of `n ≥ 2` qubits, the nearest-neighbour version
of a circuit of `T` gates has at most `(2 n - 3) T` gates: each gate needs at most `n - 2` SWAPs
to bring its qubits together and as many to undo them. Counting each SWAP as three CNOTs
(`Clifford.swap_eq`), the overhead factor is at most `6 n - 11`; the book's factor `n - 1`
does not undo the SWAPs and keeps track of the moved qubits instead. -/
theorem length_compile_le (hn : 2 ≤ n) (C : List (Gate2 (Fin n))) :
    (compile C).length ≤ (2 * n - 3) * C.length := by
  induction C with
  | nil => simp [compile]
  | cons g C ih =>
    rw [compile, List.flatMap_cons, List.length_append, ← compile, List.length_cons]
    have := (length_compileGate_le g).resolve_right (by omega)
    rw [Nat.mul_succ]
    omega

/-- **Proposition 15.3 (locations)**: run one gate per time step, with the other qubits waiting,
the nearest-neighbour version of a circuit of `T` gates on `n ≥ 2` qubits has at most
`n (2 n - 3) T ≤ 2 n ^ 2 T` locations (gates and waits), within the book's bound `O(n ^ 3 T)`
(the book bounds the possibly lost parallelism more crudely). -/
theorem locations_compile_le (hn : 2 ≤ n) (C : List (Gate2 (Fin n))) :
    n * (compile C).length ≤ 2 * n ^ 2 * C.length := by
  calc n * (compile C).length ≤ n * ((2 * n - 3) * C.length) :=
        Nat.mul_le_mul_left n (length_compile_le hn C)
    _ ≤ n * ((2 * n) * C.length) := Nat.mul_le_mul_left n (Nat.mul_le_mul_right _ (by omega))
    _ = 2 * n ^ 2 * C.length := by ring

end NearestNeighbor

/-! ## SWAP gates and the safe SWAP: errors move but do not spread -/

namespace SafeSwap

section Perm

variable {ι : Type*} [DecidableEq ι]

/-- **The safe SWAP** (Gottesman, Figure 11.2 and Section 15.2.1): with an ancilla `A`, the SWAPs
of `i` with `A`, then of `i` with `j`, then of `j` with `A` exchange the data qubits `i` and `j`
and return the ancilla to its place. Each of the three SWAPs involves the current position of
the ancilla and one data qubit. -/
theorem safeSwap_perm {i j A : ι} (hij : i ≠ j) (hiA : i ≠ A) (hjA : j ≠ A) :
    (Equiv.swap i A).trans ((Equiv.swap i j).trans (Equiv.swap j A)) = Equiv.swap i j := by
  ext x
  simp only [Equiv.trans_apply, Equiv.swap_apply_def]
  split_ifs <;> simp_all

end Perm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
theorem mem_support_reindex (e : Equiv.Perm ι) (P : Pauli ι) (x : ι) :
    x ∈ (GenPauli.reindex e P).support ↔ e.symm x ∈ P.support := by
  simp [GenPauli.mem_support]

omit [DecidableEq ι] in
theorem reindex_reindex (e f : Equiv.Perm ι) (P : Pauli ι) :
    GenPauli.reindex f (GenPauli.reindex e P) = GenPauli.reindex (e.trans f) P := by
  ext1 <;> rfl

omit [DecidableEq ι] in
/-- **SWAP gates move errors without spreading them** (Gottesman, eq. (15.4)): conjugation by an
ideal SWAP, or by any circuit of SWAP gates, preserves the weight of a Pauli error. -/
theorem weight_perm (e : Equiv.Perm ι) (P : Pauli ι) :
    (PauliAut.perm e P).weight = P.weight := by
  rw [PauliAut.perm_apply, GenPauli.weight_reindex]

/-- By contrast, an ideal CNOT spreads a single-qubit `X` error on its control to both of its
qubits (Gottesman, the remark after eq. (15.4)). -/
theorem weight_cnot_X_control {c t : ι} (h : c ≠ t) :
    (PauliAut.cnot c t h (Pauli.X c)).weight = 2 := by
  rw [PauliAut.cnot_X_control, GenPauli.weight_eq_card_support]
  have : (Pauli.X c * Pauli.X t : Pauli ι).support = {c, t} := by
    ext i
    simp only [GenPauli.mem_support, GenPauli.mul_x, GenPauli.mul_z, GenPauli.X_x, GenPauli.X_z,
      add_zero, Pi.add_apply, Pi.zero_apply, ne_eq, not_true_eq_false, or_false, mem_insert,
      mem_singleton]
    by_cases hc : i = c
    · subst hc; simp [h]
    · by_cases ht : i = t
      · subst ht; simp [hc]
      · simp [hc, ht]
  rw [this, card_pair h]

/-- **A single fault in the safe SWAP damages at most one data qubit** (Gottesman,
Section 15.2.1). A fault in one of the three SWAP locations of the safe SWAP is an arbitrary
Pauli error `E` on the two qubits of that SWAP, after it; the rest of the circuit, ideal SWAPs,
moves it. Whichever SWAP is faulty, the final error does not act on both data positions `i` and
`j`: for the first SWAP the final error is `E` moved by the second and third SWAPs, for the
second SWAP it is `E` moved by the third, and for the third it is `E` itself. -/
theorem safeSwap_single_fault {i j A : ι} (hij : i ≠ j) (hiA : i ≠ A) (hjA : j ≠ A)
    (E : Pauli ι) :
    (E.support ⊆ {i, A} → ¬(i ∈ (GenPauli.reindex (Equiv.swap j A)
        (GenPauli.reindex (Equiv.swap i j) E)).support ∧
      j ∈ (GenPauli.reindex (Equiv.swap j A) (GenPauli.reindex (Equiv.swap i j) E)).support)) ∧
    (E.support ⊆ {i, j} → ¬(i ∈ (GenPauli.reindex (Equiv.swap j A) E).support ∧
      j ∈ (GenPauli.reindex (Equiv.swap j A) E).support)) ∧
    (E.support ⊆ {j, A} → ¬(i ∈ E.support ∧ j ∈ E.support)) := by
  refine ⟨fun hE ⟨hi, _⟩ => ?_, fun hE ⟨_, hj⟩ => ?_, fun hE ⟨hi, _⟩ => ?_⟩
  · rw [mem_support_reindex, mem_support_reindex] at hi
    simp only [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne hij hiA, Equiv.swap_apply_left] at hi
    have := hE hi
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hij h.symm
    · exact hjA h
  · rw [mem_support_reindex] at hj
    simp only [Equiv.symm_swap, Equiv.swap_apply_left] at hj
    have := hE hj
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hiA h.symm
    · exact hjA h.symm
  · have := hE hi
    simp only [mem_insert, mem_singleton] at this
    rcases this with h | h
    · exact hij h
    · exact hiA h

/-- A fault at a SWAP location followed only by ideal SWAPs leaves an error of weight at most two:
the weight of the fault itself. -/
theorem weight_perm_le_two (e : Equiv.Perm ι) {E : Pauli ι} {u v : ι}
    (hE : E.support ⊆ {u, v}) : (PauliAut.perm e E).weight ≤ 2 := by
  rw [weight_perm, GenPauli.weight_eq_card_support]
  exact (card_le_card hE).trans (card_insert_le _ _)

end SafeSwap

/-! ## Geometry: one line has no triangles -/

namespace Geometry

/-- Nearest neighbours on a line of qubits. -/
def LineAdj (u v : ℕ) : Prop := u + 1 = v ∨ v + 1 = u

/-- Nearest neighbours on a square grid. -/
def GridAdj (p q : ℕ × ℕ) : Prop :=
  (p.1 = q.1 ∧ (p.2 + 1 = q.2 ∨ q.2 + 1 = p.2)) ∨ (p.2 = q.2 ∧ (p.1 + 1 = q.1 ∨ q.1 + 1 = p.1))

/-- Nearest neighbours on two parallel lines offset by half a site, numbered alternately
(`2 k` on the bottom line, `2 k + 1` on the top line): each qubit is a neighbour of the qubits at
distance one and two in this numbering, so that the geometry is a strip of triangles. -/
def StripAdj (u v : ℕ) : Prop := LineAdj u v ∨ u + 2 = v ∨ v + 2 = u

/-- A triangle: three qubits that are pairwise neighbours, as the safe SWAP needs (the data
qubits and the ancilla of Figure 15.1a). -/
def HasTriangle {V : Type*} (adj : V → V → Prop) : Prop :=
  ∃ u v w, adj u v ∧ adj v w ∧ adj u w

/-- **A single line of qubits has no triangle** (Gottesman, Section 15.2.2): the safe SWAP cannot
be done with nearest-neighbour gates on one line. -/
theorem not_hasTriangle_line : ¬HasTriangle LineAdj := by
  rintro ⟨u, v, w, h1, h2, h3⟩
  unfold LineAdj at h1 h2 h3
  omega

/-- **A square grid has no triangle** (Gottesman, Figure 15.1b): a nearest-neighbour step changes
the parity of `x + y`, so the safe SWAP needs an extra ancilla and extra SWAPs on a grid. -/
theorem not_hasTriangle_grid : ¬HasTriangle GridAdj := by
  rintro ⟨⟨a, b⟩, ⟨c, d⟩, ⟨e, f⟩, h1, h2, h3⟩
  unfold GridAdj at h1 h2 h3
  simp only at h1 h2 h3
  omega

/-- **Two offset lines have triangles** (Gottesman, Section 15.2.2 and Figure 15.3): any two
neighbouring qubits `u, u + 1` form a triangle with `u + 2`, so the safe SWAP is possible with
nearest-neighbour gates. -/
theorem strip_triangle (u : ℕ) : StripAdj u (u + 1) ∧ StripAdj (u + 1) (u + 2) ∧
    StripAdj u (u + 2) := by
  unfold StripAdj LineAdj
  omega

theorem hasTriangle_strip : HasTriangle StripAdj := ⟨0, 1, 2, strip_triangle 0⟩

/-- **Distances within a block in two dimensions** (Gottesman, Section 15.2.2): `N` qubits fit in
a square of side `k = ⌊√N⌋ + 1`, in which any qubit is within Manhattan distance
`2 (k - 1) ≤ 2 √N` of any other; on a line the distance can be `N - 1`. -/
theorem square_block (N : ℕ) : N ≤ (Nat.sqrt N + 1) ^ 2 ∧
    ∀ a b c d : ℕ, a < Nat.sqrt N + 1 → b < Nat.sqrt N + 1 → c < Nat.sqrt N + 1 →
      d < Nat.sqrt N + 1 → (max a c - min a c) + (max b d - min b d) ≤ 2 * Nat.sqrt N := by
  refine ⟨?_, fun a b c d ha hb hc hd => by omega⟩
  have := Nat.lt_succ_sqrt N
  nlinarith

end Geometry

/-! ## The need for parallelism (Section 15.5.1) -/

namespace Parallelism

/-- **Without parallelism some qubit waits a long time** (Gottesman, Section 15.5.1): if at most
`c` of the `n` qubits can be touched in any time step, and `first q` is the first time step at
which the qubit `q` is touched, then some qubit is first touched only at a time `t` with
`n ≤ c (t + 1)`, that is after at least `⌈n / c⌉ - 1` time steps of waiting. -/
theorem exists_late_qubit {n c : ℕ} (hn : 0 < n) (first : Fin n → ℕ)
    (hcap : ∀ t, #(univ.filter fun q => first q = t) ≤ c) :
    ∃ q, n ≤ c * (first q + 1) := by
  by_contra hcon
  push Not at hcon
  obtain ⟨q, -, hq⟩ := exists_mem_eq_sup univ ⟨⟨0, hn⟩, mem_univ _⟩ first
  have hle : ∀ q', first q' ≤ first q := fun q' => hq ▸ le_sup (f := first) (mem_univ q')
  have himage : (univ.image first) ⊆ range (first q + 1) := by
    intro t ht
    obtain ⟨q', -, rfl⟩ := mem_image.mp ht
    exact mem_range.mpr (Nat.lt_succ_of_le (hle q'))
  have hcard : n ≤ c * (first q + 1) := by
    calc n = #(univ : Finset (Fin n)) := by simp
      _ ≤ c * #(univ.image first) := card_le_mul_card_image _ c fun t _ => hcap t
      _ ≤ c * (first q + 1) := Nat.mul_le_mul_left c ((card_le_card himage).trans (by simp))
  exact absurd hcard (not_le.mpr (hcon q))

/-- **No threshold without parallelism** (Gottesman, Section 15.5.1). Let storage errors occur
independently with probability `pS > 0` per waiting time step, and let at most `c` qubits be
touched per time step. For every `ε > 0`, once the computer has enough qubits, every schedule
leaves some qubit waiting so long before it is first touched (for instance, to correct its
errors) that the probability `(1 - pS) ^ w` of its having no storage fault while waiting is at
most `ε`. -/
theorem no_fault_prob_small {c : ℕ} (hc : 0 < c) {pS : ℝ} (hp0 : 0 < pS) (hp1 : pS ≤ 1)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n, N ≤ n → ∀ first : Fin n → ℕ,
      (∀ t, #(univ.filter fun q => first q = t) ≤ c) → ∃ q, (1 - pS) ^ first q ≤ ε := by
  have h0 : 0 ≤ 1 - pS := by linarith
  have h1 : 1 - pS < 1 := by linarith
  obtain ⟨w, hw⟩ := exists_pow_lt_of_lt_one hε h1
  refine ⟨c * (w + 1) + 1, fun n hn first hcap => ?_⟩
  obtain ⟨q, hq⟩ := exists_late_qubit (by omega) first hcap
  refine ⟨q, ?_⟩
  have hwq : w ≤ first q := by
    by_contra h
    push Not at h
    have : c * (first q + 1) ≤ c * w := Nat.mul_le_mul_left c h
    have : c * w < c * (w + 1) := Nat.mul_lt_mul_of_pos_left (by omega) hc
    omega
  exact (pow_le_pow_of_le_one h0 h1.le hwq).trans hw.le

/-- The probability that a block on which `w` independent faults of probability `p` may occur
has at most `t` faults: the lower tail of the binomial distribution. -/
noncomputable def atMostFaults (p : ℝ) (t w : ℕ) : ℝ :=
  ∑ k ∈ range (t + 1), (w.choose k : ℝ) * p ^ k * (1 - p) ^ (w - k)

/-- **A waiting block eventually has more faults than its code can correct** (Gottesman,
Section 15.5.1): for `0 < p < 1` and any fixed number `t` of correctable faults, the probability
that at most `t` of the `w` waiting locations of a block are faulty tends to zero as the waiting
time `w` grows, so the information stored in the block is lost. -/
theorem tendsto_atMostFaults {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (t : ℕ) :
    Filter.Tendsto (fun w => atMostFaults p t w) Filter.atTop (nhds 0) := by
  have hq0 : 0 < 1 - p := by linarith
  have hterm : ∀ k ∈ range (t + 1), Filter.Tendsto
      (fun w : ℕ => (w.choose k : ℝ) * p ^ k * (1 - p) ^ (w - k)) Filter.atTop (nhds 0) := by
    intro k _
    have hlim : Filter.Tendsto (fun w : ℕ => (p / (1 - p)) ^ k * ((w : ℝ) ^ k * (1 - p) ^ w))
        Filter.atTop (nhds 0) := by
      have := tendsto_pow_const_mul_const_pow_of_abs_lt_one k
        (show |1 - p| < 1 by rw [abs_of_pos hq0]; linarith)
      simpa using this.const_mul ((p / (1 - p)) ^ k)
    refine squeeze_zero' (Filter.Eventually.of_forall fun w => by positivity) ?_ hlim
    filter_upwards [Filter.eventually_ge_atTop k] with w hw
    have hchoose : (w.choose k : ℝ) ≤ (w : ℝ) ^ k := by
      exact_mod_cast Nat.choose_le_pow w k
    have hsplit : (1 - p) ^ w = (1 - p) ^ (w - k) * (1 - p) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hw]
    calc (w.choose k : ℝ) * p ^ k * (1 - p) ^ (w - k)
        ≤ (w : ℝ) ^ k * p ^ k * (1 - p) ^ (w - k) := by gcongr
      _ = (p / (1 - p)) ^ k * ((w : ℝ) ^ k * (1 - p) ^ w) := by
          rw [hsplit, div_pow]
          field_simp
  simpa [atMostFaults] using tendsto_finsetSum (range (t + 1)) hterm

/-- **Less parallelism costs a constant factor** (Gottesman, Section 15.5.1): if at most `m`
gates can be done at once and `n ≤ k m` qubits are to be acted on, a time step of `g ≤ n` gates
on disjoint qubits of the maximally parallel schedule takes `⌈g / m⌉ ≤ k` time steps, so each
gate waits at most `k - 1` time steps (the wait locations of
`reduced_rates_of_less_parallelism`). -/
theorem ceil_div_le {g m k : ℕ} (hm : 0 < m) (hg : g ≤ k * m) : (g + m - 1) / m ≤ k := by
  have : (g + m - 1) / m < k + 1 := by
    rw [Nat.div_lt_iff_lt_mul hm]
    have : g + m - 1 < k * m + m := by omega
    linarith
  omega

end Parallelism

/-! ## Pipelining of ancillas (Section 15.5.3) -/

namespace Pipelining

/-- The number of ancilla preparations in progress at time `t` when the gadget number `g` starts
at time `g * P` and its ancilla, which takes `T` time steps to prepare, is started just in time,
at `g * P - T`: the gadgets `g` with `t < g * P ≤ t + T`. -/
def inProgress (P T t : ℕ) : Finset ℕ :=
  (range (t + T + 1)).filter fun g => t < g * P ∧ g * P ≤ t + T

/-- **Ancilla preparation overlaps** (Gottesman, Section 15.5.3): when gadgets are needed every
`P` time steps and an ancilla takes `T` time steps to prepare, at every time at least `T / P`
preparations are in progress. For Steane error correction, `P = 4` and `T > 5`, so the ancillas
of consecutive gadgets are prepared at the same time and a pipeline is natural. -/
theorem le_card_inProgress {P : ℕ} (hP : 0 < P) (T t : ℕ) :
    T / P ≤ #(inProgress P T t) := by
  have ht := Nat.div_add_mod t P
  have hr := Nat.mod_lt t hP
  have hT := Nat.div_mul_le_self T P
  have hsub : (range (T / P)).image (fun k => t / P + 1 + k) ⊆ inProgress P T t := by
    intro g hg
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hg
    rw [mem_range] at hk
    have hk' : (k + 1) * P ≤ T / P * P := Nat.mul_le_mul_right P hk
    have hexp : (t / P + 1 + k) * P = P * (t / P) + (k + 1) * P := by ring
    have h1 : t < (t / P + 1 + k) * P := by rw [hexp]; nlinarith
    have h2 : (t / P + 1 + k) * P ≤ t + T := by rw [hexp]; omega
    have h3 : t / P + 1 + k ≤ (t / P + 1 + k) * P := Nat.le_mul_of_pos_right _ hP
    simp only [inProgress, mem_filter, mem_range]
    exact ⟨by omega, h1, h2⟩
  calc T / P = #((range (T / P)).image (fun k => t / P + 1 + k)) := by
        rw [card_image_of_injective _ (add_right_injective _), card_range]
    _ ≤ _ := card_le_card hsub

/-- With the numbers of Steane error correction (Gottesman, Section 15.5.3): a gadget every
`4` time steps and ancillas that take at least `8` time steps to prepare and test, at least two
preparations are always in progress. -/
theorem steane_overlap {T : ℕ} (hT : 8 ≤ T) (t : ℕ) : 2 ≤ #(inProgress 4 T t) :=
  le_trans (by omega) (le_card_inProgress (by norm_num) T t)

end Pipelining
