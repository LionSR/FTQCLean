/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordTower
import FTQCSkel.FT.Hamiltonian.WaitFill

/-!
# The tower of Clifford simulations with their waiting steps

The tower of Theorem 15.5 for the Hamiltonian model of Definition 15.2: at every level the
fault-tolerant simulation `STower.sft` of the level below is scheduled in windows of `450` time
steps, one for every time step of the level below (`QHam.sftTime`), and its waiting steps are
made locations (`QHam.wfill`). A wait of one level is therefore simulated, at the next level, by
a wait gadget followed by error correction, and no qubit waits for more than `900` steps without
a location: at most `QHam.fillBound = 1800` locations of the filled circuit are attributed to
one location of the simulation.

The level reduction composes the attribution with the bad extended rectangles of the library:
`QHam.cbadW`. A weight on fault paths that is locally bounded with rate `q` at the level `m`
gives a weight on the fault paths of `C` that is locally bounded with rate
`p_th (q / p_th) ^ (2 ^ m)`, `p_th = 1 / c`, `c = QHam.cohW = 4 · 1800² · 10484640`.

## Main definitions

* `QHam.sftTime`: the schedule of `FT(E)` from a schedule of `E`.
* `QHam.towerW`, `QHam.timeW`: the tower and its schedules.
* `QHam.cbadW`, `QHam.pushW`: the level-`0` fault path of a fault path, and the weight pushed
  to the level `0`.

## Main statements

* `QHam.isLocallyBounded_image`: a locally bounded weight pushed along a map with fibres of at
  most `n` elements is locally bounded with rate `(1 + q) ^ n - 1`.
* `QHam.card_wattr_fibre_le`: the bound `1800` on the attribution.
* `QHam.isLocallyBounded_pushW`, `QHam.norm_sum_cbadW_ne_le`: Lemma 15.7 for the amplitudes,
  concatenated, and the bound on the bad part.
* `QHam.card_towerW_le`: the level `k` has at most `810000 ^ k` times the locations of `C`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower

section Image

variable {A B : Type*} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- SKEL unit=g15.wait_tower size=M route=inclusion-exclusion over nonempty subsets of each fibre
/-- **Local boundedness along a map of the locations**: if `W` is locally bounded with rate `q`
and every fibre of `f` has at most `n` elements, the weight of the images of the fault paths is
locally bounded with rate `(1 + q) ^ n - 1`. -/
theorem isLocallyBounded_image (f : A → B) {W : Finset A → E} {q : ℝ} (hq : 0 ≤ q)
    (hW : IsLocallyBounded W fun _ => q) {n : ℕ} (hn : ∀ b, #{a | f a = b} ≤ n) :
    IsLocallyBounded
      (NonMarkovianLevel.levelWeight (fun Φ : Finset A => Φ.image f) (AddMonoidHom.id E) W)
      fun _ => (1 + q) ^ n - 1 := by
  sorry

end Image

section Sched

variable {L Q : Type} [DecidableEq Q] [DecidableEq L]

/-- The position of a location of `FT(C)` among the locations replacing the same location of
`C`. -/
def blockIdx (P : List (L × CSSTower.Op Q)) (s : Site P) : ℕ :=
  (((ftProg P).map Prod.fst).takeWhile fun s' => s' ≠ s).countP
    fun s' => owner P s' = owner P s

end Sched

section Supp

variable {L Q : Type} [DecidableEq Q]

/-- Turning waits into preparations keeps the label and the qubits of every location. -/
theorem map_fixP_opSupp (T : Finset Q) (P : List (L × CSSTower.Op Q)) :
    (fixP T P).map (fun x => (x.1, opSupp x.2)) = P.map fun x => (x.1, opSupp x.2) := by
  induction P generalizing T with
  | nil => rfl
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => simp [fixP, ih]
    | cnot a b h => simp [fixP, ih]
    | meas q => simp [fixP, ih]
    | wait q =>
      simp only [fixP]
      split_ifs
      · simp only [List.map_cons, ih]
      · simp only [List.map_cons, ih]
        rfl

/-- A schedule only depends on the labels and the qubits of the locations. -/
theorem isSched_iff_map (P : List (L × CSSTower.Op Q)) (τ : L → ℕ) :
    IsSched P τ ↔ (P.map fun x => (x.1, opSupp x.2)).Pairwise
      fun x y => ¬ Disjoint x.2 y.2 → τ x.1 < τ y.1 := by
  rw [List.pairwise_map]
  rfl

/-- A property of the label and the qubits of some location, read on the mapped program. -/
theorem exists_mem_iff_map (P : List (L × CSSTower.Op Q)) (p : L × Finset Q → Prop) :
    (∃ x ∈ P, p (x.1, opSupp x.2)) ↔ ∃ y ∈ P.map (fun x => (x.1, opSupp x.2)), p y := by
  simp

end Supp

variable {Out : Type}

/-- **The schedule of `FT(E)`** from a schedule `τ` of `E`: the locations replacing a location
of the step `j` are performed one after the other in the window of the steps `450 j`, …,
`450 j + 449`. -/
def sftTime (E : STower.Circuit Out) (τ : E.L → ℕ) : (sft E).L → ℕ :=
  fun s => τ (owner E.prog s) * 450 + blockIdx E.prog s

/-- Turning waits into preparations keeps a schedule. -/
theorem isSched_fixC {E : STower.Circuit Out} {τ : E.L → ℕ} (h : IsSched E.prog τ) :
    IsSched E.fixC.prog τ := by
  change IsSched (fixP ∅ E.prog) τ
  rw [isSched_iff_map] at h ⊢
  rw [map_fixP_opSupp]
  exact h

/-- Turning waits into preparations keeps the property that no alive qubit waits. -/
theorem isFull_fixC {E : STower.Circuit Out} {τ : E.L → ℕ} (h : IsFull E.prog τ) :
    IsFull E.fixC.prog τ := by
  intro j q ha
  change Alive (fixP ∅ E.prog) τ j q at ha
  change Busy (fixP ∅ E.prog) τ j q
  have key : ∀ p : E.L × Finset E.Q → Prop,
      (∃ x ∈ fixP ∅ E.prog, p (x.1, opSupp x.2)) ↔ ∃ x ∈ E.prog, p (x.1, opSupp x.2) := by
    intro p
    rw [exists_mem_iff_map, exists_mem_iff_map, map_fixP_opSupp]
  obtain ⟨⟨x, hx, h1, h2⟩, ⟨y, hy, h3, h4⟩⟩ := ha
  obtain ⟨x', hx', h1', h2'⟩ := (key fun z => q ∈ z.2 ∧ τ z.1 ≤ j).mp ⟨x, hx, h1, h2⟩
  obtain ⟨y', hy', h3', h4'⟩ := (key fun z => q ∈ z.2 ∧ j ≤ τ z.1).mp ⟨y, hy, h3, h4⟩
  obtain ⟨z, hz, h5, h6⟩ := h j q ⟨⟨x', hx', h1', h2'⟩, ⟨y', hy', h3', h4'⟩⟩
  exact (key fun z => τ z.1 = j ∧ q ∈ z.2).mpr ⟨z, hz, h5, h6⟩

-- SKEL unit=g15.wait_tower size=M route=same owner: blockIdx increases; else a common data block
/-- **The windows are a schedule of `FT(E)`.** -/
theorem isSched_sftTime (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ) :
    IsSched (sft E).prog (sftTime E τ) := by
  sorry

/-- The number of locations of the filled simulation attributed to one location. -/
def fillBound : ℕ := 1800

-- SKEL unit=g15.wait_tower size=L route=every gadget acts on all qubits of its blocks; gaps < 900
/-- **No qubit of the simulation waits long**: for a scheduled circuit `E` in which no alive
qubit waits, at most `1800` locations of the filled simulation are attributed to one location
of `FT(E)` (the location and fewer than `900` waits on each of its at most two qubits). -/
theorem card_wattr_fibre_le (E : STower.Circuit Out) (τ : E.L → ℕ) (hτ : IsSched E.prog τ)
    (hfull : IsFull E.prog τ) (s : (sft E).L) :
    #{x : (sft E).L ⊕ WCell (sft E).prog (sftTime E τ) |
      wattr (sft E).prog (sftTime E τ) x = s} ≤ fillBound := by
  sorry

/-- A circuit with a time step for every location. -/
structure Timed (Out : Type) where
  /-- The circuit. -/
  circ : STower.Circuit Out
  /-- The time step of every location. -/
  time : circ.L → ℕ

/-- The tower with its schedules. -/
noncomputable def towerWT (C : STower.Circuit Out) (τ : C.L → ℕ) : ℕ → Timed Out
  | 0 => ⟨C, τ⟩
  | k + 1 =>
    ⟨wfill (sft (towerWT C τ k).circ.fixC)
        (sftTime (towerWT C τ k).circ.fixC (towerWT C τ k).time),
      wtime (sft (towerWT C τ k).circ.fixC).prog
        (sftTime (towerWT C τ k).circ.fixC (towerWT C τ k).time)⟩

/-- **The tower of simulations with their waiting steps**: `C` at the level `0`; at the level
`k + 1`, the fault-tolerant simulation of the level `k`, scheduled in windows, with its waiting
steps as locations. -/
noncomputable def towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) : STower.Circuit Out :=
  (towerWT C τ k).circ

/-- The schedule of the level `k`. -/
noncomputable def timeW (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    (towerW C τ k).L → ℕ :=
  (towerWT C τ k).time

@[simp]
theorem towerW_zero (C : STower.Circuit Out) (τ : C.L → ℕ) : towerW C τ 0 = C := rfl

theorem towerW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    towerW C τ (k + 1) =
      wfill (sft (towerW C τ k).fixC) (sftTime (towerW C τ k).fixC (timeW C τ k)) := rfl

theorem timeW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (k : ℕ) :
    timeW C τ (k + 1) =
      wtime (sft (towerW C τ k).fixC).prog (sftTime (towerW C τ k).fixC (timeW C τ k)) := rfl

/-- **The level-`0` fault path of a fault path of the level `m`**: at every level, the bad
extended rectangles of the locations to which the fault path is attributed. -/
noncomputable def cbadW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    (m : ℕ) → Finset (towerW C τ m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadW C τ m (badX (towerW C τ m).fixC.nodup
      (Φ.image (wattr (sft (towerW C τ m).fixC).prog
        (sftTime (towerW C τ m).fixC (timeW C τ m)))))

section Weights

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The weight on the fault paths of `C` pushed from the level `m`. -/
noncomputable def pushW (C : STower.Circuit Out) (τ : C.L → ℕ) (m : ℕ)
    (Wt : Finset (towerW C τ m).L → E) (Ω : Finset C.L) : E :=
  ∑ Φ with cbadW C τ m Φ = Ω, Wt Φ

/-- The constant of the level map of the tower with its waiting steps:
`c = 4 · 1800² · 10484640`. -/
noncomputable def cohW : ℝ := 4 * (fillBound : ℝ) ^ 2 * cohS

theorem cohW_eq : cohW = 135880934400000 := by
  rw [cohW, cohS_eq]
  norm_num [fillBound]

theorem cohW_pos : 0 < cohW := by
  rw [cohW_eq]
  norm_num

theorem thresholdRate_cohW : thresholdRate cohW 1 = 1 / cohW := by
  rw [thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- Every level of the tower is scheduled. -/
theorem isSched_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ) (k : ℕ) :
    IsSched (towerW C τ k).prog (timeW C τ k) := by
  induction k with
  | zero => exact hτ
  | succ k ih =>
    rw [timeW_succ]
    exact isSched_wprog (isSched_sftTime _ _ (isSched_fixC ih))

/-- At every level of the tower no alive qubit waits. -/
theorem isFull_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hfull : IsFull C.prog τ) (k : ℕ) :
    IsFull (towerW C τ k).prog (timeW C τ k) := by
  cases k with
  | zero => exact hfull
  | succ k =>
    rw [timeW_succ]
    exact isFull_wprog _ _

/-- The locations of every level of the tower act on prepared qubits. -/
theorem prepFirstH_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hC : PrepFirstH C.gates ∅ C.prog) (k : ℕ) :
    PrepFirstH (towerW C τ k).gates ∅ (towerW C τ k).prog := by
  induction k with
  | zero => exact hC
  | succ k ih =>
    rw [towerW_succ]
    exact prepFirstH_wfill _ _ (isSched_sftTime _ _ (isSched_fixC (isSched_towerW C τ hτ k)))
      (prepFirstH_sft_fixC _ ih)

-- SKEL unit=g15.wait_tower size=M route=isLocallyBounded_image, isLocallyBounded_bad, induction
/-- **Lemma 15.7 for the amplitudes at every level of the tower with its waiting steps,
concatenated**: if the fault-path operators of the level `m` are locally bounded with the uniform
rate `q ≤ q₀ ≤ p_th = 1 / c`, `c = QHam.cohW`, the operators pushed to the level `0` are locally
bounded with the rate `p_th (q / p_th) ^ (2 ^ m)`. -/
theorem isLocallyBounded_pushW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {q₀ : ℝ} (hth : q₀ ≤ 1 / cohW) :
    ∀ (m : ℕ) (Wt : Finset (towerW C τ m).L → E) (q : ℝ), 0 ≤ q → q ≤ q₀ →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (pushW C τ m Wt) fun _ => NonMarkovianLevel.towerRate cohW 1 q m := by
  sorry

/-- **The bad part of the tower with its waiting steps**: the sum of the fault-path operators
over the fault paths with a nonempty level-`0` fault path has norm at most `(1 + p_m) ^ T - 1`,
`T` the number of locations of `C`. -/
theorem norm_sum_cbadW_ne_le (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) {q₀ : ℝ} (hq₀ : 0 ≤ q₀) (hth : q₀ ≤ 1 / cohW) (m : ℕ)
    (Wt : Finset (towerW C τ m).L → E) (hW : IsLocallyBounded Wt fun _ => q₀) :
    ‖∑ Φ with cbadW C τ m Φ ≠ ∅, Wt Φ‖ ≤
      (1 + NonMarkovianLevel.towerRate cohW 1 q₀ m) ^ Fintype.card C.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_pushW C τ hτ hfull hth m Wt q₀ hq₀ le_rfl hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold pushW
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (cbadW C τ m)
    (fun Φ => if cbadW C τ m Φ ≠ ∅ then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left (ne_empty_iff_nonempty.mpr h)]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right fun h' => h (ne_empty_iff_nonempty.mp h')]

end Weights

-- SKEL unit=g15.wait_tower size=M route=card_wattr_fibre_le and card_sft_le; 1800 * 450 = 810000
/-- **The overhead of the tower with its waiting steps**: the level `k` has at most
`810000 ^ k` times the locations of `C`. -/
theorem card_towerW_le (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) (k : ℕ) :
    Fintype.card (towerW C τ k).L ≤ 810000 ^ k * Fintype.card C.L := by
  sorry

end QHam
