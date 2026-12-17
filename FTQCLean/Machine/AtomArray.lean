/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Gate
import FTQCLean.Clifford.Matrix.Gates
import FTQCLean.Pauli.Weight
import FTQCLean.Quantum.Register.Support
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.NoncommProd

/-!
# Neutral-atom reconfigurable array kinematics, AOD routing, and global Rydberg CZ pulses

This file formalizes the geometric, combinatorial, and quantum-gate semantics of a reconfigurable
neutral-atom quantum processor equipped with crossed acousto-optic deflector (AOD) optical
tweezers and global Rydberg entangling pulses:

1. **2D atom positions, squared distance, and AOD comb non-crossing** (Tan et al. `2306.03487v5`,
   Implications 3 and 6): atoms occupy integer lattice coordinates `AtomArray.Point := ℤ × ℤ` with
   squared Euclidean distance `AtomArray.distSq`. If the initial and final coordinates of an AOD
   comb both satisfy a minimum separation `HasMinSep minSep`, then linear interpolation preserves
   the separation `minSep` at every time `t ∈ [0, 1]`, guaranteeing zero row/column crossings and
   injective 2D grids with pairwise squared distance at least `minSep ^ 2`.
2. **Exact 1D AOD routing complexity = longest decreasing subsequence** (Constantinides et al.
   `2411.05061v1`, Definition S7 and Theorems S1–S3): a single non-crossing parallel 1D AOD move
   can simultaneously shuttle any subset of atoms on which the target permutation `π` is strictly
   increasing (`IsOrderPreservingOn`). The minimum number of parallel 1D AOD moves required to
   realize `π` (`IsIncreasingCover π k`) equals the length of the longest decreasing subsequence
   `lds π`:
   `IsIncreasingCover π k ↔ lds π ≤ k`.
   In particular, reversing `n` atoms requires exactly `n` sequential AOD moves (`lds_rev`). We
   also characterize single 2D crossed-AOD product moves (`IsMonotoneProductMove` and
   `IsMonotoneProductMoveOn`) as rectangle-preserving monotone bijections.
3. **Global Rydberg CZ pulse exactness** (Tan et al. `2306.03487v5`, Implications 8–10; Bluvstein
   et al. `2312.03982v1`, `2506.20661v1`): in a `RydbergConfig`, intended gate pairs are disjoint
   and separated by at most the blockade radius `rGate`, while every non-paired pair is separated
   by strictly more than the safety radius `rSafe ≥ rGate`. Consequently, the blockade interaction
   graph has edge set equal to `cfg.pairs` (zero crosstalk) and maximum degree at most `1` (a
   matching). The global Rydberg pulse unitary `cfg.toMatrix` is the commuting product of
   `Clifford.cz` over `cfg.pairs`, lies in `Clifford Q`, conjugates Pauli operators via the
   matching product `cfg.toPauliAut` of `PauliAut.cz`, and satisfies bounded error spreading:
   conjugating any operator `E` multiplies its weight by at most `2` (`opWeight_conj_le_two_mul`,
   `weight_toPauliAut_le_two_mul`) and fixes every operator supported on unpaired atoms.

Source:
* D. B. Tan, W.-H. Lin, and J. Cong, *Compilation for Dynamically Field-Programmable Qubit Arrays
  with Efficient and Provably Near-Optimal Scheduling*, arXiv:2306.03487v5 (Impl. 3, 6, 8–10).
* A. Constantinides, D. B. Tan, and J. Cong, *Optimal Atom Reconfiguration in Neutral-Atom Quantum
  Computers*, arXiv:2411.05061v1 (Def. S7, Theorems S1–S3).
* D. Bluvstein et al., *Logical quantum processor based on reconfigurable atom arrays*, Nature
  626 (2024), arXiv:2312.03982v1; *Fault-tolerant quantum computation with neutral atoms*,
  arXiv:2506.20661v1.

## Main definitions

* `AtomArray.Point`, `AtomArray.distSq`, `AtomArray.HasMinSep`: 2D integer trap coordinates,
  squared Euclidean distance, and minimum 1D comb separation.
* `AtomArray.IsOrderPreservingOn`, `AtomArray.IsIncreasingCover`, `AtomArray.IsDecreasingSeq`,
  `AtomArray.lds`, `AtomArray.ldsEndingAt`: 1D parallel non-crossing AOD routing and longest
  decreasing subsequence.
* `AtomArray.IsMonotoneProductMove`, `AtomArray.IsMonotoneProductMoveOn`: 2D crossed-AOD product
  moves.
* `AtomArray.RydbergConfig`: valid neutral-atom placement for a global Rydberg CZ pulse.
* `AtomArray.RydbergConfig.blockadeGraph`, `AtomArray.RydbergConfig.partner`,
  `AtomArray.RydbergConfig.toMatrix`, `AtomArray.RydbergConfig.toPauliAut`: blockade interaction
  graph, matching involution, global CZ unitary, and Pauli conjugation automorphism.

## Main statements

* `AtomArray.nonCrossing_linearInterp`, `AtomArray.nonCrossing_linearInterp_lt`,
  `AtomArray.grid_injective`, `AtomArray.grid_distSq_ge`: AOD non-crossing and grid separation.
* `AtomArray.lds_le_of_isIncreasingCover`, `AtomArray.isIncreasingCover_lds`,
  `AtomArray.isIncreasingCover_iff`, `AtomArray.lds_rev`: exact 1D AOD routing complexity.
* `AtomArray.isMonotoneProductMove_iff`, `AtomArray.isMonotoneProductMoveOn_iff`: 2D crossed-AOD
  product-matching realizability.
* `AtomArray.RydbergConfig.blockadeGraph_eq_pairs`,
  `AtomArray.RydbergConfig.blockadeGraph_maxDegree_le_one`: zero crosstalk and matching degree.
* `AtomArray.RydbergConfig.toMatrix_mem_unitaryGroup`,
  `AtomArray.RydbergConfig.toMatrix_mul_toMatrix`,
  `AtomArray.RydbergConfig.toMatrix_mem_clifford`,
  `AtomArray.RydbergConfig.conjAut_toMatrix`: exact global Rydberg CZ Clifford semantics.
* `AtomArray.RydbergConfig.weight_toPauliAut_le_two_mul`,
  `AtomArray.RydbergConfig.opWeight_conj_le_two_mul`,
  `AtomArray.RydbergConfig.conj_eq_self_of_unpaired`: bounded error spreading of a global CZ pulse.
-/

open Finset Matrix

namespace AtomArray

/-! ### Part 1: 2D atom positions, squared Euclidean distance, and AOD comb non-crossing -/

/-- A 2D integer trap coordinate in a neutral-atom array. -/
abbrev Point := ℤ × ℤ

/-- Squared Euclidean distance between two 2D integer points. -/
def distSq (p q : Point) : ℤ :=
  (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2

/-- Squared Euclidean distance is symmetric. -/
theorem distSq_comm (p q : Point) : distSq p q = distSq q p := by
  unfold distSq
  ring

/-- Squared Euclidean distance is nonnegative. -/
theorem distSq_nonneg (p q : Point) : 0 ≤ distSq p q := by
  unfold distSq
  positivity

/-- The squared Euclidean distance from a point to itself is zero. -/
@[simp] theorem distSq_self (p : Point) : distSq p p = 0 := by
  simp [distSq]

/-- Two points have squared distance zero if and only if they coincide. -/
theorem distSq_eq_zero_iff (p q : Point) : distSq p q = 0 ↔ p = q := by
  constructor
  · intro h
    unfold distSq at h
    have h1 : (p.1 - q.1) ^ 2 = 0 := by nlinarith
    have h2 : (p.2 - q.2) ^ 2 = 0 := by nlinarith
    have hp1 : p.1 = q.1 := sub_eq_zero.mp (sq_eq_zero_iff.mp h1)
    have hp2 : p.2 = q.2 := sub_eq_zero.mp (sq_eq_zero_iff.mp h2)
    exact Prod.ext hp1 hp2
  · rintro rfl
    exact distSq_self p

/-- A 1D AOD comb of `r` tones has minimum separation `minSep` when consecutive tones stay at least
`minSep` apart in strictly increasing index order (Tan et al., `2306.03487v5`, Impl. 3). -/
def HasMinSep {r : ℕ} (minSep : ℤ) (xs : Fin r → ℤ) : Prop :=
  ∀ i j : Fin r, i < j → xs i + minSep ≤ xs j

/-- Separation by at least `1` on integer coordinates is equivalent to strict monotonicity. -/
theorem hasMinSep_one_iff_strictMono {r : ℕ} {xs : Fin r → ℤ} :
    HasMinSep 1 xs ↔ StrictMono xs := by
  constructor
  · intro h i j hij
    have := h i j hij
    omega
  · intro h i j hij
    have := h hij
    omega

/-- A comb with positive minimum separation is strictly increasing. -/
theorem HasMinSep.strictMono {r : ℕ} {minSep : ℤ} {xs : Fin r → ℤ}
    (hmin : 0 < minSep) (hxs : HasMinSep minSep xs) : StrictMono xs :=
  fun i j hij => by
    have := hxs i j hij
    omega

/-- A comb with positive minimum separation has distinct coordinates. -/
theorem HasMinSep.injective {r : ℕ} {minSep : ℤ} {xs : Fin r → ℤ}
    (hmin : 0 < minSep) (hxs : HasMinSep minSep xs) : Function.Injective xs :=
  (hxs.strictMono hmin).injective

/-- **AOD comb non-crossing theorem** (Tan et al., `2306.03487v5`, Impl. 3 & 6): if the initial
positions `xs` and final positions `xs'` of an AOD comb both satisfy `HasMinSep minSep`, then
linear interpolation preserves the separation `minSep` at every instant `t ∈ [0, 1]`. -/
theorem nonCrossing_linearInterp {r : ℕ} {minSep : ℤ} {xs xs' : Fin r → ℤ}
    (hxs : HasMinSep minSep xs) (hxs' : HasMinSep minSep xs')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {i j : Fin r} (hij : i < j) :
    ((1 - t) * (xs i : ℝ) + t * (xs' i : ℝ)) + (minSep : ℝ) ≤
      (1 - t) * (xs j : ℝ) + t * (xs' j : ℝ) := by
  have h1 : (xs i : ℝ) + (minSep : ℝ) ≤ (xs j : ℝ) := by exact_mod_cast hxs i j hij
  have h2 : (xs' i : ℝ) + (minSep : ℝ) ≤ (xs' j : ℝ) := by exact_mod_cast hxs' i j hij
  nlinarith

/-- When `minSep > 0`, no two AOD rows or columns ever cross or coincide at any instant `t ∈ [0, 1]`
during a linear move. -/
theorem nonCrossing_linearInterp_lt {r : ℕ} {minSep : ℤ} {xs xs' : Fin r → ℤ}
    (hmin : 0 < minSep) (hxs : HasMinSep minSep xs) (hxs' : HasMinSep minSep xs')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {i j : Fin r} (hij : i < j) :
    (1 - t) * (xs i : ℝ) + t * (xs' i : ℝ) < (1 - t) * (xs j : ℝ) + t * (xs' j : ℝ) := by
  have h := nonCrossing_linearInterp hxs hxs' ht0 ht1 hij
  have hminR : (0 : ℝ) < (minSep : ℝ) := by exact_mod_cast hmin
  linarith

/-- During a linear move between combs with positive minimum separation, the instantaneous comb
positions remain strictly increasing at every time `t ∈ [0, 1]`. -/
theorem nonCrossing_linearInterp_strictMono {r : ℕ} {minSep : ℤ} {xs xs' : Fin r → ℤ}
    (hmin : 0 < minSep) (hxs : HasMinSep minSep xs) (hxs' : HasMinSep minSep xs')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    StrictMono fun i : Fin r => (1 - t) * (xs i : ℝ) + t * (xs' i : ℝ) :=
  fun _ _ hij => nonCrossing_linearInterp_lt hmin hxs hxs' ht0 ht1 hij

/-- Distinct grid sites of a 2D crossed-AOD comb with nonnegative row and column separation
`minSep` have squared Euclidean distance at least `minSep ^ 2`. -/
theorem grid_distSq_ge {r c : ℕ} {minSep : ℤ} {xs : Fin r → ℤ} {ys : Fin c → ℤ}
    (hmin : 0 ≤ minSep) (hxs : HasMinSep minSep xs) (hys : HasMinSep minSep ys)
    {p q : Fin r × Fin c} (hpq : p ≠ q) :
    minSep ^ 2 ≤ distSq (xs p.1, ys p.2) (xs q.1, ys q.2) := by
  unfold distSq
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    rcases lt_or_gt_of_ne h2 with hlt | hlt
    · have hy := hys p.2 q.2 hlt
      nlinarith
    · have hy := hys q.2 p.2 hlt
      nlinarith
  · rcases lt_or_gt_of_ne h1 with hlt | hlt
    · have hx := hxs p.1 q.1 hlt
      nlinarith
    · have hx := hxs q.1 p.1 hlt
      nlinarith

/-- **2D AOD grid injectivity**: if both row and column combs satisfy `HasMinSep minSep` with
`0 < minSep`, then the 2D grid map `(i, j) ↦ (xs i, ys j)` is injective. -/
theorem grid_injective {r c : ℕ} {minSep : ℤ} {xs : Fin r → ℤ} {ys : Fin c → ℤ}
    (hmin : 0 < minSep) (hxs : HasMinSep minSep xs) (hys : HasMinSep minSep ys) :
    Function.Injective fun p : Fin r × Fin c => (xs p.1, ys p.2) := by
  intro p q h
  dsimp only at h
  by_contra hpq
  have hge := grid_distSq_ge (le_of_lt hmin) hxs hys hpq
  rw [h, distSq_self] at hge
  nlinarith

/-- During a simultaneous 2D crossed-AOD linear move between grids with separation `minSep ≥ 0`,
distinct atoms maintain squared Euclidean distance at least `minSep ^ 2` at every time
`t ∈ [0, 1]`. -/
theorem nonCrossing_grid_distSq_ge {r c : ℕ} {minSep : ℤ}
    {xs xs' : Fin r → ℤ} {ys ys' : Fin c → ℤ}
    (hmin : 0 ≤ minSep) (hxs : HasMinSep minSep xs) (hxs' : HasMinSep minSep xs')
    (hys : HasMinSep minSep ys) (hys' : HasMinSep minSep ys')
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) {p q : Fin r × Fin c} (hpq : p ≠ q) :
    (minSep : ℝ) ^ 2 ≤
      (((1 - t) * (xs p.1 : ℝ) + t * (xs' p.1 : ℝ)) -
        ((1 - t) * (xs q.1 : ℝ) + t * (xs' q.1 : ℝ))) ^ 2 +
      (((1 - t) * (ys p.2 : ℝ) + t * (ys' p.2 : ℝ)) -
        ((1 - t) * (ys q.2 : ℝ) + t * (ys' q.2 : ℝ))) ^ 2 := by
  have hminR : (0 : ℝ) ≤ (minSep : ℝ) := by exact_mod_cast hmin
  by_cases h1 : p.1 = q.1
  · have h2 : p.2 ≠ q.2 := fun h2 => hpq (Prod.ext h1 h2)
    rcases lt_or_gt_of_ne h2 with hlt | hlt
    · have hy := nonCrossing_linearInterp hys hys' ht0 ht1 hlt
      nlinarith
    · have hy := nonCrossing_linearInterp hys hys' ht0 ht1 hlt
      nlinarith
  · rcases lt_or_gt_of_ne h1 with hlt | hlt
    · have hx := nonCrossing_linearInterp hxs hxs' ht0 ht1 hlt
      nlinarith
    · have hx := nonCrossing_linearInterp hxs hxs' ht0 ht1 hlt
      nlinarith

/-! ### Part 2: Exact 1D AOD routing complexity and 2D product-matching realizability -/

/-- A permutation `π` of `Fin n` is order-preserving on a subset `S` when `π` is strictly
increasing on `S`. Such a subset can be shuttled simultaneously in a single non-crossing 1D AOD
move (Constantinides et al., `2411.05061v1`, Def. S7). -/
def IsOrderPreservingOn {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j

instance {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsOrderPreservingOn π S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, ∀ j ∈ S, i < j → π i < π j))

/-- A permutation `π` admits a `k`-move parallel 1D AOD routing schedule when `Fin n` can be
partitioned into `k` subsets on each of which `π` is order-preserving (Constantinides et al.,
`2411.05061v1`, Def. S7). -/
def IsIncreasingCover {n : ℕ} (π : Equiv.Perm (Fin n)) (k : ℕ) : Prop :=
  ∃ c : Fin n → Fin k, ∀ a : Fin k, IsOrderPreservingOn π (Finset.univ.filter fun i => c i = a)

/-- Increasing covers are monotone in the number of moves `k`. -/
theorem IsIncreasingCover.mono {n k l : ℕ} {π : Equiv.Perm (Fin n)} (hkl : k ≤ l)
    (h : IsIncreasingCover π k) : IsIncreasingCover π l := by
  obtain ⟨c, hc⟩ := h
  refine ⟨fun i => Fin.castLE hkl (c i), fun a i hi j hj hij => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hcij : c i = c j := Fin.castLE_injective hkl (hi.trans hj.symm)
  exact hc (c i) i (by simp) j (by simp [hcij]) hij

/-- A subset `S ⊆ Fin n` forms a decreasing subsequence of `π` when `i < j` in `S` implies
`π j < π i` (every pair of atoms in `S` must invert relative order). -/
def IsDecreasingSeq {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, i < j → π j < π i

instance {n : ℕ} (π : Equiv.Perm (Fin n)) (S : Finset (Fin n)) :
    Decidable (IsDecreasingSeq π S) :=
  inferInstanceAs (Decidable (∀ i ∈ S, ∀ j ∈ S, i < j → π j < π i))

theorem isDecreasingSeq_empty {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsDecreasingSeq π ∅ :=
  fun _ hi => (Finset.notMem_empty _ hi).elim

theorem isDecreasingSeq_singleton {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    IsDecreasingSeq π {i} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) (ne_of_lt hab)

/-- Length of the longest decreasing subsequence of a permutation `π : Equiv.Perm (Fin n)`. -/
def lds {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (Finset.univ.filter (IsDecreasingSeq π)).sup Finset.card

/-- Every decreasing subsequence has cardinality at most `lds π`. -/
theorem card_le_lds {n : ℕ} {π : Equiv.Perm (Fin n)} {S : Finset (Fin n)}
    (hS : IsDecreasingSeq π S) : S.card ≤ lds π :=
  Finset.le_sup (f := Finset.card) (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩)

/-- There exists a decreasing subsequence of `π` attaining cardinality `lds π`. -/
theorem exists_isDecreasingSeq_card_eq_lds {n : ℕ} (π : Equiv.Perm (Fin n)) :
    ∃ S : Finset (Fin n), IsDecreasingSeq π S ∧ S.card = lds π := by
  have hne : (Finset.univ.filter (IsDecreasingSeq π)).Nonempty :=
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ ∅, isDecreasingSeq_empty π⟩⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup _ hne Finset.card
  exact ⟨S, (Finset.mem_filter.mp hS).2, hcard.symm⟩

/-- The longest decreasing subsequence has length at most `n`. -/
theorem lds_le_card {n : ℕ} (π : Equiv.Perm (Fin n)) : lds π ≤ n := by
  unfold lds
  refine Finset.sup_le fun S _ => ?_
  exact (Finset.card_le_univ S).trans (by simp)

/-- For `n > 0`, every permutation has a decreasing subsequence of length at least `1`. -/
theorem lds_pos_of_pos {n : ℕ} (π : Equiv.Perm (Fin n)) (hn : 0 < n) : 0 < lds π := by
  have h1 : ({⟨0, hn⟩} : Finset (Fin n)).card ≤ lds π :=
    card_le_lds (isDecreasingSeq_singleton π ⟨0, hn⟩)
  simp only [Finset.card_singleton] at h1
  omega

/-- **1D AOD routing lower bound** (Constantinides et al., `2411.05061v1`, Theorem S1): any
partition of `Fin n` into `k` order-preserving AOD moves requires `k ≥ lds π`, since any
decreasing subsequence meets each order-preserving class in at most one atom. -/
theorem lds_le_of_isIncreasingCover {n k : ℕ} {π : Equiv.Perm (Fin n)}
    (hcov : IsIncreasingCover π k) : lds π ≤ k := by
  obtain ⟨c, hc⟩ := hcov
  unfold lds
  refine Finset.sup_le fun S hS => ?_
  have hdec : IsDecreasingSeq π S := (Finset.mem_filter.mp hS).2
  have hinj : Set.InjOn c S := by
    intro i hi j hj hcij
    by_contra hij
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have h1 : π j < π i := hdec i hi j hj hlt
      have h2 : π i < π j :=
        hc (c i) i (by simp) j (by simp [hcij]) hlt
      exact lt_asymm h1 h2
    · have h1 : π i < π j := hdec j hj i hi hlt
      have h2 : π j < π i :=
        hc (c i) j (by simp [hcij]) i (by simp) hlt
      exact lt_asymm h1 h2
  calc S.card = (S.image c).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_univ _
    _ = k := by simp

/-- The length of the longest decreasing subsequence of `π` whose maximum element is `i`
(patience-sorting pile index, 1-based). -/
def ldsEndingAt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) : ℕ :=
  (Finset.univ.filter fun S : Finset (Fin n) =>
    IsDecreasingSeq π S ∧ i ∈ S ∧ ∀ j ∈ S, j ≤ i).sup Finset.card

private theorem one_le_ldsEndingAt {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    1 ≤ ldsEndingAt π i := by
  have hmem : ({i} : Finset (Fin n)) ∈ Finset.univ.filter fun S : Finset (Fin n) =>
      IsDecreasingSeq π S ∧ i ∈ S ∧ ∀ j ∈ S, j ≤ i := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, isDecreasingSeq_singleton π i,
      Finset.mem_singleton_self i, fun j hj => le_of_eq (Finset.mem_singleton.mp hj)⟩
  have hle : ({i} : Finset (Fin n)).card ≤ ldsEndingAt π i :=
    Finset.le_sup (f := Finset.card) hmem
  simpa only [Finset.card_singleton] using hle

private theorem ldsEndingAt_le_lds {n : ℕ} (π : Equiv.Perm (Fin n)) (i : Fin n) :
    ldsEndingAt π i ≤ lds π :=
  Finset.sup_mono fun S hS =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩

private theorem ldsEndingAt_lt_of_inversion {n : ℕ} (π : Equiv.Perm (Fin n)) {i j : Fin n}
    (hij : i < j) (hinv : π j < π i) : ldsEndingAt π i < ldsEndingAt π j := by
  let F := Finset.univ.filter fun S : Finset (Fin n) =>
    IsDecreasingSeq π S ∧ i ∈ S ∧ ∀ a ∈ S, a ≤ i
  have hne : F.Nonempty := ⟨{i}, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    isDecreasingSeq_singleton π i, Finset.mem_singleton_self i,
    fun a ha => le_of_eq (Finset.mem_singleton.mp ha)⟩⟩
  obtain ⟨S, hS, hcard⟩ := Finset.exists_mem_eq_sup F hne Finset.card
  obtain ⟨hdec, hiS, hle⟩ := (Finset.mem_filter.mp hS).2
  have hjS : j ∉ S := fun hj => not_lt_of_ge (hle j hj) hij
  have hmem : insert j S ∈ Finset.univ.filter fun T : Finset (Fin n) =>
      IsDecreasingSeq π T ∧ j ∈ T ∧ ∀ a ∈ T, a ≤ j := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, Finset.mem_insert_self j S, ?_⟩
    · intro a ha b hb hab
      rcases Finset.mem_insert.mp ha with rfl | haS <;>
        rcases Finset.mem_insert.mp hb with rfl | hbS
      · exact absurd hab (lt_irrefl _)
      · exact absurd (lt_of_lt_of_le hab (hle b hbS)) (lt_asymm hij)
      · rcases lt_or_eq_of_le (hle a haS) with hai | rfl
        · exact lt_trans hinv (hdec a haS i hiS hai)
        · exact hinv
      · exact hdec a haS b hbS hab
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | haS
      · exact le_rfl
      · exact le_trans (hle a haS) (le_of_lt hij)
  have hle_j : (insert j S).card ≤ ldsEndingAt π j :=
    Finset.le_sup (f := Finset.card) hmem
  rw [Finset.card_insert_of_notMem hjS] at hle_j
  have hEq : ldsEndingAt π i = S.card := hcard
  omega

/-- **Exact 1D AOD routing achievability (Mirsky / patience sorting)** (Constantinides et al.,
`2411.05061v1`, Theorems S2–S3): every permutation `π : Equiv.Perm (Fin n)` can be routed in
exactly `lds π` parallel non-crossing 1D AOD moves. -/
theorem isIncreasingCover_lds {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIncreasingCover π (lds π) := by
  let c : Fin n → Fin (lds π) := fun i =>
    ⟨ldsEndingAt π i - 1, by
      have h1 := one_le_ldsEndingAt π i
      have h2 := ldsEndingAt_le_lds π i
      omega⟩
  refine ⟨c, fun a i hi j hj hij => ?_⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
  have hval : ldsEndingAt π i - 1 = ldsEndingAt π j - 1 :=
    congrArg Fin.val (hi.trans hj.symm)
  have h1i := one_le_ldsEndingAt π i
  have h1j := one_le_ldsEndingAt π j
  have heq : ldsEndingAt π i = ldsEndingAt π j := by omega
  rcases lt_or_gt_of_ne (π.injective.ne (ne_of_lt hij)) with hlt | hgt
  · exact hlt
  · exact absurd (ldsEndingAt_lt_of_inversion π hij hgt) (by omega)

/-- **Exact 1D AOD routing characterization** (Constantinides et al., `2411.05061v1`,
Theorems S1–S3): a permutation `π` of `n` atoms can be routed in `k` parallel non-crossing 1D AOD
moves if and only if `lds π ≤ k`. -/
theorem isIncreasingCover_iff {n k : ℕ} (π : Equiv.Perm (Fin n)) :
    IsIncreasingCover π k ↔ lds π ≤ k :=
  ⟨lds_le_of_isIncreasingCover, fun h => (isIncreasingCover_lds π).mono h⟩

/-- Reversing `n` atoms in 1D has longest decreasing subsequence length `n` (worst-case `n`
sequential AOD moves). -/
theorem lds_rev (n : ℕ) : lds (Fin.revPerm : Equiv.Perm (Fin n)) = n := by
  refine le_antisymm (lds_le_card _) ?_
  have hdec : IsDecreasingSeq (Fin.revPerm : Equiv.Perm (Fin n)) Finset.univ := by
    intro i _ j _ hij
    exact Fin.rev_lt_rev.mpr hij
  simpa using card_le_lds hdec

/-- Reversing `n` atoms in 1D requires at least `n` parallel non-crossing AOD moves. -/
theorem isIncreasingCover_rev_iff (n k : ℕ) :
    IsIncreasingCover (Fin.revPerm : Equiv.Perm (Fin n)) k ↔ n ≤ k := by
  rw [isIncreasingCover_iff, lds_rev]

/-- The identity permutation on `n > 0` atoms has `lds = 1` (executable in a single parallel move).
-/
theorem lds_one {n : ℕ} (hn : 0 < n) : lds (1 : Equiv.Perm (Fin n)) = 1 := by
  refine le_antisymm ?_ (lds_pos_of_pos 1 hn)
  refine lds_le_of_isIncreasingCover ⟨fun _ => ⟨0, Nat.zero_lt_one⟩, fun _ i _ j _ hij => hij⟩

/-- Forward and inverse 1D AOD routing have identical complexity: `lds π⁻¹ = lds π`. -/
theorem lds_inv {n : ℕ} (π : Equiv.Perm (Fin n)) : lds π⁻¹ = lds π := by
  have hle : ∀ σ : Equiv.Perm (Fin n), lds σ ≤ lds σ⁻¹ := fun σ => by
    obtain ⟨S, hS, hcard⟩ := exists_isDecreasingSeq_card_eq_lds σ
    have hdec : IsDecreasingSeq σ⁻¹ (S.image σ) := by
      intro a ha b hb hab
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      have hinv : ∀ x, σ⁻¹ (σ x) = x := σ.symm_apply_apply
      rw [hinv, hinv]
      rcases lt_or_gt_of_ne (fun hij => ne_of_lt hab (congrArg σ hij)) with hij | hji
      · exact absurd hab (lt_asymm (hS i hi j hj hij))
      · exact hji
    calc lds σ = S.card := hcard.symm
      _ = (S.image σ).card := (Finset.card_image_of_injective S σ.injective).symm
      _ ≤ lds σ⁻¹ := card_le_lds hdec
  exact le_antisymm (by simpa using hle π⁻¹) (hle π)

/-! #### 2D crossed-AOD product-matching realizability -/

/-- A 2D crossed-AOD move on a grid `Fin r × Fin c` maps `(i, j) ↦ (f i, g j)` via strictly
monotone row and column functions `f` and `g`. -/
def IsMonotoneProductMove {r c : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (φ : Fin r × Fin c → α × β) : Prop :=
  ∃ (f : Fin r → α) (g : Fin c → β), StrictMono f ∧ StrictMono g ∧ ∀ i j, φ (i, j) = (f i, g j)

/-- Every 2D monotone product move is injective. -/
theorem IsMonotoneProductMove.injective {r c : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {φ : Fin r × Fin c → α × β} (hφ : IsMonotoneProductMove φ) : Function.Injective φ := by
  obtain ⟨f, g, hf, hg, heq⟩ := hφ
  intro p q hpq
  rw [heq p.1 p.2, heq q.1 q.2] at hpq
  exact Prod.ext (hf.injective (congrArg Prod.fst hpq)) (hg.injective (congrArg Prod.snd hpq))

/-- Every 2D monotone product move maps rectangles `A ×ˢ B` to rectangles `A.image f ×ˢ B.image g`.
-/
theorem IsMonotoneProductMove.image_product {r c : ℕ} {α β : Type*}
    [Preorder α] [Preorder β] [DecidableEq α] [DecidableEq β]
    {φ : Fin r × Fin c → α × β} {f : Fin r → α} {g : Fin c → β}
    (heq : ∀ i j, φ (i, j) = (f i, g j)) (A : Finset (Fin r)) (B : Finset (Fin c)) :
    (A ×ˢ B).image φ = A.image f ×ˢ B.image g := by
  ext ⟨x, y⟩
  simp only [Finset.mem_image, Finset.mem_product, Prod.exists]
  constructor
  · rintro ⟨i, j, ⟨hi, hj⟩, hxy⟩
    rw [heq i j, Prod.mk.injEq] at hxy
    exact ⟨⟨i, hi, hxy.1⟩, ⟨j, hj, hxy.2⟩⟩
  · rintro ⟨⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    exact ⟨i, j, ⟨hi, hj⟩, heq i j⟩

/-- **2D crossed-AOD full-grid characterization**: for a nonempty grid (`0 < r` and `0 < c`), a
map `φ : Fin r × Fin c → α × β` is realizable by a single 2D crossed-AOD move if and only if it
preserves rows, preserves columns, and is strictly increasing in both coordinates. -/
theorem isMonotoneProductMove_iff {r c : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (hr : 0 < r) (hc : 0 < c) (φ : Fin r × Fin c → α × β) :
    IsMonotoneProductMove φ ↔
      (∀ i j₁ j₂, (φ (i, j₁)).1 = (φ (i, j₂)).1) ∧
      (∀ i₁ i₂ j, (φ (i₁, j)).2 = (φ (i₂, j)).2) ∧
      (∀ i₁ i₂ j, i₁ < i₂ → (φ (i₁, j)).1 < (φ (i₂, j)).1) ∧
      (∀ i j₁ j₂, j₁ < j₂ → (φ (i, j₁)).2 < (φ (i, j₂)).2) := by
  constructor
  · rintro ⟨f, g, hf, hg, heq⟩
    refine ⟨fun i j₁ j₂ => ?_, fun i₁ i₂ j => ?_, fun i₁ i₂ j hij => ?_, fun i j₁ j₂ hij => ?_⟩
    · simp [heq]
    · simp [heq]
    · simpa [heq] using hf hij
    · simpa [heq] using hg hij
  · rintro ⟨hrow, hcol, hrmono, hcmono⟩
    let i₀ : Fin r := ⟨0, hr⟩
    let j₀ : Fin c := ⟨0, hc⟩
    refine ⟨fun i => (φ (i, j₀)).1, fun j => (φ (i₀, j)).2,
      fun i₁ i₂ hij => hrmono i₁ i₂ j₀ hij, fun j₁ j₂ hij => hcmono i₀ j₁ j₂ hij, fun i j => ?_⟩
    exact Prod.ext (hrow i j j₀) (hcol i i₀ j)

/-- A 2D crossed-AOD move restricted to a subset `S` of atoms activates only the occupied row and
column AOD tones, mapping each `(i, j) ∈ S` to `(f i, g j)` with strictly monotone `f` and `g`. -/
def IsMonotoneProductMoveOn {r c : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (S : Finset (Fin r × Fin c)) (φ : Fin r × Fin c → α × β) : Prop :=
  ∃ (f : {i : Fin r // i ∈ S.image Prod.fst} → α)
    (g : {j : Fin c // j ∈ S.image Prod.snd} → β),
    StrictMono f ∧ StrictMono g ∧
    ∀ (p : Fin r × Fin c) (hp : p ∈ S),
      φ p = (f ⟨p.1, Finset.mem_image_of_mem _ hp⟩, g ⟨p.2, Finset.mem_image_of_mem _ hp⟩)

/-- Every 2D crossed-AOD move on a subset `S` is injective on `S` (hence a bijection onto its
image). -/
theorem IsMonotoneProductMoveOn.injOn {r c : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    {S : Finset (Fin r × Fin c)} {φ : Fin r × Fin c → α × β}
    (hφ : IsMonotoneProductMoveOn S φ) : Set.InjOn φ S := by
  obtain ⟨f, g, hf, hg, heq⟩ := hφ
  intro p hp q hq hpq
  rw [heq p hp, heq q hq] at hpq
  have h1 : p.1 = q.1 := congrArg Subtype.val (hf.injective (congrArg Prod.fst hpq))
  have h2 : p.2 = q.2 := congrArg Subtype.val (hg.injective (congrArg Prod.snd hpq))
  exact Prod.ext h1 h2

/-- **2D crossed-AOD subset realizability**: a single 2D crossed-AOD move realizes `φ` on a subset
`S` of grid sites if and only if `φ` preserves row/column alignment and strictly preserves both
row and column order on `S`. -/
theorem isMonotoneProductMoveOn_iff {r c : ℕ} {α β : Type*} [Preorder α] [Preorder β]
    (S : Finset (Fin r × Fin c)) (φ : Fin r × Fin c → α × β) :
    IsMonotoneProductMoveOn S φ ↔
      (∀ p ∈ S, ∀ q ∈ S, p.1 = q.1 → (φ p).1 = (φ q).1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.2 = q.2 → (φ p).2 = (φ q).2) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.1 < q.1 → (φ p).1 < (φ q).1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p.2 < q.2 → (φ p).2 < (φ q).2) := by
  classical
  constructor
  · rintro ⟨f, g, hf, hg, heq⟩
    refine ⟨fun p hp q hq h1 => ?_, fun p hp q hq h2 => ?_,
      fun p hp q hq h1 => ?_, fun p hp q hq h2 => ?_⟩
    · rw [heq p hp, heq q hq]
      dsimp only
      congr 1
      exact Subtype.ext h1
    · rw [heq p hp, heq q hq]
      dsimp only
      congr 1
      exact Subtype.ext h2
    · rw [heq p hp, heq q hq]
      exact hf h1
    · rw [heq p hp, heq q hq]
      exact hg h2
  · rintro ⟨hrow, hcol, hrmono, hcmono⟩
    let rowWit : ∀ i : {i : Fin r // i ∈ S.image Prod.fst},
        {p : Fin r × Fin c // p ∈ S ∧ p.1 = i.val} := fun i =>
      have h : ∃ p, p ∈ S ∧ p.1 = i.val := Finset.mem_image.mp i.property
      ⟨Classical.choose h, Classical.choose_spec h⟩
    let colWit : ∀ j : {j : Fin c // j ∈ S.image Prod.snd},
        {p : Fin r × Fin c // p ∈ S ∧ p.2 = j.val} := fun j =>
      have h : ∃ p, p ∈ S ∧ p.2 = j.val := Finset.mem_image.mp j.property
      ⟨Classical.choose h, Classical.choose_spec h⟩
    refine ⟨fun i => (φ (rowWit i).val).1, fun j => (φ (colWit j).val).2, ?_, ?_, fun p hp => ?_⟩
    · intro i₁ i₂ hij
      exact hrmono _ (rowWit i₁).property.1 _ (rowWit i₂).property.1
        (by rw [(rowWit i₁).property.2, (rowWit i₂).property.2]; exact hij)
    · intro j₁ j₂ hij
      exact hcmono _ (colWit j₁).property.1 _ (colWit j₂).property.1
        (by rw [(colWit j₁).property.2, (colWit j₂).property.2]; exact hij)
    · exact Prod.ext
        (hrow p hp _ (rowWit ⟨p.1, Finset.mem_image_of_mem _ hp⟩).property.1
          (rowWit ⟨p.1, Finset.mem_image_of_mem _ hp⟩).property.2.symm)
        (hcol p hp _ (colWit ⟨p.2, Finset.mem_image_of_mem _ hp⟩).property.1
          (colWit ⟨p.2, Finset.mem_image_of_mem _ hp⟩).property.2.symm)

/-- On a same-size grid `Fin r × Fin c → Fin r × Fin c`, the only total 2D monotone product move is
the identity. -/
theorem IsMonotoneProductMove.eq_id_of_same_grid {r c : ℕ}
    {φ : Fin r × Fin c → Fin r × Fin c} (hφ : IsMonotoneProductMove φ) : φ = id := by
  obtain ⟨f, g, hf, hg, heq⟩ := hφ
  have hfin : ∀ {m : ℕ} (u : Fin m → Fin m), StrictMono u → u = id := fun {m} u hu => by
    cases m with
    | zero =>
      funext i
      exact Fin.elim0 i
    | succ m =>
      have hge : ∀ i : Fin (m + 1), i.val ≤ (u i).val := fun i => by
        induction i using Fin.induction with
        | zero => exact Nat.zero_le _
        | succ k ih =>
          have hlt : (u k.castSucc).val < (u k.succ).val := hu Fin.castSucc_lt_succ
          simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
          omega
      have hle : ∀ i : Fin (m + 1), (u i).val ≤ i.val := fun i => by
        induction i using Fin.reverseInduction with
        | last => exact Nat.le_pred_of_lt (u (Fin.last _)).isLt
        | cast k ih =>
          have hlt : (u k.castSucc).val < (u k.succ).val := hu Fin.castSucc_lt_succ
          simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
          omega
      funext i
      exact Fin.ext (le_antisymm (hle i) (hge i))
  have hf' := hfin f hf
  have hg' := hfin g hg
  funext ⟨i, j⟩
  simp [heq, hf', hg']

/-! ### Part 3: Global Rydberg CZ pulse exactness -/

section RydbergPhase

variable {Q : Type*}

/-- Phase factor `(-1)^{s(a) s(b)}` associated with an unordered pair `e = s(a, b) : Sym2 Q` on a
computational basis state `s : Q → F2`. -/
def czPhase (e : Sym2 Q) (s : Q → F2) : ℂ :=
  Sym2.lift ⟨fun a b => (-1 : ℂ) ^ ((s a).val * (s b).val),
    fun a b => by simp only [mul_comm]⟩ e

@[simp] theorem czPhase_mk (a b : Q) (s : Q → F2) :
    czPhase s(a, b) s = (-1 : ℂ) ^ ((s a).val * (s b).val) := rfl

private theorem czPhase_mul_self (e : Sym2 Q) (s : Q → F2) :
    czPhase e s * czPhase e s = 1 := by
  induction e using Sym2.ind with
  | _ a b =>
    simp only [czPhase_mk, ← mul_pow, neg_mul_neg, one_mul, one_pow]

private theorem star_czPhase (e : Sym2 Q) (s : Q → F2) :
    star (czPhase e s) = czPhase e s := by
  induction e using Sym2.ind with
  | _ a b =>
    simp [czPhase_mk]

private theorem isSupportedOn_diagonal [Fintype Q] {d : (Q → F2) → ℂ} {T : Finset Q}
    (hd : ∀ σ τ : Q → F2, (∀ v ∈ T, σ v = τ v) → d σ = d τ) :
    (Matrix.diagonal d).IsSupportedOn T := by
  classical
  refine ⟨fun σ τ ⟨v, _, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · exact Matrix.diagonal_apply_ne d (fun h => hne (congrFun h v))
  · have hiff : σ = τ ↔ σ' = τ' := by
      constructor
      · intro h
        funext v
        by_cases hv : v ∈ T
        · rw [← h1 v hv, ← h2 v hv, h]
        · exact h4 v hv
      · intro h
        funext v
        by_cases hv : v ∈ T
        · rw [h1 v hv, h2 v hv, h]
        · exact h3 v hv
    by_cases hst : σ = τ
    · have hst' : σ' = τ' := hiff.mp hst
      rw [hst, hst', Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq]
      exact hd τ τ' h2
    · have hst' : σ' ≠ τ' := mt hiff.mpr hst
      rw [Matrix.diagonal_apply_ne d hst, Matrix.diagonal_apply_ne d hst']

end RydbergPhase

section RydbergHelpers

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
/-- `Clifford.cz` is symmetric in its two qubit arguments. -/
private theorem cz_comm (a b : Q) : Clifford.cz a b = Clifford.cz b a := by
  unfold Clifford.cz
  congr 1
  funext s
  rw [mul_comm]

omit [Fintype Q] in
private theorem czFun_z_eq {a b : Q} (hab : a ≠ b) (P : Pauli Q) (i : Q) :
    (Pauli.czFun a b P).z i =
      P.z i + (if i = a then P.x b else 0) + (if i = b then P.x a else 0) := by
  by_cases ha : i = a <;> by_cases hb : i = b <;>
    simp [Pauli.czFun, ha, hb, hab, hab.symm]

/-- `PauliAut.cz` is symmetric in its two qubit arguments. -/
private theorem pauliAut_cz_comm {a b : Q} (h : a ≠ b) :
    PauliAut.cz a b h = PauliAut.cz b a h.symm := by
  refine PauliAut.ext fun P => ?_
  ext i
  · rfl
  · simp only [PauliAut.cz_apply, czFun_z_eq h, czFun_z_eq h.symm]
    ring
  · simp [Pauli.czFun, mul_comm]

/-- The controlled-`Z` matrix indexed by an unordered pair `e : Sym2 Q`. -/
def czOfSym2 (e : Sym2 Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  Sym2.lift ⟨Clifford.cz, fun a b => cz_comm a b⟩ e

omit [DecidableEq Q] in
@[simp] theorem czOfSym2_mk (a b : Q) : czOfSym2 s(a, b) = Clifford.cz a b := rfl

omit [DecidableEq Q] in
theorem czOfSym2_eq_diagonal (e : Sym2 Q) :
    czOfSym2 e = Matrix.diagonal (czPhase e) := by
  induction e using Sym2.ind with
  | _ a b => rfl

theorem czOfSym2_mem_unitaryGroup (e : Sym2 Q) :
    czOfSym2 e ∈ Matrix.unitaryGroup (Q → F2) ℂ := by
  induction e using Sym2.ind with
  | _ a b => exact Clifford.cz_mem_unitaryGroup a b

theorem commute_czOfSym2 (e₁ e₂ : Sym2 Q) : Commute (czOfSym2 e₁) (czOfSym2 e₂) := by
  change czOfSym2 e₁ * czOfSym2 e₂ = czOfSym2 e₂ * czOfSym2 e₁
  rw [czOfSym2_eq_diagonal, czOfSym2_eq_diagonal, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_mul_diagonal]
  congr 1
  funext s
  exact mul_comm _ _

/-- Any set of unordered pairs yields pairwise-commuting `czOfSym2` matrices. -/
theorem pairwise_commute_czOfSym2 (S : Finset (Sym2 Q)) :
    (S : Set (Sym2 Q)).Pairwise (Function.onFun Commute (czOfSym2 (Q := Q))) :=
  fun _ _ _ _ _ => commute_czOfSym2 _ _

/-- The controlled-`Z` Pauli automorphism indexed by an unordered pair `e : Sym2 Q` (defined as the
identity on diagonal elements `s(a, a)`). -/
def czAutOfSym2 (e : Sym2 Q) : PauliAut Q :=
  Sym2.lift
    ⟨fun a b => if h : a = b then 1 else PauliAut.cz a b h,
      fun a b => by
        by_cases h : a = b
        · subst h; simp
        · have h' : b ≠ a := Ne.symm h
          simp only [h, h', ↓reduceDIte]
          exact pauliAut_cz_comm h⟩ e

theorem czAutOfSym2_mk_of_ne {a b : Q} (h : a ≠ b) :
    czAutOfSym2 s(a, b) = PauliAut.cz a b h := by
  change (if h' : a = b then 1 else PauliAut.cz a b h') = PauliAut.cz a b h
  simp [h]

theorem czAutOfSym2_x (e : Sym2 Q) (P : Pauli Q) : (czAutOfSym2 e P).x = P.x := by
  induction e using Sym2.ind with
  | _ a b =>
    by_cases h : a = b
    · subst h
      change ((if h' : a = a then (1 : PauliAut Q) else PauliAut.cz a a h') P).x = P.x
      simp
    · rw [czAutOfSym2_mk_of_ne h]
      rfl

theorem commute_czAutOfSym2 (e₁ e₂ : Sym2 Q) : Commute (czAutOfSym2 e₁) (czAutOfSym2 e₂) := by
  have hcz : ∀ (a b c d : Q) (hab : a ≠ b) (hcd : c ≠ d),
      Commute (PauliAut.cz a b hab) (PauliAut.cz c d hcd) := fun a b c d hab hcd => by
    refine PauliAut.ext fun P => ?_
    ext i
    · rfl
    · simp only [PauliAut.mul_apply, PauliAut.cz_apply, czFun_z_eq hab, czFun_z_eq hcd,
        show (Pauli.czFun c d P).x = P.x from rfl, show (Pauli.czFun a b P).x = P.x from rfl]
      ring
    · simp only [PauliAut.mul_apply, PauliAut.cz_apply, Pauli.czFun]
      ring
  induction e₁ using Sym2.ind with
  | _ a b =>
    induction e₂ using Sym2.ind with
    | _ c d =>
      by_cases hab : a = b
      · subst hab
        have h1 : czAutOfSym2 s(a, a) = 1 := by
          change (if h' : a = a then (1 : PauliAut Q) else PauliAut.cz a a h') = 1
          simp
        rw [h1]
        exact Commute.one_left _
      · by_cases hcd : c = d
        · subst hcd
          have h2 : czAutOfSym2 s(c, c) = 1 := by
            change (if h' : c = c then (1 : PauliAut Q) else PauliAut.cz c c h') = 1
            simp
          rw [h2]
          exact Commute.one_right _
        · rw [czAutOfSym2_mk_of_ne hab, czAutOfSym2_mk_of_ne hcd]
          exact hcz a b c d hab hcd

/-- Any set of unordered pairs yields pairwise-commuting `czAutOfSym2` automorphisms. -/
theorem pairwise_commute_czAutOfSym2 (S : Finset (Sym2 Q)) :
    (S : Set (Sym2 Q)).Pairwise (Function.onFun Commute (czAutOfSym2 (Q := Q))) :=
  fun _ _ _ _ _ => commute_czAutOfSym2 _ _

theorem czOfSym2_mul_toMatrix {e : Sym2 Q} (he : ¬ e.IsDiag) (P : Pauli Q) :
    czOfSym2 e * Pauli.toMatrix P = Pauli.toMatrix (czAutOfSym2 e P) * czOfSym2 e := by
  induction e using Sym2.ind with
  | _ a b =>
    have hab : a ≠ b := fun h => he (Sym2.mk_isDiag_iff.mpr h)
    rw [czOfSym2_mk, czAutOfSym2_mk_of_ne hab]
    exact Clifford.cz_mul_toMatrix a b hab P

private theorem noncommProd_czOfSym2_eq_diagonal (S : Finset (Sym2 Q)) :
    S.noncommProd czOfSym2 (pairwise_commute_czOfSym2 S) =
      Matrix.diagonal fun s => ∏ e ∈ S, czPhase e s := by
  induction S using Finset.induction with
  | empty =>
    rw [Finset.noncommProd_empty]
    simp [Matrix.diagonal_one]
  | insert e S he ih =>
    rw [Finset.noncommProd_insert_of_notMem S e _ _ he, ih, czOfSym2_eq_diagonal,
      Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    rw [Finset.prod_insert he]

private theorem noncommProd_czAutOfSym2_x (S : Finset (Sym2 Q)) (P : Pauli Q) :
    ((S.noncommProd czAutOfSym2 (pairwise_commute_czAutOfSym2 S)) P).x = P.x := by
  induction S using Finset.induction generalizing P with
  | empty => simp
  | insert e S he ih =>
    rw [Finset.noncommProd_insert_of_notMem S e _ _ he, PauliAut.mul_apply, czAutOfSym2_x, ih]

private theorem noncommProd_czAutOfSym2_z_of_notMem {S : Finset (Sym2 Q)} {q : Q}
    (hq : ∀ e ∈ S, q ∉ e) (P : Pauli Q) :
    ((S.noncommProd czAutOfSym2 (pairwise_commute_czAutOfSym2 S)) P).z q = P.z q := by
  induction S using Finset.induction generalizing P with
  | empty => simp
  | insert e S he ih =>
    rw [Finset.noncommProd_insert_of_notMem S e _ _ he, PauliAut.mul_apply]
    have hqe : q ∉ e := hq e (Finset.mem_insert_self e S)
    have hqS : ∀ e' ∈ S, q ∉ e' := fun e' he' => hq e' (Finset.mem_insert_of_mem he')
    induction e using Sym2.ind with
    | _ a b =>
      have hqa : q ≠ a := fun h => hqe (h ▸ Sym2.mem_mk_left a b)
      have hqb : q ≠ b := fun h => hqe (h ▸ Sym2.mem_mk_right a b)
      by_cases hab : a = b
      · subst hab
        have h1 : czAutOfSym2 s(a, a) = 1 := by
          change (if h' : a = a then (1 : PauliAut Q) else PauliAut.cz a a h') = 1
          simp
        rw [h1, PauliAut.one_apply, ih hqS]
      · rw [czAutOfSym2_mk_of_ne hab, PauliAut.cz_apply]
        simp [Pauli.czFun, hqa, hqb, ih hqS]

private theorem noncommProd_czAutOfSym2_eq_self {S : Finset (Sym2 Q)} {P : Pauli Q}
    (hP : ∀ e ∈ S, ∀ a b, e = s(a, b) → P.x a = 0 ∧ P.x b = 0) :
    (S.noncommProd czAutOfSym2 (pairwise_commute_czAutOfSym2 S)) P = P := by
  induction S using Finset.induction with
  | empty => simp
  | insert e S he ih =>
    rw [Finset.noncommProd_insert_of_notMem S e _ _ he, PauliAut.mul_apply,
      ih (fun e' he' => hP e' (Finset.mem_insert_of_mem he'))]
    induction e using Sym2.ind with
    | _ a b =>
      obtain ⟨ha, hb⟩ := hP s(a, b) (Finset.mem_insert_self _ S) a b rfl
      by_cases hab : a = b
      · subst hab
        have h1 : czAutOfSym2 s(a, a) = 1 := by
          change (if h' : a = a then (1 : PauliAut Q) else PauliAut.cz a a h') = 1
          simp
        rw [h1, PauliAut.one_apply]
      · rw [czAutOfSym2_mk_of_ne hab]
        exact PauliAut.cz_apply_of_eq_zero a b hab ha hb

end RydbergHelpers

/-- A valid neutral-atom placement for executing a global Rydberg controlled-`Z` pulse
(Tan et al., `2306.03487v5`, Implications 8–10):
* `pairs` is a matching (non-diagonal, pairwise disjoint unordered pairs of qubits),
* every paired pair lies within the squared Rydberg blockade radius `rGate2`,
* every unpaired pair of distinct qubits lies strictly outside the squared safety radius
  `rSafe2 ≥ rGate2`. -/
structure RydbergConfig (Q : Type*) [Fintype Q] [DecidableEq Q] where
  /-- 2D lattice coordinates of each atom. -/
  pos : Q → Point
  /-- Squared Rydberg blockade gate radius. -/
  rGate2 : ℤ
  /-- Squared safety separation radius for non-interacting pairs. -/
  rSafe2 : ℤ
  /-- The safety radius is at least the blockade gate radius. -/
  hRad : rGate2 ≤ rSafe2
  /-- Intended entangling CZ gate pairs. -/
  pairs : Finset (Sym2 Q)
  /-- No pair is a self-loop. -/
  no_diag : ∀ e ∈ pairs, ¬ e.IsDiag
  /-- Every atom participates in at most one gate pair (matching constraint). -/
  disjoint_pairs : ∀ e₁ ∈ pairs, ∀ e₂ ∈ pairs, e₁ ≠ e₂ → ∀ q, ¬ (q ∈ e₁ ∧ q ∈ e₂)
  /-- Paired atoms lie within the blockade gate radius. -/
  gate_dist : ∀ a b, s(a, b) ∈ pairs → distSq (pos a) (pos b) ≤ rGate2
  /-- Distinct unpaired atoms lie strictly outside the safety radius. -/
  safe_dist : ∀ a b, a ≠ b → s(a, b) ∉ pairs → rSafe2 < distSq (pos a) (pos b)

namespace RydbergConfig

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- Paired qubits are distinct. -/
theorem ne_of_mem_pairs (cfg : RydbergConfig Q) {a b : Q} (h : s(a, b) ∈ cfg.pairs) : a ≠ b :=
  fun hab => cfg.no_diag _ h (Sym2.mk_isDiag_iff.mpr hab)

/-- The physical Rydberg blockade interaction graph: two distinct atoms interact if and only if
their squared Euclidean distance is at most `cfg.rGate2`. -/
def blockadeGraph (cfg : RydbergConfig Q) : SimpleGraph Q where
  Adj a b := a ≠ b ∧ distSq (cfg.pos a) (cfg.pos b) ≤ cfg.rGate2
  symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [distSq_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (cfg : RydbergConfig Q) : DecidableRel cfg.blockadeGraph.Adj :=
  fun a b => inferInstanceAs (Decidable (a ≠ b ∧ distSq (cfg.pos a) (cfg.pos b) ≤ cfg.rGate2))

/-- Two atoms are adjacent in the Rydberg blockade graph if and only if they form an intended gate
pair (zero unintended crosstalk edges). -/
theorem blockadeGraph_adj_iff (cfg : RydbergConfig Q) (a b : Q) :
    cfg.blockadeGraph.Adj a b ↔ s(a, b) ∈ cfg.pairs := by
  constructor
  · rintro ⟨hne, hdist⟩
    by_contra hnot
    have hsafe := cfg.safe_dist a b hne hnot
    linarith [cfg.hRad]
  · intro h
    exact ⟨cfg.ne_of_mem_pairs h, cfg.gate_dist a b h⟩

/-- **Zero-crosstalk Rydberg blockade graph theorem** (Tan et al., `2306.03487v5`, Impl. 8–10):
the edge set of the physical blockade interaction graph equals `cfg.pairs` exactly. -/
theorem blockadeGraph_eq_pairs (cfg : RydbergConfig Q) :
    cfg.blockadeGraph.edgeFinset = cfg.pairs := by
  ext e
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet]
    exact cfg.blockadeGraph_adj_iff a b

/-- Every atom in a valid Rydberg configuration has blockade degree at most `1`. -/
theorem blockadeGraph_degree_le_one (cfg : RydbergConfig Q) (q : Q) :
    cfg.blockadeGraph.degree q ≤ 1 := by
  rw [SimpleGraph.degree]
  refine Finset.card_le_one.mpr fun b₁ hb₁ b₂ hb₂ => ?_
  rw [SimpleGraph.mem_neighborFinset, cfg.blockadeGraph_adj_iff] at hb₁ hb₂
  have heq : s(q, b₁) = s(q, b₂) := by
    by_contra hne
    exact cfg.disjoint_pairs _ hb₁ _ hb₂ hne q ⟨Sym2.mem_mk_left q b₁, Sym2.mem_mk_left q b₂⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, h⟩ | ⟨hqb₂, _⟩
  · exact h
  · exact absurd hqb₂ (cfg.ne_of_mem_pairs hb₂)

/-- The Rydberg blockade interaction graph is a matching: its maximum degree is at most `1`. -/
theorem blockadeGraph_maxDegree_le_one (cfg : RydbergConfig Q) :
    cfg.blockadeGraph.maxDegree ≤ 1 :=
  SimpleGraph.maxDegree_le_of_forall_degree_le _ 1 fun q => cfg.blockadeGraph_degree_le_one q

/-- The matching involution `cfg.partner`: sends a paired atom `a` to its unique partner `b` with
`s(a, b) ∈ cfg.pairs`, and fixes every unpaired atom. -/
noncomputable def partner (cfg : RydbergConfig Q) (q : Q) : Q :=
  if h : ∃ b : Q, s(q, b) ∈ cfg.pairs then Classical.choose h else q

/-- If `s(a, b) ∈ cfg.pairs`, then `cfg.partner a = b`. -/
theorem partner_eq_of_mem_pairs (cfg : RydbergConfig Q) {a b : Q} (h : s(a, b) ∈ cfg.pairs) :
    cfg.partner a = b := by
  have hex : ∃ b' : Q, s(a, b') ∈ cfg.pairs := ⟨b, h⟩
  unfold partner
  rw [dite_eq_left hex]
  have hch : s(a, Classical.choose hex) ∈ cfg.pairs := Classical.choose_spec hex
  have heq : s(a, Classical.choose hex) = s(a, b) := by
    by_contra hne
    exact cfg.disjoint_pairs _ hch _ h hne a ⟨Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
  rcases Sym2.eq_iff.mp heq with ⟨_, hEq⟩ | ⟨hab, _⟩
  · exact hEq
  · exact absurd hab (cfg.ne_of_mem_pairs h)

/-- If `q` belongs to no pair in `cfg.pairs`, then `cfg.partner q = q`. -/
theorem partner_eq_self_of_unpaired (cfg : RydbergConfig Q) {q : Q}
    (hq : ∀ e ∈ cfg.pairs, q ∉ e) : cfg.partner q = q := by
  have hnot : ¬ ∃ b : Q, s(q, b) ∈ cfg.pairs := fun ⟨b, hb⟩ =>
    hq _ hb (Sym2.mem_mk_left q b)
  unfold partner
  rw [dite_eq_right hnot]

/-- `cfg.partner` is an involution on `Q`. -/
@[simp] theorem partner_partner (cfg : RydbergConfig Q) (q : Q) :
    cfg.partner (cfg.partner q) = q := by
  by_cases h : ∃ b : Q, s(q, b) ∈ cfg.pairs
  · obtain ⟨b, hb⟩ := h
    rw [cfg.partner_eq_of_mem_pairs hb, cfg.partner_eq_of_mem_pairs (Sym2.eq_swap ▸ hb)]
  · have hunp : ∀ e ∈ cfg.pairs, q ∉ e := fun e he hqe => by
      induction e using Sym2.ind with
      | _ a b =>
        rcases Sym2.mem_iff.mp hqe with rfl | rfl
        · exact h ⟨b, he⟩
        · exact h ⟨a, Sym2.eq_swap ▸ he⟩
    rw [cfg.partner_eq_self_of_unpaired hunp, cfg.partner_eq_self_of_unpaired hunp]

/-- `cfg.partner` is injective. -/
theorem partner_injective (cfg : RydbergConfig Q) : Function.Injective cfg.partner :=
  Function.Involutive.injective cfg.partner_partner

/-- The exact unitary matrix of the global Rydberg CZ pulse: the commuting product of
`Clifford.cz a b` over all intended pairs `s(a, b) ∈ cfg.pairs`. -/
def toMatrix (cfg : RydbergConfig Q) : Matrix (Q → F2) (Q → F2) ℂ :=
  cfg.pairs.noncommProd czOfSym2 (pairwise_commute_czOfSym2 cfg.pairs)

/-- The exact Pauli-group automorphism of the global Rydberg CZ pulse: the commuting product of
`PauliAut.cz a b` over all intended pairs `s(a, b) ∈ cfg.pairs`. -/
def toPauliAut (cfg : RydbergConfig Q) : PauliAut Q :=
  cfg.pairs.noncommProd czAutOfSym2 (pairwise_commute_czAutOfSym2 cfg.pairs)

/-- Explicit diagonal form of the global Rydberg CZ unitary. -/
theorem toMatrix_eq_diagonal (cfg : RydbergConfig Q) :
    cfg.toMatrix = Matrix.diagonal fun s => ∏ e ∈ cfg.pairs, czPhase e s :=
  noncommProd_czOfSym2_eq_diagonal cfg.pairs

/-- The global Rydberg CZ matrix is Hermitian. -/
theorem toMatrix_conjTranspose (cfg : RydbergConfig Q) : cfg.toMatrixᴴ = cfg.toMatrix := by
  rw [toMatrix_eq_diagonal, Matrix.diagonal_conjTranspose]
  congr 1
  funext s
  simp [star_prod, star_czPhase]

/-- The global Rydberg CZ matrix squares to the identity. -/
theorem toMatrix_mul_self (cfg : RydbergConfig Q) : cfg.toMatrix * cfg.toMatrix = 1 := by
  rw [toMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with s
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun e _ => czPhase_mul_self e s

/-- The global Rydberg CZ matrix is unitary. -/
theorem toMatrix_mem_unitaryGroup (cfg : RydbergConfig Q) :
    cfg.toMatrix ∈ Matrix.unitaryGroup (Q → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose, cfg.toMatrix_conjTranspose,
    cfg.toMatrix_mul_self]

/-- **Global Rydberg CZ conjugation law**: `cfg.toMatrix` intertwines every Pauli matrix `P` with
the matrix of `cfg.toPauliAut P`. -/
theorem toMatrix_mul_toMatrix (cfg : RydbergConfig Q) (P : Pauli Q) :
    cfg.toMatrix * Pauli.toMatrix P = Pauli.toMatrix (cfg.toPauliAut P) * cfg.toMatrix := by
  have aux : ∀ (S : Finset (Sym2 Q)), (∀ e ∈ S, ¬ e.IsDiag) → ∀ R : Pauli Q,
      S.noncommProd czOfSym2 (pairwise_commute_czOfSym2 S) * Pauli.toMatrix R =
        Pauli.toMatrix ((S.noncommProd czAutOfSym2 (pairwise_commute_czAutOfSym2 S)) R) *
          S.noncommProd czOfSym2 (pairwise_commute_czOfSym2 S) := by
    intro S hS
    induction S using Finset.induction with
    | empty =>
      intro R
      simp
    | insert e S he ih =>
      intro R
      rw [Finset.noncommProd_insert_of_notMem S e _ _ he,
        Finset.noncommProd_insert_of_notMem S e _ _ he, PauliAut.mul_apply, Matrix.mul_assoc,
        ih (fun e' he' => hS e' (Finset.mem_insert_of_mem he')) R, ← Matrix.mul_assoc,
        czOfSym2_mul_toMatrix (hS e (Finset.mem_insert_self e S)), Matrix.mul_assoc]
  exact aux cfg.pairs cfg.no_diag P

/-- The global Rydberg CZ unitary lies in the Clifford group `Clifford Q`. -/
theorem toMatrix_mem_clifford (cfg : RydbergConfig Q) :
    (⟨cfg.toMatrix, cfg.toMatrix_mem_unitaryGroup⟩ : Matrix.unitaryGroup (Q → F2) ℂ) ∈
      Clifford Q :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq cfg.toMatrix_mem_unitaryGroup cfg.toPauliAut
    cfg.toMatrix_mul_toMatrix).1

/-- As an element of `Clifford Q`, the global Rydberg CZ unitary acts on the Pauli group by
`cfg.toPauliAut`. -/
theorem conjAut_toMatrix (cfg : RydbergConfig Q) :
    Clifford.conjAut ⟨⟨cfg.toMatrix, cfg.toMatrix_mem_unitaryGroup⟩, cfg.toMatrix_mem_clifford⟩ =
      cfg.toPauliAut :=
  (Clifford.exists_conjAut_eq_of_forall_mul_eq cfg.toMatrix_mem_unitaryGroup cfg.toPauliAut
    cfg.toMatrix_mul_toMatrix).2

/-! #### Explicit Pauli action and transversal-CZ specialization -/

/-- The global Rydberg CZ pulse leaves the `X` component of every Pauli operator unchanged. -/
theorem toPauliAut_x (cfg : RydbergConfig Q) (P : Pauli Q) : (cfg.toPauliAut P).x = P.x :=
  noncommProd_czAutOfSym2_x cfg.pairs P

/-- On an unpaired atom `q`, the global Rydberg CZ pulse leaves the `Z` component of `P`
unchanged. -/
theorem toPauliAut_z_of_unpaired (cfg : RydbergConfig Q) {q : Q}
    (hq : ∀ e ∈ cfg.pairs, q ∉ e) (P : Pauli Q) : (cfg.toPauliAut P).z q = P.z q :=
  noncommProd_czAutOfSym2_z_of_notMem hq P

/-- On a paired atom `a` with partner `b` (`s(a, b) ∈ cfg.pairs`), the global Rydberg CZ pulse
adds `P.x b` to `P.z a`. -/
theorem toPauliAut_z_of_mem_pairs (cfg : RydbergConfig Q) {a b : Q}
    (h : s(a, b) ∈ cfg.pairs) (P : Pauli Q) : (cfg.toPauliAut P).z a = P.z a + P.x b := by
  have hab : a ≠ b := cfg.ne_of_mem_pairs h
  have hsplit : cfg.toPauliAut =
      czAutOfSym2 s(a, b) *
        (cfg.pairs.erase s(a, b)).noncommProd czAutOfSym2
          (pairwise_commute_czAutOfSym2 (cfg.pairs.erase s(a, b))) := by
    unfold toPauliAut
    exact (Finset.mul_noncommProd_erase cfg.pairs h czAutOfSym2
      (pairwise_commute_czAutOfSym2 cfg.pairs)).symm
  have ha_out : ∀ e ∈ cfg.pairs.erase s(a, b), a ∉ e := fun e he hae => by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
    exact cfg.disjoint_pairs e hmem s(a, b) h hne a ⟨hae, Sym2.mem_mk_left a b⟩
  rw [hsplit, PauliAut.mul_apply, czAutOfSym2_mk_of_ne hab, PauliAut.cz_apply]
  simp only [Pauli.czFun, Function.update_of_ne hab, Function.update_self]
  rw [noncommProd_czAutOfSym2_z_of_notMem ha_out, noncommProd_czAutOfSym2_x]

/-- On a paired atom `a` with partner `b`, the global Rydberg CZ pulse maps `X_a ↦ X_a Z_b`. -/
theorem toPauliAut_X_of_mem_pairs (cfg : RydbergConfig Q) {a b : Q}
    (h : s(a, b) ∈ cfg.pairs) : cfg.toPauliAut (Pauli.X a) = Pauli.X a * Pauli.Z b := by
  have hab : a ≠ b := cfg.ne_of_mem_pairs h
  have hsplit : cfg.toPauliAut =
      czAutOfSym2 s(a, b) *
        (cfg.pairs.erase s(a, b)).noncommProd czAutOfSym2
          (pairwise_commute_czAutOfSym2 (cfg.pairs.erase s(a, b))) := by
    unfold toPauliAut
    exact (Finset.mul_noncommProd_erase cfg.pairs h czAutOfSym2
      (pairwise_commute_czAutOfSym2 cfg.pairs)).symm
  have hfix : (cfg.pairs.erase s(a, b)).noncommProd czAutOfSym2
      (pairwise_commute_czAutOfSym2 (cfg.pairs.erase s(a, b))) (Pauli.X a) = Pauli.X a := by
    refine noncommProd_czAutOfSym2_eq_self fun e he c d hcd => ?_
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp he
    have hca : c ≠ a := fun hca =>
      cfg.disjoint_pairs e hmem s(a, b) h hne a
        ⟨hcd ▸ hca ▸ Sym2.mem_mk_left c d, Sym2.mem_mk_left a b⟩
    have hda : d ≠ a := fun hda =>
      cfg.disjoint_pairs e hmem s(a, b) h hne a
        ⟨hcd ▸ hda ▸ Sym2.mem_mk_right c d, Sym2.mem_mk_left a b⟩
    simp [Pauli.X, hca, hda]
  rw [hsplit, PauliAut.mul_apply, hfix, czAutOfSym2_mk_of_ne hab]
  exact PauliAut.cz_X_left a b hab

/-- On an unpaired atom `q`, the global Rydberg CZ pulse fixes `X_q`. -/
theorem toPauliAut_X_of_unpaired (cfg : RydbergConfig Q) {q : Q}
    (hq : ∀ e ∈ cfg.pairs, q ∉ e) : cfg.toPauliAut (Pauli.X q) = Pauli.X q := by
  refine noncommProd_czAutOfSym2_eq_self fun e he a b hab => ?_
  have haq : a ≠ q := fun h => hq e he (hab ▸ h ▸ Sym2.mem_mk_left a b)
  have hbq : b ≠ q := fun h => hq e he (hab ▸ h ▸ Sym2.mem_mk_right a b)
  simp [Pauli.X, haq, hbq]

/-- The global Rydberg CZ pulse fixes every single-qubit `Z_q`. -/
theorem toPauliAut_Z (cfg : RydbergConfig Q) (q : Q) :
    cfg.toPauliAut (Pauli.Z q) = Pauli.Z q :=
  noncommProd_czAutOfSym2_eq_self fun _ _ _ _ _ => ⟨rfl, rfl⟩

/-- Pairwise commutativity of transversal `Clifford.cz` gates across two aligned blocks `Bool × ι`.
-/
theorem pairwise_commute_transversalCZ {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    (S : Set ι).Pairwise (Function.onFun Commute fun i : ι =>
      Clifford.cz (false, i) (true, i)) :=
  fun i _ j _ _ => commute_czOfSym2 s((false, i), (true, i)) s((false, j), (true, j))

/-- **Transversal two-block specialization**: when `Q = Bool × ι` consists of two aligned code
blocks with `cfg.pairs = {s((false, i), (true, i)) | i : ι}`, the global Rydberg CZ pulse realizes
the transversal CZ gate across the two blocks. -/
theorem toMatrix_eq_transversalCZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : RydbergConfig (Bool × ι))
    (hpairs : cfg.pairs = Finset.univ.image fun i : ι => s((false, i), (true, i))) :
    cfg.toMatrix =
      Finset.univ.noncommProd (fun i : ι => Clifford.cz (false, i) (true, i))
        (pairwise_commute_transversalCZ Finset.univ) := by
  have hdiag : ∀ S : Finset ι,
      S.noncommProd (fun i : ι => Clifford.cz (false, i) (true, i))
        (pairwise_commute_transversalCZ S) =
        Matrix.diagonal fun s => ∏ i ∈ S, czPhase s((false, i), (true, i)) s := by
    intro S
    induction S using Finset.induction with
    | empty =>
      rw [Finset.noncommProd_empty]
      simp [Matrix.diagonal_one]
    | insert i S hi ih =>
      rw [Finset.noncommProd_insert_of_notMem S i _ _ hi, ih, ← czOfSym2_mk, czOfSym2_eq_diagonal,
        Matrix.diagonal_mul_diagonal]
      congr 1
      funext s
      rw [Finset.prod_insert hi]
  have hinj : Function.Injective fun i : ι => (s((false, i), (true, i)) : Sym2 (Bool × ι)) := by
    intro i j hij
    rcases Sym2.eq_iff.mp hij with ⟨h1, _⟩ | ⟨h1, _⟩
    · exact congrArg Prod.snd h1
    · exact absurd (congrArg Prod.fst h1) (by simp)
  rw [cfg.toMatrix_eq_diagonal, hpairs, hdiag]
  congr 1
  funext s
  exact Finset.prod_image fun i _ j _ h => hinj h

/-! #### Bounded error spreading (support and weight bounds) -/

/-- Under a global Rydberg CZ pulse, the support of `cfg.toPauliAut P` is contained in
`P.support ∪ P.support.image cfg.partner`. -/
theorem support_toPauliAut_subset (cfg : RydbergConfig Q) (P : Pauli Q) :
    (cfg.toPauliAut P).support ⊆ P.support ∪ P.support.image cfg.partner := by
  intro q hq
  rw [GenPauli.mem_support, cfg.toPauliAut_x] at hq
  rw [Finset.mem_union, GenPauli.mem_support, Finset.mem_image]
  by_cases hqP : P.x q ≠ 0 ∨ P.z q ≠ 0
  · exact Or.inl hqP
  · push Not at hqP
    obtain ⟨hxq, hzq⟩ := hqP
    have hzq' : (cfg.toPauliAut P).z q ≠ 0 := hq.resolve_left (not_not.mpr hxq)
    right
    by_cases hpair : ∃ b : Q, s(q, b) ∈ cfg.pairs
    · obtain ⟨b, hb⟩ := hpair
      have hzb : (cfg.toPauliAut P).z q = P.z q + P.x b := cfg.toPauliAut_z_of_mem_pairs hb P
      rw [hzb, hzq, zero_add] at hzq'
      refine ⟨b, GenPauli.mem_support.mpr (Or.inl hzq'),
        cfg.partner_eq_of_mem_pairs (Sym2.eq_swap ▸ hb)⟩
    · have hunp : ∀ e ∈ cfg.pairs, q ∉ e := fun e he hqe => by
        induction e using Sym2.ind with
        | _ a b =>
          rcases Sym2.mem_iff.mp hqe with rfl | rfl
          · exact hpair ⟨b, he⟩
          · exact hpair ⟨a, Sym2.eq_swap ▸ he⟩
      rw [cfg.toPauliAut_z_of_unpaired hunp, hzq] at hzq'
      exact (hzq' rfl).elim

/-- **Pauli weight non-spreading**: conjugating any Pauli operator `P` by a global Rydberg CZ pulse
at most doubles its weight. -/
theorem weight_toPauliAut_le_two_mul (cfg : RydbergConfig Q) (P : Pauli Q) :
    (cfg.toPauliAut P).weight ≤ 2 * P.weight := by
  rw [GenPauli.weight_eq_card_support, GenPauli.weight_eq_card_support]
  calc (cfg.toPauliAut P).support.card
      ≤ (P.support ∪ P.support.image cfg.partner).card :=
        Finset.card_le_card (cfg.support_toPauliAut_subset P)
    _ ≤ P.support.card + (P.support.image cfg.partner).card := Finset.card_union_le _ _
    _ ≤ P.support.card + P.support.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * P.support.card := by omega

/-- Conjugating a single-qubit Pauli error (`P.weight = 1`) by a global Rydberg CZ pulse produces
a Pauli operator of weight at most `2`. -/
theorem weight_toPauliAut_le_two_of_weight_one (cfg : RydbergConfig Q) {P : Pauli Q}
    (hP : P.weight = 1) : (cfg.toPauliAut P).weight ≤ 2 := by
  have h := cfg.weight_toPauliAut_le_two_mul P
  omega

/-- Any Pauli operator supported exclusively on unpaired atoms is fixed by the global Rydberg CZ
pulse. -/
theorem toPauliAut_eq_self_of_unpaired (cfg : RydbergConfig Q) {P : Pauli Q}
    (hP : ∀ q ∈ P.support, ∀ e ∈ cfg.pairs, q ∉ e) : cfg.toPauliAut P = P := by
  refine noncommProd_czAutOfSym2_eq_self fun e he a b hab => ?_
  have ha : a ∉ P.support := fun ha => hP a ha e he (hab ▸ Sym2.mem_mk_left a b)
  have hb : b ∉ P.support := fun hb => hP b hb e he (hab ▸ Sym2.mem_mk_right a b)
  rw [GenPauli.mem_support] at ha hb
  push Not at ha hb
  exact ⟨ha.1, hb.1⟩

/-- Conjugating a Pauli error supported on a single unpaired atom produces a Pauli operator of
weight at most `1`. -/
theorem weight_toPauliAut_le_one_of_unpaired (cfg : RydbergConfig Q) {P : Pauli Q} {q : Q}
    (hP : P.support ⊆ {q}) (hq : ∀ e ∈ cfg.pairs, q ∉ e) : (cfg.toPauliAut P).weight ≤ 1 := by
  have hfix : cfg.toPauliAut P = P := cfg.toPauliAut_eq_self_of_unpaired fun x hx => by
    rw [Finset.mem_singleton.mp (hP hx)]
    exact hq
  rw [hfix, GenPauli.weight_eq_card_support]
  exact (Finset.card_le_card hP).trans (by simp)

/-- **General operator support non-spreading**: conjugating any register operator `E` supported on
`T` by the global Rydberg CZ unitary yields an operator supported on `T ∪ T.image cfg.partner`. -/
theorem isSupportedOn_conj (cfg : RydbergConfig Q) {E : Matrix (Q → F2) (Q → F2) ℂ}
    {T : Finset Q} (hE : E.IsSupportedOn T) :
    (cfg.toMatrix * E * cfg.toMatrixᴴ).IsSupportedOn (T ∪ T.image cfg.partner) := by
  classical
  let T' : Finset Q := T ∪ T.image cfg.partner
  let pairsIn : Finset (Sym2 Q) := cfg.pairs.filter fun e => ∀ q ∈ e, q ∈ T'
  let pairsOut : Finset (Sym2 Q) := cfg.pairs.filter fun e => ∀ q ∈ e, q ∉ T'
  have hclosed : ∀ e ∈ cfg.pairs, (∀ q ∈ e, q ∈ T') ∨ (∀ q ∈ e, q ∉ T') := fun e he => by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : cfg.partner a = b := cfg.partner_eq_of_mem_pairs he
      have hba : cfg.partner b = a := cfg.partner_eq_of_mem_pairs (Sym2.eq_swap ▸ he)
      have hiff : a ∈ T' ↔ b ∈ T' := by
        constructor <;> intro hm <;> rcases Finset.mem_union.mp hm with h1 | h2
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨a, h1, hab⟩)
        · obtain ⟨x, hx, hxa⟩ := Finset.mem_image.mp h2
          have hxb : x = b := by rw [← cfg.partner_partner x, hxa, hab]
          exact Finset.mem_union_left _ (hxb ▸ hx)
        · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨b, h1, hba⟩)
        · obtain ⟨x, hx, hxb⟩ := Finset.mem_image.mp h2
          have hxa : x = a := by rw [← cfg.partner_partner x, hxb, hba]
          exact Finset.mem_union_left _ (hxa ▸ hx)
      by_cases ha : a ∈ T'
      · left
        intro q hq
        rcases Sym2.mem_iff.mp hq with rfl | rfl
        · exact ha
        · exact hiff.mp ha
      · right
        intro q hq
        rcases Sym2.mem_iff.mp hq with rfl | rfl
        · exact ha
        · exact mt hiff.mpr ha
  have hunion : cfg.pairs = pairsIn ∪ pairsOut := by
    ext e
    simp only [pairsIn, pairsOut, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro he
      rcases hclosed e he with h | h
      · exact Or.inl ⟨he, h⟩
      · exact Or.inr ⟨he, h⟩
    · rintro (⟨he, _⟩ | ⟨he, _⟩) <;> exact he
  have hdisj : Disjoint pairsIn pairsOut := by
    rw [Finset.disjoint_left]
    intro e h1 h2
    obtain ⟨_, hin⟩ := Finset.mem_filter.mp h1
    obtain ⟨_, hout⟩ := Finset.mem_filter.mp h2
    induction e using Sym2.ind with
    | _ a b => exact hout a (Sym2.mem_mk_left a b) (hin a (Sym2.mem_mk_left a b))
  let dIn : (Q → F2) → ℂ := fun s => ∏ e ∈ pairsIn, czPhase e s
  let dOut : (Q → F2) → ℂ := fun s => ∏ e ∈ pairsOut, czPhase e s
  let UIn : Matrix (Q → F2) (Q → F2) ℂ := Matrix.diagonal dIn
  let UOut : Matrix (Q → F2) (Q → F2) ℂ := Matrix.diagonal dOut
  have hsplit : cfg.toMatrix = UIn * UOut := by
    rw [cfg.toMatrix_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    conv_lhs => rw [hunion]
    exact Finset.prod_union hdisj
  have hUOut_star : UOutᴴ = UOut := by
    rw [Matrix.diagonal_conjTranspose]
    congr 1
    funext s
    simp [dOut, star_prod, star_czPhase]
  have hUOut_mul : UOut * UOut = 1 := by
    rw [Matrix.diagonal_mul_diagonal]
    convert Matrix.diagonal_one with s
    simp only [dOut, ← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun e _ => czPhase_mul_self e s
  have hE' : E.IsSupportedOn T' := hE.mono Finset.subset_union_left
  have hcomm : UOut * E = E * UOut := by
    ext σ τ
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hagree : ∀ v ∉ T', σ v = τ v
    · have hd : dOut σ = dOut τ := by
        refine Finset.prod_congr rfl fun e he => ?_
        have hout := (Finset.mem_filter.mp he).2
        induction e using Sym2.ind with
        | _ a b =>
          simp only [czPhase_mk, hagree a (hout a (Sym2.mem_mk_left a b)),
            hagree b (hout b (Sym2.mem_mk_right a b))]
      rw [hd, mul_comm]
    · push Not at hagree
      obtain ⟨v, hv, hne⟩ := hagree
      rw [hE'.apply_eq_zero hv hne, mul_zero, zero_mul]
  have hconj : cfg.toMatrix * E * cfg.toMatrixᴴ = UIn * E * UInᴴ := by
    rw [hsplit, Matrix.conjTranspose_mul, hUOut_star, Matrix.mul_assoc UIn UOut E, hcomm,
      ← Matrix.mul_assoc UIn E UOut, Matrix.mul_assoc (UIn * E) UOut (UOut * UInᴴ),
      ← Matrix.mul_assoc UOut UOut UInᴴ, hUOut_mul, Matrix.one_mul]
  rw [hconj]
  have hUIn_supp : UIn.IsSupportedOn T' := isSupportedOn_diagonal fun σ τ h => by
    refine Finset.prod_congr rfl fun e he => ?_
    have hin := (Finset.mem_filter.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      simp only [czPhase_mk, h a (hin a (Sym2.mem_mk_left a b)),
        h b (hin b (Sym2.mem_mk_right a b))]
  exact (hUIn_supp.mul hE').mul hUIn_supp.conjTranspose

/-- **General operator weight non-spreading** (bounded error spread of a global Rydberg CZ pulse):
conjugating any register operator `E` by `cfg.toMatrix` at most doubles its operator weight
`Matrix.opWeight`. -/
theorem opWeight_conj_le_two_mul (cfg : RydbergConfig Q) (E : Matrix (Q → F2) (Q → F2) ℂ) :
    (cfg.toMatrix * E * cfg.toMatrixᴴ).opWeight ≤ 2 * E.opWeight := by
  have hsupp := cfg.isSupportedOn_conj (Matrix.isSupportedOn_opSupport E)
  calc (cfg.toMatrix * E * cfg.toMatrixᴴ).opWeight
      ≤ (E.opSupport ∪ E.opSupport.image cfg.partner).card := hsupp.opWeight_le
    _ ≤ E.opSupport.card + (E.opSupport.image cfg.partner).card := Finset.card_union_le _ _
    _ ≤ E.opSupport.card + E.opSupport.card := Nat.add_le_add_left Finset.card_image_le _
    _ = 2 * E.opWeight := by rw [Matrix.opWeight]; omega

/-- Any register operator supported solely on unpaired atoms commutes with (and is fixed under
conjugation by) the global Rydberg CZ unitary. -/
theorem conj_eq_self_of_unpaired (cfg : RydbergConfig Q) {E : Matrix (Q → F2) (Q → F2) ℂ}
    {T : Finset Q} (hE : E.IsSupportedOn T) (hT : ∀ q ∈ T, ∀ e ∈ cfg.pairs, q ∉ e) :
    cfg.toMatrix * E * cfg.toMatrixᴴ = E := by
  have hcomm : cfg.toMatrix * E = E * cfg.toMatrix := by
    ext σ τ
    rw [cfg.toMatrix_eq_diagonal, Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hagree : ∀ v ∉ T, σ v = τ v
    · have hd : (∏ e ∈ cfg.pairs, czPhase e σ) = ∏ e ∈ cfg.pairs, czPhase e τ := by
        refine Finset.prod_congr rfl fun e he => ?_
        induction e using Sym2.ind with
        | _ a b =>
          have ha : a ∉ T := fun ha => hT a ha _ he (Sym2.mem_mk_left a b)
          have hb : b ∉ T := fun hb => hT b hb _ he (Sym2.mem_mk_right a b)
          simp only [czPhase_mk, hagree a ha, hagree b hb]
      rw [hd, mul_comm]
    · push Not at hagree
      obtain ⟨v, hv, hne⟩ := hagree
      rw [hE.apply_eq_zero hv hne, mul_zero, zero_mul]
  rw [hcomm, Matrix.mul_assoc, cfg.toMatrix_conjTranspose, cfg.toMatrix_mul_self, Matrix.mul_one]

/-- Conjugating an operator supported on a single unpaired atom by a global Rydberg CZ pulse
preserves weight `≤ 1`. -/
theorem opWeight_conj_le_one_of_unpaired (cfg : RydbergConfig Q)
    {E : Matrix (Q → F2) (Q → F2) ℂ} {q : Q} (hE : E.IsSupportedOn {q})
    (hq : ∀ e ∈ cfg.pairs, q ∉ e) :
    (cfg.toMatrix * E * cfg.toMatrixᴴ).opWeight ≤ 1 := by
  rw [cfg.conj_eq_self_of_unpaired hE (fun x hx => Finset.mem_singleton.mp hx ▸ hq)]
  exact hE.opWeight_le.trans (by simp)

/-- **Transversal two-block non-error-spreading**: when `Q = Bool × ι` has transversal CZ pairs
`{s((false, i), (true, i)) | i : ι}`, conjugating any operator `E` supported on `T` by the global
Rydberg CZ pulse yields an operator supported on
`T.image (fun p => (false, p.2)) ∪ T.image (fun p => (true, p.2))`, so errors never spread
between distinct qubit indices within either block. -/
theorem isSupportedOn_conj_transversalCZ {ι : Type*} [Fintype ι] [DecidableEq ι]
    (cfg : RydbergConfig (Bool × ι))
    (hpairs : cfg.pairs = Finset.univ.image fun i : ι => s((false, i), (true, i)))
    {E : Matrix (Bool × ι → F2) (Bool × ι → F2) ℂ} {T : Finset (Bool × ι)}
    (hE : E.IsSupportedOn T) :
    (cfg.toMatrix * E * cfg.toMatrixᴴ).IsSupportedOn
      (T.image (fun p => (false, p.2)) ∪ T.image (fun p => (true, p.2))) := by
  refine (cfg.isSupportedOn_conj hE).mono ?_
  intro p hp
  rcases Finset.mem_union.mp hp with hpT | hpImg
  · rcases p with ⟨b, i⟩
    cases b
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(false, i), hpT, rfl⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(true, i), hpT, rfl⟩)
  · obtain ⟨⟨b, i⟩, hbi, rfl⟩ := Finset.mem_image.mp hpImg
    have hmem : s((false, i), (true, i)) ∈ cfg.pairs := by
      rw [hpairs]
      exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    cases b
    · rw [cfg.partner_eq_of_mem_pairs hmem]
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨(false, i), hbi, rfl⟩)
    · rw [cfg.partner_eq_of_mem_pairs (Sym2.eq_swap ▸ hmem)]
      exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨(true, i), hbi, rfl⟩)

end RydbergConfig

end AtomArray
