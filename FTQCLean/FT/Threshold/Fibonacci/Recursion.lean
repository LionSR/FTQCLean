/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Fibonacci.FixedPoint
import FTQCLean.FT.Threshold.Fibonacci.LevelOne
import FTQCLean.FT.Threshold.Fibonacci.SubblockGood

/-!
# Encoded Bell pairs of every level

The Bell pairs of the Fibonacci scheme are prepared level by level (`FibonacciScheme.pairCirc`): a
pair of level `j + 1` is made from pairs of level `j` by block teleportation, and from level three
on its subblocks are then teleported through fresh pairs of level `j`. Every input is the first
accepted one of four attempts. Under local stochastic noise of rate `67 / 100000` the errors of the
accepted pairs are quasi-independent, with strengths bounded by a recursion that the kernel
evaluates (`FibonacciScheme.pairUp`).

## Main definitions

* `FibonacciScheme.pairCirc`: the preparation of a pair of level `n + 1`, with its output qubits.
* `FibonacciScheme.blockUp`, `FibonacciScheme.subUp`, `FibonacciScheme.pairUp`: the strengths of
  the errors and the probability of rejection, as fixed-point numbers.

## Main statements

* `FibonacciScheme.good_pairCirc`: the circuits prepare Bell pairs, with these strengths.

Source: P. Aliferis and J. Preskill, *Fibonacci scheme for fault-tolerant quantum computation*,
arXiv:0809.5063, Sections III and IV; D. Gottesman, *Surviving as a Quantum Computer in a Classical
World* (draft of 31 March 2026), Section 13.1.
-/

open Finset WeightedCover CSSTower
open scoped ENNReal

namespace FibonacciScheme

/-! ### The circuits -/

/-- **The preparation of a Bell pair of level `n + 1`** and its output qubits, with four attempts
for every input. -/
noncomputable def pairCirc :
    ∀ n : ℕ, Σ S : SelectCircuit (Bool × Frame (n + 1)), Bool × Addr (n + 1) → S.Q
  | 0 => ⟨blockStage false 3 bell₀ Prod.fst, blockOut false⟩
  | 1 => ⟨blockStage true 3 (pairCirc 0).1 (pairCirc 0).2, blockOut true⟩
  | n + 2 => ⟨subStage 3 (blockStage true 3 (pairCirc (n + 1)).1 (pairCirc (n + 1)).2)
      (blockOut true) (pairCirc (n + 1)).1 (pairCirc (n + 1)).2, subOut⟩

/-! ### The strengths -/

/-- The rate of the noise, `67 / 100000`, as a fixed-point number. -/
def rateUp : ℕ := 67 * (unit / 10 ^ 5)

/-- The strengths of a pair, for every picture and level, and the probability of rejection. -/
abbrev PairStr : Type := (Bool → ℕ → ℕ) × ℕ

/-- The strengths of the errors of a decoded block in a block teleportation. -/
def blockArg (j : ℕ) (s : PairStr) (m : Bool) (l : ℕ) : ℕ :=
  if l ≤ j then (5 - cOut true m) * mulUp (geoUp s.2) (s.1 m l) + 4 * leafStr rateUp l else 0

/-- **Block teleportation** of pairs of level `j` with the strengths `s`. -/
def blockUp (j : ℕ) (s : PairStr) : PairStr :=
  (fun m l => if l ≤ j then cOut true m * mulUp (geoUp s.2) (s.1 m l) + leafStr rateUp l
    else (decUp (blockArg j s m) (j + 1)).2.2,
  12 * powUp s.2 4 + (2 * (decUp (blockArg j s true) (j + 1)).1 +
    2 * (decUp (blockArg j s false) (j + 1)).1))

/-- The strengths of the errors of a decoded subblock in a subblock teleportation. -/
def subArg (P s : PairStr) (m : Bool) (l : ℕ) : ℕ :=
  mulUp (geoUp P.2) (P.1 m l) + mulUp (geoUp s.2) (s.1 m l) + 2 * leafStr rateUp l

/-- **Subblock teleportation** of a pair of level `j + 1` with the strengths `P` through pairs of
level `j` with the strengths `s`. -/
def subUp (j : ℕ) (P s : PairStr) : PairStr :=
  (fun m l => if l < j then mulUp (geoUp s.2) (s.1 m l)
    else if l = j then mulUp (geoUp s.2) (s.1 m l) + (decUp (subArg P s m) j).2.2
    else mulUp (geoUp P.2) (P.1 m l),
  powUp P.2 4 + 8 * powUp s.2 4 + (8 * (decUp (subArg P s true) j).1 +
    8 * (decUp (subArg P s false) j).1))

/-- The strengths of a pair of level one. -/
def oneUp : PairStr :=
  (fun m l => if l = 0 then (bif m then 2 else 1) * rateUp +
      (bif m then 136 else 230) * (4489 * (unit / 10 ^ 10))
    else (bif m then 131 else 163) * (4489 * (unit / 10 ^ 10)), 120 * rateUp)

/-- **The strengths of the pair of level `n + 1`.** -/
def pairUp : ℕ → PairStr
  | 0 => oneUp
  | 1 => blockUp 1 (pairUp 0)
  | n + 2 => subUp (n + 2) (blockUp (n + 2) (pairUp (n + 1))) (pairUp (n + 1))

theorem leafStr_up (l : ℕ) : leafStr (up rateUp) l = up (leafStr rateUp l) := by
  rw [leafStr, leafStr]
  split_ifs
  · rfl
  · exact up_zero.symm

/-! ### The quality of the pairs -/

/-- **A pair of level `j` of the quality `s`**: the circuit prepares Bell pairs whose errors, under
noise of rate `67 / 100000`, have the strengths `s`. -/
def PairOk (j : ℕ) (S : Σ S : SelectCircuit (Bool × Frame j), Bool × Addr j → S.Q) (s : PairStr) :
    Prop :=
  ∃ (acc : (S.1.L → Fault) → Bool) (n : (S.1.L → Fault) → Bool → Bool → Noise j)
    (cb : (S.1.L → Fault) → (S.1.L → Bool) → Bool → Bool), IsBell S.1 S.2 acc n cb ∧
      Good (up rateUp) (fun m l => up (s.1 m l)) (up s.2) acc n

theorem mul_up_le (a b c : ℕ) : (c : ℝ≥0∞) * (up a * up b) ≤ up (c * mulUp a b) := by
  rw [up_mul]
  exact mul_le_mul_right (up_mul_up a b) _

theorem PairOk.block {j : ℕ} {S : Σ S : SelectCircuit (Bool × Frame j), Bool × Addr j → S.Q}
    {s : PairStr} (h : PairOk j S s) :
    PairOk (j + 1) ⟨blockStage true 3 S.1 S.2, blockOut true⟩ (blockUp j s) := by
  obtain ⟨acc, n, cb, hB, hn⟩ := h
  refine ⟨_, _, _, isBell_blockStage' true 3 hB, ?_⟩
  refine good_blockStage (y := fun m l => up (blockArg j s m l)) true hn (one_le_geoUp s.2)
    (sum_pow_le_geoUp s.2) (fun m l hl => ?_) (fun m l hl => ?_) (fun m => ?_) ?_
  · rw [blockArg, ite_eq_left hl, up_add, up_mul 4, leafStr_up]
    exact add_le_add (mul_up_le _ _ _) le_rfl
  · rw [blockUp]
    simp only [hl, ite_true]
    rw [up_add, leafStr_up]
    exact add_le_add (mul_up_le _ _ _) le_rfl
  · rw [blockUp]
    simp only [Nat.not_succ_le_self, ite_false]
    exact (decW_le_decUp fun i _ => le_rfl).2.2
  · rw [blockUp, Fintype.sum_bool, up_add, up_add, up_mul, up_mul, up_mul]
    refine add_le_add (mul_le_mul_right (up_pow _ _) _) (add_le_add ?_ ?_)
    · exact mul_le_mul_right (decW_le_decUp fun i _ => le_rfl).1 _
    · exact mul_le_mul_right (decW_le_decUp fun i _ => le_rfl).1 _

theorem PairOk.sub {j : ℕ}
    {P : Σ S : SelectCircuit (Bool × Frame (j + 1)), Bool × Addr (j + 1) → S.Q}
    {S : Σ S : SelectCircuit (Bool × Frame j), Bool × Addr j → S.Q}
    {p s : PairStr} (hP : PairOk (j + 1) P p) (h : PairOk j S s) :
    PairOk (j + 1) ⟨subStage 3 P.1 P.2 S.1 S.2, subOut⟩ (subUp j p s) := by
  obtain ⟨aP, nP, cP, hP, hnP⟩ := hP
  obtain ⟨acc, n, cb, hB, hn⟩ := h
  refine ⟨_, _, _, isBell_subStage 3 hP hB, ?_⟩
  refine good_subStage (y := fun m l => up (subArg p s m l)) hnP hn (one_le_geoUp p.2)
    (sum_pow_le_geoUp p.2) (one_le_geoUp s.2) (sum_pow_le_geoUp s.2) (fun m l _ => ?_)
      (fun m l hl => ?_) (fun m => ?_) (fun m => ?_) ?_
  · rw [subArg, up_add, up_add, up_mul 2, leafStr_up]
    exact add_le_add (add_le_add (up_mul_up _ _) (up_mul_up _ _)) le_rfl
  · rw [subUp]
    simp only [hl, ite_true]
    exact up_mul_up _ _
  · rw [subUp]
    simp only [lt_irrefl, ite_false, ite_true, up_add]
    exact add_le_add (up_mul_up _ _) (decW_le_decUp fun i _ => le_rfl).2.2
  · rw [subUp]
    simp only [Nat.not_succ_lt_self, Nat.succ_ne_self, ite_false]
    exact up_mul_up _ _
  · rw [subUp, Fintype.sum_bool, up_add, up_add, up_add, up_mul, up_mul, up_mul]
    refine add_le_add (add_le_add (up_pow _ _) (mul_le_mul_right (up_pow _ _) _))
      (add_le_add ?_ ?_)
    · exact mul_le_mul_right (decW_le_decUp fun i _ => le_rfl).1 _
    · exact mul_le_mul_right (decW_le_decUp fun i _ => le_rfl).1 _

theorem pairOk_one : PairOk 1 (pairCirc 0) oneUp := by
  refine ⟨_, _, _, isBell_one 3, ?_⟩
  refine good_one (fun m => ?_) (fun m => ?_) (fun m => ?_) ?_
  · simp only [up, ← map_natCast ratHom, ← map_ofNat ratHom, ← map_mul, ← map_pow, ← map_add]
    exact ratHom_mono (by cases m <;> decide +kernel)
  · simp only [up, ← map_natCast ratHom, ← map_ofNat ratHom, ← map_mul, ← map_pow, ← map_add]
    exact ratHom_mono (by cases m <;> decide +kernel)
  · simp only [up, ← map_natCast ratHom, ← map_ofNat ratHom, ← map_mul, ← map_pow, ← map_add]
    exact ratHom_mono (by cases m <;> decide +kernel)
  · rw [oneUp, up_mul]
    exact le_rfl

/-- **The Bell pairs of every level**: the circuits prepare Bell pairs, and under local stochastic
noise of rate `67 / 100000` their errors have the strengths of the recursion. -/
theorem good_pairCirc : ∀ n, PairOk (n + 1) (pairCirc n) (pairUp n)
  | 0 => pairOk_one
  | 1 => (good_pairCirc 0).block
  | n + 2 => (good_pairCirc (n + 1)).block.sub (good_pairCirc (n + 1))

end FibonacciScheme
