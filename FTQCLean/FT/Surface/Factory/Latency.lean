/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Thresholds.Uniform

/-!
# Full-register waiting rounds before a T load

Every instruction starts with one memory sweep. A load of a T state
gets an additional W full sweeps to protect data during preparation.
The other commands reserve the same capacity but skip the additional
sweeps. This decision depends only on the instruction selected by
the controller. The active operation and all reserved memory pairs
have distinct rows in the physical layout.

Each sweep is an ordered list of two-patch recoveries. This describes
the noise charged for waiting, without assigning wall-clock durations
or a geometric routing to the operations.

-/

open Finset Matrix SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory

open Logical

namespace Sweep.Latency

variable {n k m W : ℕ} {Y : Type}

def selectSite : Act (n + 1) → Fin 1 := fun _ => 0

def pairs (n W : ℕ) : ℕ := W * width n + width n

def pair (n W : ℕ) (i : Fin (pairs n W)) : Fin (width n) :=
  ⟨i.val % width n, Nat.mod_lt _ (by unfold width; omega)⟩

def index (j : Fin (W + 1)) (u : Fin (width n)) : Fin (pairs n W) :=
  ⟨j.val * width n + u.val, Nat.add_lt_add_of_le_of_lt
    (Nat.mul_le_mul_right _ (Nat.le_of_lt_succ j.isLt)) u.isLt⟩

theorem pair_index (j : Fin (W + 1)) (u : Fin (width n)) :
    pair n W (index j u) = u := by
  apply Fin.ext
  simp [pair, index, Nat.mod_eq_of_lt u.isLt]

/-- Every data patch and the work patch occur in every sweep. -/
theorem covers (j : Fin (W + 1)) (q : Fin (n + 1)) :
    ∃ u : Fin (width n), left (pair n W (index j u)) = q ∨
      right (pair n W (index j u)) = q := by
  obtain ⟨u, h⟩ := Sweep.covers q
  exact ⟨u, by rwa [pair_index]⟩

theorem index_injective (u : Fin (width n)) :
    Function.Injective (fun j : Fin (W + 1) => index j u) := by
  intro i j h
  have e := congrArg Fin.val h
  simp only [index, add_left_inj] at e
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by unfold width; omega) e)

def reserve (r : ℕ) : {k : ℕ} → Gadget n k → Gadget n (r + k)
  | _, .halt => .halt
  | _, .step a next => .step a fun b => reserve r (next b)

theorem reserve_lands (r : ℕ) (G : Gadget n k) {ψ φ : SurfReg n m → ℂ} (h : G.Lands ψ φ) :
    (reserve r G).Lands ψ φ := by
  induction G generalizing ψ with
  | halt => exact h
  | step a next ih =>
    rw [Gadget.Lands] at h
    rw [reserve, Gadget.Lands]
    exact fun q => ih _ (h q)

def before (hn : 0 < n) (W : ℕ) : Act (n + 1) → Gadget (n + 1) (pairs n W)
  | .read _ .t => rounds hn (pairs n W) (pair n W)
  | _ => reserve (W * width n) (rounds hn (width n) id)

theorem before_lands (hn : 0 < n) (W : ℕ) (a : Act (n + 1))
    (ψ : SurfReg (n + 1) m → ℂ) : (before hn W a).Lands ψ ψ := by
  have short := reserve_lands (W * width n) _ (rounds_lands hn (width n) id ψ)
  cases a with
  | gate | merge => exact short
  | read i dst =>
    cases dst with
    | zero | plus | y => exact short
    | t => exact rounds_lands _ _ _ _

def count (n W : ℕ) (k : ℕ) := (1 + pairs n W) * k

theorem step_size (n W k : ℕ) : count n W k + 1 + pairs n W = count n W (k + 1) := by
  rw [count, count, Nat.mul_succ, Nat.add_assoc]

def insert (hn : 0 < n) (W : ℕ) :
    {k : ℕ} → Controller (n + 1) 1 Y k → Controller (n + 1) 1 Y (count n W k)
  | _, .output z => .output z
  | k + 1, .step c a next =>
    step_size n W k ▸ (before hn W a).follow selectSite
      (.step c a fun b => insert hn W (next b))

theorem ideal_eq [DecidableEq Y] (hn : 0 < n) (W : ℕ) (P : Controller (n + 1) 1 Y k)
    (ψ : SurfReg (n + 1) m → ℂ) : (insert hn W P).ideal ψ = P.ideal ψ := by
  induction P generalizing ψ with
  | output z => funext y; rw [insert, Controller.ideal_output, Controller.ideal_output]
  | step c a next ih =>
    funext y
    rw [insert, Controller.ideal_cast, Gadget.follow_eq _ _ (before_lands _ _ _ _) rfl]
    simp only [Controller.ideal_step, Instrument.eval, ih]

def steps (n W k : ℕ) := count n W (8 * k)

def compile (hn : 0 < n) (W : ℕ) (P : Logical.Circuit n Y k) :
    Controller (n + 1) 1 Y (steps n W k) := insert hn W (P.compile selectSite)

theorem compile_correct [DecidableEq Y] (hn : 0 < n) (W : ℕ) (P : Logical.Circuit n Y k)
    (m : ℕ) (ψ : Logical.State n) : (compile hn W P).ideal (encode m ψ) = P.law ψ :=
  (ideal_eq hn W _ _).trans (P.compile_correct selectSite m ψ)

open SurfaceDelivery

variable {Ω Loc : Type} [Fintype Ω] [Fintype Loc] [DecidableEq Loc]
  {path : Ω → Finset Loc} {K r : ℕ} {p : ℝ} {μ : Ω → ℝ}
  [DecidableEq Y] [Fintype Y]

theorem steps_le (n W k : ℕ) :
    steps n W k ≤ (W + 1) * Sweep.steps n k := by
  rw [steps, count, pairs, Sweep.steps, ← Nat.mul_assoc (W + 1) (width n + 1)]
  apply Nat.mul_le_mul_right
  rw [Nat.add_mul W 1, Nat.mul_add, Nat.mul_one, Nat.one_mul]
  omega

abbrev Locations (K r n W k : ℕ) := Raw.Locations K r (steps n W k) 1

noncomputable def output [DecidableEq (Locations K r n W k)] (hn : 0 < n)
    (P : Logical.Circuit n Y k) (path : Ω → Finset (Locations K r n W k))
    (marks : Raw.Marks Ω (Locations K r n W k) (K + 1)) (μ : Ω → ℝ)
    (ψ : Logical.State n) : Y → ℝ :=
  Grid.onDemand (Layout.grid path (Raw.values path marks))
    (compile hn W P) μ (encode (K + 1) ψ)

theorem output_bound (hp : 0 ≤ p) (small : p < cutoff 10) (hμ : ∀ ω, 0 ≤ μ ω)
    (noise : IsLocalStochastic (fiberWeight path μ) (fun _ => p)) (hn : 0 < n)
    (P : Logical.Circuit n Y k) (D : Grid path 10 K r (steps n W k) 1)
    {ψ : Logical.State n} (unit : mass ψ = 1) :
    IsProbDist (Grid.onDemand D (compile hn W P) μ (encode (K + 1) ψ)) ∧
      IsProbDist (P.law ψ) ∧
      statDist (Grid.onDemand D (compile hn W P) μ (encode (K + 1) ψ)) (P.law ψ) ≤
        (steps n W k : ℝ) * (cost p (K + 2) +
          factoryBound 15 3 3 (injWeight 10 p) (21774 * cost p (K + 2)) r) := by
  classical
  obtain ⟨hs, hr, -⟩ := below (by norm_num : (0 : ℝ) ≤ 10) hp small
  have joint := Draw.dist (Grid.supplies D) (prob_seed hμ noise)
  have norm := (encode_mass (K + 1) ψ).trans unit
  have each (i : Fin (steps n W k)) (j : Fin 1) := (D i j).witnessed hp hs hr
  have rows (i : Fin (steps n W k)) := Witnessed.composite (fun _ => hp) (each i)
  have w := Witnessed.composite (fun _ => hp) rows
  rw [Grid.onDemand_eq, ← compile_correct hn W P (K + 1)]
  refine ⟨(compile hn W P).physical_dist (Grid.schedule D) joint norm,
    (compile hn W P).ideal_dist norm, ?_⟩
  refine ((compile hn W P).statDist_le (Grid.schedule D) joint norm (encode_mem _ _)
    (fun t => Grid.Bad D t.1) (Grid.good D)).trans ?_
  rw [Draw.marginal]
  have h := Witnessed.prob_le hμ noise w
  rw [Nat.cast_one, one_mul] at h
  refine le_trans (le_of_eq ?_) h
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext ω
  simp [Grid.Bad]

def factorySize (K r : ℕ) : ℕ :=
  (3 ^ r) ^ 4 * (10 + 190012 * (K + 2) ^ 4)

/-- Count the whole tree, including all rejected attempts and standby
locations. The register itself is excluded from this count. -/
theorem tree_le (K r : ℕ) : Fintype.card (Layout.Tree 9 K r) ≤ factorySize K r := by
  have h := Layout.volume 9 K r 1 1
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_sum, one_mul,
    one_mul, one_mul] at h
  exact (Nat.le_add_left _ _).trans h

theorem locations_le (K r n W k : ℕ) : Fintype.card (Locations K r n W k) ≤
    steps n W k * factorySize K r := by
  have h := Layout.volume 9 K r (steps n W k) 1
  rw [mul_one] at h
  exact h

theorem factorySize_le {T : ℝ} (ht : 1 ≤ T) (hd : ((K + 2 : ℕ) : ℝ) ≤ T)
    (hr : (3 : ℝ) ^ r ≤ T) : ((factorySize K r + 1 : ℕ) : ℝ) ≤ 190023 * T ^ 8 := by
  unfold factorySize
  push_cast at hd ⊢
  have h : 10 + 190012 * ((K : ℝ) + 2) ^ 4 ≤ 190022 * T ^ 4 := by
    linarith [one_le_pow₀ ht (n := 4), pow_le_pow_left₀ (by positivity) hd 4]
  calc
    _ ≤ T ^ 4 * (190022 * T ^ 4) + T ^ 8 := by
      have h8 := one_le_pow₀ ht (n := 8)
      gcongr
    _ = _ := by ring

end Sweep.Latency

end LatticeSurgery.Seam.Parallel.Register.Factory
