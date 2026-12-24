/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.SharpTower
import FTQCLean.FT.SafeSwap.Level

/-!
# Concatenation on two lines with safe SWAPs at every level

Gottesman, Sections 15.2.2 and 15.2.3 (thresholds exist when only local gates are allowed). The
tower of circuits on two lines with nearest-neighbour gates in which every level performs its
`CNOT`s with safe SWAPs (`SiteSpec.safeNext`). The faults of a level charged to a location of the
level below are at most `M = safeM K 147 2754`, for exchanges of `K` SWAPs, so that the rate `ρ` of
an ordinary location becomes at most `29702496 (2 M ρ) ^ 2`, and an injection gets the rate of its
own faults and `5474 (2 M ρ)`. The bounds are for the total amplitude of the bad fault paths
(`QSpec.SharpClose`), hence for coherent noise and for adversarial noise with CP faults.

## Main definitions

* `HilbertMB.MemTower.safeC`, `HilbertMB.MemTower.safeN`, `HilbertMB.MemTower.safeJ`,
  `HilbertMB.MemTower.safeF`: the constants of the level reduction and of the size.
* `HilbertMB.MemTower.SiteSpec.safeTower`: **the tower with safe SWAPs at every level**.
* `HilbertMB.MemTower.QSpec.safeRouted`: the tower over a circuit run in given steps.
* `HilbertMB.MemTower.QSpec.safeBase`: the level `0`, a circuit run one location at a time.

## Main statements

* `HilbertMB.MemTower.IsLines.safeTower`: every level is a circuit on two lines.
* `HilbertMB.MemTower.QSpec.SharpClose.safeNext`, `HilbertMB.MemTower.QSpec.SharpClose.safeTower`:
  **the level reduction** and the rates down the tower.
* `HilbertMB.MemTower.QSpec.SharpClose.safeRouted`: the bounds for every level of the tower over a
  circuit; `HilbertMB.MemTower.QSpec.SharpClose.safeBase_tower`: for a circuit run one location at a
  time.
* `HilbertMB.MemTower.size_safeTower_le`: the size of the levels.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.4, Sections 15.2.2, 15.2.3; Lemma 15.7.
-/

open Finset

namespace HilbertMB

open HilbertStrip MemEC BlockCode SafeSwap Geometry

namespace MemTower

universe w

/-! ### The constants -/

/-- **The constant of the level reduction** with safe SWAPs: `29702496 (2 M) ^ 2`,
`M = safeM K 147 2754`. -/
noncomputable def safeC (K : ℕ) : ℝ := 29702496 * (2 * (safeM K 147 2754 : ℝ)) ^ 2

/-- The constant of the rate that a level adds to the rate of an injection: `5474 (2 M)`. -/
noncomputable def safeN (K : ℕ) : ℝ := 5474 * (2 * (safeM K 147 2754 : ℝ))

/-- **The factor of the rate of an injection** down the tower: `2 (5474 (2 M) + 1) + 1`. -/
noncomputable def safeJ (K : ℕ) : ℝ := 2 * (safeN K + 1) + 1

/-- **The factor of the size per level**: `98` times as many columns, `1377 safeLen K 147 + 1` times
as many steps. -/
def safeF (K : ℕ) : ℕ := (1377 * safeLen K 147 + 1) * 98

theorem one_le_safeM (K : ℕ) : (1 : ℝ) ≤ safeM K 147 2754 :=
  Nat.one_le_cast.2 (Nat.mul_pos (Nat.mul_pos (Nat.succ_pos _) (by norm_num)) (by norm_num))

theorem safeC_pos (K : ℕ) : 0 < safeC K := by
  have := one_le_safeM K
  unfold safeC
  positivity

theorem safeN_nonneg (K : ℕ) : 0 ≤ safeN K := by
  unfold safeN
  positivity

theorem safeStep_nonneg (M : ℕ) {ρ : Bool → ℝ} (hρ : 0 ≤ ρ) : 0 ≤ safeStep M ρ := by
  have h1 : 1 ≤ (1 + ρ false) ^ M := one_le_pow₀ (le_add_of_nonneg_right (hρ false))
  have h2 : 1 ≤ 1 + ρ true := le_add_of_nonneg_right (hρ true)
  rintro (_ | _)
  · exact sub_nonneg.2 h1
  · exact sub_nonneg.2 (one_le_mul_of_one_le_of_one_le h2 h1)

variable {m : ℕ} {Out : Type} {Adj : ℕ × Bool → ℕ × Bool → Prop} {r : SwapRule} {K N : ℕ}

/-! ### The level reduction -/

section Level

variable [DecidableEq Out] {T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out} {ν : Out → ℝ} {e : ℝ}

/-- **The level reduction with safe SWAPs** (Lemma 15.7 with Section 15.2.2): the rates `ρ` of the
next level become `fragStep (safeC K) (safeN K) 1 ρ`. -/
theorem QSpec.SharpClose.safeNext [NeZero m] (h : IsLines Adj T N) (hr : IsSwapRule Adj r K)
    {ρ : Bool → ℝ} (hρ : 0 ≤ ρ) (hc : safeC K * ρ false ≤ 1 / 2)
    (hω : 8 * (ρ true + 2 * (safeN K + 1) * ρ false) ≤ 1)
    (hs : QSpec.SharpClose.{w} T.spec
      (fun j => fragStep (safeC K) (safeN K) 1 ρ (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} (T.safeNext hr N).spec
      (fun y => ρ ((T.safeNext hr N).spec.injKind y)) ν e := by
  have hM := one_le_safeM K
  have hc0 : 0 ≤ ρ false := hρ false
  have ht0 : 0 ≤ ρ true := hρ true
  have hsort := Tuple.monotone_sort T.safeTime
  have hrt := h.isRoutable hr
  unfold safeC safeN at hs
  unfold safeC at hc
  unfold safeN at hω
  set M := safeM K 147 2754 with hMdef
  set x := safeStep M ρ with hx
  have hx0 : 0 ≤ x := safeStep_nonneg M hρ
  have hMc : 118809984 * (M * ρ false) ≤ 1 / 2 := by
    have h1 : (M : ℝ) * ρ false ≤ M ^ 2 * ρ false :=
      mul_le_mul_of_nonneg_right (by nlinarith) hc0
    nlinarith
  have hMc0 : 0 ≤ M * ρ false := mul_nonneg M.cast_nonneg hc0
  have hx1 : x false ≤ 2 * M * ρ false := QHam.one_add_pow_sub_one_le M hc0 (by linarith)
  have hx0' : 0 ≤ x false := hx0 false
  have hxt : x true = ρ true + (1 + ρ true) * x false := by
    simp only [hx, safeStep]
    ring
  have hx2 : x true ≤ ρ true + 2 * (2 * M * ρ false) := by
    rw [hxt]
    have : ρ true ≤ 1 := by nlinarith
    nlinarith
  refine QSpec.SharpClose.safeSwap (hrt.relist hsort) h.isDense.relist
    (fun j => h.safeTime_lt _) (h.2.1.compile.relist hrt.1 hsort) hρ
    (QSpec.SharpClose.relist hrt.1 hsort (ρ := fun y => x (T.spec.compile.injKind y))
      (fun y => hx0 _) (QSpec.SharpClose.compile hx0 (by linarith) (by linarith)
        (hs.anti (fun j => ?_) fun j => ?_)))
  · exact mapsTo_fragStep (by norm_num) (by norm_num) 1 hx0 _
  · have h2 : x false ^ (1 + 1) ≤ (2 * M) ^ 2 * ρ false ^ (1 + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hx0' hx1 2
    cases T.spec.injKind j <;> simp only [fragStep] <;> linarith

end Level

/-! ### The tower -/

/-- The number of columns of the level `l`. -/
def safeWidth (m : ℕ) : ℕ → ℕ
  | 0 => m
  | l + 1 => 98 * safeWidth m l

/-- The number of time steps of the level `l`. -/
def safeSteps (K N : ℕ) : ℕ → ℕ
  | 0 => N
  | l + 1 => 1 + safeLen K 147 * (1377 * safeSteps K N l)

instance neZero_safeWidth (m : ℕ) [NeZero m] : ∀ l, NeZero (safeWidth m l)
  | 0 => inferInstanceAs (NeZero m)
  | l + 1 => ⟨Nat.mul_ne_zero (by norm_num) (neZero_safeWidth m l).out⟩

/-- **The tower on two lines with safe SWAPs at every level** (Sections 15.2.2, 15.2.3), over a
circuit of `N` time steps on `m` columns. -/
noncomputable def SiteSpec.safeTower [NeZero m] (T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out)
    (hr : IsSwapRule Adj r K) (N : ℕ) :
    (l : ℕ) → SiteSpec (ℕ × Bool) (Fin (safeWidth m l) × Bool) Out
  | 0 => T
  | l + 1 => (safeTower T hr N l).safeNext hr (safeSteps K N l)

section Tower

variable [NeZero m] {T : SiteSpec (ℕ × Bool) (Fin m × Bool) Out}

/-- **Every level of the tower is a circuit on two lines with nearest-neighbour `CNOT`s.** -/
theorem IsLines.safeTower (h : IsLines Adj T N) (hr : IsSwapRule Adj r K) :
    ∀ l, IsLines Adj (T.safeTower hr N l) (safeSteps K N l)
  | 0 => h
  | l + 1 => (safeTower h hr l).safeNext hr

/-- **The size of the levels**: a factor `safeF K` per level. -/
theorem size_safeTower_le (h : IsLines Adj T N) (hr : IsSwapRule Adj r K) (hN : 1 ≤ N) (l : ℕ) :
    (T.safeTower hr N l).n + 2 ≤ safeF K ^ l * (N * (2 * m)) := by
  have key : ∀ l, 1 ≤ safeSteps K N l ∧
      safeSteps K N l * (2 * safeWidth m l) ≤ safeF K ^ l * (N * (2 * m)) := by
    intro l
    induction l with
    | zero => exact ⟨hN, by rw [pow_zero, one_mul]; exact le_rfl⟩
    | succ l ih =>
      refine ⟨Nat.le_add_right _ _, ?_⟩
      have h1 : safeSteps K N (l + 1) ≤ (1377 * safeLen K 147 + 1) * safeSteps K N l := by
        rw [safeSteps, add_mul, one_mul, mul_left_comm, ← mul_assoc]
        have := ih.1
        omega
      calc safeSteps K N (l + 1) * (2 * (98 * safeWidth m l))
          ≤ (1377 * safeLen K 147 + 1) * safeSteps K N l * (2 * (98 * safeWidth m l)) :=
            Nat.mul_le_mul_right _ h1
        _ = safeF K * (safeSteps K N l * (2 * safeWidth m l)) := by unfold safeF; ring
        _ ≤ safeF K * (safeF K ^ l * (N * (2 * m))) := Nat.mul_le_mul_left _ ih.2
        _ = _ := by rw [pow_succ]; ring
  exact (h.safeTower hr l).size_le.trans (key l).2

variable [DecidableEq Out] {ν : Out → ℝ} {e : ℝ}

/-- **The two rates down the tower**: below the stated bounds, the bounds for the level `0` at the
rates iterated `l` times hold for the level `l`. -/
theorem QSpec.SharpClose.safeTower (h : IsLines Adj T N) (hr : IsSwapRule Adj r K) :
    ∀ (l : ℕ) {ρ : Bool → ℝ}, 0 ≤ ρ → safeC K * ρ false ≤ 1 / 2 →
      8 * (ρ true + 2 * (safeN K + 1) * ρ false) ≤ 1 →
      QSpec.SharpClose.{w} T.spec
        (fun j => (fragStep (safeC K) (safeN K) 1)^[l] ρ (T.spec.injKind j)) ν e →
      QSpec.SharpClose.{w} (T.safeTower hr N l).spec
        (fun y => ρ ((T.safeTower hr N l).spec.injKind y)) ν e
  | 0, _, _, _, _, hs => hs
  | l + 1, ρ, hρ, hc, hω, hs => by
    have hC := safeC_pos K
    have hN := safeN_nonneg K
    have hc0 : 0 ≤ ρ false := hρ false
    have hNc : 0 ≤ safeN K * ρ false := mul_nonneg hN hc0
    have h1 : safeC K * ρ false ^ 2 ≤ ρ false / 2 := by nlinarith
    have h2 : 0 ≤ safeC K * ρ false ^ 2 := by positivity
    refine SharpClose.safeNext (h.safeTower hr l) hr hρ hc hω
      (safeTower h hr l (mapsTo_fragStep hC.le hN 1 hρ) ?_ ?_ ?_)
    · simp only [fragStep]
      nlinarith
    · simp only [fragStep]
      rw [show 1 + 1 = 2 from rfl]
      nlinarith
    · simp only [← Function.iterate_succ_apply]
      exact hs

end Tower

/-! ### The tower over a routed circuit -/

section Routed

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {n : ℕ} {A : QSpec D n Out}
  {σ : Fin (n + 2) → ℕ} {col : D ≃ Fin m} {H : ℕ} [NeZero m]

/-- **The tower over a routed circuit**: the level `l` of the tower over the circuit `A`, run in the
steps `σ` with safe SWAPs, its qubits at the columns `col` of the bottom line, its `CNOT`s on
qubits less than `H` columns apart. -/
noncomputable def QSpec.safeRouted (A : QSpec D n Out) (hσ : Monotone σ) (hr : IsSwapRule Adj r K)
    (col : D ≃ Fin m) (H N l : ℕ) : SiteSpec (ℕ × Bool) (Fin (safeWidth m l) × Bool) Out :=
  (A.safeSwap hσ hr col H N).safeTower hr (1 + safeLen K H * N) l

/-- **Every level over a routed circuit is a circuit on two lines with nearest-neighbour
`CNOT`s.** -/
theorem QSpec.IsRoutable.isLines_safeRouted (h : A.IsRoutable σ col H) (hσ : Monotone σ)
    (hr : IsSwapRule Adj r K) (N l : ℕ) :
    IsLines Adj (A.safeRouted hσ hr col H N l) (safeSteps K (1 + safeLen K H * N) l) :=
  (h.isLines hσ hr N).safeTower hr l

/-- **The size of the levels over a routed circuit** of `N` steps on `m` columns. -/
theorem QSpec.IsRoutable.size_safeRouted_le (h : A.IsRoutable σ col H) (hσ : Monotone σ)
    (hr : IsSwapRule Adj r K) (N l : ℕ) :
    (A.safeRouted hσ hr col H N l).n + 2 ≤
      safeF K ^ l * ((1 + safeLen K H * N) * (2 * m)) :=
  size_safeTower_le (h.isLines hσ hr N) hr (Nat.le_add_right 1 _) l

variable [DecidableEq Out] {ν : Out → ℝ} {e : ℝ}

/-- **The bounds at a level of the tower over a routed circuit** (Theorem 10.4 with
Section 15.2.3). Let `p` satisfy `safeC K p ≤ 1 / 2` and `8 safeJ K p ≤ 1`. If the good fault paths
of a circuit `A` that resets every qubit first have the outcome law `ν` and its bad ones the
amplitude `e` at the rate `(1 + y) ^ M - 1` of an ordinary location and
`(1 + safeJ K p) (1 + y) ^ M - 1` of an injection, `y = (C p) ^ (2 ^ l) / C`, `C = safeC K`,
`M = safeM K H N` for `N` steps and `CNOT`s on qubits less than `H` columns apart, then the same
holds for the level `l` at the rate `p` of every location. -/
theorem QSpec.SharpClose.safeRouted (h : A.IsRoutable σ col H) (hσ : Monotone σ)
    (hN : ∀ j, σ j < N) (hA : A.ResetFirst) (hr : IsSwapRule Adj r K) {p : ℝ}
    (hp : 0 ≤ p) (hc : safeC K * p ≤ 1 / 2) (hJ : 8 * (safeJ K * p) ≤ 1) (l : ℕ)
    (hs : QSpec.SharpClose.{w} A (fun j => safeStep (safeM K H N)
      (fun b => if b then safeJ K * p else 1 / safeC K * (safeC K * p) ^ 2 ^ l) (A.injKind j))
        ν e) : QSpec.SharpClose.{w} (A.safeRouted hσ hr col H N l).spec (fun _ => p) ν e := by
  have hC := safeC_pos K
  have hN' := safeN_nonneg K
  have hp' : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp
  have hJ' : 8 * (p + 2 * (safeN K + 1) * p) ≤ 1 := by
    unfold safeJ at hJ
    linarith
  have hit := (mapsTo_fragStep (N := safeN K) hC.le hN' 1).iterate l hp'
  refine SharpClose.safeTower (ρ := fun _ => p) (h.isLines hσ hr N) hr l hp' hc hJ'
    (SharpClose.safeSwap (G := N) h (fun _ _ _ _ h1 h2 => absurd h1 (by omega)) hN hA hit
      (hs.anti (fun j => safeStep_nonneg _ hit _) fun j => ?_))
  set z := (fragStep (safeC K) (safeN K) 1)^[l] fun _ => p with hz
  have h0 : z false = 1 / safeC K * (safeC K * p) ^ 2 ^ l := iterate_fragStep_false hC.ne' _ _
  have h1 : z true ≤ safeJ K * p := (iterate_fragStep_true_le hC hN' hp' hc l).trans (le_of_eq (by
    unfold safeJ
    ring))
  have h2 : 0 ≤ z false := hit false
  cases A.injKind j with
  | false =>
    simp only [safeStep, Bool.false_eq_true, ite_false]
    rw [h0]
  | true =>
    simp only [safeStep, Bool.false_eq_true, ite_false, ite_true]
    rw [← h0]
    exact sub_le_sub_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) _

end Routed

/-! ### The level `0` -/

section Base

variable {D : Type} [Fintype D] [DecidableEq D] [Nonempty D] {n : ℕ} (A : QSpec D n Out)

instance neZero_card : NeZero (Fintype.card D) := ⟨Fintype.card_ne_zero⟩

omit [Nonempty D] in
/-- A circuit run one location at a time can be run with safe SWAPs. -/
theorem QSpec.isRoutable_val :
    A.IsRoutable (fun j => j.val) (Fintype.equivFin D) (Fintype.card D) := by
  refine ⟨A.isSched_val, fun j a _ b _ => ?_, fun i j hij he => absurd (Fin.ext he) hij⟩
  have h1 := (Fintype.equivFin D a).isLt
  have h2 := (Fintype.equivFin D b).isLt
  unfold colDist
  omega

/-- **The level `0`**: the circuit `A` run one location at a time on two lines, its qubits at the
columns `0, 1, …` of the bottom line, its `CNOT`s performed with safe SWAPs. -/
noncomputable def QSpec.safeBase (hr : IsSwapRule Adj r K) :
    SiteSpec (ℕ × Bool) (Fin (Fintype.card D) × Bool) Out :=
  A.safeSwap (σ := fun j => j.val) (fun _ _ h => h) hr (Fintype.equivFin D) (Fintype.card D) (n + 2)

/-- The number of time steps of the level `0` of a circuit of `n` locations on `c` qubits. -/
def baseSteps (K c n : ℕ) : ℕ := 1 + safeLen K c * n

/-- **The level `0` is a circuit on two lines.** -/
theorem QSpec.isLines_safeBase (hr : IsSwapRule Adj r K) :
    IsLines Adj (A.safeBase hr) (baseSteps K (Fintype.card D) (n + 2)) :=
  A.isRoutable_val.isLines _ hr _

/-- **The fault-tolerant circuit on two lines with safe SWAPs** for a circuit `A`: the level `l` of
the tower over the circuit `A` on two lines. -/
noncomputable def QSpec.safeFT (hr : IsSwapRule Adj r K) (l : ℕ) :
    SiteSpec (ℕ × Bool) (Fin (safeWidth (Fintype.card D) l) × Bool) Out :=
  (A.safeBase hr).safeTower hr (baseSteps K (Fintype.card D) (n + 2)) l

/-- **Every level over a circuit is a circuit on two lines with nearest-neighbour `CNOT`s.** -/
theorem QSpec.isLines_safeFT (hr : IsSwapRule Adj r K) (l : ℕ) :
    IsLines Adj (A.safeFT hr l) (safeSteps K (baseSteps K (Fintype.card D) (n + 2)) l) :=
  (A.isLines_safeBase hr).safeTower hr l

variable {A} [DecidableEq Out] {ν : Out → ℝ} {e : ℝ}

/-- **The bounds at a level of the tower over a circuit** (Theorem 10.4 with Section 15.2.3). Let
`p` satisfy `safeC K p ≤ 1 / 2` and `8 safeJ K p ≤ 1`. If the good fault paths of a circuit `A` that
resets every qubit first have the outcome law `ν` and its bad ones the amplitude `e` at the rate
`(1 + y) ^ M - 1` of an ordinary location and `(1 + safeJ K p) (1 + y) ^ M - 1` of an injection,
`y = (C p) ^ (2 ^ l) / C`, `C = safeC K`, `M = safeM K c (n + 2)` for the `c` qubits of `A`, then
the same holds for the level `l` at the rate `p` of every location. -/
theorem QSpec.SharpClose.safeBase_tower (hA : A.ResetFirst) (hr : IsSwapRule Adj r K) {p : ℝ}
    (hp : 0 ≤ p) (hc : safeC K * p ≤ 1 / 2) (hJ : 8 * (safeJ K * p) ≤ 1) (l : ℕ)
    (hs : QSpec.SharpClose.{w} A (fun j => safeStep (safeM K (Fintype.card D) (n + 2))
      (fun b => if b then safeJ K * p else 1 / safeC K * (safeC K * p) ^ 2 ^ l) (A.injKind j))
        ν e) : QSpec.SharpClose.{w} (A.safeFT hr l).spec (fun _ => p) ν e :=
  SharpClose.safeRouted A.isRoutable_val (fun _ _ h => h) (fun j => j.isLt) hA hr hp hc hJ l hs

end Base

end MemTower

end HilbertMB
