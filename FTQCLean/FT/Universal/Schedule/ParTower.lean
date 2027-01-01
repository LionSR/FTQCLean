/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Schedule.ParAbsorb
import FTQCLean.FT.Universal.Schedule.ParWindow

/-!
# The tower of Steane compilations with wait locations, and its level reduction

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 with
Definition 10.1 (item 3), Definitions 10.3, 10.5, 10.6, Sections 14.3, 14.7.2 (eqs. (14.52) to
(14.57)) and 15.5.1.

A scheduled circuit `TSpec` is a circuit of the memory model with a time step for every
location. One level of the tower (`TSpec.next`) compiles it into the Steane code, schedules the
compiled circuit by windows (`QSpec.ctime`) and fills every idle step with a wait location
(`QSpec.wfill`). Every level from the first on is a valid schedule without idle steps: every
qubit that is stored carries a location at every time step, noisy like the others.

The level reduction is that of the tower without waits, after the waits before a location
have been counted as faults of that location: a location of the compiled circuit is preceded
by at most `1835` waits, so the rate `q` of the ordinary locations becomes `1836 q` before the
count of pairs of faults in an extended rectangle. With `C_w = C(1363, 2) · 1836 ^ 2`:

* an ordinary location of rate `q` at one level has the rate `C_w q ^ 2` at the level below;
* an injection keeps a rate linear in the physical rate, `(2 · (20 · 1836 + 1) + 1) p`.

## Main definitions

* `TSpec`, `TSpec.next`, `wtower`: scheduled circuits, one level, the tower.
* `wC`, `wInj`: the constants `C(1363, 2) · 1836 ^ 2` and `73443`.

## Main statements

* `isSched_wtower`, `isFull_wtower`, `resetFirst_wtower`: the levels are scheduled, full, and
  reset every qubit before using it.
* `TSpec.profileReduces_next`: one level maps the two rates by `fragStep`.
* `exists_advNoise_wtower`: noise of rate `p` on the level `l` is noise on the level `0` with
  the rates `(C_w p) ^ (2 ^ l) / C_w` and `73443 p`, when `C_w p ≤ 1 / 2`.
* `wtower_card_le`: the level `l` has at most `(1836 · 459) ^ l` locations per location.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

/-- **A scheduled circuit**: a circuit of the memory model with a time step for every
location. -/
structure TSpec (Q : Type) [Fintype Q] [DecidableEq Q] (Out : Type) where
  /-- The circuit has the locations `0, …, n + 1`. -/
  n : ℕ
  /-- The circuit. -/
  spec : QSpec Q n Out
  /-- The time step of each location. -/
  time : Fin (n + 2) → ℕ

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type}

/-- **One level with wait locations**: the Steane compilation, scheduled by windows of `459`
steps, every idle step filled with a wait location. -/
noncomputable def TSpec.next (T : TSpec Q Out) : TSpec (Q × MQ) Out where
  n := T.spec.compile.wn (T.spec.ctime T.time)
  spec := T.spec.compile.wfill (T.spec.ctime T.time)
  time := T.spec.compile.wtime (T.spec.ctime T.time)

/-- **The tower with wait locations**: the scheduled circuit after `k` levels. -/
noncomputable def wtower (T : TSpec Q Out) : ∀ k, TSpec (towerQ Q k) Out
  | 0 => T
  | k + 1 => (wtower T k).next

theorem TSpec.isSched_next {T : TSpec Q Out} (h : T.spec.IsSched T.time) :
    T.next.spec.IsSched T.next.time :=
  QSpec.isSched_wfill (QSpec.isSched_compile h)

theorem TSpec.isFull_next {T : TSpec Q Out} (h : T.spec.IsSched T.time) :
    T.next.spec.IsFull T.next.time :=
  QSpec.isFull_wfill (QSpec.isSched_compile h)

theorem TSpec.resetFirst_next {T : TSpec Q Out} (h : T.spec.ResetFirst) :
    T.next.spec.ResetFirst :=
  QSpec.resetFirst_wfill h.compile _

/-- **Every level of the tower is a valid schedule.** -/
theorem isSched_wtower {T : TSpec Q Out} (h : T.spec.IsSched T.time) :
    ∀ k, (wtower T k).spec.IsSched (wtower T k).time
  | 0 => h
  | k + 1 => TSpec.isSched_next (isSched_wtower h k)

/-- **Every level of the tower is without idle steps**, if the level `0` is. -/
theorem isFull_wtower {T : TSpec Q Out} (h : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) : ∀ k, (wtower T k).spec.IsFull (wtower T k).time
  | 0 => hF
  | k + 1 => TSpec.isFull_next (isSched_wtower h k)

/-- **Every level of the tower resets every qubit before using it**, if the level `0` does. -/
theorem resetFirst_wtower {T : TSpec Q Out} (h : T.spec.ResetFirst) :
    ∀ k, (wtower T k).spec.ResetFirst
  | 0 => h
  | k + 1 => TSpec.resetFirst_next (resetFirst_wtower h k)

/-- **The constant of the level reduction with wait locations**: the number of pairs of
locations of the largest extended rectangle, times the square of the largest number of
locations (waits and itself) a location stands for. -/
def wC : ℕ := (1363).choose 2 * 1836 ^ 2

/-- **The factor of the rate of an injection**: `2 (20 · 1836 + 1) + 1`. -/
def wInj : ℕ := 73443

/-- **One level multiplies the number of locations by at most `1836 · 459`.** -/
theorem TSpec.next_card_le {T : TSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) : T.next.n + 2 ≤ 1836 * 459 * (T.n + 2) := by
  change T.spec.compile.wn (T.spec.ctime T.time) + 2 ≤ _
  rw [QSpec.wn_add_two]
  have h1 := Finset.sum_le_card_nsmul Finset.univ _ 1836
    fun y _ => QSpec.wlen_compile_le hS hF y
  have h2 := T.spec.nc_add_two_le
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  nlinarith

/-- **The size of the level `l` of the tower**: at most `(1836 · 459) ^ l` locations per
location of the level `0`. -/
theorem wtower_card_le {T : TSpec Q Out} (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) : ∀ l, (wtower T l).n + 2 ≤ (1836 * 459) ^ l * (T.n + 2)
  | 0 => by simp [wtower]
  | l + 1 => by
    have h := TSpec.next_card_le (isSched_wtower hS l) (isFull_wtower hS hF l)
    have ih := wtower_card_le hS hF l
    calc (wtower T (l + 1)).n + 2 ≤ 1836 * 459 * ((wtower T l).n + 2) := h
      _ ≤ 1836 * 459 * ((1836 * 459) ^ l * (T.n + 2)) := Nat.mul_le_mul_left _ ih
      _ = (1836 * 459) ^ (l + 1) * (T.n + 2) := by ring

variable [Fintype Out] [DecidableEq Out]

/-- **One level maps the two rates by `fragStep`** (Theorem 14.6 with wait locations): noise
with the rates `r` on the next level is noise on the circuit with the rate
`C_w (r false) ^ 2` at the ordinary locations and
`r true + 20 · 1836 r false + C_w (r false) ^ 2` at the injections. -/
theorem TSpec.profileReduces_next [Nonempty Q] (T : TSpec Q Out)
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (T.next.spec.circuit.noisyViewAny T.next.spec.layout.blk)
      (T.spec.circuit.noisyViewAny T.spec.layout.blk) T.next.spec.injKind T.spec.injKind r
      (fragStep (wC : ℝ) (20 * 1836) 1 r) := by
  intro ν hν
  have hr' : (0 : Bool → ℝ) ≤ fun b => if b then r true else (1836 : ℕ) * r false := by
    intro b
    cases b
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  obtain ⟨ν₁, h1, hν₁⟩ := T.spec.compile.profileReduces_wfill (T.spec.ctime T.time)
    (D := 1836) (QSpec.wlen_compile_le hS hF) I hr ν hν
  obtain ⟨ν₀, h0, hν₀⟩ := T.spec.cmLevelF.profileReduces (A := 1363) (N := 20)
    (fun j => (T.spec.cmLevelF.card_exRecPre_le j).trans (T.spec.card_exRec_le j _))
    T.spec.compile.injKind T.spec.injKind
    (fun _ hj => T.spec.cmLevelF_frag_eq_empty hj) (fun _ _ hx hxf => T.spec.cmLevelF_ord hx hxf)
    T.spec.card_fragPre_inj_le T.spec.card_fragPre_ord_le I hr' ν₁ hν₁
  refine ⟨ν₀, h0.trans h1, fun L => (hν₀ L).trans_eq ?_⟩
  have key : fragStep ((1363).choose (1 + 1) : ℕ) (20 : ℕ) 1
      (fun b => if b then r true else (1836 : ℕ) * r false) =
      fragStep (wC : ℝ) (20 * 1836) 1 r := by
    unfold wC
    generalize (1363).choose (1 + 1) = c
    funext b
    cases b <;> simp only [fragStep, Bool.false_eq_true, ite_false, ite_true, Nat.cast_mul,
      Nat.cast_pow, Nat.cast_ofNat] <;> ring
  rw [key]

/-- **Theorem 10.4 for the tower with wait locations, level reduction.** If the level `0` is a
valid schedule without idle steps and `C_w p ≤ 1 / 2`, noise of rate `p` on the level `l`,
wait locations included, is noise on the level `0` with the rate `(C_w p) ^ (2 ^ l) / C_w` at
the ordinary locations and `73443 p` at the injections. -/
theorem exists_advNoise_wtower [Nonempty Q] (T : TSpec Q Out) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (wC : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((wtower T l).spec.circuit.noisyViewAny (wtower T l).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if T.spec.injKind L = true then (wInj : ℝ) * p
        else 1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l := by
  have hC : (0 : ℝ) < wC :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos (by norm_num)) (by norm_num))
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, h1, h2⟩ := exists_advNoise_zero_of_profileReduces
    (N := fun k => (wtower T k).spec.circuit.noisyViewAny (wtower T k).spec.layout.blk)
    (kind := fun k => (wtower T k).spec.injKind)
    (mapsTo_fragStep hC.le (by norm_num) 1)
    (fun k _ hr => (wtower T k).profileReduces_next (isSched_wtower hS k)
      (isFull_wtower hS hF k) I hr) l (fun _ => p) hx ν hν
  refine ⟨ν₀, h1, fun L => (h2 L).trans ?_⟩
  split_ifs with hL
  · rw [show (wtower T 0).spec.injKind L = true from hL]
    refine (iterate_fragStep_true_le hC (by norm_num) hx hp l).trans_eq ?_
    simp only [wInj]
    push_cast
    ring
  · rw [show (wtower T 0).spec.injKind L = false from Bool.eq_false_iff.2 hL]
    exact (iterate_fragStep_false hC.ne' _ l).le

end MemTower

end HilbertMB
