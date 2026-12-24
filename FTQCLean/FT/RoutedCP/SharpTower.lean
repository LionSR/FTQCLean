/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.RoutedCP.SharpRates
import FTQCLean.FT.RoutedCP.CoherentTower

/-!
# Coherent noise on a tower of routed circuits with injections of magic states

Gottesman, Section 15.8.3 (Lemma 15.7 and eqs. (15.91)-(15.104)) with Sections 13.2 and 15.2.3. The
levels of a tower of routed circuits with wait locations
(`HilbertMB.MemTower.LevelLayout.tower`) may contain injections of magic states. If the fault paths
of the level `0` split into good ones, all superpositions of which have one outcome law, and bad
ones of small total amplitude at the two rates of the level `0`, then every coherent family of
fault-path operators of the rate `p` of the level `l` has an outcome distribution close to this law.
The rate of the ordinary locations of the level `0` is doubly exponentially small in `l`, that of
the injections is at most a constant times `p`.

## Main definitions

* `HilbertMB.MemTower.sC`, `sJ`: the constants of the two rates.

## Main statements

* `HilbertMB.MemTower.of_iterate_fragStep`: the iteration of a level reduction with two rates.
* `HilbertMB.MemTower.QSpec.SharpClose.compile_attrStep`: the level reduction with a number of
  locations charged to a location.
* `HilbertMB.MemTower.LevelLayout.sharpClose_tower`: the level reduction down the tower.
* `HilbertMB.SteaneKit.cohClose_tower_of_sharpClose`: **the bound at a level of the tower**.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 15.5 and Section 15.8.3, with Sections 13.2, 13.5 and 15.2.3.
-/

open Finset

namespace HilbertMB

namespace MemTower

universe w

/-- **The constant of the level reduction for coherent noise** with injections:
`29702496 (2 M) ^ 2`, `M = (7 K + 1) rD K G`. -/
noncomputable def sC (K G : ℕ) : ℝ := 29702496 * (2 * ((7 * K + 1) * rD K G : ℕ)) ^ 2

/-- The constant of the rate that a level adds to the rate of an injection: `5472 (2 M)`. -/
noncomputable def sN (K G : ℕ) : ℝ := 5472 * (2 * ((7 * K + 1) * rD K G : ℕ))

/-- **The factor of the rate of an injection** down the tower: `2 (5472 (2 M) + 1) + 1`. -/
noncomputable def sJ (K G : ℕ) : ℝ := 2 * (sN K G + 1) + 1

theorem one_le_sM (K G : ℕ) : (1 : ℝ) ≤ ((7 * K + 1) * rD K G : ℕ) :=
  Nat.one_le_cast.2 (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))

theorem sC_pos (K G : ℕ) : 0 < sC K G := by
  have := one_le_sM K G
  unfold sC
  positivity

theorem sN_nonneg (K G : ℕ) : 0 ≤ sN K G := by
  unfold sN
  positivity

/-- **The iteration of a level reduction with two rates**: if a level `k + 1` has a property at the
rates `r` when the level `k` has it at `fragStep C N 1 r`, then every level `k` has it at the rates
`r` when the level `0` has it at the rates iterated `k` times. -/
theorem of_iterate_fragStep {C N : ℝ} (hC : 0 < C) (hN : 0 ≤ N) {P : ℕ → (Bool → ℝ) → Prop}
    (hP : ∀ k {r : Bool → ℝ}, 0 ≤ r → C * r false ≤ 1 / 2 →
      8 * (r true + 2 * (N + 1) * r false) ≤ 1 → P k (fragStep C N 1 r) → P (k + 1) r) :
    ∀ (k : ℕ) {r : Bool → ℝ}, 0 ≤ r → C * r false ≤ 1 / 2 →
      8 * (r true + 2 * (N + 1) * r false) ≤ 1 → P 0 ((fragStep C N 1)^[k] r) → P k r
  | 0, _, _, _, _, h => h
  | k + 1, r, hr, hc, hω, h => by
    have hc0 : 0 ≤ r false := hr false
    have hNc : 0 ≤ N * r false := mul_nonneg hN hc0
    have h1 : C * r false ^ 2 ≤ r false / 2 := by nlinarith
    have h2 : 0 ≤ C * r false ^ 2 := by positivity
    refine hP k hr hc hω
      (of_iterate_fragStep hC hN hP k (mapsTo_fragStep hC.le hN 1 hr) ?_ ?_ ?_)
    · simp only [fragStep]
      nlinarith
    · simp only [fragStep]
      rw [show 1 + 1 = 2 from rfl]
      nlinarith
    · rwa [← Function.iterate_succ_apply]

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  {A : QSpec Q n Out} {ν : Out → ℝ} {e : ℝ}

/-- The bounds at some rates hold at smaller ones. -/
theorem SharpClose.anti {ρ ρ' : Fin (n + 2) → ℝ} (h : SharpClose.{w} A ρ ν e)
    (h0 : ∀ j, 0 ≤ ρ' j) (hle : ∀ j, ρ' j ≤ ρ j) : SharpClose.{w} A ρ' ν e := by
  obtain ⟨𝒢, h1, h2⟩ := h
  exact ⟨𝒢, h1, fun V _ _ W hW => h2 V W fun T =>
    (hW T).trans (prod_le_prod₀ (fun j _ => h0 j) fun j _ => hle j)⟩

/-- **The level reduction with `M` locations charged to a location** (Lemma 15.7): the rates
`attrStep M r` of the compiled circuit become `fragStep (29702496 (2 M) ^ 2) (5472 (2 M)) 1 r`. -/
theorem SharpClose.compile_attrStep [Nonempty Q] {M : ℕ} (hM : (1 : ℝ) ≤ M) {r : Bool → ℝ}
    (hr : 0 ≤ r) (hc : 29702496 * (2 * (M : ℝ)) ^ 2 * r false ≤ 1 / 2) (hω : 8 * r true ≤ 1)
    (h : SharpClose.{w} A
      (fun j => fragStep (29702496 * (2 * (M : ℝ)) ^ 2) (5472 * (2 * (M : ℝ))) 1 r
        (A.injKind j)) ν e) :
    SharpClose.{w} A.compile (fun y => attrStep M r (A.compile.injKind y)) ν e := by
  have hc0 : 0 ≤ r false := hr false
  set x := attrStep M r with hx
  have hx0 : 0 ≤ x := attrStep_nonneg M hr
  have hMc : 65424 * (M * r false) ≤ 1 := by
    have h1 : (M : ℝ) * r false ≤ M ^ 2 * r false :=
      mul_le_mul_of_nonneg_right (by nlinarith) hc0
    nlinarith
  have hx1 : x false ≤ 2 * M * r false := QHam.one_add_pow_sub_one_le M hc0 (by linarith)
  have hx0' : 0 ≤ x false := hx0 false
  refine SharpClose.compile hx0 (by linarith) hω (h.anti (fun j => ?_) fun j => ?_)
  · exact mapsTo_fragStep (by norm_num) (by norm_num) 1 hx0 _
  · have h2 : x false ^ (1 + 1) ≤ (2 * M) ^ 2 * r false ^ (1 + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ hx0' hx1 2
    have hxt : x true = r true := rfl
    change fragStep 29702496 5472 1 x (A.injKind j) ≤ _
    cases A.injKind j <;> simp only [fragStep] <;> [skip; rw [hxt]] <;> linarith

/-- **The step for a routed circuit with wait locations** with two rates. -/
theorem SharpClose.routed {S : Type} {τ : Fin (n + 2) → ℕ} {G : ℕ} (hS : A.IsSched τ)
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G) {R K : ℕ} (rt : Routes Q R K) (site : LQ Q R → S)
    {r : Bool → ℝ} (hr : 0 ≤ r)
    (h : SharpClose.{w} A (fun j => attrStep ((7 * K + 1) * rD K G) r (A.injKind j)) ν e) :
    SharpClose.{w} (A.routed rt τ site).spec
      (fun y => r ((A.routed rt τ site).spec.injKind y)) ν e := by
  refine SharpClose.wfill (S := A.rconv rt) (m := rD K G) (QSpec.wlen_rtime_le hS hG rt) hr
    (SharpClose.rconv rt (attrStep_nonneg _ hr) ?_)
  rwa [attrStep_attrStep, mul_comm (rD K G)]

end QSpec

section Levels

variable {S Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {Out : Type} [DecidableEq Out]
  {R K G : ℕ} (E : LevelLayout S R K G) {T : SiteSpec S Q Out} {ν : Out → ℝ} {e : ℝ}

/-- **The level reduction with two rates** (Lemma 15.7): the rates `r` of the next level become
`fragStep (sC K G) (sN K G) 1 r`. -/
theorem LevelLayout.sharpClose_next (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time)
    {r : Bool → ℝ} (hr : 0 ≤ r) (hc : sC K G * r false ≤ 1 / 2) (hω : 8 * r true ≤ 1)
    (h : QSpec.SharpClose.{w} T.spec
      (fun j => fragStep (sC K G) (sN K G) 1 r (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} (E.next T).spec (fun y => r ((E.next T).spec.injKind y)) ν e :=
  QSpec.SharpClose.routed (E.isSched_segTime hS) (E.gap_segTime_le hS hF) _ _ hr
    (QSpec.SharpClose.compile_attrStep (one_le_sM K G) hr hc hω h)

/-- **The two rates down the tower**: below the stated bounds, the bounds for the level `0` at the
rates iterated `k` times hold for the level `k`. -/
theorem LevelLayout.sharpClose_tower (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time)
    (k : ℕ) {r : Bool → ℝ} (hr : 0 ≤ r) (hc : sC K G * r false ≤ 1 / 2)
    (hω : 8 * (r true + 2 * (sN K G + 1) * r false) ≤ 1)
    (h : QSpec.SharpClose.{w} T.spec
      (fun j => (fragStep (sC K G) (sN K G) 1)^[k] r (T.spec.injKind j)) ν e) :
    QSpec.SharpClose.{w} (E.tower T k).spec (fun y => r ((E.tower T k).spec.injKind y)) ν e :=
  of_iterate_fragStep (sC_pos K G) (sN_nonneg K G)
    (P := fun k r => QSpec.SharpClose.{w} (E.tower T k).spec
      (fun y => r ((E.tower T k).spec.injKind y)) ν e)
    (fun k {r} hr hc hω h => E.sharpClose_next (E.isSched_tower hS k) (E.isFull_tower hS hF k) hr
      hc (by
        have := mul_nonneg (mul_nonneg zero_le_two (add_nonneg (sN_nonneg K G) zero_le_one))
          (hr false)
        linarith) h) k hr hc hω h

end Levels

end MemTower

namespace SteaneKit

open MemTower Kit ACircuit

universe w

variable {S Q : Type} [Fintype Q] [DecidableEq Q] [Nonempty Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out] {R K G : ℕ}

/-- **The bound at a level of a tower of routed circuits with injections** (Gottesman, Theorem 15.5
with Sections 13.2 and 15.2.3). Let the level `0` be the circuit `A` in a valid schedule in which a
qubit waits for at most `G₀` steps, its `CNOT`s routed, filled with wait locations, and let the rate
`p` satisfy `sC K G p ≤ 1 / 2` and `8 sJ K G p ≤ 1`. If the good fault paths of `A` have the
outcome law `ν` and its bad ones the amplitude `e` at the rate
`(1 + (C p) ^ (2 ^ l) / C) ^ M₀ - 1` of an ordinary location, `C = sC K G`,
`M₀ = (7 K₀ + 1) rD K₀ G₀`, and `sJ K G p` of an injection, then every coherent family of
fault-path operators of the rate `p` of the level `l`, its locations listed in the order of their
time steps, has an outcome distribution within `e (2 + 3 e)` of `ν`. -/
theorem cohClose_tower_of_sharpClose (E : LevelLayout S R K G) {A : QSpec Q n Out}
    {τ : Fin (n + 2) → ℕ} (hS : A.IsSched τ) {R₀ K₀ G₀ : ℕ}
    (hG : ∀ j q, q ∈ A.blk j → A.gap τ j q ≤ G₀) (rt : Routes Q R₀ K₀) (site : LQ Q R₀ → S) {p : ℝ}
    (hp : 0 ≤ p) (hle : sC K G * p ≤ 1 / 2) (hJ : 8 * (sJ K G * p) ≤ 1) {ν : Out → ℝ}
    (hν : IsProbDist ν) {e : ℝ} (l : ℕ)
    (h : QSpec.SharpClose.{w} A (fun j => if A.injKind j = true then sJ K G * p else
      (1 + 1 / sC K G * (sC K G * p) ^ 2 ^ l) ^ ((7 * K₀ + 1) * rD K₀ G₀) - 1) ν e) :
    CohClose.{w} (circOf (u := True) (E.tower (A.routed rt τ site) l).listed.spec
      (fun _ => injOK_true _)) p ν (e * (2 + 3 * e)) := by
  have hS₀ := QSpec.isSched_routed hS rt site
  have hC := sC_pos K G
  have hN := sN_nonneg K G
  have hp' : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp
  have hJ' : 8 * (p + 2 * (sN K G + 1) * p) ≤ 1 := by
    unfold sJ at hJ
    linarith
  refine cohClose_relist (E.isSched_tower hS₀ l) (Tuple.monotone_sort _) (fun _ => injOK_true _) _
    hp (QSpec.SharpClose.cohClose (fun _ => injOK_true _) ?_ hν)
  have hit := (mapsTo_fragStep (N := sN K G) hC.le hN 1).iterate l hp'
  refine E.sharpClose_tower hS₀ (QSpec.isFull_routed hS rt site) l (r := fun _ => p) hp' hle hJ'
    (QSpec.SharpClose.routed hS hG rt site hit (h.anti (fun j => ?_) fun j => ?_))
  · exact attrStep_nonneg _ hit _
  · cases A.injKind j with
    | false =>
      rw [ite_eq_right Bool.false_ne_true]
      simp only [attrStep]
      rw [iterate_fragStep_false hC.ne']
    | true =>
      rw [ite_eq_left rfl]
      refine (iterate_fragStep_true_le hC hN hp' hle l).trans (le_of_eq ?_)
      unfold sJ
      ring

end SteaneKit

end HilbertMB
