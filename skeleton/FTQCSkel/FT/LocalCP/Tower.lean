/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LocalCP.Sched
import FTQCSkel.FT.LocalCP.WalkReal

/-!
# The level reduction of the tower on two lines with CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (L14262–14355): the threshold for a local architecture is that of the
concatenated protocol, with gadgets made larger by the `SWAP`s; the level reduction of
Theorem 14.6 (Section 14.7.2) with the faults of Definitions 10.2, 10.3 and Lemma 14.5.

One level of the tower on two lines (`LSpec.next`) maps adversarial noise of rates `r` to
noise on the level below with the rates `fragStep lC (20 · 1030 · lD) 1 r`
(`LSpec.profileReduces_next`), in three steps:

1. the wait locations are absorbed into the locations they precede, at most `lD` per location
   (`QSpec.profileReduces_wfill`, `LSpec.wlen_next_le`);
2. the blocks of the conversion to two lines are absorbed into the locations of the compiled
   circuit, at most `1030` per location (`QSpec.profileReduces_lconv`);
3. the level reduction of the compiled circuit with injections (`cmLevelF`, as in
   `TSpec.profileReduces_next`).

**Scope restriction (class of noise):** block-local CP faults seeing the selected gate, every
qubit with its own environment, the lanes of a data qubit its own (see
`FTQCSkel.FT.LocalCP.WalkReal`).

## Main definitions

* `lC`, `lInj`: the constant of the level reduction and the factor of the rate of an
  injection.

## Main statements

* `LSpec.profileReduces_next`: one level.
* `exists_advNoise_ltower`: noise of rate `p` on the level `l` is noise on the level `0` with
  the rate `(lC p) ^ (2 ^ l) / lC` at the ordinary locations and `lInj p` at the injections.
-/

open Finset

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC

/-- **The constant of the level reduction on two lines**: the number of pairs of locations of the
largest extended rectangle, times the square of the largest number of locations (waits, walk and
itself) a location stands for. -/
def lC : ℕ := (1363).choose 2 * (1030 * lD) ^ 2

/-- **The factor of the rate of an injection on two lines**: `2 (20 · 1030 · lD + 1) + 1`. -/
def lInj : ℕ := 2 * (20 * (1030 * lD) + 1) + 1

variable {Q : Type} [Fintype Q] [DecidableEq Q] {Out : Type} [Fintype Out] [DecidableEq Out]

/-- **One level on two lines maps the two rates by `fragStep`** (Theorem 14.6 on two lines):
noise with the rates `r` on the next level is noise on the level with the rate
`lC (r false) ^ 2` at the ordinary locations and
`r true + 20 · 1030 · lD r false + lC (r false) ^ 2` at the injections. -/
theorem LSpec.profileReduces_next [Nonempty Q] (T : LSpec Q Out)
    (hS : T.spec.IsSched T.time) (hF : T.spec.IsFull T.time) (I : Type) [Fintype I]
    {r : Bool → ℝ} (hr : 0 ≤ r) :
    ProfileReduces I (T.next.spec.circuit.noisyViewAny T.next.spec.layout.blk)
      (T.spec.circuit.noisyViewAny T.spec.layout.blk) T.next.spec.injKind T.spec.injKind r
      (fragStep (lC : ℝ) (20 * (1030 * lD)) 1 r) := by
  intro ν hν
  have hr₁ : (0 : Bool → ℝ) ≤ fun b => if b then r true else (lD : ℕ) * r false := by
    intro b
    cases b
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  have hr₂ : (0 : Bool → ℝ) ≤ fun b => if b then r true else (1030 * lD : ℕ) * r false := by
    intro b
    cases b
    · exact mul_nonneg (by positivity) (hr false)
    · exact hr true
  obtain ⟨ν₂, h2, hν₂⟩ := (T.spec.compile.lconv (ncol T.site) 147).profileReduces_wfill
    (T.spec.compile.ltime (ncol T.site) 147 T.ptime) (D := lD) (LSpec.wlen_next_le hS hF) I hr
    ν hν
  obtain ⟨ν₁, h1, hν₁⟩ := T.spec.compile.profileReduces_lconv (ncol T.site) 147 I hr₁ ν₂ hν₂
  have hν₁' : ∀ L, ν₁.rate L ≤ (fun b => if b then r true else (1030 * lD : ℕ) * r false)
      (T.spec.compile.injKind L) := by
    intro L
    refine (hν₁ L).trans_eq ?_
    cases T.spec.compile.injKind L
    · simp only [Bool.false_eq_true, ite_false, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · simp only [ite_true]
  obtain ⟨ν₀, h0, hν₀⟩ := T.spec.cmLevelF.profileReduces (A := 1363) (N := 20)
    (fun j => T.spec.card_exRec_le j _) T.spec.compile.injKind T.spec.injKind
    (fun _ hj => T.spec.cmLevelF_frag_eq_empty hj) (fun _ _ hx hxf => T.spec.cmLevelF_ord hx hxf)
    T.spec.card_fragPre_inj_le T.spec.card_fragPre_ord_le I hr₂ ν₁ hν₁'
  refine ⟨ν₀, h0.trans (h1.trans h2), fun L => (hν₀ L).trans_eq ?_⟩
  unfold lC
  generalize (1363).choose (1 + 1) = c
  cases T.spec.injKind L <;> simp only [fragStep, Bool.false_eq_true, ite_false, ite_true,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] <;> ring

/-- **Theorem 10.4 on two lines, level reduction.** If the level `0` is a valid schedule
without idle steps and `lC p ≤ 1 / 2`, noise of rate `p` on the level `l`, wait locations and
walks included, is noise on the level `0` with the rate `(lC p) ^ (2 ^ l) / lC` at the ordinary
locations and `lInj p` at the injections. -/
theorem exists_advNoise_ltower [Nonempty Q] (T : LSpec Q Out) (hS : T.spec.IsSched T.time)
    (hF : T.spec.IsFull T.time) {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : (lC : ℝ) * p ≤ 1 / 2) (l : ℕ)
    (ν : AdvNoise ((ltower T l).spec.circuit.noisyViewAny (ltower T l).spec.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    ∃ ν₀ : AdvNoise (T.spec.circuit.noisyViewAny T.spec.layout.blk) I, ν₀.out = ν.out ∧
      ∀ L, ν₀.rate L ≤ if T.spec.injKind L = true then (lInj : ℝ) * p
        else 1 / (lC : ℝ) * ((lC : ℝ) * p) ^ 2 ^ l := by
  have hC : (0 : ℝ) < lC :=
    Nat.cast_pos.2 (Nat.mul_pos (Nat.choose_pos (by norm_num)) (by norm_num [lD]))
  have hx : (0 : Bool → ℝ) ≤ fun _ => p := fun _ => hp0
  obtain ⟨ν₀, h1, h2⟩ := exists_advNoise_zero_of_profileReduces
    (N := fun k => (ltower T k).spec.circuit.noisyViewAny (ltower T k).spec.layout.blk)
    (kind := fun k => (ltower T k).spec.injKind)
    (mapsTo_fragStep hC.le (by norm_num [lD]) 1)
    (fun k _ hr => (ltower T k).profileReduces_next (isSched_ltower hS k)
      (isFull_ltower hS hF k) I hr) l (fun _ => p) hx ν hν
  refine ⟨ν₀, h1, fun L => (h2 L).trans ?_⟩
  split_ifs with hL
  · rw [show (ltower T 0).spec.injKind L = true from hL]
    refine (iterate_fragStep_true_le hC (by norm_num [lD]) hx hp l).trans_eq ?_
    simp only [lInj]
    push_cast
    ring
  · rw [show (ltower T 0).spec.injKind L = false from Bool.eq_false_iff.2 hL]
    exact (iterate_fragStep_false hC.ne' _ l).le

end MemTower

end HilbertMB
