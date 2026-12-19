/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Generic.DecTower

/-!
# Concatenated protocols and Theorem 14.7

A *concatenated protocol* in the sense of Gottesman, Section 14.1 and Theorem 14.7: a class of
circuits closed under a fault-tolerant simulation `ft`, each `ft s` being an `FT(s)` in
decoded coordinates (`HilbertMB.DecSim`) whose exRecs with at most `t` faults are correct
(Theorem 14.1 for a code of distance `2 t + 1`). The level `l` of concatenation of a circuit
`s` is `ft^[l] s`.

* `ConcatProtocol`: the structure.
* `ConcatProtocol.toleratesRate` (**Theorem 14.7**): the threshold of eq. (14.61), the type of
  exRec with the smallest solution governing.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 14.1, Theorem 10.4, Theorem 14.7.
-/

open Finset

universe u

namespace HilbertMB

open HilbertStrip

/-- **A concatenated protocol with measurement and classical feed-forward** (Gottesman,
Section 14.1) from a code correcting `t` errors: circuits `circuit s` laid out in blocks
`layout s`, a simulation `ft`, the decoded level `sim s` of `ft s` over `s`, and the
correctness of the exRecs with at most `t` faults (Theorem 14.1). -/
structure ConcatProtocol (Out : Type) [Fintype Out] [DecidableEq Out] (t : ℕ) where
  /-- The circuits of the protocol. -/
  Spec : Type u
  /-- The number of locations. -/
  n : Spec → ℕ
  /-- The blocks. -/
  B : Spec → Type
  /-- The basis of a block. -/
  Lb : Spec → Type
  /-- The classical memory. -/
  M : Spec → Type
  /-- The wires. -/
  Lk : Spec → Type
  /-- The locations of an error correction gadget. -/
  Le : Spec → Type
  /-- The locations of a gate gadget. -/
  Lg : Spec → Type
  [fB : ∀ s, Fintype (B s)]
  [dB : ∀ s, DecidableEq (B s)]
  [fLb : ∀ s, Fintype (Lb s)]
  [dLb : ∀ s, DecidableEq (Lb s)]
  [fM : ∀ s, Fintype (M s)]
  [dM : ∀ s, DecidableEq (M s)]
  [fLk : ∀ s, Fintype (Lk s)]
  [dLk : ∀ s, DecidableEq (Lk s)]
  [fLe : ∀ s, Fintype (Le s)]
  [dLe : ∀ s, DecidableEq (Le s)]
  [fLg : ∀ s, Fintype (Lg s)]
  [dLg : ∀ s, DecidableEq (Lg s)]
  /-- The circuit. -/
  circuit : ∀ s, CMCircuit (n s) (B s → Lb s) (M s) Out
  /-- Its layout in blocks. -/
  layout : ∀ s, Layout (n s) (B s) (Lk s)
  /-- The fault-tolerant simulation. -/
  ft : Spec → Spec
  /-- The simulation in decoded coordinates. -/
  sim : ∀ s, DecSim (circuit (ft s)) (layout (ft s)).blk (circuit s) (layout s) (Le s) (Lg s)
  /-- Theorem 14.1: the exRecs with at most `t` faults are correct. -/
  correct : ∀ s, (sim s).CorrectBy
    (DagExRec.Wiring.countBad (Le := Le s) (Lg := fun _ => Lg s) t)

namespace ConcatProtocol

attribute [instance] fB dB fLb dLb fM dM fLk dLk fLe dLe fLg dLg

variable {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ} (P : ConcatProtocol.{u} Out t)

/-- The level `k` of concatenation of the circuit `s`. -/
def level (s : P.Spec) (k : ℕ) : P.Spec := P.ft^[k] s

@[simp] lemma level_zero (s : P.Spec) : P.level s 0 = s := rfl

lemma level_succ (s : P.Spec) (k : ℕ) : P.level s (k + 1) = P.ft (P.level s k) :=
  Function.iterate_succ_apply' _ _ _

-- SKEL unit=g14.tg_tower size=S route=toleratesRate_decTower_minMal, casts along level_succ
/-- **Theorem 14.7** (Gottesman, p. 273): a concatenated protocol from a code correcting
`t ≥ 1` errors, with exRecs of at most `A` locations and finitely many types of exRec with
`Mc i r` minimal malignant sets of `r` locations, tolerates block-local CP noise of every rate
below the thresholds of eq. (14.61) of all its types of exRec. -/
theorem toleratesRate (ht : 1 ≤ t) {ι : Type*} [Finite ι] [Nonempty ι] (Mc : ι → ℕ → ℝ)
    (hM : ∀ i r, 0 ≤ Mc i r) {A : ℕ}
    (hA : ∀ s j, #((P.layout s).W.exRec (Le := P.Le s) (Lg := fun _ => P.Lg s) j
      fun _ => false) ≤ A)
    (htype : ∀ s j, ∃ i, ∀ r,
      (#(((P.sim s).minMal t j).filter fun U => #U = r) : ℝ) ≤ Mc i r)
    (s : P.Spec) (I : Type*) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : ∀ i, p < MalignantEnumerator.fixedThreshold (Mc i) t A) :
    ToleratesRate I
      (fun k => (P.circuit (P.level s k)).noisyViewAny (P.layout (P.level s k)).blk) p := by
  sorry

end ConcatProtocol

end HilbertMB
