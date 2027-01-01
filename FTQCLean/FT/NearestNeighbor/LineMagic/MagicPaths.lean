/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.MagicLine
/-!
# The `[[25, 1, 5]]` tower on a single line with magic states prepared on the line

Gottesman, Section 15.2.2 (p. 284) with Sections 13.4 and 15.8.3. The universal tower on a
single line in which the non-Clifford resources are raw physical states on sites of the line:
at every level the register is encoded by noisy encoders routed along the line
(`BS5Inj.JLevel.lnext`), the encoders of the lower levels being simulated by the higher ones.
This file builds the tower, its physical input (a pure state: the raw states at the input sites
of the top level, `|0⟩` on every other site), the level-`0` fault path of a fault path, and the
semantic half of Theorem 15.5: Pauli faults confined to a fault path act as Pauli faults of the
logical circuit confined to its level-`0` fault path.

## Main definitions

* `BS5Inj.JLine`, `BS5Inj.jltower`: the tower with injection on a single line.
* `BS5Inj.jinV`: the physical input vector of a level.
* `BS5Inj.cbadJ`: the level-`0` fault path of a fault path of the level `m`.

## Main statements

* `BS5Inj.jgood_jltower`, `BS5Inj.lineNN_jltower`: the invariants hold and every `CNOT` acts on
  neighbours of the line, at every level.
* `BS5Inj.inp_jltower_eq`, `BS5Inj.sum_norm_jinV`: the input of every level is the pure state of
  `jinV`, of the norm of the logical input.
* `BS5Inj.exists_fault_of_cbadJ` (**Lemma 14.5 and Theorem 14.6 iterated on the line with noisy
  encoders, on every branch**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Section 15.8.3 (Definition 15.1), Lemma 14.5,
Theorem 14.6.
-/

open Finset Matrix BS5Tower BS5Line CSSLine
open CSSTower (Circuit Op Fault)
open CSSInput (bornLawI)

set_option synthInstance.maxSize 1024

namespace BS5Inj

variable {Out : Type} {A : UCirc Out}

variable (A) in
/-- A level of the tower with injection, with its placement on the line. -/
structure JLine where
  /-- The level, its register and first locations. -/
  X : JLevel A
  /-- The number of sites. -/
  N : ℕ
  /-- The site of every qubit. -/
  e : X.lv.B.Q ≃ Fin N

/-- **One step of the tower with injection on the line.** -/
noncomputable def JLine.step (Y : JLine A) : JLine A where
  X := Y.X.lnext Y.e
  N := Y.N * 26
  e := e26 Y.e

/-- **The universal `[[25, 1, 5]]` tower on a single line with magic states prepared on the
line**: the logical circuit with its magic register, placed on the line by `e₀`, at the level
`0`; at the level `k + 1` the line conversion of the noisy encoders of the register of the
level `k` followed by the compact `FT` of the level `k`. The raw states enter at the input
sites of the top level. -/
noncomputable def jltower (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) : ℕ → JLine A
  | 0 => ⟨jlevel0 M, N₀, e₀⟩
  | k + 1 => (jltower M e₀ k).step

variable (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)

/-- **Every level of the tower acts on neighbours of the line.** -/
theorem lineNN_jltower (h0 : LineNN e₀ A.C.prog) :
    ∀ k, LineNN (jltower M e₀ k).e (jltower M e₀ k).X.lv.B.prog
  | 0 => h0
  | k + 1 => lineNN_lineRJ ((jltower M e₀ k).X.lv.slice 0) (jltower M e₀ k).X.R
      (jltower M e₀ k).e

/-- **The invariants hold at every level.** -/
theorem jgood_jltower (h0 : LineNN e₀ A.C.prog) : ∀ k, JGood (jltower M e₀ k).X
  | 0 => jgood_level0 M
  | k + 1 => (jgood_jltower h0 k).lnext _ (lineNN_jltower M e₀ h0 k)

/-! ### The physical input -/

/-- **The physical input vector of a level**: the logical input `ψ` at the level `0`; at the
level `k + 1` the input of the level `k` at the input sites, `|0⟩` on every other site. At the
level `m` the raw states sit on `|R|` sites of the line and every other site is in `|0⟩`. -/
noncomputable def jinV : (k : ℕ) → ((A.C.Q → F2) → ℂ) → ((jltower M e₀ k).X.lv.B.Q → F2) → ℂ
  | 0, ψ => ψ
  | k + 1, ψ => liftVc (Q := (jltower M e₀ k).X.lv.B.Q) (jinV k ψ)

variable {M e₀}

/-- **The input of every level is the pure state of its input vector**, when the input of the
circuit is the pure state of `ψ`. -/
theorem inp_jltower_eq {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (k : ℕ) :
    (jltower M e₀ k).X.lv.inp = vecMulVec (jinV M e₀ k ψ) (star (jinV M e₀ k ψ)) := by
  induction k with
  | zero => exact hψ
  | succ k ih =>
    change liftMc (jltower M e₀ k).X.lv.inp = _
    rw [ih, liftMc_vecMulVec]
    rfl

/-- **The physical input has the norm of the logical input.** -/
theorem sum_norm_jinV (ψ : (A.C.Q → F2) → ℂ) (k : ℕ) :
    ∑ y, ‖jinV M e₀ k ψ y‖ ^ 2 = ∑ y, ‖ψ y‖ ^ 2 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [← ih]
    exact sum_norm_liftVc _

/-! ### The fault paths -/

variable (M e₀)

/-- **The level-`0` fault path** of a fault path of the level `m` of the tower with injection
on the line (Definition 15.1): the bad locations of `BS5Line.badJ` at every level. A location
of the logical circuit is in it if its extended rectangles are bad at every level, or if it is
the first wait of a register qubit one of whose encoders, at some level, has a fault. It does
not depend on the branch of the feed-forward. -/
noncomputable def cbadJ : (m : ℕ) → Finset (jltower M e₀ m).X.lv.B.L → Finset A.C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbadJ m (badJ ((jltower M e₀ m).X.lv.slice 0) (jltower M e₀ m).X.R
      (jltower M e₀ m).X.wl (jltower M e₀ m).e Φ)

/-- **Lemma 14.5 and Theorem 14.6 iterated on the line with noisy encoders, on every branch, in
the Born rule**: on every logical record `κ`, Pauli faults `F` of the level `m` confined to a
fault path `Φ` give, on the physical input, the Born law of the logical circuit with the bases
chosen on `κ` and Pauli faults confined to the level-`0` fault path of `Φ`. -/
theorem exists_fault_of_cbadJ (h0 : LineNN e₀ A.C.prog) (m : ℕ)
    (Φ : Finset (jltower M e₀ m).X.lv.B.L) (κ : A.C.L → Bool)
    (F : (jltower M e₀ m).X.lv.B.L → Fault) (hF : ∀ l, l ∉ Φ → F l = 0) :
    ∃ G : A.C.L → Fault, (∀ l, l ∉ cbadJ M e₀ m Φ → G l = 0) ∧
      bornLawI ((jltower M e₀ m).X.lv.slice κ) (jltower M e₀ m).X.lv.inp F =
        bornLawI ((ulevel0 A).slice κ) A.ρ G := by
  induction m with
  | zero => exact ⟨F, hF, rfl⟩
  | succ m ih =>
    obtain ⟨G, hG, hlaw⟩ := bornLawI_lineJ_reb (jltower M e₀ m).X.lv.B (jltower M e₀ m).X.R
      (jgood_jltower M e₀ h0 m).ok (jltower M e₀ m).e (lineNN_jltower M e₀ h0 m)
      ((jltower M e₀ m).X.lv.basK κ) ((jltower M e₀ m).X.lv.roK κ) (Φ := Φ) hF
    obtain ⟨G', hG', hlaw'⟩ := ih _ G hG
    exact ⟨G', hG', (hlaw (jltower M e₀ m).X.lv.inp).trans hlaw'⟩

end BS5Inj
