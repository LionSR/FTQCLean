/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.MagicPaths
import FTQCSkel.FT.LineCP5.UnivPaths

/-!
# Fault-path amplitudes of the line tower with magic states prepared on the line

Gottesman, Section 15.8.3 (Lemma 15.7, eqs. (15.67) and (15.97)-(15.102)) for the tower of
`FTQCSkel.FT.LineCP5.MagicPaths`. A location of the logical circuit is bad if its extended
rectangles are bad at every level, or if it is the first wait of a register qubit one of whose
encoders has a fault. The encoders are not protected, so the first waits of the register keep an
amplitude of the order of the physical one, while every other location has the amplitude of the
universal line tower, which vanishes with the level.

## Main definitions

* `BS5Inj.regRate`: the amplitude `ω` on a set of locations and `c` elsewhere.

## Main statements

* `BS5Inj.exists_isLocallyBounded_badJ` (**Lemma 15.7 for one line level with noisy
  encoders**).
* `BS5Inj.exists_isLocallyBounded_sum_cbadJ` (**the same concatenated**): the level-`0`
  operators are locally bounded with `cohRate q m` off the first waits of the register and
  `K q` on them, `K` an absolute constant.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3 (Lemma 15.7, pp. 310-316), Section 13.4.
-/

open Finset Matrix BS5Tower BS5Line CSSLine
open CSSTower (Circuit Op Fault)

set_option synthInstance.maxSize 1024

namespace BS5Inj

/-- **The amplitudes of a circuit with a register**: `ω` on the locations of `S` (the first
waits of the register), `c` on every other location. -/
def regRate {L : Type} [DecidableEq L] (S : Finset L) (c ω : ℝ) (l : L) : ℝ :=
  if l ∈ S then ω else c

theorem regRate_nonneg {L : Type} [DecidableEq L] (S : Finset L) {c ω : ℝ} (hc : 0 ≤ c)
    (hω : 0 ≤ ω) (l : L) : 0 ≤ regRate S c ω l := by
  unfold regRate
  split_ifs <;> assumption

theorem regRate_le {L : Type} [DecidableEq L] (S : Finset L) {c ω : ℝ} (h : c ≤ ω) (l : L) :
    regRate S c ω l ≤ ω := by
  unfold regRate
  split_ifs
  · exact le_rfl
  · exact h

theorem regRate_self {L : Type} [DecidableEq L] (S : Finset L) (c : ℝ) :
    regRate S c c = fun _ => c := by
  funext l
  simp [regRate]

-- SKEL unit=g15.lm5_amp size=L route=Möbius on exRec bad ∪ encoder hit; isLocallyBounded_lineLevel
/-- **Lemma 15.7 for one line level with noisy encoders** (eq. (15.67)). There is an absolute
constant `K` such that, for every circuit `C` on neighbours of a line with a register `R`: if
the fault-path operators of the line level with injection are locally bounded with the
amplitude `c ≤ 10⁻⁶⁰` off the input waits of the encoders and `ω ≤ 1` on them, the operators of
`C` (with the bad locations of `BS5Line.badJ`) are locally bounded with the amplitude
`cohStep c` off the first waits of the register and `ω (1 + K c) + K c` on them. A fault of an
encoder is charged to the first wait of its register qubit and to no other location, so the
amplitude of the register stays linear in the physical one. -/
theorem exists_isLocallyBounded_badJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L} (_ : InjOK C R wl)
      {N : ℕ} (e : C.Q ≃ Fin N) (_ : LineNN e C.prog)
      {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (W : Finset (lineRJ C R e).L → E) {c ω : ℝ}, 0 ≤ c → c ≤ 1 / 10 ^ 60 → c ≤ ω → ω ≤ 1 →
      IsLocallyBounded W (regRate ((regJ C R).image (wlJ C R e wl)) c ω) →
        IsLocallyBounded (fun Ω => ∑ Φ with badJ C R wl e Φ = Ω, W Φ)
          (regRate (R.image wl) (cohStep c) (ω * (1 + K * c) + K * c)) := by
  sorry

-- SKEL unit=g15.lm5_amp size=M route=induction on m as isLocallyBounded_sum_cbadU; ∑ cohRate ≤ 2q
/-- **Lemma 15.7 for the line tower with magic states prepared on the line, concatenated**.
There is an absolute constant `K` such that: if the fault-path operators of the level `m` are
locally bounded with the amplitude `q ≤ 10⁻⁶⁰`, the level-`0` operators (eq. (15.67) iterated,
with the level-`0` fault paths of `BS5Inj.cbadJ`) are locally bounded with the amplitude
`cohRate q m` off the first waits of the register and `K q` on them. -/
theorem exists_isLocallyBounded_sum_cbadJ : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} {A : UCirc Out} (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀)
      (_ : LineNN e₀ A.C.prog) (m : ℕ) {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
      (Wt : Finset (jltower M e₀ m).X.lv.B.L → E) {q : ℝ}, 0 ≤ q → q ≤ 1 / 10 ^ 60 →
      IsLocallyBounded Wt (fun _ => q) →
        IsLocallyBounded (fun Ω => ∑ Φ with cbadJ M e₀ m Φ = Ω, Wt Φ)
          (regRate (M.R.image M.wl) (cohRate q m) (K * q)) := by
  sorry

end BS5Inj
