/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.DistWord
/-!
# Theorem 14.7 for kits over the qubit alphabet: universal computation

A kit over the qubit alphabet with the injection of the magic state, fault tolerant with the
injection fragile, simulates every Clifford + `T` word, and every circuit over a finite gate
set, below its threshold: the injection rate along the tower stays below the rate `1 / 105`
tolerated by distillation with the `15`-qubit code. The distillation programs are those of
`SteaneKit.distillsWord`; no hypothesis on distillation is left. For the Steane kit the
threshold is explicit.

## Main statements

* `exists_word_statDist_le`: a word for a circuit over a finite gate set.
* `Kit.threshold_cliffordT`: **Theorem 14.7 for a kit over the qubit alphabet, Clifford + `T`
  words**.
* `Kit.threshold_gateSet`: the same for circuits over a finite gate set, by the
  Solovay–Kitaev theorem.
* `SteaneKit.steane_threshold_cliffordT`, `SteaneKit.steane_threshold_gateSet`: **the Steane
  kit**, for `p ≤ 1 / 525000`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 10.4 and 14.7, eq. (14.61), Sections 13.3–13.5, Section 15.1.1,
Theorem 15.1.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip MemEC MemTower FProg SteaneKit MagicRealize

/-- **A word for a circuit over a finite gate set** (Gottesman, Section 15.1.1 with Theorem 15.1):
for every circuit `c` of gates of a finite family and every `ε > 0` there is a word over `H`, `T`,
`T†` and `CNOT` such that every distribution within `ε / 2` of the measurement distribution of the
word on `|0…0⟩` is within `ε` of that of `c`. -/
theorem exists_word_statDist_le {ι : Type} [Fintype ι] [DecidableEq ι] {G : Type} [Finite G]
    {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)] [∀ g, Nonempty (κ g)]
    (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ) (c : List (Σ g, κ g ↪ ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ gl : List (RGate ι), ∀ d, statDist d (wordLaw gl) ≤ ε / 2 →
      statDist d (gateSetLaw U c) ≤ ε := by
  obtain ⟨K₂, -, h₂⟩ := exists_word_approx U
  obtain ⟨gl, -, hgl⟩ := h₂ c (half_pos hε)
  exact ⟨gl, fun d hd => (statDist_triangle d (wordLaw gl) (gateSetLaw U c)).trans
    ((add_le_add hd hgl).trans (add_halves ε).le)⟩

namespace Kit

variable {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb]
  [Nonempty W] [Fintype Sc] [DecidableEq Sc] (K : Kit (alphabet True) (alphabet True) W Sc Rb)
  {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Theorem 14.7 for a kit over the qubit alphabet, Clifford + `T` words** (Gottesman,
Theorems 10.4 and 14.7 with Sections 13.3–13.5): let the kit be fault tolerant with the
injection of the magic state fragile and used only in the injection gadget, once, for a code
correcting `t ≥ 1` errors, and let `p` be below the threshold of the kit for distillation
tolerating the injection rates below `1 / 105`. For every word over `H`, `T`, `T†` and `CNOT`
and every `ε > 0` there are a number `r` of rounds of distillation and a level `l₀` such that
every level `l ≥ l₀` of the tower of the program of the word, under block-local CP noise of
rate at most `p`, has an outcome distribution within `ε` of the measurement distribution of
the word on `|0…0⟩`. -/
theorem threshold_cliffordT {t : ℕ} (hK : K.IsFTF t isInj) (hF : K.FragLocal isInj isInj)
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < K.univThreshold t (1 / 105))
    (gl : List (RGate ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF (cliffordTSpec gl r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε :=
  K.threshold_of_distills_lt hK hF ht
    (fun x hx => distillsWord gl (x := x) (by
      rw [lt_div_iff₀ (by norm_num)] at hx
      linarith))
    hp0 hp hε

omit [Nonempty W] [Fintype Sc] [DecidableEq Sc] in
/-- **The threshold of a kit over the qubit alphabet is positive.** -/
theorem univThreshold_cliffordT_pos {t : ℕ} (ht : 1 ≤ t) : 0 < K.univThreshold t (1 / 105) :=
  K.univThreshold_pos ht (by norm_num)

/-- **Theorem 14.7 for a kit over the qubit alphabet, circuits over a finite gate set**
(Gottesman, Theorems 10.4 and 14.7 with Sections 13.3–13.5, Section 15.1.1 and Theorem 15.1):
under the hypotheses of `Kit.threshold_cliffordT`, for every finite family of unitary gates,
every circuit `c` of gates of the family and every `ε > 0` there are a word over `H`, `T`,
`T†` and `CNOT`, a number `r` of rounds and a level `l₀` such that every level `l ≥ l₀` of the
tower of the program of the word, under block-local CP noise of rate at most `p`, has an
outcome distribution within `ε` of the measurement distribution of `c` on `|0…0⟩`.

The kit has no gadget for a measurement whose outcome controls later locations, so the circuit
measures only at the end. For a kit with such gadgets, which Definition 10.5 (L8318–8328) asks
of a protocol, circuits with intermediate measurements and classical control are
`StabKit.threshold_kit_instrument`, below the threshold `univThreshold t (1 / 105)` of that kit. -/
theorem threshold_gateSet {t : ℕ} (hK : K.IsFTF t isInj) (hF : K.FragLocal isInj isInj)
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < K.univThreshold t (1 / 105))
    {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
    [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate ι)) (r l₀ : ℕ), ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise (K.towerF (cliffordTSpec gl r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, l₀, h⟩ := K.threshold_cliffordT hK hF ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, l₀, fun l hl I _ ν hν => hgl _ (h l hl I ν hν)⟩

end Kit

namespace SteaneKit

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The injection rate of the Steane kit along its tower is below `1 / 105` for
`p ≤ 1 / 525000`. -/
theorem steane_injRate_lt {p : ℝ} (hp : p ≤ 1 / 525000) :
    105 * (p * (1 + 107 / (1 - 509545 * p))) < 1 := by
  have hd : (15455 : ℝ) / 525000 ≤ 1 - 509545 * p := by linarith
  have h1 : 107 / (1 - 509545 * p) ≤ 107 / (15455 / 525000) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) hd
  have h2 : p * (1 + 107 / (1 - 509545 * p)) ≤ 1 / 525000 * (1 + 107 / (15455 / 525000)) :=
    mul_le_mul hp (by linarith) (by positivity) (by norm_num)
  have h3 : (105 : ℝ) * (1 / 525000 * (1 + 107 / (15455 / 525000))) < 1 := by norm_num
  linarith

/-- **Theorem 14.7 for the Steane kit, Clifford + `T` words** (Gottesman, Theorems 10.4 and
14.7 with Sections 13.3–13.5): for every physical rate `p ≤ 1 / 525000`, every word over `H`,
`T`, `T†` and `CNOT` and every `ε > 0` there are a number `r` of rounds of distillation and a
level `l₀` such that every level `l ≥ l₀` of the tower of Steane compilations of the program
of the word, under block-local CP noise of rate at most `p`, has an outcome distribution
within `ε` of the measurement distribution of the word on `|0…0⟩`. -/
theorem steane_threshold_cliffordT {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 525000)
    (gl : List (RGate ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise ((steaneKit True).towerF (cliffordTSpec gl r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε :=
  steane_threshold_of_distills hp0 (hp.trans_lt (by norm_num))
    (distillsWord gl (steane_injRate_lt hp)) hε

/-- **Theorem 14.7 for the Steane kit, circuits over a finite gate set** (Gottesman,
Theorems 10.4 and 14.7 with Sections 13.3–13.5, Section 15.1.1 and Theorem 15.1): for every
physical rate `p ≤ 1 / 525000`, every finite family of unitary gates, every circuit `c` of
gates of the family and every `ε > 0` there are a word over `H`, `T`, `T†` and `CNOT`, a
number `r` of rounds and a level `l₀` such that every level `l ≥ l₀` of the tower of Steane
compilations of the program of the word, under block-local CP noise of rate at most `p`, has
an outcome distribution within `ε` of the measurement distribution of `c` on `|0…0⟩`.

The circuit measures only at the end. With intermediate measurements and classical control, the
Steane code, as every stabilizer code, is covered by `StabKit.threshold_stabCode_instrument`. -/
theorem steane_threshold_gateSet {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ 1 / 525000)
    {G : Type} [Finite G] {κ : G → Type} [∀ g, Fintype (κ g)] [∀ g, DecidableEq (κ g)]
    [∀ g, Nonempty (κ g)] (U : ∀ g, Matrix.unitaryGroup (κ g → F2) ℂ)
    (c : List (Σ g, κ g ↪ ι)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate ι)) (r l₀ : ℕ), ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise ((steaneKit True).towerF (cliffordTSpec gl r) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, l₀, h⟩ := steane_threshold_cliffordT hp0 hp gl (half_pos hε)
  exact ⟨gl, r, l₀, fun l hl I _ ν hν => hgl _ (h l hl I ν hν)⟩

end SteaneKit

end HilbertMB
