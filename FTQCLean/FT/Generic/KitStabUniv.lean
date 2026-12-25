/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitDistUniv
import FTQCLean.FT.Generic.KitStabTower
import FTQCLean.FT.Generic.RegisterPlacement

/-!
# Universal computation with all logical qubits of a stabilizer code

The distillation programs of a Clifford + `T` word (`SteaneKit.distillsWord`) read the classical
memory only, so they are distillation programs over the qubit alphabet that shows nothing in the
final readout (`StabKit.distillsWordMem`), and each of their qubits can be placed in a register of
its own (`StabKit.distillsWordReg`). This gives Theorem 14.7 for universal computation with a
stabilizer code with `k ≥ 1` logical qubits, with no hypothesis on distillation: for one level of
registers above the tower of a code with one logical qubit, and for the concatenation of the code
with itself with all its logical qubits at every level.

## Main definitions

* `Kit.KSpec.withRd`: a circuit whose readout uses another part of the final readout.
* `StabKit.wordSpec`, `StabKit.distillsWordMem`, `StabKit.distillsWordReg`: the distillation
  programs of a word over the qubit alphabet with nothing shown in the final readout, and on
  registers.
* `StabKit.towSpec`: a circuit on qubits as a circuit on the systems of the highest level.

## Main statements

* `StabKit.threshold_regs_stabCode_cliffordT`, `StabKit.threshold_regs_stabCode_gateSet`: **Theorem
  14.7 for all logical qubits of a stabilizer code** above the tower of a code with one logical
  qubit, for Clifford + `T` words and for circuits over a finite gate set.
* `StabKit.threshold_tower_regs_cliffordT`, `StabKit.threshold_tower_regs_gateSet`: **Theorem 14.7
  for the concatenation of a stabilizer code with all its logical qubits at every level**, below
  `StabKit.towThreshold`.
* `StabKit.threshold_tower_regs_of_distills`: the same given distillation programs on qubits.
* `StabKit.exists_level_statDist_tower_qubits`: the same for a circuit of Clifford gates on qubits.

**Scope restriction (idle qubits of the program):** the gadgets have a wait location on every idle
physical qubit, but the program of a word `StabKit.wordSpec` lists one location after another and
has no wait locations between them. This restricts `StabKit.exists_sharedTol_wordSpec`,
`StabKit.threshold_regs_stabCode_cliffordT`, `StabKit.threshold_regs_stabCode_gateSet`,
`StabKit.threshold_tower_regs_cliffordT` and `StabKit.threshold_tower_regs_gateSet`. The readout
`Kit.KSpec.withRd`, the circuit `StabKit.towSpec`, `StabKit.exists_level_mul_le` and the theorems
for a given circuit or given distillation programs carry no such restriction.
`StabKit.threshold_tower_regs_instrument` is the theorem for programs in time steps with a wait
location on every idle qubit, for block-local noise.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorems 10.4, 13.3, 14.7 and 15.1, eq. (14.61), Sections 13.3–13.5 and 14.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg SteaneKit MagicRealize

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {Out Rd : Type}

/-- **A circuit whose readout `f` uses another part `rdL` of the final readout.** -/
noncomputable def KSpec.withRd (s : KSpec A Out) (rdL : Lb → Rd) (f : s.M → (s.B → Rd) → Out) :
    KSpec (A.withRd rdL) Out where
  n := s.n
  B := s.B
  M := s.M
  circ :=
    { prog :=
        { sh := s.circ.prog.sh
          pos := s.circ.prog.pos
          sel := s.circ.prog.sel
          upd := s.circ.prog.upd }
      input := s.circ.input
      input_norm := s.circ.input_norm
      m0 := s.circ.m0
      read := f }

/-- A circuit with an equal readout is the same circuit. -/
theorem KSpec.cm_withRd (s : KSpec A Out) (rdL : Lb → Rd) (f : s.M → (s.B → Rd) → Out)
    (h : ∀ m x, f m (rdL ∘ x) = s.circ.read m (A.rdL ∘ x)) :
    (s.withRd rdL f).circ.cm = s.circ.cm :=
  congrArg (s.circ.prog.cm s.circ.input s.circ.input_norm s.circ.m0)
    (funext fun m => funext fun x => h m x)

variable [Fintype Out] [DecidableEq Out]

/-- A circuit with an equal readout tolerates the same fragile faults. -/
theorem KSpec.FragTol.withRd {s : KSpec A Out} {fr : A.Sh → Bool} {τ : Out → ℝ} {x η : ℝ}
    (hs : s.FragTol fr x η τ) (rdL : Lb → Rd) (f : s.M → (s.B → Rd) → Out)
    (h : ∀ m x, f m (rdL ∘ x) = s.circ.read m (A.rdL ∘ x)) :
    (s.withRd rdL f).FragTol (A := A.withRd rdL) fr x η τ :=
  (congrArg (fun C : CMCircuit s.n (s.B → Lb) s.M Out => (C.noisyViewAny s.circ.layout.blk).KindTol
    (fun L => fr (s.circ.prog.sh L)) x η τ) (s.cm_withRd rdL f h)).mpr hs

/-- A circuit with an equal readout tolerates the same fragile faults with one environment shared by
all locations. -/
theorem KSpec.SharedTol.withRd {s : KSpec A Out} {fr : A.Sh → Bool} {τ : Out → ℝ} {x η : ℝ}
    (hs : s.SharedTol fr x η τ) (rdL : Lb → Rd) (f : s.M → (s.B → Rd) → Out)
    (h : ∀ m x, f m (rdL ∘ x) = s.circ.read m (A.rdL ∘ x)) :
    (s.withRd rdL f).SharedTol (A := A.withRd rdL) fr x η τ :=
  (congrArg (fun C : CMCircuit s.n (s.B → Lb) s.M Out =>
    (C.noisySharedAny s.circ.layout.blk).KindTol (fun L => fr (s.circ.prog.sh L)) x η τ)
      (s.cm_withRd rdL f h)).mpr hs

end Kit

namespace StabKit

open Kit

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-! ### The distillation programs -/

/-- **The program of a Clifford + `T` word with `r` rounds of distillation over the qubit alphabet
that shows nothing in the final readout** (Gottesman, Sections 13.3–13.5): the program
`SteaneKit.cliffordTSpec` reads the classical memory only. -/
noncomputable def wordSpec (gl : List (RGate κ)) (r : ℕ) :
    KSpec (alph True fun _ => ()) (κ → F2) :=
  (cliffordTSpec gl r).withRd (fun _ => ()) fun m _ => (uProg gl r).read m 0

/-- **The distillation programs of a Clifford + `T` word over the qubit alphabet that shows nothing
in the final readout** (Gottesman, Sections 13.3–13.5), for every injection rate below `1 / 105`. -/
noncomputable def distillsWordMem (gl : List (RGate κ)) {x : ℝ} (hx : 105 * x < 1) :
    Distills (alph True fun _ => ()) isInj (wordLaw gl) x where
  spec := wordSpec gl
  err := (distillsWord gl hx).err
  tol r := ((distillsWord gl hx).tol r).withRd _ _ fun _ _ => rfl
  err_lim := (distillsWord gl hx).err_lim

/-- **Enough rounds of distillation make the error of a Clifford + `T` word small** over the qubit
alphabet that shows nothing in the final readout, with one environment shared by all locations
(Gottesman, Sections 13.3–13.5 and Definition 14.1). -/
theorem exists_sharedTol_wordSpec (gl : List (RGate κ)) {x : ℝ} (hx : 105 * x < 1) {ε : ℝ}
    (hε : 0 < ε) : ∃ r, (wordSpec gl r).SharedTol isInj x ε (wordLaw gl) := by
  obtain ⟨r, hr⟩ := exists_sharedTol_cliffordTSpec gl hx hε
  exact ⟨r, hr.withRd _ _ fun _ _ => rfl⟩

/-- **The distillation programs of a Clifford + `T` word on registers** (Gottesman,
Sections 13.3–13.5), every qubit being the place `j₀` of its own register. -/
noncomputable def distillsWordReg {lam : Type} [Fintype lam] [DecidableEq lam] (j₀ : lam)
    (gl : List (RGate κ)) {x : ℝ} (hx : 105 * x < 1) :
    Distills ((alph True fun _ => ()).reg lam) (fun σ => isInj σ.1) (wordLaw gl) x :=
  (distillsWordMem gl hx).toReg j₀

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : StabCode ι}
  {S' : StabCode ι'} {t t' : ℕ}

/-! ### One level of registers -/

/-- **Theorem 14.7 for all logical qubits of a stabilizer code, Clifford + `T` words** (Gottesman,
Theorems 10.4, 13.3 and 14.7 with Sections 13.3–13.5): the code `S` with `k ≥ 1` logical qubits and
distance at least `2 t + 1` is encoded in the concatenation of a code `S'` with one logical qubit
and distance at least `2 t' + 1`, `t' ≥ 1`. For every rate `p` below the threshold of the table of
`S'` for distillation tolerating the injection rates below `1 / 105`, every word over `H`, `T`, `T†`
and `CNOT` and every `ε > 0` there are a number `r` of rounds of distillation and a level from which
on the simulation of the program, each of whose qubits is the logical qubit `j₀` of its own block of
`S`, has an outcome distribution within `ε` of the measurement distribution of the word on
`|0…0⟩`. -/
theorem threshold_regs_stabCode_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' True).univThreshold t' (1 / 105)) (j₀ : Fin S.numLogical)
    (gl : List (RGate κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ r l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
    (ν : AdvNoise ((stabTable hk' hd' True).towerF
      ((stabRegTable hk t True).ftSpec ((wordSpec gl r).toReg j₀)) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (wordLaw gl) ≤ ε := by
  obtain ⟨h1, h2⟩ := (stabTable hk' hd' True).lt_univThreshold ht hp0 hp
  obtain ⟨x, hx1, hx2⟩ := exists_between h2
  exact threshold_regs_stabCode_of_distills hk hd hk' ht hd' hp0 h1 hx1
    (distillsWordReg j₀ gl (x := x) (by linarith)) hε

/-- **Theorem 14.7 for all logical qubits of a stabilizer code, circuits over a finite gate set**
(Gottesman, Theorems 10.4, 13.3 and 14.7 with Sections 13.3–13.5, Section 15.1.1 and Theorem 15.1):
under the hypotheses of `StabKit.threshold_regs_stabCode_cliffordT`, for every finite family of
unitary gates, every circuit `c` of gates of the family and every `ε > 0` there are a word over `H`,
`T`, `T†` and `CNOT`, a number `r` of rounds and a level from which on the simulation of the program
of the word has an outcome distribution within `ε` of the measurement distribution of `c` on
`|0…0⟩`. -/
theorem threshold_regs_stabCode_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' True).univThreshold t' (1 / 105)) (j₀ : Fin S.numLogical)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r l₀ : ℕ), ∀ l, l₀ ≤ l → ∀ (I : Type) [Fintype I]
      (ν : AdvNoise ((stabTable hk' hd' True).towerF
        ((stabRegTable hk t True).ftSpec ((wordSpec gl r).toReg j₀)) l).noisy I),
      (∀ L, ν.rate L ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, l₀, h⟩ := threshold_regs_stabCode_cliffordT hk hd hk' ht hd' hp0 hp j₀ gl (half_pos hε)
  exact ⟨gl, r, l₀, fun l hl I _ ν hν => hgl _ (h l hl I ν hν)⟩

/-! ### Registers at every level -/

/-- **A circuit on qubits as a circuit on registers of `k ^ (L + 1)` qubits**, the systems of the
level `L + 1` of the concatenation, every qubit being the place `j₀` of its own register. -/
noncomputable def towSpec {k : ℕ} {u : Prop} {Out : Type} (s : KSpec (alph u fun _ => ()) Out)
    (L : ℕ) (j₀ : Lam k L) : KSpec (towA k u (L + 1)) Out :=
  s.toReg j₀

/-- The error of `N` locations at the level `L + 1` is small for large `L`. -/
theorem exists_level_mul_le (N : ℕ) (p : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, (N : ℝ) * (p / 2 ^ (L + 1)) ≤ ε := by
  have h1 : Filter.Tendsto (fun L : ℕ => (N : ℝ) * p * (1 / 2) ^ L) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num)).const_mul ((N : ℝ) * p)
  obtain ⟨L₀, h2⟩ := Filter.eventually_atTop.1 (h1.eventually_le_const hε)
  refine ⟨L₀, fun L hL => le_trans (le_of_eq ?_) (h2 (L + 1) (hL.trans L.le_succ))⟩
  rw [one_div, inv_pow, div_eq_mul_inv, mul_assoc]

omit [DecidableEq ι] in
/-- **Below the threshold of the concatenation the preparations of the magic state fail with a rate
that distillation tolerates.** -/
theorem injRate_tower_lt (hk : 0 < S.numLogical) (ht : 1 ≤ t) {p : ℝ}
    (hp : p ≤ towThreshold S t) : 105 * (4 * (6 * wL S t) * p) < 1 := by
  have h3 : (3 : ℝ) ≤ wL S t := by
    have : 3 ≤ wL S t := le_trans (by rw [cL]; omega) (cL_lt_wL S t).le
    exact_mod_cast this
  have hg := one_le_growth hk
  set a : ℝ := 6 * wL S t with ha
  have h18 : 18 ≤ a := by linarith
  have h4 : (4 * a) ^ 2 ≤ (4 * a * (S.numLogical : ℝ) ^ 2) ^ (t + 1) :=
    (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_right (by positivity) hg) 2).trans
      (pow_le_pow_right₀ (by nlinarith) (by omega))
  have h5 : towThreshold S t ≤ 1 / (4 * (4 * a) ^ 2) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have h6 : 4 * a * p ≤ 4 * a * (1 / (4 * (4 * a) ^ 2)) :=
    mul_le_mul_of_nonneg_left (hp.trans h5) (by positivity)
  have h7 : 4 * a * (1 / (4 * (4 * a) ^ 2)) = 1 / (16 * a) := by
    field_simp
    ring
  have h8 : 1 / (16 * a) ≤ 1 / (16 * 18) :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  rw [h7] at h6
  linarith

/-- **Theorem 14.7 for a circuit on qubits, with all logical qubits of a stabilizer code at every
level** (Gottesman, Section 14.3): under the hypotheses of `StabKit.statDist_tower_regs_le`, for
every circuit of Clifford gates, preparations and measurements on qubits and every `ε > 0` there is
a number of levels from which on the simulation of the circuit, each of whose qubits is the logical
qubit `j₀` of its own block of the highest level, has an outcome distribution within `ε` of the
ideal one. -/
theorem exists_level_statDist_tower_qubits {Out : Type} [Fintype Out] [DecidableEq Out]
    (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {u : Prop} (hu : ¬u)
    (s : KSpec (alph u fun _ => ()) Out) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L) (I : Type) [Fintype I]
      (ν : AdvNoise (levSeq (towK hk t u) (L + 1) (towSpec s L j₀)).noisy I),
      (∀ l, ν.rate l ≤ p) → statDist ν.out s.noisy.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_mul_le (s.n + 2) p hε
  refine ⟨L₀, fun L hL j₀ I _ ν hν => ?_⟩
  rw [← s.ideal_toReg j₀]
  exact (statDist_tower_regs_le hk hd ht hu (towSpec s L j₀) hp0 hp ν hν).trans (h L hL)

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level, given distillation
programs on qubits** (Gottesman, Theorems 10.4, 13.3 and 14.7 with Sections 13.5 and 14.3): let `S`
have `k ≥ 1` logical qubits and distance at least `2 t + 1`, `t ≥ 1`, and let `p` be at most
`StabKit.towThreshold S t`. Distillation programs for `τ` at the bound on the rate of the
preparations of the magic state give, for every `ε > 0`, a number `r` of rounds of distillation and
a number of levels from which on the simulation of the program with `r` rounds, each of whose qubits
is the logical qubit `j₀` of its own block of the highest level, has an outcome distribution within
`ε` of `τ`. -/
theorem threshold_tower_regs_of_distills {Out : Type} [Fintype Out] [DecidableEq Out]
    (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towThreshold S t) {τ : Out → ℝ}
    (D : Distills (alph True fun _ => ()) isInj τ (4 * (6 * wL S t) * p)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L) (I : Type) [Fintype I]
      (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towSpec (D.spec r) L j₀)).noisy I),
      (∀ l, ν.rate l ≤ p) → statDist ν.out τ ≤ ε := by
  obtain ⟨r, hr⟩ := (D.err_lim.eventually_le_const (half_pos hε)).exists
  obtain ⟨L₀, h⟩ := exists_level_mul_le ((D.spec r).n + 2) p (half_pos hε)
  refine ⟨r, L₀, fun L hL j₀ I _ ν hν => ?_⟩
  have h1 := statDist_tower_regs_le_of_fragTol hk hd ht (s := towSpec (D.spec r) L j₀)
    ((D.tol r).toReg j₀) hp0 hp le_rfl ν hν
  exact (h1.trans (add_le_add (h L hL) hr)).trans (add_halves ε).le

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level, Clifford + `T`
words** (Gottesman, Theorems 10.4, 13.3 and 14.7 with Sections 13.3–13.5 and 14.3). Let `S` have
`k ≥ 1` logical qubits and distance at least `2 t + 1`, `t ≥ 1`, and let `p` be at most
`StabKit.towThreshold S t`. For every word over `H`, `T`, `T†` and `CNOT` and every `ε > 0` there
are a number `r` of rounds of distillation and a number of levels from which on the simulation of
the program of the word by the concatenation of `S` with itself, each qubit of the program being the
logical qubit `j₀` of its own block of the highest level, has an outcome distribution within `ε` of
the measurement distribution of the word on `|0…0⟩`, for noise of rate at most `p` that acts on the
blocks of the faulty locations and an environment. -/
theorem threshold_tower_regs_cliffordT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) (gl : List (RGate κ)) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L) (I : Type) [Fintype I]
      (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towSpec (wordSpec gl r) L j₀)).noisy I),
      (∀ l, ν.rate l ≤ p) → statDist ν.out (wordLaw gl) ≤ ε :=
  threshold_tower_regs_of_distills hk hd ht hp0 hp (distillsWordMem gl (injRate_tower_lt hk ht hp))
    hε

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level, circuits over a
finite gate set** (Gottesman, Theorems 10.4, 13.3 and 14.7 with Sections 13.3–13.5 and 14.3,
Section 15.1.1 and Theorem 15.1): under the hypotheses of `StabKit.threshold_tower_regs_cliffordT`,
for every finite family of unitary gates, every circuit `c` of gates of the family and every `ε > 0`
there are a word over `H`, `T`, `T†` and `CNOT`, a number `r` of rounds and a number of levels from
which on the simulation of the program of the word has an outcome distribution within `ε` of the
measurement distribution of `c` on `|0…0⟩`. -/
theorem threshold_tower_regs_gateSet (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    {G : Type} [Finite G] {η : G → Type} [∀ g, Fintype (η g)] [∀ g, DecidableEq (η g)]
    [∀ g, Nonempty (η g)] (U : ∀ g, Matrix.unitaryGroup (η g → F2) ℂ)
    (c : List (Σ g, η g ↪ κ)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (gl : List (RGate κ)) (r L₀ : ℕ), ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L) (I : Type) [Fintype I]
      (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towSpec (wordSpec gl r) L j₀)).noisy I),
      (∀ l, ν.rate l ≤ p) → statDist ν.out (gateSetLaw U c) ≤ ε := by
  obtain ⟨gl, hgl⟩ := exists_word_statDist_le U c hε
  obtain ⟨r, L₀, h⟩ := threshold_tower_regs_cliffordT hk hd ht hp0 hp gl (half_pos hε)
  exact ⟨gl, r, L₀, fun L hL j₀ I _ ν hν => hgl _ (h L hL j₀ I ν hν)⟩

end StabKit

end HilbertMB
