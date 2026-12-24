/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitPolylog
import FTQCLean.FT.Generic.KitStabUniv
import FTQCLean.FT.MFGeneral.StabThreshold
import FTQCLean.FT.Universal.CrInstrumentFinal

/-!
# The threshold theorem of the basic model for any stabilizer code

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) in the
basic model of Definition 10.1 (L8054–8083), with the gadgets of Chapters 12 and 13 of an arbitrary
stabilizer code with distance at least `2 t + 1`, `t ≥ 1`. The ideal circuits are circuits in time
steps whose locations are preparations, gates, general channels and measurements in any basis, the
outcomes of earlier steps choosing the operation of every location through flawless classical
computation (`CRec.IsICircuit`, `CRec.iLaw`).

The circuit is compiled into an adaptive Clifford + `T` word in time steps, whose program with `r`
rounds of distillation and with wait locations on every idle qubit is a circuit over the qubit
alphabet (`SteaneKit.adaptSpec`). These programs are distillation programs for the outcome law of
the word, so Theorem 14.7 for the tower of the code applies.

## Main definitions

* `SteaneKit.adaptSpec`, `SteaneKit.distillsAdapt`: the distillation programs of an adaptive word.
* `StabKit.adaptMem`, `StabKit.distillsAdaptMem`: the same over the qubit alphabet that shows
  nothing in the final readout.

## Main statements

* `StabKit.threshold_stabCode_instrument`: **Theorem 10.4 for any stabilizer code**, with the
  overhead `O(T polylog (T / ε))`.
* `StabKit.threshold_kit_instrument`: the same for a gadget table.
* `StabKit.threshold_regs_stabCode_instrument`, `StabKit.threshold_tower_regs_instrument`: the same
  with all logical qubits of the code, at the highest level and at every level.
-/

open Finset Matrix Filter Topology

namespace HilbertMB

open HilbertStrip KitMeas MemEC MemTower FProg CSSTower MTower MInj DistillTower MagicRealize CDist
  CRec Kit

/-! ### The distillation programs of an adaptive word -/

namespace SteaneKit

section OfQSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Nonempty Q] [Fintype Out]
  [DecidableEq Out] (S : QSpec Q n Out)

/-- **It suffices to tolerate faults at the injections** (Gottesman, eq. (14.59)): if the outcome
distribution of a circuit of the qubit family is within `η` of `τ` under block-local noise that has
rate at most `x` at the injections and rate `0` at the other locations, then the circuit over the
qubit alphabet tolerates injection faults of rate `x` up to the error `η`. -/
theorem fragTol_ofQSpec {x η : ℝ} {τ : Out → ℝ}
    (h : ∀ (I : Type) [Fintype I] (ν : AdvNoise (S.circuit.noisyViewAny S.layout.blk) I),
      (∀ L, ν.rate L ≤ if S.injKind L = true then x else 0) → statDist ν.out τ ≤ η) :
    (ofQSpec S).FragTol isInj x η τ := by
  refine KSpec.fragTol_of_confined _ fun I _ ν hpath hν => ?_
  -- a location that is never faulty has rate `0`
  let ν₀ : AdvNoise (ofQSpec S).noisy I :=
    { ν with
      rate := fun L => if isInj ((ofQSpec S).circ.prog.sh L) = true then ν.rate L else 0
      sum_superset_le := fun T => by
        by_cases hT : ∀ L ∈ T, isInj ((ofQSpec S).circ.prog.sh L) = true
        · rw [Finset.prod_congr rfl fun L hL => ite_eq_left (hT L hL)]
          exact ν.sum_superset_le T
        · push Not at hT
          obtain ⟨L, hL, hL'⟩ := hT
          rw [Finset.prod_eq_zero hL (ite_eq_right hL'), Finset.filter_eq_empty_iff.mpr]
          · exact Finset.sum_empty.le
          · exact fun i _ hi => hL' (hpath i L (hi hL)) }
  have h1 : ∀ L, ν₀.rate L ≤ if isInj ((ofQSpec S).circ.prog.sh L) = true then x else 0 := by
    intro L
    change (if _ then _ else _) ≤ _
    split_ifs with hL
    · exact hν L hL
    · exact le_rfl
  have h2 : (fun L => isInj ((ofQSpec S).circ.prog.sh L)) = S.injKind :=
    funext (isInj_sh_ofQSpec S)
  have key : ∀ N : NoisyCircuit.{0, 0, 1} (Fin (n + 2)) Out,
      N = S.circuit.noisyViewAny S.layout.blk → ∀ ν : AdvNoise N I,
        (∀ L, ν.rate L ≤ if S.injKind L = true then x else 0) → statDist ν.out τ ≤ η := by
    rintro N rfl ν hν
    exact h I ν hν
  exact key _ (noisy_ofQSpec S) ν₀ (by rwa [← h2])

end OfQSpec

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter κ R) {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) (σ : Fin k → ℕ)

/-- **The program of an adaptive word in time steps with `r` rounds of distillation, over the qubit
alphabet** (Gottesman, Definition 10.1 and Sections 13.3–13.5): the preparation of `|A⟩` on the raw
magic states and of `|0⟩` on the other qubits, the factories, the word with its gadgets, whose
operations are chosen by the records, a wait location on every idle qubit, and the `Z` measurement
of the register. -/
noncomputable def adaptSpec (r : ℕ) : KSpec (alphabet True) Out :=
  ofQSpec (alinSched g rd σ r).spec

omit [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The number of locations of the program of an adaptive word**, wait locations included. -/
theorem adaptSpec_n_le (hσ : AWSched g σ) (r : ℕ) :
    (adaptSpec g rd σ r).n + 2 ≤ linN r (awsize g σ) :=
  wn_awordTime_le g rd hσ r

/-- **The program of an adaptive word tolerates injection faults** (Gottesman, Sections 13.4, 13.5
and eq. (14.59)): with `r` rounds of distillation, noise of rate at most `x` at the injections and
at most `q` at the other locations gives an outcome distribution within `N q + √X + X / 2` of the
outcome law of the word, `N` the number of locations and `X = k 105 ^ (2 ^ r - 1) x ^ (2 ^ r)` for a
word of `k` letters. -/
theorem fragTol_adaptSpec (hg : SlotsInj g) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (adaptSpec g rd σ r).FragTol isInj x (distErr k x r) (awLaw g rd) := by
  refine fragTol_ofQSpec _ fun I _ ν hν => ?_
  simpa [distErr] using statDist_alinSched_le g rd hg σ r hx le_rfl ν hν

/-- **The distillation programs of an adaptive word** (Gottesman, Sections 13.3–13.5), for every
injection rate below `1 / 105`. -/
noncomputable def distillsAdapt (hg : SlotsInj g) {x : ℝ} (hx : 105 * x < 1) :
    Distills (alphabet True) isInj (awLaw g rd) x :=
  Distills.mono (x := max x 0)
    ⟨adaptSpec g rd σ, distErr k (max x 0),
      fun r => fragTol_adaptSpec g rd σ hg r (le_max_right _ _),
      tendsto_distErr _ (le_max_right _ _) (by
        rcases le_total x 0 with h | h
        · rw [max_eq_right h]; norm_num
        · rwa [max_eq_left h])⟩
    (le_max_left _ _)

end SteaneKit

namespace StabKit

open SteaneKit

section Programs

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter κ R) {Out : Type} [Fintype Out] [DecidableEq Out]
  (rd : (κ → F2) → (R → F2) → Out) (σ : Fin k → ℕ)

/-- **The program of an adaptive word over the qubit alphabet that shows nothing in the final
readout**: the outcome is read off the classical memory. -/
noncomputable def adaptMem (r : ℕ) : KSpec (alph True fun _ => ()) Out :=
  (adaptSpec g rd σ r).withRd (fun _ => ()) fun m _ => (alinSched g rd σ r).spec.read m 0

/-- **The distillation programs of an adaptive word over the qubit alphabet that shows nothing in
the final readout**, for every injection rate below `1 / 105`. -/
noncomputable def distillsAdaptMem (hg : SlotsInj g) {x : ℝ} (hx : 105 * x < 1) :
    Distills (alph True fun _ => ()) isInj (awLaw g rd) x where
  spec := adaptMem g rd σ
  err := (distillsAdapt g rd σ hg hx).err
  tol r := ((distillsAdapt g rd σ hg hx).tol r).withRd _ _ fun _ _ => rfl
  err_lim := (distillsAdapt g rd σ hg hx).err_lim

end Programs

/-! ### Circuits whose operations are chosen by the records -/

variable {K : Type} [Fintype K] [DecidableEq K] {η O A : K → Type} [∀ k, Fintype (η k)]
  [∀ k, DecidableEq (η k)] [∀ k, Nonempty (η k)] [∀ k, Fintype (O k)] [∀ k, DecidableEq (O k)]
  [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)]

section Spec

variable {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [DecidableEq R] {m : K → ℕ}

/-- **The program of a circuit of instruments** over the qubit alphabet, with the words `w` of the
controlled unitaries of its dilation and `r` rounds of distillation. -/
noncomputable def instrMem (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r : ℕ) :
    KSpec (alph True fun _ => ()) (κ ⊕ R → F2) :=
  adaptMem (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ)) (csched (dilT m c hc) w) r

end Spec

/-- **Theorem 10.4 for a gadget table with the preparation of the magic state** (Gottesman, Theorem
10.4 in the basic model of Definition 10.1, with Theorem 14.7 and Sections 13.3–13.5): let `K` be a
kit over the qubit alphabet, fault tolerant for a code correcting `t ≥ 1` errors, and let `p` be
below its threshold for distillation tolerating the injection rates below `1 / 105`. Fix a finite
set of kinds of locations, the kind `k` a finite family of instruments `J k a`. There are a constant
`B` and an exponent `b` such that every circuit in time steps of size `T` of such locations, the
operation of every location being an arbitrary function of the outcomes of the earlier steps, has
for every `ε > 0` a program and a level of the tower of `K` whose outcome distribution, for every
noise of rate at most `p` at every location, is within `ε` of the circuit's, and which has at most
`B T log (2 + T / ε) ^ b` locations. -/
theorem threshold_kit_instrument {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
    [DecidableEq Rb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
    (T : Kit (alph True fun _ => ()) (alph True fun _ => ()) W Sc Rb) {t : ℕ}
    (hT : T.IsFTF t isInj) (hF : T.FragLocal isInj isInj) (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < T.univThreshold t (1 / 105)) (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
      [Fintype R] [DecidableEq R] (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c) {ε : ℝ},
      0 < ε → ∃ (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r l : ℕ),
        (∀ (I : Type) [Fintype I] (ν : AdvNoise (T.towerF (instrMem c hc w r) l).noisy I),
          (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
        (((T.towerF (instrMem c hc w r) l).n + 2 : ℕ) : ℝ) ≤
          polyBound B b (sizeT ILoc.foot c) ε := by
  obtain ⟨hp1, hp2⟩ := T.lt_univThreshold ht hp0 hp
  have hx0 : 0 ≤ T.injRate t p := by
    rw [T.injRate_eq ht]
    have := T.fragRatio_lt_one ht hp0 hp1
    rw [T.fragRatio_eq ht] at this
    have h1 : 0 < 1 - T.exC t * p ^ t := by linarith
    positivity
  obtain ⟨m, B₂, hB₂, h₂⟩ := exists_word_instrument J hJ out
  obtain ⟨B₁, b, hB₁, h₁⟩ := exists_rl_polyBound hx0 (by linarith) (T.fragRatio_nonneg t hp0)
    (T.fragRatio_lt_one ht hp0 hp1) T.growth
  obtain ⟨B, hB, hcomp⟩ := polyBound_comp_exp b hB₁ hB₂
  refine ⟨m, B, b + 4, hB, fun {κ R} _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨w, hsz, hw⟩ := h₂ c hc (half_pos hε)
  set g := (cword (dilT m c hc) w).get with hg
  set σ := csched (dilT m c hc) w with hσ
  have hinj : SlotsInj g := slotsInj_cword _ w
  have hsched : AWSched g σ := awSched_csched _ w
  have hm : 0 < awsize g σ := by
    have := Fintype.card_pos (α := CQ A (AQ O m κ (Fin (c.flatten.length + 1))))
    unfold awsize
    omega
  obtain ⟨r, l, he, hs⟩ := h₁ (cword (dilT m c hc) w).length (awsize g σ)
    (by unfold awsize; omega) hm (half_pos hε)
  have hn : (instrMem c hc w r).n + 2 ≤ linN r (awsize g σ) := adaptSpec_n_le g _ σ hsched r
  have hT0 : 0 < sizeT ILoc.foot c := by
    have := Fintype.card_pos (α := κ)
    unfold sizeT
    omega
  refine ⟨w, r, l, fun I _ ν hν => ?_, ?_⟩
  · have h3 : statDist ν.out (awLaw g fun x ρ => dRd (cRd x ρ)) ≤ ε / 2 := by
      rcases lt_or_ge (ε / 2) 1 with h | h
      · obtain ⟨e1, e2⟩ := he h
        have htol : (instrMem c hc w r).FragTol isInj (T.injRate t p)
            (distErr (cword (dilT m c hc) w).length (T.injRate t p) r)
              (awLaw g fun x ρ => dRd (cRd x ρ)) :=
          (fragTol_adaptSpec g _ σ hinj r hx0).withRd _ _ fun _ _ => rfl
        refine (T.statDist_towerF_le_two_pow hT hF ht hp0 hp1 htol l ν hν).trans ?_
        have h4 : (((instrMem c hc w r).n + 2 : ℕ) : ℝ) * T.fragRatio t p ^ (2 ^ l - 1) ≤
            ε / 2 / 2 := by
          refine le_trans ?_ e2
          gcongr
          exact pow_nonneg (T.fragRatio_nonneg t hp0) _
        linarith
      · exact (statDist_le_one ν.isProbDist_out (isProbDist_awLaw g _ hinj)).trans h
    have h5 := (statDist_triangle ν.out (awLaw g fun x ρ => dRd (cRd x ρ))
      (iLaw J out c.flatten)).trans (add_le_add h3 hw)
    linarith
  · refine le_trans ?_ ((hs.trans (hcomp _ _ hT0 hε hsz)))
    calc (((T.towerF (instrMem c hc w r) l).n + 2 : ℕ) : ℝ)
        ≤ (((instrMem c hc w r).n + 2 : ℕ) : ℝ) * (T.growth : ℝ) ^ l := by
          exact_mod_cast T.card_towerF_le (instrMem c hc w r) l
      _ ≤ (linN r (awsize g σ) : ℝ) * (T.growth : ℝ) ^ l := by gcongr

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : StabCode ι}
  {S' : StabCode ι'} {t t' : ℕ}

/-- **The threshold theorem of the basic model for any stabilizer code** (Gottesman, Theorem 10.4 in
the basic model of Definition 10.1). Let `S` be a stabilizer code with one logical qubit and
distance at least `2 t + 1`, `t ≥ 1`, and let `p` be below the threshold of its gadget table, which
is positive (`Kit.univThreshold_pos`). Fix a finite set of kinds of locations, the kind `k` a finite
family of instruments `J k a`: unitary gates, preparations, general channels and measurements in any
basis. There are a constant `B` and an exponent `b` such that every circuit in time steps of size
`T` of such locations, started on `|0…0⟩` and ended by the `Z` measurement of every qubit, in which
the operation of every location is an arbitrary function of the outcomes of the earlier steps, has
for every `ε > 0` a level of the concatenation of `S` whose outcome distribution, final measurements
and records, is within `ε` of the circuit's for every noise of rate at most `p` at every location,
with at most `B T log (2 + T / ε) ^ b` locations. The records cost nothing.

A stabilizer code with several logical qubits contains one with one logical qubit and at least the
same distance (`StabCode.exists_subcode_one`).

The locations and their qubits are those of the circuit, as in Definition 10.1; the outcomes control
the operation done at a location. Classical computation is flawless (Definition 10.1, item 5).

**Scope restriction** (relative to Theorem 10.4): the family is indexed by the words, the number `r`
of rounds of distillation and the level `l`; the faults act on the blocks of the faulty locations
and on an environment; the program has a wait location on every idle qubit, but the gadgets of the
table have none for the physical qubits that are idle inside a gadget (`CRec.threshold_instrument`
has them, for the Steane code). -/
theorem threshold_stabCode_instrument (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk hd True).univThreshold t (1 / 105))
    (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
      [Fintype R] [DecidableEq R] (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c) {ε : ℝ},
      0 < ε → ∃ (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r l : ℕ),
        (∀ (I : Type) [Fintype I]
          (ν : AdvNoise ((stabTable hk hd True).towerF (instrMem c hc w r) l).noisy I),
          (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
        ((((stabTable hk hd True).towerF (instrMem c hc w r) l).n + 2 : ℕ) : ℝ) ≤
          polyBound B b (sizeT ILoc.foot c) ε :=
  threshold_kit_instrument _ (stabTable_isFTF hk hd True) (stabTable_fragLocal hk hd True) ht hp0 hp
    J hJ out

/-- **Adaptive words with all logical qubits of a stabilizer code at every level** (Gottesman,
Theorems 10.4 and 14.7 with Sections 13.3–13.5 and 14.3): under the hypotheses of
`StabKit.threshold_tower_regs_of_distills`, for every adaptive Clifford + `T` word whose
measurements write different record slots and every `ε > 0` there are a number `r` of rounds of
distillation and a number of levels from which on the simulation of its program has an outcome
distribution within `ε` of the outcome law of the word. -/
theorem threshold_tower_regs_adaptiveWord (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) {κ R : Type} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ} (g : Fin k → ALetter κ R)
    {Out : Type} [Fintype Out] [DecidableEq Out] (rd : (κ → F2) → (R → F2) → Out) (σ : Fin k → ℕ)
    (hg : SlotsInj g) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ (j₀ : Lam S.numLogical L) (I : Type) [Fintype I]
      (ν : AdvNoise (levSeq (towK hk t True) (L + 1) (towSpec (adaptMem g rd σ r) L j₀)).noisy I),
        (∀ l, ν.rate l ≤ p) → statDist ν.out (awLaw g rd) ≤ ε :=
  threshold_tower_regs_of_distills hk hd ht hp0 hp
    (distillsAdaptMem g rd σ hg (injRate_tower_lt hk ht hp)) hε

/-- **Theorem 10.4 with all logical qubits of a stabilizer code at every level** (Gottesman, Theorem
10.4 in the basic model of Definition 10.1, with Theorem 14.7 and Sections 13.3–13.5 and 14.3). Let
`S` have `k ≥ 1` logical qubits and distance at least `2 t + 1`, `t ≥ 1`, and let `p` be at most
`StabKit.towThreshold S t`. For every circuit of instruments as in
`StabKit.threshold_stabCode_instrument` and every `ε > 0` there are words, a number `r` of rounds of
distillation and a number of levels from which on the simulation of the program by the concatenation
of `S` with itself, each qubit of the program being the logical qubit `j₀` of its own block of the
highest level, has an outcome distribution within `ε` of the circuit's, for noise of rate at most
`p` that acts on the blocks of the faulty locations and an environment. The blocks of the level `L`
hold `k ^ L` qubits, so the number of locations is not polylogarithmic for `k ≥ 2`. -/
theorem threshold_tower_regs_instrument (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ m : K → ℕ, ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R]
      [DecidableEq R] (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r L₀ : ℕ), ∀ L ≥ L₀,
          ∀ (j₀ : Lam S.numLogical L) (I : Type) [Fintype I]
            (ν : AdvNoise (levSeq (towK hk t True) (L + 1)
              (towSpec (instrMem c hc w r) L j₀)).noisy I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε := by
  obtain ⟨m, _, _, h₂⟩ := exists_word_instrument J hJ out
  refine ⟨m, fun {κ R} _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨w, -, hw⟩ := h₂ c hc (half_pos hε)
  obtain ⟨r, L₀, h⟩ := threshold_tower_regs_adaptiveWord hk hd ht hp0 hp
    (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ)) (csched (dilT m c hc) w)
    (slotsInj_cword _ w) (half_pos hε)
  refine ⟨w, r, L₀, fun L hL j₀ I _ ν hν => ?_⟩
  have h1 := (statDist_triangle ν.out _ (iLaw J out c.flatten)).trans
    (add_le_add (h L hL j₀ I ν hν) hw)
  linarith

/-- **Theorem 10.4 with all logical qubits of a stabilizer code at the highest level** (Gottesman,
Theorem 10.4 in the basic model of Definition 10.1, with Theorem 14.7 and Sections 13.3–13.5): the
code `S` with `k ≥ 1` logical qubits and distance at least `2 t + 1` is encoded in the
concatenation of a code `S'` with one logical qubit and distance at least `2 t' + 1`, `t' ≥ 1`. For
every rate below the threshold of the table of `S'`, every circuit of instruments as in
`StabKit.threshold_stabCode_instrument` and every `ε > 0` there are words, a number `r` of rounds of
distillation and a level from which on the simulation of the program, each of whose qubits is the
logical qubit `j₀` of its own block of `S`, has an outcome distribution within `ε` of the
circuit's. -/
theorem threshold_regs_stabCode_instrument (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < (stabTable hk' hd' True).univThreshold t' (1 / 105)) (j₀ : Fin S.numLogical)
    (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ m : K → ℕ, ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R]
      [DecidableEq R] (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε →
        ∃ (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r l₀ : ℕ), ∀ l, l₀ ≤ l →
          ∀ (I : Type) [Fintype I] (ν : AdvNoise ((stabTable hk' hd' True).towerF
            ((stabRegTable hk t True).ftSpec ((instrMem c hc w r).toReg j₀)) l).noisy I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε := by
  obtain ⟨h1, h2⟩ := (stabTable hk' hd' True).lt_univThreshold ht hp0 hp
  obtain ⟨x, hx1, hx2⟩ := exists_between h2
  obtain ⟨m, _, _, h₂⟩ := exists_word_instrument J hJ out
  refine ⟨m, fun {κ R} _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨w, -, hw⟩ := h₂ c hc (half_pos hε)
  obtain ⟨r, l₀, h⟩ := threshold_regs_stabCode_of_distills hk hd hk' ht hd' hp0 h1 hx1
    ((distillsAdaptMem (cword (dilT m c hc) w).get (fun x ρ => dRd (cRd x ρ))
      (csched (dilT m c hc) w) (slotsInj_cword _ w) (x := x) (by linarith)).toReg j₀) (half_pos hε)
  refine ⟨w, r, l₀, fun l hl I _ ν hν => ?_⟩
  have h3 := (statDist_triangle ν.out _ (iLaw J out c.flatten)).trans
    (add_le_add (h l hl I ν hν) hw)
  linarith

end StabKit

end HilbertMB
