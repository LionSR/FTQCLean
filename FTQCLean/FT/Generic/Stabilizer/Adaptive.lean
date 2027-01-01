/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Polylog
import FTQCLean.FT.Generic.NoiseThresholds.SharedUniv
import FTQCLean.FT.Generic.Scheduling.SourceSched
import FTQCLean.FT.Generic.Stabilizer.Univ
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Threshold
import FTQCLean.FT.Universal.Adaptive.InstrumentFinal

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
the word, so Theorem 14.7 for the tower of the code applies. The gadgets of the code run in time
steps with a wait location on every idle qubit, so the simulation of the program at every level is a
circuit in time steps in which every physical qubit has a location in every step between its first
and its last location (`Kit.KSpec.InTimeSteps`), as Definition 10.1, item 3, requires.

The noise is adversarial (Definition 14.1). The theorems hold for faults that act on the blocks of
their locations and an environment for every block, and for faults with one environment shared by
all the locations that lie in no gadget of error correction of any level (`Kit.ESpec`,
`FTQCLean.FT.Generic.NoiseThresholds.SharedUniv`). The shared environment is coupled to the
locations in the order in which the circuit lists them. Within a time step this is the order in
which the gadgets of the step are listed.

As in the book, the protocols form a family indexed by one number `l`. The family depends neither on
the circuit nor on the accuracy or the rate: the protocol `F_l` has a word `w l` for every
operation, `l` rounds of distillation and the level `l` of the code. For the concatenation of a code
with all its logical qubits at every level the error decreases exponentially in the level, and the
protocol of the level `L` has `log₂ (L + 1)` rounds.

## Main definitions

* `SteaneKit.adaptSpec`: the program of an adaptive word with `r` rounds of distillation.
* `StabKit.adaptMem`: the same over the qubit alphabet that shows nothing in the final readout.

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

/-- **The program of an adaptive word tolerates injection faults, with one environment shared by all
its locations** (Gottesman, Sections 13.4, 13.5, eq. (14.59) and Definition 14.1): with `r` rounds
of distillation, noise of rate at most `x` at the injections and at most `q` at the other locations
gives an outcome distribution within `N q + √X + X / 2` of the outcome law of the word, `N` the
number of locations and `X = k 105 ^ (2 ^ r - 1) x ^ (2 ^ r)` for a word of `k` letters. -/
theorem sharedTol_adaptSpec (hg : SlotsInj g) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (adaptSpec g rd σ r).SharedTol isInj x (distErr k x r) (awLaw g rd) := by
  obtain ⟨r₀, -⟩ := CMCircuit.noisyViewAny_realizedIn_noisySharedAny
    (alinSched g rd σ r).spec.circuit (alinSched g rd σ r).spec.layout.blk
    ⟨Unit, CMCircuit.trivialViewLocalRealization (alinSched g rd σ r).spec.gateLocal Unit
      fun _ => ()⟩
  refine sharedTol_ofQSpec _ (.of_forall_rate r₀ fun I _ ν hν => ?_)
  simpa [distErr] using statDist_alinSched_le_shared g rd hg σ r hx le_rfl ν hν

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

/-- **Enough rounds of distillation make the error of an adaptive word small**, for every injection
rate below `1 / 105` and with one environment shared by all locations (Gottesman,
Sections 13.3–13.5 and Definition 14.1). -/
theorem exists_sharedTol_adaptMem (hg : SlotsInj g) {x : ℝ} (hx0 : 0 ≤ x) (hx : 105 * x < 1)
    {ε : ℝ} (hε : 0 < ε) : ∃ r, (adaptMem g rd σ r).SharedTol isInj x ε (awLaw g rd) := by
  obtain ⟨r, hr⟩ := ((tendsto_distErr k hx0 hx).eventually_le_const hε).exists
  exact ⟨r, ((sharedTol_adaptSpec g rd σ hg r hx0).withRd _ _ fun _ _ => rfl).mono le_rfl hr⟩

omit [Nonempty κ] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The program of an adaptive word is a circuit in time steps with a wait location on every idle
qubit** (Gottesman, Definition 10.1). -/
theorem adaptMem_inTimeSteps {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (adaptMem g rd σ r).InTimeSteps :=
  (inTimeSteps_ofQSpec (isSched_alinSched g rd hσ r) (exists_step_alinSched g rd hσ r)).withRd _ _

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

omit [∀ k, DecidableEq (η k)] in
/-- **The program of a circuit of instruments tolerates injection faults** up to the error of the
distillation, with one environment shared by all its locations. -/
theorem sharedTol_instrMem {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R]
    [DecidableEq R] {m : K → ℕ} (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    (instrMem c hc w r).SharedTol isInj x (distErr (cword (dilT m c hc) w).length x r)
      (awLaw (cword (dilT m c hc) w).get fun x ρ => dRd (cRd x ρ)) :=
  (sharedTol_adaptSpec _ _ _ (slotsInj_cword _ w) r hx).withRd _ _ fun _ _ => rfl

omit [∀ k, DecidableEq (η k)] in
/-- **The number of locations of the program of a circuit of instruments**, wait locations
included. -/
theorem instrMem_n_le {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [DecidableEq R]
    {m : K → ℕ} (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r : ℕ) :
    (instrMem c hc w r).n + 2 ≤
      linN r (awsize (cword (dilT m c hc) w).get (csched (dilT m c hc) w)) :=
  adaptSpec_n_le _ _ _ (awSched_csched _ w) r

omit [∀ k, DecidableEq (η k)] in
/-- **The program of a circuit of instruments is a circuit in time steps with a wait location on
every idle qubit** (Gottesman, Definition 10.1). -/
theorem instrMem_inTimeSteps {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
    [DecidableEq R] {m : K → ℕ} (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c)
    (w : ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))) (r : ℕ) :
    (instrMem c hc w r).InTimeSteps :=
  adaptMem_inTimeSteps _ _ (awSched_csched _ w) r

/-- **Theorem 10.4 for a gadget table with the preparation of the magic state** (Gottesman, Theorem
10.4 in the basic model of Definition 10.1, with Theorem 14.7 and Sections 13.3–13.5): let `T` be a
kit over the qubit alphabet, fault tolerant for a code correcting `t ≥ 1` errors. Fix a finite set
of kinds of locations, the kind `k` a finite family of instruments `J k a`. There is a family of
protocols indexed by one number `l`: `F_l(c)` is the level `l` of the tower of `T` on the program of
`c` with `l` rounds of distillation and words `w l` that depend on `l` only. For every rate `p`
below the threshold of `T` for distillation tolerating the injection rates below `1 / 105` there are
a constant `B` and an exponent `b` such that for every circuit `c` in time steps of size `T₀` of
such locations, the operation of every location being an arbitrary function of the outcomes of the
earlier steps, and every `ε > 0` there is an `l₀` such that the outcome distribution of `F_l(c)`,
`l ≥ l₀`, for every noise of rate at most `p` at every location, is within `ε` of the circuit's, and
`F_(l₀)(c)` has at most `B T₀ log (2 + T₀ / ε) ^ b` locations. This holds for block-local noise and
for the noise of Definition 14.1 with one environment shared by all the locations that lie in no
gadget of error correction of any level: the environment blocks `e`, their state and the locations
that reach them are arbitrary. If the gadgets of `T` run in time steps with every system in a
location, then every `F_l(c)` is a circuit in time steps with a wait location on every idle
qubit. -/
theorem threshold_kit_instrument {W Sc Rb : Type} [Fintype W] [DecidableEq W] [Fintype Rb]
    [DecidableEq Rb] [Nonempty W] [Fintype Sc] [DecidableEq Sc]
    (T : Kit (alph True fun _ => ()) (alph True fun _ => ()) W Sc Rb) {t : ℕ}
    (hT : T.IsFTF t isInj) (hF : T.FragLocal isInj isInj) (ht : 1 ≤ t)
    (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))),
      ∀ {p : ℝ}, 0 ≤ p → p < T.univThreshold t (1 / 105) → ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧
        ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R]
          (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c) {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
            (∀ l, l₀ ≤ l → (∀ (I : Type) [Fintype I]
              (ν : AdvNoise (T.towerF (instrMem c hc (w l) l) l).noisy I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
              ∀ e : ESpec (alph True fun _ => ()) (κ ⊕ R → F2), e.spec = instrMem c hc (w l) l →
                ∀ (I : Type) [Fintype I] (ν : AdvNoise (T.elevel e l).noisy I),
                  (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
            (((T.towerF (instrMem c hc (w l₀) l₀) l₀).n + 2 : ℕ) : ℝ) ≤
              polyBound B b (sizeT ILoc.foot c) ε ∧
            (T.InTimeSteps id → ∀ l, (T.towerF (instrMem c hc (w l) l) l).InTimeSteps) := by
  obtain ⟨m, D, w, hD, hw⟩ := exists_word_instrument_family J hJ out
  refine ⟨m, fun l => w (2 ^ l), fun {p} hp0 hp => ?_⟩
  obtain ⟨hp1, hp2⟩ := T.lt_univThreshold ht hp0 hp
  have hx0 := T.injRate_nonneg ht hp0 hp1
  obtain ⟨B, b, hB, hK⟩ := exists_family_level_kit hx0 (by linarith) (T.fragRatio_nonneg t hp0)
    (T.fragRatio_lt_one ht hp0 hp1) zero_le_one hD T.growth 0
  refine ⟨B, b, hB, fun {κ R} _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨l₀, -, h1, h2⟩ := hK (size_iLoc_pos c) hε
  refine ⟨l₀, fun l hl => ?_, le_trans ?_ (h2 (hw c hc _).1),
    fun hS l => hS.towerF (instrMem_inTimeSteps c hc _ l) l⟩
  · have key : ∀ P : (κ ⊕ R → F2) → ℝ, IsProbDist P →
        statDist P (awLaw (cword (dilT m c hc) (w (2 ^ l))).get fun x ρ => dRd (cRd x ρ)) ≤
          (((instrMem c hc (w (2 ^ l)) l).n + 2 : ℕ) : ℝ) *
              (p * T.fragRatio t p ^ ∑ j ∈ range l, (t + 1) ^ j) +
            distErr (cword (dilT m c hc) (w (2 ^ l))).length (T.injRate t p) l →
        statDist P (iLaw J out c.flatten) ≤ ε := fun P hP h => by
      rcases le_or_gt ε 1 with hε1 | hε1
      · refine ((statDist_triangle P _ (iLaw J out c.flatten)).trans (add_le_add h
          (hw c hc (2 ^ l)).2)).trans (le_trans ?_ (h1 l hl hε1 (length_le_awsize _ _)
            (hw c hc (2 ^ l)).1))
        rw [one_mul]
        have h3 := mul_nonneg hp0
          (pow_nonneg (T.fragRatio_nonneg t hp0) (∑ j ∈ range l, (t + 1) ^ j))
        gcongr
        · exact instrMem_n_le c hc _ l
        · exact T.mul_fragRatio_pow_sum_le ht hp0 hp1 l
      · exact (statDist_le_one hP (isProbDist_iLaw hJ out c hc)).trans hε1.le
    have hs := sharedTol_instrMem c hc (w (2 ^ l)) l hx0
    refine ⟨fun I _ ν hν => key _ ν.isProbDist_out
      (T.statDist_towerF_le hT hF ht hp0 hp1 hs.fragTol l ν hν), fun e he I _ ν hν =>
        key _ ν.isProbDist_out ?_⟩
    rw [← he] at hs ⊢
    exact T.statDist_elevel_le hT hF ht hp0 hp1 hs l ν hν
  · calc (((T.towerF (instrMem c hc (w (2 ^ l₀)) l₀) l₀).n + 2 : ℕ) : ℝ)
        ≤ (((instrMem c hc (w (2 ^ l₀)) l₀).n + 2 : ℕ) : ℝ) * (T.growth : ℝ) ^ l₀ := by
          exact_mod_cast T.card_towerF_le (instrMem c hc (w (2 ^ l₀)) l₀) l₀
      _ ≤ _ := by
          gcongr
          exact instrMem_n_le c hc _ l₀

variable {ι ι' : Type} [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι'] {S : StabCode ι}
  {S' : StabCode ι'} {t t' : ℕ}

/-- **The threshold theorem of the basic model for any stabilizer code** (Gottesman, Theorem 10.4 in
the basic model of Definition 10.1). Let `S` be a stabilizer code with one logical qubit and
distance at least `2 t + 1`, `t ≥ 1`. Fix a finite set of kinds of locations, the kind `k` a finite
family of instruments `J k a`: unitary gates, preparations, general channels and measurements in any
basis. There is a family of fault-tolerant protocols indexed by one number `l`: `F_l(c)` is the
level `l` of the concatenation of `S`, with the gadgets of its table, on the program of `c` with `l`
rounds of distillation and words `w l` of the operations that depend on `l` only. The threshold
`p_T` is that of the gadget table of `S`, which is positive (`Kit.univThreshold_pos`). For every
`p < p_T` there are a constant `B` and an exponent `b` such that for every circuit `c` in time steps
of size `T` of such locations, started on `|0…0⟩` and ended by the `Z` measurement of every qubit,
in which the operation of every location is an arbitrary function of the outcomes of the earlier
steps, and every `ε > 0` there is an `l₀` such that

* the outcome distribution of `F_l(c)`, final measurements and records, is within `ε` of the
  circuit's for every `l ≥ l₀` and every noise of rate at most `p` at every location, with an
  environment for every block or with one environment shared by all the locations that lie in no
  gadget of error correction (Definition 14.1; `FTQCLean.FT.Generic.NoiseThresholds.SharedUniv`);
* `F_(l₀)(c)` has at most `B T log (2 + T / ε) ^ b` locations. The records cost nothing;
* every `F_l(c)` is a circuit in time steps in which every physical qubit, the ancillas inside the
  gadgets included, has a location in every step between its first and its last location, possibly a
  wait location.

A stabilizer code with several logical qubits contains one with one logical qubit and at least the
same distance (`StabCode.exists_subcode_one`).

The locations and their qubits are those of the circuit, as in Definition 10.1; the outcomes control
the operation done at a location. Classical computation is flawless (Definition 10.1, item 5).

As in Definition 10.2 (L8096–8105), a fault acts on the qubits of its location; here it may also
act on an environment. As in Theorem 10.4 (L8777–8778), the circuit starts with preparations and
ends with measurements: the program begins with a preparation of every qubit, run on error-free
blocks of the code, and no qubit has a wait location before its first location or after its last
one. -/
theorem threshold_stabCode_instrument (hk : S.numLogical = 1) (ht : 1 ≤ t)
    (hd : S.DistGE (2 * t + 1)) (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2))
    (hJ : ∀ k a, (J k a).IsTP) (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))),
      ∀ {p : ℝ}, 0 ≤ p → p < (stabTable hk hd True).univThreshold t (1 / 105) →
        ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
          [Fintype R] [DecidableEq R] (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c)
          {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
            (∀ l, l₀ ≤ l → (∀ (I : Type) [Fintype I]
              (ν : AdvNoise ((stabTable hk hd True).towerF (instrMem c hc (w l) l) l).noisy I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
              ∀ e : ESpec (alph True fun _ => ()) (κ ⊕ R → F2), e.spec = instrMem c hc (w l) l →
                ∀ (I : Type) [Fintype I] (ν : AdvNoise ((stabTable hk hd True).elevel e l).noisy I),
                  (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
            ((((stabTable hk hd True).towerF (instrMem c hc (w l₀) l₀) l₀).n + 2 : ℕ) : ℝ) ≤
              polyBound B b (sizeT ILoc.foot c) ε ∧
            ∀ l, ((stabTable hk hd True).towerF (instrMem c hc (w l) l) l).InTimeSteps := by
  obtain ⟨m, w, h⟩ := threshold_kit_instrument _ (stabTable_isFTF hk hd True)
    (stabTable_fragLocal hk hd True) ht J hJ out
  refine ⟨m, w, fun hp0 hp => ?_⟩
  obtain ⟨B, b, hB, h⟩ := h hp0 hp
  refine ⟨B, b, hB, fun c hc ε hε => ?_⟩
  obtain ⟨l₀, h1, h2, h3⟩ := h c hc hε
  exact ⟨l₀, h1, h2, h3 (stabTable_inTimeSteps hk hd True)⟩

/-- **Adaptive words with all logical qubits of a stabilizer code at every level** (Gottesman,
Theorems 10.4 and 14.7 with Sections 13.3–13.5 and 14.3): under the hypotheses of
`StabKit.threshold_tower_regs_of_distills`, for every adaptive Clifford + `T` word whose
measurements write different record slots and every `ε > 0` there are a number `r` of rounds of
distillation and a number of levels from which on the simulation of its program has an outcome
distribution within `ε` of the outcome law of the word, for block-local noise and for noise with one
environment shared by all the locations that lie in no gadget of error correction
(Definition 14.1). -/
theorem threshold_tower_regs_adaptiveWord (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) {κ R : Type} [Fintype κ]
    [DecidableEq κ] [Nonempty κ] [Fintype R] [DecidableEq R] {k : ℕ} (g : Fin k → ALetter κ R)
    {Out : Type} [Fintype Out] [DecidableEq Out] (rd : (κ → F2) → (R → F2) → Out) (σ : Fin k → ℕ)
    (hg : SlotsInj g) {ε : ℝ} (hε : 0 < ε) :
    ∃ r L₀ : ℕ, ∀ L ≥ L₀, ∀ j₀ : Lam S.numLogical L,
      (∀ (I : Type) [Fintype I] (ν : AdvNoise (levSeq (towK hk t True) (L + 1)
        (towSpec (adaptMem g rd σ r) L j₀)).noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
      ∀ e : ESpec (towA S.numLogical True (L + 1)) Out, e.spec = towSpec (adaptMem g rd σ r) L j₀ →
        ∀ (I : Type) [Fintype I] (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e).noisy I),
          (∀ l, ν.rate l ≤ p) → statDist ν.out (awLaw g rd) ≤ ε := by
  have hs := one_le_size S t
  obtain ⟨r, hr⟩ := exists_sharedTol_adaptMem g rd σ hg (x := 4 * (6 * wL S t) * p) (by positivity)
    (injRate_tower_lt hk ht hp) (half_pos hε)
  obtain ⟨L₀, h⟩ := exists_level_mul_le ((adaptMem g rd σ r).n + 2) p (half_pos hε)
  refine ⟨r, L₀, fun L hL j₀ => ?_⟩
  have h1 : (towSpec (adaptMem g rd σ r) L j₀).SharedTol (towInj S.numLogical True (L + 1)) _
    (ε / 2) (awLaw g rd) := hr.toReg j₀
  have key : (((towSpec (adaptMem g rd σ r) L j₀).n + 2 : ℕ) : ℝ) * (p / 2 ^ (L + 1)) + ε / 2 ≤
      ε := (add_le_add (h L hL) le_rfl).trans (add_halves ε).le
  refine ⟨fun I _ ν hν => (statDist_tower_regs_le_of_fragTol hk hd ht h1.fragTol hp0 hp le_rfl ν
    hν).trans key, fun e he I _ ν hν => ?_⟩
  rw [← he] at h1 key
  exact (statDist_tower_regs_shared_le_of_sharedTol hk hd ht h1 hp0 hp le_rfl ν hν).trans key

/-- **Theorem 10.4 with all logical qubits of a stabilizer code at every level** (Gottesman, Theorem
10.4 in the basic model of Definition 10.1, with Theorem 14.7 and Sections 13.3–13.5 and 14.3). Let
`S` have `k ≥ 1` logical qubits and distance at least `2 t + 1`, `t ≥ 1`. For instruments as in
`StabKit.threshold_stabCode_instrument` there is a family of protocols indexed by the level `L`: the
simulation, by the concatenation of `S` with itself, of the program of the circuit with
`log₂ (L + 1)` rounds of distillation and words `w L` that depend on `L` only, each qubit of the
program being the logical qubit `j₀` of its own block of the highest level. For every `p` at most
`StabKit.towThreshold S t`, every circuit of instruments and every `ε > 0` there is an `L₀` such
that every member `L ≥ L₀` has an outcome distribution within `ε` of the circuit's, for noise of
rate at most `p` that acts on the blocks of the faulty locations and their environments, or for
noise with one environment shared by all the locations that lie in no gadget of error correction of
any level (Definition 14.1). Every member is a circuit in time steps with a wait location on every
idle physical qubit. The blocks of the level `L` hold `k ^ L` qubits, so the number of locations is
not polylogarithmic for `k ≥ 2`. -/
theorem threshold_tower_regs_instrument (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))),
      ∀ {p : ℝ}, 0 ≤ p → p ≤ towThreshold S t → ∀ {κ R : Type} [Fintype κ] [DecidableEq κ]
        [Nonempty κ] [Fintype R] [DecidableEq R] (c : List (List (ILoc η O A κ R)))
        (hc : IsICircuit c) {ε : ℝ}, 0 < ε → ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ j₀ : Lam S.numLogical L,
          (levSeq (towK hk t True) (L + 1)
            (towSpec (instrMem c hc (w L) (Nat.log 2 (L + 1))) L j₀)).InTimeSteps ∧
          (∀ (I : Type) [Fintype I] (ν : AdvNoise (levSeq (towK hk t True) (L + 1)
              (towSpec (instrMem c hc (w L) (Nat.log 2 (L + 1))) L j₀)).noisy I),
            (∀ l, ν.rate l ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
          ∀ e : ESpec (towA S.numLogical True (L + 1)) (κ ⊕ R → F2),
            e.spec = towSpec (instrMem c hc (w L) (Nat.log 2 (L + 1))) L j₀ →
              ∀ (I : Type) [Fintype I]
                (ν : AdvNoise (elevSeq (towK hk t True) (L + 1) e).noisy I),
                (∀ l, ν.rate l ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε := by
  obtain ⟨m, D, w, hD, hw⟩ := exists_word_instrument_family J hJ out
  refine ⟨m, w, fun {p} hp0 hp κ R _ _ _ _ _ c hc ε hε => ?_⟩
  have hx := injRate_tower_lt hk ht hp
  have hs := one_le_size S t
  have hx0 : 0 ≤ 4 * (6 * wL S t) * p := by positivity
  obtain ⟨L₀, h⟩ := exists_family_level_tower hx0 hx hp0 (by nlinarith) hD
    (sizeT ILoc.foot c) hε
  refine ⟨L₀, fun L hL j₀ => ⟨inTimeSteps_levSeq (towK_inTimeSteps hk t True) (L + 1)
    ((instrMem_inTimeSteps c hc _ _).toReg j₀), ?_⟩⟩
  set s := towSpec (instrMem c hc (w L) (Nat.log 2 (L + 1))) L j₀ with hs'
  have key : ∀ P : (κ ⊕ R → F2) → ℝ,
      statDist P (awLaw (cword (dilT m c hc) (w L)).get fun x ρ => dRd (cRd x ρ)) ≤
        ((s.n + 2 : ℕ) : ℝ) * (p / 2 ^ (L + 1)) + distErr (cword (dilT m c hc) (w L)).length
          (4 * (6 * wL S t) * p) (Nat.log 2 (L + 1)) →
      statDist P (iLaw J out c.flatten) ≤ ε := fun P hP => by
    refine ((statDist_triangle P _ (iLaw J out c.flatten)).trans (add_le_add hP
      (hw c hc L).2)).trans (le_trans ?_ (h L hL (length_le_awsize _ _) (hw c hc L).1))
    gcongr
    exact instrMem_n_le c hc (w L) _
  have h1 : s.SharedTol (towInj S.numLogical True (L + 1)) _ _ _ :=
    (sharedTol_instrMem c hc (w L) (Nat.log 2 (L + 1)) hx0).toReg j₀
  refine ⟨fun I _ ν hν => key _ (statDist_tower_regs_le_of_fragTol hk hd ht h1.fragTol hp0 hp le_rfl
    ν hν), fun e he I _ ν hν => key _ ?_⟩
  rw [← he] at h1 ⊢
  exact statDist_tower_regs_shared_le_of_sharedTol hk hd ht h1 hp0 hp le_rfl ν hν

/-- **Theorem 10.4 with all logical qubits of a stabilizer code at the highest level** (Gottesman,
Theorem 10.4 in the basic model of Definition 10.1, with Theorem 14.7 and Sections 13.3–13.5): the
code `S` with `k ≥ 1` logical qubits and distance at least `2 t + 1` is encoded in the
concatenation of a code `S'` with one logical qubit and distance at least `2 t' + 1`, `t' ≥ 1`. For
instruments as in `StabKit.threshold_stabCode_instrument` there is a family of protocols indexed by
one number `l`: blocks of `S` over the level `l` of `S'`, for the program of the circuit with `l`
rounds of distillation and words `w l` that depend on `l` only, each of whose qubits is the logical
qubit `j₀` of its own block of `S`. For every rate `p` below the threshold of the table of `S'`
there are a constant `B` and an exponent `b` such that for every circuit of instruments of size `T`
and every `ε > 0` there is an `l₀` such that every member `l ≥ l₀` has an outcome distribution
within `ε` of the circuit's, for block-local noise and for noise with one environment shared by all
the locations that lie in no gadget of error correction of any level (Definition 14.1), and the
member `l₀` has at most `B T log (2 + T / ε) ^ b` locations. Every member is a circuit in time steps
with a wait location on every idle physical qubit. -/
theorem threshold_regs_stabCode_instrument (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (hk' : S'.numLogical = 1) (ht : 1 ≤ t') (hd' : S'.DistGE (2 * t' + 1)) (j₀ : Fin S.numLogical)
    (J : ∀ k, A k → KrausFamily (η k → F2) (η k → F2)) (hJ : ∀ k a, (J k a).IsTP)
    (out : ∀ k a, (J k a).Index → O k → F2) :
    ∃ (m : K → ℕ) (w : ℕ → ∀ k, List (RGate ((η k ⊕ (O k ⊕ Fin (m k))) ⊕ A k))),
      ∀ {p : ℝ}, 0 ≤ p → p < (stabTable hk' hd' True).univThreshold t' (1 / 105) →
        ∃ (B : ℝ) (b : ℕ), 0 ≤ B ∧ ∀ {κ R : Type} [Fintype κ] [DecidableEq κ] [Nonempty κ]
          [Fintype R] [DecidableEq R] (c : List (List (ILoc η O A κ R))) (hc : IsICircuit c)
          {ε : ℝ}, 0 < ε → ∃ l₀ : ℕ,
            (∀ l, l₀ ≤ l → (∀ (I : Type) [Fintype I] (ν : AdvNoise
              ((stabTable hk' hd' True).towerF ((stabRegTable hk t True).ftSpec
                ((instrMem c hc (w l) l).toReg j₀)) l).noisy I),
              (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
              ∀ e, e.spec = (instrMem c hc (w l) l).toReg j₀ → ∀ (I : Type) [Fintype I]
                (ν : AdvNoise ((stabTable hk' hd' True).elevel
                  ((stabRegTable hk t True).eft e) l).noisy I),
                (∀ L, ν.rate L ≤ p) → statDist ν.out (iLaw J out c.flatten) ≤ ε) ∧
            ((((stabTable hk' hd' True).towerF ((stabRegTable hk t True).ftSpec
              ((instrMem c hc (w l₀) l₀).toReg j₀)) l₀).n + 2 : ℕ) : ℝ) ≤
                polyBound B b (sizeT ILoc.foot c) ε ∧
            ∀ l, ((stabTable hk' hd' True).towerF ((stabRegTable hk t True).ftSpec
              ((instrMem c hc (w l) l).toReg j₀)) l).InTimeSteps := by
  obtain ⟨m, D, w, hD, hw⟩ := exists_word_instrument_family J hJ out
  refine ⟨m, fun l => w (2 ^ l), fun {p} hp0 hp => ?_⟩
  set K₁ := stabRegTable hk t True
  set K' := stabTable hk' hd' True
  obtain ⟨h1, h2⟩ := K'.lt_univThreshold ht hp0 hp
  obtain ⟨x, hx1, hx2⟩ := exists_between h2
  have hx0 : 0 ≤ x := (K'.injRate_nonneg ht hp0 h1).trans hx1.le
  have hθ0 := K'.fragRatio_nonneg t' hp0
  have hθ1 := (K'.fragRatio_lt_one ht hp0 h1).le
  have hC := K₁.exC_nonneg t
  obtain ⟨l₁, h₁⟩ := Kit.exists_level_top_fragRate_le K₁ K' t ht hp0 h1 hx1
  obtain ⟨B, b, hB, hK⟩ := exists_family_level_kit hx0 (by linarith) hθ0
    (K'.fragRatio_lt_one ht hp0 h1) hC hD K'.growth l₁
  set G₁ : ℕ := K₁.glen + K₁.amax * (K₁.ne + 2)
  refine ⟨G₁ * B, b, by positivity, fun {κ R} _ _ _ _ _ c hc ε hε => ?_⟩
  obtain ⟨l₀, hl₀, h3, h4⟩ := hK (size_iLoc_pos c) hε
  refine ⟨l₀, fun l hl => ?_, ?_, fun l =>
    (stabTable_inTimeSteps hk' hd' True).towerF ((stabRegTable_inTimeSteps hk t True).ftSpec
      ((instrMem_inTimeSteps c hc _ l).toReg j₀)) l⟩
  · set s := (instrMem c hc (w (2 ^ l)) l).toReg j₀ with hs'
    have key : ∀ P : (κ ⊕ R → F2) → ℝ, IsProbDist P →
        statDist P (awLaw (cword (dilT m c hc) (w (2 ^ l))).get fun x ρ => dRd (cRd x ρ)) ≤
          distErr (cword (dilT m c hc) (w (2 ^ l))).length x l + ((s.n + 2 : ℕ) : ℝ) *
            (K₁.exC t * (p * K'.fragRatio t' p ^ ∑ j ∈ range l, (t' + 1) ^ j) ^ (t + 1)) →
        statDist P (iLaw J out c.flatten) ≤ ε := fun P hP h => by
      rcases le_or_gt ε 1 with hε1 | hε1
      · refine ((statDist_triangle P _ (iLaw J out c.flatten)).trans (add_le_add h
          (hw c hc (2 ^ l)).2)).trans (le_trans ?_ (h3 l hl hε1 (length_le_awsize _ _)
            (hw c hc (2 ^ l)).1))
        have h5 : (p * K'.fragRatio t' p ^ ∑ j ∈ range l, (t' + 1) ^ j) ^ (t + 1) ≤
            K'.fragRatio t' p ^ (2 ^ l - 1) := by
          have h6 := K'.mul_fragRatio_pow_sum_le ht hp0 h1 l
          exact (pow_le_of_le_one (mul_nonneg hp0 (pow_nonneg hθ0 _))
            (h6.trans (pow_le_one₀ hθ0 hθ1)) (Nat.succ_ne_zero t)).trans h6
        rw [add_comm (distErr _ _ _)]
        have h8 : s.n + 2 ≤ _ := instrMem_n_le c hc _ l
        gcongr
      · exact (statDist_le_one hP (isProbDist_iLaw hJ out c hc)).trans hε1.le
    have hs : s.SharedTol (fun σ => isInj σ.1) _ _ _ :=
      (sharedTol_instrMem c hc (w (2 ^ l)) l hx0).toReg j₀
    refine ⟨fun I _ ν hν => key _ ν.isProbDist_out (statDist_top_le_mul K₁ K'
      (stabRegTable_isFTF hk hd True) (stabRegTable_fragLocal hk t True)
      (stabTable_isFTF hk' hd' True) (stabTable_fragLocal hk' hd' True) ht hp0 h1
      (h₁ l (hl₀.trans hl)) hs.fragTol I ν hν), fun e he I _ ν hν => key _ ν.isProbDist_out ?_⟩
    rw [← he] at hs ⊢
    exact statDist_etop_le K' K₁ (stabRegTable_isFTF hk hd True) (stabRegTable_fragLocal hk t True)
      (stabTable_isFTF hk' hd' True) (stabTable_fragLocal hk' hd' True) ht hp0 h1
      (h₁ l (hl₀.trans hl)) hs I ν hν
  · calc (((K'.towerF (K₁.ftSpec ((instrMem c hc (w (2 ^ l₀)) l₀).toReg j₀)) l₀).n + 2 : ℕ) : ℝ)
        ≤ (((K₁.ftSpec ((instrMem c hc (w (2 ^ l₀)) l₀).toReg j₀)).n + 2 : ℕ) : ℝ) *
            (K'.growth : ℝ) ^ l₀ := by
          exact_mod_cast K'.card_towerF_le _ l₀
      _ ≤ ((((instrMem c hc (w (2 ^ l₀)) l₀).toReg j₀).n + 2 : ℕ) : ℝ) * G₁ *
            (K'.growth : ℝ) ^ l₀ := by
          gcongr
          exact_mod_cast K₁.card_ftSpec_le ((instrMem c hc (w (2 ^ l₀)) l₀).toReg j₀)
      _ ≤ (linN l₀ _ : ℝ) * G₁ * (K'.growth : ℝ) ^ l₀ := by
          gcongr
          exact instrMem_n_le c hc _ l₀
      _ = G₁ * ((linN l₀ _ : ℝ) * (K'.growth : ℝ) ^ l₀) := by ring
      _ ≤ G₁ * polyBound B b (sizeT ILoc.foot c) ε := by
          gcongr
          exact h4 (hw c hc _).1
      _ = _ := by
          unfold polyBound
          ring

end StabKit

end HilbertMB
