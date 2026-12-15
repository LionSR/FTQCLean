/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Universal.CrBorn
import FTQCSkel.FT.Universal.CrSched
import FTQCLean.FT.Universal.LinBook

/-!
# The threshold theorem for adaptive words in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 10.4 (L8775) in the
model of Definition 10.1 (time steps, wait locations, measurements at any time, free and flawless
classical computation on the records controlling later gates), with the proof of Section 14.7.2.

The fault-tolerant circuit of an adaptive word in time steps is built as for a plain word
(`FProg.ftL`): the program of the circuit of the word with its factories (`FProg.prog`), at the
steps `CRec.awLabTime`, with a wait location on every idle qubit, compiled `l` times with the
Steane code. The records of the measurement letters are cells of the classical memory of the
program: the logical record of a measurement location is decoded from the records of its block
at every level by the classical decoder of the memory model, exactly as the outcomes of the
injections, so a record costs no location and no qubit, however long it is kept. The phase flag
of a controlled phase gate reads these records through the same memory-controlled phase
locations as the feed-forward of an injection.

## Main definitions

* `CRec.auProg`, `CRec.alinSched`: the program of an adaptive word and its schedule.
* `CRec.ftA`, `CRec.ftNoisyA`, `CRec.ftSizeA`: the fault-tolerant circuit, under noise, its size.

## Main statements

* `CRec.statDist_ftNoisyA_le`, `CRec.ftSizeA_le`: error and size at `r` rounds and the level `l`.
* `CRec.threshold_aword_lin`: Theorem 10.4 for adaptive words in time steps.
-/

open Finset

namespace CRec

open HilbertMB HilbertMB.MemTower HilbertMB.MemTower.FProg HilbertStrip CSSTower MTower MInj
  DistillTower MagicRealize CDist

variable {ι R : Type} [Fintype ι] [DecidableEq ι] [DecidableEq R] {k : ℕ}
  (g : Fin k → ALetter ι R) {Out : Type} (rd : (ι → F2) → (R → F2) → Out)

/-- **The qubits of the program of an adaptive word** with `r` rounds of distillation: the
register, the ancillas of the gadgets, the qubits of the factories, the record qubits and the
spare qubit. -/
def AWQ (r : ℕ) : Type :=
  UQ (awCirc g rd r)

noncomputable instance (r : ℕ) : Fintype (AWQ g rd r) :=
  inferInstanceAs (Fintype (UQ (awCirc g rd r)))

noncomputable instance (r : ℕ) : DecidableEq (AWQ g rd r) :=
  inferInstanceAs (DecidableEq (UQ (awCirc g rd r)))

instance (r : ℕ) : Nonempty (AWQ g rd r) :=
  ⟨(Sum.inr none : UQ (awCirc g rd r))⟩

/-- **The program of an adaptive word** with `r` rounds of distillation: the preparation of `|A⟩`
on the raw magic states and of `|0⟩` on the other qubits, the factories, the word with its
gadgets, and the `Z` measurement of the register; the outcome is the readout `rd`. -/
noncomputable def auProg (r : ℕ) :
    QSpec (AWQ g rd r)
      (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length Out :=
  prog (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))

/-- **The schedule of the program of an adaptive word in time steps** with `r` rounds of
distillation. -/
noncomputable def awordTime (σ : Fin k → ℕ) (r : ℕ) :
    Fin ((progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length +
      2) → ℕ :=
  progTime (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))
    (awLabTime g rd σ r)

/-- The schedule of the program of an adaptive word in time steps is valid. -/
theorem isSched_awordTime {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (auProg g rd r).IsSched (awordTime g rd σ r) :=
  isSched_progTime _ _ (opSched_awLabTime g rd hσ r)

/-- **The program of an adaptive word in time steps**: its steps `awordTime`, every qubit
carrying a wait location at every step between two of its locations. -/
noncomputable def alinSched (σ : Fin k → ℕ) (r : ℕ) : TSpec (AWQ g rd r) Out where
  n := (auProg g rd r).wn (awordTime g rd σ r)
  spec := (auProg g rd r).wfill (awordTime g rd σ r)
  time := (auProg g rd r).wtime (awordTime g rd σ r)

/-- The program of an adaptive word in time steps is a circuit in time steps. -/
theorem isSched_alinSched {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (alinSched g rd σ r).spec.IsSched (alinSched g rd σ r).time :=
  QSpec.isSched_wfill (isSched_awordTime g rd hσ r)

/-- No qubit of the program of an adaptive word in time steps is idle. -/
theorem isFull_alinSched {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (alinSched g rd σ r).spec.IsFull (alinSched g rd σ r).time :=
  QSpec.isFull_wfill (isSched_awordTime g rd hσ r)

/-- **The fault-tolerant circuit of an adaptive word in time steps**: the level `l` of the tower
with wait locations of its scheduled program with `r` rounds of distillation. -/
noncomputable def ftA (σ : Fin k → ℕ) (r l : ℕ) : TSpec (towerQ (AWQ g rd r) l) Out :=
  wtower (alinSched g rd σ r) l

/-- **The fault-tolerant circuit of an adaptive word is a circuit in time steps.** -/
theorem isSched_ftA {σ : Fin k → ℕ} (hσ : AWSched g σ) (r l : ℕ) :
    (ftA g rd σ r l).spec.IsSched (ftA g rd σ r l).time :=
  isSched_wtower (isSched_alinSched g rd hσ r) l

/-- **No qubit of the fault-tolerant circuit of an adaptive word is idle.** -/
theorem isFull_ftA {σ : Fin k → ℕ} (hσ : AWSched g σ) (r l : ℕ) :
    (ftA g rd σ r l).spec.IsFull (ftA g rd σ r l).time :=
  isFull_wtower (isSched_alinSched g rd hσ r) (isFull_alinSched g rd hσ r) l

/-- The fault-tolerant circuit of an adaptive word resets every qubit before using it. -/
theorem resetFirst_ftA (σ : Fin k → ℕ) (r l : ℕ) : (ftA g rd σ r l).spec.ResetFirst :=
  resetFirst_wtower
    (QSpec.resetFirst_wfill (resetFirst_prog _ _ : (auProg g rd r).ResetFirst) _) l

/-- **The number of locations of the fault-tolerant circuit of an adaptive word**, wait
locations included. -/
noncomputable def ftSizeA (σ : Fin k → ℕ) (r l : ℕ) : ℕ :=
  (ftA g rd σ r l).n + 2

/-- **The labels of the consumer of an adaptive word**: as for the consumer of the plain word of
its shapes, `4 k + 2 |ι|`. -/
theorem card_accirc_L : Fintype.card (accirc g rd).C.L = 4 * k + 2 * Fintype.card ι := by
  change Fintype.card (TIdx (sh g) ⊕ ((ι ⊕ CIdx (sh g)) ⊕ (Fin k × Fin 3 ⊕ ι))) = _
  have hc : Fintype.card (CIdx (sh g)) = k - Fintype.card (TIdx (sh g)) := by
    rw [Fintype.card_subtype_compl, Fintype.card_fin]
  have ht := card_TIdx_le (sh g)
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  rw [hc]
  omega

/-- **The qubits of the circuit of an adaptive word** with its factories: the register, one
ancilla per letter and the qubits of the factories. -/
theorem card_awCirc_Q (r : ℕ) : Fintype.card (awCirc g rd r).C.Q = Fintype.card ι + k +
    Fintype.card (TIdx (sh g)) * Fintype.card (Fac.depth r).Q := by
  change Fintype.card ((ι ⊕ Fin k) ⊕ (TIdx (sh g) × (Fac.depth r).Q)) = _
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- **The labels of the circuit of an adaptive word** with its factories: those of the factories
and those of the consumer. -/
theorem card_awCirc_L (r : ℕ) : Fintype.card (awCirc g rd r).C.L =
    Fintype.card (TIdx (sh g)) * Fintype.card (Fac.depth r).L + (4 * k + 2 * Fintype.card ι) := by
  change Fintype.card ((TIdx (sh g) × (Fac.depth r).L) ⊕ (accirc g rd).C.L) = _
  rw [Fintype.card_sum, Fintype.card_prod, card_accirc_L]

/-- **The program of an adaptive word of `k` letters on `m` qubits has at most
`56 · 15 ^ r k + 7 m + 3` locations** (Section 14.7.5 at the logical level). -/
theorem length_auProg_le (r : ℕ) :
    (progKs (awCirc g rd r) (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 ≤
      locU r k (Fintype.card ι) := by
  have hb := length_bodyKs_le (awCirc g rd r)
  have hQ := card_awCirc_Q g rd r
  have hL := card_awCirc_L g rd r
  have ht := card_TIdx_le (sh g)
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hx : 1 ≤ 15 ^ r := Nat.one_le_pow _ _ (by norm_num)
  rw [progKs, List.length_append, length_resetKs, card_UQ, locU]
  rw [hL] at hb
  rw [hQ, hL]
  nlinarith [Nat.mul_le_mul hx ht]

/-- **The locations and the spans of the program of an adaptive word in time steps**: at most
`10⁴ 15 ^ r W`, `W = awsize g σ`. -/
theorem locA_add_span_le [Nonempty ι] (σ : Fin k → ℕ) (r : ℕ) :
    locU r k (Fintype.card ι) +
      (∑ q : (awCirc g rd r).C.Q, (2 * opSpan (awLabTime g rd σ r) (awCirc g rd r).C.prog q + 2) +
        2 * Fintype.card (awCirc g rd r).C.L + 2) ≤ linN r (awsize g σ) := by
  have hS := sum_opSpan_awLabTime_le g rd σ r
  have hQ := card_awCirc_Q g rd r
  have hL := card_awCirc_L g rd r
  have ht := card_TIdx_le (sh g)
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hr : r < 15 ^ r := Nat.lt_pow_self (by norm_num)
  have hm : 0 < Fintype.card ι := Fintype.card_pos
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    hQ, hL]
  unfold locU linN awsize
  have hX : 0 < 15 ^ r := by positivity
  have e1 : 2 * (Fintype.card (TIdx (sh g)) * Fintype.card (Fac.depth r).Q) ≤
      7 * (k * 15 ^ r) := by nlinarith
  have e2 : 2 * (Fintype.card (TIdx (sh g)) * Fintype.card (Fac.depth r).L) ≤
      35 * (k * 15 ^ r) := by nlinarith
  have e3 : k * r ≤ k * 15 ^ r := Nat.mul_le_mul_left _ hr.le
  have e4 : k ≤ k * 15 ^ r := Nat.le_mul_of_pos_right _ hX
  have e5 : Fintype.card ι ≤ Fintype.card ι * 15 ^ r := Nat.le_mul_of_pos_right _ hX
  have e6 : ∑ j, wspan (sh g) σ j ≤ (∑ j, wspan (sh g) σ j) * 15 ^ r :=
    Nat.le_mul_of_pos_right _ hX
  have e7 : 1 ≤ Fintype.card ι * 15 ^ r := Nat.one_le_iff_ne_zero.mpr (by positivity)
  generalize ∑ q, opSpan (awLabTime g rd σ r) (awCirc g rd r).C.prog q = O at hS ⊢
  generalize ∑ j, wspan (sh g) σ j = W at hS e6 ⊢
  generalize Fintype.card (TIdx (sh g)) * Fintype.card (Fac.depth r).Q = a at e1 ⊢
  generalize Fintype.card (TIdx (sh g)) * Fintype.card (Fac.depth r).L = b at e2 ⊢
  generalize 15 ^ r = X at *
  linarith

/-- **The scheduled program of an adaptive word in time steps** has at most `10⁴ 15 ^ r W`
locations, wait locations included. -/
theorem wn_awordTime_le [Nonempty ι] {σ : Fin k → ℕ} (hσ : AWSched g σ) (r : ℕ) :
    (auProg g rd r).wn (awordTime g rd σ r) + 2 ≤ linN r (awsize g σ) := by
  rw [QSpec.wn_add_two]
  exact (wtot_prog_le _ _ (opSched_awLabTime g rd hσ r)).trans
    ((Nat.add_le_add_right (length_auProg_le g rd r) _).trans (locA_add_span_le g rd σ r))

/-- **At most `10⁴ 15 ^ r W` locations are attributed to one location** of the program of an
adaptive word in time steps. -/
theorem wlen_awordTime_le [Nonempty ι] (σ : Fin k → ℕ) (r : ℕ)
    (j : Fin ((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2)) :
    (auProg g rd r).wlen (awordTime g rd σ r) j ≤ linN r (awsize g σ) :=
  (wlen_prog_le _ _ _ j).trans ((Nat.add_le_add_right (by unfold locU; omega) _).trans
    (locA_add_span_le g rd σ r))

/-- **The size at `r` rounds and the level `l`**: at most `(1836 · 459) ^ l 10⁴ 15 ^ r W`. -/
theorem ftSizeA_le [Nonempty ι] {σ : Fin k → ℕ} (hσ : AWSched g σ) (r l : ℕ) :
    (ftSizeA g rd σ r l : ℝ) ≤ (1836 * 459) ^ l * (linN r (awsize g σ) : ℝ) := by
  have h1 := wtower_card_le (isSched_alinSched g rd hσ r) (isFull_alinSched g rd hσ r) l
  have h3 : ftSizeA g rd σ r l ≤ (1836 * 459) ^ l * linN r (awsize g σ) :=
    h1.trans (Nat.mul_le_mul_left _ (wn_awordTime_le g rd hσ r))
  exact_mod_cast h3

variable [Fintype Out] [DecidableEq Out]

/-- **The fault-tolerant circuit of an adaptive word under noise**: block-local CP faults seeing
the selected gate at every location, wait locations included, started in an arbitrary joint
state. -/
noncomputable def ftNoisyA (σ : Fin k → ℕ) (r l : ℕ) :
    NoisyCircuit.{0, 0, 1} (Fin ((ftA g rd σ r l).n + 2)) Out :=
  (ftA g rd σ r l).spec.noisyJoint (resetFirst_ftA g rd σ r l)

variable [Fintype R]

/-- **The error at `r` rounds and the level `l`**: below the threshold rate, adversarial noise of
rate at most `p` on the fault-tolerant circuit of an adaptive word in time steps, wait locations
included, gives an outcome distribution within `errL` of the outcome law of the word. -/
theorem statDist_ftNoisyA_le [Nonempty ι] (hg : SlotsInj g) {σ : Fin k → ℕ}
    (hσ : AWSched g σ) (r l : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp : p < wThreshold) {I : Type}
    [Fintype I] (ν : AdvNoise (ftNoisyA g rd σ r l) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (awLaw g rd) ≤ errL p r l k (linN r (awsize g σ)) := by
  obtain ⟨ν', ho, hr⟩ := QSpec.exists_advNoise_joint (resetFirst_ftA g rd σ r l) ν
  obtain ⟨ν₀, ho₀, hr₀⟩ := exists_advNoise_wtower (alinSched g rd σ r)
    (isSched_alinSched g rd hσ r) (isFull_alinSched g rd hσ r) hp0 (wC_mul_le_half hp) l ν'
    fun L => by rw [hr]; exact hν L
  set N := linN r (awsize g σ) with hN
  set q : ℝ := (wInj : ℝ) * p with hq
  set δ : ℝ := 1 / (wC : ℝ) * ((wC : ℝ) * p) ^ 2 ^ l with hδ
  have hq0 : 0 ≤ q := by positivity
  have hδ0 : 0 ≤ δ := by positivity
  have hrr : (0 : Bool → ℝ) ≤ fun b => if b then q else δ := fun b => by
    cases b <;> simp [hq0, hδ0]
  obtain ⟨ν₁, ho₁, hr₁⟩ := QSpec.profileReduces_wfill (auProg g rd r) (awordTime g rd σ r)
    (wlen_awordTime_le g rd σ r) I hrr ν₀ hr₀
  have h := statDist_prog_comp_le (accirc g rd) (amag g rd) (Fac.depth r)
    (plain_awCirc g rd r) hq0 (by positivity : (0 : ℝ) ≤ N * δ) ν₁ fun L => by
      refine (hr₁ L).trans (le_of_eq ?_)
      change (fun b => if b then q else (N : ℝ) * δ) ((auProg g rd r).injKind L) =
        if (auProg g rd r).injKind L = true then q else N * δ
      cases (auProg g rd r).injKind L <;> simp
  have hw : awLaw g rd = (accirc g rd).adaptLaw (embed (amag g rd).ι sigmaT) :=
    (adaptLaw_accirc g hg rd).symm
  rw [Fac.dep_depth, ← hw] at h
  refine le_of_eq_of_le (congrArg (fun d => statDist d (awLaw g rd))
    (ho₁.trans (ho₀.trans ho)).symm) ?_
  have hk : (Fintype.card (TIdx (sh g)) : ℝ) ≤ k := by
    exact_mod_cast card_TIdx_le (sh g)
  have hc : (0 : ℝ) ≤ 105 ^ (2 ^ r - 1) * q ^ 2 ^ r := by positivity
  have hN₀ : (((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 : ℕ) : ℝ) ≤ N := by
    exact_mod_cast (length_auProg_le g rd r).trans ((Nat.le_add_right _ _).trans
      (locA_add_span_le g rd σ r))
  have hN' : (((progKs (awCirc g rd r)
      (leafSet (accirc g rd) (amag g rd) (Fac.depth r))).length + 2 : ℕ) : ℝ) * (N * δ) ≤
      (N : ℝ) ^ 2 * δ := by
    rw [sq, mul_assoc]
    exact mul_le_mul_of_nonneg_right hN₀ (by positivity)
  unfold errL
  refine le_trans h (add_le_add hN'
    (add_le_add (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hk hc)) ?_))
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hc) zero_le_two

omit [DecidableEq R] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The steps of an adaptive word are unitary**: the matrix of a gate, and `S` or the identity
for a controlled phase gate. -/
theorem bUnitary_wordB : BUnitary (wordB g) := by
  intro U hU ρ
  obtain ⟨i, -, hi⟩ := List.mem_map.mp hU
  cases hg : g i with
  | gate a =>
    simp only [hg, ALetter.toB, BStep.unit.injEq] at hi
    subst hi
    exact RGate.mat_mem_unitaryGroup a
  | meas q s => simp [hg, ALetter.toB] at hi
  | sc q f =>
    simp only [hg, ALetter.toB, BStep.unit.injEq] at hi
    subst hi
    dsimp only
    split_ifs
    · exact Clifford.rot_mem_unitaryGroup _ q
    · exact one_mem _

omit [DecidableEq R] [Fintype R] [Fintype Out] [DecidableEq Out] in
/-- **The record slots written by an adaptive word are distinct** when every slot is written at
most once. -/
theorem nodup_slot_wordB (hg : SlotsInj g) : ((wordB g).filterMap BStep.slot).Nodup := by
  have e : ∀ i, (g i).toB.slot = (g i).slot := fun i => by cases g i <;> rfl
  rw [wordB, List.filterMap_map]
  refine (List.nodup_finRange k).filterMap fun i j s hi hj => hg i j s ?_ ?_
  · simpa [e] using hi
  · simpa [e] using hj

/-- **The outcome law of an adaptive word is a probability distribution** when every record slot
is written at most once. -/
theorem isProbDist_awLaw (hg : SlotsInj g) : IsProbDist (awLaw g rd) :=
  isProbDist_brLaw rd (bUnitary_wordB g) (nodup_slot_wordB g hg)

/-- **The threshold theorem for adaptive words in time steps** (Theorem 10.4 in the model of
Definition 10.1). There is a constant `K` such that, for every rate `p` below
`p_T = 1 / (2 C(1363, 2) · 1836 ^ 2)`, every adaptive word `g` (gates `H`, `T`, `T†`, `CNOT`,
measurements into record slots written once, phase gates `S` controlled by arbitrary functions
of the records) on a nonempty register with time steps `σ`, every classical readout `rd` and
every `ε > 0`, there are `r` and `l` such that the fault-tolerant circuit `ftA g rd σ r l` is a
circuit in time steps without idle qubits, gives under every adversarial noise of rate at most
`p` at every location, wait locations included, an outcome distribution within `ε` of the outcome
law of the word, and has at most `K W log (2 + W / ε) ^ 24` locations, `W = awsize g σ`. The
records cost nothing.

**Scope restriction:** the concatenated Steane code with `t = 1` and distilled magic states,
indexed by two numbers `r` and `l` (the book indexes its family by one); block-local CP faults
seeing the gate selected by the noiseless classical controller (Definition 10.1, item 5); no
wait location on a qubit before its first location or after its last one. -/
theorem threshold_aword_lin :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {p : ℝ}, 0 ≤ p → p < wThreshold →
      ∀ {ι R Out : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Fintype R] [DecidableEq R]
        [Fintype Out] [DecidableEq Out] {k : ℕ} (g : Fin k → ALetter ι R)
        (rd : (ι → F2) → (R → F2) → Out) (σ : Fin k → ℕ), SlotsInj g → AWSched g σ →
        ∀ {ε : ℝ}, 0 < ε → ∃ r l : ℕ,
          (ftA g rd σ r l).spec.IsSched (ftA g rd σ r l).time ∧
          (ftA g rd σ r l).spec.IsFull (ftA g rd σ r l).time ∧
          (∀ {I : Type} [Fintype I] (ν : AdvNoise (ftNoisyA g rd σ r l) I),
            (∀ L, ν.rate L ≤ p) → statDist ν.out (awLaw g rd) ≤ ε) ∧
          (ftSizeA g rd σ r l : ℝ) ≤ polyBound K 24 (awsize g σ) ε := by
  obtain ⟨K, hK0, hK⟩ := exists_rl_linBound
  refine ⟨K, hK0, ?_⟩
  intro p hp0 hp ι R Out _ _ _ _ _ _ _ k g rd σ hg hσ ε hε
  have hm := Fintype.card_pos (α := ι)
  obtain ⟨r, l, hb, hs⟩ := hK hp0 hp k (awsize g σ) (by unfold awsize; omega)
    (by unfold awsize; omega) hε
  refine ⟨r, l, isSched_ftA g rd hσ r l, isFull_ftA g rd hσ r l, fun ν hν => ?_,
    (ftSizeA_le g rd hσ r l).trans hs⟩
  rcases lt_or_ge ε 1 with h | h
  · exact (statDist_ftNoisyA_le g rd hg hσ r l hp0 hp ν hν).trans (hb h)
  · exact (statDist_le_one ν.isProbDist_out (isProbDist_awLaw g rd hg)).trans h

end CRec
