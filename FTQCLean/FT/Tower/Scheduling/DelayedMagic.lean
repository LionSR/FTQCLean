/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.DelayedFeedForward
import FTQCLean.FT.Tower.Magic.Tower

/-!
# Slow measurements in the Clifford + `T` tower

Gottesman's Section 15.3.2 (pp. 289–291) explains why slow measurements do not spoil fault
tolerance even with magic-state injection: "we only need to know the error syndromes of EC steps
up to the time of the measurement for magic state injection. ... So if we do the measurement part
of the magic state injection as soon as we have a good magic state to use, we can then afford to
wait for the measurement outcome before performing the conditional operation" (p. 291).
`FTQCLean.FT.Tower.Scheduling.DelayedFeedForward` proves this for Clifford circuits with
feed-forward (`ATower`). This file proves it for the tower `MTower` of Clifford + `T` circuits,
whose `T` gates are injections of encoded magic states `|A⟩ = T |+⟩` with a classically controlled
`S` correction.

## Main statements

* `MTower.FLatent A D`: the circuit `A` with feed-forward has **measurement latency `D`**: a gate
  chosen at the time `rk s` reads only the outcomes of the measurements of times
  `rk j ≤ rk s - D`. `MTower.FStamped A`: the rank is a time stamp (it increases by at most one
  from a location to the next).
* `MTower.ILevel.latent_dec`: the controller of every level of the tower has the same latency
  in logical time: the decoded outcome of a logical measurement needs only the physical outcomes
  of the blocks up to that measurement, its EC syndromes included (`MTower.ILevel.dec_congr`).
* `MTower.posLatent_ilevel` (**physical latency at every level**): if `A` is time stamped with
  latency `D ≥ 1`, the controller of the level `k` reads, at a physical location `s`, only the
  outcomes of the locations at least `D` positions before `s`.
* `MTower.delayed_magic_statDist_le` (**Theorem 14.7 for Clifford + `T` circuits with slow
  measurements**): for `p ≤ p_th = 1 / 327645` the physical outcome distribution of the level `l`,
  on the input encoded `l` times, is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive Born
  law, and its controller has physical latency `D`.
* `MTower.tInjD`: the `T` gate by injection with the `S` correction applied **two time steps
  after** the measurement of the magic qubit. Its latency is `2` (`MTower.tInjD_latent`), its
  ideal outcome is that of `T† |+⟩` measured in the `X` basis, `0` with probability
  `(2 + √2) / 4` (`MTower.tInjD_adaptLaw`), and every level of its tower reproduces it with
  physical latency `2` (`MTower.tInjD_statDist_le`).

## Restrictions

* As in `FTQCLean.FT.Tower.Magic.Tower`, the magic states are a noiseless input encoded `l` times;
  their fault-tolerant preparation (distillation inside the tower) is not part of this file.
* Latency is modelled by what the controller reads: a measurement acts at once on the qubits and
  its outcome is available `D` locations later; circuits are sequential, so latency counts
  locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.2, pp. 289–291; Section 13.2 (`T` by injection); Theorem 14.7.
-/

open Matrix Finset

namespace MTower

open CSSTower HTower STower ATower

variable {Out : Type}

/-! ### Latency of a circuit with feed-forward on an input -/

/-- **A circuit with feed-forward and measurement latency `D`**: the gates chosen at the time
`rk s` read only the outcomes of the locations of times `rk j` with `rk j + D ≤ rk s`. -/
def FLatent (A : FCircuit Out) (D : ℕ) : Prop :=
  ∀ ρ ρ' s, (∀ j, A.rk j + D ≤ A.rk s → ρ j = ρ' j) → A.had ρ s = A.had ρ' s ∧ A.ph ρ s = A.ph ρ' s

/-- **The rank is a time stamp**: along the program it increases by at most one from a location
to the next. -/
def FStamped (A : FCircuit Out) : Prop :=
  List.IsChain (fun x y => TStep A.rk x.1 y.1) A.C.prog

variable {A : FCircuit Out}

variable (A) in
/-- The flags of a level chosen on the logical record have latency `D` in logical time. -/
def ILevelLatent (lv : ILevel A) (D : ℕ) : Prop :=
  ∀ κ κ' s, (∀ i, A.rk i + D ≤ A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s

theorem iLevelLatent_ilevel0 {D : ℕ} (h : FLatent A D)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) : ILevelLatent A (ilevel0 A ρ) D :=
  fun κ κ' s hκ => h κ κ' s hκ

theorem ILevelLatent.next {lv : ILevel A} {D : ℕ} (h : ILevelLatent A lv D) :
    ILevelLatent A lv.next D := fun κ κ' s hκ => by
  have h' := h κ κ' (owner lv.B.prog s) hκ
  exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩

theorem iLevelLatent_ilevel {D : ℕ} (h : FLatent A D)
    (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) : ∀ k, ILevelLatent A (ilevel A ρ k) D
  | 0 => iLevelLatent_ilevel0 h ρ
  | k + 1 => (iLevelLatent_ilevel h ρ k).next

/-- **The controller of a level has latency `D` in logical time**: the gates it applies at the
location `s` depend only on the physical outcomes of the locations owned by logical locations of
times at most `rk (own s) - D`. The decoded outcome of a logical measurement needs only the
physical outcomes up to its block, EC syndromes included (`MTower.ILevel.dec_congr`): the
syndromes of the EC gadgets after the measurement are not waited for. -/
theorem ILevel.latent_dec {lv : ILevel A} (hg : IGood A lv) {D : ℕ} (h : ILevelLatent A lv D)
    (ρ ρ' : lv.B.L → Bool) (s : lv.B.L)
    (hρ : ∀ t, A.rk (lv.own t) + D ≤ A.rk (lv.own s) → ρ t = ρ' t) :
    lv.hadK (lv.dec ρ) s = lv.hadK (lv.dec ρ') s ∧ lv.phK (lv.dec ρ) s = lv.phK (lv.dec ρ') s :=
  h _ _ s fun i hi => ILevel.dec_congr hg i fun t ht => hρ t (by omega)

variable (A) in
/-- The program of a level, time stamped by the times of the owners. -/
def ILevelStamped (lv : ILevel A) : Prop :=
  List.IsChain (fun x y => TStep (fun l => A.rk (lv.own l)) x.1 y.1) lv.B.prog

theorem ILevelStamped.next {lv : ILevel A} (h : ILevelStamped A lv) :
    ILevelStamped A lv.next :=
  isChain_ftProg (fun l => A.rk (lv.own l)) lv.B.prog h

theorem iLevelStamped_ilevel (h : FStamped A) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ) :
    ∀ k, ILevelStamped A (ilevel A ρ k)
  | 0 => h
  | k + 1 => (iLevelStamped_ilevel h ρ k).next

/-- **The program of every level is time stamped** by the times of the owners of its
locations. -/
theorem isTimeStamped_ilevel (h : FStamped A) (ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ)
    (k : ℕ) : List.IsChain (TStep fun l => A.rk ((ilevel A ρ k).own l))
      ((ilevel A ρ k).B.prog.map Prod.fst) :=
  (List.isChain_map Prod.fst).mpr (iLevelStamped_ilevel h ρ k)

/-- **Physical latency at every level of the magic tower**: if `A` is time stamped and has
latency `D ≥ 1`, the controller of the level `k` (decoding the logical record in time order and
applying the gates chosen on it) reads, at the location `s`, only the outcomes of the locations at
least `D` positions before `s`: every physical measurement may take `D` locations to deliver its
outcome, at every level, the magic-state injections included. -/
theorem posLatent_ilevel {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ)
    (hT : FStamped A) {D : ℕ} (hD : 1 ≤ D) (hL : FLatent A D) (k : ℕ) :
    PosLatent (ilevel A ρ k).B (fun r => (ilevel A ρ k).hadK ((ilevel A ρ k).dec r))
      (fun r => (ilevel A ρ k).phK ((ilevel A ρ k).dec r)) D := by
  intro r r' s hr
  refine ILevel.latent_dec (igood_level hρ k) (iLevelLatent_ilevel hL ρ k) r r' s fun t ht => ?_
  exact hr t (idxOf_add_le (isTimeStamped_ilevel hT ρ k) ((ilevel A ρ k).B.complete t)
    ((ilevel A ρ k).B.complete s) hD ht)

/-- **Theorem 14.7 for Clifford + `T` circuits with slow measurements** (Gottesman,
Section 15.3.2, p. 291). Let `A` be a Clifford circuit with causal feed-forward (its `T` gates
injections of magic states with classically controlled `S` corrections), time stamped with
measurement latency `D ≥ 1`, `ρ` its input (magic states on the magic qubits), and
`0 ≤ p ≤ p_th = 1 / 327645`. Then the controller of the level `l` of the tower has physical
latency `D`, and under every adversarial local stochastic Pauli noise of rate `p` the physical
outcome distribution of the level `l`, run on the input encoded `l` times, is within
`|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive Born law of `A` on `ρ`. -/
theorem delayed_magic_statDist_le [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]
    {ρ : Matrix (A.C.Q → F2) (A.C.Q → F2) ℂ} (hρ : IsDensity ρ) (hT : FStamped A) {D : ℕ}
    (hD : 1 ≤ D) (hL : FLatent A D) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold) (l : ℕ)
    (ν : AdvNoise (snoisy (ilevel A ρ l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (ilevel A ρ l).B (fun r => (ilevel A ρ l).hadK ((ilevel A ρ l).dec r))
        (fun r => (ilevel A ρ l).phK ((ilevel A ρ l).dec r)) D ∧
      statDist (fun x => ∑ i, ν.w i * (ilevel A ρ l).physLaw (ν.real i).val x) (A.adaptLaw ρ) ≤
        Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  ⟨posLatent_ilevel hρ hT hD hL l, magic_statDist_le hρ hp0 hp l ν hν⟩

/-! ### The `T` gate by injection with a delayed correction -/

section Example

/-- The `T` injection with a delayed correction, the correction `S` applied when `b`: prepare
`|+⟩` on the qubit `0` (location `0`), `CNOT` from `0` to the magic qubit `1` (location `1`),
measure `1` in the `Z` basis (location `2`), wait (location `3`), apply `S` to `0` if `b`
(location `4`), apply `S†` to `0` (location `5`) and measure `0` in the `X` basis
(location `6`). -/
abbrev tCD (b : Bool) : STower.Circuit Bool where
  Q := Fin 2
  L := Fin 7
  prog := [(0, .prep 0), (1, .cnot 0 1 (by decide)), (2, .meas 1), (3, .wait 0), (4, .wait 0),
    (5, .wait 0), (6, .meas 0)]
  nodup := by decide
  complete := by decide
  basis l := l == 0 || l == 6
  readout r := r 6
  had _ := false
  ph l := (l == 4 && b) || l == 5
  dg l := l == 5

/-- **The `T` gate by injection with a delayed correction**: the correction `S` at the location
`4` is applied when the outcome of the measurement of the magic qubit (location `2`) is `1`, two
time steps after that measurement. -/
abbrev tInjD : FCircuit Bool where
  C := tCD false
  had _ _ := false
  ph ρ l := (l == 4 && ρ 2) || l == 5
  rk l := l.val
  causal :=
    { sorted := by decide
      flags := fun ρ ρ' s h => by
        refine ⟨rfl, ?_⟩
        by_cases hs : 2 < s.val
        · simp only [h 2 hs]
        · have key : ∀ s : Fin 7, ¬ 2 < s.val → (s == 4) = false := by decide
          simp only [key s hs, Bool.false_and, Bool.false_or] }

/-- **The correction of the delayed injection waits two time steps.** -/
theorem tInjD_latent : FLatent tInjD 2 := by
  intro ρ ρ' s h
  refine ⟨rfl, ?_⟩
  by_cases hs : 4 ≤ s.val
  · simp only [h 2 (by simpa using hs)]
  · have key : ∀ s : Fin 7, ¬ 4 ≤ s.val → (s == 4) = false := by decide
    simp only [key s hs, Bool.false_and, Bool.false_or]

theorem tInjD_stamped : FStamped tInjD := by
  unfold FStamped TStep
  decide

theorem tCD_heis (b : Bool) (a : Fin 7 → Bool) : (tCD b).heis 0 a = tHeis b (a 2) (a 6) := by
  simp only [STower.Circuit.heis, sback, List.foldr, Pi.zero_apply]
  generalize a 6 = c6
  generalize a 5 = c5
  generalize a 4 = c4
  generalize a 3 = c3
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert b c0 c1 c2 c3 c4 c5 c6
  decide +kernel

/-- The character on the two measurements. -/
def chD (a2 a6 : Bool) : Fin 7 → Bool := fun l => (l == 2 && a2) || (l == 6 && a6)

theorem chiR_chD (a2 a6 : Bool) (r : Fin 7 → Bool) :
    chiR (chD a2 a6) r = (if (a2 && r 2) = true then -1 else 1) *
      (if (a6 && r 6) = true then -1 else 1) := by
  simp [chiR, Fin.prod_univ_succ, chD]

/-- The probability of the outcomes `b` at `2` and `x` at `6`, in the Fourier transform. -/
theorem sum_indD (μ : (Fin 7 → Bool) → ℝ) (b x : Bool) :
    ∑ r, (if r 2 = b ∧ r 6 = x then μ r else 0) =
      (fhat μ (chD false false) + F2.boolSign ℝ b * fhat μ (chD true false) +
        F2.boolSign ℝ x * fhat μ (chD false true) + F2.boolSign ℝ b * F2.boolSign ℝ x * fhat μ (chD
          true true)) / 4 := by
  have e : ∀ r, (if r 2 = b ∧ r 6 = x then μ r else 0) =
      (μ r * chiR (chD false false) r + F2.boolSign ℝ b * (μ r * chiR (chD true false) r) +
        F2.boolSign ℝ x * (μ r * chiR (chD false true) r) +
          F2.boolSign ℝ b * F2.boolSign ℝ x * (μ r * chiR (chD true true) r)) / 4 := by
    intro r
    rw [chiR_chD, chiR_chD, chiR_chD, chiR_chD]
    generalize r 2 = u
    generalize r 6 = v
    cases u <;> cases v <;> cases b <;> cases x <;> norm_num [F2.boolSign] <;> ring
  rw [Finset.sum_congr rfl fun r _ => e r]
  simp only [fhat, ← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]

theorem fhat_tCD (b a2 a6 : Bool) :
    fhat (recDistI (tCD b) rhoA 0) (chD a2 a6) =
      if b then (if a2 then 0 else if a6 then (Real.sqrt 2)⁻¹ else 1)
      else if a2 = a6 then (if a6 then (Real.sqrt 2)⁻¹ else 1) else 0 := by
  rw [fourier_recDistI, tCD_heis, re_trace_rhoA]
  cases a2 <;> cases a6 <;> rfl

/-- **The ideal outcome distribution of the delayed `T` injection** is that of the undelayed one:
`0` with probability `(2 + √2) / 4 = cos² (π / 8)`, the statistics of `T† |+⟩` in the `X`
basis. -/
theorem tInjD_adaptLaw : tInjD.adaptLaw rhoA = fun x =>
    if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 := by
  funext x
  unfold FCircuit.adaptLaw
  have e : ∀ r : Fin 7 → Bool, (if (tCD false).readout r = x then
      recDistI (reflag (tCD false) (tInjD.had r) (tInjD.ph r) (tCD false).readout) rhoA 0 r
        else 0) =
      ∑ b, if r 2 = b ∧ r 6 = x then recDistI (tCD b) rhoA 0 r else 0 := by
    intro r
    change (if r 6 = x then recDistI (tCD (r 2)) rhoA 0 r else 0) = _
    rw [Fintype.sum_bool]
    generalize r 2 = u
    cases u <;> simp
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Fintype.sum_bool, sum_indD, sum_indD]
  rw [fhat_tCD, fhat_tCD, fhat_tCD, fhat_tCD, fhat_tCD, fhat_tCD, fhat_tCD, fhat_tCD]
  have hs : (Real.sqrt 2)⁻¹ = Real.sqrt 2 / 2 := by
    field_simp
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  cases x <;> norm_num [F2.boolSign, hs] <;> ring

/-- **The threshold theorem for the `T` injection with a delayed correction**: for
`0 ≤ p ≤ p_th` and every Pauli noise of rate at most `p` on the level `l` of the tower, run on the
magic state encoded `l` times, the controller of the level `l` waits at least two locations for
every outcome it uses, and the physical outcome distribution is within
`7 p_th (p / p_th) ^ (2 ^ l)` of the distribution `((2 + √2) / 4, (2 - √2) / 4)` of `T† |+⟩`
measured in the `X` basis. -/
theorem tInjD_statDist_le {I : Type} [Fintype I] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (ilevel tInjD rhoA l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (ilevel tInjD rhoA l).B
        (fun r => (ilevel tInjD rhoA l).hadK ((ilevel tInjD rhoA l).dec r))
        (fun r => (ilevel tInjD rhoA l).phK ((ilevel tInjD rhoA l).dec r)) 2 ∧
      statDist (fun x => ∑ i, ν.w i * (ilevel tInjD rhoA l).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
          7 * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨h1, h⟩ := delayed_magic_statDist_le isDensity_rhoA tInjD_stamped (by norm_num)
    tInjD_latent hp0 hp l ν hν
  rw [tInjD_adaptLaw] at h
  exact ⟨h1, by simpa using h⟩

end Example

end MTower
