/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveThreshold

/-!
# Slow measurements in the Clifford tower with feed-forward

Gottesman's Section 15.3.2 (pp. 289–291) treats measurements that take a long time: "we'd like
to go ahead and start each measurement, but to put off doing anything about the results until
much later, once there's been enough time to complete the measurement." For Clifford circuits
simulated with the Steane code no gate depends on a measurement outcome (the corrections go to
the Pauli frame), so the measurements may be arbitrarily slow; in the library this is the tower
`STower.towerS`, whose gates are fixed in advance at every level (and, for CSS circuits,
`DelayedMeas.tower_run_v_congr`). Magic-state injection, however, needs a classically controlled
Clifford correction, and "we do need to know their outcomes to finish the conditional operation
in magic state injection ... but critically, we only need to know the error syndromes of EC
steps up to the time of the measurement for magic state injection. ... So if we do the
measurement part of the magic state injection as soon as we have a good magic state to use, we
can then afford to wait for the measurement outcome before performing the conditional operation"
(p. 291). This file proves that the threshold theorem for Clifford circuits with classical
feed-forward (`ATower`) survives a measurement latency, at every level of the tower.

## The model

* **Time stamps.** A circuit with feed-forward (`ATower.ACircuit`) carries a rank `rk` along
  which its program is sorted. It is a time stamp (`ATower.TimeStamped`) if it increases by at
  most one from a location to the next: locations of equal rank act in the same time step.
* **Latency** (`ATower.ALatent A D`): a gate chosen at time `rk s` reads only the outcomes of
  measurements made at times `rk j ≤ rk s - D`; that is, a measurement takes `D` time steps
  to deliver its outcome. Causality (`ATower.Causal`) is latency `1`.
* **Physical latency** (`ATower.PosLatent B had ph D`): in the physical circuit `B` (a sequence
  of locations, one per time step), the gate at the location `s` reads only the outcomes of the
  locations at least `D` positions before `s` in the program.

## Main statements

* `ATower.Level.latent_dec` (**the controller of every level has the same latency in logical
  time**): if `A` has latency `D`, the gates applied by the controller of the level `k` of the
  tower at the location `s` depend only on the physical outcomes of the locations of the blocks
  of logical times at most `rk (own s) - D`. This combines the latency of `A` with the causality
  of the decoder (`ATower.Level.dec_congr`: the decoded outcome of a logical measurement needs
  only the error syndromes of the EC gadgets up to that measurement, the remark of p. 291).
* `ATower.isTimeStamped_level` and `ATower.idxOf_add_le`: the physical program of every level is
  time stamped by the time of the owners of its locations (every block has at least one
  location), so a physical location `D ≥ 1` logical time steps later is at least `D` positions
  later.
* `ATower.posLatent_level` (**physical latency at every level**): if `A` is time stamped and has
  latency `D ≥ 1`, the controller of every level has physical latency `D`: every physical
  measurement may take `D` locations to deliver its outcome.
* `ATower.delayed_statDist_le` (**Theorem 14.7 with slow measurements**): for such `A` and
  `p ≤ p_th = 1 / 327645`, under every adversarial local stochastic Pauli noise of rate `p` the
  physical outcome distribution of the level `l` is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the
  adaptive Born law, and the controller of the level `l` has physical latency `D`.
* `ATower.injS`: **injection of `S` with a delayed correction** — prepare `|+i⟩ = S H |0⟩`,
  teleport it into `H |0⟩` with a `CNOT` and a `Z` measurement, wait one time step, and only then
  apply the classically controlled correction `Z = S²`; a final `S` and an `X` measurement read
  `S² |+⟩ = |−⟩`. Its ideal outcome is `1` (`ATower.injS_bornLaw`), without the correction it is
  uniform (`ATower.injC_false_bornLaw`), its latency is `2` (`ATower.injS_latent`), and every
  level of its tower reproduces the outcome `1` with physical latency `2`
  (`ATower.injS_statDist_le`).

## Restrictions

* Clifford gates only: the injection gadget is shown for the Clifford magic state `|+i⟩`; a `T`
  magic state is not a stabilizer state and is outside the Born-rule tower (as in
  `FTQCLean.FT.Tower.AdaptiveThreshold`). The level-by-level encoding of noisy magic states and
  its accumulated error are `FTQCLean.FT.Tower.DelayedMeasurement`; magic state distillation is
  not formalized here.
* Latency is modelled by what the controller may read: a measurement location acts at once on
  the qubits, and its outcome becomes available `D` locations later. The circuits are sequential
  (one location per position), so latency counts locations.
* Pauli faults (local stochastic Pauli noise), as in `ATower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.2, pp. 289–291; Sections 12.5.2 (Pauli frame) and 13.2
(classically controlled corrections); Theorems 10.4 and 14.7.
-/

open Finset

namespace ATower

open CSSTower HTower STower

/-! ### Time stamps -/

section Stamp

/-- One time step: the time `g` does not decrease and increases by at most one. -/
def TStep {α : Type} (g : α → ℕ) (x y : α) : Prop :=
  g x ≤ g y ∧ g y ≤ g x + 1

theorem isChain_flatMap_tstep {α β : Type} (g : α → ℕ) (h : β → ℕ) (f : α → List β)
    (hne : ∀ a, f a ≠ []) (hf : ∀ a, ∀ b ∈ f a, h b = g a) :
    ∀ P : List α, List.IsChain (TStep g) P → List.IsChain (TStep h) (P.flatMap f)
  | [], _ => by simp
  | [a], _ => by
    rw [List.flatMap_singleton]
    refine List.Pairwise.isChain (List.pairwise_of_forall_mem_list fun x hx y hy => ?_)
    rw [TStep, hf a x hx, hf a y hy]
    exact ⟨le_rfl, Nat.le_succ _⟩
  | a :: b :: P, hP => by
    rw [List.flatMap_cons]
    have hP' := List.isChain_cons_cons.mp hP
    refine List.IsChain.append (List.Pairwise.isChain (List.pairwise_of_forall_mem_list
      fun x hx y hy => ?_)) (isChain_flatMap_tstep g h f hne hf (b :: P) hP'.2) ?_
    · rw [TStep, hf a x hx, hf a y hy]
      exact ⟨le_rfl, Nat.le_succ _⟩
    · intro x hx y hy
      have hx' : x ∈ f a := List.mem_of_getLast? hx
      rw [List.flatMap_cons, List.head?_append_of_ne_nil _ (hne b)] at hy
      have hy' : y ∈ f b := List.mem_of_mem_head? hy
      rw [TStep, hf a x hx', hf b y hy']
      exact hP'.1

theorem tstep_getElem {α : Type} {g : α → ℕ} {l : List α} (hl : List.IsChain (TStep g) l)
    (i : ℕ) : ∀ j (hj : j < l.length) (hij : i ≤ j),
      g l[i] ≤ g l[j] ∧ g l[j] ≤ g l[i] + (j - i) := by
  intro j
  induction j with
  | zero =>
    intro hj hij
    obtain rfl : i = 0 := by omega
    exact ⟨le_rfl, by omega⟩
  | succ j ih =>
    intro hj hij
    rcases Nat.eq_or_lt_of_le hij with h | h
    · subst h
      exact ⟨le_rfl, by omega⟩
    · obtain ⟨h1, h2⟩ := ih (by omega) (by omega)
      obtain ⟨s1, s2⟩ := hl.getElem j hj
      exact ⟨h1.trans s1, by omega⟩

/-- **Positions in a time-stamped list**: a location `D ≥ 1` time steps after `t` is at least `D`
positions after `t`. -/
theorem idxOf_add_le {α : Type} [DecidableEq α] {g : α → ℕ} {l : List α}
    (hl : List.IsChain (TStep g) l) {t s : α} (ht : t ∈ l) (hs : s ∈ l) {D : ℕ} (hD : 1 ≤ D)
    (hts : g t + D ≤ g s) : l.idxOf t + D ≤ l.idxOf s := by
  have it := List.idxOf_lt_length_of_mem ht
  have is := List.idxOf_lt_length_of_mem hs
  have et : l[l.idxOf t] = t := List.getElem_idxOf it
  have es : l[l.idxOf s] = s := List.getElem_idxOf is
  rcases le_or_gt (l.idxOf s) (l.idxOf t) with h | h
  · have := (tstep_getElem hl (l.idxOf s) (l.idxOf t) it h).1
    rw [et, es] at this
    omega
  · have := (tstep_getElem hl (l.idxOf t) (l.idxOf s) is h.le).2
    rw [et, es] at this
    omega

end Stamp

/-! ### Latency -/

section Latency

variable {Out : Type}

/-- **A circuit with feed-forward and measurement latency `D`**: the gates chosen at the time
`rk s` read only the outcomes of the locations of times `rk j` with `rk j + D ≤ rk s`. -/
def ALatent (A : ACircuit Out) (D : ℕ) : Prop :=
  ∀ ρ ρ' s, (∀ j, A.rk j + D ≤ A.rk s → ρ j = ρ' j) → A.had ρ s = A.had ρ' s ∧ A.ph ρ s = A.ph ρ' s

/-- **The rank of a circuit with feed-forward is a time stamp**: along its program it increases by
at most one from a location to the next. -/
def TimeStamped (A : ACircuit Out) : Prop :=
  List.IsChain (fun x y => TStep A.rk x.1 y.1) A.C.prog

/-- **Physical latency `D`** of a controller of the circuit `B`: the gates at the location `s`
read only the outcomes of the locations at least `D` positions before `s` in the program. -/
def PosLatent (B : STower.Circuit Out) (had ph : (B.L → Bool) → B.L → Bool) (D : ℕ) : Prop :=
  ∀ ρ ρ' s, (∀ t, (B.prog.map Prod.fst).idxOf t + D ≤ (B.prog.map Prod.fst).idxOf s →
    ρ t = ρ' t) → had ρ s = had ρ' s ∧ ph ρ s = ph ρ' s

variable {A : ACircuit Out}

variable (A) in
/-- The flags of a level chosen on the logical record have latency `D` in logical time. -/
def LevelLatent (lv : Level A) (D : ℕ) : Prop :=
  ∀ κ κ' s, (∀ i, A.rk i + D ≤ A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s

theorem levelLatent_level0 {D : ℕ} (h : ALatent A D) : LevelLatent A (level0 A) D :=
  fun κ κ' s hκ => h κ κ' s hκ

theorem LevelLatent.next {lv : Level A} {D : ℕ} (h : LevelLatent A lv D) :
    LevelLatent A lv.next D := fun κ κ' s hκ => by
  have h' := h κ κ' (owner lv.B.fixC.prog s) hκ
  exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩

theorem levelLatent_level {D : ℕ} (h : ALatent A D) : ∀ k, LevelLatent A (level A k) D
  | 0 => levelLatent_level0 h
  | k + 1 => (levelLatent_level h k).next

/-- **The controller of a level has latency `D` in logical time**: the gates it applies at the
location `s` depend only on the physical outcomes of the locations owned by logical locations of
times at most `rk (own s) - D`. The decoded outcome of a logical measurement `i` needs only the
physical outcomes up to the block of `i`, EC syndromes included (`ATower.Level.dec_congr`): the
error syndromes of the EC gadgets after the measurement are not waited for. -/
theorem Level.latent_dec {lv : Level A} (hg : Good A lv) {D : ℕ} (h : LevelLatent A lv D)
    (ρ ρ' : lv.B.L → Bool) (s : lv.B.L)
    (hρ : ∀ t, A.rk (lv.own t) + D ≤ A.rk (lv.own s) → ρ t = ρ' t) :
    lv.hadK (lv.dec ρ) s = lv.hadK (lv.dec ρ') s ∧ lv.phK (lv.dec ρ) s = lv.phK (lv.dec ρ') s :=
  h _ _ s fun i hi => Level.dec_congr hg i fun t ht => hρ t (by omega)

variable (A) in
/-- The program of a level, time stamped by the times of the owners. -/
def LevelStamped (lv : Level A) : Prop :=
  List.IsChain (fun x y => TStep (fun l => A.rk (lv.own l)) x.1 y.1) lv.B.prog

theorem blockProg_ne_nil {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (x : L × Op Q) : blockProg P x ≠ [] := by
  rw [blockProg, gProg, Ne, List.append_eq_nil_iff, not_and_or]
  left
  rw [List.map_eq_nil_iff]
  exact List.ne_nil_of_mem (mem_hLabels (Sum.inr (false, 0)))

theorem isChain_fixP {Q L : Type} [DecidableEq Q] (g : L → ℕ) (T : Finset Q)
    (P : List (L × Op Q)) (h : List.IsChain (fun x y => TStep g x.1 y.1) P) :
    List.IsChain (fun x y => TStep g x.1 y.1) (fixP T P) := by
  have h1 : List.IsChain (TStep g) (P.map Prod.fst) := (List.isChain_map Prod.fst).mpr h
  rw [← map_fst_fixP T P] at h1
  exact (List.isChain_map Prod.fst).mp h1

/-- **`FT(C)` is time stamped by the owners** if `C` is time stamped: every block is nonempty
and all its locations have the time of their owner. -/
theorem isChain_ftProg {Q L : Type} [DecidableEq Q] [DecidableEq L] (g : L → ℕ)
    (P : List (L × Op Q)) (h : List.IsChain (fun x y => TStep g x.1 y.1) P) :
    List.IsChain (fun x y => TStep (fun s => g (owner P s)) x.1 y.1) (ftProg P) :=
  isChain_flatMap_tstep (fun x : L × Op Q => g x.1)
    (fun y : Site P × Op (FQ P) => g (owner P y.1)) (blockProg P)
    (blockProg_ne_nil P) (fun x y hy => by rw [owner_of_mem_block (List.mem_map_of_mem hy)]) P h

theorem LevelStamped.next {lv : Level A} (h : LevelStamped A lv) : LevelStamped A lv.next :=
  isChain_ftProg (fun l => A.rk (lv.own l)) (fixP ∅ lv.B.prog)
    (isChain_fixP (fun l => A.rk (lv.own l)) ∅ lv.B.prog h)

theorem levelStamped_level (h : TimeStamped A) : ∀ k, LevelStamped A (level A k)
  | 0 => h
  | k + 1 => (levelStamped_level h k).next

/-- **The program of every level is time stamped** by the times of the owners of its locations. -/
theorem isTimeStamped_level (h : TimeStamped A) (k : ℕ) :
    List.IsChain (TStep fun l => A.rk ((level A k).own l)) ((level A k).B.prog.map Prod.fst) :=
  (List.isChain_map Prod.fst).mpr (levelStamped_level h k)

/-- **Physical latency at every level**: if `A` is time stamped and has latency `D ≥ 1`, the
controller of the level `k` of the tower (decoding the logical record in time order and applying
the gates chosen on it) reads, at the location `s`, only the outcomes of the locations at least
`D` positions before `s`. Every physical measurement may thus take `D` locations to deliver its
outcome, at every level. -/
theorem posLatent_level (hT : TimeStamped A) {D : ℕ} (hD : 1 ≤ D) (hL : ALatent A D) (k : ℕ) :
    PosLatent (level A k).B (fun ρ => (level A k).hadK ((level A k).dec ρ))
      (fun ρ => (level A k).phK ((level A k).dec ρ)) D := by
  intro ρ ρ' s hρ
  refine Level.latent_dec (good_level k) (levelLatent_level hL k) ρ ρ' s fun t ht => ?_
  exact hρ t (idxOf_add_le (isTimeStamped_level hT k) ((level A k).B.complete t)
    ((level A k).B.complete s) hD ht)

/-- **Theorem 14.7 for Clifford circuits with feed-forward and slow measurements**
(Gottesman, Section 15.3.2, p. 291). Let `A` be time stamped with measurement latency `D ≥ 1`,
and `0 ≤ p ≤ p_th = 1 / 327645`. Then the controller of the level `l` of the tower has physical
latency `D`, and under every adversarial local stochastic Pauli noise of rate `p` on the level
`l` its physical outcome distribution is within `|L| p_th (p / p_th) ^ (2 ^ l)` of the adaptive
Born law of `A`. No hypothesis on the levels. -/
theorem delayed_statDist_le [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]
    (hT : TimeStamped A) {D : ℕ} (hD : 1 ≤ D) (hL : ALatent A D) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (level A l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (level A l).B (fun ρ => (level A l).hadK ((level A l).dec ρ))
        (fun ρ => (level A l).phK ((level A l).dec ρ)) D ∧
      totalVariationDistance (fun x => ∑ i, ν.w i * (level A l).physLaw
          (ν.real i).val x) A.bornLaw ≤
        Fintype.card A.C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ l)) :=
  ⟨posLatent_level hT hD hL l, adaptive_statDist_le hp0 hp l ν hν⟩

end Latency

/-! ### Injection of `S` with a delayed correction -/

section Injection

/-- The injection circuit with the correction applied when `b`: prepare `|0⟩` on the qubit `0`,
apply `H` and `S` (the magic state `|+i⟩`), prepare `|0⟩` on the qubit `1` and apply `H` (the
input `|+⟩`), `CNOT` from `1` to `0`, measure `0` (location `6`), wait (location `7`), apply
`S²` to `1` if `b` (locations `8`, `9`), apply `S` to `1` (location `10`) and measure `1` in the
`X` basis (location `11`). -/
abbrev injC (b : Bool) : STower.Circuit Bool where
  Q := Fin 2
  L := Fin 12
  prog := [(0, .prep 0), (1, .wait 0), (2, .wait 0), (3, .prep 1), (4, .wait 1),
    (5, .cnot 1 0 (by decide)), (6, .meas 0), (7, .wait 1), (8, .wait 1), (9, .wait 1),
    (10, .wait 1), (11, .meas 1)]
  nodup := by decide
  complete := by decide
  basis l := l == 11
  readout r := r 11
  had l := l == 1 || l == 4
  ph l := l == 2 || l == 10 || ((l == 8 || l == 9) && b)
  dg _ := false

/-- **Injection of `S` with a delayed correction.** The `CNOT` from the input `|+⟩` into the
magic state `|+i⟩` and the `Z` measurement of the magic state with outcome `c` leave the input
in `S |+⟩` (`c = 0`) or `S† |+⟩` (`c = 1`); the correction `Z = S²`, applied when `c = 1`, makes it
`S |+⟩`, and the final `S` and `X` measurement read `S² |+⟩ = |−⟩`, the outcome `1`. The
correction is applied two time steps after the measurement (latency `2`). -/
abbrev injS : ACircuit Bool where
  C := injC false
  had _ l := l == 1 || l == 4
  ph ρ l := l == 2 || l == 10 || ((l == 8 || l == 9) && ρ 6)
  rk l := l.val
  causal :=
    { sorted := by decide
      flags := fun ρ ρ' s h => by
        refine ⟨rfl, ?_⟩
        by_cases hs : 6 < s.val
        · simp only [h 6 hs]
        · have key : ∀ s : Fin 12, ¬ 6 < s.val → (s == 8 || s == 9) = false := by decide
          simp only [key s hs, Bool.false_and] }
  prepFirst _ := by simp [PrepFirstH]

/-- **The correction of the injection is delayed by two time steps.** -/
theorem injS_latent : ALatent injS 2 := by
  intro ρ ρ' s h
  refine ⟨rfl, ?_⟩
  by_cases hs : 8 ≤ s.val
  · simp only [h 6 (by simpa using hs)]
  · have key : ∀ s : Fin 12, ¬ 8 ≤ s.val → (s == 8 || s == 9) = false := by decide
    simp only [key s hs, Bool.false_and]

theorem injS_timeStamped : TimeStamped injS := by
  unfold TimeStamped TStep
  decide

theorem injC_heis (b : Bool) (a : Fin 12 → Bool) :
    (injC b).heis 0 a = if a 6 = a 11 then some (sgn4 (a 11 && !b), 0, 0) else none := by
  simp only [STower.Circuit.heis, sback, List.foldr, Pi.zero_apply]
  generalize a 11 = c11
  generalize a 10 = c10
  generalize a 9 = c9
  generalize a 8 = c8
  generalize a 7 = c7
  generalize a 6 = c6
  generalize a 5 = c5
  generalize a 4 = c4
  generalize a 3 = c3
  generalize a 2 = c2
  generalize a 1 = c1
  generalize a 0 = c0
  revert b c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
  decide +kernel

/-- The record with the outcome `c` at `6` and `c + b + 1` at `11`. -/
def injRec (b c : Bool) : Fin 12 → Bool := fun l => (l == 6 && c) || (l == 11 && !xor c b)

theorem chiR_injRec (a : Fin 12 → Bool) (b c : Bool) :
    chiR a (injRec b c) = (if (a 6 && c) = true then -1 else 1) *
      (if (a 11 && !xor c b) = true then -1 else 1) := by
  simp [chiR, Fin.prod_univ_succ, injRec]

/-- **The Born rule of the injection circuit with the flags `b`**: the outcome `c` at `6` is
uniform and the outcome at `11` is `c + b + 1`. -/
theorem injC_recDist (b : Bool) : (injC b).recDist 0 = fun r =>
    (if r = injRec b false then 1 / 2 else 0) + (if r = injRec b true then 1 / 2 else 0) := by
  refine eq_of_fhat_eq fun a => Complex.ofReal_injective ?_
  rw [(injC b).fourier_recDist, injC_heis]
  have hf : fhat (fun r => (if r = injRec b false then (1 : ℝ) / 2 else 0) +
      (if r = injRec b true then 1 / 2 else 0)) a =
      (chiR a (injRec b false) + chiR a (injRec b true)) / 2 := by
    simp only [fhat, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte]
    ring
  rw [hf, chiR_injRec, chiR_injRec, (injC b).pmatO_apply_zero]
  cases a 6 <;> cases a 11 <;> cases b <;> norm_num [phaseChar_sgn4, sg_bf]

/-- **The ideal outcome of the injection is `1`.** -/
theorem injS_bornLaw : injS.bornLaw = fun x => if x then 1 else 0 := by
  funext x
  unfold ACircuit.bornLaw
  have e : ∀ ρ, (reflag injS.C (injS.had ρ) (injS.ph ρ) injS.C.readout).recDist 0 ρ =
      (injC (ρ 6)).recDist 0 ρ := fun ρ => rfl
  have h0 : ∀ ρ : Fin 12 → Bool, (ρ = injRec (ρ 6) false) = (ρ = injRec false false) := by
    intro ρ
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h6 : ρ 6 = false := by rw [h]; rfl
      rwa [h6] at h
    · have h6 : ρ 6 = false := by rw [h]; rfl
      rwa [h6]
  have h1 : ∀ ρ : Fin 12 → Bool, (ρ = injRec (ρ 6) true) = (ρ = injRec true true) := by
    intro ρ
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · have h6 : ρ 6 = true := by rw [h]; rfl
      rwa [h6] at h
    · have h6 : ρ 6 = true := by rw [h]; rfl
      rwa [h6]
  simp only [e, injC_recDist, h0, h1]
  have h11 : ∀ ρ : Fin 12 → Bool, (if injS.C.readout ρ = x then
      (if ρ = injRec false false then (1 : ℝ) / 2 else 0) +
        (if ρ = injRec true true then 1 / 2 else 0) else 0) =
      (if ρ = injRec false false then (if x then 1 / 2 else 0) else 0) +
        (if ρ = injRec true true then (if x then 1 / 2 else 0) else 0) := by
    intro ρ
    have hne : injRec false false ≠ injRec true true := by decide
    have r0 : injRec false false 11 = true := rfl
    have r1 : injRec true true 11 = true := rfl
    by_cases ha : ρ = injRec false false
    · subst ha; cases x <;> simp [r0, hne]
    · by_cases hb : ρ = injRec true true
      · subst hb; cases x <;> simp [r1, hne.symm]
      · simp [ha, hb]
  simp only [h11, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases x <;> norm_num

/-- **Without the correction the outcome is uniform**: the injection circuit with the correction
never applied gives `0` and `1` with probability `1 / 2` each. -/
theorem injC_false_bornLaw : (injC false).bornLaw 0 = fun _ => 1 / 2 := by
  funext x
  rw [STower.Circuit.bornLaw_eq, injC_recDist]
  have hne : injRec false false ≠ injRec false true := by decide
  have r0 : injRec false false 11 = true := rfl
  have r1 : injRec false true 11 = false := rfl
  have h11 : ∀ ρ : Fin 12 → Bool, (if (injC false).readout ρ = x then
      (if ρ = injRec false false then (1 : ℝ) / 2 else 0) +
        (if ρ = injRec false true then 1 / 2 else 0) else 0) =
      (if ρ = injRec false false then (if x then 1 / 2 else 0) else 0) +
        (if ρ = injRec false true then (if x then 0 else 1 / 2) else 0) := by
    intro ρ
    by_cases ha : ρ = injRec false false
    · subst ha; cases x <;> simp [r0, hne]
    · by_cases hb : ρ = injRec false true
      · subst hb; cases x <;> simp [r1, hne.symm]
      · simp [ha, hb]
  simp only [h11, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  cases x <;> norm_num

variable {I : Type} [Fintype I]

/-- **The threshold theorem on the injection with a delayed correction**: for `p ≤ 1 / 327645`,
under every adversarial local stochastic Pauli noise of rate `p` on the level `l` of the tower,
the controller of the level `l` waits at least two locations for every outcome it uses, and the
outcome of the level `l` is `1` up to `12 * (1 / 327645) * (327645 p) ^ (2 ^ l)` in statistical
distance. -/
theorem injS_statDist_le (p : ℝ) (hp0 : 0 ≤ p) (hp : p ≤ 1 / 327645) (l : ℕ)
    (ν : AdvNoise (snoisy (level injS l).B) I) (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (level injS l).B (fun ρ => (level injS l).hadK ((level injS l).dec ρ))
        (fun ρ => (level injS l).phK ((level injS l).dec ρ)) 2 ∧
      totalVariationDistance (fun x => ∑ i, ν.w i * (level injS l).physLaw (ν.real i).val x)
        (fun x : Bool => if x then 1 else 0) ≤
      12 * (1 / 327645 * (327645 * p) ^ (2 ^ l)) := by
  obtain ⟨h1, h⟩ := delayed_statDist_le injS_timeStamped (by norm_num) injS_latent hp0
    (towerThreshold_eq ▸ hp) l ν hν
  refine ⟨h1, ?_⟩
  rw [injS_bornLaw, towerThreshold_eq, show Fintype.card injS.C.L = 12 from rfl,
    Nat.cast_ofNat] at h
  convert h using 3
  ring

end Injection

end ATower
