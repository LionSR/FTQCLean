/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompiledDistilled
import FTQCLean.FT.Hamiltonian.OverheadRounds
import FTQCLean.FT.Universal.Polylog
import FTQCSkel.FT.LateMagic.Composite

/-!
# The schedule on which every magic state enters when it is needed

Gottesman, Theorem 15.5 (p. 309) and Theorem 14.7 count the locations of the simulation, waiting
steps included (Definition 10.1). Two schedules are constructed here.

* `LateMagic.compSched`: from a schedule of a consumer, a schedule of its composite with the
  factories. Every step of the consumer is given `|F| + 2` steps: the input waits of the raw
  states of the magic qubits first used at that step, their factories, then the locations of
  the consumer. A raw magic state is not in the computer before the step of its consumer.
* `LateMagic.wordSched`: a schedule of the consumer of a word of `k` gates on `m` qubits. The
  three locations of the gate `i` are at the steps `4 i + 1`, `4 i + 2`, `4 i + 3`, the final
  measurements at the step `4 k + 1`, and every preparation and every input wait of a magic
  qubit one step before the first other location on its qubit.
* `LateMagic.wordT`: the number of locations of the word circuit along its schedule, waiting
  steps included; at most `(4 k + 2) (m + 2) + 4 k + 2 m` (`LateMagic.wordT_le`).
* `LateMagic.card_level0_le`, `LateMagic.card_wlev_zero_le`: the level `0` has at most
  `800 · 15 ^ (2 r) · wordT` locations with `r` rounds of distillation.
* `LateMagic.exists_rounds_level_late`: the rounds and the level in closed form, with the size
  `K V log (2 + V / δ) ^ 29` linear in the number `V` of locations of the word circuit.

**Scope restriction (register waits):** a bound `K (k + 2 m) polylog` is not available when
`m > 1`: a register qubit that waits while gates act on other qubits is in a location at every
step, so the scheduled word circuit itself has up to `4 k m` locations.
-/

open Matrix Finset

namespace LateMagic

open CSSTower HTower STower ATower MTower MInj QCoh QHam DistillTower CDist MagicRealize

section Composite

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out)
  (M : MInj.MagicIn A Rm) (F : Fac)

/-- **The time steps of the composite** from time steps `t` of the consumer: the step `j` of
the consumer becomes the window `(|F| + 2) j`, …, `(|F| + 2) j + |F| + 1`; the input waits of
the raw states of a magic qubit are at the first step of the window of its first location, its
factory at the next `|F|` steps, one location per step, the consumer at the last step. -/
noncomputable def compTime (t : A.C.L → ℕ) : (DistillTower.compW A M F).C.L → ℕ :=
  Sum.elim (fun x : Rm × F.Lv => (F.prog.length + 2) * t (M.wl x.1))
    (Sum.elim
      (fun x : Rm × F.L =>
        (F.prog.length + 2) * t (M.wl x.1) + 1 + (F.prog.map Prod.fst).idxOf x.2)
      fun l : A.C.L => (F.prog.length + 2) * t l + (F.prog.length + 1))

-- SKEL unit=g15.lm_sched size=M route=cases on the blocks of compProg; M.first, S.sched
/-- **The composite is scheduled** if the consumer is: an input wait precedes its factory, a
factory the first location of the consumer on its output, which precedes the others. -/
theorem isSched_compTime (S : Sched A) :
    IsSched (DistillTower.compW A M F).C.prog (compTime A M F S.t) := by
  sorry

-- SKEL unit=g15.lm_sched size=M route=factory: F.sorted and its causal flags; consumer: S.flags
/-- **The flags of the composite depend on the records of the earlier steps only.** -/
theorem flags_compTime (S : Sched A) (κ κ' : (DistillTower.compW A M F).C.L → Bool)
    (s : (DistillTower.compW A M F).C.L)
    (h : ∀ j, compTime A M F S.t j < compTime A M F S.t s → κ j = κ' j) :
    (DistillTower.compW A M F).had κ s = (DistillTower.compW A M F).had κ' s ∧
      (DistillTower.compW A M F).ph κ s = (DistillTower.compW A M F).ph κ' s := by
  sorry

/-- **The schedule of the composite** from a schedule of the consumer. -/
noncomputable def compSched (S : Sched A) : Sched (DistillTower.compW A M F) where
  t := compTime A M F S.t
  sched := isSched_compTime A M F S
  flags := flags_compTime A M F S

-- SKEL unit=g15.lm_sched size=L route=count the alive (step, qubit) pairs of each window
/-- **The size of the level `0`**: the composite along its schedule, waiting steps included,
has at most `(2 D + 3) V + K (D + 1) (2 |F| + |leaves|)` locations, `D = |F| + 1`, `V` the
number of locations of the consumer along its schedule, waiting steps included, and `K` the
number of magic qubits. -/
theorem card_level0_le (S : Sched A) :
    Fintype.card (jlevelW (compMagic A M F (compSched A M F S)) 0).B.L ≤
      (2 * (F.prog.length + 1) + 3) * Fintype.card (wfill A.C S.t).L +
        Fintype.card Rm * ((F.prog.length + 2) *
          (2 * Fintype.card F.L + Fintype.card F.Lv)) := by
  sorry

end Composite

section Word

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The time steps of the gates and of the final measurements of a word. -/
def mainTime : Fin k × Fin 3 ⊕ ι → ℕ :=
  Sum.elim (fun x => 4 * x.1.val + x.2.val + 1) fun _ => 4 * k + 1

/-- The step before the first location of the gates and final measurements on the qubit `z`
(`0` if there is none). -/
noncomputable def preTime (z : ι ⊕ Fin k) : ℕ :=
  ((circ g).C.prog.filterMap fun x =>
    if z ∈ opSupp x.2 then some (mainTime x.1) else none).min?.getD 1 - 1

/-- **The time steps of the consumer of a word**: the gates one location per step, the final
measurements together, every preparation and every input wait of a magic qubit one step before
the first other location on its qubit. -/
noncomputable def wordTime : (ccirc g).C.L → ℕ :=
  Sum.elim (fun i : TIdx g => preTime g (tQ g i))
    (Sum.elim (fun x : ι ⊕ CIdx g => preTime g (pQ g x)) mainTime)

-- SKEL unit=g15.lm_sched size=M route=prefix locations on distinct qubits, before the gates
/-- **The consumer of a word is scheduled.** -/
theorem isSched_wordTime : IsSched (ccirc g).C.prog (wordTime g) := by
  sorry

-- SKEL unit=g15.lm_sched size=M route=phL at (i, 2) reads the record of (i, 1) only
/-- **The flags of the consumer of a word depend on the records of the earlier steps only.** -/
theorem flags_wordTime (κ κ' : (ccirc g).C.L → Bool) (s : (ccirc g).C.L)
    (h : ∀ j, wordTime g j < wordTime g s → κ j = κ' j) :
    (ccirc g).had κ s = (ccirc g).had κ' s ∧ (ccirc g).ph κ s = (ccirc g).ph κ' s := by
  sorry

/-- **The schedule of the consumer of a word.** -/
noncomputable def wordSched : Sched (ccirc g) where
  t := wordTime g
  sched := isSched_wordTime g
  flags := flags_wordTime g

/-- **The number of locations of the word circuit along its schedule**, waiting steps
included (Definition 10.1): the size of the ideal circuit that Theorem 15.5 simulates. -/
noncomputable def wordT : ℕ := Fintype.card (wfill (ccirc g).C (wordTime g)).L

/-- The word circuit along its schedule has at least the `4 k + 2 m` locations of the word
circuit. -/
theorem le_wordT : 4 * k + 2 * Fintype.card ι ≤ wordT g := by
  rw [← card_ccirc_L g]
  exact Fintype.card_le_of_injective (Sum.inl : (ccirc g).C.L → (wfill (ccirc g).C _).L)
    Sum.inl_injective

-- SKEL unit=g15.lm_sched size=M route=register qubit alive ≤ 4 k + 2 steps, ancilla ≤ 4
/-- **The size of the word circuit along its schedule**: at most `(4 k + 2) (m + 2) + 4 k + 2 m`
locations; linear in the number of gates for a register of bounded size. -/
theorem wordT_le :
    wordT g ≤ (4 * k + 2) * (Fintype.card ι + 2) + 4 * k + 2 * Fintype.card ι := by
  sorry

/-- The size bound of the level `0` with `r` rounds of distillation, for a word circuit of `V`
locations along its schedule. -/
def lateB (r V : ℕ) : ℕ := 800 * 15 ^ (2 * r) * V

/-- The schedule of the composite of the consumer of a word and its factories of `r` rounds. -/
noncomputable def wsched (r : ℕ) :
    Sched (DistillTower.compW (ccirc g) (cmag g) (Fac.depth r)) :=
  compSched (ccirc g) (cmag g) (Fac.depth r) (wordSched g)

-- SKEL unit=g15.lm_sched size=M route=card_level0_le, card_L_depth, card_Lv_depth, le_wordT
/-- **The size of the level `0` of a word**: at most `800 · 15 ^ (2 r)` locations per location
of the word circuit along its schedule. -/
theorem card_wlev_zero_le (r : ℕ) :
    Fintype.card (jlevelW (compMagic (ccirc g) (cmag g) (Fac.depth r) (wsched g r)) 0).B.L ≤
      lateB r (wordT g) := by
  sorry

end Word

-- SKEL unit=g15.lm_sched size=L route=as QHam.exists_rounds_level_le with B := lateB r V
/-- **The rounds of distillation and the level in closed form, linear size**: for `b ≥ 1` there
is a constant `K` such that every `k ≤ V` and every `δ > 0` have a number `r` of rounds and a
level `n` for which the size bound `(468 · fillJ) ^ n · lateB r V` of the scheduled tower is at
most `K V log (2 + V / δ) ^ 29`, and for which, when `δ ≤ 1`, the error of the distilled states
satisfies `(1 + (1 / 2) ^ (2 ^ r) / 210) ^ k' ≤ 1 + δ / 9` for `k' ≤ k`, and the failure term
`c = N₀ x ^ (2 ^ n)` of the level satisfies `(1 + c) ^ N ≤ 1 + δ / 9`, `c ≤ 1 / (840 b)` and
`c ≤ 1` for every `0 ≤ x ≤ 1 / 2`, `0 ≤ N₀ ≤ lateB r V` and `N ≤ lateB r V`. -/
theorem exists_rounds_level_late {b : ℝ} (hb : 1 ≤ b) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (k V : ℕ), k ≤ V → ∀ {δ : ℝ}, 0 < δ → ∃ r n : ℕ,
      (((468 * fillJ) ^ n * lateB r V : ℕ) : ℝ) ≤ HilbertMB.MemTower.FProg.polyBound K 29 V δ ∧
      (δ ≤ 1 →
        (∀ k' : ℕ, k' ≤ k → (1 + (1 / 2 : ℝ) ^ 2 ^ r / 210) ^ k' ≤ 1 + δ / 9) ∧
        ∀ (N₀ x : ℝ) (N : ℕ), 0 ≤ x → x ≤ 1 / 2 → 0 ≤ N₀ →
          N₀ ≤ (lateB r V : ℝ) → N ≤ lateB r V →
          (1 + N₀ * x ^ 2 ^ n) ^ N ≤ 1 + δ / 9 ∧ N₀ * x ^ 2 ^ n ≤ 1 / (840 * b) ∧
            N₀ * x ^ 2 ^ n ≤ 1) := by
  sorry

end LateMagic
