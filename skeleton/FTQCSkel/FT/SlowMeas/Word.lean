/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PaddedFactory

/-!
# Clifford + `T` words with slow measurements: the circuit that waits

Gottesman, Section 15.3.2 (pp. 289–291). With slow measurements a magic state injection cannot
finish at once: "to complete a magic state injection protocol, we need to wait for the time
needed to do a measurement", and during that time "we continue doing error correction while we
are waiting". `MagicRealize.circ g` realizes a Clifford + `T` word with the correction of every
injection chosen at the next location. This file builds the circuit `SlowMeas.dcirc g d` of the
same word in which the correction of every injection is applied `d + 1` time steps after the
measurement of the magic qubit, and in each of the `d` intermediate time steps every qubit of the
register has a wait location. In the tower a wait location is a rectangle with its own error
correction, so the waiting qubits are kept under error correction, and the noise of the waiting
time is counted.

## Main definitions

* `SlowMeas.dprog g d`, `SlowMeas.drk`, `SlowMeas.dcirc g d`: the gadget of the gate `g i` is its
  first two locations (`RGate.ops`: for `T`, `T†` the `CNOT` to the magic qubit and its `Z`
  measurement) at the times `(d + 3) i` and `(d + 3) i + 1`, then `d` rounds of waits on the
  whole register at the times `(d + 3) i + 2 + t`, then its third location (the correction) at
  the time `(d + 3) i + d + 2`. The register is measured at the time `(d + 3) k`.

## Main statements

* `SlowMeas.wIns_dprog`: the program is that of `MagicRealize.circ g` with waits inserted.
* `SlowMeas.fLatent_dcirc` (latency `d + 1`), `SlowMeas.fStamped_dcirc`, `SlowMeas.head_dcirc`
  (time stamps from `0`).
* `SlowMeas.adaptLaw_dcirc`: on every input, the ideal law is that of `MagicRealize.circ g`.
* `SlowMeas.card_dcirc_L`: `3 k + d k |ι| + |ι|` locations.

## Restrictions

The waits of the waiting time are inserted in the gadget of every gate, also of the Hadamard
gates and `CNOT`s (which have nothing to wait for): the time steps are uniform. Circuits are
sequential, as everywhere in the tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.2, pp. 289–291; Section 13.2.
-/

open Matrix Finset

namespace SlowMeas

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize DRec CDist
  CompilingBudget

section Circuit

variable {ι : Type} {k : ℕ} (g : Fin k → RGate ι) (d : ℕ)

/-- The locations: those of `MagicRealize.circ g` (three per gate and the final measurements),
and the waits `(i, t, q)` of the round `t` of the waiting time of the gate `i` on the register
qubit `q`. -/
abbrev DL (ι : Type) (k d : ℕ) : Type := (Fin k × Fin 3 ⊕ ι) ⊕ (Fin k × Fin d × ι)

variable [Fintype ι]

/-- **The waiting time of the gate `i`**: `d` rounds, each a wait on every register qubit. -/
noncomputable def waitsB (i : Fin k) : List (DL ι k d × Op (ι ⊕ Fin k)) :=
  (List.finRange d ×ˢ (Finset.univ : Finset ι).toList).map fun p =>
    (.inr (i, p.1, p.2), .wait (.inl p.2))

/-- **The gadget of the gate `i` with a slow measurement**: its first two locations, the waiting
time, and its last location (the correction of an injection). -/
noncomputable def gadB (i : Fin k) : List (DL ι k d × Op (ι ⊕ Fin k)) :=
  [(.inl (.inl (i, 0)), (g i).ops i 0), (.inl (.inl (i, 1)), (g i).ops i 1)] ++ waitsB d i ++
    [(.inl (.inl (i, 2)), (g i).ops i 2)]

/-- **The program**: the gadgets in order, then the `Z` measurement of the register. -/
noncomputable def dprog : List (DL ι k d × Op (ι ⊕ Fin k)) :=
  (List.finRange k).flatMap (gadB g d) ++
    (progM (k := k) (ι := ι)).map fun x => (.inl x.1, x.2)

omit [Fintype ι] in
/-- **The time of a location**: the gadget of the gate `i` occupies the times
`(d + 3) i, …, (d + 3) i + d + 2`. -/
def drk : DL ι k d → ℕ
  | .inl (.inl (i, j)) => (d + 3) * i.val + if j = 2 then d + 2 else j.val
  | .inl (.inr _) => (d + 3) * k
  | .inr (i, t, _) => (d + 3) * i.val + 2 + t.val

-- SKEL unit=g15.sm_word size=S route=per gate WIns.orig, WIns.pad over waitsB; WIns.append
/-- **The program is that of the word with waits inserted.** -/
theorem wIns_dprog : WIns (progG g ++ progM) (dprog g d) := by
  sorry

-- SKEL unit=g15.sm_word size=S route=nodup_append, nodup_flatMap over finRange k, labels by case
/-- Distinct locations have distinct labels. -/
theorem nodup_dprog : ((dprog g d).map Prod.fst).Nodup := by
  sorry

-- SKEL unit=g15.sm_word size=S route=case on the label; fin_cases on the Fin 3 index
/-- Every label is the label of a location. -/
theorem complete_dprog (l : DL ι k d) : l ∈ (dprog g d).map Prod.fst := by
  sorry

-- SKEL unit=g15.sm_word size=M route=pairwise_append, pairwise_flatMap, times in a gadget, omega
/-- The program is sorted by the times. -/
theorem sorted_dprog : (dprog g d).Pairwise fun x y => drk d x.1 ≤ drk d y.1 := by
  sorry

omit [Fintype ι] in
/-- **The feed-forward is causal, with latency `d + 1`**: the correction `(i, 2)` reads the
outcome of `(i, 1)`, made `d + 1` time steps earlier. -/
theorem dflags (r r' : DL ι k d → Bool) (s : DL ι k d)
    (h : ∀ j, drk d j + (d + 1) ≤ drk d s → r j = r' j) :
    Sum.elim (phL g (r ∘ Sum.inl)) (fun _ => false) s =
      Sum.elim (phL g (r' ∘ Sum.inl)) (fun _ => false) s := by
  rcases s with (⟨i, j⟩ | q) | w
  · simp only [Sum.elim_inl, phL, Function.comp_apply]
    by_cases hj : j = 2
    · subst hj
      rw [h (.inl (.inl (i, 1))) (by simp [drk]; omega)]
    · have : (j == 2) = false := by simpa using hj
      simp only [this, Bool.false_and]
  · rfl
  · rfl

variable [DecidableEq ι]

/-- **The circuit of a Clifford + `T` register word with slow measurements**: the circuit
`MagicRealize.circ g` in which the correction of every injection is applied `d + 1` time steps
after the measurement of its magic qubit, every register qubit waiting (a wait location on each)
in each of the `d` intermediate time steps (Gottesman, Section 15.3.2). -/
noncomputable def dcirc : FCircuit (ι → F2) where
  C :=
    { Q := ι ⊕ Fin k
      L := DL ι k d
      prog := dprog g d
      nodup := nodup_dprog g d
      complete := complete_dprog g d
      basis := Sum.elim (fun _ => false) fun _ => false
      readout := fun r q => bf (r (.inl (.inr q)))
      had := Sum.elim (hadL g) fun _ => false
      ph := Sum.elim (phL g 0) fun _ => false
      dg := Sum.elim (dgL g) fun _ => false }
  had _ := Sum.elim (hadL g) fun _ => false
  ph r := Sum.elim (phL g (r ∘ Sum.inl)) fun _ => false
  rk := drk d
  causal :=
    { sorted := sorted_dprog g d
      flags := fun r r' s h => ⟨rfl, dflags g d r r' s fun j hj => h j (by omega)⟩ }

omit [DecidableEq ι] in
/-- **The number of locations**: three per gate, `d |ι|` waits per gate, one final measurement per
register qubit. -/
theorem card_dcirc_L :
    Fintype.card (DL ι k d) = 3 * k + d * k * Fintype.card ι + Fintype.card ι := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- **Latency `d + 1`**: every gate of `dcirc g d` chosen at the time `τ` reads only the outcomes
of the measurements of the times at most `τ - (d + 1)`. -/
theorem fLatent_dcirc : FLatent (dcirc g d) (d + 1) :=
  fun r r' s h => ⟨rfl, dflags g d r r' s h⟩

-- SKEL unit=g15.sm_word size=M route=IsChain of the flatMap over finRange k; empty register: k = 0
/-- **The times are time stamps**: along the program the time increases by at most one from a
location to the next. -/
theorem fStamped_dcirc : FStamped (dcirc g d) := by
  sorry

-- SKEL unit=g15.sm_word size=S route=cases on k: a measurement of time (d + 3) * 0, or (0, 0)
/-- **The circuit starts at the time `0`.** -/
theorem head_dcirc : ∀ y ∈ (dcirc g d).C.prog.head?, (dcirc g d).rk y.1 = 0 := by
  sorry

-- SKEL unit=g15.sm_word size=M route=WIns.skprod, WIns.qrec_foldl with wIns_dprog; waits record 0
/-- **The waiting time changes no ideal outcome distribution**: on every input the circuit with
slow measurements has the outcome distribution of `MagicRealize.circ g`. -/
theorem adaptLaw_dcirc (ρ : Matrix (ι ⊕ Fin k → F2) (ι ⊕ Fin k → F2) ℂ) :
    (dcirc g d).adaptLaw ρ = (circ g).adaptLaw ρ := by
  sorry

end Circuit

end SlowMeas
