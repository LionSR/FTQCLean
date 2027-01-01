/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Schedule.SlowMeasurementWord
import FTQCLean.FT.Tower.Magic.RawPreparation

/-!
# A threshold for Clifford + `T` circuits with slow measurements

Gottesman, Section 15.3.2 (pp. 289–291): "If the waiting time is a constant, independent of
system size, there will still be a threshold" (p. 286), and for a general protocol: do the
measurement of the magic state injection as soon as a good magic state is available, keep doing
error correction while waiting, and apply the conditional operation when the outcome has arrived:
"We thus have a fault-tolerant gadget with slow measurements" (p. 291).

`FTQCLean.FT.Tower.Magic.PaddedFactory` proves the threshold theorem with distilled magic states and
slow measurements for a consumer circuit that is assumed to be time stamped with a latency
(`DRec.distill_slow_statDist_le`), and exhibits one `T` gate with latency `2`. This file removes
the assumption: **every** Clifford + `T` word and **every** delay `d + 1` have such a consumer
(`SlowMeas.sccirc`, built on `SlowMeas.dcirc`), so a threshold holds for universal circuits whatever
the (fixed) delay of the measurements. The raw magic states are prepared at noisy locations
(`MInj.prepNoisy`, Section 13.4), one more location before the wait at the input of every injection
encoder; so the threshold is `p_th / 4`, half of that for perfect raw states.

## Main definitions

* `SlowMeas.spcirc g d`, `SlowMeas.sccirc g d`, `SlowMeas.scmag g d`: the consumer of the word
  `g` with slow measurements (`|0⟩` prepared on the register, an input wait on every magic
  qubit, then `SlowMeas.dcirc g d`) and its magic register.
* `SlowMeas.slevNoisy`: the levels of the tower of a word with slow measurements and noisy
  preparations of the raw magic states, as noisy circuits.

## Main statements

* `SlowMeas.fLatent_sccirc`, `SlowMeas.fStamped_sccirc`: latency `d + 1`, time stamps.
* `SlowMeas.adaptLaw_sccirc_word`: on perfect magic states the consumer has the measurement
  distribution of the word applied to `|0…0⟩`.
* `SlowMeas.posLatent_slow`: at every level `n` of the distilled tower, with the factories padded
  to latency `d + 1`, the controller reads at a physical location only the outcomes of the
  locations at least `d + 1` positions earlier.
* `SlowMeas.slow_word_statDist_le` (explicit bound) and `SlowMeas.slow_word_threshold`
  (**Section 15.3.2**: for every word, every delay and every `p < p_th / 4`, any accuracy).

## Restrictions

As in `DRec.distill_slow_statDist_le`: local stochastic Pauli faults fixed in advance; sequential
circuits, so that the delay counts locations and idle noise acts at the wait locations (those of
the waiting time of every injection, on the whole register, and those of the factories). Parallel
circuits, with the delay in time steps, and quantum operations at the faulty locations are in
`FTQCLean.FT.Magic.Schedule.SlowMeasurementCPThreshold`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.2, pp. 289–291; Sections 13.2–13.4 and Theorem 14.7.
-/

open Matrix Finset

namespace SlowMeas

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize DRec CDist
  CompilingBudget CompilingMultiQubit

/-! ### A measurement-free prefix keeps latency and time stamps -/

section Prefix

variable {Out : Type}

/-- **A measurement-free prefix keeps the latency.** -/
theorem fLatent_withPre {B : FCircuit Out} {D : ℕ} (h : FLatent B D) (E : Pre B.C.Q) :
    FLatent (withPre B E) D := by
  intro κ κ' s hκ
  rcases s with x | l
  · exact ⟨rfl, rfl⟩
  · exact h (κ ∘ Sum.inr) (κ' ∘ Sum.inr) l fun j hj =>
      hκ (Sum.inr j) (by change B.rk j + 1 + D ≤ B.rk l + 1; omega)

/-- **A measurement-free prefix keeps the time stamps**, if the circuit starts at the time `0`
(the prefix acts in one time step). -/
theorem fStamped_withPre {B : FCircuit Out} (h : FStamped B)
    (h0 : ∀ y ∈ B.C.prog.head?, B.rk y.1 = 0) (E : Pre B.C.Q) : FStamped (withPre B E) := by
  refine List.IsChain.append ?_ ?_ ?_
  · refine List.Pairwise.isChain (List.pairwise_map.mpr
      (List.pairwise_of_forall_mem_list fun x _ y _ => ?_))
    exact ⟨le_rfl, Nat.zero_le _⟩
  · refine (List.isChain_map _).mpr (h.imp fun {x y} hxy => ?_)
    change B.rk x.1 + 1 ≤ B.rk y.1 + 1 ∧ B.rk y.1 + 1 ≤ B.rk x.1 + 1 + 1
    exact ⟨Nat.add_le_add_right hxy.1 1, Nat.add_le_add_right hxy.2 1⟩
  · intro x hx y hy
    obtain ⟨x0, -, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
    obtain ⟨y0, hy0, rfl⟩ := mem_head?_map _ _ hy
    change 0 ≤ B.rk y0.1 + 1 ∧ B.rk y0.1 + 1 ≤ 0 + 1
    rw [h0 y0 hy0]
    exact ⟨Nat.zero_le _, le_rfl⟩

/-- **A measurement-free prefix starts at the time `0`**, if it has a location or the circuit has
none. -/
theorem head_withPre {B : FCircuit Out} (E : Pre B.C.Q)
    (h : E.prog ≠ [] ∨ B.C.prog = []) :
    ∀ y ∈ (withPre B E).C.prog.head?, (withPre B E).rk y.1 = 0 := by
  intro y hy
  change y ∈ (E.prog.map (fun x => ((Sum.inl x.1 : E.Lp ⊕ B.C.L), x.2)) ++
    B.C.prog.map (fun x => ((Sum.inr x.1 : E.Lp ⊕ B.C.L), x.2))).head? at hy
  rcases h with h | h
  · rw [List.head?_append_of_ne_nil _ (by simpa using h)] at hy
    obtain ⟨y0, -, rfl⟩ := mem_head?_map _ _ hy
    rfl
  · rw [h, List.map_nil, List.append_nil] at hy
    obtain ⟨y0, -, rfl⟩ := mem_head?_map _ _ hy
    rfl

end Prefix

/-! ### The consumer of a word with slow measurements -/

section Consumer

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι) (d : ℕ)

/-- **The word with slow measurements and its qubits prepared**: `|0⟩` prepared on the register
and on the ancillas of the Hadamard gates and `CNOT`s, then `dcirc g d`. -/
noncomputable def spcirc : FCircuit (ι → F2) := withPre (dcirc g d) (prepPre (pQ g))

/-- **The consumer with slow measurements**: `spcirc g d` with an input wait on every magic
qubit. -/
noncomputable def sccirc : FCircuit (ι → F2) := withWaits (spcirc g d) (tQ g)

/-- **Every gate acts on a magic qubit or on a prepared qubit.** -/
theorem spcirc_pf (κ : (spcirc g d).C.L → Bool) :
    PrepFirstH (fun l => (spcirc g d).had κ l || (spcirc g d).ph κ l) (Set.range (tQ g))
      (spcirc g d).C.prog := by
  have e : (spcirc g d).C.prog = (prepPre (pQ g)).prog.map (fun x => (Sum.inl x.1, x.2)) ++
      (dcirc g d).C.prog.map (fun x => (Sum.inr x.1, x.2)) := rfl
  have hu : Set.range (tQ g) ∪ prepSet ((prepPre (pQ g)).prog.map
      (fun x => ((Sum.inl x.1 : (prepPre (pQ g)).Lp ⊕ (dcirc g d).C.L), x.2))) = Set.univ := by
    refine Set.eq_univ_of_forall fun q => ?_
    have hp : ∀ x : ι ⊕ CIdx g, pQ g x ∈ prepSet ((prepPre (pQ g)).prog.map
        (fun x => ((Sum.inl x.1 : (prepPre (pQ g)).Lp ⊕ (dcirc g d).C.L), x.2))) := fun x =>
      ⟨Sum.inl x, List.mem_map.mpr ⟨(x, .prep (pQ g x)),
        List.mem_map.mpr ⟨x, Finset.mem_toList.mpr (Finset.mem_univ x), rfl⟩, rfl⟩⟩
    rcases q with j | i
    · exact Or.inr (hp (.inl j))
    · by_cases hi : (g i).isT = true
      · exact Or.inl ⟨⟨i, hi⟩, rfl⟩
      · exact Or.inr (hp (.inr ⟨i, hi⟩))
  rw [e]
  refine PrepFirstH.append (prepFirstH_preps _ fun x hx => ?_) ?_
  · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    exact ⟨_, rfl⟩
  · exact (prepFirstH_univ _ _).mono fun q _ => Set.eq_univ_iff_forall.mp hu q

/-- **The magic register of the word with slow measurements**: the ancillas of the injections,
each with an input wait. -/
noncomputable def scmag : MagicIn (sccirc g d) (TIdx g) :=
  MagicIn.ofWaits (spcirc g d) (tQ_injective g) (spcirc_pf g d)

/-- **The consumer has latency `d + 1`.** -/
theorem fLatent_sccirc : FLatent (sccirc g d) (d + 1) :=
  fLatent_withWaits (fLatent_withPre (fLatent_dcirc g d) _) _

/-- The prepared word starts at the time `0`: its first location, if any, is a preparation (an
empty register has no gate and no location). -/
theorem head_spcirc : ∀ y ∈ (spcirc g d).C.prog.head?, (spcirc g d).rk y.1 = 0 := by
  refine head_withPre _ ?_
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact Or.inr (dprog_eq_nil g d)
  · exact Or.inl (by simp [prepPre])

/-- **The consumer is time stamped.** -/
theorem fStamped_sccirc : FStamped (sccirc g d) :=
  fStamped_withWaits (fStamped_withPre (fStamped_dcirc g d) (head_dcirc g d) _)
    (head_spcirc g d) _

/-- **The ideal law of the consumer**: on perfect magic states `|T⟩` on its magic qubits and
`|0⟩` elsewhere it has the outcome distribution of `MagicRealize.circ g` on
`|0…0⟩ ⊗ |A⟩…`. -/
theorem adaptLaw_sccirc :
    (sccirc g d).adaptLaw (embed (tQ g) sigmaT) = (circ g).adaptLaw (inp g (Pi.single 0 1)) := by
  have h1 := adaptLaw_withWaits (spcirc g d) (tQ g) (embed (tQ g) sigmaT)
  have e : (embed (tQ g) sigmaT : Matrix ((dcirc g d).C.Q → F2) ((dcirc g d).C.Q → F2) ℂ) =
      vecMulVec (phiT (tQ g)) (star (phiT (tQ g))) := embed_sigmaT (tQ_injective g)
  have h2 := adaptLaw_withPre (dcirc g d) (prepPre (pQ g)) (embed (tQ g) sigmaT) fun W => by
    rw [e]
    exact congrArg Complex.re (trace_back_prepPre (Q := (dcirc g d).C.Q) _ (zeroAt_phiT g) W)
  exact h1.trans (h2.trans ((adaptLaw_dcirc g d _).trans
    (congrArg (circ g).adaptLaw (embed_tQ g))))

/-- **The ideal law of the consumer of a word**: the measurement distribution of the word applied
to `|0…0⟩`. -/
theorem adaptLaw_sccirc_word (gl : List (RGate ι)) :
    (sccirc gl.get d).adaptLaw (embed (tQ gl.get) sigmaT) =
      born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)) :=
  (adaptLaw_sccirc gl.get d).trans (((adaptLaw_ccirc gl.get).symm).trans (adaptLaw_ccirc_word gl))

end Consumer

/-! ### The distilled tower of a word with slow measurements -/

section Tower

/-- **Without magic qubits the composite is the consumer**: it is time stamped if the consumer
is, wherever the consumer starts. -/
theorem fStamped_compW_of_isEmpty {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] [IsEmpty Rm]
    (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (hT : FStamped A) :
    FStamped (compW A M F) := by
  have hP : (compW A M F).C.prog =
      (consBlk (Rm := Rm) A F).map (fun x => (Sum.inr x.1, x.2)) := by
    have e : (compW A M F).C.prog = (waitPre (leafQ A M F)).prog.map
        (fun x => (Sum.inl x.1, x.2)) ++ (compProg A M F).map (fun x => (Sum.inr x.1, x.2)) :=
      rfl
    have h1 : (waitPre (leafQ A M F)).prog = [] := by simp [waitPre]
    rw [e, h1, compProg, List.finRange_eq_nil_iff.mpr Fintype.card_eq_zero]
    rfl
  unfold FStamped
  rw [hP]
  refine (List.isChain_map _).mpr ((List.isChain_map _).mpr (hT.imp fun x y hxy => ?_))
  obtain ⟨h1, h2⟩ := hxy
  change Fintype.card Rm * F.D + A.rk x.1 + 1 ≤ Fintype.card Rm * F.D + A.rk y.1 + 1 ∧
    Fintype.card Rm * F.D + A.rk y.1 + 1 ≤ Fintype.card Rm * F.D + A.rk x.1 + 1 + 1
  omega

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι) (d : ℕ)

/-- **The composite of the consumer with factories of latency `d + 1` is time stamped.** -/
theorem fStamped_compW_sccirc (F : Fac) :
    FStamped (compW (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos)) := by
  rcases isEmpty_or_nonempty (TIdx g) with h | h
  · exact fStamped_compW_of_isEmpty _ _ _ (fStamped_sccirc g d)
  · exact fStamped_compW_pad F d.succ_pos _ _ (fStamped_sccirc g d) (head_withWaits _)

/-- **Physical latency `d + 1` at every level** (Gottesman, Section 15.3.2): in the level `n` of
the distilled tower of the word with slow measurements, with factories padded to latency
`d + 1`, the gates chosen at a physical location read only the outcomes of the locations at
least `d + 1` positions earlier: every measurement (of the injections, of the factories and of
the error corrections of every level) may take `d + 1` locations to deliver its outcome. -/
theorem posLatent_slow (F : Fac) (n : ℕ) :
    PosLatent (dlv (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos) n).B
      (fun r => (dlv (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos) n).hadK
        ((dlv (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos) n).dec r))
      (fun r => (dlv (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos) n).phK
        ((dlv (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos) n).dec r)) (d + 1) :=
  posLatent_jlevel (compMagic (sccirc g d) (scmag g d) (F.pad (d + 1) d.succ_pos))
    isDensity_sigmaT (fStamped_compW_sccirc g d F) d.succ_pos
    (fLatent_compW _ _ _ (fLatent_sccirc g d) (facLatent_pad F d.succ_pos)) n

end Tower

/-! ### The threshold theorem with slow measurements -/

section Main

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The level `n` of the tower of a word with slow measurements**: the consumer
`sccirc gl.get d`, its magic states distilled by `r`-round 15-to-1 factories padded to latency
`d + 1`, the raw magic states injected at every level. -/
noncomputable abbrev slev (gl : List (RGate ι)) (d r n : ℕ) :=
  dlv (sccirc gl.get d) (scmag gl.get d) ((Fac.depth r).pad (d + 1) d.succ_pos) n

/-- **The level `n` of the tower of a word with slow measurements and noisy preparations of its raw
magic states**, as a noisy circuit: the locations are those of the level, the waits of the waiting
register included, and one preparation of `|T⟩` for every raw magic state of the factories. -/
noncomputable abbrev slevNoisy (gl : List (RGate ι)) (d r n : ℕ) :=
  prepNoisy (jgood_level (compMagic (sccirc gl.get d) (scmag gl.get d)
    ((Fac.depth r).pad (d + 1) d.succ_pos)) n).toLate isDensity_sigmaT

/-- **The threshold theorem for a Clifford + `T` word with slow measurements, explicit bound**
(Gottesman, Section 15.3.2, with Sections 13.4 and 14.7). For every word `gl`, every delay
`d + 1`, every number `r` of rounds of distillation and every level `n`: the controller of the
level `n` reads, at a physical location, only the outcomes of the locations at least `d + 1`
positions earlier, and under every local stochastic Pauli noise of rate `p ≤ p_th / 4` on all
the locations (the waits of the waiting register and the preparations of the raw magic states
included) the outcome distribution is within `DRec.dBound` at the rate `2 p` of the measurement
distribution of the word applied to `|0…0⟩`. -/
theorem slow_word_statDist_le (gl : List (RGate ι)) (d r n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (slevNoisy gl d r n) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 4) (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (slev gl d r n).B (fun ρ => (slev gl d r n).hadK ((slev gl d r n).dec ρ))
        (fun ρ => (slev gl d r n).phK ((slev gl d r n).dec ρ)) (d + 1) ∧
      statDist ν.out
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤
        dBound (sccirc gl.get d) (scmag gl.get d) ((Fac.depth r).pad (d + 1) d.succ_pos) n
          (2 * p) := by
  refine ⟨posLatent_slow gl.get d _ n, ?_⟩
  obtain ⟨ν', h, hν'⟩ := exists_snoisy_of_prep _ _ ν hp0 hν
  rw [← h, ← adaptLaw_sccirc_word (d := d)]
  exact distill_le _ _ _ n ν' (by linarith) (by linarith) hν'

/-- **A threshold for a general protocol with slow measurements** (Gottesman, Section 15.3.2,
pp. 289–291). For every Clifford + `T` word `gl` on a register, every delay `d + 1` of the
measurement outcomes, every `p < p_th / 4 = 1 / 1310580` and every `ε > 0` there are a number `r`
of rounds of distillation and a level `n` such that the level `n` of the tower of the word with
slow measurements
* never uses an outcome earlier than `d + 1` locations after its measurement (the correction of
  every injection waits, the register being kept under error correction meanwhile), and
* under every local stochastic Pauli noise of rate at most `p`, on the preparations of the raw
  magic states too, reproduces the measurement distribution of the word applied to `|0…0⟩` within
  `ε`.
The threshold does not depend on the delay. -/
theorem slow_word_threshold (gl : List (RGate ι)) (d : ℕ) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < towerThreshold / 4) (hε : 0 < ε) :
    ∃ r n : ℕ,
      PosLatent (slev gl d r n).B (fun ρ => (slev gl d r n).hadK ((slev gl d r n).dec ρ))
        (fun ρ => (slev gl d r n).phK ((slev gl d r n).dec ρ)) (d + 1) ∧
      ∀ {I : Type} [Fintype I] (ν : AdvNoise (slevNoisy gl d r n) I), (∀ L, ν.rate L ≤ p) →
        statDist ν.out
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := TIdx gl.get)
    (fun r => Fintype.card (compW (sccirc gl.get d) (scmag gl.get d)
      ((Fac.depth r).pad (d + 1) d.succ_pos)).C.L) (p := 2 * p) (by linarith) (by linarith) hε
  refine ⟨r, n, posLatent_slow gl.get d _ n, fun ν hν =>
    (slow_word_statDist_le gl d r n ν hp0 hp.le hν).2.trans_lt ?_⟩
  unfold dBound
  rwa [Fac.pad_dep, Fac.dep_depth]

end Main

end SlowMeas
