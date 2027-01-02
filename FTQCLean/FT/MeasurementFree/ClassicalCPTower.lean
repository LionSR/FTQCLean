/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.CoherentTower
import FTQCLean.FT.MeasurementFree.ClassicalSupport

/-!
# The threshold theorem for classical processing without measurement, with CP faults

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 15.3.1, p. 287: the classical processing of a protocol without intermediate
measurements is a quantum circuit acting on classical data, made fault tolerant with the
repetition code; phase errors on the classical data do not matter.

`FTQCLean.FT.MeasurementFree.CoherentTower` proves the threshold theorem for circuits of
resets, reversible gates on at most three bits and terminal readouts, concatenated with the
3-bit repetition code and coherent majority error correction (`MFTower.tower_statDist_le`), in
the model where a faulty location writes arbitrary values on its bits. This file states it for
the same circuits as quantum circuits under **CP faults**:

* the bits and the cells of the output register are qubits, starting in `|0…0⟩`, next to an
  environment in an arbitrary state;
* every location is a trace-preserving family of Kraus operators on the qubits and the
  environment. A location outside the fault path maps every basis state of the qubits to the
  basis state given by its classical action, and acts on the environment by operators that may
  depend on the basis state (the reversible gate, the gate with a phase error on every
  configuration, the dephased gate are examples). A faulty location is arbitrary on its qubits
  and on the environment (`MFTower.MeasFreeCircuit.CPReal`,
  `MFTower.MeasFreeCircuit.faultRel_of_agree`);
* the cells of the output register are measured at the end.

The outcome distribution of such a realization is carried by the outcomes of the runs of the
classical fault model with the same fault path (`CPReal.out_eq_zero`), so adversarial noise with
CP faults is adversarial noise of the classical model with the same rates
(`exists_advNoise_of_cp`) and the threshold `1 / 16653` and the bound of
`MFTower.tower_statDist_le` hold (`tower_statDist_le_cp`, `cpTower_toleratesRate`).

This is the classical part of Section 15.3.1 alone: a circuit of classical gates on bits that start
in `|0⟩`. With the conversion of the outcomes of the quantum gadgets to the repetition code and the
control of quantum gates by encoded bits (Figures 15.4 and 15.5) inside a concatenated quantum
protocol, the measurement-free threshold is `MeasKit.threshold_gateSet`
(`FTQCLean.FT.MeasurementFree.General.Measured.ToMeasurementFree`) and `MFKit.threshold_adaptive`
(`FTQCLean.FT.MeasurementFree.General.Kit.Adaptive`).

## Main definitions

* `MFTower.MeasFreeCircuit.Cfg`, `MFTower.MeasFreeCircuit.FaultRel`,
  `MFTower.MeasFreeCircuit.CPReal`, `MFTower.MeasFreeCircuit.CPReal.state`,
  `MFTower.MeasFreeCircuit.CPReal.out`.
* `MFTower.cpNoisy`, `MFTower.towerFintypeK`, `MFTower.cpTower`.

## Main statements

* `MFTower.MeasFreeCircuit.exists_confined_of_reach`, `MFTower.MeasFreeCircuit.CPReal.out_eq_zero`.
* `MFTower.exists_advNoise_of_cp`.
* `MFTower.tower_statDist_le_cp`, `MFTower.cpTower_toleratesRate`.
-/

open Finset Matrix ClassicalCP
open scoped ComplexOrder

namespace MFTower

open BitTower (St)

variable {Out : Type}

namespace MeasFreeCircuit

/-- The configurations of the bits and of the output register of a circuit. -/
abbrev Cfg (C : MeasFreeCircuit Out) : Type :=
  (C.Q → Bool) × (C.K → Bool)

/-- The initial configuration: all bits and all cells `0`. -/
def cfgInit (C : MeasFreeCircuit Out) : C.Cfg :=
  (fun _ => false, fun _ => false)

/-- The configuration as a state of the classical model. -/
def toSt (C : MeasFreeCircuit Out) (s : C.Cfg) : St C.Q C.K :=
  ⟨s.1, s.2⟩

/-- **The transitions of a location under the fault path `Φ`**: the classical action of the
location, or, when its label is in `Φ`, arbitrary values on its bits (and its cell). -/
def FaultRel (C : MeasFreeCircuit Out) (Φ : Finset C.L) (x : C.L × MInstr C.Q C.K) (s s' : C.Cfg) :
    Prop :=
  ∃ o : Option MFault, (x.1 ∉ Φ → o = none) ∧ C.toSt s' = x.2.apply o (C.toSt s)

/-- **A realization with CP faults confined to `Φ`** of a measurement-free bit circuit read as
a quantum circuit: an environment `E` in the state `ρ`, and at every location a
trace-preserving family of Kraus operators on the configurations and the environment whose
blocks between configurations vanish outside the transitions `FaultRel` of the location. So a
location outside `Φ` moves every configuration as the classical gate does, with any operator
on the environment for each configuration, and a location of `Φ` is arbitrary on its qubits
and the environment. -/
structure CPReal (C : MeasFreeCircuit Out) [Fintype C.K] (Φ : Finset C.L) : Type 1 where
  /-- The environment. -/
  E : Type
  [fintypeE : Fintype E]
  [decEqE : DecidableEq E]
  /-- The initial state of the environment. -/
  ρ : Matrix E E ℂ
  posSemidef : ρ.PosSemidef
  trace_eq : ρ.trace = 1
  /-- The labels of the Kraus operators. -/
  I : Type
  [fintypeI : Fintype I]
  /-- The Kraus operators of the locations. -/
  op : C.L → I → Op C.Cfg E
  tp : ∀ l, ∑ k, (op l k)ᴴ * op l k = 1
  along : ∀ x ∈ C.prog, ∀ k, Along (C.FaultRel Φ x) (op x.1 k)

attribute [instance] CPReal.fintypeE CPReal.decEqE CPReal.fintypeI

namespace CPReal

variable {C : MeasFreeCircuit Out} [Fintype C.K] {Φ : Finset C.L}

/-- The final state of the qubits and the environment. -/
noncomputable def state (r : C.CPReal Φ) : Op C.Cfg r.E :=
  evolve (fun x : C.L × MInstr C.Q C.K => r.op x.1) C.prog (initState C.cfgInit r.ρ)

/-- **The outcome distribution**: the cells of the output register are measured at the end and
the readout of the circuit is applied. -/
noncomputable def out [DecidableEq Out] (r : C.CPReal Φ) (o : Out) : ℝ :=
  ∑ s : C.Cfg, if C.readout s.2 = o then marg r.state s else 0

end CPReal

/-- A transition that changes only the bits of a location and the cell it writes is a
transition of the faulty location: a Kraus operator acting on the qubits of a faulty location
and the environment is admissible. -/
theorem faultRel_of_agree (C : MeasFreeCircuit Out) {Φ : Finset C.L} {x : C.L × MInstr C.Q C.K}
    (hx : x.1 ∈ Φ) {s s' : C.Cfg} (hQ : ∀ q, q ∉ x.2.supp → s'.1 q = s.1 q)
    (hK : ∀ c, (∀ q, x.2 ≠ .meas q c) → s'.2 c = s.2 c) : C.FaultRel Φ x s s' := by
  obtain ⟨l, ins⟩ := x
  simp only at hx hQ hK
  have hK' : (∀ q c, ins ≠ .meas q c) → s'.2 = s.2 := fun h => funext fun c => hK c (h · c)
  cases ins with
  | gate1 q f =>
    refine ⟨some (s'.1 q, false, false), fun h => absurd hx h, ?_⟩
    ext i
    · by_cases hi : i = q
      · subst hi; simp [toSt, MInstr.apply, MInstr.qfault]
      · simp [toSt, MInstr.apply, MInstr.qfault, hi, hQ i (by simp [MInstr.supp, hi])]
    · simp [toSt, MInstr.apply, MInstr.rfault, hK' fun _ _ => nofun]
  | gate2 a b hab g =>
    refine ⟨some (s'.1 a, s'.1 b, false), fun h => absurd hx h, ?_⟩
    ext i
    · by_cases hb : i = b
      · subst hb; simp [toSt, MInstr.apply, MInstr.qfault]
      · by_cases ha : i = a
        · subst ha; simp [toSt, MInstr.apply, MInstr.qfault, hb]
        · simp [toSt, MInstr.apply, MInstr.qfault, ha, hb,
            hQ i (by simp [MInstr.supp, ha, hb])]
    · simp [toSt, MInstr.apply, MInstr.rfault, hK' fun _ _ => nofun]
  | gate3 a b c hab hac hbc g =>
    refine ⟨some (s'.1 a, s'.1 b, s'.1 c), fun h => absurd hx h, ?_⟩
    ext i
    · by_cases hc : i = c
      · subst hc; simp [toSt, MInstr.apply, MInstr.qfault]
      · by_cases hb : i = b
        · subst hb; simp [toSt, MInstr.apply, MInstr.qfault, hc]
        · by_cases ha : i = a
          · subst ha; simp [toSt, MInstr.apply, MInstr.qfault, hb, hc]
          · simp [toSt, MInstr.apply, MInstr.qfault, ha, hb, hc,
              hQ i (by simp [MInstr.supp, ha, hb, hc])]
    · simp [toSt, MInstr.apply, MInstr.rfault, hK' fun _ _ => nofun]
  | meas q c =>
    refine ⟨some (s'.1 q, s'.2 c, false), fun h => absurd hx h, ?_⟩
    ext i
    · by_cases hi : i = q
      · subst hi; simp [toSt, MInstr.apply, MInstr.qfault]
      · simp [toSt, MInstr.apply, MInstr.qfault, hi, hQ i (by simp [MInstr.supp, hi])]
    · by_cases hi : i = c
      · subst hi; simp [toSt, MInstr.apply, MInstr.rfault]
      · simp [toSt, MInstr.apply, MInstr.rfault, hi, hK i (by simp [Ne.symm hi])]

/-- **Reachable configurations are final states of faulty runs**: along a list of locations
with distinct labels, a chain of transitions is the run of the classical fault model for a
choice of faulty values confined to `Φ`. -/
theorem exists_confined_of_reach (C : MeasFreeCircuit Out) (Φ : Finset C.L)
    {P : List (C.L × MInstr C.Q C.K)} (hP : (P.map Prod.fst).Nodup) {s s' : C.Cfg}
    (h : Reach (C.FaultRel Φ) P s s') :
    ∃ F : C.L → Option MFault, (∀ l, l ∉ Φ → F l = none) ∧
      mrun P F (C.toSt s) = C.toSt s' := by
  induction P generalizing s with
  | nil => exact ⟨fun _ => none, fun _ _ => rfl, congrArg C.toSt (h : s' = s).symm⟩
  | cons x P ih =>
    obtain ⟨u, ⟨o, ho, hu⟩, hr⟩ := h
    rw [List.map_cons, List.nodup_cons] at hP
    obtain ⟨F, hF, hrun⟩ := ih hP.2 hr
    refine ⟨Function.update F x.1 o, fun l hl => ?_, ?_⟩
    · by_cases hlx : l = x.1
      · subst hlx; simpa using ho hl
      · simpa [hlx] using hF l hl
    · rw [mrun_cons, Function.update_self, ← hu, ← hrun]
      refine mrun_congr (fun y hy => ?_) _
      have : y.1 ≠ x.1 := fun he => hP.1 (he ▸ List.mem_map_of_mem hy)
      simp [this]

namespace CPReal

variable {C : MeasFreeCircuit Out} [Fintype C.K] {Φ : Finset C.L} [DecidableEq Out]

omit [DecidableEq Out] in
/-- **The support of the final state**: a configuration that is not the final state of a run of
the classical fault model with faulty values confined to `Φ` has weight zero. -/
theorem marg_state_eq_zero (r : C.CPReal Φ) {s : C.Cfg}
    (h : ∀ F : C.L → Option MFault, C.Confined Φ F → C.final F ≠ C.toSt s) :
    marg r.state s = 0 := by
  refine marg_eq_zero (suppOn_evolve (fun x hx k => r.along x hx k) (suppOn_initState _ _)) ?_
  rintro ⟨s₀, hs₀, hr⟩
  rw [Set.mem_singleton_iff] at hs₀
  subst hs₀
  obtain ⟨F, hF, hrun⟩ := exists_confined_of_reach C Φ C.nodup hr
  exact h F hF hrun

omit [DecidableEq Out] in
/-- The final state is positive semidefinite. -/
theorem posSemidef_state (r : C.CPReal Φ) : r.state.PosSemidef :=
  posSemidef_evolve _ _ (posSemidef_initState _ r.posSemidef)

omit [DecidableEq Out] in
/-- The weights of the configurations in the final state sum to one. -/
theorem sum_marg_state (r : C.CPReal Φ) : ∑ s, marg r.state s = 1 := by
  rw [sum_marg, state, trace_evolve (op := fun x : C.L × MInstr C.Q C.K => r.op x.1)
    (P := C.prog) (fun x _ => r.tp x.1), trace_initState, r.trace_eq, Complex.one_re]

/-- **The outcomes of a realization with CP faults are outcomes of the classical fault model**:
an outcome that no run with faulty values confined to `Φ` produces has probability zero. -/
theorem out_eq_zero (r : C.CPReal Φ) {o : Out}
    (h : ∀ F : C.L → Option MFault, C.Confined Φ F → C.outcome F ≠ o) : r.out o = 0 := by
  refine sum_eq_zero fun s _ => ?_
  split_ifs with hs
  · refine r.marg_state_eq_zero fun F hF he => h F hF ?_
    change C.readout (C.final F).r = o
    rw [he]
    exact hs
  · rfl

/-- The outcome distribution is a probability distribution. -/
theorem isProbDist_out [Fintype Out] (r : C.CPReal Φ) : IsProbDist r.out where
  nonneg o := sum_nonneg fun s _ => by
    split_ifs
    · exact marg_nonneg r.posSemidef_state s
    · exact le_rfl
  sum_eq_one := by
    unfold out
    rw [sum_comm]
    simp only [sum_ite_eq, mem_univ, ite_true]
    exact r.sum_marg_state

/-- Without faults the outcome is the ideal outcome. -/
theorem out_of_empty (r : C.CPReal ∅) :
    r.out = pointDistOn (C.outcome fun _ => none) := by
  funext o
  have hterm : ∀ s : C.Cfg, (if C.readout s.2 = o then marg r.state s else 0) =
      if o = C.outcome (fun _ => none) then marg r.state s else 0 := by
    intro s
    by_cases hs : C.toSt s = C.final fun _ => none
    · have : C.readout s.2 = C.outcome fun _ => none := by
        change C.readout (C.toSt s).r = _
        rw [hs]
        rfl
      rw [this]
      exact if_congr eq_comm rfl rfl
    · have hF : ∀ F : C.L → Option MFault, C.Confined ∅ F → F = fun _ => none :=
        fun F hF => funext fun l => hF l (notMem_empty l)
      rw [r.marg_state_eq_zero fun F hF' he => hs ((hF F hF') ▸ he).symm, ite_self, ite_self]
  rw [out, sum_congr rfl fun s _ => hterm s, pointDistOn]
  split_ifs
  · exact r.sum_marg_state
  · exact sum_const_zero

end CPReal

/-- Realizations exist for every fault path. -/
theorem nonempty_cpReal (C : MeasFreeCircuit Out) [Fintype C.K] (Φ : Finset C.L) :
    Nonempty (C.CPReal Φ) := by
  choose y hy hyl using fun l => List.mem_map.mp (C.complete l)
  let act : C.L → C.Cfg → C.Cfg := fun l k =>
    (((y l).2.apply none (C.toSt k)).x, ((y l).2.apply none (C.toSt k)).r)
  refine ⟨{
    E := Unit
    ρ := 1
    posSemidef := PosSemidef.one
    trace_eq := by simp
    I := C.Cfg
    op := fun l k => Matrix.single (act l k, ()) (k, ()) 1
    tp := ?_
    along := ?_ }⟩
  · intro l
    simp only [conjTranspose_single, star_one, single_mul_single_same, mul_one]
    ext ⟨a, ⟨⟩⟩ ⟨b, ⟨⟩⟩
    simp only [Matrix.sum_apply, Matrix.single_apply, Prod.mk.injEq, and_true, sum_boole,
      Matrix.one_apply]
    split_ifs with hab
    · subst hab
      simp [filter_eq']
    · simp only [Nat.cast_eq_zero, card_eq_zero, filter_eq_empty_iff]
      rintro x - ⟨rfl, rfl⟩
      exact hab rfl
  · intro x hx k s s' e e' hne
    have hyx : y x.1 = x := List.inj_on_of_nodup_map C.nodup (hy x.1) hx (hyl x.1)
    rw [Matrix.single_apply] at hne
    split_ifs at hne with hh
    · obtain ⟨hs', hs⟩ := hh
      rw [Prod.mk.injEq] at hs hs'
      rw [← hs'.1, ← hs.1]
      refine ⟨none, fun _ => rfl, ?_⟩
      simp only [act, hyx]
      rfl
    · exact absurd rfl hne

end MeasFreeCircuit

variable [Fintype Out] [DecidableEq Out]

/-- **A measurement-free bit circuit as a quantum circuit under CP faults**: the realizations
confined to `Φ` are those of `MeasFreeCircuit.CPReal`. -/
noncomputable def cpNoisy (C : MeasFreeCircuit Out) [Fintype C.K] :
    NoisyCircuit.{0, 0, 1} C.L Out where
  Real Φ := C.CPReal Φ
  out r := r.out
  ideal := (noisy C).ideal
  isProbDist_out r := r.isProbDist_out
  isProbDist_ideal := (noisy C).isProbDist_ideal
  out_empty r := r.out_of_empty

/-- **Adversarial noise with CP faults is adversarial noise of the classical fault model**, with
the same outcome distribution and the same rates (Section 15.3.1: phase errors and coherence of
the classical data do not matter). -/
theorem exists_advNoise_of_cp (C : MeasFreeCircuit Out) [Fintype C.K] {I : Type} [Fintype I]
    (ν : AdvNoise (cpNoisy C) I) :
    ∃ ν' : AdvNoise (noisy C) (I × Out), ν'.out = ν.out ∧ ν'.rate = ν.rate := by
  let R : ∀ i, C.CPReal (ν.path i) := ν.real
  have hex : ∀ p : I × Out, ∃ F : {F : C.L → Option MFault // C.Confined (ν.path p.1) F},
      (R p.1).out p.2 ≠ 0 → C.outcome F.val = p.2 := by
    intro p
    by_cases h : ∃ F, C.Confined (ν.path p.1) F ∧ C.outcome F = p.2
    · obtain ⟨F, hF, ho⟩ := h
      exact ⟨⟨F, hF⟩, fun _ => ho⟩
    · refine ⟨⟨fun _ => none, fun _ _ => rfl⟩, fun hne => absurd ?_ hne⟩
      exact (R p.1).out_eq_zero fun F hF ho => h ⟨F, hF, ho⟩
  choose G hG using hex
  have hsum : ∀ i, ∑ o, ν.w i * (R i).out o = ν.w i := fun i => by
    rw [← mul_sum, (R i).isProbDist_out.sum_eq_one, mul_one]
  refine ⟨{
    w := fun p => ν.w p.1 * (R p.1).out p.2
    w_nonneg := fun p => mul_nonneg (ν.w_nonneg _) ((R p.1).isProbDist_out.nonneg _)
    w_sum := by rw [Fintype.sum_prod_type, sum_congr rfl fun i _ => hsum i, ν.w_sum]
    path := fun p => ν.path p.1
    real := G
    rate := ν.rate
    sum_superset_le := fun S => ?_ }, ?_, rfl⟩
  · refine le_of_eq_of_le ?_ (ν.sum_superset_le S)
    rw [sum_filter, sum_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    split_ifs
    · exact hsum i
    · exact sum_const_zero
  · funext x
    change ∑ p : I × Out, ν.w p.1 * (R p.1).out p.2 *
        pointDistOn (C.outcome (G p).val) x = ∑ i, ν.w i * (R i).out x
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    have hterm : ∀ o, ν.w i * (R i).out o * pointDistOn (C.outcome (G (i, o)).val) x =
        if x = o then ν.w i * (R i).out o else 0 := fun o => by
      by_cases ho : (R i).out o = 0
      · simp [ho]
      · rw [hG (i, o) ho, pointDistOn, mul_ite, mul_one, mul_zero]
    rw [sum_congr rfl fun o _ => hterm o, sum_ite_eq, ite_eq_left (mem_univ x)]

/-- The output register of every level of the tower is finite. -/
@[instance_reducible]
noncomputable def towerFintypeK (C : MeasFreeCircuit Out) [Fintype C.K] : ∀ l, Fintype (tower C l).K
  | 0 => inferInstanceAs (Fintype C.K)
  | l + 1 => @instFintypeProd _ _ (towerFintypeK C l) _

/-- The level `l` of the tower of a measurement-free bit circuit as a quantum circuit under CP
faults. -/
noncomputable def cpTower (C : MeasFreeCircuit Out) [Fintype C.K] (l : ℕ) :
    NoisyCircuit.{0, 0, 1} (tower C l).L Out :=
  @cpNoisy Out _ _ (tower C l) (towerFintypeK C l)

/-- **The threshold theorem for classical processing without measurement, with CP faults**
(Gottesman, Section 15.3.1 with Theorem 14.7). Let `C` be a measurement-free bit circuit with
`T` locations and `p ≤ 1 / 16653`. Read the level `l` of its tower (3-bit repetition code,
coherent majority error correction, bounded gates) as a quantum circuit: under every
adversarial noise of rate at most `p` whose faulty locations are arbitrary CP maps on their
qubits and a shared environment, and whose other locations act classically on the
configurations with arbitrary phases, the distribution of the final readout is within
`T * p_th * (p / p_th) ^ (2 ^ l)` of the ideal outcome of `C`. -/
theorem tower_statDist_le_cp (C : MeasFreeCircuit Out) [Fintype C.K] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold) (l : ℕ) {I : Type} [Fintype I] (ν : AdvNoise (cpTower C l) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (noisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * (p / towerThreshold) ^ ((1 + 1) ^ l)) := by
  obtain ⟨ν', ho, hr⟩ := @exists_advNoise_of_cp Out _ _ (tower C l) (towerFintypeK C l) I _ ν
  exact le_of_eq_of_le (congrArg (fun d => statDist d _) ho.symm)
    (tower_statDist_le C hp0 hp l ν' fun L => by rw [hr]; exact hν L)

/-- **Theorem 10.4 for classical processing without measurement, with CP faults**: every rate
below `1 / 16653` is tolerated by the tower. -/
theorem cpTower_toleratesRate (C : MeasFreeCircuit Out) [Fintype C.K] {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < towerThreshold) {I : Type} [Fintype I] :
    ToleratesRate (Loc := fun k => (tower C k).L) I (fun k => cpTower C k) p := by
  intro ε hε
  obtain ⟨l₀, h⟩ := tower_toleratesRate (I := I × Out) C hp0 hp ε hε
  refine ⟨l₀, fun l hl ν hν => ?_⟩
  obtain ⟨ν', ho, hr⟩ := @exists_advNoise_of_cp Out _ _ (tower C l) (towerFintypeK C l) I _ ν
  exact le_of_eq_of_le (congrArg (fun d => statDist d _) ho.symm)
    (h l hl ν' fun L => by rw [hr]; exact hν L)

end MFTower
