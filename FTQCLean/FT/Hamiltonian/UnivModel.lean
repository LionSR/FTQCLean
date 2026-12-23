/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicModel
import FTQCLean.FT.Hamiltonian.WaitModel
import FTQCLean.FT.Hamiltonian.UnivTower

/-!
# The Hamiltonian model with feed-forward on the scheduled tower with injected magic states

`QHam.exists_ffHamModel` builds a Hamiltonian model with feed-forward with one location per time
step, in which a waiting qubit is not coupled to the bath. This file builds the model of
Definition 15.2 on the levels of the tower `QHam.jlevelW` with their constructed schedules: the
locations of a time step are performed in parallel, and at every time the coupling is the sum
of the given couplings of the qubits that are alive during the step, each of which is acted on
by a location of the step.

## Main statements

* `QHam.exists_ffHamModel_fillW`: the model of a scheduled level filled with waits.
* `QHam.exists_ffHamModelW`: the model of the level `n` of the tower with its schedule.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308); Section 13.2 for the corrections that depend on
measurement outcomes.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

omit [Fintype R] [DecidableEq R] in
/-- **A Hamiltonian model of the circuit of a good level gives a model with feed-forward** with
the same schedule, bath and coupling, when the rank of the owner of a location is a monotone
function of its time step: the term of a location on a logical record is an ideal generator of
the location in the circuit of the record cut to the decisions before the location. -/
theorem exists_ffHamModel_of_hamModel {lv : ILevel A} (hg : IGood A lv) {r : ℕ}
    (M₀ : HamModel lv.B H r)
    (hrk : ∀ l l', A.rk (lv.own l) < A.rk (lv.own l') → M₀.time l < M₀.time l') :
    ∃ M : FFHamModel lv H r, M.steps = M₀.steps ∧ M.time = M₀.time ∧ M.HB = M₀.HB ∧
      M.hSB = M₀.hSB ∧ M.cloc = M₀.cloc := by
  choose k hkH hkloc hkid using fun (κ : A.C.L → Bool) (l : lv.B.L) =>
    exists_ideal_generator (H := H) (lv.slice κ) (lv.B.prog[seqTime lv.B l]'(seqTime_lt lv.B l))
  have htr : ∀ κ (l : lv.B.L), ∀ i, A.rk i < A.rk (lv.own l) → κ i = QFF.trunc lv l κ i :=
    fun κ l i hi => (QFF.trunc_apply_of_lt lv l κ hi).symm
  exact ⟨{
    steps := M₀.steps
    one_le_steps := M₀.one_le_steps
    time := M₀.time
    time_lt := M₀.time_lt
    time_sorted := M₀.time_sorted
    disjoint := M₀.disjoint
    time_rank := hrk
    k := fun κ l _ => k (QFF.trunc lv l κ) l
    k_isHermitian := fun κ l _ => hkH (QFF.trunc lv l κ) l
    k_continuousOn := fun _ _ => continuousOn_const
    k_local := fun κ x hx _ => by
      have h := hkloc (QFF.trunc lv x.1 κ) x.1
      rwa [getElem_seqTime lv.B hx] at h
    k_ideal := fun κ x hx Ψ hΨ => by
      rcases subsingleton_or_nontrivial H with hH | hH
      · ext p
        exact Subsingleton.elim _ _
      rw [timeOrderedExp_const _ zero_le_one]
      have h := hkid (QFF.trunc lv x.1 κ) x.1
      rw [getElem_seqTime lv.B hx] at h
      have hf := hg.flags κ (QFF.trunc lv x.1 κ) x.1 (htr κ x.1)
      have hid : idealK (lv.slice κ) x = idealK (lv.slice (QFF.trunc lv x.1 κ)) x := by
        funext b
        simp only [idealK, hf.1, hf.2]
      rw [hid]
      exact h Ψ hΨ
    k_causal := fun κ κ' l h => by
      have e : QFF.trunc lv l κ = QFF.trunc lv l κ' := by
        funext i
        unfold QFF.trunc
        split_ifs with hi
        · exact h i hi
        · rfl
      change (fun _ : ℝ => k (QFF.trunc lv l κ) l) = fun _ => k (QFF.trunc lv l κ') l
      rw [e]
    HB := M₀.HB
    HB_isSelfAdjoint := M₀.HB_isSelfAdjoint
    HB_mem := M₀.HB_mem
    HB_stepwise := M₀.HB_stepwise
    hSB := M₀.hSB
    hSB_isSelfAdjoint := M₀.hSB_isSelfAdjoint
    hSB_stepwise := M₀.hSB_stepwise
    cloc := M₀.cloc
    cloc_some := M₀.cloc_some
    cloc_none := M₀.cloc_none }, rfl, rfl, rfl, rfl, rfl⟩

open scoped Classical in
/-- **The Hamiltonian model with feed-forward of a scheduled level filled with waits.** Let a
level filled with waits along a schedule `τ` be good, with the rank of the owner of a location a
monotone function of its time step. For any continuous self-adjoint Hamiltonian `HB` of the bath
and any continuous self-adjoint coupling `g q` of each qubit `q` to the bath of norm at most
`η`, there is a Hamiltonian model with feed-forward of the filled level with its schedule, the
bath `HB`, coupling terms of norm at most `η`, at most two of them at every location, whose sum
at every time is the sum of the `g q` over the qubits on which a location acts during the
step. -/
theorem exists_ffHamModel_fillW (lv : JLevel A R) (τ : lv.B.L → ℕ)
    (hg : LateMagic.JGood A (lv.fillW τ))
    (hτ : IsSched lv.B.prog τ)
    (hrk : ∀ l l' : (lv.fillW τ).B.L, A.rk ((lv.fillW τ).own l) < A.rk ((lv.fillW τ).own l') →
      wtime lv.B.prog τ l < wtime lv.B.prog τ l')
    {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    (HB : ℝ → CoherentTower.Op (Cfg (lv.fillW τ).B.L (lv.fillW τ).B.Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (lv.fillW τ).B.L H (∅ : Finset (lv.fillW τ).B.Q))
    (hBc : Continuous HB)
    (g : (lv.fillW τ).B.Q → ℝ → CoherentTower.Op (Cfg (lv.fillW τ).B.L (lv.fillW τ).B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (lv.fillW τ).B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ Mh : FFHamModel ((lv.fillW τ).toI σ) H (Fintype.card (lv.fillW τ).B.Q - 1),
      Mh.steps = wsteps τ ∧ Mh.time = wtime lv.B.prog τ ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with Busy (lv.fillW τ).B.prog (wtime lv.B.prog τ) j q, g q (j + s) := by
  obtain ⟨M₀, hst, htime, hHB, hη', hcount, hsum⟩ :=
    exists_hamModel_wfill lv.B τ hτ HB hB hBm hBc g hgs hgm hgc hη hgη
  obtain ⟨M, h1, h2, h3, h4, h5⟩ := exists_ffHamModel_of_hamModel (hg.igood hσ) M₀
    (fun l l' h => by rw [htime]; exact hrk l l' h)
  refine ⟨M, h1.trans hst, h2.trans htime, h3.trans hHB, ?_, ?_, ?_⟩
  · rw [h1, h4]
    exact hη'
  · rw [h1, h5]
    exact hcount
  · rw [h1, h4]
    exact hsum

open scoped Classical in
/-- **The Hamiltonian model of Definition 15.2 on the scheduled tower with magic states.** For
any continuous self-adjoint Hamiltonian `HB` of the bath and any continuous self-adjoint
coupling `g q` of each qubit `q` to the bath of norm at most `η`, there is a Hamiltonian model
with feed-forward of the level `n` with its constructed schedule and the bath `HB`, with
coupling terms of norm at most `η`, at most two of them at every location, whose sum at every
time is the sum of the `g q` over the qubits that are alive during the step: every qubit
between its first and its last location is coupled to the bath at all times. -/
theorem exists_ffHamModelW (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) (n : ℕ)
    (HB : ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H)
    (hB : ∀ s, IsSelfAdjoint (HB s))
    (hBm : ∀ s, HB s ∈ qloc (jlevelW M n).B.L H (∅ : Finset (jlevelW M n).B.Q))
    (hBc : Continuous HB)
    (g : (jlevelW M n).B.Q → ℝ → CoherentTower.Op (Cfg (jlevelW M n).B.L (jlevelW M n).B.Q) H)
    (hgs : ∀ q s, IsSelfAdjoint (g q s)) (hgm : ∀ q s, g q s ∈ qloc (jlevelW M n).B.L H {q})
    (hgc : ∀ q, Continuous (g q)) {η : ℝ} (hη : 0 ≤ η) (hgη : ∀ q s, ‖g q s‖ ≤ η) :
    ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with Alive (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
  have h : ∃ Mh : FFHamModel ((jlevelW M n).toI σ) H (Fintype.card (jlevelW M n).B.Q - 1),
      Mh.time = jtimeW M n ∧ Mh.HB = HB ∧
      (∀ a, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a s‖ ≤ η) ∧
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) ∧
      ∀ j < Mh.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, Mh.hSB a (j + s) =
        ∑ q with Busy (jlevelW M n).B.prog (jtimeW M n) j q, g q (j + s) := by
    cases n with
    | zero =>
      exact (exists_ffHamModel_fillW (jlevel0 M) (seqTime (jlevel0 M).B) (jgood_levelW M 0).toLate
        (isSched_seqTime _) (rank_jtimeW M 0) hσ HB hB hBm hBc g hgs hgm hgc hη hgη).imp
        fun _ h => h.2
    | succ n =>
      exact (exists_ffHamModel_fillW (jlevelW M n).next ((jlevelW M n).injTime (jtimeW M n))
        (jgood_levelW M (n + 1)).toLate (isSched_injTime M n) (rank_jtimeW M (n + 1)) hσ HB hB hBm
        hBc g hgs hgm hgc hη hgη).imp fun _ h => h.2
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Mh, h1, h2, h3, h4, fun j hj s hs => (h5 j hj s hs).trans ?_⟩
  refine sum_congr (filter_congr fun q _ => ⟨fun ⟨x, hx, hxj, hq⟩ => ?_, fun ha =>
    isFull_jtimeW M n j q ha⟩) fun _ _ => rfl
  exact ⟨⟨x, hx, hq, hxj.le⟩, ⟨x, hx, hq, hxj.ge⟩⟩

end QHam
