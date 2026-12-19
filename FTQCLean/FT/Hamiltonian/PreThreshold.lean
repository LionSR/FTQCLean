/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitThreshold
import FTQCLean.FT.Hamiltonian.PreModel
import FTQCLean.FT.Hamiltonian.PreStab

/-!
# Theorem 15.5 in the Hamiltonian model, with the qubits coupled before their preparation

Theorem 15.5 for Clifford circuits in the Hamiltonian model of Definition 15.2, as in
`FTQCLean.FT.Hamiltonian.WaitThreshold`, with a weaker restriction on the coupling: every qubit
is coupled to the bath from time `0`, before its first location (its preparation), to the step
of its last location. The simulation is the tower `QHam.towerW` with its prewaits
(`QHam.pfill`); the threshold, the levels and the bounds on the number of locations of the tower
are those of the theorems of `FTQCLean.FT.Hamiltonian.WaitThreshold`.

The proof: the fault paths of the circuit with its prewaits are grouped by their part in the
tower (`QHam.preW`); a fault path is good when its part in the tower is good, whatever its
prewaits. The Gram form of Lemma 15.7 on good fault paths comes from the spacetime stabilizers
of the tower carried to the prewaits (`QHam.stab_pfill`) and from the records of the tower,
which faults at the prewaits do not change (`QHam.recDist_pfill`), through
`QHam.gram_of_stab_of_support`; the bad part is bounded by `QHam.norm_sum_cbadW_ne_le` for the
grouped weight, locally bounded with the rates of the locations of the tower alone
(`QHam.isLocallyBounded_preW`).

**Remaining restriction: no coupling after the last location.** A qubit is not coupled to the
bath after its last location, typically a measurement. This cannot be removed by the present
proof: a bath acting on a measured qubit without a fault being counted can read the logical
outcome from the measured block and change its later couplings with it, and the good fault
paths then reproduce the ideal distribution only up to a factor that depends on the outcome
(see the module docstring of `FTQCLean.FT.Hamiltonian.UnivThreshold`).

## Main definitions

* `QHam.HamSimulatesPre`: a scheduled circuit with its prewaits simulates a distribution under
  every Hamiltonian model in which every qubit is coupled from time `0` to its last location.

## Main statements

* `QHam.gram_pfill`: Lemma 15.7 in Gram form carries over to the prewaits.
* `QHam.statDist_ptowerW_le_of_hamModel`: the bound at every level.
* `QHam.exists_level_statDist_towerW_pre`, `QHam.exists_level_polylog_statDist_towerW_pre`,
  `QHam.exists_level_statDist_clifford_hamiltonian_pre`: Theorem 15.5.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The readout of the circuit with its prewaits reads the register of the cells of `D`. -/
theorem readQ_pfill (D : STower.Circuit Out) (σ : D.L → ℕ) (T : Set D.Q)
    (p : Cfg (pfill D σ T).L (pfill D σ T).Q) :
    readQ (pfill D σ T) p = D.readout fun l => regRec (pfill D σ T).prog p.1 (Sum.inl l) := rfl

/-- **Lemma 15.7 in Gram form carries over to the prewaits.** Let `D` be a scheduled circuit
whose locations act on prepared qubits, `good` a property of its fault paths and `dec` a decoder
of its records to those of `C` such that, for good fault paths, the periods of the ideal records
of `C` are decoded record shifts of spacetime stabilizers of `D` avoiding them, and Pauli faults
on a good fault path give, after `dec`, the ideal records of `C`. Then for any two fault paths
of the circuit with its prewaits whose parts in `D` are good, the Gram form of their fault runs
on the decoded records is proportional to the ideal record distribution of `C`. -/
theorem gram_pfill {Out' : Type} (C : STower.Circuit Out) (D : STower.Circuit Out')
    (σ : D.L → ℕ) (T : Set D.Q) (hσ : IsSched D.prog σ) (hD : PrepFirstH D.gates ∅ D.prog)
    (good : Finset D.L → Prop) (dec : (D.L → Bool) → C.L → Bool)
    (hstab : ∀ Φ Φ', good Φ → good Φ' → ∀ t, IsPeriod (C.recDist 0) t →
      ∃ V, Stab D (Φ ∪ Φ') V ∧ ∀ r, dec (r + regRec D.prog V.flip) = dec r + t)
    (hpush : ∀ Φ, good Φ → ∀ F : D.L → Fault, (∀ l, l ∉ Φ → F l = 0) → ∀ r : C.L → Bool,
      ∑ ρ, (if dec ρ = r then D.recDist F ρ else 0) = C.recDist 0 r)
    {Φ Φ' : Finset (pfill D σ T).L} (hΦ : good Φ.toLeft) (hΦ' : good Φ'.toLeft)
    {M M' : (pfill D σ T).L → Bool → Matrix ((pfill D σ T).Q → F2) ((pfill D σ T).Q → F2) ℂ}
    (hM : M ∈ Frames (pfill D σ T) Φ) (hM' : M' ∈ Frames (pfill D σ T) Φ') :
    ∃ c : ℂ, ∀ r : C.L → Bool,
      gramQ (fun p : Cfg (pfill D σ T).L (pfill D σ T).Q =>
          dec fun l => regRec (pfill D σ T).prog p.1 (Sum.inl l))
        (runC (pfill D σ T).prog M) (runC (pfill D σ T).prog M') r = c * C.recDist 0 r := by
  refine gram_of_stab_of_support C (pfill D σ T) (fun Φ => good Φ.toLeft)
    (fun ρ => dec fun l => ρ (Sum.inl l)) (fun Φ Φ' h h' t ht => ?_)
    (fun Φ h N hN p hp => ?_) hΦ hΦ' hM hM'
  · obtain ⟨V, hV, hdec⟩ := hstab _ _ h h' t ht
    obtain ⟨V', hV', hfl⟩ := stab_pfill D σ T hσ hD hV (Φ ∪ Φ') toLeft_union.subset
    refine ⟨V', hV', fun r => ?_⟩
    have e : (fun l => (r + regRec (pfill D σ T).prog V'.flip) (Sum.inl l)) =
        (fun l => r (Sum.inl l)) + regRec D.prog V.flip :=
      funext fun l => congrArg (r (Sum.inl l) + ·) (hfl l)
    exact (congrArg dec e).trans (hdec _)
  · obtain ⟨F, hF, hpos⟩ := exists_recDist_pos_of_runC_ne_zero (pfill D σ T) hN hp
    set ρ₀ := regRec (pfill D σ T).prog p.1
    have h1 : 0 < D.recDist (fun l => F (Sum.inl l)) fun l => ρ₀ (Sum.inl l) := by
      rw [← recDist_pfill D σ T hσ (Set.empty_subset T) hD F]
      refine hpos.trans_le ((le_of_eq (ite_eq_left rfl).symm).trans (single_le_sum (f := fun ρ =>
        if (fun l => ρ (Sum.inl l)) = fun l => ρ₀ (Sum.inl l) then
          (pfill D σ T).recDist F ρ else 0) (fun ρ _ => ?_) (mem_univ ρ₀)))
      split_ifs
      · exact (pfill D σ T).recDist_nonneg F ρ
      · exact le_rfl
    rw [← hpush _ h _ (fun l hl => hF _ (mt mem_toLeft.mpr hl))]
    refine h1.trans_le ((le_of_eq (ite_eq_left rfl).symm).trans (single_le_sum (f := fun ρ =>
      if dec ρ = dec fun l => ρ₀ (Sum.inl l) then
        D.recDist (fun l => F (Sum.inl l)) ρ else 0) (fun ρ _ => ?_) (mem_univ _)))
    split_ifs
    · exact D.recDist_nonneg _ ρ
    · exact le_rfl

/-- **Lemma 15.7 in Gram form for the tower with its prewaits**: for any two fault runs of the
level-`L` circuit with its prewaits on fault paths whose parts in the tower have empty level-`0`
fault paths, the Gram form on the outcome `o` is proportional to the ideal Born probability of
`o` in `C`. -/
theorem gramDecodes_ptowerW [DecidableEq Out] (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (L : ℕ)
    {Φ Φ' : Finset (pfill (towerW C τ L) (timeW C τ L) ∅).L}
    (hΦ : cbadW C τ L Φ.toLeft = ∅) (hΦ' : cbadW C τ L Φ'.toLeft = ∅)
    {M M' : (pfill (towerW C τ L) (timeW C τ L) ∅).L → Bool →
      Matrix ((towerW C τ L).Q → F2) ((towerW C τ L).Q → F2) ℂ}
    (hM : M ∈ Frames (pfill (towerW C τ L) (timeW C τ L) ∅) Φ)
    (hM' : M' ∈ Frames (pfill (towerW C τ L) (timeW C τ L) ∅) Φ') :
    ∃ c : ℂ, ∀ o, gramQ (readQ (pfill (towerW C τ L) (timeW C τ L) ∅))
      (runC (pfill (towerW C τ L) (timeW C τ L) ∅).prog M)
      (runC (pfill (towerW C τ L) (timeW C τ L) ∅).prog M') o = c * C.bornLaw 0 o := by
  obtain ⟨c, hc⟩ := gram_pfill C (towerW C τ L) (timeW C τ L) ∅ (isSched_towerW C τ hτ L)
    (prepFirstH_towerW C τ hτ hC L) (fun Φ => cbadW C τ L Φ = ∅) (decW C τ L)
    (fun Φ Φ' h h' => exists_stab_towerW C τ hC hτ L Φ Φ' h h')
    (fun Φ h F hF r => push_recDist_of_cbadW_eq_empty C τ hC hτ L Φ F hF h r) hΦ hΦ' hM hM'
  refine ⟨c, fun o => ?_⟩
  have e : readQ (pfill (towerW C τ L) (timeW C τ L) ∅) = C.readout ∘
      fun p : Cfg (pfill (towerW C τ L) (timeW C τ L) ∅).L (towerW C τ L).Q =>
        decW C τ L fun l => regRec (pfill (towerW C τ L) (timeW C τ L) ∅).prog p.1 (Sum.inl l) :=
    funext fun p => readout_towerW C τ L _
  have hb : c * (C.bornLaw 0 o : ℂ) = ∑ r, if C.readout r = o then c * C.recDist 0 r else 0 := by
    rw [STower.Circuit.bornLaw, Complex.ofReal_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    split_ifs <;> simp
  refine (congrArg (fun g => gramQ g (runC _ M) (runC _ M') o) e).trans
    ((gramQ_comp _ C.readout _ _ o).trans ((sum_congr rfl fun r _ => ?_).trans hb.symm))
  split_ifs
  · exact hc r
  · rfl

/-- **Theorem 15.5 in the Hamiltonian model as a statistical distance, at every level of the
tower with its prewaits.** For a Hamiltonian model of the level-`L` circuit with its prewaits
with coupling terms of norm at most `η`, at most `m` of them at each location of the tower (any
number at the prewaits), and `m η ≤ 1 / c`, `c = QHam.cohW`, the outcome distribution from a
normalized bath state is within statistical distance `ε (2 + 3 ε)` of the ideal one,
`ε = (1 + p_L) ^ T - 1`, `p_L = (c m η) ^ (2 ^ L) / c`. -/
theorem statDist_ptowerW_le_of_hamModel [Fintype Out] [DecidableEq Out] (C : STower.Circuit Out)
    (τ : C.L → ℕ) (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) (L : ℕ) {r : ℕ}
    (M : HamModel (pfill (towerW C τ L) (timeW C τ L) ∅) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some (Sum.inl l)) ≤ m) (hth : m * η ≤ 1 / cohW)
    (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    statDist (outDistQ (readQ (pfill (towerW C τ L) (timeW C τ L) ∅))
        (M.evolution (initVec _ _ h₀))) (C.bornLaw 0) ≤
      ((1 + NonMarkovianLevel.towerRate cohW 1 (m * η) L) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohW 1 (m * η) L) ^ Fintype.card C.L - 1)) := by
  classical
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [Subsingleton.elim h₀ 0, norm_zero] at hn₀
    exact absurd hn₀ zero_ne_one
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  set ψ₀ := initVec (pfill (towerW C τ L) (timeW C τ L) ∅).L
    (pfill (towerW C τ L) (timeW C τ L) ∅).Q h₀ with hψ₀
  have hψ : ‖ψ₀‖ = 1 := by rw [hψ₀, norm_initVec, hn₀]
  have hW : IsLocallyBounded (fun Φ => M.W Φ ψ₀)
      fun l => locCount M.cloc M.steps (some l) * η := by
    intro S
    calc ‖∑ Φ with S ⊆ Φ, M.W Φ ψ₀‖ = ‖(∑ Φ with S ⊆ Φ, M.W Φ) ψ₀‖ := by
          rw [sum_apply]
      _ ≤ ‖∑ Φ with S ⊆ Φ, M.W Φ‖ * ‖ψ₀‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
          rw [hψ, mul_one]
          exact M.isLocallyBounded_W hη S
  have hW' : IsLocallyBounded (preW fun Φ : Finset ((towerW C τ L).L ⊕
      PCell (towerW C τ L).prog (timeW C τ L) ∅) => M.W Φ ψ₀) fun _ => (m : ℝ) * η := by
    intro S
    refine ((isLocallyBounded_preW hW) S).trans
      (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
    gcongr
    exact_mod_cast hm l
  have hB := norm_sum_cbadW_ne_le C τ hτ hfull (by positivity) hth L _ hW'
  rw [sum_preW _ fun Φ₀ => cbadW C τ L Φ₀ ≠ ∅] at hB
  have h := statDist_le_of_cover (pfill (towerW C τ L) (timeW C τ L) ∅) (C.isProbDist_bornLaw 0)
    (fun Φ => cbadW C τ L Φ.toLeft = ∅)
    (fun _ _ hΦ hΦ' _ hM _ hM' => gramDecodes_ptowerW C τ hC hτ L hΦ hΦ' hM hM') M.W ψ₀
    (fun Φ => M.W_mem_runSpan Φ h₀) (by rw [M.sum_W, M.norm_evolution, hψ])
    (ε := (1 + NonMarkovianLevel.towerRate cohW 1 (m * η) L) ^ Fintype.card C.L - 1)
    (by rw [sum_apply]; exact hB)
  rwa [M.sum_W] at h

section Simulates

variable [Fintype Out] [DecidableEq Out]

open scoped Classical in
variable (H) in
/-- **The circuit `D` with the schedule `σ` and its prewaits simulates the distribution `P`
within `ε` in the Hamiltonian model with coupling strength `η`, every qubit coupled from time
`0`** (Definition 15.2 with one coupling term per qubit). For every continuous self-adjoint
Hamiltonian `HB` of the bath and every continuous self-adjoint coupling `g q` of each qubit `q`
to the bath with `‖g q s‖ ≤ η`, there is a Hamiltonian model of `QHam.pfill D σ ∅` with its
schedule and the bath `HB`, in which the coupling at every time `j + s` is the sum of the `g q`
over the qubits `q` that are not done at the step `j` (`QHam.Done`): every qubit is coupled from
time `0`, before its preparation, to the step of its last location; and from every normalized
state of the bath the outcome distribution is within statistical distance `ε` of `P`.

Restricted relative to Definition 15.2: a qubit is not coupled after its last location (a
measurement, typically); see the module docstring for why. -/
def HamSimulatesPre (D : STower.Circuit Out) (σ : D.L → ℕ) (P : Out → ℝ) (η ε : ℝ) : Prop :=
  ∀ (HB : ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H),
    (∀ s, IsSelfAdjoint (HB s)) →
    (∀ s, HB s ∈ qloc (pfill D σ ∅).L H (∅ : Finset (pfill D σ ∅).Q)) → Continuous HB →
    ∀ (g : (pfill D σ ∅).Q → ℝ → CoherentTower.Op (Cfg (pfill D σ ∅).L (pfill D σ ∅).Q) H),
      (∀ q s, IsSelfAdjoint (g q s)) → (∀ q s, g q s ∈ qloc (pfill D σ ∅).L H {q}) →
      (∀ q, Continuous (g q)) → (∀ q s, ‖g q s‖ ≤ η) →
      ∃ M : HamModel (pfill D σ ∅) H (Fintype.card (pfill D σ ∅).Q - 1),
        M.time = ptime D.prog σ ∅ ∧ M.HB = HB ∧
        (∀ j < M.steps, ∀ s ∈ Set.Ico (0 : ℝ) 1, ∑ a, M.hSB a (j + s) =
          ∑ q with ¬ Done D.prog σ j q, g q (j + s)) ∧
        ∀ h₀ : H, ‖h₀‖ = 1 →
          statDist (outDistQ (readQ (pfill D σ ∅)) (M.evolution (initVec _ _ h₀))) P ≤ ε

/-- **The levels `k + 1` of the tower with its prewaits simulate the ideal distribution** within
the bound of `QHam.statDist_ptowerW_le_of_hamModel` for `m = 2`, the model being that of
`QHam.exists_hamModel_pfill`. -/
theorem hamSimulatesPre_towerW_succ (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hth : 2 * η ≤ 1 / cohW) (k : ℕ) {ε : ℝ}
    (hε : ((1 + NonMarkovianLevel.towerRate cohW 1 (2 * η) (k + 1)) ^ Fintype.card C.L - 1) *
        (2 + 3 * ((1 + NonMarkovianLevel.towerRate cohW 1 (2 * η) (k + 1)) ^
          Fintype.card C.L - 1)) ≤ ε) :
    HamSimulatesPre H (towerW C τ (k + 1)) (timeW C τ (k + 1)) (C.bornLaw 0) η ε := by
  intro HB hB hBm hBc g hg hgm hgc hgη
  obtain ⟨M, -, hMt, hMB, hMη, hMm, hMs⟩ := exists_hamModel_pfill (towerW C τ (k + 1))
    (timeW C τ (k + 1)) (isSched_towerW C τ hτ (k + 1)) (isFull_towerW C τ hfull (k + 1)) HB hB
    hBm hBc g hg hgm hgc hη hgη
  refine ⟨M, hMt, hMB, hMs, fun h₀ hn₀ => ?_⟩
  have h := statDist_ptowerW_le_of_hamModel C τ hC hτ hfull (k + 1) M hMη (fun l => hMm _)
    (by rw [Nat.cast_ofNat]; exact hth) h₀ hn₀
  rw [Nat.cast_ofNat] at h
  exact h.trans hε

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, the
threshold, every qubit coupled from time `0`.** Let `C` be a Clifford circuit whose locations
act on prepared qubits, with a schedule in which a location acts on every alive qubit at every
step. If `2 η < 1 / c`, `c = QHam.cohW = 135880934400000`, then for every `ε > 0`, from some
level on, the simulation `QHam.towerW` of `C` with its prewaits simulates the ideal outcome
distribution of `C` within statistical distance `ε`, for every bath and every coupling of each
qubit to the bath of norm at most `η`, every qubit being coupled from time `0`
(`QHam.HamSimulatesPre`).

Restricted relative to the book: a qubit is not coupled after its last location; the bath
starts in a pure state. -/
theorem exists_level_statDist_towerW_pre (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesPre H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η ε := by
  have hq₀ : 0 ≤ 2 * η := by positivity
  obtain ⟨L₀, hL₀⟩ := NonMarkovianLevel.exists_level_tower_lt cohW_pos one_ne_zero hq₀
    (by rw [thresholdRate_cohW]; exact hlt) (Fintype.card C.L)
    (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀ + 1, fun L hL => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' (le_of_add_le_right hL)
  refine hamSimulatesPre_towerW_succ C τ hC hτ hfull hη hlt.le k ?_
  have he := hL₀ (k + 1) (by omega)
  have he0 := one_add_pow_sub_one_nonneg
    (NonMarkovianLevel.towerRate_nonneg (t := 1) cohW_pos hq₀ (k + 1)) (Fintype.card C.L)
  refine (mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_
  linarith [he.trans_le (min_le_right _ _)]

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2 for Clifford circuits, with its
overhead, every qubit coupled from time `0`.** For `C` as in
`QHam.exists_level_statDist_towerW_pre` with `T` locations, `0 < 2 η < 1 / c`,
`c = QHam.cohW`, and `0 < δ ≤ 1`, there is a level `L` at which the simulation of `C` with its
prewaits simulates its ideal outcome distribution within statistical distance `5 δ`, and the
level-`L` circuit has at most `810000² x ^ (log₂ 810000) T` locations,
`x = max 1 (log (e T / (c δ)) / log (1 / (2 c η)))`. The prewaits are not counted: they are the
steps of the qubits before their preparation, which carry no gate.

Restricted relative to the book: a qubit is not coupled after its last location; the bath
starts in a pure state. -/
theorem exists_level_polylog_statDist_towerW_pre (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (hfull : IsFull C.prog τ)
    {η : ℝ} (hη : 0 < η) (hlt : 2 * η < 1 / cohW) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    ∃ L : ℕ, HamSimulatesPre H (towerW C τ L) (timeW C τ L) (C.bornLaw 0) η (5 * δ) ∧
      (Fintype.card (towerW C τ L).L : ℝ) ≤ 810000 ^ 2 *
        max 1 (Real.log (Real.exp 1 * Fintype.card C.L / (cohW * δ)) /
          Real.log (1 / (cohW * (2 * η)))) ^ Real.logb 2 810000 * Fintype.card C.L := by
  set q : ℝ := 2 * η with hqdef
  have hq : 0 < q := by positivity
  set c : ℝ := cohW with hcdef
  set T := Fintype.card C.L with hT
  have hc : 0 < c := cohW_pos
  have hcq : c * q < 1 := by
    calc c * q < c * (1 / c) := by gcongr
      _ = 1 := by field_simp
  have hcq0 : 0 < c * q := mul_pos hc hq
  set x := max 1 (Real.log (Real.exp 1 * T / (c * δ)) / Real.log (1 / (c * q))) with hx
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  set L := ⌈Real.logb 2 x⌉₊ with hL
  have h2L : x ≤ ((2 ^ (L + 1) : ℕ) : ℝ) := by
    calc x = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
      _ ≤ (2 : ℝ) ^ ((L : ℕ) : ℝ) := Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
      _ ≤ (2 : ℝ) ^ (((L + 1 : ℕ)) : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le one_le_two (by exact_mod_cast Nat.le_succ L)
      _ = ((2 ^ (L + 1) : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl
  refine ⟨L + 1, hamSimulatesPre_towerW_succ C τ hC hτ hfull hη.le hlt.le L ?_, ?_⟩
  · rw [CoherentTower.towerRate_eq_iterate cohW_pos le_rfl, iterate_sq_eq hc.ne']
    have hrate0 : 0 ≤ (c * q) ^ 2 ^ (L + 1) / c := by positivity
    have hbound : (1 + (c * q) ^ 2 ^ (L + 1) / c) ^ T - 1 ≤ δ := by
      rcases Nat.eq_zero_or_pos T with hT0 | hTpos
      · rw [hT0, pow_zero, sub_self]
        exact hδ.le
      have hT0 : (0 : ℝ) < T := by exact_mod_cast hTpos
      have he := Real.exp_pos 1
      have hδ' : 0 < c * δ / (Real.exp 1 * T) := by positivity
      have hlog : Real.log (c * δ / (Real.exp 1 * T)) / Real.log (c * q) ≤
          ((2 ^ (L + 1) : ℕ) : ℝ) := by
        refine le_trans (le_of_eq ?_) ((le_max_right _ _).trans h2L)
        have h1 : Real.log (c * δ / (Real.exp 1 * T)) = -Real.log (Real.exp 1 * T / (c * δ)) := by
          rw [← Real.log_inv, inv_div]
        have h2 : Real.log (c * q) = -Real.log (1 / (c * q)) := by
          rw [← Real.log_inv, one_div, inv_inv]
        rw [h1, h2, neg_div_neg_eq]
      have hpow := pow_le_of_log_div_log_le hcq0 hcq hδ' hlog
      have hp : (c * q) ^ 2 ^ (L + 1) / c ≤ δ / (Real.exp 1 * T) := by
        rw [div_le_iff₀ hc]
        calc (c * q) ^ 2 ^ (L + 1) ≤ c * δ / (Real.exp 1 * T) := hpow
          _ = δ / (Real.exp 1 * T) * c := by ring
      have hTp : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ δ / Real.exp 1 := by
        calc (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ T * (δ / (Real.exp 1 * T)) :=
              mul_le_mul_of_nonneg_left hp hT0.le
          _ = δ / Real.exp 1 := by field_simp
      have he1 : 1 ≤ Real.exp 1 := Real.one_le_exp zero_le_one
      have hTp1 : (T : ℝ) * ((c * q) ^ 2 ^ (L + 1) / c) ≤ 1 :=
        hTp.trans ((div_le_one he).mpr (hδ1.trans he1))
      refine (NonMarkovianOverhead.one_add_pow_sub_one_le hrate0 hTp1).trans ?_
      calc Real.exp 1 * (T * ((c * q) ^ 2 ^ (L + 1) / c)) ≤ Real.exp 1 * (δ / Real.exp 1) :=
            mul_le_mul_of_nonneg_left hTp he.le
        _ = δ := by field_simp
    have h0 := one_add_pow_sub_one_nonneg hrate0 T
    refine (mul_two_add_three_mul_le h0 (hbound.trans hδ1)).trans ?_
    linarith
  · have h1 : (Fintype.card (towerW C τ (L + 1)).L : ℝ) ≤ ((810000 ^ (L + 1) : ℕ) : ℝ) * T := by
      exact_mod_cast card_towerW_le C τ hτ hfull (L + 1)
    refine h1.trans (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    have h2 := pow_natCeil_logb_le one_lt_two (by norm_num : (1 : ℝ) ≤ 810000) hx1
    push_cast
    rw [pow_succ, mul_comm, _root_.sq, mul_assoc]
    gcongr

/-- **Theorem 15.5 in the Hamiltonian model of Definition 15.2, for every Clifford circuit,
every qubit coupled from time `0`.** There is a threshold on the coupling strength,
`2 η < 1 / c` with `c = QHam.cohW = 135880934400000`: for every Clifford circuit `C` whose
locations act on prepared qubits and every `ε > 0`, from some level on, the simulation
`QHam.towerH C L` with its schedule and its prewaits has, for every bath, every Hamiltonian of
the bath and every coupling of each qubit to the bath of norm at most `η`, each qubit coupled
from time `0` to its last location, an outcome distribution within statistical distance `ε` of
the ideal outcome distribution of `C` (`QHam.HamSimulatesPre`).

Restricted relative to the book: Clifford circuits; a qubit is not coupled after its last
location (see the module docstring); the bath starts in a pure state. -/
theorem exists_level_statDist_clifford_hamiltonian_pre (C : STower.Circuit Out)
    (hC : PrepFirstH C.gates ∅ C.prog) {η : ℝ} (hη : 0 ≤ η) (hlt : 2 * η < 1 / cohW) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, HamSimulatesPre H (towerH C L) (timeH C L) (C.bornLaw 0) η ε := by
  have h := exists_level_statDist_towerW_pre (H := H) (wfill C (seqTime C))
    (wtime C.prog (seqTime C)) (prepFirstH_wfill C _ (isSched_seqTime C) hC)
    (isSched_wprog (isSched_seqTime C)) (isFull_wprog _ _) hη hlt hε
  rw [bornLaw_wfill_zero C _ (isSched_seqTime C)] at h
  exact h

end Simulates

end QHam
