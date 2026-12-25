/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.WaitThreshold

/-!
# Lemma 15.7 for one level of the multi-block Hamiltonian model

Gottesman's Lemma 15.7 is the level reduction for coherent and non-Markovian noise: if the
purified evolution of a fault-tolerant simulation `FT(U)` is a sum `∑ Φ, W Φ` over fault paths
with `‖∑ Ξ ⊇ Φ, W Ξ‖ ≤ p ^ |Φ|` (eqs. (15.59)-(15.61)), then the same evolution is a sum
`∑ Ω, W' Ω` over the fault paths of `U`, with `W' Ω` the sum of the `W Φ` over the fault paths
`Φ` whose bad extended rectangles are exactly those of `Ω` (eq. (15.67)), and
`‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p' ^ |Ω|` (eqs. (15.63)-(15.66)).

This file states it for one level of the Hamiltonian model of Definition 15.2 on multi-block
circuits: `E` is any scheduled Clifford circuit, its simulation `QHam.ftW E σ` is the Steane
simulation of `E` with every waiting step a location, with feed-forward of the measured
syndromes inside the gadgets, and the level map `QHam.badW` sends a fault path of the simulation
to the set of locations of `E` whose extended rectangle is bad (Procedure 14.1, truncation
included) for the fault path attributed to the locations of the simulation. The levels of the
tower `QHam.towerW` are instances (`QHam.towerW_succ_eq_ftW`, `QHam.cbadW_succ`).

**Book erratum:** eq. (15.72) fails with the truncation of Procedure 14.1
(`NonMarkovianLevel.badness_not_local`), and the count (15.85)-(15.90) fails for extended
rectangles sharing an error correction gadget. The rate proved here is
`p' = C(A, 2) (4 ρ) ^ 2 (1 + 4 ρ) ^ A` with `A = 810` and `ρ = (1 + p) ^ 1800 - 1` the amplitude
of the at most `1800` locations attributed to one location of the simulation, in place of
`C(A, 2) (2 e p) ^ 2`, under the smallness condition `c p ≤ 1`, `c = QHam.cohW`; then
`p' ≤ c p ^ 2`.

## Main definitions

* `QHam.ftW`: the simulation of a scheduled circuit with its waiting steps.
* `QHam.badW`: the level map on fault paths.
* `QHam.levelW`: the fault-path operators of `E`, eq. (15.67).
* `QHam.levelRateW`: the rate `p'`.

## Main statements

* `QHam.sum_levelW`, `QHam.sum_superset_levelW`: eqs. (15.63) and (15.69)-(15.71).
* `QHam.norm_sum_superset_badW_le`, `QHam.isLocallyBounded_levelW`: eqs. (15.64)-(15.66) for
  any weight on fault paths.
* `QHam.recDist_badW`: Lemma 14.5 for the level map, for Pauli faults (eq. (15.62) and the
  ideal action outside the fault path).
* `QHam.HamModel.levelReduction`: Lemma 15.7 for a Hamiltonian model of the simulation.
* `QHam.HamModel.norm_sum_badW_nonempty_le`: the bad part.
* `QHam.HamModel.levelReduction_towerW`: the level `l + 1` of the tower against the level `l`.

**Scope restriction (regularity and bath):** the theorems on Hamiltonian models,
`QHam.HamModel.isLocallyBounded_W_initVec`, `QHam.HamModel.levelReduction`,
`QHam.HamModel.norm_sum_badW_nonempty_le` and `QHam.HamModel.levelReduction_towerW`, are stated for
the models `QHam.HamModel`, whose terms are continuous during each time step and whose Hamiltonian
of the bath is a bounded operator; Definition 15.2 assumes neither. The statements for any weight
on fault paths (`QHam.sum_levelW`, `QHam.sum_superset_levelW`, `QHam.isLocallyBounded_levelW`,
`QHam.norm_sum_superset_badW_le`) and `QHam.recDist_badW` carry no such restriction.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312) and its proof (eqs. (15.59)-(15.90)), with Definition 15.2, Lemma 15.6,
Procedure 14.1 and Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-- **The simulation of a scheduled circuit with its waiting steps**: the Steane simulation of
`E`, scheduled in windows of `450` steps, with every waiting step a location. -/
noncomputable abbrev ftW (E : STower.Circuit Out) (σ : E.L → ℕ) : STower.Circuit Out :=
  wfill (sft E.fixC) (sftTime E.fixC σ)

/-- **The level map of Lemma 15.7** (`Φ ↦ Ω`, eq. (15.67)): the locations of `E` whose extended
rectangle is bad (Procedure 14.1) when the faults of `Φ` are attributed to the locations of the
simulation of `E`. -/
noncomputable def badW (E : STower.Circuit Out) (σ : E.L → ℕ) (Φ : Finset (ftW E σ).L) :
    Finset E.L :=
  badX E.fixC.nodup (Φ.image (wattr (sft E.fixC).prog (sftTime E.fixC σ)))

/-- The level `l + 1` of the tower is the simulation of the level `l`. -/
theorem towerW_succ_eq_ftW (C : STower.Circuit Out) (τ : C.L → ℕ) (l : ℕ) :
    towerW C τ (l + 1) = ftW (towerW C τ l) (timeW C τ l) := rfl

/-- The level-`0` fault path of a fault path of the level `l + 1` is that of its image under
the level map. -/
theorem cbadW_succ (C : STower.Circuit Out) (τ : C.L → ℕ) (l : ℕ)
    (Φ : Finset (towerW C τ (l + 1)).L) :
    cbadW C τ (l + 1) Φ = cbadW C τ l (badW (towerW C τ l) (timeW C τ l) Φ) := rfl

/-- **The rate of the level reduction** (eq. (15.66), corrected): `p' = C(A, 2) (4 ρ) ^ 2
(1 + 4 ρ) ^ A`, `A = 810`, `ρ = (1 + p) ^ 1800 - 1`. -/
noncomputable def levelRateW (p : ℝ) : ℝ :=
  truncRate 810 1 ((1 + p) ^ fillBound - 1)

theorem levelRateW_nonneg {p : ℝ} (hp : 0 ≤ p) : 0 ≤ levelRateW p :=
  truncRate_nonneg _ _ (one_add_pow_sub_one_nonneg hp _)

/-- The amplitude of the locations attributed to one location: `(1 + p) ^ 1800 - 1 ≤ 3600 p`
and the smallness condition of the count, when `c p ≤ 1`. -/
theorem fill_rate_le {p : ℝ} (hp : 0 ≤ p) (hsmall : cohW * p ≤ 1) :
    (1 + p) ^ fillBound - 1 ≤ 3600 * p ∧ (1 + 4 * ((1 + p) ^ fillBound - 1)) ^ 810 ≤ 2 := by
  rw [cohW_eq] at hsmall
  have hfb : (fillBound : ℝ) = 1800 := by norm_num [fillBound]
  have h := one_add_pow_sub_one_le fillBound hp (by rw [hfb]; linarith)
  rw [hfb] at h
  have h1 : (1 + p) ^ fillBound - 1 ≤ 3600 * p := by linarith
  exact ⟨h1, small_cohS (one_add_pow_sub_one_nonneg hp _) (by linarith)⟩

/-- **Eq. (15.66), corrected**: `p' ≤ c p ^ 2` when `c p ≤ 1`, `c = QHam.cohW`. -/
theorem levelRateW_le {p : ℝ} (hp : 0 ≤ p) (hsmall : cohW * p ≤ 1) :
    levelRateW p ≤ cohW * p ^ 2 := by
  obtain ⟨h1, h2⟩ := fill_rate_le hp hsmall
  have hr0 := one_add_pow_sub_one_nonneg hp fillBound
  refine (truncRate_le (t := 1) hr0 h2).trans ?_
  change cohS * ((1 + p) ^ fillBound - 1) ^ (1 + 1) ≤ _
  have hcW : cohW = 3600 ^ 2 * cohS := by rw [cohW, fillBound]; norm_num
  calc cohS * ((1 + p) ^ fillBound - 1) ^ (1 + 1) ≤ cohS * (3600 * p) ^ (1 + 1) :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr0 h1 _) cohS_pos.le
    _ = cohW * p ^ 2 := by rw [hcW]; ring

section Weights

variable {𝓔 : Type*} [NormedAddCommGroup 𝓔] [NormedSpace ℝ 𝓔]

/-- **The fault-path operators of `E`** (eq. (15.67)): `W' Ω` is the sum of the fault-path
operators of the simulation over the fault paths whose bad extended rectangles are exactly those
of `Ω`. The decoder is the identity: the outcome of `E` is read from the simulation. -/
noncomputable def levelW (E : STower.Circuit Out) (σ : E.L → ℕ) (Wt : Finset (ftW E σ).L → 𝓔)
    (Ω : Finset E.L) : 𝓔 :=
  ∑ Φ with badW E σ Φ = Ω, Wt Φ

omit [NormedSpace ℝ 𝓔] in
/-- **Eq. (15.63)**: the operators `W' Ω` sum to the evolution of the simulation. -/
theorem sum_levelW (E : STower.Circuit Out) (σ : E.L → ℕ) (Wt : Finset (ftW E σ).L → 𝓔) :
    ∑ Ω, levelW E σ Wt Ω = ∑ Φ, Wt Φ :=
  sum_fiberwise univ (badW E σ) Wt

omit [NormedSpace ℝ 𝓔] in
/-- **Eqs. (15.69)-(15.71)**: `E' S = ∑ Ω ⊇ S, W' Ω` is the sum of the fault-path operators of
the simulation over the fault paths for which every location of `S` is bad. -/
theorem sum_superset_levelW (E : STower.Circuit Out) (σ : E.L → ℕ)
    (Wt : Finset (ftW E σ).L → 𝓔) (S : Finset E.L) :
    ∑ Ω with S ⊆ Ω, levelW E σ Wt Ω = ∑ Φ with S ⊆ badW E σ Φ, Wt Φ :=
  NonMarkovianLevel.sum_superset_levelWeight (badW E σ) (AddMonoidHom.id 𝓔) Wt S

omit [NormedSpace ℝ 𝓔] in
/-- The operators `W' Ω` are obtained in two steps: attribution of the fault path to the
locations of the Steane simulation, then the bad extended rectangles. -/
theorem levelW_eq (E : STower.Circuit Out) (σ : E.L → ℕ) (Wt : Finset (ftW E σ).L → 𝓔) :
    levelW E σ Wt = NonMarkovianLevel.levelWeight (badX E.fixC.nodup) (AddMonoidHom.id 𝓔)
      (NonMarkovianLevel.levelWeight
        (fun Φ : Finset (ftW E σ).L => Φ.image (wattr (sft E.fixC).prog (sftTime E.fixC σ)))
        (AddMonoidHom.id 𝓔) Wt) := by
  funext Ω
  simp only [levelW, badW, NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
  exact sum_filter_comp_eq _ (badX E.fixC.nodup) Wt Ω

/-- **Lemma 15.7, the bound (15.65)-(15.66), corrected, for one level of the tower with its
waiting steps.** Let `E` be a scheduled Clifford circuit in which no alive qubit waits, and let
the fault-path operators `Wt` of its simulation be locally bounded with the uniform rate `p`
(eq. (15.61)), `c p ≤ 1`, `c = QHam.cohW`. Then the fault-path operators `W'` of `E`
(eq. (15.67)) are locally bounded with the rate `p' = QHam.levelRateW p`.

**Book erratum:** the book's rate `C(A, t + 1) (2 e p) ^ (t + 1)` rests on eq. (15.72), which
fails with truncated extended rectangles; see the module docstring. -/
theorem isLocallyBounded_levelW (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {Wt : Finset (ftW E σ).L → 𝓔} {p : ℝ} (hp : 0 ≤ p)
    (hsmall : cohW * p ≤ 1) (hW : IsLocallyBounded Wt fun _ => p) :
    IsLocallyBounded (levelW E σ Wt) fun _ => levelRateW p := by
  obtain ⟨-, h2⟩ := fill_rate_le hp hsmall
  have himg := isLocallyBounded_image (E := 𝓔)
    (wattr (sft E.fixC).prog (sftTime E.fixC σ)) hp hW (n := fillBound)
    (card_wattr_fibre_le _ _ (isSched_fixC hσ) (isFull_fixC hfull))
  rw [levelW_eq]
  exact DagExRec.Wiring.isLocallyBounded_bad (W := wir E.fixC.nodup) (Le := Bool × HLoc)
    (Lg := fun _ => HLoc) (t := 1) (one_add_pow_sub_one_nonneg hp _) himg
    (fun j => card_exRec_le E.fixC.toHCircuit.toCircuit j _) h2

/-- **Lemma 15.7, eqs. (15.64)-(15.66), corrected**: the sum of the fault-path operators of the
simulation over the fault paths for which every location of `S` is bad has norm at most
`p' ^ |S|`. -/
theorem norm_sum_superset_badW_le (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {Wt : Finset (ftW E σ).L → 𝓔} {p : ℝ} (hp : 0 ≤ p)
    (hsmall : cohW * p ≤ 1) (hW : IsLocallyBounded Wt fun _ => p) (S : Finset E.L) :
    ‖∑ Φ with S ⊆ badW E σ Φ, Wt Φ‖ ≤ levelRateW p ^ #S := by
  have h := isLocallyBounded_levelW E σ hσ hfull hp hsmall hW S
  rwa [sum_superset_levelW, prod_const] at h

/-- **The bad part of one level**: the sum of the fault-path operators of the simulation over
the fault paths with a bad extended rectangle has norm at most `(1 + p') ^ T - 1`, `T` the
number of locations of `E`. -/
theorem norm_sum_badW_nonempty_le (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {Wt : Finset (ftW E σ).L → 𝓔} {p : ℝ} (hp : 0 ≤ p)
    (hsmall : cohW * p ≤ 1) (hW : IsLocallyBounded Wt fun _ => p) :
    ‖∑ Φ with (badW E σ Φ).Nonempty, Wt Φ‖ ≤ (1 + levelRateW p) ^ Fintype.card E.L - 1 := by
  have h := NonMarkovianThreshold.norm_sum_nonempty_le
    (isLocallyBounded_levelW E σ hσ hfull hp hsmall hW)
  rw [prod_const, card_univ] at h
  refine le_trans (le_of_eq ?_) h
  congr 1
  unfold levelW
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (badW E σ)
    (fun Φ => if (badW E σ Φ).Nonempty then Wt Φ else 0)]
  refine sum_congr rfl fun Ω _ => ?_
  by_cases h : Ω.Nonempty
  · rw [ite_eq_left h]
    refine sum_congr rfl fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_left h]
  · rw [ite_eq_right h]
    refine sum_eq_zero fun Φ hΦ => ?_
    rw [(mem_filter.mp hΦ).2, ite_eq_right h]

end Weights

/-- **Lemma 14.5 for the level map, for Pauli faults** (eq. (15.62) and the ideal action outside
the fault path, in the proof of Lemma 15.7). Let `E` be a scheduled Clifford circuit whose
locations act on prepared qubits. Pauli faults of the simulation confined to a fault path `Φ`
give, after the decoder of the records, the record distribution of `E` with Pauli faults
confined to the bad locations `QHam.badW E σ Φ`. -/
theorem recDist_badW (E : STower.Circuit Out) (σ : E.L → ℕ) (hE : PrepFirstH E.gates ∅ E.prog)
    (hσ : IsSched E.prog σ) {Φ : Finset (ftW E σ).L} {F : (ftW E σ).L → Fault}
    (hF : ∀ l, l ∉ Φ → F l = 0) :
    ∃ G : E.L → Fault, (∀ l, l ∉ badW E σ Φ → G l = 0) ∧ ∀ x : E.fixC.L → Bool,
      ∑ ρ : (ftW E σ).L → Bool,
        (if decRecS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (fun s => ρ (Sum.inl s)) = x then (ftW E σ).recDist F ρ else 0) =
          E.recDist G x := by
  set τ' := sftTime E.fixC σ
  have hsch : IsSched (sft E.fixC).prog τ' := isSched_sftTime _ _ (isSched_fixC hσ)
  obtain ⟨G₀, hG₀, hfill⟩ := recDist_wfill (sft E.fixC) τ' hsch F
  have hG₀' : ∀ s, s ∉ Φ.image (wattr (sft E.fixC).prog τ') → G₀ s = 0 := fun s hs =>
    hG₀ s fun x hx => hF x fun hxΦ => hs (mem_image.mpr ⟨x, hxΦ, hx⟩)
  obtain ⟨G, hG, hlaw⟩ := bornLaw_sft (withRO E.fixC id)
    (CSSTower.prepFirstS_fixC E.toHCircuit.toCircuit hE.prepFirst) hG₀'
  refine ⟨G, hG, fun x => ?_⟩
  have e := congrFun hlaw x
  have e1 : (withRO E.fixC id).bornLaw G x = E.fixC.recDist G x := bornLaw_withRO_id _ G x
  rw [e1, E.recDist_fixC hE G] at e
  rw [e]
  have s1 := sum_ite_comp (fun ρ : (ftW E σ).L → Bool => fun s => ρ (Sum.inl s))
    (fun y => decRecS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false y)
    (fun ρ => (ftW E σ).recDist F ρ) x
  refine s1.symm.trans (sum_congr rfl fun y _ => ?_)
  congr 1
  exact hfill y

namespace HamModel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The fault-path operators of a Hamiltonian model, applied to the initial state, are locally
bounded with the rate `m η` (Lemma 15.6), for coupling terms of norm at most `η`, at most `m` of
them at each location, and a normalized state of the bath. -/
theorem isLocallyBounded_W_initVec {D : STower.Circuit Out} {r : ℕ} (M : HamModel D H r) {η : ℝ}
    {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (h₀ : H) (hn₀ : ‖h₀‖ = 1) :
    IsLocallyBounded (fun Φ => M.W Φ (initVec D.L D.Q h₀)) fun _ => (m : ℝ) * η := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [Subsingleton.elim h₀ 0, norm_zero] at hn₀
    exact absurd hn₀ zero_ne_one
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  intro S
  calc ‖∑ Φ with S ⊆ Φ, M.W Φ (initVec D.L D.Q h₀)‖
      = ‖(∑ Φ with S ⊆ Φ, M.W Φ) (initVec D.L D.Q h₀)‖ := by rw [_root_.sum_apply]
    _ ≤ ‖∑ Φ with S ⊆ Φ, M.W Φ‖ * ‖initVec D.L D.Q h₀‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ ∏ l ∈ S, (m : ℝ) * η := by
        rw [norm_initVec, hn₀, mul_one]
        refine (M.isLocallyBounded_W hη S).trans
          (prod_le_prod₀ (fun _ _ => by positivity) fun l _ => ?_)
        gcongr
        exact_mod_cast hm l

/-- **Lemma 15.7 for one level of the multi-block Hamiltonian model** (Gottesman, p. 312,
eqs. (15.59)-(15.66), with the corrected rate). Let `E` be a scheduled Clifford circuit in which
no alive qubit waits, and `M` a Hamiltonian model (Definition 15.2) of its simulation
`QHam.ftW E σ` with coupling terms of norm at most `η`, at most `m` of them at each location, so
that the fault-path operators of the simulation have `‖E Φ‖ ≤ p ^ |Φ|` with `p = m η`
(Lemma 15.6), and `c p ≤ 1`, `c = QHam.cohW`. Let `W' Ω` be the sum of the fault-path operators
over the fault paths whose bad extended rectangles are those of `Ω` (eq. (15.67)), applied to
the initial state with a normalized state `h₀` of the bath. Then

* the `W' Ω` sum to the evolution of the simulation (eq. (15.63));
* `W' Ω` is a combination of fault runs of the simulation on fault paths `Φ` with bad extended
  rectangles `Ω`, tensored with bath vectors; by `QHam.recDist_badW` such runs decode to `E`
  with faults confined to `Ω`;
* `‖∑ Ξ ⊇ Ω, W' Ξ‖ ≤ p' ^ |Ω|` with `p' = QHam.levelRateW p ≤ c p ^ 2` (eqs. (15.64)-(15.66)).

**Book erratum:** the book's rate `C(A, t + 1) (2 e p) ^ (t + 1)` rests on eq. (15.72), which
fails with truncated extended rectangles; the rate here has `4 ρ`, `ρ = (1 + p) ^ 1800 - 1`, in
place of `2 e p`, the factor `(1 + 4 ρ) ^ A ≤ 2`, and the smallness condition `c p ≤ 1`. -/
theorem levelReduction (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {r : ℕ} (M : HamModel (ftW E σ) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    (∑ Ω, levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω = M.evolution (initVec _ _ h₀)) ∧
      (∀ Ω, levelW E σ (fun Φ => M.W Φ (initVec _ _ h₀)) Ω ∈
        ⨆ Φ ∈ {Φ : Finset (ftW E σ).L | badW E σ Φ = Ω},
          runSpan (H := H) (ftW E σ) Φ (ftW E σ).prog) ∧
      IsLocallyBounded (levelW E σ fun Φ => M.W Φ (initVec _ _ h₀))
        (fun _ => levelRateW (m * η)) ∧
      levelRateW (m * η) ≤ cohW * ((m : ℝ) * η) ^ 2 := by
  rcases subsingleton_or_nontrivial H with hH | hH
  · rw [Subsingleton.elim h₀ 0, norm_zero] at hn₀
    exact absurd hn₀ zero_ne_one
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hp : (0 : ℝ) ≤ m * η := by positivity
  refine ⟨?_, fun Ω => ?_, ?_, levelRateW_le hp hsmall⟩
  · rw [sum_levelW, ← _root_.sum_apply, M.sum_W]
  · refine Submodule.sum_mem _ fun Φ hΦ => ?_
    exact Submodule.mem_iSup_of_mem Φ
      (Submodule.mem_iSup_of_mem (mem_filter.mp hΦ).2 (M.W_mem_runSpan Φ h₀))
  · exact isLocallyBounded_levelW E σ hσ hfull hp hsmall
      (M.isLocallyBounded_W_initVec hη hm h₀ hn₀)

/-- **The bad part of one level of the Hamiltonian model**: under the hypotheses of
`QHam.HamModel.levelReduction`, the part of the evolution on the fault paths with a bad extended
rectangle has norm at most `(1 + c p ^ 2) ^ T - 1`, `p = m η`, `T` the number of locations of
`E`. -/
theorem norm_sum_badW_nonempty_le (E : STower.Circuit Out) (σ : E.L → ℕ) (hσ : IsSched E.prog σ)
    (hfull : IsFull E.prog σ) {r : ℕ} (M : HamModel (ftW E σ) H r) {η : ℝ} {m : ℕ}
    (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    ‖(∑ Φ with (badW E σ Φ).Nonempty, M.W Φ) (initVec _ _ h₀)‖ ≤
      (1 + cohW * ((m : ℝ) * η) ^ 2) ^ Fintype.card E.L - 1 := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have hp : (0 : ℝ) ≤ m * η := by positivity
  have h := QHam.norm_sum_badW_nonempty_le E σ hσ hfull hp hsmall
    (M.isLocallyBounded_W_initVec hη hm h₀ hn₀)
  rw [_root_.sum_apply]
  refine h.trans (sub_le_sub_right (pow_le_pow_left₀ ?_ ?_ _) _)
  · linarith [levelRateW_nonneg hp]
  · linarith [levelRateW_le hp hsmall]

/-- **Lemma 15.7 between the levels `l + 1` and `l` of the tower with its waiting steps**: for a
Hamiltonian model of the level `l + 1` with `p = m η`, `c p ≤ 1`, the fault-path operators of
the level `l` (eq. (15.67)) sum to the evolution and are locally bounded with the rate
`c p ^ 2`. -/
theorem levelReduction_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) (hτ : IsSched C.prog τ)
    (hfull : IsFull C.prog τ) (l : ℕ) {r : ℕ} (M : HamModel (towerW C τ (l + 1)) H r) {η : ℝ}
    {m : ℕ} (hη : ∀ a, ∀ s ∈ Set.Icc (0 : ℝ) M.steps, ‖M.hSB a s‖ ≤ η)
    (hm : ∀ l, locCount M.cloc M.steps (some l) ≤ m) (hsmall : cohW * (m * η) ≤ 1) (h₀ : H)
    (hn₀ : ‖h₀‖ = 1) :
    (∑ Ω, levelW (towerW C τ l) (timeW C τ l) (fun Φ => M.W Φ (initVec _ _ h₀)) Ω =
        M.evolution (initVec _ _ h₀)) ∧
      IsLocallyBounded (levelW (towerW C τ l) (timeW C τ l) fun Φ => M.W Φ (initVec _ _ h₀))
        fun _ => cohW * ((m : ℝ) * η) ^ 2 := by
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  obtain ⟨h1, -, h3, h4⟩ := levelReduction (towerW C τ l) (timeW C τ l)
    (isSched_towerW C τ hτ l) (isFull_towerW C τ hfull l) M hη hm hsmall h₀ hn₀
  exact ⟨h1, NonMarkovianLevel.IsLocallyBounded.mono_const h3
    (levelRateW_nonneg (by positivity)) h4⟩

end HamModel

end QHam
