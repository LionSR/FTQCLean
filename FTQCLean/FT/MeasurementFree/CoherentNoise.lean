/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.CoherentTower
import FTQCLean.FT.Tower.Coherent.Truncated

/-!
# Classical computation without measurement under coherent non-Markovian noise

`MFTower.tower` protects a bit circuit with the 3-bit repetition code, concatenated, and with
coherent majority votes: no location reads a measured value (Gottesman's Section 15.3.1). Its
threshold for local stochastic noise is in `CoherentTower.lean`. Here the noise is coherent and
non-Markovian: computer and bath evolve by operators on `ℓ²(configurations) ⊗ H`, and only the
amplitude of the faulty part of each location is bounded.

* `MNoise`: the noise model, that of `CoherentTower.CoherentNoise`, for these circuits.
* `wrongProb_tower_le`: **the probability of a wrong outcome is at most
  `(((1 + p_m) ^ T - 1) ‖ψ₀‖) ^ 2`**, `T` the number of locations of the circuit and
  `p_m = p_th (q / p_th) ^ (2 ^ m)` at the level `m`.
* `thresholdRate_coherent`: **the threshold is `p_th = 1 / 532896`**.
* `exists_level_wrongProb`: below it, a wrong outcome is as rare as one likes from some level on.

## Compared with the tower with measurements

`CoherentTower.exists_level_wrongProb_three` has `1 / 11232` for the same code and noise, with error
correction by measurements into a register that controls later gates. The threshold here is about 47
times smaller. It is `1 / (2 C(A, 2) 4 ^ 2)` in both cases, but coherent majority votes make the
extended rectangles larger: `A = 183` locations instead of `27`. For local stochastic noise the
present tower has `1 / 16653`. These numbers are proved lower bounds, not the true thresholds.

## Limits

The computation is classical: the ideal gates map basis states to basis states (preparations, `X`,
CNOT, Toffoli and others on at most three bits). The noise is arbitrary on the bits of a faulty
location. All bits start as `0`. The guarantee is for the final readout only, which has no faults.
The gates are not local in space. Resets need a bath that takes up the old values, for isometries
an infinite-dimensional one, as in `CoherentTower`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.3.1 and Section 15.8.3 (Theorem 15.5, Lemmas 15.6 and 15.7).
-/

open Finset

namespace MFTower

open BitTower (St)
open CoherentTower (Op StateSp SuppBy suppBy_one suppBy_sum truncConst)

section Paths

variable {Q K L : Type} [DecidableEq Q] [DecidableEq K] [Fintype Q] [Fintype K] {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- If the locations of `Φ` act on their support and the others act ideally, the product moves `s`
only to the final configurations of runs from `s` with faults in `Φ`. -/
theorem suppBy_prod_reverse (Φ : Finset L) :
    ∀ (P : List (L × MInstr Q K)), (P.map Prod.fst).Nodup → ∀ y : L → Op (St Q K) H,
      (∀ x ∈ P, (x.1 ∈ Φ → SuppBy (fun s s' => ∃ v, s' = x.2.apply (some v) s) (y x.1)) ∧
        (x.1 ∉ Φ → SuppBy (fun s s' => s' = x.2.apply none s) (y x.1))) →
      SuppBy (fun s s' => ∃ F : L → Option MFault, (∀ l, l ∉ Φ → F l = none) ∧ mrun P F s = s')
        (P.map fun x => y x.1).reverse.prod
  | [], _, y, _ => suppBy_one.mono fun s s' h => ⟨fun _ => none, fun _ _ => rfl, h⟩
  | x :: P, hP, y, hy => by
    classical
    have hx : x.1 ∉ P.map Prod.fst := (List.nodup_cons.mp hP).1
    have ih := suppBy_prod_reverse Φ P (List.nodup_cons.mp hP).2 y fun z hz =>
      hy z (List.mem_cons_of_mem _ hz)
    have hyx : SuppBy (fun s s' => ∃ o : Option MFault, (x.1 ∉ Φ → o = none) ∧
        s' = x.2.apply o s) (y x.1) := by
      by_cases h : x.1 ∈ Φ
      · exact ((hy x List.mem_cons_self).1 h).mono fun s s' ⟨v, h'⟩ =>
          ⟨some v, fun h1 => absurd h h1, h'⟩
      · exact ((hy x List.mem_cons_self).2 h).mono fun s s' h' => ⟨none, fun _ => rfl, h'⟩
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton]
    refine (hyx.mul ih).mono ?_
    rintro s s'' ⟨s', ⟨o, ho, rfl⟩, F, hF, hrun⟩
    refine ⟨Function.update F x.1 o, fun l hl => ?_, ?_⟩
    · by_cases h : l = x.1
      · rw [h, Function.update_self]
        exact ho (h ▸ hl)
      · rw [Function.update_of_ne h]
        exact hF l hl
    · rw [mrun_cons, Function.update_self]
      refine (mrun_congr (fun z hz => Function.update_of_ne (fun h => hx ?_) _ _) _).trans hrun
      exact h ▸ List.mem_map_of_mem hz

end Paths

/-! ### The noise -/

section Noise

variable {Out : Type}

/-- The time-ordered product of the operators of the locations, later ones to the left. -/
noncomputable def evol (D : MeasFreeCircuit Out) (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : D.L => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr
    (Fin.revPerm.trans (List.Nodup.getEquivOfForallMemList _ D.nodup D.complete))

theorem evol_apply (D : MeasFreeCircuit Out) {A : Type*} [Ring A] [Algebra ℂ A] (y : D.L → A) :
    evol D A y = (D.prog.map fun x => y x.1).reverse.prod := by
  rw [evol, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  refine (CoherentTower.ofFn_rev
    (fun j : Fin _ => y (D.prog.map Prod.fst)[(j : ℕ)])).trans ?_
  rw [List.ofFn_getElem_eq_map, List.map_map]
  rfl

theorem norm_evol_le (D : MeasFreeCircuit Out) {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] (y : D.L → A) : ‖evol D A y‖ ≤ ∏ l, ‖y l‖ := by
  rw [evol, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp _ fun l => ‖y l‖

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]

/-- **Coherent non-Markovian noise on a measurement-free circuit**, as in
`CoherentTower.CoherentNoise`. The operator `V l` of a location is a contraction of computer and
bath. Its ideal part `G l` performs the ideal location, with any action on the bath, and the rest
changes only the bits of the location and the bath, with norm at most `q`. The bath is one normed
space for all locations, so the faults can be correlated in space and time. -/
structure MNoise (D : MeasFreeCircuit Out) [Fintype D.K] (H : Type*) [NormedAddCommGroup H]
    [NormedSpace ℂ H] (q : ℝ) where
  /-- The operators of the locations on computer and bath. -/
  V : D.L → Op (St D.Q D.K) H
  /-- Their ideal parts. -/
  G : D.L → Op (St D.Q D.K) H
  norm_V_le : ∀ l, ‖V l‖ ≤ 1
  ideal : ∀ x ∈ D.prog, SuppBy (fun s s' => s' = x.2.apply none s) (G x.1)
  local_fault : ∀ x ∈ D.prog, SuppBy (fun s s' => ∃ v, s' = x.2.apply (some v) s) (V x.1 - G x.1)
  norm_sub_le : ∀ l, ‖V l - G l‖ ≤ q

variable {D : MeasFreeCircuit Out} [Fintype D.K] {q : ℝ}

/-- The evolution of computer and bath. -/
noncomputable def MNoise.evolution (N : MNoise D H q) : Op (St D.Q D.K) H := evol D _ N.V

/-- The part of the evolution with faults exactly at `Φ`. -/
noncomputable def MNoise.pathOp (N : MNoise D H q) (Φ : Finset D.L) : Op (St D.Q D.K) H :=
  evol D _ (Φ.piecewise (fun l => N.V l - N.G l) N.G)

theorem MNoise.sum_pathOp [Nontrivial H] (N : MNoise D H q) :
    ∑ Φ, N.pathOp Φ = N.evolution ∧ IsLocallyBounded N.pathOp fun _ => q := by
  obtain ⟨h1, h2⟩ := NonMarkovianModel.isLocallyBounded_split (evol D (Op (St D.Q D.K) H))
    (norm_evol_le D) N.G (fun l => N.V l - N.G l) fun l => by
      rw [add_sub_cancel]
      exact N.norm_V_le l
  refine ⟨h1.trans (by simp only [add_sub_cancel]; rfl), fun S => (h2 S).trans ?_⟩
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_sub_le l

theorem MNoise.suppBy_pathOp (N : MNoise D H q) (Φ : Finset D.L) :
    SuppBy (fun s s' => ∃ F : D.L → Option MFault, D.Confined Φ F ∧ mrun D.prog F s = s')
      (N.pathOp Φ) := by
  rw [pathOp, evol_apply]
  refine suppBy_prod_reverse Φ D.prog D.nodup _ fun x hx => ⟨fun h => ?_, fun h => ?_⟩
  · rw [Finset.piecewise_eq_of_mem _ _ _ h]
    exact N.local_fault x hx
  · rw [Finset.piecewise_eq_of_notMem _ _ _ h]
    exact N.ideal x hx

/-- The probability that the readout of the final state `ψ` is not `o`. -/
noncomputable def wrongProb [DecidableEq Out] (D : MeasFreeCircuit Out) [Fintype D.K] (o : Out)
    (ψ : StateSp (St D.Q D.K) H) : ℝ := ∑ s with D.readout s.r ≠ o, ‖ψ s‖ ^ 2

end Noise

/-! ### The levels -/

section Levels

variable {Out : Type} (C : MeasFreeCircuit Out)

/-- The fault path of `C` for a fault path of the level `m`, with the bad sets of Procedure 14.1. -/
def cbad : (m : ℕ) → Finset (tower C m).L → Finset C.L
  | 0, Φ => Φ
  | m + 1, Φ => cbad m (badSet (tower C m).nodup Φ)

theorem outcome_eq_of_cbad_eq_empty : ∀ (m : ℕ) (Φ : Finset (tower C m).L)
    (F : (tower C m).L → Option MFault), (tower C m).Confined Φ F → cbad C m Φ = ∅ →
      (tower C m).outcome F = C.outcome fun _ => none
  | 0, Φ, F, hF, h => by
    obtain rfl : F = fun _ => none := funext fun l => hF l ((show Φ = ∅ from h) ▸ notMem_empty l)
    rfl
  | m + 1, Φ, F, hF, h => by
    obtain ⟨F₀, hF₀, hr⟩ := exists_sim (tower C m).nodup (Φ := Φ) (F' := F) hF
    rw [← outcome_eq_of_cbad_eq_empty m _ F₀ hF₀ h]
    exact congrArg (tower C m).readout hr.symm

theorem truncConst_eq : truncConst exRecBound 1 = 532896 := by
  norm_num [truncConst, exRecBound, Nat.choose_two_right]

/-- **The threshold for coherent non-Markovian noise.** -/
theorem thresholdRate_coherent : thresholdRate (truncConst exRecBound 1) 1 = 1 / 532896 := by
  rw [truncConst_eq, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one, one_div]

/-- The rate at the level `m`: `p_th (q / p_th) ^ (2 ^ m)`. -/
noncomputable abbrev levelRate (q : ℝ) (m : ℕ) : ℝ :=
  NonMarkovianLevel.towerRate (truncConst exRecBound 1) 1 q m

theorem levelRate_eq (q : ℝ) (m : ℕ) :
    levelRate q m = 1 / 532896 * (532896 * q) ^ 2 ^ m := by
  rw [levelRate, NonMarkovianLevel.towerRate, thresholdRate_coherent]
  congr 2
  ring

variable {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]

/-- The operators of the tower, summed over the fault paths with the same `cbad`. -/
theorem isLocallyBounded_cbad : ∀ (m : ℕ) (W : Finset (tower C m).L → E) (q : ℝ), 0 ≤ q →
    q ≤ 1 / 532896 → IsLocallyBounded W (fun _ => q) →
      IsLocallyBounded (fun Ω => ∑ Φ with cbad C m Φ = Ω, W Φ) fun _ => levelRate q m
  | 0, W, q, _, _, hW => fun S => by
    have h : (fun Ω => ∑ Φ with cbad C 0 Φ = Ω, W Φ) = W := funext fun Ω => by
      change ∑ Φ ∈ univ.filter (fun Φ : Finset C.L => Φ = Ω), W Φ = W Ω
      rw [filter_eq', ite_eq_left (mem_univ _)]
      exact sum_singleton _ _
    rw [h, show levelRate q 0 = q by rw [levelRate_eq]; ring]
    exact hW S
  | m + 1, W, q, hq, hle, hW => by
    have hsq : (1 + 4 * q) ^ exRecBound ≤ 2 :=
      (pow_le_pow_left₀ (by linarith) (by linarith : 1 + 4 * q ≤ 1 + 4 * (1 / 532896)) 183).trans
        (by norm_num)
    have h1 := NonMarkovianLevel.IsLocallyBounded.mono_const
      (DagExRec.Wiring.isLocallyBounded_bad (W := (tower C m).wiring) (Le := ECLoc)
        (Lg := fun _ => Fin 3) (t := 1) hq hW (fun j => card_exRec_le (tower C m) j _) hsq)
      (CoherentTower.truncRate_nonneg _ _ hq) (CoherentTower.truncRate_le (t := 1) hq hsq)
    rw [truncConst_eq] at h1
    have h2 := isLocallyBounded_cbad m _ (532896 * q ^ (1 + 1)) (by positivity)
      (by nlinarith) h1
    refine fun S => ((le_of_eq (congrArg _ ?_)).trans (h2 S)).trans_eq ?_
    · refine sum_congr rfl fun Ω _ => ?_
      simp only [NonMarkovianLevel.levelWeight, AddMonoidHom.id_apply]
      rw [sum_filter, sum_filter]
      refine (sum_fiberwise univ (badSet (tower C m).nodup) (fun Φ : Finset (tower C (m + 1)).L =>
        if cbad C (m + 1) Φ = Ω then W Φ else 0)).symm.trans (sum_congr rfl fun Ψ _ => ?_)
      split_ifs with h
      · exact sum_congr rfl fun Φ hΦ =>
          ite_eq_left ((congrArg (cbad C m) (mem_filter.mp hΦ).2).trans h)
      · exact sum_eq_zero fun Φ hΦ =>
          ite_eq_right fun h' => h ((congrArg (cbad C m) (mem_filter.mp hΦ).2).symm.trans h')
    · refine prod_congr rfl fun _ _ => ?_
      rw [levelRate_eq, levelRate_eq, pow_succ' 2 m, pow_mul]
      ring_nf

variable [DecidableEq Out] {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H] [Nontrivial H]

/-- **Measurement-free classical computation with coherent non-Markovian noise.** For amplitudes
`q ≤ 1 / 532896`, from all bits `0` and any state of the bath, the level `m` has a wrong outcome
with probability at most `(((1 + p_m) ^ T - 1) ‖ψ₀‖) ^ 2`, `T` the number of locations of `C` and
`p_m = (532896 q) ^ (2 ^ m) / 532896`. The tower with measurements has `1 / 11232`. -/
theorem wrongProb_tower_le (m : ℕ) [Fintype (tower C m).K] {q : ℝ} (hq : 0 ≤ q)
    (hle : q ≤ 1 / 532896) (N : MNoise (tower C m) H q)
    (ψ₀ : StateSp (St (tower C m).Q (tower C m).K) H) (hψ₀ : ∀ s, ψ₀ s ≠ 0 → s = St.init) :
    wrongProb (tower C m) (C.outcome fun _ => none) (N.evolution ψ₀) ≤
      (((1 + levelRate q m) ^ Fintype.card C.L - 1) * ‖ψ₀‖) ^ 2 := by
  obtain ⟨hsum, hW⟩ := N.sum_pathOp
  set bad := ∑ Φ with ¬ cbad C m Φ = ∅, N.pathOp Φ
  have hbad : ‖bad‖ ≤ (1 + levelRate q m) ^ Fintype.card C.L - 1 := by
    have h := NonMarkovianThreshold.norm_sum_nonempty_le (isLocallyBounded_cbad C m _ q hq hle hW)
    rw [prod_const, card_univ] at h
    refine (le_of_eq (congrArg _ ?_)).trans h
    refine (sum_fiberwise_of_maps_to (g := cbad C m) (t := univ.filter Finset.Nonempty) (fun Φ hΦ =>
      mem_filter.2 ⟨mem_univ _, ne_empty_iff_nonempty.1 (mem_filter.1 hΦ).2⟩) _).symm.trans
        (sum_congr rfl fun Ω hΩ => sum_congr (ext fun Φ => ?_) fun _ _ => rfl)
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    exact fun h => h ▸ ne_empty_iff_nonempty.2 (mem_filter.1 hΩ).2
  refine (sum_le_sum fun s hs => le_of_eq ?_ : _ ≤ ∑ s with _, ‖bad ψ₀ s‖ ^ 2).trans ?_
  · have h0 : (∑ Φ with cbad C m Φ = ∅, N.pathOp Φ) ψ₀ s = 0 := by_contra fun h => by
      obtain ⟨s', hs', Φ, hΦ, F, hF, rfl⟩ := suppBy_sum _ (R := fun s s' => ∃ Φ, cbad C m Φ = ∅ ∧
        ∃ F, (tower C m).Confined Φ F ∧ mrun (tower C m).prog F s = s') (fun Φ hΦ =>
          (N.suppBy_pathOp Φ).mono fun _ _ h => ⟨Φ, (mem_filter.1 hΦ).2, h⟩) ψ₀ s h
      obtain rfl := hψ₀ s' hs'
      exact (mem_filter.1 hs).2 (outcome_eq_of_cbad_eq_empty C m Φ F hF hΦ)
    rw [← hsum, ← sum_filter_add_sum_filter_not univ fun Φ => cbad C m Φ = ∅]
    change ‖(∑ Φ with cbad C m Φ = ∅, N.pathOp Φ) ψ₀ s + bad ψ₀ s‖ ^ 2 = _
    rw [h0, zero_add]
  · refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity).trans ?_
    rw [← PiLp.norm_sq_eq_of_L2]
    exact pow_le_pow_left₀ (norm_nonneg _) ((bad.le_opNorm ψ₀).trans (by gcongr)) 2

/-- **Every amplitude below `1 / 532896` is tolerated.** -/
theorem exists_level_wrongProb {q : ℝ} (hq : 0 ≤ q) (hlt : q < 1 / 532896) {ε : ℝ} (hε : 0 < ε) :
    ∃ m₀, ∀ m ≥ m₀, ∀ [Fintype (tower C m).K] (N : MNoise (tower C m) H q)
      (ψ₀ : StateSp (St (tower C m).Q (tower C m).K) H), (∀ s, ψ₀ s ≠ 0 → s = St.init) →
        wrongProb (tower C m) (C.outcome fun _ => none) (N.evolution ψ₀) ≤ (ε * ‖ψ₀‖) ^ 2 := by
  obtain ⟨m₀, h⟩ := NonMarkovianLevel.exists_level_tower_lt (c := truncConst exRecBound 1)
    (by rw [truncConst_eq]; norm_num) one_ne_zero hq (by rwa [thresholdRate_coherent])
    (Fintype.card C.L) hε
  refine ⟨m₀, fun m hm _ N ψ₀ hψ₀ => (wrongProb_tower_le C m hq hlt.le N ψ₀ hψ₀).trans ?_⟩
  have h1 : 0 ≤ levelRate q m := by rw [levelRate_eq]; positivity
  exact pow_le_pow_left₀ (mul_nonneg (sub_nonneg.2 (one_le_pow₀ (by linarith))) (norm_nonneg _))
    (mul_le_mul_of_nonneg_right (h m hm).le (norm_nonneg _)) 2

end Levels
end MFTower
