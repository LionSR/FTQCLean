/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Steane.Threshold
import FTQCLean.FT.Generic.CoherentNoise.Pure
import FTQCLean.FT.Hamiltonian.Coherent.General157Purify

/-!
# The threshold theorem from Lemma 15.7, for a general protocol

Gottesman, Section 15.8.3, eqs. (15.91)-(15.104). For a kit of gadgets that is fault tolerant for
a code correcting `t ≥ 1` errors (Definition 10.5), let a family of fault-path operators of the
level `k` of the simulation of a circuit be locally bounded with a rate below the threshold
`Kit.cohThreshold`. Then the outcome distribution of the total operator tends to the ideal one
with the level `k`. No Hamiltonian is assumed: the family is any one that satisfies the hypotheses
of Lemma 15.7, on any bath, from any pure or mixed state of the bath. The input state of the
circuit is arbitrary, and is encoded without faults.

Restricted relative to the book: the constant of the rate (see `Kit.isLocallyBounded_bad`), and
circuits with one noiseless run (`Kit.ACircuit.IsPure`), which include all circuits of unitary
gates.

## Main statements

* `Kit.statDist_tower_le`: the distance from the ideal outcome distribution at the level `k`.
* `Kit.exists_level_statDist`, `Kit.exists_level_statDist_mixed`: **the threshold theorem for
  families of fault-path operators, for any fault-tolerant protocol**, from a pure and from a mixed
  state of the bath.
* `Kit.exists_level_statDist_unitary`: the same for circuits of unitary gates.
* `SteaneKit.steane_cohThreshold`, `SteaneKit.steane_exists_level_statDist`: the Steane kit, with
  the threshold `1 / 16305440`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Lemma 15.7 (p. 312), Theorem 15.5, eqs. (15.91)-(15.104).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip Compile QHam QCoh CoherentTower NonMarkovianLevel

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] {A : Alphabet Lb} {W Sc Rb : Type}
  [Fintype W] [DecidableEq W] [Fintype Rb] [DecidableEq Rb] [Inhabited Lb] {K : Kit A A W Sc Rb}
  [Nonempty W] [Fintype Sc] [DecidableEq Sc] {Out : Type} [Fintype Out] [DecidableEq Out] {t : ℕ}

section Bound

variable {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- **The distance from the ideal outcome distribution at the level `k`** (Gottesman,
eqs. (15.97)-(15.104)), for any fault-tolerant protocol: for a family of fault-path operators of
the level `k` with the rate `p ≤ p_T`, the statistical distance is at most `e (2 + 3 e)`,
`e = (1 + p_k) ^ T - 1`, `p_k = p_th (p / p_th) ^ ((t + 1) ^ k)`, `T` the number of locations of
the circuit. -/
theorem statDist_tower_le (hK : K.IsFT t) (ht : 1 ≤ t) {s : KSpec A Out} (hs : s.circ.IsPure)
    {k : ℕ} {Wt : Finset (Fin ((K.lev s k).n + 2)) →
      H₀ →L[ℂ] StateSp ((K.lev s k).circ.Rec × ((K.lev s k).B → Lb)) H}
    {p : ℝ} (hp : 0 ≤ p) (hle : p ≤ K.cohThreshold t)
    (hW : IsSpanFamily (K.lev s k).circ.runSpan Wt p) {h₀ : H₀} (h1 : ‖h₀‖ ≤ 1)
    (hn : ‖(∑ Φ, Wt Φ) h₀‖ = 1) :
    statDist (outDistQ (K.lev s k).circ.readR ((∑ Φ, Wt Φ) h₀)) s.circ.cm.ideal ≤
      ((1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1) *
        (2 + 3 * ((1 + towerRate (truncConst (K.recSize t) t) t p k) ^ (s.n + 2) - 1)) := by
  obtain ⟨J, hJ, Dec, hDec⟩ := exists_towDec hK s k
  have h := (isSpanFamily_tower ht hDec hp hle hW).statDist_le (f := s.circ.readR)
    s.circ.cm.isProbDist_ideal (fun ξ hξ ξ' hξ' => hs.exists_gramQ_eq hξ hξ') h1
    ((hDec.norm_sum_spanFam Wt h₀).trans hn)
  rwa [funext (hDec.outDistQ_sum_spanFam Wt h₀), Fintype.card_fin] at h

end Bound

/-- **The threshold theorem for families of fault-path operators, for any fault-tolerant protocol**
(Gottesman, Theorem 15.5, in the form given by Lemma 15.7). Let the gadgets of a kit be fault
tolerant for a code correcting `t ≥ 1` errors, let the circuit have one noiseless run, and
`0 ≤ p < p_T`. For every `ε > 0`, from some level on, every locally bounded family of fault-path
operators of the simulation with the rate `p`, for every bath, gives an outcome distribution within
statistical distance `ε` of the ideal one, from every state of the bath on which its total operator
is normalized. -/
theorem exists_level_statDist (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : s.circ.IsPure) {p : ℝ} (hp : 0 ≤ p) (hlt : p < K.cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ h₀ : H₀, ‖h₀‖ ≤ 1 →
        ‖(∑ Φ, Wt Φ) h₀‖ = 1 →
        statDist (outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h₀)) s.circ.cm.ideal ≤ ε := by
  have hc := K.truncConst_recSize_pos t
  obtain ⟨L₀, hL₀⟩ := exists_level_tower_lt hc (by omega : t ≠ 0) hp
    (hlt.trans_le (min_le_right _ _)) (s.n + 2) (lt_min one_pos (by positivity : 0 < ε / 5))
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ Wt hW h₀ h1 hn => ?_⟩
  have he := hL₀ L hL
  have he0 := one_add_pow_sub_one_nonneg (towerRate_nonneg (t := t) hc hp L) (s.n + 2)
  refine (statDist_tower_le hK ht hs hp hlt.le hW h1 hn).trans
    ((mul_two_add_three_mul_le he0 (he.le.trans (min_le_left _ _))).trans ?_)
  linarith [he.trans_le (min_le_right _ _)]

/-- **The threshold theorem for any fault-tolerant protocol from a mixed state of the bath**
(Gottesman, Theorem 15.5, Definition 15.2): as `Kit.exists_level_statDist`, for every mixed state
`ρ` of the bath on which the total operator is normalized. -/
theorem exists_level_statDist_mixed (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : s.circ.IsPure) {p : ℝ} (hp : 0 ≤ p) (hlt : p < K.cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε := by
  obtain ⟨L₀, h⟩ := exists_level_statDist hK ht s hs hp hlt hε
  refine ⟨L₀, fun L hL H₀ _ _ H _ _ Wt hW ι ρ hn => ?_⟩
  have h1 := h L hL (PureBath ι H₀) (PureBath ι H) (fun Φ => ampl ι (Wt Φ))
    ⟨fun Φ f => ampl_mem_span (hW.mem Φ) f, isLocallyBounded_ampl hW.bound⟩ ρ.purify
    ρ.norm_purify.le
  rw [← ampl_sum, ρ.outDistQ_ampl_purify] at h1
  exact h1 (ρ.norm_ampl_purify_eq_one hn)

/-- **The threshold theorem for circuits of unitary gates** (Gottesman, Theorem 15.5 and
Lemma 15.7), for any fault-tolerant protocol, any input state of the circuit and any mixed state of
the bath. -/
theorem exists_level_statDist_unitary (hK : K.IsFT t) (ht : 1 ≤ t) (s : KSpec A Out)
    (hs : ∀ j, Subsingleton (A.O (s.circ.prog.sh j))) {p : ℝ} (hp : 0 ≤ p)
    (hlt : p < K.cohThreshold t) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin ((K.lev s L).n + 2)) →
        H₀ →L[ℂ] StateSp ((K.lev s L).circ.Rec × ((K.lev s L).B → Lb)) H),
      IsSpanFamily (K.lev s L).circ.runSpan Wt p → ∀ {ι : Type} (ρ : BathMixture H₀ ι),
        (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ (K.lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_mixed hK ht s (s.circ.isPure_of_subsingleton hs) hp hlt hε

end Kit

/-! ### The Steane kit -/

namespace SteaneKit

open Kit

variable {u : Prop}

/-- **The threshold of the Steane kit** for families of fault-path operators: extended rectangles
of at most `1010` locations give `1 / (1010 · 1009 · 16)`. -/
theorem steane_cohThreshold : (steaneKit u).cohThreshold 1 = 1 / 16305440 := by
  have h : (steaneKit u).recSize 1 = 1010 := by
    rw [recSize, steane_exRec_bound]
    norm_num
  have hc : truncConst 1010 1 = 16305440 := by norm_num [truncConst, Nat.choose_two_right]
  rw [cohThreshold, h, hc, thresholdRate, Nat.cast_one, div_one, Real.rpow_neg_one]
  norm_num

/-- **The threshold theorem for the Steane protocol from Lemma 15.7** (Gottesman, Theorem 15.5):
for circuits of unitary gates over the alphabet of the Steane kit, any input state and any mixed
state of the bath, below the rate `1 / 16305440`. -/
theorem steane_exists_level_statDist (hu : ¬u) {Out : Type} [Fintype Out] [DecidableEq Out]
    (s : KSpec (alphabet u) Out) (hs : ∀ j, Subsingleton ((alphabet u).O (s.circ.prog.sh j)))
    {p : ℝ} (hp : 0 ≤ p) (hlt : p < 1 / 16305440) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ (H₀ : Type*) [NormedAddCommGroup H₀] [NormedSpace ℂ H₀]
      (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
      (Wt : Finset (Fin (((steaneKit u).lev s L).n + 2)) → H₀ →L[ℂ]
        StateSp (((steaneKit u).lev s L).circ.Rec × (((steaneKit u).lev s L).B → F2)) H),
      IsSpanFamily ((steaneKit u).lev s L).circ.runSpan Wt p →
        ∀ {ι : Type} (ρ : BathMixture H₀ ι), (ρ.avg fun h => ‖(∑ Φ, Wt Φ) h‖ ^ 2) = 1 →
        statDist (ρ.law fun h => outDistQ ((steaneKit u).lev s L).circ.readR ((∑ Φ, Wt Φ) h))
          s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_unitary (steane_isFT hu) le_rfl s hs hp
    (by rwa [steane_cohThreshold]) hε

end SteaneKit

end HilbertMB
