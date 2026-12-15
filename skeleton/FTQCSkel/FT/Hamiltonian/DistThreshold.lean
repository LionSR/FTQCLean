/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistFactor

/-!
# Theorem 15.5 for Clifford + `T` words with the statistical distance

This file states and proves Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2
(p. 308), for words of Clifford and `T` gates, with the statistical distance as the measure of
the error: `QHam.Thm155WordDistance`.

The bad part of the model, and of every model obtained from it by reading the record through a
causal map, is bounded by Lemma 15.6 and the distillation bound (`QHam.exists_bad_le`). The good
slices factor through the consumer's law (`QHam.exists_qlaw_factor`). The gluing lemma
`QHam.statDist_le_of_qlaw` turns these into a statistical distance `e (2 + 2 e)`. The choice of
the number of rounds and of the level is that of `QHam.exists_threshold_word_hamiltonian`.

## Main statements

* `QHam.exists_bad_le`: the bound on the bad part.
* `QHam.exists_statDist_distillW_le`: the statistical distance at every number of rounds and
  every level.
* `QHam.thm155WordDistance`: Theorem 15.5 for words with the statistical distance.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 and Lemma 15.6 (p. 309), Lemma 15.7
(p. 312); Sections 13.2 and 13.4-13.5 for magic states.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

universe u

/-- **The bad part of the model and of its read models** (Lemma 15.6 with the distillation
bound). There are constants `a, b ≥ 1` with the following property. Take a model with
feed-forward of the level `n` of the scheduled tower of the composite circuit. Assume:
* its coupling terms have norm at most `η`;
* there are at most two of them at every location;
* `2 a η ≤ 1` and `N₀ (2 a η) ^ (2 ^ n) ≤ 1`.
Then the sum of its fault-path operators on the fault paths that are not good has norm at most
`(1 + c) ^ N (1 + malCost r ω) ^ K - 1`, with `c` and `ω` as in
`QHam.exists_wrongProbFF_distillW_le`. The same bound holds for every model obtained by reading
the record through a causal map. -/
theorem exists_bad_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ)
      {k : ℕ} (Mh : FFHamModel (lvn A M (Fac.depth r) n) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      (‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, Mh.W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) ∧
      ∀ (g : ((compW A M (Fac.depth r)).C.L → Bool) → (compW A M (Fac.depth r)).C.L → Bool)
        (hc : IsCausalMap (compW A M (Fac.depth r)) g),
        ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, (Mh.withCtrl g hc).W Ω‖ ≤
          (1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1 := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_rates_jpushW.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN
  set N₀ : ℝ := (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ)
  have hη0 : 0 ≤ η := (norm_nonneg _).trans (hη 0 0 ⟨le_rfl, Nat.cast_nonneg _⟩)
  have h2η0 : 0 ≤ 2 * η := by positivity
  have hg : IGood (compW A M (Fac.depth r)) (lvn A M (Fac.depth r) n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have key : ∀ Wt : Finset (lvn A M (Fac.depth r) n).B.L →
      CoherentTower.Op (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H,
      IsLocallyBounded Wt (fun l => locCount Mh.cloc Mh.steps (some l) * η) →
      ‖∑ Ω with ¬ goodW A M (Fac.depth r) n Ω, Wt Ω‖ ≤
        (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
          (1 + malCost r (b * (4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm -
            1 := by
    intro Wt hWt
    have hW : IsLocallyBounded Wt
        (rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η)) := by
      refine isLocallyBounded_of_le hWt (fun l => by positivity) fun l => ?_
      have e : rate2 (jlevelW (compMagic A M (Fac.depth r)) n) (2 * η) (2 * η) l = 2 * η := by
        unfold rate2; split_ifs <;> rfl
      rw [e]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hm l) hη0
    have hP := hab (compMagic A M (Fac.depth r)) n Wt h2η0 h2η0 h2η ha2 hN hW
    have hc : 0 ≤ N₀ * (a * (2 * η)) ^ 2 ^ n := by positivity
    have hω : 0 ≤ b * (2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n) := by positivity
    have hB := norm_sum_malSet_le A M r hc hω hP
    have e : 2 * η + 2 * η + N₀ * (a * (2 * η)) ^ 2 ^ n =
        4 * η + N₀ * (a * (2 * η)) ^ 2 ^ n := by ring
    rw [e] at hB
    refine (congrArg norm ?_).trans_le hB
    let dec : DecidablePred fun Φ : Finset (compW A M (Fac.depth r)).C.L =>
        ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ := fun Φ => inferInstance
    refine Eq.trans ?_ (@sum_jpushW _ _ _ _ _ _ _ (compMagic A M (Fac.depth r)) n Wt
      (fun Φ : Finset (compW A M (Fac.depth r)).C.L => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ Φ)
      dec).symm
    exact sum_congr (@filter_congr _ (fun Ω => ¬ goodW A M (Fac.depth r) n Ω)
      (fun Φ => ∃ S ∈ malSet A M (Fac.depth r), S ⊆ jbadToW (compMagic A M (Fac.depth r)) n Φ) _
      (fun Φ => dec (jbadToW (compMagic A M (Fac.depth r)) n Φ)) _ fun Ω _ => not_not)
      fun _ _ => rfl
  exact ⟨key Mh.W (Mh.isLocallyBounded_W hg hη), fun g hc =>
    key _ ((Mh.withCtrl g hc).isLocallyBounded_W (igood_withCtrl hg hc) hη)⟩

/-- **The Hamiltonian model on the scheduled tower with distillation factories, with the
statistical distance, at every number of rounds and every level.** There are constants
`a, b ≥ 1` with the following property. Take a circuit `A` consuming magic states, each fed by a
factory of `r` rounds, and a model with feed-forward of the level `n` of its scheduled tower,
under the hypotheses of `QHam.exists_bad_le`. Start from perfect raw magic states and a
normalized bath state. Then the distribution of the outcomes is within statistical distance
`e (2 + 2 e)` of the law of `A` on perfect magic states, where
`e = (1 + c) ^ N (1 + malCost r ω) ^ K - 1`. -/
theorem exists_statDist_distillW_le : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {H : Type u} [NormedAddCommGroup H]
      [InnerProductSpace ℂ H] [CompleteSpace H] {Rm : Type} [Fintype Rm] [DecidableEq Rm]
      (A : FCircuit Out) (M : MagicIn A Rm) (r n : ℕ) {k : ℕ}
      (Mh : FFHamModel ((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT) H k) {η : ℝ},
      (∀ i, ∀ s ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB i s‖ ≤ η) →
      (∀ l, locCount Mh.cloc Mh.steps (some l) ≤ 2) → 2 * η ≤ 1 → a * (2 * η) ≤ 1 →
      (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
        (a * (2 * η)) ^ 2 ^ n ≤ 1 →
      ∀ h₀ : H, ‖h₀‖ = 1 →
        statDist (outDistQ (fun p => (compW A M (Fac.depth r)).C.readout
            (((jlevelW (compMagic A M (Fac.depth r)) n).toI sigmaT).dec
              (regRec (jlevelW (compMagic A M (Fac.depth r)) n).B.prog p.1)))
            (Mh.evolution
              (vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀)))
          (A.adaptLaw (embed M.ι sigmaT)) ≤
          ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1) *
            (2 + 2 * ((1 + (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                (a * (2 * η)) ^ 2 ^ n) ^ Fintype.card (comp A M (Fac.depth r)).C.L *
              (1 + malCost r (b * (4 * η +
                (Fintype.card (jlevelW (compMagic A M (Fac.depth r)) 0).B.L : ℝ) *
                  (a * (2 * η)) ^ 2 ^ n))) ^ Fintype.card Rm - 1)) := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_bad_le.{u}
  refine ⟨a, b, ha, hb, ?_⟩
  intro Out _ _ H _ _ _ Rm _ _ A M r n k Mh η hη hm h2η ha2 hN h₀ hh₀
  obtain ⟨hB, hBF⟩ := hab A M r n Mh hη hm h2η ha2 hN
  have hg : IGood (compW A M (Fac.depth r)) (lvn A M (Fac.depth r) n) :=
    (jgood_levelW _ n).igood isDensity_sigmaT
  have hΨ : ‖(vec 0 (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀ :
      StateSp (Cfg (lvn A M (Fac.depth r) n).B.L (lvn A M (Fac.depth r) n).B.Q) H)‖ = 1 := by
    have h1 := QRead.norm_vec_zero (L := (lvn A M (Fac.depth r) n).B.L)
      (isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) h₀
    have h2 : ∑ y, ‖(isoM (jlevelW (compMagic A M (Fac.depth r)) n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
      have h3 := (isDensity_embed (jgood_levelW (compMagic A M (Fac.depth r)) n).inj
        isDensity_sigmaT).trace_eq
      rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
      rw [← re_dotProduct_star', h3, Complex.one_re]
    rw [h2, one_mul, hh₀] at h1
    exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1
  exact statDist_le_of_qlaw hg Mh (goodW A M (Fac.depth r) n) hΨ hB
    (fun f => hBF _ (isCausalMap_freeze _ _ _ f))
    (fun κ' => exists_qlaw_factor A M (Fac.depth r) n Mh h₀ κ')

/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2). The
simulation, its schedule and the model are constructed. There is a threshold `pT > 0` with the
following property. Take any bath `H`, any word `gl` of Clifford gates and `T`, `T†` on the
register `|0…0⟩`, any coupling strength `η < pT` and any `ε > 0`. Then there are a number `r`
of rounds of distillation and a level `n` of the scheduled tower of the word such that the
following holds. For every continuous self-adjoint Hamiltonian of the bath and every continuous
self-adjoint coupling of each qubit to the bath of norm at most `η`, there is a Hamiltonian model
with feed-forward of the level with its constructed schedule, in which every qubit is coupled to
the bath at all times between its first and its last location. From every normalized state of
the bath, the distribution of the outcomes is within statistical distance `ε` of the output
distribution of the word.

Restrictions with respect to the book's statement:

* exact words of Clifford gates and `T`, `T†`, the ancillas of the gates included. The raw
  magic states are perfect `|T⟩` on the input qubits of the factories at the physical level.
  Each is present from its first location, a wait followed by its encoders, which are coupled
  to the bath. A faulty preparation of the raw states is modelled by these locations only;
* the qubits of the computer at a time step are the alive ones: a qubit is coupled to the bath
  from its first location to its last, not before its preparation and not after its measurement
  (see the module docstring of `FTQCLean.FT.Hamiltonian.UnivThreshold`);
* the numbers `r` and `n` are not given in closed form. The level `0` is scheduled with one
  location per time step, so the size bound is quadratic in the size of the circuit with its
  factories;
* the controller is noiseless and instantaneous. The bath is any complete inner product space
  with a pure initial state. The Hamiltonian of the bath and the couplings are bounded,
  self-adjoint and continuous in time. The cells of the record are noiseless, as in
  Definition 15.2. -/
theorem thm155WordDistance : Thm155WordDistance.{u} := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le.{u}
  refine ⟨1 / (13440 * a * b), by positivity, fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  set ε : ℝ := min 1 δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith [min_le_left 1 δ]
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith [min_le_right 1 δ]
  obtain ⟨r, hr⟩ := exists_one_add_pow_two_pow_le (x := 1 / 2) (a := 210) (by norm_num)
    (by norm_num) (Fintype.card (TIdx gl.get)) hε0
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hx0 : 0 ≤ a * (2 * η) := by positivity
  have hlim : Filter.Tendsto (fun n : ℕ => N₀ * (a * (2 * η)) ^ 2 ^ n) Filter.atTop
      (nhds 0) := by
    have h1 : Filter.Tendsto (fun n : ℕ => (a * (2 * η)) ^ 2 ^ n) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hx0 (by linarith)).comp
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℕ) < 2))
    simpa using h1.const_mul N₀
  have hpow : Filter.Tendsto (fun n : ℕ => (1 + N₀ * (a * (2 * η)) ^ 2 ^ n) ^ N)
      Filter.atTop (nhds 1) := by
    simpa using (hlim.const_add 1).pow N
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((hpow.eventually (ge_mem_nhds (by linarith : 1 < 1 + ε))).and
    (hlim.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < 1 / (840 * b))))).and
    (hlim.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  refine ⟨r, n, ?_, ?_⟩
  · refine (card_jlevelW_le F n).trans (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_))
    have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
        locB r gl.length (Fintype.card ι) := by
      have := card_compW_ccirc_le gl.get r
      omega
    exact Nat.pow_le_pow_left h 2
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ :=
    exists_ffHamModelW F isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη0 hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  rw [← adaptLaw_ccirc_word]
  refine (hab (ccirc gl.get) (cmag gl.get) r n Mh h3 h4 (by nlinarith) (by linarith) hn3
    h₀ hh₀).trans ?_
  set c := N₀ * (a * (2 * η)) ^ 2 ^ n
  have hc0 : 0 ≤ c := by positivity
  have hbc : b * c ≤ 1 / 840 := by
    rw [le_div_iff₀ (by positivity)] at hn2
    linarith
  have hω0 : 0 ≤ b * (4 * η + c) := by positivity
  have hω : 210 * (b * (4 * η + c)) ≤ 1 / 2 := by nlinarith
  have hmal := malCost_le r hω0 (by linarith)
  have hmal0 := malCost_nonneg r hω0
  have hmal' : malCost r (b * (4 * η + c)) ≤ (1 / 2) ^ 2 ^ r / 210 :=
    hmal.trans (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) hω _)
      (by norm_num))
  have hQ : (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) ≤ 1 + ε :=
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr
  have hP1 : 1 ≤ (1 + c) ^ N := one_le_pow₀ (by linarith)
  have hQ1 : 1 ≤ (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) :=
    one_le_pow₀ (by linarith)
  have hPQ : (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^ Fintype.card (TIdx gl.get) - 1
      ≤ 3 * ε := by
    have := mul_le_mul hn1 hQ (by linarith) (by linarith)
    nlinarith
  have hPQ0 : 0 ≤ (1 + c) ^ N * (1 + malCost r (b * (4 * η + c))) ^
      Fintype.card (TIdx gl.get) - 1 := by nlinarith
  nlinarith

end QHam
