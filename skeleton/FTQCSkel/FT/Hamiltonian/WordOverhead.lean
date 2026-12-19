/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.RwThreshold
import FTQCLean.FT.Hamiltonian.GateSetThreshold
import FTQCSkel.FT.Hamiltonian.OverheadRounds

/-!
# Theorem 15.5 in the Hamiltonian model with an explicit size bound

Theorem 15.5 (p. 309) in the Hamiltonian model of Definition 15.2 (p. 308), with its overhead
clause in a first form: the number of rounds of distillation and the level of the scheduled
tower are chosen in closed form (`QHam.exists_rounds_level_le`), and the simulation of a word of
`k` gates on `m` qubits within statistical distance `ε` has at most
`K T² log (2 + T / ε) ^ 29` locations, `T = k + 2 m`, with `K` an absolute constant.

The bound is quadratic in `T`: the level `0` of the scheduled tower has one location per time
step. This falls short of the book's claim of an overhead polylogarithmic in `T / ε`, that is, a
size linear in `T` up to the polylogarithmic factor.

## Main statements

* `QHam.ffSimulates_wlev_of_one_le`: every level simulates the word within distance `1`.
* `QHam.thm155WordDistance_overhead`, `QHam.thm155WordDistance_mixed_overhead`: Clifford + `T`
  words, from a unit vector and from a mixed state of the bath.
* `QHam.thm155GateSetDistance_overhead`, `QHam.thm155GateSetDistance_mixed_overhead`: circuits
  over a finite gate set, with `K T² log (2 + T / ε) ^ 37`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Theorem 15.5 (p. 309); Section 15.1.1.
-/

open Matrix Finset

open scoped ComplexOrder

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower CDist MagicRealize MagicTwirl GateTeleportation
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded HilbertMB.MemTower

universe u

/-- **The initial state of a level of the scheduled tower has norm one**: the encoded perfect
magic states, the register `|0⟩` on every other cell and a normalized state `h₀` of the bath. -/
theorem norm_vec_isoM_tT {Out : Type} {R : Type} [Fintype R] [DecidableEq R]
    {A : FCircuit Out} (M : MagicIn A R) (n : ℕ) {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {h₀ : H} (hh₀ : ‖h₀‖ = 1) :
    ‖(vec 0 (isoM (jlevelW M n).ι *ᵥ tT) h₀ :
      StateSp (Cfg ((jlevelW M n).toI sigmaT).B.L ((jlevelW M n).toI sigmaT).B.Q) H)‖ = 1 := by
  have h1 := QRead.norm_vec_zero (L := ((jlevelW M n).toI sigmaT).B.L)
    (isoM (jlevelW M n).ι *ᵥ tT) h₀
  have h2 : ∑ y, ‖(isoM (jlevelW M n).ι *ᵥ tT) y‖ ^ 2 = 1 := by
    have h3 := (isDensity_embed (jgood_levelW M n).inj isDensity_sigmaT).trace_eq
    rw [sigmaT, embed_vecMulVec, Matrix.trace_vecMulVec] at h3
    rw [← re_dotProduct_star', h3, Complex.one_re]
  rw [h2, one_mul, hh₀] at h1
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp h1

/-- **Every level of the scheduled tower of a word simulates the word within statistical
distance `ε ≥ 1`** in the Hamiltonian model: the model exists at every coupling strength, its
evolution preserves the norm, and two probability distributions are within distance `1`. -/
theorem ffSimulates_wlev_of_one_le (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) (r n : ℕ)
    {η ε : ℝ} (hη : 0 ≤ η) (hε : 1 ≤ ε) :
    FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n) (isoM (wlev gl r n).ι *ᵥ tT)
      (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) η ε := by
  intro HB hB hBm hBc g hgs hgm hgc hgη
  obtain ⟨Mh, h1, h2, -, -, h5⟩ :=
    exists_ffHamModelW _ isDensity_sigmaT n HB hB hBm hBc g hgs hgm hgc hη hgη
  refine ⟨Mh, h1, h2, h5, fun h₀ hh₀ => ?_⟩
  have hΨ := norm_vec_isoM_tT (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)) n hh₀
  have hE := norm_evolution_eq_one ((jgood_levelW _ n).igood isDensity_sigmaT) Mh hΨ
  exact (statDist_le_one (isProbDist_outDistQ _ hE) (FProg.isProbDist_wordLaw gl)).trans hε

-- SKEL unit=g15.oh_word size=M route=thm155WordDistance_rw with exists_rounds_level_le
/-- **Theorem 15.5 in the Hamiltonian model for words of Clifford and `T` gates, with the
statistical distance and an explicit size** (Gottesman, Theorem 15.5, p. 309, in the model of
Definition 15.2). There are a threshold `pT > 0` and a constant `K` with the following property.
Take any bath `H`, any word `gl` of `k` Clifford gates and `T`, `T†` on the register `|0…0⟩` of
`m` qubits, any coupling strength `η < pT` and any `ε > 0`. Then there are a number `r` of
rounds of distillation and a level `n` of the scheduled tower of the word, with at most
`K T² log (2 + T / ε) ^ 29` locations, `T = k + 2 m`, such that for every continuous
self-adjoint Hamiltonian of the bath and every continuous self-adjoint coupling of each qubit to
the bath of norm at most `η`, there is a Hamiltonian model with feed-forward of the level with
its constructed schedule in which, from every normalized state of the bath, the distribution of
the outcomes is within statistical distance `ε` of the output distribution of the word.

Restrictions with respect to the book's statement:

* the size is quadratic in `T`, not linear up to the polylogarithmic factor as the book claims:
  the level `0` is scheduled with one location per time step;
* the others are those of `QHam.thm155WordDistance_rw`: exact words of Clifford gates and `T`,
  `T†` with perfect raw `|T⟩` states on the leaves of the factories; a qubit is coupled to the
  bath from its first location to its last; the controller is noiseless and instantaneous; the
  Hamiltonians are bounded and continuous; the initial state of the bath is pure (removed in
  `QHam.thm155WordDistance_mixed_overhead`). -/
theorem thm155WordDistance_overhead : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) ε ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨a, b, ha, hb, hab⟩ := exists_statDist_distillW_le_rw.{u}
  obtain ⟨K, hK, hrn⟩ := exists_rounds_level_le hb
  refine ⟨1 / (13440 * a * b), by positivity, K, hK,
    fun H _ _ _ ι _ _ gl η hη0 hηT δ hδ => ?_⟩
  obtain ⟨r, n, hsz, hacc⟩ := hrn gl.length (Fintype.card ι) hδ
  set F := compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth r)
  have hBL : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L ≤
      locB r gl.length (Fintype.card ι) := by
    have := card_compW_ccirc_le gl.get r
    omega
  refine ⟨r, n, le_trans ?_ hsz, ?_⟩
  · exact_mod_cast (card_jlevelW_le F n).trans
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hBL 2)))
  rcases lt_or_ge 1 δ with hδ1 | hδ1
  · exact ffSimulates_wlev_of_one_le H gl r n hη0 hδ1.le
  obtain ⟨hr, hlev⟩ := hacc hδ1
  have hηa : 2 * (a * (2 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hηb : 3360 * (b * (4 * η)) ≤ 1 := by
    rw [lt_div_iff₀ (by positivity)] at hηT
    nlinarith
  have hb0 : 0 < b := by linarith
  have hN₀ : (Fintype.card (jlevelW F 0).B.L : ℝ) ≤
      3 * (locB r gl.length (Fintype.card ι) : ℝ) ^ 2 := by
    have h := card_jlevelW_le F 0
    rw [pow_zero, one_mul] at h
    exact_mod_cast h.trans (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hBL 2))
  set N₀ : ℝ := (Fintype.card (jlevelW F 0).B.L : ℝ)
  set N := Fintype.card (comp (ccirc gl.get) (cmag gl.get) (Fac.depth r)).C.L
  have hN : N ≤ locB r gl.length (Fintype.card ι) := by
    have := QCohU.card_comp_ccirc_le gl r
    unfold locB
    exact_mod_cast this
  obtain ⟨hn1, hn2, hn3⟩ := hlev N₀ (a * (2 * η)) N (by positivity) (by linarith)
    (by positivity) hN₀ hN
  have hr' := hr _ (card_TIdx_le gl.get)
  set ε : ℝ := δ / 9 with hε
  have hε0 : 0 < ε := by positivity
  have hε1 : 9 * ε ≤ 1 := by rw [hε]; linarith
  have hεδ : 9 * ε ≤ δ := by rw [hε]; linarith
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
    (pow_le_pow_left₀ (by linarith) (by linarith) _).trans hr'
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

/-- **Theorem 15.5 for words of Clifford and `T` gates, with the statistical distance, a mixed
initial state of the bath and an explicit size** (Gottesman, Theorem 15.5, p. 309):
`QHam.thm155WordDistance_overhead` with the outcome distribution from every mixed state of the
bath. The size `K T² log (2 + T / ε) ^ 29` is quadratic in `T`, which falls short of the book's
claim; the other restrictions are those of `QHam.thm155WordDistance_mixed`. -/
theorem thm155WordDistance_mixed_overhead : ∃ pT : ℝ, 0 < pT ∧ ∃ K : ℝ, 0 ≤ K ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      {ι : Type} [Fintype ι] [DecidableEq ι] (gl : List (RGate ι)) {η : ℝ}, 0 ≤ η → η < pT →
      ∀ {ε : ℝ}, 0 < ε → ∃ r n : ℕ,
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 29 (gl.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1)))
          η ε := by
  obtain ⟨pT, hpT, K, hK, h⟩ := thm155WordDistance_overhead.{u}
  refine ⟨pT, hpT, K, hK, fun H _ _ _ ι _ _ gl η hη0 hηT ε hε => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := h H gl hη0 hηT hε
  exact ⟨r, n, h1, h2.mixed⟩

section GateSet

variable {G : Type} {ν : G → Type} [∀ g, Fintype (ν g)] [∀ g, DecidableEq (ν g)]

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance and an
explicit size** (Gottesman, Theorem 15.5, p. 309, in the model of Definition 15.2, with
Section 15.1.1). There is a threshold `pT > 0`, and for every finite gate set `U` of unitary
gates, each on at least one qubit, a constant `K`, with the following property. Take any bath
`H`, any circuit `c` of `N` gates of the set on the register `|0…0⟩` of `m` qubits, any coupling
strength `η < pT` and any `ε > 0`. Then there are a Clifford + `T` word `gl`, a number `r` of
rounds of distillation and a level `n` of the scheduled tower of the word, with at most
`K T² log (2 + T / ε) ^ 37` locations, `T = N + 2 m`, that simulates the measurement
distribution of `c` within statistical distance `ε` in the Hamiltonian model with coupling
strength `η`.

Restrictions with respect to the book's statement: the size is quadratic in `T`, not linear up
to the polylogarithmic factor as the book claims; the others are those of
`QHam.thm155GateSetDistance`. -/
theorem thm155GateSetDistance_overhead : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) ε ∧
        FFSimulates H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, K₁, hK₁, h⟩ := thm155WordDistance_overhead.{u}
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K₂, hK₂, hw⟩ := FProg.exists_word_approx U
  obtain ⟨K, hK, hcomp⟩ := quadBound_comp hK₁ hK₂
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, hlen, hgl⟩ := hw c (half_pos hε)
  obtain ⟨r, n, hsz, hS⟩ := h H gl hη0 hηT (half_pos hε)
  exact ⟨gl, r, n, hsz.trans (hcomp c.length gl.length (Fintype.card ι) hε hlen),
    hS.triangle hgl (by linarith)⟩

/-- **Theorem 15.5 for circuits over a finite gate set, with the statistical distance, a mixed
initial state of the bath and an explicit size**: `QHam.thm155GateSetDistance_overhead` with the
outcome distribution from every mixed state of the bath. The size `K T² log (2 + T / ε) ^ 37`
is quadratic in `T`, which falls short of the book's claim; the other restrictions are those of
`QHam.thm155GateSetDistance_mixed`. -/
theorem thm155GateSetDistance_mixed_overhead : ∃ pT : ℝ, 0 < pT ∧
    ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      [Finite G] [∀ g, Nonempty (ν g)] (U : ∀ g, Matrix.unitaryGroup (ν g → F2) ℂ),
      ∃ K : ℝ, 0 ≤ K ∧ ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (c : List (Σ g, ν g ↪ ι))
        {η : ℝ}, 0 ≤ η → η < pT → ∀ {ε : ℝ}, 0 < ε → ∃ (gl : List (RGate ι)) (r n : ℕ),
        (Fintype.card (wlev gl r n).B.L : ℝ) ≤
          quadBound K 37 (c.length + 2 * Fintype.card ι) ε ∧
        FFSimulatesMixed H ((wlev gl r n).toI sigmaT) (wtim gl r n)
          (isoM (wlev gl r n).ι *ᵥ tT) (FProg.gateSetLaw U c) η ε := by
  obtain ⟨pT, hpT, h⟩ := thm155GateSetDistance_overhead.{u} (G := G) (ν := ν)
  refine ⟨pT, hpT, fun H _ _ _ _ _ U => ?_⟩
  obtain ⟨K, hK, hw⟩ := h H U
  refine ⟨K, hK, fun {ι} _ _ c η hη0 hηT ε hε => ?_⟩
  obtain ⟨gl, r, n, hsz, hS⟩ := hw c hη0 hηT hε
  exact ⟨gl, r, n, hsz, hS.mixed⟩

end GateSet

end QHam
