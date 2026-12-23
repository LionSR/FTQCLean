/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicRates
import FTQCLean.FT.Hamiltonian.UnivRates
import FTQCLean.FT.Hamiltonian.UnivModel
import FTQCLean.FT.LateMagic.Tower
/-!
# Rates and Hamiltonian models of the tower with late magic states

Lemma 15.7 (Gottesman, eqs. (15.91)-(15.96)) and the Hamiltonian model of Definition 15.2 for the
tower `LateMagic.jlevelW`: the statements of `QHam.exists_rates_jpushW` and
`QHam.exists_ffHamModelW` for the schedule with late encoders. The bounds of one level are those
of `QHam.isLocallyBounded_jbad_fillW`, which hold for the invariants `LateMagic.JGood`.
-/

open Matrix Finset

namespace LateMagic

open Matrix Finset
open CSSTower HTower STower ATower MTower MInj QCoh CoherentTower AmplitudeRep
open DagExRec
open Finset
open CSSTower HTower STower ATower MTower MInj QCoh
open QCoh CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
open MTower MInj
open QHam MInj

universe u

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Lemma 15.7 for one level of the scheduled tower with magic states, explicit constants**:
the rates `(c, ω)` at the level `n + 1` give the rates `(a c², (1 + ω) (1 + 259274 c) - 1)` at
the level `n`, with `a = QHam.rateA`, if `a c ≤ 1`. -/
theorem isLocallyBounded_jbadW {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] (M : MagicIn A R) {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    (n : ℕ) (Wt : Finset (jlevelW M (n + 1)).B.L → E) {c ω : ℝ} (hc : 0 ≤ c) (hω : 0 ≤ ω)
    (hac : rateA * c ≤ 1) (hW : IsLocallyBounded Wt (rate2 (jlevelW M (n + 1)) c ω)) :
    IsLocallyBounded
      (fun Ω : Finset (jlevelW M n).B.L =>
        ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ)
      (rate2 (jlevelW M n) (rateA * c ^ 2) ((1 + ω) * (1 + 259274 * c) - 1)) :=
  isLocallyBounded_jbad_fillW (jlevelW M n) (jgood_levelW M n)
    ((jlevelW M n).linjTime (jtimeW M n)) (fun s F hF => by
      classical
      refine (card_le_card fun x hx => ?_).trans (card_fibre_lnextW_le M n s)
      exact mem_filter.mpr ⟨mem_univ _, hF x hx⟩) Wt hc hω hac hW

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **The induction behind `QHam.exists_rates_jpushW`**, with the constants `a = QHam.rateA`
and `b = 259274` of one level: the rates `(c, ω)` at the level `n` give the rates
`4 N (a c) ^ (2 ^ n)` and `(1 + ω) (1 + 2 b c) (1 + 4 N (a c) ^ (2 ^ n)) - 1` in the circuit. -/
theorem isLocallyBounded_jpushW_rateA {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R]
    [DecidableEq R] (M : MagicIn A R) {E : Type u} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] :
    ∀ (n : ℕ) (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω →
      rateA * c ≤ 1 / 4 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n ≤ 1 / 4 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlevel0 M) (4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n)
          ((1 + ω) * (1 + 2 * 259274 * c) *
            (1 + 4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ n) - 1)) := by
  have hA : rateA = 543825737170560 := rateA_eq
  intro n
  induction n with
  | zero =>
    intro Wt c ω hc hω hrc hN hW
    rw [pow_zero, pow_one] at hN ⊢
    have h := isLocallyBounded_wattr_fillW (jlevel0 M) A.rk
      (K := Fintype.card (jlevelW M 0).B.L) (Wt := Wt) (fun _ F _ => card_le_univ F) hc hω hW
    have h0 : 1 ≤ (1 + c) ^ Fintype.card (jlevelW M 0).B.L := one_le_pow₀ (by linarith)
    have h0' : 1 ≤ (1 + c) ^ (Fintype.card (jlevelW M 0).B.L + 1) := one_le_pow₀ (by linarith)
    refine h.mono_rate (rate2_nonneg _ (by linarith) (by nlinarith)) fun l => ?_
    have hN1 : 1 ≤ Fintype.card (jlevelW M 0).B.L :=
      Fintype.card_pos_iff.mpr ⟨(Sum.inl l : (jlevelW M 0).B.L)⟩
    obtain ⟨h1, h2⟩ := jpushW_base_arith hc hω (u := 2 * 259274 * c) (by positivity)
      (by rw [hA]; norm_num) hN1 hrc hN
    exact rate2_le_rate2 _ h1 h2 l
  | succ n ih =>
    intro Wt c ω hc hω hrc hN hW
    have hac : rateA * c ≤ 1 := by linarith
    have hstep := isLocallyBounded_jbadW M n Wt hc hω hac hW
    have hX : (rateA * (rateA * c ^ 2)) ^ 2 ^ n = (rateA * c) ^ 2 ^ (n + 1) := by
      rw [show rateA * (rateA * c ^ 2) = (rateA * c) ^ 2 by ring, ← pow_mul, pow_succ']
    have hrc0 : 0 ≤ rateA * c := by rw [hA]; positivity
    have hω' : 0 ≤ (1 + ω) * (1 + 259274 * c) - 1 := by nlinarith
    have h := ih _ (c := rateA * c ^ 2) (by rw [hA]; positivity) hω'
      (by rw [show rateA * (rateA * c ^ 2) = (rateA * c) ^ 2 by ring]; nlinarith)
      (by rw [hX]; exact hN) hstep
    have he : jpushW M (n + 1) Wt = jpushW M n
        (fun Ω => ∑ Φ with jbadW (jlevelW M n) (jtimeW M n) Φ = Ω, Wt Φ) := by
      funext Ω
      exact sum_filter_comp_eq (jbadW (jlevelW M n) (jtimeW M n)) (jbadToW M n) Wt Ω
    rw [he]
    rw [hX] at h
    have hY : 0 ≤ 4 * (Fintype.card (jlevelW M 0).B.L : ℝ) * (rateA * c) ^ 2 ^ (n + 1) := by
      positivity
    refine h.mono_rate (rate2_nonneg _ hY (by
      have : 0 ≤ (1 + 2 * 259274 * (rateA * c ^ 2)) := by rw [hA]; positivity
      have : 0 ≤ (1 + ((1 + ω) * (1 + 259274 * c) - 1)) := by linarith
      have : 1 ≤ (1 + ((1 + ω) * (1 + 259274 * c) - 1)) *
          (1 + 2 * 259274 * (rateA * c ^ 2)) := by
        refine one_le_mul_of_one_le_of_one_le (by linarith) ?_
        have : 0 ≤ rateA * c ^ 2 := by rw [hA]; positivity
        linarith
      nlinarith)) (rate2_le_rate2 _ le_rfl ?_)
    exact jpushW_step_arith hc hω (by norm_num) hY (by linarith)
      (by rw [hA] at hrc; nlinarith)

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- **Lemma 15.7 for the scheduled tower with magic states, concatenated.** There are constants
`a, b ≥ 1` such that, in every tower with `N` locations at the level `0` with its waits, if the
fault-path operators of the level `n` are locally bounded with the rates `c` and `ω ≤ 1`,
`a c ≤ 1` and `N (a c) ^ (2 ^ n) ≤ 1`, the operators grouped by their bad set in the circuit
are locally bounded with the rate `N (a c) ^ (2 ^ n)` at the ordinary locations and
`b (ω + c + N (a c) ^ (2 ^ n))` at the first locations on the register qubits. -/
theorem exists_rates_jpushW : ∃ a b : ℝ, 1 ≤ a ∧ 1 ≤ b ∧
    ∀ {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R] (M : MagicIn A R)
      {E : Type u} [SeminormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ)
      (Wt : Finset (jlevelW M n).B.L → E) {c ω : ℝ}, 0 ≤ c → 0 ≤ ω → ω ≤ 1 → a * c ≤ 1 →
      (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n ≤ 1 →
      IsLocallyBounded Wt (rate2 (jlevelW M n) c ω) →
      IsLocallyBounded (jpushW M n Wt)
        (rate2 (jlevel0 M) ((Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n)
          (b * (ω + c + (Fintype.card (jlevelW M 0).B.L : ℝ) * (a * c) ^ 2 ^ n))) := by
  have hA : rateA = 543825737170560 := rateA_eq
  refine ⟨16 * rateA, 1037096, by rw [hA]; norm_num, by norm_num, ?_⟩
  intro Out A R _ _ M E _ _ n Wt c ω hc hω hω1 hac hN hW
  set N : ℝ := (Fintype.card (jlevelW M 0).B.L : ℝ) with hNdef
  have hN0 : 0 ≤ N := Nat.cast_nonneg _
  have hx0 : 0 ≤ rateA * c := by rw [hA]; positivity
  have h16 : (16 : ℝ) ≤ 16 ^ 2 ^ n := le_self_pow₀ (by norm_num) (by positivity)
  have hkey : 16 * (N * (rateA * c) ^ 2 ^ n) ≤ N * (16 * rateA * c) ^ 2 ^ n := by
    have e : (16 * rateA * c) ^ 2 ^ n = 16 ^ 2 ^ n * (rateA * c) ^ 2 ^ n := by
      rw [mul_assoc, mul_pow]
    rw [e]
    have : 0 ≤ N * (rateA * c) ^ 2 ^ n := by positivity
    nlinarith
  have hy : N * (rateA * c) ^ 2 ^ n ≤ 1 / 16 := by linarith
  have h := isLocallyBounded_jpushW_rateA M n Wt hc hω (by linarith) (by linarith) hW
  have hy0 : 0 ≤ 4 * N * (rateA * c) ^ 2 ^ n := by positivity
  have hu0 : 0 ≤ 2 * 259274 * c := by positivity
  have hu1 : 2 * 259274 * c ≤ 1 := by rw [hA] at hac; linarith
  refine h.mono_rate (rate2_nonneg _ hy0 (by
    have : 1 ≤ (1 + ω) * (1 + 2 * 259274 * c) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    nlinarith)) (rate2_le_rate2 _ (by linarith) ?_)
  set u := 2 * 259274 * c with hu
  set y := 4 * N * (rateA * c) ^ 2 ^ n with hydef
  have e : (1 + ω) * (1 + u) * (1 + y) - 1 = ω + u + y + ω * u + ω * y + u * y + ω * u * y := by
    ring
  have hy1 : y ≤ 1 := by rw [hydef]; linarith
  have h1 : ω * u ≤ u := mul_le_of_le_one_left hu0 hω1
  have h2 : ω * y ≤ y := mul_le_of_le_one_left hy0 hω1
  have h3 : u * y ≤ y := mul_le_of_le_one_left hy0 hu1
  have h4 : ω * u * y ≤ y := by
    have : ω * u ≤ 1 := by nlinarith
    exact mul_le_of_le_one_left hy0 this
  rw [e]
  linarith

end

section

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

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
      exact (exists_ffHamModel_fillW (jlevel0 M) A.rk (jgood_levelW M 0)
        M.sched (rank_jtimeW M 0) hσ HB hB hBm hBc g hgs hgm hgc hη hgη).imp
        fun _ h => h.2
    | succ n =>
      exact (exists_ffHamModel_fillW (jlevelW M n).next ((jlevelW M n).linjTime (jtimeW M n))
        (jgood_levelW M (n + 1)) (isSched_linjTime M n) (rank_jtimeW M (n + 1)) hσ HB hB hBm hBc
        g hgs hgm hgc hη hgη).imp fun _ h => h.2
  obtain ⟨Mh, h1, h2, h3, h4, h5⟩ := h
  refine ⟨Mh, h1, h2, h3, h4, fun j hj s hs => (h5 j hj s hs).trans ?_⟩
  refine sum_congr (filter_congr fun q _ => ⟨fun ⟨x, hx, hxj, hq⟩ => ?_, fun ha =>
    isFull_jtimeW M n j q ha⟩) fun _ _ => rfl
  exact ⟨⟨x, hx, hq, hxj.le⟩, ⟨x, hx, hq, hxj.ge⟩⟩

end

end LateMagic
