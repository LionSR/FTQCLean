/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.MagicThreshold
import FTQCLean.FT.LineCP5.UnivChannel
/-!
# Magic states prepared on the line under independent quantum operations

Gottesman, Section 15.2.2 (p. 284) with Sections 13.4 and 15.8.2: the line tower with the
non-Clifford resources prepared on the line (`BS5Inj.jltower`), every location a quantum
operation close to the ideal one, in Kraus form (`BS5Tower.UKNoise`, eq. (15.33)) and in
diamond norm (`BS5Tower.UDiamNoise`, eq. (15.31)). The bounds follow from the one for coherent
noise (`BS5Inj.exists_wrongProbJ_le`) by purification. The input of the physical circuit is the
pure state with the raw states on their sites and `|0⟩` elsewhere; no encoded state is given.

## Main statements

* `BS5Inj.exists_wrongProb_jk_le`, `BS5Inj.exists_level_wrongProb_jk`: Kraus amplitudes
  `q ≤ 10⁻⁶⁰`.
* `BS5Inj.exists_wrongProb_jdiam_le`, `BS5Inj.exists_level_wrongProb_jdiam`,
  `BS5Inj.exists_level_statDist_jdiam_det`: diamond distances `ε₀ ≤ 10⁻¹²⁰ / 4`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Section 15.8.2 (eqs. (15.31), (15.33)).
-/

open Finset Matrix QCoh CoherentTower BS5Tower BS5Line CSSLine
open CSSTower (Circuit Op Fault)

set_option synthInstance.maxSize 1024

namespace BS5Inj

/-- **The amplitudes of the line tower fall below every positive rate**: for `q ≤ 10⁻⁶⁰` and
`c₀ > 0`, the amplitude `cohRate q m` of the level `m` is at most `c₀` from some level on. -/
theorem exists_level_cohRate_le_of_pos {q : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 1 / 10 ^ 60) {c₀ : ℝ}
    (hc₀ : 0 < c₀) : ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → BS5Line.cohRate q m ≤ c₀ := by
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hc₀ (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n, fun m hm => (BS5Line.cohRate_le hq hq' m).trans ?_⟩
  have h1 : q ≤ 1 := hq'.trans (by norm_num)
  calc q / 2 ^ m ≤ 1 / 2 ^ m := by gcongr
    _ = (1 / 2) ^ m := (one_div_pow 2 m).symm
    _ ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
    _ ≤ c₀ := hn.le

/-- **The outcome law of independent noise in Kraus form on the raw input of the line tower is a
probability distribution**: the purified evolution is isometric and the raw input is a unit
vector. -/
theorem isProbDist_law_jk {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out}
    (M : MagicU A) {N₀ : ℕ} (e₀ : A.C.Q ≃ Fin N₀) (h0 : LineNN e₀ A.C.prog)
    {ψ : (A.C.Q → F2) → ℂ} (hψ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (hq : 0 ≤ q)
    {Kr : Type} [Fintype Kr] (N : UKNoise (jltower M e₀ m).X.lv Kr q) :
    IsProbDist (N.law (jinV M e₀ m ψ)) := by
  classical
  have hg := (jgood_jltower M e₀ h0 m).ug
  rw [← N.outDistQ_toUNoiseOfUGood hq hg _ (norm_bathVac Kr)]
  refine isProbDist_outDistQ _ ?_
  rw [UNoise.norm_evolution (N.toUNoiseOfUGood hq hg) hg
    (fun κ => (N.N κ).toQNoise_isIsometric hq) (QRead.vec_zero_clearOff _ _)]
  have h := QRead.norm_vec_zero (L := (jltower M e₀ m).X.lv.B.L) (jinV M e₀ m ψ) (bathVac Kr)
  rw [sum_norm_jinV, A.sum_norm_of_pure hψ, norm_bathVac, one_pow, one_mul] at h
  exact (pow_left_inj₀ (norm_nonneg _) zero_le_one two_ne_zero).mp (h.trans (one_pow 2).symm)

/-- **Magic states prepared on the line under independent noise in Kraus form, the bound at one
level** (Gottesman, Section 15.2.2 with eq. (15.33) and Section 13.4). With an absolute
constant `K`: if the universal circuit `A` with the magic register `M` tolerates fault paths up
to `η` for the rates `cohRate q m` off the first waits of the register and `K q` on them, the
level `m` of the line tower with the register encoded on the line, on the raw input, with every
independent noise in Kraus form with feed-forward of amplitude `q ≤ 10⁻⁶⁰`, gives an outcome
that the ideal circuit never produces with probability at most `η ^ 2`. -/
theorem exists_wrongProb_jk_le : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {q : ℝ} (_ : 0 ≤ q) (_ : q ≤ 1 / 10 ^ 60)
      {Kr : Type} [Fintype Kr] (N : UKNoise (jltower M e₀ m).X.lv Kr q) {η : ℝ}
      (_ : A.IsTolerant.{0} (regRate (M.R.image M.wl) (cohRate q m) (K * q)) η),
      ∑ o with A.bornLaw o = 0, N.law (jinV M e₀ m ψ) o ≤ η ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_wrongProbJ_le.{0}
  refine ⟨K, hK, ?_⟩
  intro Out _ _ A M N₀ e₀ h0 ψ hψ m q hq hq' Kr _ N η htol
  classical
  have hg := (jgood_jltower M e₀ h0 m).ug
  have h' := h M e₀ h0 hψ m hq hq' (N.toUNoiseOfUGood hq hg) (bathVac Kr) htol
  rw [norm_bathVac, mul_one] at h'
  rw [← N.outDistQ_toUNoiseOfUGood hq hg _ (norm_bathVac Kr), sum_outDistQ_filter]
  exact h'

/-- **Magic states prepared on the line under independent noise in Kraus form, the
threshold.** -/
theorem exists_level_wrongProb_jk : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) {q : ℝ} (_ : 0 ≤ q) (_ : q ≤ 1 / 10 ^ 60)
      {c₀ η₀ : ℝ} (_ : 0 < c₀)
      (_ : ∀ c, 0 ≤ c → c ≤ c₀ → A.IsTolerant.{0} (regRate (M.R.image M.wl) c (K * q)) η₀),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ {Kr : Type} [Fintype Kr]
        (N : UKNoise (jltower M e₀ m).X.lv Kr q),
        ∑ o with A.bornLaw o = 0, N.law (jinV M e₀ m ψ) o ≤ η₀ ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_wrongProb_jk_le
  refine ⟨K, hK, ?_⟩
  intro Out _ _ A M N₀ e₀ h0 ψ hψ q hq hq' c₀ η₀ hc₀ htol
  obtain ⟨m₀, hm₀⟩ := exists_level_cohRate_le_of_pos hq hq' hc₀
  exact ⟨m₀, fun m hm Kr _ N => h M e₀ h0 hψ m hq hq' N
    (htol _ (BS5Line.cohRate_nonneg hq m) (hm₀ m hm))⟩

/-- **Magic states prepared on the line under independent noise close to ideal in diamond norm,
the bound at one level** (Gottesman, Section 15.2.2 with eq. (15.31) and Section 13.4): the
same for every noise whose locations are channels within `ε₀ ≤ 10⁻¹²⁰ / 4` of the ideal ones
in diamond norm, with the rates of the Kraus amplitude `2 √ε₀`. -/
theorem exists_wrongProb_jdiam_le : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) (m : ℕ) {ε₀ : ℝ} (_ : 0 ≤ ε₀)
      (_ : ε₀ ≤ 1 / (4 * 10 ^ 120)) (N : UDiamNoise (jltower M e₀ m).X.lv ε₀) {η : ℝ}
      (_ : A.IsTolerant.{0} (regRate (M.R.image M.wl) (cohRate (2 * Real.sqrt ε₀) m)
        (K * (2 * Real.sqrt ε₀))) η),
      ∑ o with A.bornLaw o = 0, N.law (jinV M e₀ m ψ) o ≤ η ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_wrongProb_jk_le
  refine ⟨K, hK, ?_⟩
  intro Out _ _ A M N₀ e₀ h0 ψ hψ m ε₀ hε₀ hε₀' N η htol
  have hg := (jgood_jltower M e₀ h0 m).ug
  rw [← N.law_toUKNoiseOfUGood hε₀ hg]
  exact h M e₀ h0 hψ m (by positivity) (BS5Line.two_mul_sqrt_le hε₀') _ htol

/-- **Magic states prepared on the line under independent noise close to ideal in diamond norm,
the threshold** (Gottesman, Section 15.2.2 with Section 15.8.2 and Section 13.4). With the
absolute constant `K`: if the universal circuit `A` tolerates fault paths up to `η₀` for the
rates `2 K √ε₀` on the first waits of its register and every small enough rate on the other
locations, then from some level on the line tower with the register encoded on the line, on
the raw input, with every noise whose locations are channels within `ε₀ ≤ 10⁻¹²⁰ / 4` of the
ideal ones in diamond norm, gives an outcome that the ideal circuit never produces with
probability at most `η₀ ^ 2`. -/
theorem exists_level_wrongProb_jdiam : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ} (_ : 0 ≤ ε₀) (_ : ε₀ ≤ 1 / (4 * 10 ^ 120))
      {c₀ η₀ : ℝ} (_ : 0 < c₀)
      (_ : ∀ c, 0 ≤ c → c ≤ c₀ →
        A.IsTolerant.{0} (regRate (M.R.image M.wl) c (K * (2 * Real.sqrt ε₀))) η₀),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (jltower M e₀ m).X.lv ε₀,
        ∑ o with A.bornLaw o = 0, N.law (jinV M e₀ m ψ) o ≤ η₀ ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_level_wrongProb_jk
  refine ⟨K, hK, ?_⟩
  intro Out _ _ A M N₀ e₀ h0 ψ hψ ε₀ hε₀ hε₀' c₀ η₀ hc₀ htol
  obtain ⟨m₀, hm₀⟩ := h M e₀ h0 hψ (by positivity) (BS5Line.two_mul_sqrt_le hε₀') hc₀ htol
  refine ⟨m₀, fun m hm N => ?_⟩
  rw [← N.law_toUKNoiseOfUGood hε₀ (jgood_jltower M e₀ h0 m).ug]
  exact hm₀ m hm _

/-- **The same as a statistical distance, for a deterministic outcome**: if the ideal circuit
has one outcome, the outcome distribution of every high level is within `η₀ ^ 2` of the ideal
one. -/
theorem exists_level_statDist_jdiam_det : ∃ K : ℝ, 1 ≤ K ∧
    ∀ {Out : Type} [Fintype Out] [DecidableEq Out] {A : UCirc Out} (M : MagicU A) {N₀ : ℕ}
      (e₀ : A.C.Q ≃ Fin N₀) (_ : LineNN e₀ A.C.prog) {ψ : (A.C.Q → F2) → ℂ}
      (_ : A.ρ = vecMulVec ψ (star ψ)) {ε₀ : ℝ} (_ : 0 ≤ ε₀) (_ : ε₀ ≤ 1 / (4 * 10 ^ 120))
      {o : Out} (_ : ∀ o', o' ≠ o → A.bornLaw o' = 0) {c₀ η₀ : ℝ} (_ : 0 < c₀)
      (_ : ∀ c, 0 ≤ c → c ≤ c₀ →
        A.IsTolerant.{0} (regRate (M.R.image M.wl) c (K * (2 * Real.sqrt ε₀))) η₀),
      ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ N : UDiamNoise (jltower M e₀ m).X.lv ε₀,
        statDist (N.law (jinV M e₀ m ψ)) A.bornLaw ≤ η₀ ^ 2 := by
  obtain ⟨K, hK, h⟩ := exists_level_wrongProb_jdiam
  refine ⟨K, hK, ?_⟩
  intro Out _ _ A M N₀ e₀ h0 ψ hψ ε₀ hε₀ hε₀' o hdet c₀ η₀ hc₀ htol
  obtain ⟨m₀, hm₀⟩ := h M e₀ h0 hψ hε₀ hε₀' hc₀ htol
  refine ⟨m₀, fun m hm N => ?_⟩
  have hg := (jgood_jltower M e₀ h0 m).ug
  have hd : IsProbDist (N.law (jinV M e₀ m ψ)) := by
    rw [← N.law_toUKNoiseOfUGood hε₀ hg]
    exact isProbDist_law_jk M e₀ h0 hψ m (by positivity) _
  rw [statDist_eq_sum_of_det hd A.isProbDist_bornLaw hdet]
  exact hm₀ m hm N

end BS5Inj
