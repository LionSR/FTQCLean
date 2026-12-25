/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompiledDistilled
import FTQCLean.FT.Tower.CoolingTower
import FTQCLean.FT.Tower.DelayedMagic
import FTQCLean.FT.Tower.CliffordTowerBookkeeping

/-!
# Section 15 compositions over the tower with distilled magic states

Several Chapter 15 results of the library were proved over `MTower`, whose magic states are a
noiseless input encoded `l` times. This file re-derives them over the tower in which the magic
states are distilled inside the tower (`FTQCLean.FT.Tower.CausalTower`,
`CTower.distill_statDist_le`):
a Clifford circuit `A` with causal feed-forward consuming magic states, each fed by a factory `F`
of 15-to-1 distillation, the raw magic states `|T⟩` injected by noisy encoders at every level of
the tower (`MInj.jlevel (compMagic A M F) n`, abbreviated `DRec.dlv A M F n`). The only quantum
input is the raw states at the encoder inputs; the reference is the outcome distribution of `A`
on perfect magic states. The bound is
`dBound A M F n p = |L| p_th (p / p_th) ^ (2 ^ n) + |R| 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)`
(`r = F.dep`, `p_th = 1 / 327645`, valid for `p ≤ p_th / 2`).

## Main statements

* **Dephasing without fresh ancillas** (Gottesman, Section 15.4.3, p. 295):
  `DRec.distill_hoist_deph_statDist_le` (all preparations at the start, `Hoist.hoist` of every
  slice, dephasing `p_z` of every location and any `X`-free faults of the stored wires: within
  `dBound` at the rate `p + 2 p_z`), `DRec.distill_hoist_deph_lt` (any accuracy for
  `p + 2 p_z < p_th / 2`), non-vacuity `DRec.tInj_distilled_hoist_deph`.
* **Cooling instead of preparing** (Section 15.4.3, pp. 294–295): `DRec.distill_cool_statDist_le`,
  `DRec.distill_gad_cool_statDist_le` (no preparation at all, stored qubits in hot diagonal
  states cooled by generalized amplitude damping), `DRec.distill_ad_cool_lt` (**amplitude damping
  threshold with distilled magic states**: for `γ > 0`, `p < p_th / 2`, every `ε` is reached by
  some cooling time `k`, rounds `r` and level `n`), non-vacuity `DRec.tInj_distilled_ad_cool`.
* **Slow measurements** (Section 15.3.2, pp. 289–291):
  * `DRec.jLatent_jlevel`, `DRec.latent_dec_jlevel`: the controller of every level of any tower
    with injection (`MInj.jlevel`) has latency `D` in logical time if `A` has
    (`MTower.FLatent A D`); `DRec.JStamped.next`, `DRec.jStamped_jlevel`: the time stamps pass
    through the injection encoders and `FT`; `DRec.posLatent_jlevel` (**physical latency at every
    level of the tower with injection**); non-vacuity `DRec.tInjD_inj_posLatent` (the `T` gate
    with its `S` correction two steps after the measurement, latency `2` at every level).
  * `DRec.FacLatent`, `DistillTower.Fac.scale` (a factory run `c` times slower, latency `c`),
    `DRec.fLatent_compW` (the composite with factories has the latency of the consumer and of
    the factory), `DRec.dlv_latent`, `DRec.distill_latent_statDist_le`, `DRec.distill_latent_lt`
    (latency in time stamps at every level of the distilled tower, with the distillation
    bound), non-vacuity `DRec.tInjD_distilled_latent`. The physical-position version, with idle
    waits as noisy locations, is `FTQCLean.FT.Tower.PaddedFactory`.
* **The polylogarithmic overhead of the distilled tower** (Theorem 10.4 with Section 14.3.2):
  `DRec.exists_pow_two_pow_le` (doubly exponential decay at polynomial cost),
  `DRec.exists_rn_polylog`, `DRec.word_distilled_card_polylog` (for a Clifford + `T` word of `k`
  gates on `m` qubits: within `ε` with at most `450 x⁹ L` locations, `L = 300 y⁴ k + 4 k + 2 m + 1`,
  `y = max 1 (log (2 (k + 1) / ε) / log (1 / (3885 p)))`,
  `x = max 1 (log (2 L / (327645 ε)) / log (1 / (327645 p)))`, encoders and factories included),
  `DRec.compiled_distilled_polylog` (**end to end, unconditionally**: every target circuit of
  `T` gates, compiled by Solovay–Kitaev, within `ε` with `O(T polylog (T / ε))` physical
  locations).

## Restrictions

* As in `CTower`: Pauli faults (local stochastic, fixed in advance), the faults inside the
  factories union-bounded at the level `0`; CP faults are not covered.
* Hoisting and cooling act on the prepared qubits; the raw magic states at the encoder inputs are
  inputs, as in the distilled tower.
* `DRec.distill_latent_statDist_le` measures latency in time stamps (`Fac.scale` leaves idle time
  steps without locations, hence without idle noise); `FTQCLean.FT.Tower.PaddedFactory` fills
  them with waits.
* The two-line local version of the distilled tower is in `FTQCLean.FT.Tower.DistilledLocal`
  (`DLocal.local_distill_lt`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2–13.4, 14.3.2, 14.7 (Theorem 14.7), 15.1.2, 15.3.2, 15.4.3 and
Theorem 10.4.
-/

open Matrix Finset

namespace DRec

open CSSTower HTower STower ATower MTower MInj DistillTower

/-! ### The levels of the distilled tower -/

section Levels

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

/-- **The level `n` of the distilled tower**: the composite of `A` with a copy of the factory `F`
per magic qubit, its raw magic states injected at every level, as a level of the Clifford + `T`
tower whose register (the encoder inputs) holds the raw states `|T⟩`. -/
noncomputable abbrev dlv (n : ℕ) : ILevel (compW A M F) :=
  (MInj.jlevel (compMagic A M F) n).toI sigmaT

/-- The bound of `CTower.distill_statDist_le` at the rate `p`. -/
noncomputable def dBound (n : ℕ) (p : ℝ) : ℝ :=
  Fintype.card (compW A M F).C.L * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
    Fintype.card Rm * (105 ^ (2 ^ F.dep - 1) * (37 * p) ^ (2 ^ F.dep))

/-- `CTower.distill_statDist_le` with the bound `dBound`. -/
theorem distill_le (n : ℕ) {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlv A M F n).B) I)
    {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (dlv A M F n).physLaw (ν.real i).val x)
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ dBound A M F n p :=
  CTower.distill_statDist_le A M F n ν hp0 hp hν

omit [Fintype Out] [DecidableEq Out] in
/-- **Any accuracy below half the threshold**: for `p < p_th / 2` the bound `dBound` of the
`r`-round factories at the level `n` is below `ε` for some `r` and `n`. -/
theorem exists_dBound_lt {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, dBound A M (Fac.depth r) n p < ε := by
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Rm)
    (fun r => Fintype.card (compW A M (Fac.depth r)).C.L) hp0 hp hε
  refine ⟨r, n, ?_⟩
  unfold dBound
  rwa [Fac.dep_depth]

end Levels

/-! ### All preparations at the start: dephasing keeps the stored `|0⟩` fresh -/

section Hoist

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {I : Type} [Fintype I]

/-- **The dephasing threshold without fresh ancillas, with magic states distilled inside the
tower** (Gottesman, Section 15.4.3, p. 295, with Sections 13.4 and 14.7). The level `n` of the
distilled tower with all its preparations at the start (`Hoist.hoist` of every slice: one stored
wire per location, prepared in `|0⟩` before the computation), under dephasing `p_z` of every
location, any adversarial local stochastic Pauli noise of rate `p`, and any faults without `X`
flips of the stored wires (dephasing of any strength while they wait), has a physical outcome
distribution within `dBound` at the rate `p + 2 p_z` of the outcome distribution of `A` on perfect
magic states, if `p + 2 p_z ≤ p_th / 2`. -/
theorem distill_hoist_deph_statDist_le (n : ℕ) {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz)
    (h1 : pz ≤ 1) (hth : p + 2 * pz ≤ towerThreshold / 2)
    (ν : AdvNoise (snoisy (dlv A M F n).B) I) (hν : ∀ L, ν.rate L ≤ p) {J : Type} [Fintype J]
    (μ : J → ℝ) (hμ : ∑ j, μ j = 1) (G : J → (dlv A M F n).B.L → Fault)
    (hG : ∀ j x, (G j x).1.1.1 = false) :
    totalVariationDistance (Hoist.hDephPhysLawI (dlv A M F n) pz ν μ G)
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ dBound A M F n (p + 2 * pz) := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (dlv A M F n).B ν
    (fun _ => WaitReset.zCoin pz) (fun _ => WaitReset.zCoin_nonneg h0 h1)
    (fun _ => WaitReset.sum_zCoin pz) (fun _ => WaitReset.zFault) (fun _ => 2 * pz)
    (fun _ => sum_zCoin_zFault_le pz)
  have h := distill_le A M F n ν' (by linarith) hth fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl
  convert h using 2
  funext o
  unfold Hoist.hDephPhysLawI
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Hoist.hPhysLawI_eq, Hoist.hFault_of_noX _ _ _ (hG _)]
  rw [← Finset.sum_mul, ← Finset.mul_sum, hμ, mul_one, hw, hr]

/-- **The dephasing threshold without fresh ancillas, to any accuracy**: if
`p + 2 p_z < p_th / 2`, there are a number of rounds `r` and a level `n` such that the distilled
tower with all its preparations at the start is within `ε` of the outcome distribution of `A` on
perfect magic states, under every such noise and every dephasing of the stored wires. -/
theorem distill_hoist_deph_lt {p pz ε : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (hth : p + 2 * pz < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlv A M (Fac.depth r) n).B) I),
      (∀ L, ν.rate L ≤ p) → ∀ {J : Type} [Fintype J] (μ : J → ℝ), ∑ j, μ j = 1 →
      ∀ G : J → (dlv A M (Fac.depth r) n).B.L → Fault, (∀ j x, (G j x).1.1.1 = false) →
        totalVariationDistance (Hoist.hDephPhysLawI (dlv A M (Fac.depth r) n) pz ν μ G)
          (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  obtain ⟨r, n, h⟩ := exists_dBound_lt A M (by linarith : 0 ≤ p + 2 * pz) hth hε
  exact ⟨r, n, fun {I} _ ν hν {J} _ μ hμ G hG =>
    (distill_hoist_deph_statDist_le A M _ n hp0 h0 h1 hth.le ν hν μ hμ G hG).trans_lt h⟩

end Hoist

/-! ### Cooling instead of preparing -/

section Cool

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) {I : Type} [Fintype I]

/-- **No preparation at all, with magic states distilled inside the tower** (Gottesman,
Section 15.4.3, pp. 294-295, with Sections 13.4 and 14.7): every slice of the level `n` of the
distilled tower run without its preparations (`HCool.bodyC`), its stored qubits in diagonal states
of excited populations `e x ≤ q`, under any adversarial local stochastic Pauli noise of rate `p`,
has a physical outcome distribution within `dBound` at the rate `p + q` of the outcome
distribution of `A` on perfect magic states, if `p + q ≤ p_th / 2`. -/
theorem distill_cool_statDist_le (n : ℕ) {p q : ℝ} (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hth : p + q ≤ towerThreshold / 2) (e : (dlv A M F n).B.L → ℝ) (he0 : ∀ x, 0 ≤ e x)
    (he : ∀ x, e x ≤ q) (he1 : ∀ x, e x ≤ 1) (ν : AdvNoise (snoisy (dlv A M F n).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i * HCool.coolPhysLaw (dlv A M F n) e
        (ν.real i).val o)
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ dBound A M F n (p + q) := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (dlv A M F n).B ν
    (fun x => HCool.coolCoin (e x)) (fun x c => by cases c <;> simp [HCool.coolCoin, he0 x, he1 x])
    (fun x => by simp [HCool.coolCoin]) (HCool.coolFault (dlv A M F n).B) e
    (fun x => HCool.sum_coolFault_le _ (he0 x) x)
  have h := distill_le A M F n ν' (by linarith) hth fun L => by
    rw [hrate]
    exact add_le_add (hν L) (he L)
  convert h using 2
  funext o
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [HCool.coolPhysLaw_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hw, hr, HCool.wB, mul_assoc]
  rfl

/-- **Amplitude damping cooling, with magic states distilled inside the tower**: the stored
qubits start in any diagonal (hot) states of ground populations `η₀ x` and cool `k` steps under
generalized amplitude damping `γ` towards ground population `η`; if
`p + (1 - η) + (1 - γ) ^ k ≤ p_th / 2`, the physical outcome distribution is within `dBound` at
that rate of the outcome distribution of `A` on perfect magic states. -/
theorem distill_gad_cool_statDist_le (n : ℕ) {p γ η : ℝ} (hp0 : 0 ≤ p) (hγ : 0 ≤ γ)
    (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1) (k : ℕ)
    (hth : p + ((1 - η) + (1 - γ) ^ k) ≤ towerThreshold / 2) (η₀ : (dlv A M F n).B.L → ℝ)
    (h0 : ∀ x, 0 ≤ η₀ x) (h1 : ∀ x, η₀ x ≤ 1) (ν : AdvNoise (snoisy (dlv A M F n).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i *
        HCool.coolPhysLaw (dlv A M F n) (fun x => HCool.coolPop γ η k (η₀ x)) (ν.real i).val o)
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ dBound A M F n (p + ((1 - η) + (1 - γ) ^ k)) :=
  distill_cool_statDist_le A M F n hp0
    (by have := pow_nonneg (by linarith : 0 ≤ 1 - γ) k; linarith) hth _
    (fun x => HCool.coolPop_nonneg hγ hγ1 hη1 (h1 x) k)
    (fun x => HCool.coolPop_le hγ1 hη1 (h0 x) k)
    (fun x => HCool.coolPop_le_one hγ hγ1 hη (h0 x) k) ν hν

/-- **A threshold for amplitude damping without any preparation, with magic states distilled
inside the tower**: under amplitude damping `γ > 0` (towards `|0⟩`) and any adversarial local
stochastic Pauli noise of rate `p < p_th / 2`, every accuracy `ε > 0` is reached by some cooling
time `k`, number of rounds `r` and level `n`, whatever the diagonal states the stored qubits start
in. -/
theorem distill_ad_cool_lt {p γ ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 2) (hγ : 0 < γ)
    (hγ1 : γ ≤ 1) (hε : 0 < ε) :
    ∃ k r n : ℕ, ∀ (η₀ : (dlv A M (Fac.depth r) n).B.L → ℝ), (∀ x, 0 ≤ η₀ x) →
      (∀ x, η₀ x ≤ 1) → ∀ {I : Type} [Fintype I]
      (ν : AdvNoise (snoisy (dlv A M (Fac.depth r) n).B) I), (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (fun o => ∑ i, ν.w i * HCool.coolPhysLaw (dlv A M (Fac.depth r) n)
            (fun x => HCool.coolPop γ 1 k (η₀ x)) (ν.real i).val o)
          (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (sub_pos.mpr hp) (by linarith : 1 - γ < 1)
  have hs0 : 0 ≤ (1 - γ) ^ k := pow_nonneg (by linarith) k
  obtain ⟨r, n, h⟩ := exists_dBound_lt A M (p := p + ((1 - 1) + (1 - γ) ^ k)) (by linarith)
    (by linarith) hε
  exact ⟨k, r, n, fun η₀ h0 h1 {I} _ ν hν =>
    (distill_gad_cool_statDist_le A M _ n hp0 hγ.le hγ1 zero_le_one le_rfl k (by linarith) η₀
      h0 h1 ν hν).trans_lt h⟩

end Cool

/-! ### Slow measurements: latency at every level of the tower with injection -/

section JLatency

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

variable (A) in
/-- **The flags of a level of the tower with injection have latency `D` in logical time**: the
gates chosen at a location owned at the time `rk (own s)` read only the logical outcomes of the
times at most `rk (own s) - D`. -/
def JLatent (lv : JLevel A R) (D : ℕ) : Prop :=
  ∀ κ κ' s, (∀ i, A.rk i + D ≤ A.rk (lv.own s) → κ i = κ' i) →
    lv.hadK κ s = lv.hadK κ' s ∧ lv.phK κ s = lv.phK κ' s

theorem JLatent.next {lv : JLevel A R} {D : ℕ} (h : JLatent A lv D) :
    JLatent A lv.next D := fun κ κ' s hκ => by
  rcases s with x | s
  · exact ⟨rfl, rfl⟩
  · have h' := h κ κ' (owner lv.fP s) hκ
    exact ⟨ftHad_congr _ _ s h'.1, ftHad_congr _ _ s h'.2⟩

/-- **Latency in logical time at every level of the tower with injection** (the encoders of the
raw magic states have no flags). -/
theorem jLatent_jlevel (M : MagicIn A R) {D : ℕ} (h : FLatent A D) :
    ∀ k, JLatent A (jlevel M k) D
  | 0 => fun κ κ' s hκ => h κ κ' s hκ
  | k + 1 => (jLatent_jlevel M h k).next

/-- **The controller of every level of the tower with injection has latency `D` in logical
time**: at the location `s` it reads only the physical outcomes of the locations owned at times
at most `rk (own s) - D`; the decoded outcome of a logical measurement needs only the physical
outcomes up to its block (`MTower.ILevel.dec_congr`). -/
theorem latent_dec_jlevel (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) {D : ℕ} (h : FLatent A D) (k : ℕ) (r r' : (jlevel M k).B.L → Bool)
    (s : (jlevel M k).B.L)
    (hr : ∀ t, A.rk ((jlevel M k).own t) + D ≤ A.rk ((jlevel M k).own s) → r t = r' t) :
    ((jlevel M k).toI σ).hadK (((jlevel M k).toI σ).dec r) s =
        ((jlevel M k).toI σ).hadK (((jlevel M k).toI σ).dec r') s ∧
      ((jlevel M k).toI σ).phK (((jlevel M k).toI σ).dec r) s =
        ((jlevel M k).toI σ).phK (((jlevel M k).toI σ).dec r') s :=
  ILevel.latent_dec ((jgood_level M k).igood hσ) (jLatent_jlevel M h k) r r' s hr

variable (A) in
/-- The program of a level of the tower with injection, time stamped by the times of the
owners. -/
def JStamped (lv : JLevel A R) : Prop :=
  List.IsChain (fun x y => TStep (fun l => A.rk (lv.own l)) x.1 y.1) lv.B.prog

omit [Fintype R] [DecidableEq R] in
theorem head_le_of_pairwise {α : Type} {g : α → ℕ} {P : List α}
    (hP : P.Pairwise fun x y => g x ≤ g y) {y : α} (hy : y ∈ P.head?) {b : α} (hb : b ∈ P) :
    g y ≤ g b := by
  rcases P with _ | ⟨z, P⟩
  · simp at hy
  · simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rcases List.mem_cons.mp hb with rfl | hb
    · exact le_rfl
    · exact (List.pairwise_cons.mp hP).1 b hb

omit [Fintype R] [DecidableEq R] in
theorem mem_head?_map {α β : Type} (f : α → β) (P : List α) {y : β} (h : y ∈ (P.map f).head?) :
    ∃ y0 ∈ P.head?, f y0 = y := by
  cases P <;> simp_all

/-- **The time stamps pass to the next level**: the encoders of the raw magic states, owned at
the minimal time, then `FT` of the level, time stamped by the owners. -/
theorem JStamped.next {lv : JLevel A R} (hg : JGood A lv) (h : JStamped A lv) :
    JStamped A lv.next := by
  have hft : List.IsChain (fun x y => TStep (fun s => A.rk (lv.own (owner lv.fP s))) x.1 y.1)
      (ftProg lv.fP) :=
    isChain_ftProg (fun l => A.rk (lv.own l)) lv.fP (isChain_fixP _ lv.regT lv.B.prog h)
  have hsorted := pairwise_ftProg (fun l => A.rk (lv.own l)) hg.sorted_fP
  have hmin : ∀ r r', A.rk (lv.own (lv.wl r)) = A.rk (lv.own (lv.wl r')) := fun r r' =>
    le_antisymm (hg.minr r (lv.wl r')) (hg.minr r' (lv.wl r))
  refine List.IsChain.append ?_ ?_ ?_
  · refine List.Pairwise.isChain (List.pairwise_map.mpr
      (List.pairwise_of_forall_mem_list fun x _ y _ => ?_))
    change TStep _ (Sum.inl x.1 : (R × Fin 18) ⊕ (sft (fixT lv.B lv.regT)).L) (Sum.inl y.1)
    unfold TStep
    change A.rk (lv.own (lv.wl x.1.1)) ≤ A.rk (lv.own (lv.wl y.1.1)) ∧
      A.rk (lv.own (lv.wl y.1.1)) ≤ A.rk (lv.own (lv.wl x.1.1)) + 1
    rw [hmin x.1.1 y.1.1]
    exact ⟨le_rfl, Nat.le_succ _⟩
  · exact (List.isChain_map _).mpr hft
  · intro x hx y hy
    have hx' := List.mem_of_getLast? hx
    obtain ⟨x0, -, rfl⟩ := List.mem_map.mp hx'
    obtain ⟨y0, hy0, rfl⟩ := mem_head?_map _ _ hy
    change A.rk (lv.own (lv.wl x0.1.1)) ≤ A.rk (lv.own (owner lv.fP y0.1)) ∧
      A.rk (lv.own (owner lv.fP y0.1)) ≤ A.rk (lv.own (lv.wl x0.1.1)) + 1
    refine ⟨hg.minr _ _, ?_⟩
    obtain ⟨z, hz, hz1⟩ := List.mem_map.mp ((fixT lv.B lv.regT).complete (lv.wl x0.1.1))
    obtain ⟨b, hb⟩ := List.exists_mem_of_ne_nil _ (blockProg_ne_nil lv.fP z)
    have hbm : b ∈ ftProg lv.fP := List.mem_flatMap.mpr ⟨z, hz, hb⟩
    have hle := head_le_of_pairwise hsorted hy0 hbm
    have hown : owner lv.fP b.1 = lv.wl x0.1.1 := by
      rw [owner_of_mem_block (List.mem_map_of_mem hb), hz1]
    rw [hown] at hle
    omega

/-- **Every level of the tower with injection is time stamped** if `A` is. -/
theorem jStamped_jlevel (M : MagicIn A R) (h : FStamped A) : ∀ k, JStamped A (jlevel M k)
  | 0 => h
  | k + 1 => (jStamped_jlevel M h k).next (jgood_level M k)

/-- **Physical latency at every level of the tower with injection**: if `A` is time stamped and
has latency `D ≥ 1`, the controller of the level `k` (decoding the logical record in time order
and applying the gates chosen on it) reads, at the location `s`, only the outcomes of the
locations at least `D` positions before `s`; the injection encoders of the raw magic states of
all the levels are part of the program. -/
theorem posLatent_jlevel (M : MagicIn A R) {σ : Matrix (R → F2) (R → F2) ℂ} (hσ : IsDensity σ)
    (hT : FStamped A) {D : ℕ} (hD : 1 ≤ D) (hL : FLatent A D) (k : ℕ) :
    PosLatent (jlevel M k).B (fun r => ((jlevel M k).toI σ).hadK (((jlevel M k).toI σ).dec r))
      (fun r => ((jlevel M k).toI σ).phK (((jlevel M k).toI σ).dec r)) D := by
  intro r r' s hr
  refine latent_dec_jlevel M hσ hL k r r' s fun t ht => ?_
  exact hr t (idxOf_add_le ((List.isChain_map Prod.fst).mpr (jStamped_jlevel M hT k))
    ((jlevel M k).B.complete t) ((jlevel M k).B.complete s) hD ht)

end JLatency

/-! ### Slow measurements in the distilled tower -/

section DLatency

/-- **A factory with measurement latency `D`**: the phase corrections chosen at the time `rk l`
read only the outcomes of the times at most `rk l - D`. -/
def FacLatent (F : Fac) (D : ℕ) : Prop :=
  ∀ r r' l, (∀ j, F.rk j + D ≤ F.rk l → r j = r' j) → F.ph r l = F.ph r' l

/-- **A factory run `c` times slower**: the same circuit with its time stamps multiplied by
`c ≥ 1`; the time step `t` of `F` becomes the time `c t`, so that `c - 1` idle time steps separate
two consecutive steps of `F`. -/
def _root_.DistillTower.Fac.scale (F : Fac) (c : ℕ) (hc : 0 < c) : Fac :=
  { F with
    rk := fun l => c * F.rk l
    D := c * F.D
    rk_lt := fun l => Nat.mul_lt_mul_of_pos_left (F.rk_lt l) hc
    sorted := F.sorted.imp fun h => Nat.mul_le_mul_left c h
    flags := fun r r' l h => F.flags r r' l fun j hj =>
      h j (Nat.mul_lt_mul_of_pos_left hj hc) }

@[simp] theorem _root_.DistillTower.Fac.scale_dep (F : Fac) (c : ℕ) (hc : 0 < c) :
    (F.scale c hc).dep = F.dep := rfl

/-- **The factory run `c` times slower has latency `c`**: its corrections wait `c` time steps
for the outcomes they read. -/
theorem _root_.DistillTower.Fac.scale_latent (F : Fac) (c : ℕ) (hc : 0 < c) :
    FacLatent (F.scale c hc) c :=
  fun r r' l h => F.flags r r' l fun j hj => h j (by
    change c * F.rk j + c ≤ c * F.rk l
    have := Nat.mul_le_mul_left c (Nat.succ_le_of_lt hj)
    rw [Nat.mul_succ] at this
    exact this)

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac)

omit [Fintype Out] [DecidableEq Out] in
/-- **Input waits keep the latency.** -/
theorem fLatent_withWaits {R : Type} [Fintype R] [DecidableEq R] {B : FCircuit Out} {D : ℕ}
    (h : FLatent B D) (ι : R → B.C.Q) : FLatent (MInj.withWaits B ι) D := by
  intro κ κ' s hκ
  rcases s with x | l
  · exact ⟨rfl, rfl⟩
  · exact h (κ ∘ Sum.inr) (κ' ∘ Sum.inr) l fun j hj =>
      hκ (Sum.inr j) (by change B.rk j + 1 + D ≤ B.rk l + 1; omega)

omit [Fintype Out] [DecidableEq Out] in
/-- **The composite has latency `D`** if the consumer and the factory have: every factory and
the consumer read their own records only. -/
theorem fLatent_compW {D : ℕ} (hA : FLatent A D) (hF : FacLatent F D) :
    FLatent (compW A M F) D := by
  refine fLatent_withWaits (fun κ κ' s hκ => ?_) _
  rcases s with ⟨r, l⟩ | l
  · refine ⟨rfl, hF _ _ l fun j hj => hκ (.inl (r, j)) ?_⟩
    change ((eR (Rm := Rm)) r).val * F.D + F.rk j + D ≤ ((eR (Rm := Rm)) r).val * F.D + F.rk l
    omega
  · exact hA (κ ∘ Sum.inr) (κ' ∘ Sum.inr) l fun j hj => hκ (.inr j) (by
      change Fintype.card Rm * F.D + A.rk j + D ≤ Fintype.card Rm * F.D + A.rk l
      omega)

omit [Fintype Out] [DecidableEq Out] in
/-- **The controller of every level of the distilled tower has latency `D` in time stamps**, if
the consumer `A` and the factory `F` have latency `D`: at a physical location `s` it reads only
the physical outcomes of the locations owned at times at most `t(s) - D`, `t` the time stamp of
the owner in the composite. -/
theorem dlv_latent {D : ℕ} (hA : FLatent A D) (hF : FacLatent F D) (n : ℕ)
    (r r' : (dlv A M F n).B.L → Bool) (s : (dlv A M F n).B.L)
    (hr : ∀ t, (compW A M F).rk ((dlv A M F n).own t) + D ≤
      (compW A M F).rk ((dlv A M F n).own s) → r t = r' t) :
    (dlv A M F n).hadK ((dlv A M F n).dec r) s = (dlv A M F n).hadK ((dlv A M F n).dec r') s ∧
      (dlv A M F n).phK ((dlv A M F n).dec r) s = (dlv A M F n).phK ((dlv A M F n).dec r') s :=
  latent_dec_jlevel (compMagic A M F) isDensity_sigmaT (fLatent_compW A M F hA hF) n r r' s hr

/-- **Theorem 14.7 with magic states distilled inside the tower and slow measurements**
(Gottesman, Section 15.3.2, pp. 289–291, with Sections 13.4 and 14.7). Let the consumer `A` and
the factory `F` have measurement latency `D` (every classically controlled gate, the `S`
corrections of the injections and the corrections inside the factories included, waits `D` time
steps for the outcomes it reads). Then at every level `n` of the distilled tower the controller
reads, at a physical location `s`, only the physical outcomes of the locations owned at times at
most `t(s) - D` (`dlv_latent`), and under every local stochastic Pauli noise of rate
`p ≤ p_th / 2` the outcome distribution is within `dBound` of that of `A` on perfect magic
states. -/
theorem distill_latent_statDist_le {D : ℕ} (hA : FLatent A D) (hF : FacLatent F D) (n : ℕ)
    {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlv A M F n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    (∀ (r r' : (dlv A M F n).B.L → Bool) (s : (dlv A M F n).B.L),
      (∀ t, (compW A M F).rk ((dlv A M F n).own t) + D ≤ (compW A M F).rk ((dlv A M F n).own s) →
        r t = r' t) →
      (dlv A M F n).hadK ((dlv A M F n).dec r) s = (dlv A M F n).hadK ((dlv A M F n).dec r') s ∧
        (dlv A M F n).phK ((dlv A M F n).dec r) s = (dlv A M F n).phK ((dlv A M F n).dec r') s) ∧
    totalVariationDistance (fun x => ∑ i, ν.w i * (dlv A M F n).physLaw (ν.real i).val x)
      (A.adaptLaw (MInj.embed M.ι sigmaT)) ≤ dBound A M F n p :=
  ⟨dlv_latent A M F hA hF n, distill_le A M F n ν hp0 hp hν⟩

/-- **Slow measurements with distilled magic states, to any accuracy**: if the consumer has
latency `c ≥ 1`, the factories of `r` rounds run `c` times slower (`Fac.scale`) have latency `c`
(`Fac.scale_latent`), so every level of the distilled tower has a controller of latency `c` in
time stamps (`dlv_latent`), and for `p < p_th / 2` some `r` and `n` give an outcome distribution
within `ε` of that of `A` on perfect magic states. -/
theorem distill_latent_lt {c : ℕ} (hc : 0 < c) {p ε : ℝ} (hp0 : 0 ≤ p)
    (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, ∀ {I : Type} [Fintype I]
      (ν : AdvNoise (snoisy (dlv A M ((Fac.depth r).scale c hc) n).B) I), (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (fun x => ∑ i, ν.w i * (dlv A M ((Fac.depth r).scale c hc) n).physLaw
          (ν.real i).val x) (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  obtain ⟨r, n, h⟩ := exists_depth_level (Rm := Rm)
    (fun r => Fintype.card (compW A M ((Fac.depth r).scale c hc)).C.L) hp0 hp hε
  refine ⟨r, n, fun ν hν => (distill_le A M _ n ν hp0 hp.le hν).trans_lt ?_⟩
  unfold dBound
  rwa [Fac.scale_dep, Fac.dep_depth]

end DLatency

/-! ### Time stamps of input waits -/

section Stamp

variable {Out : Type}

/-- **Input waits keep the time stamps**, if the circuit starts at the time `0`. -/
theorem fStamped_withWaits {R : Type} [Fintype R] [DecidableEq R] {B : FCircuit Out}
    (h : FStamped B) (h0 : ∀ y ∈ B.C.prog.head?, B.rk y.1 = 0) (ι : R → B.C.Q) :
    FStamped (MInj.withWaits B ι) := by
  refine List.IsChain.append ?_ ?_ ?_
  · refine List.Pairwise.isChain (List.pairwise_map.mpr
      (List.pairwise_of_forall_mem_list fun x _ y _ => ?_))
    exact ⟨le_rfl, Nat.zero_le _⟩
  · refine (List.isChain_map _).mpr (h.imp fun {x y} hxy => ?_)
    change B.rk x.1 + 1 ≤ B.rk y.1 + 1 ∧ B.rk y.1 + 1 ≤ B.rk x.1 + 1 + 1
    exact ⟨Nat.add_le_add_right hxy.1 1, Nat.add_le_add_right hxy.2 1⟩
  · intro x hx y hy
    obtain ⟨x0, -, rfl⟩ := List.mem_map.mp (List.mem_of_getLast? hx)
    obtain ⟨y0, hy0, rfl⟩ := mem_head?_map _ _ hy
    change 0 ≤ B.rk y0.1 + 1 ∧ B.rk y0.1 + 1 ≤ 0 + 1
    rw [h0 y0 hy0]
    exact ⟨Nat.zero_le _, le_rfl⟩

end Stamp

/-! ### Examples: the `T` gate -/

section Example

/-- The phase gates of the delayed `T` injection act on the prepared qubit `0`. -/
theorem tMagD_pf (κ : Fin 7 → Bool) :
    PrepFirstH (fun l => tInjD.had κ l || tInjD.ph κ l) (Set.range tMag) tInjD.C.prog :=
  ⟨Or.inl rfl, Or.inr ⟨(), rfl⟩, Or.inr ⟨(), rfl⟩, fun _ => Or.inl rfl, fun _ => Or.inl rfl,
    fun _ => Or.inl rfl, Or.inl rfl, trivial⟩

/-- **The magic register of the delayed `T` injection**: its magic qubit, with an input wait. -/
noncomputable def tMagicDD : MInj.MagicIn (MInj.withWaits tInjD tMag) Unit :=
  MInj.MagicIn.ofWaits tInjD tMag_injective tMagD_pf

theorem tInjD_waits_adaptLaw :
    (MInj.withWaits tInjD tMag).adaptLaw (MInj.embed tMagicDD.ι sigmaT) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 :=
  (MInj.adaptLaw_withWaits tInjD tMag _).trans
    ((congrArg tInjD.adaptLaw embed_tMag).trans tInjD_adaptLaw)

theorem tInj_waits_adaptLaw :
    (MInj.withWaits MTower.tInj tMag).adaptLaw (MInj.embed tMagicD.ι sigmaT) =
      fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4 :=
  (MInj.adaptLaw_withWaits MTower.tInj tMag _).trans
    ((congrArg MTower.tInj.adaptLaw embed_tMag).trans MTower.tInj_adaptLaw)

theorem fLatent_tInjD_waits : FLatent (MInj.withWaits tInjD tMag) 2 :=
  fLatent_withWaits tInjD_latent tMag

theorem fStamped_tInjD_waits : FStamped (MInj.withWaits tInjD tMag) :=
  fStamped_withWaits tInjD_stamped (fun y hy => by
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rfl) tMag

/-- **Non-vacuity of the physical latency with injection**: the `T` gate by injection with the
`S` correction two time steps after the measurement, its magic state injected by a noisy encoder
at every level of the tower: the controller of every level has physical latency `2` (it reads
only outcomes at least two positions back, the encoders included), and the outcome distribution
is within `8 p_th (p / p_th) ^ (2 ^ n) + 37 p` of `((2 + √2) / 4, (2 - √2) / 4)`. -/
theorem tInjD_inj_posLatent (n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (jlevel tMagicDD n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    PosLatent (jlevel tMagicDD n).B
        (fun r => ((jlevel tMagicDD n).toI sigmaT).hadK (((jlevel tMagicDD n).toI sigmaT).dec r))
        (fun r => ((jlevel tMagicDD n).toI sigmaT).phK (((jlevel tMagicDD n).toI sigmaT).dec r))
        2 ∧
      totalVariationDistance (fun x => ∑ i, ν.w i * ((jlevel tMagicDD n).toI sigmaT).physLaw (ν.real
          i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
        8 * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) + 37 * p := by
  refine ⟨posLatent_jlevel tMagicDD isDensity_sigmaT fStamped_tInjD_waits (by norm_num)
    fLatent_tInjD_waits n, ?_⟩
  have h := MInj.inj_statDist_le tMagicDD isDensity_sigmaT hp0 hp n ν hν
  have hc : Fintype.card (MInj.withWaits tInjD tMag).C.L = 8 := rfl
  rw [tInjD_waits_adaptLaw, hc] at h
  simpa using h

/-- **Non-vacuity of slow measurements with distilled magic states**: the `T` gate by injection
with the `S` correction two time steps after the measurement, its magic state distilled by `r`
rounds of 15-to-1 factories run twice slower (every correction inside the factories also waits
two time steps), the raw magic states injected at every level. The controller of every level has
latency `2` in time stamps, and the outcome distribution is within
`|L| p_th (p / p_th) ^ (2 ^ n) + 105 ^ (2 ^ r - 1) (37 p) ^ (2 ^ r)` of
`((2 + √2) / 4, (2 - √2) / 4)`. -/
theorem tInjD_distilled_latent (r n : ℕ) {I : Type} [Fintype I]
    (ν : AdvNoise (snoisy (dlv (MInj.withWaits tInjD tMag) tMagicDD
      ((Fac.depth r).scale 2 two_pos) n).B) I) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ towerThreshold / 2) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun x => ∑ i, ν.w i * (dlv (MInj.withWaits tInjD tMag) tMagicDD
        ((Fac.depth r).scale 2 two_pos) n).physLaw (ν.real i).val x)
        (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits tInjD tMag) tMagicDD
          ((Fac.depth r).scale 2 two_pos)).C.L *
          (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) := by
  have h := (distill_latent_statDist_le _ tMagicDD _ fLatent_tInjD_waits
    (Fac.scale_latent _ 2 two_pos) n ν hp0 hp hν).2
  rw [tInjD_waits_adaptLaw] at h
  unfold dBound at h
  rw [Fac.scale_dep, Fac.dep_depth] at h
  simpa using h

/-- **Non-vacuity of the dephasing threshold without fresh ancillas, with a distilled magic
state**: the `T` gate by injection, its magic state distilled by `r` rounds inside the tower, all
preparations at the start and the stored wires completely dephased, dephasing `p_z` and
adversarial noise `p` with `p + 2 p_z ≤ p_th / 2`. -/
theorem tInj_distilled_hoist_deph (r n : ℕ) {I : Type} [Fintype I] {p pz : ℝ} (hp0 : 0 ≤ p)
    (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (hth : p + 2 * pz ≤ towerThreshold / 2)
    (ν : AdvNoise (snoisy (dlv (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r) n).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (Hoist.hDephPhysLawI (dlv (MInj.withWaits MTower.tInj tMag) tMagicD
        (Fac.depth r) n)
        pz ν (fun z : (dlv (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r) n).B.L →
          Bool => ∏ x, (if z x then (1 : ℝ) / 2 else 1 / 2))
        (fun z x => WaitReset.zFault (z x, false)))
      (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)).C.L *
          (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ n)) +
        105 ^ (2 ^ r - 1) * (37 * (p + 2 * pz)) ^ (2 ^ r) := by
  have hμ : ∑ z : (dlv (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r) n).B.L → Bool,
      ∏ x, (if z x then (1 : ℝ) / 2 else 1 / 2) = 1 := by
    rw [← Fintype.prod_sum (fun _ (b : Bool) => if b then (1 : ℝ) / 2 else 1 / 2)]
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    norm_num
  have h := distill_hoist_deph_statDist_le _ tMagicD (Fac.depth r) n hp0 h0 h1 hth ν hν _ hμ
    (fun z x => WaitReset.zFault (z x, false)) fun _ _ => rfl
  rw [tInj_waits_adaptLaw] at h
  unfold dBound at h
  rw [Fac.dep_depth] at h
  simpa using h

/-- **Non-vacuity of amplitude-damping cooling with a distilled magic state**: the `T` gate by
injection, its magic state distilled by `r` rounds inside the tower, nothing prepared, the stored
qubits starting in any diagonal states and cooled `k` steps by amplitude damping `γ`, with
`p + (1 - γ) ^ k ≤ p_th / 2`. -/
theorem tInj_distilled_ad_cool (r n : ℕ) {I : Type} [Fintype I] {p γ : ℝ} (hp0 : 0 ≤ p)
    (hγ : 0 ≤ γ) (hγ1 : γ ≤ 1) (k : ℕ) (hth : p + (1 - γ) ^ k ≤ towerThreshold / 2)
    (η₀ : (dlv (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r) n).B.L → ℝ)
    (h0 : ∀ x, 0 ≤ η₀ x) (h1 : ∀ x, η₀ x ≤ 1)
    (ν : AdvNoise (snoisy (dlv (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r) n).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance (fun o => ∑ i, ν.w i * HCool.coolPhysLaw
        (dlv (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r) n)
        (fun x => HCool.coolPop γ 1 k (η₀ x)) (ν.real i).val o)
      (fun x => if x then (2 - Real.sqrt 2) / 4 else (2 + Real.sqrt 2) / 4) ≤
      Fintype.card (compW (MInj.withWaits MTower.tInj tMag) tMagicD (Fac.depth r)).C.L *
          (towerThreshold * ((p + (1 - γ) ^ k) / towerThreshold) ^ (2 ^ n)) +
        105 ^ (2 ^ r - 1) * (37 * (p + (1 - γ) ^ k)) ^ (2 ^ r) := by
  have h := distill_gad_cool_statDist_le _ tMagicD (Fac.depth r) n hp0 hγ hγ1 zero_le_one le_rfl
    k (by simpa using hth) η₀ h0 h1 ν hν
  rw [tInj_waits_adaptLaw] at h
  unfold dBound at h
  rw [Fac.dep_depth] at h
  simpa using h

end Example

/-! ### The location count of the distilled tower: polylogarithmic overhead -/

section Count

/-- **A doubly exponential decay and its cost**: for `0 < q < 1`, `δ > 0` and `B ≥ 1` there is
`r` with `q ^ (2 ^ r) ≤ δ` and `B ^ r ≤ B x ^ (log₂ B)`, `x = max 1 (log δ / log q)`. -/
theorem exists_pow_two_pow_le {q δ B : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (hδ : 0 < δ)
    (hB : 1 ≤ B) : ∃ r : ℕ, q ^ (2 ^ r) ≤ δ ∧
      B ^ r ≤ B * max 1 (Real.log δ / Real.log q) ^ Real.logb 2 B := by
  set x := max 1 (Real.log δ / Real.log q)
  have hx1 : 1 ≤ x := le_max_left _ _
  have hx0 : 0 < x := lt_of_lt_of_le one_pos hx1
  refine ⟨⌈Real.logb 2 x⌉₊, pow_le_of_log_div_log_le hq0 hq1 hδ ?_,
    pow_natCeil_logb_le one_lt_two hB hx1⟩
  calc Real.log δ / Real.log q ≤ x := le_max_right _ _
    _ = (2 : ℝ) ^ Real.logb 2 x := (Real.rpow_logb two_pos (by norm_num) hx0).symm
    _ ≤ (2 : ℝ) ^ ((⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le one_le_two (Nat.le_ceil _)
    _ = ((2 ^ ⌈Real.logb 2 x⌉₊ : ℕ) : ℝ) := by rw [Real.rpow_natCast]; push_cast; rfl

theorem log_div_log_inv {a b : ℝ} : Real.log a / Real.log b = Real.log a⁻¹ / Real.log b⁻¹ := by
  rw [Real.log_inv, Real.log_inv, neg_div_neg_eq]

theorem logb_two_fifteen_le_four : Real.logb 2 15 ≤ 4 := by
  rw [Real.logb_le_iff_le_rpow one_lt_two (by norm_num)]
  norm_num

/-- **The number of distillation rounds, in logs**: `y = max 1 (log (2 (k + 1) / ε) /
log (1 / (3885 p)))` (`3885 = 105 · 37`); `2 ^ r` rounds of size `≈ y` suffice for `k` magic
states. -/
noncomputable def yD (p ε : ℝ) (k : ℕ) : ℝ :=
  max 1 (Real.log (2 * (k + 1) / ε) / Real.log (1 / (3885 * p)))

/-- **The locations per unit of tower overhead**: `300 y⁴ k + 4 k + 2 m + 1` for a word of `k`
gates on `m` register qubits (`15 ^ r ≤ 15 y ^ (log₂ 15) ≤ 15 y⁴`). -/
noncomputable def lbD (p ε : ℝ) (k m : ℕ) : ℝ := 300 * yD p ε k ^ 4 * k + 4 * k + 2 * m + 1

/-- **The number of levels, in logs**: `x = max 1 (log (2 L / (327645 ε)) / log (1 / (327645 p)))`
for `L` locations per unit of overhead. -/
noncomputable def xD (p ε L : ℝ) : ℝ :=
  max 1 (Real.log (2 * L / (327645 * ε)) / Real.log (1 / (327645 * p)))

theorem one_le_yD (p ε : ℝ) (k : ℕ) : 1 ≤ yD p ε k := le_max_left _ _

theorem lbD_pos (p ε : ℝ) (k m : ℕ) : 0 < lbD p ε k m := by
  unfold lbD
  have := one_le_yD p ε k
  positivity

variable {ι : Type} [Fintype ι] [DecidableEq ι]

open CDist MagicRealize MagicTwirl GateTeleportation CompilingMultiQubit CompilingBudget
  SolovayKitaev CompilingEmbedded

omit [Fintype ι] [DecidableEq ι] in
/-- **The choice of the rounds and the level with polylogarithmic cost**: for `k` magic states
(gates), `m` register qubits, `0 < p < p_th / 2` and `ε > 0` there are `r` and `n` such that the
bound of `CDist.word_distilled_statDist_le` is at most `ε` and the overhead
`450 ^ n (20 · 15 ^ r k + 4 k + 2 m)` is at most `450 x⁹ L` (`L = lbD`, `x = xD`). -/
theorem exists_rn_polylog (k m : ℕ) {p ε : ℝ} (hp0 : 0 < p) (hp : p < towerThreshold / 2)
    (hε : 0 < ε) : ∃ r n : ℕ,
      (locB r k m : ℝ) * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) +
        k * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r)) ≤ ε ∧
      (450 : ℝ) ^ n * locB r k m ≤ 450 * xD p ε (lbD p ε k m) ^ 9 * lbD p ε k m := by
  have hth : towerThreshold = 1 / 327645 := towerThreshold_eq
  rw [hth] at hp
  -- the rounds of distillation
  have hq0 : 0 < 3885 * p := by positivity
  have hq1 : 3885 * p < 1 := by linarith
  have hk1 : (0 : ℝ) < k + 1 := by positivity
  obtain ⟨r, hr1, hr2⟩ := exists_pow_two_pow_le hq0 hq1 (by positivity : 0 < ε / (2 * (k + 1)))
    (by norm_num : (1 : ℝ) ≤ 15)
  have hY : max 1 (Real.log (ε / (2 * (k + 1))) / Real.log (3885 * p)) = yD p ε k := by
    rw [yD, log_div_log_inv, inv_div, one_div]
  rw [hY] at hr2
  have hy1 := one_le_yD p ε k
  have h15 : (15 : ℝ) ^ r ≤ 15 * yD p ε k ^ 4 := by
    refine hr2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hy1 (by exact_mod_cast logb_two_fifteen_le_four)
  have hloc : (locB r k m : ℝ) ≤ lbD p ε k m := by
    unfold locB lbD
    push_cast
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    nlinarith [mul_le_mul_of_nonneg_left h15 hk]
  -- the levels
  set Lb := lbD p ε k m
  have hLb : 0 < Lb := lbD_pos p ε k m
  have hc0 : 0 < 327645 * p := by positivity
  have hc1 : 327645 * p < 1 := by linarith
  obtain ⟨n, hn1, hn2⟩ := exists_pow_two_pow_le hc0 hc1
    (by positivity : 0 < 327645 * ε / (2 * Lb)) (by norm_num : (1 : ℝ) ≤ 450)
  have hX : max 1 (Real.log (327645 * ε / (2 * Lb)) / Real.log (327645 * p)) = xD p ε Lb := by
    rw [xD, log_div_log_inv, inv_div, one_div]
  rw [hX] at hn2
  have hx1 : 1 ≤ xD p ε Lb := le_max_left _ _
  have h450 : (450 : ℝ) ^ n ≤ 450 * xD p ε Lb ^ 9 := by
    refine hn2.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by exact_mod_cast logb_two_450_le_nine)
  refine ⟨r, n, ?_, ?_⟩
  · have e1 : towerThreshold * (p / towerThreshold) ^ (2 ^ n) =
        (327645 * p) ^ (2 ^ n) / 327645 := by
      rw [hth]
      field_simp
    have t1 : (locB r k m : ℝ) * (towerThreshold * (p / towerThreshold) ^ (2 ^ n)) ≤ ε / 2 := by
      rw [e1]
      have hpow : 0 ≤ (327645 * p) ^ (2 ^ n) := by positivity
      calc (locB r k m : ℝ) * ((327645 * p) ^ (2 ^ n) / 327645)
          ≤ Lb * ((327645 * ε / (2 * Lb)) / 327645) := by gcongr
        _ = ε / 2 := by field_simp [hLb.ne']
    have t2 : (k : ℝ) * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r)) ≤ ε / 2 := by
      have hle : (105 : ℝ) ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) ≤ (3885 * p) ^ (2 ^ r) := by
        calc (105 : ℝ) ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r) ≤ 105 ^ (2 ^ r) * (37 * p) ^ (2 ^ r) :=
              mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 105) (Nat.sub_le _ _))
                (by positivity)
          _ = (3885 * p) ^ (2 ^ r) := by
              rw [← mul_pow]
              ring
      have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      calc (k : ℝ) * (105 ^ (2 ^ r - 1) * (37 * p) ^ (2 ^ r)) ≤ k * (ε / (2 * (k + 1))) :=
            mul_le_mul_of_nonneg_left (hle.trans hr1) hk
        _ ≤ ε / 2 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    linarith
  · have hlocB : (0 : ℝ) ≤ locB r k m := Nat.cast_nonneg _
    calc (450 : ℝ) ^ n * locB r k m ≤ (450 * xD p ε Lb ^ 9) * Lb := by gcongr
      _ = _ := rfl

/-- **Theorem 10.4 with its overhead, for the distilled tower** (Gottesman, Theorem 10.4,
Sections 13.4, 14.3.2 and 14.7): for a Clifford + `T` word `gl` of `k` gates on a register of
`m` qubits, `0 < p < p_th / 2` and `ε > 0`, there are a number of rounds `r` and a level `n` of
the distilled tower (`CDist.dlev`) such that every local stochastic Pauli noise of rate at most
`p` gives an outcome distribution within `ε` of the measurement distribution of the word applied
to `|0…0⟩`, with at most `450 x⁹ L` physical locations, where
`L = 300 y⁴ k + 4 k + 2 m + 1`, `y = max 1 (log (2 (k + 1) / ε) / log (1 / (3885 p)))` and
`x = max 1 (log (2 L / (327645 ε)) / log (1 / (327645 p)))`: the size is
`O((k + m) polylog ((k + m) / ε))`, encoders of the raw magic states and factories included. -/
theorem word_distilled_card_polylog (gl : List (RGate ι)) {p ε : ℝ} (hp0 : 0 < p)
    (hp : p < towerThreshold / 2) (hε : 0 < ε) :
    ∃ r n : ℕ, (∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlev gl r n).B) I),
        (∀ L, ν.rate L ≤ p) →
        totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw (ν.real
            i).val x)
          (born (circuitOut (gl.reverse.map RGate.mat).prod (EuclideanSpace.single 0 1))) ≤ ε) ∧
      (Fintype.card (dlev gl r n).B.L : ℝ) ≤
        450 * xD p ε (lbD p ε gl.length (Fintype.card ι)) ^ 9 *
          lbD p ε gl.length (Fintype.card ι) := by
  obtain ⟨r, n, h1, h2⟩ := exists_rn_polylog gl.length (Fintype.card ι) hp0 hp hε
  refine ⟨r, n, fun {I} _ ν hν =>
    (word_distilled_statDist_le gl r n ν hp0.le hp.le hν).trans h1, ?_⟩
  have h : (Fintype.card (dlev gl r n).B.L : ℝ) ≤ (450 : ℝ) ^ n * locB r gl.length
      (Fintype.card ι) := by exact_mod_cast CDist.card_dlevel_le gl.get r n
  exact h.trans h2

variable (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- **End to end with polylogarithmic overhead, unconditionally** (Solovay–Kitaev; Gottesman,
Theorem 10.4 with Sections 13.4, 14.3.2 and 15.1.2): for every target circuit `V` of `T`
`κ`-qubit unitaries on a register `ι`, every `ε ∈ (0, 1]` and every `0 < p < p_th / 2`, the
compiled Clifford + `T` word `gl` (`|gl| ≤ T K log^κ (2T/ε)`), realized with `T`-injection and its
magic states distilled inside the tower by `r` rounds at the level `n`, reproduces
`born (V |0…0⟩)` within `ε` under every local stochastic Pauli noise of rate at most `p`, with at
most `450 x⁹ L` physical locations (`L = lbD p (ε / 2) |gl| |ι|`, `x = xD p (ε / 2) L`): the
overhead is polylogarithmic in `T / ε`. -/
theorem compiled_distilled_polylog :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∀ {p : ℝ}, 0 < p → p < towerThreshold / 2 → ∃ r n : ℕ,
          (Fintype.card (dlev gl r n).B.L : ℝ) ≤
            450 * xD p (ε / 2) (lbD p (ε / 2) gl.length (Fintype.card ι)) ^ 9 *
              lbD p (ε / 2) gl.length (Fintype.card ι) ∧
          ∀ {I : Type} [Fintype I] (ν : AdvNoise (snoisy (dlev gl r n).B) I),
            (∀ L, ν.rate L ≤ p) →
            totalVariationDistance (fun x => ∑ i, ν.w i * ((dlev gl r n).toI sigmaT).physLaw (ν.real
                i).val x)
              (born (circuitOut (List.ofFn fun i =>
                ((CompilingEmbedded.embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                  Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨K, hK⟩ := compiled_distilled κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨w, -, -, gl, hgl, hmain⟩ := hK ι T e he V ε hT hε hε1
  refine ⟨gl, hgl, fun {p} hp0 hp => ?_⟩
  obtain ⟨r, n, h1, h2⟩ := exists_rn_polylog gl.length (Fintype.card ι) hp0 hp (half_pos hε)
  refine ⟨r, n, ?_, fun {I} _ ν hν => ?_⟩
  · have h : (Fintype.card (dlev gl r n).B.L : ℝ) ≤ (450 : ℝ) ^ n * locB r gl.length
        (Fintype.card ι) := by exact_mod_cast CDist.card_dlevel_le gl.get r n
    exact h.trans h2
  · have := hmain r n hp0.le hp.le ν hν
    linarith

end Count

end DRec
