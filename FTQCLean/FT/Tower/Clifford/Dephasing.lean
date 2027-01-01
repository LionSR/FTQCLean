/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.AdaptiveThreshold
import FTQCLean.FT.Tower.Architecture.WaitingResets

/-!
# Dephasing on the Clifford towers

Gottesman's Section 15.4.3 (p. 295): "The dephasing channel will leave unchanged a classical
basis state `|0⟩` or `|1⟩` ... If we prepare ancillas at the beginning of the computation in the
state `|0⟩`, they will stay there unchanged until we need them ... We get a weakened threshold
theorem, which says that for weak dephasing noise below the threshold, arbitrarily long quantum
computation is possible". `WaitReset.deph_tower_statDist_le` and
`CSSTower.towerQ_deph_born_statDist_le` prove the threshold for the CSS towers. This file proves
it for the **Clifford towers** with the Born rule: the tower `STower.towerS` (preparations,
`CNOT`, `H`, `S`, `S†`, measurements in the `Z` and `X` bases) and the tower `ATower.level` of
Clifford circuits with classical feed-forward.

## Results

* `STower.exists_advNoise_coins`: an adversarial local stochastic Pauli noise of rates `r`
  together with independent Pauli faults at every location (a coin with law `μ l`, giving a
  nontrivial fault with probability at most `q l`) is an adversarial local stochastic Pauli noise
  of rates `r + q`, with the mixed fault patterns as realizations.
* `STower.towerS_deph_born_statDist_le`, `STower.towerS_deph_born_threshold`: dephasing of
  strength `p_z` (`ρ ↦ (1 - p_z) ρ + p_z Z ρ Z`) on every qubit of every location of the level `l`
  of the Clifford tower, together with any adversarial local stochastic Pauli noise of rate `p`,
  gives a Born-rule outcome distribution within `T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the
  ideal one, `p_th = 1 / 327645`, if `p + 2 p_z ≤ p_th`; below threshold every accuracy is
  reached.
* `ATower.adaptive_deph_statDist_le`: the same for Clifford circuits with classical feed-forward
  (the physical outcome distribution of the level `l`, the controller decoding in time order).
* `STower.Circuit.bornLaw_add_zflip_prep`: a `Z` fault right after a preparation of `|0⟩` does
  not change the Born-rule outcome distribution, whatever the other faults (a stored `|0⟩` stays
  fresh under dephasing), and dually an `X` fault after a preparation of `|+⟩`
  (`STower.Circuit.bornLaw_add_xflip_prepPlus`).
* `STower.phaseMinus_towerS_deph`: non-vacuity, the circuit `S² H |0⟩` measured in the `X` basis
  under dephasing `p_z = 10⁻⁶` on every level of its tower.

## Restrictions

* Dephasing is applied after every location, on the qubits of the location (the Kraus operators
  `√(1 - p_z) I`, `√p_z Z` on each of them, `WaitReset.zCoin`), as a Pauli fault of the Born-rule
  semantics; idle qubits between their locations are not modelled (the circuits are sequential).
* The qubits that are prepared are not counted here. The threshold theorem with all `O(n T)`
  ancillas, up to logarithms, prepared at the start, and with dephasing on every qubit in every time
  step, idle qubits included, is `StabKit.threshold_dephasing_stabCode` of
  `FTQCLean.FT.MeasurementFree.General.DephasingThreshold`. That a polynomial overhead is needed is
  proved in `FTQCLean.FT.Noise.DephasingStorage`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.4.3, p. 295; Theorems 10.4 and 14.7.
-/

open Finset

namespace STower

open CSSTower HTower WaitReset

/-! ### Independent Pauli coins on top of an adversarial noise -/

section Coins

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I Γ : Type} [Fintype I] [Fintype Γ]

/-- **Independent Pauli faults on top of an adversarial local stochastic Pauli noise** (the
rates add). Every location `l` draws, independently of the hidden variable of `ν` and of the
other locations, a coin `γ` with law `μ l`, and suffers the Pauli fault `φ l γ` on top of the
fault chosen by `ν`; the coin gives a nontrivial fault with probability at most `q l`. The result
is an adversarial local stochastic Pauli noise of rates `ν.rate + q` whose hidden variable is the
pair of the hidden variable of `ν` and of the coins. -/
theorem exists_advNoise_coins (C : Circuit Out) (ν : AdvNoise (snoisy C) I)
    (μ : C.L → Γ → ℝ) (hμ : ∀ l γ, 0 ≤ μ l γ) (hμ1 : ∀ l, ∑ γ, μ l γ = 1)
    (φ : C.L → Γ → Fault) (q : C.L → ℝ) (hq : ∀ l, ∑ γ with φ l γ ≠ 0, μ l γ ≤ q l) :
    ∃ ν' : AdvNoise (snoisy C) (I × (C.L → Γ)),
      (∀ l, ν'.rate l = ν.rate l + q l) ∧ (∀ x, ν'.w x = ν.w x.1 * ∏ l, μ l (x.2 l)) ∧
        ∀ x, (ν'.real x).val = (ν.real x.1).val + fun l => φ l (x.2 l) := by
  set B : (C.L → Γ) → Finset C.L := fun c => univ.filter fun l => φ l (c l) ≠ 0
  have hconf : ∀ x : I × (C.L → Γ), ∀ l, l ∉ ν.path x.1 ∪ B x.2 →
      ((ν.real x.1).val + fun l => φ l (x.2 l)) l = 0 := by
    intro x l hl
    rw [mem_union, not_or] at hl
    have h1 : (ν.real x.1).val l = 0 := (ν.real x.1).property l hl.1
    have h2 : φ l (x.2 l) = 0 := by
      by_contra h
      exact hl.2 (by simp [B, h])
    simp only [Pi.add_apply, h1, h2, zero_add]
  refine ⟨{ w := fun x => ν.w x.1 * ∏ l, μ l (x.2 l)
            w_nonneg := fun x => mul_nonneg (ν.w_nonneg _) (prod_nonneg fun l _ => hμ _ _)
            w_sum := ?_
            path := fun x => ν.path x.1 ∪ B x.2
            real := fun x => ⟨_, hconf x⟩
            rate := fun l => ν.rate l + q l
            sum_superset_le := fun S => sum_superset_union_le ν.w ν.w_nonneg ν.path ν.rate
              ν.sum_superset_le μ hμ hμ1 (fun l γ => φ l γ ≠ 0) q hq S },
    fun l => rfl, fun x => rfl, fun x => rfl⟩
  rw [Fintype.sum_prod_type]
  simp_rw [← mul_sum]
  rw [← Fintype.prod_sum (fun l => μ l)]
  simp [hμ1, ν.w_sum]

/-- The outcome distribution of the noise built by `exists_advNoise_coins`. -/
theorem advNoise_coins_out (C : Circuit Out) (ν : AdvNoise (snoisy C) I) (μ : C.L → Γ → ℝ)
    (φ : C.L → Γ → Fault) (ν' : AdvNoise (snoisy C) (I × (C.L → Γ)))
    (hw : ∀ x, ν'.w x = ν.w x.1 * ∏ l, μ l (x.2 l))
    (hr : ∀ x, (ν'.real x).val = (ν.real x.1).val + fun l => φ l (x.2 l)) :
    ν'.out = fun o => ∑ i, ∑ c : C.L → Γ, ν.w i * (∏ l, μ l (c l)) *
      C.bornLaw ((ν.real i).val + fun l => φ l (c l)) o := by
  funext o
  simp only [AdvNoise.out, Fintype.sum_prod_type, snoisy_out, hw, hr]

end Coins

/-! ### Dephasing on the Clifford tower -/

section Dephasing

variable {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

theorem zFault_ne_zero_iff (c : Bool × Bool) : zFault c ≠ 0 ↔ c ≠ (false, false) := by
  obtain ⟨a, b⟩ := c
  cases a <;> cases b <;> decide

theorem sum_zCoin_zFault_le (pz : ℝ) :
    ∑ c with zFault c ≠ 0, zCoin pz c ≤ 2 * pz := by
  have e : (univ.filter fun c : Bool × Bool => zFault c ≠ 0) =
      univ.filter fun c => c ≠ (false, false) := by
    ext c
    simp only [mem_filter, mem_univ, true_and, zFault_ne_zero_iff]
  rw [e]
  exact sum_zCoin_bad_le pz

/-- **The Born-rule outcome distribution under dephasing**: the Clifford circuit `C` under any
adversarial local stochastic Pauli noise `ν` and, in addition, the dephasing channel
`ρ ↦ (1 - p_z) ρ + p_z Z ρ Z` on every qubit of every location; each realization has the Born-rule
outcome distribution with the `Z` Kraus operators of the dephasing as Pauli faults. -/
noncomputable def dephOutS (C : Circuit Out) (pz : ℝ) (ν : AdvNoise (snoisy C) I) (o : Out) :
    ℝ :=
  ∑ i, ∑ c : C.L → Bool × Bool, ν.w i * (∏ l, zCoin pz (c l)) *
    C.bornLaw ((ν.real i).val + fun l => zFault (c l)) o

/-- **Dephasing adds `2 p_z` to the rates** of an adversarial local stochastic Pauli noise of the
Clifford circuit `C`. -/
theorem exists_advNoise_dephS (C : Circuit Out) {pz : ℝ} (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (ν : AdvNoise (snoisy C) I) :
    ∃ ν' : AdvNoise (snoisy C) (I × (C.L → Bool × Bool)),
      (∀ l, ν'.rate l = ν.rate l + 2 * pz) ∧ ν'.out = dephOutS C pz ν := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins C ν (fun _ => zCoin pz)
    (fun _ => zCoin_nonneg h0 h1) (fun _ => sum_zCoin pz) (fun _ => zFault) (fun _ => 2 * pz)
    (fun _ => sum_zCoin_zFault_le pz)
  exact ⟨ν', hrate, advNoise_coins_out C ν _ _ ν' hw hr⟩

/-- **The dephasing threshold for the Clifford tower** (Gottesman, Section 15.4.3, p. 295, for
the Born-rule tower `STower.towerS` of Clifford circuits): dephasing of strength `p_z` on every
qubit of every location of the level `l` of the tower of a Clifford circuit `C` with `T`
locations, together with any adversarial local stochastic Pauli noise of rate `p`, gives a
Born-rule outcome distribution within `T p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the ideal one,
provided `p + 2 p_z ≤ p_th = 1 / 327645`. -/
theorem towerS_deph_born_statDist_le (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (hth : p + 2 * pz ≤ towerThreshold)
    (l : ℕ) (ν : AdvNoise (snoisy (towerS C l)) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist (dephOutS (towerS C l) pz ν) (snoisy C).ideal ≤
      Fintype.card C.L * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hout⟩ := exists_advNoise_dephS (towerS C l) h0 h1 ν
  rw [← hout]
  exact towerS_born_statDist_le C hC (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl

/-- **Weak dephasing is below threshold on the Clifford tower**: if `p + 2 p_z < 1 / 327645`,
every accuracy `ε > 0` is reached by all high enough levels of the tower, under dephasing `p_z`
and any adversarial local stochastic Pauli noise of rate `p`, in the Born rule. -/
theorem towerS_deph_born_threshold (C : Circuit Out) (hC : PrepFirstH C.gates ∅ C.prog)
    {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1) (hth : p + 2 * pz < towerThreshold)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ l₀ : ℕ, ∀ l, l₀ ≤ l → ∀ (J : Type) [Fintype J] (ν : AdvNoise (snoisy (towerS C l)) J),
      (∀ L, ν.rate L ≤ p) → statDist (dephOutS (towerS C l) pz ν) (snoisy C).ideal ≤ ε := by
  obtain ⟨l₀, hl₀⟩ := exists_level_le 1 one_ne_zero (Nat.cast_nonneg (Fintype.card C.L))
    (thresholdRate_pos (by exact_mod_cast Nat.choose_pos (by norm_num : 2 ≤ 810)))
    (by linarith : 0 ≤ p + 2 * pz) hth hε
  refine ⟨l₀, fun l hl J _ ν hν => ?_⟩
  have h := towerS_deph_born_statDist_le C hC hp0 h0 h1 hth.le l ν hν
  exact h.trans (by simpa only [Nat.reduceAdd] using hl₀ l hl)

end Dephasing

/-! ### Stored preparations stay fresh -/

section Fresh

variable {Out : Type}

namespace Circuit

/-- **Trivial faults at preparations do not change the Born-rule outcome distribution**: a `Z`
fault right after a preparation of `|0⟩`, or an `X` fault right after a preparation of `|+⟩`
(the gauge fault `HTower.gaugeF`), whatever the other faults. -/
theorem bornLaw_add_gauge_prep [DecidableEq Out] (C : Circuit Out) (F : C.L → Fault) {l : C.L}
    {q : C.Q} (hl : (l, Op.prep q) ∈ C.prog) :
    C.bornLaw (F + Pi.single l (gaugeF (C.basis l) (Op.prep q) true)) = C.bornLaw F := by
  have hx : ∀ l, ∃ op, (l, op) ∈ C.prog := fun l => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp (C.complete l)
    exact ⟨x.2, hx⟩
  choose op hop using hx
  have hop' : ∀ y ∈ C.prog, op y.1 = y.2 := fun y hy =>
    congrArg Prod.snd (List.inj_on_of_nodup_map C.nodup (hop y.1) hy rfl)
  have hl' : op l = .prep q := hop' _ hl
  have e : F + Pi.single l (gaugeF (C.basis l) (Op.prep q) true) =
      fun l' => F l' + gaugeF (C.basis l') (op l') ((Pi.single l true : C.L → Bool) l') := by
    funext l'
    by_cases h : l' = l
    · subst h
      simp [hl']
    · rw [Pi.add_apply, Pi.single_eq_of_ne h, Pi.single_eq_of_ne h, add_zero]
      exact (add_zero _).symm.trans (congrArg _ (gaugeF_false _ _).symm)
  have hr := C.recDist_gauge F (Pi.single l true) op hop'
  funext x
  rw [bornLaw_eq, bornLaw_eq, e, hr]

/-- **A stored `|0⟩` stays fresh under dephasing, in the Born rule** (Gottesman, Section 15.4.3,
p. 295): a `Z` fault right after a preparation of `|0⟩` does not change the Born-rule outcome
distribution of a Clifford circuit, whatever the other Pauli faults. -/
theorem bornLaw_add_zflip_prep [DecidableEq Out] (C : Circuit Out) (F : C.L → Fault) {l : C.L}
    {q : C.Q} (hl : (l, Op.prep q) ∈ C.prog) (hb : C.basis l = false) :
    C.bornLaw (F + Pi.single l (zFault (true, false))) = C.bornLaw F := by
  have h := C.bornLaw_add_gauge_prep F hl
  rwa [hb, show gaugeF false (Op.prep q) true = zFault (true, false) from rfl] at h

/-- Dually, an `X` fault right after a preparation of `|+⟩` does not change the Born-rule outcome
distribution. -/
theorem bornLaw_add_xflip_prepPlus [DecidableEq Out] (C : Circuit Out) (F : C.L → Fault)
    {l : C.L} {q : C.Q} (hl : (l, Op.prep q) ∈ C.prog) (hb : C.basis l = true) :
    C.bornLaw (F + Pi.single l (((true, false), false), 0)) = C.bornLaw F := by
  have h := C.bornLaw_add_gauge_prep F hl
  rwa [hb, show gaugeF true (Op.prep q) true = (((true, false), false), 0) from rfl] at h

end Circuit

end Fresh

/-! ### Non-vacuity -/

section Example

variable {I : Type} [Fintype I]

/-- **Dephasing on the tower of the phase circuit** `S² H |0⟩` measured in the `X` basis (ideal
outcome `1`): with dephasing `p_z = 10⁻⁶` on every qubit of every location and any adversarial
local stochastic Pauli noise of rate `10⁻⁶`, every level `l` of its tower is within
`5 p_th (p' / p_th) ^ (2 ^ l)` of the ideal outcome, `p' = 3 · 10⁻⁶ < p_th = 1 / 327645`. -/
theorem phaseMinus_towerS_deph (l : ℕ) (ν : AdvNoise (snoisy (towerS phaseMinus l)) I)
    (hν : ∀ L, ν.rate L ≤ 1 / 1000000) :
    statDist (dephOutS (towerS phaseMinus l) (1 / 1000000) ν) (fun b => if b then 1 else 0) ≤
      5 * (towerThreshold * ((3 / 1000000) / towerThreshold) ^ (2 ^ l)) := by
  have h := towerS_deph_born_statDist_le phaseMinus prepFirstH_phaseMinus (p := 1 / 1000000)
    (pz := 1 / 1000000) (by norm_num) (by norm_num) (by norm_num)
    (by rw [towerThreshold_eq]; norm_num) l ν hν
  rw [phaseMinus_ideal, show Fintype.card phaseMinus.L = 5 from rfl,
    show (1 / 1000000 + 2 * (1 / 1000000) : ℝ) = 3 / 1000000 by norm_num] at h
  exact_mod_cast h

end Example

end STower

namespace ATower

open CSSTower HTower STower WaitReset

variable {Out : Type} [Fintype Out] [DecidableEq Out] {A : ACircuit Out} {I : Type} [Fintype I]

/-- **The physical outcome distribution of a level of the feed-forward tower under dephasing**:
any adversarial local stochastic Pauli noise `ν` and, in addition, dephasing of strength `p_z`
on every qubit of every location; the controller decodes the logical record in time order. -/
noncomputable def dephPhysLaw (lv : Level A) (pz : ℝ) (ν : AdvNoise (snoisy lv.B) I) (o : Out) :
    ℝ :=
  ∑ i, ∑ c : lv.B.L → Bool × Bool, ν.w i * (∏ l, zCoin pz (c l)) *
    lv.physLaw ((ν.real i).val + fun l => zFault (c l)) o

/-- **The dephasing threshold for Clifford circuits with classical feed-forward** (Gottesman,
Section 15.4.3, p. 295): with dephasing `p_z` on every qubit of every location of the level `l`
of the feed-forward tower and any adversarial local stochastic Pauli noise of rate `p`, the
physical outcome distribution is within `|L| p_th ((p + 2 p_z) / p_th) ^ (2 ^ l)` of the adaptive
Born law, if `p + 2 p_z ≤ p_th = 1 / 327645`. -/
theorem adaptive_deph_statDist_le {p pz : ℝ} (hp0 : 0 ≤ p) (h0 : 0 ≤ pz) (h1 : pz ≤ 1)
    (hth : p + 2 * pz ≤ towerThreshold) (l : ℕ) (ν : AdvNoise (snoisy (level A l).B) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    statDist (dephPhysLaw (level A l) pz ν) A.bornLaw ≤
      Fintype.card A.C.L * (towerThreshold * ((p + 2 * pz) / towerThreshold) ^ (2 ^ l)) := by
  obtain ⟨ν', hrate, hw, hr⟩ := exists_advNoise_coins (level A l).B ν (fun _ => zCoin pz)
    (fun _ => zCoin_nonneg h0 h1) (fun _ => sum_zCoin pz) (fun _ => zFault) (fun _ => 2 * pz)
    (fun _ => sum_zCoin_zFault_le pz)
  have h := adaptive_statDist_le (A := A) (by linarith) hth l ν' fun L => by
    rw [hrate]
    exact add_le_add (hν L) le_rfl
  convert h using 2
  funext o
  simp only [dephPhysLaw, Fintype.sum_prod_type, hw, hr]

end ATower
