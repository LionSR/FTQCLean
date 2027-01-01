/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Magic.CompiledDistilled
import FTQCLean.FT.MeasurementFree.DeferredLaw

/-!
# Measurement-free fault tolerance for universal circuits

Gottesman, Section 15.3.1 (p. 286-289): a fault-tolerant protocol with a threshold exists
without intermediate measurements. Here the protocol is the measurement-free form (`MFU.mfOf`) of
the levels of the universal tower with magic states injected and distilled inside the tower
(`MInj.jlevel`, `DistillTower.compMagic`): unitary gates on qubits that start in `|0⟩` or in a
raw magic state, a Pauli fault after every gate, one terminal measurement. Adversarial local
stochastic noise on it is the image of such noise on the level with measurements, with the rates
of the at most three gates of a block added, so the threshold theorems of the tower transfer with
the threshold divided by three.

## Main definitions

* `MFU.mfDistill A M r n`, `MFU.mfWord gl r n`: the measurement-free circuits.

## Main statements

* `MFU.init_mfOf`: the initial state of the measurement-free form is the input of the level.
* `MFU.exists_tower_noise`: adversarial noise on the measurement-free form is adversarial noise
  on the level, with the same outcome distribution and at most three times the rate.
* `MFU.mfDistill_lt`: universal fault tolerance to any accuracy without intermediate
  measurements, for a Clifford circuit with feed-forward consuming magic states.
* `MFU.mfWord_level`: the same end to end, for every circuit of unitary gates.
-/

open Matrix Finset

open scoped ComplexOrder Matrix.Norms.L2Operator

namespace MFU

open CSSTower HTower STower ATower MTower MInj DistillTower MagicRealize MagicTwirl CDist
  CompilingMultiQubit CompilingBudget SolovayKitaev CompilingEmbedded

section Transfer

variable {Out : Type} {A : FCircuit Out} {R : Type} [Fintype R] [DecidableEq R]

/-- The register `|T⟩ … |T⟩` on the register qubits of a level, `|0⟩` elsewhere, as a vector. -/
noncomputable def magicVec (lv : JLevel A R) : (lv.B.Q → F2) → ℂ :=
  isoM lv.ι *ᵥ tT

/-- The input of a level with perfect raw magic states is the pure state `magicVec`. -/
theorem inp_toI_sigmaT (lv : JLevel A R) :
    (lv.toI sigmaT).inp = vecMulVec (magicVec lv) (star (magicVec lv)) := by
  change embed lv.ι sigmaT = _
  rw [embed, sigmaT, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, magicVec]

/-- **The initial state of the measurement-free form** of a level with raw magic states is the
input of the level with all cells in `|0⟩`. -/
theorem init_mfOf (lv : JLevel A R) (hι : Function.Injective lv.ι) :
    (mfOf (lv.toI sigmaT) (Finset.univ.image lv.ι)).init =
      liftVec (lv.toI sigmaT) (magicVec lv) := by
  funext u
  change (∏ q : lv.B.Q ⊕ lv.B.L, if q ∈ (Finset.univ.image lv.ι).map ⟨Sum.inl, Sum.inl_injective⟩
      then GateTeleportation.magicStateT (u q) else if u q = 0 then 1 else 0) =
    if ∀ l : lv.B.L, u (Sum.inr l) = 0 then magicVec lv (fun q => u (Sum.inl q)) else 0
  rw [Fintype.prod_sum_type, magicVec, isoM_mulVec_tT hι, phiT]
  simp only [Finset.mem_map, Finset.mem_image, Finset.mem_univ, true_and,
    Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
    ite_false]
  rw [Finset.prod_boole, Finset.prod_ite, Finset.prod_boole]
  have hf : (Finset.univ.filter fun x => ∃ a, (∃ r, lv.ι r = a) ∧ a = x) =
      Finset.univ.image lv.ι := by
    ext; simp
  rw [hf, Finset.prod_image fun a _ b _ e => hι e]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, forall_const, exists_eq_right,
    not_exists]
  split_ifs <;> (try simp only [ne_eq] at *) <;>
    first | (exfalso; tauto) | (rw [mul_one, mul_one]; rfl) | simp

variable [Fintype Out] [DecidableEq Out]

/-- **Noise on the measurement-free form is noise on the level**: every adversarial local
stochastic Pauli noise of rate at most `p` on the measurement-free form of a level (the fault of
a multiplexed gate acting on its target) has the outcome distribution of the level with
measurements under an adversarial local stochastic Pauli noise of rate at most `3 p`. -/
theorem exists_tower_noise (lv : JLevel A R) (hg : JGood A lv) {I : Type} [Fintype I]
    (ν : AdvNoise ((mfOf (lv.toI sigmaT) (Finset.univ.image lv.ι)).noisy false) I) {p : ℝ}
    (hν : ∀ l, ν.rate l ≤ p) :
    ∃ ν' : AdvNoise (snoisy lv.B) I, (∀ l, ν'.rate l ≤ 3 * p) ∧
      (fun x => ∑ i, ν'.w i * (lv.toI sigmaT).physLaw (ν'.real i).val x) = ν.out := by
  have hg' := hg.igood (σ := sigmaT) isDensity_sigmaT
  have hF : ∀ i, ∃ F : lv.B.L → Fault, (∀ l, F l ≠ 0 → l ∈ (ν.path i).image Prod.fst) ∧
      (mfOf (lv.toI sigmaT) (Finset.univ.image lv.ι)).law false (ν.real i).val =
        (lv.toI sigmaT).physLaw F := by
    intro i
    obtain ⟨F, hF1, hF2⟩ := lawFrom_mfOf hg' (Finset.univ.image lv.ι) (magicVec lv)
      (inp_toI_sigmaT lv) (ν.real i).val
    refine ⟨F, fun l hl => ?_, ?_⟩
    · obtain ⟨j, hj⟩ := hF1 l hl
      have hm : (l, j) ∈ ν.path i := by
        by_contra h
        exact hj ((ν.real i).property _ h)
      exact Finset.mem_image.mpr ⟨_, hm, rfl⟩
    · change Circuit.lawFrom _ false (Circuit.init _) _ = _
      rw [init_mfOf lv hg.inj, hF2]
  choose F hF1 hF2 using hF
  refine ⟨imageNoise ν (snoisy lv.B) Prod.fst fun i =>
    ⟨F i, fun l hl => by_contra fun h => hl (hF1 i l h)⟩, fun l => ?_, ?_⟩
  · have key : ∀ g : lv.B.L × Fin 3 → ℝ, (∀ x, g x ≤ p) → ∑ x with x.1 = l, g x ≤ 3 * p := by
      intro g hg
      rw [Finset.sum_filter, Fintype.sum_prod_type,
        Finset.sum_eq_single l (fun b _ hb => by simp [hb]) (by simp)]
      simp only [ite_true, Fin.sum_univ_three]
      linarith [hg (l, 0), hg (l, 1), hg (l, 2)]
    exact key ν.rate hν
  · funext x
    simp only [AdvNoise.out, Circuit.noisy_out]
    exact Finset.sum_congr rfl fun i _ => by rw [hF2]; rfl

end Transfer

section Distill

variable {Out Rm : Type} [Fintype Out] [DecidableEq Out] [Fintype Rm] [DecidableEq Rm]
  (A : FCircuit Out) (M : MagicIn A Rm)

/-- **The measurement-free protocol** for the circuit `A` with feed-forward consuming the magic
states of its register `M`: the measurement-free form of the level `n` of the tower in which
every magic state is produced by `r` rounds of 15-to-1 distillation from raw magic states
injected at every level. -/
noncomputable abbrev mfDistill (r n : ℕ) : Circuit Out :=
  mfOf ((jlevel (compMagic A M (Fac.depth r)) n).toI sigmaT)
    (Finset.univ.image (jlevel (compMagic A M (Fac.depth r)) n).ι)

/-- **Measurement-free universal fault tolerance to any accuracy** (Gottesman, Section 15.3.1,
with Theorems 10.4 and 14.7): let `A` be a Clifford circuit with classical feed-forward (`H`, `S`
and `S†` chosen from the earlier measurement outcomes) consuming magic states `|T⟩`. For
`0 ≤ p < p_th / 6` and every `ε > 0` there are `r`, `n` such that the measurement-free circuit
`mfDistill A M r n` (unitary gates, raw magic states, no measurement or reset before the end)
has, under every adversarial local stochastic Pauli noise of rate at most `p`, an outcome
distribution within `ε` of the outcome distribution of `A` on perfect magic states.

Restrictions. Code and distance: concatenated Steane `[[7,1,3]]` code, `t = 1`,
`p_th = 1 / 327645`. Noise: adversarial local stochastic Pauli faults after the gates, fixed in
advance; the qubits start exactly in `|0⟩` or `|T⟩` and decohere only at gates (waits are gates).
Gate set: `CNOT` and multiplexed `I, X, Z, H, S, S†`. Classical processing: the decoder and the
controller of the tower are not circuits of bounded gates; each controlled wait is one
multiplexed gate with all record qubits as controls, whose fault acts on its target only
(`noisy false`), so the record qubits are faulty only when written. The circuit is sequential,
with fresh qubits for every preparation. No side condition on the classical data (no `DetIn`). -/
theorem mfDistill_lt {p ε : ℝ} (hp0 : 0 ≤ p) (hp : p < towerThreshold / 6) (hε : 0 < ε) :
    ∃ r n : ℕ, (mfDistill A M r n).Nodup ∧ ∀ {I : Type} [Fintype I]
      (ν : AdvNoise ((mfDistill A M r n).noisy false) I), (∀ l, ν.rate l ≤ p) →
        statDist ν.out (A.adaptLaw (MInj.embed M.ι sigmaT)) < ε := by
  obtain ⟨r, n, h⟩ := CTower.distill_lt A M (p := 3 * p) (by positivity) (by linarith) hε
  refine ⟨r, n, mfOf_nodup _ _, fun {I} _ ν hν => ?_⟩
  obtain ⟨ν', h1, h2⟩ := exists_tower_noise _ (jgood_level _ n) ν hν
  rw [← h2]
  exact h ν' h1

end Distill

section Compiled

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The measurement-free protocol for a Clifford + `T` word** `gl` on the register `ι`: the
measurement-free form of the level `n` of its tower with `r` rounds of distillation. -/
noncomputable abbrev mfWord (gl : List (RGate ι)) (r n : ℕ) :=
  mfOf ((dlev gl r n).toI sigmaT) (Finset.univ.image (dlev gl r n).ι)

variable (κ : Type) [Fintype κ] [DecidableEq κ] [Nonempty κ]

/-- **Measurement-free fault tolerance for universal circuits, end to end** (Gottesman,
Section 15.3.1, with Theorems 10.4 and 14.7 and Sections 13.4 and 15.1.2): for every circuit `V`
of `T ≥ 1` unitary gates on `|κ|` qubits of a register `ι`, every `ε ∈ (0, 1]` and every
`p < p_th / 6` there is a measurement-free circuit `mfWord gl r n` (unitary gates on qubits that
start in `|0⟩` or in a raw magic state `|T⟩`, no measurement or reset before the terminal
measurement) with at most `3 · 450 ^ n (20 · 15 ^ r |gl| + 4 |gl| + 2 |ι|)` gates,
`|gl| ≤ T K log^c (2T/ε)`, whose outcome distribution under every adversarial local stochastic
Pauli noise of rate at most `p` is within `ε` of `born (V |0…0⟩)`.

Restrictions. Code and distance: concatenated Steane `[[7,1,3]]` code, `t = 1`,
`p_th = 1 / 327645`, so the threshold here is `p_th / 6`. Noise: adversarial local stochastic
Pauli faults after the gates, fixed in advance; the qubits start exactly in `|0⟩` or `|T⟩` and
decohere only at gates (waits are gates). Gate set: `CNOT` and multiplexed `I, X, Z, H, S, S†`.
Classical processing: the decoder and the controller of the tower are not circuits of bounded
gates on repetition-encoded bits; each controlled wait is one multiplexed gate with all record
qubits as controls, whose fault acts on its target only (`noisy false`), so the record qubits
are faulty only when written. The circuit is sequential, with a fresh qubit for every
preparation. No side condition on the classical data (no `DetIn`). -/
theorem mfWord_level :
    ∃ K : ℝ, ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (T : ℕ) (e : Fin T → κ → ι)
      (he : ∀ i, Function.Injective (e i)) (V : Fin T → Matrix.unitaryGroup (κ → F2) ℂ)
      (ε : ℝ), 0 < T → 0 < ε → ε ≤ 1 →
      ∃ gl : List (RGate ι), (gl.length : ℝ) ≤ T * (K * Real.log (2 * T / ε) ^ skExponent) ∧
        ∀ {p : ℝ}, 0 ≤ p → p < towerThreshold / 6 → ∃ r n : ℕ,
          (mfWord gl r n).Nodup ∧
          Fintype.card (mfWord gl r n).L ≤
            3 * (450 ^ n * locB r gl.length (Fintype.card ι)) ∧
          ∀ {I : Type} [Fintype I] (ν : AdvNoise ((mfWord gl r n).noisy false) I),
            (∀ l, ν.rate l ≤ p) →
            statDist ν.out (born (circuitOut (List.ofFn fun i =>
              ((embU (he i) (V i) : Matrix.unitaryGroup (ι → F2) ℂ) :
                Matrix (ι → F2) (ι → F2) ℂ)).prod (EuclideanSpace.single 0 1))) < ε := by
  obtain ⟨K, hK⟩ := compiled_distilled_level κ
  refine ⟨K, fun ι _ _ T e he V ε hT hε hε1 => ?_⟩
  obtain ⟨-, -, -, gl, hgl, hmain⟩ := hK ι T e he V ε hT hε hε1
  refine ⟨gl, hgl, fun {p} hp0 hp => ?_⟩
  obtain ⟨r, n, hcard, h⟩ := hmain (p := 3 * p) (by positivity) (by linarith)
  refine ⟨r, n, mfOf_nodup _ _, ?_, fun {I} _ ν hν => ?_⟩
  · change Fintype.card ((dlev gl r n).B.L × Fin 3) ≤ _
    rw [Fintype.card_eq_nat_card, Nat.card_prod, Nat.card_eq_fintype_card (α := Fin 3),
      Fintype.card_fin, Nat.card_eq_fintype_card]
    omega
  · obtain ⟨ν', h1, h2⟩ := exists_tower_noise _ (jgood_level _ n) ν hν
    rw [← h2]
    exact h ν' h1

end Compiled

end MFU
