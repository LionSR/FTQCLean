/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotOverheadTower
import FTQCLean.FT.SingleShotInjectSteane

/-!
# Overhead `η / R` with the noise of the Steane ancilla towers counted

`SingleShotCSSFamily.staggered_overhead` (`FTQCLean/FT/HGPSingleShotOverheadStagger.lean`)
bounds the width of the protocol timeline by `η / R · W` plus the largest ancilla piece,
with the engine's failure bound `TeleMeasBound` for bare ancillas. Gottesman's Main Theorem
(`arXiv:1310.2984v3`, Theorem `thm:main`, Sections 6–7) assumes one local stochastic noise model on
the whole circuit, the ancilla factory included. This file combines the width bound with
`SingleShotCirc.CompositeFailBound.inject_steane` (`FTQCLean/FT/SingleShotInjectSteane.lean`):
the failure bound counts the noise of the towers, under one adversarial local stochastic law on
the locations of the engine, its read-out and the towers.

The number of towers of a circuit is polynomial in the number `W` of logical qubits (at most
`2 W ^ βt`), while the blocks have only polylogarithmically many qubits; the towers are therefore
run at the level `towerLevel βt W`, at which `W ^ βt (1/2) ^ (2 ^ ℓ - 1) ≤ 1 / W`
(`Tower.pow_mul_half_pow_towerLevel_le`), and the tower of a pair ancilla on blocks of `N` qubits
still has at most `(4 N + 4 N²) (2 ((βt + 1) ⌈log₂ W⌉ + 1)) ^ 9` qubits, polylogarithmic in `W`.

## Main definitions

* `SingleShotCSS.TeleTowerBound`: the failure bound of the teleportation circuits of the engine
  whose ancilla pairs are prepared by any circuits `X k` fit for a tower
  (`FTQCLean.Tower.OutCirc.IsTowerPrep`) and unencoded in Steane towers of level `ℓ`, injected
  by placements of degree at most `Vd`, under one noise law on all locations. The prepared state
  enters only through the subspaces `Sp k`: for each `k`, either the `Z`-type input errors of
  `X k` propagate into `Sp k`, or the ancilla error of the tower `k` is supported in its bad
  region modulo `Sp k` on every sample of nonzero weight (a condition on the adversary); the CSS
  states `cssState V` are one instance (`FTQCLean.Tower.cssState_isTowerPrep`). The failure
  event allows any injected errors supported in the placed bad regions of the towers.

## Main statements

* `SingleShotCSS.TeleMeasBound.teleTowerBound`: a `TeleMeasBound` at multiplicity `K' + 1` and
  rate `pe` gives `TeleTowerBound` below `injSteaneThreshold pe Vd`, with the tower failure added.
* `SingleShotCSS.eventually_towerW_le`: the towers at level `towerLevel βt W` on polylogarithmic
  blocks are `o(W)`.
* `SingleShotCSSFamily.staggered_overhead_tower_noise`: width at most `η / R · W` and failure
  probability at most `ε`, tower noise included.

**Scope restriction (representative modulo `Sp`; placements as data; tower level in `W`):** the
injected errors are the representatives of the tower residuals modulo the subspaces `Sp k`
(`FTQCLean/FT/SingleShotInjectSteane.lean`, `docs/paper-gaps/gottesman_unencoding.tex`); the
placements of the ancilla pairs on the elementary locations are data, not derived from the
teleportation circuit; the faults of the tower locations are Pauli operators chosen as a function
of the fault path. The towers are at level `towerLevel βt W`, not at the level `towerLevel βt N` of
the block size `N`: polynomially many towers in `W` need the level in `W`.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule SingleShotSpace CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip

open FTQCLean.Tower (OutCirc towerLevel)
open FTQCLean.Tower.Steane (steaneUnenc)

namespace SingleShotCSS

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The failure bound of the teleportation circuits with Steane-tower ancillas** (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Sections 6–7; FGL `arXiv:1808.03821`, Lemma 5 and
Theorem 1). For every teleportation circuit of the engine on `hgp H H` (gate steps `TeleStep`,
measurements, schedules and stopped decoders, as in `TeleMeasBound`), every physical circuit `Λ`
with spreads of sizes at most `s` and multiplicities at most `K'`, every family of `Nt` ancilla
pairs on two blocks, prepared by circuits `X k` fit for a tower (well formed, outputs acted on and
not measured, at most `4 N + 4 N²` qubits plus locations on blocks of `N` qubits) and unencoded
in Steane towers of level `ℓ`, every law `w` of the fault path of all locations local stochastic
of rate `p`, every adversary `κ'` such that for each `k` either the `Z`-type input errors of `X k`
propagate into `Sp k` or, on every sample of nonzero weight, the ancilla error of the tower `k` is
supported in its bad region modulo `Sp k`, and all placements of the pairs on the elementary
locations of degree at most `Vd`: the probability that some tower fails or the block circuit
fails on the run with some injected errors `uX`, `uZ` supported in the images of the bad regions
of the towers under the placements (`towerInjReg`) is at most `ε`. One event serves every choice
of the injected errors, such as the representatives `towerInjX`, `towerInjZ` of the ancilla
errors modulo `Sp k`. -/
def TeleTowerBound (H : Matrix κ ι F2) (S T B s K' Vd ℓ Nt : ℕ) (p ε : ℝ) : Prop :=
  ∀ (Ms : ℕ → Matrix (Fin B) (Fin B) F2), (∀ s, TeleStep (Ms s)) →
  ∀ (Meas : Finset (Fin (T + 1) × Fin B))
    (τX : Fin B × (κ × ι) → Fin B × Qb κ ι → Fin S)
    (τZ : Fin B × (ι × κ) → Fin B × Qb κ ι → Fin S)
    (decS : (Fin B × (κ × ι) → F2) → (Fin B × (κ × ι) → F2) × (Fin B × Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
  ∀ (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)),
    (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
  ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T)),
    (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
    (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
  ∀ (X : Fin Nt → OutCirc Unit (Qb κ ι ⊕ Qb κ ι)), (∀ k, (X k).IsTowerPrep) →
  ∀ (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (w : Finset (JointLoc (steaneTowers X fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ), IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (steaneTowers X fun _ => ℓ)
      (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (steaneTowers X fun _ => ℓ) → ℝ),
    (∀ Ψ x, 0 ≤ κ' Ψ x) → (∀ Ψ, ∑ x, κ' Ψ x = 1) →
    (∀ k, (∀ v : Symp (X k).circ.Q F2, Symp.x v = 0 →
          pairSymp (Symp.comap (X k).out ((X k).circ.frag.outFrame v 0)) ∈ Sp k) ∨
        ∀ ω : JointSampleOf (steaneTowers X fun _ => ℓ) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
            (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T),
          jointWeight w κ' ω ≠ 0 → IsSupportedMod (Sp k) (towerAnc X (fun _ => ℓ) ω k)
            (pairRegion (towerReg X (fun _ => ℓ) ω k))) →
  ∀ (plX : Fin Nt → Qb κ ι ⊕ Qb κ ι → ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T)
    (plZ : Fin Nt → Qb κ ι ⊕ Qb κ ι → ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T),
    (∀ e, #(univ.filter fun ko : Σ _ : Fin Nt, Qb κ ι ⊕ Qb κ ι => plX ko.1 ko.2 = e) ≤ Vd) →
    (∀ e, #(univ.filter fun ko : Σ _ : Fin Nt, Qb κ ι ⊕ Qb κ ι => plZ ko.1 ko.2 = e) ≤ Vd) →
    (∑ ω : JointSampleOf (steaneTowers X fun _ => ℓ)
          (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ((∃ k, ¬ IsSupportedMod (Sp k) (towerAnc X (fun _ => ℓ) ω k)
            (pairRegion (towerReg X (fun _ => ℓ) ω k))) ∨
          ∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (towerReg X (fun _ => ℓ) ω)) ∧
            (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (towerReg X (fun _ => ℓ) ω)) ∧
            BlockCircFail H τX τZ Ms Meas decS decS₁
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
                readFlip ω.1.1.toLeft ω.1.2.1.1.2)
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
                readFlip ω.1.1.toLeft ω.1.2.1.2.2)),
        jointWeight w κ' ω) ≤ ε

/-- The tower failure of `Nt` towers of level `ℓ` of preparations fit for a tower, each on two
blocks of `N` qubits: `Nt (2 N + 4 N²) p (levelRatio 1 p) ^ (2 ^ ℓ - 1)` is at most
`Nt (2 N + 4 N²) p (1/2) ^ (2 ^ ℓ - 1)` when `levelRatio 1 p ≤ 1/2`. -/
theorem sum_card_towerPrep_le {Out P : Type} [Fintype P] {Nt ℓ : ℕ}
    {X : Fin Nt → OutCirc Out (P ⊕ P)} (hX : ∀ k, (X k).IsTowerPrep) {p : ℝ} (hp : 0 ≤ p)
    (hc : FTQCLean.Tower.Steane.steane.levelRatio 1 p ≤ 1 / 2) :
    ∑ k, (Fintype.card (X k).circ.Loc : ℝ) *
        (p * FTQCLean.Tower.Steane.steane.levelRatio 1 p ^ (2 ^ ℓ - 1)) ≤
      Nt * ((2 * Fintype.card P + (2 * Fintype.card P) ^ 2 : ℕ) * (p * (1 / 2) ^ (2 ^ ℓ - 1))) := by
  have hl0 := FTQCLean.Tower.Steane.steane.levelRatio_nonneg 1 hp
  have hterm : ∀ k, (Fintype.card (X k).circ.Loc : ℝ) *
      (p * FTQCLean.Tower.Steane.steane.levelRatio 1 p ^ (2 ^ ℓ - 1)) ≤
      (2 * Fintype.card P + (2 * Fintype.card P) ^ 2 : ℕ) * (p * (1 / 2) ^ (2 ^ ℓ - 1)) := by
    intro k
    have hcard := (hX k).card_loc_le
    rw [Fintype.card_sum, ← two_mul] at hcard
    exact mul_le_mul (by exact_mod_cast hcard)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 hc _) hp)
      (mul_nonneg hp (pow_nonneg hl0 _)) (Nat.cast_nonneg _)
  calc _ ≤ ∑ _k : Fin Nt, ((2 * Fintype.card P + (2 * Fintype.card P) ^ 2 : ℕ) : ℝ) *
        (p * (1 / 2) ^ (2 ^ ℓ - 1)) := sum_le_sum fun k _ => hterm k
    _ = _ := by rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine bound with the tower noise added** (Gottesman `arXiv:1310.2984v3`, Theorem
`thm:main` and Section 6; FGL `arXiv:1808.03821`, Lemma 5): a `TeleMeasBound` with `K' + 1`
physical locations per elementary location at rate `pe ≥ 0` gives `TeleTowerBound` at every rate
`p ≤ injSteaneThreshold pe Vd`, with failure probability `ε + ε'` once the tower failure
`Nt (2 N + 4 N²) p (1/2) ^ (2 ^ ℓ - 1)` is at most `ε'` (`N` the number of qubits of a block). -/
theorem TeleMeasBound.teleTowerBound {H : Matrix κ ι F2} {S T B s K' Vd ℓ Nt : ℕ}
    {pe p ε ε' : ℝ} (h : TeleMeasBound H S T B s (K' + 1) pe ε) (hs : 1 ≤ s) (hVd : 2 ≤ Vd)
    (hpe : 0 ≤ pe) (hp : 0 ≤ p) (hthr : p ≤ injSteaneThreshold pe Vd)
    (htow : (Nt : ℝ) * ((2 * Fintype.card (Qb κ ι) + (2 * Fintype.card (Qb κ ι)) ^ 2 : ℕ) *
      (p * (1 / 2) ^ (2 ^ ℓ - 1))) ≤ ε') :
    TeleTowerBound H S T B s K' Vd ℓ Nt p (ε + ε') := by
  intro Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ X hX Sp w
    hw κ' hκ0 hκ1 hres plX plZ hVX hVZ
  obtain ⟨h1, -⟩ := (h.compositeFailBound Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁).inject_steane
    hs effX effZ hsX hsZ hKX hKZ (X := X) (fun k => (hX k).wellFormed) (fun k => (hX k).out_mem)
    (fun k => (hX k).not_isMeas) (fun _ => ℓ) hw hp hκ0 hκ1 hres plX plZ hVd
    hVX hVZ hpe hthr
  refine h1.trans (add_le_add_right (le_trans ?_ htow) ε)
  exact sum_card_towerPrep_le hX hp (levelRatio_le_of_le_injSteaneThreshold hthr)

/-- **The Steane tower of a pair ancilla at level `towerLevel β W` on polylogarithmic blocks is
`o(W)`**: for constants `K₀ β e` and `δ > 0`, eventually in `W`, every block size
`N ≤ K₀ (⌊log₂ W⌋ + 1)²` has `(4 N + 4 N²) (2 ((β + 1) ⌈log₂ W⌉ + 1)) ^ e ≤ δ W` (Gottesman,
arXiv:1310.2984, Section 7, eqs. (34) and (39); with `e = 9` the bound of
`Steane.card_lev_le_of_isTowerPrep` at level `towerLevel β W`). -/
theorem eventually_towerW_le (K₀ β e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ N : ℕ, N ≤ K₀ * (Nat.log 2 W + 1) ^ 2 →
      (((4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 W + 1)) ^ e : ℕ) : ℝ) ≤ δ * W := by
  filter_upwards [eventually_mul_log_pow_le (8 * (K₀ + 1) ^ 2 * (4 * (β + 1)) ^ e) (4 + e) hδ]
    with W hW N hN
  set L := Nat.log 2 W
  have hc : Nat.clog 2 W ≤ L + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two W).le
  have hX : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (L + 1) ^ 2 := by nlinarith
  have h1 : 4 * N + 4 * N ^ 2 ≤ 8 * ((K₀ + 1) * (L + 1) ^ 2) ^ 2 := by nlinarith
  have h2 : 2 * ((β + 1) * Nat.clog 2 W + 1) ≤ 4 * (β + 1) * (L + 1) := by nlinarith
  have hnat : (4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 W + 1)) ^ e ≤
      8 * (K₀ + 1) ^ 2 * (4 * (β + 1)) ^ e * (L + 1) ^ (4 + e) := by
    calc (4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 W + 1)) ^ e
        ≤ 8 * ((K₀ + 1) * (L + 1) ^ 2) ^ 2 * (4 * (β + 1) * (L + 1)) ^ e := by gcongr
      _ = 8 * (K₀ + 1) ^ 2 * (4 * (β + 1)) ^ e * (L + 1) ^ (4 + e) := by
        rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]; ring
  calc (((4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 W + 1)) ^ e : ℕ) : ℝ)
      ≤ ((8 * (K₀ + 1) ^ 2 * (4 * (β + 1)) ^ e * (L + 1) ^ (4 + e) : ℕ) : ℝ) := by
        exact_mod_cast hnat
    _ = ((8 * (K₀ + 1) ^ 2 * (4 * (β + 1)) ^ e : ℕ) : ℝ) * ((L : ℝ) + 1) ^ (4 + e) := by
        push_cast; ring
    _ ≤ δ * W := hW

/-- **The failure of polynomially many towers at level `towerLevel βt W` is small**: if
`16 (N + 1)² ≤ δ W` with `W ≥ 1`, `Nt ≤ 2 W ^ βt` and `0 ≤ p ≤ 1`, then
`Nt (2 N + 4 N²) p (1/2) ^ (2 ^ ℓ - 1) ≤ δ` for `ℓ = towerLevel βt W`
(`Tower.pow_mul_half_pow_towerLevel_le`). -/
theorem towerFail_le {βt W N Nt : ℕ} {p δ : ℝ} (hW : 1 ≤ W) (hNt : Nt ≤ 2 * W ^ βt)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : ((16 * (N + 1) ^ 2 : ℕ) : ℝ) ≤ δ * W) :
    (Nt : ℝ) * ((2 * N + (2 * N) ^ 2 : ℕ) * (p * (1 / 2) ^ (2 ^ towerLevel βt W - 1))) ≤ δ := by
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (2 ^ towerLevel βt W - 1) := by positivity
  have hpow := FTQCLean.Tower.pow_mul_half_pow_towerLevel_le βt hW
  have hM : ((2 * (2 * N + (2 * N) ^ 2) : ℕ) : ℝ) ≤ ((16 * (N + 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast (by nlinarith : 2 * (2 * N + (2 * N) ^ 2) ≤ 16 * (N + 1) ^ 2)
  have hNt' : (Nt : ℝ) ≤ 2 * ((W ^ βt : ℕ) : ℝ) := by exact_mod_cast hNt
  have hM0 : (0 : ℝ) ≤ ((2 * N + (2 * N) ^ 2 : ℕ) : ℝ) := Nat.cast_nonneg _
  calc (Nt : ℝ) * ((2 * N + (2 * N) ^ 2 : ℕ) * (p * (1 / 2) ^ (2 ^ towerLevel βt W - 1)))
      ≤ (2 * ((W ^ βt : ℕ) : ℝ)) * ((2 * N + (2 * N) ^ 2 : ℕ) * (1 * (1 / 2) ^
          (2 ^ towerLevel βt W - 1))) := by gcongr
    _ = ((2 * (2 * N + (2 * N) ^ 2) : ℕ) : ℝ) *
          (((W ^ βt : ℕ) : ℝ) * (1 / 2) ^ (2 ^ towerLevel βt W - 1)) := by push_cast; ring
    _ ≤ ((2 * (2 * N + (2 * N) ^ 2) : ℕ) : ℝ) * (1 / W) := by gcongr
    _ ≤ ((16 * (N + 1) ^ 2 : ℕ) : ℝ) * (1 / W) := by gcongr
    _ ≤ δ := by
        rw [mul_one_div, div_le_iff₀ hW0]
        exact hN

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Space overhead `η / R` for every `η > 1`, with the Steane ancilla towers counted in space
and in noise** (Gottesman, arXiv:1310.2984, Theorem 1 and Sections 6–7, eqs. (34) and (39); the
code family in the single-shot form of Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1
and Lemma 5).

For a `SingleShotCSSFamily` `F` with rate bound `R`, `η > 1` and a placement degree
`Vd ≥ 2`, there is a stagger period `s ≥ 1` with, for all `S₀ sc K'`, the positive threshold
`injSteaneThreshold (pcompGate D 2 2 (s S₀) sc (K' + 1)) Vd`; neither depends on the tower
exponent `βt`. Below the threshold, for every `βt` and every large `W`, there are `m, B` with
`W ≤ B k_m` and block size `N ≤ K₀ (⌊log₂ W⌋ + 1)²` such that

* for every family of pair ancillas on two blocks prepared by circuits `X k` fit for a tower
  (`OutCirc.IsTowerPrep`, such as the CSS states `cssState V`) and their Steane unencoding towers
  at level `towerLevel βt W`, placed in pairwise disjoint windows, the protocol timeline has width
  at most `η / R · W`;
* every teleportation circuit of `T ≤ A W^β` rounds with at most `2 W ^ βt` tower-prepared
  ancilla pairs fails, under one adversarial local stochastic law of rate `p` on the locations
  of the engine, its read-out and the towers, with probability at most `ε` (`TeleTowerBound`),
  the failure of the towers included. -/
theorem staggered_overhead_tower_noise (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (Vd : ℕ) (hVd : 2 ≤ Vd) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 0 < injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd) ∧
      ∀ (βt S₀ sc K' : ℕ) {p A β ε : ℝ}, 0 < S₀ → 1 ≤ sc → 0 ≤ p →
        p ≤ injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd → 0 ≤ A → 0 < ε →
      ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        (∀ (Dh T D' : ℕ) {ιT : Type} [Fintype ιT]
          (X : ιT → OutCirc Unit (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))), (∀ k, (X k).IsTowerPrep) →
          ∀ (τT : ∀ k, Timeline (steaneUnenc.lev (X k) (towerLevel βt W)).circ.Q)
          {a b : ιT → ℕ},
          (∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k) →
          (Pairwise fun k l => b k < a l ∨ b l < a k) →
          (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T S₀ s
              (modSlot hs B) τT).width D' : ℕ) : ℝ) ≤ η / R * W) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → ∀ Nt : ℕ, Nt ≤ 2 * W ^ βt →
          TeleTowerBound (F.H m) (s * S₀) T B sc K' Vd (towerLevel βt W) Nt p ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead (η := (1 + η) / 2) (by linarith)
  refine ⟨s, hs, fun S₀ sc K' => injSteaneThreshold_pos (hpos S₀ sc (K' + 1) (by omega)) Vd, ?_⟩
  intro βt S₀ sc K' p A β ε hS₀ hsc hp0 hp hA hε
  have hpe : 0 < pcompGate D 2 2 (s * S₀) sc (K' + 1) := hpos _ _ _ (by omega)
  obtain ⟨K₀, W₀, hW⟩ := hmain S₀ sc (K' + 1) (A := A) (β := β) (ε := ε / 2) hS₀ hsc
    (by omega) hpe.le le_rfl hA (half_pos hε)
  have hR := F.rate_pos
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.1
    (eventually_towerW_le K₀ βt 9 (δ := (η - 1) / (2 * R)) (div_pos (by linarith) (by positivity)))
  obtain ⟨W₂, hW₂⟩ := eventually_atTop.1
    (eventually_forall_le_polylog K₀ 2 16 2 (δ := ε / 2) (half_pos hε))
  refine ⟨K₀, max (max W₀ W₁) (max W₂ 1), fun W hW' => ?_⟩
  have hW0 : W₀ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hW'
  have hW1 : W₁ ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hW'
  have hW2 : W₂ ≤ W := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hW'
  have hW3 : 1 ≤ W := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hW'
  obtain ⟨m, B, hk, hblock, hwidth, hfail⟩ := hW W hW0
  refine ⟨m, B, hk, hblock, fun Dh T D' ιT _ X hX τT a b hwin hdisj => ?_,
    fun T hT Nt hNt => ?_⟩
  · have h1 := hwidth Dh T D' τT hwin hdisj
    set N := Fintype.card (Qb (κ m) (ι m))
    have hnat : (univ.sup fun k => Fintype.card (steaneUnenc.lev (X k)
        (towerLevel βt W)).circ.Q) ≤
        (4 * N + 4 * N ^ 2) * (2 * ((βt + 1) * Nat.clog 2 W + 1)) ^ 9 := by
      refine Finset.sup_le fun k _ => ?_
      have h := (Nat.le_add_right _ _).trans
        (FTQCLean.Tower.Steane.card_lev_le_of_isTowerPrep (hX k) βt W)
      rw [Fintype.card_sum] at h
      exact h.trans_eq (by ring)
    have hsup : (((univ.sup fun k => Fintype.card (steaneUnenc.lev (X k)
        (towerLevel βt W)).circ.Q) : ℕ) : ℝ) ≤ (η - 1) / (2 * R) * W :=
      (Nat.cast_le.2 hnat).trans (hW₁ W hW1 N hblock)
    have he : (1 + η) / 2 / R * W + (η - 1) / (2 * R) * W = η / R * W := by
      field_simp
      ring
    linarith
  · have hp1 : p ≤ 1 := by
      have h40 := forty_mul_le_of_le_injSteaneThreshold hp
      have hr0 : 0 ≤ min 1 (pcompGate D 2 2 (s * S₀) sc (K' + 1) / 2 ^ Vd) :=
        le_min zero_le_one (by positivity)
      have := pow_le_one₀ (n := Vd) hr0 (min_le_left _ _)
      linarith
    have htow := towerFail_le (βt := βt) hW3 hNt hp0 hp1 (hW₂ W hW2 _ hblock)
    have h := (hfail T hT).teleTowerBound (by omega) hVd hpe.le hp0 hp htow
    rwa [add_halves] at h

end SingleShotCSSFamily
