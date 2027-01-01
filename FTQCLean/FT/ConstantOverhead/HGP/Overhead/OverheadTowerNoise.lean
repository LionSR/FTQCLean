/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadTower
import FTQCLean.FT.ConstantOverhead.SingleShot.InjectSteane

/-!
# Overhead `η / R` with the noise of the Steane ancilla towers counted

`SingleShotCSSFamily.staggered_overhead`
(`FTQCLean/FT/ConstantOverhead/HGP/Overhead/OverheadStagger.lean`) bounds the width of the protocol
timeline by `η / R · W` plus the largest ancilla piece, with the engine's failure bound
`TeleMeasBound` for bare ancillas. Gottesman's Main Theorem (`arXiv:1310.2984v3`, Theorem
`thm:main`, Sections 6–7) assumes one local stochastic noise model on the whole circuit, the ancilla
factory included. This file combines the width bound with
`SingleShotCirc.CompositeFailBound.inject_towers`
(`FTQCLean/FT/ConstantOverhead/SingleShot/InjectSteane.lean`): the failure bound counts the noise of
towers of a given quality (`FTQCLean.Tower.PairTower.Quality`), under one adversarial local
stochastic law on the locations of the engine, its read-out and the towers; the Steane towers over
preparations fit for a tower have that quality (`SingleShotCSS.quality_steanePT`).

The number of towers of a circuit is polynomial in the scale `V` of the computation (at most
`2 V ^ βt`), while the blocks have only polylogarithmically many qubits; the towers are therefore
run at the level `towerLevel βt V`, at which `V ^ βt (1/2) ^ (2 ^ ℓ - 1) ≤ 1 / V`
(`Tower.pow_mul_half_pow_towerLevel_le`), and the tower of a pair ancilla on blocks of `N` qubits
still has at most `towerBaseSize (2 N) (2 ((βt + 1) ⌈log₂ V⌉ + 1)) ^ towerGrowthLog` qubits
(`Steane.card_tower_le`), polylogarithmic in `V`. The scale `V` and the count `W` of logical
qubits are related by `SingleShotCSS.Scale` (`FTQCLean.FT.ConstantOverhead.HGP.Overhead.Scale`).

## Main definitions

* `SingleShotCSS.TeleTowerBound`: the failure bound of the teleportation circuits of the engine
  whose ancilla pairs are delivered by any family of towers of a given quality at threshold `θ`,
  constant `c` and failure bound `φ`, injected by placements of degree at most `Vd`, under one
  noise law on all locations and an adversary that sees the fault path and the ideal records of
  the towers. The prepared state enters only through the subspaces `Sp k` of the quality. The
  failure event allows any injected errors supported in the placed bad regions of the towers.
* `SingleShotCSS.steaneTowerFail`: the failure bound
  `(2 N + 1) (2 N + 4 N²) p (1/2) ^ (2 ^ ℓ - 1)` of a Steane tower of level `ℓ` over a
  preparation fit for a tower on blocks of `N` qubits.

## Main statements

* `SingleShotCSS.quality_steanePT`: the Steane tower of level `ℓ` over a preparation `X` fit for
  a tower (`FTQCLean.Tower.OutCirc.IsTowerPrep`, such as the CSS states `cssState V`) has quality
  at the threshold `Steane.pairThreshold` and the constant `Steane.badConst` of a menu, with
  failure bound `steaneTowerFail`.
* `SingleShotCSS.TeleMeasBound.teleTowerBound`: a `TeleMeasBound` at multiplicity `K' + 1` and
  rate `pe` gives `TeleTowerBound` at rates `p ≤ θ` with `c p ≤ min 1 (pe / 2 ^ Vd) ^ Vd`, with
  the tower failure added.
* `SingleShotCSS.towerW_le`: the towers at level `towerLevel βt V` on polylogarithmic blocks are
  polylogarithmic in `V`.
* `SingleShotCSSFamily.staggered_overhead_tower_noise`: width at most `η / R · W` and failure
  probability at most `ε`, tower noise included.

**Scope restriction (representative modulo `Sp`; placements as data; tower level in `V`):** the
injected errors are the representatives of the tower residuals modulo the subspaces `Sp k`
(`FTQCLean/FT/ConstantOverhead/SingleShot/InjectSteane.lean`,
`docs/paper-gaps/gottesman_unencoding.tex`); the placements of the ancilla pairs on the elementary
locations are data, not derived from the teleportation circuit; the faults of the tower locations
are Pauli operators. The towers are at level `towerLevel βt V`, not at the level `towerLevel βt N`
of the block size `N`: polynomially many towers in `V` need the level in `V`.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule SingleShotSpace CircuitMemory
  ConstantOverheadJointNoise SmallSetFlip

open FTQCLean.Tower (OutCirc towerLevel PairTower)
open FTQCLean.Tower.Steane (tower towerFail towerBase towerRatio towerBaseSize towerBaseSize_eq
  towerGrowthLog steanePT steanePT_quality steaneThreshold pairThreshold badConst badConst_pos
  steaneBadConst_le_badConst pairThreshold_le_steaneThreshold towerRatio_le_half towerRatio_nonneg
  card_tower_le towerBase_le_of_isTowerPrep)

namespace SingleShotCSS

variable {κ ι : Type} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
open Classical in
/-- **The failure bound of the teleportation circuits with ancillas from towers** (Gottesman
`arXiv:1310.2984v3`, Theorem `thm:main` and Sections 6–7; FGL `arXiv:1808.03821`, Lemma 5 and
Theorem 1). For every teleportation circuit of the engine on `hgp H H` (gate steps `TeleStep`,
measurements, schedules and stopped decoders, as in `TeleMeasBound`), every physical circuit `Λ`
with spreads of sizes at most `s` and multiplicities at most `K'`, every family of `Nt` towers
`Z k` delivering ancilla pairs on two blocks with quality `Sp k`, `fail k`, `θ`, `c`, `φ`
(`FTQCLean.Tower.PairTower.Quality`), every law `w` of the fault path of all locations local
stochastic of rate `p`, every adversary `κ'` given the fault path and the ideal records of the
towers, and all placements of the pairs on the elementary locations of degree at most `Vd`: the
probability that some tower fails or the block circuit fails on the run with some injected
errors `uX`, `uZ` supported in the images of the bad regions of the towers under the placements
(`towerInjReg`) is at most `ε`. One event serves every choice of the injected errors, such as
the representatives `towerInjX`, `towerInjZ` of the ancilla errors modulo `Sp k`. -/
def TeleTowerBound (H : Matrix κ ι F2) (S T B s K' Vd Nt : ℕ) (θ c : ℝ) (φ : ℝ → ℝ) (p ε : ℝ) :
    Prop :=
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
  ∀ (Z : Fin Nt → PairTower Unit (Qb κ ι))
    (Sp : Fin Nt → Submodule F2 ((Qb κ ι ⊕ Qb κ ι) ⊕ (Qb κ ι ⊕ Qb κ ι) → F2))
    (fail : ∀ k, Finset (Z k).out.circ.Loc → Prop) [∀ k, DecidablePred (fail k)],
    (∀ k, (Z k).Quality (Sp k) (fail k) θ c φ) →
  ∀ (w : Finset (JointLoc (towerCircs Z) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) → ℝ),
    IsLocalStochastic w (fun _ => p) →
  ∀ (κ' : Finset (JointLoc (towerCircs Z) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)) →
      TowerRec (towerCircs Z) →
      (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) ×
        TowerChoice (towerCircs Z) → ℝ),
    (∀ Ψ r x, 0 ≤ κ' Ψ r x) → (∀ Ψ r, ∑ x, κ' Ψ r x = 1) →
  ∀ (plX : Fin Nt → Qb κ ι ⊕ Qb κ ι → ExtLoc (Fin B × Qb κ ι) (Fin B × (κ × ι)) S T)
    (plZ : Fin Nt → Qb κ ι ⊕ Qb κ ι → ExtLoc (Fin B × Qb κ ι) (Fin B × (ι × κ)) S T),
    (∀ e, #(univ.filter fun ko : Σ _ : Fin Nt, Qb κ ι ⊕ Qb κ ι => plX ko.1 ko.2 = e) ≤ Vd) →
    (∀ e, #(univ.filter fun ko : Σ _ : Fin Nt, Qb κ ι ⊕ Qb κ ι => plZ ko.1 ko.2 = e) ≤ Vd) →
    (∑ ω : JointSampleOf (towerCircs Z) (Λ ⊕ RLoc (Fin B) (Qb κ ι) T)
          (SectorErr (Fin B) (Qb κ ι) (κ × ι) S T × SectorErr (Fin B) (Qb κ ι) (ι × κ) S T) with
        ((∃ k, ¬ IsSupportedMod (Sp k) (pairTowerAnc Z ω k) (pairRegion (pairTowerReg Z ω k))) ∨
          ∃ uX uZ, (∀ e, uX e ≠ 0 → e ∈ towerInjReg plX (pairTowerReg Z ω)) ∧
            (∀ e, uZ e ≠ 0 → e ∈ towerInjReg plZ (pairTowerReg Z ω)) ∧
            BlockCircFail H τX τZ Ms Meas decS decS₁
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effX) ω.1.2.1.1.1 + uX,
                readFlip ω.1.1.toLeft ω.1.2.1.1.2)
              (restrictTo (ω.1.1.toLeft.toLeft.biUnion effZ) ω.1.2.1.2.1 + uZ,
                readFlip ω.1.1.toLeft ω.1.2.1.2.2)),
        jointWeightRec w κ' ω) ≤ ε

/-- **The failure bound of a Steane tower over a preparation fit for a tower**, on two blocks of
`M` qubits at level `ℓ` and rate `p`: `(2 M + 1) (2 M + 4 M²) p (1/2) ^ (2 ^ ℓ - 1)`, the factor
`(2 M + 1) (2 M + 4 M²)` bounding the locations of the preparation completed with waits
(`Steane.towerBase_le_of_isTowerPrep`). -/
noncomputable def steaneTowerFail (M ℓ : ℕ) (p : ℝ) : ℝ :=
  (((2 * M + 1) * (2 * M + (2 * M) ^ 2) : ℕ) : ℝ) * (p * (1 / 2) ^ (2 ^ ℓ - 1))

/-- The failure bound of a Steane tower is nonnegative at nonnegative rates. -/
theorem steaneTowerFail_nonneg (M ℓ : ℕ) {p : ℝ} (hp : 0 ≤ p) : 0 ≤ steaneTowerFail M ℓ p := by
  rw [steaneTowerFail]
  positivity

/-- **The failure bound of a Steane tower dominates its failure probability**: below the
threshold `steaneThreshold`, `|X| p r(p) ^ (2 ^ ℓ - 1) ≤ steaneTowerFail M ℓ p` for a
preparation `X` fit for a tower on two blocks of `M` qubits, with `|X|` the prefactor `towerBase X`
and `r` the contraction ratio of the Steane tower. -/
theorem towerBase_mul_le_steaneTowerFail {Out P : Type} [Fintype P]
    {X : OutCirc Out (P ⊕ P)} (hX : X.IsTowerPrep) (ℓ : ℕ) {p : ℝ} (hp : 0 ≤ p)
    (hθ : p ≤ steaneThreshold) :
    towerBase X * (p * towerRatio p ^ (2 ^ ℓ - 1)) ≤ steaneTowerFail (Fintype.card P) ℓ p := by
  have hl0 := towerRatio_nonneg hp
  have hb := towerBase_le_of_isTowerPrep hX
  rw [Fintype.card_sum, ← two_mul] at hb
  rw [steaneTowerFail]
  exact mul_le_mul (by exact_mod_cast hb)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl0 (towerRatio_le_half hθ) _) hp)
    (mul_nonneg hp (pow_nonneg hl0 _)) (Nat.cast_nonneg _)

/-- **The quality of the Steane tower over a preparation fit for a tower** (FGL
`arXiv:1808.03821`, Lemma 5; `Steane.steanePT_quality`): below the threshold
`Steane.pairThreshold`, with the constant `Steane.badConst` of a menu and failure bound
`steaneTowerFail`, modulo every subspace `Sp` that contains the images of the `Z`-type input
errors of the preparation. -/
theorem quality_steanePT {Out P : Type} [Fintype P] [DecidableEq P] {X : OutCirc Out (P ⊕ P)}
    (hX : X.IsTowerPrep) (ℓ : ℕ) {Sp : Submodule F2 ((P ⊕ P) ⊕ (P ⊕ P) → F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      pairSymp (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp) :
    (steanePT X ℓ).Quality Sp (towerFail X ℓ) pairThreshold badConst
      (steaneTowerFail (Fintype.card P) ℓ) :=
  (steanePT_quality hX.wellFormed hX.out_mem hX.not_isMeas ℓ h0).mono le_rfl
    pairThreshold_le_steaneThreshold (Nat.cast_le.2 steaneBadConst_le_badConst)
    fun _ hp hpθ => towerBase_mul_le_steaneTowerFail hX ℓ hp
      (hpθ.trans pairThreshold_le_steaneThreshold)

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **The engine bound with the tower noise added** (Gottesman `arXiv:1310.2984v3`, Theorem
`thm:main` and Section 6; FGL `arXiv:1808.03821`, Lemma 5): a `TeleMeasBound` with `K' + 1`
physical locations per elementary location at rate `pe ≥ 0` gives `TeleTowerBound` for towers of
quality at threshold `θ`, constant `c ≥ 1` and failure bound `φ`, at every rate `0 ≤ p ≤ θ` with
`c p ≤ r ^ Vd` for `r = min 1 (pe / 2 ^ Vd)`, with failure probability `ε + ε'` once the failure
`Nt φ p` of the `Nt` towers is at most `ε'`. -/
theorem TeleMeasBound.teleTowerBound {H : Matrix κ ι F2} {S T B s K' Vd Nt : ℕ}
    {pe θ c p ε ε' : ℝ} {φ : ℝ → ℝ} (h : TeleMeasBound H S T B s (K' + 1) pe ε) (hs : 1 ≤ s)
    (hVd : 2 ≤ Vd) (hpe : 0 ≤ pe) (hp : 0 ≤ p) (hθ : p ≤ θ) (hc : 1 ≤ c)
    (hcV : c * p ≤ min 1 (pe / 2 ^ Vd) ^ Vd) (htow : (Nt : ℝ) * φ p ≤ ε') :
    TeleTowerBound H S T B s K' Vd Nt θ c φ p (ε + ε') := by
  intro Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ Z Sp fail _ hQ w
    hw κ' hκ0 hκ1 plX plZ hVX hVZ
  have h1 := ((h.compositeFailBound Ms hMs Meas τX τZ decS hdecS decS₁ hdecS₁).inject_towers
    hs effX effZ hsX hsZ hKX hKZ hQ hw hp hθ hκ0 hκ1 plX plZ hVd hVX hVZ hpe hc hcV).1
  refine (le_of_eq ?_).trans (h1.trans (add_le_add_right (le_of_eq_of_le ?_ htow) ε))
  · refine Finset.sum_congr ?_ fun _ _ => rfl
    ext ω
    simp only [mem_filter, mem_univ, true_and]
  · rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **The Steane tower of a pair ancilla at level `towerLevel β V` on polylogarithmic blocks is
polylogarithmic**: for constants `K₀ β e`, every block size `N ≤ K₀ (⌊log₂ V⌋ + 1)²` has
`towerBaseSize (2 N) (2 ((β + 1) ⌈log₂ V⌉ + 1)) ^ e ≤ 8 (K₀ + 1)³ (4 (β + 1)) ^ e
(⌊log₂ V⌋ + 1) ^ (6 + e)` (Gottesman, arXiv:1310.2984, Section 7, eqs. (34) and (39); with
`e = towerGrowthLog` the bound of `Steane.card_tower_le` at level `towerLevel β V`). -/
theorem towerW_le {K₀ β e N V : ℕ} (hN : N ≤ K₀ * (Nat.log 2 V + 1) ^ 2) :
    towerBaseSize (2 * N) * (2 * ((β + 1) * Nat.clog 2 V + 1)) ^ e ≤
      8 * (K₀ + 1) ^ 3 * (4 * (β + 1)) ^ e * (Nat.log 2 V + 1) ^ (6 + e) := by
  simp only [towerBaseSize_eq]
  set L := Nat.log 2 V
  have hc : Nat.clog 2 V ≤ L + 1 :=
    Nat.clog_le_of_le_pow (Nat.lt_pow_succ_log_self one_lt_two V).le
  have hX : 1 ≤ (L + 1) ^ 2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (L + 1) ^ 2 := by nlinarith
  have h1 : (2 * N + 1) ^ 3 ≤ 8 * ((K₀ + 1) * (L + 1) ^ 2) ^ 3 := by
    calc (2 * N + 1) ^ 3 ≤ (2 * ((K₀ + 1) * (L + 1) ^ 2)) ^ 3 :=
          Nat.pow_le_pow_left (by nlinarith) 3
      _ = 8 * ((K₀ + 1) * (L + 1) ^ 2) ^ 3 := by ring
  have h2 : 2 * ((β + 1) * Nat.clog 2 V + 1) ≤ 4 * (β + 1) * (L + 1) := by nlinarith
  calc (2 * N + 1) ^ 3 * (2 * ((β + 1) * Nat.clog 2 V + 1)) ^ e
      ≤ 8 * ((K₀ + 1) * (L + 1) ^ 2) ^ 3 * (4 * (β + 1) * (L + 1)) ^ e := by gcongr
    _ = 8 * (K₀ + 1) ^ 3 * (4 * (β + 1)) ^ e * (L + 1) ^ (6 + e) := by
      rw [mul_pow, mul_pow, mul_pow, ← pow_mul, pow_add]; ring

/-- **The failure of polynomially many towers at level `towerLevel βt W` is small**: if
`16 (N + 1)³ ≤ δ W` with `W ≥ 1`, `Nt ≤ 2 W ^ βt` and `0 ≤ p ≤ 1`, then
`Nt steaneTowerFail N ℓ p ≤ δ` for `ℓ = towerLevel βt W`
(`Tower.pow_mul_half_pow_towerLevel_le`). -/
theorem towerFail_le {βt W N Nt : ℕ} {p δ : ℝ} (hW : 1 ≤ W) (hNt : Nt ≤ 2 * W ^ βt)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hN : ((16 * (N + 1) ^ 3 : ℕ) : ℝ) ≤ δ * W) :
    (Nt : ℝ) * steaneTowerFail N (towerLevel βt W) p ≤ δ := by
  rw [steaneTowerFail]
  have hM16 : 2 * ((2 * N + 1) * (2 * N + (2 * N) ^ 2)) ≤ 16 * (N + 1) ^ 3 := by
    ring_nf
    nlinarith
  set M := (2 * N + 1) * (2 * N + (2 * N) ^ 2)
  have hW0 : (0 : ℝ) < W := by exact_mod_cast hW
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (2 ^ towerLevel βt W - 1) := by positivity
  have hpow := FTQCLean.Tower.pow_mul_half_pow_towerLevel_le βt hW
  have hM : ((2 * M : ℕ) : ℝ) ≤ ((16 * (N + 1) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hM16
  have hNt' : (Nt : ℝ) ≤ 2 * ((W ^ βt : ℕ) : ℝ) := by exact_mod_cast hNt
  have hM0 : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg _
  calc (Nt : ℝ) * ((M : ℝ) * (p * (1 / 2) ^ (2 ^ towerLevel βt W - 1)))
      ≤ (2 * ((W ^ βt : ℕ) : ℝ)) * ((M : ℝ) * (1 * (1 / 2) ^
          (2 ^ towerLevel βt W - 1))) := by gcongr
    _ = ((2 * M : ℕ) : ℝ) *
          (((W ^ βt : ℕ) : ℝ) * (1 / 2) ^ (2 ^ towerLevel βt W - 1)) := by push_cast; ring
    _ ≤ ((2 * M : ℕ) : ℝ) * (1 / W) := by gcongr
    _ ≤ ((16 * (N + 1) ^ 3 : ℕ) : ℝ) * (1 / W) := by gcongr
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
exponent `βt`. Below the threshold, for every `βt` there are constants `K₀, c₀, e₀`, which do not
depend on the target `ε`, such that for every `ε > 0`, every scale `V` and every count `W` with
`Scale c₀ e₀ ε V W` (`W ≤ V`, `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ W` and `c₀ (⌊log₂ V⌋ + 1) ^ e₀ ≤ ε V`)
there are `m, B` with `W ≤ B k_m` and block size `N ≤ K₀ (⌊log₂ V⌋ + 1)²` such that

* the data qubits, the syndrome ancillas of the largest slot of blocks and any further `L` qubits
  with `L ≤ (η - 1) / (2 R) · W` number at most `η / R · W` (eq. (totalqubits), line 627 of the
  source);
* for every family of pair ancillas on two blocks prepared by circuits `X k` fit for a tower
  (`OutCirc.IsTowerPrep`, such as the CSS states `cssState V'`) and their Steane unencoding towers
  at level `towerLevel βt V`, placed in pairwise disjoint windows, the protocol timeline has width
  at most `η / R · W`;
* every teleportation circuit of `T ≤ A V^β` rounds with at most `2 V ^ βt` ancilla pairs
  delivered by towers of the quality of the Steane towers at level `towerLevel βt V`
  (threshold `Steane.pairThreshold`, constant `Steane.badConst`, failure bound `steaneTowerFail`;
  `quality_steanePT`) fails, under one adversarial local stochastic law of rate `p` on the
  locations of the engine, its read-out and the towers, with probability at most `ε`
  (`TeleTowerBound`), the failure of the towers included.

The count `W` measures the logical qubits and the space; the scale `V` fixes the block size, the
tower level and the numbers of rounds and towers. As in the source, the block size does not depend
on `ε`, which enters only through the threshold computation size (arXiv:1310.2984, Section 7,
lines 597–602 and eq. (choosei)). -/
theorem staggered_overhead_tower_noise (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (Vd : ℕ) (hVd : 2 ≤ Vd) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 0 < injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd) ∧
      ∀ (βt S₀ sc K' : ℕ) {p A β : ℝ}, 0 < S₀ → 1 ≤ sc → 0 ≤ p →
        p ≤ injSteaneThreshold (pcompGate D 2 2 (s * S₀) sc (K' + 1)) Vd → 0 ≤ A →
      ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        (∀ L : ℕ, (L : ℝ) ≤ (η - 1) / (2 * R) * W →
          ((B * Fintype.card (Qb (κ m) (ι m)) +
              (univ.sup fun σ => #(univ.filter fun i => modSlot hs B i = σ)) *
                Fintype.card ((κ m × ι m) ⊕ (ι m × κ m)) + L : ℕ) : ℝ) ≤ η / R * W) ∧
        (∀ (Dh T D' : ℕ) {ιT : Type} [Fintype ιT]
          (X : ιT → OutCirc Unit (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m))), (∀ k, (X k).IsTowerPrep) →
          ∀ (τT : ∀ k, Timeline (tower (X k) (towerLevel βt V)).circ.Q)
          {a b : ιT → ℕ},
          (∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k) →
          (Pairwise fun k l => b k < a l ∨ b l < a k) →
          (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T S₀ s
              (modSlot hs B) τT).width D' : ℕ) : ℝ) ≤ η / R * W) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → ∀ Nt : ℕ, Nt ≤ 2 * V ^ βt →
          TeleTowerBound (F.H m) (s * S₀) T B sc K' Vd Nt pairThreshold badConst
            (steaneTowerFail (Fintype.card (Qb (κ m) (ι m))) (towerLevel βt V)) p ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead (η := (1 + η) / 2) (by linarith)
  refine ⟨s, hs, fun S₀ sc K' => injSteaneThreshold_pos (hpos S₀ sc (K' + 1) (by omega)) Vd, ?_⟩
  intro βt S₀ sc K' p A β hS₀ hsc hp0 hp hA
  have hpe : 0 < pcompGate D 2 2 (s * S₀) sc (K' + 1) := hpos _ _ _ (by omega)
  obtain ⟨K₀, c₁, e₁, hK₀⟩ := hmain S₀ sc (K' + 1) (A := A) (β := β) hS₀ hsc (by omega) hpe.le
    le_rfl hA
  have hR := F.rate_pos
  have hδ : 0 < (η - 1) / (2 * R) := div_pos (by linarith) (by positivity)
  refine ⟨K₀, 2 * c₁ + ⌈((8 * (K₀ + 1) ^ 3 * (4 * (βt + 1)) ^ towerGrowthLog : ℕ) : ℝ) /
      ((η - 1) / (2 * R))⌉₊ + 32 * (K₀ + 1) ^ 3, max e₁ (6 + towerGrowthLog),
    fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, hk, hblock, hanc, hwidth, hfail⟩ := hK₀ (ε / 2) (half_pos hε) V W
    (hVW.mono (c' := 2 * c₁) (le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _))
      (le_max_left _ _) le_rfl).half
  have hW3 : 1 ≤ V := (hVW.one_le (by positivity)).trans hVW.le
  have he : (1 + η) / 2 / R * W + (η - 1) / (2 * R) * W = η / R * W := by
    field_simp
    ring
  refine ⟨m, B, hk, hblock, fun L hL => ?_, fun Dh T D' ιT _ X hX τT a b hwin hdisj => ?_,
    fun T hT Nt hNt => ?_⟩
  · rw [Nat.cast_add]
    linarith
  · have h1 := hwidth Dh T D' τT hwin hdisj
    set N := Fintype.card (Qb (κ m) (ι m))
    have hnat : (univ.sup fun k => Fintype.card (tower (X k) (towerLevel βt V)).circ.Q) ≤
        8 * (K₀ + 1) ^ 3 * (4 * (βt + 1)) ^ towerGrowthLog *
          (Nat.log 2 V + 1) ^ (6 + towerGrowthLog) := by
      refine Finset.sup_le fun k _ => ?_
      have h := (Nat.le_add_right _ _).trans (card_tower_le (hX k) βt V)
      rw [Fintype.card_sum, ← two_mul] at h
      exact h.trans (towerW_le hblock)
    have hpoly := hVW.le_count (a := 6 + towerGrowthLog) (le_max_right _ _) hδ.le
      (le_trans (Nat.le_add_left _ _) (Nat.le_add_right _ _)) (le_mul_ceil_div _ hδ)
    have hsup : (((univ.sup fun k => Fintype.card (tower (X k)
        (towerLevel βt V)).circ.Q) : ℕ) : ℝ) ≤ (η - 1) / (2 * R) * W := by
      refine (Nat.cast_le.2 hnat).trans (le_of_eq_of_le ?_ hpoly)
      push_cast
      ring
    linarith
  · have hp1 : p ≤ 1 := by
      have hc := badConst_mul_le_of_le_injSteaneThreshold hp
      have hr0 : 0 ≤ min 1 (pcompGate D 2 2 (s * S₀) sc (K' + 1) / 2 ^ Vd) :=
        le_min zero_le_one (by positivity)
      have := pow_le_one₀ (n := Vd) hr0 (min_le_left _ _)
      have h1 : p ≤ (badConst : ℝ) * p :=
        le_mul_of_one_le_left hp0 (Nat.one_le_cast.2 badConst_pos)
      linarith
    have h16 : ((16 * (Fintype.card (Qb (κ m) (ι m)) + 1) ^ 3 : ℕ) : ℝ) ≤ ε / 2 * V := by
      have h1 := mul_succ_pow_le_polylog (C := 16) (b := 3) hblock
      have h2 := hVW.le_scale (C := ((16 * (K₀ + 1) ^ 3 : ℕ) : ℝ)) (δ := 1 / 2) (a := 2 * 3)
        (le_max_of_le_right (by omega)) (by norm_num) (Nat.le_add_left _ _)
        (by push_cast; linarith)
      calc ((16 * (Fintype.card (Qb (κ m) (ι m)) + 1) ^ 3 : ℕ) : ℝ)
          ≤ ((16 * (K₀ + 1) ^ 3 * (Nat.log 2 V + 1) ^ (2 * 3) : ℕ) : ℝ) := Nat.cast_le.2 h1
        _ = ((16 * (K₀ + 1) ^ 3 : ℕ) : ℝ) * ((Nat.log 2 V : ℝ) + 1) ^ (2 * 3) := by push_cast; ring
        _ ≤ 1 / 2 * (ε * V) := h2
        _ = ε / 2 * V := by ring
    have htow := towerFail_le (βt := βt) hW3 hNt hp0 hp1 h16
    have h := (hfail T hT).teleTowerBound (by omega) hVd hpe.le hp0 (hp.trans (min_le_left _ _))
      (Nat.one_le_cast.2 badConst_pos) (badConst_mul_le_of_le_injSteaneThreshold hp)
      (φ := steaneTowerFail (Fintype.card (Qb (κ m) (ι m))) (towerLevel βt V)) htow
    rwa [add_halves] at h

end SingleShotCSSFamily
