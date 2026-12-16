/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryMPRects
import FTQCLean.ForMathlib.Probability.ProfiledRecursion

/-!
# Accuracy with polylogarithmic overhead for the Hilbert-space tower with EC

This file gives the accuracy-and-overhead form of the threshold theorem (Gottesman, Theorem 10.4,
p. 173; line 8775 of the text of `References/Gottesman/QECCbook-2026.pdf` extracted by
`pdftotext -layout`) for towers of circuits with a noiseless classical memory under block-local
CP faults seeing the selected gate, and its instance, the tower `towerSpec` of Steane compilations
of the family `QSpec`.

The generic layer is proved once. The abstract statement (a tower of noisy circuits whose levels
reduce the rate `q` to `c q ^ (t + 1)`) is `exists_level_tvDist_le_and_card_le`
(`FTQCLean.FT.GenericThreshold`); here the level is made explicit,
`⌈log_{t+1} x⌉` with `x = max 1 (log (T p_th / ε) / log (p_th / p))`, so that several growth
bounds (locations and qubits) apply at the same level. The layer of one-level data
`HilbertMB.CMLevelV` (Lemma 14.5 with Procedure 14.1 in the class of faults seeing the selected
gate) then gives `HilbertMB.exists_level_cmTowerV_overhead`, and `QSpec` is its instance
(`HilbertMB.MemTower.exists_level_towerSpec_overhead`).

**Scope restriction (Gottesman, Theorem 10.4, Hilbert-space concatenated tower):** the instance
is not Theorem 10.4 of the source. Its circuits are those of the non-universal family `QSpec`
(preparations of `|0⟩`, Hadamards, `CNOT`s, `Z` and `X` measurements, Paulis controlled by a
noiseless classical memory), with one location per time step (idle qubits have no wait
locations, so storage faults are not charged), concatenated in the Steane code with `t = 1`;
the input state is encoded exactly at every level. Documented in
`docs/paper-gaps/gottesman_hilbert_tower_scope.tex`.

## Main statements

* `tvDist_le_at_natCeil_logb`: the level `⌈log_{t+1} x⌉` of an abstract tower is `ε`-accurate.
* `card_le_at_natCeil_logb`: at that level, a family growing by at most `G` per level has at
  most `G x ^ (log_{t+1} G)` times its initial size.
* `HilbertMB.exists_level_cmTowerV_overhead`: accuracy `ε` with polylogarithmic overhead in
  locations and qubits for a tower of one-level data `CMLevelV`.
* `HilbertMB.MemTower.exists_level_towerSpec_overhead`: the instance `towerSpec` of `QSpec`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.4, Theorem 14.7, eq. (14.60), Section 14.7.5.
-/

open Finset

section Abstract

variable {Out : Type*} [Fintype Out] {Loc : ℕ → Type*} [∀ k, DecidableEq (Loc k)]
  {I : Type*} [Fintype I] {c : ℝ} {t : ℕ}

/-- **The level `⌈log_{t+1} x⌉` is accurate** (Gottesman, Theorem 14.7, eq. (14.58)): if every
level of a tower reduces the rate `q ≤ p` to `c q ^ (t + 1)`, `t ≥ 1`, `0 < p < p_th`, and
`x ≥ 1` is at least `log (T p_th / ε) / log (p_th / p)` (`T` the number of original locations),
then the level `⌈log_{t+1} x⌉` is within `ε` of the ideal outcome distribution under every noise
of rate `p`. -/
theorem tvDist_le_at_natCeil_logb [Fintype (Loc 0)] (N : ∀ k, NoisyCircuit (Loc k) Out)
    (hc : 0 < c) (ht : 1 ≤ t) {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate c t)
    (hred : ∀ k q, 0 ≤ q → q ≤ p → LevelReduces I (N (k + 1)) (N k) q (c * q ^ (t + 1)))
    {ε : ℝ} (hε : 0 < ε) {x : ℝ} (hx1 : 1 ≤ x)
    (hx : Real.log (Fintype.card (Loc 0) * thresholdRate c t / ε) /
      Real.log (thresholdRate c t / p) ≤ x)
    (ν : AdvNoise (N ⌈Real.logb (t + 1) x⌉₊) I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out (N 0).ideal ≤ ε := by
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  refine tvDist_le_of_pow_ge N hc (by omega) hp hpp hred hε ?_ ν hν
  refine hx.trans ((FTQCLean.le_pow_natCeil_logb hb hx1).trans_eq ?_)
  push_cast
  ring

/-- **The size at the level `⌈log_b x⌉`** (Gottesman, eq. (14.60)): a family of finite types
growing by a factor at most `G ≥ 1` per level has, at the level `⌈log_b x⌉` (`b > 1`, `x ≥ 1`),
at most `G x ^ (log_b G)` times the elements of the level `0`. -/
theorem card_le_at_natCeil_logb {S : ℕ → Type*} [∀ k, Fintype (S k)] {G : ℕ} (hG1 : 1 ≤ G)
    (hG : ∀ k, Fintype.card (S (k + 1)) ≤ G * Fintype.card (S k)) {b x : ℝ} (hb : 1 < b)
    (hx1 : 1 ≤ x) :
    (Fintype.card (S ⌈Real.logb b x⌉₊) : ℝ) ≤ G * x ^ Real.logb b G * Fintype.card (S 0) := by
  have h1 : (Fintype.card (S ⌈Real.logb b x⌉₊) : ℝ) ≤ (G : ℝ) ^ ⌈Real.logb b x⌉₊ *
      Fintype.card (S 0) := by
    exact_mod_cast card_loc_le_pow_mul hG _
  exact h1.trans (mul_le_mul_of_nonneg_right
    (pow_natCeil_logb_le hb (by exact_mod_cast hG1) hx1) (Nat.cast_nonneg _))

end Abstract

namespace HilbertMB

open HilbertStrip

section Tower

variable {Out : Type} [Fintype Out] [DecidableEq Out] {n : ℕ → ℕ}
  {B Lb M Lk Le Lg : ℕ → Type} [∀ k, Fintype (B k)] [∀ k, DecidableEq (B k)]
  [∀ k, Fintype (Lb k)] [∀ k, DecidableEq (Lb k)]
  [∀ k, Fintype (M k)] [∀ k, DecidableEq (M k)]
  [∀ k, Fintype (Lk k)] [∀ k, Fintype (Le k)] [∀ k, DecidableEq (Le k)]
  [∀ k, Fintype (Lg k)] [∀ k, DecidableEq (Lg k)]

/-- **Accuracy `ε` with polylogarithmic overhead for circuits with noiseless classical memory
under block-local CP faults seeing the selected gate, from one-level data** (Gottesman,
Theorem 10.4 with Theorem 14.7 and eq. (14.60)). Let every level of a tower carry the one-level
data `CMLevelV` with exRecs of at most `A` locations, `t ≥ 1`, `A ≥ t + 1`, let the number
`n k + 2` of locations grow by at most `G ≥ 1` and the number of qubits by at most `D ≥ 1` per
level, and let `0 < p < p_th = C(A, t + 1) ^ (-1 / t)`. Then for every `ε > 0` some level is
within `ε` of the ideal outcome distribution under every noise of rate at most `p` in the class,
and has at most `G x ^ (log_{t+1} G)` times the locations and `D x ^ (log_{t+1} D)` times the
qubits of the original circuit, `x = max 1 (log ((n 0 + 2) p_th / ε) / log (p_th / p))`. -/
theorem exists_level_cmTowerV_overhead (C : ∀ k, CMCircuit (n k) (B k → Lb k) (M k) Out)
    (Λ : ∀ k, Layout (n k) (B k) (Lk k)) {t : ℕ}
    (H : ∀ k, CMLevelV (C (k + 1)) (Λ (k + 1)).blk (C k) (Λ k) t (Le k) (Lg k))
    (ht : 1 ≤ t) {A : ℕ} (hAt : t + 1 ≤ A)
    (hA : ∀ k j, #((Λ k).W.exRec (Le := Le k) (Lg := fun _ => Lg k) j fun _ => false) ≤ A)
    (I : Type*) [Fintype I] {p : ℝ} (hp : 0 < p)
    (hpp : p < thresholdRate (A.choose (t + 1)) t) {ε : ℝ} (hε : 0 < ε)
    {G D : ℕ} (hG1 : 1 ≤ G) (hG : ∀ k, n (k + 1) + 2 ≤ G * (n k + 2))
    (hD1 : 1 ≤ D) (hD : ∀ k, Fintype.card (B (k + 1)) ≤ D * Fintype.card (B k)) :
    ∃ l : ℕ, (∀ ν : AdvNoise ((C l).noisyViewAny (Λ l).blk) I, (∀ L, ν.rate L ≤ p) →
        totalVariationDistance ν.out (C 0).ideal ≤ ε) ∧
      ((n l + 2 : ℕ) : ℝ) ≤ G * max 1 (Real.log ((n 0 + 2 : ℕ) *
          thresholdRate (A.choose (t + 1)) t / ε) /
          Real.log (thresholdRate (A.choose (t + 1)) t / p)) ^ Real.logb (t + 1) G *
        (n 0 + 2 : ℕ) ∧
      (Fintype.card (B l) : ℝ) ≤ D * max 1 (Real.log ((n 0 + 2 : ℕ) *
          thresholdRate (A.choose (t + 1)) t / ε) /
          Real.log (thresholdRate (A.choose (t + 1)) t / p)) ^ Real.logb (t + 1) D *
        Fintype.card (B 0) := by
  classical
  set x : ℝ := max 1 (Real.log ((n 0 + 2 : ℕ) * thresholdRate (A.choose (t + 1)) t / ε) /
    Real.log (thresholdRate (A.choose (t + 1)) t / p)) with hxdef
  have hx1 : 1 ≤ x := le_max_left _ _
  have hb : (1 : ℝ) < t + 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hc : (0 : ℝ) < A.choose (t + 1) := by exact_mod_cast Nat.choose_pos hAt
  refine ⟨⌈Real.logb (t + 1) x⌉₊, fun ν hν => ?_, ?_, ?_⟩
  · refine tvDist_le_at_natCeil_logb (fun k => (C k).noisyViewAny (Λ k).blk) hc ht hp hpp
      (fun k q hq _ => (H k).levelReduces (hA k) I hq) hε hx1 ?_ ν hν
    rw [Fintype.card_fin]
    exact le_max_right _ _
  · have h := card_le_at_natCeil_logb (S := fun k => Fin (n k + 2)) hG1
      (fun k => by simpa only [Fintype.card_fin] using hG k) hb hx1
    simpa only [Fintype.card_fin] using h
  · exact card_le_at_natCeil_logb hD1 hD hb hx1

end Tower

namespace MemTower

open MemEC

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

omit [Fintype Out] [DecidableEq Out] in
/-- The Steane compilation multiplies the number `n + 2` of locations by at most `459`, the
length of the longest segment. -/
theorem QSpec.nc_add_two_le (A : QSpec Q n Out) : A.nc + 2 ≤ 459 * (n + 2) := by
  have h2 := A.two_le_total
  have h : A.total ≤ 459 * (n + 2) := by
    calc A.total = ∑ j, (A.kind j).len := rfl
      _ ≤ ∑ _j : Fin (n + 2), 459 := Finset.sum_le_sum fun j _ => QK.len_le _
      _ = 459 * (n + 2) := by simp [mul_comm]
  unfold QSpec.nc
  omega

/-- One qubit of a level becomes `49` qubits of the next: the data block and two ancilla blocks
of the Steane code, and two copies of the verification of each ancilla block. -/
theorem card_MQ : Fintype.card MQ = 49 := by
  simp [MQ]

omit [DecidableEq Q] in
/-- The level `l` of the tower has `49 ^ l` physical qubits per original qubit. -/
theorem card_towerQ (l : ℕ) : Fintype.card (towerQ Q l) = Fintype.card Q * 49 ^ l := by
  induction l with
  | zero => simp only [pow_zero, mul_one]; rfl
  | succ l ih =>
    change Fintype.card (towerQ Q l × MQ) = _
    rw [Fintype.card_prod, ih, card_MQ, pow_succ, mul_assoc]

/-- **Accuracy `ε` with polylogarithmic overhead for the Steane tower of the family `QSpec`**
(after Gottesman, Theorem 10.4, p. 173, line 8775 of the `pdftotext -layout` text of
`References/Gottesman/QECCbook-2026.pdf`, with Theorem 14.7 and eq. (14.60)). This is not
Theorem 10.4 of the source. For every circuit `A` of the family (preparations of `|0⟩`,
Hadamards, `CNOT`s, `Z` and `X` measurements, Paulis controlled by a noiseless classical memory,
one location per time step and no wait locations), every rate `0 < p` below
`p_th = 1 / C(1363, 2)` and every `ε > 0`, some level `l` of its tower of Steane compilations
(`t = 1`, verified preparations and EC gadgets on every link) is within `ε` of the ideal outcome
distribution under every block-local CP noise seeing the selected gate of rate at most `p`; the
level has at most `459 x ^ (log₂ 459)` times the `n + 2` locations of `A`, and `card Q * 49 ^ l`
qubits, at most `49 x ^ (log₂ 49)` times those of `A`, where
`x = max 1 (log ((n + 2) p_th / ε) / log (p_th / p))`. -/
theorem exists_level_towerSpec_overhead [Nonempty Q] (A : QSpec Q n Out) (I : Type) [Fintype I]
    {p : ℝ} (hp : 0 < p) (hpp : p < thresholdRate ((1363).choose 2) 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ l : ℕ,
      (∀ ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I,
        (∀ L, ν.rate L ≤ p) → totalVariationDistance ν.out A.circuit.ideal ≤ ε) ∧
      (((towerSpec A l).1 + 2 : ℕ) : ℝ) ≤ 459 *
        max 1 (Real.log ((n + 2 : ℕ) * thresholdRate ((1363).choose 2) 1 / ε) /
          Real.log (thresholdRate ((1363).choose 2) 1 / p)) ^ Real.logb 2 459 * (n + 2 : ℕ) ∧
      Fintype.card (towerQ Q l) = Fintype.card Q * 49 ^ l ∧
      (Fintype.card (towerQ Q l) : ℝ) ≤ 49 *
        max 1 (Real.log ((n + 2 : ℕ) * thresholdRate ((1363).choose 2) 1 / ε) /
          Real.log (thresholdRate ((1363).choose 2) 1 / p)) ^ Real.logb 2 49 *
        Fintype.card Q := by
  obtain ⟨l, hacc, hloc, hq⟩ := exists_level_cmTowerV_overhead (Lb := fun _ => F2)
    (Le := fun _ => Fin 226) (Lg := fun _ => Fin 459)
    (fun k => (towerSpec A k).2.circuit) (fun k => (towerSpec A k).2.layout)
    (fun k => (towerSpec A k).2.cmLevelV (towerSpec A k).2.rectsOK) le_rfl (by norm_num)
    (card_exRec_towerSpec_le A) I hp hpp hε (G := 459) (by norm_num)
    (fun k => (towerSpec A k).2.nc_add_two_le) (D := 49) (by norm_num)
    (fun k => by
      change Fintype.card (towerQ Q k × MQ) ≤ _
      rw [Fintype.card_prod, card_MQ, mul_comm])
  have h2 : ((1 : ℕ) : ℝ) + 1 = 2 := by norm_num
  rw [h2] at hloc hq
  exact ⟨l, hacc, hloc, card_towerQ l, hq⟩

end MemTower

end HilbertMB
