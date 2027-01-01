/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Reduction.LevelDependent
import FTQCLean.FT.Tower.Codes.BaconShor.Threshold
import FTQCLean.FT.Tower.CSS.Circuits.QuantumThreshold

/-!
# Concatenation of a different code at every level

The gadgets of the `[[7, 1, 3]]` Steane code (`CSSTower.ft`) and of the `[[9, 1, 3]]` Bacon–Shor
code (`BSTower.ft`) both send a CSS circuit to a CSS circuit, so the code may be chosen anew at
every level of concatenation, as in the protocol of Yamasaki and Koashi (arXiv:2207.08826v3),
where the level `l` code depends on `l`. The tower `CSSTower.levelCompile G L C` of any sequence
of such maps `G l` applies `G L` first (the outermost code) and `G 1` last (the innermost code,
on physical qubits), and

* if the level `l` turns every rate `q` into at most `c l * q ^ 2` with `c l ≤ 2^{α l}`, it has
  the accuracy `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}`
  (`CSSTower.statDist_levelCompile_le_of_le_two_rpow`);
* any choice of the Steane or the Bacon–Shor code at every level has threshold at least
  `1 / 327645` (`CSSTower.statDist_levelCompile_steane_or_baconShor_le`);
* the Steane tower with the Bacon–Shor code at the lowest level only tolerates every rate `p` with
  `79401 p ^ 2 < 1 / 327645`, about twice the threshold of the Steane tower
  (`CSSTower.statDist_baconShor_steane_le`).

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, Section "Proof of existence of threshold"; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (2026 draft), Theorem 14.7 and
Section 14.3.2.
-/

open Finset

namespace CSSTower

variable {Out : Type}

/-- The encoding of a CSS circuit by the maps `G (m + n)`, …, `G (m + 1)`, the highest first: a
level `m + n` circuit becomes a level `m` circuit. -/
noncomputable def levelTower (G : ℕ → Circuit Out → Circuit Out) :
    ℕ → ℕ → Circuit Out → Circuit Out
  | _, 0, C => C
  | m, n + 1, C => G (m + 1) (levelTower G (m + 1) n C)

/-- **The tower of `L` levels with level-dependent codes** (Yamasaki–Koashi, arXiv:2207.08826v3,
the level `l` code `Q_{r_l}` at level `l`): the physical circuit `G 1 (⋯ (G L C))`. -/
noncomputable def levelCompile (G : ℕ → Circuit Out → Circuit Out) (L : ℕ) (C : Circuit Out) :
    Circuit Out :=
  levelTower G 0 L C

/-- The level `m` circuit of the tower is obtained from the level `m + 1` circuit by `G (m + 1)`,
for `m < L`. -/
theorem levelTower_sub (G : ℕ → Circuit Out → Circuit Out) {m L : ℕ} (hm : m < L)
    (C : Circuit Out) :
    levelTower G m (L - m) C = G (m + 1) (levelTower G (m + 1) (L - (m + 1)) C) := by
  rw [show L - m = L - (m + 1) + 1 by omega]
  rfl

section Count

/-- **The overhead of the tower**: if `G l` multiplies the number of locations by at most `B l`,
the tower of `L` levels has at most `∏_{l ≤ L} B l` locations per location of `C`. -/
theorem card_levelTower_le (G : ℕ → Circuit Out → Circuit Out) {B : ℕ → ℕ}
    (hB : ∀ l C, Fintype.card (G l C).L ≤ B l * Fintype.card C.L) (C : Circuit Out) :
    ∀ m n, Fintype.card (levelTower G m n C).L ≤
      (∏ i ∈ range n, B (m + i + 1)) * Fintype.card C.L
  | _, 0 => by rw [range_zero, prod_empty, one_mul, levelTower]
  | m, n + 1 => by
    refine (hB (m + 1) _).trans ?_
    rw [prod_range_succ', mul_right_comm, mul_comm _ (B (m + 0 + 1))]
    refine (Nat.mul_le_mul_left _ (card_levelTower_le G hB C (m + 1) n)).trans (le_of_eq ?_)
    simp only [add_zero, show ∀ i, m + 1 + i + 1 = m + (i + 1) + 1 by intro i; ring]

end Count

variable [Fintype Out] [DecidableEq Out] {I : Type} [Fintype I]

/-- **Accuracy of a tower of level-dependent codes** (Yamasaki–Koashi, arXiv:2207.08826v3, the
recursion `p_l ≤ A(l) p_{l-1}²` preceding eq. `bound`). If the simulation by `G l` turns every
rate `q` into at most `c l * q ^ 2`, then under every adversarial local stochastic noise of rate
`p` the tower of `L` levels computes the ideal outcome distribution of `C` within
`T * levelRate c p L`, `T` the number of locations of `C`. -/
theorem statDist_levelCompile_le_levelRate {G : ℕ → Circuit Out → Circuit Out} {c : ℕ → ℝ}
    (hc : ∀ l, 0 ≤ c (l + 1))
    (hG : ∀ l C q, 0 ≤ q →
      LevelReduces I (noisy (G (l + 1) C)) (noisy C) q (c (l + 1) * q ^ 2))
    {p : ℝ} (hp : 0 ≤ p) (L : ℕ) (C : Circuit Out) (ν : AdvNoise (noisy (levelCompile G L C)) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (noisy C).ideal ≤ Fintype.card C.L * levelRate c p L := by
  have h := statDist_out_ideal_le_levelRate (I := I)
    (Loc := fun m => (levelTower G m (L - m) C).L) (fun m => noisy (levelTower G m (L - m) C))
    c p L (fun m hm => by
      have h1 := hG m (levelTower G (m + 1) (L - (m + 1)) C) _
        (levelRate_nonneg hp (fun l _ => hc l) m hm.le)
      rwa [← levelTower_sub G hm C] at h1)
    ν hν
  have h0 : ∀ n, n = 0 → statDist ν.out (noisy (levelTower G L n C)).ideal ≤
      Fintype.card (levelTower G L n C).L * levelRate c p L →
        statDist ν.out (noisy C).ideal ≤ Fintype.card C.L * levelRate c p L := by
    rintro n rfl hx
    exact hx
  exact h0 _ (Nat.sub_self L) h

/-- **Exponentially growing constants** (Yamasaki–Koashi, arXiv:2207.08826v3, Theorem
`general_logical_error_rate` for `t = 1`): if `c l ≤ 2^{α l}`, the accuracy of the tower of `L`
levels is `T (2^{2α} p)^{2^L} / 2^{α (L + 2)}`, so its threshold is at least `2^{-2α}`. -/
theorem statDist_levelCompile_le_of_le_two_rpow {G : ℕ → Circuit Out → Circuit Out} {c : ℕ → ℝ}
    (hc : ∀ l, 0 ≤ c (l + 1))
    (hG : ∀ l C q, 0 ≤ q →
      LevelReduces I (noisy (G (l + 1) C)) (noisy C) q (c (l + 1) * q ^ 2))
    {α : ℝ} (hα : ∀ l, c (l + 1) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ))) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (C : Circuit Out) (ν : AdvNoise (noisy (levelCompile G L C)) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (noisy C).ideal ≤ Fintype.card C.L *
      (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) :=
  (statDist_levelCompile_le_levelRate hc hG hp L C ν hν).trans
    (mul_le_mul_of_nonneg_left (le_div_two_rpow_of_rec_le_two_rpow_mul L
      (levelRate_nonneg hp fun l _ => hc l) (fun _ _ => le_rfl) fun l _ => hα l)
        (Nat.cast_nonneg _))

/-- One level of the Steane code: the rate `q` becomes `327645 q ^ 2`. -/
theorem levelReduces_ft (C : Circuit Out) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (noisy (ft false C)) (noisy C) q (327645 * q ^ 2) := by
  have h := (levelReduction false C).levelReduces_choose (I := I) (t := 1) (A := 810)
    (fun j => (wir C.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) j fun _ => false)
    (fun _ => subset_rfl) (fun j => card_exRec_le C j _) hq
  rwa [show ((Nat.choose 810 (1 + 1) : ℕ) : ℝ) = 327645 by norm_num [Nat.choose_two_right]] at h

/-- One level of the Bacon–Shor code: the rate `q` becomes `79401 q ^ 2`. -/
theorem levelReduces_baconShor (C : Circuit Out) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (noisy (BSTower.ft false C)) (noisy C) q (79401 * q ^ 2) := by
  have h := (BSTower.levelReduction false C).levelReduces_choose (I := I) (t := 1) (A := 399)
    (fun j => (wir C.nodup).exRec (Le := BSTower.ELab) (Lg := fun _ => BSTower.GLab) j
      fun _ => false)
    (fun _ => subset_rfl) (fun j => BSTower.card_exRec_le C j _) hq
  rwa [show ((Nat.choose 399 (1 + 1) : ℕ) : ℝ) = 79401 by norm_num [Nat.choose_two_right]] at h

/-- **Any choice of the Steane or the Bacon–Shor code at every level** has threshold at least
`1 / 327645`: the tower of `L` levels computes the ideal outcome distribution of a CSS circuit `C`
of `T` locations within `T (1 / 327645) (327645 p) ^ (2 ^ L)`, under every adversarial local
stochastic noise of rate `p` on the physical circuit. -/
theorem statDist_levelCompile_steane_or_baconShor_le {G : ℕ → Circuit Out → Circuit Out}
    (hG : ∀ l, G l = ft false ∨ G l = BSTower.ft false) {p : ℝ} (hp : 0 ≤ p) (L : ℕ)
    (C : Circuit Out) (ν : AdvNoise (noisy (levelCompile G L C)) I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 327645 * (327645 * p) ^ (2 ^ L)) := by
  have hrate : ∀ m, levelRate (fun _ => 327645) p m = 1 / 327645 * (327645 * p) ^ (2 ^ m) := by
    intro m
    induction m with
    | zero => rw [levelRate_zero]; ring
    | succ m ih => rw [levelRate_succ, ih, pow_succ 2 m, pow_mul]; ring
  rw [← hrate L]
  refine statDist_levelCompile_le_levelRate (c := fun _ => 327645) (fun _ => by norm_num)
    (fun l D q hq => ?_) hp L C ν hν
  rcases hG (l + 1) with h | h <;> rw [h]
  · exact levelReduces_ft D hq
  · intro ν hν
    obtain ⟨ν₁, h1, h2⟩ := levelReduces_baconShor D hq ν hν
    exact ⟨ν₁, h1, fun j => (h2 j).trans
      (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg q))⟩

/-- **The Steane tower on a layer of Bacon–Shor blocks**. If `79401 p ^ 2 ≤ 1 / 327645`, encoding
the level `k` Steane simulation of `C` once more in the `[[9, 1, 3]]` Bacon–Shor code gives the
accuracy `T (1 / 327645) (327645 · 79401 p ^ 2) ^ (2 ^ k)` under every adversarial local
stochastic noise of rate `p` on the physical circuit. The largest such `p` is
`(327645 · 79401) ^ (-1/2)`, about `6.2 · 10⁻⁶`, twice the threshold of the Steane tower alone. -/
theorem statDist_baconShor_steane_le (C : Circuit Out) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : 79401 * p ^ 2 ≤ 1 / 327645) (k : ℕ)
    (ν : AdvNoise (noisy (BSTower.ft false (tower C k))) I) (hν : ∀ L, ν.rate L ≤ p) :
    statDist ν.out (noisy C).ideal ≤
      Fintype.card C.L * (1 / 327645 * (327645 * (79401 * p ^ 2)) ^ (2 ^ k)) := by
  obtain ⟨ν₁, hout, hrate⟩ := levelReduces_baconShor (tower C k) hp0 ν hν
  rw [← hout]
  exact tower_statDist_le' C (by positivity) hp k ν₁ hrate

end CSSTower
