/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Erasure.Hazard.Channel
import FTQCLean.FT.Erasure.Hazard.Rate

/-!
# Exponential sparse-check converse for overlapping hazards

The check correction counts triggers, while the entropy term counts
physical sites lost at least once. The decoder sees the physical flags.
No restriction is placed on the number of checks acting on an atom.
-/

open Finset Real PatternLoss

namespace HazardLoss

variable {ι β k : Type} {κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype β] [DecidableEq β]
  [Fintype k] [DecidableEq k] (H : β → Finset ι) {S : StabCode ι} {M : κ → Pauli ι}

/-- A rate excess above any of the hazard profile lines gives a finite
exponential converse. The incidence of triggers may vary from site to site. -/
theorem fidelity_le_of_rate (hM : S.IsGeneratedBy M)
    {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) {w B r : ℕ}
    (hw : ∀ i, (touching H (Symp.support (M i).toSymp)).card ≤ w)
    (hB : ∀ j, (H j).card ≤ B) (hr : ∀ i, (incident H i).card ≤ r)
    {Q : ErasurePairing (lost H) (faultWeight (fun _ => p))} {η : ℝ}
    (hq : Q.MarginalLE η) (hη : 0 < η) (hη' : η ≤ 1)
    {ρ : ℝ} (hρ : ρ * Fintype.card ι ≤ ∑ i, rate H (fun _ => p) i)
    {γ : ℝ} (hγ : γ * Fintype.card ι = Fintype.card β)
    {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (ceiling p ρ η w (2 * B) t γ + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity (lost H) (faultWeight (fun _ => p)) (KrausFamily.single U.toMatrix) D ≤
      exp (-(Fintype.card ι * (GroupLoss.lineSlope p (1 - η) w (2 * B) t * ε) ^ 2) /
        (8 * (p * B * r))) :=
  (bounded H).fidelity_le_of_density (fun _ => hp) (fun _ => hp') U hD
    (cost_le H hp hB hr)
    (mul_nonneg (GroupLoss.lineSlope_pos hp hp' (sub_nonneg.2 hη')
      (sub_lt_self 1 hη) _ _ _).le hε)
    (meanLogical_ge_rate H hM hp hp' hw (fun j => Nat.mul_le_mul_left 2 (hB j))
      hq hη hη' hρ hγ hgap)

/-- Conditional loss bound for uniform triggers, at most B sites per
trigger and at most d+1 triggers per site. -/
noncomputable def conditional (p : ℝ) (B d : ℕ) : ℝ :=
  ((d + 1 : ℕ) : ℝ) * (p / (1 - p) ^ (B * d + 1))

/-- **Regular overlapping triggers.** The only check input is its
ordinary Pauli weight. The incidence count d+1 is a property of the
loss events. Neither linear distance nor a qubit degree bound on the
code is assumed. -/
theorem fidelity_le_regular (hM : S.IsGeneratedBy M) {w B d : ℕ}
    (hw : ∀ i, (M i).weight ≤ w) (hB : ∀ j, (H j).card = B) (hB' : 0 < B)
    (hd : ∀ i, (incident H i).card = d + 1)
    {x p : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1 / 2) (hp : 0 < p) (hpx : p ≤ x * (1 - x) ^ (B * d))
    (hη : conditional p B d ≤ 1) {t : ℕ} {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : (ceiling p (1 - (1 - p) ^ (d + 1)) (conditional p B d)
      (w * (d + 1)) (2 * B) t ((d + 1 : ℕ) / (B : ℝ)) + ε) * Fintype.card ι ≤ S.numLogical)
    (U : Encoder S.codeSpace k) {D : KrausFamily (ι → Option F2) k} (hD : D.IsTP) :
    fidelity (lost H) (faultWeight (fun _ => p)) (KrausFamily.single U.toMatrix) D ≤
      exp (-(Fintype.card ι * (GroupLoss.lineSlope p (1 - conditional p B d)
        (w * (d + 1)) (2 * B) t * ε) ^ 2) / (8 * (p * B * (d + 1 : ℕ)))) := by
  obtain ⟨Q, hq⟩ := paired_uniform H (fun j => (hB j).le) (fun i => (hd i).le) hx hx' hp.le hpx
  have hs : 0 < 1 - p := by
    have h : (1 - x) ^ (B * d) ≤ 1 := pow_le_one₀ (by linarith) (sub_le_self 1 hx)
    linarith only [mul_le_mul_of_nonneg_left h hx, hx', hpx]
  have ht (i : κ) : (touching H (Symp.support (M i).toSymp)).card ≤ w * (d + 1) :=
    (card_touching_le H (fun j => (hd j).le) _).trans (Nat.mul_le_mul_right _ (hw i))
  have hρ : (1 - (1 - p) ^ (d + 1)) * Fintype.card ι =
      ∑ i, rate H (fun _ => p) i := by
    simp only [fun i => rate_uniform H p (hd i), sum_const, card_univ, nsmul_eq_mul, mul_comm]
  have hγ : ((d + 1 : ℕ) / (B : ℝ)) * Fintype.card ι = Fintype.card β := by
    have h := sum_card H
    simp only [hB, hd, sum_const, card_univ, nsmul_eq_mul] at h
    rw [div_mul_eq_mul_div, div_eq_iff (by positivity : (B : ℝ) ≠ 0), h, mul_comm]
  exact fidelity_le_of_rate H hM hp.le (by linarith) ht (fun j => (hB j).le)
    (fun i => (hd i).le) hq (by positivity) hη hρ.le hγ hε hgap U hD

end HazardLoss
