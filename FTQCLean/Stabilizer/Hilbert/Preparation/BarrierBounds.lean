/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.Hilbert.Preparation.BarrierBand
import FTQCLean.Stabilizer.Hilbert.Preparation.CutSyndrome
import FTQCLean.Quantum.Code.Preparation.ProtectedPreparation

/-!
# Rate, energy barrier and shallow preparation

The protected logical count at barrier height `b` obeys Singleton's
bound at distance `2*r + 2` whenever `δ*r ≤ b`. Even a single surviving
logical pair suppresses the probability of shallow preparation of
the entire low-energy window, with no assumption on check weight.

The tail concerns coherent acceptance of all low-energy syndromes,
including arbitrary discarded workspace. The input can also be a
superposition in a Hamming ball.
-/

open Matrix Finset Pauli Module

namespace StabCode

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    {S : StabCode ι} {G : κ → Pauli ι} {a b r δ : ℕ}

private theorem two_le_pow {k : ℕ} (hk : 0 < k) : 2 ≤ 2 ^ k :=
  (pow_one (2 : ℕ)).ge.trans (Nat.pow_le_pow_right (by decide) hk)

/-- **Barrier versus surviving logical rate.** The ordinary code
obtained by extracting a protected subcode obeys the quantum Singleton
bound (Gottesman, Theorem 7.3). This applies even when the distance
of the original stabilizer code is one. -/
theorem IsGeneratedBy.barrierQubits_singleton (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b)
    (hr : δ * r ≤ b) :
    S.barrierQubits G b + 4 * r + 2 ≤ Fintype.card ι := by
  have hp := hG.protects_energyWindow (q := 2 * r + 1) (b := b) hδ
    (Subset.refl (energyWindow 0 0)) (by simpa only [show (2 * r + 1) / 2 = r by omega,
      mul_zero, zero_add] using hr)
  have hn : syndromeBand G (energyWindow 0 0) ≠ ⊥ := by
    have hh := syndromeSpace_le_band G (A := energyWindow 0 0)
      (s := 0) (mem_energyWindow_zero.2 (by simp))
    rw [hG.syndromeSpace_zero] at hh
    exact fun hz => S.codeSpace_ne_bot (eq_bot_iff.2 (hh.trans hz.le))
  obtain ⟨V, _, hd, hdist, _⟩ := hp.exists_subcode hn
  have he := QCode.singleton_bound ((two_le_pow hk).trans hd) hdist
  rw [show Fintype.card F2 = 2 by simp [F2, ZMod.card]] at he
  have ht := (Nat.mul_le_mul_right _ hd).trans he
  rw [← pow_add, Nat.pow_le_pow_iff_right (by decide : 2 ≤ 2)] at ht
  omega

/-- Zero check degree leaves every logical Pauli accessible by a walk
of height zero. -/
theorem IsGeneratedBy.degree_pos_of_barrier (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b) :
    0 < δ := by
  by_contra! hn
  have := hG.barrierQubits_singleton hδ hk (r := Fintype.card ι) (by
    rw [Nat.eq_zero_of_le_zero hn, zero_mul]
    exact Nat.zero_le _)
  omega

variable {η : Type*} [Fintype η] [DecidableEq η] {s t ℓ : ℕ}
    {U : Matrix (ι ⊕ η → F2) (ι ⊕ η → F2) ℂ}

/-- **Exponential probability bound for a whole energy window.**
The barrier refers to single-site errors starting in the zero syndrome.
The target signs can be arbitrary. -/
theorem IsGeneratedBy.barrier_mass (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b)
    (h : QCode.Spread U s t) (hs : 0 < s) (ht : 0 < t) (hb : 2 * a + δ * (s * ℓ / 2) ≤ b)
    (x : ι ⊕ η → F2) (z : κ → F2) :
    Real.exp ((ℓ : ℝ) ^ 2 / (8 * (QCode.activeWidth ι η t : ℝ))) *
      syndromeBallMass (fun j => GenPauli.inl (G j)) (QCode.prepared U x) z a ≤ 1 := by
  have hp := hG.protects_energyWindow hδ (Subset.refl (energyWindow z a)) hb
  rw [syndromeBallMass, sum_syndromeMass_inl_eq hG.isHermitian]
  exact hp.prepared_overlap h (two_le_pow hk) hs ht x

/-- A coherent input error ball can be allowed simultaneously. -/
theorem IsGeneratedBy.barrier_ball_mass (hG : S.IsGeneratedBy G)
    (hδ : ∀ i, #{j | i ∈ (G j).support} ≤ δ) (hk : 0 < S.barrierQubits G b)
    (h : QCode.Spread U s t) (hs : 0 < s) (ht : 0 < t) (hb : 2 * a + δ * (s * ℓ / 2) ≤ b)
    (x : ι ⊕ η → F2) (z : κ → F2) (ψ : EuclideanSpace ℂ (ι ⊕ η → F2))
    (hψ : ∀ y, ψ y ≠ 0 → hammingDist x y ≤ r) :
    Real.exp ((ℓ : ℝ) ^ 2 / (16 * (QCode.activeWidth ι η t : ℝ))) *
      syndromeBallMass (fun j => GenPauli.inl (G j)) (toEuclideanLin U ψ) z a ≤
        2 ^ (6 * r) * ‖ψ‖ ^ 2 := by
  have hp := hG.protects_energyWindow hδ (Subset.refl (energyWindow z a)) hb
  rw [syndromeBallMass, sum_syndromeMass_inl_eq hG.isHermitian]
  exact hp.ball_overlap h (two_le_pow hk) hs ht x ψ hψ

end StabCode
