/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.MajorityCompression

/-!
# A subsystem code with one clean ancillary qubit

The gauge need not have a stabilizer presentation. All matrix identities concern
the entire gauge space, including the entries between different gauge vectors.
-/

open Matrix LinearCode
open scoped Kronecker

noncomputable section

namespace Reliability

variable {ι A G : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq A] [DecidableEq G]

/-- Subsystem Knill–Laflamme condition in the Pauli basis.
The first tensor factor carries the protected system. -/
def SubsystemDistance (W : Matrix (ι → F2) (A × G) ℂ) (d : ℕ) : Prop :=
  Wᴴ * W = 1 ∧ ∀ P : Pauli ι, P.weight < d →
    ∃ B : Matrix G G ℂ, Wᴴ * P.toMatrix * W = (1 : Matrix A A ℂ) ⊗ₖ B

/-- The Gram matrix for any two errors of combined weight below the distance
is the identity on the logical system tensored with a gauge matrix. -/
theorem SubsystemDistance.gram {W : Matrix (ι → F2) (A × G) ℂ} {d : ℕ}
    (h : SubsystemDistance W d) (P Q : Pauli ι) (hw : P.weight + Q.weight < d) :
    ∃ B : Matrix G G ℂ, (P.toMatrix * W)ᴴ * (Q.toMatrix * W) =
      (1 : Matrix A A ℂ) ⊗ₖ B := by
  have hw' : (P⁻¹ * Q).weight < d := by
    refine lt_of_le_of_lt (GenPauli.weight_mul_le _ _) ?_
    rwa [GenPauli.weight_inv]
  obtain ⟨B, hB⟩ := h.2 _ hw'
  refine ⟨B, ?_⟩
  rw [Matrix.conjTranspose_mul, Pauli.conjTranspose_toMatrix,
    ← Matrix.mul_assoc, Matrix.mul_assoc Wᴴ, ← map_mul, hB]

/-- Restricting the gauge space to any subset of an orthonormal basis
preserves the subsystem condition. -/
theorem SubsystemDistance.restrict {W : Matrix (ι → F2) (A × G) ℂ} {d : ℕ}
    (h : SubsystemDistance W d) {H : Type*} [DecidableEq H] (e : H ↪ G) :
    SubsystemDistance (W.submatrix id (Prod.map id e)) d := by
  constructor
  · ext ⟨a, i⟩ ⟨b, j⟩
    change (Wᴴ * W) (a, e i) (b, e j) = _
    simp [h.1, Matrix.one_apply]
  · intro P hw
    obtain ⟨B, hB⟩ := h.2 P hw
    refine ⟨B.submatrix e e, ?_⟩
    ext ⟨a, i⟩ ⟨b, j⟩
    change (Wᴴ * P.toMatrix * W) (a, e i) (b, e j) = _
    rw [hB, Matrix.kronecker_apply, Matrix.kronecker_apply]
    rfl

namespace Majority

variable {r d : ℕ}

theorem overlap_other (g h : Gauge ι r) (hne : g ≠ h) (hr : 2 * r ≤ Fintype.card ι) :
    entry 1 0 g 0 h = 0 := by
  by_cases hb : g.2.1 = h.2.1
  · rw [entry_one]
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases ha : amplitude 0 g x = 0
    · simp [ha]
    by_cases hc : amplitude 0 h x = 0
    · simp [hc]
    obtain ⟨hg₁, hg₂⟩ := constraints ha
    obtain ⟨hh₁, hh₂⟩ := constraints hc
    have hp : g.1 = h.1 := by
      apply Subtype.ext
      funext i
      simpa [parity] using congrFun (hg₁.symm.trans hh₁) i
    exact (hne (Prod.ext hp (Prod.ext hb (hg₂.symm.trans hh₂)))).elim
  obtain ⟨j, hj⟩ : ∃ j, g.2.1.val j ≠ h.2.1.val j := by
    by_contra! hcon
    exact hb (Subtype.ext (funext hcon))
  have hs : F2.sign ℂ (g.2.1.val j) * F2.sign ℂ (h.2.1.val j) = -1 := by
    rcases F2.eq_zero_or_eq_one (g.2.1.val j) with hg | hg <;>
      rcases F2.eq_zero_or_eq_one (h.2.1.val j) with hh | hh <;> simp_all
  have htw := entry_flip 1 0 g 0 h j (by simp)
  have he := entry_diag 1 g h (0 + 1) (by simpa [two_mul] using hr)
  rw [he, hs] at htw
  have hz : (2 : ℂ) * entry 1 0 g 0 h = 0 := by
    rw [two_mul, ← sub_neg_eq_add, sub_eq_zero]
    simpa using htw
  exact (mul_eq_zero.mp hz).resolve_left two_ne_zero

/-- The two-majority code has distance at least the side length less twice
the number of negative signs allowed on either axis. -/
theorem distance (hd : 0 < d) (hr : 2 * r + d ≤ Fintype.card ι + 1) :
    SubsystemDistance (enc ι r) d := by
  have hzero : 2 * r + (1 : Pauli (Sites ι)).weight ≤ Fintype.card ι := by
    simp only [GenPauli.weight_one]
    omega
  rw [two_mul] at hzero
  constructor
  · ext ⟨t, g⟩ ⟨v, h⟩
    rw [show (enc ι r)ᴴ * enc ι r =
        (enc ι r)ᴴ * (1 : Pauli (Sites ι)).toMatrix * enc ι r by simp]
    change entry 1 t g v h = _
    by_cases htv : t = v
    · subst v
      by_cases hgh : g = h
      · subst h
        simp [overlap_self]
      rw [entry_diag _ _ _ _ hzero, overlap_other g h hgh (by omega)]
      simp [hgh]
    rw [entry_off _ _ _ htv hzero]
    simp [htv]
  · intro P hw
    have hs : r + r + P.weight ≤ Fintype.card ι := by omega
    refine ⟨Matrix.of fun g h ↦ entry P 0 g 0 h, ?_⟩
    ext ⟨t, g⟩ ⟨v, h⟩
    rw [Matrix.kronecker_apply, Matrix.one_apply, Matrix.of_apply]
    change entry P t g v h = _
    by_cases htv : t = v
    · subst v
      rw [entry_diag _ _ _ _ hs, ite_eq_left rfl, one_mul]
    rw [entry_off _ _ _ htv hs, ite_eq_right htv, zero_mul]

end Majority
end Reliability
