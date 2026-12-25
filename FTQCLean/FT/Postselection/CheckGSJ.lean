/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Postselection.CheckCircuit
import FTQCLean.FT.Postselection.GSJCertificate
import FTQCLean.Clifford.Matrix.Gates

/-!
# The GSJ `d = 3` check circuit on 13 qubits: single faults

The Hilbert space of the 13 qubits of `GSJCertificate`, split into the 7 data qubits `dq` and the
6 partners `pq`.
* `lift w`: the data state `w` with every partner in `|+⟩` (unnormalized).
* `readout u`: every partner measured in `X` and postselected on `+` (unnormalized).
* `toMatrix_mulVec_lift`: a Pauli operator with no `Z` on the partners acts on `lift w` by its
  data part.
* `readout_kill`: one with a `Z` on a partner is rejected by the readout.
-/

open Matrix Finset Pauli Cultivation ColorCode2D GSJCertificate CheckCircuit

namespace CheckGSJ

/-- The state space of the 13 qubits. -/
abbrev V13 := (Fin 13 → F2) → ℂ

/-- The partners. -/
def pq : Fin 6 → Fin 13 := ![1, 2, 4, 6, 9, 12]

/-- The configuration with data `x` and partners `p`. -/
def join (x : Fin 7 → F2) (p : Fin 6 → F2) : Fin 13 → F2 :=
  ![x 6, p 0, p 1, x 4, p 2, x 0, p 3, x 5, x 2, p 4, x 1, x 3, p 5]

theorem join_dq (x : Fin 7 → F2) (p : Fin 6 → F2) : join x p ∘ dq = x := by
  funext i; fin_cases i <;> rfl

theorem join_pq (x : Fin 7 → F2) (p : Fin 6 → F2) : join x p ∘ pq = p := by
  funext i; fin_cases i <;> rfl

theorem join_add (x : Fin 7 → F2) (p : Fin 6 → F2) : join x p = join x 0 + join 0 p := by
  funext i; fin_cases i <;> simp [join]

/-- The register as data and partners. -/
def split : (Fin 13 → F2) ≃ (Fin 7 → F2) × (Fin 6 → F2) where
  toFun y := (y ∘ dq, y ∘ pq)
  invFun xp := join xp.1 xp.2
  left_inv y := by funext i; fin_cases i <;> rfl
  right_inv xp := by ext i <;> fin_cases i <;> rfl

/-- The data state `w` with the partners in `|+⟩`. -/
def lift (w : (Fin 7 → F2) → ℂ) : V13 := fun y => w (y ∘ dq)

/-- The partners postselected on `+`. -/
def readout (u : V13) : (Fin 7 → F2) → ℂ := fun x => ∑ p, u (join x p)

theorem readout_lift (w : (Fin 7 → F2) → ℂ) : readout (lift w) = (64 : ℂ) • w := by
  funext x
  simp only [readout, lift, join_dq, sum_const, card_univ, Fintype.card_fun, Fintype.card_fin,
    ZMod.card, Pi.smul_apply, nsmul_eq_mul, smul_eq_mul]
  norm_num

/-- The action of a Pauli matrix on a vector. -/
theorem toMatrix_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (P : Pauli ι)
    (v : (ι → F2) → ℂ) (t : ι → F2) :
    (toMatrix P *ᵥ v) t = Complex.I ^ P.phase.val * (-1) ^ (P.z ⬝ᵥ (t + P.x)).val *
      v (t + P.x) := by
  rw [mulVec, dotProduct, sum_eq_single (t + P.x)]
  · rw [toMatrix_apply]
    split_ifs with h
    · rfl
    · exact absurd (StabilizerSectors.add_add_cancel t P.x).symm h
  · intro s _ hs
    rw [toMatrix_apply]
    split_ifs with h
    · exact absurd (by rw [h, StabilizerSectors.add_add_cancel]) hs
    · rw [zero_mul]
  · simp

theorem dot_split (z t : Fin 13 → F2) :
    z ⬝ᵥ t = (z ∘ dq) ⬝ᵥ (t ∘ dq) + (z ∘ pq) ⬝ᵥ (t ∘ pq) := by
  simp only [dotProduct, Fin.sum_univ_succ, Fin.sum_univ_zero, Function.comp_apply]
  simp [dq, pq]
  ring

/-- **A Pauli operator with no `Z` on the partners acts on the data part.** -/
theorem toMatrix_mulVec_lift (P : Pauli (Fin 13)) (hP : P.z ∘ pq = 0)
    (w : (Fin 7 → F2) → ℂ) : toMatrix P *ᵥ lift w = lift (toMatrix (restr P) *ᵥ w) := by
  funext y
  rw [toMatrix_mulVec_apply, lift, lift, toMatrix_mulVec_apply, dot_split, hP]
  have : (y + P.x) ∘ dq = y ∘ dq + P.x ∘ dq := rfl
  simp [restr, zero_dotProduct, this, dotProduct_add]

theorem neg_one_pow_add_one (a : F2) : (-1 : ℂ) ^ (a + 1).val = -(-1) ^ a.val := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [show (1 : F2) + 1 = 0 from rfl, show (1 : F2).val = 1 from rfl]

/-- **A frame with a `Z` on a partner is rejected by the readout.** -/
theorem readout_kill (P : Pauli (Fin 13)) {i₀ : Fin 6} (h : P.z (pq i₀) = 1)
    (w : (Fin 7 → F2) → ℂ) : readout (toMatrix P *ᵥ lift w) = 0 := by
  funext x
  set e : Fin 6 → F2 := Pi.single i₀ 1
  have hflip : ∀ p, (toMatrix P *ᵥ lift w) (join x (p + e)) =
      -(toMatrix P *ᵥ lift w) (join x p) := fun p => by
    rw [toMatrix_mulVec_apply, toMatrix_mulVec_apply]
    have hc : ∀ q : Fin 6 → F2, (join x q + P.x) ∘ dq = x + P.x ∘ dq := fun q => by
      rw [show (join x q + P.x) ∘ dq = join x q ∘ dq + P.x ∘ dq from rfl, join_dq]
    have h2 : P.z ⬝ᵥ (join x (p + e) + P.x) = P.z ⬝ᵥ (join x p + P.x) + 1 := by
      rw [dot_split, dot_split, hc, hc]
      rw [show (join x (p + e) + P.x) ∘ pq = join x (p + e) ∘ pq + P.x ∘ pq from rfl,
        show (join x p + P.x) ∘ pq = join x p ∘ pq + P.x ∘ pq from rfl, join_pq, join_pq,
        add_right_comm p e, dotProduct_add (P.z ∘ pq) (p + P.x ∘ pq) e]
      simp [e, dotProduct_single, h, add_assoc]
    rw [lift, lift, hc, hc, h2, neg_one_pow_add_one]
    ring
  have hs := Equiv.sum_comp (Equiv.addRight e) fun p => (toMatrix P *ᵥ lift w) (join x p)
  simp only [Equiv.coe_addRight, hflip, sum_neg_distrib] at hs
  simp only [readout, Pi.zero_apply]
  linear_combination -hs / 2

end CheckGSJ
