/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Tableau.Signed

/-!
# Uniqueness of a stabilizer state

A complete set of independent commuting Pauli operators fixes at most one state up to a scalar
(Gottesman, Section 3.2: `n` independent generators on `n` qubits fix a one-dimensional space).

**Abstract form** (`Tableau.StabData.stab_unique`). On an additive group `V` (the
configurations), a set of constraints of two sorts:

* *diagonal* constraints `v u ≠ 0 → z_i u = s_i` for additive functionals `z_i` (a Pauli operator
  without `X` part fixing `v`);
* *translations* `v (u + x_j) = φ_j u · v u` for vectors `x_j` and factors `φ_j` that do not
  depend on `v` (a Pauli operator with `X` part `x_j`);

in echelon form: readers `c_j` with `c_j x_k = δ_{jk}`, `z_i x_j = 0`, and a configuration
determined by the values of the `z_i` and `c_j`. Two functions satisfying the same constraints
are proportional: `v u · w c = w u · v c` at the base configuration `c`.

**Pauli form** (`Tableau.SPauli.Fixes.translate`, `Tableau.SPauli.Fixes.diag`). A signed Pauli
operator `i^k X^x Z^z` fixing `ψ` at a record gives the translation by `x` with factor
`(-1)^{s} i^{-k} (-1)^{z ⬝ (u + x)}`; one with `x = 0` and `k ∈ {0, 2}` gives a diagonal
constraint.

## Main statements

* `FTQCLean.Tower.Tableau.StabData.stab_unique`.
* `FTQCLean.Tower.Tableau.SPauli.Fixes.translate`, `FTQCLean.Tower.Tableau.SPauli.Fixes.diag`.
-/

open Finset Matrix

namespace FTQCLean.Tower.Tableau

variable {V : Type} [AddCommGroup V] {r s : ℕ}

/-- Data of a complete set of diagonal constraints and translations. -/
structure StabData (V : Type) [AddCommGroup V] (r s : ℕ) where
  /-- The diagonal functionals. -/
  z : Fin r → V →+ F2
  /-- The values of the diagonal constraints. -/
  zs : Fin r → F2
  /-- The translations. -/
  x : Fin s → V
  /-- The factors of the translations. -/
  φ : Fin s → V → ℂ
  /-- The pivot readers of the translations. -/
  c : Fin s → V →+ F2

namespace StabData

variable (D : StabData V r s)

/-- A function on `V` satisfies the constraints of `D`. -/
def Fixes (v : V → ℂ) : Prop :=
  (∀ i u, v u ≠ 0 → D.z i u = D.zs i) ∧ ∀ j u, v (u + D.x j) = D.φ j u * v u

/-- The constraints are in echelon form and complete. -/
structure IsEchelon : Prop where
  /-- The readers select the pivots of the translations. -/
  c_x : ∀ j k, D.c j (D.x k) = if j = k then 1 else 0
  /-- The diagonal functionals vanish on the translations. -/
  z_x : ∀ i j, D.z i (D.x j) = 0
  /-- A configuration is determined by the values of the functionals and readers. -/
  sep : ∀ u u', (∀ i, D.z i u = D.z i u') → (∀ j, D.c j u = D.c j u') → u = u'

theorem fixes_sum {v w : V → ℂ} (hv : D.Fixes v) (hw : D.Fixes w) (S : Finset (Fin s)) (u : V) :
    ∃ Φ : ℂ, v (u + ∑ j ∈ S, D.x j) = Φ * v u ∧ w (u + ∑ j ∈ S, D.x j) = Φ * w u := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨1, by simp, by simp⟩
  | insert a S ha ih =>
    obtain ⟨Φ, h1, h2⟩ := ih
    refine ⟨D.φ a (u + ∑ j ∈ S, D.x j) * Φ, ?_, ?_⟩
    · rw [sum_insert ha, add_left_comm, add_comm (D.x a), hv.2, h1, mul_assoc]
    · rw [sum_insert ha, add_left_comm, add_comm (D.x a), hw.2, h2, mul_assoc]

/-- **Two functions satisfying a complete set of constraints are proportional.** -/
theorem stab_unique (hD : D.IsEchelon) {v w : V → ℂ} (hv : D.Fixes v) (hw : D.Fixes w)
    (c : V) (hcz : ∀ i, D.z i c = D.zs i) (hcc : ∀ j, D.c j c = 0) (u : V) :
    v u * w c = w u * v c := by
  classical
  by_cases hu : ∀ i, D.z i u = D.zs i
  · set S := Finset.univ.filter fun j => D.c j u = 1 with hS
    have hu' : u + ∑ j ∈ S, D.x j = c := by
      refine hD.sep _ _ (fun i => ?_) (fun j => ?_)
      · rw [map_add, map_sum, Finset.sum_eq_zero (fun j _ => hD.z_x i j), add_zero, hu, hcz]
      · rw [map_add, map_sum, hcc]
        simp_rw [hD.c_x]
        rw [Finset.sum_ite_eq]
        by_cases hj : D.c j u = 1
        · rw [ite_eq_left_iff.2 (fun h => absurd (by simpa [hS] using hj) h), hj]; decide
        · rw [ite_eq_right_iff.2 (fun h => absurd h (by simpa [hS] using hj))]
          rcases F2.eq_zero_or_eq_one (D.c j u) with h | h
          · rw [h]; rfl
          · exact absurd h hj
    obtain ⟨Φ, ev, ew⟩ := D.fixes_sum hv hw S u
    rw [hu'] at ev ew
    rw [ev, ew]
    ring
  · push Not at hu
    obtain ⟨i, hi⟩ := hu
    have h1 : v u = 0 := by by_contra h; exact hi (hv.1 i u h)
    have h2 : w u = 0 := by by_contra h; exact hi (hw.1 i u h)
    rw [h1, h2]; ring

/-- **The ratio form**: if `w c ≠ 0`, then `v = (v c / w c) • w`. -/
theorem eq_smul (hD : D.IsEchelon) {v w : V → ℂ} (hv : D.Fixes v) (hw : D.Fixes w)
    (c : V) (hcz : ∀ i, D.z i c = D.zs i) (hcc : ∀ j, D.c j c = 0) (hwc : w c ≠ 0) :
    v = (v c / w c) • w := by
  funext u
  have := D.stab_unique hD hv hw c hcz hcc u
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hwc, mul_comm (v c), ← this]

end StabData

/-! ### Constraints from signed Pauli operators -/

theorem F2.add_add_cancel {Q : Type} (a b : Q → F2) : a + b + b = a := by
  funext q
  simp only [Pi.add_apply]
  generalize a q = u
  generalize b q = w
  revert u w
  decide

theorem sgnC_inj {a b : F2} (h : sgnC a = sgnC b) : a = b := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl
  all_goals first | rfl | (norm_num [sgnC] at h)

namespace SPauli

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The factor of the translation of a signed Pauli operator. -/
noncomputable def factor (e : SPauli Q) (τ : ℕ → F2) (u : Q → F2) : ℂ :=
  sgnC (sgnBit e.r τ) * Complex.I ^ e.p.phase.val * sgnC (e.p.z ⬝ᵥ u)

theorem toMatrix_mulVec_apply (p : Pauli Q) (ψ : (Q → F2) → ℂ) (u : Q → F2) :
    (Pauli.toMatrix p *ᵥ ψ) u =
      Complex.I ^ p.phase.val * sgnC (p.z ⬝ᵥ (u + p.x)) * ψ (u + p.x) := by
  rw [mulVec, dotProduct, Finset.sum_eq_single (u + p.x)]
  · rw [Pauli.toMatrix_apply, ite_eq_left (F2.add_add_cancel u p.x).symm, neg_one_pow_val]
  · intro s _ hs
    rw [Pauli.toMatrix_apply, ite_eq_right, zero_mul]
    rintro rfl
    exact hs (F2.add_add_cancel s p.x).symm
  · simp

/-- **The translation of a fixing operator**: `ψ (u + x) = factor u · ψ u`. -/
theorem Fixes.translate {e : SPauli Q} {τ : ℕ → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes τ ψ)
    (u : Q → F2) : ψ (u + e.p.x) = e.factor τ u * ψ u := by
  have h := congrFun he (u + e.p.x)
  rw [toMatrix_mulVec_apply, F2.add_add_cancel, Pi.smul_apply, smul_eq_mul] at h
  have hσ := sgnC_mul_self (sgnBit e.r τ)
  unfold factor
  linear_combination (-sgnC (sgnBit e.r τ)) * h - ψ (u + e.p.x) * hσ

/-- **The diagonal constraint of a fixing operator without `X` part and with phase `i^{2a}`**:
`ψ u ≠ 0 → z ⬝ u = a + r ⬝ τ`. -/
theorem Fixes.diag {e : SPauli Q} {τ : ℕ → F2} {ψ : (Q → F2) → ℂ} (he : e.Fixes τ ψ)
    (hx : e.p.x = 0) (a : F2) (ha : e.p.phase = 2 * (a.val : ZMod 4)) (u : Q → F2)
    (hu : ψ u ≠ 0) : e.p.z ⬝ᵥ u = a + sgnBit e.r τ := by
  have h := congrFun he u
  rw [toMatrix_mulVec_apply, hx, add_zero, Pi.smul_apply, smul_eq_mul] at h
  have h' : Complex.I ^ e.p.phase.val * sgnC (e.p.z ⬝ᵥ u) = sgnC (sgnBit e.r τ) :=
    mul_right_cancel₀ hu h
  have hI : Complex.I ^ e.p.phase.val = sgnC a := by
    rw [ha]
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · simp
    · rw [show (2 * ((1 : F2).val : ZMod 4)) = 2 from rfl]
      simp [show (2 : ZMod 4).val = 2 from rfl]
  rw [hI, ← sgnC_add] at h'
  have h2 := sgnC_inj h'
  rw [← h2, ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

end SPauli

end FTQCLean.Tower.Tableau
