/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.FaultCriterion.Circuit
import FTQCLean.Quantum.Code.Enumerators.LinearProgramming
import FTQCLean.Quantum.Code.Enumerators.Singleton
import FTQCLean.Stabilizer.Hilbert.Detection
import FTQCLean.Stabilizer.Bounds.RainsSmall

/-!
# How many T gates a fault distance needs

A circuit as in `FaultCriterion.one_code_decides` that tolerates `Z` faults right after any `d - 1`
of its gates has a stabilizer code on its gates with distance at least `d`, which encodes as many
qubits as the output code. So bounds on codes are bounds on the number of gates.

This is the lower bound of Corollary 21 of arXiv:2611.24852 together with Lemma 15 there, in the
form that is used for Theorem 3. Only `Z` faults after gates are assumed harmless. For the `T` gate
Theorem 3 gives `max (2 d) (d + 7)` and, for odd `d`, `3 d - 4`. Here the bounds `3 d - 4` for odd
`d ≤ 15` and `3 d - 6` for even `d ≤ 16` are proved; `2 d` and `d + 7` are not. They hold for
all diagonal one-qubit gates without a zero entry.

## Main statements

* `FaultCriterion.exists_code_of_harmless`: the code with distance at least `d`.
* `FaultCriterion.harmless_of_weight_lt`: a configuration whose error on the gates is equivalent to
  one on fewer than `d` gates is harmless (first part of Theorem 22 there).
* `FaultCriterion.card_gates_ge`: at least `k + 2 (d - 1)` gates.
* `FaultCriterion.card_gates_ge_five`: at least `11` gates for `d = 5`.
* `FaultCriterion.card_gates_ge_rains`: at least `3 d - 4` gates for odd `d ≤ 15` and `3 d - 6` for
  even `d ≤ 16`, by the bound of Rains (`StabCode.rains_odd`, `StabCode.rains_even`).
-/

open Matrix Pauli

namespace FaultCriterion

variable {β κ : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
theorem numY_mk_zero (a : κ → F2) : numY (Symp.mk 0 a : Symp κ F2) = 0 := by simp [numY]

theorem W_mk_zero_mulVec (a : κ → F2) (φ : (κ → F2) → ℂ) (y : κ → F2) :
    (W (Symp.mk 0 a) *ᵥ φ) y = F2.sign ℂ (a ⬝ᵥ y) * φ y := by
  simp [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, F2.sign, numY_mk_zero]

/-- A Pauli operator shifts the argument and multiplies by a sign and a phase. -/
theorem exists_W_mulVec (q : Symp κ F2) (φ : (κ → F2) → ℂ) : ∃ c : ℂ, ∀ y,
    (W q *ᵥ φ) y = c * F2.sign ℂ (Symp.z q ⬝ᵥ y) * φ (y + Symp.x q) := by
  refine ⟨Complex.I ^ (herm q).phase.val * F2.sign ℂ (Symp.z q ⬝ᵥ Symp.x q), fun y => ?_⟩
  have h : ∀ s : κ → F2, y = s + Symp.x q ↔ s = y + Symp.x q := fun s => by
    constructor
    · rintro rfl
      funext j
      simp [add_assoc, F2.add_self]
    · rintro rfl
      funext j
      simp [add_assoc, F2.add_self]
  have h1 : (W q *ᵥ φ) y = Complex.I ^ (herm q).phase.val *
      F2.sign ℂ (Symp.z q ⬝ᵥ (y + Symp.x q)) * φ (y + Symp.x q) := by
    simp only [Matrix.mulVec, dotProduct, Pauli.toMatrix_apply, herm_x, herm_z, h, ite_mul,
      zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true, F2.sign]
  rw [h1, dotProduct_add, F2.sign_add]
  ring

/-- **An error with an `X` part is a superposition of `Z` errors on the same gates** (Lemma 15 (i)
of arXiv:2611.24852, for all diagonal gates without a zero entry). -/
theorem W_mulVec_resource {g : κ → F2 → ℂ} (hg : ∀ j b, g j b ≠ 0) (q : Symp κ F2) :
    ∃ c : Finset κ → ℂ, W q *ᵥ resource g =
      ∑ t ∈ (Finset.univ.filter fun j => Symp.x q j = 1).powerset,
        c t • (W (Symp.mk 0 (Symp.z q + fun j => if j ∈ t then 1 else 0)) *ᵥ resource g) := by
  obtain ⟨e, he⟩ := exists_W_mulVec q (resource g)
  set A := Finset.univ.filter fun j => Symp.x q j = 1 with hA
  let r : κ → ℂ := fun j => g j 1 * (g j 0)⁻¹
  let α : κ → ℂ := fun j => (r j + (r j)⁻¹) / 2
  let γ : κ → ℂ := fun j => (r j - (r j)⁻¹) / 2
  have hr : ∀ j, r j ≠ 0 := fun j => mul_ne_zero (hg j 1) (inv_ne_zero (hg j 0))
  have h1 : ∀ y : κ → F2, resource g (y + Symp.x q) =
      resource g y * ∏ j ∈ A, (γ j * F2.sign ℂ (y j) + α j) := by
    intro y
    rw [resource, resource, hA, Finset.prod_filter, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h0 := hg j 0
    have h0' := hg j 1
    rcases F2.eq_zero_or_eq_one (Symp.x q j) with hx | hx
    · simp [hx]
    · rcases F2.eq_zero_or_eq_one (y j) with hy | hy
      · simp only [Pi.add_apply, hx, hy, zero_add, ite_true, F2.sign_zero, α, γ, r]
        field_simp
        ring
      · simp only [Pi.add_apply, hx, hy, show (1 : F2) + 1 = 0 from rfl, ite_true, F2.sign_one, α,
          γ, r]
        field_simp
        ring
  have h2 : ∀ (t : Finset κ) (y : κ → F2), ∏ j ∈ t, F2.sign ℂ (y j) =
      F2.sign ℂ ((fun j => if j ∈ t then 1 else 0 : κ → F2) ⬝ᵥ y) := by
    intro t y
    have : (fun j => if j ∈ t then 1 else 0 : κ → F2) ⬝ᵥ y = ∑ j ∈ t, y j := by
      simp [dotProduct, Finset.sum_ite_mem]
    rw [this]
    induction t using Finset.induction_on with
    | empty => simp
    | insert j t hj ih =>
      rw [Finset.prod_insert hj, Finset.sum_insert hj, F2.sign_add, ih]
      simp [dotProduct, Finset.sum_ite_mem]
  refine ⟨fun t => e * ((∏ j ∈ t, γ j) * ∏ j ∈ A \ t, α j), funext fun y => ?_⟩
  rw [he, h1, Finset.prod_add, Finset.mul_sum, Finset.mul_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, W_mk_zero_mulVec, add_dotProduct, F2.sign_add, ← h2,
    Finset.prod_mul_distrib]
  ring

/-- If the code collapses all `Z` errors on fewer than `d` gates, it collapses all Pauli errors on
fewer than `d` gates (Lemma 15 (ii) of arXiv:2611.24852, first part). -/
theorem collapse_of_z {g : κ → F2 → ℂ} (hg : ∀ j b, g j b ≠ 0) (C : StabCode κ) {d : ℕ}
    (hz : ∀ a : κ → F2, hammingNorm a < d → ∃ c : ℂ,
      C.projector *ᵥ (W (Symp.mk 0 a) *ᵥ resource g) = c • (C.projector *ᵥ resource g))
    {q : Symp κ F2} (hq : Symp.weight q < d) : ∃ c : ℂ,
      C.projector *ᵥ (W q *ᵥ resource g) = c • (C.projector *ᵥ resource g) := by
  obtain ⟨c, hc⟩ := W_mulVec_resource hg q
  have h : ∀ t ∈ (Finset.univ.filter fun j => Symp.x q j = 1).powerset, ∃ e : ℂ,
      C.projector *ᵥ (W (Symp.mk 0 (Symp.z q + fun j => if j ∈ t then 1 else 0)) *ᵥ resource g) =
        e • (C.projector *ᵥ resource g) := by
    intro t ht
    refine hz _ (lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) hq)
    rw [Symp.mem_support]
    by_contra hno
    push Not at hno
    have hjt : j ∉ t := fun hjt => by
      have := (Finset.mem_filter.1 (Finset.mem_powerset.1 ht hjt)).2
      exact one_ne_zero (this.symm.trans hno.1)
    apply (Finset.mem_filter.1 hj).2
    simp only [Pi.add_apply, hjt, ite_false, add_zero]
    exact hno.2
  choose! e he using h
  refine ⟨∑ t ∈ (Finset.univ.filter fun j => Symp.x q j = 1).powerset, c t * e t, ?_⟩
  rw [hc, Matrix.mulVec_sum, Finset.sum_smul]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [Matrix.mulVec_smul, he t ht, smul_smul]

/-- Errors that differ by a stabilizer act on the code in the same way, up to a scalar. -/
theorem projector_mul_W_of_add_mem (C : StabCode κ) {q q' : Symp κ F2} (h : q + q' ∈ C.hat) :
    ∃ c : ℂ, C.projector * W q' = c • (C.projector * W q) := by
  obtain ⟨P, hP, hPq⟩ := StabCode.mem_hat.1 h
  obtain ⟨a, ha, e⟩ := exists_smul_W P
  obtain ⟨b, hb, e'⟩ := W_mul P.toSymp q
  have h1 : C.projector * toMatrix P = C.projector := by
    have h2 := congrArg Matrix.conjTranspose (toMatrix_mul_projector C (inv_mem hP))
    rwa [Matrix.conjTranspose_mul, C.projector_eq_projMatrix, Submodule.conjTranspose_projMatrix,
      conjTranspose_toMatrix, inv_inv, ← C.projector_eq_projMatrix] at h2
  have h3 : P.toSymp + q = q' := by
    rw [hPq]
    exact Symp.ext_xz (funext fun j => by simp [add_right_comm, F2.add_self])
      (funext fun j => by simp [add_right_comm, F2.add_self])
  rw [h3] at e'
  refine ⟨b⁻¹ * a⁻¹, ?_⟩
  have h4 : C.projector * W P.toSymp = a⁻¹ • C.projector := by
    conv_rhs => rw [← h1, e, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ ha, one_smul]
  have h5 : W q' = b⁻¹ • (W P.toSymp * W q) := by
    rw [e', smul_smul, inv_mul_cancel₀ hb, one_smul]
  rw [h5, Matrix.mul_smul, ← Matrix.mul_assoc, h4, Matrix.smul_mul, smul_smul]

omit [DecidableEq κ] in
/-- **A fault distance gives a code on the gates.** If `Z` faults right after fewer than `d` gates
are harmless, there is a stabilizer code with one qubit for each gate, with as many encoded qubits
as the output code and distance at least `d` (Theorem 1, Lemma 15 (ii) and Corollary 21 of
arXiv:2611.24852). -/
theorem exists_code_of_harmless (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (τ : (β → F2) → ℂ)
    (hkept : output g cs Q 0 ≠ 0) (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) {d : ℕ}
    (hd : ∀ a : κ → F2, hammingNorm a < d → Harmless g cs Q τ (zFaults cs a)) (h0 : 0 < d) :
    ∃ C : StabCode κ, C.numLogical = Q.numLogical ∧ C.DistGE d := by
  classical
  have hz0 : zFaults cs (0 : κ → F2) = 0 := by
    funext i
    simp only [zFaults]
    split <;> simp
  have hgood : Harmless g cs Q τ 0 := by
    rw [← hz0]
    exact hd 0 (by simpa using h0)
  obtain ⟨C, m, D, E, -, -, hZ, hk, hfix, hF⟩ := one_code_decides g cs hnd hall Q τ hgood hkept hτ
  refine ⟨C, hk, StabCode.distGE_iff_symp.2 fun q hq hw => hfix q hq ?_⟩
  refine collapse_of_z hg C (fun a ha => ?_) hw
  obtain ⟨hD, hE⟩ := hZ a
  obtain ⟨c, hc⟩ := ((hF _).1 (hd a ha)).resolve_left (not_not.2 hD)
  obtain ⟨b, hb⟩ := projector_mul_W_of_add_mem C hE
  exact ⟨b * c, by
    rw [Matrix.mulVec_mulVec, hb, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc, smul_smul]⟩

/-- **Faults that do not spread are harmless** (the lower bound of Theorem 22 of arXiv:2611.24852).
Let `Z` faults right after fewer than `d` gates be harmless. Then a configuration is harmless if it
is detected or if its error on the gates is, up to a stabilizer, an error on fewer than `d` gates.
So a harmful configuration of fewer than `d` faults has an error on more gates than it has
faults. -/
theorem harmless_of_weight_lt (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (τ : (β → F2) → ℂ)
    (hgood : Harmless g cs Q τ 0) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) :
    ∃ (C : StabCode κ) (m : ℕ) (D : (Fin cs.length → Fault β) →ₗ[F2] (Fin m → F2))
      (E : (Fin cs.length → Fault β) →ₗ[F2] Symp κ F2),
      (∀ F, Harmless g cs Q τ F ↔ D F ≠ 0 ∨
        ∃ c : ℂ, C.projector *ᵥ (Pauli.toMatrix (herm (E F)) *ᵥ resource g) =
          c • (C.projector *ᵥ resource g)) ∧
      ∀ d : ℕ, (∀ a : κ → F2, hammingNorm a < d → Harmless g cs Q τ (zFaults cs a)) →
        ∀ F, (D F ≠ 0 ∨ ∃ q, E F + q ∈ C.hat ∧ Symp.weight q < d) → Harmless g cs Q τ F := by
  obtain ⟨C, m, D, E, -, -, hZ, -, -, hF⟩ := one_code_decides g cs hnd hall Q τ hgood hkept hτ
  refine ⟨C, m, D, E, hF, fun d hd F h => (hF F).2 ?_⟩
  rcases h with h | ⟨q, hq, hw⟩
  · exact Or.inl h
  refine Or.inr ?_
  obtain ⟨c, hc⟩ := collapse_of_z hg C (fun a ha => by
    obtain ⟨hD, hE⟩ := hZ a
    obtain ⟨c, hc⟩ := ((hF _).1 (hd a ha)).resolve_left (not_not.2 hD)
    obtain ⟨b, hb⟩ := projector_mul_W_of_add_mem C hE
    exact ⟨b * c, by
      rw [Matrix.mulVec_mulVec, hb, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc,
        smul_smul]⟩) hw
  obtain ⟨b, hb⟩ := projector_mul_W_of_add_mem C (q := q) (q' := E F) (by rwa [add_comm])
  exact ⟨b * c, by
    rw [Matrix.mulVec_mulVec, hb, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, hc, smul_smul]⟩

omit [DecidableEq κ] in
/-- **A bound on the number of gates.** A circuit for a state of `k ≥ 1` encoded qubits that
tolerates `Z` faults right after any `δ` gates has at least `k + 2 δ` gates, by the quantum
Singleton bound. With fault distance `d = δ + 1` this is `k + 2 (d - 1)`. -/
theorem card_gates_ge (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical)
    (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q) {δ : ℕ}
    (hd : ∀ a : κ → F2, hammingNorm a ≤ δ → Harmless g cs Q τ (zFaults cs a)) :
    Q.numLogical + 2 * δ ≤ Fintype.card κ := by
  classical
  obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ (d := δ + 1)
    (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) δ.succ_pos
  rw [← hk] at hQ ⊢
  exact QCode.singleton_bound_pow (α := F2) (by simp) hQ (by simp [C.finrank_codeSpace])
    (StabCode.distGE_codeSpace_iff.2 hC)

omit [DecidableEq κ] in
/-- A circuit for a state of at least one encoded qubit that tolerates `Z` faults right after any
four gates has at least `11` gates. This is `3 d - 4` for `d = 5`; for `T` gates Theorem 3 of
arXiv:2611.24852 gives `12`. -/
theorem card_gates_ge_five (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ))
    (hnd : (labels cs).Nodup) (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical)
    (τ : (β → F2) → ℂ) (hkept : output g cs Q 0 ≠ 0)
    (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q)
    (hd : ∀ a : κ → F2, hammingNorm a ≤ 4 → Harmless g cs Q τ (zFaults cs a)) :
    11 ≤ Fintype.card κ := by
  classical
  have h1 := card_gates_ge g hg cs hnd hall Q hQ τ hkept hτ hd
  obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ (d := 5)
    (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by norm_num)
  have hK : 2 ≤ Module.finrank ℂ C.codeSpace := by
    rw [C.finrank_codeSpace, hk]
    exact Nat.pow_le_pow_right two_pos hQ
  have h9 : Fintype.card κ ≠ 9 := fun h =>
    C.codeSpace.not_distGE_four_of_card_nine h hK (StabCode.distGE_codeSpace_iff.2
      fun P hP hw => hC P hP (hw.trans (by norm_num)))
  have h10 : Fintype.card κ ≠ 10 := fun h =>
    C.codeSpace.not_distGE_five_of_card_ten h hK (StabCode.distGE_codeSpace_iff.2 hC)
  omega

/-- **The bound `3 d - 4` of Theorem 3 of arXiv:2611.24852, for `d ≤ 16`.** A circuit for a state
of at least one encoded qubit that tolerates `Z` faults right after any `2 t` gates, `1 ≤ t ≤ 7`,
has at least `6 t - 1` gates; if it tolerates them after any `2 t + 1` gates, it has at least `6 t`.
With fault distance `d` these are `3 d - 4` for odd `d` and `3 d - 6` for even `d`. -/
theorem card_gates_ge_rains {β κ : Type} [Fintype β] [DecidableEq β] [Fintype κ]
    (g : κ → F2 → ℂ) (hg : ∀ j b, g j b ≠ 0) (cs : List (Op β κ)) (hnd : (labels cs).Nodup)
    (hall : ∀ j, j ∈ labels cs) (Q : StabCode β) (hQ : 1 ≤ Q.numLogical) (τ : (β → F2) → ℂ)
    (hkept : output g cs Q 0 ≠ 0) (hτ : ∀ P : Pauli β, Pauli.toMatrix P *ᵥ τ = τ → P ∈ Q)
    (t : ℕ) (ht : 1 ≤ t) (ht' : t ≤ 7) :
    ((∀ a : κ → F2, hammingNorm a ≤ 2 * t → Harmless g cs Q τ (zFaults cs a)) →
      6 * t - 1 ≤ Fintype.card κ) ∧
    ((∀ a : κ → F2, hammingNorm a ≤ 2 * t + 1 → Harmless g cs Q τ (zFaults cs a)) →
      6 * t ≤ Fintype.card κ) := by
  classical
  constructor
  · intro hd
    obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ
      (d := 2 * t + 1) (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by omega)
    exact StabCode.rains_odd t ht ht' C (hk ▸ hQ) hC
  · intro hd
    obtain ⟨C, hk, hC⟩ := exists_code_of_harmless g hg cs hnd hall Q τ hkept hτ
      (d := 2 * t + 2) (fun a ha => hd a (Nat.lt_succ_iff.1 ha)) (by omega)
    exact StabCode.rains_even t ht ht' C (hk ▸ hQ) hC

end FaultCriterion
