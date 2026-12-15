/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.HierarchyLevels
import FTQCLean.Clifford.Counting

/-!
# The number of gates in a level of the Clifford hierarchy, modulo phases

Bravyi–König, *Classification of topologically protected gates for local stabilizer codes*
(arXiv:1206.1609v1), footnote to "Ignoring overall phase factors, `P_j` is a finite set": an
operator `U ∈ P_D` is specified up to phase by the `2k` operators `U X_j U†`, `U Z_j U†` of
`P_{D−1}`, and the footnote concludes `|P_D| ≤ |P_{D−1}|^{2k} ≤ 2^{(2k)^D}`.

**Corrected (false-source, hierarchy count):** the printed bound `|P_D| ≤ |P_{D−1}|^{2k}` is
false: for `k = 1`, `D = 2` it gives `|P_1|^2 = 16`, but the one-qubit Clifford group has `24`
elements modulo phases (`Clifford.ncard_phaseClasses_hierarchy_two_fin_one`,
`Clifford.not_ncard_le_printed_bound`). The footnote's argument determines `U X_j U†` only up
to its phase class *and* a sign, the phase being fixed up to sign because `(U X_j U†)² = 1`.
The corrected bound is `|P_D / U(1)| ≤ (2 |P_{D−1} / U(1)|)^{2k}`
(`Clifford.ncard_phaseClasses_hierarchy_add_two_le`). Documented in
`docs/paper-gaps/bravyi_koenig_hierarchy_count.tex`.

## Main definitions

* `Clifford.phaseClass U`: the unitaries `c U`, `c ∈ ℂ`.
* `Clifford.phaseClasses S`: the set `S / U(1)` of phase classes of a set of unitaries.

## Main statements

* `Clifford.phaseClasses_hierarchy_finite`: `C_D / U(1)` is finite.
* `Clifford.ncard_phaseClasses_hierarchy_add_two_le`:
  `|C_{D} / U(1)| ≤ (2 |C_{D−1} / U(1)|)^{2k}` for `D ≥ 2`.
* `Clifford.ncard_phaseClasses_hierarchy_one_le`: `|C_1 / U(1)| ≤ 4^k`.
* `Clifford.ncard_phaseClasses_hierarchy_two_le`: `|C_2 / U(1)| ≤ (2 · 4^k)^{2k}`.
* `Clifford.ncard_phaseClasses_hierarchy_two_fin_one`: `|C_2 / U(1)| = 24` on one qubit.
* `Clifford.not_ncard_le_printed_bound`: the printed bound fails at `k = 1`, `D = 2`.
-/

open Matrix Pauli

namespace Clifford

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The phase class `{c U : c ∈ ℂ}` of a unitary, as a set of unitaries. -/
def phaseClass (U : Matrix.unitaryGroup (ι → F2) ℂ) : Set (Matrix.unitaryGroup (ι → F2) ℂ) :=
  {V | ∃ c : ℂ, (V : Matrix (ι → F2) (ι → F2) ℂ) = c • (U : Matrix (ι → F2) (ι → F2) ℂ)}

/-- The set `S / U(1)` of phase classes of a set `S` of unitaries. -/
abbrev phaseClasses (S : Set (Matrix.unitaryGroup (ι → F2) ℂ)) :
    Set (Set (Matrix.unitaryGroup (ι → F2) ℂ)) :=
  phaseClass '' S

private theorem coe_ne_zero (U : Matrix.unitaryGroup (ι → F2) ℂ) :
    (U : Matrix (ι → F2) (ι → F2) ℂ) ≠ 0 := by
  intro h
  have h1 : (U : Matrix (ι → F2) (ι → F2) ℂ) * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ = 1 :=
    Unitary.mul_star_self_of_mem U.property
  rw [h, Matrix.zero_mul] at h1
  simpa using congrFun (congrFun h1 0) 0

theorem mem_phaseClass_self (U : Matrix.unitaryGroup (ι → F2) ℂ) : U ∈ phaseClass U :=
  ⟨1, by rw [one_smul]⟩

/-- Two phase classes agree iff the unitaries differ by a scalar. -/
theorem phaseClass_eq_iff {U V : Matrix.unitaryGroup (ι → F2) ℂ} :
    phaseClass U = phaseClass V ↔
      ∃ c : ℂ, (V : Matrix (ι → F2) (ι → F2) ℂ) = c • (U : Matrix (ι → F2) (ι → F2) ℂ) := by
  constructor
  · intro h
    have : V ∈ phaseClass U := h ▸ mem_phaseClass_self V
    exact this
  · rintro ⟨c, hc⟩
    have hc0 : c ≠ 0 := by
      rintro rfl
      exact coe_ne_zero V (by rw [hc, zero_smul])
    ext W
    constructor
    · rintro ⟨d, hd⟩
      refine ⟨d * c⁻¹, ?_⟩
      rw [hd, hc, smul_smul, mul_assoc, inv_mul_cancel₀ hc0, mul_one]
    · rintro ⟨d, hd⟩
      exact ⟨d * c, by rw [hd, hc, smul_smul]⟩

/-- Every level of the Clifford hierarchy is finite modulo phases. -/
theorem phaseClasses_hierarchy_finite (k : ℕ) : (phaseClasses (hierarchy ι k)).Finite := by
  obtain ⟨F, hF, hrep⟩ := hierarchy_finite_mod_phase (ι := ι) k
  refine (hF.image phaseClass).subset ?_
  change phaseClass '' hierarchy ι k ⊆ _
  rintro _ ⟨U, hU, rfl⟩
  obtain ⟨V, hV, c, hc⟩ := hrep U hU
  exact ⟨V, hV, phaseClass_eq_iff.mpr ⟨c, hc⟩⟩

private theorem coe_conj (U : Matrix.unitaryGroup (ι → F2) ℂ) (P : Pauli ι) :
    ((U * Pauli.toUnitary P * U⁻¹ : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) =
      (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P * (U : Matrix (ι → F2) (ι → F2) ℂ)ᴴ := by
  change (U : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P * star (U : Matrix _ _ ℂ) = _
  rw [Matrix.star_eq_conjTranspose]

/-- The generators `X_j` (left copy) and `Z_j` (right copy). -/
private def gens : ι ⊕ ι → Pauli ι := Sum.elim X Z

private theorem toUnitary_gens_mul_self (j : ι ⊕ ι) :
    Pauli.toUnitary (gens j) * Pauli.toUnitary (gens j) = 1 := by
  rw [← map_mul]
  cases j <;> simp [gens]

/-- Two involutive unitaries in one phase class are equal or opposite. -/
private theorem eq_or_eq_neg_of_phaseClass_eq {w w' : Matrix.unitaryGroup (ι → F2) ℂ}
    (hw : w * w = 1) (hw' : w' * w' = 1) (h : phaseClass w = phaseClass w') :
    w' = w ∨ (w' : Matrix (ι → F2) (ι → F2) ℂ) = -(w : Matrix (ι → F2) (ι → F2) ℂ) := by
  obtain ⟨c, hc⟩ := phaseClass_eq_iff.mp h
  have hw1 : (w : Matrix (ι → F2) (ι → F2) ℂ) * w = 1 := congrArg Subtype.val hw
  have hw1' : (w' : Matrix (ι → F2) (ι → F2) ℂ) * w' = 1 := congrArg Subtype.val hw'
  rw [hc, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hw1] at hw1'
  have hc2 : c * c = 1 := by simpa using congrFun (congrFun hw1' 0) 0
  have : (c - 1) * (c + 1) = 0 := by linear_combination hc2
  rcases mul_eq_zero.mp this with h1 | h1
  · left
    apply Subtype.ext
    rw [hc, sub_eq_zero.mp h1, one_smul]
  · right
    rw [hc, eq_neg_of_add_eq_zero_left h1, neg_one_smul]

/-- **Bravyi–König, footnote on the finiteness of `P_j` (corrected).** For `D ≥ 2`, the
number of phase classes in `C_D` is at most `(2 |C_{D−1} / U(1)|)^{2k}`: a gate is fixed up to
phase by the conjugates of the `2k` generators `X_j`, `Z_j`, and each conjugate is fixed by its
phase class in `C_{D−1}` together with a sign. -/
theorem ncard_phaseClasses_hierarchy_add_two_le (k : ℕ) :
    (phaseClasses (hierarchy ι (k + 2))).ncard ≤
      (2 * (phaseClasses (hierarchy ι (k + 1))).ncard) ^ (2 * Fintype.card ι) := by
  classical
  set A := phaseClasses (hierarchy ι (k + 1))
  have hA : A.Finite := phaseClasses_hierarchy_finite (k + 1)
  have : Finite A := hA.to_subtype
  -- the conjugates of the generators
  let W : Set (Matrix.unitaryGroup (ι → F2) ℂ) :=
    {w | ∃ U ∈ hierarchy ι (k + 2), ∃ j, w = U * Pauli.toUnitary (gens j) * U⁻¹}
  have hWA : ∀ w ∈ W, phaseClass w ∈ A := by
    rintro _ ⟨U, hU, j, rfl⟩
    exact ⟨_, hU (gens j), rfl⟩
  have hWsq : ∀ w ∈ W, w * w = 1 := by
    rintro _ ⟨U, -, j, rfl⟩
    calc U * Pauli.toUnitary (gens j) * U⁻¹ * (U * Pauli.toUnitary (gens j) * U⁻¹)
        = U * (Pauli.toUnitary (gens j) * Pauli.toUnitary (gens j)) * U⁻¹ := by group
      _ = 1 := by rw [toUnitary_gens_mul_self, mul_one, mul_inv_cancel]
  -- a chosen element of `W` in each phase class
  let rep : Set (Matrix.unitaryGroup (ι → F2) ℂ) → Matrix.unitaryGroup (ι → F2) ℂ := fun C ↦
    if h : ∃ v ∈ W, phaseClass v = C then h.choose else 1
  have hrep : ∀ w ∈ W, rep (phaseClass w) ∈ W ∧ phaseClass (rep (phaseClass w)) = phaseClass w :=
    by
    intro w hw
    have h : ∃ v ∈ W, phaseClass v = phaseClass w := ⟨w, hw, rfl⟩
    have e : rep (phaseClass w) = h.choose := dite_eq_left h
    rw [e]
    exact h.choose_spec
  -- `|W| ≤ 2 |A|`
  let f : W → A × Bool := fun w ↦
    (⟨phaseClass w, hWA w w.property⟩, decide (w.val = rep (phaseClass w)))
  have hf : Function.Injective f := by
    rintro ⟨w, hw⟩ ⟨w', hw'⟩ h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    obtain ⟨hC, hb⟩ := h
    apply Subtype.ext
    simp only
    rw [hC] at hb
    obtain ⟨hu, huC⟩ := hrep w' hw'
    set u := rep (phaseClass w')
    by_cases hwu : w' = u
    · have : w = u := by simpa [hwu] using hb
      rw [this, hwu]
    · have hwu' : w ≠ u := by simpa [hwu] using hb
      have e1 := eq_or_eq_neg_of_phaseClass_eq (hWsq u hu) (hWsq w hw) (huC.trans hC.symm)
      have e2 := eq_or_eq_neg_of_phaseClass_eq (hWsq u hu) (hWsq w' hw') huC
      rcases e1 with e1 | e1
      · exact absurd e1 hwu'
      rcases e2 with e2 | e2
      · exact absurd e2 hwu
      exact Subtype.ext (e1.trans e2.symm)
  have hWfin : Finite W := Finite.of_injective f hf
  have hWcard : Nat.card W ≤ 2 * A.ncard := by
    have := Nat.card_le_card_of_injective f hf
    rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      Nat.card_coe_set_eq A] at this
    omega
  -- a gate is determined modulo phase by the conjugates of the generators
  set B := phaseClasses (hierarchy ι (k + 2))
  have hR : ∀ C : B, ∃ U ∈ hierarchy ι (k + 2), phaseClass U = C := fun C ↦ C.property
  choose R hRmem hRC using hR
  let g : B → (ι ⊕ ι → W) := fun C j ↦
    ⟨R C * Pauli.toUnitary (gens j) * (R C)⁻¹, R C, hRmem C, j, rfl⟩
  have hg : Function.Injective g := by
    intro C C' h
    have hj : ∀ j, R C * Pauli.toUnitary (gens j) * (R C)⁻¹ =
        R C' * Pauli.toUnitary (gens j) * (R C')⁻¹ := fun j ↦ congrArg Subtype.val (congrFun h j)
    have hhom : (MulAut.conj (R C)).toMonoidHom.comp Pauli.toUnitary =
        (MulAut.conj (R C')).toMonoidHom.comp Pauli.toUnitary := by
      refine Pauli.hom_ext ?_ (fun j ↦ hj (Sum.inl j)) (fun j ↦ hj (Sum.inr j))
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
      apply Subtype.ext
      rw [coe_conj, coe_conj, toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, mul_conjTranspose_self, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul, mul_conjTranspose_self]
    have hP : ∀ P : Pauli ι,
        (R C : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P * (R C : Matrix _ _ ℂ)ᴴ =
        (R C' : Matrix (ι → F2) (ι → F2) ℂ) * toMatrix P * (R C' : Matrix _ _ ℂ)ᴴ := by
      intro P
      have := congrArg Subtype.val (DFunLike.congr_fun hhom P)
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply] at this
      rwa [coe_conj, coe_conj] at this
    obtain ⟨c, -, hc⟩ :=
      exists_smul_eq_of_forall_conj_eq (R C').property (R C).property (fun P ↦ (hP P).symm)
    apply Subtype.ext
    rw [← hRC C, ← hRC C']
    exact phaseClass_eq_iff.mpr ⟨c, hc⟩
  have hBcard := Nat.card_le_card_of_injective g hg
  rw [Nat.card_fun, Nat.card_sum, Nat.card_eq_fintype_card (α := ι), Nat.card_coe_set_eq]
    at hBcard
  calc B.ncard ≤ Nat.card W ^ (Fintype.card ι + Fintype.card ι) := hBcard
    _ ≤ (2 * A.ncard) ^ (Fintype.card ι + Fintype.card ι) := Nat.pow_le_pow_left hWcard _
    _ = (2 * A.ncard) ^ (2 * Fintype.card ι) := by ring

/-- Level one has at most `4^k` phase classes: a Pauli matrix is fixed up to phase by its
`X`- and `Z`-parts. -/
theorem ncard_phaseClasses_hierarchy_one_le :
    (phaseClasses (hierarchy ι 1)).ncard ≤ 4 ^ Fintype.card ι := by
  classical
  let f : (ι → F2) × (ι → F2) → Set (Matrix.unitaryGroup (ι → F2) ℂ) := fun p ↦
    phaseClass (Pauli.toUnitary (GenPauli.ofX p.1 * GenPauli.ofZ p.2))
  have hsub : phaseClasses (hierarchy ι 1) ⊆ f '' Set.univ := by
    change phaseClass '' hierarchy ι 1 ⊆ _
    rintro _ ⟨U, ⟨c, Q, hQ⟩, rfl⟩
    refine ⟨(Q.x, Q.z), Set.mem_univ _, (phaseClass_eq_iff.mpr ⟨c * Complex.I ^ Q.phase.val, ?_⟩)⟩
    rw [hQ, coe_toUnitary]
    conv_lhs => rw [GenPauli.eq_scalar_mul_ofX_mul_ofZ Q, mul_assoc, map_mul, toMatrix_scalar,
      Matrix.smul_mul, Matrix.one_mul, smul_smul]
  calc (phaseClasses (hierarchy ι 1)).ncard ≤ (f '' Set.univ).ncard :=
        Set.ncard_le_ncard hsub (Set.toFinite _)
    _ ≤ (Set.univ : Set ((ι → F2) × (ι → F2))).ncard := Set.ncard_image_le (Set.toFinite _)
    _ = 4 ^ Fintype.card ι := by
        rw [Set.ncard_univ, Nat.card_prod, Nat.card_fun, Nat.card_eq_fintype_card (α := ι),
          Nat.card_zmod, ← mul_pow]
        norm_num

/-- **Bravyi–König, footnote (corrected), `D = 2`.** The Clifford group on `k` qubits has at
most `(2 · 4^k)^{2k}` elements modulo phases. -/
theorem ncard_phaseClasses_hierarchy_two_le :
    (phaseClasses (hierarchy ι 2)).ncard ≤ (2 * 4 ^ Fintype.card ι) ^ (2 * Fintype.card ι) :=
  (ncard_phaseClasses_hierarchy_add_two_le 0).trans
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 ncard_phaseClasses_hierarchy_one_le) _)

private theorem phaseClass_eq_iff_mem_ker {U V : Clifford ι} :
    phaseClass (U : Matrix.unitaryGroup (ι → F2) ℂ) = phaseClass V ↔
      U⁻¹ * V ∈ (conjAut (ι := ι)).ker := by
  rw [phaseClass_eq_iff, mem_ker_conjAut]
  have hUU := conjTranspose_mul_self (U : Matrix.unitaryGroup (ι → F2) ℂ)
  have hUU' := mul_conjTranspose_self (U : Matrix.unitaryGroup (ι → F2) ℂ)
  have hcoe : (((U⁻¹ * V : Clifford ι) : Matrix.unitaryGroup (ι → F2) ℂ) :
      Matrix (ι → F2) (ι → F2) ℂ) =
      ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ)ᴴ *
        ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) := by
    change star ((U : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ) * _ = _
    rw [Matrix.star_eq_conjTranspose]
  rw [hcoe]
  refine exists_congr fun c ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [h, Matrix.mul_smul, hUU]
  · rw [← Matrix.one_mul ((V : Matrix.unitaryGroup (ι → F2) ℂ) : Matrix (ι → F2) (ι → F2) ℂ),
      ← hUU', Matrix.mul_assoc, h, Matrix.mul_smul, Matrix.mul_one]

/-- The phase classes of the Clifford group are in bijection with the Clifford group modulo
phases, the group `Ĉ_k` of Gottesman, Definition 6.2. -/
theorem ncard_phaseClasses_hierarchy_two :
    (phaseClasses (hierarchy ι 2)).ncard = Nat.card (Clifford ι ⧸ (conjAut (ι := ι)).ker) := by
  let ψ : Clifford ι ⧸ (conjAut (ι := ι)).ker → Set (Matrix.unitaryGroup (ι → F2) ℂ) :=
    Quotient.lift (fun U : Clifford ι ↦ phaseClass (U : Matrix.unitaryGroup (ι → F2) ℂ))
      (fun U V h ↦ phaseClass_eq_iff_mem_ker.mpr (QuotientGroup.leftRel_apply.mp h))
  have hψ : Function.Injective ψ := by
    rintro ⟨U⟩ ⟨V⟩ h
    exact Quotient.sound (QuotientGroup.leftRel_apply.mpr (phaseClass_eq_iff_mem_ker.mp h))
  have hrange : Set.range ψ = phaseClasses (hierarchy ι 2) := by
    ext C
    constructor
    · rintro ⟨⟨U⟩, rfl⟩
      exact ⟨U, mem_hierarchy_two_iff.mpr U.property, rfl⟩
    · rintro ⟨U, hU, rfl⟩
      exact ⟨QuotientGroup.mk ⟨U, mem_hierarchy_two_iff.mp hU⟩, rfl⟩
  rw [← hrange, Set.ncard_range_of_injective hψ]

/-- The one-qubit Clifford group has `24` elements modulo phases. -/
theorem ncard_phaseClasses_hierarchy_two_fin_one :
    (phaseClasses (hierarchy (Fin 1) 2)).ncard = 24 := by
  rw [ncard_phaseClasses_hierarchy_two, card_quotient_ker_conjAut,
    Matrix.card_symplecticGroup_fin_one]
  rfl

/-- **Bravyi–König, footnote: the printed bound is false.** For `k = 1` and `D = 2` the
printed bound `|P_D| ≤ |P_{D−1}|^{2k}` would give at most `16` Clifford gates modulo phases,
but there are `24`. -/
theorem not_ncard_le_printed_bound :
    ¬ (phaseClasses (hierarchy (Fin 1) 2)).ncard ≤
      (phaseClasses (hierarchy (Fin 1) 1)).ncard ^ (2 * Fintype.card (Fin 1)) := by
  rw [ncard_phaseClasses_hierarchy_two_fin_one]
  have h := ncard_phaseClasses_hierarchy_one_le (ι := Fin 1)
  simp only [Fintype.card_fin, pow_one, mul_one] at h ⊢
  intro h'
  have : (phaseClasses (hierarchy (Fin 1) 1)).ncard ^ 2 ≤ 4 ^ 2 := Nat.pow_le_pow_left h 2
  omega

end Clifford
