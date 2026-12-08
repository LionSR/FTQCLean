/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.FactoryFourthFault

/-!
# Coherent local replacement in fourth-block preparation

A located operator is supplied on just the addressed ports. The
preparation prefix and suffix and every factory gate and record remain
literal. The two-sided expansion is for a single operator, so different
matrix units contribute off-diagonal terms to the same fixed record.
-/

open Matrix FTQCLean.AddressedFaultSupport

namespace FTQCLean.AharonovBenOr.PreparedFactory

open FactoryProbes

variable {I R : Type} [Fintype I] [DecidableEq I] [Fintype R] [DecidableEq R]
variable (p : ℕ) [Fact p.Prime] {d : ℕ}

abbrev Ports (p : ℕ) {I : Type} (S : Finset I) := {i // i ∈ S} → ZMod p

/-- Replace a single preparation gate by one Kraus operator on its
ports. The native seed Fourier and the other SUMs run ideally. -/
noncomputable def fourthReplacement (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    Word I p → ℂ :=
  eval (after.map FeedbackGate.addressed) *ᵥ
    (ManyBody.place g.ports K *ᵥ (eval (before.map FeedbackGate.addressed) *ᵥ
      (fun y => (FifthPreparation.seedFourier p e).op y 0)))

theorem fourthReplacement_supported (g : FeedbackGate I p)
    (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    ManyBody.place g.ports K ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) g.ports :=
  ManyBody.place_mem_supportedOperators _

/-- A supported after-location phase, Weyl, or general operator is a
special case of replacing the addressed gate by a local Kraus matrix. -/
theorem afterLocation_as_replacement (g : FeedbackGate I p) (E : Matrix (Word I p) (Word I p) ℂ)
    (hE : E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p) g.ports) :
    ∃ K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ,
      E * g.addressed.op = ManyBody.place g.ports K := by
  exact (ManyBody.mem_supportedOperators_iff_exists_eq_place (X := fun _ : I => ZMod p)
    (A := E * g.addressed.op) (D := g.ports)).mp (mul_mem hE g.addressed.supported)

/-- For a cut in the actual native schedule, the replacement is
equivalently an operator at the resource boundary. Its support is
bounded by the existing addressed suffix light cone. -/
theorem fourthReplacement_boundary (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p)
    (hcut : ZeroLabelEncoder.schedule e (ZeroLabelEncoder.encode α ha h₀ e) =
      before ++ g :: after)
    (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    ∃ E ∈ ManyBody.supportedOperators (fun _ : I => ZMod p)
        (forward (after.map FeedbackGate.addressed) g.ports),
      fourthReplacement p e before after g K =
        E *ᵥ (fun x => FifthPreparation.preparationOp p α ha h₀ e x 0) := by
  obtain ⟨E, hE, he⟩ := replace_one (before.map FeedbackGate.addressed)
    (after.map FeedbackGate.addressed) g.addressed (ManyBody.place g.ports K)
    (fourthReplacement_supported p g K)
  refine ⟨E, hE, ?_⟩
  rw [fourthReplacement, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, he]
  have hlist : List.map FeedbackGate.addressed (before ++ g :: after) =
      before.map FeedbackGate.addressed ++ g.addressed :: after.map FeedbackGate.addressed := by
    simp
  rw [← hlist, ← hcut, ← Matrix.mulVec_mulVec]
  rfl

omit [Fintype R] in
private theorem attach_add (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (u v : Word I p → ℂ) :
    attachHeadWithFourth p R α ha h₀ e (u + v) =
      attachHeadWithFourth p R α ha h₀ e u + attachHeadWithFourth p R α ha h₀ e v := by
  ext t r
  change attachHeadWithFourth p R α ha h₀ e (u + v) t r =
    attachHeadWithFourth p R α ha h₀ e u t r + attachHeadWithFourth p R α ha h₀ e v t r
  simp only [attachHeadWithFourth, headTensor, Pi.add_apply]
  ring

omit [Fintype R] in
private theorem attach_smul (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (c : ℂ) (u : Word I p → ℂ) :
    attachHeadWithFourth p R α ha h₀ e (c • u) =
      c • attachHeadWithFourth p R α ha h₀ e u := by
  ext t r
  change attachHeadWithFourth p R α ha h₀ e (c • u) t r =
    c * attachHeadWithFourth p R α ha h₀ e u t r
  simp only [attachHeadWithFourth, headTensor, Pi.smul_apply, smul_eq_mul]
  ring

/-- The complete fixed-record amplitude is linear in the fourth
resource ket, with the reference still in the domain and range. -/
noncomputable def fourthBranchLinear (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (f : Word I p) : (Word I p → ℂ) →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ where
  toFun β := factoryWithFourth p R α ha h₀ e β f
  map_add' u v := by
    simp only [factoryWithFourth, beforeTail, afterTail, attach_add, Matrix.mul_add,
      Matrix.submatrix_add, Pi.add_apply]
  map_smul' c u := by
    simp only [factoryWithFourth, beforeTail, afterTail, attach_smul, Matrix.mul_smul,
      Matrix.submatrix_smul, Pi.smul_apply, RingHom.id_apply]

/-- Linear resource preparation through an actual SUM cut. -/
noncomputable def fillReplacementLinear (e : Fin d ↪ I)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p) :
    Matrix (Ports p g.ports) (Ports p g.ports) ℂ →ₗ[ℂ] (Word I p → ℂ) where
  toFun := fourthReplacement p e before after g
  map_add' K L := by
    rw [fourthReplacement, ManyBody.place_add, Matrix.add_mulVec, Matrix.mulVec_add]
    rfl
  map_smul' c K := by
    rw [RingHom.id_apply, fourthReplacement, ManyBody.place_smul, Matrix.smul_mulVec,
      Matrix.mulVec_smul]
    rfl

/-- The linear map from a physical replacement on the declared ports
to the complete fixed-record factory amplitude. -/
noncomputable def replacementBranchLinear (R : Type) [Fintype R] [DecidableEq R]
    (α : Word I p) (ha : Function.Injective α) (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I)
    (before after : List (FeedbackGate I p)) (g : FeedbackGate I p) (f : Word I p) :
    Matrix (Ports p g.ports) (Ports p g.ports) ℂ →ₗ[ℂ] Matrix (TailOutput R I p) R ℂ :=
  (fourthBranchLinear p R α ha h₀ e f).comp (fillReplacementLinear p e before after g)

theorem replacementBranchLinear_apply (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (f : Word I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    replacementBranchLinear p R α ha h₀ e before after g f K =
      factoryWithFourth p R α ha h₀ e (fourthReplacement p e before after g K) f := rfl

omit [Fintype R] [DecidableEq R] in
/-- Matrix-unit expansion for a linear fixed-record operator. -/
theorem branch_matrixUnits {P O : Type} [Fintype P] [DecidableEq P]
    (B : Matrix P P ℂ →ₗ[ℂ] Matrix O R ℂ) (K : Matrix P P ℂ) :
    B K = ∑ z : P × P, K z.1 z.2 • B (Matrix.single z.1 z.2 1) := by
  classical
  have hK : K = ∑ z : P × P, K z.1 z.2 • Matrix.single z.1 z.2 1 := by
    conv_lhs => rw [Matrix.matrix_eq_sum_single K]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  conv_lhs => rw [hK]
  simp only [map_sum, map_smul]

omit [DecidableEq R] in
/-- Coherent matrix-unit expansion of an unnormalized record. -/
theorem branch_crossTerms {P O : Type} [Fintype P] [DecidableEq P]
    (B : Matrix P P ℂ →ₗ[ℂ] Matrix O R ℂ) (K : Matrix P P ℂ) (ρ : Matrix R R ℂ) :
    let A := fun z : P × P => K z.1 z.2 • B (Matrix.single z.1 z.2 1)
    (KrausFamily.single (B K)).map ρ = ∑ z, ∑ z', A z * ρ * (A z')ᴴ := by
  dsimp only
  rw [KrausFamily.map_single, branch_matrixUnits B K]
  simp only [Matrix.sum_mul, Matrix.conjTranspose_sum, Matrix.mul_sum]
  exact Finset.sum_comm

/-- Matrix-unit expansion on just the gate ports, before taking a
norm or applying the branch to a density matrix. -/
theorem replacementBranch_matrixUnits (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (f : Word I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ) :
    replacementBranchLinear p R α ha h₀ e before after g f K =
      ∑ z : Ports p g.ports × Ports p g.ports, K z.1 z.2 •
        replacementBranchLinear p R α ha h₀ e before after g f (Matrix.single z.1 z.2 1) := by
  exact branch_matrixUnits _ K

/-- For a fixed Kraus operator and record, every ordered pair of local
matrix units contributes. In particular the reference coherences and
cross terms between different matrix units remain in the branch. -/
theorem replacementBranch_crossTerms (α : Word I p) (ha : Function.Injective α)
    (h₀ : ∀ i, α i ≠ 0) (e : Fin d ↪ I) (before after : List (FeedbackGate I p))
    (g : FeedbackGate I p) (f : Word I p) (K : Matrix (Ports p g.ports) (Ports p g.ports) ℂ)
    (ρ : Matrix R R ℂ) :
    let B := replacementBranchLinear p R α ha h₀ e before after g f
    let A := fun z : Ports p g.ports × Ports p g.ports => K z.1 z.2 •
      B (Matrix.single z.1 z.2 1)
    (KrausFamily.single (B K)).map ρ = ∑ z, ∑ z', A z * ρ * (A z')ᴴ := by
  exact branch_crossTerms _ K ρ

end FTQCLean.AharonovBenOr.PreparedFactory
