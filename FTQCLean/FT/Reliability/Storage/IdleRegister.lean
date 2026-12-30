/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.SubspaceSections
import FTQCLean.Quantum.Register.Workspace

/-!
# An idle register in a Hamming ball

Suppose a code on the active register corrects the span of errors
on at most t sites. Tensor its gauge with the span of all words of
weight at most r on a second register. A joint t-site error still
acts on the gauge alone in the enlarged output code, with the second
register now allowed weight r + t. This holds for coherent errors and
arbitrary correlations between the registers.
-/

open Matrix
open scoped Kronecker

namespace Reliability.ExactMemory.LocalFaults

open Harper

variable {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {t r : ℕ}

/-- Basis states available in the idle register. -/
abbrev Ball (η : Type) [Fintype η] (r : ℕ) := {v : Word η // hammingNorm v ≤ r}

theorem card_ball (η : Type) [Fintype η] [DecidableEq η] (r : ℕ) :
    Fintype.card (Ball η r) = hammingBallCard 2 (Fintype.card η) r := by
  rw [Fintype.card_subtype]
  simpa [Word, hammingDist_zero_left, ZMod.card] using
    card_hammingDist_le (0 : Word η) r

instance (η : Type) [Fintype η] (r : ℕ) : Nonempty (Ball η r) :=
  ⟨⟨0, by simp⟩⟩

private theorem active_error {E : Matrix (Word (ι ⊕ η)) (Word (ι ⊕ η)) ℂ}
    (h : E ∈ siteErrors (fun _ : ι ⊕ η ↦ ZMod 2) t) (u v : Word η) :
    E.dataBlock u v ∈ siteErrors (fun _ : ι ↦ ZMod 2) t := by
  rw [siteErrors_eq_span] at h
  induction h using Submodule.span_induction with
  | mem E he => exact mem_siteErrors_of_opWeight_le ((opWeight_dataBlock_le E u v).trans he)
  | zero => exact Submodule.zero_mem _
  | add E F _ _ hE hF => exact Submodule.add_mem _ hE hF
  | smul a E _ hE => exact Submodule.smul_mem _ a hE

private theorem outside {E : Matrix (Word (ι ⊕ η)) (Word (ι ⊕ η)) ℂ}
    (h : E ∈ siteErrors (fun _ : ι ⊕ η ↦ ZMod 2) t)
    {u : Word η} (v : Ball η r) (hu : r + t < hammingNorm u) :
    E.dataBlock u v.val = 0 := by
  rw [siteErrors_eq_span] at h
  induction h using Submodule.span_induction with
  | mem E he =>
    ext x y
    by_contra hne
    have hh : hammingNorm (u - v.val) ≤ E.opSupport.card := by
      refine hammingNorm_le_card_of_injOn Sum.inr (fun j hj ↦ ?_)
        (fun _ _ _ _ he ↦ Sum.inr_injective he)
      by_contra hj'
      exact hne ((isSupportedOn_opSupport E).apply_eq_zero hj' (sub_ne_zero.mp hj))
    have ht : hammingNorm (u - v.val) ≤ t := hh.trans he
    have hs := hammingNorm_add_le (u - v.val) v.val
    rw [sub_add_cancel] at hs
    have hv := v.property
    omega
  | zero => rfl
  | add E F _ _ hE hF =>
    change E.dataBlock u v.val + F.dataBlock u v.val = 0
    rw [hE, hF, add_zero]
  | smul a E _ hE =>
    change a • E.dataBlock u v.val = 0
    rw [hE, smul_zero]

variable {A G H : Type} {W : Matrix (Word ι) (A × G) ℂ}
  {V : Matrix (Word ι) (A × H) ℂ}

/-- Tensor an encoding with the inclusion of the idle ball, grouping
all the gauge labels together. -/
def withBall (η : Type) [Fintype η] [DecidableEq η] (r : ℕ)
    (W : Matrix (Word ι) (A × G) ℂ) :
    Matrix (Word (ι ⊕ η)) (A × G × Ball η r) ℂ :=
  Matrix.of fun x p ↦ if x ∘ Sum.inr = p.2.2.val then W (x ∘ Sum.inl) (p.1, p.2.1) else 0

omit [Fintype ι] [DecidableEq ι] in
@[simp] theorem withBall_apply (x : Word ι) (u : Word η) (a : A) (g : G) (v : Ball η r) :
    withBall η r W (Sum.elim x u) (a, g, v) =
      if u = v.val then W x (a, g) else 0 := rfl

theorem withBall_iso [DecidableEq A] [DecidableEq G] (hw : Wᴴ * W = 1) (r : ℕ) :
    (withBall η r W)ᴴ * withBall η r W = 1 := by
  ext ⟨a, g, u⟩ ⟨b, k, v⟩
  rw [Matrix.mul_apply, Fintype.sum_sumArrow]
  by_cases h : u = v
  · subst v
    have he := congrArg (fun M ↦ M (a, g) (b, k)) hw
    simpa [Matrix.mul_apply, Matrix.one_apply, mul_ite, ite_mul] using he
  · have hne : u.val ≠ v.val := fun he ↦ h (Subtype.ext he)
    simp [mul_ite, h, Ne.symm hne]

private theorem withBall_mul (E : Matrix (Word (ι ⊕ η)) (Word (ι ⊕ η)) ℂ)
    (x : Word ι) (u : Word η) (a : A) (g : G) (v : Ball η r) :
    (E * withBall η r W) (Sum.elim x u) (a, g, v) =
      (E.dataBlock u v.val * W) x (a, g) := by
  rw [Matrix.mul_apply, Fintype.sum_sumArrow]
  simp [mul_ite, Matrix.mul_apply, dataBlock]

variable [Fintype A] [DecidableEq A] [Fintype H]

/-- Every error in the allowed span is absorbed by the change of
gauge. No state of the gauge has been specified. -/
def Carries (W : Matrix (Word ι) (A × G) ℂ) (V : Matrix (Word ι) (A × H) ℂ)
    (t : ℕ) : Prop :=
  ∀ E ∈ siteErrors (fun _ : ι ↦ ZMod 2) t, ∃ B : Matrix H G ℂ,
    E * W = V * ((1 : Matrix A A ℂ) ⊗ₖ B)

/-- A joint error on the active and idle sites. A matrix block between
idle basis words is an allowed error on the active system. Its output
word cannot be further than t from its input word. -/
theorem Carries.idle (h : Carries W V t) (η : Type) [Fintype η] [DecidableEq η] (r : ℕ) :
    Carries (withBall η r W) (withBall η (r + t) V) t := by
  intro E hE
  choose B hB using fun (u : Word η) (v : Ball η r) ↦
    h _ (active_error hE u v.val)
  let K : Matrix (H × Ball η (r + t)) (G × Ball η r) ℂ :=
    Matrix.of fun p q ↦ B p.2.val q.2 p.1 q.1
  refine ⟨K, ?_⟩
  ext z ⟨a, g, v⟩
  obtain ⟨⟨x, u⟩, rfl⟩ := (Equiv.sumArrowEquivProdArrow ι η (ZMod 2)).symm.surjective z
  change (E * withBall η r W) (Sum.elim x u) (a, g, v) =
    (withBall η (r + t) V * ((1 : Matrix A A ℂ) ⊗ₖ K)) (Sum.elim x u) (a, g, v)
  rw [withBall_mul]
  by_cases hu : hammingNorm u ≤ r + t
  · have he (w : Ball η (r + t)) : u = w.val ↔ (⟨u, hu⟩ : Ball η (r + t)) = w :=
      ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩
    rw [hB u v]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, withBall_apply, he, ite_mul, K]
  · have he (w : Ball η (r + t)) : u ≠ w.val := fun hw ↦ hu (hw.symm ▸ w.property)
    rw [outside hE v (lt_of_not_ge hu), Matrix.zero_mul]
    simp [Matrix.mul_apply, Fintype.sum_prod_type, he]

end Reliability.ExactMemory.LocalFaults
