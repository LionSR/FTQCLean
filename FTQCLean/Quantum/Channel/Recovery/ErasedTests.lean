/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.DecoderOverlap

/-!
# Overlap of entanglement tests with arbitrary erasures

The lifted test vectors for two decoders can overlap by at most
the dimension of their common surviving subsystem, times the mean
squared input amplitude. All sites erased by both decoders are
spectators, so even highly overlapping loss sets are allowed.
-/

open Finset Matrix Capacity

namespace ErasedTest

variable {ι α k : Type} [DecidableEq ι]

/-- Configurations on the discarded subsystem. -/
abbrev Lost (α : Type) (E : Finset ι) := {i // i ∈ E} → α

/-- Configurations on the surviving subsystem. -/
abbrev Kept (α : Type) (E : Finset ι) := {i // i ∉ E} → α

/-- Act on the surviving subsystem and leave the discarded
configuration unchanged. -/
noncomputable def lift (E : Finset ι) (D : KrausFamily (Kept α E) k)
    (X : Matrix (Lost α E) D.Index ℂ) : Matrix (ι → α) k ℂ :=
  of fun σ r => D.bellAdjoint (X (Register.cut (fun _ => α) E σ).1)
    (Register.cut (fun _ => α) E σ).2 r

theorem lift_cut (E : Finset ι) (D : KrausFamily (Kept α E) k)
    (X : Matrix (Lost α E) D.Index ℂ) (x : Lost α E) (y : Kept α E) (r : k) :
    lift E D X ((Register.cut (fun _ => α) E).symm (x, y)) r =
      D.bellAdjoint (X x) y r := by simp [lift]

variable [Fintype ι] [Fintype α] [Fintype k]

/-- A single lifted test. -/
theorem hsNormSq_lift_le [DecidableEq α] (E : Finset ι) {D : KrausFamily (Kept α E) k}
    (hD : D.IsTP) (X : Matrix (Lost α E) D.Index ℂ) :
    hsNormSq (lift E D X) ≤ Fintype.card k * hsNormSq X := by
  rw [hsNormSq, ← Equiv.sum_comp (Register.cut (fun _ => α) E).symm, Fintype.sum_prod_type]
  simp only [lift_cut, hsNormSq, Finset.mul_sum]
  exact sum_le_sum fun x _ => (KrausFamily.hsNormSq_bellAdjoint_le hD (X x)).trans_eq
    (Finset.mul_sum _ _ _)

section Split

variable {Z A B C : Type} [Fintype Z] [Fintype A] [Fintype B] [Fintype C]

private theorem regroup (E : Finset ι) (p : Z × B ≃ Lost α E) (q : A × C ≃ Kept α E)
    (f : (ι → α) → k → ℝ) :
    ∑ σ, ∑ r, f σ r = ∑ z, ∑ c, ∑ r, ∑ a, ∑ b,
      f ((Register.cut (fun _ => α) E).symm (p (z, b), q (a, c))) r := by
  let e := Register.cut (fun _ : ι => α) E
  let h : Z × C × k × A × B ≃ (ι → α) × k :=
    { toFun := fun ⟨z, c, r, a, b⟩ => (e.symm (p (z, b), q (a, c)), r)
      invFun := fun ⟨σ, r⟩ => ((p.symm (e σ).1).1, (q.symm (e σ).2).2, r,
        (q.symm (e σ).2).1, (p.symm (e σ).1).2)
      left_inv := by rintro ⟨z, c, r, a, b⟩; simp
      right_inv := by rintro ⟨σ, r⟩; simp }
  simpa only [Fintype.sum_prod_type, h, e, Equiv.coe_fn_mk] using
    (Equiv.sum_comp h (fun s => f s.1 s.2)).symm

private theorem split_norm {L I : Type} [Fintype L] [Fintype I] (p : Z × B ≃ L)
    (X : Matrix L I ℂ) :
    ∑ z, hsNormSq (of fun b i => X (p (z, b)) i) = hsNormSq X := by
  simpa only [Fintype.sum_prod_type, hsNormSq, of_apply] using
    Equiv.sum_comp p (fun l => ∑ i, Complex.normSq (X l i))

omit [Fintype Z] [Fintype A] [Fintype B] in
private theorem overlap_split [Finite Z] [Finite A] [Finite B] (E F : Finset ι)
    {D : KrausFamily (Kept α E) k} {G : KrausFamily (Kept α F) k}
    [DecidableEq α] (hD : D.IsTP) (hG : G.IsTP)
    (X : Matrix (Lost α E) D.Index ℂ) (Y : Matrix (Lost α F) G.Index ℂ)
    (p : Z × B ≃ Lost α E) (q : A × C ≃ Kept α E)
    (p' : Z × A ≃ Lost α F) (q' : B × C ≃ Kept α F)
    (h : ∀ z a b c, (Register.cut (fun _ => α) E).symm (p (z, b), q (a, c)) =
      (Register.cut (fun _ => α) F).symm (p' (z, a), q' (b, c))) :
    |∑ σ, ∑ r, (lift E D X σ r * star (lift F G Y σ r)).re| ≤
      Fintype.card C * ((hsNormSq X + hsNormSq Y) / 2) := by
  classical
  let _ := Fintype.ofFinite Z
  let _ := Fintype.ofFinite A
  let _ := Fintype.ofFinite B
  rw [regroup E p q]
  simp only [lift_cut]
  simp_rw [h, lift_cut]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  let x z := of fun b i => X (p (z, b)) i
  let y z := of fun a i => Y (p' (z, a)) i
  have hx (c : C) := hD.columns (f := fun a => q (a, c)) fun a a' h =>
    congrArg Prod.fst (q.injective h)
  have hy (c : C) := hG.columns (f := fun b => q' (b, c)) fun b b' h =>
    congrArg Prod.fst (q'.injective h)
  refine (sum_le_sum fun z _ => (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun c _ => KrausFamily.bellAdjoint_cross_le (hx c) (hy c) (x z) (y z))).trans_eq ?_
  change ∑ z, ∑ _ : C, (hsNormSq (x z) + hsNormSq (y z)) / 2 = _
  simp only [sum_const, card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_div,
    sum_add_distrib, x, y, split_norm]

end Split

private def join (s : ι → Prop) (T A B : Finset ι)
    (hA : ∀ i, i ∈ A ↔ s i ∧ i ∈ T) (hB : ∀ i, i ∈ B ↔ s i ∧ i ∉ T) :
    Lost α A × Lost α B ≃ ({i // s i} → α) where
  toFun z i := if h : (i : ι) ∈ T then z.1 ⟨i, (hA i).2 ⟨i.property, h⟩⟩
    else z.2 ⟨i, (hB i).2 ⟨i.property, h⟩⟩
  invFun w := (fun j => w ⟨j, ((hA j).1 j.property).1⟩,
    fun j => w ⟨j, ((hB j).1 j.property).1⟩)
  left_inv z := by
    ext i
    · simp [((hA i).1 i.property).2]
    simp [((hB i).1 i.property).2]
  right_inv w := by
    funext i
    by_cases h : (i : ι) ∈ T <;> simp [h]

/-- **Two erasure tests.** Only the sites surviving both erasures
cost dimension. The decoders may be chosen separately for each
loss set. This form also allows both erased regions to overlap. -/
theorem overlap_le [DecidableEq α] (E F : Finset ι)
    {D : KrausFamily (Kept α E) k} {G : KrausFamily (Kept α F) k}
    (hD : D.IsTP) (hG : G.IsTP)
    (X : Matrix (Lost α E) D.Index ℂ) (Y : Matrix (Lost α F) G.Index ℂ) :
    |∑ σ, ∑ r, (lift E D X σ r * star (lift F G Y σ r)).re| ≤
      (Fintype.card α : ℝ) ^ #(E ∪ F)ᶜ * ((hsNormSq X + hsNormSq Y) / 2) := by
  have hc : (Fintype.card α : ℝ) ^ #(E ∪ F)ᶜ =
      (Fintype.card (Lost α (E ∪ F)ᶜ) : ℝ) := by
    change _ = (Fintype.card (↥((E ∪ F)ᶜ : Finset ι) → α) : ℝ)
    rw [Fintype.card_fun, Fintype.card_coe, Nat.cast_pow]
  rw [hc]
  refine overlap_split E F hD hG X Y
    (join (· ∈ E) F (E ∩ F) (E \ F) (fun i => mem_inter) (fun i => mem_sdiff))
    (join (· ∉ E) F (F \ E) (E ∪ F)ᶜ (fun i => by simp [and_comm]) (fun i => by simp))
    (join (· ∈ F) E (E ∩ F) (F \ E) (fun i => by simp [and_comm]) (fun i => mem_sdiff))
    (join (· ∉ F) E (E \ F) (E ∪ F)ᶜ (fun i => by simp [and_comm]) (fun i => by simp [and_comm]))
    ?_
  intro z a b c
  funext i
  by_cases hE : i ∈ E <;> by_cases hF : i ∈ F <;>
    simp [hE, hF, Register.cut_symm_apply_of_mem, Register.cut_symm_apply_of_notMem, join]

end ErasedTest
