/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.LinearAlgebra.FinrankMap
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Simultaneous sampling of bounded-rank rows

A common random seed selects one vector in each row space by a linear map.
The rows may be arbitrarily correlated. If each row space has dimension strictly
below `D`, the average rank of the sample is at least `1/D` of their joint rank.

In the proof, quotient by all previous row spaces. If the next row contributes
`r` dimensions, a fraction at least `1 - 2^(-r) ≥ r/(r+1)` of seeds contributes a
new direction even modulo this larger space.
-/

open Module Finset Submodule

namespace LinearMap

variable {K G E B : Type*} [Field K] [Finite K] [AddCommGroup G] [Module K G]
  [Fintype G] [AddCommGroup E] [Module K E] [FiniteDimensional K E] {D : ℕ}

omit [FiniteDimensional K E] in
private theorem nonzero_samples (f : G →ₗ[K] E) (hr : finrank K (range f) < D)
    [DecidableEq E] :
    Fintype.card G * finrank K (range f) ≤ D * ∑ x, if f x ≠ 0 then 1 else 0 := by
  classical
  let := Fintype.ofFinite K
  let r := finrank K (range f)
  let z := Fintype.card ↥(ker f)
  let n : ℕ := ∑ x, if f x ≠ 0 then 1 else 0
  have hz : z = ∑ x, if f x = 0 then 1 else 0 := by
    rw [sum_boole, Nat.cast_id]
    unfold z
    rw [Fintype.card_subtype]
    congr 1
    ext x
    simp
  have he : z + n = Fintype.card G := by
    rw [hz]
    unfold n
    rw [← sum_add_distrib]
    have h (x : G) : (if f x = 0 then 1 else 0) + (if f x ≠ 0 then 1 else 0) = 1 := by
      by_cases hx : f x = 0 <;> simp [hx]
    simp only [h, sum_const, card_univ, smul_eq_mul, mul_one]
  have hcard : Fintype.card G = Fintype.card K ^ r * z := by
    unfold z r
    rw [Module.card_eq_pow_finrank (K := K) (V := G),
      Module.card_eq_pow_finrank (K := K) (V := ↥(ker f)), ← pow_add,
      finrank_range_add_finrank_ker]
  have hpow : r + 1 ≤ Fintype.card K ^ r :=
    (show r + 1 ≤ 2 ^ r from Nat.lt_two_pow_self).trans
      (Nat.pow_le_pow_left Fintype.one_lt_card r)
  change Fintype.card G * r ≤ D * n
  have hr' : r + 1 ≤ D := hr
  exact le_trans (b := (r + 1) * n) (by
    nlinarith only [Nat.mul_le_mul_right z hpow, hcard, congrArg (fun m ↦ m * (r + 1)) he])
    (Nat.mul_le_mul_right n hr')

omit [Finite K] [Fintype G] in
private theorem sample_gain (f : G →ₗ[K] E) (P Q : Submodule K E) (h : Q ≤ P)
    [DecidableEq (E ⧸ P)] (x : G) :
    finrank K Q + (if (P.mkQ.comp f) x ≠ 0 then 1 else 0) ≤
      finrank K ((K ∙ f x) ⊔ Q : Submodule K E) := by
  split_ifs with hn
  · apply Submodule.finrank_lt_finrank_of_lt
    refine lt_of_le_of_ne le_sup_right ?_
    intro he
    have hx : f x ∈ Q := by
      rw [he]
      exact (le_sup_left : K ∙ f x ≤ (K ∙ f x) ⊔ Q) (mem_span_singleton_self _)
    exact hn ((Quotient.mk_eq_zero P).mpr (h hx))
  · exact Submodule.finrank_mono le_sup_right

private theorem sample_rank_finset (L : B → G →ₗ[K] E)
    (h : ∀ i, finrank K (range (L i)) < D) (J : Finset B) :
    Fintype.card G * finrank K (J.sup (fun i => range (L i)) : Submodule K E) ≤
      D * ∑ x, finrank K (J.sup (fun i => K ∙ L i x) : Submodule K E) := by
  classical
  induction J using Finset.induction_on with
  | empty =>
    have h0 (v : B → Submodule K E) :
        finrank K ((∅ : Finset B).sup v : Submodule K E) = 0 := by
      rw [Finset.sup_empty, finrank_bot]
    simp only [h0, mul_zero, sum_const_zero, le_refl]
  | @insert b J _ ih =>
    let P := J.sup fun i => range (L i)
    let Q := fun x => J.sup fun i => K ∙ L i x
    let T := P.mkQ.comp (L b)
    have hq (x : G) : Q x ≤ P := Finset.sup_le fun i hi =>
      le_trans ((span_singleton_le_iff_mem _ _).mpr (mem_range_self (L i) x))
        (Finset.le_sup (f := fun i => range (L i)) hi)
    have h₁ := (range (L b)).finrank_map_add_finrank_inf_ker P.mkQ
    rw [ker_mkQ, ← range_comp] at h₁
    have h₂ := Submodule.finrank_sup_add_finrank_inf_eq (range (L b)) P
    have he : finrank K (range (L b) ⊔ P : Submodule K E) = finrank K P + finrank K (range T) := by
      unfold T
      omega
    have ht : finrank K (range T) < D := by
      unfold T
      exact (show _ ≤ finrank K (range (L b)) by omega).trans_lt (h b)
    have hn := nonzero_samples T ht
    have hs := sum_le_sum (s := univ) fun x _ => sample_gain (L b) P (Q x) (hq x) x
    rw [sum_add_distrib] at hs
    have h₃ (v : B → Submodule K E) : finrank K ((insert b J).sup v : Submodule K E) =
        finrank K (v b ⊔ J.sup v : Submodule K E) := by rw [Finset.sup_insert]
    simp only [h₃]
    change Fintype.card G * finrank K (range (L b) ⊔ P : Submodule K E) ≤
      D * ∑ x, finrank K ((K ∙ L b x) ⊔ Q x : Submodule K E)
    rw [he, mul_add]
    exact (Nat.add_le_add ih hn).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left D hs)

/-- **Rank of a simultaneous sample.** Each row is linear in a common seed and
its image has dimension below `D`. No independence between rows is required. -/
theorem sample_rank (L : B → G →ₗ[K] E)
    (h : ∀ i, finrank K (range (L i)) < D) :
    Fintype.card G * finrank K (⨆ i, range (L i) : Submodule K E) ≤
      D * ∑ x, finrank K (Submodule.span K (Set.range fun i => L i x)) := by
  let P := ⨆ i, range (L i)
  have hc := (Submodule.fg_iff_compact P).mp (IsNoetherian.noetherian P)
  obtain ⟨J, hJ⟩ := hc.exists_finset_of_le_iSup (fun i => range (L i)) le_rfl
  rw [← Finset.sup_eq_iSup] at hJ
  refine (Nat.mul_le_mul_left _ (Submodule.finrank_mono hJ)).trans
    ((sample_rank_finset L h J).trans (Nat.mul_le_mul_left _ (sum_le_sum fun x _ => ?_)))
  exact Submodule.finrank_mono (Finset.sup_le fun i _ =>
    (span_singleton_le_iff_mem _ _).mpr (subset_span ⟨i, rfl⟩))

omit [Fintype G] in
/-- Bound the joint row space from an upper bound for every sampled linear map.
The index type of the rows need not be finite. -/
theorem joint_rank_le [Finite G] (L : B → G →ₗ[K] Dual K E) (f : G → E →ₗ[K] (B → K))
    (hf : ∀ i x y, L i x y = f x y i) (h : ∀ i, finrank K (range (L i)) < D)
    {R : ℕ} (hr : ∀ x, finrank K (range (f x)) ≤ R) :
    finrank K (⨆ i, range (L i) : Submodule K (Dual K E)) ≤ D * R := by
  let := Fintype.ofFinite G
  let P := fun x => Submodule.span K (Set.range fun i => L i x)
  have hp (x : G) : finrank K (P x) ≤ R := by
    have hk : ker (f x) ≤ (P x).dualCoannihilator := by
      intro y hy
      apply (Submodule.mem_dualCoannihilator y).mpr
      intro φ hφ
      induction hφ using Submodule.span_induction with
      | mem φ hφ =>
        obtain ⟨i, rfl⟩ := hφ
        rw [hf, mem_ker.mp hy, Pi.zero_apply]
      | zero => rfl
      | add u v _ _ h₁ h₂ => simp [h₁, h₂]
      | smul c u _ hu => simp [hu]
    have h₁ := Submodule.finrank_mono hk
    have h₂ := Subspace.finrank_add_finrank_dualCoannihilator_eq (P x)
    have h₃ := (f x).finrank_range_add_finrank_ker
    have h₄ := hr x
    omega
  apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := G))
  exact (sample_rank L h).trans ((Nat.mul_le_mul_left D
    (sum_le_sum (s := univ) (fun x _ => hp x))).trans_eq (by
      rw [sum_const, card_univ, smul_eq_mul, mul_left_comm]))

end LinearMap
