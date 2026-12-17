/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Coding.ChannelCoding

/-!
# Algorithmic stability implies generalization

A learning algorithm `A` maps a sample `S : Fin m → α` to a hypothesis, which is evaluated by a
loss `ℓ : H → α → ℝ`. Its true risk is `R(h) = E_{z ~ r}[ℓ(h, z)]` and its empirical risk is
`R̂_S(h) = (1/m) ∑ᵢ ℓ(h, Sᵢ)`.

**Theorem** (`Stability.gen_gap_eq`, replace-one identity). For an i.i.d. sample `S ~ r^m` and an
independent `z ~ r`,
`E[R(A(S)) - R̂_S(A(S))] = (1/m) ∑ᵢ E[ℓ(A(S^{(i ← z)}), Sᵢ) - ℓ(A(S), Sᵢ)]`,
where `S^{(i ← z)}` replaces the `i`-th example by `z`.

**Corollary** (`Stability.gen_gap_le`, Bousquet–Elisseeff 2002). If `A` is *uniformly
`β`-stable*, i.e. replacing one example changes every loss by at most `β`, then the expected
generalization gap is at most `β`.

**Proof.** The map `(S, z) ↦ (S^{(i ← z)}, Sᵢ)` is an involution that preserves the law of
`(S, z)`. So `E[ℓ(A(S), z)] = E[ℓ(A(S^{(i ← z)}), Sᵢ)]` for every `i`. Average over `i`.

## References

* O. Bousquet and A. Elisseeff, *Stability and generalization*, J. Mach. Learn. Res. 2 (2002).
* S. Shalev-Shwartz and S. Ben-David, *Understanding Machine Learning*, Theorem 13.2.
-/

open Finset DiscreteEntropy

namespace Stability

variable {α H : Type*} [Fintype α] {m : ℕ} {r : α → ℝ}

/-- The true risk `R(h) = ∑_z r(z) ℓ(h, z)`. -/
noncomputable def risk (r : α → ℝ) (ℓ : H → α → ℝ) (h : H) : ℝ := ∑ z, r z * ℓ h z

/-- The empirical risk `R̂_S(h) = (1/m) ∑ᵢ ℓ(h, Sᵢ)`. -/
noncomputable def empRisk (ℓ : H → α → ℝ) (S : Fin m → α) (h : H) : ℝ :=
  (∑ i, ℓ h (S i)) / m

omit [Fintype α] in
/-- The replace-one swap is weight-preserving: `iid(S^{(i ← z)}) r(Sᵢ) = iid(S) r(z)`. -/
theorem iid_update_mul (S : Fin m → α) (i : Fin m) (z : α) :
    iid r (Function.update S i z) * r (S i) = iid r S * r z := by
  simp only [iid]
  have h1 : ∏ j, r (Function.update S i z j) = r z * ∏ j ∈ univ \ {i}, r (S j) := by
    have : (fun j => r (Function.update S i z j)) = Function.update (fun j => r (S j)) i (r z) :=
      funext fun j => Function.apply_update (fun _ => r) S i z j
    rw [this, prod_update_of_mem (mem_univ i)]
  have h2 : ∏ j, r (S j) = r (S i) * ∏ j ∈ univ \ {i}, r (S j) := by
    rw [sdiff_singleton_eq_erase]
    exact (mul_prod_erase univ (fun j => r (S j)) (mem_univ i)).symm
  rw [h1, h2]
  ring

/-- **The swap symmetry**: `E[F(S, z)] = E[F(S^{(i ← z)}, Sᵢ)]`. -/
theorem sum_swap (i : Fin m) (F : (Fin m → α) → α → ℝ) :
    ∑ S : Fin m → α, ∑ z, iid r S * r z * F S z =
      ∑ S : Fin m → α, ∑ z, iid r S * r z * F (Function.update S i z) (S i) := by
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
  let φ : (Fin m → α) × α → (Fin m → α) × α := fun p => (Function.update p.1 i p.2, p.1 i)
  have hφ : Function.Involutive φ := by
    rintro ⟨S, z⟩
    simp [φ]
  refine (Fintype.sum_equiv hφ.toPerm _ _ fun p => ?_)
  obtain ⟨S, z⟩ := p
  simp only [Function.Involutive.coe_toPerm, φ, Function.update_self, Function.update_idem,
    Function.update_eq_self]
  rw [← iid_update_mul S i z]

/-- **The replace-one identity** for the expected generalization gap. -/
theorem gen_gap_eq (hr1 : ∑ a, r a = 1) (hm : 0 < m) (A : (Fin m → α) → H)
    (ℓ : H → α → ℝ) :
    ∑ S : Fin m → α, iid r S * (risk r ℓ (A S) - empRisk ℓ S (A S)) =
      (∑ i, ∑ S : Fin m → α, ∑ z, iid r S * r z *
        (ℓ (A (Function.update S i z)) (S i) - ℓ (A S) (S i))) / m := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  -- `E[R(A S)] = E[ℓ(A S, z)]` and the empirical term as a double expectation
  have hR : ∑ S : Fin m → α, iid r S * risk r ℓ (A S) =
      ∑ S : Fin m → α, ∑ z, iid r S * r z * ℓ (A S) z := by
    refine sum_congr rfl fun S _ => ?_
    rw [risk, mul_sum]
    exact sum_congr rfl fun z _ => by ring
  have hE : ∀ i : Fin m, ∑ S : Fin m → α, iid r S * ℓ (A S) (S i) =
      ∑ S : Fin m → α, ∑ z, iid r S * r z * ℓ (A S) (S i) := by
    intro i
    refine sum_congr rfl fun S _ => ?_
    simp only [mul_comm (iid r S) (r _), mul_assoc, ← sum_mul, hr1, one_mul]
  have hsw := fun i => sum_swap (r := r) i fun S z => ℓ (A S) z
  have hRm : (∑ S : Fin m → α, iid r S * risk r ℓ (A S)) * m =
      ∑ i : Fin m, ∑ S : Fin m → α, ∑ z, iid r S * r z * ℓ (A (Function.update S i z)) (S i) := by
    rw [hR]
    simp only [← hsw, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hEm : (∑ S : Fin m → α, iid r S * empRisk ℓ S (A S)) * m =
      ∑ i : Fin m, ∑ S : Fin m → α, ∑ z, iid r S * r z * ℓ (A S) (S i) := by
    simp only [← hE]
    rw [sum_mul, sum_comm]
    refine sum_congr rfl fun S _ => ?_
    rw [empRisk, ← mul_sum]
    field_simp
  rw [eq_div_iff hm', show ∑ S : Fin m → α, iid r S * (risk r ℓ (A S) - empRisk ℓ S (A S)) =
      ∑ S : Fin m → α, iid r S * risk r ℓ (A S) - ∑ S : Fin m → α, iid r S * empRisk ℓ S (A S)
      by rw [← sum_sub_distrib]; simp only [mul_sub], sub_mul, hRm, hEm]
  simp only [← sum_sub_distrib, mul_sub]

/-- **Stability implies generalization** (Bousquet–Elisseeff). If replacing one example changes
every loss by at most `β`, then `E[R(A(S)) - R̂_S(A(S))] ≤ β`. -/
theorem gen_gap_le (hr0 : ∀ a, 0 ≤ r a) (hr1 : ∑ a, r a = 1) (hm : 0 < m)
    (A : (Fin m → α) → H) (ℓ : H → α → ℝ) {β : ℝ}
    (hβ : ∀ S i z a, ℓ (A (Function.update S i z)) a - ℓ (A S) a ≤ β) :
    ∑ S : Fin m → α, iid r S * (risk r ℓ (A S) - empRisk ℓ S (A S)) ≤ β := by
  rw [gen_gap_eq hr1 hm]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  rw [div_le_iff₀ hm']
  have hw : ∑ S : Fin m → α, ∑ z, iid r S * r z = 1 := by
    simp only [← mul_sum, hr1, mul_one, sum_iid hr1]
  calc ∑ i, ∑ S : Fin m → α, ∑ z, iid r S * r z *
        (ℓ (A (Function.update S i z)) (S i) - ℓ (A S) (S i))
      ≤ ∑ _i : Fin m, ∑ S : Fin m → α, ∑ z, iid r S * r z * β :=
        sum_le_sum fun i _ => sum_le_sum fun S _ => sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (hβ S i z (S i))
            (mul_nonneg (iid_nonneg hr0 S) (hr0 z))
    _ = β * m := by
        simp only [← sum_mul, hw, one_mul, sum_const, card_univ, Fintype.card_fin,
          nsmul_eq_mul]
        ring

end Stability
