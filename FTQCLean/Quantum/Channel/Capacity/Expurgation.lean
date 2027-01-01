/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Channel.Recovery.TraceDirection
import FTQCLean.Quantum.Channel.Recovery.SubspaceFilter

/-!
# Expurgation by an exact identity component

Restricting a channel with high entanglement fidelity to a smaller
logical subspace and completing a single filter produces a channel
containing an exact multiple of the identity in completely positive
order. The decomposition need not be available as a physical flag.
-/

open Finset Matrix Real IndependentNoise KrausFamily
open scoped ComplexOrder MatrixOrder

namespace Capacity

variable {n m k : Type} [Fintype n] [Fintype m] [Fintype k] [DecidableEq k]
  {K : KrausFamily n m} {s : ℝ}

/-- Filtering a normalized Kraus direction into s times the identity
gives identity weight at least s squared. -/
theorem identityBranch_of_filter {c : K.Index → ℂ} {B : Matrix m n ℂ}
    (hc : ∑ i, star (c i) * c i = 1) (hb : ∑ i, star (c i) • K.op i = B)
    {E : Matrix n k ℂ} {D : Matrix k m ℂ} (he : D * (B * E) = (s : ℂ) • 1) :
    IdentityBranch ((KrausFamily.single D).map ∘ₗ K.map ∘ₗ (KrausFamily.single E).map) (s ^ 2) := by
  let L : KrausFamily k k := ⟨K.Index, fun i => D * (K.op i * E)⟩
  have hm : (KrausFamily.single D).map ∘ₗ K.map ∘ₗ (KrausFamily.single E).map = L.map := by
    refine LinearMap.ext fun ρ => ?_
    simp only [LinearMap.comp_apply, KrausFamily.map_single]
    simp only [KrausFamily.map_apply, L,
      Matrix.mul_sum, Matrix.sum_mul, conjTranspose_mul, Matrix.mul_assoc]
  rw [hm]
  apply identityBranch_of_sum _ (fun i => (s : ℂ) * c i)
  · change ∑ i : K.Index, star ((s : ℂ) * c i) * ((s : ℂ) * c i) = _
    have ht (i : K.Index) : star ((s : ℂ) * c i) * ((s : ℂ) * c i) =
        (s : ℂ) ^ 2 * (star (c i) * c i) := by
      simp only [star_mul, Complex.star_def, Complex.conj_ofReal]
      ring
    simp only [ht, ← mul_sum, hc, mul_one, Complex.ofReal_pow]
  change ∑ i : K.Index, star ((s : ℂ) * c i) • (D * (K.op i * E)) = _
  have ht (i : K.Index) : star ((s : ℂ) * c i) • (D * (K.op i * E)) =
      (s : ℂ) • (D * ((star (c i) • K.op i) * E)) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, star_mul, mul_comm (star (c i))]
    simp
  simp only [ht, ← Finset.smul_sum, ← Matrix.mul_sum, ← Matrix.sum_mul, hb, he, smul_smul,
    Complex.ofReal_mul, sq]

variable [DecidableEq n] [Nonempty n] {A : KrausFamily n n} {d : ℕ}

/-- **Finite-dimensional expurgation.** To retain d of M dimensions
with identity weight s², it suffices that
M√F ≥ (d−1) + (M−d+1)s. The encoder only restricts the input and the
decoder is trace preserving. -/
theorem expurgate (hA : A.IsTP) (hd : 0 < d) (hd' : d ≤ Fintype.card n)
    (hs : 0 < s) (hs' : s ≤ 1)
    (hf : Fintype.card n * s + ((d : ℝ) - 1) * (1 - s) ≤
      Fintype.card n * √(entFidelity A.map)) :
    ∃ (E : Matrix n (Fin d) ℂ) (D : KrausFamily n (Fin d)), Eᴴ * E = 1 ∧ D.IsTP ∧
      IdentityBranch (D.map ∘ₗ A.map ∘ₗ (KrausFamily.single E).map) (s ^ 2) := by
  have hd₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hp : 0 < (Fintype.card n : ℝ) * √(entFidelity A.map) :=
    lt_of_lt_of_le (add_pos_of_pos_of_nonneg (by positivity)
      (mul_nonneg (sub_nonneg.mpr hd₁) (sub_nonneg.mpr hs'))) hf
  have hf' := Real.sqrt_pos.mp (pos_of_mul_pos_right hp (Nat.cast_nonneg _))
  obtain ⟨c, B, hc, hb, hu, ht⟩ := exists_trace_direction hA hf'
  obtain ⟨E, V, he, hv, hi⟩ := exists_subspace_filter hu hd' hs hs'
    (by rw [ht, Complex.ofReal_re]; exact hf)
  let _ : NeZero d := ⟨hd.ne'⟩
  obtain ⟨L, hl⟩ := exists_supplement (KrausFamily.single V) (by rwa [effect_single])
  refine ⟨E, (KrausFamily.single V).sumFamily L, he, hl, ?_⟩
  have he' : L.map ∘ₗ A.map ∘ₗ (KrausFamily.single E).map =
      (L.comp (A.comp (KrausFamily.single E))).map := by
    refine LinearMap.ext fun ρ => ?_
    rw [KrausFamily.map_comp, KrausFamily.map_comp]
    rfl
  rw [map_sumFamily, LinearMap.add_comp, he']
  exact (identityBranch_of_filter hc hb hi).add _

end Capacity
