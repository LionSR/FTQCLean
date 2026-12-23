/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Algebra.Module.Pi
import Mathlib.Tactic.Ring
import Mathlib.LinearAlgebra.Span.Basic

/-!
# Decoded logical cuts with retained records

For one fixed logical and reference input, all admitted physical errors
must decode to the same output ray. Environment labels include the
decoder's records; they need not have the same probabilities for different
errors. The ray test is on unnormalized vectors, so it admits zero columns.
-/

open scoped BigOperators ComplexConjugate

namespace FTQCLean.Location.DecodedCutSpan

noncomputable section

variable {L E P H : Type} [AddCommGroup P] [Module ℂ P]

/-- Decoded vectors whose untouched logical and reference register lies on a fixed ray. -/
def ray (ψ : L → ℂ) : Submodule ℂ (L × E → ℂ) :=
  LinearMap.range (
    { toFun := fun (η : E → ℂ) x => ψ x.1 * η x.2
      map_add' := by intro a b; ext x; exact mul_add _ _ _
      map_smul' := by
        intro a b
        ext x
        simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        ring } :
      (E → ℂ) →ₗ[ℂ] (L × E → ℂ))

/-- Logical output after discarding the decoder environment. -/
def reduced [Fintype E] (w : L × E → ℂ) (i j : L) : ℂ :=
  ∑ e, w (i, e) * conj (w (j, e))

/-- The diagonal of the reduced output contains the whole branch mass. -/
def mass [Fintype E] [Fintype L] (w : L × E → ℂ) : ℂ :=
  ∑ i, reduced w i i

theorem mem_ray_of_reduced [Fintype E] (ψ : L → ℂ) (w : L × E → ℂ)
    (k : L) (hk : ψ k ≠ 0) (c : ℂ)
    (h : ∀ i j, reduced w i j = c * (ψ i * conj (ψ j))) :
    w ∈ ray (E := E) ψ := by
  refine ⟨fun e => w (k, e) / ψ k, ?_⟩
  ext x
  rcases x with ⟨i, e⟩
  change ψ i * (w (k, e) / ψ k) = w (i, e)
  let a := ψ i / ψ k
  let v : E → ℂ := fun f => w (i, f) - a * w (k, f)
  have hc : ∑ f, v f * conj (v f) =
      reduced w i i - conj a * reduced w i k - a * reduced w k i +
        (a * conj a) * reduced w k k := by
    unfold reduced
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro f _
    dsimp [v]
    rw [map_sub, map_mul]
    ring
  have ha : a * ψ k = ψ i := div_mul_cancel₀ _ hk
  have hb : conj a * conj (ψ k) = conj (ψ i) := by
    rw [← map_mul, ha]
  have hz : (∑ f, v f * conj (v f)) = 0 := by
    rw [hc, h, h, h, h]
    calc
      _ = c * ((ψ i - a * ψ k) * (conj (ψ i) - conj a * conj (ψ k))) := by ring
      _ = 0 := by rw [ha, hb, sub_self, zero_mul, mul_zero]
  have hr : ∑ f, Complex.normSq (v f) = 0 := by
    simpa [Complex.mul_conj, ← Complex.ofReal_sum] using hz
  have he : Complex.normSq (v e) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun f _ => Complex.normSq_nonneg (v f)).mp hr e
      (Finset.mem_univ e)
  have hv : w (i, e) = a * w (k, e) :=
    sub_eq_zero.mp (Complex.normSq_eq_zero.mp he)
  rw [hv]
  simp only [a, div_eq_mul_inv]
  ring

theorem reduced_eq_mass_mul [Fintype L] [Fintype E] {ψ : L → ℂ}
    (hψ : ∑ i, ψ i * conj (ψ i) = 1)
    {w : L × E → ℂ} (hw : w ∈ ray (E := E) ψ) (i j : L) :
    reduced w i j = mass w * (ψ i * conj (ψ j)) := by
  obtain ⟨η, rfl⟩ := hw
  have h (u v : L) : reduced (fun x => ψ x.1 * η x.2) u v =
      (ψ u * conj (ψ v)) * ∑ e, η e * conj (η e) := by
    unfold reduced
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro e _
    rw [map_mul]
    ring
  change reduced (fun x => ψ x.1 * η x.2) i j =
    mass (fun x => ψ x.1 * η x.2) * (ψ i * conj (ψ j))
  simp only [mass, h, ← Finset.sum_mul, hψ, one_mul]
  exact mul_comm _ _

/-- A single decoder acts linearly on all coherent superpositions of admitted errors. -/
theorem maps_span_to_ray (D : P →ₗ[ℂ] (L × E → ℂ)) (ψ : L → ℂ)
    (S : Set P) (hS : ∀ v ∈ S, D v ∈ ray (E := E) ψ)
    {v : P} (hv : v ∈ Submodule.span ℂ S) : D v ∈ ray (E := E) ψ :=
  (Submodule.span_le.mpr hS : Submodule.span ℂ S ≤ (ray ψ).comap D) hv

/-- Sum all native prefix/outcome columns with no postselection. Normalization is
required only for their total mass, as supplied by completeness. -/
theorem summed_reduced_eq [Fintype H] [Fintype E] [Fintype L]
    (ψ : L → ℂ) (hψ : ∑ i, ψ i * conj (ψ i) = 1)
    (w : H → L × E → ℂ) (hw : ∀ h, w h ∈ ray (E := E) ψ)
    (hm : ∑ h, mass (w h) = 1) (i j : L) :
    ∑ h, reduced (w h) i j = ψ i * conj (ψ j) := by
  simp only [fun h => reduced_eq_mass_mul hψ (hw h) i j, ← Finset.sum_mul, hm, one_mul]


/-- Per-generator correctness promotes to a logical-output identity for all
coherent columns of a complete schedule, using one decoder. -/
theorem scheduled_span_decodes [Fintype L] [Fintype E] [Fintype H]
    (D : P →ₗ[ℂ] (L × E → ℂ)) (ψ : L → ℂ)
    (hψ : ∑ i, ψ i * conj (ψ i) = 1) (k : L) (hk : ψ k ≠ 0)
    (S : H → Set P) (v : H → P)
    (hS : ∀ h u, u ∈ S h → ∃ c : ℂ, ∀ i j,
      reduced (D u) i j = c * (ψ i * conj (ψ j)))
    (hv : ∀ h, v h ∈ Submodule.span ℂ (S h))
    (hm : ∑ h, mass (D (v h)) = 1) (i j : L) :
    ∑ h, reduced (D (v h)) i j = ψ i * conj (ψ j) := by
  apply summed_reduced_eq ψ hψ _ _ hm
  intro h
  apply maps_span_to_ray D ψ (S h) _ (hv h)
  intro u hu
  obtain ⟨c, hc⟩ := hS h u hu
  exact mem_ray_of_reduced ψ (D u) k hk c hc

/-- Raw history spaces and the admitted generator sets may differ between
the two schedules. The decoder and logical target do not change. -/
theorem two_schedules_same_decoded [Fintype L] [Fintype E] [Fintype H]
    {J : Type} [Fintype J] (D : P →ₗ[ℂ] (L × E → ℂ)) (ψ : L → ℂ)
    (hψ : ∑ i, ψ i * conj (ψ i) = 1) (k : L) (hk : ψ k ≠ 0)
    (S : Set P) (v : H → P) (w : J → P)
    (hS : ∀ u ∈ S, ∃ c : ℂ, ∀ i j,
      reduced (D u) i j = c * (ψ i * conj (ψ j)))
    (hv : ∀ h, v h ∈ Submodule.span ℂ S)
    (hw : ∀ j, w j ∈ Submodule.span ℂ S)
    (hmv : ∑ h, mass (D (v h)) = 1) (hmw : ∑ j, mass (D (w j)) = 1)
    (i j : L) :
    (∑ h, reduced (D (v h)) i j) = ∑ t, reduced (D (w t)) i j := by
  have hleft := scheduled_span_decodes D ψ hψ k hk (fun _ => S) v
    (fun _ => hS) hv hmv i j
  have hright := scheduled_span_decodes D ψ hψ k hk (fun _ => S) w
    (fun _ => hS) hw hmw i j
  exact hleft.trans hright.symm


/-- Squared mass in the computational coordinates of a finite register. -/
def ketMass {I : Type} [Fintype I] (v : I → ℂ) : ℂ :=
  ∑ a, v a * conj (v a)

/-- Stacked decoded columns are normalized by their actual Gram completeness.
The history and environment sums are retained together until the trace. -/
theorem summed_mass_of_complete_columns [Fintype L] [Fintype E] [Fintype H]
    {I : Type} [Fintype I] [DecidableEq I]
    (K : H → L × E → I → ℂ)
    (hK : ∀ a b, (∑ h, ∑ i, ∑ e, K h (i, e) a * conj (K h (i, e) b)) =
      if a = b then 1 else 0)
    (v : I → ℂ) :
    (∑ h, mass (fun x => ∑ a, K h x a * v a)) = ketMass v := by
  have hex (h : H) (i : L) (e : E) :
      (∑ a, K h (i, e) a * v a) * conj (∑ b, K h (i, e) b * v b) =
      ∑ a, ∑ b, (v a * conj (v b)) * (K h (i, e) a * conj (K h (i, e) b)) := by
    rw [Finset.sum_mul]
    simp only [map_sum, map_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro b _
    ring
  simp only [mass, reduced, hex]
  have hswap (F : H → L → E → I → I → ℂ) :
      (∑ h, ∑ i, ∑ e, ∑ a, ∑ b, F h i e a b) =
        ∑ a, ∑ b, ∑ h, ∑ i, ∑ e, F h i e a b := by
    have swap (G : H → L → E → I → ℂ) :
        (∑ h, ∑ i, ∑ e, ∑ a, G h i e a) = ∑ a, ∑ h, ∑ i, ∑ e, G h i e a := by
      conv_lhs =>
        enter [2, h, 2, i]
        rw [Finset.sum_comm]
      conv_lhs =>
        enter [2, h]
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
    rw [swap (fun h i e a => ∑ b, F h i e a b)]
    exact Finset.sum_congr rfl (fun a _ => swap (fun h i e b => F h i e a b))
  rw [hswap]
  simp only [← Finset.mul_sum, hK, mul_ite, mul_one, mul_zero, ketMass]
  apply Finset.sum_congr rfl
  intro a _
  simp


/-- Observation at a native cut. The predecoder columns are allowed to
come from a dependent instrument; their labels can be bundled into H.
The complete stacked coefficients are those of the same decoder on those
columns, not the coefficients of a second recovery run on the state. -/
theorem complete_cut_decodes [Fintype L] [Fintype E] [Fintype H]
    {I : Type} [Fintype I] [DecidableEq I]
    (D : P →ₗ[ℂ] (L × E → ℂ)) (ψ : L → ℂ)
    (hψ : ketMass ψ = 1) (k : L) (hk : ψ k ≠ 0)
    (S : H → Set P) (w : H → P)
    (hS : ∀ h u, u ∈ S h → ∃ c : ℂ, ∀ i j,
      reduced (D u) i j = c * (ψ i * conj (ψ j)))
    (hw : ∀ h, w h ∈ Submodule.span ℂ (S h))
    (K : H → L × E → I → ℂ)
    (hK : ∀ a b, (∑ h, ∑ i, ∑ e, K h (i, e) a * conj (K h (i, e) b)) =
      if a = b then 1 else 0)
    (v : I → ℂ) (hv : ketMass v = 1)
    (hstack : ∀ h, D (w h) = fun x => ∑ a, K h x a * v a) (i j : L) :
    ∑ h, reduced (D (w h)) i j = ψ i * conj (ψ j) := by
  apply scheduled_span_decodes D ψ hψ k hk S w hS hw _ i j
  simp only [hstack]
  exact (summed_mass_of_complete_columns K hK v).trans hv

end

end FTQCLean.Location.DecodedCutSpan
