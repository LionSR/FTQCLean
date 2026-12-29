/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.ProductSlice

/-!
# Logical translation symmetry of phase noise

A distribution on phase faults may be invariant under addition of a
fixed logical phase, after quotienting by stabilizers. Then no function
of the ideal syndrome can predict the sign of a conjugate logical with
any advantage. Pairing is one way to certify this distributional
symmetry. A coupling need not be directly accessible to the decoder.
-/

open Finset Matrix

namespace CSSCode

variable {V W X : Type*} [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
  {C : CSSCode V} {B : CSSCode W} {ρ : Finset V → ℝ} {z : V → F2}

/-- Translation by `z` preserves the noise law on phase cosets. -/
structure HidesPhase (C : CSSCode V) (ρ : Finset V → ℝ) (z : V → F2) : Prop where
  logical : z ∈ C.C_X.dual
  nontrivial : z ∉ C.C_Z
  invariant : ∀ f : (V → F2) → ℝ, (∀ u v, u + v ∈ C.C_Z → f u = f v) →
    ∑ D, ρ D * f (F2.indicator D) = ∑ D, ρ D * f (F2.indicator D + z)

namespace HidesPhase

theorem expectation {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Finset V)
    (f : Finset V → ℝ) :
    ∑ D, (∑ a with E a = D, w a) * f D = ∑ a, w a * f (E a) := by
  rw [← sum_fiberwise univ E (fun a => w a * f (E a))]
  refine sum_congr rfl fun D _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun a ha => by rw [(mem_filter.mp ha).2]

/-- Pairing equal-mass samples modulo the phase checks suffices. -/
theorem of_pairs {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (E : Ω → Finset V) (τ : Equiv.Perm Ω)
    (hw : ∀ a, w (τ a) = w a) (hl : z ∈ C.C_X.dual) (hn : z ∉ C.C_Z)
    (he : ∀ a, F2.indicator (E (τ a)) + (F2.indicator (E a) + z) ∈ C.C_Z) :
    C.HidesPhase (fun D => ∑ a with E a = D, w a) z := by
  refine ⟨hl, hn, fun f hf => ?_⟩
  rw [expectation w E (fun D => f (F2.indicator D)),
    expectation w E (fun D => f (F2.indicator D + z)),
    ← Equiv.sum_comp τ (fun a => w a * f (F2.indicator (E a)))]
  exact sum_congr rfl fun a _ => by rw [hw, hf _ _ (he a)]

/-- Transfer the symmetry to another code along an embedding of the
sites that preserves the action of phases modulo stabilizers. -/
theorem push (h : C.HidesPhase ρ z) (e : V ↪ W) (ι : (V → F2) → W → F2)
    (he : ∀ D, ι (F2.indicator D) = F2.indicator (D.map e))
    (ha : ∀ u v, ι (u + v) = ι u + ι v)
    (hs : ∀ u ∈ C.C_Z, ι u ∈ B.C_Z) (hl : ι z ∈ B.C_X.dual) (hn : ι z ∉ B.C_Z) :
    B.HidesPhase (ProductSlice.push e ρ) (ι z) := by
  refine ⟨hl, hn, fun f hf => ?_⟩
  unfold ProductSlice.push
  rw [expectation ρ (fun D => D.map e) (fun T => f (F2.indicator T)),
    expectation ρ (fun D => D.map e) (fun T => f (F2.indicator T + ι z))]
  have hh := h.invariant (fun u => f (ι u))
    (fun u v hu => hf _ _ (by rw [← ha]; exact hs _ hu))
  simpa only [ha, he] using hh

/-- Every score whose two logical alternatives add to at most one has
expectation at most a half. -/
theorem average_le (h : C.HidesPhase ρ z) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1)
    (f : (V → F2) → ℝ) (hf : ∀ u v, u + v ∈ C.C_Z → f u = f v)
    (hb : ∀ u, f u + f (u + z) ≤ 1) :
    ∑ D, ρ D * f (F2.indicator D) ≤ 1 / 2 := by
  have hh : ∑ D, ρ D * (f (F2.indicator D) + f (F2.indicator D + z)) ≤ ∑ D, ρ D :=
    sum_le_sum fun D _ => mul_le_of_le_one_right (hn D) (hb _)
  simp only [mul_add, sum_add_distrib, ← h.invariant f hf, ht] at hh
  linarith

theorem conjugate (h : C.HidesPhase ρ z) : ∃ x ∈ C.C_Z.dual, x ⬝ᵥ z = 1 := by
  by_contra! he
  refine h.nontrivial ?_
  rw [← LinearCode.dual_dual C.C_Z, LinearCode.mem_dual]
  exact fun x hx => by_contra fun hn => he x hx (F2.eq_one_of_ne_zero hn)

variable {H : Matrix X V F2}

omit [DecidableEq V] in
private theorem syndrome_eq (hH : LinearCode.ofGenerator H ≤ C.C_X)
    {u v : V → F2} (h : u + v ∈ C.C_Z) : H *ᵥ u = H *ᵥ v := by
  have hz := LinearCode.dual_anti hH (C.C_Z_le_C_X_dual h)
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, mulVec_add] at hz
  exact (add_eq_zero_iff_eq_neg.mp hz).trans (funext fun _ => F2.neg_eq _)

/-- Even for a predictor tailored to the entire law, the conjugate
logical sign is a fair bit given the syndrome. -/
theorem predict (h : C.HidesPhase ρ z) (ht : ∑ D, ρ D = 1)
    (hH : LinearCode.ofGenerator H ≤ C.C_X) {x : V → F2} (hx : x ∈ C.C_Z.dual)
    (hxz : x ⬝ᵥ z = 1) (δ : (X → F2) → F2) :
    ∑ D with δ (H *ᵥ F2.indicator D) ≠ F2.indicator D ⬝ᵥ x, ρ D = 1 / 2 := by
  let f (u : V → F2) : ℝ := if δ (H *ᵥ u) ≠ u ⬝ᵥ x then 1 else 0
  have hf (u v : V → F2) (hu : u + v ∈ C.C_Z) : f u = f v := by
    have he := LinearCode.mem_dual.mp hx _ hu
    rw [add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at he
    unfold f
    rw [he, syndrome_eq hH hu]
  have hz := LinearCode.dual_anti hH h.logical
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hz
  have hc (u : V → F2) : f u + f (u + z) = 1 := by
    unfold f
    rw [mulVec_add, hz, add_zero, add_dotProduct, dotProduct_comm z, hxz]
    rcases F2.eq_zero_or_eq_one (δ (H *ᵥ u)) with hδ | hδ <;>
      rcases F2.eq_zero_or_eq_one (u ⬝ᵥ x) with hu | hu <;> simp [hδ, hu, F2.add_self]
  have he : ∑ D, ρ D * (f (F2.indicator D) + f (F2.indicator D + z)) = 1 := by
    simp only [hc, mul_one, ht]
  simp only [mul_add, sum_add_distrib, ← h.invariant f hf] at he
  have hh : ∑ D, ρ D * f (F2.indicator D) = 1 / 2 := by linarith
  simpa only [f, mul_ite, mul_one, mul_zero, sum_filter] using hh

/-- Any phase correction, consistent or otherwise, fails modulo
stabilizers with probability at least one half. -/
theorem failure [Fintype X] (h : C.HidesPhase ρ z) (hn : ∀ D, 0 ≤ ρ D) (ht : ∑ D, ρ D = 1)
    (hH : LinearCode.ofGenerator H ≤ C.C_X) (dec : Decoder (C.zDistProblem H)) :
    1 / 2 ≤ ∑ D with (C.zDistProblem H).L *ᵥ dec.residualOfSet D ≠ 0, ρ D := by
  obtain ⟨x, hx, hxz⟩ := h.conjugate
  rw [← h.predict ht hH hx hxz (fun s => dec.decode s ⬝ᵥ x)]
  refine sum_le_sum_of_subset_of_nonneg ?_ (fun D _ _ => hn D)
  intro D hD
  refine mem_filter.mpr ⟨mem_univ _, fun hs => (mem_filter.mp hD).2 ?_⟩
  have he := LinearCode.mem_dual.mp hx _ ((C.zDistProblem_L_mulVec_eq_zero_iff H _).mp hs)
  rw [Decoder.residualOfSet, add_dotProduct, add_eq_zero_iff_eq_neg, F2.neg_eq] at he
  exact he.symm

end HidesPhase

end CSSCode
