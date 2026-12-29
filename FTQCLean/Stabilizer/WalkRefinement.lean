/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.SyndromeWalk

/-!
# Refining a syndrome walk

An error of weight at most `2*r + p` can be simulated by steps of
weight `p ≥ 1` if the radius-`r` Pauli neighborhoods of its endpoints
are available. Use one central jump and approach it from both ends.
This geometric statement does not use a bound on check degrees.
-/

open Finset

namespace GenPauli

/-- Factor an error exactly, keeping its phase, for unequal budgets. -/
theorem exists_mul_of_weight_le_add {ι K A : Type*} [Fintype ι] [CommRing K]
    [DecidableEq K] [AddCommGroup A] {φ : K →+ A} {E : GenPauli ι φ} {p q : ℕ}
    (h : E.weight ≤ p + q) :
    ∃ P Q : GenPauli ι φ, P.weight ≤ p ∧ Q.weight ≤ q ∧ P * Q = E := by
  classical
  obtain ⟨I, hi, hc⟩ := exists_subset_card_eq (min_le_right q E.support.card)
  let Q : GenPauli ι φ := ofSymp (Symp.restrict (I : Set ι) E.toSymp)
  refine ⟨E * Q⁻¹, Q, ?_, ?_, inv_mul_cancel_right _ _⟩
  · rw [weight_eq_card_support]
    refine (card_le_card (t := E.support \ I) ?_).trans ?_
    · intro i h'
      rw [support_def, toSymp_mul, toSymp_inv, show Q = _ from rfl, toSymp_ofSymp,
        Symp.mem_support] at h'
      by_cases hii : i ∈ I
      · simp [hii] at h'
      · exact mem_sdiff.2 ⟨by simpa [support_def, hii] using h', hii⟩
    · rw [card_sdiff_of_subset hi, hc]
      rw [weight_eq_card_support] at h
      omega
  · rw [weight_def, show Q = _ from rfl, toSymp_ofSymp, Symp.weight]
    exact (card_le_card (Symp.mem_supported_iff.1
      (Symp.restrict_mem_supported (I : Set ι) E.toSymp))).trans (hc.le.trans (min_le_left _ _))

end GenPauli

namespace Pauli

variable {ι κ : Type*} [Fintype ι] {G : κ → Pauli ι} {A B : Finset (κ → F2)}
    {p q r : ℕ} {s t u : κ → F2} {E P : Pauli ι}

/-- All syndromes within `r` Pauli errors of `s` are in `A`. -/
def ContainsBall (G : κ → Pauli ι) (A : Finset (κ → F2)) (s : κ → F2) (r : ℕ) : Prop :=
  ∀ E : Pauli ι, E.weight ≤ r → s + syndrome G E ∈ A

theorem ContainsBall.mem (h : ContainsBall G A s r) : s ∈ A := by
  simpa only [syndrome_one, add_zero] using h 1 (by simp)

namespace SyndromeWalk

/-- Approach any point in a full Pauli ball by single-site steps. -/
theorem of_ball (hp : 0 < p) (h : ContainsBall G A s r) (he : E.weight ≤ r) :
    SyndromeWalk G A p s E (s + syndrome G E) := by
  induction r generalizing E with
  | zero => exact single h.mem (he.trans (Nat.zero_le _)) (h E he)
  | succ r ih =>
    obtain ⟨F, H, hf, hh, rfl⟩ := GenPauli.exists_mul_of_weight_le_add
      (p := 1) (q := r) (E := E) (by omega)
    have h' : ContainsBall G A s r := fun P hP => h P (Nat.le_succ_of_le hP)
    have hn := h (F * H) he
    rw [syndrome_mul, add_comm (syndrome G F), ← add_assoc] at hn ⊢
    exact (ih h' hh).step (h' H hh) F (hf.trans hp) hn

/-- Simulate a long jump by one central step and two shorter walks
from the endpoints. Each intermediate point is within `r` of an endpoint. -/
theorem bridge (hp : 0 < p) (hs : ContainsBall G A s r) (ht : ContainsBall G A t r)
    (he : E.weight ≤ 2 * r + p) (heq : s + syndrome G E = t) :
    SyndromeWalk G A p s E t := by
  obtain ⟨F, H, hf, hh, rfl⟩ := GenPauli.exists_mul_of_weight_le_add
    (p := r) (q := p + r) (E := E) (by omega)
  obtain ⟨D, R, hd, hr, rfl⟩ := GenPauli.exists_mul_of_weight_le_add hh
  have hlink : s + syndrome G R + syndrome G D = t + syndrome G F⁻¹ := by
    rw [← heq, syndrome_mul, syndrome_mul, syndrome_inv,
      add_comm (syndrome G F), ← add_assoc, F2.vec_add_add_cancel, add_comm (syndrome G D),
      add_assoc]
  have hback := of_ball hp ht ((GenPauli.weight_inv F).trans_le hf)
  have hh := (of_ball hp hs hr).step (hs R hr) D hd
    (hlink.symm ▸ ht F⁻¹ ((GenPauli.weight_inv F).trans_le hf))
  rw [hlink] at hh
  simpa only [inv_inv] using hh.trans hback.reverse

/-- Translate a walk to start at zero and refine its step size.
Only the Pauli neighborhoods of reachable endpoints are needed. -/
theorem refine_to_zero (h : SyndromeWalk G A q s P t) (hp : 0 < p) (hq : q ≤ 2 * r + p)
    (hb : ∀ u ∈ A, ∀ F, SyndromeWalk G A q s F u → ContainsBall G B (s + u) r) :
    SyndromeWalk G B p 0 P (s + t) := by
  induction h with
  | refl => rw [F2.vec_add_self]; exact refl
  | @step F u h hu E hE he ih =>
    exact ih.trans (bridge hp (hb u hu F h) (hb _ he _ (h.step hu E hE he))
      (hE.trans hq) (add_assoc _ _ _))

/-- The binary loop space is constant throughout a connected component. -/
theorem loopSpace_eq (h : SyndromeWalk G A q s P t) :
    loopSpace G A q s = loopSpace G A q t := by
  have aux {s t : κ → F2} {P : Pauli ι} (h : SyndromeWalk G A q s P t) :
      loopSpace G A q s ≤ loopSpace G A q t := by
    rintro _ ⟨F, hF, rfl⟩
    have hh := ((h.reverse.trans hF).trans h).mem_loopSpace
    simpa only [GenPauli.toSymp_mul, GenPauli.toSymp_inv, add_left_comm P.toSymp,
      add_neg_cancel, add_zero] using hh
  exact le_antisymm (aux h) (aux h.reverse)

end SyndromeWalk

/-- A common center for the component of `s` can be chosen anywhere
in that component. This allows a radius bound in place of a diameter. -/
theorem loopSpace_le_of_cover (h : SyndromeWalk G A q s P t) (hp : 0 < p)
    (hq : q ≤ 2 * r + p)
    (hb : ∀ u ∈ A, ∀ F, SyndromeWalk G A q t F u → ContainsBall G B (t + u) r) :
    loopSpace G A q s ≤ loopSpace G B p 0 := by
  rw [h.loopSpace_eq]
  intro v hv
  obtain ⟨E, he, rfl⟩ := mem_loopSpace.1 hv
  have hh := he.refine_to_zero hp hq hb
  rw [F2.vec_add_self] at hh
  exact hh.mem_loopSpace

end Pauli
