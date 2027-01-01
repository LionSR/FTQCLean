/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Locality.LocalCommutant
import FTQCLean.Stabilizer.ErrorStructure.Barriers.SyndromeWalk
import FTQCLean.Stabilizer.Hilbert.PauliBridge
import FTQCLean.Stabilizer.Hilbert.SyndromeBand

/-!
# Transporting a logical action along syndrome walks

A Pauli commuting with all checks and the closed walks based at `s`
extends from that sector to an operator commuting with all compressed
errors of the permitted weight. Transport its sign along any route from
`s`, setting the action to zero outside the connected component.
The loop condition is exactly what makes the sign independent of the route.

Compare the full logical subsystem construction of Wei, Han, Li and Liu,
arXiv:2609.40220, Lemma 20, for the low-energy window of a qutrit code.
-/

open Matrix Finset

namespace Pauli

variable {ι κ : Type*} [Fintype ι] {G : κ → Pauli ι} {A : Finset (κ → F2)}
    {q : ℕ} {s : κ → F2} {P : Pauli ι}

private theorem exists_route_sign (hP : P.toSymp ∈ Symp.dual (loopSpace G A q s)) :
    ∃ a : (κ → F2) → ℂ, a s = 1 ∧
      ∀ t ∈ A, ∀ E : Pauli ι, E.weight ≤ q → t + syndrome G E ∈ A →
        a (t + syndrome G E) = a t * phaseChar (F2.toPhase (Symp.form E.toSymp P.toSymp)) := by
  classical
  let a (t : κ → F2) : ℂ :=
    if h : ∃ E, SyndromeWalk G A q s E t then
      phaseChar (F2.toPhase (Symp.form h.choose.toSymp P.toSymp)) else 0
  have ha {t E} (h : SyndromeWalk G A q s E t) :
      a t = phaseChar (F2.toPhase (Symp.form E.toSymp P.toSymp)) := by
    have he : ∃ E, SyndromeWalk G A q s E t := ⟨E, h⟩
    have hf := Symp.mem_dual.1 hP _ (h.loop he.choose_spec).mem_loopSpace
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_inv, map_add, map_neg, LinearMap.add_apply,
      LinearMap.neg_apply, neg_add_eq_zero] at hf
    dsimp only [a]
    rw [dite_eq_left he, hf]
  refine ⟨a, ?_, ?_⟩
  · rw [ha SyndromeWalk.refl]
    simp
  · intro t ht E hE he
    by_cases hh : ∃ F, SyndromeWalk G A q s F t
    · obtain ⟨F, hF⟩ := hh
      rw [ha (hF.step ht E hE he), ha hF, GenPauli.toSymp_mul, map_add, LinearMap.add_apply,
        map_add, AddChar.map_add_eq_mul, mul_comm]
    · have hn : ¬∃ F, SyndromeWalk G A q s F (t + syndrome G E) := by
        rintro ⟨F, hF⟩
        exact hh ⟨_, hF.trans (SyndromeWalk.single ht hE he).reverse⟩
      dsimp only [a]
      rw [dite_eq_right hn, dite_eq_right hh, zero_mul]

variable [DecidableEq ι]

theorem mem_localCommutant_iff {Q : QCode (ι → F2)} {B : Matrix (ι → F2) (ι → F2) ℂ} :
    B ∈ Q.localCommutant q ↔
      ∀ E : Pauli ι, E.weight ≤ q → Commute B (Q.projMatrix * toMatrix E * Q.projMatrix) := by
  constructor
  · exact fun h E he => h _ ((opWeight_toMatrix _).trans_le he)
  · intro h F hF
    have hh := mem_siteErrors_of_opWeight_le hF
    clear hF
    rw [← span_toMatrix_weight_le] at hh
    induction hh using Submodule.span_induction with
    | mem _ hm =>
      obtain ⟨E, hE, rfl⟩ := hm
      exact h E hE
    | zero => simp
    | add _ _ _ _ hx hy =>
      rw [Matrix.mul_add, Matrix.add_mul]
      exact hx.add_right hy
    | smul c _ _ hx =>
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact hx.smul_right c

variable [Finite κ]

/-- **Extension from one sector.** The resulting action is defined on
the entire ambient space. Its compression to the chosen sector agrees
with the initial Pauli, even on inputs mixing several sectors. -/
theorem exists_loop_action (hH : ∀ i, (G i).IsHermitian)
    (hc : ∀ i j, Commute (G i) (G j)) (hp : syndrome G P = 0)
    (hP : P.toSymp ∈ Symp.dual (loopSpace G A q s)) :
    ∃ B ∈ (syndromeBand G A).localCommutant q,
      (syndromeSpace G s).projMatrix * B = toMatrix P * (syndromeSpace G s).projMatrix := by
  classical
  let := Fintype.ofFinite κ
  obtain ⟨a, h1, ha⟩ := exists_route_sign hP
  let B := ∑ t, a t • (toMatrix P * (syndromeSpace G t).projMatrix)
  have hb {t : κ → F2} {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G t) :
      B *ᵥ v = a t • (toMatrix P *ᵥ v) := by
    unfold B
    rw [sum_mulVec, sum_eq_single_of_mem t (mem_univ t)]
    · rw [Matrix.smul_mulVec, ← mulVec_mulVec, Submodule.projMatrix_mulVec_of_mem _ hv]
    · intro u _ hu
      rw [Matrix.smul_mulVec, ← mulVec_mulVec, projMatrix_syndromeSpace_mulVec hH hu hv,
        mulVec_zero, smul_zero]
  have hm {t : κ → F2} {v : (ι → F2) → ℂ} (hv : v ∈ syndromeSpace G t) :
      toMatrix P *ᵥ v ∈ syndromeSpace G t := by
    simpa only [hp, add_zero] using toMatrix_mulVec_mem_syndromeSpace P hv
  refine ⟨B, mem_localCommutant_iff.2 ?_, ?_⟩
  · intro E hE
    apply ext_syndromeSpace hH hc
    intro t v hv
    simp only [← mulVec_mulVec, hb hv, mulVec_smul, projMatrix_syndromeBand_mulVec hH A hv,
      projMatrix_syndromeBand_mulVec hH A (hm hv)]
    by_cases ht : t ∈ A
    · simp only [ite_eq_left ht, projMatrix_syndromeBand_mulVec hH A
        (toMatrix_mulVec_mem_syndromeSpace E hv), projMatrix_syndromeBand_mulVec hH A
        (toMatrix_mulVec_mem_syndromeSpace E (hm hv))]
      split_ifs with he
      · rw [hb (toMatrix_mulVec_mem_syndromeSpace E hv), ha t ht E hE he,
          mulVec_mulVec, mulVec_mulVec, GenPauli.toMatrix_mul_comm phaseChar E P,
          Matrix.smul_mulVec, smul_smul]
      · rw [mulVec_zero, smul_zero]
    · simp [ht]
  · apply ext_syndromeSpace hH hc
    intro t v hv
    rw [← mulVec_mulVec, hb hv, mulVec_smul, ← mulVec_mulVec]
    by_cases ht : s = t
    · subst t
      rw [h1, one_smul, Submodule.projMatrix_mulVec_of_mem _ (hm hv),
        Submodule.projMatrix_mulVec_of_mem _ hv]
    · rw [projMatrix_syndromeSpace_mulVec hH ht (hm hv), projMatrix_syndromeSpace_mulVec hH ht hv,
        smul_zero, mulVec_zero]

end Pauli
