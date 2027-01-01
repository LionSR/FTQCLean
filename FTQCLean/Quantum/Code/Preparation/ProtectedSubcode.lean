/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Quantum.Code.Preparation.NoiseConverse
import FTQCLean.Quantum.Code.Enumerators.Singleton
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Extracting an ordinary code from protected actions

Inside a nonzero code, choose a smallest nonzero subspace invariant
under the local commutant. Every local error compressed to this subspace
commutes with the restricted actions, so any one of its eigenspaces
already fills the subspace. This is the finite-dimensional Schur lemma
argument applied simultaneously to all local errors, including
non-Hermitian ones.
-/

open Matrix Module

namespace QCode

variable {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    {Q : QCode (ι → X)} {q e K : ℕ}

/-- A protected dimension has a concrete code witness, which can be
chosen invariant under all actions in the local commutant. -/
theorem Protects.exists_subcode (h : Q.Protects q K) (hn : Q ≠ ⊥) :
    ∃ V ≤ Q, K ≤ finrank ℂ V ∧ V.DistGE (q + 1) ∧
      ∀ B ∈ Q.localCommutant q, ∀ v ∈ V, B *ᵥ v ∈ V := by
  classical
  let stable (V : QCode (ι → X)) :=
    ∀ B ∈ Q.localCommutant q, ∀ v ∈ V, B *ᵥ v ∈ V
  let p (n : ℕ) := ∃ V ≤ Q, V ≠ ⊥ ∧ stable V ∧ finrank ℂ V = n
  have hp : ∃ n, p n :=
    ⟨_, Q, le_rfl, hn, fun _ hb _ hv => mulVec_mem_of_mem_localCommutant hb hv, rfl⟩
  obtain ⟨V, hv, hne, hs, hd⟩ := Nat.find_spec hp
  have hmin (W : QCode (ι → X)) (hle : W ≤ V) (hw : W ≠ ⊥) (hi : stable W) : W = V := by
    refine Submodule.eq_of_le_of_finrank_eq hle (le_antisymm (Submodule.finrank_mono hle) ?_)
    rw [hd]
    exact Nat.find_min' hp ⟨W, hle.trans hv, hw, hi, rfl⟩
  refine ⟨V, hv, h.dim V hv hne hs, distGE_iff_opWeight.2 ?_, hs⟩
  intro E he
  let M := V.projMatrix * E
  have hm (v : (ι → X) → ℂ) : M *ᵥ v ∈ V := by
    rw [show M = _ from rfl, ← mulVec_mulVec]
    exact V.projMatrix_mulVec_mem _
  have hc (B) (hb : B ∈ Q.localCommutant q) (v) (hV : v ∈ V) :
      M *ᵥ (B *ᵥ v) = B *ᵥ (M *ᵥ v) := by
    refine eq_of_forall_star_dotProduct_eq (hm _) (hs B hb _ (hm _)) fun u hu => ?_
    have ht := conjTranspose_mem_localCommutant hb
    simp only [M, ← mulVec_mulVec, V.star_dotProduct_projMatrix_mulVec hu,
      Matrix.star_dotProduct_mulVec B u, V.star_dotProduct_projMatrix_mulVec (hs _ ht u hu)]
    exact move_local hb (hv hu) (hv hV) (mem_siteErrors_of_opWeight_le (Nat.le_of_lt_succ he))
  let f : End ℂ V := M.mulVecLin.restrict fun v _ => hm v
  have : Nontrivial V := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨c, hμ⟩ := End.exists_eigenvalue f
  obtain ⟨v, hvec⟩ := hμ.exists_hasEigenvector
  let W := V ⊓ End.eigenspace M.mulVecLin c
  have hw (u : (ι → X) → ℂ) : u ∈ W ↔ u ∈ V ∧ M *ᵥ u = c • u :=
    and_congr_right' End.mem_eigenspace_iff
  have hW : W ≠ ⊥ := by
    have hmem := (hw v).2 ⟨v.property, congrArg Subtype.val hvec.apply_eq_smul⟩
    intro hz
    rw [hz, Submodule.mem_bot] at hmem
    exact hvec.2 (Subtype.ext hmem)
  have hi : stable W := by
    intro B hb u hu
    obtain ⟨hu, heq⟩ := (hw u).1 hu
    exact (hw _).2 ⟨hs B hb u hu, by rw [hc B hb u hu, heq, mulVec_smul]⟩
  have heq := hmin W inf_le_left hW hi
  exact mem_detectable_iff_forall_projMatrix_mulVec.2 fun u hu =>
    ⟨c, ((hw u).1 (heq.symm ▸ hu)).2⟩

/-- Protection of the whole dimension is equivalent to ordinary distance. -/
theorem protects_full_iff :
    Q.Protects q (finrank ℂ Q) ↔ Q.DistGE (q + 1) := by
  refine ⟨fun h => ?_, DistGE.protects⟩
  by_cases hn : Q = ⊥
  · rw [hn, distGE_iff_opWeight]
    intro E _
    rw [mem_detectable_iff_projMatrix]
    exact ⟨0, by simp⟩
  obtain ⟨V, hv, hk, hd, _⟩ := h.exists_subcode hn
  rwa [← Submodule.eq_of_le_of_finrank_eq hv (le_antisymm (Submodule.finrank_mono hv) hk)]

/-- Full-dimensional protection in a coherent error ball is equivalent
to a distance condition on the underlying local ground space. -/
theorem LocalGroundSpace.protects_full_noiseBall_iff (h : Q.LocalGroundSpace (2 * e + q))
    (hq : 0 < q) :
    (Q.noiseBall e).Protects q (finrank ℂ Q) ↔ Q.DistGE (2 * e + q + 1) := by
  rw [h.protects_noiseBall_iff hq, protects_full_iff]

theorem Protects.two_mul_add_one_le_card (h : Q.Protects q K) (hn : Q ≠ ⊥) (hk : 2 ≤ K) :
    2 * q + 1 ≤ Fintype.card ι := by
  obtain ⟨_, _, hv, hd, _⟩ := h.exists_subcode hn
  exact two_mul_add_one_le_card_of_distGE (hk.trans hv) hd

/-- **Sharp feasibility criterion.** On the same sites and alphabet,
a protected space with a nonzero radius-`e` interior exists exactly
when there is an ordinary quantum code with the indicated parameters.
The interior need only contain a single nonzero vector. -/
theorem exists_protected_interior_iff (hq : 0 < q) (hk : 0 < K) :
    (∃ N : QCode (ι → X), N.Protects q K ∧ N.noiseInterior e ≠ ⊥) ↔
      ∃ Q : QCode (ι → X), K ≤ finrank ℂ Q ∧ Q.DistGE (2 * e + q + 1) := by
  constructor
  · rintro ⟨N, hp, hne⟩
    obtain ⟨Q, _, hd, hdist, _⟩ := (hp.noiseInterior hq).exists_subcode hne
    exact ⟨Q, hd, hdist⟩
  · rintro ⟨Q, hd, hdist⟩
    have h := hdist.protects.noiseBall
    refine ⟨Q.noiseBall e, ⟨h.commute, fun V hv hn hi => hd.trans (h.dim V hv hn hi)⟩, ?_⟩
    intro hbot
    have hz : Q = ⊥ := eq_bot_iff.2 ((Q.le_noiseInterior_noiseBall e).trans hbot.le)
    exact (hk.trans_le hd).ne' (Submodule.finrank_eq_zero.2 hz)

end QCode
