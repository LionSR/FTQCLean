/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.Incidence.SphereReadout
import FTQCLean.Stabilizer.CheckCost.Incidence.CheckBudget

/-!
# Support cost of distinguishing a Pauli layer

`ReadsLayer` captures the part of the argument common to codes
with a distance guarantee and to decoders that succeed on most
inputs. It is independent of the particular list used to measure
syndromes. The results here apply to all stabilizers.
-/

open Finset Symp Symp.Checks QHBCrude QCode.Sphere

namespace StabCode

variable {ι κ : Type*} [Fintype ι] {S : StabCode ι} {M : κ → Pauli ι} {t : ℕ} {ε C : ℝ}

/-- The syndromes distinguish a `1 - ε` fraction of the weight-`t`
Pauli errors on a set of `k` sites. -/
def ReadsLayer (S : StabCode ι) (t : ℕ) (ε : ℝ) : Prop :=
  ∃ (f : Fin S.numLogical ↪ ι) (A : Finset (Symp (Fin S.numLogical) F2)),
    A ⊆ sphere _ t ∧ (1 - ε) * w t S.numLogical ≤ (#A : ℝ) ∧
      ∀ v ∈ A, ∀ u ∈ A, embedSites f v - embedSites f u ∈ dual S.hat → v = u

/-- A distance guarantee suffices with zero exceptional mass. -/
theorem DistGE.readsLayer (hd : S.DistGE (2 * t + 1)) : S.ReadsLayer t 0 := by
  obtain ⟨f, hf⟩ := S.exists_free_embedding
  obtain ⟨M, hM⟩ := S.exists_isBasis
  refine ⟨f, sphere _ t, Subset.rfl, by simp [card_sphere], ?_⟩
  intro v hv u hu h
  have hi := injOn_ball (hM.isGeneratedBy.free_restriction hd f hf)
  refine hi (mem_sphere.mp hv).le (mem_sphere.mp hu).le ?_
  funext j
  have he := mem_dual.mp h _ (toSymp_mem_hat (hM.isGeneratedBy.mem j))
  rw [map_sub, form_embedSites, form_embedSites, sub_eq_zero] at he
  exact he

theorem ReadsLayer.injection (h : S.ReadsLayer t ε) (hM : S.IsGeneratedBy M) :
    ∃ (f : Fin S.numLogical ↪ ι) (A : Finset (Symp (Fin S.numLogical) F2)),
      A ⊆ sphere _ t ∧ (1 - ε) * w t S.numLogical ≤ (#A : ℝ) ∧
      Set.InjOn (readout (fun j => comap f (M j).toSymp)) A := by
  obtain ⟨f, A, ha, hs, hi⟩ := h
  refine ⟨f, A, ha, hs, ?_⟩
  intro v hv u hu he
  apply hi v hv u hu
  rw [hM.hat_eq, mem_dual_span, Set.forall_mem_range]
  intro j
  rw [map_sub, form_embedSites, form_embedSites, sub_eq_zero]
  exact congrFun he j

/-- The bare packing test, allowing arbitrary degeneracy and a
fraction of failures. -/
theorem ReadsLayer.packing (h : S.ReadsLayer t ε) :
    (1 - ε) * w t S.numLogical ≤ 2 ^ S.rank := by
  obtain ⟨M, hM⟩ := S.exists_isBasis
  obtain ⟨_, _, _, hs, hi⟩ := h.injection hM.isGeneratedBy
  have hc := card_le_card_of_injOn _ (fun _ _ => mem_univ _) hi
  rw [card_univ, Fintype.card_fun, Fintype.card_fin, ZMod.card] at hc
  exact hs.trans (by exact_mod_cast hc)

variable [Fintype κ]

/-- **Support converse.** The check count on the left is the
rank, even if the measured family has redundant generators. -/
theorem ReadsLayer.cost (h : S.ReadsLayer t ε) (hM : S.IsGeneratedBy M)
    (ht₀ : 0 < t) (ht : t ≤ S.numLogical) (he : ε < 1) (hr : 0 < S.rank)
    (hc : 0 < C) (hp : 0 < width S.numLogical t C) :
    S.rank * width S.numLogical t C * (1 - root S.numLogical t S.rank C ε) ≤
      4 * ((∑ j, (M j).weight : ℕ) : ℝ) := by
  obtain ⟨e, hb, hle⟩ := hM.exists_basis_embedding
  obtain ⟨f, _, ha, hs, hi⟩ := h.injection hb.isGeneratedBy
  have hh := partial_cost ht₀ (by simpa) ha hi he (by simpa using hs) (by simpa) hc
    (by simpa using hp)
  simp only [Fintype.card_fin] at hh
  refine hh.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ?_) (by norm_num))
  exact (sum_le_sum (fun j _ => weight_comap_le f (M (e j)).toSymp)).trans hle

/-- **Row concentration**, using the actual number of measured
checks, which may exceed the rank. -/
theorem ReadsLayer.deviation (h : S.ReadsLayer t ε) (hM : S.IsGeneratedBy M)
    (ht₀ : 0 < t) (ht : t ≤ S.numLogical) (he : ε < 1) (hr : 0 < Fintype.card κ)
    (hc : 0 < C) (hp : 0 < width S.numLogical t C) :
    ∑ j, |3 * (Fintype.card ι : ℝ) - 4 * (M j).weight| ≤
      Fintype.card κ * (width S.numLogical t C * root S.numLogical t (Fintype.card κ) C ε +
        (3 + C) * t + 3 * S.rank) := by
  obtain ⟨f, _, ha, hs, hi⟩ := h.injection hM
  let g := fun j => comap f (M j).toSymp
  have hh := partial_deviation ht₀ (by simpa) ha hi he (by simpa using hs) hr hc
    (by simpa using hp)
  simp only [Fintype.card_fin] at hh
  have hu (j : κ) : |3 * (Fintype.card ι : ℝ) - 4 * (M j).weight| ≤
      |3 * (S.numLogical : ℝ) - 4 * weight (g j)| + 3 * S.rank := by
    have hl : weight (g j) ≤ (M j).weight := weight_comap_le f (M j).toSymp
    have hv : (M j).weight + S.numLogical ≤ weight (g j) + Fintype.card ι := by
      have hh' := weight_add_card_le_comap f (M j).toSymp
      rw [Fintype.card_fin] at hh'
      exact hh'
    have hn := S.rank_add_numLogical
    rify at hl hv hn
    have ha' := le_abs_self (3 * (S.numLogical : ℝ) - 4 * weight (g j))
    have hb := neg_le_abs (3 * (S.numLogical : ℝ) - 4 * weight (g j))
    apply abs_le.mpr
    constructor <;> linarith
  refine (sum_le_sum (fun j _ => hu j)).trans ?_
  rw [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_add (Fintype.card κ : ℝ)]
  exact add_le_add_left hh _

/-- In particular these estimates apply to guaranteed correction
of all errors of weight at most `t`. -/
theorem IsGeneratedBy.sphere_cost (hM : S.IsGeneratedBy M) (hd : S.DistGE (2 * t + 1))
    (ht₀ : 0 < t) (ht : t ≤ S.numLogical) (hr : 0 < S.rank)
    (hc : 0 < C) (hp : 0 < width S.numLogical t C) :
    S.rank * width S.numLogical t C * (1 - root S.numLogical t S.rank C 0) ≤
      4 * ((∑ j, (M j).weight : ℕ) : ℝ) :=
  hd.readsLayer.cost hM ht₀ ht zero_lt_one hr hc hp

end StabCode
