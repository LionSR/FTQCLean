/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.CheckCost.LatinSquare.SquareRootUpper
import FTQCLean.Stabilizer.ErrorStructure.Erasure.DropFixed

/-!
# The optimal premium depends only on the payload

At every length above a finite threshold the minimum work is
`n + 2k + premium k`. The optimization defining `premium` can
itself be restricted to one length at most `k + O(√k)`. This is
also a compression result for every feasible witness.
-/

open Finset

namespace StabCode.Work

variable {n k G e R : ℕ}

/-- Minimum excess over `n + 2k`, optimizing over all lengths. -/
noncomputable def premium (k : ℕ) :=
  sInf {e : ℕ | ∃ n, Work n k 3 (n + 2 * k + e)}

theorem Fits.premium_le (h : Fits k R e) : premium k ≤ e := by
  obtain ⟨n, _, hn⟩ := h
  exact Nat.sInf_le ⟨n, hn⟩

theorem premium_upper (k : ℕ) : premium k ≤
    min (13 * k.sqrt + 26) (9 * k.sqrt + 13 * (2 * k.sqrt).sqrt + 41) :=
  le_min (Fits.one k).premium_le (Fits.two k).premium_le

theorem lower (h : Work n k 3 G) : n + 2 * k + premium k ≤ G := by
  have hw : n + 2 * k ≤ G := by
    obtain ⟨S, M, hm, hd, hk, hg⟩ := h
    have hh := hm.isGeneratedBy.linear_charge hd
    rw [Fintype.card_fin] at hh
    omega
  have : premium k ≤ G - (n + 2 * k) :=
    Nat.sInf_le ⟨n, h.mono le_rfl (by omega)⟩
  omega

/-- Compress a witness to `k + 2e` sites and then pad to any
longer length. The original length is arbitrary. -/
theorem transfer (h : Work n k 3 (n + 2 * k + e)) {m : ℕ} (hm : k + 2 * e ≤ m) :
    Work m k 3 (m + 2 * k + e) := by
  apply Fits.at_length (R := 2 * e) _ hm
  obtain ⟨S, M, hb, hd, hk, hg⟩ := h
  have hw := (hb.isGeneratedBy.premium hd (e := e) hk (by rwa [Fintype.card_fin])).2
  rw [Fintype.card_fin] at hw
  obtain ⟨W, hW, he⟩ := hb.isGeneratedBy.drop_singles hd (le_refl _)
  rw [Fintype.card_fin] at hW
  exact ⟨_, by omega, hW.mono hk (by omega)⟩

theorem optimum (k : ℕ) : Work (k + 2 * premium k) k 3
    (k + 2 * premium k + 2 * k + premium k) := by
  obtain ⟨n, _, h⟩ := Fits.one k
  obtain ⟨s, hs⟩ : ∃ s, Work s k 3 (s + 2 * k + premium k) :=
    Nat.sInf_mem (s := {e | ∃ m, Work m k 3 (m + 2 * k + e)}) ⟨_, n, h⟩
  exact hs.transfer le_rfl

/-- **Exact optimum at all sufficiently long lengths.** -/
theorem iff_of_length (hn : k + 2 * premium k ≤ n) :
    Work n k 3 G ↔ n + 2 * k + premium k ≤ G :=
  ⟨lower, fun h => ((optimum k).transfer hn).mono le_rfl h⟩

/-- **Square-root lower bound.** This includes degenerate codes. -/
theorem premium_lower (k : ℕ) : 3 * k ≤ premium k * (2 * premium k + 1) := by
  obtain ⟨S, M, hb, hd, hk, hg⟩ := optimum k
  exact (hb.isGeneratedBy.premium hd hk (by rwa [Fintype.card_fin])).1

/-- The universal premium vanishes precisely for an empty payload. -/
theorem premium_zero_iff (k : ℕ) : premium k = 0 ↔ k = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hh := premium_lower k
    rw [h, zero_mul] at hh
    omega
  rintro rfl
  exact Nat.eq_zero_of_le_zero (Fits.premium_le (R := 1) ⟨1, le_rfl, fixed 3⟩)

/-- Every optimal presentation has a core of at most `k + 2e`
sites touched more than once. -/
theorem stability {S : StabCode (Fin n)} {κ : Type*} [Fintype κ]
    {M : κ → Pauli (Fin n)} (hm : S.IsGeneratedBy M) (hd : S.DistGE 3)
    (hk : k ≤ S.numLogical) (hw : ∑ j, (M j).weight ≤ n + 2 * k + premium k) :
    n ≤ k + 2 * premium k + #(singles M) ∧
    ∀ i, (∃ t, Symp.Checks.letter (i, t) ∈ S.hat) ↔ i ∈ singles M := by
  have hl := (hm.premium hd (e := premium k) hk (by rwa [Fintype.card_fin])).2
  rw [Fintype.card_fin] at hl
  refine ⟨hl, fun i => ⟨fun hi => ?_, fun hi => hm.fixed_of_once hd (mem_filter.mp hi).2⟩⟩
  obtain ⟨W, hW, he⟩ := hm.drop_fixed hd {i} (by simpa using hi)
  rw [sum_singleton] at he
  rw [Fintype.card_fin, card_singleton] at hW
  have := (hW.mono hk le_rfl).lower
  exact mem_filter.mpr ⟨mem_univ _, by omega⟩

end StabCode.Work
