/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.ParityChain

/-!
# Lower bounds on energy barriers by restriction, and the chain and grid codes

If the bits and checks of a code `G` embed into those of a code `H`, then every walk of `H`
restricts to a walk of `G` of no larger energy (`barrierLE_restrict`), so the energy barrier of
`H` is at least that of `G` (`barrier_le_barrier_of_restrict`), provided the restriction of every
nonzero codeword of `H` is nonzero.

The chain code `chain m` is the repetition code of length `m + 1` with the checks `{i, i + 1}`;
its distance is `m + 1` (`distance_chain`). The tensor product `chain m ⊗ chain m` is the Ising
model on the `(m+1) × (m+1)` grid; by Zhao's Lemma 11 (`min_distance_le_barrier_tensor`) its
energy barrier is at least `m + 1` (`le_barrier_grid`).
-/

open Finset

namespace EnergyBarrier

section Restrict

variable {α γ ι κ : Type*} [DecidableEq α] [Fintype γ] [DecidableEq γ]
  [Fintype ι] [Fintype κ]

/-- The bits of `γ` whose image lies in `S`. -/
def pull (φ : γ ↪ α) (S : Finset α) : Finset γ := univ.filter fun g => φ g ∈ S

omit [DecidableEq γ] [Fintype ι] [Fintype κ] in
@[simp] theorem mem_pull {φ : γ ↪ α} {S : Finset α} {g : γ} : g ∈ pull φ S ↔ φ g ∈ S := by
  simp [pull]

omit [Fintype ι] [Fintype κ] in
theorem card_map_inter (φ : γ ↪ α) (s : Finset γ) (S : Finset α) :
    ((s.map φ) ∩ S).card = (s ∩ pull φ S).card := by
  rw [← card_map φ]
  congr 1
  ext x
  simp only [mem_inter, mem_map, mem_pull]
  constructor
  · rintro ⟨⟨g, hg, rfl⟩, hx⟩
    exact ⟨g, ⟨hg, hx⟩, rfl⟩
  · rintro ⟨g, ⟨hg, hx⟩, rfl⟩
    exact ⟨⟨g, hg, rfl⟩, hx⟩

variable {H : ι → Finset α} {G : κ → Finset γ} {φ : γ ↪ α} {ψ : κ ↪ ι}

theorem energy_pull_le (hH : ∀ k, H (ψ k) = (G k).map φ) (S : Finset α) :
    energy G (pull φ S) ≤ energy H S := by
  unfold energy
  refine card_le_card_of_injOn ψ (fun k hk => ?_) (fun a _ b _ h => ψ.injective h)
  rw [coe_filter] at hk ⊢
  have hk' : Odd (G k ∩ pull φ S).card := by simpa using hk
  have : Odd (H (ψ k) ∩ S).card := by rwa [hH, card_map_inter]
  simpa using this

omit [Fintype ι] [Fintype κ] in
theorem isCodeword_pull (hH : ∀ k, H (ψ k) = (G k).map φ) {T : Finset α}
    (hT : IsCodeword H T) : IsCodeword G (pull φ T) := by
  intro k
  have := hT (ψ k)
  rwa [hH, card_map_inter] at this

omit [Fintype ι] [Fintype κ] in
theorem card_symmDiff_pull_le (A B : Finset α) :
    (symmDiff (pull φ A) (pull φ B)).card ≤ (symmDiff A B).card := by
  refine card_le_card_of_injOn φ (fun g hg => ?_) (fun a _ b _ h => φ.injective h)
  simp only [coe_symmDiff, Set.mem_symmDiff, mem_coe, mem_pull] at hg ⊢
  exact hg

/-- A walk of `H` restricts to a walk of `G` of no larger energy. -/
theorem barrierLE_restrict (hH : ∀ k, H (ψ k) = (G k).map φ)
    (hne : ∀ T : Finset α, T ≠ ∅ → IsCodeword H T → pull φ T ≠ ∅) {e : ℕ}
    (h : BarrierLE H e) : BarrierLE G e := by
  obtain ⟨p, N, h0, hw, hpN, hc, hen⟩ := h
  refine ⟨fun t => pull φ (p t), N, ?_, fun t ht => (card_symmDiff_pull_le _ _).trans (hw t ht),
    hne _ hpN hc, isCodeword_pull hH hc, fun t ht => (energy_pull_le hH _).trans (hen t ht)⟩
  ext g
  simp [h0]

/-- The energy barrier of `H` is at least that of `G`. -/
theorem barrier_le_barrier_of_restrict (hH : ∀ k, H (ψ k) = (G k).map φ)
    (hne : ∀ T : Finset α, T ≠ ∅ → IsCodeword H T → pull φ T ≠ ∅) (hcw : HasCodeword H) :
    barrier G ≤ barrier H := by
  obtain ⟨T, hT, hc⟩ := hcw
  exact le_csInf ⟨_, barrierLE_of_isCodeword hT hc⟩ fun e he =>
    barrier_le (barrierLE_restrict hH hne he)

end Restrict

namespace ParityChain

variable {m : ℕ}

/-- The repetition code of length `m + 1` with the checks `{i, i + 1}`. -/
def chain (m : ℕ) : Fin m → Finset (Fin (m + 1)) := pair

theorem isCodeword_chain_univ : IsCodeword (chain m) univ := by
  intro i
  have hne : i.castSucc ≠ i.succ := Fin.castSucc_lt_succ.ne
  simp [chain, pair, hne]

theorem hasCodeword_chain : HasCodeword (chain m) :=
  ⟨univ, univ_nonempty.ne_empty, isCodeword_chain_univ⟩

theorem distance_chain : distance (chain m) = m + 1 := by
  refine le_antisymm ?_ ?_
  · simpa using distance_le_card univ_nonempty.ne_empty (isCodeword_chain_univ (m := m))
  · refine le_distance hasCodeword_chain fun S hS hc => ?_
    have hw : walls S = 0 := by
      rw [isCodeword_iff_energy_eq_zero] at hc
      exact hc
    rcases eq_empty_or_univ hw with rfl | rfl
    · exact absurd rfl hS
    · simp

/-- The Ising model on the `(m+1) × (m+1)` grid has energy barrier at least `m + 1`. -/
theorem le_barrier_grid (hm : 1 ≤ m) : m + 1 ≤ barrier (tensor (chain m) (chain m)) := by
  have h2 : 2 ≤ distance (chain m) := by rw [distance_chain]; omega
  have h := min_distance_le_barrier_tensor (hasCodeword_chain (m := m))
    (hasCodeword_chain (m := m)) h2
  rwa [distance_chain, min_self] at h

end ParityChain

end EnergyBarrier
