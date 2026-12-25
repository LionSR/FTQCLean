/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.EnergyBarrier.HGP3

/-!
# The 3D hypergraph product is a CSS code; Zhao's barrier with general Pauli walks

Every X check of `hgp3X Ha Hb Hc` meets every Z check of `hgp3Z Ha Hb Hc` in an even number of
qubits (`even_card_hgp3X_inter_hgp3Z`), for all classical codes `Ha, Hb, Hc`: this is
`∂₁ ∂₀ = 0` (Zhao, arXiv:2506.19219, Sec. IV.A). An X check `(r_a, r_b, z)` and a Z check
`(x, y, z')` meet in the two qubits `(r_a, y, z)` and `(x, r_b, z)` if `x ∈ r_a`, `y ∈ r_b` and
`z = z'`, and in no qubit otherwise; the other two kinds of X checks are alike.

Zhao's energy barrier `Δ(L_Z)` (arXiv:2506.19219, Definition 1) is taken over walks of general
Pauli errors, a pair `(x, z)` of an X part and a Z part, changing at most one qubit per step; its
energy is the number of checks it anticommutes with: X checks meeting `z` oddly plus Z checks
meeting `x` oddly. The walk ends at a nontrivial Z logical operator `(∅, T)`. `pauliBarrier` is
this quantity; it is at most `zBarrier` (`pauliBarrier_le_zBarrier`), so the refutation of Zhao's
conditional bound holds for his own definition (`pauliBarrier_hgp3_comb_lt`).
-/

open Finset

namespace EnergyBarrier

variable {α β γ ιa ιb ιc : Type*} [DecidableEq α] [DecidableEq β] [DecidableEq γ]
  [DecidableEq ιa] [DecidableEq ιb] [DecidableEq ιc] [Fintype ιa] [Fintype ιb] [Fintype ιc]

/-- Closes the membership goals of `even_card_hgp3X_inter_hgp3Z`. -/
local macro "hgp_close" : tactic =>
  `(tactic| simp [hgp3X, hgp3Z] <;> first
    | ((constructor <;> intro h' <;> simp_all); done)
    | (intros; subst_vars; simp_all; done)
    | (intros; subst_vars; intro hze; subst hze; simp_all; done))

theorem card_pair_or_empty {Q : Type*} [DecidableEq Q] {p q : Q} (hpq : p ≠ q) (P : Prop)
    [Decidable P] {T : Finset Q} (hT : T = if P then {p, q} else ∅) : Even T.card := by
  subst hT
  split_ifs
  · rw [card_pair hpq]; exact even_two
  · simp

/-- **The 3D hypergraph product is a CSS code**: X and Z checks commute. -/
theorem even_card_hgp3X_inter_hgp3Z (Ha : ιa → Finset α) (Hb : ιb → Finset β)
    (Hc : ιc → Finset γ) (c : (ιa × ιb × γ) ⊕ (ιa × β × ιc) ⊕ (α × ιb × ιc))
    (k : α × β × γ) : Even (hgp3X Ha Hb Hc c ∩ hgp3Z Ha Hb Hc k).card := by
  obtain ⟨x, y, z⟩ := k
  rcases c with ⟨ra, rb, z'⟩ | ⟨ra, y', rc⟩ | ⟨x', rb, rc⟩
  · refine card_pair_or_empty (p := .inl (ra, y, z)) (q := .inr (.inl (x, rb, z)))
      (by simp) (x ∈ Ha ra ∧ y ∈ Hb rb ∧ z' = z) ?_
    ext q
    split_ifs with h
    · obtain ⟨hx, hy, rfl⟩ := h
      rcases q with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> hgp_close
    · rcases q with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> hgp_close
  · refine card_pair_or_empty (p := .inl (ra, y, z)) (q := .inr (.inr (x, y, rc)))
      (by simp) (x ∈ Ha ra ∧ z ∈ Hc rc ∧ y' = y) ?_
    ext q
    split_ifs with h
    · obtain ⟨hx, hz, rfl⟩ := h
      rcases q with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> hgp_close
    · rcases q with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> hgp_close
  · refine card_pair_or_empty (p := .inr (.inl (x, rb, z))) (q := .inr (.inr (x, y, rc)))
      (by simp) (y ∈ Hb rb ∧ z ∈ Hc rc ∧ x' = x) ?_
    ext q
    split_ifs with h
    · obtain ⟨hy, hz, rfl⟩ := h
      rcases q with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> hgp_close
    · rcases q with ⟨a, b, e⟩ | ⟨a, b, e⟩ | ⟨a, b, e⟩ <;> hgp_close

section Pauli

variable {Q ι κ : Type*} [DecidableEq Q] [Fintype ι] [Fintype κ]

/-- The energy of the Pauli error with X part `x` and Z part `z`: the X checks meeting `z` in an
odd number of qubits plus the Z checks meeting `x` in an odd number of qubits. -/
def pauliEnergy (HX : ι → Finset Q) (HZ : κ → Finset Q) (P : Finset Q × Finset Q) : ℕ :=
  energy HX P.2 + energy HZ P.1

/-- Some walk of Pauli errors from the identity to a nontrivial Z logical operator `(∅, T)`,
changing at most one qubit per step (the local error condition), stays at energy at most `e`. -/
def PauliBarrierLE (HX : ι → Finset Q) (HZ : κ → Finset Q) (e : ℕ) : Prop :=
  ∃ (p : ℕ → Finset Q × Finset Q) (N : ℕ), p 0 = (∅, ∅) ∧
    (∀ t < N, (symmDiff (p t).1 (p (t + 1)).1 ∪ symmDiff (p t).2 (p (t + 1)).2).card ≤ 1) ∧
    (p N).1 = ∅ ∧ IsCodeword HX (p N).2 ∧ ¬ IsZStabilizer HZ (p N).2 ∧
    ∀ t ≤ N, pauliEnergy HX HZ (p t) ≤ e

/-- Zhao's energy barrier `Δ(L_Z)` of the Z logical operators (arXiv:2506.19219, Definition 1). -/
noncomputable def pauliBarrier (HX : ι → Finset Q) (HZ : κ → Finset Q) : ℕ :=
  sInf {e | PauliBarrierLE HX HZ e}

theorem pauliBarrierLE_of_zBarrierLE {HX : ι → Finset Q} {HZ : κ → Finset Q} {e : ℕ}
    (h : ZBarrierLE HX HZ e) : PauliBarrierLE HX HZ e := by
  obtain ⟨p, N, h0, hw, hc, hns, hen⟩ := h
  refine ⟨fun t => (∅, p t), N, by simp [h0], fun t ht => ?_, rfl, hc, hns, fun t ht => ?_⟩
  · simpa using hw t ht
  · simpa [pauliEnergy, energy] using hen t ht

/-- Walks through Z-type errors are Pauli walks, so `Δ(L_Z) ≤ zBarrier`. -/
theorem pauliBarrier_le_zBarrier {HX : ι → Finset Q} {HZ : κ → Finset Q}
    (h : ∃ e, ZBarrierLE HX HZ e) : pauliBarrier HX HZ ≤ zBarrier HX HZ := by
  have hm : ZBarrierLE HX HZ (zBarrier HX HZ) := Nat.sInf_mem (s := {e | ZBarrierLE HX HZ e}) h
  exact Nat.sInf_le (pauliBarrierLE_of_zBarrierLE hm)

end Pauli

namespace Comb

variable {m : ℕ}

/-- **Zhao's conditional bound for 3D hypergraph products fails, for his own `Δ(L_Z)`**
(arXiv:2506.19219, Sec. IV, after Theorem 16). For `m ≥ 3` and `A` the comb code of
`zBarrier_hgp3_comb_lt`, the 3D hypergraph product of `A, A, A` (a CSS code,
`even_card_hgp3X_inter_hgp3Z`) has `Δ(L_Z) ≤ 4N < d E = min {d_ℓ E_m : ℓ ≠ m}`. -/
theorem pauliBarrier_hgp3_comb_lt (hm : 3 ≤ m) :
    let A := nz (checks ((m + 1) * (m + 1) * (m + 1)) m ((m + 1) * (m + 1)))
    let N := (m + 1) * (m + 1) * (m + 1) + (m + 1) * (m + 1)
    pauliBarrier (hgp3X A A A) (hgp3Z A A A) ≤ 4 * N ∧
      pauliBarrier (hgp3X A A A) (hgp3Z A A A) < distance A * barrier A := by
  intro A N
  obtain ⟨h1, -, h3, h4⟩ := zBarrier_hgp3_comb_lt hm
  have := pauliBarrier_le_zBarrier h4
  exact ⟨this.trans h1, this.trans_lt h3⟩

end Comb

end EnergyBarrier
