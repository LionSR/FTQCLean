/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Small.Light1000Clock
import FTQCLean.FT.Readout.Positive

/-!
# Sharp depth and gate counts for two-stage direct readout

These new bounds include a CNOT fanout stage before the controlled
data interactions. Arbitrary mixing is allowed during fanout. The
two-qubit cost excludes elementary one-qubit preparations, final
one-qubit measurements, routing and protection against circuit faults.
-/

open Finset PauliReadout Matrix AncillaMeas

namespace PauliReadout

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {M : κ → Pauli ι} {S : StabCode ι} {a : κ → ℕ}

omit [Fintype κ] [DecidableEq κ] in
private theorem drop_one (ha : ∀ j, 0 < a j) {α : Type*} [Fintype α] (f : α → κ) :
    ∑ j, a (f j) = Fintype.card α + ∑ j, (a (f j) - 1) := by
  have hu : Fintype.card α = ∑ _j : α, 1 := by simp
  rw [hu, ← sum_add_distrib]
  exact sum_congr rfl fun j _ => by have := ha (f j); omega

omit [Fintype κ] in
/-- Repetition ancillas on any subfamily. This remains useful with
arbitrarily many redundant or trivial checks. -/
theorem Fanout.subset [Finite κ] {L : List (Layer (Wires a))} (hL : Fanout a L)
    (ha : ∀ j, 0 < a j) {τ : Type*} [Fintype τ] (e : τ ↪ κ) :
    ∑ j, a (e j) ≤ Fintype.card τ + Layer.gates L := by
  let := Fintype.ofFinite κ
  have he := sum_le_univ_sum_of_nonneg (s := univ.image e) (fun j => Nat.zero_le (a j - 1))
  rw [sum_image e.injective.injOn] at he
  have hh := hL.size ha
  rw [drop_one ha e]
  have ht : ∑ j, a j = Fintype.card κ + ∑ j, (a j - 1) := drop_one ha id
  omega

/-- The independent rows on their own consume this many interactions. -/
theorem Fanout.basis_work {L : List (Layer (Wires a))} (hL : Fanout a L)
    (ha : ∀ j, 0 < a j) (hM : S.IsGeneratedBy M) {d : ℕ} (s : Schedule M a d) :
    ∃ e : Fin S.rank ↪ κ, S.IsBasis (M ∘ e) ∧
      ∑ j, (M (e j)).weight ≤ d * (S.rank + Layer.gates L) := by
  obtain ⟨e, hb, _⟩ := hM.exists_basis_embedding
  have hh := hL.subset ha e
  rw [Fintype.card_fin] at hh
  refine ⟨e, hb, (sum_le_sum fun j _ => s.capacities.1 (e j)).trans ?_⟩
  rw [← mul_sum]
  exact Nat.mul_le_mul_left d hh

end PauliReadout

namespace Light1000

/-- The certified eight-tick clock uses exactly 971 fanout CNOTs
in 7 layers. -/
theorem tree8 : Fanout count8 (tree count8 7) ∧
    (tree count8 7).length = 7 ∧ Layer.gates (tree count8 7) = 971 := by
  have hh : ∀ j, count8 j ≤ 2 ^ 7 := by decide
  have he := tree_gates count8_pos hh
  rw [sum_count8, Fintype.card_fin] at he
  exact ⟨tree_fanout hh, length_tree _ _, by omega⟩

/-- **An explicit 15-layer construction** with a phase-free extraction
stage and product input. The raw outcome words have length 983 and
each of their 12 reported bits is a parity. -/
theorem complete8 :
    ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000))
      (s : Schedule M count8 8),
      S.IsBasis M ∧ S.numLogical = 988 ∧ S.distance = 3 ∧ S.DistGE 3 ∧
      ∑ j, (M j).weight = 7864 ∧ (∀ j b, seedBit (M j) b = unit 1) ∧ s.Even ∧
      ∀ (ψ : (Fin 1000 → F2) → ℂ) i x,
        (s.complete (tree count8 7) *ᵥ Schedule.start M count8 ψ) (i, x) =
          unit 971 * (synProj M (parity count8 x) *ᵥ ψ) i := by
  have he : ∃ (S : StabCode (Fin 1000)) (M : Fin 12 → Pauli (Fin 1000))
      (s : Schedule M count8 8), S.IsGeneratedBy M ∧ S.DistGE 3 ∧
      ∑ j, (M j).weight = 7864 ∧ (∀ j b, seedBit (M j) b = unit 1) ∧ s.Even := by
    have he' : ∃ (S : StabCode (Fin data.length)) (M : Fin 12 → Pauli (Fin data.length))
        (s : Schedule M count8 8), S.IsGeneratedBy M ∧ S.DistGE 3 ∧
        ∑ j, (M j).weight = 7864 ∧ (∀ j b, seedBit (M j) b = unit 1) ∧ s.Even := by
      obtain ⟨S, M, hM, hd, hm, hseed⟩ := plus_inputs length_data verified
      obtain ⟨s, hs, _⟩ := phase_free hm
      refine ⟨S, M, s, hM, hd, ?_, hseed, hs⟩
      simp_rw [GenPauli.weight_def, hm, ← FTQCLean.Cert.SyndromeColumns.touches_eq, row_weights]
      decide
    rwa [length_data] at he'
  obtain ⟨S, M, s, hM, hd, hw, hseed, hs⟩ := he
  have hn := Fintype.card_fin 1000
  have hr := rank_lower hn hd
  have hb := hM.rank_le_card
  rw [Fintype.card_fin] at hb
  have hk : S.numLogical = 988 := by have := S.rank_add_numLogical; omega
  refine ⟨S, M, s, hM.isBasis_of_card_eq (by rw [Fintype.card_fin]; omega), hk,
    distance_eq hn hk.ge hd, hd, hw, hseed, hs, fun ψ i x => ?_⟩
  rw [hs.extract count8_pos tree8.1, wires_card, sum_count8]

private theorem clock_arithmetic {d h : ℕ} (hd : 8 ≤ d) (hw : 656 ≤ d * 2 ^ h)
    (hh : h + d ≤ 15) : h = 7 ∧ d = 8 := by
  have h₁ : h ≤ 7 := by omega
  interval_cases h <;> norm_num at hw <;> omega

/-- **Sharp converse, including redundant checks.** With all fanout
before the interactions, completing within 15 two-qubit layers forces
exactly 7 plus 8 layers and at least 983 controls and 8,835 two-qubit
gates. Equality holds for `complete8` and `tree8`. -/
theorem two_stage_lower {κ : Type*} [Fintype κ] [DecidableEq κ]
    {n d : ℕ} {M : κ → Pauli (Fin n)} {S : StabCode (Fin n)}
    {a : κ → ℕ} {L : List (Layer (Wires a))}
    (hn : n ≤ 1000) (hk : 988 ≤ S.numLogical) (hd : S.DistGE 3)
    (hM : S.IsGeneratedBy M) (ha : ∀ j, 0 < a j) (s : Schedule M a d)
    (hL : Fanout a L) (ht : L.length + d ≤ 15) :
    n = 1000 ∧ L.length = 7 ∧ d = 8 ∧ 983 ≤ ∑ j, a j ∧
      971 ≤ Layer.gates L ∧ 8835 ≤ Layer.gates L + ∑ j, (M j).weight := by
  have he := only_length hn hk hd
  subst n
  have hn' := Fintype.card_fin 1000
  obtain ⟨_, hw, j, hj⟩ := lower hn' hk hd hM
  have hf : Fits M (∑ j, a j) d := ⟨a, ha, le_rfl, ⟨s⟩⟩
  obtain ⟨h₁, h₂⟩ := hf.work
  rw [hn'] at h₂
  have h₃ := hj.trans ((s.capacities.1 j).trans (Nat.mul_le_mul_left d (hL.depth ha j)))
  obtain ⟨hh, rfl⟩ := clock_arithmetic (by omega) h₃ ht
  obtain ⟨e, hb, hg⟩ := hL.basis_work ha hM s
  have h₄ := (lower hn' hk hd hb.isGeneratedBy).2.1.trans hg
  have := S.rank_add_numLogical
  exact ⟨rfl, hh, rfl, by omega, by omega, by omega⟩

end Light1000
