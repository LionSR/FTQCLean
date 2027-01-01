/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Cultivation.OctagonComb

/-!
# Face checks with a constant number of rounds

A check that touches at most `R` data qubits and has `R` rounds of parities keeps the full
distance: with fewer faults than rounds one round is fault-free, and with at least `R` faults the
check is charged with the data qubits it touches, at most `R` of them
(`VerifiedCat.rounds_reach_few`). The faces of the octagon codes have at most `8` qubits, so `8`
rounds of parities suffice for every face check, at every distance; only the check of `M`, on all
the qubits, needs `2 k + 1` rounds.

## Main statements

* `VerifiedCat.gAny_good_few`, `VerifiedCat.card_faceSupp_le`.
* `VerifiedCat.octagon_local_cultivation_few`.

## What is not proved

That the check of `M` can do with fewer than `2 k + 1` rounds of its nearest-neighbour parities.
Its parities join the cat qubits along one path through all the qubits, so a fault in the growth of
the cat that flips all its qubits beyond one point is seen by one parity a round; one fault on that
parity's ancilla in each of the `R` rounds hides it: `VerifiedCat.comb_cut`
(`FTQCLean/FT/Magic/Cultivation/OctagonCut.lean`) gives `R + 1` faults that leave `U X U†` on the
data off the row `0`.
-/

open Matrix OctagonCode Cultivation

namespace VerifiedCat

section

variable {κ B : Type} [Fintype κ] [DecidableEq κ] [Fintype B] [DecidableEq B]

/-- **A template check with at least as many rounds as data qubits is good for every distance.** -/
theorem gAny_good_few {L : Layout κ B} {t : Tmpl} {c : ℤ × ℤ} (ht : t.Valid) (htN : t.N ≤ L.NB)
    (U : κ → Matrix F2 F2 ℂ) (hU : ∀ q, U q * (U q)ᴴ = 1) (T : Finset κ) (hT : Fits L t c T)
    {R : ℕ} (hR : T.card ≤ R) (d : ℕ) : (gAny L t c ht htN U hU T hT R).Good d := by
  refine ⟨gAny_ideal L t c ht htN U hU T hT R, gAny_onData L t c ht htN U hU T hT R,
    ⟨R, gAny_hasRoundsAtLeast L t c ht htN U hU T hT R le_rfl, Or.inr ⟨gSupp T, ?_, ?_⟩⟩,
    gCheck_avoids L t c ht htN U hU T hT R⟩
  · rw [gSupp, Finset.card_map]; exact hR
  · intro ℓ hℓ q hq
    rcases gCheck_support_mem L c ht htN U hU T hT R ℓ hℓ _ hq with ⟨k, -, h⟩ | ⟨e, h⟩ |
      ⟨q', hq', h⟩
    · exact absurd h Sum.inl_ne_inr
    · exact absurd h Sum.inl_ne_inr
    · have h' : q = Sum.inl q' := Sum.inl.inj h
      rw [h']
      exact Finset.mem_map_of_mem _ hq'

end

/-- A shortcut for the equality of qubits, which keeps the search for instances short. -/
local instance instDecEqQubitOctagonFew (k : ℕ) : DecidableEq (Qubit k) := instDecidableEqSum

variable (k : ℕ)

/-- Every face has at most `8` qubits. -/
theorem card_faceSupp_le (f : Face k) : (faceSupp (check k) f).card ≤ 8 := by
  have hinj : Set.InjOn (fun q : Qubit k => octPos q - faceCentre f)
      ((faceSupp (check k) f : Finset (Qubit k)) : Set (Qubit k)) :=
    fun a _ b _ h => octPos_injective (sub_left_injective h)
  rcases f with p | o
  · refine (Finset.card_le_card_of_injOn (t := sqSlots.toFinset) _ (fun q hq => ?_) hinj).trans
      ((List.toFinset_card_le _).trans (by decide))
    have h : check k (.inl p) q = 1 := by simpa [faceSupp] using hq
    exact List.mem_toFinset.2 (sq_slot h)
  · refine (Finset.card_le_card_of_injOn (t := octSlots.toFinset) _ (fun q hq => ?_) hinj).trans
      ((List.toFinset_card_le _).trans (by decide))
    have h : check k (.inr o) q = 1 := by simpa [faceSupp] using hq
    exact List.mem_toFinset.2 (oct_slot h)

/-- One round with `Rf` rounds of parities in each face check and `R` in the check of `M`. -/
noncomputable def planeRoundFew (D : Finset (Qubit k)) (Rf R : ℕ) :
    List (AnyCheck (Qubit k ⊕ Fin (octNB k))) :=
  checkRound (faceAny k (fun _ => 1) (fun _ => by simp) Rf)
    (faceAny k (fun _ => hadamard) (fun _ => hadamard_unitary) Rf) (combAny k D R)

/-- **Cultivation on the octagon codes with `8` rounds of parities in every face check.** For every
`k` there are a pattern `D` and a magic state `ψ` of the octagon code of distance `2 k + 1` such
that, with `Rf ≥ 8` rounds of parities in each face check and `R ≥ 2 k + 1` in the check of `M`
(all of them with nearest-neighbour gates, `VerifiedCat.octagon_local_cultivation`), at least
`2 k + 1` rounds, on any state of the data with the bridges in `|0⟩`, with fewer than `2 k + 1`
faulty locations in all, leave for every outcome a state whose projection onto the code, with the
bridges in `|0⟩`, is a multiple of `ψ`. -/
theorem octagon_local_cultivation_few :
    ∃ (D : Finset (Qubit k)) (ψ : (Qubit k → F2) → ℂ), ψ ∈ (code k).toStabCode.codeSpace ∧
      ψ ≠ 0 ∧ patM D *ᵥ ψ = ψ ∧ ∀ Rf R : ℕ, 8 ≤ Rf → 2 * k + 1 ≤ R →
        ∀ (r s : ℕ) (v : (Qubit k → F2) → ℂ) (w : (Qubit k ⊕ Fin (octNB k) → F2) → ℂ),
          2 * k + 1 ≤ r → s < 2 * k + 1 →
          Rounds (List.replicate r (planeRoundFew k D Rf R)).flatten s (ext v) w →
          ∃ y : ℂ, ∀ φ ∈ (code k).toStabCode.codeSpace,
            star (ext (κ := Fin (octNB k)) φ) ⬝ᵥ w = y * (star φ ⬝ᵥ ψ) := by
  obtain ⟨D, hD⟩ := exists_pattern (check k) check_mul_transpose linearIndependent_check
  obtain ⟨ψ, h1, h2, h3, -⟩ := exists_magic check_mul_transpose hD odd_card numLogical_code
  refine ⟨D, ψ, h1, h2, h3, fun Rf R hRf hR r s v w hr hs hrun => ?_⟩
  refine round_cultivation (check k) check_mul_transpose hD odd_card numLogical_code distGE_code
    h1 h2 h3 _ _ _ ?_ ?_ ?_ ?_ hr hs hrun
  · intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · rcases List.mem_append.1 hc with hc | hc <;> obtain ⟨f, -, rfl⟩ := List.mem_map.1 hc <;>
        exact gAny_good_few _ _ _ _ _ _ ((card_faceSupp_le k f).trans hRf) _
    · obtain rfl := List.mem_singleton.1 hc
      exact gAny_good _ _ _ _ _ _ hR
  · intro f
    rw [faceAny, compress_gAny_measured, piKron_X, colorIndicator_faceSupp]
    rfl
  · intro f
    rw [faceAny, compress_gAny_measured, piKron_Z, colorIndicator_faceSupp]
    rfl
  · rw [combAny, compress_gAny_measured, patM]
    congr 1
    funext q
    rw [ite_eq_left (Finset.mem_univ q)]
    rfl

end VerifiedCat
