/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.Align

/-!
# The `CZ` steps of the error-correction gadget and its `CZ` locations

The `CZ` steps of `DiagCirc.ECQ.steps` are exactly the ideal gates of the `CZ` locations: the
location of the `CZ` from `dq p` to `anc r` is placed after step `r * rlen + idxOf p`, which is
that `CZ` (`getElem?_steps_lpos`), every `CZ` step is of this form (`exists_two_of_cz`), and two
`CZ` locations are not placed before the same step (`two_lpos_inj`).
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

omit [DecidableEq β] in
theorem getElem?_reps_cz (dq : β × Fin n → Q) (anc : ℕ → Q) {k N j : ℕ} (hk : k < N)
    (hj : j < (ords β n).length) :
    (reps dq anc N)[k * rlen β n + j]? = some (.cz (dq (ords β n)[j]) (anc k)) := by
  obtain ⟨rest, hr⟩ := reps_append dq anc (show k + 1 ≤ N by omega)
  rw [hr]
  simp only [reps, List.append_assoc]
  rw [List.getElem?_append_right (by rw [length_reps]; omega), length_reps,
    Nat.add_sub_cancel_left, List.getElem?_append_left (by
      rw [roundSteps, List.length_append]; simp only [czList, List.length_map]; omega)]
  rw [roundSteps, List.getElem?_append_left (by simpa [czList] using hj)]
  simp [czList, List.getElem?_map, List.getElem?_eq_getElem hj]

theorem idxOf_ords_getElem {j : ℕ} (hj : j < (ords β n).length) :
    (ords β n).idxOf (ords β n)[j] = j :=
  (nodup_toList _).idxOf_getElem _ _

namespace ECQ

variable [DecidableEq Q] {t : ℕ} (E : ECQ Q t)

omit [DecidableEq Q] in
/-- **The `CZ` location of a round is placed after its `CZ` step.** -/
theorem getElem?_steps_lpos (r : Fin (2 * t + 1)) (p : Fin 2 × Fin (2 * t + 1)) :
    E.steps[lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) - 1]? =
      some (.cz (E.dq p) (E.anc r)) := by
  have hlt : (ords (Fin 2) (2 * t + 1)).idxOf p < (ords (Fin 2) (2 * t + 1)).length :=
    List.idxOf_lt_length_of_mem (by simp [ords])
  have h1 : lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) - 1 =
      r * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).idxOf p := by
    simp [lpos, roff]
  rw [h1, steps, List.getElem?_append_left (by
    rw [length_reps_ec]
    have := ridx_lt r.isLt
    simp only [ridx] at this
    omega), getElem?_reps_cz _ _ r.isLt hlt, List.getElem_idxOf]

omit [DecidableEq Q] in
/-- **Every `CZ` step of the gadget is the ideal gate of a `CZ` location.** -/
theorem exists_two_of_cz {k : ℕ} {a b : Q} (h : E.steps[k]? = some (.cz a b)) :
    ∃ r : Fin (2 * t + 1), ∃ p : Fin 2 × Fin (2 * t + 1),
      lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) = k + 1 ∧ a = E.dq p ∧ b = E.anc r := by
  have hR0 : 0 < rlen (Fin 2) (2 * t + 1) := Nat.succ_pos _
  by_cases hk : k < nR t
  · have hr : k / rlen (Fin 2) (2 * t + 1) < 2 * t + 1 :=
      (Nat.div_lt_iff_lt_mul hR0).mpr hk
    have hkd := Nat.div_add_mod k (rlen (Fin 2) (2 * t + 1))
    have hm : k % rlen (Fin 2) (2 * t + 1) < rlen (Fin 2) (2 * t + 1) := Nat.mod_lt _ hR0
    rcases Nat.lt_or_ge (k % rlen (Fin 2) (2 * t + 1)) (ords (Fin 2) (2 * t + 1)).length
      with hj | hj
    · have hs := getElem?_reps_cz E.dq E.anc hr hj
      rw [Nat.mul_comm (k / rlen (Fin 2) (2 * t + 1)), hkd] at hs
      rw [steps, List.getElem?_append_left (by rw [length_reps_ec]; exact hk), hs] at h
      injection h with h
      injection h with ha hb
      refine ⟨⟨_, hr⟩, (ords (Fin 2) (2 * t + 1))[k % rlen (Fin 2) (2 * t + 1)], ?_, ha.symm,
        hb.symm⟩
      change (k / rlen (Fin 2) (2 * t + 1)) * rlen (Fin 2) (2 * t + 1) +
        ((ords (Fin 2) (2 * t + 1)).idxOf
          (ords (Fin 2) (2 * t + 1))[k % rlen (Fin 2) (2 * t + 1)] + 1) = k + 1
      rw [idxOf_ords_getElem hj]
      have := Nat.div_add_mod k (rlen (Fin 2) (2 * t + 1))
      rw [Nat.mul_comm (rlen (Fin 2) (2 * t + 1))] at this
      omega
    · have hj' : k % rlen (Fin 2) (2 * t + 1) = (ords (Fin 2) (2 * t + 1)).length := by
        exact le_antisymm (Nat.lt_succ_iff.mp hm) hj
      have hs := getElem?_reps_meas E.dq E.anc hr
      rw [← hj', Nat.mul_comm (k / rlen (Fin 2) (2 * t + 1)), hkd] at hs
      rw [steps, List.getElem?_append_left (by rw [length_reps_ec]; exact hk), hs] at h
      cases h
  · exfalso
    rw [steps, List.getElem?_append_right (by rw [length_reps_ec]; omega), length_reps_ec]
      at h
    obtain ⟨q, -, hq⟩ := List.mem_map.mp (List.mem_of_getElem? h)
    cases hq

omit [DecidableEq Q] in
/-- **Two `CZ` locations are not placed before the same step.** -/
theorem two_lpos_inj {r r' : Fin (2 * t + 1)} {p p' : Fin 2 × Fin (2 * t + 1)}
    (h : lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) =
      lpos (.inr (.inl (r', .inr (.inl p'))) : ECLoc t)) : r = r' ∧ p = p' := by
  have hR0 : 0 < rlen (Fin 2) (2 * t + 1) := Nat.succ_pos _
  have hlt : ∀ p : Fin 2 × Fin (2 * t + 1),
      (ords (Fin 2) (2 * t + 1)).idxOf p < rlen (Fin 2) (2 * t + 1) := fun p => by
    have := List.idxOf_lt_length_of_mem (l := ords (Fin 2) (2 * t + 1)) (a := p)
      (by simp [ords])
    simp only [rlen]; omega
  simp only [lpos, roff] at h
  have h' : (r : ℕ) * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).idxOf p =
      r' * rlen (Fin 2) (2 * t + 1) + (ords (Fin 2) (2 * t + 1)).idxOf p' := by omega
  have hd : ∀ (r : ℕ) (o : ℕ), o < rlen (Fin 2) (2 * t + 1) →
      (r * rlen (Fin 2) (2 * t + 1) + o) / rlen (Fin 2) (2 * t + 1) = r ∧
        (r * rlen (Fin 2) (2 * t + 1) + o) % rlen (Fin 2) (2 * t + 1) = o := fun r o ho => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR0, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho, zero_add]
    exact ⟨rfl, rfl⟩
  have h1 := hd r _ (hlt p)
  have h2 := hd r' _ (hlt p')
  rw [h'] at h1
  have hr : (r : ℕ) = r' := h1.1.symm.trans h2.1
  have hi : (ords (Fin 2) (2 * t + 1)).idxOf p = (ords (Fin 2) (2 * t + 1)).idxOf p' :=
    h1.2.symm.trans h2.2
  refine ⟨Fin.ext hr, ?_⟩
  exact (List.idxOf_inj (by simp [ords])).mp hi

end ECQ

end DiagCirc
