/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitAlignGen

/-!
# The logical `X̄` measurement extended rectangle as a product over its locations

The hypotheses of `DiagCirc.evolveD_eq_runL_of` for `DiagCirc.MXQ` (`MXQ.evolveD_eq_runL`): its
`CZ` steps are the gates of its `CZ` locations.
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {Q : Type*} {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

/-- Every `CZ` step of the rounds is the `CZ` of a round location. -/
theorem exists_of_reps_cz (dq : β × Fin n → Q) (anc : ℕ → Q) {N k : ℕ} {a b : Q}
    (h : (reps dq anc N)[k]? = some (.cz a b)) :
    ∃ r < N, ∃ p, r * rlen β n + ((ords β n).idxOf p + 1) = k + 1 ∧ a = dq p ∧ b = anc r := by
  have hR0 : 0 < rlen β n := Nat.succ_pos _
  have hk : k < N * rlen β n := by
    rw [← length_reps dq anc N]; exact (List.getElem?_eq_some_iff.mp h).1
  have hr : k / rlen β n < N := (Nat.div_lt_iff_lt_mul hR0).mpr hk
  have hkd := Nat.div_add_mod k (rlen β n)
  have hm : k % rlen β n < rlen β n := Nat.mod_lt _ hR0
  rcases Nat.lt_or_ge (k % rlen β n) (ords β n).length with hj | hj
  · have hs := getElem?_reps_cz dq anc hr hj
    rw [Nat.mul_comm (k / rlen β n), hkd, h] at hs
    injection hs with hs
    injection hs with ha hb
    refine ⟨_, hr, (ords β n)[k % rlen β n], ?_, ha, hb⟩
    rw [idxOf_ords_getElem hj]
    rw [Nat.mul_comm (rlen β n)] at hkd
    omega
  · have hj' : k % rlen β n = (ords β n).length := le_antisymm (Nat.lt_succ_iff.mp hm) hj
    have hs := getElem?_reps_meas dq anc hr
    rw [← hj', Nat.mul_comm (k / rlen β n), hkd, h] at hs
    cases hs

/-- Two round locations of `CZ`s are not placed before the same step. -/
theorem reps_two_inj {r r' : ℕ} {p p' : β × Fin n}
    (h : r * rlen β n + (ords β n).idxOf p = r' * rlen β n + (ords β n).idxOf p') :
    r = r' ∧ p = p' := by
  have hR0 : 0 < rlen β n := Nat.succ_pos _
  have hlt : ∀ p : β × Fin n, (ords β n).idxOf p < rlen β n := fun p => by
    have := List.idxOf_lt_length_of_mem (l := ords β n) (a := p) (by simp [ords])
    simp only [rlen]; omega
  have hd : ∀ (r o : ℕ), o < rlen β n →
      (r * rlen β n + o) / rlen β n = r ∧ (r * rlen β n + o) % rlen β n = o := fun r o ho => by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hR0, Nat.add_mul_mod_self_right,
      Nat.div_eq_of_lt ho, Nat.mod_eq_of_lt ho, zero_add]
    exact ⟨rfl, rfl⟩
  have h1 := hd r _ (hlt p)
  have h2 := hd r' _ (hlt p')
  rw [h] at h1
  exact ⟨h1.1.symm.trans h2.1, (List.idxOf_inj (by simp [ords])).mp (h1.2.symm.trans h2.2)⟩

namespace MXQ

variable {t : ℕ} (M : MXQ Q t)

omit [DecidableEq β] in
theorem pos_X_lt (r : Fin (2 * t + 1)) (rl : RoundLoc (Fin 1) (2 * t + 1)) :
    r * rlen (Fin 1) (2 * t + 1) + roff rl < nX t := roundX_lt r rl

theorem length_steps : M.steps.length = M.E₁.steps.length + (nX t + M.E₂.steps.length) := by
  rw [steps, List.length_append, List.length_append, length_repsX]

theorem two_inj (c c' : Loc t) (hc : two t c = true) (hc' : two t c' = true)
    (h : M.pos c = M.pos c') : c = c' := by
  have h1 : ∀ l : ECLoc t, ECQ.lpos l < M.E₁.steps.length := M.E₁.lpos_lt
  rcases c with ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ <;>
    simp only [two, ECQ.ltwo, rtwo, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true] at hc <;>
  rcases c' with ⟨_ | ⟨r', ⟨⟩ | p' | ⟨⟩⟩ | _⟩ | ⟨r', ⟨⟩ | p' | ⟨⟩⟩ |
    ⟨_ | ⟨r', ⟨⟩ | p' | ⟨⟩⟩ | _⟩ <;>
    simp only [two, ECQ.ltwo, rtwo, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true] at hc' <;>
    simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
  · obtain ⟨rfl, rfl⟩ := ECQ.two_lpos_inj h; rfl
  · have := h1 (.inr (.inl (r, .inr (.inl p)))); simp only [ECQ.lpos, roff] at this h; omega
  · have := h1 (.inr (.inl (r, .inr (.inl p)))); simp only [ECQ.lpos, roff] at this h; omega
  · have := h1 (.inr (.inl (r', .inr (.inl p')))); simp only [ECQ.lpos, roff] at this h; omega
  · simp only [roff] at h
    obtain ⟨hr, rfl⟩ := reps_two_inj (by omega : (r : ℕ) * rlen (Fin 1) (2 * t + 1) +
      (ords (Fin 1) (2 * t + 1)).idxOf p = r' * rlen (Fin 1) (2 * t + 1) +
        (ords (Fin 1) (2 * t + 1)).idxOf p')
    rw [Fin.ext hr]
  · have := pos_X_lt r (.inr (.inl p)); simp only [ECQ.lpos, roff] at this h; omega
  · have := h1 (.inr (.inl (r', .inr (.inl p')))); simp only [ECQ.lpos, roff] at this h; omega
  · have := pos_X_lt r' (.inr (.inl p')); simp only [ECQ.lpos, roff] at this h; omega
  · have h' : ECQ.lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) =
        ECQ.lpos (.inr (.inl (r', .inr (.inl p'))) : ECLoc t) := by omega
    obtain ⟨rfl, rfl⟩ := ECQ.two_lpos_inj h'; rfl

theorem one_le_pos {c : Loc t} (hc : two t c = true) : 1 ≤ M.pos c := by
  rcases c with ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ <;>
    simp only [two, ECQ.ltwo, rtwo, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true] at hc <;>
    simp only [pos, Sum.elim_inl, Sum.elim_inr, ECQ.lpos, roff] <;> omega

/-- **The step before a `CZ` location is its `CZ`.** -/
theorem getElem?_steps_two {c : Loc t} (hc : two t c = true) :
    M.steps[M.pos c - 1]? = some (.cz (M.q₁ c) (M.q₂ c)) := by
  have hX := length_repsX M
  rcases c with ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ <;>
    simp only [two, ECQ.ltwo, rtwo, Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true] at hc
  · have hlt := M.E₁.lpos_lt (.inr (.inl (r, .inr (.inl p))))
    have h1 := M.E₁.getElem?_steps_lpos r p
    rw [steps, List.getElem?_append_left (by simp only [pos, Sum.elim_inl]; omega)]
    simpa [pos, q₁, q₂, ECQ.lq₁, ECQ.lq₂, rq₁] using h1
  · have hlt : (ords (Fin 1) (2 * t + 1)).idxOf p < (ords (Fin 1) (2 * t + 1)).length :=
      List.idxOf_lt_length_of_mem (by simp [ords])
    have hb := pos_X_lt r (.inr (.inl p))
    simp only [roff] at hb
    have h1 := getElem?_reps_cz M.dqX M.ancX r.isLt hlt
    rw [List.getElem_idxOf] at h1
    have hi : M.pos (.inr (.inl (r, .inr (.inl p)))) - 1 = M.E₁.steps.length +
        (r * rlen (Fin 1) (2 * t + 1) + (ords (Fin 1) (2 * t + 1)).idxOf p) := by
      simp only [pos, Sum.elim_inr, Sum.elim_inl, roff]; omega
    rw [hi, steps, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [hX]; omega), h1]
    rfl
  · have h1 := M.E₂.getElem?_steps_lpos r p
    have hge : 1 ≤ ECQ.lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) := by
      simp only [ECQ.lpos, roff]; omega
    have hi : M.pos (.inr (.inr (.inr (.inl (r, .inr (.inl p)))))) - 1 = M.E₁.steps.length +
        (nX t + (ECQ.lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) - 1)) := by
      simp only [pos, Sum.elim_inr]; omega
    rw [hi, steps, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_right (by rw [hX]; omega), hX, Nat.add_sub_cancel_left, h1]
    rfl

/-- **Every `CZ` step is the gate of a `CZ` location placed after it.** -/
theorem exists_two_of_cz {k : ℕ} {a b : Q} (h : M.steps[k]? = some (.cz a b)) :
    ∃ c, two t c = true ∧ M.pos c = k + 1 := by
  have hX := length_repsX M
  by_cases hk : k < M.E₁.steps.length
  · rw [steps, List.getElem?_append_left hk] at h
    obtain ⟨r, p, hp, -, -⟩ := M.E₁.exists_two_of_cz h
    exact ⟨.inl (.inr (.inl (r, .inr (.inl p)))), rfl, hp⟩
  · rw [steps, List.getElem?_append_right (by omega)] at h
    by_cases hk' : k - M.E₁.steps.length < nX t
    · rw [List.getElem?_append_left (by rw [hX]; exact hk')] at h
      obtain ⟨r, hr, p, hp, -, -⟩ := exists_of_reps_cz M.dqX M.ancX h
      refine ⟨.inr (.inl (⟨r, hr⟩, .inr (.inl p))), rfl, ?_⟩
      simp only [pos, Sum.elim_inr, Sum.elim_inl, roff]
      omega
    · rw [List.getElem?_append_right (by rw [hX]; omega), hX] at h
      obtain ⟨r, p, hp, -, -⟩ := M.E₂.exists_two_of_cz h
      refine ⟨.inr (.inr (.inr (.inl (r, .inr (.inl p))))), rfl, ?_⟩
      simp only [pos, Sum.elim_inr, hp]
      omega

theorem getLast?_steps : ∃ q, M.steps.getLast? = some (.measX q) := by
  have hX := length_repsX M
  have hlen := M.length_steps
  rw [M.E₂.length_steps] at hlen
  refine ⟨M.E₂.D (Fin.last (2 * t)), ?_⟩
  rw [List.getLast?_eq_getElem?]
  have hidx : M.steps.length - 1 = M.E₁.steps.length + (nX t + (ECQ.nR t + 2 * t)) := by
    rw [hlen]; omega
  rw [hidx, steps, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_right (by rw [hX]; omega), hX, Nat.add_sub_cancel_left]
  have := M.E₂.getElem?_steps_data (Fin.last (2 * t))
  simpa using this

/-- **The deferred run of the `X̄` measurement extended rectangle is the product of its location
operators in time order.** -/
theorem evolveD_eq_runL [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : Loc t → (Q → Bool) → H →ₗ[ℂ] H) (Ψ : HVec Q H) :
    evolveD M.steps (fun k x => prodL T (lsOf M.pos (two t) k) x) Ψ =
      runL (locOp T M.q₁ M.q₂ (two t)) (timeOf M.pos (two t) M.steps.length) Ψ :=
  evolveD_eq_runL_of M.steps M.pos M.q₁ M.q₂ (two t) (M.two_inj) (fun _ hc => M.one_le_pos hc)
    (fun _ hc => M.getElem?_steps_two hc) (fun _ _ _ h => M.exists_two_of_cz h)
    M.getLast?_steps T Ψ

end MXQ

end DiagCirc
