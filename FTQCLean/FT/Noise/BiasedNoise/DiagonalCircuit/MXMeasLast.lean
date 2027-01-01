/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.MeasLast

/-!
# No qubit of the `X̄` measurement extended rectangle is touched after its measurement

`DiagCirc.MeasLast` for `DiagCirc.MXQ` with faults of the locations diagonal on their qubits
(`MXQ.measLast`): no step after a measurement touches the measured qubit (`MXQ.avoids_after`),
and no location placed after it acts on it (`MXQ.ne_of_lt_pos`).
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

variable {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

/-- A location of a round on one qubit is touched by the step at its place. -/
theorem reps_touch {Q : Type*} (dq : β × Fin n → Q) (anc : ℕ → Q) {N r : ℕ} (hr : r < N)
    (hlen : 0 < (ords β n).length) (rl : RoundLoc β n) (hrl : rtwo rl = false) :
    ∃ s, (reps dq anc N)[r * rlen β n + roff rl]? = some s ∧ ¬ Avoids (anc r) s := by
  rcases rl with ⟨⟩ | p | ⟨⟩
  · exact ⟨_, getElem?_reps_cz dq anc hr hlen, fun h => h.2 rfl⟩
  · simp [rtwo] at hrl
  · exact ⟨_, getElem?_reps_meas dq anc hr, fun h => h rfl⟩

theorem ords_pos (t : ℕ) : 0 < (ords (Fin 2) (2 * t + 1)).length := by
  simp [ords]

theorem ords_pos₁ (t : ℕ) : 0 < (ords (Fin 1) (2 * t + 1)).length := by
  simp [ords]

namespace ECQ

variable {Q : Type*} {t : ℕ} (E : ECQ Q t)

/-- A location of the gadget on one qubit, other than a preparation of its output block, is
touched by the step at its place. -/
theorem touch (l : ECLoc t) (hl : ltwo l = false) (hA : ∀ i, l ≠ .inl i) :
    ∃ s, E.steps[lpos l]? = some s ∧ ¬ Avoids (E.lq₁ l) s := by
  rcases l with i | ⟨r, rl⟩ | i
  · exact absurd rfl (hA i)
  · obtain ⟨s, hs, hns⟩ := reps_touch E.dq E.anc r.isLt (ords_pos t) rl hl
    refine ⟨s, ?_, ?_⟩
    · rw [steps, List.getElem?_append_left (by
        have := E.lpos_lt (.inr (.inl (r, rl)))
        rw [length_reps_ec]
        have h2 := roff_lt rl
        have h3 : ((r : ℕ) + 1) * rlen (Fin 2) (2 * t + 1) ≤ nR t :=
          Nat.mul_le_mul_right _ r.isLt
        simp only [lpos]; nlinarith)]
      exact hs
    · rcases rl with ⟨⟩ | p | ⟨⟩
      · exact hns
      · simp [ltwo, rtwo] at hl
      · exact hns
  · exact ⟨_, E.getElem?_steps_data i, fun h => h rfl⟩

end ECQ

namespace MXQ

variable {Q : Type*} {t : ℕ} (M : MXQ Q t)

theorem steps_seg1 {j : ℕ} (hj : j < M.E₁.steps.length) : M.steps[j]? = M.E₁.steps[j]? := by
  rw [steps, List.getElem?_append_left hj]

theorem steps_seg2 {j : ℕ} (h1 : M.E₁.steps.length ≤ j) (h2 : j < M.E₁.steps.length + nX t) :
    M.steps[j]? = (reps M.dqX M.ancX (2 * t + 1))[j - M.E₁.steps.length]? := by
  rw [steps, List.getElem?_append_right h1,
    List.getElem?_append_left (by rw [length_repsX]; omega)]

theorem steps_seg3 {j : ℕ} (h : M.E₁.steps.length + nX t ≤ j) :
    M.steps[j]? = M.E₂.steps[j - M.E₁.steps.length - nX t]? := by
  rw [steps, List.getElem?_append_right (by omega),
    List.getElem?_append_right (by rw [length_repsX]; omega), length_repsX]

/-- **After a measurement, no step touches the measured qubit.** -/
theorem avoids_after {k j : ℕ} {q : Q} {s : Step Q} (hk : M.steps[k]? = some (.measX q))
    (hj : M.steps[j]? = some s) (hkj : k < j) : Avoids q s := by
  have hA1 : ∀ i, M.E₂.D i = M.E₁.A i := fun i => congrFun M.hlink i
  set ℓ := M.E₁.steps.length
  by_cases hk1 : k < ℓ
  · rw [M.steps_seg1 hk1] at hk
    have hq := M.E₁.meas_qubit hk
    by_cases hj1 : j < ℓ
    · rw [M.steps_seg1 hj1] at hj; exact M.E₁.avoids_after hk hj hkj
    by_cases hj2 : j < ℓ + nX t
    · rw [M.steps_seg2 (by omega) hj2] at hj
      refine reps_avoids hj (fun p h => ?_) (fun r h => ?_)
      · rcases hq with ⟨r', rfl⟩ | ⟨i, rfl⟩
        · exact M.E₁.hAanc _ _ h
        · exact M.E₁.hDA _ _ h.symm
      · rcases hq with ⟨r', rfl⟩ | ⟨i, rfl⟩
        · exact M.hXanc₁ _ _ h
        · exact M.hXD₁ _ _ h
    · rw [M.steps_seg3 (by omega)] at hj
      refine M.E₂.avoids_steps (fun i h => ?_) (fun i h => ?_) (fun r h => ?_) s
        (List.mem_of_getElem? hj) <;> rcases hq with ⟨r', rfl⟩ | ⟨i', rfl⟩
      · rw [hA1] at h; exact M.E₁.hAanc _ _ h
      · rw [hA1] at h; exact M.E₁.hDA _ _ h.symm
      · exact M.hAanc _ _ h
      · exact M.hAD _ _ h
      · exact M.hancanc _ _ h
      · exact M.hancD _ _ h
  by_cases hk2 : k < ℓ + nX t
  · rw [M.steps_seg2 (by omega) hk2] at hk
    obtain ⟨r, rfl⟩ := reps_meas_anc hk
    by_cases hj2 : j < ℓ + nX t
    · rw [M.steps_seg2 (by omega) hj2] at hj
      exact reps_avoids_after M.dqX_ne M.hancX hk hj (by omega)
    · rw [M.steps_seg3 (by omega)] at hj
      refine M.E₂.avoids_steps (fun i h => ?_) (fun i h => ?_) (fun r' h => ?_) s
        (List.mem_of_getElem? hj)
      · rw [hA1] at h; exact M.hXA₁ _ _ h.symm
      · exact M.hXA₂ _ _ h.symm
      · exact M.hXanc₂ _ _ h.symm
  · rw [M.steps_seg3 (by omega)] at hk hj
    exact M.E₂.avoids_after hk hj (by omega)

/-- **No location placed after a measurement acts on the measured qubit.** -/
theorem ne_of_lt_pos {k : ℕ} {q : Q} (hk : M.steps[k]? = some (.measX q)) (l : Loc t)
    (hkl : k < M.pos l) : q ≠ M.q₁ l ∧ q ≠ M.q₂ l := by
  cases hl : two t l
  · rw [M.lq_eq l hl]
    suffices q ≠ M.q₁ l from ⟨this, this⟩
    have hX := length_repsX M
    rcases l with l | ⟨r, rl⟩ | l
    · by_cases hA : ∃ i, l = .inl i
      · obtain ⟨i, rfl⟩ := hA; simp [pos, ECQ.lpos] at hkl
      push Not at hA
      obtain ⟨s, hs, hns⟩ := M.E₁.touch l hl hA
      have hs' : M.steps[M.pos (.inl l)]? = some s := by
        change M.steps[ECQ.lpos l]? = some s
        rw [M.steps_seg1 (M.E₁.lpos_lt l)]; exact hs
      intro h; apply hns; have := M.avoids_after hk hs' hkl; rw [h] at this; exact this
    · obtain ⟨s, hs, hns⟩ := reps_touch M.dqX M.ancX r.isLt (ords_pos₁ t) rl hl
      have hb := roundX_lt r rl
      have hs' : M.steps[M.pos (.inr (.inl (r, rl)))]? = some s := by
        rw [M.steps_seg2 (by simp only [pos, Sum.elim_inr, Sum.elim_inl]; omega)
          (by simp only [pos, Sum.elim_inr, Sum.elim_inl]; omega)]
        simpa [pos] using hs
      have hq : M.q₁ (.inr (.inl (r, rl))) = M.ancX r := by
        rcases rl with ⟨⟩ | p | ⟨⟩ <;> simp_all [q₁, rq₁, rtwo, two]
      rw [hq]
      exact fun h => hns (h ▸ M.avoids_after hk hs' hkl)
    · by_cases hA : ∃ i, l = .inl i
      · obtain ⟨i, rfl⟩ := hA
        simp only [pos, Sum.elim_inr, ECQ.lpos, add_zero] at hkl
        have hq : M.q₁ (.inr (.inr (.inl i))) = M.E₂.A i := rfl
        rw [hq]
        by_cases hk1 : k < M.E₁.steps.length
        · rw [M.steps_seg1 hk1] at hk
          rcases M.E₁.meas_qubit hk with ⟨r, rfl⟩ | ⟨j, rfl⟩
          · exact fun h => M.hAanc _ _ h.symm
          · exact fun h => M.hAD _ _ h.symm
        · rw [M.steps_seg2 (by omega) hkl] at hk
          obtain ⟨r, rfl⟩ := reps_meas_anc hk
          exact M.hXA₂ _ _
      push Not at hA
      obtain ⟨s, hs, hns⟩ := M.E₂.touch l hl hA
      have hs' : M.steps[M.pos (.inr (.inr l))]? = some s := by
        rw [M.steps_seg3 (by simp only [pos, Sum.elim_inr]; omega)]
        simpa [pos] using hs
      intro h; apply hns; have := M.avoids_after hk hs' hkl; rw [h] at this; exact this
  · have hs := M.getElem?_steps_two hl
    have h1 := M.one_le_pos hl
    rcases Nat.lt_or_ge k (M.pos l - 1) with hlt | hge
    · have := M.avoids_after hk hs hlt
      exact ⟨this.1.symm, this.2.symm⟩
    · have : k = M.pos l - 1 := by omega
      rw [← this, hk] at hs
      cases hs

theorem prodL_congr {H L : Type*} [AddCommGroup H] [Module ℂ H]
    (T : L → (Q → Bool) → H →ₗ[ℂ] H) {x y : Q → Bool} :
    ∀ ls : List L, (∀ l ∈ ls, T l x = T l y) → prodL T ls x = prodL T ls y
  | [], _ => rfl
  | l :: ls, h => by
    change T l x ∘ₗ prodL T ls x = T l y ∘ₗ prodL T ls y
    rw [h l (List.mem_cons_self ..),
      prodL_congr T ls fun l' hl' => h l' (List.mem_cons_of_mem _ hl')]

/-- **The measurements of the `X̄` measurement extended rectangle can be deferred** when the
faults of the locations are diagonal on their qubits. -/
theorem measLast [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]
    (T : Loc t → (Q → Bool) → H →ₗ[ℂ] H)
    (hloc : ∀ l x y, x (M.q₁ l) = y (M.q₁ l) → x (M.q₂ l) = y (M.q₂ l) → T l x = T l y) :
    MeasLast M.steps fun k x => prodL T (lsOf M.pos (two t) k) x := by
  refine measLast_of _ _ fun k q hk => ⟨fun j s hkj hs => M.avoids_after hk hs hkj,
    fun j x hkj => prodL_congr T _ fun l hl => ?_⟩
  have hp := (mem_lsOf M.pos (two t) l j).mp hl
  obtain ⟨h1, h2⟩ := M.ne_of_lt_pos hk l (hp ▸ hkj)
  exact hloc l _ _ (flipAt_of_ne (Ne.symm h1) x) (flipAt_of_ne (Ne.symm h2) x)

end MXQ

end DiagCirc
