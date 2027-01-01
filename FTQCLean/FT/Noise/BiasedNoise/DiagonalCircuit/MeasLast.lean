/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.OpLayer

/-!
# No qubit is touched after its measurement

The hypothesis `DiagCirc.MeasLast` of the deferral of the measurements, by indices
(`measLast_of`), and the classification of the steps of repeated rounds (`reps_classify`).
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]

/-- **`MeasLast` by indices**: after the measurement of `q` at step `k`, no step touches `q` and
no fault depends on it. -/
theorem measLast_of : ∀ (ss : List (Step Q)) (F : ℕ → (Q → Bool) → H →ₗ[ℂ] H),
    (∀ k q, ss[k]? = some (.measX q) → (∀ j s, k < j → ss[j]? = some s → Avoids q s) ∧
      ∀ j x, k < j → F j (flipAt q x) = F j x) → MeasLast ss F
  | [], _, _ => trivial
  | .cz _ _ :: ss, F, h => measLast_of ss _ fun k q hk =>
      ⟨fun j s hkj hs => (h (k + 1) q hk).1 (j + 1) s (by omega) hs,
        fun j x hkj => (h (k + 1) q hk).2 (j + 1) x (by omega)⟩
  | .measX q :: ss, F, h =>
    ⟨⟨fun s hs => by
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hs
        exact (h 0 q rfl).1 (j + 1) _ (by omega) (by simp [hj]),
      fun j x => (h 0 q rfl).2 (j + 1) x (by omega)⟩,
     measLast_of ss _ fun k q' hk =>
      ⟨fun j s hkj hs => (h (k + 1) q' hk).1 (j + 1) s (by omega) hs,
        fun j x hkj => (h (k + 1) q' hk).2 (j + 1) x (by omega)⟩⟩

variable {β : Type} [Fintype β] [DecidableEq β] {n : ℕ}

omit [DecidableEq Q] [DecidableEq β] in
/-- **The steps of repeated rounds**: step `r * rlen + o` is the `CZ` from `dq (ords[o])` to
`anc r` for `o < len`, and the measurement of `anc r` for `o = len`. -/
theorem reps_classify (dq : β × Fin n → Q) (anc : ℕ → Q) {N j : ℕ} {s : Step Q}
    (h : (reps dq anc N)[j]? = some s) :
    j / rlen β n < N ∧ ((∃ hj : j % rlen β n < (ords β n).length,
      s = .cz (dq (ords β n)[j % rlen β n]) (anc (j / rlen β n))) ∨
      (j % rlen β n = (ords β n).length ∧ s = .measX (anc (j / rlen β n)))) := by
  have hR0 : 0 < rlen β n := Nat.succ_pos _
  have hk : j < N * rlen β n := by
    rw [← length_reps dq anc N]; exact (List.getElem?_eq_some_iff.mp h).1
  have hr : j / rlen β n < N := (Nat.div_lt_iff_lt_mul hR0).mpr hk
  have hkd := Nat.div_add_mod j (rlen β n)
  have hm : j % rlen β n < rlen β n := Nat.mod_lt _ hR0
  refine ⟨hr, ?_⟩
  rcases Nat.lt_or_ge (j % rlen β n) (ords β n).length with hj | hj
  · have hs := getElem?_reps_cz dq anc hr hj
    rw [Nat.mul_comm (j / rlen β n), hkd, h] at hs
    exact Or.inl ⟨hj, Option.some_injective _ hs⟩
  · have hj' : j % rlen β n = (ords β n).length := le_antisymm (Nat.lt_succ_iff.mp hm) hj
    have hs := getElem?_reps_meas dq anc hr
    rw [← hj', Nat.mul_comm (j / rlen β n), hkd, h] at hs
    exact Or.inr ⟨hj', Option.some_injective _ hs⟩

omit [DecidableEq Q] [DecidableEq β] in
/-- The steps of rounds touch only the data qubits and the ancillas. -/
theorem reps_avoids {dq : β × Fin n → Q} {anc : ℕ → Q} {N j : ℕ} {s : Step Q} {q : Q}
    (h : (reps dq anc N)[j]? = some s) (hd : ∀ p, dq p ≠ q) (ha : ∀ r, anc r ≠ q) :
    Avoids q s := by
  rcases (reps_classify dq anc h).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hd _, ha _⟩
  · exact ha _

omit [DecidableEq Q] [DecidableEq β] in
/-- **After the measurement of an ancilla, the rounds do not touch it.** -/
theorem reps_avoids_after {dq : β × Fin n → Q} {anc : ℕ → Q} (hanc : ∀ k p, dq p ≠ anc k)
    (hinj : Function.Injective anc) {N k j : ℕ} {q : Q} {s : Step Q}
    (hk : (reps dq anc N)[k]? = some (.measX q)) (hj : (reps dq anc N)[j]? = some s)
    (hkj : k < j) : Avoids q s := by
  have hR0 : 0 < rlen β n := Nat.succ_pos _
  obtain ⟨-, hk'⟩ := reps_classify dq anc hk
  rcases hk' with ⟨_, h⟩ | ⟨hkm, h⟩
  · cases h
  injection h with h
  subst h
  have hlt : k / rlen β n < j / rlen β n := by
    have h1 := Nat.div_add_mod k (rlen β n)
    have h2 := Nat.div_add_mod j (rlen β n)
    have h3 := Nat.mod_lt j hR0
    have h4 : rlen β n = (ords β n).length + 1 := rfl
    by_contra hc
    push Not at hc
    have : rlen β n * (j / rlen β n) ≤ rlen β n * (k / rlen β n) := Nat.mul_le_mul_left _ hc
    omega
  have hne : anc (j / rlen β n) ≠ anc (k / rlen β n) := fun h => by
    have := hinj h; omega
  rcases (reps_classify dq anc hj).2 with ⟨_, rfl⟩ | ⟨_, rfl⟩
  · exact ⟨hanc _ _, hne⟩
  · exact hne

omit [DecidableEq Q] [DecidableEq β] in
theorem reps_meas_anc {dq : β × Fin n → Q} {anc : ℕ → Q} {N k : ℕ} {q : Q}
    (hk : (reps dq anc N)[k]? = some (.measX q)) : ∃ r, q = anc r := by
  rcases (reps_classify dq anc hk).2 with ⟨_, h⟩ | ⟨_, h⟩
  · cases h
  · injection h with h; exact ⟨_, h⟩

namespace ECQ

variable {t : ℕ} (E : ECQ Q t)

omit [DecidableEq Q] in
theorem steps_tail {j : ℕ} {s : Step Q} (h : E.steps[j]? = some s) (hj : nR t ≤ j) :
    ∃ i : Fin (2 * t + 1), j = nR t + i ∧ s = .measX (E.D i) := by
  rw [steps, List.getElem?_append_right (by rw [length_reps_ec]; exact hj), length_reps_ec]
    at h
  have hl := (List.getElem?_eq_some_iff.mp h).1
  simp only [transSteps, List.length_map, List.length_finRange] at hl
  refine ⟨⟨j - nR t, hl⟩, by simp; omega, ?_⟩
  rw [transSteps, List.map_map, List.getElem?_map,
    List.getElem?_eq_getElem (by simpa using hl)] at h
  simp at h
  exact h.symm

omit [DecidableEq Q] in
theorem steps_head {j : ℕ} {s : Step Q} (h : E.steps[j]? = some s) (hj : j < nR t) :
    (reps E.dq E.anc (2 * t + 1))[j]? = some s := by
  rwa [steps, List.getElem?_append_left (by rw [length_reps_ec]; exact hj)] at h

omit [DecidableEq Q] in
/-- The measured qubits of the gadget: its ancillas and its data block. -/
theorem meas_qubit {k : ℕ} {q : Q} (hk : E.steps[k]? = some (.measX q)) :
    (∃ r, q = E.anc r) ∨ ∃ i, q = E.D i := by
  by_cases h : k < nR t
  · exact Or.inl (reps_meas_anc (E.steps_head hk h))
  · obtain ⟨i, -, hs⟩ := E.steps_tail hk (by omega)
    injection hs with hs
    exact Or.inr ⟨i, hs⟩

omit [DecidableEq Q] in
/-- **After a measurement, the steps of the gadget do not touch the measured qubit.** -/
theorem avoids_after {k j : ℕ} {q : Q} {s : Step Q} (hk : E.steps[k]? = some (.measX q))
    (hj : E.steps[j]? = some s) (hkj : k < j) : Avoids q s := by
  by_cases hk' : k < nR t
  · obtain ⟨r, rfl⟩ := reps_meas_anc (E.steps_head hk hk')
    by_cases hj' : j < nR t
    · exact reps_avoids_after E.dq_ne_anc E.hanc (E.steps_head hk hk') (E.steps_head hj hj') hkj
    · obtain ⟨i, -, rfl⟩ := E.steps_tail hj (by omega)
      exact E.hDanc i r
  · obtain ⟨i, hki, hs⟩ := E.steps_tail hk (by omega)
    injection hs with hs
    subst hs
    obtain ⟨i', hji, rfl⟩ := E.steps_tail hj (by omega)
    exact fun h => by have := E.hD h; subst this; omega

end ECQ

end DiagCirc
