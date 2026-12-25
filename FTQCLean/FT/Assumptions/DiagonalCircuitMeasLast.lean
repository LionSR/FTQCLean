/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.DiagonalCircuitOpLayer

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

end DiagCirc
