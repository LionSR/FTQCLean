/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.MemAlign

/-!
# The deferred run as a product over the locations: the general case

`DiagCirc.MemQ.evolveD_eq_runL` for any diagonal circuit whose `CZ` steps are the gates of its
`CZ` locations, each placed after its step, no two before the same step, and whose last step is
a measurement (`evolveD_eq_runL_of`).
-/

open Finset

namespace DiagCirc

variable {Q : Type*} [DecidableEq Q] {H : Type*} [AddCommGroup H] [Module ℂ H]
  {L : Type*} [Fintype L]

/-- The locations placed before step `k`, the locations on two qubits last. -/
noncomputable def lsOf (pos : L → ℕ) (two : L → Bool) (k : ℕ) : List L :=
  (univ : Finset L).toList.filter (fun l => pos l = k ∧ two l = false) ++
    (univ : Finset L).toList.filter (fun l => pos l = k ∧ two l = true)

omit [DecidableEq Q] in
theorem lsOf_nodup (pos : L → ℕ) (two : L → Bool) (k : ℕ) : (lsOf pos two k).Nodup := by
  refine List.Nodup.append ((nodup_toList _).filter _) ((nodup_toList _).filter _) ?_
  intro l hl hl'
  simp only [List.mem_filter, decide_eq_true_eq] at hl hl'
  rw [hl.2.2] at hl'
  exact absurd hl'.2.2 (by simp)

omit [DecidableEq Q] in
theorem mem_lsOf (pos : L → ℕ) (two : L → Bool) (l : L) (k : ℕ) :
    l ∈ lsOf pos two k ↔ pos l = k := by
  simp only [lsOf, List.mem_append, List.mem_filter, mem_toList, mem_univ, true_and,
    decide_eq_true_eq]
  cases two l <;> simp

/-- The locations in time order. -/
noncomputable def timeOf (pos : L → ℕ) (two : L → Bool) (N : ℕ) : List L :=
  (List.range N).flatMap fun k => (lsOf pos two k).reverse

/-- **The deferred run is the product of the location operators in time order**, when the `CZ`
steps are the gates of the `CZ` locations (placed after them, no two before the same step) and
the last step is a measurement. -/
theorem evolveD_eq_runL_of (ss : List (Step Q)) (pos : L → ℕ) (q₁ q₂ : L → Q) (two : L → Bool)
    (hinj : ∀ c c', two c = true → two c' = true → pos c = pos c' → c = c')
    (hone : ∀ c, two c = true → 1 ≤ pos c)
    (hstep : ∀ c, two c = true → ss[pos c - 1]? = some (.cz (q₁ c) (q₂ c)))
    (hcz : ∀ k a b, ss[k]? = some (.cz a b) → ∃ c, two c = true ∧ pos c = k + 1)
    (hlast : ∃ q, ss.getLast? = some (.measX q))
    (T : L → (Q → Bool) → H →ₗ[ℂ] H) (Ψ : HVec Q H) :
    evolveD ss (fun k x => prodL T (lsOf pos two k) x) Ψ =
      runL (locOp T q₁ q₂ two) (timeOf pos two ss.length) Ψ := by
  have hgrp : ∀ k (Ψ : HVec Q H), runL (locOp T q₁ q₂ two) (lsOf pos two k).reverse Ψ =
      fapp (fun x => prodL T (lsOf pos two k) x)
        (stepO ((none :: ss.map some)[k]?.join) Ψ) := by
    intro k Ψ
    set A := (univ : Finset L).toList.filter (fun l => pos l = k ∧ two l = false) with hA
    set B := (univ : Finset L).toList.filter (fun l => pos l = k ∧ two l = true) with hB
    have hls : lsOf pos two k = A ++ B := rfl
    have hAone : ∀ l ∈ A, two l = false := fun l hl => by
      simp only [hA, List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2
    have hBtwo : ∀ c ∈ B, two c = true ∧ pos c = k := fun c hc => by
      simp only [hB, List.mem_filter, decide_eq_true_eq] at hc; exact ⟨hc.2.2, hc.2.1⟩
    have hBnd : B.Nodup := (nodup_toList _).filter _
    rw [hls]
    rcases hBl : B with _ | ⟨c, _ | ⟨c', rest⟩⟩
    · rw [List.append_nil, runL_reverse_of_one T q₁ q₂ two A hAone]
      congr 1
      rcases k with _ | k
      · rfl
      · simp only [List.getElem?_cons_succ, List.getElem?_map]
        rcases hs : ss[k]? with _ | s
        · rfl
        · cases s with
          | cz a b =>
            exfalso
            obtain ⟨c, hc, hpc⟩ := hcz k a b hs
            have : c ∈ B := by
              simp only [hB, List.mem_filter, mem_toList, mem_univ, true_and, decide_eq_true_eq]
              exact ⟨hpc, hc⟩
            rw [hBl] at this
            simp at this
          | measX q => rfl
    · have hc := hBtwo c (by rw [hBl]; simp)
      rw [runL_group T q₁ q₂ two A c hAone]
      congr 1
      have hk : 1 ≤ k := hc.2 ▸ hone c hc.1
      have hs := hstep c hc.1
      rw [hc.2] at hs
      obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      simp only [List.getElem?_cons_succ, List.getElem?_map, Nat.add_sub_cancel] at hs ⊢
      rw [hs]
      funext x
      simp [uOp, hc.1, stepO]
    · exfalso
      have h1 := hBtwo c (by rw [hBl]; simp)
      have h2 := hBtwo c' (by rw [hBl]; simp)
      have := hinj c c' h1.1 h2.1 (h1.2.trans h2.2.symm)
      rw [hBl, this] at hBnd
      simp at hBnd
  have h := evolveD_eq_compG ss none (fun k x => prodL T (lsOf pos two k) x)
    (fun k => runL (locOp T q₁ q₂ two) (lsOf pos two k).reverse)
    (fun k _ Ψ' => hgrp k Ψ') Ψ
  rw [timeOf, runL_flatMap]
  change evolveD ss _ (stepO none Ψ) = _
  rw [h]
  obtain ⟨q, hq⟩ := hlast
  have hl : (none :: ss.map some).getLast?.join = some (.measX q) := by
    have hne : ss ≠ [] := by rintro rfl; simp at hq
    rw [List.getLast?_cons, List.getLast?_map, hq]
    rfl
  rw [hl]
  rfl

end DiagCirc
