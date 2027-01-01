/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.BiasedNoise.DiagonalCircuit.ECSteps

/-!
# The memory extended rectangle as a product over its locations

The locations of the memory extended rectangle placed before step `k` are listed with the `CZ`
location last (`MemQ.lsMem`), so that it acts first: it carries the `CZ` of step `k - 1`. With
the measurements deferred, the run of the extended rectangle with the location faults `T` is the
product, in time order, of the location operators `T l ∘ U l` (`MemQ.evolveD_eq_runL`).
-/

open Finset PhaseCodeThreshold

namespace DiagCirc

namespace MemQ

variable {Q : Type*} {H : Type*} [AddCommGroup H] [Module ℂ H] {t : ℕ} (M : MemQ Q t)

/-- The locations placed before step `k`, the `CZ` location last. -/
noncomputable def lsMem (k : ℕ) : List (ECLoc t ⊕ ECLoc t) :=
  (univ : Finset (ECLoc t ⊕ ECLoc t)).toList.filter (fun l => M.pos l = k ∧ two t l = false) ++
    (univ : Finset (ECLoc t ⊕ ECLoc t)).toList.filter (fun l => M.pos l = k ∧ two t l = true)

theorem lsMem_nodup (k : ℕ) : (M.lsMem k).Nodup := by
  refine List.Nodup.append ((nodup_toList _).filter _) ((nodup_toList _).filter _) ?_
  intro l hl hl'
  simp only [List.mem_filter, decide_eq_true_eq] at hl hl'
  rw [hl.2.2] at hl'
  exact absurd hl'.2.2 (by simp)

theorem mem_lsMem (l : ECLoc t ⊕ ECLoc t) (k : ℕ) : l ∈ M.lsMem k ↔ M.pos l = k := by
  simp only [lsMem, List.mem_append, List.mem_filter, mem_toList, mem_univ, true_and,
    decide_eq_true_eq]
  cases two t l <;> simp

/-- The time order of the locations: the groups in the order of the steps, each in the order in
which its locations act. -/
noncomputable def timeL (N : ℕ) : List (ECLoc t ⊕ ECLoc t) :=
  (List.range N).flatMap fun k => (M.lsMem k).reverse

/-- **Two `CZ` locations are not placed before the same step.** -/
theorem two_inj {c c' : ECLoc t ⊕ ECLoc t} (hc : two t c = true) (hc' : two t c' = true)
    (h : M.pos c = M.pos c') : c = c' := by
  have hpos1 : ∀ l : ECLoc t, ECQ.lpos l < M.E₁.steps.length := M.E₁.lpos_lt
  rcases c with ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ | ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ <;>
    simp [two, ECQ.ltwo, rtwo] at hc <;>
  rcases c' with ⟨_ | ⟨r', ⟨⟩ | p' | ⟨⟩⟩ | _⟩ | ⟨_ | ⟨r', ⟨⟩ | p' | ⟨⟩⟩ | _⟩ <;>
    simp [two, ECQ.ltwo, rtwo] at hc'
  · obtain ⟨rfl, rfl⟩ := ECQ.two_lpos_inj h
    rfl
  · exfalso
    have := hpos1 (.inr (.inl (r, .inr (.inl p))))
    simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
    omega
  · exfalso
    have := hpos1 (.inr (.inl (r', .inr (.inl p'))))
    simp only [pos, Sum.elim_inl, Sum.elim_inr] at h
    omega
  · simp only [pos, Sum.elim_inr, add_right_inj] at h
    obtain ⟨rfl, rfl⟩ := ECQ.two_lpos_inj h
    rfl

/-- **The step before a `CZ` location is its `CZ`.** -/
theorem getElem?_steps_two {c : ECLoc t ⊕ ECLoc t} (hc : two t c = true) :
    M.steps[M.pos c - 1]? = some (.cz (M.q₁ c) (M.q₂ c)) := by
  rcases c with ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ | ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ <;>
    simp [two, ECQ.ltwo, rtwo] at hc
  · have hlt := M.E₁.lpos_lt (.inr (.inl (r, .inr (.inl p))))
    have h1 := M.E₁.getElem?_steps_lpos r p
    rw [steps, List.getElem?_append_left (by simp only [pos, Sum.elim_inl]; omega)]
    simpa [pos, q₁, q₂, ECQ.lq₁, ECQ.lq₂, rq₁] using h1
  · have h1 := M.E₂.getElem?_steps_lpos r p
    have hge : 1 ≤ ECQ.lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) := by
      simp only [ECQ.lpos, roff]; omega
    rw [steps, List.getElem?_append_right (by simp only [pos, Sum.elim_inr]; omega)]
    simp only [pos, Sum.elim_inr]
    rw [show M.E₁.steps.length + ECQ.lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) - 1 -
      M.E₁.steps.length = ECQ.lpos (.inr (.inl (r, .inr (.inl p))) : ECLoc t) - 1 by omega, h1]
    rfl

/-- **Every `CZ` step is the gate of a `CZ` location placed after it.** -/
theorem exists_two_of_cz {k : ℕ} {a b : Q} (h : M.steps[k]? = some (.cz a b)) :
    ∃ c, two t c = true ∧ M.pos c = k + 1 := by
  by_cases hk : k < M.E₁.steps.length
  · rw [steps, List.getElem?_append_left hk] at h
    obtain ⟨r, p, hp, -, -⟩ := M.E₁.exists_two_of_cz h
    exact ⟨.inl (.inr (.inl (r, .inr (.inl p)))), rfl, hp⟩
  · rw [steps, List.getElem?_append_right (by omega)] at h
    obtain ⟨r, p, hp, -, -⟩ := M.E₂.exists_two_of_cz h
    refine ⟨.inr (.inr (.inl (r, .inr (.inl p)))), rfl, ?_⟩
    simp only [pos, Sum.elim_inr, hp]
    omega

section Run

variable [DecidableEq Q] (T : ECLoc t ⊕ ECLoc t → (Q → Bool) → H →ₗ[ℂ] H)

/-- **Each group of locations is the step before it followed by the faults before the next
step.** -/
theorem runL_lsMem (k : ℕ) (Ψ : HVec Q H) :
    runL (locOp T M.q₁ M.q₂ (two t)) (M.lsMem k).reverse Ψ =
      fapp (fun x => prodL T (M.lsMem k) x)
        (stepO ((none :: M.steps.map some)[k]?.join) Ψ) := by
  set A := (univ : Finset (ECLoc t ⊕ ECLoc t)).toList.filter
    (fun l => M.pos l = k ∧ two t l = false) with hA
  set B := (univ : Finset (ECLoc t ⊕ ECLoc t)).toList.filter
    (fun l => M.pos l = k ∧ two t l = true) with hB
  have hls : M.lsMem k = A ++ B := rfl
  have hAone : ∀ l ∈ A, two t l = false := fun l hl => by
    simp only [hA, List.mem_filter, decide_eq_true_eq] at hl; exact hl.2.2
  have hBtwo : ∀ c ∈ B, two t c = true ∧ M.pos c = k := fun c hc => by
    simp only [hB, List.mem_filter, decide_eq_true_eq] at hc; exact ⟨hc.2.2, hc.2.1⟩
  have hBnd : B.Nodup := (nodup_toList _).filter _
  rw [hls]
  rcases hBl : B with _ | ⟨c, _ | ⟨c', rest⟩⟩
  · rw [List.append_nil, runL_reverse_of_one T M.q₁ M.q₂ (two t) A hAone]
    congr 1
    rcases k with _ | k
    · rfl
    · simp only [List.getElem?_cons_succ, List.getElem?_map]
      rcases hs : M.steps[k]? with _ | s
      · rfl
      · cases s with
        | cz a b =>
          exfalso
          obtain ⟨c, hc, hpc⟩ := M.exists_two_of_cz hs
          have : c ∈ B := by
            simp only [hB, List.mem_filter, mem_toList, mem_univ, true_and, decide_eq_true_eq]
            exact ⟨hpc, hc⟩
          rw [hBl] at this
          simp at this
        | measX q => rfl
  · have hc := hBtwo c (by rw [hBl]; simp)
    rw [runL_group T M.q₁ M.q₂ (two t) A c hAone]
    congr 1
    have hk : 1 ≤ k := by
      rw [← hc.2]
      have h1 := hc.1
      rcases c with ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ | ⟨_ | ⟨r, ⟨⟩ | p | ⟨⟩⟩ | _⟩ <;>
        simp [two, ECQ.ltwo, rtwo] at h1 <;>
        simp only [pos, Sum.elim_inl, Sum.elim_inr, ECQ.lpos, roff] <;> omega
    have hs := M.getElem?_steps_two hc.1
    rw [hc.2] at hs
    obtain ⟨k, rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
    simp only [List.getElem?_cons_succ, List.getElem?_map, Nat.add_sub_cancel] at hs ⊢
    rw [hs]
    funext x
    simp [uOp, hc.1, stepO]
  · exfalso
    have h1 := hBtwo c (by rw [hBl]; simp)
    have h2 := hBtwo c' (by rw [hBl]; simp)
    have := M.two_inj h1.1 h2.1 (h1.2.trans h2.2.symm)
    rw [hBl, this] at hBnd
    simp at hBnd

/-- **The deferred run of the memory extended rectangle is the product of its location
operators in time order.** -/
theorem evolveD_eq_runL (Ψ : HVec Q H) :
    evolveD M.steps (fun k x => prodL T (M.lsMem k) x) Ψ =
      runL (locOp T M.q₁ M.q₂ (two t)) (M.timeL M.steps.length) Ψ := by
  have h := evolveD_eq_compG M.steps none (fun k x => prodL T (M.lsMem k) x)
    (fun k => runL (locOp T M.q₁ M.q₂ (two t)) (M.lsMem k).reverse)
    (fun k _ Ψ' => M.runL_lsMem T k Ψ') Ψ
  rw [timeL, runL_flatMap]
  change evolveD M.steps _ (stepO none Ψ) = _
  rw [h]
  -- the last step is a measurement
  have hlen : M.steps.length = M.E₁.steps.length + (ECQ.nR t + (2 * t + 1)) := by
    rw [steps, List.length_append, M.E₂.length_steps]
  have hlast : M.steps[M.steps.length - 1]? = some (.measX (M.E₂.D (Fin.last (2 * t)))) := by
    have hidx : M.steps.length - 1 = M.E₁.steps.length + (ECQ.nR t + 2 * t) := by
      rw [hlen]; omega
    rw [hidx, steps, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    have := M.E₂.getElem?_steps_data (Fin.last (2 * t))
    simpa using this
  have hl : (none :: M.steps.map some).getLast?.join =
      some (.measX (M.E₂.D (Fin.last (2 * t)))) := by
    rw [List.getLast?_eq_getElem?]
    simp only [List.length_cons, List.length_map, Nat.add_sub_cancel]
    obtain ⟨n, hn⟩ : ∃ n, M.steps.length = n + 1 := ⟨M.steps.length - 1, by rw [hlen]; omega⟩
    rw [hn, List.getElem?_cons_succ, List.getElem?_map]
    rw [hn, Nat.add_sub_cancel] at hlast
    rw [hlast]
    rfl
  rw [hl]
  rfl

end Run

end MemQ

end DiagCirc
