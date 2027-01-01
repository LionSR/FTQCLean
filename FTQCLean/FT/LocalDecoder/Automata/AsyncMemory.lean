/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Automata.AsyncNoise
import FTQCLean.FT.LocalDecoder.Hierarchical.PolylogMemory

/-!
# Quantum memories without a common clock

The machines of `PolylogMemory.lean`, run without a common clock and with one rule for all sites
(`AsyncMachine.lean`), for noise in the stages of the asynchronous run (`AsyncNoise.lean`).

* `asyncFails_iff`: an asynchronous run fails for some faults if and only if the synchronous machine
  fails for the equivalent faults.
* `async_memory`: for every `a ≥ 1` there is `C` such that for arbitrarily large `L` and `T` there
  is a machine whose states have at most `C (log₂ L)²` bits, such that for *every* order of
  activation in which all sites finish, the memory fails with probability at most
  `2 (T+1) L^D exp(-A L^(1-1/a) / 80)`, for all local stochastic noise of rate `exp(-A)`,
  `A ≥ 8160 (D+1)`, on the errors of the stages and the outcomes.
* `card_localState_le`: the local state adds the position, the counter and one more state, that is
  `D log₂ L + log₂ (T + ℓ + 2)` bits and a factor `2`.

The order of activation is fixed before the faults are drawn. The rule is the same function for all
sites and events, but the initial states contain the positions, and no bound is proved for the
number of gates of this function. The counters grow with the number of rounds. The final outcomes,
in the round `T`, are correct, and there are no errors on an edge after an end has made this round.
-/

open Finset Peeling UnionFind Pipeline

namespace LocalDecoder.Memory.Async

open Torus

variable {D L T : ℕ} [NeZero L] {B : Type}

/-- **An asynchronous run fails** if after `K` events the errors times all corrections have a
syndrome or wind around the torus. Every site makes at most `T + 1 + ℓ` rounds. -/
def AsyncFails (M : StreamMachine (Site D L) F2 B SiteAdj)
    (read : ℕ → Site D L → B → Fin D → F2) (T ℓ : ℕ) (e : ℕ → Site D L) (K : ℕ)
    (y : StageFault D L T → F2) : Prop :=
  let total : Edge D L → F2 := fun f => totalError y f +
    ∑ k ∈ range K, applied M read (T + 1 + ℓ) e (stageOutcome y) k f.1 f.2
  ¬ (relBd ends noOpen total = 0 ∧ total ∈ noWinding D L)

/-- **The order of activation does not matter**: if all sites finish, the asynchronous run fails if
and only if the synchronous machine fails for the equivalent faults. -/
theorem asyncFails_iff {M : StreamMachine (Site D L) F2 B SiteAdj}
    {read : ℕ → Site D L → B → Fin D → F2} {ℓ : ℕ} {e : ℕ → Site D L} {K : ℕ}
    (hK : ∀ x, count (T + 1 + ℓ) e K x = T + 1 + ℓ) (y : StageFault D L T → F2) :
    AsyncFails M read T ℓ e K y ↔ MachineFails M read T ℓ (toFault y) := by
  have h : (fun f : Edge D L => totalError y f +
      ∑ k ∈ range K, applied M read (T + 1 + ℓ) e (stageOutcome y) k f.1 f.2) =
        fun f => accum (toFault y) T f + ∑ t ∈ range (T + 1 + ℓ),
          read t f.1 (M.run (outcome (toFault y)) (t + 1) f.1) f.2 := by
    funext f
    rw [sum_applied, hK, accum_toFault_last, outcome_toFault]
  unfold AsyncFails MachineFails
  rw [h]

omit [NeZero L] in
/-- The number of local states. -/
theorem card_localState_le [NeZero L] {κ : Type} [Fintype κ] (bits : κ → B → F2)
    (hbits : ∀ s s', (∀ j, bits j s = bits j s') → s = s') (N : ℕ) :
    Nat.card (LocalState D L N B) ≤ L ^ D * (N + 1) * (2 ^ Fintype.card κ) ^ 2 := by
  classical
  let f : LocalState D L N B → (Site D L × Fin (N + 1)) × ((κ → F2) × (κ → F2)) := fun s =>
    ((s.pos, s.count), (fun j => bits j s.cur, fun j => bits j s.prev))
  have hf : Function.Injective f := by
    intro s s' h
    obtain ⟨h1, h2⟩ := Prod.mk.inj h
    obtain ⟨h3, h4⟩ := Prod.mk.inj h1
    obtain ⟨h5, h6⟩ := Prod.mk.inj h2
    exact LocalState.ext h3 h4 (hbits _ _ fun j => congrFun h5 j) (hbits _ _ fun j => congrFun h6 j)
  refine (Nat.card_le_card_of_injective f hf).trans (le_of_eq ?_)
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  rw [Nat.card_eq_fintype_card]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card, h2]
  ring

omit [NeZero L] in
/-- If every site is activated at least once in every `P` consecutive events, then all sites finish
within `N P` events. -/
theorem count_eq_of_fair {N P : ℕ} {e : ℕ → Site D L} (he : ∀ k x, ∃ j < P, e (k + j) = x)
    (x : Site D L) : count N e (N * P) x = N :=
  le_antisymm (count_le _ x) (le_count he le_rfl x)

open Classical in
/-- **A memory without a common clock.** For every `D` and `a ≥ 1` there is `C` such that for
arbitrarily large `L` and `T` there is a machine with nearest-neighbour signals, `β ≤ C (log₂ L)²`
bits for a state and latency `ℓ < (14D+11) L` with the following property. Let the sites be
activated in any order `e` in which after `K` events every site has made its `T + 1 + ℓ` rounds
(see `count_eq_of_fair`), by the rule `localRule`. For all local stochastic noise of rate
`exp(-A)`, `A ≥ 8160 (D+1)`, on the errors of the stages and the outcomes, the memory fails with
probability at most `2 (T+1) L^D exp(-A L^(1-1/a) / 80)`. -/
theorem async_memory (hD : 0 < D) {a : ℕ} (ha : 1 ≤ a) : ∃ C : ℕ, ∀ X : ℕ,
    ∃ (L T : ℕ) (_ : NeZero L), X ≤ L ∧ X ≤ T ∧
      ∃ (B : Type) (M : StreamMachine (Site D L) F2 B SiteAdj)
        (read : ℕ → Site D L → B → Fin D → F2) (β g ℓ : ℕ), Nonempty (SiteRule M read β g) ∧
        β ≤ C * Nat.log 2 L ^ 2 ∧ g ≤ C * Nat.log 2 L ∧ ℓ < (14 * D + 11) * L ∧
        Nat.card (LocalState D L (T + 1 + ℓ) B) ≤ L ^ D * (T + ℓ + 2) * (2 ^ β) ^ 2 ∧
        ∀ (e : ℕ → Site D L) (K : ℕ), (∀ x, count (T + 1 + ℓ) e K x = T + 1 + ℓ) →
          ∀ A : ℝ, 8160 * ((D : ℝ) + 1) ≤ A → ∀ w : Finset (StageFault D L T) → ℝ,
            IsLocalStochastic w (fun _ => Real.exp (-A)) →
              ∑ Φ with AsyncFails M read T ℓ e K (F2.indicator Φ), w Φ ≤ 2 * (T + 1) * (L : ℝ) ^ D *
                Real.exp (-(A * (L : ℝ) ^ (1 - 1 / (a : ℝ)) / 80)) := by
  obtain ⟨C, hC⟩ := polylog_memory hD ha
  refine ⟨C, fun X => ?_⟩
  obtain ⟨L, T, hL, h1, h2, B, M, read, β, g, ℓ, ⟨rule⟩, h3, h4, h5, h6⟩ := hC X
  refine ⟨L, T, hL, h1, h2, B, M, read, β, g, ℓ, ⟨rule⟩, h3, h4, h5, ?_, ?_⟩
  · let := rule.fin
    have h7 := card_localState_le (D := D) (L := L) rule.bits rule.bits_inj (T + 1 + ℓ)
    rw [show Fintype.card rule.κ = β from rule.card_κ] at h7
    refine h7.trans (le_of_eq ?_)
    ring
  intro e K hK A hA w hw
  have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
  have hA0 : 0 ≤ A := by nlinarith
  -- the equivalent faults
  have h7 := isLocalStochastic_toFault (q := Real.exp (-A / 2)) hw (Real.exp_nonneg _)
    (Real.exp_nonneg _) (Real.exp_le_one_iff.2 (by linarith)) (le_of_eq (by
      rw [← Real.exp_natCast_mul]; congr 1; push_cast; ring))
  have hrate : ((2 * D + 3 : ℕ) : ℝ) * Real.exp (-A / 2) ≤ Real.exp (-(A / 4)) := by
    have h8 : ((2 * D + 3 : ℕ) : ℝ) ≤ Real.exp (A / 4) := by
      push_cast
      linarith [Real.add_one_le_exp (A / 4)]
    calc _ ≤ Real.exp (A / 4) * Real.exp (-A / 2) := by gcongr
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  have h8 := h6 (A / 4) (by linarith) _ (h7.mono fun _ => hrate)
  rw [sum_pathPushWeight] at h8
  refine le_trans (le_of_eq ?_) (h8.trans (le_of_eq ?_))
  · refine sum_congr ?_ fun _ _ => rfl
    ext Φ
    simp only [mem_filter, mem_univ, true_and]
    rw [asyncFails_iff hK, chi_faultSet]
  · congr 3
    ring

end LocalDecoder.Memory.Async
