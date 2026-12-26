/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.ZMod.Defs
import Mathlib.Tactic.Ring

/-!
# Space-time cellular automata in real time

A decoder for repeated measurements is run on a space-time graph: sites `X` and layers
`s = 0, …, T`, one for each round of measurements. Let a cellular automaton act on this graph, so
that the state of `(x, s)` after step `n + 1` is a function of the states after step `n` at the
sites equal or adjacent to `x` in the layers `s - 1`, `s`, `s + 1` (`LocalRule`). The layers arrive
one after the other, and a decoder may not wait for the last.

The automaton can be *pipelined*: the step `n` of the layer `s` is carried out in the round
`s + 2n`. Then all states it needs were computed in the round before, or up to two rounds earlier.
This gives a cellular automaton on the sites `X` alone (`StreamMachine`), which

* receives one input at every site and makes one update in every round, so that there is no backlog;
* reads only the states of adjacent sites;
* stores three states of the space-time automaton for each step `n ≤ A` (`pipeline`);
* holds in the round `s + 2A` the state of the layer `s` after `A` steps (`pipeline_read`), exactly.

The rule may depend on the site, the layer and the step, that is, the sites know their coordinates
and have a common clock.
-/

namespace Pipeline

variable {X W I : Type*}

/-- A cellular automaton on the sites `X` in discrete time with an input at every site in every
round: `next t x a β` is the state of `x` after the round `t` if its input is `a` and the states
before are `β`. The states of sites not adjacent to `x` have no influence. -/
structure StreamMachine (X I B : Type*) (Adj : X → X → Prop) where
  /-- the states before the first round -/
  init : X → B
  /-- the update -/
  next : ℕ → X → I → (X → B) → B
  /-- signals travel to adjacent sites only -/
  next_congr : ∀ t x a β β', β x = β' x → (∀ x', Adj x x' → β x' = β' x') →
    next t x a β = next t x a β'

/-- The states after the rounds `0, …, t - 1` with the inputs `m`. -/
def StreamMachine.run {B : Type*} {Adj : X → X → Prop} (M : StreamMachine X I B Adj)
    (m : ℕ → X → I) : ℕ → X → B
  | 0 => M.init
  | t + 1 => fun x => M.next t x (m t x) (M.run m t)

/-- The states of a machine depend only on the inputs received so far. -/
theorem StreamMachine.run_congr {B : Type*} {Adj : X → X → Prop} (M : StreamMachine X I B Adj)
    {m m' : ℕ → X → I} {t : ℕ} (h : ∀ s < t, m s = m' s) : M.run m t = M.run m' t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    funext x
    change M.next t x (m t x) _ = M.next t x (m' t x) _
    rw [ih fun s hs => h s (by omega), h t (by omega)]

variable (Adj : X → X → Prop) (T : ℕ)

/-- `G σ n x s` is the state of the site `x` in the layer `s ≤ T` after `n` steps on the input `σ`.
Initially it depends only on the input at `(x, s)`; in every step it is determined by the states of
the same and adjacent sites in the layers `s - 1`, `s`, `s + 1`. -/
structure LocalRule (G : (ℕ → X → I) → ℕ → X → ℕ → W) (w₀ : X → ℕ → I → W) : Prop where
  zero : ∀ σ x s, s ≤ T → G σ 0 x s = w₀ x s (σ s x)
  succ : ∀ σ σ' n x s, s ≤ T →
    (∀ x' s', (x' = x ∨ Adj x x') → s' ≤ T → s' ≤ s + 1 → s ≤ s' + 1 →
      G σ n x' s' = G σ' n x' s') → G σ (n + 1) x s = G σ' (n + 1) x s

section Construction

variable (G : (ℕ → X → I) → ℕ → X → ℕ → W) (w₀ : X → ℕ → I → W) (A : ℕ)

/-- What the registers hold after the round `t` was processed: the register `(j, n)` holds the state
after `n` steps of the layer `t - 2n - j`, if there is such a layer. -/
def content (σ : ℕ → X → I) (t : ℕ) (x : X) (j : Fin 3) (n : ℕ) : Option W :=
  if 2 * n + j ≤ t ∧ t - (2 * n + j) ≤ T then some (G σ n x (t - (2 * n + j))) else none

open Classical in
/-- The registers of the sites that `x` can read. -/
noncomputable def visible (x : X) (r : X → Fin 3 → Option W) : X → Fin 3 → Option W :=
  fun x' => if x' = x ∨ Adj x x' then r x' else fun _ => none

open Classical in
/-- The rule for the step `n → n + 1`, on the visible registers of step `n`, after the round `t` was
processed. The new state belongs to the layer `t - 2n - 1`. -/
noncomputable def rule (t n : ℕ) (x : X) (r : X → Fin 3 → Option W) : Option W :=
  if h : ∃ σ, visible Adj x r = visible Adj x fun x' j => content T G σ t x' j n then
    content T G h.choose (t + 1) x 0 (n + 1)
  else none

/-- **The pipelined machine.** The state of a site consists of the registers `(j, n)` with `j < 3`
and `n ≤ A`. In each round all registers move on by one place, the input enters step `0`, and one
new state is computed for every step. -/
noncomputable def pipeline : StreamMachine X I (Fin 3 → Fin (A + 1) → Option W) Adj where
  init _ _ _ := none
  next t x a β j n :=
    if j = 0 then
      if hn : (n : ℕ) = 0 then if t ≤ T then some (w₀ x t a) else none
      else rule Adj T G (t - 1) (n - 1) x fun x' j' => β x' j' ⟨n - 1, by omega⟩
    else β x (j - 1) n
  next_congr t x a β β' h0 h := by
    funext j n
    split_ifs
    · rfl
    · rfl
    · have : visible Adj x (fun x' j' => β x' j' ⟨n - 1, by omega⟩) =
          visible Adj x (fun x' j' => β' x' j' ⟨n - 1, by omega⟩) := by
        funext x'
        unfold visible
        split_ifs with hx
        · rcases hx with rfl | hx
          · simp only [h0]
          · simp only [h x' hx]
        · rfl
      unfold rule
      rw [this]
    · rw [h0]

variable {Adj T G w₀ A}

theorem rule_content (hG : LocalRule Adj T G w₀) (σ : ℕ → X → I) (t n : ℕ) (x : X) :
    rule Adj T G t n x (fun x' j => content T G σ t x' j n) =
      content T G σ (t + 1) x 0 (n + 1) := by
  unfold rule
  have h : ∃ σ', visible Adj x (fun x' j => content T G σ t x' j n) =
      visible Adj x fun x' j => content T G σ' t x' j n := ⟨σ, rfl⟩
  rw [dite_eq_left h]
  have hs := h.choose_spec
  set σ' := h.choose
  unfold content
  simp only [Fin.val_zero, add_zero]
  split_ifs with hc
  · obtain ⟨h1, h2⟩ := hc
    congr 1
    refine (hG.succ σ σ' n x _ h2 fun x' s' hx hs' h3 h4 => ?_).symm
    -- the layer `s'` is in the register `t - 2n - s'`
    have hj : t - 2 * n - s' < 3 := by omega
    have h5 := congrFun (congrFun hs x') ⟨t - 2 * n - s', hj⟩
    simp only [visible, ite_eq_left hx] at h5
    unfold content at h5
    have h6 : t - (2 * n + (t - 2 * n - s')) = s' := by omega
    simp only [h6] at h5
    rw [ite_eq_left ⟨by omega, hs'⟩, ite_eq_left ⟨by omega, hs'⟩] at h5
    exact Option.some.inj h5
  · rfl

/-- **The registers hold the states of the space-time automaton.** -/
theorem pipeline_run (hG : LocalRule Adj T G w₀) (σ : ℕ → X → I) (t : ℕ) (x : X) (j : Fin 3)
    (n : Fin (A + 1)) :
    (pipeline Adj T G w₀ A).run σ (t + 1) x j n = content T G σ t x j n := by
  induction t generalizing x j n with
  | zero =>
    -- nothing is stored in a register beyond the input
    have hnone : ∀ (τ : ℕ → X → I) (k : ℕ) (i : Fin 3) (m : ℕ), k ≤ 1 → k < 2 * m + i →
        content T G τ k x i m = none := fun τ k i m _ hk =>
      ite_eq_right fun h => absurd h.1 (by omega)
    change (if j = 0 then _ else (none : Option W)) = _
    split_ifs with hj hn h0T
    · subst hj
      simp [content, hn, hG.zero σ x 0 (Nat.zero_le _)]
    · exact absurd (Nat.zero_le T) h0T
    · subst hj
      rw [hnone σ 0 0 n (by omega) (by simp only [Fin.val_zero]; omega)]
      unfold rule
      split_ifs with h
      · exact hnone _ _ _ _ (by omega) (by simp only [Fin.val_zero]; omega)
      · rfl
    · have h0 : (j : ℕ) ≠ 0 := fun h => hj (Fin.ext h)
      exact (hnone σ 0 j n (by omega) (by omega)).symm
  | succ t ih =>
    change (if j = 0 then _ else (pipeline Adj T G w₀ A).run σ (t + 1) x (j - 1) n) = _
    split_ifs with hj hn hT
    · subst hj
      simp [content, hn, hT, hG.zero σ x (t + 1) hT]
    · subst hj
      simp [content, hn, hT]
    · subst hj
      simp only [Nat.add_sub_cancel]
      have h1 : (fun x' (j' : Fin 3) => (pipeline Adj T G w₀ A).run σ (t + 1) x' j'
          ⟨(n : ℕ) - 1, by omega⟩) = fun x' j' => content T G σ t x' j' (n - 1) := by
        funext x' j'
        exact ih x' j' ⟨(n : ℕ) - 1, by omega⟩
      rw [h1, rule_content hG, Nat.sub_add_cancel (by omega)]
    · rw [ih]
      have h1 : ((j - 1 : Fin 3) : ℕ) + 1 = j := by
        revert hj; revert j; decide
      unfold content
      rw [show 2 * (n : ℕ) + j = 2 * n + ((j - 1 : Fin 3) : ℕ) + 1 by omega,
        Nat.add_sub_add_right]
      simp only [Nat.add_le_add_iff_right]

/-- **Real-time execution.** After the round `s + 2A` was processed, the site `x` holds the state of
`(x, s)` after `A` steps of the space-time automaton. -/
theorem pipeline_read (hG : LocalRule Adj T G w₀) (σ : ℕ → X → I) (x : X) {s : ℕ} (hs : s ≤ T) :
    (pipeline Adj T G w₀ A).run σ (s + 2 * A + 1) x 0 (Fin.last A) = some (G σ A x s) := by
  rw [pipeline_run hG]
  unfold content
  simp only [Fin.val_zero, add_zero, Fin.val_last, Nat.add_sub_cancel]
  rw [ite_eq_left ⟨by omega, hs⟩]

end Construction

end Pipeline
