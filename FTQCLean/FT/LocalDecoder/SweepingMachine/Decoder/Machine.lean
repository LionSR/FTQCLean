/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Automata.InvariantMachine
import FTQCLean.FT.LocalDecoder.SweepingMachine.Decoder.Chain

/-!
# The sweeping machine

The levels `k = 0, …, m` of `Level.lean`, with the widths `20 · 64^k + 2`, are run on top of each
other: the input of the level `0` are the changes of the outcomes, and the input of the level
`k + 1` are the charges handed on by the level `k` in the same round. The correction is the sum of
the corrections of the levels. This is an `InvariantMachine` (`sweeper`): all sites have the same
initial state and the same rule, and there is no clock. The counters are bounded, so that there are
`(16 (N+1)^3)^(m+1) · 2` states with `N = 80 · 64^m + 10` (`card_state`).

`sweeper_corrects`: if the points of the faults have a hierarchy `E 0 ⊇ E 1 ⊇ … ⊇ E (m+1) = ∅` in
which every point of `E k` outside `E (k+1)` is isolated in `E k` at the scale `64^k`, then errors
and corrections cancel exactly.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Sweep

open Torus Memory Memory.Invariant

variable {L : ℕ}

/-! ### Bounded counters -/

/-- The states with counters up to `N`. -/
abbrev Code (N : ℕ) : Type :=
  F2 × Fin (N + 1) × Bool × F2 × Fin (N + 1) × Fin (N + 1) × F2

/-- A counter, stopped at `N`. -/
def cap (N k : ℕ) : Fin (N + 1) := ⟨min k N, by omega⟩

/-- The state with stopped counters. -/
def enc (N : ℕ) (s : Cell) : Code N :=
  (s.q, cap N s.age, s.on, s.b, cap N s.n, cap N s.g, s.o)

/-- The state of a code. -/
def dec {N : ℕ} (c : Code N) : Cell :=
  ⟨c.1, c.2.1, c.2.2.1, c.2.2.2.1, c.2.2.2.2.1, c.2.2.2.2.2.1, c.2.2.2.2.2.2⟩

theorem cap_congr {N k k' : ℕ} (h : min k N = min k' N) : cap N k = cap N k' := Fin.ext h

theorem moving_dec_enc {w N : ℕ} (hN : w ≤ N) (s : Cell) :
    moving w (dec (enc N s)) = moving w s := by
  have h : min s.n N < w ↔ s.n < w := by omega
  unfold moving
  change (if s.on = true ∧ min s.n N < w then s.b else 0) = _
  simp only [h]

/-- **The rule does not notice that the counters are stopped.** -/
theorem enc_next {w N : ℕ} (hN : 4 * w + 1 ≤ N) (a : F2) (s l : Cell) :
    enc N (next w a (dec (enc N s)) (dec (enc N l))) = enc N (next w a s l) := by
  have h1 : (dec (enc N l)).n < w ↔ l.n < w := by change min l.n N < w ↔ _; omega
  have h2 : l.n < w → (dec (enc N l)).n = l.n := fun h => by change min l.n N = _; omega
  have h3 : min (newAge a (dec (enc N s))) N = min (newAge a s) N := by
    unfold newAge
    split_ifs
    · change min (min s.age N + 1) N = _; omega
    · rfl
  have h4 : min (look (dec (enc N l))) N = min (look l) N := by
    unfold look
    change min (if l.q = 1 then 1 else min l.g N + 1) N = _
    split_ifs
    · rfl
    · omega
  have h5 : 2 * w ≤ newAge a (dec (enc N s)) ↔ 2 * w ≤ newAge a s := by omega
  have h6 : 4 * w + 1 ≤ newAge a (dec (enc N s)) ↔ 4 * w + 1 ≤ newAge a s := by omega
  have h7 : w < look (dec (enc N l)) ↔ w < look l := by omega
  have hq : (dec (enc N s)).q = s.q := rfl
  have hon : (dec (enc N l)).on = l.on := rfl
  have hb : (dec (enc N l)).b = l.b := rfl
  have hg := cap_congr h4
  have ha := cap_congr h3
  generalize dec (enc N s) = s' at *
  generalize dec (enc N l) = l' at *
  unfold next
  simp only [h1, h5, h6, h7, hq, hon, hb]
  by_cases h8 : l.on = true ∧ l.n < w
  · rw [ite_eq_left h8, ite_eq_left h8, h2 h8.2]
    simp only [enc]
    rw [hg]
  · rw [ite_eq_right h8, ite_eq_right h8]
    split_ifs
    · simp only [enc]; rw [hg]
    · simp only [enc]; rw [hg]
    · simp only [enc]; rw [hg, ha]

/-! ### The levels -/

/-- The width of the level `k`. -/
def width (k : ℕ) : ℕ := 20 * 64 ^ k + 2

/-- The bound for all counters of the levels `0, …, m`. -/
def bound (m : ℕ) : ℕ := 80 * 64 ^ m + 10

theorem width_le {k m : ℕ} (h : k ≤ m) : 4 * width k + 1 ≤ bound m := by
  have := Nat.pow_le_pow_right (show 0 < 64 by norm_num) h
  unfold width bound
  omega

/-- The new states of the levels in one round: every level hands its output to the next. -/
def cascade (a : F2) (s l : ℕ → Cell) : ℕ → Cell
  | 0 => next (width 0) a (s 0) (l 0)
  | k + 1 => next (width (k + 1)) (cascade a s l k).o (s (k + 1)) (l (k + 1))

/-- The input of the level `k`. -/
def input (N : ℕ) (I : ℕ → ZMod L → F2) : ℕ → ℕ → ZMod L → F2
  | 0 => I
  | k + 1 => handed (width k) N (input N I k)

/-- The state of a site: the coded states of the levels, and the last outcome. -/
abbrev State (m : ℕ) : Type := (Fin (m + 1) → Code (bound m)) × F2

/-- The state of a level. -/
def level {m : ℕ} (s : State m) (k : ℕ) : Cell :=
  if h : k < m + 1 then dec (s.1 ⟨k, h⟩) else empty 0

/-- **The sweeping machine** with the levels `0, …, m`. -/
def sweeper (m : ℕ) : InvariantMachine 1 (State m) where
  init := (fun _ => enc (bound m) (empty (bound m)), 0)
  rule a s β := (fun k => enc (bound m) (cascade (a + s.2) (level s) (level (β (0, false))) k), a)
  out s _ := ∑ k : Fin (m + 1), moving (width k) (dec (s.1 k))

/-- The number of states. -/
theorem card_state (m : ℕ) :
    Fintype.card (State m) = (16 * (bound m + 1) ^ 3) ^ (m + 1) * 2 := by
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, h2]
  congr 2
  ring

/-- The states of the levels. -/
theorem run_sweeper (m : ℕ) (o : ℕ → Site 1 L → F2) (t : ℕ) : ∀ x : Site 1 L,
    (sweeper m).run o t x =
      (fun k : Fin (m + 1) => enc (bound m) (cells (width k) (bound m)
          (input (bound m) (fun t y => change o t fun _ => y) k) t (x 0)),
        if t = 0 then 0 else o (t - 1) x) := by
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    change (sweeper m).rule (o t x) _ _ = _
    simp only [ih]
    have hconst : (fun _ => x 0 : Site 1 L) = x := funext fun i => by rw [Fin.eq_zero i]
    refine Prod.ext (funext fun k => ?_) (by simp [sweeper])
    set I : ℕ → ZMod L → F2 := fun t y => change o t fun _ => y with hI
    have hstep : ∀ k ≤ m, ∀ s l : ℕ → Cell,
        (∀ j ≤ m, s j = dec (enc (bound m)
          (cells (width j) (bound m) (input (bound m) I j) t (x 0)))) →
        (∀ j ≤ m, l j = dec (enc (bound m)
          (cells (width j) (bound m) (input (bound m) I j) t (x 0 - 1)))) →
        enc (bound m) (cascade (I t (x 0)) s l k) =
          enc (bound m) (cells (width k) (bound m) (input (bound m) I k) (t + 1) (x 0)) := by
      intro k
      induction k with
      | zero =>
        intro hk s l hs hl
        unfold cascade
        rw [hs 0 hk, hl 0 hk]
        exact enc_next (width_le hk) _ _ _
      | succ k ihk =>
        intro hk s l hs hl
        have h1 := ihk (by omega) s l hs hl
        have h2 : (cascade (I t (x 0)) s l k).o =
            (cells (width k) (bound m) (input (bound m) I k) (t + 1) (x 0)).o :=
          congrArg (fun c : Code (bound m) => c.2.2.2.2.2.2) h1
        unfold cascade
        rw [hs _ hk, hl _ hk, h2]
        exact enc_next (width_le hk) _ _ _
    have hin : o t x + (if t = 0 then 0 else o (t - 1) x) = I t (x 0) := by
      rw [hI]; simp only [hconst]; rfl
    have hnb : nbSite x (0, false) 0 = x 0 - 1 := by simp [nbSite]
    change enc (bound m) (cascade (o t x + (if t = 0 then 0 else o (t - 1) x)) _ _ k) = _
    rw [hin]
    refine hstep k (Nat.lt_succ_iff.1 k.isLt) _ _ (fun j hj => ?_) fun j hj => ?_
    · exact dite_eq_left (Nat.lt_succ_of_le hj)
    · refine (dite_eq_left (Nat.lt_succ_of_le hj)).trans ?_
      simp only [hnb]

/-- The corrections of a round. -/
theorem out_sweeper (m : ℕ) (o : ℕ → Site 1 L → F2) (t : ℕ) (x : Site 1 L) (i : Fin 1) :
    (sweeper m).out ((sweeper m).run o (t + 1) x) i =
      ∑ k ∈ range (m + 1), moves (width k) (bound m)
        (input (bound m) (fun t y => change o t fun _ => y) k) t (x 0) := by
  rw [run_sweeper]
  change ∑ k : Fin (m + 1), moving (width k) (dec (enc (bound m) _)) = _
  rw [← Fin.sum_univ_eq_sum_range (fun k => moves (width k) (bound m)
    (input (bound m) (fun t y => change o t fun _ => y) k) t (x 0)) (m + 1)]
  refine sum_congr rfl fun k _ => ?_
  have := width_le (Nat.lt_succ_iff.1 k.isLt)
  exact moving_dec_enc (by omega) _

/-! ### Correctness -/

/-- **A hierarchy of isolated points**: every point of `E k` outside `E (k + 1)` has the points of
`E k` within distance `248 · 64^k` already within distance `8 · 64^k`. -/
structure Hierarchy (E : ℕ → Finset (Pt L)) (m : ℕ) : Prop where
  isolated : ∀ k ≤ m, ∀ u ∈ E k, u ∉ E (k + 1) → ∀ v ∈ E k,
    Nr (248 * 64 ^ k) u v → Nr (8 * 64 ^ k) u v
  sub : ∀ k ≤ m, E (k + 1) ⊆ E k
  final : E (m + 1) = ∅

/-- **All levels together.** -/
theorem levels_step [NeZero L] {m : ℕ} (hL : 248 * 64 ^ m ≤ L) {E : ℕ → Finset (Pt L)}
    (hE : Hierarchy E m) {H V I : ℕ → ZMod L → F2} (hbd : ∀ t x, bdy H V t x = I t x)
    (hnear : ∀ p, On H V p → p ∈ E 0) {S : ℕ}
    (hS : ∀ v ∈ E 0, v.1 + (110 * 64 ^ m + 14) ≤ S) {k : ℕ} (hk : k ≤ m + 1) :
    E k ⊆ E 0 ∧ ∃ H' V' : ℕ → ZMod L → F2,
      (∀ t x, bdy H' V' t x = input (bound m) I k t x) ∧
      (∀ p, On H' V' p → ∃ v ∈ E k, Nr (2 * 64 ^ k) v p) ∧
      ∀ x, ∑ t ∈ range S, H' t x = ∑ t ∈ range S, H t x +
        ∑ j ∈ range k, ∑ t ∈ range S, moves (width j) (bound m) (input (bound m) I j) t x := by
  induction k with
  | zero =>
    exact ⟨subset_rfl, H, V, hbd, fun p hp => ⟨p, hnear p hp, nr_refl _ _⟩, fun x => by simp⟩
  | succ k ih =>
    obtain ⟨hsub, H', V', h1, h2, h3⟩ := ih (by omega)
    have hkm : k ≤ m := by omega
    have hpow := Nat.pow_le_pow_right (show 0 < 64 by norm_num) hkm
    have hpos : 1 ≤ 64 ^ k := Nat.one_le_pow _ _ (by norm_num)
    have hw : width k = 2 * (10 * 64 ^ k + 1) := by unfold width; ring
    have hdata : StepData (10 * 64 ^ k + 1) (2 * 64 ^ k) (8 * 64 ^ k) (248 * 64 ^ k) (bound m)
        (E k) (E (k + 1)) H' V' (input (bound m) I k) :=
      { hρ := by omega
        hM := by omega
        hL := by omega
        hN := by have := width_le hkm; omega
        isolated := hE.isolated k hkm
        boundary := h1
        near := h2 }
    obtain ⟨H₁, V₁, h4, h5, h6⟩ := level_step hdata
    refine ⟨(hE.sub k hkm).trans hsub, H₁, V₁, fun t x => ?_, fun p hp => ?_, fun x => ?_⟩
    · rw [h4, ← hw]; rfl
    · obtain ⟨v, hv, h7⟩ := h5 p hp
      exact ⟨v, hv, h7.mono (by rw [pow_succ]; omega)⟩
    · rw [h6 S (fun v hv => ?_) x, h3 x, sum_range_succ, ← hw, add_assoc]
      have := hS v (hsub hv)
      omega

variable {T : ℕ}

/-- The errors of the round `t` on the ring. -/
def errRing (z : Fault 1 L T → F2) (t : ℕ) (x : ZMod L) : F2 := errAt z t (fun _ => x, 0)

/-- The wrong outcomes of the round `t` on the ring. -/
def flipRing (z : Fault 1 L T → F2) (t : ℕ) (x : ZMod L) : F2 := flipAt z t fun _ => x

/-- The changes of the outcomes are the boundary of the faults. -/
theorem bdy_faults [NeZero L] (z : Fault 1 L T → F2) (t : ℕ) (x : ZMod L) :
    bdy (errRing z) (flipRing z) t x = change (outcomes z) t fun _ => x := by
  rw [change_outcomes, relBd_torus, Fin.sum_univ_one]
  have h : (fun _ => x : Site 1 L) - Pi.single 0 1 = fun _ => x - 1 := by
    funext i; rw [Fin.eq_zero i]; simp
  rw [h]
  rfl

/-- **The sweeping machine corrects hierarchical faults.** -/
theorem sweeper_corrects [NeZero L] {m : ℕ} (hL : 248 * 64 ^ m ≤ L) {z : Fault 1 L T → F2}
    {E : ℕ → Finset (Pt L)} (hE : Hierarchy E m)
    (hz : ∀ p, On (errRing z) (flipRing z) p → p ∈ E 0) (hT : ∀ v ∈ E 0, v.1 ≤ T) :
    ¬ RunFails (sweeper m) (110 * 64 ^ m + 13) z := by
  set S := T + 1 + (110 * 64 ^ m + 13) with hS
  obtain ⟨-, H', V', -, h2, h3⟩ := levels_step hL hE (bdy_faults z) hz (S := S)
    (fun v hv => by have := hT v hv; omega) (k := m + 1) le_rfl
  have h4 : ∀ t x, H' t x = 0 := fun t x => (F2.eq_zero_or_eq_one _).resolve_right fun h => by
    obtain ⟨v, hv, -⟩ := h2 (t, x) (Or.inl h)
    rw [hE.final] at hv
    exact absurd hv (notMem_empty _)
  have htotal : (fun e : Site 1 L × Fin 1 => accum z T e + ∑ t ∈ range S,
      (sweeper m).out ((sweeper m).run (outcomes z) (t + 1) e.1) e.2) = 0 := by
    funext e
    obtain ⟨x, i⟩ := e
    have hconst : (fun _ => x 0 : Site 1 L) = x := funext fun i => by rw [Fin.eq_zero i]
    have h5 := h3 (x 0)
    simp only [h4, sum_const_zero] at h5
    have h6 : accum z T (x, i) = ∑ t ∈ range S, errRing z t (x 0) := by
      rw [accum_eq_sum, Finset.sum_apply]
      refine (sum_congr rfl fun t _ => ?_).trans (sum_subset (range_subset_range.2 (by omega))
        fun t _ ht => ?_)
      · unfold errRing; rw [hconst, Fin.eq_zero i]
      · have : errAt z t = 0 := dite_eq_right fun h => ht (mem_range.2 h)
        unfold errRing
        rw [this]; rfl
    simp only [out_sweeper]
    rw [h6, sum_comm]
    exact h5.symm
  unfold RunFails
  rw [htotal]
  exact not_not.2 ⟨map_zero _, Submodule.zero_mem _⟩

end LocalDecoder.Sweep
