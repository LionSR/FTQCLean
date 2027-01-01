/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.FloodRegister
import FTQCLean.FT.LocalDecoder.Hierarchical.GateDecoder
import FTQCLean.FT.LocalDecoder.Automata.InvariantDecoder

/-!
# A memory whose sites are all alike and have no clock

An `InvariantMachine` is one initial state, one rule and one output function. The rule computes the
new state of a site from its outcome, its state and the states of its `2D` neighbours. It does not
see the position of the site or the number of the round, and there is no other data: the sites are
alike at the beginning and at all times.

* `floodMachine`: every site keeps the recent changes of the outcomes around it, by relative
  position, each with a delay equal to its distance; `run_floodMachine` describes its state.
* `outcomes`: the measured outcomes. After the round `T` there are no further errors and the
  outcomes are correct, but they are still measured, since a machine without a clock cannot know
  that the noise has stopped.
* `decode`: the output function, the decoder `eqCorr` applied to the window around the site.
* `total_eq`: without a dense witness the corrections of all rounds add up to those of the decoder
  on the whole space-time, so that the memory does not fail (`not_runFails`).
-/

open Finset Peeling UnionFind UnionFind.Cayley

namespace LocalDecoder.Memory.Invariant

open Torus

variable {D L T P : ℕ}

/-- **A machine without positions and without a clock.** -/
structure InvariantMachine (D : ℕ) (B : Type) where
  /-- the initial state of every site -/
  init : B
  /-- the new state, from the outcome, the state and the states of the neighbours -/
  rule : F2 → B → (Fin D × Bool → B) → B
  /-- the correction on the edges `(x, i)` of the site -/
  out : B → Fin D → F2

/-- The states after the rounds `0, …, t - 1` with the outcomes `m`. -/
def InvariantMachine.run {B : Type} (M : InvariantMachine D B) (m : ℕ → Site D L → F2) :
    ℕ → Site D L → B
  | 0 => fun _ => M.init
  | t + 1 => fun x => M.rule (m t x) (M.run m t x) fun d => M.run m t (nbSite x d)

/-! ### Spreading the outcomes -/

/-- The changes of the outcomes by relative position and age, and the last outcome. -/
abbrev Window (D r W : ℕ) : Type := ((Fin D → Fin (2 * r + 1)) → Fin W → F2) × F2

/-- One step towards zero in the direction `i`. -/
def pull {r : ℕ} (k : Fin D → Fin (2 * r + 1)) (i : Fin D) (h : disp k i ≠ 0) :
    Fin D → Fin (2 * r + 1) :=
  Function.update k i ⟨(nearer (disp k i) + r).toNat, by
    have := (k i).isLt
    unfold nearer disp at *
    split_ifs <;> omega⟩

theorem disp_pull {r : ℕ} (k : Fin D → Fin (2 * r + 1)) (i : Fin D) (h : disp k i ≠ 0) :
    disp (pull k i h) = Function.update (disp k) i (nearer (disp k i)) := by
  funext j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    unfold disp pull
    rw [Function.update_self]
    have := (k j).isLt
    unfold disp at h
    simp only [nearer, disp]
    split_ifs <;> omega
  · rw [Function.update_of_ne hj]
    unfold disp pull
    rw [Function.update_of_ne hj]

open Classical in
/-- **The spreading machine**, with an arbitrary output function. -/
noncomputable def floodMachine (D r W : ℕ) (out : Window D r W → Fin D → F2) :
    InvariantMachine D (Window D r W) where
  init := (fun _ _ => 0, 0)
  rule a s β := (fun k d => if h : ∃ i, disp k i ≠ 0 then
      (β (h.choose, decide (0 < disp k h.choose))).1 (pull k h.choose h.choose_spec) d
    else if (d : ℕ) = 0 then a + s.2 else s.1 k ⟨d - 1, by omega⟩, a)
  out := out

theorem stepSite_eq_nbSite (x : Site D L) (i : Fin D) (d : ℤ) :
    nbSite x (i, decide (0 < d)) = stepSite x i (stepSign d) := by
  unfold nbSite stepSite stepSign
  by_cases h : 0 < d
  · simp [h]
  · simp [h, sub_eq_add_neg, Pi.single_neg]

/-- **The state of the spreading machine.** -/
theorem run_floodMachine {r W : ℕ} (out : Window D r W → Fin D → F2) (m : ℕ → Site D L → F2)
    (t : ℕ) : ∀ x : Site D L, (floodMachine D r W out).run m t x =
      (fun k (d : Fin W) => if len1 (disp k) + d < t then
          change m (t - 1 - (len1 (disp k) + d)) (moved x (disp k)) else 0,
        if t = 0 then 0 else m (t - 1) x) := by
  classical
  induction t with
  | zero => intro x; rfl
  | succ t ih =>
    intro x
    change (floodMachine D r W out).rule (m t x) _ _ = _
    simp only [ih]
    refine Prod.ext (funext fun k => funext fun d => ?_) (by simp [floodMachine])
    by_cases hk : ∃ i, disp k i ≠ 0
    · -- the entry comes from a neighbour
      refine (dite_eq_left hk).trans ?_
      dsimp only
      have hi := hk.choose_spec
      have hlen := len1_update hi
      rw [← disp_pull k _ hi] at hlen
      rw [stepSite_eq_nbSite, disp_pull k _ hi, moved_stepSite, ← disp_pull k _ hi, ← hlen]
      by_cases hc : len1 (disp (pull k hk.choose hi)) + d < t
      · rw [ite_eq_left hc, ite_eq_left (by omega)]
        congr 1
        omega
      · rw [ite_eq_right hc, ite_eq_right (by omega)]
    · refine (dite_eq_right hk).trans ?_
      push Not at hk
      have h0 : len1 (disp k) = 0 := sum_eq_zero fun i _ => by rw [hk i]; rfl
      have hx : moved x (disp k) = x := funext fun i => by simp [moved, hk i]
      dsimp only
      rw [h0, hx]
      by_cases hd : (d : ℕ) = 0
      · rw [ite_eq_left hd, hd, ite_eq_left (Nat.succ_pos t)]
        rfl
      · rw [ite_eq_right hd]
        by_cases hc : (d : ℕ) - 1 < t
        · rw [ite_eq_left (by omega), ite_eq_left (by omega)]
          congr 1
          omega
        · rw [ite_eq_right (by omega), ite_eq_right (by omega)]

/-! ### The outcomes, and the faults on the periodic space-time -/

section Outcomes

variable [NeZero L]

/-- **The measured outcomes**: the syndrome of the accumulated errors, flipped by the wrong outcomes
in the rounds before `T`. From the round `T` on, the outcomes are correct, and there are no errors
after the round `T`. -/
def outcomes (z : Fault D L T → F2) (t : ℕ) (x : Site D L) : F2 :=
  relBd ends noOpen (accum z t) x + if h : t < T then z (.inr (x, ⟨t, h⟩)) else 0

/-- **The memory fails** if `ℓ` rounds after the round `T` the errors times all corrections have a
syndrome or wind around the torus. -/
def RunFails {B : Type} (M : InvariantMachine D B) (ℓ : ℕ) (z : Fault D L T → F2) : Prop :=
  let total : Site D L × Fin D → F2 := fun e =>
    accum z T e + ∑ t ∈ range (T + 1 + ℓ), M.out (M.run (outcomes z) (t + 1) e.1) e.2
  ¬ (relBd ends noOpen total = 0 ∧ total ∈ noWinding D L)

/-- The errors of the round `n`. -/
def errAt (z : Fault D L T → F2) (n : ℕ) : Site D L × Fin D → F2 :=
  if h : n < T + 1 then dataErr z ⟨n, h⟩ else 0

/-- The wrong outcomes of the round `n`. -/
def flipAt (z : Fault D L T → F2) (n : ℕ) (x : Site D L) : F2 :=
  if h : n < T then z (.inr (x, ⟨n, h⟩)) else 0

omit [NeZero L] in
theorem accum_eq_sum (z : Fault D L T → F2) (n : ℕ) :
    accum z n = ∑ s ∈ range (n + 1), errAt z s := by
  have h : accum z n = ∑ s ∈ range (T + 1), if s ≤ n then errAt z s else 0 := by
    unfold accum
    rw [sum_filter, ← Fin.sum_univ_eq_sum_range (fun s => if s ≤ n then errAt z s else 0) (T + 1)]
    refine sum_congr rfl fun s _ => ?_
    rw [errAt, dite_eq_left s.isLt]
  rw [h, ← sum_filter]
  have h1 : ∀ s, T + 1 ≤ s → errAt z s = 0 := fun s hs => dite_eq_right (not_lt.2 hs)
  refine sum_subset (fun s hs => ?_) fun s hs hs' => h1 s ?_
  · have := (mem_filter.1 hs).2
    exact mem_range.2 (by omega)
  · by_contra hlt
    refine hs' (mem_filter.2 ⟨mem_range.2 (not_le.1 hlt), ?_⟩)
    have := mem_range.1 hs
    omega

/-- The changes of the outcomes come from the faults of the round and the wrong outcomes of the
round before. -/
theorem change_outcomes (z : Fault D L T → F2) (n : ℕ) (x : Site D L) :
    change (outcomes z) n x = relBd ends noOpen (errAt z n) x + flipAt z n x +
      if n = 0 then 0 else flipAt z (n - 1) x := by
  unfold change
  by_cases hn : n = 0
  · subst hn
    simp only [ite_true, add_zero, outcomes, accum_eq_sum, flipAt, zero_add, sum_range_one]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    rw [ite_eq_right hn, ite_eq_right hn, Nat.succ_sub_one]
    change relBd ends noOpen (accum z (n + 1)) x + flipAt z (n + 1) x +
      (relBd ends noOpen (accum z n) x + flipAt z n x) = _
    rw [accum_eq_sum z (n + 1), sum_range_succ, ← accum_eq_sum, map_add, Pi.add_apply]
    have h := F2.add_self (relBd ends noOpen (accum z n) x)
    linear_combination h

/-- After the round `T` nothing changes. -/
theorem change_outcomes_late (z : Fault D L T → F2) {n : ℕ} (hn : T < n) (x : Site D L) :
    change (outcomes z) n x = 0 := by
  rw [change_outcomes, errAt, dite_eq_right (by omega), flipAt, dite_eq_right (by omega), flipAt,
    dite_eq_right (by omega), ite_self, map_zero]
  simp

/-- **The faults on the periodic space-time.** -/
def ext (P : ℕ) (z : Fault D L T → F2) : Cyl D L P × Option (Fin D) → F2
  | ((x, s), none) => flipAt z s.val x
  | ((x, s), some i) => errAt z s.val (x, i)

variable [NeZero P]

/-- **The syndrome of the faults on the periodic space-time is the change of the outcomes.** -/
theorem relBd_ext (hP : T + 2 ≤ P) (z : Fault D L T → F2) {n : ℕ} (hn : n < P) (x : Site D L) :
    relBd (cayEnds (dir D L P)) closed (ext P z) (x, (n : ZMod P)) =
      change (outcomes z) n x := by
  have h1 : ((n : ZMod P) - 1).val = if n = 0 then P - 1 else n - 1 := by
    split_ifs with h0
    · rw [h0, Nat.cast_zero, zero_sub]
      have h2 : (-1 : ZMod P) = ((P - 1 : ℕ) : ZMod P) := by
        rw [Nat.cast_pred (NeZero.pos P), ZMod.natCast_self, zero_sub]
      rw [h2, ZMod.val_natCast_of_lt (by omega)]
    · rw [← Nat.cast_pred (Nat.pos_of_ne_zero h0), ZMod.val_natCast_of_lt (by omega)]
  rw [relBd_cay, Fintype.sum_option, change_outcomes, relBd_torus]
  have h2 : ext P z ((x, (n : ZMod P)) - dir D L P none, none) =
      if n = 0 then 0 else flipAt z (n - 1) x := by
    change flipAt z ((n : ZMod P) - 1).val (x - 0) = _
    rw [h1, sub_zero]
    split_ifs
    · exact dite_eq_right (by omega)
    · rfl
  have h3 : ext P z ((x, (n : ZMod P)), none) = flipAt z n x := by
    change flipAt z (n : ZMod P).val x = _
    rw [ZMod.val_natCast_of_lt hn]
  have h4 : ∀ i, ext P z ((x, (n : ZMod P)), some i) +
      ext P z ((x, (n : ZMod P)) - dir D L P (some i), some i) =
        errAt z n (x, i) + errAt z n (x - Pi.single i 1, i) := by
    intro i
    change errAt z (n : ZMod P).val (x, i) +
      errAt z ((n : ZMod P) - 0).val (x - Pi.single i 1, i) = _
    rw [sub_zero, ZMod.val_natCast_of_lt hn]
  rw [h2, h3, sum_congr rfl fun i _ => h4 i]
  ring

theorem sum_zmod (f : ZMod P → F2) (c : ZMod P) :
    ∑ t ∈ range P, f ((t : ZMod P) + c) = ∑ s, f s := by
  refine sum_bij (fun t _ => (t : ZMod P) + c) (fun _ _ => mem_univ _) (fun t ht t' ht' h => ?_)
    (fun s _ => ⟨(s - c).val, mem_range.2 (ZMod.val_lt _), ?_⟩) fun _ _ => rfl
  · have h1 := congrArg ZMod.val (add_right_cancel h)
    rwa [ZMod.val_natCast_of_lt (mem_range.1 ht), ZMod.val_natCast_of_lt (mem_range.1 ht')] at h1
  · rw [ZMod.natCast_zmod_val, sub_add_cancel]

omit [NeZero L] in
/-- The total error. -/
theorem timeSum_ext (hP : T + 1 ≤ P) (z : Fault D L T → F2) : timeSum (ext P z) = accum z T := by
  funext e
  unfold timeSum
  rw [← sum_zmod _ 0, accum_eq_sum, Finset.sum_apply]
  have h1 : ∀ t ∈ range P, ext P z ((e.1, (t : ZMod P) + 0), some e.2) = errAt z t e := by
    intro t ht
    change errAt z ((t : ZMod P) + 0).val e = _
    rw [add_zero, ZMod.val_natCast_of_lt (mem_range.1 ht)]
  rw [sum_congr rfl h1]
  symm
  refine sum_subset (fun t ht => mem_range.2 ?_) fun t _ ht => ?_
  · have := mem_range.1 ht; omega
  · have h2 : errAt z t = 0 := dite_eq_right fun h => ht (mem_range.2 h)
    rw [h2]; rfl

end Outcomes

/-! ### The output -/

/-- The number of ages in the window with radius `ρ`. -/
def ages (D ρ : ℕ) : ℕ := (D + 2) * ρ + 1

theorem len1_disp_le {r : ℕ} (k : Fin D → Fin (2 * r + 1)) : len1 (disp k) ≤ D * r := by
  calc len1 (disp k) ≤ ∑ _i : Fin D, r := sum_le_sum fun i _ => by
        have := (k i).isLt; unfold disp; omega
    _ = D * r := by simp

/-- The entry of the window at the relative position `k` and the layer `b`. -/
def entry {ρ : ℕ} (s : Window D ρ (ages D ρ))
    (kb : (Fin D → Fin (2 * ρ + 1)) × Fin (2 * ρ + 1)) : F2 :=
  s.1 kb.1 ⟨(D + 2) * ρ - kb.2 - len1 (disp kb.1), by unfold ages; omega⟩

open Classical in
/-- The syndrome in the window around a site, written around the origin. The layer in the middle is
`(D + 1) ρ` rounds old. -/
noncomputable def winSyn (L P : ℕ) {ρ : ℕ} (s : Window D ρ (ages D ρ)) (u : Cyl D L P) : F2 :=
  if h : ∃ kb : (Fin D → Fin (2 * ρ + 1)) × Fin (2 * ρ + 1), u.1 = moved 0 (disp kb.1) ∧
      u.2 = (((kb.2 : ℕ) - ρ : ℤ) : ZMod P) then
    entry s h.choose
  else 0

variable [NeZero L] [NeZero P]

/-- **The output function**: the decoder on the window around the site. -/
noncomputable def decode (L P R : ℕ) [NeZero L] [NeZero P]
    (s : Window D (6 * R) (ages D (6 * R))) (i : Fin D) : F2 :=
  eqCorr (dir D L P) (winSyn L P s) (3 * R) (0, some i)

omit [NeZero L] [NeZero P] in
/-- An entry of the window after the round `t`. -/
theorem winSyn_run {ρ : ℕ} (out : Window D ρ (ages D ρ) → Fin D → F2) (m : ℕ → Site D L → F2)
    (t : ℕ) (x : Site D L) (u : Cyl D L P) :
    winSyn L P ((floodMachine D ρ (ages D ρ) out).run m (t + 1) x) u = 0 ∧
        ¬ CylNear ρ 0 u ∨
      ∃ a ≤ (D + 2) * ρ, u.2 = (((D + 1) * ρ : ℕ) : ZMod P) - (a : ZMod P) ∧
        winSyn L P ((floodMachine D ρ (ages D ρ) out).run m (t + 1) x) u =
          if a ≤ t then change m (t - a) (u.1 + x) else 0 := by
  unfold winSyn
  by_cases h : ∃ kb : (Fin D → Fin (2 * ρ + 1)) × Fin (2 * ρ + 1), u.1 = moved 0 (disp kb.1) ∧
      u.2 = (((kb.2 : ℕ) - ρ : ℤ) : ZMod P)
  · right
    rw [dite_eq_left h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    generalize h.choose = kb at h1 h2 ⊢
    obtain ⟨k, b⟩ := kb
    have hb := b.isLt
    have hk := len1_disp_le k
    have h3 : (D + 2) * ρ = D * ρ + 2 * ρ := by ring
    have h4 : (D + 1) * ρ = D * ρ + ρ := by ring
    dsimp only at h1 h2 ⊢
    refine ⟨(D + 2) * ρ - b, Nat.sub_le _ _, ?_, ?_⟩
    · rw [h2, Nat.cast_sub (by omega), h3, h4]
      push_cast
      ring
    · unfold entry
      rw [run_floodMachine]
      dsimp only
      have h5 : len1 (disp k) + ((D + 2) * ρ - b - len1 (disp k)) = (D + 2) * ρ - b := by omega
      have h6 : u.1 + x = moved x (disp k) := by
        rw [h1]; funext i; simp [moved, add_comm]
      rw [h5, h6]
      by_cases hc : (D + 2) * ρ - b ≤ t
      · rw [ite_eq_left (by omega), ite_eq_left hc]
        congr 1
      · rw [ite_eq_right (by omega), ite_eq_right hc]
  · left
    refine ⟨dite_eq_right h, fun ⟨h1, n, hn, h2⟩ => h ?_⟩
    choose d hd hdx using h1
    have hd' : ∀ i, -(ρ : ℤ) ≤ d i ∧ d i ≤ ρ := fun i => abs_le.1 (hd i)
    rw [abs_le] at hn
    refine ⟨(fun i => ⟨(d i + ρ).toNat, by have := hd' i; omega⟩, ⟨(n + ρ).toNat, by omega⟩),
      funext fun i => ?_, ?_⟩
    · have := hd' i
      rw [hdx i]
      simp only [moved, disp]
      congr 2
      omega
    · rw [h2]
      change (0 : ZMod P) + _ = _
      rw [zero_add]
      congr 1
      simp only
      omega

/-- Without syndrome there is no correction. -/
theorem eqCorr_zero (n : ℕ) (e : Cyl D L P × Option (Fin D)) :
    eqCorr (dir D L P) (0 : Cyl D L P → F2) n e = 0 := by
  by_contra h
  have h1 : ∀ n, halves (cayEnds (dir D L P)) closed (0 : Cyl D L P → F2) ∅ n = ∅ := by
    intro n
    induction n with
    | zero => simp [halves_zero, initHalves]
    | succ n ih =>
      rw [halves_succ, ih]
      refine grow_eq_of_forall_not_isOdd fun p hp => ?_
      have h2 := hp.2
      simp at h2
  have h2 := eqCorr_ne_zero _ h
  rw [mem_grownAt, h1] at h2
  exact absurd h2.1 (notMem_empty _)

variable {R : ℕ}

/-- The machine with the output function `decode`. -/
noncomputable def machineOf (D L P R : ℕ) [NeZero L] [NeZero P] :
    InvariantMachine D (Window D (6 * R) (ages D (6 * R))) :=
  floodMachine D (6 * R) (ages D (6 * R)) (decode L P R)

/-- **The corrections of the round `t`** are those of the decoder on the whole space-time for the
layer `t - 6 (D+1) R`. -/
theorem out_eq (hR : 1 ≤ R) (hP : T + 1 + (D + 2) * (6 * R) ≤ P) {z : Fault D L T → F2}
    (h : Sparse R (ext P z)) {t : ℕ} (ht : t < P) (x : Site D L) (i : Fin D) :
    decode L P R ((machineOf D L P R).run (outcomes z) (t + 1) x) i =
      eqCorr (dir D L P) (relBd (cayEnds (dir D L P)) closed (ext P z)) (3 * R)
        ((x, (t : ZMod P) + -(((D + 1) * (6 * R) : ℕ) : ZMod P)), some i) := by
  set g : Cyl D L P := (x, (t : ZMod P) + -(((D + 1) * (6 * R) : ℕ) : ZMod P)) with hg
  set s := (machineOf D L P R).run (outcomes z) (t + 1) x with hs
  have hpos : 2 ≤ (D + 2) * (6 * R) := by nlinarith
  rw [eqCorr_congr_of_sparse hR h (σ' := fun u => winSyn L P s (u - g)) fun u hu => ?_]
  · have h1 := eqCorr_shift (dir D L P) (fun u => winSyn L P s (u - g)) (3 * R) g (0, some i)
    simp only [add_sub_cancel_right, zero_add] at h1
    exact h1
  · -- the window contains the syndrome near the edge
    have hu' : CylNear (6 * R) 0 (u - g) := by
      obtain ⟨h1, n, hn, h2⟩ := hu
      refine ⟨fun j => ?_, n, hn, ?_⟩
      · obtain ⟨n, hn, h1⟩ := h1 j
        refine ⟨n, hn, ?_⟩
        change u.1 j - x j = 0 + _
        rw [h1]
        change x j + _ - x j = _
        ring
      · change u.2 - g.2 = 0 + _
        rw [h2]
        change g.2 + _ - g.2 = _
        ring
    rcases winSyn_run (P := P) (decode L P R) (outcomes z) t x (u - g) with h1 | ⟨a, ha, h1, h2⟩
    · exact absurd hu' h1.2
    · refine Eq.trans ?_ h2.symm
      have h3 : u.2 = (t : ZMod P) - (a : ZMod P) := by
        have h4 : u.2 - ((t : ZMod P) + -(((D + 1) * (6 * R) : ℕ) : ZMod P)) = _ := h1
        linear_combination h4
      have h5 : (u - g).1 + x = u.1 := sub_add_cancel u.1 x
      rw [h5]
      split_ifs with hat
      · have h6 : u = (u.1, ((t - a : ℕ) : ZMod P)) :=
          Prod.ext rfl (by rw [h3, Nat.cast_sub hat])
        rw [h6, relBd_ext (by omega) z (by omega)]
      · have h6 : u = (u.1, ((P - (a - t) : ℕ) : ZMod P)) :=
          Prod.ext rfl (by
            rw [h3, Nat.cast_sub (by omega), Nat.cast_sub (by omega), ZMod.natCast_self]; ring)
        rw [h6, relBd_ext (by omega) z (by omega), change_outcomes_late z (by omega)]

/-- **After the last errors have left the window there are no corrections.** -/
theorem out_late (z : Fault D L T → F2) {t : ℕ} (ht : T + 1 + (D + 2) * (6 * R) ≤ t)
    (x : Site D L) (i : Fin D) :
    decode L P R ((machineOf D L P R).run (outcomes z) (t + 1) x) i = 0 := by
  have h1 : winSyn L P ((machineOf D L P R).run (outcomes z) (t + 1) x) = 0 := by
    funext u
    rcases winSyn_run (P := P) (decode L P R) (outcomes z) t x u with h1 | ⟨a, ha, -, h2⟩
    · exact h1.1
    · refine h2.trans ?_
      rw [ite_eq_left (by omega), change_outcomes_late z (by omega)]
      rfl
  unfold decode
  rw [h1]
  exact eqCorr_zero _ _

/-- **All corrections together** are those of the decoder on the whole space-time. -/
theorem total_eq (hR : 1 ≤ R) (hP : T + 1 + (D + 2) * (6 * R) ≤ P) {z : Fault D L T → F2}
    (h : Sparse R (ext P z)) :
    (fun e : Site D L × Fin D => accum z T e + ∑ t ∈ range (T + 1 + (D + 2) * (6 * R)),
      (machineOf D L P R).out ((machineOf D L P R).run (outcomes z) (t + 1) e.1) e.2) =
    timeSum (ext P z + eqCorr (dir D L P) (relBd (cayEnds (dir D L P)) closed (ext P z))
      (3 * R)) := by
  funext e
  have h1 : ∀ y y' : Cyl D L P × Option (Fin D) → F2,
      timeSum (y + y') e = timeSum y e + timeSum y' e := fun y y' => sum_add_distrib
  rw [h1, timeSum_ext (by omega)]
  congr 1
  unfold timeSum
  rw [← sum_zmod _ (-(((D + 1) * (6 * R) : ℕ) : ZMod P))]
  change ∑ t ∈ _, decode L P R ((machineOf D L P R).run (outcomes z) (t + 1) e.1) e.2 = _
  rw [sum_subset (range_subset_range.2 hP) fun t _ ht => out_late z
    (not_lt.1 fun h => ht (mem_range.2 h)) _ _]
  exact sum_congr rfl fun t ht => out_eq hR hP h (mem_range.1 ht) _ _

/-- **Without a dense witness the memory does not fail.** -/
theorem not_runFails (hR : 1 ≤ R) (hL : 3 * R < L) (hP : T + 1 + (D + 2) * (6 * R) ≤ P)
    {z : Fault D L T → F2} (h : Sparse R (ext P z)) :
    ¬ RunFails (machineOf D L P R) ((D + 2) * (6 * R)) z := by
  have hP' : 3 * R < P := by nlinarith
  unfold RunFails
  rw [total_eq hR hP h]
  refine not_not.2 ⟨?_, timeSum_mem_of_sparse hR hL hP' h⟩
  funext y
  rw [relBd_timeSum, map_add, relBd_eqCorr_of_sparse hL hP' h, F2.vec_add_self]
  simp

end LocalDecoder.Memory.Invariant
