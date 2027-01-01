/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.ClassicalRepetition
import FTQCLean.FT.Gadget.GenericThreshold

/-!
# The probabilistic threshold for classical computation with the repetition code

Gottesman's Section 15.3.1 replaces the classical processing of the gadgets by circuits acting on
classical data, protected by the repetition code: "Perform three (or more) copies of the
computation and periodically compare the current states of the copies, taking the majority for
any bit where they disagree" (p. 287), and "there is still a threshold" (p. 289).
`FTQCLean.FT.MeasurementFree.ClassicalRepetition` proves the combinatorial core
(`ClassicalFT.ft_run`, `ClassicalFT.decode_run_enc`): the computation in rounds (a transversal
segment, then majority error correction of every bit) decodes correctly whenever every window
(the error correction of the previous round, the segment and the error correction of the round)
has fewer than `n / 2` faults. This file supplies the correspondence between fault paths and
faulty runs and the union bound over the windows.

**Locations and fault paths.** The encoded computation of segments `segs : Fin R → List CGate`
is cut into parts, `(r, false)` the transversal segment `r` and `(r, true)` the error correction
after it; its locations (`ClassicalFT.Loc`) are the gates of the parts. A faulty run is
determined by a choice `f` of what every location does (`none`: the gate is fault-free;
`some v`: the gate writes the arbitrary values `v` on its support), and `ClassicalFT.faultyRun`
assembles the faulty runs of the rounds. Its fault path `faultSet f` is the set of faulty
locations. If a fault path `Φ` contains `faultSet f` and every window has fewer than `n / 2`
locations of `Φ`, the run decodes to the ideal output (`ClassicalFT.decode_faultyRun`).

**The probabilistic threshold.** Under local stochastic noise with rates at most `q`
(Definition 14.1, `IsLocalStochastic`), the probability of the fault paths for which some faulty
run (any choice of the faulty values) decodes wrongly is at most
`R * A.choose ⌈n / 2⌉ * q ^ ⌈n / 2⌉` with `A` the largest window (`ClassicalFT.prob_fail_le`),
by the union bound over the `R` windows and `IsLocalStochastic.sum_card_inter_le`. A round of
majority error correction has `2 |B| n (n + 1)` gates (`ClassicalFT.length_ec`), so a window has
at most `n L + 4 |B| n (n + 1)` locations when the segments have at most `L` gates
(`ClassicalFT.card_window_le`, `ClassicalFT.prob_fail_le_of_length_le`); independent noise is a
special case (`ClassicalFT.prob_fail_le_faultWeight`). The bound is `O(q ^ ⌈n / 2⌉)`
(`ClassicalFT.tendsto_failBound`), and for `n ≥ 3` it is below the error rate `q` of a single
location whenever `q` is below `p_th = (R * A.choose ⌈n / 2⌉) ^ (-1 / (⌈n / 2⌉ - 1))`, the
threshold `thresholdRate` of eq. (14.50) (`ClassicalFT.failBound_lt_of_lt_thresholdRate`).

The faults are counted globally in each window, as in `ClassicalFT.ft_run`: a fault anywhere can
spoil one copy of every logical bit, since transversal gates spread a wrong copy `j` to copy `j`
of the other blocks. So `A` grows with the number of logical bits and with `n ^ 2` (majority
error correction recomputes each block `n` times), and this one-level analysis gives a threshold
for a fixed circuit, not one uniform in its size; the book states the threshold without a
quantitative analysis.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.3.1, pp. 286-289; Definition 14.1 and eq. (14.29) for local stochastic noise and the
counting bound, eq. (14.50) for the threshold.

## Main definitions

* `ClassicalFT.assign`: the faulty run of a circuit for a choice of the faulty locations.
* `ClassicalFT.part`, `ClassicalFT.Loc`, `ClassicalFT.roundRun`, `ClassicalFT.faultyRun`,
  `ClassicalFT.faultSet`: the locations and faulty runs of the encoded computation.
* `ClassicalFT.partLocs`, `ClassicalFT.prevLocs`, `ClassicalFT.window`: the windows.

## Main statements

* `ClassicalFT.nfaults_assign`, `ClassicalFT.windowsOK_ofFn`, `ClassicalFT.windowFaults_le`.
* `ClassicalFT.length_trans`, `ClassicalFT.length_ec`, `ClassicalFT.card_window_le`: sizes.
* `ClassicalFT.decode_faultyRun`: fault paths with few faults per window decode correctly.
* `ClassicalFT.prob_fail_le`, `ClassicalFT.prob_fail_le_of_length_le`,
  `ClassicalFT.prob_fail_le_faultWeight`: the probabilistic bound.
* `ClassicalFT.tendsto_failBound`, `ClassicalFT.failBound_lt_of_lt_thresholdRate`: the threshold.
-/

open Finset

namespace ClassicalFT

/-! ### Lists of locations -/

section Lists

variable {ι : Type*}

/-- The faulty run of a circuit `c` in which location `k` does `f k` (`none`: the gate is
fault-free; `some v`: the gate is faulty and writes `v`). -/
def assign (c : List (CGate ι)) (f : Fin c.length → Option (ι → ZMod 2)) : List (FStep ι) :=
  List.ofFn fun k => (c.get k, f k)

theorem map_fst_assign (c : List (CGate ι)) (f : Fin c.length → Option (ι → ZMod 2)) :
    (assign c f).map Prod.fst = c := by
  rw [assign, List.map_ofFn]
  exact List.ofFn_get c

theorem countP_ofFn {α : Type*} (P : α → Bool) : ∀ {m : ℕ} (g : Fin m → α),
    (List.ofFn g).countP P = #(univ.filter fun k => P (g k))
  | 0, g => by simp
  | m + 1, g => by
    rw [List.ofFn_succ, List.countP_cons, countP_ofFn P (fun k => g k.succ), card_filter,
      card_filter, Fin.sum_univ_succ, add_comm]

/-- The number of faults of `assign c f` is the number of locations where `f` is a fault. -/
theorem nfaults_assign (c : List (CGate ι)) (f : Fin c.length → Option (ι → ZMod 2)) :
    nfaults (assign c f) = #(univ.filter fun k => (f k).isSome) :=
  countP_ofFn _ _

theorem forall₂_ofFn {α β : Type*} {P : α → β → Prop} :
    ∀ {m : ℕ} {F : Fin m → α} {G : Fin m → β}, (∀ i, P (F i) (G i)) →
      List.Forall₂ P (List.ofFn F) (List.ofFn G)
  | 0, _, _, _ => by simp
  | m + 1, F, G, h => by
    rw [List.ofFn_succ, List.ofFn_succ]
    exact .cons (h 0) (forall₂_ofFn fun i => h i.succ)

end Lists

/-! ### Window conditions for rounds indexed by `Fin R` -/

section Windows

/-- The number of faults carried into round `r`: those of the error correction of round
`r - 1`, or `a₀` for the first round. -/
def prevFaults {m : ℕ} (a₀ : ℕ) (b : Fin m → ℕ) (r : Fin m) : ℕ :=
  if h : (r : ℕ) = 0 then a₀ else b ⟨r - 1, by omega⟩

theorem windowsOK_ofFn {n : ℕ} : ∀ {m : ℕ} (a₀ : ℕ) (a b : Fin m → ℕ), 2 * a₀ < n →
    (∀ r, 2 * (prevFaults a₀ b r + a r + b r) < n) →
    WindowsOK n a₀ (List.ofFn fun r => (a r, b r))
  | 0, _, _, _, h₀, _ => by simpa [WindowsOK] using h₀
  | m + 1, a₀, a, b, h₀, hw => by
    rw [List.ofFn_succ]
    have h0 := hw 0
    simp only [prevFaults, Fin.val_zero] at h0
    refine ⟨h0, windowsOK_ofFn (b 0) (fun r => a r.succ) (fun r => b r.succ) (by omega)
      fun r => ?_⟩
    have h := hw r.succ
    have hp : prevFaults (b 0) (fun r => b r.succ) r = prevFaults a₀ b r.succ := by
      simp only [prevFaults, Fin.val_succ, Nat.add_one_ne_zero, dite_false, Nat.add_sub_cancel]
      split_ifs with hr
      · congr 1
        exact Fin.ext hr.symm
      · congr 1
        ext
        simp only [Fin.val_succ]
        omega
    rw [hp]
    exact h

end Windows

/-! ### Locations and fault paths of the encoded computation -/

section Locations

variable {B : Type*} [DecidableEq B] [Fintype B] {n R : ℕ}

/-- The parts of the encoded computation of the segments `segs`: part `(r, false)` is the
transversal implementation of segment `r`, part `(r, true)` the error correction after it. -/
noncomputable def part (segs : Fin R → List (CGate B)) : Fin R × Bool → List (CGate (Reg B n))
  | (r, false) => trans (segs r)
  | (_, true) => ec

variable (n) in
/-- The locations of the encoded computation: a part, and a gate of that part. -/
abbrev Loc (segs : Fin R → List (CGate B)) :=
  Σ i : Fin R × Bool, Fin (part (n := n) segs i).length

/-- The faulty run of round `r` when the locations do `f`. -/
noncomputable def roundRun (segs : Fin R → List (CGate B))
    (f : Loc n segs → Option (Reg B n → ZMod 2)) (r : Fin R) :
    List (FStep (Reg B n)) × List (FStep (Reg B n)) :=
  (assign (part segs (r, false)) fun k => f ⟨(r, false), k⟩,
    assign (part segs (r, true)) fun k => f ⟨(r, true), k⟩)

/-- The faulty run of the whole encoded computation when the locations do `f`. -/
noncomputable def faultyRun (segs : Fin R → List (CGate B))
    (f : Loc n segs → Option (Reg B n → ZMod 2)) : List (FStep (Reg B n)) :=
  (List.ofFn (roundRun segs f)).flatMap fun p => p.1 ++ p.2

/-- The fault path of a faulty run: the set of faulty locations. -/
noncomputable def faultSet {segs : Fin R → List (CGate B)}
    (f : Loc n segs → Option (Reg B n → ZMod 2)) : Finset (Loc n segs) :=
  univ.filter fun l => (f l).isSome

/-- The locations of one part. -/
noncomputable def partLocs (segs : Fin R → List (CGate B)) (i : Fin R × Bool) :
    Finset (Loc n segs) :=
  univ.filter fun l => l.1 = i

/-- The locations of the error correction before round `r` (none for the first round). -/
noncomputable def prevLocs (segs : Fin R → List (CGate B)) (r : Fin R) : Finset (Loc n segs) :=
  if h : (r : ℕ) = 0 then ∅ else partLocs segs (⟨r - 1, by omega⟩, true)

/-- The window of round `r`: the error correction of round `r - 1`, the segment of round `r`
and the error correction of round `r`. -/
noncomputable def window (segs : Fin R → List (CGate B)) (r : Fin R) : Finset (Loc n segs) :=
  prevLocs segs r ∪ partLocs segs (r, false) ∪ partLocs segs (r, true)

theorem card_partLocs (segs : Fin R → List (CGate B)) (i : Fin R × Bool) :
    #(partLocs (n := n) segs i) = (part (n := n) segs i).length := by
  rw [partLocs, ← card_fin (part (n := n) segs i).length]
  refine (card_bij' (fun l hl => (mem_filter.mp hl).2 ▸ l.2) (fun k _ => ⟨i, k⟩) ?_ ?_ ?_ ?_)
  · simp
  · simp
  · rintro ⟨j, k⟩ hl
    obtain rfl := (mem_filter.mp hl).2
    rfl
  · simp

theorem disjoint_partLocs (segs : Fin R → List (CGate B)) {i j : Fin R × Bool} (h : i ≠ j) :
    Disjoint (partLocs (n := n) segs i) (partLocs segs j) := by
  rw [disjoint_left]
  intro l hi hj
  exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

/-- The faults of a part number at most the faulty locations of the part. -/
theorem nfaults_part_le (segs : Fin R → List (CGate B))
    (f : Loc n segs → Option (Reg B n → ZMod 2)) {Φ : Finset (Loc n segs)}
    (hΦ : faultSet f ⊆ Φ) (i : Fin R × Bool) :
    nfaults (assign (part segs i) fun k => f ⟨i, k⟩) ≤ #(Φ ∩ partLocs segs i) := by
  rw [nfaults_assign]
  refine card_le_card_of_injOn (fun k => ⟨i, k⟩) (fun k hk => ?_) (fun k _ k' _ h => ?_)
  · refine mem_inter.mpr ⟨hΦ (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hk).2⟩), ?_⟩
    exact mem_filter.mpr ⟨mem_univ _, rfl⟩
  · exact eq_of_heq (Sigma.mk.inj_iff.mp h).2

/-- The faults carried into round `r` number at most the faulty locations before it. -/
theorem prevFaults_le (segs : Fin R → List (CGate B))
    (f : Loc n segs → Option (Reg B n → ZMod 2)) {Φ : Finset (Loc n segs)}
    (hΦ : faultSet f ⊆ Φ) (r : Fin R) :
    prevFaults 0 (fun r => nfaults (roundRun segs f r).2) r ≤ #(Φ ∩ prevLocs segs r) := by
  unfold prevFaults prevLocs
  split_ifs with h
  · exact Nat.zero_le _
  · exact nfaults_part_le segs f hΦ _

/-- The faults of the window of round `r` number at most the faulty locations of the window. -/
theorem windowFaults_le (segs : Fin R → List (CGate B))
    (f : Loc n segs → Option (Reg B n → ZMod 2)) {Φ : Finset (Loc n segs)}
    (hΦ : faultSet f ⊆ Φ) (r : Fin R) :
    prevFaults 0 (fun r => nfaults (roundRun segs f r).2) r + nfaults (roundRun segs f r).1 +
      nfaults (roundRun segs f r).2 ≤ #(Φ ∩ window segs r) := by
  have hprev : Disjoint (prevLocs (n := n) segs r) (partLocs segs (r, false)) ∧
      Disjoint (prevLocs (n := n) segs r) (partLocs segs (r, true)) := by
    unfold prevLocs
    split_ifs with h
    · exact ⟨disjoint_empty_left _, disjoint_empty_left _⟩
    · refine ⟨disjoint_partLocs segs fun he => ?_, disjoint_partLocs segs fun he => ?_⟩
      · simp at he
      · have := congrArg (fun i => (i.1 : ℕ)) he
        simp only at this
        omega
  have hft : Disjoint (partLocs (n := n) segs (r, false)) (partLocs segs (r, true)) :=
    disjoint_partLocs segs (by simp)
  rw [window, inter_union_distrib_left, inter_union_distrib_left,
    card_union_of_disjoint, card_union_of_disjoint]
  · exact add_le_add (add_le_add (prevFaults_le segs f hΦ r) (nfaults_part_le segs f hΦ _))
      (nfaults_part_le segs f hΦ _)
  · exact disjoint_of_subset_left inter_subset_right
      (disjoint_of_subset_right inter_subset_right hprev.1)
  · rw [← inter_union_distrib_left]
    exact disjoint_of_subset_left inter_subset_right (disjoint_of_subset_right inter_subset_right
      (disjoint_union_left.mpr ⟨hprev.2, hft⟩))

/-- The window of round `r` has as many locations as its three parts. -/
theorem card_window_le (segs : Fin R → List (CGate B)) (r : Fin R) :
    #(window (n := n) segs r) ≤
      (trans (n := n) (segs r)).length + 2 * (ec (B := B) (n := n)).length := by
  have h1 := card_union_le (prevLocs (n := n) segs r ∪ partLocs segs (r, false))
    (partLocs segs (r, true))
  have h2 := card_union_le (prevLocs (n := n) segs r) (partLocs segs (r, false))
  have hprev : #(prevLocs (n := n) segs r) ≤ (ec (B := B) (n := n)).length := by
    unfold prevLocs
    split_ifs
    · simp
    · rw [card_partLocs]; rfl
  have h3 := card_partLocs (n := n) segs (r, false)
  have h4 := card_partLocs (n := n) segs (r, true)
  change _ = (trans (segs r)).length at h3
  change _ = ec.length at h4
  rw [window]
  omega

/-- **Fault paths and faulty runs.** If the fault path `Φ` contains the faulty locations of a
faulty run and every window has fewer than `n / 2` locations of `Φ`, the run decodes to the
output of the ideal computation, whatever the faulty gates write. -/
theorem decode_faultyRun (segs : Fin R → List (CGate B)) (hn : 0 < n)
    (f : Loc n segs → Option (Reg B n → ZMod 2)) {Φ : Finset (Loc n segs)}
    (hΦ : faultSet f ⊆ Φ) (hw : ∀ r, 2 * #(Φ ∩ window segs r) < n) (x : B → ZMod 2) :
    decode (run (faultyRun segs f) (enc x)) = ideal (List.ofFn segs).flatten x := by
  refine decode_run_enc (List.ofFn segs) (forall₂_ofFn fun r =>
    ⟨map_fst_assign _ _, map_fst_assign _ _⟩) x ?_
  rw [List.map_ofFn]
  exact windowsOK_ofFn 0 _ _ (by omega) fun r =>
    lt_of_le_of_lt (Nat.mul_le_mul_left 2 (windowFaults_le segs f hΦ r)) (hw r)

open scoped Classical in
/-- **The probabilistic threshold for classical computation with the repetition code**
(Gottesman, Section 15.3.1, pp. 287 and 289). The encoded computation of `R` segments on the
`n`-fold repetition code runs in rounds, each a transversal segment followed by majority error
correction. Under local stochastic noise of rates at most `q` on the gate locations, the
probability that some faulty run compatible with the fault path decodes to a wrong output is at
most `R * A.choose ⌈n / 2⌉ * q ^ ⌈n / 2⌉`, where `A` bounds the number of locations of a window
(two error corrections and a segment). The adversary choosing what the faulty gates write is
arbitrary. -/
theorem prob_fail_le (segs : Fin R → List (CGate B)) (hn : 0 < n) {w : Finset (Loc n segs) → ℝ}
    {p : Loc n segs → ℝ} (hw : IsLocalStochastic w p) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : ∀ l, p l ≤ q) {A : ℕ} (hA : ∀ r, #(window (n := n) segs r) ≤ A) (x : B → ZMod 2) :
    ∑ Φ with (∃ f : Loc n segs → Option (Reg B n → ZMod 2), faultSet f ⊆ Φ ∧
        decode (run (faultyRun segs f) (enc x)) ≠ ideal (List.ofFn segs).flatten x), w Φ ≤
      R * A.choose ((n + 1) / 2) * q ^ ((n + 1) / 2) := by
  set k := (n + 1) / 2 with hk
  have hk1 : (n + 1) / 2 - 1 + 1 = k := by omega
  -- a failing fault path has `⌈n / 2⌉` faulty locations in some window
  have hsub : ∀ Φ : Finset (Loc n segs), (∃ f : Loc n segs → Option (Reg B n → ZMod 2),
      faultSet f ⊆ Φ ∧ decode (run (faultyRun segs f) (enc x)) ≠
        ideal (List.ofFn segs).flatten x) →
      ∃ r ∈ (univ : Finset (Fin R)), (n + 1) / 2 - 1 < #(Φ ∩ window segs r) := by
    rintro Φ ⟨f, hf, hbad⟩
    by_contra hall
    push Not at hall
    exact hbad (decode_faultyRun segs hn f hf (fun r => by have := hall r (mem_univ r); omega) x)
  calc ∑ Φ with (∃ f : Loc n segs → Option (Reg B n → ZMod 2), faultSet f ⊆ Φ ∧
        decode (run (faultyRun segs f) (enc x)) ≠ ideal (List.ofFn segs).flatten x), w Φ
      ≤ ∑ Φ with (∃ r ∈ (univ : Finset (Fin R)), (n + 1) / 2 - 1 < #(Φ ∩ window segs r)),
          w Φ :=
        sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.mpr ⟨mem_univ _,
          hsub Φ (mem_filter.mp hΦ).2⟩)
          fun Φ _ _ => hw.nonneg Φ
    _ ≤ ∑ r : Fin R, ∑ Φ with (n + 1) / 2 - 1 < #(Φ ∩ window segs r), w Φ :=
        sum_filter_exists_le _ _ _ hw.nonneg
    _ ≤ ∑ _r : Fin R, (A.choose k : ℝ) * q ^ k := by
        refine sum_le_sum fun r _ => ?_
        have h := hw.sum_card_inter_le (window segs r) ((n + 1) / 2 - 1) fun l _ => hq l
        rw [hk1] at h
        refine h.trans (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq0 k))
        exact_mod_cast Nat.choose_le_choose k (hA r)
    _ = R * A.choose k * q ^ k := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

omit [Fintype B] in
/-- The transversal implementation of a segment has `n` locations per gate. -/
theorem length_trans (c : List (CGate B)) : (trans (n := n) c).length = n * c.length := by
  induction c with
  | nil => simp [trans]
  | cons g c ih =>
    rw [trans, List.flatMap_cons, List.length_append, List.length_map, List.length_finRange]
    rw [trans] at ih
    rw [ih, List.length_cons]
    ring

omit [Fintype B] in
/-- Majority error correction of one block has `2 n (n + 1)` gates: `n` recomputations of
`2 n + 1` gates each (prepare `n` scratch bits, copy the block into them, compute the majority)
and `n` moves. -/
theorem length_ecBlock (b : B) : (ecBlock (n := n) b).length = 2 * n * (n + 1) := by
  simp only [ecBlock, recomp, copyComputeRecomp, copyCompute, List.length_append,
    List.length_map, List.length_finRange, List.length_flatMap, List.length_cons,
    List.length_nil, List.map_const', List.sum_replicate, smul_eq_mul]
  ring

/-- One round of error correction has `2 |B| n (n + 1)` gates. -/
theorem length_ec : (ec (B := B) (n := n)).length = Fintype.card B * (2 * n * (n + 1)) := by
  simp only [ec, List.length_flatMap, length_ecBlock, List.map_const', List.sum_replicate,
    length_toList, card_univ, smul_eq_mul]

open scoped Classical in
/-- **The classical threshold with explicit window sizes.** If every segment has at most `L`
gates, a window has at most `n L + 4 |B| n (n + 1)` locations (a segment and two rounds of
majority error correction of the `|B|` logical bits), and the failure probability of the encoded
computation is at most `R * (n L + 4 |B| n (n + 1)).choose ⌈n / 2⌉ * q ^ ⌈n / 2⌉`. -/
theorem prob_fail_le_of_length_le (segs : Fin R → List (CGate B)) (hn : 0 < n)
    {w : Finset (Loc n segs) → ℝ} {p : Loc n segs → ℝ} (hw : IsLocalStochastic w p) {q : ℝ}
    (hq0 : 0 ≤ q) (hq : ∀ l, p l ≤ q) {L : ℕ} (hL : ∀ r, (segs r).length ≤ L)
    (x : B → ZMod 2) :
    ∑ Φ with (∃ f : Loc n segs → Option (Reg B n → ZMod 2), faultSet f ⊆ Φ ∧
        decode (run (faultyRun segs f) (enc x)) ≠ ideal (List.ofFn segs).flatten x), w Φ ≤
      R * (n * L + 4 * Fintype.card B * n * (n + 1)).choose ((n + 1) / 2) *
        q ^ ((n + 1) / 2) :=
  prob_fail_le segs hn hw hq0 hq (fun r => (card_window_le segs r).trans (by
    rw [length_trans, length_ec]
    have := Nat.mul_le_mul_left n (hL r)
    nlinarith)) x

open scoped Classical in
/-- **Independent noise.** If every gate location is faulty independently with probability
`q ∈ [0, 1]`, the probability that the encoded computation can fail is at most
`R * A.choose ⌈n / 2⌉ * q ^ ⌈n / 2⌉`. -/
theorem prob_fail_le_faultWeight (segs : Fin R → List (CGate B)) (hn : 0 < n) {q : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {A : ℕ} (hA : ∀ r, #(window (n := n) segs r) ≤ A)
    (x : B → ZMod 2) :
    ∑ Φ with (∃ f : Loc n segs → Option (Reg B n → ZMod 2), faultSet f ⊆ Φ ∧
        decode (run (faultyRun segs f) (enc x)) ≠ ideal (List.ofFn segs).flatten x),
        faultWeight (fun _ => q) Φ ≤
      R * A.choose ((n + 1) / 2) * q ^ ((n + 1) / 2) :=
  prob_fail_le segs hn (isLocalStochastic_faultWeight (fun _ => hq0) fun _ => hq1) hq0
    (fun _ => le_rfl) hA x

/-- The bound of `prob_fail_le` vanishes with the noise rate: the failure probability of the
encoded computation is `O(q ^ ⌈n / 2⌉)`. -/
theorem tendsto_failBound (hn : 0 < n) (R A : ℕ) :
    Filter.Tendsto (fun q : ℝ => R * A.choose ((n + 1) / 2) * q ^ ((n + 1) / 2)) (nhds 0)
      (nhds 0) := by
  have hk : (n + 1) / 2 ≠ 0 := by omega
  have h := ((continuous_pow ((n + 1) / 2)).tendsto (0 : ℝ)).const_mul
    ((R : ℝ) * A.choose ((n + 1) / 2))
  simpa [zero_pow hk] using h

/-- **The threshold of the encoded computation** (Gottesman, Section 15.3.1, p. 289: "there is
still a threshold"). For `n ≥ 3`, put `c = R * A.choose ⌈n / 2⌉` and `t = ⌈n / 2⌉ - 1 ≥ 1`. Below
`p_th = c ^ (-1 / t)` (`thresholdRate`, eq. (14.50) of the library's threshold theorem) the bound
of `prob_fail_le` on the failure probability of the whole encoded computation is smaller than the
error rate `q` of a single gate location. -/
theorem failBound_lt_of_lt_thresholdRate (hn : 3 ≤ n) {R A : ℕ}
    (hc : 0 < (R : ℝ) * A.choose ((n + 1) / 2)) {q : ℝ} (hq0 : 0 < q)
    (hq : q < thresholdRate ((R : ℝ) * A.choose ((n + 1) / 2)) ((n + 1) / 2 - 1)) :
    R * A.choose ((n + 1) / 2) * q ^ ((n + 1) / 2) < q := by
  have ht : (n + 1) / 2 - 1 ≠ 0 := by omega
  have h := (lt_thresholdRate_iff hc ht hq0.le).mp hq
  have hk : (n + 1) / 2 = (n + 1) / 2 - 1 + 1 := by omega
  rw [hk, pow_succ, ← mul_assoc]
  calc (R : ℝ) * A.choose ((n + 1) / 2 - 1 + 1) * q ^ ((n + 1) / 2 - 1) * q
      = (R * A.choose ((n + 1) / 2) * q ^ ((n + 1) / 2 - 1)) * q := by rw [← hk]
    _ < 1 * q := mul_lt_mul_of_pos_right h hq0
    _ = q := one_mul q

end Locations

end ClassicalFT
