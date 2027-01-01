/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.SweepRule.HigherDimension.Network
import FTQCLean.FT.LocalDecoder.SweepRule.Unitary.Linked

/-!
# Logical CNOT gates between two measurement-free memories: Pauli frames

Two blocks of the 4D toric code each run the circuit of `Frame.lean`: Toom's rule by fresh ancillas,
CNOT, Hadamard and `CCZ` gates, without measurement and without classical computation. Before every
round there may be a transversal CNOT gate between the blocks, in either direction, on a schedule
`g` that is fixed in advance. The gate is done in the first step of the round, in which the data
qubits would only wait for the new ancillas. So a round has the same 22 steps as before, and a
period of noise after every step.

* `cnot_frame_threshold`: **the threshold and the bound are those of one memory**, `linkedRate` and
  `linkedBound`. After the last round both blocks have only stabilizers as errors, relative to the
  ideal circuit with the CNOT gates.
* `cnot_frame_threshold_separate`: the case in which the locations of the two blocks fail
  separately, with the rate `p`; it counts as `2 p`.

## Proof

A CNOT gate copies errors to the same cell of the other block. So the noise of each sector is that
of a network of Toom's rules (`network_eq`), and the causes of its faults are those of a single
memory if the block is forgotten (`newE2_eq_zero`, `measE2_eq_zero`). The union of the noise points
of both blocks is treated in `FT/LocalDecoder/SweepRule/HigherDimension/Network.lean`, and gives a
large linked set of faults as before.

## What is new

J. Ponarovsky, arXiv:2610.38847, claims more for stochastic Pauli noise and *measured* syndromes
with classical logic: fault-tolerant computation with the 4D toric code and a sweep rule. The idea
to follow Toom's contours through a CNOT gate is there. New here are the circuit without measurement
and the formal proof.

## Limits

* Pauli frames only: the action of the gates on Pauli errors is a definition here. The theorem for
  state vectors is `cnot_circuit_threshold` in `CnotCircuit.lean`.
* The encoded states are perfect at the start, and the last `L + 1` rounds have no faults. They may
  have CNOT gates.
* Two blocks. For `K` blocks the same argument would divide the threshold by `K`.
-/

open Finset

namespace SweepRule.Unitary

variable {L : ℕ}

/-! ### Half rounds without causes, for any frame before them -/

/-- The record of an edge is its syndrome. -/
theorem record_of_no_cause {P : ℕ → Frame L} {S : Frame L} {v : Vertex 4 L} {i : Fin 4}
    (h : ∀ m < 11, ∀ k q, P m k q ≠ 0 → (v, {i}) ∉ nearM m q) :
    run P S 8 true (v, {i}) = boundary (S false) (v, {i}) := by
  have hl : ∀ m ≤ 7, ((v, {i}) : Cell 4 L) ∈ nearM m (v, {i}) := fun m hm => by simp [nearM, hm]
  refine run_record (fun m hm => ?_) ?_ fun j hj s' m hm => ?_ <;> by_contra h3
  · exact h m (by omega) _ _ h3 (hl m (by omega))
  · exact h 7 (by omega) _ _ h3 (hl 7 le_rfl)
  · refine h m (by omega) _ _ h3 ?_
    rw [nearM, ite_eq_left ⟨card_pair hj, hm⟩]
    have h4 := mem_edg (f := (v - sh s' j, {j, i})) (i := i) (j := j) (by simp) (by simp [hj]) s'
    rwa [sub_add_cancel] at h4

/-- The correction of a face is that of the record. -/
theorem correct_of_no_cause {P : ℕ → Frame L} {S : Frame L} {d : Cell 4 L} (hd : #d.2 = 2)
    (h : ∀ m < 11, ∀ k q, P m k q ≠ 0 → d ∉ nearW m q) :
    half P S false d = S false d + correction toomRule (run P S 8 true) d := by
  rw [correction, ite_eq_left hd]
  refine run_correct hd (fun m hm => ?_) fun i hi m hm hm' => ?_ <;> by_contra h5
  · exact h m hm _ _ h5 (by simp [nearW, hd])
  · refine h m hm' _ _ h5 ?_
    rw [nearW, ite_eq_right (by simp), ite_eq_left ⟨card_singleton i, hm⟩]
    exact mem_fwd hd hi

/-- The errors of the other sector do not change. -/
theorem spread_of_no_cause {P : ℕ → Frame L} {S : Frame L} {f : Cell 4 L} (hf : #f.2 = 2)
    (h : ∀ m < 11, ∀ k q, P m k q ≠ 0 → f ∉ nearU m q) : half P S true f = S true f := by
  refine run_spread hf (fun m hm => ?_) fun i hi j hj s m hm => ?_ <;> by_contra h1
  · exact h m hm _ _ h1 (by simp [nearU, hf])
  · refine h m (by omega) _ _ h1 ?_
    rw [nearU, ite_eq_right (by simp), ite_eq_left ⟨card_singleton i, hm⟩]
    exact mem_cof hf hi hj s

/-! ### Two blocks with CNOT gates -/

/-- The action of a transversal CNOT gate on the errors of two blocks: `g = some a` is the gate with
the control `a` and the target `!a`, `none` is no gate. The `X` errors (`x = true`) of the control
are added to the target, and the `Z` errors of the target to the control. -/
def cnotMat (g : Option Bool) (x : Bool) (j k : Bool) : F2 :=
  if j = k ∨ g = some (j ^^ x) then 1 else 0

/-- The frames of both blocks after the gate, which acts on the data only. -/
def cnotFrame (g : Option Bool) (S : Bool → Frame L) : Bool → Frame L := fun j x c =>
  if #c.2 = 2 then ∑ k, cnotMat g x j k * S k x c else S j x c

variable (P : Bool → ℕ → ℕ → Frame L) (g : ℕ → Option Bool)

/-- The frames before the noise of the half round `h`: the gate `g t` is done in the first step of
the round `t`, while the new ancillas are prepared. -/
def pre (h : ℕ) (S : Bool → Frame L) : Bool → Frame L :=
  if h % 2 = 0 then cnotFrame (g (h / 2)) S else S

/-- **The frames of both blocks before the half round `h`**, relative to the ideal circuit. As in
`st`, odd half rounds are on the dual lattice. -/
def st2 : ℕ → Bool → Frame L
  | 0 => 0
  | h + 1 => fun j => conj (half (P j h) (pre g h (st2 h) j))

/-- The data errors that the half round `h` corrects, after the gate. -/
def obs2 (h : ℕ) (j : Bool) (c : Cell 4 L) : F2 :=
  if #c.2 = 2 then pre g h (st2 P g h) j false c else 0

/-- The values of the ancillas after step 7. -/
def record2 (h : ℕ) (j : Bool) : Cell 4 L → F2 := run (P j h) (pre g h (st2 P g h) j) 8 true

/-- The errors of a sector after the correction in the half round `h`. -/
def corrected (h : ℕ) (j : Bool) : Cell 4 L → F2 :=
  obs2 P g h j + correction toomRule (record2 P g h j)

/-- The matrix of the gate before the correction `t` of the sector `s`. -/
def gateMat2 (s t : ℕ) : Bool → Bool → F2 := cnotMat (g t) (s = 1)

/-- The new errors of the sector `s`. -/
def newE2 (s : ℕ) : ℕ → Bool → Cell 4 L → F2
  | 0 => obs2 P g s
  | t + 1 => fun j => obs2 P g (2 * t + s + 2) j +
      Dim.gateMix (gateMat2 g s (t + 1)) (corrected P g (2 * t + s)) j

/-- The measurement errors of the sector `s`. -/
def measE2 (s t : ℕ) (j : Bool) (c : Cell 4 L) : F2 :=
  if #c.2 = 1 then record2 P g (2 * t + s) j c + boundary (obs2 P g (2 * t + s) j) c else 0

variable {P g}

/-- **One sector of the circuit is the network of Toom's rules**, with these errors. -/
theorem network_eq (s n : ℕ) (j : Bool) :
    Dim.network (fun _ => toomRule) (gateMat2 g s) (newE2 P g s) (measE2 P g s) (n + 1) j =
      corrected P g (2 * n + s) j := by
  have h2 : ∀ a b : F2, a + (b + a) = b := by decide
  have key : ∀ n j, Dim.gateMix (gateMat2 g s n) (Dim.network (fun _ => toomRule) (gateMat2 g s)
      (newE2 P g s) (measE2 P g s) n) j + newE2 P g s n j = obs2 P g (2 * n + s) j →
      Dim.network (fun _ => toomRule) (gateMat2 g s) (newE2 P g s) (measE2 P g s) (n + 1) j =
        corrected P g (2 * n + s) j := fun n j h => by
    change Dim.next _ _ _ _ = _
    rw [Dim.next, h, corrected,
      correction_congr (r' := record2 P g (2 * n + s) j) fun v i => ?_]
    simp only [Pi.add_apply, measE2, card_singleton, ite_true]
    exact h2 _ _
  induction n generalizing j with
  | zero =>
    refine key 0 j ?_
    have h0 : Dim.gateMix (gateMat2 g s 0) (0 : Bool → Cell 4 L → F2) j = 0 :=
      sum_eq_zero fun k _ => smul_zero _
    rw [Dim.network, h0, zero_add, newE2, mul_zero, zero_add]
  | succ n ih =>
    refine key (n + 1) j ?_
    rw [funext ih, newE2, show 2 * (n + 1) + s = 2 * n + s + 2 by ring]
    funext c
    exact h2 _ _

/-! ### Causes -/

theorem st2_succ (h : ℕ) (j k : Bool) (c : Cell 4 L) : st2 P g (h + 1) j k c =
    half (P j h) (pre g h (st2 P g h) j) (!k) (dualCell c) := rfl

/-- No Pauli error of one of the blocks can cause a fault at `(t, d)`. The block is not mentioned in
`Rel`: a CNOT gate copies errors to the same cell of the other block. -/
def NoCause (P : Bool → ℕ → ℕ → Frame L) (s t : ℕ) (d : Cell 4 L) : Prop :=
  ∀ j h, ∀ m < 11, ∀ k q, P j h m k q ≠ 0 → ¬ Rel s h m q t d

/-- After the half round `2 t + s` and the one of the other sector the errors are the corrected
ones. For `s = 1` the gate of the next round is between the two half rounds. -/
theorem st2_eq_corrected {s t : ℕ} {d : Cell 4 L} (hd : #d.2 = 2) (h : NoCause P s (t + 1) d)
    (j : Bool) : st2 P g (2 * t + s + 1) j true (dualCell d) = corrected P g (2 * t + s) j d := by
  rw [st2_succ, Bool.not_true, Dim.dualCell_dualCell, correct_of_no_cause hd fun m hm k q h1 h2 =>
    h j _ m hm k q h1 (.inr (.inl ⟨by ring, h2⟩)), corrected, Pi.add_apply, obs2, ite_eq_left hd]
  rfl

theorem newE2_eq_zero {s : ℕ} (hs : s ≤ 1) {t : ℕ} {d : Cell 4 L} (h : NoCause P s t d)
    (j : Bool) : newE2 P g s t j d = 0 := by
  have hF : ∀ a : F2, a + a = 0 := by decide
  by_cases hd : #d.2 = 2
  swap
  · cases t <;> simp [newE2, obs2, corrected, correction, Dim.gateMix, hd]
  have hdd := card_dual hd
  cases t with
  | zero =>
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · simp [newE2, obs2, pre, cnotFrame, st2]
    · rw [newE2, obs2, ite_eq_left hd, pre, ite_eq_right (by norm_num), ← zero_add 1, st2_succ,
        Bool.not_false, spread_of_no_cause hdd fun m hm k q h1 h2 =>
          h j 0 m hm k q h1 (.inr (.inr ⟨rfl, h2⟩))]
      simp [pre, cnotFrame, st2]
  | succ t =>
    have h1 := fun k => st2_eq_corrected (g := g) hd h k
    have h2 : ∀ k S, half (P k (2 * t + s + 1)) S true (dualCell d) = S true (dualCell d) :=
      fun k S => spread_of_no_cause hdd fun m hm k' q h1 h2 =>
        h k _ m hm k' q h1 (.inr (.inr ⟨by ring, h2⟩))
    change obs2 P g _ j d + Dim.gateMix _ _ j d = 0
    rw [obs2, ite_eq_left hd]
    refine Eq.trans (congrArg (· + _) (?_ : _ = _)) (hF _)
    rw [Dim.gateMix, Finset.sum_apply]
    obtain rfl | rfl : s = 0 ∨ s = 1 := by omega
    · -- the gate comes after both half rounds
      rw [pre, ite_eq_left (by omega), cnotFrame, ite_eq_left hd,
        show (2 * t + 0 + 2) / 2 = t + 1 by omega]
      refine sum_congr rfl fun k _ => congrArg (cnotMat _ _ j k * ·) ?_
      rw [show 2 * t + 0 + 2 = 2 * t + 0 + 1 + 1 by ring, st2_succ, Bool.not_false, h2, pre,
        ite_eq_right (by omega)]
      exact h1 k
    · -- the gate comes between the half rounds
      rw [pre, ite_eq_right (by omega), show 2 * t + 1 + 2 = 2 * t + 1 + 1 + 1 by ring, st2_succ,
        Bool.not_false, h2, pre, ite_eq_left (by omega), cnotFrame, ite_eq_left hdd,
        show (2 * t + 1 + 1) / 2 = t + 1 by omega]
      exact sum_congr rfl fun k _ => congrArg (cnotMat _ _ j k * ·) (h1 k)

theorem measE2_eq_zero {s t : ℕ} {d : Cell 4 L} (h : NoCause P s t d) (j : Bool) :
    measE2 P g s t j d = 0 := by
  have hF : ∀ a : F2, a + a = 0 := by decide
  obtain ⟨v, S⟩ := d
  by_cases h1 : #S = 1
  swap
  · exact ite_eq_right h1
  obtain ⟨i, rfl⟩ := card_eq_one.1 h1
  have h3 : boundary (obs2 P g (2 * t + s) j) (v, {i}) =
      boundary (pre g (2 * t + s) (st2 P g (2 * t + s)) j false) (v, {i}) :=
    sum_congr rfl fun j hj => by
      have h4 : #(insert j ({i} : Finset (Fin 4))) = 2 := card_pair (by simpa using hj)
      simp only [obs2, h4, ite_true]
  rw [measE2, ite_eq_left (card_singleton i), record2, h3,
    record_of_no_cause fun m hm k q h1 h2 => h j _ m hm k q h1 (.inl ⟨rfl, h2⟩)]
  exact hF _

/-! ### The fault set of the reduced model -/

variable {T : ℕ} [NeZero L] {Φ : Finset (CLoc T L)}

omit [NeZero L] in
/-- A place outside the causes of all faults has no cause. -/
theorem exists_causes_of_not_noCause (hP : ∀ j, Compat (P j) Φ) {s : ℕ} (hs : s ≤ 1) {t : ℕ}
    {d : Cell 4 L} (h : ¬ NoCause P s t d) :
    ∃ ht : t < T + 1, ∃ l ∈ Φ, Causes s l (⟨t, ht⟩, d) := by
  unfold NoCause at h
  push Not at h
  obtain ⟨j, h, m, hm, k, q, h1, h2⟩ := h
  obtain ⟨⟨⟨h', m'⟩, c⟩, hl, rfl, rfl, hq⟩ := hP j h m hm k q h1
  refine ⟨?_, _, hl, q, hq, h2⟩
  have := h'.isLt
  rcases h2 with h2 | h2 | h2 <;> dsimp only at h2 <;> omega

open Classical in
/-- The places of the faults of the sector `s` in at least one of the blocks. -/
noncomputable def faultSet2 (P : Bool → ℕ → ℕ → Frame L) (T s : ℕ) :
    Finset (Dim.Loc (T + 1) 4 L) := univ.filter fun z => ¬ NoCause P s z.1 z.2

theorem mem_faultSet2 {s : ℕ} {z : Dim.Loc (T + 1) 4 L} :
    z ∈ faultSet2 P T s ↔ ¬ NoCause P s z.1 z.2 := by simp [faultSet2]

/-- **The noise points of both blocks** are noise points of the one fault set. -/
theorem netNoise_subset (hP : ∀ j, Compat (P j) Φ) {s : ℕ} (hs : s ≤ 1) (n : ℕ) :
    Dim.netNoise (newE2 P g s) (measE2 P g s) n ⊆ Dim.noiseSet
      (Dim.newErrors (faultSet2 P T s)) (Dim.measurementErrors (faultSet2 P T s)) n := by
  have h1 : ∀ t j d, newE2 P g s t j d ≠ 0 → Dim.newErrors (faultSet2 P T s) t d ≠ 0 :=
    fun t j d h => by
      have h2 : ¬ NoCause P s t d := fun h' => h (newE2_eq_zero hs h' j)
      obtain ⟨ht, -⟩ := exists_causes_of_not_noCause hP hs h2
      have h3 : #d.2 = 2 := by
        by_contra hd
        cases t <;> simp [newE2, obs2, corrected, correction, Dim.gateMix, hd] at h
      rw [Dim.newErrors, ite_eq_left ⟨h3, ht, mem_faultSet2.2 h2⟩]
      exact one_ne_zero
  have h2 : ∀ t j d, measE2 P g s t j d ≠ 0 → Dim.measurementErrors (faultSet2 P T s) t d ≠ 0 :=
    fun t j d h => by
      have h2 : ¬ NoCause P s t d := fun h' => h (measE2_eq_zero h' j)
      obtain ⟨ht, -⟩ := exists_causes_of_not_noCause hP hs h2
      have h3 : #d.2 = 1 := by_contra fun hd => h (ite_eq_right hd)
      rw [Dim.measurementErrors, ite_eq_left ⟨h3, ht, mem_faultSet2.2 h2⟩]
      exact one_ne_zero
  cases n with
  | zero => exact subset_rfl
  | succ t =>
    rintro w ⟨j, I, hI, ⟨i, h | h⟩ | ⟨S, J, hS, hJ, h⟩⟩
    · exact ⟨I, hI, .inl ⟨i, .inl (h2 _ _ _ h)⟩⟩
    · exact ⟨I, hI, .inl ⟨i, .inr (h2 _ _ _ h)⟩⟩
    · exact ⟨I, hI, .inr ⟨S, J, hS, hJ, h1 _ _ _ h⟩⟩

/-! ### The theorem -/

/-- **The block `j` is restored** after `n` rounds: its `Z` errors are a boundary of 3-cells and its
`X` errors a coboundary of edges. The errors `st2 P g` are relative to the ideal circuit with the
same schedule `g` of CNOT gates, not to the state at the start. -/
def Restored2 (P : Bool → ℕ → ℕ → Frame L) (g : ℕ → Option Bool) (n : ℕ) (j : Bool) : Prop :=
  (∃ C, IsChain 3 C ∧ boundary C = fun c =>
      if #c.2 = 2 then st2 P g (2 * n) j false c else 0) ∧
    ∃ C, IsChain 1 C ∧ Dim.coboundary C = fun c =>
      if #c.2 = 2 then st2 P g (2 * n) j true c else 0

/-- **Pauli errors on a fault set without a large linked set are corrected**, for every schedule of
CNOT gates. -/
theorem restored2_of_not_linked (hL : 8 ≤ L) (hΦ : ¬ LinkedFaults Φ) (hP : ∀ j, Compat (P j) Φ)
    (g : ℕ → Option Bool) (j : Bool) : Restored2 P g (T + 1 + L) j := by
  have hlate : ∀ s ≤ 1, ∀ t ≥ T + 1, ∀ d, NoCause P s t d := fun s hs t ht d => by
    by_contra h
    obtain ⟨h1, -⟩ := exists_causes_of_not_noCause hP hs h
    omega
  have key : ∀ s ≤ 1, ∃ C, IsChain 3 C ∧ boundary C = corrected P g (2 * (T + L) + s) j :=
    fun s hs => by
      rw [← network_eq, show T + L + 1 = T + 1 + L by ring]
      refine Dim.mem_boundaries_network (fun _ => Dim.isEroding_toomRule) (fun t j c h => ?_)
        (by norm_num) (m := L / 4) (by omega) (by omega) (by omega) (by omega)
        (fun t ht j => ⟨funext fun d => newE2_eq_zero hs (hlate s hs t ht d) j,
          funext fun d => measE2_eq_zero (hlate s hs t ht d) j⟩) (fun hB => hΦ ?_) j
      · by_contra hd
        cases t <;> simp [newE2, obs2, corrected, correction, Dim.gateMix, hd] at h
      · obtain ⟨z, δ, J, h0, hJ, hinj, hn⟩ := hB
        exact linked_of_crowded_of hL hs (fun z hz =>
          (exists_causes_of_not_noCause hP hs (mem_faultSet2.1 hz)).2) (α := 82) (by norm_num)
          (by omega) ⟨z, δ, J, netNoise_subset hP hs _ h0, hJ, hinj,
            fun j hj => netNoise_subset hP hs _ (hn j hj)⟩
  have hc : ∀ s ≤ 1, ∀ c, #c.2 ≠ 2 → corrected P g (2 * (T + L) + s) j c = 0 := fun s _ c hc => by
    simp [corrected, obs2, correction, hc]
  constructor
  · obtain ⟨C, hC, h⟩ := key 0 (by omega)
    refine ⟨C, hC, h.trans (funext fun c => ?_)⟩
    split_ifs with h2
    · have h3 := st2_eq_corrected (g := g) h2 (hlate 0 (by omega) (T + L + 1) (by omega) c) j
      rw [← h3, show 2 * (T + 1 + L) = 2 * (T + L) + 0 + 1 + 1 by ring, st2_succ (_ + 1),
        Bool.not_false,
        spread_of_no_cause (card_dual h2) fun m hm k q h1 h2 =>
          hlate 0 (by omega) (T + L + 1) (by omega) c j _ m hm k q h1
            (.inr (.inr ⟨by ring, h2⟩)), pre, ite_eq_right (by omega)]
    · exact hc 0 (by omega) c h2
  · obtain ⟨C, hC, h⟩ := key 1 le_rfl
    refine ⟨Dim.dual C, fun c hc => (Dim.card_dualCell c (k := 3) rfl).1 (hC _ hc), ?_⟩
    rw [← Dim.dual_boundary, h]
    funext c
    have hcd : #(dualCell c).2 = 2 ↔ #c.2 = 2 := Dim.card_dualCell c rfl
    split_ifs with h2
    · have h3 := st2_eq_corrected (g := g) (card_dual h2)
        (hlate 1 le_rfl (T + L + 1) (by omega) (dualCell c)) j
      rw [Dim.dualCell_dualCell] at h3
      rw [show 2 * (T + 1 + L) = 2 * (T + L) + 1 + 1 by ring]
      exact h3.symm
    · exact hc 1 le_rfl _ (hcd.not.2 h2)

open Classical in
/-- **Logical CNOT gates between two measurement-free memories have the threshold of one memory**,
for Pauli frames.

Let `Φ` be the random set of faulty locations in `T` rounds, local stochastic with the rate `p ≤
linkedRate`, about `10 ^ (-212)`. A location `l ∈ Φ` stands for the location `l` in both blocks, so
also for a fault of the CNOT gate there. `L + 1` rounds without faults follow. Then for every
schedule `g` of CNOT gates, except with probability at most `linkedBound T L p = exp (352 T L ^ 4 (p
/ linkedRate) ^ failSize L) - 1`, **all** Pauli errors on the faulty locations, joint for both
blocks, are corrected: at the end the errors of both blocks are stabilizers, relative to the ideal
circuit.

*Limits.* See the introduction of this file. The bound improves with `L` only from `L = 12931072`
on. -/
theorem cnot_frame_threshold (hL : 8 ≤ L) (g : ℕ → Option Bool) {p : ℝ} (hp : 0 ≤ p)
    (hpp : p ≤ linkedRate) {w : Finset (CLoc T L) → ℝ} (hw : IsLocalStochastic w fun _ => p) :
    ∑ Φ with ¬ ∀ P : Bool → ℕ → ℕ → Frame L, (∀ j, Compat (P j) Φ) →
      ∀ j, Restored2 P g (T + 1 + L) j, w Φ ≤ linkedBound T L p := by
  refine (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => mem_filter.2 ⟨mem_univ _, ?_⟩)
    fun Φ _ _ => hw.nonneg Φ).trans (sum_linkedFaults_le hp hpp hw)
  exact by_contra fun h => (mem_filter.1 hΦ).2 fun P hP => restored2_of_not_linked hL h hP g

/-- **Faults of single locations**: if the locations of both blocks fail with the rate `p`, local
stochastic, the places with a fault in at least one block fail with the rate `2 p`. -/
theorem isLocalStochastic_places {V : Type} [Fintype V] [DecidableEq V]
    {w : Finset (Bool × V) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p) :
    IsLocalStochastic (fun Φ => ∑ Ψ with Ψ.image Prod.snd = Φ, w Ψ) fun _ : V => 2 * p where
  nonneg Φ := sum_nonneg fun Ψ _ => hw.nonneg Ψ
  sum_eq_one := (sum_fiberwise univ (fun Ψ : Finset (Bool × V) => Ψ.image Prod.snd) w).trans
    hw.sum_eq_one
  sum_superset_le S := by
    have h1 := hw.sum_le_prod_of_disjoint_witness S (fun l => univ.image fun b => {(b, l)})
      (fun Ψ => S ⊆ Ψ.image Prod.snd) fun Ψ hΨ => by
        have h2 : ∀ l ∈ S, ∃ b, (b, l) ∈ Ψ := fun l hl => by
          obtain ⟨⟨b, l'⟩, h, rfl⟩ := mem_image.1 (hΨ hl)
          exact ⟨b, h⟩
        choose! b hb using h2
        refine ⟨fun l => {(b l, l)}, fun l hl => ⟨mem_image_of_mem _ (mem_univ _),
          singleton_subset_iff.2 (hb l hl)⟩, fun l _ l' _ h => ?_⟩
        simpa using fun _ => h
    refine (le_of_eq ?_).trans (h1.trans (le_of_eq (prod_congr rfl fun l _ => ?_)))
    · rw [← sum_fiberwise_of_maps_to
        (s := univ.filter fun Ψ : Finset (Bool × V) => S ⊆ Ψ.image Prod.snd)
        (t := univ.filter fun Φ => S ⊆ Φ) (g := fun Ψ => Ψ.image Prod.snd) fun Ψ h => by
          simpa using h]
      refine sum_congr rfl fun Φ hΦ => sum_congr ?_ fun _ _ => rfl
      ext Ψ
      simp only [mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨h ▸ (mem_filter.1 hΦ).2, h⟩, fun h => h.2⟩
    · rw [sum_image fun a _ b _ h => by simpa using h]
      simp [two_mul]

open Classical in
/-- **The same for faults of single locations.** The locations of both blocks, `Bool × CLoc T L`,
fail with the rate `p`, local stochastic, `2 p ≤ linkedRate`. A fault allows any Pauli error on the
location in both blocks, as a fault of a CNOT gate does. -/
theorem cnot_frame_threshold_separate (hL : 8 ≤ L) (g : ℕ → Option Bool) {p : ℝ} (hp : 0 ≤ p)
    (hpp : 2 * p ≤ linkedRate) {w : Finset (Bool × CLoc T L) → ℝ}
    (hw : IsLocalStochastic w fun _ => p) :
    ∑ Ψ with ¬ ∀ P : Bool → ℕ → ℕ → Frame L, (∀ j, Compat (P j) (Ψ.image Prod.snd)) →
      ∀ j, Restored2 P g (T + 1 + L) j, w Ψ ≤ linkedBound T L (2 * p) := by
  refine le_trans (le_of_eq ?_) (cnot_frame_threshold hL g (by positivity) hpp
    (isLocalStochastic_places hw))
  rw [sum_filter, sum_filter, ← sum_fiberwise univ (fun Ψ => Ψ.image Prod.snd)]
  refine sum_congr rfl fun Φ _ => ?_
  rw [sum_congr rfl fun Ψ hΨ => by rw [(mem_filter.1 hΨ).2]]
  split_ifs
  exacts [sum_const_zero, rfl]

/-! ### Without gates -/

omit [NeZero L] in
/-- **Without gates the blocks are two memories** in the sense of `Frame.lean`. -/
theorem st2_none (P : Bool → ℕ → ℕ → Frame L) (h : ℕ) (j : Bool) :
    st2 P (fun _ => none) h j = st (P j) h := by
  have h1 : ∀ S : Bool → Frame L, cnotFrame none S = S := fun S => by
    funext j x c
    cases j <;> simp [cnotFrame, cnotMat]
  induction h with
  | zero => rfl
  | succ h ih =>
    rw [st2, pre, h1, ite_self]
    change conj (half _ (st2 P _ h j)) = _
    rw [ih, st]

end SweepRule.Unitary
