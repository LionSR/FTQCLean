/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LatticeSurgeryXX

/-!
# Faults during the rough merge: the distance of the `X̄_L X̄_R` measurement

§17.3.3 notes that a single faulty seam report changes the announced eigenvalue of
`X̄_L X̄_R`, so the merge must be followed by fault-tolerant error correction, and that the
combination is a fault-tolerant merge. For the smooth (`Z̄ Z̄`) merge this is formalized in the
`LatticeSurgery.Seam` modules: `LatticeSurgery.Seam.Noise.raw_measurement_distance` (one round
has measurement distance `1`), `LatticeSurgery.Seam.Early.undetected_distance` (an undetected
incoming error that flips the parity costs a patch distance) and
`LatticeSurgery.Seam.Time.pair_bound`, `LatticeSurgery.Seam.Time.sharp` (with `T + 1` noisy
rounds the parity is protected to distance `min (m + 1) (T + 1)`, and this is exact). This file
proves the same statements for the rough merge of `FTQCLean.FT.LatticeSurgeryXX`, whose seam
measures `X̄_top X̄_bottom` and whose relevant errors are `Z` errors.

The argument is split into a code-independent part and the rough-merge instance.

* A **seam readout model** (`LatticeSurgery.SeamReadout.Model`) consists of the inherited check
  words, the seam check words and a parity functional, all additive in the data error, such
  that the sum of the seam checks equals the parity functional (the seam measures the logical
  operator). It **protects to distance `d`** when two data errors with equal inherited words and
  difference of weight `< d` have the same parity. Over `T + 1` rounds a history places data
  errors in every round and flips any reported bit, including in the last round. The model
  theorems are `LatticeSurgery.SeamReadout.pair_bound`, `LatticeSurgery.SeamReadout.decode_correct`
  (a minimum-cost decoder reads the parity when twice the cost is below `min d (T + 1)`) and the
  sharpness witnesses `LatticeSurgery.SeamReadout.time_sharp`,
  `LatticeSurgery.SeamReadout.space_sharp`.
* **The rough merge instance** (`LatticeSurgery.RoughSeam.model`): data are `Z` errors on all
  `RoughQubit m` sites, the seam words are the `m + 1` new vertex checks, the inherited words
  are the vertex checks of the two incoming `surfaceCode m` patches
  (`LatticeSurgery.RoughSeam.inherited_top`, `LatticeSurgery.RoughSeam.inherited_bottom` show
  they are the merged checks off the seam) and the parity is the overlap with
  `X̄_top X̄_bottom` (`LatticeSurgery.RoughSeam.seam_parity`, from
  `LatticeSurgery.roughMerge_seam_sum`). `LatticeSurgery.RoughSeam.protects` proves protection
  to distance `m + 1` from the `Z` distance of the incoming patches.

## Main results

* `LatticeSurgery.RoughSeam.undetected_distance`: an incoming `Z` error invisible to the
  inherited checks that flips the `X̄_top X̄_bottom` parity has weight at least `m + 1`, and a
  logical `Z̄` string of the top patch attains this.
* `LatticeSurgery.RoughSeam.xx_pair_bound`, `LatticeSurgery.RoughSeam.xx_decode`: with `T + 1`
  noisy rounds, two histories explaining the same record with total cost below
  `min (m + 1) (T + 1)` agree on the parity, so the minimum-cost decoder recovers the
  measured eigenvalue of `X̄_top X̄_bottom` whenever twice the cost is below that distance.
* `LatticeSurgery.RoughSeam.xx_sharp`: the distance `min (m + 1) (T + 1)` is exact: a seam
  report flipped in every round (cost `T + 1`) and a logical `Z̄` string of the top patch before
  the first round (cost `m + 1`) each reproduce the record of the opposite parity.
* `LatticeSurgery.RoughSeam.xx_raw_distance`: a single round has measurement distance `1`.

## Left out

The quantum channel of the noisy rough merge (the analogue of the `Seam` instrument modules),
the outgoing frame and faults in the `Z` readout of the rough split, and the circuit-level
schedule of the new vertex checks.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 ("Lattice Merging", the paragraph on faults in the merge).
-/

open Finset Matrix
open F2 (ext0)

namespace LatticeSurgery.SeamReadout

variable {P S O : Type*} [Fintype P] [Fintype S] [Fintype O] {T : ℕ}

/-- A seam readout model: inherited check words, seam check words and the logical parity, all
additive in the data error, with the seam checks summing to the parity. -/
structure Model (P S O : Type*) [Fintype S] where
  /-- The words of the inherited checks. -/
  old : (P → F2) →+ (O → F2)
  /-- The words of the new seam checks. -/
  seam : (P → F2) →+ (S → F2)
  /-- The parity of the measured logical operator flipped by a data error. -/
  mask : (P → F2) →+ F2
  /-- The seam checks multiply to the measured logical operator. -/
  parity : ∀ v, ∑ r, seam v r = mask v

/-- Two data errors with the same inherited words whose difference has weight below `d` flip
the parity in the same way. -/
def Model.Protects (M : Model P S O) (d : ℕ) : Prop :=
  ∀ v z : P → F2, M.old v = M.old z → hammingNorm (v + z) < d → M.mask v = M.mask z

/-- A fault history over `T + 1` rounds: data errors before each round and flips of every
reported bit, including in the last round. -/
structure History (P S O : Type*) (T : ℕ) where
  /-- Data errors inserted before each round. -/
  data : Fin (T + 1) → P → F2
  /-- Flips of the inherited reports. -/
  flipOld : Fin (T + 1) → O → F2
  /-- Flips of the seam reports. -/
  flipSeam : Fin (T + 1) → S → F2

/-- The number of faults in one round. -/
def History.slice (h : History P S O T) (i : Fin (T + 1)) : ℕ :=
  hammingNorm (h.data i) + hammingNorm (h.flipOld i) + hammingNorm (h.flipSeam i)

/-- The number of faults: one per flipped data site per round and one per flipped report. -/
def History.cost (h : History P S O T) : ℕ := ∑ i, h.slice i

/-- The history without faults. -/
def quiet (P S O : Type*) (T : ℕ) : History P S O T := ⟨0, 0, 0⟩

/-- The data error accumulated up to round `i`. -/
def History.acc (h : History P S O T) (i : Fin (T + 1)) : P → F2 :=
  ∑ j ∈ univ.filter (· ≤ i), h.data j

/-- The record of all reports. -/
abbrev Tape (S O : Type*) (T : ℕ) := Fin (T + 1) → (O → F2) × (S → F2)

/-- The record produced by the history `h` when the ideal first seam word is `s`. -/
def tape (M : Model P S O) (h : History P S O T) (s : S → F2) : Tape S O T :=
  fun i => (M.old (h.acc i) + h.flipOld i, s + M.seam (h.acc i) + h.flipSeam i)

/-- The parity of a seam word: the announced eigenvalue of the measured logical operator. -/
def bit (s : S → F2) : F2 := ∑ r, s r

theorem bit_add (s u : S → F2) : bit (s + u) = bit s + bit u := by
  simp [bit, sum_add_distrib]

omit [Fintype P] [Fintype O] in
theorem bit_seam (M : Model P S O) (v : P → F2) : bit (M.seam v) = M.mask v := M.parity v

omit [Fintype S] [Fintype O] in
theorem norm_acc_le (h : History P S O T) (i : Fin (T + 1)) :
    hammingNorm (h.acc i) ≤ ∑ j, hammingNorm (h.data j) := by
  have bound (A : Finset (Fin (T + 1))) :
      hammingNorm (∑ j ∈ A, h.data j) ≤ ∑ j ∈ A, hammingNorm (h.data j) := by
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih =>
      simp only [sum_insert hj]
      exact (hammingNorm_add_le _ _).trans (Nat.add_le_add_left ih _)
  exact (bound _).trans (sum_le_sum_of_subset (filter_subset _ _))

theorem data_le_cost (h : History P S O T) : ∑ j, hammingNorm (h.data j) ≤ h.cost :=
  sum_le_sum fun i _ => by unfold History.slice; omega

/-- Two histories cheaper in total than the number of rounds share a round in which neither
flipped a report. -/
theorem exists_clean_slice (h k : History P S O T) (small : h.cost + k.cost < T + 1) :
    ∃ i, h.flipOld i = 0 ∧ h.flipSeam i = 0 ∧ k.flipOld i = 0 ∧ k.flipSeam i = 0 := by
  by_contra hnone
  have atLeast : ∀ i, 1 ≤ h.slice i + k.slice i := by
    intro i
    by_contra hlt
    unfold History.slice at hlt
    exact hnone ⟨i, hammingNorm_eq_zero.mp (by omega), hammingNorm_eq_zero.mp (by omega),
      hammingNorm_eq_zero.mp (by omega), hammingNorm_eq_zero.mp (by omega)⟩
  have hs := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin (T + 1)))) => atLeast i
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one, sum_add_distrib] at hs
  unfold History.cost at small
  omega

/-- **Distance of the repeated seam readout.** Two histories that produce the same record
from ideal seam words `s` and `u`, with total cost below `min d (T + 1)`, agree on the parity:
the announced eigenvalue is determined by the record. -/
theorem pair_bound (M : Model P S O) {d : ℕ} (hd : M.Protects d) (h k : History P S O T)
    (s u : S → F2) (heq : tape M h s = tape M k u) (small : h.cost + k.cost < min d (T + 1)) :
    bit s = bit u := by
  obtain ⟨sd, st⟩ := lt_min_iff.mp small
  obtain ⟨i, h1, h2, k1, k2⟩ := exists_clean_slice h k st
  have hi := congrFun heq i
  simp only [tape, h1, h2, k1, k2, add_zero, Prod.mk.injEq] at hi
  obtain ⟨hold, hseam⟩ := hi
  have hw : hammingNorm (h.acc i + k.acc i) < d := by
    have e1 := hammingNorm_add_le (h.acc i) (k.acc i)
    have e2 := (norm_acc_le h i).trans (data_le_cost h)
    have e3 := (norm_acc_le k i).trans (data_le_cost k)
    omega
  have hm := hd _ _ hold hw
  have p := congrArg bit hseam
  rw [bit_add, bit_add, bit_seam, bit_seam, hm] at p
  exact add_right_cancel p

open Classical in
/-- The minimum-cost decoder: the parity of a cheapest explanation of the record. -/
noncomputable def decode (M : Model P S O) (o : Tape S O T) : F2 :=
  if hx : ∃ n, ∃ (h : History P S O T) (s : S → F2), tape M h s = o ∧ h.cost = n then
    bit (Classical.choose (Classical.choose_spec (Nat.find_spec hx)))
  else 0

open Classical in
/-- **Decoding.** If twice the cost of the actual history is below `min d (T + 1)`, the
minimum-cost decoder announces the parity of the ideal seam word. -/
theorem decode_correct (M : Model P S O) {d : ℕ} (hd : M.Protects d) (h : History P S O T)
    (s : S → F2) (small : 2 * h.cost < min d (T + 1)) : decode M (tape M h s) = bit s := by
  have hx : ∃ n, ∃ (h' : History P S O T) (s' : S → F2),
      tape M h' s' = tape M h s ∧ h'.cost = n := ⟨_, h, s, rfl, rfl⟩
  simp only [decode, hx, ↓reduceDIte]
  have hmin := Nat.find_min' hx ⟨h, s, rfl, rfl⟩
  obtain ⟨hs', hc'⟩ := Classical.choose_spec (Classical.choose_spec (Nat.find_spec hx))
  exact pair_bound M hd _ h _ s hs' (by omega)

omit [Fintype P] [Fintype S] [Fintype O] in
theorem acc_quiet (i : Fin (T + 1)) : (quiet P S O T).acc i = 0 := by
  simp [History.acc, quiet]

/-- **Temporal sharpness.** Flipping one seam report in every round costs `T + 1` and gives
the record of the opposite parity with no fault. -/
theorem time_sharp (M : Model P S O) (r₀ : S) (s : S → F2) :
    ∃ (h : History P S O T) (u : S → F2), tape M h s = tape M (quiet P S O T) u ∧
      h.cost = T + 1 ∧ bit u ≠ bit s := by
  classical
  refine ⟨⟨0, 0, fun _ => Pi.single r₀ 1⟩, s + Pi.single r₀ 1, ?_, ?_, ?_⟩
  · funext i
    have h0 : (⟨0, 0, fun _ => Pi.single r₀ 1⟩ : History P S O T).acc i = 0 := by
      simp [History.acc]
    simp only [tape, h0, acc_quiet, map_zero]
    simp [quiet]
  · simp [History.cost, History.slice, hammingNorm_single r₀ (one_ne_zero (α := F2))]
  · rw [bit_add]
    have : bit (Pi.single r₀ (1 : F2)) = 1 := by simp [bit]
    rw [this]
    generalize bit s = b
    revert b
    decide

/-- **Spatial sharpness.** A data error invisible to the inherited checks that flips the parity,
placed before the first round, gives the record of the opposite parity with no fault. -/
theorem space_sharp (M : Model P S O) {v : P → F2} (hv0 : M.old v = 0) (hv1 : M.mask v = 1)
    (s : S → F2) :
    ∃ (h : History P S O T) (u : S → F2), tape M h s = tape M (quiet P S O T) u ∧
      h.cost = hammingNorm v ∧ bit u ≠ bit s := by
  let h : History P S O T := ⟨fun i => if i = 0 then v else 0, 0, 0⟩
  have hacc : ∀ i, h.acc i = v := by
    intro i
    simp only [History.acc, h]
    rw [sum_ite_eq']
    simp
  refine ⟨h, s + M.seam v, ?_, ?_, ?_⟩
  · funext i
    simp only [tape, hacc, acc_quiet, map_zero, hv0]
    simp [quiet, h]
  · simp only [History.cost, History.slice, h]
    rw [sum_eq_single 0]
    · simp
    · intro i _ hi
      simp [hi]
    · simp
  · rw [bit_add, bit_seam, hv1]
    generalize bit s = b
    revert b
    decide

end LatticeSurgery.SeamReadout

namespace LatticeSurgery.RoughSeam

open LatticeSurgery SeamReadout

variable (m : ℕ)

/-! ### The sites of the merged patch -/

/-- The sites of the merged patch are those of the top patch, of the bottom patch and the `m`
seam qubits. -/
def roughEquiv : RoughQubit m ≃ SurfaceQubit m ⊕ SurfaceQubit m ⊕ Fin m where
  toFun
    | .inl (r, c) =>
      if h : r.val ≤ m then .inl (.inl (⟨r.val, by omega⟩, c))
      else .inr (.inl (.inl (⟨r.val - (m + 1), by have := r.isLt; omega⟩, c)))
    | .inr (i, j) =>
      if h : i.val < m then .inl (.inr (⟨i.val, h⟩, j))
      else if h' : i.val = m then .inr (.inr j)
      else .inr (.inl (.inr (⟨i.val - (m + 1), by have := i.isLt; omega⟩, j)))
  invFun
    | .inl (.inl (r, c)) => .inl (⟨r.val, by have := r.isLt; omega⟩, c)
    | .inl (.inr (i, j)) => .inr (⟨i.val, by have := i.isLt; omega⟩, j)
    | .inr (.inl (.inl (r, c))) => .inl (⟨r.val + (m + 1), by have := r.isLt; omega⟩, c)
    | .inr (.inl (.inr (i, j))) => .inr (⟨i.val + (m + 1), by have := i.isLt; omega⟩, j)
    | .inr (.inr j) => .inr (⟨m, by omega⟩, j)
  left_inv q := by
    rcases q with ⟨r, c⟩ | ⟨i, j⟩
    · by_cases h : r.val ≤ m
      · simp [h]
      · simp only [h, dite_false, Sum.inl.injEq, Prod.mk.injEq, and_true, Fin.ext_iff]
        omega
    · by_cases h : i.val < m
      · simp [h]
      · by_cases h' : i.val = m
        · have hi : i = ⟨m, by clear h h'; omega⟩ := Fin.ext h'
          subst hi
          simp
        · simp only [h, h', dite_false, Sum.inr.injEq, Prod.mk.injEq, and_true, Fin.ext_iff]
          omega
  right_inv p := by
    rcases p with (⟨r, c⟩ | ⟨i, j⟩) | (⟨r, c⟩ | ⟨i, j⟩) | j
    · have : r.val ≤ m := by have := r.isLt; omega
      simp [this]
    · simp [i.isLt]
    · have : ¬ r.val + (m + 1) ≤ m := by omega
      simp [this]
    · have h1 : ¬ i.val + (m + 1) < m := by omega
      have h2 : i.val + (m + 1) ≠ m := by omega
      simp [h1, h2]
    · simp

theorem glue_eq (u₁ u₂ : SurfaceQubit m → F2) (s : Fin m → F2) (q : RoughQubit m) :
    glue m u₁ u₂ s q = Sum.elim u₁ (Sum.elim u₂ s) (roughEquiv m q) := by
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · simp only [glue, roughEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl
  · simp only [glue, roughEquiv, Equiv.coe_fn_mk]
    split_ifs <;> rfl

/-- The part of a merged word on the top patch. -/
def top (w : RoughQubit m → F2) : SurfaceQubit m → F2 := fun q => w ((roughEquiv m).symm (.inl q))

/-- The part of a merged word on the bottom patch. -/
def bot (w : RoughQubit m → F2) : SurfaceQubit m → F2 :=
  fun q => w ((roughEquiv m).symm (.inr (.inl q)))

/-- The part of a merged word on the seam qubits. -/
def seamPart (w : RoughQubit m → F2) : Fin m → F2 :=
  fun j => w ((roughEquiv m).symm (.inr (.inr j)))

theorem top_zero : top m 0 = 0 := rfl

theorem bot_zero : bot m 0 = 0 := rfl

theorem top_add (v z : RoughQubit m → F2) : top m (v + z) = top m v + top m z := rfl

theorem bot_add (v z : RoughQubit m → F2) : bot m (v + z) = bot m v + bot m z := rfl

theorem sum_split {β : Type*} [AddCommMonoid β] (g : RoughQubit m → β) :
    ∑ q, g q = ∑ q, g ((roughEquiv m).symm (.inl q)) +
      ∑ q, g ((roughEquiv m).symm (.inr (.inl q))) + ∑ j, g ((roughEquiv m).symm (.inr (.inr j)))
    := by
  rw [← (roughEquiv m).symm.sum_comp g, Fintype.sum_sum_type, add_assoc]
  congr 1
  exact Fintype.sum_sum_type _

/-- Dot products with a glued word split over the three parts. -/
theorem glue_dotProduct (x y : SurfaceQubit m → F2) (s : Fin m → F2)
    (w : RoughQubit m → F2) :
    glue m x y s ⬝ᵥ w = x ⬝ᵥ top m w + y ⬝ᵥ bot m w + s ⬝ᵥ seamPart m w := by
  unfold dotProduct
  rw [sum_split m]
  simp [glue_eq, top, bot, seamPart]

/-- The weight of a merged word is the sum of the weights of its three parts. -/
theorem hammingNorm_split (w : RoughQubit m → F2) :
    hammingNorm w = hammingNorm (top m w) + hammingNorm (bot m w) + hammingNorm (seamPart m w) :=
  by
  unfold hammingNorm
  simp only [card_filter]
  rw [sum_split m]
  rfl

theorem top_glue (x y : SurfaceQubit m → F2) (s : Fin m → F2) : top m (glue m x y s) = x := by
  funext q
  simp [top, glue_eq]

theorem bot_glue (x y : SurfaceQubit m → F2) (s : Fin m → F2) : bot m (glue m x y s) = y := by
  funext q
  simp [bot, glue_eq]

theorem seamPart_glue (x y : SurfaceQubit m → F2) (s : Fin m → F2) :
    seamPart m (glue m x y s) = s := by
  funext q
  simp [seamPart, glue_eq]

/-! ### The checks of the merged patch -/

/-- The `X` checks of a `surfaceCode m` patch. -/
abbrev patchHX : Matrix (Fin m × Fin (m + 1)) (SurfaceQubit m) F2 :=
  hgpHX (openRepCheck m) (openRepCheck m)

/-- The index of the seam row of vertices. -/
def seamRow : Fin (2 * m + 1) := ⟨m, by omega⟩

/-- The syndrome of a `Z` error on the `m + 1` new vertex checks of the seam. -/
def seamSyn (w : RoughQubit m → F2) : Fin (m + 1) → F2 := fun c => (roughHX m *ᵥ w) (seamRow m, c)

/-- The inherited syndromes: the vertex checks of the top and of the bottom patch. -/
def old (w : RoughQubit m → F2) : (Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1)) → F2 :=
  Sum.elim (patchHX m *ᵥ top m w) (patchHX m *ᵥ bot m w)

/-- The flip of the `X̄_top X̄_bottom` parity caused by a `Z` error. -/
def mask (w : RoughQubit m → F2) : F2 :=
  xRow m (Fin.last m) ⬝ᵥ top m w + xRow m 0 ⬝ᵥ bot m w

theorem mulVec_eq_dotProduct {ρ : Type*} [Fintype ρ] [DecidableEq ρ]
    (A : Matrix ρ (RoughQubit m) F2) (w : RoughQubit m → F2) (p : ρ) :
    (A *ᵥ w) p = (Pi.single p 1 ᵥ* A) ⬝ᵥ w := by
  rw [← dotProduct_mulVec, single_dotProduct, one_mul]

theorem combine_single_top (i : Fin m) (c : Fin (m + 1)) :
    combine m (Pi.single (i, c) 1) 0 0 = Pi.single (⟨i.val, by omega⟩, c) 1 := by
  funext ⟨k, c'⟩
  simp only [combine, combineRow, ext0, Pi.zero_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hk : k.val < m
  · simp only [hk, dite_true, ite_true, Fin.ext_iff]
  · have hk' : k.val ≠ i.val := by omega
    simp [hk, Fin.ext_iff, hk']

theorem combine_single_bot (i : Fin m) (c : Fin (m + 1)) :
    combine m 0 (Pi.single (i, c) 1) 0 = Pi.single (⟨i.val + (m + 1), by omega⟩, c) 1 := by
  funext ⟨k, c'⟩
  simp only [combine, combineRow, ext0, Pi.zero_apply, Pi.single_apply, Prod.mk.injEq]
  by_cases hk : k.val < m
  · have hk' : k.val ≠ i.val + (m + 1) := by omega
    simp [hk, Fin.ext_iff, hk']
  · by_cases hkm : k.val = m
    · have hk' : k.val ≠ i.val + (m + 1) := by omega
      simp [hkm, Fin.ext_iff, show m ≠ i.val + (m + 1) by omega]
    · have hlt : k.val - (m + 1) < m := by have := k.isLt; omega
      simp only [hk, hkm, ite_false, hlt, dite_true, Fin.ext_iff]
      have : (k.val - (m + 1) = i.val) ↔ (k.val = i.val + (m + 1)) := by omega
      simp [this]

/-- **The inherited checks of the top patch.** Off the seam, the vertex checks of the merged
patch in the top half are those of the top patch. -/
theorem inherited_top (w : RoughQubit m → F2) (i : Fin m) (c : Fin (m + 1)) :
    (roughHX m *ᵥ w) (⟨i.val, by omega⟩, c) = (patchHX m *ᵥ top m w) (i, c) := by
  rw [mulVec_eq_dotProduct, ← combine_single_top, combine_vecMul, zero_smul, add_zero,
    glue_dotProduct, Matrix.zero_vecMul, zero_dotProduct, zero_dotProduct, add_zero, add_zero,
    ← dotProduct_mulVec, single_dotProduct, one_mul]

/-- **The inherited checks of the bottom patch.** -/
theorem inherited_bottom (w : RoughQubit m → F2) (i : Fin m) (c : Fin (m + 1)) :
    (roughHX m *ᵥ w) (⟨i.val + (m + 1), by omega⟩, c) = (patchHX m *ᵥ bot m w) (i, c) := by
  rw [mulVec_eq_dotProduct, ← combine_single_bot, combine_vecMul, zero_smul, add_zero,
    glue_dotProduct, Matrix.zero_vecMul, zero_dotProduct, zero_dotProduct, zero_add, add_zero,
    ← dotProduct_mulVec, single_dotProduct, one_mul]

/-- **The seam measures `X̄_top X̄_bottom`.** The sum of the seam syndrome bits of a `Z` error
is its overlap with the two logical `X` strings next to the seam. -/
theorem seam_parity (w : RoughQubit m → F2) : ∑ c, seamSyn m w c = mask m w := by
  have h := congrArg (· ⬝ᵥ w) (roughMerge_seam_sum m)
  simp only [sum_dotProduct] at h
  rw [glue_dotProduct, zero_dotProduct, add_zero] at h
  rw [mask, ← h]
  rfl

/-- The rough merge as a seam readout model. -/
def model : Model (RoughQubit m) (Fin (m + 1)) ((Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1)))
    where
  old :=
    { toFun := old m
      map_zero' := by funext p; rcases p with p | p <;> simp [old, top_zero, bot_zero]
      map_add' v z := by
        funext p
        rcases p with p | p <;> simp [old, top_add, bot_add, Matrix.mulVec_add] }
  seam :=
    { toFun := seamSyn m
      map_zero' := by funext c; simp [seamSyn]
      map_add' v z := by funext c; simp [seamSyn, Matrix.mulVec_add] }
  mask :=
    { toFun := mask m
      map_zero' := by simp [mask, top_zero, bot_zero]
      map_add' v z := by
        simp only [mask]
        rw [top_add, bot_add, dotProduct_add, dotProduct_add]
        abel }
  parity := seam_parity m

/-- A `Z` error on a patch that commutes with the patch's `X` checks and is lighter than the
patch distance commutes with every logical `X` row. -/
theorem row_dot_eq_zero {x : SurfaceQubit m → F2} (hx : patchHX m *ᵥ x = 0)
    (hsmall : hammingNorm x < m + 1) (r : Fin (m + 1)) : xRow m r ⬝ᵥ x = 0 := by
  have hdual : x ∈ (surfaceCode m).C_X.dual := by
    rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
      LinearCode.mem_ofCheck]
    exact hx
  have hZ : (surfaceCode m).ZDistGE (m + 1) :=
    CSSCode.le_zDistance_iff.mp (by rw [zDistance_surfaceCode])
  have := LinearCode.mem_dual.mp (xRow_logical m r).1 x (hZ x hdual hsmall)
  rwa [dotProduct_comm] at this

/-- **Protection to the patch distance.** Two `Z` errors with the same inherited syndromes and
a difference lighter than `m + 1` flip the `X̄_top X̄_bottom` parity in the same way. -/
theorem protects : (model m).Protects (m + 1) := by
  intro v z hold hw
  have hd : (model m).old (v + z) = 0 := by rw [map_add, hold]; exact F2.vec_add_self _
  have ht : patchHX m *ᵥ top m (v + z) = 0 := funext fun j => congrFun hd (.inl j)
  have hb : patchHX m *ᵥ bot m (v + z) = 0 := funext fun j => congrFun hd (.inr j)
  have hsplit := hammingNorm_split m (v + z)
  have h0 : (model m).mask (v + z) = 0 := by
    change mask m (v + z) = 0
    rw [mask, row_dot_eq_zero m ht (by omega), row_dot_eq_zero m hb (by omega), add_zero]
  rw [map_add] at h0
  exact CharTwo.add_eq_zero.mp h0

/-! ### The distance statements -/

/-- The logical `Z̄` string of the top patch, as a `Z` error on the merged patch. -/
def topZLog : RoughQubit m → F2 := glue m (surfaceZLogRight m) 0 0

theorem xRow_dot_zLogRight (r : Fin (m + 1)) : xRow m r ⬝ᵥ surfaceZLogRight m = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, xRow, surfaceZLogRight,
    Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single r]
  · rw [Finset.sum_eq_single (Fin.last m)]
    · simp
    · intro c _ hc; simp [hc]
    · simp
  · intro r' _ hr'; exact Finset.sum_eq_zero fun c _ => by simp [hr']
  · simp

theorem hammingNorm_zLogRight : hammingNorm (surfaceZLogRight m) = m + 1 := by
  unfold hammingNorm
  rw [Finset.card_filter]
  simp only [surfaceZLogRight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Fintype.sum_prod_type]
  simp

theorem old_topZLog : (model m).old (topZLog m) = 0 := by
  have hz := surfaceZLogRight_mem_dual_C_X m
  rw [surfaceCode, CSSCode.hgp, CSSCode.ofCheck_C_X, LinearCode.dual_ofGenerator,
    LinearCode.mem_ofCheck] at hz
  funext p
  rcases p with p | p
  · change (patchHX m *ᵥ top m (topZLog m)) p = 0
    rw [topZLog, top_glue, hz]
    rfl
  · change (patchHX m *ᵥ bot m (topZLog m)) p = 0
    rw [topZLog, bot_glue, Matrix.mulVec_zero]
    rfl

theorem mask_topZLog : (model m).mask (topZLog m) = 1 := by
  change mask m (topZLog m) = 1
  rw [mask, topZLog, top_glue, bot_glue, xRow_dot_zLogRight, dotProduct_zero, add_zero]

theorem hammingNorm_topZLog : hammingNorm (topZLog m) = m + 1 := by
  rw [hammingNorm_split, topZLog, top_glue, bot_glue, seamPart_glue, hammingNorm_zLogRight]
  simp

/-- **Undetected incoming errors.** A `Z` error that is invisible to the inherited checks of
both patches and flips the `X̄_top X̄_bottom` parity has weight at least `m + 1`; the logical
`Z̄` string of the top patch attains the bound. -/
theorem undetected_distance :
    (∀ w : RoughQubit m → F2, (model m).old w = 0 → (model m).mask w = 1 →
      m + 1 ≤ hammingNorm w) ∧
    ∃ w : RoughQubit m → F2, (model m).old w = 0 ∧ (model m).mask w = 1 ∧
      hammingNorm w = m + 1 := by
  refine ⟨fun w hw0 hw1 => ?_, topZLog m, old_topZLog m, mask_topZLog m, hammingNorm_topZLog m⟩
  by_contra hsmall
  push Not at hsmall
  have := protects m w 0 (by rw [hw0, map_zero]) (by simpa using hsmall)
  rw [hw1, map_zero] at this
  exact one_ne_zero this

/-- **The repeated rough-seam readout has distance `min (m + 1) (T + 1)`.** Two histories that
explain the same record of the inherited and seam reports, with total cost below
`min (m + 1) (T + 1)`, agree on the measured eigenvalue of `X̄_top X̄_bottom`. -/
theorem xx_pair_bound {T : ℕ} (h k : History (RoughQubit m) (Fin (m + 1))
    ((Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))) T) (s u : Fin (m + 1) → F2)
    (heq : tape (model m) h s = tape (model m) k u)
    (small : h.cost + k.cost < min (m + 1) (T + 1)) : bit s = bit u :=
  pair_bound (model m) (protects m) h k s u heq small

/-- **Decoding the rough merge.** The minimum-cost decoder recovers the eigenvalue of
`X̄_top X̄_bottom` whenever twice the number of faults is below `min (m + 1) (T + 1)`. -/
theorem xx_decode {T : ℕ} (h : History (RoughQubit m) (Fin (m + 1))
    ((Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))) T) (s : Fin (m + 1) → F2)
    (small : 2 * h.cost < min (m + 1) (T + 1)) : decode (model m) (tape (model m) h s) = bit s :=
  decode_correct (model m) (protects m) h s small

/-- **The distance `min (m + 1) (T + 1)` is exact.** A seam report flipped in every round
(cost `T + 1`) and the logical `Z̄` of the top patch before the first round (cost `m + 1`) each
reproduce the fault-free record of the opposite parity. -/
theorem xx_sharp (T : ℕ) (s : Fin (m + 1) → F2) :
    (∃ (h : History (RoughQubit m) (Fin (m + 1))
        ((Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))) T) (u : Fin (m + 1) → F2),
      tape (model m) h s = tape (model m) (quiet _ _ _ T) u ∧ h.cost = T + 1 ∧
        bit u ≠ bit s) ∧
    ∃ (h : History (RoughQubit m) (Fin (m + 1))
        ((Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))) T) (u : Fin (m + 1) → F2),
      tape (model m) h s = tape (model m) (quiet _ _ _ T) u ∧ h.cost = m + 1 ∧
        bit u ≠ bit s := by
  refine ⟨time_sharp (model m) 0 s, ?_⟩
  obtain ⟨h, u, h1, h2, h3⟩ := space_sharp (T := T) (model m) (old_topZLog m) (mask_topZLog m) s
  exact ⟨h, u, h1, h2.trans (hammingNorm_topZLog m), h3⟩

/-- **One round has measurement distance `1`.** Without repetition a single flipped seam
report reproduces the record of the opposite parity. -/
theorem xx_raw_distance (s : Fin (m + 1) → F2) :
    ∃ (h : History (RoughQubit m) (Fin (m + 1))
        ((Fin m × Fin (m + 1)) ⊕ (Fin m × Fin (m + 1))) 0) (u : Fin (m + 1) → F2),
      tape (model m) h s = tape (model m) (quiet _ _ _ 0) u ∧ h.cost = 1 ∧ bit u ≠ bit s :=
  time_sharp (model m) 0 s

end LatticeSurgery.RoughSeam
