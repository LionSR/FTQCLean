/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitTV.Threshold
import FTQCLean.FT.CircuitMemory.Surgery

/-!
# Circuit-level lattice surgery with in-flight readout: merge and split

The `Z ⊗ Z` lattice-surgery measurement of two distance-`d` rotated surface-code patches as a
time-varying circuit on the `(2d + 1) × d` grid (`RotRect.rectSched (2d + 1) d`): the patches
occupy the data rows `0, …, d - 1` and `d + 1, …, 2d`, the seam is row `d`.

* In the rounds before `m0` and after `m1` (*split* rounds) the two patches are measured
  separately: the `Z`-checks touching the seam (`CircuitSurgery.mergeB`) are off and the
  `X`-checks of the plaquette rows `d` and `d + 1` act only on their non-seam qubits (`splitX`), as
  the boundary checks of the patches. The seam qubits idle.
* In the rounds `m0, …, m1` (*merged* rounds) the merged patch is measured.

All data qubits are read out in the `Z` basis at the end. The observable is the **in-flight
readout of `Z ⊗ Z`**: the parity of the outcomes of the seam checks in the first merged round
(`rMask m0 (mergeB d)`). The detectors are all comparisons of consecutive outcomes, except those
at the merge (random) and at the split (where the seam checks stop).

The circuit-level distance is `min(d, m1 - m0 + 1)`: the timelike part comes from repeating the
seam-check measurements, the spacelike one from the patches. It is certified by round cuts
(`TVExtraction.distGE_memDemT_of_rMask`): cut `i` is the parity of the merged checks between the
data rows `d - 1 - i` and `d + 1 + i` in round `m0 + i`. Inner cuts come earlier, so a fault
on a `Z`-check gate of the round of a cut never touches the data parity of a later cut.

## Main results

* `TVSurgery.surgSched`: the merge-and-split schedule.
* `TVSurgery.distGE_surg`: the circuit-level distance `min(d, m1 - m0 + 1)`.
* `TVSurgery.surgeryTV_decoded_tv_le`: **the circuit-level bound for lattice surgery with
  in-flight readout**, from every input on which the patch checks and `Z ⊗ Z` are deterministic.
* `TVSurgery.surgeryTV_threshold`: **the threshold theorem**: `d` rounds before, `d + 1` rounds
  during and `d` rounds after the merge, from the seam input, decoded by minimum weight.
-/

open Finset Matrix FlatCircuit ComposableFT CSSExtraction TVExtraction RotRect CircuitSurgery

namespace TVSurgery

variable {d : ℕ}

/-- The data rows of the slots of an `X`-check on plaquette row `r`. -/
def slotRow (r : ℕ) (k : Fin 4) : ℕ := if k.val < 2 then r - 1 else r

/-- The slots of the `X`-check on plaquette `(r, c)` in a split round: the seam qubits removed. -/
def splitX (d : ℕ) (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (k : Fin 4) :
    Option (RQ (2 * d + 1) d) :=
  if (if k.val < 2 then r.val - 1 else r.val) ≠ d then rotX (2 * d + 1) d r c k else none

/-- Whether round `ρ` is a merged round. -/
def Merged (m0 m1 : ℕ) {T : ℕ} (ρ : Fin (T + 1)) : Prop := m0 ≤ ρ.val ∧ ρ.val ≤ m1

instance (m0 m1 : ℕ) {T : ℕ} (ρ : Fin (T + 1)) : Decidable (Merged m0 m1 ρ) := by
  unfold Merged; infer_instance

/-- **The merge-and-split schedule.** -/
abbrev surgSched (d m0 m1 T : ℕ) : TSched (RQ (2 * d + 1) d) T where
  sh := rectSched (2 * d + 1) d
  tX ρ a k := if Merged m0 m1 ρ then (rectSched (2 * d + 1) d).sX a k
    else splitX d (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2 k
  tZ ρ b k := if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).sZ b k else none

variable {m0 m1 T : ℕ}

/-- The coordinates of an `X`-plaquette. -/
def coordX (a : Fin (rectSched (2 * d + 1) d).nX) : Fin (2 * d + 1 + 1) × Fin (d + 1) :=
  finProdFinEquiv.symm a

theorem surg_isSub : (surgSched d m0 m1 T).IsSub := by
  refine ⟨fun ρ a k q h => ?_, fun ρ b k q h => ?_⟩
  · have h' : (if Merged m0 m1 ρ then (rectSched (2 * d + 1) d).sX a k
        else splitX d (coordX a).1 (coordX a).2 k) = some q := h
    change (rectSched (2 * d + 1) d).sX a k = some q
    by_cases hm : Merged m0 m1 ρ
    · simpa only [hm, ↓reduceIte] using h'
    · simp only [hm, ↓reduceIte, splitX] at h'
      split_ifs at h' <;> exact h'
  · have h' : (if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).sZ b k
        else none) = some q := h
    change (rectSched (2 * d + 1) d).sZ b k = some q
    split_ifs at h'
    exact h'

theorem surg_hZ (ρ : Fin (T + 1)) (b : Fin (rectSched (2 * d + 1) d).nZ) :
    (surgSched d m0 m1 T).hZ ρ b =
      if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).hZ b else 0 := by
  funext q
  change (∑ k : Fin 4, if (if Merged m0 m1 ρ ∨ b ∉ mergeB d then (rectSched (2 * d + 1) d).sZ b k
    else none) = some q then (1 : F2) else 0) = _
  by_cases h : Merged m0 m1 ρ ∨ b ∉ mergeB d
  · simp only [h, ↓reduceIte]
    rfl
  · simp [h]

theorem surg_hX_dot (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX)
    (v : RQ (2 * d + 1) d → F2) :
    (surgSched d m0 m1 T).hX ρ a ⬝ᵥ v =
      ∑ k : Fin 4, zAt v (if Merged m0 m1 ρ then rotX (2 * d + 1) d (coordX a).1 (coordX a).2 k
        else splitX d (coordX a).1 (coordX a).2 k) := by
  rw [← sum_zAt_tX]
  rfl

/-! ### Split checks -/

/-- A split `X`-check meets every row evenly. -/
theorem splitX_dot_zrow (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (i : ℕ) :
    ∑ k : Fin 4, zAt (zrow (2 * d + 1) d i) (splitX d r c k) = 0 := by
  rw [Fin.sum_univ_four]
  simp only [splitX, rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff,
    zero_le, ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, RotatedMemory.zAt_ite_none, zAt_qAt,
    zrow]
  split_ifs <;> first | rfl | omega

theorem rotX_row {r : Fin (2 * d + 1 + 1)} {c : Fin (d + 1)} {k : Fin 4} {q : RQ (2 * d + 1) d}
    (h : rotX (2 * d + 1) d r c k = some q) :
    q.1.val = if k.val < 2 then r.val - 1 else r.val := by
  simp only [rotX, Option.ite_none_right_eq_some, qAt_eq_some] at h
  split_ifs at h ⊢ <;> omega

/-- A split `X`-check agrees with the full one on vectors vanishing on the seam. -/
theorem zAt_splitX {v : RQ (2 * d + 1) d → F2} (hv : ∀ q : RQ (2 * d + 1) d, q.1.val = d → v q = 0)
    (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (k : Fin 4) :
    zAt v (splitX d r c k) = zAt v (rotX (2 * d + 1) d r c k) := by
  unfold splitX
  by_cases h : (if k.val < 2 then r.val - 1 else r.val) ≠ d
  · rw [ite_eq_left h]
  · rw [ite_eq_right h]
    rcases ho : rotX (2 * d + 1) d r c k with _ | q
    · rfl
    · exact (hv q ((rotX_row ho).trans (of_not_not h))).symm

/-- A split `X`-check commutes with every `Z`-check off the seam. -/
theorem splitX_dot_hZ (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1))
    {b : Fin (rectSched (2 * d + 1) d).nZ} (hb : b ∉ mergeB d) :
    ∑ k : Fin 4, zAt ((rectSched (2 * d + 1) d).hZ b) (splitX d r c k) = 0 := by
  rw [Finset.sum_congr rfl fun k _ => zAt_splitX (hZ_seam hb) r c k, ← hX_dot_eq]
  exact horth _ _

/-- **Orthogonality in every round.** -/
theorem surg_horth (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX)
    (b : Fin (rectSched (2 * d + 1) d).nZ) :
    (surgSched d m0 m1 T).hX ρ a ⬝ᵥ (surgSched d m0 m1 T).hZ ρ b = 0 := by
  rw [surg_hZ]
  split_ifs with hb
  · rw [surg_hX_dot]
    by_cases hm : Merged m0 m1 ρ
    · simp only [hm, ↓reduceIte]
      exact (Sched.hX_dotProduct (rectSched (2 * d + 1) d) a _).symm.trans (horth a b)
    · simp only [hm, ↓reduceIte]
      exact splitX_dot_hZ _ _ (by tauto)
  · exact dotProduct_zero _

theorem surg_hX_dot_zrow (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX) (i : ℕ) :
    (surgSched d m0 m1 T).hX ρ a ⬝ᵥ zrow (2 * d + 1) d i = 0 := by
  rw [surg_hX_dot]
  by_cases hm : Merged m0 m1 ρ
  · simp only [hm, ↓reduceIte]
    exact (Sched.hX_dotProduct (rectSched (2 * d + 1) d) a _).symm.trans
      (hX_dotProduct_zrow a i)
  · simp only [hm, ↓reduceIte]
    exact splitX_dot_zrow _ _ i

/-! ### Hooks -/

theorem hookFlipT_add {V : Type} {T : ℕ} (S : TSched V T) (r : Fin (T + 1)) (z z' : V → F2)
    (a : Fin S.sh.nX) (k : Fin S.sh.W) (u v : F2) :
    hookFlipT S r (z + z') a k u v = hookFlipT S r z a k u v + hookFlipT S r z' a k u v := by
  simp only [hookFlipT, zAt_add, ite_add_zero, Finset.sum_add_distrib]
  ring

/-- The hook of a split `X`-check flips only the row of its slot. -/
theorem splitX_hook_row (r : Fin (2 * d + 1 + 1)) (c : Fin (d + 1)) (k : Fin 4) (u v : F2)
    (i : ℕ)
    (h : u * (∑ k' : Fin 4, if k < k' then zAt (zrow (2 * d + 1) d i) (splitX d r c k') else 0) +
      v * zAt (zrow (2 * d + 1) d i) (splitX d r c k) ≠ 0) :
    i = if k.val < 2 then r.val - 1 else r.val := by
  by_contra hne
  apply h
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, splitX, rotX,
      RotatedMemory.zAt_ite_none, zAt_qAt, zrow, Fin.sum_univ_four, lt_self_iff_false,
      zero_lt_one, Fin.coe_ofNat_eq_mod, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero,
      dite_eq_ite, zero_add, Fin.reduceLT, Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self,
      Nat.zero_mod, mul_ite, mul_dite, mul_one, mul_zero, Fin.mk_one, not_lt_zero, add_zero,
      Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd, Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

theorem surg_hook_row (ρ : Fin (T + 1)) (a : Fin (rectSched (2 * d + 1) d).nX) (k : Fin 4)
    (u v : F2) (i : ℕ)
    (h : hookFlipT (surgSched d m0 m1 T) ρ (zrow (2 * d + 1) d i) a k u v ≠ 0) :
    i = if k.val < 2 then (coordX a).1.val - 1 else (coordX a).1.val := by
  have h' : u * (∑ k' : Fin 4, if k < k' then zAt (zrow (2 * d + 1) d i)
      (if Merged m0 m1 ρ then rotX (2 * d + 1) d (coordX a).1 (coordX a).2 k'
        else splitX d (coordX a).1 (coordX a).2 k') else 0) +
      v * zAt (zrow (2 * d + 1) d i)
        (if Merged m0 m1 ρ then rotX (2 * d + 1) d (coordX a).1 (coordX a).2 k
          else splitX d (coordX a).1 (coordX a).2 k) ≠ 0 := h
  generalize coordX a = rc at h' ⊢
  obtain ⟨r, c⟩ := rc
  by_cases hm : Merged m0 m1 ρ
  · simp only [hm, ↓reduceIte] at h'
    refine hook_row r c k u v i ?_
    rw [hookFlip_eq]
    exact h'
  · simp only [hm, ↓reduceIte] at h'
    exact splitX_hook_row r c k u v i h'

/-! ### Detectors and determinism -/

/-- The excluded comparisons: the seam checks at the merge (random) and at the split. -/
def surgE (d m0 m1 T : ℕ) : Finset (Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ) :=
  univ.filter fun c => c.2 ∈ mergeB d ∧ (c.1.val = m0 ∨ c.1.val = m1 + 1)

theorem surg_hZ_succ (n : ℕ) (hn : n + 1 ≤ T) (b : Fin (rectSched (2 * d + 1) d).nZ)
    (h : ¬ (b ∈ mergeB d ∧ (n + 1 = m0 ∨ n + 1 = m1 + 1))) :
    (surgSched d m0 m1 T).hZ ⟨n + 1, by omega⟩ b = (surgSched d m0 m1 T).hZ ⟨n, by omega⟩ b := by
  rw [surg_hZ, surg_hZ]
  simp only [Merged]
  by_cases hb : b ∈ mergeB d
  · simp only [hb, true_and] at h
    simp only [hb, not_true_eq_false, or_false]
    split_ifs <;> first | rfl | omega
  · simp [hb]

theorem surg_constAt (c : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ)
    (hc : c ∉ surgE d m0 m1 T) : ConstAt (surgSched d m0 m1 T) c := by
  obtain ⟨t, b⟩ := c
  intro h0 hT
  dsimp only at h0 hT ⊢
  obtain ⟨n, hn⟩ : ∃ n, t.val = n + 1 := ⟨t.val - 1, by omega⟩
  have key := surg_hZ_succ (d := d) (m0 := m0) (m1 := m1) (T := T) n (by omega) b
    (fun ⟨h1, h2⟩ => hc (by
      simp only [surgE, mem_filter, mem_univ, true_and]; exact ⟨h1, by omega⟩))
  have e1 : (⟨t.val, by omega⟩ : Fin (T + 1)) = ⟨n + 1, by omega⟩ := Fin.ext hn
  have e2 : (⟨t.val - 1, by omega⟩ : Fin (T + 1)) = ⟨n, by omega⟩ := Fin.ext (by simp only; omega)
  rw [e1, e2]
  exact key

/-- **The kept comparisons are deterministic** on every input on which the patch checks are. -/
theorem surg_detCond (A : LinearCode F2 (RQ (2 * d + 1) d))
    (hZA : ∀ b ∉ mergeB d, (rectSched (2 * d + 1) d).hZ b ∈ A.dual)
    (c : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ) (hc : c ∉ surgE d m0 m1 T) :
    DetCond (S := surgSched d m0 m1 T) A (TVExtraction.detRow c) := by
  obtain ⟨t, b⟩ := c
  have hc' : ¬ (b ∈ mergeB d ∧ (t.val = m0 ∨ t.val = m1 + 1)) := by
    simpa only [surgE, mem_filter, mem_univ, true_and] using hc
  rcases Nat.lt_or_ge t.val (T + 1) with ht | ht
  · rcases Nat.eq_zero_or_eq_succ_pred t.val with h0 | h0
    · have e : t = 0 := Fin.ext h0
      subst e
      refine detCond_detRow_zero (S := surgSched d m0 m1 T) A b ?_ (fun a => surg_horth 0 a b)
      rw [surg_hZ]
      split_ifs with h
      · by_cases hb : b ∈ mergeB d
        · rcases h with hm | hm
          · exact absurd ⟨hb, Or.inl (by simp [Merged] at hm; simp; omega)⟩ hc'
          · exact absurd hb hm
        · exact hZA b hb
      · exact A.dual.zero_mem
    · obtain ⟨n, hn⟩ : ∃ n, t.val = n + 1 := ⟨t.val.pred, h0⟩
      rw [show t = ⟨n + 1, by omega⟩ from Fin.ext hn]
      rw [hn] at hc'
      refine detCond_detRow_eq (S := surgSched d m0 m1 T) A n (by omega) b
        (surg_hZ_succ (T := T) n (by omega) b ?_) (fun a => surg_horth _ a b)
      simpa using hc'
  · have e : t = Fin.last (T + 1) := Fin.ext (by simp only [Fin.val_last]; omega)
    subst e
    exact detCond_detRow_last (S := surgSched d m0 m1 T) A b

/-! ### Cuts -/

/-- The merged checks between the data rows `ρ` and `2d - ρ`. -/
def cut (d ρ : ℕ) : Finset (Fin (rectSched (2 * d + 1) d).nZ) :=
  univ.filter fun b => ρ < (coordR b).1.val ∧ (coordR b).1.val ≤ 2 * d - ρ

theorem mergeB_eq_cut (hd : 1 ≤ d) : mergeB d = cut d (d - 1) := by
  ext b
  simp only [mergeB, cut, mem_filter, mem_univ, true_and]
  omega

theorem mergeB_subset_cut (hd : 1 ≤ d) {ρ : ℕ} (hρ : ρ ≤ d - 1) : mergeB d ⊆ cut d ρ := by
  intro b hb
  simp only [mergeB, cut, mem_filter, mem_univ, true_and] at hb ⊢
  omega

/-- **The product of the checks of a cut** is the pair of data rows bounding it. -/
theorem sum_cut (ρ : ℕ) (hρ : ρ < d) :
    ∑ b ∈ cut d ρ, (rectSched (2 * d + 1) d).hZ b =
      zrow (2 * d + 1) d ρ + zrow (2 * d + 1) d (2 * d - ρ) := by
  rw [zrow_add_zrow _ _ (by omega) (by omega), cut, Finset.sum_filter]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [lamR]
  split_ifs <;> first | (exfalso; omega) |
    simp only [add_zero, zero_add, one_smul, zero_smul, F2.add_self]

theorem zU_merged {τ : Fin (T + 1)} (hτ : Merged m0 m1 τ)
    (U : Finset (Fin (rectSched (2 * d + 1) d).nZ)) :
    zU (S := surgSched d m0 m1 T) τ U = ∑ b ∈ U, (rectSched (2 * d + 1) d).hZ b := by
  unfold zU
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [surg_hZ, ite_eq_left (Or.inl hτ)]

theorem rotZ_row {R C : ℕ} {r : Fin (R + 1)} {c : Fin (C + 1)} {k : Fin 4} {q : RQ R C}
    (h : rotZ R C r c k = some q) : q.1.val + 1 = r.val ∨ q.1.val = r.val := by
  simp only [rotZ, Option.ite_none_right_eq_some, qAt_eq_some] at h
  split_ifs at h <;> omega

/-- The cut coefficients: the comparisons of the checks of `B` after round `m` and of the other
checks of `U` up to round `n`. -/
def cutCoef {V : Type} {T : ℕ} {S : TSched V T} (B U : Finset (Fin S.sh.nZ)) (m n : ℕ)
    (c : Fin (T + 2) × Fin S.sh.nZ) : F2 :=
  if c.2 ∈ B then (if m < c.1.val ∧ c.1.val ≤ n then 1 else 0)
  else if c.2 ∈ U then (if c.1.val ≤ n then 1 else 0) else 0

/-- **A round cut is the observable plus kept comparisons.** -/
theorem cut_identity {V : Type} [DecidableEq V] [Fintype V] {T : ℕ} {S : TSched V T}
    (E : Finset (Fin (T + 2) × Fin S.sh.nZ)) {B U : Finset (Fin S.sh.nZ)} (hBU : B ⊆ U)
    {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ T) (hE : ∀ c ∈ E, cutCoef B U m n c = 0) :
    ∑ c, cutCoef B U m n c • detRowE E c + rMask ⟨m, by omega⟩ B = rMask ⟨n, by omega⟩ U := by
  have h1 : ∀ c, cutCoef B U m n c • detRowE E c = cutCoef B U m n c • TVExtraction.detRow c := by
    intro c
    unfold detRowE
    split_ifs with hc
    · rw [hE c hc, zero_smul, zero_smul]
    · rfl
  have h2 : ∀ b, ∑ t : Fin (T + 2), cutCoef B U m n (t, b) • TVExtraction.detRow (t, b) =
      (if b ∈ U then mZ ⟨n, by omega⟩ b else 0) +
        (if b ∈ B then mZ ⟨m, by omega⟩ b else 0) := by
    intro b
    by_cases hb : b ∈ B
    · simp only [cutCoef, hb, ↓reduceIte, hBU hb]
      exact sum_detRow_window b hmn hn
    · by_cases hbU : b ∈ U
      · simp only [cutCoef, hb, hbU, ↓reduceIte, add_zero]
        exact sum_detRow_le b n hn
      · simp [cutCoef, hb, hbU]
  simp only [h1]
  rw [Fintype.sum_prod_type_right]
  simp only [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, rMask]
  rw [add_assoc, F2.vec_add_self, add_zero]

/-! ### Distance -/

/-- **The circuit-level distance of lattice surgery with in-flight readout** is at least
`min(d, m1 - m0 + 1)`. -/
theorem distGE_surg (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T) :
    (memDemT (surgSched d m0 m1 T) (surgE d m0 m1 T)
      (rMask ⟨m0, by omega⟩ (mergeB d))).DistGE (min d (m1 - m0 + 1)) := by
  have hDd : min d (m1 - m0 + 1) ≤ d := min_le_left _ _
  have hDM : min d (m1 - m0 + 1) ≤ m1 - m0 + 1 := min_le_right _ _
  have hmerged : ∀ i : Fin (min d (m1 - m0 + 1)),
      Merged m0 m1 (⟨m0 + i.val, by have := i.isLt; omega⟩ : Fin (T + 1)) := fun i => by
    have := i.isLt
    exact ⟨by simp only; omega, by simp only; omega⟩
  have hz : ∀ i : Fin (min d (m1 - m0 + 1)),
      zU (S := surgSched d m0 m1 T) ⟨m0 + i.val, by have := i.isLt; omega⟩
        (cut d (d - 1 - i.val)) =
        zrow (2 * d + 1) d (d - 1 - i.val) + zrow (2 * d + 1) d (2 * d - (d - 1 - i.val)) :=
    fun i => by rw [zU_merged (hmerged i), sum_cut _ (by omega)]
  refine distGE_memDemT_of_rMask (S := surgSched d m0 m1 T) (D := min d (m1 - m0 + 1))
    (surgE d m0 m1 T) _
    (fun i => cutCoef (mergeB d) (cut d (d - 1 - i.val)) m0 (m0 + i.val))
    (fun i => ⟨m0 + i.val, by have := i.isLt; omega⟩) (fun i => cut d (d - 1 - i.val))
    (fun i => ?_) (fun i j h => ?_) (fun q i j hi hj => ?_)
    (fun r a k u v i j _ _ hi hj => ?_) (fun i r a _ => ?_) (fun i j hij b hb k q hq => ?_)
  · have := i.isLt
    refine cut_identity _ (mergeB_subset_cut hd (by omega)) (by omega) (by omega) ?_
    intro c hc
    simp only [surgE, mem_filter, mem_univ, true_and] at hc
    simp only [cutCoef, hc.1, ↓reduceIte]
    exact ite_eq_right fun h => by omega
  · have := congrArg Fin.val h
    simp only at this
    exact Fin.ext (by omega)
  · have := i.isLt
    have := j.isLt
    rw [hz] at hi hj
    simp only [zrow, Pi.add_apply] at hi hj
    apply Fin.ext
    split_ifs at hi hj <;> first | omega | exact absurd rfl hi | exact absurd rfl hj
  · have key : ∀ m : Fin (min d (m1 - m0 + 1)),
        hookFlipT (surgSched d m0 m1 T) r (zrow (2 * d + 1) d (d - 1 - m.val) +
          zrow (2 * d + 1) d (2 * d - (d - 1 - m.val))) a k u v ≠ 0 →
        d - 1 - m.val = (if k.val < 2 then (coordX a).1.val - 1 else (coordX a).1.val) ∨
          2 * d - (d - 1 - m.val) =
            (if k.val < 2 then (coordX a).1.val - 1 else (coordX a).1.val) := by
      intro m hm
      rw [hookFlipT_add] at hm
      by_cases h1 : hookFlipT (surgSched d m0 m1 T) r (zrow (2 * d + 1) d (d - 1 - m.val)) a k
          u v = 0
      · rw [h1, zero_add] at hm
        exact Or.inr (surg_hook_row r a k u v _ hm)
      · exact Or.inl (surg_hook_row r a k u v _ h1)
    rw [hz] at hi hj
    have := i.isLt
    have := j.isLt
    have h1 := key i hi
    have h2 := key j hj
    apply Fin.ext
    split_ifs at h1 h2 <;> omega
  · rw [hz, dotProduct_add, surg_hX_dot_zrow, surg_hX_dot_zrow, add_zero]
  · have hlt : i.val < j.val := by
      have := Fin.lt_def.1 hij
      simp only at this
      omega
    have := j.isLt
    have hq1 : (rectSched (2 * d + 1) d).sZ b k = some q := by
      simpa only [surgSched, hmerged i, true_or, ↓reduceIte] using hq
    have hq2 : rotZ (2 * d + 1) d (coordR b).1 (coordR b).2 k = some q := hq1
    have hrow := rotZ_row hq2
    simp only [cut, mem_filter, mem_univ, true_and] at hb
    rw [hz]
    simp only [Pi.add_apply, zrow]
    rw [ite_eq_right (fun h => by omega), ite_eq_right (fun h => by omega), add_zero]

/-! ### The threshold bound -/

/-- The in-flight readout of `Z ⊗ Z` is deterministic. -/
theorem surg_detCond_obs (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T)
    (A : LinearCode F2 (RQ (2 * d + 1) d)) (hzLA : zZZ d ∈ A.dual) :
    DetCond (S := surgSched d m0 m1 T) A (rMask ⟨m0, by omega⟩ (mergeB d)) := by
  have hz : zU (S := surgSched d m0 m1 T) ⟨m0, by omega⟩ (mergeB d) = zZZ d := by
    rw [zU_merged ⟨le_refl _, h01⟩, mergeB_eq_cut hd, sum_cut _ (by omega), zZZ,
      show 2 * d - (d - 1) = d + 1 by omega]
  refine detCond_rMask A _ _ (by rw [hz]; exact hzLA) fun r a _ => ?_
  rw [hz, zZZ, dotProduct_add, surg_hX_dot_zrow, surg_hX_dot_zrow, add_zero]

/-- **The circuit-level threshold bound for lattice surgery with in-flight readout.** Two
distance-`d` rotated surface-code patches are measured separately before round `m0`, merged
across a seam row in the rounds `m0, …, m1`, split again up to round `T`, and read out
transversally. The observable is the parity of the seam checks in the first merged round: the
lattice-surgery measurement of `Z ⊗ Z`. From every input state on which the patch checks and
`Z ⊗ Z` are deterministic (and the seam on which they act trivially), under local stochastic
circuit noise of strength `p < (2 e Δ)⁻²`, `Δ = memDelta 4 4 4`, every cluster-halving decoder
outputs the ideal outcome up to total-variation error
`|Mech| / (e Δ) · (2 e Δ √p)^min(d, m1 - m0 + 1) / (1 - 2 e Δ √p)`. -/
theorem surgeryTV_decoded_tv_le (d m0 m1 T : ℕ) (hd : 1 ≤ d) (h01 : m0 ≤ m1) (h1T : m1 ≤ T)
    (A : LinearCode F2 (RQ (2 * d + 1) d))
    (hZA : ∀ b ∉ mergeB d, (rectSched (2 * d + 1) d).hZ b ∈ A.dual) (hzLA : zZZ d ∈ A.dual)
    {dec : Decoder (memDemT (surgSched d m0 m1 T) (surgE d m0 m1 T)
      (rMask ⟨m0, by omega⟩ (mergeB d)))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
      ∀ {ψ : (Qb (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d) T → F2) → ℂ},
        ψ ∈ (stateCode (S := rectSched (2 * d + 1) d) (T := T) A).codeSpace →
        star ψ ⬝ᵥ ψ = 1 →
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
          IsLocalStochastic w (fun _ => p) →
          0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
          statDist (mixedDecodedOutLaw (circT (surgSched d m0 m1 T))
              (detectorsT (surgSched d m0 m1 T) (surgE d m0 m1 T)
                (rMask ⟨m0, by omega⟩ (mergeB d)))
              (faultModelT (surgSched d m0 m1 T)) dec d₀
              (Matrix.vecMulVec ψ (star ψ)) w) (liftIdeal (PostSelect.dirac o₀)) ≤
            (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
                (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
                (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
              (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d (m1 - m0 + 1) /
              (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  tv_decoded_tv_le A surg_isSub (surgE d m0 m1 T) surg_constAt (surg_detCond A hZA) _
    (surg_detCond_obs hd h01 h1T A hzLA) card_sX_le card_sZ_le (by omega)
    (distGE_surg hd h01 h1T) hdec

/-- **Lattice surgery with in-flight readout from the seam input, decoded by minimum weight**:
the two patches start in `|0…0⟩`, the seam in `|+⟩`. -/
theorem surgeryTV_seam_minWeight_tv_le (d m0 m1 T : ℕ) (hd : 1 ≤ d) (h01 : m0 ≤ m1)
    (h1T : m1 ≤ T) :
    ∃ (d₀ : Fin (T + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
          (rectSched (2 * d + 1) d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circT (surgSched d m0 m1 T))
            (detectorsT (surgSched d m0 m1 T) (surgE d m0 m1 T)
              (rMask ⟨m0, by omega⟩ (mergeB d)))
            (faultModelT (surgSched d m0 m1 T))
            (memDemT (surgSched d m0 m1 T) (surgE d m0 m1 T)
              (rMask ⟨m0, by omega⟩ (mergeB d))).minWeightDecoder d₀
            (Matrix.vecMulVec (seamState d T) (star (seamState d T))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
              (rectSched (2 * d + 1) d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ min d (m1 - m0 + 1) /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) := by
  obtain ⟨d₀, o₀, h⟩ := surgeryTV_decoded_tv_le d m0 m1 T hd h01 h1T (seamCode d)
    (fun b hb => mem_dual_seamCode (hZ_seam hb)) (mem_dual_seamCode (zZZ_seam hd))
    (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving
  exact ⟨d₀, o₀, fun hw hp hpt =>
    h (cssZeroState_mem_zeroCodeSpace _) (cssZeroState_norm _) hw hp hpt⟩

/-- The number of fault mechanisms of `3d + 1` rounds on the `(2d + 1) × d` grid is cubic in
`d`. -/
theorem card_mech_surgTV_le (d : ℕ) :
    (Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 (3 * d)) : ℝ) ≤ 840 * ((d : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 (3 * d)) =
      (3 * d + 1) * (3 * ((2 * d + 1) * d) + 16 * 4 * ((2 * d + 1 + 1) * (d + 1)) +
        16 * 4 * ((2 * d + 1 + 1) * (d + 1)) + 3 * ((2 * d + 1 + 1) * (d + 1)) +
        4 * ((2 * d + 1 + 1) * (d + 1))) + (2 * d + 1) * d := by
    refine (card_mech (S := rectSched (2 * d + 1) d) (T := 3 * d)).trans ?_
    simp only [rectSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
      (rectSched (2 * d + 1) d).nZ 4 (3 * d)) ≤ 840 * (d + 1) ^ 3 := by
    rw [h]
    have e : (2 * d + 1 + 1) * (d + 1) = 2 * ((d + 1) * (d + 1)) := by ring
    have h1 : (2 * d + 1) * d ≤ 2 * ((d + 1) * (d + 1)) := by nlinarith
    have h2 : 3 * ((2 * d + 1) * d) + 16 * 4 * ((2 * d + 1 + 1) * (d + 1)) +
        16 * 4 * ((2 * d + 1 + 1) * (d + 1)) + 3 * ((2 * d + 1 + 1) * (d + 1)) +
        4 * ((2 * d + 1 + 1) * (d + 1)) ≤ 276 * ((d + 1) * (d + 1)) := by
      rw [e]; nlinarith
    have h3 : (3 * d + 1) * (276 * ((d + 1) * (d + 1))) ≤ 828 * (d + 1) ^ 3 := by
      have : 3 * d + 1 ≤ 3 * (d + 1) := by omega
      calc (3 * d + 1) * (276 * ((d + 1) * (d + 1)))
          ≤ (3 * (d + 1)) * (276 * ((d + 1) * (d + 1))) := Nat.mul_le_mul_right _ this
        _ = 828 * (d + 1) ^ 3 := by ring
    have h4 : (2 * d + 1) * d ≤ 12 * (d + 1) ^ 3 := by nlinarith
    calc _ ≤ (3 * d + 1) * (276 * ((d + 1) * (d + 1))) + (2 * d + 1) * d :=
          Nat.add_le_add_right (Nat.mul_le_mul_left _ h2) _
      _ ≤ 828 * (d + 1) ^ 3 + 12 * (d + 1) ^ 3 := Nat.add_le_add h3 h4
      _ = 840 * (d + 1) ^ 3 := by ring
  exact_mod_cast hn

/-- **The threshold theorem for lattice surgery with in-flight readout.** For every physical
error rate `p` below the threshold `(2 e Δ)⁻²` and every `ε > 0`, there is a distance beyond
which the lattice-surgery `Z ⊗ Z` measurement of two distance-`d` rotated surface-code patches
(from the seam input) — `d` rounds on the separate patches, `d + 1` merged rounds, `d` rounds
after the split, the `Z ⊗ Z` outcome read from the seam checks of the first merged round,
decoded by minimum weight — outputs the ideal outcome up to total-variation error `ε` under every
local stochastic circuit noise of strength `p`. -/
theorem surgeryTV_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D,
      ∃ (d₀ : Fin (3 * d + 2) × Fin (rectSched (2 * d + 1) d).nZ → F2) (o₀ : Unit → F2),
        ∀ {w : Finset (Mech (RQ (2 * d + 1) d) (rectSched (2 * d + 1) d).nX
            (rectSched (2 * d + 1) d).nZ 4 (3 * d)) → ℝ},
          IsLocalStochastic w (fun _ => p) →
          statDist (mixedDecodedOutLaw (circT (surgSched d d (2 * d) (3 * d)))
              (detectorsT (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (rMask ⟨d, by omega⟩ (mergeB d)))
              (faultModelT (surgSched d d (2 * d) (3 * d)))
              (memDemT (surgSched d d (2 * d) (3 * d)) (surgE d d (2 * d) (3 * d))
                (rMask ⟨d, by omega⟩ (mergeB d))).minWeightDecoder d₀
              (Matrix.vecMulVec (seamState d (3 * d)) (star (seamState d (3 * d)))) w)
              (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := RotatedMemory.eventually_cubic_bound_le' (K := 840) (by norm_num) hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := surgeryTV_seam_minWeight_tv_le d d (2 * d) (3 * d) hd1 (by omega)
    (by omega)
  refine ⟨d₀, o₀, fun hw => ?_⟩
  have h' := h hw hp0 hp
  rw [show min d (2 * d - d + 1) = d by omega] at h'
  exact h'.trans (hN _ (card_mech_surgTV_le d))

end TVSurgery
