/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Surface

/-!
# The circuit-level threshold for the rotated surface code

The rotated surface code of distance `d` has `d × d` data qubits `(x, y)`. Its checks sit on the
plaquettes `(r, c)` (`r, c ≤ d`) of the dual lattice: plaquette `(r, c)` acts on the data qubits
`(r - 1, c - 1)`, `(r - 1, c)`, `(r, c - 1)`, `(r, c)` that exist. Plaquettes with `r + c` even
are `X`-checks, kept when `0 < c < d` (weight-two `X`-checks on the top and bottom boundaries);
plaquettes with `r + c` odd are `Z`-checks, kept when `0 < r < d` (weight-two `Z`-checks on the
left and right boundaries). The plaquettes not kept are scheduled with empty slots.

The logical `Z` is a row `zrow i` of data qubits, and the `d` rows are disjoint representatives.
Unlike in the unrotated code, an `X`-check meets *two* rows, so a hook error could flip two cuts:
the `CNOT`s of every `X`-check are ordered row by row (`(r - 1, c - 1)`, `(r - 1, c)`, `(r, c - 1)`,
`(r, c)`), so that every hook meets one row an even number of times
(`zrow_hook`, the ordered hook condition `hookFlip` of `FT/CircuitMemory/Distance.lean`), and the
circuit-level distance is the full `d` (Tomita–Svore `1404.3747`). The `CNOT`s of every `Z`-check
are ordered column by column (`(r - 1, c - 1)`, `(r, c - 1)`, `(r - 1, c)`, `(r, c)`), which is the
hook-safe order for the `X`-memory (`FT/CircuitMemory/RotatedX.lean`).

## Main results

* `RotatedMemory.rotSched`: the schedule.
* `RotatedMemory.horth`, `RotatedMemory.zrow_eq`, `RotatedMemory.zrow_hook`: the code algebra and
  the hook safety of the row-by-row order.
* `RotatedMemory.rotated_memory_decoded_tv_le`: **the circuit-level threshold theorem for the
  rotated surface-code memory**; `RotatedMemory.rotated_memory_minWeight_tv_le` for minimum-weight
  decoding.
* `RotatedMemory.rotated_memory_threshold`: **the threshold theorem**: below threshold, the
  logical failure of the `d`-round memory vanishes as `d → ∞`.
-/

open Matrix FlatCircuit ComposableFT CSSExtraction SurfaceMemory

namespace RotatedMemory

/-- The data qubits of the rotated surface code of distance `d`. -/
abbrev RQ (d : ℕ) : Type := Fin d × Fin d

/-- The data qubit `(x, y)`, if it exists. -/
def qAt (d x y : ℕ) : Option (RQ d) :=
  if h : x < d ∧ y < d then some (⟨x, h.1⟩, ⟨y, h.2⟩) else none

variable {d : ℕ}

theorem qAt_eq_some {x y : ℕ} {q : RQ d} : qAt d x y = some q ↔ x = q.1.val ∧ y = q.2.val := by
  unfold qAt
  split_ifs with h
  · simp [Prod.ext_iff, Fin.ext_iff]
  · simp only [false_iff]
    rintro ⟨h1, h2⟩
    exact h ⟨h1 ▸ q.1.isLt, h2 ▸ q.2.isLt⟩

/-- The four slots of the `X`-check on plaquette `(r, c)`, row by row. -/
def rotX (d : ℕ) (r c : Fin (d + 1)) (k : Fin 4) : Option (RQ d) :=
  if (r.val + c.val) % 2 = 0 ∧ 0 < c.val ∧ c.val < d ∧
      (if k.val < 2 then 0 < r.val else r.val < d) then
    qAt d (if k.val < 2 then r.val - 1 else r.val) (if k.val % 2 = 0 then c.val - 1 else c.val)
  else none

/-- The four slots of the `Z`-check on plaquette `(r, c)`, column by column. -/
def rotZ (d : ℕ) (r c : Fin (d + 1)) (k : Fin 4) : Option (RQ d) :=
  if (r.val + c.val) % 2 = 1 ∧ 0 < r.val ∧ r.val < d ∧
      (if k.val < 2 then 0 < c.val else c.val < d) then
    qAt d (if k.val % 2 = 0 then r.val - 1 else r.val) (if k.val < 2 then c.val - 1 else c.val)
  else none

/-- **The rotated surface-code schedule** on the `(d + 1)^2` plaquettes. -/
def rotSched (d : ℕ) : Sched (RQ d) where
  nX := (d + 1) * (d + 1)
  nZ := (d + 1) * (d + 1)
  W := 4
  sX a := rotX d (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  sZ b := rotZ d (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2

theorem rotSched_sX (r c : Fin (d + 1)) :
    (rotSched d).sX (finProdFinEquiv (r, c)) = rotX d r c := by
  simp [rotSched]

theorem rotSched_sZ (r c : Fin (d + 1)) :
    (rotSched d).sZ (finProdFinEquiv (r, c)) = rotZ d r c := by
  simp [rotSched]

theorem hX_eq (r c : Fin (d + 1)) (q : RQ d) :
    (rotSched d).hX (finProdFinEquiv (r, c)) q =
      ∑ k : Fin 4, if rotX d r c k = some q then 1 else 0 := by
  simp only [Sched.hX, rotSched_sX]
  rfl

theorem hZ_eq (r c : Fin (d + 1)) (q : RQ d) :
    (rotSched d).hZ (finProdFinEquiv (r, c)) q =
      ∑ k : Fin 4, if rotZ d r c k = some q then 1 else 0 := by
  simp only [Sched.hZ, rotSched_sZ]
  rfl

/-- The `X`-check on plaquette `(r, c)`. -/
theorem hX_apply (r c : Fin (d + 1)) (x y : Fin d) :
    (rotSched d).hX (finProdFinEquiv (r, c)) (x, y) =
      if (r.val + c.val) % 2 = 0 ∧ 0 < c.val ∧ c.val < d ∧
        (x.val + 1 = r.val ∨ x.val = r.val) ∧ (y.val + 1 = c.val ∨ y.val = c.val) then 1
      else 0 := by
  have := x.isLt
  have := y.isLt
  rw [hX_eq, Fin.sum_univ_four]
  simp only [rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Option.ite_none_right_eq_some, qAt_eq_some, Nat.one_mod, Std.le_refl, Nat.mod_succ,
    one_ne_zero, Nat.reduceMod, lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one]
  split_ifs <;> first | rfl | omega

/-- The `Z`-check on plaquette `(r, c)`. -/
theorem hZ_apply (r c : Fin (d + 1)) (x y : Fin d) :
    (rotSched d).hZ (finProdFinEquiv (r, c)) (x, y) =
      if (r.val + c.val) % 2 = 1 ∧ 0 < r.val ∧ r.val < d ∧
        (x.val + 1 = r.val ∨ x.val = r.val) ∧ (y.val + 1 = c.val ∨ y.val = c.val) then 1
      else 0 := by
  have := x.isLt
  have := y.isLt
  rw [hZ_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, Order.lt_two_iff,
    zero_le, Option.ite_none_right_eq_some, qAt_eq_some, Nat.one_mod, Nat.mod_succ, one_ne_zero,
    Std.le_refl, Nat.reduceMod, Nat.mod_self, lt_self_iff_false, Nat.not_ofNat_le_one]
  split_ifs <;> first | rfl | omega

theorem zAt_ite_none {W : Type} {M : Type*} [Zero M] (v : W → M) (p : Prop) [Decidable p]
    (o : Option W) :
    zAt v (if p then o else none) = if p then zAt v o else 0 := by
  split_ifs <;> rfl

theorem zAt_qAt {M : Type*} [Zero M] (v : RQ d → M) (x y : ℕ) :
    zAt v (qAt d x y) = if h : x < d ∧ y < d then v (⟨x, h.1⟩, ⟨y, h.2⟩) else 0 := by
  unfold qAt
  split_ifs <;> rfl

theorem hX_dot_eq (r c : Fin (d + 1)) (v : RQ d → F2) :
    (rotSched d).hX (finProdFinEquiv (r, c)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (rotX d r c k) := by
  refine (Sched.hX_dotProduct (rotSched d) (finProdFinEquiv (r, c)) v).trans ?_
  simp only [rotSched_sX]
  rfl

/-- **Orthogonality of the rotated surface-code checks.** -/
theorem horth (a : Fin (rotSched d).nX) (b : Fin (rotSched d).nZ) :
    (rotSched d).hX a ⬝ᵥ (rotSched d).hZ b = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hX_dot_eq, Fin.sum_univ_four]
  simp only [rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, hZ_apply]
  split_ifs <;> first | rfl | omega

/-- The row `i` of data qubits, a logical `Z` of the rotated surface code. -/
def zrow (d i : ℕ) : RQ d → F2 := fun q => if q.1.val = i then 1 else 0

/-- Every `X`-check meets every row evenly. -/
theorem hX_dotProduct_zrow (a : Fin (rotSched d).nX) (i : ℕ) :
    (rotSched d).hX a ⬝ᵥ zrow d i = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [hX_dot_eq, Fin.sum_univ_four]
  simp only [rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, zrow]
  split_ifs <;> first | rfl | omega

/-- The coordinates `(r, c)` of a `Z`-plaquette. -/
def coordR (b : Fin (rotSched d).nZ) : Fin (d + 1) × Fin (d + 1) := finProdFinEquiv.symm b

@[simp] theorem coordR_apply (r c : Fin (d + 1)) :
    coordR (finProdFinEquiv (r, c) : Fin (rotSched d).nZ) = (r, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `Z`-plaquettes as double sums over their coordinates. -/
theorem rsum_nZ {M : Type*} [AddCommMonoid M] (f : Fin (rotSched d).nZ → M) :
    ∑ b, f b = ∑ r : Fin (d + 1), ∑ c : Fin (d + 1), f (finProdFinEquiv (r, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `Z`-plaquettes of row `i + 1` add up to the data rows `i` and `i + 1`. -/
theorem sum_row_hZ (i : ℕ) (hi : i + 1 < d) :
    ∑ b : Fin (rotSched d).nZ, (if (coordR b).1.val = i + 1 then (1 : F2) else 0) •
      (rotSched d).hZ b = zrow d i + zrow d (i + 1) := by
  funext q
  rw [Finset.sum_apply, rsum_nZ]
  simp only [coordR_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (d + 1))
    (fun r _ hr => Finset.sum_eq_zero fun c _ => by
      rw [ite_eq_right fun h => hr (Fin.ext h), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  obtain ⟨x, y⟩ := q
  simp only [ite_true, one_mul, hZ_apply, zrow, Pi.add_apply]
  rw [Finset.sum_congr rfl fun c _ =>
    ((f2_ite_add (P := (i + 1 + c.val) % 2 = 1 ∧ (x.val = i ∨ x.val = i + 1) ∧ c.val = y.val + 1)
      (Q := (i + 1 + c.val) % 2 = 1 ∧ (x.val = i ∨ x.val = i + 1) ∧ c.val = y.val)
      (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
    Finset.sum_eq_single (⟨y.val + 1, by omega⟩ : Fin (d + 1))
      (fun c _ hc => ite_eq_right fun h => hc (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (⟨y.val, by omega⟩ : Fin (d + 1))
      (fun c _ hc => ite_eq_right fun h => hc (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h)]
  have e1 : ((⟨y.val + 1, by omega⟩ : Fin (d + 1)) : ℕ) = y.val + 1 := rfl
  have e2 : ((⟨y.val, by omega⟩ : Fin (d + 1)) : ℕ) = y.val := rfl
  split_ifs <;> first | rfl | omega

/-- The coefficients of the row `i` in terms of row `0` and the `Z`-plaquettes: the plaquette
rows `1, …, i`. -/
def lamR (d i : ℕ) (b : Fin (rotSched d).nZ) : F2 :=
  if 0 < (coordR b).1.val ∧ (coordR b).1.val ≤ i then 1 else 0

/-- **Every row is a representative of the logical `Z`.** -/
theorem zrow_eq (i : ℕ) (hi : i < d) :
    zrow d i = zrow d 0 + ∑ b, lamR d i b • (rotSched d).hZ b := by
  induction i with
  | zero =>
    have h0 : ∀ b, lamR d 0 b = 0 := fun b => ite_eq_right (by omega)
    simp [h0]
  | succ i ih =>
    have hlam : ∀ b, lamR d (i + 1) b =
        lamR d i b + if (coordR b).1.val = i + 1 then 1 else 0 := fun b => by
      simp only [lamR]
      rw [f2_ite_add (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_row_hZ i hi, ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self, zero_add]

/-- The rows are pairwise disjoint. -/
theorem zrow_disj (q : RQ d) (i j : Fin d) (hi : zrow d i.val q ≠ 0)
    (hj : zrow d j.val q ≠ 0) : i = j := by
  have key : ∀ n : ℕ, zrow d n q ≠ 0 → q.1.val = n := fun n h => by
    by_contra hne
    exact h (ite_eq_right hne)
  exact Fin.ext ((key _ hi).symm.trans (key _ hj))

theorem hookFlip_eq (r c : Fin (d + 1)) (k : Fin 4) (z : RQ d → F2) (u v : F2) :
    hookFlip (rotSched d) z (finProdFinEquiv (r, c)) k u v =
      u * (∑ k' : Fin 4, if k < k' then zAt z (rotX d r c k') else 0) +
        v * zAt z (rotX d r c k) := by
  simp only [hookFlip, rotSched_sX]
  rfl

/-- **The hook of the row-by-row order flips only one row**: a fault on the `CNOT` in slot `k` of
an `X`-check flips the parity of row `i` only if `i` is the row of slot `k`. -/
theorem hook_row (r c : Fin (d + 1)) (k : Fin 4) (u v : F2) (i : ℕ)
    (h : hookFlip (rotSched d) (zrow d i) (finProdFinEquiv (r, c)) k u v ≠ 0) :
    i = if k.val < 2 then r.val - 1 else r.val := by
  rw [hookFlip_eq] at h
  by_contra hne
  apply h
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, rotX, zAt_ite_none,
      zAt_qAt, zrow, Fin.sum_univ_four, lt_self_iff_false, zero_lt_one, Fin.coe_ofNat_eq_mod,
      Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, dite_eq_ite, zero_add, Fin.reduceLT,
      Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self, Nat.zero_mod, mul_ite, mul_dite, mul_one,
      mul_zero, Fin.mk_one, not_lt_zero, add_zero, Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd,
      Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

/-- **Hook safety of the row-by-row order**: every hook of an `X`-check meets at most one row
oddly. -/
theorem zrow_hook (a : Fin (rotSched d).nX) (k : Fin (rotSched d).W) (u v : F2) (i j : Fin d)
    (hi : hookFlip (rotSched d) (zrow d i.val) a k u v ≠ 0)
    (hj : hookFlip (rotSched d) (zrow d j.val) a k u v ≠ 0) : i = j := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  exact Fin.ext ((hook_row r c k u v _ hi).trans (hook_row r c k u v _ hj).symm)

theorem rotX_inj {r r' c c' : Fin (d + 1)} {k : Fin 4} {q : RQ d}
    (h : rotX d r c k = some q) (h' : rotX d r' c' k = some q) : r = r' ∧ c = c' := by
  suffices r.val = r'.val ∧ c.val = c'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  simp only [rotX, Option.ite_none_right_eq_some, qAt_eq_some] at h h'
  split_ifs at h h' <;> omega

theorem rotZ_inj {r r' c c' : Fin (d + 1)} {k : Fin 4} {q : RQ d}
    (h : rotZ d r c k = some q) (h' : rotZ d r' c' k = some q) : r = r' ∧ c = c' := by
  suffices r.val = r'.val ∧ c.val = c'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  simp only [rotZ, Option.ite_none_right_eq_some, qAt_eq_some] at h h'
  split_ifs at h h' <;> omega

/-- Every data qubit lies in at most `4` `X`-check slots. -/
theorem card_sX_le (q : RQ d) :
    (Finset.univ.filter fun p : Fin (rotSched d).nX × Fin (rotSched d).W =>
      (rotSched d).sX p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sX_le _ (fun k a a' q h h' => ?_) q
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective a'
  rw [rotSched_sX] at h h'
  obtain ⟨rfl, rfl⟩ := rotX_inj h h'
  rfl

/-- Every data qubit lies in at most `4` `Z`-check slots. -/
theorem card_sZ_le (q : RQ d) :
    (Finset.univ.filter fun p : Fin (rotSched d).nZ × Fin (rotSched d).W =>
      (rotSched d).sZ p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sZ_le _ (fun k b b' q h h' => ?_) q
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective b'
  rw [rotSched_sZ] at h h'
  obtain ⟨rfl, rfl⟩ := rotZ_inj h h'
  rfl

/-- **The circuit-level threshold theorem for the rotated surface-code memory.** For every
distance `d ≥ 1` and every number `T + 1` of rounds, the standard `Z`-memory experiment on the
rotated surface code (data in `|0⟩`, `T + 1` rounds of ancilla-based syndrome extraction with the
`CNOT`s of every `X`-check ordered row by row, transversal readout) under local stochastic circuit
noise of strength `p < (2 e Δ)⁻²`, `Δ = memDelta 4 4 4`, decoded by any cluster-halving decoder of
its circuit-level detector error model, outputs the ideal logical outcome up to total-variation
error `|Mech| / (e Δ) · (2 e Δ √p)^d / (1 - 2 e Δ √p)`: the hook errors of the weight-four checks
do not reduce the exponent below the full distance `d`. -/
theorem rotated_memory_decoded_tv_le (d T : ℕ) (hd : 1 ≤ d)
    {dec : Decoder (memDem (rotSched d) T (zrow d 0))} (hdec : dec.IsClusterHalving) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circ (rotSched d) T) (detectors (rotSched d) T (zrow d 0))
            (faultModel (rotSched d) T) dec d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥))
              (star (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  memory_zero_decoded_tv_le_hook (zrow d 0) horth (fun a => hX_dotProduct_zrow a 0) card_sX_le
    card_sZ_le hd (fun i => zrow d i.val) (fun i => lamR d i.val) (fun i => zrow_eq i.val i.isLt)
    zrow_disj zrow_hook hdec

/-- **The rotated surface-code memory threshold with minimum-weight decoding** of the
circuit-level detector error model. -/
theorem rotated_memory_minWeight_tv_le (d T : ℕ) (hd : 1 ≤ d) :
    ∃ (d₀ : Fin (T + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) → ℝ} {p : ℝ},
        IsLocalStochastic w (fun _ => p) →
        0 ≤ p → p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹ →
        statDist (mixedDecodedOutLaw (circ (rotSched d) T) (detectors (rotSched d) T (zrow d 0))
            (faultModel (rotSched d) T) (memDem (rotSched d) T (zrow d 0)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥))
              (star (cssZeroState (inputCSS (S := rotSched d) (T := T) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤
          (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 T) : ℝ) /
              (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
            (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
            (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) :=
  rotated_memory_decoded_tv_le d T hd (DistProblem.isMinWeight_minWeightDecoder _).isClusterHalving

/-- The number of fault mechanisms of the `d`-round rotated memory circuit is cubic in `d`. -/
theorem card_mech_rot_le (d : ℕ) :
    (Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) : ℝ) ≤
      140 * ((d : ℝ) + 1) ^ 3 := by
  have h : Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) =
      (d + 1) * (3 * (d * d) + 16 * 4 * ((d + 1) * (d + 1)) + 16 * 4 * ((d + 1) * (d + 1)) +
        3 * ((d + 1) * (d + 1)) + 4 * ((d + 1) * (d + 1))) + d * d := by
    refine (card_mech (S := rotSched d) (T := d)).trans ?_
    simp only [rotSched, Fintype.card_prod, Fintype.card_fin]
  have hn : Fintype.card (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) ≤
      140 * (d + 1) ^ 3 := by
    rw [h]
    have : d * d ≤ (d + 1) * (d + 1) := Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  exact_mod_cast hn

/-- **The asymptotic tail bound**: below threshold, the cluster bound with at most `K (d + 1)^3`
fault mechanisms tends to zero with the distance. -/
theorem eventually_cubic_bound_le' {K : ℝ} (hK : 0 ≤ K) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ d ∧ ∀ N : ℝ, N ≤ K * ((d : ℝ) + 1) ^ 3 →
      N / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ≤ ε := by
  have hΔ : (0 : ℝ) < memDelta 4 4 4 := by rw [memDelta_four]; norm_num
  have hA : 0 < 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) := by positivity
  have hE : 0 < Real.exp 1 * (memDelta 4 4 4 : ℝ) := by positivity
  set r := 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p with hr
  have hr0 : 0 ≤ r := by positivity
  have hs : Real.sqrt p < (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ))⁻¹ := by
    have := Real.sqrt_lt_sqrt hp0 hp
    rwa [Real.sqrt_inv, Real.sqrt_sq hA.le] at this
  have hr1 : r < 1 := by
    calc r < 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ))⁻¹ :=
          mul_lt_mul_of_pos_left hs hA
      _ = 1 := mul_inv_cancel₀ hA.ne'
  have h1r : 0 < 1 - r := by linarith
  have hlim := tendsto_pow_const_mul_const_pow_of_abs_lt_one 3
    (by rw [abs_of_nonneg hr0]; exact hr1)
  set δ := ε * (1 - r) * (Real.exp 1 * (memDelta 4 4 4 : ℝ)) / (8 * K + 1) with hδdef
  have hδ : 0 < δ := by positivity
  obtain ⟨D, hD⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 hlim).2 δ hδ)
  refine ⟨max D 1, fun d hd => ⟨by omega, fun N hc => ?_⟩⟩
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hd3 : ((d : ℝ) + 1) ^ 3 ≤ 8 * (d : ℝ) ^ 3 :=
    calc ((d : ℝ) + 1) ^ 3 ≤ (2 * (d : ℝ)) ^ 3 := pow_le_pow_left₀ (by positivity) (by linarith) 3
      _ = 8 * (d : ℝ) ^ 3 := by ring
  have hf : (d : ℝ) ^ 3 * r ^ d < δ := hD d (le_of_max_le_left hd)
  rw [div_le_iff₀ h1r, div_mul_eq_mul_div, div_le_iff₀ hE]
  have hd0 : 0 ≤ (d : ℝ) ^ 3 * r ^ d := by positivity
  calc N * r ^ d
      ≤ (8 * K + 1) * (d : ℝ) ^ 3 * r ^ d :=
        mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hr0 d)
    _ = (8 * K + 1) * ((d : ℝ) ^ 3 * r ^ d) := by ring
    _ ≤ (8 * K + 1) * δ := mul_le_mul_of_nonneg_left hf.le (by positivity)
    _ = ε * (1 - r) * (Real.exp 1 * (memDelta 4 4 4 : ℝ)) := by
        rw [hδdef]; field_simp

/-- **The asymptotic tail bound** with `140` mechanisms per cubic unit. -/
theorem eventually_cubic_bound_le {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, 1 ≤ d ∧ ∀ N : ℝ, N ≤ 140 * ((d : ℝ) + 1) ^ 3 →
      N / (Real.exp 1 * (memDelta 4 4 4 : ℝ)) *
          (2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ^ d /
          (1 - 2 * Real.exp 1 * (memDelta 4 4 4 : ℝ) * Real.sqrt p) ≤ ε :=
  eventually_cubic_bound_le' (by norm_num) hp0 hp hε

/-- **The threshold theorem for the rotated surface-code memory.** For every physical error rate
`p` below the threshold `(2 e Δ)⁻²` (`Δ = memDelta 4 4 4`) and every `ε > 0`, there is a distance
beyond which the `d`-round circuit-level memory experiment on the rotated surface code of distance
`d`, decoded by minimum-weight decoding, outputs the ideal logical outcome up to total-variation
error `ε`, under every local stochastic circuit noise of strength `p`. -/
theorem rotated_memory_threshold {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p < ((2 * Real.exp 1 * (memDelta 4 4 4 : ℝ)) ^ 2)⁻¹) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, ∀ d ≥ D, ∃ (d₀ : Fin (d + 2) × Fin (rotSched d).nZ → F2) (o₀ : Unit → F2),
      ∀ {w : Finset (Mech (RQ d) (rotSched d).nX (rotSched d).nZ 4 d) → ℝ},
        IsLocalStochastic w (fun _ => p) →
        statDist (mixedDecodedOutLaw (circ (rotSched d) d) (detectors (rotSched d) d (zrow d 0))
            (faultModel (rotSched d) d) (memDem (rotSched d) d (zrow d 0)).minWeightDecoder d₀
            (Matrix.vecMulVec (cssZeroState (inputCSS (S := rotSched d) (T := d) ⊥))
              (star (cssZeroState (inputCSS (S := rotSched d) (T := d) ⊥)))) w)
            (liftIdeal (PostSelect.dirac o₀)) ≤ ε := by
  obtain ⟨D, hD⟩ := eventually_cubic_bound_le hp0 hp hε
  refine ⟨D, fun d hd => ?_⟩
  obtain ⟨hd1, hN⟩ := hD d hd
  obtain ⟨d₀, o₀, h⟩ := rotated_memory_minWeight_tv_le d d hd1
  exact ⟨d₀, o₀, fun hw => (h hw hp0 hp).trans (hN _ (card_mech_rot_le d))⟩

end RotatedMemory
