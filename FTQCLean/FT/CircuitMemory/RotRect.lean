/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Distance

/-!
# The rotated surface code on a rectangle

The rotated surface code on an `R × C` grid of data qubits `(x, y)` (`x < R`, `y < C`)
(Tomita–Svore `1404.3747`). The checks sit on the plaquettes `(r, c)` (`r ≤ R`, `c ≤ C`) of the dual
lattice; plaquette `(r, c)` acts on the data qubits `(r - 1, c - 1)`, `(r - 1, c)`, `(r, c - 1)`,
`(r, c)` that exist. The `X`-checks are the plaquettes with `r + c` even and `0 < c < C`, the
`Z`-checks those with `r + c` odd and `0 < r < R`; the other plaquettes are empty checks. The rows
are logical `Z`s and the columns logical `X`s.

The order of the `CNOT`s matters: the `X`-checks are measured row by row and the `Z`-checks column
by column, so that a hook of an `X`-check flips the parity of only one row and a hook of a `Z`-check
that of only one column. In the other order a hook lies along a logical operator
(`FT/CircuitMemory/TimeVarying/RotatedBadOrder.lean`).

## Main results

* `RotRect.rectSched`: the schedule.
* `RotRect.horth`: orthogonality of the checks.
* `RotRect.hX_dotProduct_zrow`, `RotRect.zrow_eq`: the rows represent the logical `Z`.
* `RotRect.hZ_dotProduct_xcol`, `RotRect.xcol_eq`: the columns represent the logical `X`.
* `RotRect.exists_hook_row`, `RotRect.exists_hook_col`: every hook meets one row, respectively one
  column, oddly.
* `RotRect.card_sX_le`, `RotRect.card_sZ_le`: the slot degrees are at most `4`.
-/

open Matrix CSSExtraction

namespace RotRect

/-- The data qubits of the `R × C` rotated surface code. -/
abbrev RQ (R C : ℕ) : Type := Fin R × Fin C

/-- The data qubit `(x, y)`, if it exists. -/
def qAt (R C x y : ℕ) : Option (RQ R C) :=
  if h : x < R ∧ y < C then some (⟨x, h.1⟩, ⟨y, h.2⟩) else none

variable {R C : ℕ}

theorem qAt_eq_some {x y : ℕ} {q : RQ R C} :
    qAt R C x y = some q ↔ x = q.1.val ∧ y = q.2.val := by
  unfold qAt
  split_ifs with h
  · simp [Prod.ext_iff, Fin.ext_iff]
  · simp only [false_iff]
    rintro ⟨h1, h2⟩
    exact h ⟨h1 ▸ q.1.isLt, h2 ▸ q.2.isLt⟩

theorem zAt_qAt {M : Type*} [Zero M] (v : RQ R C → M) (x y : ℕ) :
    zAt v (qAt R C x y) = if h : x < R ∧ y < C then v (⟨x, h.1⟩, ⟨y, h.2⟩) else 0 := by
  unfold qAt
  split_ifs <;> rfl

/-- The four slots of the `X`-check on plaquette `(r, c)`, row by row. -/
def rotX (R C : ℕ) (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) : Option (RQ R C) :=
  if (r.val + c.val) % 2 = 0 ∧ 0 < c.val ∧ c.val < C ∧
      (if k.val < 2 then 0 < r.val else r.val < R) then
    qAt R C (if k.val < 2 then r.val - 1 else r.val) (if k.val % 2 = 0 then c.val - 1 else c.val)
  else none

/-- The four slots of the `Z`-check on plaquette `(r, c)`, column by column. -/
def rotZ (R C : ℕ) (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) : Option (RQ R C) :=
  if (r.val + c.val) % 2 = 1 ∧ 0 < r.val ∧ r.val < R ∧
      (if k.val < 2 then 0 < c.val else c.val < C) then
    qAt R C (if k.val % 2 = 0 then r.val - 1 else r.val) (if k.val < 2 then c.val - 1 else c.val)
  else none

/-- **The rectangular rotated surface-code schedule** on the `(R + 1)(C + 1)` plaquettes. -/
def rectSched (R C : ℕ) : Sched (RQ R C) where
  nX := (R + 1) * (C + 1)
  nZ := (R + 1) * (C + 1)
  W := 4
  sX a := rotX R C (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  sZ b := rotZ R C (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2

theorem rectSched_sX (r : Fin (R + 1)) (c : Fin (C + 1)) :
    (rectSched R C).sX (finProdFinEquiv (r, c)) = rotX R C r c := by
  simp [rectSched]

theorem rectSched_sZ (r : Fin (R + 1)) (c : Fin (C + 1)) :
    (rectSched R C).sZ (finProdFinEquiv (r, c)) = rotZ R C r c := by
  simp [rectSched]

theorem hX_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (q : RQ R C) :
    (rectSched R C).hX (finProdFinEquiv (r, c)) q =
      ∑ k : Fin 4, if rotX R C r c k = some q then 1 else 0 := by
  simp only [Sched.hX, rectSched_sX]
  rfl

theorem hZ_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (q : RQ R C) :
    (rectSched R C).hZ (finProdFinEquiv (r, c)) q =
      ∑ k : Fin 4, if rotZ R C r c k = some q then 1 else 0 := by
  simp only [Sched.hZ, rectSched_sZ]
  rfl

/-- The `X`-check on plaquette `(r, c)`. -/
theorem hX_apply (r : Fin (R + 1)) (c : Fin (C + 1)) (x : Fin R) (y : Fin C) :
    (rectSched R C).hX (finProdFinEquiv (r, c)) (x, y) =
      if (r.val + c.val) % 2 = 0 ∧ 0 < c.val ∧ c.val < C ∧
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
theorem hZ_apply (r : Fin (R + 1)) (c : Fin (C + 1)) (x : Fin R) (y : Fin C) :
    (rectSched R C).hZ (finProdFinEquiv (r, c)) (x, y) =
      if (r.val + c.val) % 2 = 1 ∧ 0 < r.val ∧ r.val < R ∧
        (x.val + 1 = r.val ∨ x.val = r.val) ∧ (y.val + 1 = c.val ∨ y.val = c.val) then 1
      else 0 := by
  have := x.isLt
  have := y.isLt
  rw [hZ_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, ↓reduceIte, Order.lt_two_iff,
    zero_le, Option.ite_none_right_eq_some, qAt_eq_some, Nat.one_mod, Nat.mod_succ, one_ne_zero,
    Std.le_refl, Nat.reduceMod, Nat.mod_self, lt_self_iff_false, Nat.not_ofNat_le_one]
  split_ifs <;> first | rfl | omega

theorem hX_dot_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (v : RQ R C → F2) :
    (rectSched R C).hX (finProdFinEquiv (r, c)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (rotX R C r c k) := by
  refine (Sched.hX_dotProduct (rectSched R C) (finProdFinEquiv (r, c)) v).trans ?_
  simp only [rectSched_sX]
  rfl

/-- **Orthogonality of the rectangular rotated surface-code checks.** -/
theorem horth (a : Fin (rectSched R C).nX) (b : Fin (rectSched R C).nZ) :
    (rectSched R C).hX a ⬝ᵥ (rectSched R C).hZ b = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hX_dot_eq, Fin.sum_univ_four]
  simp only [rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, hZ_apply]
  split_ifs <;> first | rfl | omega

/-- The row `i` of data qubits, a logical `Z`. -/
def zrow (R C i : ℕ) : RQ R C → F2 := fun q => if q.1.val = i then 1 else 0

/-- Every `X`-check meets every row evenly. -/
theorem hX_dotProduct_zrow (a : Fin (rectSched R C).nX) (i : ℕ) :
    (rectSched R C).hX a ⬝ᵥ zrow R C i = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [hX_dot_eq, Fin.sum_univ_four]
  simp only [rotX, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, zrow]
  split_ifs <;> first | rfl | omega

/-- The coordinates `(r, c)` of a `Z`-plaquette. -/
def coordR (b : Fin (rectSched R C).nZ) : Fin (R + 1) × Fin (C + 1) := finProdFinEquiv.symm b

@[simp] theorem coordR_apply (r : Fin (R + 1)) (c : Fin (C + 1)) :
    coordR (finProdFinEquiv (r, c) : Fin (rectSched R C).nZ) = (r, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `Z`-plaquettes as double sums over their coordinates. -/
theorem rsum_nZ {M : Type*} [AddCommMonoid M] (f : Fin (rectSched R C).nZ → M) :
    ∑ b, f b = ∑ r : Fin (R + 1), ∑ c : Fin (C + 1), f (finProdFinEquiv (r, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `Z`-plaquettes of row `i + 1` add up to the data rows `i` and `i + 1`. -/
theorem sum_row_hZ (i : ℕ) (hi : i + 1 < R) :
    ∑ b : Fin (rectSched R C).nZ, (if (coordR b).1.val = i + 1 then (1 : F2) else 0) •
      (rectSched R C).hZ b = zrow R C i + zrow R C (i + 1) := by
  funext q
  rw [Finset.sum_apply, rsum_nZ]
  simp only [coordR_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨i + 1, by omega⟩ : Fin (R + 1))
    (fun r _ hr => Finset.sum_eq_zero fun c _ => by
      rw [ite_eq_right fun h => hr (Fin.ext h), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  obtain ⟨x, y⟩ := q
  simp only [ite_true, one_mul, hZ_apply, zrow, Pi.add_apply]
  rw [Finset.sum_congr rfl fun c _ =>
    ((F2.ite_add_ite_of_not_and (P := (i + 1 + c.val) % 2 = 1 ∧ (x.val = i ∨ x.val =
      i + 1) ∧ c.val = y.val + 1)
      (Q := (i + 1 + c.val) % 2 = 1 ∧ (x.val = i ∨ x.val = i + 1) ∧ c.val = y.val)
      (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
    Finset.sum_eq_single (⟨y.val + 1, by omega⟩ : Fin (C + 1))
      (fun c _ hc => ite_eq_right fun h => hc (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (⟨y.val, by omega⟩ : Fin (C + 1))
      (fun c _ hc => ite_eq_right fun h => hc (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h)]
  have e1 : ((⟨y.val + 1, by omega⟩ : Fin (C + 1)) : ℕ) = y.val + 1 := rfl
  have e2 : ((⟨y.val, by omega⟩ : Fin (C + 1)) : ℕ) = y.val := rfl
  split_ifs <;> first | rfl | omega

/-- The coefficients of the row `i` in terms of row `0` and the `Z`-plaquettes: the plaquette
rows `1, …, i`. -/
def lamR (R C i : ℕ) (b : Fin (rectSched R C).nZ) : F2 :=
  if 0 < (coordR b).1.val ∧ (coordR b).1.val ≤ i then 1 else 0

/-- **Every row is a representative of the logical `Z`.** -/
theorem zrow_eq (i : ℕ) (hi : i < R) :
    zrow R C i = zrow R C 0 + ∑ b, lamR R C i b • (rectSched R C).hZ b := by
  induction i with
  | zero =>
    have h0 : ∀ b, lamR R C 0 b = 0 := fun b => ite_eq_right (by omega)
    simp [h0]
  | succ i ih =>
    have hlam : ∀ b, lamR R C (i + 1) b =
        lamR R C i b + if (coordR b).1.val = i + 1 then 1 else 0 := fun b => by
      simp only [lamR]
      rw [F2.ite_add_ite_of_not_and (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_row_hZ i hi, ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self, zero_add]

theorem hookFlip_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (z : RQ R C → F2)
    (u v : F2) :
    hookFlip (rectSched R C) z (finProdFinEquiv (r, c)) k u v =
      u * (∑ k' : Fin 4, if k < k' then zAt z (rotX R C r c k') else 0) +
        v * zAt z (rotX R C r c k) := by
  simp only [hookFlip, rectSched_sX]
  rfl

/-- **The hook of the row-by-row order flips only one row**: a fault on the `CNOT` in slot `k` of
an `X`-check flips the parity of row `i` only if `i` is the row of slot `k`. -/
theorem hook_row (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (u v : F2) (i : ℕ)
    (h : hookFlip (rectSched R C) (zrow R C i) (finProdFinEquiv (r, c)) k u v ≠ 0) :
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

/-- The row of the hook of slot `k` of an `X`-check. -/
theorem exists_hook_row (a : Fin (rectSched R C).nX) (k : Fin (rectSched R C).W) :
    ∃ ρ : ℕ, ∀ u v i, hookFlip (rectSched R C) (zrow R C i) a k u v ≠ 0 → i = ρ := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  exact ⟨_, fun u v i h => hook_row r c k u v i h⟩

theorem rotX_inj {r r' : Fin (R + 1)} {c c' : Fin (C + 1)} {k : Fin 4} {q : RQ R C}
    (h : rotX R C r c k = some q) (h' : rotX R C r' c' k = some q) : r = r' ∧ c = c' := by
  suffices r.val = r'.val ∧ c.val = c'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  simp only [rotX, Option.ite_none_right_eq_some, qAt_eq_some] at h h'
  split_ifs at h h' <;> omega

theorem rotZ_inj {r r' : Fin (R + 1)} {c c' : Fin (C + 1)} {k : Fin 4} {q : RQ R C}
    (h : rotZ R C r c k = some q) (h' : rotZ R C r' c' k = some q) : r = r' ∧ c = c' := by
  suffices r.val = r'.val ∧ c.val = c'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  simp only [rotZ, Option.ite_none_right_eq_some, qAt_eq_some] at h h'
  split_ifs at h h' <;> omega

/-- Every data qubit lies in at most `4` `X`-check slots. -/
theorem card_sX_le (q : RQ R C) :
    (Finset.univ.filter fun p : Fin (rectSched R C).nX × Fin (rectSched R C).W =>
      (rectSched R C).sX p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sX_le _ (fun k a a' q h h' => ?_) q
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective a'
  rw [rectSched_sX] at h h'
  obtain ⟨rfl, rfl⟩ := rotX_inj h h'
  rfl

/-- Every data qubit lies in at most `4` `Z`-check slots. -/
theorem card_sZ_le (q : RQ R C) :
    (Finset.univ.filter fun p : Fin (rectSched R C).nZ × Fin (rectSched R C).W =>
      (rectSched R C).sZ p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sZ_le _ (fun k b b' q h h' => ?_) q
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨r', c'⟩, rfl⟩ := finProdFinEquiv.surjective b'
  rw [rectSched_sZ] at h h'
  obtain ⟨rfl, rfl⟩ := rotZ_inj h h'
  rfl

/-- The sum of two rows as a combination of `Z`-checks. -/
theorem zrow_add_zrow (i k : ℕ) (hi : i < R) (hk : k < R) :
    zrow R C i + zrow R C k = ∑ b, (lamR R C i b + lamR R C k b) • (rectSched R C).hZ b := by
  rw [zrow_eq i hi, zrow_eq k hk, add_add_add_comm, F2.vec_add_self, zero_add,
    ← Finset.sum_add_distrib]
  simp only [add_smul]

/-! ### The columns, logical `X` -/

theorem hZ_dot_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (v : RQ R C → F2) :
    (rectSched R C).hZ (finProdFinEquiv (r, c)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (rotZ R C r c k) := by
  refine (Sched.hX_dotProduct (rectSched R C).swap (finProdFinEquiv (r, c)) v).trans ?_
  change ∑ k : Fin 4, zAt v ((rectSched R C).sZ (finProdFinEquiv (r, c)) k) = _
  rw [rectSched_sZ]

/-- The column `j` of data qubits, a logical `X`. -/
def xcol (R C j : ℕ) : RQ R C → F2 := fun q => if q.2.val = j then 1 else 0

/-- Every `Z`-check meets every column evenly. -/
theorem hZ_dotProduct_xcol (b : Fin (rectSched R C).nZ) (j : ℕ) :
    (rectSched R C).hZ b ⬝ᵥ xcol R C j = 0 := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hZ_dot_eq, Fin.sum_univ_four]
  simp only [rotZ, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.zero_mod, Order.lt_two_iff, zero_le,
    ↓reduceIte, Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, Nat.reduceMod,
    lt_self_iff_false, Nat.mod_self, Nat.not_ofNat_le_one, zAt_ite_none, zAt_qAt, xcol]
  split_ifs <;> first | rfl | omega

/-- The coordinates `(r, c)` of an `X`-plaquette. -/
def coordC (a : Fin (rectSched R C).nX) : Fin (R + 1) × Fin (C + 1) := finProdFinEquiv.symm a

@[simp] theorem coordC_apply (r : Fin (R + 1)) (c : Fin (C + 1)) :
    coordC (finProdFinEquiv (r, c) : Fin (rectSched R C).nX) = (r, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `X`-plaquettes as double sums over their coordinates. -/
theorem rsum_nX {M : Type*} [AddCommMonoid M] (f : Fin (rectSched R C).nX → M) :
    ∑ a, f a = ∑ r : Fin (R + 1), ∑ c : Fin (C + 1), f (finProdFinEquiv (r, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `X`-plaquettes of column `j + 1` add up to the data columns `j` and `j + 1`. -/
theorem sum_col_hX (j : ℕ) (hj : j + 1 < C) :
    ∑ a : Fin (rectSched R C).nX, (if (coordC a).2.val = j + 1 then (1 : F2) else 0) •
      (rectSched R C).hX a = xcol R C j + xcol R C (j + 1) := by
  funext q
  rw [Finset.sum_apply, rsum_nX, Finset.sum_comm]
  simp only [coordC_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single (⟨j + 1, by omega⟩ : Fin (C + 1))
    (fun c _ hc => Finset.sum_eq_zero fun r _ => by
      rw [ite_eq_right fun h => hc (Fin.ext h), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  obtain ⟨x, y⟩ := q
  simp only [ite_true, one_mul, hX_apply, xcol, Pi.add_apply]
  rw [Finset.sum_congr rfl fun r _ =>
    ((F2.ite_add_ite_of_not_and (P := (r.val + (j + 1)) % 2 = 0 ∧ (y.val = j ∨ y.val = j + 1) ∧
        r.val = x.val + 1)
      (Q := (r.val + (j + 1)) % 2 = 0 ∧ (y.val = j ∨ y.val = j + 1) ∧ r.val = x.val)
      (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
    Finset.sum_eq_single (⟨x.val + 1, by omega⟩ : Fin (R + 1))
      (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h),
    Finset.sum_eq_single (⟨x.val, by omega⟩ : Fin (R + 1))
      (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.2.2))
      (fun h => absurd (Finset.mem_univ _) h)]
  have e1 : ((⟨x.val + 1, by omega⟩ : Fin (R + 1)) : ℕ) = x.val + 1 := rfl
  have e2 : ((⟨x.val, by omega⟩ : Fin (R + 1)) : ℕ) = x.val := rfl
  split_ifs <;> first | rfl | omega

/-- The coefficients of the column `j` in terms of column `0` and the `X`-plaquettes: the
plaquette columns `1, …, j`. -/
def lamC (R C j : ℕ) (a : Fin (rectSched R C).nX) : F2 :=
  if 0 < (coordC a).2.val ∧ (coordC a).2.val ≤ j then 1 else 0

/-- **Every column is a representative of the logical `X`.** -/
theorem xcol_eq (j : ℕ) (hj : j < C) :
    xcol R C j = xcol R C 0 + ∑ a, lamC R C j a • (rectSched R C).hX a := by
  induction j with
  | zero =>
    have h0 : ∀ a, lamC R C 0 a = 0 := fun a => ite_eq_right (by omega)
    simp [h0]
  | succ j ih =>
    have hlam : ∀ a, lamC R C (j + 1) a =
        lamC R C j a + if (coordC a).2.val = j + 1 then 1 else 0 := fun a => by
      simp only [lamC]
      rw [F2.ite_add_ite_of_not_and (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_col_hX j hj, ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self, zero_add]

theorem hookFlip_swap_eq (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (z : RQ R C → F2)
    (u v : F2) :
    hookFlip (rectSched R C).swap z (finProdFinEquiv (r, c)) k u v =
      u * (∑ k' : Fin 4, if k < k' then zAt z (rotZ R C r c k') else 0) +
        v * zAt z (rotZ R C r c k) := by
  change u * (∑ k' : Fin 4, if k < k' then zAt z ((rectSched R C).sZ (finProdFinEquiv (r, c)) k')
      else 0) + v * zAt z ((rectSched R C).sZ (finProdFinEquiv (r, c)) k) = _
  rw [rectSched_sZ]

/-- **The hook of the column-by-column order flips only one column.** -/
theorem hook_col (r : Fin (R + 1)) (c : Fin (C + 1)) (k : Fin 4) (u v : F2) (j : ℕ)
    (h : hookFlip (rectSched R C).swap (xcol R C j) (finProdFinEquiv (r, c)) k u v ≠ 0) :
    j = if k.val < 2 then c.val - 1 else c.val := by
  rw [hookFlip_swap_eq] at h
  by_contra hne
  apply h
  fin_cases k <;>
    simp only [Order.lt_two_iff, zero_le, ↓reduceIte, Fin.zero_eta, Fin.isValue, rotZ, zAt_ite_none,
      zAt_qAt, xcol, Fin.sum_univ_four, lt_self_iff_false, zero_lt_one, Fin.coe_ofNat_eq_mod,
      Nat.one_mod, Std.le_refl, Nat.mod_succ, one_ne_zero, dite_eq_ite, zero_add, Fin.reduceLT,
      Nat.reduceMod, Nat.not_ofNat_le_one, Nat.mod_self, Nat.zero_mod, mul_ite, mul_dite, mul_one,
      mul_zero, Fin.mk_one, not_lt_zero, add_zero, Fin.reduceFinMk, Fin.lt_one_iff, Nat.reduceAdd,
      Fin.reduceEq] at hne ⊢ <;>
    split_ifs <;> first | omega | simp only [mul_zero, add_zero, zero_add, F2.add_self]

/-- The column of the hook of slot `k` of a `Z`-check. -/
theorem exists_hook_col (b : Fin (rectSched R C).swap.nX) (k : Fin (rectSched R C).swap.W) :
    ∃ ρ : ℕ, ∀ u v j, hookFlip (rectSched R C).swap (xcol R C j) b k u v ≠ 0 → j = ρ := by
  obtain ⟨⟨r, c⟩, rfl⟩ := finProdFinEquiv.surjective b
  exact ⟨_, fun u v j h => hook_col r c k u v j h⟩

/-- The rows are pairwise disjoint. -/
theorem zrow_disj (q : RQ R C) (i j : Fin R) (hi : zrow R C i.val q ≠ 0)
    (hj : zrow R C j.val q ≠ 0) : i = j := by
  simp only [zrow, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi hj
  exact Fin.ext (hi.symm.trans hj)

/-- The columns are pairwise disjoint. -/
theorem xcol_disj (q : RQ R C) (i j : Fin C) (hi : xcol R C i.val q ≠ 0)
    (hj : xcol R C j.val q ≠ 0) : i = j := by
  simp only [xcol, ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at hi hj
  exact Fin.ext (hi.symm.trans hj)

/-- Every row meets every column in one qubit. -/
theorem zrow_dotProduct_xcol {i j : ℕ} (hi : i < R) (hj : j < C) :
    zrow R C i ⬝ᵥ xcol R C j = 1 := by
  rw [dotProduct, Finset.sum_eq_single ((⟨i, hi⟩, ⟨j, hj⟩) : RQ R C)]
  · simp [zrow, xcol]
  · rintro ⟨x, y⟩ _ hq
    simp only [zrow, xcol, mul_ite, mul_one, mul_zero]
    split_ifs with h1 h2 <;> first | rfl | exact absurd (Prod.ext (Fin.ext h2) (Fin.ext h1)) hq
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **The code distance**: every logical bit flip meets all `R` rows. -/
theorem le_hammingNorm_of_zrow (x : RQ R C → F2) (hx : ∀ b, (rectSched R C).hZ b ⬝ᵥ x = 0)
    (hz : zrow R C 0 ⬝ᵥ x ≠ 0) : R ≤ hammingNorm x := by
  have h : ∀ i : Fin R, ∃ q : RQ R C, q.1 = i ∧ x q ≠ 0 := by
    intro i
    have hdot : zrow R C i.val ⬝ᵥ x ≠ 0 := by
      rwa [zrow_eq i.val i.isLt, add_dotProduct, sum_dotProduct,
        Finset.sum_eq_zero fun b _ => by rw [smul_dotProduct, hx b, smul_zero], add_zero]
    obtain ⟨q, _, hq⟩ := Finset.exists_ne_zero_of_sum_ne_zero hdot
    refine ⟨q, Fin.ext ?_, right_ne_zero_of_mul hq⟩
    by_contra hne
    exact left_ne_zero_of_mul hq (ite_eq_right hne)
  choose q hq hxq using h
  calc R = (Finset.univ : Finset (Fin R)).card := by simp
    _ ≤ hammingNorm x := Finset.card_le_card_of_injOn q (fun i _ => by simpa using hxq i)
      fun i _ j _ e => by rw [← hq i, ← hq j]; exact congrArg Prod.fst e

/-- A row has weight `C`. -/
theorem hammingNorm_zrow {i : ℕ} (hi : i < R) : hammingNorm (zrow R C i) = C := by
  have e : (Finset.univ.filter fun q => zrow R C i q ≠ 0) = {(⟨i, hi⟩ : Fin R)} ×ˢ Finset.univ := by
    ext ⟨x, y⟩
    simp [zrow, Fin.ext_iff, eq_comm]
  rw [hammingNorm, e, Finset.card_product, Finset.card_singleton, one_mul, Finset.card_univ,
    Fintype.card_fin]

/-- A column has weight `R`. -/
theorem hammingNorm_xcol {j : ℕ} (hj : j < C) : hammingNorm (xcol R C j) = R := by
  have e : (Finset.univ.filter fun q => xcol R C j q ≠ 0) = Finset.univ ×ˢ {(⟨j, hj⟩ : Fin C)} := by
    ext ⟨x, y⟩
    simp [xcol, Fin.ext_iff, eq_comm]
  rw [hammingNorm, e, Finset.card_product, Finset.card_singleton, mul_one, Finset.card_univ,
    Fintype.card_fin]

end RotRect
