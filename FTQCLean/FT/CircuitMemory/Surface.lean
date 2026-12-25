/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Extraction
import FTQCLean.Stabilizer.HGP

/-!
# The four-slot schedule of the unrotated surface code

We schedule the checks of the unrotated surface code of distance `m + 1` on the qubits
`(Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)` of `surfaceCode m` (`Stabilizer/HGP.lean`), as
four-slot checks.

* The `X`-check `(i, c)` (`i < m`, `c ≤ m`) acts on the vertical edges `(i, c)`, `(i + 1, c)` and
  the horizontal edges `(i, c)`, `(i, c - 1)` (when present); the `Z`-check `(r, j)` (`r ≤ m`,
  `j < m`) acts on `(r, j)`, `(r, j + 1)` and `(r, j)`, `(r - 1, j)`. These are the rows of
  `hgpHX (openRepCheck m) (openRepCheck m)` and `hgpHZ (openRepCheck m) (openRepCheck m)`.
* The logical `Z` is a column `zcol c` of vertical edges; the `m + 1` columns are pairwise disjoint
  representatives, and every `X`-check meets only one column, whatever the order of its slots, so
  hook errors never decrease the distance. Dually, the logical `X` is a row `xrow r` of vertical
  edges and every `Z`-check meets only one row.

`FT/CircuitTV/UnrotatedSurface.lean` proves the circuit distance and the threshold of its memory.

## Main results

* `SurfaceMemory.surfSched`: the schedule.
* `SurfaceMemory.hX_eq_hgpHX`, `SurfaceMemory.hZ_eq_hgpHZ`: its checks are those of
  `surfaceCode m`.
* `SurfaceMemory.horth`, `SurfaceMemory.hX_dotProduct_zcol`, `SurfaceMemory.zcol_eq`,
  `SurfaceMemory.hZ_dotProduct_xrow`, `SurfaceMemory.xrow_eq`: the surface-code algebra.
* `SurfaceMemory.zcol_hook`, `SurfaceMemory.xrow_hook`: hook safety.
-/

open Matrix CSSExtraction

namespace SurfaceMemory

/-- The qubits of the unrotated surface code of distance `m + 1`: vertical edges `(r, c)` and
horizontal edges `(i, j)`. -/
abbrev SQ (m : ℕ) : Type := (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)

/-- The four slots of the `X`-check `(i, c)`. -/
def surfX (m : ℕ) (i : Fin m) (c : Fin (m + 1)) : Fin 4 → Option (SQ m) :=
  ![some (Sum.inl (i.castSucc, c)), some (Sum.inl (i.succ, c)),
    if h : c.val < m then some (Sum.inr (i, ⟨c.val, h⟩)) else none,
    if h : 0 < c.val then some (Sum.inr (i, ⟨c.val - 1, by omega⟩)) else none]

/-- The four slots of the `Z`-check `(r, j)`. -/
def surfZ (m : ℕ) (r : Fin (m + 1)) (j : Fin m) : Fin 4 → Option (SQ m) :=
  ![some (Sum.inl (r, j.castSucc)), some (Sum.inl (r, j.succ)),
    if h : r.val < m then some (Sum.inr (⟨r.val, h⟩, j)) else none,
    if h : 0 < r.val then some (Sum.inr (⟨r.val - 1, by omega⟩, j)) else none]

/-- **The surface-code schedule**: `m (m + 1)` `X`-checks and `(m + 1) m` `Z`-checks of four
slots each. -/
def surfSched (m : ℕ) : Sched (SQ m) where
  nX := m * (m + 1)
  nZ := (m + 1) * m
  W := 4
  sX a := surfX m (finProdFinEquiv.symm a).1 (finProdFinEquiv.symm a).2
  sZ b := surfZ m (finProdFinEquiv.symm b).1 (finProdFinEquiv.symm b).2

variable {m : ℕ}

@[simp] theorem surfSched_W : (surfSched m).W = 4 := rfl

theorem surfSched_sX (i : Fin m) (c : Fin (m + 1)) :
    (surfSched m).sX (finProdFinEquiv (i, c)) = surfX m i c := by
  simp [surfSched]

theorem surfSched_sZ (r : Fin (m + 1)) (j : Fin m) :
    (surfSched m).sZ (finProdFinEquiv (r, j)) = surfZ m r j := by
  simp [surfSched]

theorem hX_eq (i : Fin m) (c : Fin (m + 1)) (q : SQ m) :
    (surfSched m).hX (finProdFinEquiv (i, c)) q =
      ∑ k : Fin 4, if surfX m i c k = some q then 1 else 0 := by
  simp only [Sched.hX, surfSched_sX]
  rfl

theorem hZ_eq (r : Fin (m + 1)) (j : Fin m) (q : SQ m) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) q =
      ∑ k : Fin 4, if surfZ m r j k = some q then 1 else 0 := by
  simp only [Sched.hZ, surfSched_sZ]
  rfl

/-- Close an equation between sums of at most two `F2`-indicators and an indicator, all with
linear-arithmetic conditions. -/
macro "f2_close" : tactic => `(tactic| first
  | exact (f2_ite_add (by omega)).trans (if_congr (by omega) rfl rfl)
  | exact if_congr (by omega) rfl rfl
  | exact (ite_eq_right (by omega)).symm
  | rfl)

/-- The `Z`-check `(r, j)` on a vertical edge. -/
theorem hZ_inl (r : Fin (m + 1)) (j : Fin m) (x y : Fin (m + 1)) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) (Sum.inl (x, y)) =
      if x.val = r.val ∧ (y.val = j.val ∨ y.val = j.val + 1) then 1 else 0 := by
  rw [hZ_eq, Fin.sum_univ_four]
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;>
    simp only [surfZ, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, Option.some.injEq,
      Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, cons_val_one, Fin.val_succ,
      cons_val, reduceCtorEq, ↓reduceIte, add_zero] <;> f2_close

/-- The `Z`-check `(r, j)` on a horizontal edge. -/
theorem hZ_inr (r : Fin (m + 1)) (j : Fin m) (x y : Fin m) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) (Sum.inr (x, y)) =
      if y.val = j.val ∧ (r.val = x.val ∨ r.val = x.val + 1) then 1 else 0 := by
  rw [hZ_eq, Fin.sum_univ_four]
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;>
    simp only [surfZ, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, Option.some.injEq,
      reduceCtorEq, ↓reduceIte, cons_val_one, add_zero, cons_val, Sum.inr.injEq, Prod.mk.injEq,
      Fin.ext_iff, zero_add] <;> f2_close

/-- The `X`-check `(i, c)` on a vertical edge. -/
theorem hX_inl (i : Fin m) (c : Fin (m + 1)) (x y : Fin (m + 1)) :
    (surfSched m).hX (finProdFinEquiv (i, c)) (Sum.inl (x, y)) =
      if y.val = c.val ∧ (x.val = i.val ∨ x.val = i.val + 1) then 1 else 0 := by
  rw [hX_eq, Fin.sum_univ_four]
  by_cases h1 : c.val < m <;> by_cases h2 : 0 < c.val <;>
    simp only [surfX, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, Option.some.injEq,
      Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc, cons_val_one, Fin.val_succ,
      cons_val, reduceCtorEq, ↓reduceIte, add_zero] <;> f2_close

/-- The `X`-check `(i, c)` on a horizontal edge. -/
theorem hX_inr (i : Fin m) (c : Fin (m + 1)) (x y : Fin m) :
    (surfSched m).hX (finProdFinEquiv (i, c)) (Sum.inr (x, y)) =
      if x.val = i.val ∧ (c.val = y.val ∨ c.val = y.val + 1) then 1 else 0 := by
  rw [hX_eq, Fin.sum_univ_four]
  by_cases h1 : c.val < m <;> by_cases h2 : 0 < c.val <;>
    simp only [surfX, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, Option.some.injEq,
      reduceCtorEq, ↓reduceIte, cons_val_one, add_zero, cons_val, Sum.inr.injEq, Prod.mk.injEq,
      Fin.ext_iff, zero_add] <;> f2_close

/-- **The scheduled `X`-checks are the `X`-checks of `surfaceCode m`**: the rows of
`hgpHX (openRepCheck m) (openRepCheck m)`. -/
theorem hX_eq_hgpHX (i : Fin m) (c : Fin (m + 1)) :
    (surfSched m).hX (finProdFinEquiv (i, c)) = hgpHX (openRepCheck m) (openRepCheck m) (i, c) := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · rw [hX_inl, hgpHX_apply_inl]
    simp only [Fin.ext_iff, openRepCheck, of_apply]
    split_ifs <;> first | rfl | omega
  · rw [hX_inr, hgpHX_apply_inr]
    simp only [Fin.ext_iff, openRepCheck, of_apply]
    split_ifs <;> first | rfl | omega

/-- **The scheduled `Z`-checks are the `Z`-checks of `surfaceCode m`**: the rows of
`hgpHZ (openRepCheck m) (openRepCheck m)`. -/
theorem hZ_eq_hgpHZ (r : Fin (m + 1)) (j : Fin m) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) = hgpHZ (openRepCheck m) (openRepCheck m) (r, j) := by
  funext q
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · rw [hZ_inl, hgpHZ_apply_inl]
    simp only [Fin.ext_iff, openRepCheck, of_apply]
    split_ifs <;> first | rfl | omega
  · rw [hZ_inr, hgpHZ_apply_inr]
    simp only [Fin.ext_iff, openRepCheck, of_apply]
    split_ifs <;> first | rfl | omega

theorem hX_dot_eq (i : Fin m) (c : Fin (m + 1)) (v : SQ m → F2) :
    (surfSched m).hX (finProdFinEquiv (i, c)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (surfX m i c k) := by
  refine (Sched.hX_dotProduct (surfSched m) (finProdFinEquiv (i, c)) v).trans ?_
  simp only [surfSched_sX]
  rfl

/-- **Orthogonality of the surface-code checks.** -/
theorem horth (a : Fin (surfSched m).nX) (b : Fin (surfSched m).nZ) :
    (surfSched m).hX a ⬝ᵥ (surfSched m).hZ b = 0 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hX_dot_eq, Fin.sum_univ_four]
  by_cases h1 : c.val < m <;> by_cases h2 : 0 < c.val <;>
    simp only [surfX, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, zAt_some, hZ_inl,
      Fin.val_castSucc, cons_val_one, Fin.val_succ, cons_val, hZ_inr, zAt_none, add_zero] <;>
    split_ifs <;> first | omega | decide

/-- The vertical-edge column `c`, a logical `Z` of the surface code. -/
def zcol (m c : ℕ) : SQ m → F2 := Sum.elim (fun p => if p.2.val = c then 1 else 0) 0

/-- Every `X`-check meets every column evenly. -/
theorem hX_dotProduct_zcol (a : Fin (surfSched m).nX) (c' : ℕ) :
    (surfSched m).hX a ⬝ᵥ zcol m c' = 0 := by
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [hX_dot_eq, Fin.sum_univ_four]
  by_cases h1 : c.val < m <;> by_cases h2 : 0 < c.val <;>
    simp only [zcol, surfX, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, zAt_some,
      Sum.elim_inl, cons_val_one, cons_val, Sum.elim_inr, Pi.zero_apply, add_zero, zAt_none] <;>
    exact F2.add_self _

theorem surfX_inj {i i' : Fin m} {c c' : Fin (m + 1)} {k : Fin 4} {q : SQ m}
    (h : surfX m i c k = some q) (h' : surfX m i' c' k = some q) : i = i' ∧ c = c' := by
  suffices i.val = i'.val ∧ c.val = c'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  fin_cases k <;>
    simp only [surfX, Fin.zero_eta, Fin.isValue, cons_val_zero, Option.some.injEq, Fin.mk_one,
      cons_val_one, Fin.reduceFinMk, cons_val, Option.dite_none_right_eq_some] at h h'
  · subst h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h'
    omega
  · subst h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at h'
    omega
  · obtain ⟨hc, h⟩ := h
    obtain ⟨hc', h'⟩ := h'
    subst h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h'
    omega
  · obtain ⟨hc, h⟩ := h
    obtain ⟨hc', h'⟩ := h'
    subst h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h'
    omega

theorem surfZ_inj {r r' : Fin (m + 1)} {j j' : Fin m} {k : Fin 4} {q : SQ m}
    (h : surfZ m r j k = some q) (h' : surfZ m r' j' k = some q) : r = r' ∧ j = j' := by
  suffices r.val = r'.val ∧ j.val = j'.val from ⟨Fin.ext this.1, Fin.ext this.2⟩
  fin_cases k <;>
    simp only [surfZ, Fin.zero_eta, Fin.isValue, cons_val_zero, Option.some.injEq, Fin.mk_one,
      cons_val_one, Fin.reduceFinMk, cons_val, Option.dite_none_right_eq_some] at h h'
  · subst h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h'
    omega
  · subst h
    simp only [Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_succ] at h'
    omega
  · obtain ⟨hc, h⟩ := h
    obtain ⟨hc', h'⟩ := h'
    subst h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h'
    omega
  · obtain ⟨hc, h⟩ := h
    obtain ⟨hc', h'⟩ := h'
    subst h
    simp only [Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at h'
    omega

/-- Every qubit lies in at most `4` `X`-check slots. -/
theorem card_sX_le (q : SQ m) :
    (Finset.univ.filter fun p : Fin (surfSched m).nX × Fin (surfSched m).W =>
      (surfSched m).sX p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sX_le _ (fun k a a' q h h' => ?_) q
  obtain ⟨⟨i, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  obtain ⟨⟨i', c'⟩, rfl⟩ := finProdFinEquiv.surjective a'
  rw [surfSched_sX] at h h'
  obtain ⟨rfl, rfl⟩ := surfX_inj h h'
  rfl

/-- Every qubit lies in at most `4` `Z`-check slots. -/
theorem card_sZ_le (q : SQ m) :
    (Finset.univ.filter fun p : Fin (surfSched m).nZ × Fin (surfSched m).W =>
      (surfSched m).sZ p.1 p.2 = some q).card ≤ 4 := by
  refine Sched.card_sZ_le _ (fun k b b' q h h' => ?_) q
  obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  obtain ⟨⟨r', j'⟩, rfl⟩ := finProdFinEquiv.surjective b'
  rw [surfSched_sZ] at h h'
  obtain ⟨rfl, rfl⟩ := surfZ_inj h h'
  rfl

/-- The coordinates `(r, j)` of a `Z`-check. -/
def coordZ (b : Fin (surfSched m).nZ) : Fin (m + 1) × Fin m := finProdFinEquiv.symm b

@[simp] theorem coordZ_apply (r : Fin (m + 1)) (j : Fin m) :
    coordZ (finProdFinEquiv (r, j) : Fin (surfSched m).nZ) = (r, j) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `Z`-checks as double sums over their coordinates. -/
theorem sum_nZ {M : Type*} [AddCommMonoid M] (f : Fin (surfSched m).nZ → M) :
    ∑ b, f b = ∑ r : Fin (m + 1), ∑ j : Fin m, f (finProdFinEquiv (r, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `Z`-checks of row `c` of plaquettes add up to the columns `c` and `c + 1`. -/
theorem sum_row_hZ (c : ℕ) (hc : c < m) :
    ∑ b : Fin (surfSched m).nZ, (if (coordZ b).2.val = c then (1 : F2) else 0) •
      (surfSched m).hZ b =
      zcol m c + zcol m (c + 1) := by
  funext q
  rw [Finset.sum_apply, sum_nZ]
  simp only [coordZ_apply, Pi.smul_apply, smul_eq_mul]
  have hj : ∀ r : Fin (m + 1), ∑ j : Fin m, (if j.val = c then (1 : F2) else 0) *
      (surfSched m).hZ (finProdFinEquiv (r, j)) q =
      (surfSched m).hZ (finProdFinEquiv (r, ⟨c, hc⟩)) q := by
    intro r
    rw [Finset.sum_eq_single ⟨c, hc⟩ (fun j _ hj => by
      rw [ite_eq_right fun h => hj (Fin.ext h), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left rfl, one_mul]
  simp only [hj]
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [hZ_inl, zcol, Pi.add_apply, Sum.elim_inl]
    rw [Finset.sum_eq_single x (fun r _ hr => ite_eq_right fun h => hr (Fin.ext h.1.symm))
      (fun h => absurd (Finset.mem_univ _) h), f2_ite_add (by omega)]
    exact if_congr (by omega) rfl rfl
  · simp only [hZ_inr, zcol, Pi.add_apply, Sum.elim_inr, Pi.zero_apply, add_zero]
    rw [Finset.sum_congr rfl fun r _ =>
      ((f2_ite_add (P := y.val = c ∧ r.val = x.val) (Q := y.val = c ∧ r.val = x.val + 1)
        (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
      Finset.sum_eq_single x.castSucc (fun r _ hr => ite_eq_right fun h => hr (Fin.ext (by
        rw [Fin.val_castSucc]; omega))) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single x.succ (fun r _ hr => ite_eq_right fun h => hr (Fin.ext (by
        rw [Fin.val_succ]; omega))) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | decide

/-- The coefficients of the column `c` in terms of column `0` and the `Z`-checks: the plaquette
rows below `c`. -/
def lamN (m c : ℕ) (b : Fin (surfSched m).nZ) : F2 :=
  if (coordZ b).2.val < c then 1 else 0

/-- **Every column is a representative of the logical `Z`.** -/
theorem zcol_eq (c : ℕ) (hc : c ≤ m) :
    zcol m c = zcol m 0 + ∑ b, lamN m c b • (surfSched m).hZ b := by
  induction c with
  | zero => simp [lamN]
  | succ c ih =>
    have hlam : ∀ b, lamN m (c + 1) b =
        lamN m c b + if (coordZ b).2.val = c then 1 else 0 := fun b => by
      simp only [lamN]
      rw [f2_ite_add (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_row_hZ c (by omega), ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self,
      zero_add]

/-- The columns are pairwise disjoint. -/
theorem zcol_disj (q : SQ m) (i j : Fin (m + 1)) (hi : zcol m i.val q ≠ 0)
    (hj : zcol m j.val q ≠ 0) : i = j := by
  rcases q with ⟨x, y⟩ | q
  · have key : ∀ c : ℕ, zcol m c (Sum.inl (x, y)) ≠ 0 → y.val = c := fun c h => by
      by_contra hne
      apply h
      simp only [zcol, Sum.elim_inl]
      exact ite_eq_right hne
    exact Fin.ext ((key _ hi).symm.trans (key _ hj))
  · exact absurd rfl hi

/-- An `X`-check meets only the column of its own vertical edges. -/
theorem zAt_zcol_surfX {c' : ℕ} {i : Fin m} {c : Fin (m + 1)} {k : Fin 4}
    (h : zAt (zcol m c') (surfX m i c k) ≠ 0) : c.val = c' := by
  by_contra hne
  apply h
  by_cases h1 : c.val < m <;> by_cases h2 : 0 < c.val <;> fin_cases k <;>
    simp only [zcol, surfX, h1, ↓reduceDIte, h2, Fin.zero_eta, Fin.isValue, cons_val_zero,
      zAt_some, Sum.elim_inl, hne, ↓reduceIte, Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val,
      Sum.elim_inr, Pi.zero_apply, zAt_none]

/-- **Hook safety**: no `X`-check meets two of the columns. -/
theorem zcol_hook (a : Fin (surfSched m).nX) (k k' : Fin (surfSched m).W) (i j : Fin (m + 1))
    (hi : zAt (zcol m i.val) ((surfSched m).sX a k) ≠ 0)
    (hj : zAt (zcol m j.val) ((surfSched m).sX a k') ≠ 0) : i = j := by
  obtain ⟨⟨i₀, c⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [surfSched_sX] at hi hj
  exact Fin.ext ((zAt_zcol_surfX hi).symm.trans (zAt_zcol_surfX hj))

/-! ### The rows, logical `X` -/

/-- The vertical-edge row `r`, a logical `X` of the surface code. -/
def xrow (m r : ℕ) : SQ m → F2 := Sum.elim (fun p => if p.1.val = r then 1 else 0) 0

theorem hZ_dot_eq (r : Fin (m + 1)) (j : Fin m) (v : SQ m → F2) :
    (surfSched m).hZ (finProdFinEquiv (r, j)) ⬝ᵥ v = ∑ k : Fin 4, zAt v (surfZ m r j k) := by
  refine (Sched.hX_dotProduct (surfSched m).swap (finProdFinEquiv (r, j)) v).trans ?_
  change ∑ k : Fin 4, zAt v ((surfSched m).sZ (finProdFinEquiv (r, j)) k) = _
  rw [surfSched_sZ]

/-- Every `Z`-check meets every row evenly. -/
theorem hZ_dotProduct_xrow (b : Fin (surfSched m).nZ) (r' : ℕ) :
    (surfSched m).hZ b ⬝ᵥ xrow m r' = 0 := by
  obtain ⟨⟨r, j⟩, rfl⟩ := finProdFinEquiv.surjective b
  rw [hZ_dot_eq, Fin.sum_univ_four]
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;>
    simp only [xrow, surfZ, h1, ↓reduceDIte, h2, Fin.isValue, cons_val_zero, zAt_some,
      Sum.elim_inl, cons_val_one, cons_val, Sum.elim_inr, Pi.zero_apply, add_zero, zAt_none] <;>
    exact F2.add_self _

/-- The coordinates `(i, c)` of an `X`-check. -/
def coordX (a : Fin (surfSched m).nX) : Fin m × Fin (m + 1) := finProdFinEquiv.symm a

@[simp] theorem coordX_apply (i : Fin m) (c : Fin (m + 1)) :
    coordX (finProdFinEquiv (i, c) : Fin (surfSched m).nX) = (i, c) :=
  finProdFinEquiv.symm_apply_apply _

/-- Sums over the `X`-checks as double sums over their coordinates. -/
theorem sum_nX {M : Type*} [AddCommMonoid M] (f : Fin (surfSched m).nX → M) :
    ∑ a, f a = ∑ i : Fin m, ∑ c : Fin (m + 1), f (finProdFinEquiv (i, c)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv f).symm

/-- The `X`-checks of row `r` of plaquettes add up to the rows `r` and `r + 1`. -/
theorem sum_row_hX (r : ℕ) (hr : r < m) :
    ∑ a : Fin (surfSched m).nX, (if (coordX a).1.val = r then (1 : F2) else 0) •
      (surfSched m).hX a =
      xrow m r + xrow m (r + 1) := by
  funext q
  rw [Finset.sum_apply, sum_nX, Finset.sum_comm]
  simp only [coordX_apply, Pi.smul_apply, smul_eq_mul]
  have hi : ∀ c : Fin (m + 1), ∑ i : Fin m, (if i.val = r then (1 : F2) else 0) *
      (surfSched m).hX (finProdFinEquiv (i, c)) q =
      (surfSched m).hX (finProdFinEquiv (⟨r, hr⟩, c)) q := by
    intro c
    rw [Finset.sum_eq_single ⟨r, hr⟩ (fun i _ hi => by
      rw [ite_eq_right fun h => hi (Fin.ext h), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    rw [ite_eq_left rfl, one_mul]
  simp only [hi]
  rcases q with ⟨x, y⟩ | ⟨x, y⟩
  · simp only [hX_inl, xrow, Pi.add_apply, Sum.elim_inl]
    rw [Finset.sum_eq_single y (fun c _ hc => ite_eq_right fun h => hc (Fin.ext h.1.symm))
      (fun h => absurd (Finset.mem_univ _) h), f2_ite_add (by omega)]
    exact if_congr (by omega) rfl rfl
  · simp only [hX_inr, xrow, Pi.add_apply, Sum.elim_inr, Pi.zero_apply, add_zero]
    rw [Finset.sum_congr rfl fun c _ =>
      ((f2_ite_add (P := x.val = r ∧ c.val = y.val) (Q := x.val = r ∧ c.val = y.val + 1)
        (by omega)).trans (if_congr (by omega) rfl rfl)).symm, Finset.sum_add_distrib,
      Finset.sum_eq_single y.castSucc (fun c _ hc => ite_eq_right fun h => hc (Fin.ext (by
        rw [Fin.val_castSucc]; omega))) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single y.succ (fun c _ hc => ite_eq_right fun h => hc (Fin.ext (by
        rw [Fin.val_succ]; omega))) (fun h => absurd (Finset.mem_univ _) h)]
    simp only [Fin.val_castSucc, Fin.val_succ]
    split_ifs <;> first | omega | decide

/-- The coefficients of the row `r` in terms of row `0` and the `X`-checks: the plaquette rows
above `r`. -/
def lamX (m r : ℕ) (a : Fin (surfSched m).nX) : F2 :=
  if (coordX a).1.val < r then 1 else 0

/-- **Every row is a representative of the logical `X`.** -/
theorem xrow_eq (r : ℕ) (hr : r ≤ m) :
    xrow m r = xrow m 0 + ∑ a, lamX m r a • (surfSched m).hX a := by
  induction r with
  | zero => simp [lamX]
  | succ r ih =>
    have hlam : ∀ a, lamX m (r + 1) a =
        lamX m r a + if (coordX a).1.val = r then 1 else 0 := fun a => by
      simp only [lamX]
      rw [f2_ite_add (by omega)]
      exact if_congr (by omega) rfl rfl
    simp only [hlam, add_smul, Finset.sum_add_distrib]
    rw [sum_row_hX r (by omega), ← add_assoc, ← ih (by omega), ← add_assoc, F2.vec_add_self,
      zero_add]

/-- The rows are pairwise disjoint. -/
theorem xrow_disj (q : SQ m) (i j : Fin (m + 1)) (hi : xrow m i.val q ≠ 0)
    (hj : xrow m j.val q ≠ 0) : i = j := by
  rcases q with ⟨x, y⟩ | q
  · have key : ∀ r : ℕ, xrow m r (Sum.inl (x, y)) ≠ 0 → x.val = r := fun r h => by
      by_contra hne
      apply h
      simp only [xrow, Sum.elim_inl]
      exact ite_eq_right hne
    exact Fin.ext ((key _ hi).symm.trans (key _ hj))
  · exact absurd rfl hi

/-- A `Z`-check meets only the row of its own vertical edges. -/
theorem zAt_xrow_surfZ {r' : ℕ} {r : Fin (m + 1)} {j : Fin m} {k : Fin 4}
    (h : zAt (xrow m r') (surfZ m r j k) ≠ 0) : r.val = r' := by
  by_contra hne
  apply h
  by_cases h1 : r.val < m <;> by_cases h2 : 0 < r.val <;> fin_cases k <;>
    simp only [xrow, surfZ, h1, ↓reduceDIte, h2, Fin.zero_eta, Fin.isValue, cons_val_zero,
      zAt_some, Sum.elim_inl, hne, ↓reduceIte, Fin.mk_one, cons_val_one, Fin.reduceFinMk, cons_val,
      Sum.elim_inr, Pi.zero_apply, zAt_none]

/-- **Hook safety**: no `Z`-check meets two of the rows. -/
theorem xrow_hook (b : Fin (surfSched m).swap.nX) (k k' : Fin (surfSched m).swap.W)
    (i j : Fin (m + 1))
    (hi : zAt (xrow m i.val) ((surfSched m).swap.sX b k) ≠ 0)
    (hj : zAt (xrow m j.val) ((surfSched m).swap.sX b k') ≠ 0) : i = j := by
  obtain ⟨⟨r, j₀⟩, rfl⟩ := finProdFinEquiv.surjective b
  change zAt _ ((surfSched m).sZ (finProdFinEquiv (r, j₀)) k) ≠ 0 at hi
  change zAt _ ((surfSched m).sZ (finProdFinEquiv (r, j₀)) k') ≠ 0 at hj
  rw [surfSched_sZ] at hi hj
  exact Fin.ext ((zAt_xrow_surfZ hi).symm.trans (zAt_xrow_surfZ hj))

/-- Column `0` meets row `0` in one vertical edge. -/
theorem zcol_dotProduct_xrow : zcol m 0 ⬝ᵥ xrow m 0 = 1 := by
  rw [dotProduct, Finset.sum_eq_single (Sum.inl (0, 0))]
  · simp [zcol, xrow]
  · rintro (⟨x, y⟩ | q) _ hq
    · simp only [zcol, xrow, Sum.elim_inl, mul_ite, mul_one, mul_zero]
      split_ifs with h1 h2 <;> first | rfl |
        exact absurd (congrArg Sum.inl (Prod.ext (Fin.ext h1) (Fin.ext h2))) hq
    · exact zero_mul _
  · intro h; exact absurd (Finset.mem_univ _) h

/-- A row of vertical edges has weight `m + 1`. -/
theorem hammingNorm_xrow : hammingNorm (xrow m 0) = m + 1 := by
  rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fin.sum_univ_succ]
  simp [xrow]

/-- A column of vertical edges has weight `m + 1`. -/
theorem hammingNorm_zcol : hammingNorm (zcol m 0) = m + 1 := by
  rw [hammingNorm, Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_prod_type_right,
    Fin.sum_univ_succ]
  simp [zcol]

end SurfaceMemory
