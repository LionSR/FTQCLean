/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Counting.PlanarCode.GrowthMoves
import FTQCLean.FT.Counting.PlanarCode.GrowthFaults

/-!
# Data-error transport and concrete CNOT fault sources for planar code growth

`FTQCLean.FT.Counting.PlanarCode.GrowthMoves` defines the two-stage controlled-NOT schedules
`colCnots` and `rowCnots` growing `planarCode m n` to `planarCode (m + 1) n` and
`planarCode m (n + 1)` (Dennis–Kitaev–Landahl–Preskill, arXiv:quant-ph/0110143, §8.3), and proves
that they map the stabilizer spans onto the larger code.
`FTQCLean.FT.Counting.PlanarCode.GrowthFaults` defines `SurfaceComputation.IsNoisyGrowthSector` with
abstract structural source sets `src` of bounded size and multiplicity at most `2`, leaving both
data-error transport across the CNOT layers and derivation of the source sets from the concrete CNOT
schedule as open scope restrictions (`docs/paper-gaps/dklp02_surgery_seams.tex`, item 5).

This module closes both restrictions for the `colCnots` and `rowCnots` schedules:

* **Symplectic adjointness (`runAdds_dotProduct_runAdds_swap`, `colZ_dotProduct_colX`,
  `rowZ_dotProduct_rowX`)**: any list of controlled-NOTs on distinct qubits satisfies
  `(CNOT_Z u) ⬝ (CNOT_X v) = u ⬝ v`.
* **Exact data- and initialization-error transport** (`checkZ_colX_old`, `checkZ_colX_new`,
  `checkX_colZ_old_interior`, `checkX_colZ_old_last`, `checkX_colZ_new`,
  `checkZ_rowX_old_interior`, `checkZ_rowX_old_last`, `checkZ_rowX_new`, `checkX_rowZ_old`,
  `checkX_rowZ_new`, plus logical preservation `zBar_dotProduct_colX`, `xBar_dotProduct_colZ`,
  `zBar_dotProduct_rowX`, `xBar_dotProduct_rowZ`): every pre-growth Pauli error `e` and fresh
  initialization error `a` is carried across `colCnots` and `rowCnots` with explicit syndromes
  matching `planarCode` of the larger size and zero logical-error leakage from the fresh qubits.
* **Concrete CNOT-layer fault propagation (`ColGate`, `RowGate`)**: for every controlled-NOT gate
  in `colCnots m n` or `rowCnots m n`, any two-qubit `X`-fault occurring immediately after that
  gate and propagated through the remaining suffix of the growth schedule is equivalent, modulo
  the single new boundary `X`-stabilizer of the grown code, to an `X`-error supported in an
  explicit two-qubit footprint (`colGateXFootprint`, `rowGateXFootprint`, cardinality `≤ 2`,
  `colGatePropX_mod_C_X_supported`, `rowGatePropX_mod_C_X_supported`). Every data qubit lies in
  at most `3` footprints of `colCnots` and at most `2` of `rowCnots`.
* **Concrete derivation of `IsNoisyGrowthSector 4`** (`isNoisyGrowthSector_of_schedule`,
  `witnessed_of_schedule`): for any growth schedule whose layers grow by at most one column or
  row step between rounds, building the physical location type directly from the spacetime links
  and the actual `ColGate` / `RowGate` CNOT gates derives `IsNoisyGrowthSector 4` (at most `4`
  sources per link, each source feeding at most `2` links) and its `Witnessed` path bound with
  no assumed source counts.
-/

open Finset Matrix LabelledCycles
open scoped symmDiff

namespace PlanarGrowth

/-! ### Symplectic adjointness of commuting controlled-NOT schedules -/

section Adjoint

variable {ι : Type*} [DecidableEq ι]

/-- One controlled-NOT `(c, t)` (`c ≠ t`) preserves the `X`/`Z` inner product:
`addAt c t u ⬝ᵥ addAt t c v = u ⬝ᵥ v` over `F2`. -/
theorem addAt_dotProduct_addAt [Fintype ι] {c t : ι} (hct : c ≠ t) (u v : ι → F2) :
    addAt c t u ⬝ᵥ addAt t c v = u ⬝ᵥ v := by
  have h1 : ∀ q, addAt c t u q * addAt t c v q =
      u q * v q + (if q = c then u t * v c else 0) + (if q = t then u t * v c else 0) := by
    intro q
    by_cases hqc : q = c
    · subst hqc
      simp [addAt, hct, add_mul]
    · by_cases hqt : q = t
      · subst hqt
        simp [addAt, hqc, mul_add]
      · simp [addAt, hqc, hqt]
  simp only [dotProduct, h1, sum_add_distrib, sum_ite_eq', mem_univ, ↓reduceIte]
  rw [add_assoc, F2.add_self, add_zero]

/-- Any sequence of controlled-NOTs on distinct qubits preserves the `X`/`Z` inner product
(DKLP §8.3, Gottesman eq. (6.12)). -/
theorem runAdds_dotProduct_runAdds_swap [Fintype ι] :
    ∀ (gs : List (ι × ι)), (∀ g ∈ gs, g.1 ≠ g.2) →
      ∀ (u v : ι → F2), runAdds gs u ⬝ᵥ runAdds (gs.map Prod.swap) v = u ⬝ᵥ v
  | [], _, u, v => rfl
  | g :: gs, hgs, u, v => by
    have htail := runAdds_dotProduct_runAdds_swap gs
      (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
      (addAt g.1 g.2 u) (addAt g.2 g.1 v)
    change runAdds gs (addAt g.1 g.2 u) ⬝ᵥ runAdds (gs.map Prod.swap) (addAt g.2 g.1 v) = u ⬝ᵥ v
    rw [htail]
    exact addAt_dotProduct_addAt (hgs g List.mem_cons_self) u v

/-- A commuting list of additions is an involution over `F2`. -/
theorem runAdds_runAdds (gs : List (ι × ι)) (hgs : ∀ g ∈ gs, ∀ g' ∈ gs, g'.2 ≠ g.1)
    (x : ι → F2) : runAdds gs (runAdds gs x) = x := by
  funext q
  rw [runAdds_apply gs hgs, runAdds_apply gs hgs]
  have hread : ∀ g ∈ gs, runAdds gs x g.2 = x g.2 := by
    intro g hg
    rw [runAdds_apply gs hgs]
    have hzero : (gs.map fun g' => if g'.1 = g.2 then x g'.2 else 0).sum = 0 := by
      refine List.sum_eq_zero ?_
      intro a ha
      rw [List.mem_map] at ha
      obtain ⟨g', hg', rfl⟩ := ha
      exact ite_eq_right (Ne.symm (hgs g' hg' g hg))
    rw [hzero, add_zero]
  have hmap : (gs.map fun g => if g.1 = q then runAdds gs x g.2 else 0) =
      (gs.map fun g => if g.1 = q then x g.2 else 0) :=
    List.map_congr_left fun g hg => by rw [hread g hg]
  rw [hmap, add_assoc, F2.add_self, add_zero]

end Adjoint

/-! ### Exact data-error and initialization-error transport across growth steps -/

section Transport

variable (m n : ℕ)

/-- The `X`-check matrix of `planarCode m n` (DKLP §3.2). -/
abbrev checkX (m n : ℕ) : Matrix (Fin (m + 1) × Fin n) (RectSpacetime.Qubit m n) F2 :=
  hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ

/-- The `Z`-check matrix of `planarCode m n` (DKLP §3.2). -/
abbrev checkZ (m n : ℕ) : Matrix (Fin m × Fin (n + 1)) (RectSpacetime.Qubit m n) F2 :=
  hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ

theorem colCnots_ne : ∀ g ∈ colCnots m n, g.1 ≠ g.2 := by
  intro g hg
  simp only [colCnots, List.mem_append, List.mem_ofFn] at hg
  rcases hg with ⟨i, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

theorem rowCnots_ne : ∀ g ∈ rowCnots m n, g.1 ≠ g.2 := by
  intro g hg
  simp only [rowCnots, List.mem_append, List.mem_ofFn] at hg
  rcases hg with ⟨i, rfl⟩ | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;> simp [Fin.ext_iff]

/-- **Symplectic adjointness of the column growth CNOT schedule** (DKLP §8.3). -/
theorem colZ_dotProduct_colX (u v : RectSpacetime.Qubit (m + 1) n → F2) :
    colZ m n u ⬝ᵥ colX m n v = u ⬝ᵥ v := by
  rw [← colCnots_z, ← colCnots_x]
  exact runAdds_dotProduct_runAdds_swap (colCnots m n) (colCnots_ne m n) u v

/-- **Symplectic adjointness of the row growth CNOT schedule** (DKLP §8.3). -/
theorem rowZ_dotProduct_rowX (u v : RectSpacetime.Qubit m (n + 1) → F2) :
    rowZ m n u ⬝ᵥ rowX m n v = u ⬝ᵥ v := by
  rw [← rowCnots_z, ← rowCnots_x]
  exact runAdds_dotProduct_runAdds_swap (rowCnots m n) (rowCnots_ne m n) u v

theorem colEmb_injective : Function.Injective (colEmb m n) := by
  rintro (⟨j, b⟩ | ⟨i, k⟩) (⟨j', b'⟩ | ⟨i', k'⟩) h
  · simp only [colEmb, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
    exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · cases h
  · cases h
  · simp only [colEmb, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

theorem rowEmb_injective : Function.Injective (rowEmb m n) := by
  rintro (⟨j, b⟩ | ⟨i, k⟩) (⟨j', b'⟩ | ⟨i', k'⟩) h
  · simp only [rowEmb, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
    exact congrArg Sum.inl (Prod.ext (Fin.ext h.1) (Fin.ext h.2))
  · cases h
  · cases h
  · simp only [rowEmb, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc] at h
    exact congrArg Sum.inr (Prod.ext (Fin.ext h.1) (Fin.ext h.2))

theorem pushCol_dotProduct (u : RectSpacetime.Qubit m n → F2)
    (v : RectSpacetime.Qubit (m + 1) n → F2) :
    pushCol m n u ⬝ᵥ v = u ⬝ᵥ (v ∘ colEmb m n) := by
  simp only [dotProduct, Function.comp_apply]
  refine (Fintype.sum_of_injective (colEmb m n) (colEmb_injective m n) _ _ ?_ fun q => ?_).symm
  · intro q hq
    rw [pushCol_eq_zero m n u q (fun q' h => hq ⟨q', h⟩), zero_mul]
  · rw [pushCol_colEmb]

theorem pushCol_dotProduct_pushCol (u v : RectSpacetime.Qubit m n → F2) :
    pushCol m n u ⬝ᵥ pushCol m n v = u ⬝ᵥ v := by
  rw [pushCol_dotProduct]
  congr 1; funext q; exact pushCol_colEmb m n v q

theorem pushCol_dotProduct_of_new (u : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit
    (m + 1) n → F2}
    (ha : ∀ q, a (colEmb m n q) = 0) : pushCol m n u ⬝ᵥ a = 0 := by
  rw [pushCol_dotProduct]
  have h : a ∘ colEmb m n = 0 := funext ha
  rw [h, dotProduct_zero]

theorem pushRow_dotProduct (u : RectSpacetime.Qubit m n → F2)
    (v : RectSpacetime.Qubit m (n + 1) → F2) :
    pushRow m n u ⬝ᵥ v = u ⬝ᵥ (v ∘ rowEmb m n) := by
  simp only [dotProduct, Function.comp_apply]
  refine (Fintype.sum_of_injective (rowEmb m n) (rowEmb_injective m n) _ _ ?_ fun q => ?_).symm
  · intro q hq
    rw [pushRow_eq_zero m n u q (fun q' h => hq ⟨q', h⟩), zero_mul]
  · rw [pushRow_rowEmb]

theorem pushRow_dotProduct_pushRow (u v : RectSpacetime.Qubit m n → F2) :
    pushRow m n u ⬝ᵥ pushRow m n v = u ⬝ᵥ v := by
  rw [pushRow_dotProduct]
  congr 1; funext q; exact pushRow_rowEmb m n v q

theorem pushRow_dotProduct_of_new (u : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit m
    (n + 1) → F2}
    (ha : ∀ q, a (rowEmb m n q) = 0) : pushRow m n u ⬝ᵥ a = 0 := by
  rw [pushRow_dotProduct]
  have h : a ∘ rowEmb m n = 0 := funext ha
  rw [h, dotProduct_zero]

/-- **Column-growth `X`-error syndrome transport on old plaquettes** (DKLP §8.3): transporting a
pre-growth `X`-error `e` plus fresh-qubit initialization error `a` through `colCnots m n`
preserves every old plaquette `Z`-syndrome identically. -/
theorem checkZ_colX_old (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit (m + 1) n → F2}
    (ha : ∀ q, a (colEmb m n q) = 0) (j : Fin m) (k : Fin (n + 1)) :
    (checkZ (m + 1) n *ᵥ colX m n (pushCol m n e + a)) (j.castSucc, k) =
      (checkZ m n *ᵥ e) (j, k) := by
  change hgpHZ (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (j.castSucc, k) ⬝ᵥ
      colX m n (pushCol m n e + a) =
    hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ (j, k) ⬝ᵥ e
  rw [← colZ_inl_old m n j k, colZ_dotProduct_colX, colInitZ, dotProduct_add,
    pushCol_dotProduct_pushCol, pushCol_dotProduct_of_new m n _ ha, add_zero]

/-- **Column-growth `X`-error syndrome transport on new boundary plaquettes** (DKLP §8.3): each
new boundary plaquette `(Fin.last m, k)` reads solely the single-qubit `X`-initialization error on
the newly prepared `|0⟩` qubit `(m + 1, k)`, independent of `e` and of `|+⟩` initialization
errors. -/
theorem checkZ_colX_new (e : RectSpacetime.Qubit m n → F2) (a : RectSpacetime.Qubit (m + 1) n → F2)
    (k : Fin (n + 1)) :
    (checkZ (m + 1) n *ᵥ colX m n (pushCol m n e + a)) (Fin.last m, k) =
      a (.inr (Fin.last (m + 1), k)) := by
  change hgpHZ (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (Fin.last m, k) ⬝ᵥ
      colX m n (pushCol m n e + a) = _
  rw [← colZ_inr_new m n k, colZ_dotProduct_colX, colInitZ, single_dotProduct, one_mul,
    Pi.add_apply,
    pushCol_eq_zero m n e _ (by
      rintro (⟨_, _⟩ | ⟨i, _⟩) h
      · cases h
      · simp only [colEmb, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at h
        omega),
    zero_add]

/-- **Column-growth `Z`-error syndrome transport on interior old sites** (DKLP §8.3). -/
theorem checkX_colZ_old_interior (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit
    (m + 1) n → F2}
    (ha : ∀ q, a (colEmb m n q) = 0) (i : Fin (m + 1)) (hi : i ≠ Fin.last m) (b : Fin n) :
    (checkX (m + 1) n *ᵥ colZ m n (pushCol m n e + a)) (i.castSucc, b) =
      (checkX m n *ᵥ e) (i, b) := by
  change hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (i.castSucc, b) ⬝ᵥ
      colZ m n (pushCol m n e + a) =
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ (i, b) ⬝ᵥ e
  rw [dotProduct_comm, ← colX_inl_old m n i hi b, colZ_dotProduct_colX, dotProduct_comm, colInitX,
    dotProduct_add, pushCol_dotProduct_pushCol, pushCol_dotProduct_of_new m n _ ha, add_zero]

/-- **Column-growth `Z`-error syndrome transport on new boundary sites** (DKLP §8.3). -/
theorem checkX_colZ_new (e : RectSpacetime.Qubit m n → F2) (a : RectSpacetime.Qubit (m + 1) n → F2)
    (b : Fin n) :
    (checkX (m + 1) n *ᵥ colZ m n (pushCol m n e + a)) (Fin.last (m + 1), b) =
      a (.inl (Fin.last m, b)) := by
  change hgpHX (openRepCheck (m + 1))ᵀ (openRepCheck n)ᵀ (Fin.last (m + 1), b) ⬝ᵥ
      colZ m n (pushCol m n e + a) = _
  rw [dotProduct_comm, ← colX_inr_new m n b, colZ_dotProduct_colX, dotProduct_comm, colInitX,
    single_dotProduct, one_mul, Pi.add_apply,
    pushCol_eq_zero m n e _ (by
      rintro (⟨j, _⟩ | ⟨_, _⟩) h
      · simp only [colEmb, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at h
        omega
      · cases h),
    zero_add]

/-- **Column-growth `Z`-error syndrome transport on the former boundary sites** (DKLP §8.3): the
former boundary site syndrome picks up the single-qubit `Z`-init error on `(m, b)`. -/
theorem checkX_colZ_old_last (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit (m + 1) n →
    F2}
    (ha : ∀ q, a (colEmb m n q) = 0) (b : Fin n) :
    (checkX (m + 1) n *ᵥ colZ m n (pushCol m n e + a)) ((Fin.last m).castSucc, b) =
      (checkX m n *ᵥ e) (Fin.last m, b) + a (.inl (Fin.last m, b)) := by
  have hsum : checkX (m + 1) n ((Fin.last m).castSucc, b) =
      colX m n (colInitX m n (.inl (Fin.last m, b))) +
        colX m n (colInitX m n (.inr b)) := by
    rw [colX_inl_last, colX_inr_new]
    funext q; simp only [Pi.add_apply, add_assoc, F2.add_self, add_zero]
  change checkX (m + 1) n ((Fin.last m).castSucc, b) ⬝ᵥ colZ m n (pushCol m n e + a) = _
  rw [hsum, add_dotProduct,
    dotProduct_comm (colX m n (colInitX m n (.inl (Fin.last m, b)))), colZ_dotProduct_colX,
    dotProduct_comm (pushCol m n e + a),
    dotProduct_comm (colX m n (colInitX m n (.inr b))), colZ_dotProduct_colX,
    dotProduct_comm (pushCol m n e + a),
    colInitX, colInitX, dotProduct_add, pushCol_dotProduct_pushCol,
    pushCol_dotProduct_of_new m n _ ha, add_zero, single_dotProduct, one_mul, Pi.add_apply,
    pushCol_eq_zero m n e _ (by
      rintro (⟨j, _⟩ | ⟨_, _⟩) h
      · simp only [colEmb, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at h
        omega
      · cases h),
    zero_add]
  rfl

/-- **Logical `X`-error parity is preserved identically across column growth** (DKLP §8.3), with
zero leakage from fresh-qubit initialization errors. -/
theorem zBar_dotProduct_colX (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit (m + 1) n →
    F2}
    (ha : ∀ q, a (colEmb m n q) = 0) :
    zBar (m + 1) n ⬝ᵥ colX m n (pushCol m n e + a) = zBar m n ⬝ᵥ e := by
  rw [← colZ_pushCol_zBar, colZ_dotProduct_colX, dotProduct_add, pushCol_dotProduct_pushCol,
    pushCol_dotProduct_of_new m n _ ha, add_zero]

/-- **Logical `Z`-error parity is preserved identically across column growth** (DKLP §8.3). -/
theorem xBar_dotProduct_colZ (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit (m + 1) n →
    F2}
    (ha : ∀ q, a (colEmb m n q) = 0) :
    xBar (m + 1) n ⬝ᵥ colZ m n (pushCol m n e + a) = xBar m n ⬝ᵥ e := by
  rw [dotProduct_comm, ← colX_pushCol_xBar, colZ_dotProduct_colX, dotProduct_comm, dotProduct_add,
    pushCol_dotProduct_pushCol, pushCol_dotProduct_of_new m n _ ha, add_zero]

/-- **Row-growth `X`-error syndrome transport on interior old plaquettes** (DKLP §8.3). -/
theorem checkZ_rowX_old_interior (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit m
    (n + 1) → F2}
    (ha : ∀ q, a (rowEmb m n q) = 0) (j : Fin m) (k : Fin (n + 1)) (hk : k ≠ Fin.last n) :
    (checkZ m (n + 1) *ᵥ rowX m n (pushRow m n e + a)) (j, k.castSucc) =
      (checkZ m n *ᵥ e) (j, k) := by
  change hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, k.castSucc) ⬝ᵥ
      rowX m n (pushRow m n e + a) =
    hgpHZ (openRepCheck m)ᵀ (openRepCheck n)ᵀ (j, k) ⬝ᵥ e
  rw [← rowZ_inl_old m n j k hk, rowZ_dotProduct_rowX, rowInitZ, dotProduct_add,
    pushRow_dotProduct_pushRow, pushRow_dotProduct_of_new m n _ ha, add_zero]

/-- **Row-growth `X`-error syndrome transport on new boundary plaquettes** (DKLP §8.3). -/
theorem checkZ_rowX_new (e : RectSpacetime.Qubit m n → F2) (a : RectSpacetime.Qubit m (n + 1) → F2)
    (j : Fin m) :
    (checkZ m (n + 1) *ᵥ rowX m n (pushRow m n e + a)) (j, Fin.last (n + 1)) =
      a (.inl (j, Fin.last n)) := by
  change hgpHZ (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (j, Fin.last (n + 1)) ⬝ᵥ
      rowX m n (pushRow m n e + a) = _
  rw [← rowZ_inr_new m n j, rowZ_dotProduct_rowX, rowInitZ, single_dotProduct, one_mul,
    Pi.add_apply,
    pushRow_eq_zero m n e _ (by
      rintro (⟨_, b⟩ | ⟨_, _⟩) h
      · simp only [rowEmb, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at h
        omega
      · cases h),
    zero_add]

/-- **Row-growth `X`-error syndrome transport on former boundary plaquettes** (DKLP §8.3). -/
theorem checkZ_rowX_old_last (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit m (n + 1) →
    F2}
    (ha : ∀ q, a (rowEmb m n q) = 0) (j : Fin m) :
    (checkZ m (n + 1) *ᵥ rowX m n (pushRow m n e + a)) (j, (Fin.last n).castSucc) =
      (checkZ m n *ᵥ e) (j, Fin.last n) + a (.inl (j, Fin.last n)) := by
  have hsum : checkZ m (n + 1) (j, (Fin.last n).castSucc) =
      rowZ m n (rowInitZ m n (.inl (j, Fin.last n))) +
        rowZ m n (rowInitZ m n (.inr j)) := by
    rw [rowZ_inl_last, rowZ_inr_new]
    funext q; simp only [Pi.add_apply, add_assoc, F2.add_self, add_zero]
  change checkZ m (n + 1) (j, (Fin.last n).castSucc) ⬝ᵥ rowX m n (pushRow m n e + a) = _
  rw [hsum, add_dotProduct, rowZ_dotProduct_rowX, rowZ_dotProduct_rowX, rowInitZ, rowInitZ,
    dotProduct_add, pushRow_dotProduct_pushRow, pushRow_dotProduct_of_new m n _ ha, add_zero,
    single_dotProduct, one_mul, Pi.add_apply,
    pushRow_eq_zero m n e _ (by
      rintro (⟨_, b⟩ | ⟨_, _⟩) h
      · simp only [rowEmb, Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at h
        omega
      · cases h),
    zero_add]
  rfl

/-- **Row-growth `Z`-error syndrome transport on old sites** (DKLP §8.3). -/
theorem checkX_rowZ_old (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit m (n + 1) → F2}
    (ha : ∀ q, a (rowEmb m n q) = 0) (i : Fin (m + 1)) (b : Fin n) :
    (checkX m (n + 1) *ᵥ rowZ m n (pushRow m n e + a)) (i, b.castSucc) =
      (checkX m n *ᵥ e) (i, b) := by
  change hgpHX (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (i, b.castSucc) ⬝ᵥ
      rowZ m n (pushRow m n e + a) =
    hgpHX (openRepCheck m)ᵀ (openRepCheck n)ᵀ (i, b) ⬝ᵥ e
  rw [dotProduct_comm, ← rowX_inl_old m n i b, rowZ_dotProduct_rowX, dotProduct_comm, rowInitX,
    dotProduct_add, pushRow_dotProduct_pushRow, pushRow_dotProduct_of_new m n _ ha, add_zero]

/-- **Row-growth `Z`-error syndrome transport on new boundary sites** (DKLP §8.3). -/
theorem checkX_rowZ_new (e : RectSpacetime.Qubit m n → F2) (a : RectSpacetime.Qubit m (n + 1) → F2)
    (i : Fin (m + 1)) :
    (checkX m (n + 1) *ᵥ rowZ m n (pushRow m n e + a)) (i, Fin.last n) =
      a (.inr (i, Fin.last (n + 1))) := by
  change hgpHX (openRepCheck m)ᵀ (openRepCheck (n + 1))ᵀ (i, Fin.last n) ⬝ᵥ
      rowZ m n (pushRow m n e + a) = _
  rw [dotProduct_comm, ← rowX_inr_new m n i, rowZ_dotProduct_rowX, dotProduct_comm, rowInitX,
    single_dotProduct, one_mul, Pi.add_apply,
    pushRow_eq_zero m n e _ (by
      rintro (⟨_, _⟩ | ⟨_, k⟩) h
      · cases h
      · simp only [rowEmb, Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff, Fin.val_castSucc,
          Fin.val_last] at h
        omega),
    zero_add]

/-- **Logical `X`-error parity is preserved identically across row growth** (DKLP §8.3). -/
theorem zBar_dotProduct_rowX (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit m (n + 1) →
    F2}
    (ha : ∀ q, a (rowEmb m n q) = 0) :
    zBar m (n + 1) ⬝ᵥ rowX m n (pushRow m n e + a) = zBar m n ⬝ᵥ e := by
  rw [← rowZ_pushRow_zBar, rowZ_dotProduct_rowX, dotProduct_add, pushRow_dotProduct_pushRow,
    pushRow_dotProduct_of_new m n _ ha, add_zero]

/-- **Logical `Z`-error parity is preserved identically across row growth** (DKLP §8.3). -/
theorem xBar_dotProduct_rowZ (e : RectSpacetime.Qubit m n → F2) {a : RectSpacetime.Qubit m (n + 1) →
    F2}
    (ha : ∀ q, a (rowEmb m n q) = 0) :
    xBar m (n + 1) ⬝ᵥ rowZ m n (pushRow m n e + a) = xBar m n ⬝ᵥ e := by
  rw [dotProduct_comm, ← rowX_pushRow_xBar, rowZ_dotProduct_rowX, dotProduct_comm, dotProduct_add,
    pushRow_dotProduct_pushRow, pushRow_dotProduct_of_new m n _ ha, add_zero]

end Transport

/-! ### Concrete CNOT-gate fault propagation in `colCnots` and `rowCnots` -/

section GateFaults

variable {m n : ℕ}

/-- The individual controlled-NOT gates of the column growth schedule `colCnots m n`
(DKLP §8.3). -/
inductive ColGate (m n : ℕ) where
  | corner (i : Fin (n + 1))
  | siteLo (b : Fin n)
  | siteHi (b : Fin n)
  deriving DecidableEq

instance : Fintype (ColGate m n) :=
  Fintype.ofEquiv (Fin (n + 1) ⊕ Fin n ⊕ Fin n)
    { toFun := fun
        | .inl i => .corner i
        | .inr (.inl b) => .siteLo b
        | .inr (.inr b) => .siteHi b
      invFun := fun
        | .corner i => .inl i
        | .siteLo b => .inr (.inl b)
        | .siteHi b => .inr (.inr b)
      left_inv := by rintro (i | b | b) <;> rfl
      right_inv := by rintro (i | b | b) <;> rfl }

/-- The `(control, target)` qubit pair of each gate in `colCnots m n`. -/
def colGatePair : ColGate m n → RectSpacetime.Qubit (m + 1) n × RectSpacetime.Qubit (m + 1) n
  | .corner i => (.inr ((Fin.last m).castSucc, i), .inr (Fin.last (m + 1), i))
  | .siteLo b => (.inl (Fin.last m, b), .inr (Fin.last (m + 1), b.castSucc))
  | .siteHi b => (.inl (Fin.last m, b), .inr (Fin.last (m + 1), b.succ))

/-- Position of a gate in the list `colCnots m n`. -/
def colGatePos : ColGate m n → ℕ
  | .corner i => i.val
  | .siteLo b => (n + 1) + b.val
  | .siteHi b => (n + 1) + n + b.val

/-- The remaining suffix of `colCnots m n` strictly after gate `g`. -/
def colGateSuffix (g : ColGate m n) : List (RectSpacetime.Qubit (m + 1) n × RectSpacetime.Qubit
    (m + 1) n) :=
  (colCnots m n).drop (colGatePos g + 1)

theorem colCnots_getElem_colGatePos (g : ColGate m n) :
    (colCnots m n)[colGatePos g]'(by
      cases g with
      | corner i => simp [colCnots, colGatePos]; omega
      | siteLo b => simp [colCnots, colGatePos]; omega
      | siteHi b => simp [colCnots, colGatePos]; omega) = colGatePair g := by
  cases g with
  | corner i =>
    simp only [colCnots, colGatePos, colGatePair]
    rw [List.getElem_append_left (by simp only [List.length_ofFn]; exact i.isLt)]
    simp only [List.getElem_ofFn, Fin.eta]
  | siteLo b =>
    simp only [colCnots, colGatePos, colGatePair]
    rw [List.getElem_append_right (by simp), List.getElem_append_left (by simp)]
    simp
  | siteHi b =>
    simp only [colCnots, colGatePos, colGatePair]
    rw [List.getElem_append_right (by simp; omega), List.getElem_append_right (by simp; omega)]
    simp only [List.getElem_ofFn, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and]
    exact ⟨Fin.ext (by simp; omega), Fin.ext (by simp; omega)⟩

private theorem sum_map_ofFn_drop_eq_zero {α : Type*} {N : ℕ} (f : Fin N → α) (g : α → F2)
    (k : ℕ) (h : ∀ j : Fin N, k ≤ j.val → g (f j) = 0) :
    (((List.ofFn f).drop k).map g).sum = 0 := by
  refine List.sum_eq_zero fun x hx => ?_
  rw [List.mem_map] at hx
  obtain ⟨a, ha, rfl⟩ := hx
  rw [List.mem_iff_getElem] at ha
  obtain ⟨r, hr, rfl⟩ := ha
  simp only [List.length_drop, List.length_ofFn] at hr
  rw [List.getElem_drop, List.getElem_ofFn]
  exact h ⟨k + r, by omega⟩ (by dsimp; omega)

private theorem sum_map_ofFn_eq_zero {α : Type*} {N : ℕ} (f : Fin N → α) (g : α → F2)
    (h : ∀ j : Fin N, g (f j) = 0) : ((List.ofFn f).map g).sum = 0 := by
  simpa using sum_map_ofFn_drop_eq_zero f g 0 (fun j _ => h j)

/-- Exact two-qubit effective `X`-error footprint of a fault after gate `g` of `colCnots m n`
(modulo the single new site `X`-stabilizer for `siteLo b`). -/
def colGateXFootprint : ColGate m n → Finset (RectSpacetime.Qubit (m + 1) n)
  | .corner i => {.inr ((Fin.last m).castSucc, i), .inr (Fin.last (m + 1), i)}
  | .siteLo b => {.inr (Fin.last (m + 1), b.castSucc)}
  | .siteHi b => {.inl (Fin.last m, b), .inr (Fin.last (m + 1), b.succ)}

theorem card_colGateXFootprint_le (g : ColGate m n) : (colGateXFootprint g).card ≤ 2 := by
  cases g with
  | corner i => exact card_le_two
  | siteLo b => simp [colGateXFootprint]
  | siteHi b => exact card_le_two

private theorem colCnots_swap_no_chain :
    ∀ g ∈ (colCnots m n).map Prod.swap, ∀ g' ∈ (colCnots m n).map Prod.swap, g'.2 ≠ g.1 := by
  intro g hg g' hg'
  simp only [colCnots, List.map_append, List.mem_append, List.map_ofFn, List.mem_ofFn,
    Function.comp_def, Prod.swap] at hg hg'
  rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases hg' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

/-- Propagated `X`-error at the end of `colCnots m n` from a two-qubit `X`-fault `(ec, et)`
occurring immediately after gate `g`. -/
def colGatePropX (g : ColGate m n) (ec et : F2) : RectSpacetime.Qubit (m + 1) n → F2 :=
  runAdds ((colGateSuffix g).map Prod.swap)
    (ec • Pi.single (colGatePair g).1 1 + et • Pi.single (colGatePair g).2 1)

private theorem colGateSuffix_drop_eq (g : ColGate m n) (ec et : F2)
    (q : RectSpacetime.Qubit (m + 1) n) :
    colGatePropX g ec et q =
      ((ec • Pi.single (colGatePair g).1 (1 : F2) +
        et • Pi.single (colGatePair g).2 (1 : F2) : RectSpacetime.Qubit (m + 1) n → F2) q) +
      match g with
      | .corner _ => 0
      | .siteHi _ => 0
      | .siteLo b => if q = .inr (Fin.last (m + 1), b.succ) then ec else 0 := by
  have hsub : ∀ p ∈ (colGateSuffix g).map Prod.swap, p ∈ (colCnots m n).map Prod.swap := by
    intro p hp
    rw [colGateSuffix, List.map_drop] at hp
    exact List.mem_of_mem_drop hp
  rw [colGatePropX,
    runAdds_apply _ (fun a ha b hb => colCnots_swap_no_chain a (hsub a ha) b (hsub b hb))]
  congr 1
  let err : RectSpacetime.Qubit (m + 1) n → F2 :=
    ec • Pi.single (colGatePair g).1 (1 : F2) + et • Pi.single (colGatePair g).2 1
  have hcomp : ∀ (L : List (RectSpacetime.Qubit (m + 1) n × RectSpacetime.Qubit (m + 1) n)),
      ((L.map Prod.swap).map fun p => if p.1 = q then err p.2 else 0).sum =
        (L.map fun p => if p.2 = q then err p.1 else 0).sum := by
    intro L; rw [List.map_map]; rfl
  rw [hcomp]
  cases g with
  | corner i =>
    have htail : colGateSuffix (.corner i) =
        (List.ofFn (fun i' : Fin (n + 1) =>
          ((Sum.inr ((Fin.last m).castSucc, i') : RectSpacetime.Qubit (m + 1) n),
            Sum.inr (Fin.last (m + 1), i')))).drop (i.val + 1) ++
        (List.ofFn (fun b' : Fin n =>
          ((Sum.inl (Fin.last m, b') : RectSpacetime.Qubit (m + 1) n),
            Sum.inr (Fin.last (m + 1), b'.castSucc))) ++
        List.ofFn (fun b' : Fin n =>
          ((Sum.inl (Fin.last m, b') : RectSpacetime.Qubit (m + 1) n),
            Sum.inr (Fin.last (m + 1), b'.succ)))) := by
      simp only [colGateSuffix, colGatePos, colCnots]
      rw [List.drop_append]
      have h0 : i.val + 1 - (n + 1) = 0 := by have := i.isLt; omega
      simp [h0]
    rw [htail, List.map_append, List.map_append, List.sum_append, List.sum_append]
    rw [sum_map_ofFn_drop_eq_zero _ _ _ (fun i' hi' => by
      have hne : i' ≠ i := fun h => by subst h; omega
      have hneL : (Fin.last m).castSucc ≠ Fin.last (m + 1) := by simp [Fin.ext_iff]
      split_ifs <;> simp [err, colGatePair, hne, hneL]),
      sum_map_ofFn_eq_zero _ _ (fun b' => by split_ifs <;> simp [err, colGatePair]),
      sum_map_ofFn_eq_zero _ _ (fun b' => by split_ifs <;> simp [err, colGatePair])]
    simp
  | siteHi b =>
    have htail : colGateSuffix (.siteHi b) =
        (List.ofFn (fun b' : Fin n =>
          ((Sum.inl (Fin.last m, b') : RectSpacetime.Qubit (m + 1) n),
            Sum.inr (Fin.last (m + 1), b'.succ)))).drop (b.val + 1) := by
      simp only [colGateSuffix, colGatePos, colCnots]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
        List.length_ofFn, show (n + 1) + n + b.val + 1 - (n + 1) = n + (b.val + 1) by omega,
        List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
        List.length_ofFn, Nat.add_sub_cancel_left]
    rw [htail]
    exact sum_map_ofFn_drop_eq_zero _ _ _ (fun b' hb' => by
      have hne : b' ≠ b := fun h => by subst h; omega
      split_ifs <;> simp [err, colGatePair, hne])
  | siteLo b =>
    have htail : colGateSuffix (.siteLo b) =
        (List.ofFn (fun b' : Fin n =>
          ((Sum.inl (Fin.last m, b') : RectSpacetime.Qubit (m + 1) n),
            Sum.inr (Fin.last (m + 1), b'.castSucc)))).drop (b.val + 1) ++
        List.ofFn (fun b' : Fin n =>
          ((Sum.inl (Fin.last m, b') : RectSpacetime.Qubit (m + 1) n),
            Sum.inr (Fin.last (m + 1), b'.succ))) := by
      simp only [colGateSuffix, colGatePos, colCnots]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
        List.length_ofFn, show (n + 1) + b.val + 1 - (n + 1) = b.val + 1 by omega,
        List.drop_append]
      have h0 : b.val + 1 - n = 0 := by have := b.isLt; omega
      simp [h0]
    rw [htail, List.map_append, List.sum_append]
    rw [sum_map_ofFn_drop_eq_zero _ _ _ (fun b' hb' => by
      have hne : b' ≠ b := fun h => by subst h; omega
      split_ifs <;> simp [err, colGatePair, hne]), zero_add]
    rw [List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ b' : Fin n,
        err (.inl (Fin.last m, b')) = if b' = b then ec else 0 := by
      intro b'
      simp only [err, Pi.add_apply, Pi.smul_apply, smul_eq_mul, colGatePair, Pi.single_apply,
        Sum.inl.injEq, Prod.mk.injEq, true_and, reduceCtorEq, ite_false, mul_zero, add_zero]
      split_ifs <;> simp
    change ∑ b' : Fin n, (if (Sum.inr (Fin.last (m + 1), b'.succ) : RectSpacetime.Qubit (m + 1) n) =
        q then
        err (.inl (Fin.last m, b')) else 0) = _
    simp only [hterm]
    rw [Finset.sum_eq_single b]
    · simp [eq_comm]
    · intro b' _ hb'
      simp [hb']
    · simp

/-- **Every 2-qubit `X`-fault after any gate of `colCnots m n`, propagated through the remainder
of the growth step, is equivalent modulo `(planarCode (m + 1) n).C_X` to an `X`-error supported in
its 2-qubit footprint `colGateXFootprint g`** (DKLP §7 & §8.3). -/
theorem colGatePropX_mod_C_X_supported (g : ColGate m n) (ec et : F2) :
    ∃ s ∈ (planarCode (m + 1) n).C_X,
      ∀ q, q ∉ colGateXFootprint g → (colGatePropX g ec et + s) q = 0 := by
  cases g with
  | corner i =>
    refine ⟨0, Submodule.zero_mem _, fun q hq => ?_⟩
    rw [Pi.add_apply, Pi.zero_apply, add_zero, colGateSuffix_drop_eq, add_zero]
    simp only [colGateXFootprint, mem_insert, mem_singleton, not_or] at hq
    simp [colGatePair, hq.1, hq.2]
  | siteHi b =>
    refine ⟨0, Submodule.zero_mem _, fun q hq => ?_⟩
    rw [Pi.add_apply, Pi.zero_apply, add_zero, colGateSuffix_drop_eq, add_zero]
    simp only [colGateXFootprint, mem_insert, mem_singleton, not_or] at hq
    simp [colGatePair, hq.1, hq.2]
  | siteLo b =>
    refine ⟨ec • checkX (m + 1) n (Fin.last (m + 1), b),
      Submodule.smul_mem _ ec (LinearCode.row_mem_ofGenerator _ (Fin.last (m + 1), b)),
      fun q hq => ?_⟩
    rw [Pi.add_apply, colGateSuffix_drop_eq]
    simp only [colGateXFootprint, mem_singleton] at hq
    rcases q with ⟨j, b'⟩ | ⟨i, k⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, colGatePair, Pi.single_apply,
        reduceCtorEq, ite_false, mul_zero, add_zero, checkX, hX_inl, Sum.inl.injEq, Prod.mk.injEq,
        Fin.val_last]
      by_cases h : j = Fin.last m ∧ b' = b
      · obtain ⟨rfl, rfl⟩ := h
        simp [Fin.val_last, F2.add_self]
      · have h1 : ¬ (b = b' ∧ (m + 1 = j.val ∨ m + 1 = j.val + 1)) := by
          intro ⟨hb, hj⟩
          apply h
          refine ⟨Fin.ext ?_, hb.symm⟩
          have := j.isLt
          simp only [Fin.val_last]
          omega
        simp only [h, ↓reduceIte, h1, mul_zero, add_zero]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, colGatePair, Pi.single_apply,
        reduceCtorEq, ite_false, mul_zero, zero_add, Sum.inr.injEq, Prod.mk.injEq, checkX, hX_inr]
      have hne : ¬ (i = Fin.last (m + 1) ∧ k = b.castSucc) := fun ⟨hi, hk⟩ => hq (by rw [hi, hk])
      simp only [hne, ite_false, mul_zero, zero_add]
      by_cases h2 : i = Fin.last (m + 1) ∧ k = b.succ
      · obtain ⟨rfl, rfl⟩ := h2
        simp [F2.add_self]
      · have h3 : ¬ (Fin.last (m + 1) = i ∧ (k.val = b.val ∨ k.val = b.val + 1)) := by
          intro ⟨hi, hk⟩
          rcases hk with hk | hk
          · exact hne ⟨hi.symm, Fin.ext (by simpa using hk)⟩
          · exact h2 ⟨hi.symm, Fin.ext (by simpa using hk)⟩
        simp [h2, h3]

/-- Every qubit of `planarCode (m + 1) n` lies in the `X`-error footprint of at most `3` gates of
`colCnots m n`. -/
theorem card_colGateXFootprint_mem_le (q : RectSpacetime.Qubit (m + 1) n) :
    #(univ.filter fun g : ColGate m n => q ∈ colGateXFootprint g) ≤ 3 := by
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · have hsub : (univ.filter fun g : ColGate m n => .inl (j, b) ∈ colGateXFootprint g) ⊆
        {.siteHi b} := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      cases g with
      | corner i' => simp [colGateXFootprint] at hg
      | siteLo b' => simp [colGateXFootprint] at hg
      | siteHi b' =>
        simp only [colGateXFootprint, mem_insert, mem_singleton, Sum.inl.injEq, Prod.mk.injEq,
          reduceCtorEq, or_false] at hg
        simp [hg.2]
    exact (card_le_card hsub).trans (by simp)
  · let S : Finset (ColGate m n) :=
      {.corner k} ∪ (if h : k.val < n then {.siteLo ⟨k.val, h⟩} else ∅) ∪
        (if h : 0 < k.val then {.siteHi ⟨k.val - 1, by omega⟩} else ∅)
    have hsub : (univ.filter fun g : ColGate m n => .inr (i, k) ∈ colGateXFootprint g) ⊆ S := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      cases g with
      | corner i' =>
        simp only [colGateXFootprint, mem_insert, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hg
        have hk : i' = k := by rcases hg with ⟨_, h⟩ | ⟨_, h⟩ <;> exact h.symm
        subst hk; simp [S]
      | siteLo b' =>
        simp only [colGateXFootprint, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hg
        have hkv : k.val = b'.val := congrArg Fin.val hg.2
        have hb'lt := b'.isLt
        have hlt : k.val < n := by omega
        have hb : b' = ⟨k.val, hlt⟩ := Fin.ext (by dsimp; omega)
        simp [S, hlt, hb]
      | siteHi b' =>
        simp only [colGateXFootprint, mem_insert, mem_singleton, reduceCtorEq, false_or,
          Sum.inr.injEq, Prod.mk.injEq] at hg
        have hkv : k.val = b'.val + 1 := congrArg Fin.val hg.2
        have hb'lt := b'.isLt
        have hpos : 0 < k.val := by omega
        have hb : b' = ⟨k.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [S, hpos, hb]
    refine (card_le_card hsub).trans ?_
    refine (card_union_le _ _).trans ?_
    have hA : (#({.corner k} ∪ (if h : k.val < n then {.siteLo ⟨k.val, h⟩} else ∅) :
        Finset (ColGate m n))) ≤ 2 := by
      refine (card_union_le _ _).trans ?_
      split_ifs <;> simp
    have hB : (#(if h : 0 < k.val then {.siteHi ⟨k.val - 1, by omega⟩} else ∅ :
        Finset (ColGate m n))) ≤ 1 := by
      split_ifs <;> simp
    omega

/-- The individual controlled-NOT gates of the row growth schedule `rowCnots m n` (DKLP §8.3). -/
inductive RowGate (m n : ℕ) where
  | corner (i : Fin (m + 1))
  | plaqLo (j : Fin m)
  | plaqHi (j : Fin m)
  deriving DecidableEq

instance : Fintype (RowGate m n) :=
  Fintype.ofEquiv (Fin (m + 1) ⊕ Fin m ⊕ Fin m)
    { toFun := fun
        | .inl i => .corner i
        | .inr (.inl j) => .plaqLo j
        | .inr (.inr j) => .plaqHi j
      invFun := fun
        | .corner i => .inl i
        | .plaqLo j => .inr (.inl j)
        | .plaqHi j => .inr (.inr j)
      left_inv := by rintro (i | j | j) <;> rfl
      right_inv := by rintro (i | j | j) <;> rfl }

/-- The `(control, target)` qubit pair of each gate in `rowCnots m n`. -/
def rowGatePair : RowGate m n → RectSpacetime.Qubit m (n + 1) × RectSpacetime.Qubit m (n + 1)
  | .corner i => (.inr (i, Fin.last (n + 1)), .inr (i, (Fin.last n).castSucc))
  | .plaqLo j => (.inr (j.castSucc, Fin.last (n + 1)), .inl (j, Fin.last n))
  | .plaqHi j => (.inr (j.succ, Fin.last (n + 1)), .inl (j, Fin.last n))

/-- Position of a gate in the list `rowCnots m n`. -/
def rowGatePos : RowGate m n → ℕ
  | .corner i => i.val
  | .plaqLo j => (m + 1) + j.val
  | .plaqHi j => (m + 1) + m + j.val

/-- The remaining suffix of `rowCnots m n` strictly after gate `g`. -/
def rowGateSuffix (g : RowGate m n) : List (RectSpacetime.Qubit m (n + 1) × RectSpacetime.Qubit m
    (n + 1)) :=
  (rowCnots m n).drop (rowGatePos g + 1)

/-- Exact two-qubit effective `X`-error footprint of a fault after gate `g` of `rowCnots m n`
(modulo the single new site `X`-stabilizer for `corner i` and `plaqLo j`). -/
def rowGateXFootprint : RowGate m n → Finset (RectSpacetime.Qubit m (n + 1))
  | .corner i => {.inr (i, (Fin.last n).castSucc)}
  | .plaqLo j => {.inr (j.castSucc, (Fin.last n).castSucc), .inl (j, Fin.last n)}
  | .plaqHi j => {.inr (j.succ, Fin.last (n + 1)), .inl (j, Fin.last n)}

theorem card_rowGateXFootprint_le (g : RowGate m n) : (rowGateXFootprint g).card ≤ 2 := by
  cases g with
  | corner i => simp [rowGateXFootprint]
  | plaqLo j => exact card_le_two
  | plaqHi j => exact card_le_two

private theorem rowCnots_swap_no_chain :
    ∀ g ∈ (rowCnots m n).map Prod.swap, ∀ g' ∈ (rowCnots m n).map Prod.swap, g'.2 ≠ g.1 := by
  intro g hg g' hg'
  simp only [rowCnots, List.map_append, List.mem_append, List.map_ofFn, List.mem_ofFn,
    Function.comp_def, Prod.swap] at hg hg'
  rcases hg with ⟨a, rfl⟩ | ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
    rcases hg' with ⟨b, rfl⟩ | ⟨b, rfl⟩ | ⟨b, rfl⟩ <;> simp [Fin.ext_iff]

/-- Propagated `X`-error at the end of `rowCnots m n` from a two-qubit `X`-fault `(ec, et)`
occurring immediately after gate `g`. -/
def rowGatePropX (g : RowGate m n) (ec et : F2) : RectSpacetime.Qubit m (n + 1) → F2 :=
  runAdds ((rowGateSuffix g).map Prod.swap)
    (ec • Pi.single (rowGatePair g).1 1 + et • Pi.single (rowGatePair g).2 1)

private theorem rowGatePropX_apply (g : RowGate m n) (ec et : F2)
    (q : RectSpacetime.Qubit m (n + 1)) :
    rowGatePropX g ec et q =
      ((ec • Pi.single (rowGatePair g).1 (1 : F2) +
        et • Pi.single (rowGatePair g).2 (1 : F2) : RectSpacetime.Qubit m (n + 1) → F2) q) +
      match g with
      | .corner i =>
          (if h : i.val < m then
            if q = .inl (⟨i.val, h⟩, Fin.last n) then ec else 0 else 0) +
          (if h : 0 < i.val then
            if q = .inl (⟨i.val - 1, by omega⟩, Fin.last n) then ec else 0 else 0)
      | .plaqLo j =>
          if h : 0 < j.val then
            if q = .inl (⟨j.val - 1, by omega⟩, Fin.last n) then ec else 0 else 0
      | .plaqHi _ => 0 := by
  have hsub : ∀ p ∈ (rowGateSuffix g).map Prod.swap, p ∈ (rowCnots m n).map Prod.swap := by
    intro p hp
    rw [rowGateSuffix, List.map_drop] at hp
    exact List.mem_of_mem_drop hp
  rw [rowGatePropX,
    runAdds_apply _ (fun a ha b hb => rowCnots_swap_no_chain a (hsub a ha) b (hsub b hb))]
  congr 1
  let err : RectSpacetime.Qubit m (n + 1) → F2 :=
    ec • Pi.single (rowGatePair g).1 (1 : F2) + et • Pi.single (rowGatePair g).2 1
  have hcomp : ∀ (L : List (RectSpacetime.Qubit m (n + 1) × RectSpacetime.Qubit m (n + 1))),
      ((L.map Prod.swap).map fun p => if p.1 = q then err p.2 else 0).sum =
        (L.map fun p => if p.2 = q then err p.1 else 0).sum := by
    intro L; rw [List.map_map]; rfl
  rw [hcomp]
  cases g with
  | plaqHi j =>
    have htail : rowGateSuffix (.plaqHi j) =
        (List.ofFn (fun j' : Fin m =>
          ((Sum.inr (j'.succ, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)),
            Sum.inl (j', Fin.last n)))).drop (j.val + 1) := by
      simp only [rowGateSuffix, rowGatePos, rowCnots]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
        List.length_ofFn, show (m + 1) + m + j.val + 1 - (m + 1) = m + (j.val + 1) by omega,
        List.drop_append, List.drop_eq_nil_of_le (by simp), List.nil_append,
        List.length_ofFn, Nat.add_sub_cancel_left]
    rw [htail]
    exact sum_map_ofFn_drop_eq_zero _ _ _ (fun j' hj' => by
      have hne : j'.succ ≠ j.succ := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      split_ifs <;> simp [err, rowGatePair, hne])
  | plaqLo j =>
    have htail : rowGateSuffix (.plaqLo j) =
        (List.ofFn (fun j' : Fin m =>
          ((Sum.inr (j'.castSucc, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)),
            Sum.inl (j', Fin.last n)))).drop (j.val + 1) ++
        List.ofFn (fun j' : Fin m =>
          ((Sum.inr (j'.succ, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)),
            Sum.inl (j', Fin.last n))) := by
      simp only [rowGateSuffix, rowGatePos, rowCnots]
      rw [List.drop_append, List.drop_eq_nil_of_le (by simp; omega), List.nil_append,
        List.length_ofFn, show (m + 1) + j.val + 1 - (m + 1) = j.val + 1 by omega,
        List.drop_append]
      have h0 : j.val + 1 - m = 0 := by have := j.isLt; omega
      simp [h0]
    rw [htail, List.map_append, List.sum_append]
    rw [sum_map_ofFn_drop_eq_zero _ _ _ (fun j' hj' => by
      have hne : j'.castSucc ≠ j.castSucc := fun h => by
        have := congrArg Fin.val h; simp at this; omega
      split_ifs <;> simp [err, rowGatePair, hne]), zero_add]
    rw [List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ j' : Fin m,
        err (.inr (j'.succ, Fin.last (n + 1))) = if j'.succ = j.castSucc then ec else 0 := by
      intro j'
      simp only [err, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowGatePair, Pi.single_apply,
        Sum.inr.injEq, Prod.mk.injEq, and_true, reduceCtorEq, ite_false, mul_zero, add_zero]
      split_ifs <;> simp
    change ∑ j' : Fin m, (if (Sum.inl (j', Fin.last n) : RectSpacetime.Qubit m (n + 1)) = q then
        err (.inr (j'.succ, Fin.last (n + 1))) else 0) = _
    simp only [hterm]
    by_cases hj : 0 < j.val
    · rw [dite_eq_left hj, Finset.sum_eq_single ⟨j.val - 1, by have := j.isLt; omega⟩]
      · have heq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m).succ = j.castSucc :=
          Fin.ext (by simp; omega)
        simp [heq, eq_comm]
      · intro j' _ hj'
        have hne : j'.succ ≠ j.castSucc := by
          intro h; apply hj'; exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
        simp [hne]
      · simp
    · rw [dite_eq_right hj]
      refine Finset.sum_eq_zero fun j' _ => ?_
      have hne : j'.succ ≠ j.castSucc := by
        intro h; have := congrArg Fin.val h; simp at this; omega
      simp [hne]
  | corner i =>
    have htail : rowGateSuffix (.corner i) =
        (List.ofFn (fun i' : Fin (m + 1) =>
          ((Sum.inr (i', Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)),
            Sum.inr (i', (Fin.last n).castSucc)))).drop (i.val + 1) ++
        (List.ofFn (fun j' : Fin m =>
          ((Sum.inr (j'.castSucc, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)),
            Sum.inl (j', Fin.last n))) ++
        List.ofFn (fun j' : Fin m =>
          ((Sum.inr (j'.succ, Fin.last (n + 1)) : RectSpacetime.Qubit m (n + 1)),
            Sum.inl (j', Fin.last n)))) := by
      simp only [rowGateSuffix, rowGatePos, rowCnots]
      rw [List.drop_append]
      have h0 : i.val + 1 - (m + 1) = 0 := by have := i.isLt; omega
      simp [h0]
    rw [htail, List.map_append, List.map_append, List.sum_append, List.sum_append]
    rw [sum_map_ofFn_drop_eq_zero _ _ _ (fun i' hi' => by
      have hne : i' ≠ i := fun h => by subst h; omega
      have hneL : Fin.last (n + 1) ≠ (Fin.last n).castSucc := by simp [Fin.ext_iff]
      split_ifs <;> simp [err, rowGatePair, hne, hneL]), zero_add]
    rw [List.map_ofFn, List.sum_ofFn, List.map_ofFn, List.sum_ofFn]
    have hterm : ∀ i' : Fin (m + 1),
        err (.inr (i', Fin.last (n + 1))) = if i' = i then ec else 0 := by
      intro i'
      have hneL : Fin.last (n + 1) ≠ (Fin.last n).castSucc := by simp [Fin.ext_iff]
      simp only [err, Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowGatePair, Pi.single_apply,
        Sum.inr.injEq, Prod.mk.injEq, and_true, hneL, and_false, ite_false, mul_zero, add_zero]
      split_ifs <;> simp
    change (∑ j' : Fin m, (if (Sum.inl (j', Fin.last n) : RectSpacetime.Qubit m (n + 1)) = q then
        err (.inr (j'.castSucc, Fin.last (n + 1))) else 0)) +
      (∑ j' : Fin m, (if (Sum.inl (j', Fin.last n) : RectSpacetime.Qubit m (n + 1)) = q then
        err (.inr (j'.succ, Fin.last (n + 1))) else 0)) = _
    simp only [hterm]
    congr 1
    · by_cases hi : i.val < m
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.val, hi⟩]
        · have heq : (⟨i.val, hi⟩ : Fin m).castSucc = i := Fin.ext rfl
          simp [heq, eq_comm]
        · intro j' _ hj'
          have hne : j'.castSucc ≠ i := by
            intro h; apply hj'; exact Fin.ext (by have := congrArg Fin.val h; simpa using this)
          simp [hne]
        · simp
      · rw [dite_eq_right hi]
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne : j'.castSucc ≠ i := by
          intro h; have h1 : j'.val = i.val := congrArg Fin.val h; have := j'.isLt; omega
        simp [hne]
    · by_cases hi : 0 < i.val
      · rw [dite_eq_left hi, Finset.sum_eq_single ⟨i.val - 1, by have := i.isLt; omega⟩]
        · have heq : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m).succ = i :=
            Fin.ext (by simp; omega)
          simp [heq, eq_comm]
        · intro j' _ hj'
          have hne : j'.succ ≠ i := by
            intro h; apply hj'
            exact Fin.ext (by have := congrArg Fin.val h; dsimp at this ⊢; omega)
          simp [hne]
        · simp
      · rw [dite_eq_right hi]
        refine Finset.sum_eq_zero fun j' _ => ?_
        have hne : j'.succ ≠ i := by
          intro h; have := congrArg Fin.val h; simp at this; omega
        simp [hne]

/-- **Every 2-qubit `X`-fault after any gate of `rowCnots m n`, propagated through the remainder
of the growth step, is equivalent modulo `(planarCode m (n + 1)).C_X` to an `X`-error supported in
its 2-qubit footprint `rowGateXFootprint g`** (DKLP §7 & §8.3). -/
theorem rowGatePropX_mod_C_X_supported (g : RowGate m n) (ec et : F2) :
    ∃ s ∈ (planarCode m (n + 1)).C_X,
      ∀ q, q ∉ rowGateXFootprint g → (rowGatePropX g ec et + s) q = 0 := by
  cases g with
  | plaqHi j =>
    refine ⟨0, Submodule.zero_mem _, fun q hq => ?_⟩
    rw [Pi.add_apply, Pi.zero_apply, add_zero, rowGatePropX_apply, add_zero]
    simp only [rowGateXFootprint, mem_insert, mem_singleton, not_or] at hq
    simp [rowGatePair, hq.1, hq.2]
  | corner i =>
    refine ⟨ec • checkX m (n + 1) (i, Fin.last n),
      Submodule.smul_mem _ ec (LinearCode.row_mem_ofGenerator _ (i, Fin.last n)), fun q hq => ?_⟩
    rw [Pi.add_apply, rowGatePropX_apply]
    dsimp only
    simp only [rowGateXFootprint, mem_singleton] at hq
    rcases q with ⟨j, b⟩ | ⟨i', k⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowGatePair, Pi.single_apply,
        reduceCtorEq, ite_false, mul_zero, add_zero, zero_add, checkX, hX_inl]
      by_cases hb : b = Fin.last n
      · subst hb
        by_cases h1 : i.val = j.val
        · have hjlt := j.isLt
          have hlt : i.val < m := by omega
          have hj1 : (⟨i.val, hlt⟩ : Fin m) = j := Fin.ext h1
          have h2 : ¬ (0 < i.val ∧ (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m) = j) := by
            intro ⟨_, he⟩; have := congrArg Fin.val he; simp at this; omega
          rw [dite_eq_left hlt, ite_eq_left (by rw [hj1])]
          by_cases hp : 0 < i.val
          · rw [dite_eq_left hp, ite_eq_right (fun he => h2 ⟨hp, by cases he; rfl⟩)]
            simp [h1, F2.add_self]
          · rw [dite_eq_right hp]
            simp [h1, F2.add_self]
        · by_cases h2 : i.val = j.val + 1
          · have hp : 0 < i.val := by omega
            have hj2 : (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m) = j :=
              Fin.ext (by simp; omega)
            have h1' : ∀ h : i.val < m, (⟨i.val, h⟩ : Fin m) ≠ j := fun _ he =>
              h1 (congrArg Fin.val he)
            rw [dite_eq_left hp, ite_eq_left (by rw [hj2])]
            by_cases hlt : i.val < m
            · rw [dite_eq_left hlt, ite_eq_right (fun he => h1' hlt (by cases he; rfl))]
              simp [h2, F2.add_self]
            · rw [dite_eq_right hlt]
              simp [h2, F2.add_self]
          · have h1' : ∀ h : i.val < m, (⟨i.val, h⟩ : Fin m) ≠ j := fun _ he =>
              h1 (congrArg Fin.val he)
            have h2' : ∀ h : 0 < i.val, (⟨i.val - 1, by have := i.isLt; omega⟩ : Fin m) ≠ j :=
              fun _ he => by have := congrArg Fin.val he; simp at this; omega
            have hA : (if h : i.val < m then
                if (Sum.inl (j, Fin.last n) : RectSpacetime.Qubit m (n + 1)) = .inl
                    (⟨i.val, h⟩, Fin.last n)
                then ec else 0 else 0) = 0 := by
              by_cases hlt : i.val < m
              · rw [dite_eq_left hlt, ite_eq_right (fun he => h1' hlt (by cases he; rfl))]
              · rw [dite_eq_right hlt]
            have hB : (if h : 0 < i.val then
                if (Sum.inl (j, Fin.last n) : RectSpacetime.Qubit m (n + 1)) =
                  .inl (⟨i.val - 1, by omega⟩, Fin.last n)
                then ec else 0 else 0) = 0 := by
              by_cases hp : 0 < i.val
              · rw [dite_eq_left hp, ite_eq_right (fun he => h2' hp (by cases he; rfl))]
              · rw [dite_eq_right hp]
            rw [hA, hB]
            simp [h1, h2]
      · simp [Ne.symm hb, hb]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowGatePair, Pi.single_apply,
        reduceCtorEq, ite_false, Sum.inr.injEq, Prod.mk.injEq, checkX, hX_inr, Fin.val_last]
      have hne : ¬ (i' = i ∧ k = (Fin.last n).castSucc) := fun ⟨hi', hk⟩ => hq (by rw [hi', hk])
      simp only [hne, ite_false, mul_zero, add_zero]
      by_cases h2 : i' = i ∧ k = Fin.last (n + 1)
      · obtain ⟨rfl, rfl⟩ := h2
        simp [Fin.val_last, F2.add_self]
      · have h3 : ¬ (i = i' ∧ (k.val = n ∨ k.val = n + 1)) := by
          intro ⟨hi, hk⟩
          rcases hk with hk | hk
          · exact hne ⟨hi.symm, Fin.ext (by simpa using hk)⟩
          · exact h2 ⟨hi.symm, Fin.ext (by simpa using hk)⟩
        simp only [h2, ↓reduceIte, h3, mul_zero, add_zero, dite_eq_ite, ite_self]
  | plaqLo j =>
    refine ⟨ec • checkX m (n + 1) (j.castSucc, Fin.last n),
      Submodule.smul_mem _ ec (LinearCode.row_mem_ofGenerator _ (j.castSucc, Fin.last n)),
      fun q hq => ?_⟩
    rw [Pi.add_apply, rowGatePropX_apply]
    dsimp only
    simp only [rowGateXFootprint, mem_insert, mem_singleton, not_or] at hq
    rcases q with ⟨j', b⟩ | ⟨i', k⟩
    · have hne : ¬ (j' = j ∧ b = Fin.last n) := fun ⟨hj', hb⟩ => hq.2 (by rw [hj', hb])
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowGatePair, Pi.single_apply,
        reduceCtorEq, ite_false, mul_zero, zero_add, Sum.inl.injEq, Prod.mk.injEq, hne,
        checkX, hX_inl]
      by_cases hb : b = Fin.last n
      · subst hb
        by_cases hj' : j.val = j'.val + 1
        · have hp : 0 < j.val := by omega
          have heq : (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m) = j' :=
            Fin.ext (by simp; omega)
          rw [dite_eq_left hp, ite_eq_left (⟨heq.symm, rfl⟩)]
          simp [hj', F2.add_self]
        · have h1 : j.val ≠ j'.val := fun h => hne ⟨Fin.ext h.symm, rfl⟩
          have h2 : ∀ h : 0 < j.val,
              (⟨j.val - 1, by have := j.isLt; omega⟩ : Fin m) ≠ j' := fun _ he => by
            have := congrArg Fin.val he; simp at this; omega
          have hB : (if h : 0 < j.val then
              if j' = ⟨j.val - 1, by omega⟩ ∧ Fin.last n = Fin.last n
              then ec else 0 else 0) = 0 := by
            by_cases hp : 0 < j.val
            · rw [dite_eq_left hp, ite_eq_right (fun ⟨he, _⟩ => h2 hp he.symm)]
            · rw [dite_eq_right hp]
          rw [hB]
          simp [Fin.val_castSucc, h1, hj']
      · simp [Ne.symm hb, hb]
    · have hne : ¬ (i' = j.castSucc ∧ k = (Fin.last n).castSucc) := fun ⟨hi, hk⟩ =>
        hq.1 (by rw [hi, hk])
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, rowGatePair, Pi.single_apply,
        reduceCtorEq, ite_false, mul_zero, add_zero, Sum.inr.injEq, Prod.mk.injEq, checkX, hX_inr,
        Fin.val_last]
      by_cases h2 : i' = j.castSucc ∧ k = Fin.last (n + 1)
      · obtain ⟨rfl, rfl⟩ := h2
        simp [Fin.val_last, F2.add_self]
      · have h3 : ¬ (j.castSucc = i' ∧ (k.val = n ∨ k.val = n + 1)) := by
          intro ⟨hi, hk⟩
          rcases hk with hk | hk
          · exact hne ⟨hi.symm, Fin.ext (by simpa using hk)⟩
          · exact h2 ⟨hi.symm, Fin.ext (by simpa using hk)⟩
        simp only [h2, ↓reduceIte, h3, mul_zero, add_zero, dite_eq_ite, ite_self]

/-- Every qubit of `planarCode m (n + 1)` lies in the `X`-error footprint of at most `2` gates of
`rowCnots m n`. -/
theorem card_rowGateXFootprint_mem_le (q : RectSpacetime.Qubit m (n + 1)) :
    #(univ.filter fun g : RowGate m n => q ∈ rowGateXFootprint g) ≤ 2 := by
  rcases q with ⟨j, b⟩ | ⟨i, k⟩
  · have hsub : (univ.filter fun g : RowGate m n => .inl (j, b) ∈ rowGateXFootprint g) ⊆
        {.plaqLo j, .plaqHi j} := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      cases g with
      | corner i' => simp [rowGateXFootprint] at hg
      | plaqLo j' =>
        simp only [rowGateXFootprint, mem_insert, mem_singleton, reduceCtorEq, false_or,
          Sum.inl.injEq, Prod.mk.injEq] at hg
        simp [hg.1]
      | plaqHi j' =>
        simp only [rowGateXFootprint, mem_insert, mem_singleton, reduceCtorEq, false_or,
          Sum.inl.injEq, Prod.mk.injEq] at hg
        simp [hg.1]
    exact (card_le_card hsub).trans card_le_two
  · let S : Finset (RowGate m n) :=
      if k = (Fin.last n).castSucc then
        {.corner i} ∪ (if h : i.val < m then {.plaqLo ⟨i.val, h⟩} else ∅)
      else if h : 0 < i.val then {.plaqHi ⟨i.val - 1, by omega⟩} else ∅
    have hsub : (univ.filter fun g : RowGate m n => .inr (i, k) ∈ rowGateXFootprint g) ⊆ S := by
      intro g hg
      simp only [mem_filter, mem_univ, true_and] at hg
      cases g with
      | corner i' =>
        simp only [rowGateXFootprint, mem_singleton, Sum.inr.injEq, Prod.mk.injEq] at hg
        obtain ⟨rfl, rfl⟩ := hg
        simp [S]
      | plaqLo j' =>
        simp only [rowGateXFootprint, mem_insert, mem_singleton, reduceCtorEq, or_false,
          Sum.inr.injEq, Prod.mk.injEq] at hg
        have hiv : i.val = j'.val := congrArg Fin.val hg.1
        have hj'lt := j'.isLt
        have hlt : i.val < m := by omega
        have hj : j' = ⟨i.val, hlt⟩ := Fin.ext (by dsimp; omega)
        simp [S, hg.2, hlt, hj]
      | plaqHi j' =>
        simp only [rowGateXFootprint, mem_insert, mem_singleton, reduceCtorEq, or_false,
          Sum.inr.injEq, Prod.mk.injEq] at hg
        have hne : k ≠ (Fin.last n).castSucc := by rw [hg.2]; simp [Fin.ext_iff]
        have hiv : i.val = j'.val + 1 := congrArg Fin.val hg.1
        have hj'lt := j'.isLt
        have hpos : 0 < i.val := by omega
        have hj : j' = ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        simp [S, hne, hpos, hj]
    refine (card_le_card hsub).trans ?_
    dsimp only [S]
    split_ifs
    · refine (card_union_le _ _).trans (by simp)
    · simp
    · simp
    · simp

end GateFaults

/-! ### Deriving `SurfaceComputation.IsNoisyGrowthSector 4` from the concrete CNOT schedule -/

section ConcreteSector

/-- Specification of the growth CNOT step (if any) feeding into a spacetime round (DKLP §8.3):
either idle, a column step `colCnots m n` (producing a patch with `m + 2` columns and `n + 1`
rows), or a row step `rowCnots m n` (producing a patch with `m + 1` columns and `n + 2` rows). -/
inductive StepSpec where
  | idle
  | col (m n : ℕ)
  | row (m n : ℕ)
  deriving DecidableEq

/-- The concrete CNOT gate locations of a step specification. -/
def StepGate : StepSpec → Type
  | .idle => Empty
  | .col m n => ColGate m n
  | .row m n => RowGate m n

instance (spec : StepSpec) : DecidableEq (StepGate spec) := by
  cases spec <;> dsimp [StepGate] <;> infer_instance

instance (spec : StepSpec) : Fintype (StepGate spec) := by
  cases spec <;> dsimp [StepGate] <;> infer_instance

/-- Consistency between the step specification `spec t` and the layer dimensions `(Lt t, Wt t)`. -/
def StepSpec.Matches (Lt Wt : ℕ → ℕ) (t : ℕ) : StepSpec → Prop
  | .idle => True
  | .col m n => Lt t = m + 2 ∧ Wt t = n + 1
  | .row m n => Lt t = m + 1 ∧ Wt t = n + 2

/-- Concrete physical fault locations of a scheduled growth sector: each active spacetime link
carries its own storage/readout fault location, and each round `t` carries the actual CNOT gates
of `colCnots` / `rowCnots` specified by `spec t`. -/
abbrev GrowthPhysLoc (L W T : ℕ) (Lt Wt : ℕ → ℕ) (spec : Fin T → StepSpec) : Type :=
  GrowSpacetime.Loc L W T Lt Wt ⊕ (Σ t : Fin T, StepGate (spec t))

/-- Whether concrete CNOT gate `g` of round `t` acts on spacetime link `s` through its effective
two-qubit `X`-error footprint (`colGateXFootprint` / `rowGateXFootprint`). -/
def gateHitsLink {L W T : ℕ} {Lt Wt : ℕ → ℕ} {spec : Fin T → StepSpec}
    (hspec : ∀ t : Fin T, (spec t).Matches Lt Wt t.val)
    (t : Fin T) (g : StepGate (spec t)) (s : GrowSpacetime.Loc L W T Lt Wt) : Prop := by
  have hm := hspec t
  cases h : spec t with
  | idle =>
    rw [h] at g; exact Empty.elim g
  | col m n =>
    rw [h] at g hm
    obtain ⟨hLt, hWt⟩ := hm
    exact match s.val with
      | .inl (t', i, j) =>
          t' = t ∧
            ∃ (hi : i.val < m + 2) (hj : j.val < n + 1),
              (.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit
                  (m + 1) n) ∈ colGateXFootprint g
      | .inr (.inl (t', i, j)) =>
          t' = t ∧
            ∃ (hi : i.val < m + 1) (hj : j.val < n),
              (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit
                  (m + 1) n) ∈ colGateXFootprint g
      | .inr (.inr _) => False
  | row m n =>
    rw [h] at g hm
    obtain ⟨hLt, hWt⟩ := hm
    exact match s.val with
      | .inl (t', i, j) =>
          t' = t ∧
            ∃ (hi : i.val < m + 1) (hj : j.val < n + 2),
              (.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit m
                  (n + 1)) ∈ rowGateXFootprint g
      | .inr (.inl (t', i, j)) =>
          t' = t ∧
            ∃ (hi : i.val < m) (hj : j.val < n + 1),
              (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit m
                  (n + 1)) ∈ rowGateXFootprint g
      | .inr (.inr _) => False

/-- Equivalent non-dependent predicate on `(spec, g, s.val)` for clean equational rewriting. -/
def gateHitsLinkAux {L W T : ℕ}
    (t : Fin T) : (sp : StepSpec) → StepGate sp → RectSpacetime.Loc L W T → Prop
  | .idle, g, _ => Empty.elim g
  | .col m n, g, .inl (t', i, j) =>
      t' = t ∧ ∃ (hi : i.val < m + 2) (hj : j.val < n + 1),
        (.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit (m + 1) n) ∈ colGateXFootprint g
  | .col m n, g, .inr (.inl (t', i, j)) =>
      t' = t ∧ ∃ (hi : i.val < m + 1) (hj : j.val < n),
        (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit (m + 1) n) ∈ colGateXFootprint g
  | .col _ _, _, .inr (.inr _) => False
  | .row m n, g, .inl (t', i, j) =>
      t' = t ∧ ∃ (hi : i.val < m + 1) (hj : j.val < n + 2),
        (.inr (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit m (n + 1)) ∈ rowGateXFootprint g
  | .row m n, g, .inr (.inl (t', i, j)) =>
      t' = t ∧ ∃ (hi : i.val < m) (hj : j.val < n + 1),
        (.inl (⟨i.val, hi⟩, ⟨j.val, hj⟩) : RectSpacetime.Qubit m (n + 1)) ∈ rowGateXFootprint g
  | .row _ _, _, .inr (.inr _) => False

/-- The round index of a spacetime location for arbitrary rectangle dimensions `(L, W)`. -/
def locRound {L W T : ℕ} : RectSpacetime.Loc L W T → Fin T
  | .inl (t, _, _) => t
  | .inr (.inl (t, _, _)) => t
  | .inr (.inr (t, _, _)) => t

/-- The concrete physical source locations feeding link `s`: its own storage/readout location
together with every CNOT gate of its round whose effective `X`-error footprint contains the link's
qubit (DKLP §7 & §8.3). -/
noncomputable def concreteSrc {L W T : ℕ} {Lt Wt : ℕ → ℕ} (spec : Fin T → StepSpec)
    (s : GrowSpacetime.Loc L W T Lt Wt) : Finset (GrowthPhysLoc L W T Lt Wt spec) := by
  classical
  exact insert (.inl s)
    ((univ.filter fun p : Σ t : Fin T, StepGate (spec t) =>
      gateHitsLinkAux p.1 (spec p.1) p.2 s.val).map
      ⟨Sum.inr, Sum.inr_injective⟩)

private theorem gateHitsLinkAux_round {L W T : ℕ}
    {t : Fin T} {sp : StepSpec} {g : StepGate sp} {l : RectSpacetime.Loc L W T}
    (h : gateHitsLinkAux t sp g l) : locRound l = t := by
  cases sp with
  | idle => exact Empty.elim g
  | col m n =>
    rcases l with ⟨t', _, _⟩ | ⟨t', _, _⟩ | ⟨t', _, _⟩ <;>
      simp only [gateHitsLinkAux, locRound] at h ⊢
    · exact h.1
    · exact h.1
  | row m n =>
    rcases l with ⟨t', _, _⟩ | ⟨t', _, _⟩ | ⟨t', _, _⟩ <;>
      simp only [gateHitsLinkAux, locRound] at h ⊢
    · exact h.1
    · exact h.1

/-- Every link has at most `4` physical sources (`1` storage/readout + at most `3` CNOT gates). -/
theorem card_concreteSrc_le_four {L W T : ℕ} {Lt Wt : ℕ → ℕ} {spec : Fin T → StepSpec}
    (hspec : ∀ t : Fin T, (spec t).Matches Lt Wt t.val)
    (s : GrowSpacetime.Loc L W T Lt Wt) :
    (concreteSrc spec s).card ≤ 4 := by
  classical
  unfold concreteSrc
  refine (card_insert_le _ _).trans ?_
  rw [card_map]
  suffices h : #(univ.filter fun p : Σ t : Fin T, StepGate (spec t) =>
      gateHitsLinkAux p.1 (spec p.1) p.2 s.val) ≤ 3 by omega
  rcases s with ⟨l, hl⟩
  let t₀ := locRound l
  have hround : ∀ p : Σ t : Fin T, StepGate (spec t),
      gateHitsLinkAux p.1 (spec p.1) p.2 l → p.1 = t₀ :=
    fun p hp => (gateHitsLinkAux_round hp).symm
  have hsub : (univ.filter fun p : Σ t : Fin T, StepGate (spec t) =>
      gateHitsLinkAux p.1 (spec p.1) p.2 l) ⊆
      (univ.filter fun g : StepGate (spec t₀) => gateHitsLinkAux t₀ (spec t₀) g l).image
        (fun g => ⟨t₀, g⟩) := by
    intro ⟨t, g⟩ hp
    simp only [mem_filter, mem_univ, true_and] at hp
    have ht : t = t₀ := hround ⟨t, g⟩ hp
    subst ht
    exact mem_image.mpr ⟨g, mem_filter.mpr ⟨mem_univ _, hp⟩, rfl⟩
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  have hm := hspec t₀
  revert hm
  generalize spec t₀ = sp
  intro hm
  cases sp with
  | idle =>
    have hemp : (univ.filter fun g : StepGate .idle => gateHitsLinkAux t₀ .idle g l) = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro g _; exact Empty.elim g
    simp [hemp]
  | col m n =>
    obtain ⟨hLt, hWt⟩ := hm
    rcases l with ⟨t', i, j⟩ | ⟨t', i, j⟩ | ⟨t', i, j⟩
    · dsimp only [StepGate]
      simp only [t₀, locRound] at hLt hWt
      simp only [GrowSpacetime.Active, hLt, hWt] at hl
      let q : RectSpacetime.Qubit (m + 1) n := .inr (⟨i.val, hl.1⟩, ⟨j.val, hl.2⟩)
      have hq : (univ.filter fun g : ColGate m n =>
          gateHitsLinkAux t₀ (.col m n) g (.inl (t', i, j))) ⊆
          univ.filter fun g : ColGate m n => q ∈ colGateXFootprint g := by
        intro g hg
        rw [mem_filter] at hg ⊢
        obtain ⟨_, _, _, _, hmem⟩ := hg
        exact ⟨mem_univ _, hmem⟩
      exact (card_le_card hq).trans (card_colGateXFootprint_mem_le q)
    · dsimp only [StepGate]
      simp only [t₀, locRound] at hLt hWt
      simp only [GrowSpacetime.Active, hLt, hWt] at hl
      let q : RectSpacetime.Qubit (m + 1) n := .inl (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
      have hq : (univ.filter fun g : ColGate m n =>
          gateHitsLinkAux t₀ (.col m n) g (.inr (.inl (t', i, j)))) ⊆
          univ.filter fun g : ColGate m n => q ∈ colGateXFootprint g := by
        intro g hg
        rw [mem_filter] at hg ⊢
        obtain ⟨_, _, _, _, hmem⟩ := hg
        exact ⟨mem_univ _, hmem⟩
      exact (card_le_card hq).trans (card_colGateXFootprint_mem_le q)
    · exact (card_le_card (t := ∅) fun _ hg => by rw [mem_filter] at hg; exact hg.2.elim).trans
        (by simp)
  | row m n =>
    obtain ⟨hLt, hWt⟩ := hm
    rcases l with ⟨t', i, j⟩ | ⟨t', i, j⟩ | ⟨t', i, j⟩
    · dsimp only [StepGate]
      simp only [t₀, locRound] at hLt hWt
      simp only [GrowSpacetime.Active, hLt, hWt] at hl
      let q : RectSpacetime.Qubit m (n + 1) := .inr (⟨i.val, hl.1⟩, ⟨j.val, hl.2⟩)
      have hq : (univ.filter fun g : RowGate m n =>
          gateHitsLinkAux t₀ (.row m n) g (.inl (t', i, j))) ⊆
          univ.filter fun g : RowGate m n => q ∈ rowGateXFootprint g := by
        intro g hg
        rw [mem_filter] at hg ⊢
        obtain ⟨_, _, _, _, hmem⟩ := hg
        exact ⟨mem_univ _, hmem⟩
      exact (card_le_card hq).trans ((card_rowGateXFootprint_mem_le q).trans (by omega))
    · dsimp only [StepGate]
      simp only [t₀, locRound] at hLt hWt
      simp only [GrowSpacetime.Active, hLt, hWt] at hl
      let q : RectSpacetime.Qubit m (n + 1) := .inl (⟨i.val, by omega⟩, ⟨j.val, by omega⟩)
      have hq : (univ.filter fun g : RowGate m n =>
          gateHitsLinkAux t₀ (.row m n) g (.inr (.inl (t', i, j)))) ⊆
          univ.filter fun g : RowGate m n => q ∈ rowGateXFootprint g := by
        intro g hg
        rw [mem_filter] at hg ⊢
        obtain ⟨_, _, _, _, hmem⟩ := hg
        exact ⟨mem_univ _, hmem⟩
      exact (card_le_card hq).trans ((card_rowGateXFootprint_mem_le q).trans (by omega))
    · exact (card_le_card (t := ∅) fun _ hg => by rw [mem_filter] at hg; exact hg.2.elim).trans
        (by simp)

/-- Every physical location (storage/readout or CNOT gate) is a source of at most `2` spacetime
links (DKLP §7 & §8.3). -/
theorem card_concreteSrc_mult_le_two {L W T : ℕ} {Lt Wt : ℕ → ℕ} {spec : Fin T → StepSpec}
    (l : GrowthPhysLoc L W T Lt Wt spec) :
    #(univ.filter fun s : GrowSpacetime.Loc L W T Lt Wt => l ∈ concreteSrc spec s) ≤ 2 := by
  classical
  rcases l with s₀ | ⟨t, g⟩
  · have hsub : (univ.filter fun s => (.inl s₀ : GrowthPhysLoc L W T Lt Wt spec) ∈
        concreteSrc spec s) ⊆ {s₀} := by
      intro s hs
      simp only [mem_filter, mem_univ, true_and, concreteSrc, mem_insert, mem_map,
        Function.Embedding.coeFn_mk, Sum.inl.injEq, reduceCtorEq, and_false, exists_false,
        or_false] at hs
      simp [hs]
    exact (card_le_card hsub).trans (by simp)
  · have hfilt : (univ.filter fun s : GrowSpacetime.Loc L W T Lt Wt =>
        (.inr ⟨t, g⟩ : GrowthPhysLoc L W T Lt Wt spec) ∈ concreteSrc spec s) =
        univ.filter fun s => gateHitsLinkAux t (spec t) g s.val := by
      ext s
      simp [concreteSrc]
    rw [hfilt]
    clear hfilt
    generalize spec t = sp at g
    cases sp with
    | idle => exact Empty.elim g
    | col m n =>
      let qOf : GrowSpacetime.Loc L W T Lt Wt → Option (RectSpacetime.Qubit (m + 1) n) := fun s =>
        match s.val with
        | .inl (_, i, j) =>
            if h : i.val < m + 2 ∧ j.val < n + 1 then some (.inr (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
            else none
        | .inr (.inl (_, i, j)) =>
            if h : i.val < m + 1 ∧ j.val < n then some (.inl (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
            else none
        | .inr (.inr _) => none
      let S := univ.filter fun s : GrowSpacetime.Loc L W T Lt Wt =>
        gateHitsLinkAux t (.col m n) g s.val
      have hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, qOf s₁ = qOf s₂ → s₁ = s₂ := by
        intro s₁ hs₁ s₂ hs₂ heq
        simp only [S, mem_filter, mem_univ, true_and] at hs₁ hs₂
        rcases s₁ with ⟨l₁, hl₁⟩; rcases s₂ with ⟨l₂, hl₂⟩
        rcases l₁ with ⟨t₁, i₁, j₁⟩ | ⟨t₁, i₁, j₁⟩ | ⟨t₁, i₁, j₁⟩ <;>
          rcases l₂ with ⟨t₂, i₂, j₂⟩ | ⟨t₂, i₂, j₂⟩ | ⟨t₂, i₂, j₂⟩ <;>
          simp only [gateHitsLinkAux] at hs₁ hs₂
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          simp only [qOf, hi₁, hj₁, hi₂, hj₂, and_self, ↓reduceDIte, Option.some.injEq,
            Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          have hi : i₁ = i₂ := Fin.ext heq.1
          have hj : j₁ = j₂ := Fin.ext heq.2
          subst hi; subst hj; rfl
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          dsimp only [qOf] at heq
          rw [dite_eq_left ⟨hi₁, hj₁⟩, dite_eq_left ⟨hi₂, hj₂⟩] at heq
          exact absurd (Option.some.inj heq) (by simp)
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          dsimp only [qOf] at heq
          rw [dite_eq_left ⟨hi₁, hj₁⟩, dite_eq_left ⟨hi₂, hj₂⟩] at heq
          exact absurd (Option.some.inj heq) (by simp)
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          simp only [qOf, hi₁, hj₁, hi₂, hj₂, and_self, ↓reduceDIte, Option.some.injEq,
            Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          have hi : i₁ = i₂ := Fin.ext heq.1
          have hj : j₁ = j₂ := Fin.ext heq.2
          subst hi; subst hj; rfl
      have himg : S.image qOf ⊆ (colGateXFootprint g).image some := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        simp only [S, mem_filter, mem_univ, true_and] at hs
        rcases s with ⟨l, hl⟩
        rcases l with ⟨t', i, j⟩ | ⟨t', i, j⟩ | ⟨t', i, j⟩ <;> simp only [gateHitsLinkAux] at hs
        · obtain ⟨_, hi, hj, hmem⟩ := hs
          exact mem_image.mpr ⟨_, hmem, by dsimp only [qOf]; rw [dite_eq_left ⟨hi, hj⟩]⟩
        · obtain ⟨_, hi, hj, hmem⟩ := hs
          exact mem_image.mpr ⟨_, hmem, by dsimp only [qOf]; rw [dite_eq_left ⟨hi, hj⟩]⟩
      have hcard : S.card = (S.image qOf).card := (card_image_of_injOn hinj).symm
      exact hcard ▸ (card_le_card himg).trans (card_image_le.trans (card_colGateXFootprint_le g))
    | row m n =>
      let qOf : GrowSpacetime.Loc L W T Lt Wt → Option (RectSpacetime.Qubit m (n + 1)) := fun s =>
        match s.val with
        | .inl (_, i, j) =>
            if h : i.val < m + 1 ∧ j.val < n + 2 then some (.inr (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
            else none
        | .inr (.inl (_, i, j)) =>
            if h : i.val < m ∧ j.val < n + 1 then some (.inl (⟨i.val, h.1⟩, ⟨j.val, h.2⟩))
            else none
        | .inr (.inr _) => none
      let S := univ.filter fun s : GrowSpacetime.Loc L W T Lt Wt =>
        gateHitsLinkAux t (.row m n) g s.val
      have hinj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, qOf s₁ = qOf s₂ → s₁ = s₂ := by
        intro s₁ hs₁ s₂ hs₂ heq
        simp only [S, mem_filter, mem_univ, true_and] at hs₁ hs₂
        rcases s₁ with ⟨l₁, hl₁⟩; rcases s₂ with ⟨l₂, hl₂⟩
        rcases l₁ with ⟨t₁, i₁, j₁⟩ | ⟨t₁, i₁, j₁⟩ | ⟨t₁, i₁, j₁⟩ <;>
          rcases l₂ with ⟨t₂, i₂, j₂⟩ | ⟨t₂, i₂, j₂⟩ | ⟨t₂, i₂, j₂⟩ <;>
          simp only [gateHitsLinkAux] at hs₁ hs₂
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          simp only [qOf, hi₁, hj₁, hi₂, hj₂, and_self, ↓reduceDIte, Option.some.injEq,
            Sum.inr.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          have hi : i₁ = i₂ := Fin.ext heq.1
          have hj : j₁ = j₂ := Fin.ext heq.2
          subst hi; subst hj; rfl
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          dsimp only [qOf] at heq
          rw [dite_eq_left ⟨hi₁, hj₁⟩, dite_eq_left ⟨hi₂, hj₂⟩] at heq
          exact absurd (Option.some.inj heq) (by simp)
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          dsimp only [qOf] at heq
          rw [dite_eq_left ⟨hi₁, hj₁⟩, dite_eq_left ⟨hi₂, hj₂⟩] at heq
          exact absurd (Option.some.inj heq) (by simp)
        · obtain ⟨rfl, hi₁, hj₁, _⟩ := hs₁; obtain ⟨rfl, hi₂, hj₂, _⟩ := hs₂
          simp only [qOf, hi₁, hj₁, hi₂, hj₂, and_self, ↓reduceDIte, Option.some.injEq,
            Sum.inl.injEq, Prod.mk.injEq, Fin.ext_iff] at heq
          have hi : i₁ = i₂ := Fin.ext heq.1
          have hj : j₁ = j₂ := Fin.ext heq.2
          subst hi; subst hj; rfl
      have himg : S.image qOf ⊆ (rowGateXFootprint g).image some := by
        intro x hx
        obtain ⟨s, hs, rfl⟩ := mem_image.mp hx
        simp only [S, mem_filter, mem_univ, true_and] at hs
        rcases s with ⟨l, hl⟩
        rcases l with ⟨t', i, j⟩ | ⟨t', i, j⟩ | ⟨t', i, j⟩ <;> simp only [gateHitsLinkAux] at hs
        · obtain ⟨_, hi, hj, hmem⟩ := hs
          exact mem_image.mpr ⟨_, hmem, by dsimp only [qOf]; rw [dite_eq_left ⟨hi, hj⟩]⟩
        · obtain ⟨_, hi, hj, hmem⟩ := hs
          exact mem_image.mpr ⟨_, hmem, by dsimp only [qOf]; rw [dite_eq_left ⟨hi, hj⟩]⟩
      have hcard : S.card = (S.image qOf).card := (card_image_of_injOn hinj).symm
      exact hcard ▸ (card_le_card himg).trans (card_image_le.trans (card_rowGateXFootprint_le g))

/-- **Concrete `IsNoisyGrowthSector 4` derived from the `colCnots` / `rowCnots` CNOT schedule**
(DKLP §7 & §8.3): given any embedding `emb` of the concrete physical locations (spacetime storage
and readout locations together with the actual CNOT gates of `colCnots` and `rowCnots`) into a
global fault-location type `Loc`, any minimum-weight decoder on the growing spacetime graph whose
flipped links are explained by faults at their concrete storage/readout or CNOT-gate sources
satisfies `SurfaceComputation.IsNoisyGrowthSector 4` with no assumed source-count hypotheses. -/
theorem isNoisyGrowthSector_of_schedule {Loc Ω : Type*} [DecidableEq Loc]
    {path : Ω → Finset Loc} {R : Finset Loc} {E : Ω → Prop}
    {d L W T : ℕ} {Lt Wt : ℕ → ℕ} {spec : Fin T → StepSpec}
    (hdL : ∀ t, t ≤ T → d ≤ Lt t) (hL : L ≤ d + 1) (hW : W ≤ d + 1) (hT : T ≤ d)
    (hspec : ∀ t : Fin T, (spec t).Matches Lt Wt t.val)
    (emb : GrowthPhysLoc L W T Lt Wt spec ↪ Loc)
    (hR : ∀ l, emb l ∈ R)
    (dec : Finset (GrowSpacetime.Loc L W T Lt Wt) → Finset (GrowSpacetime.Loc L W T Lt Wt))
    (loc : Ω → Finset (GrowSpacetime.Loc L W T Lt Wt))
    (hloc : ∀ ω, ∀ s ∈ loc ω, ∃ l ∈ concreteSrc spec s, emb l ∈ path ω)
    (hsyn : ∀ F, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ G) →
      (dec F).card ≤ G.card)
    (hE : ∀ ω, E ω →
      crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0) :
    SurfaceComputation.IsNoisyGrowthSector 4 path R E d := by
  classical
  refine ⟨L, W, T, Lt, Wt, hdL, hL, hW, hT,
    fun s => (concreteSrc spec s).map emb, dec, loc, ?_, ?_, ?_, ?_, hsyn, hmin, hE⟩
  · intro s
    rw [card_map]
    exact card_concreteSrc_le_four hspec s
  · intro l
    by_cases hl : ∃ l₀, emb l₀ = l
    · obtain ⟨l₀, rfl⟩ := hl
      have heq : (univ.filter fun s => emb l₀ ∈ (concreteSrc spec s).map emb) =
          (univ.filter fun s => l₀ ∈ concreteSrc spec s) := by
        ext s; simp
      rw [heq]
      exact card_concreteSrc_mult_le_two l₀
    · have hemp : (univ.filter fun s => l ∈ (concreteSrc spec s).map emb) = ∅ := by
        rw [filter_eq_empty_iff]
        intro s _ hmem
        obtain ⟨l₀, _, hEq⟩ := mem_map.mp hmem
        exact hl ⟨l₀, hEq⟩
      rw [hemp]
      simp
  · intro s l hl
    obtain ⟨l₀, _, rfl⟩ := mem_map.mp hl
    exact hR l₀
  · intro ω s hs
    obtain ⟨l₀, hl₀, hpath⟩ := hloc ω s hs
    exact ⟨emb l₀, mem_map.mpr ⟨l₀, hl₀, rfl⟩, hpath⟩

/-- **Circuit-level witnessed failure bound derived directly from the `colCnots` / `rowCnots` CNOT
schedule** (DKLP §5.2–§5.3, §7, §8.3): under local stochastic noise of rate `p` with
`10 √(4 √p) < 1`, failure of the concrete growth sector is witnessed with weight
`walkBound (12 d³) 5 d (4 √p)`. -/
theorem witnessed_of_schedule {Loc Ω : Type*}
    {path : Ω → Finset Loc} {R : Finset Loc} {E : Ω → Prop}
    {d L W T : ℕ} {Lt Wt : ℕ → ℕ} {spec : Fin T → StepSpec} {p : ℝ}
    (hd : 1 ≤ d) (hp : 0 ≤ p) (hp1 : p ≤ 1)
    (hr : 5 * (2 * Real.sqrt ((4 : ℕ) * p ^ ((2 : ℕ) : ℝ)⁻¹)) < 1)
    (hdL : ∀ t, t ≤ T → d ≤ Lt t) (hL : L ≤ d + 1) (hW : W ≤ d + 1) (hT : T ≤ d)
    (hspec : ∀ t : Fin T, (spec t).Matches Lt Wt t.val)
    (emb : GrowthPhysLoc L W T Lt Wt spec ↪ Loc)
    (hR : ∀ l, emb l ∈ R)
    (dec : Finset (GrowSpacetime.Loc L W T Lt Wt) → Finset (GrowSpacetime.Loc L W T Lt Wt))
    (loc : Ω → Finset (GrowSpacetime.Loc L W T Lt Wt))
    (hloc : ∀ ω, ∀ s ∈ loc ω, ∃ l ∈ concreteSrc spec s, emb l ∈ path ω)
    (hsyn : ∀ F, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ dec F))
    (hmin : ∀ F G, IsRelClosed (GrowSpacetime.ends Lt Wt) (GrowSpacetime.bd Lt) (F ∆ G) →
      (dec F).card ≤ G.card)
    (hE : ∀ ω, E ω →
      crossing (GrowSpacetime.ends Lt Wt) RectSpacetime.col 0 (loc ω ∆ dec (loc ω)) ≠ 0) :
    SurfaceComputation.Witnessed path (fun _ => p) R E
      (SurfaceComputation.walkBound (12 * (d : ℝ) ^ 3) 5 d ((4 : ℕ) * p ^ ((2 : ℕ) : ℝ)⁻¹)) := by
  classical
  exact (isNoisyGrowthSector_of_schedule hdL hL hW hT hspec emb hR dec loc hloc hsyn hmin
    hE).witnessed hd hp hp1 hr

end ConcreteSector

end PlanarGrowth
