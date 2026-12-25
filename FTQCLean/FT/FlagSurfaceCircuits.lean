/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagSurface

/-!
# Two-ancilla flagged circuits for the rotated surface code

Every check of `rotatedSurfaceCode m` acts inside a `2 × 2` block of the qubit grid. The flagged
circuit `rotCircuit m j` runs over the four qubits of that block in reading order, with the
check's Pauli on its own qubits and the identity on the others (the boundary checks of weight two
get two trivial gates). Checks `j < (2 m + 2) m` are the `X`-checks and the next `(2 m + 2) m` the
`Z`-checks.

## Main statements

* `PauliFrame.RotatedSurfaceFlag.span_pauli`: the measured Paulis generate the stabilizer.
* `PauliFrame.RotatedSurfaceFlag.flagShorEC_isFTEC`: **flag error correction of the rotated
  surface code of distance `2 m + 1` for `m` faults with two ancillas per check** (ECRP and
  ECCP), with blocks of `(m + 1)²` rounds and at most `m + 1` blocks; no hypothesis remains.
-/

open Finset Matrix

namespace PauliFrame

/-! ### Transport of a vector supported on the gate qubits -/

section Restrict

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
theorem sum_filter_pos_eq {pos : κ → ι} (hinj : Function.Injective pos) (v : ι → F2)
    (hv : ∀ q, v q ≠ 0 → ∃ k, pos k = q) (q : ι) :
    ∑ k ∈ univ.filter (fun k => pos k = q), v (pos k) = v q := by
  by_cases h : ∃ k, pos k = q
  · obtain ⟨k₀, rfl⟩ := h
    rw [Finset.sum_eq_single_of_mem (s := univ.filter fun k => pos k = pos k₀)
      (f := fun k => v (pos k)) k₀ (Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)]
    intro k hk hne
    exact absurd (hinj (Finset.mem_filter.1 hk).2) hne
  · rw [Finset.filter_eq_empty_iff.2 fun k _ hk => h ⟨k, hk⟩, Finset.sum_empty]
    by_contra hq
    exact h (hv q (Ne.symm hq))

omit [Fintype ι] in
/-- Transporting the restriction of an `X`-type vector to the gate qubits gives it back when its
support is on the gate qubits. -/
theorem push_mk_comp_x {pos : κ → ι} (hinj : Function.Injective pos) (v : ι → F2)
    (hv : ∀ q, v q ≠ 0 → ∃ k, pos k = q) :
    push pos (Symp.mk (v ∘ pos) 0) = Symp.mk v 0 := by
  apply Symp.ext_xz <;> funext q
  · rw [x_push]
    exact sum_filter_pos_eq hinj v hv q
  · rw [z_push]
    simp

omit [Fintype ι] in
theorem push_mk_comp_z {pos : κ → ι} (hinj : Function.Injective pos) (v : ι → F2)
    (hv : ∀ q, v q ≠ 0 → ∃ k, pos k = q) :
    push pos (Symp.mk 0 (v ∘ pos)) = Symp.mk 0 v := by
  apply Symp.ext_xz <;> funext q
  · rw [x_push]
    simp
  · rw [z_push]
    exact sum_filter_pos_eq hinj v hv q

end Restrict

/-! ### Generators of a CSS code given by check matrices -/

section Span

variable {ι : Type*} [Fintype ι] {ρX ρZ : Type*} [Fintype ρX] [Fintype ρZ]

omit [Fintype ι] in
theorem mk_mem_span_of_mem_span {S : Set (Symp ι F2)} {rows : Set (ι → F2)}
    (f : (ι → F2) → Symp ι F2) (hf0 : f 0 = 0) (hfa : ∀ u u', f (u + u') = f u + f u')
    (hfs : ∀ (c : F2) u, f (c • u) = c • f u) (hrows : ∀ u ∈ rows, f u ∈ S) {u : ι → F2}
    (hu : u ∈ Submodule.span F2 rows) : f u ∈ Submodule.span F2 S := by
  induction hu using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span (hrows x hx)
  | zero => rw [hf0]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [hfa]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx => rw [hfs]; exact Submodule.smul_mem _ c hx

/-- A set of Paulis in the stabilizer space of a CSS code given by check matrices that contains
the `X`-type rows of `HX` and the `Z`-type rows of `HZ` generates the stabilizer space. -/
theorem span_eq_hat_ofCheck (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2) (h : HX * HZᵀ = 0)
    (S : Set (Symp ι F2)) (hS : S ⊆ (CSSCode.ofCheck HX HZ h).toStabCode.hat)
    (hSX : ∀ k, Symp.mk (HX.row k) 0 ∈ S) (hSZ : ∀ k, Symp.mk 0 (HZ.row k) ∈ S) :
    Submodule.span F2 S = (CSSCode.ofCheck HX HZ h).toStabCode.hat := by
  refine le_antisymm (Submodule.span_le.2 hS) fun v hv => ?_
  rw [CSSCode.mem_hat_toStabCode, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z] at hv
  have h1 : Symp.mk (Symp.x v) 0 ∈ Submodule.span F2 S :=
    mk_mem_span_of_mem_span (rows := Set.range HX.row) (fun u => Symp.mk u 0) Symp.mk_zero
      (fun u u' => by rw [Symp.mk_add, add_zero]) (fun c u => by rw [Symp.smul_mk, smul_zero])
      (by rintro u ⟨k, rfl⟩; exact hSX k) hv.1
  have h2 : Symp.mk 0 (Symp.z v) ∈ Submodule.span F2 S :=
    mk_mem_span_of_mem_span (rows := Set.range HZ.row) (fun u => Symp.mk 0 u) Symp.mk_zero
      (fun u u' => by rw [Symp.mk_add, add_zero]) (fun c u => by rw [Symp.smul_mk, smul_zero])
      (by rintro u ⟨k, rfl⟩; exact hSZ k) hv.2
  have hv' : v = Symp.mk (Symp.x v) 0 + Symp.mk 0 (Symp.z v) := by
    rw [Symp.mk_add, add_zero, zero_add, Symp.mk_x_z]
  rw [hv']
  exact Submodule.add_mem _ h1 h2

end Span

/-! ### The circuits -/

namespace RotatedSurfaceFlag

variable (m : ℕ) [NeZero m]

/-- The number of `X`-checks (and of `Z`-checks). -/
def nX : ℕ := (2 * m + 2) * m

theorem m_pos : 0 < m := NeZero.pos m

/-- The check with index `n` within its type. -/
def checkOf (n : ℕ) : Fin (2 * m + 2) × Fin m :=
  (⟨n / m % (2 * m + 2), Nat.mod_lt _ (by omega)⟩, ⟨n % m, Nat.mod_lt _ (m_pos m)⟩)

/-- The first row of the block of the `X`-check `(a, j)`. -/
def xRow0 (k : Fin (2 * m + 2) × Fin m) : ℕ := min (k.1.val - 1) (2 * m - 1)

/-- The first column of the block of the `X`-check `(a, j)`. -/
def xCol0 (k : Fin (2 * m + 2) × Fin m) : ℕ := 2 * k.2.val + (k.1.val + 1) % 2

/-- The qubits of the block of the `X`-check `k`, in reading order. -/
def xPos (k : Fin (2 * m + 2) × Fin m) (i : Fin 4) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨xRow0 m k + i.val / 2, by have := m_pos m; unfold xRow0; omega⟩,
    ⟨xCol0 m k + i.val % 2, by
      have := m_pos m; have := k.2.isLt; unfold xCol0; omega⟩)

/-- The first row of the block of the `Z`-check `(b, i)`. -/
def zRow0 (k : Fin (2 * m + 2) × Fin m) : ℕ :=
  2 * m - 1 - (2 * k.2.val + (k.1.val + 1) % 2)

/-- The first column of the block of the `Z`-check `(b, i)`. -/
def zCol0 (k : Fin (2 * m + 2) × Fin m) : ℕ := min (k.1.val - 1) (2 * m - 1)

/-- The qubits of the block of the `Z`-check `k`, in reading order. -/
def zPos (k : Fin (2 * m + 2) × Fin m) (i : Fin 4) : Fin (2 * m + 1) × Fin (2 * m + 1) :=
  (⟨zRow0 m k + i.val / 2, by have := m_pos m; unfold zRow0; omega⟩,
    ⟨zCol0 m k + i.val % 2, by have := m_pos m; unfold zCol0; omega⟩)

theorem xPos_injective (k : Fin (2 * m + 2) × Fin m) : Function.Injective (xPos m k) := by
  intro i i' h
  simp only [xPos, Prod.mk.injEq, Fin.mk.injEq] at h
  ext
  omega

theorem zPos_injective (k : Fin (2 * m + 2) × Fin m) : Function.Injective (zPos m k) := by
  intro i i' h
  simp only [zPos, Prod.mk.injEq, Fin.mk.injEq] at h
  ext
  omega

/-- The flagged circuit of the `X`-check `k`. -/
def xCircuit (k : Fin (2 * m + 2) × Fin m) : FlagCircuit (Fin (2 * m + 1) × Fin (2 * m + 1)) 4 where
  pos := xPos m k
  pos_injective := xPos_injective m k
  ctrl := Symp.mk ((rotHX m).row k ∘ xPos m k) 0

/-- The flagged circuit of the `Z`-check `k`. -/
def zCircuit (k : Fin (2 * m + 2) × Fin m) : FlagCircuit (Fin (2 * m + 1) × Fin (2 * m + 1)) 4 where
  pos := zPos m k
  pos_injective := zPos_injective m k
  ctrl := Symp.mk 0 ((rotHZ m).row k ∘ zPos m k)

/-- The flagged circuit of check `j`: the `X`-checks first, then the `Z`-checks. -/
def circuit (j : ℕ) : FlagCircuit (Fin (2 * m + 1) × Fin (2 * m + 1)) 4 :=
  if j < nX m then xCircuit m (checkOf m j) else zCircuit m (checkOf m (j - nX m))

theorem xCheck_support (k : Fin (2 * m + 2) × Fin m) (q : Fin (2 * m + 1) × Fin (2 * m + 1))
    (hq : (rotHX m).row k q ≠ 0) : ∃ i, xPos m k i = q := by
  obtain ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ := k
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := q
  have hm := m_pos m
  simp only [Matrix.row, rotHX_apply, rotXRowInd, rotXColInd] at hq
  split_ifs at hq with h1 h2
  · clear hq
    refine ⟨⟨2 * (r - min (a - 1) (2 * m - 1)) + (c - (2 * j + (a + 1) % 2)), by omega⟩, ?_⟩
    simp only [xPos, xRow0, xCol0, Prod.mk.injEq, Fin.mk.injEq]
    omega
  all_goals simp at hq

theorem zCheck_support (k : Fin (2 * m + 2) × Fin m) (q : Fin (2 * m + 1) × Fin (2 * m + 1))
    (hq : (rotHZ m).row k q ≠ 0) : ∃ i, zPos m k i = q := by
  obtain ⟨⟨b, hb⟩, ⟨j, hj⟩⟩ := k
  obtain ⟨⟨r, hr⟩, ⟨c, hc⟩⟩ := q
  have hm := m_pos m
  simp only [Matrix.row, rotHZ_apply, rotXRowInd, rotXColInd, Fin.val_rev] at hq
  split_ifs at hq with h1 h2
  · clear hq
    refine ⟨⟨2 * (r - (2 * m - 1 - (2 * j + (b + 1) % 2))) + (c - min (b - 1) (2 * m - 1)),
      by omega⟩, ?_⟩
    simp only [zPos, zRow0, zCol0, Prod.mk.injEq, Fin.mk.injEq]
    omega
  all_goals simp at hq

theorem pauli_xCircuit (k : Fin (2 * m + 2) × Fin m) :
    (xCircuit m k).pauli = Symp.mk ((rotHX m).row k) 0 :=
  push_mk_comp_x (xPos_injective m k) _ (xCheck_support m k)

theorem pauli_zCircuit (k : Fin (2 * m + 2) × Fin m) :
    (zCircuit m k).pauli = Symp.mk 0 ((rotHZ m).row k) :=
  push_mk_comp_z (zPos_injective m k) _ (zCheck_support m k)

theorem checkOf_eq (k : Fin (2 * m + 2) × Fin m) : checkOf m (k.1.val * m + k.2.val) = k := by
  obtain ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ := k
  have hm := m_pos m
  have hdiv : (a * m + j) / m = a := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hj, zero_add]
  have hmod : (a * m + j) % m = j := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  simp only [checkOf, hdiv, hmod, Nat.mod_eq_of_lt ha]

omit [NeZero m] in
theorem index_lt (k : Fin (2 * m + 2) × Fin m) : k.1.val * m + k.2.val < nX m := by
  obtain ⟨⟨a, ha⟩, ⟨j, hj⟩⟩ := k
  calc a * m + j < a * m + m := by omega
    _ = (a + 1) * m := by ring
    _ ≤ (2 * m + 2) * m := Nat.mul_le_mul_right _ (by omega)

/-- **The measured Paulis generate the stabilizer of the rotated surface code.** -/
theorem span_pauli :
    Submodule.span F2 (Set.range fun j : Fin (2 * nX m) => (circuit m j).pauli) =
      (rotatedSurfaceCode m).toStabCode.hat := by
  refine span_eq_hat_ofCheck (rotHX m) (rotHZ m) (rotHX_mul_rotHZ_transpose m) _ ?_ ?_ ?_
  · rintro _ ⟨j, rfl⟩
    change (circuit m j).pauli ∈ (rotatedSurfaceCode m).toStabCode.hat
    rw [CSSCode.mem_hat_toStabCode]
    unfold circuit
    split_ifs
    · rw [pauli_xCircuit, Symp.x_mk, Symp.z_mk]
      exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
    · rw [pauli_zCircuit, Symp.x_mk, Symp.z_mk]
      exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩
  · intro k
    have hk := index_lt m k
    refine ⟨⟨k.1.val * m + k.2.val, by omega⟩, ?_⟩
    change (circuit m (k.1.val * m + k.2.val)).pauli = _
    simp only [circuit, hk, ↓reduceIte, checkOf_eq, pauli_xCircuit]
  · intro k
    have hk := index_lt m k
    refine ⟨⟨nX m + (k.1.val * m + k.2.val), by omega⟩, ?_⟩
    change (circuit m (nX m + (k.1.val * m + k.2.val))).pauli = _
    have hn : ¬ nX m + (k.1.val * m + k.2.val) < nX m := by omega
    simp only [circuit, hn, ↓reduceIte, Nat.add_sub_cancel_left, checkOf_eq, pauli_zCircuit]

theorem card_rows_le (j : ℕ) :
    ((univ.image (circuit m j).pos).image Prod.fst).card ≤ 2 := by
  rw [Finset.image_image]
  unfold circuit
  split_ifs
  · refine le_trans (Finset.card_le_card (t := {(xPos m (checkOf m j) 0).1,
      (xPos m (checkOf m j) 2).1}) ?_) Finset.card_le_two
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    change (xPos m _ i).1 = (xPos m _ 0).1 ∨ (xPos m _ i).1 = (xPos m _ 2).1
    simp only [xPos, Fin.mk.injEq]
    omega
  · refine le_trans (Finset.card_le_card (t := {(zPos m (checkOf m (j - nX m)) 0).1,
      (zPos m (checkOf m (j - nX m)) 2).1}) ?_) Finset.card_le_two
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    change (zPos m _ i).1 = (zPos m _ 0).1 ∨ (zPos m _ i).1 = (zPos m _ 2).1
    simp only [zPos, Fin.mk.injEq]
    omega

theorem card_cols_le (j : ℕ) :
    ((univ.image (circuit m j).pos).image Prod.snd).card ≤ 2 := by
  rw [Finset.image_image]
  unfold circuit
  split_ifs
  · refine le_trans (Finset.card_le_card (t := {(xPos m (checkOf m j) 0).2,
      (xPos m (checkOf m j) 1).2}) ?_) Finset.card_le_two
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    change (xPos m _ i).2 = (xPos m _ 0).2 ∨ (xPos m _ i).2 = (xPos m _ 1).2
    simp only [xPos, Fin.mk.injEq]
    omega
  · refine le_trans (Finset.card_le_card (t := {(zPos m (checkOf m (j - nX m)) 0).2,
      (zPos m (checkOf m (j - nX m)) 1).2}) ?_) Finset.card_le_two
    intro r hr
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [Finset.mem_insert, Finset.mem_singleton, Function.comp_apply]
    change (zPos m _ i).2 = (zPos m _ 0).2 ∨ (zPos m _ i).2 = (zPos m _ 1).2
    simp only [zPos, Fin.mk.injEq]
    omega

/-- **Flag error correction of the rotated surface code with two ancillas per check corrects
up to its full distance** (ECRP and ECCP for `m` faults at distance `2 m + 1`): blocks of
`(m + 1)²` rounds of the flagged measurements of all checks, at most `m + 1` blocks, and the flag
decoder. -/
theorem flagShorEC_isFTEC :
    (flagShorEC (fun j => (circuit m j).flagGadget) (2 * nX m) (fun j => (circuit m j).pauli)
      (circuitFlagged (2 * nX m) (circuit m)) m ((m + 1) * (m + 1)) (m + 1)).IsFTEC
        (rotatedSurfaceCode m).toStabCode.hat m :=
  flagCircuitShorEC_isFTEC_rotatedSurface le_rfl (circuit m) (span_pauli m) (fun _ _ => le_rfl)
    (fun j _ => card_rows_le m j) (fun j _ => card_cols_le m j) le_rfl le_rfl

end RotatedSurfaceFlag

end PauliFrame
