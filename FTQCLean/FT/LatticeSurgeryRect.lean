/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.PlanarBoundaries
import FTQCLean.FT.LatticeSurgery

/-!
# Merging and splitting rectangular surface-code patches

§17.3.3 merges and splits patches of any sizes: "we can merge" patches along a common boundary,
the small patch of §17.3.4 is grown by merges with larger ones, and the rotation of Fig. 17.24
merges in ancilla patches and splits off others. This file is the code-level statement for
rectangles. The patch `(a, b)` has `a + 1` rows of `b + 1` qubits and `a` rows of `b` qubits
(`CSSCode.hgp (openRepCheck a) (openRepCheck b)`, `Planar.patch` with rough top and bottom).

## Main results

**The rough merge** of a patch `(a₁, b)` above a patch `(a₂, b)` through a row of `b` seam qubits
is the patch `(n, b)` with `n = a₁ + a₂ + 1`.

* `Rect.glue` places the two patches and the seam; `Rect.combine_vecMul` is the key identity.
* `Rect.seam_sum`: the product of the `b + 1` new vertex operators is `X̄_top X̄_bottom`: the
  merge measures `X̄ X̄`.
* `Rect.split_iff`: the `X` stabilizers of the merged patch that survive the measurement of `Z`
  on the seam are those of the two patches together with `X̄_top X̄_bottom`: the split.
* `Rect.Z_check`: every face operator of the merged patch is a product of face operators of the
  two patches and of `Z` on seam qubits, so it has eigenvalue `+1` for a seam in `|0⟩`.
* `Rect.merge_parameters`: the merged patch encodes one qubit, with `X` distance `b + 1` and
  `Z` distance `a₁ + a₂ + 2 = (a₁ + 1) + (a₂ + 1)`.

**The smooth merge** of two patches `(a, b₁)`, `(a, b₂)` side by side is the patch `(a, n)` with
`n = b₁ + b₂ + 1`; it is the rough merge with the rows and columns, and `X` and `Z`, exchanged
(`hgpSwapEquiv`).

* `Rect.smooth_seam_sum`: the product of the `a + 1` new face operators is `Z̄_left Z̄_right`.
* `Rect.smooth_split_iff`: the split by the measurement of `X` on the seam.
* `Rect.X_check`: the vertex operators need not be measured for a seam in `|+⟩`.
* `Rect.smooth_merge_parameters`.

`Rect.block` is the patch with its logical strings as a `LogicalBlock`, so that the operator
statements of `FTQCLean.FT.LatticeSurgery` (merges, teleportations, the CNOT) apply to it.

The case of equal squares is `FTQCLean.FT.LatticeSurgeryXX` (rough) and
`FTQCLean.FT.LatticeSurgery` (smooth). The operator statements (what the merges do to encoded
states) are `LatticeSurgery.mergeStab` for any two codes and `FTQCLean.FT.SurfaceGrowthMerge`
for the growth of rectangles.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.3 (Figs. 17.20–17.22) and §17.3.4 (Fig. 17.24).
-/

open Finset Matrix

namespace LatticeSurgery

/-! ### Local formulas for the hypergraph product -/

section Local

theorem vecMul_hgpHX_inl {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₂] [DecidableEq r₁]
    [DecidableEq n₂] (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (w : r₁ × n₂ → F2)
    (j₁ : n₁) (j₂ : n₂) :
    (w ᵥ* hgpHX H₁ H₂) (Sum.inl (j₁, j₂)) = ∑ i, w (i, j₂) * H₁ i j₁ := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHX_apply_inl]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_eq_single j₂]
  · simp
  · intro c _ hc; simp [hc]
  · simp

theorem vecMul_hgpHX_inr {r₁ n₁ r₂ n₂ : Type*} [Fintype r₁] [Fintype n₂] [DecidableEq r₁]
    [DecidableEq n₂] (H₁ : Matrix r₁ n₁ F2) (H₂ : Matrix r₂ n₂ F2) (w : r₁ × n₂ → F2)
    (i₁ : r₁) (i₂ : r₂) :
    (w ᵥ* hgpHX H₁ H₂) (Sum.inr (i₁, i₂)) = ∑ c, w (i₁, c) * H₂ i₂ c := by
  simp only [Matrix.vecMul, dotProduct, Fintype.sum_prod_type, hgpHX_apply_inr]
  rw [Finset.sum_eq_single i₁]
  · simp
  · intro i _ hi; exact Finset.sum_eq_zero fun c _ => by simp [hi]
  · simp

/-- A function on `Fin n` extended by zero to all of `ℕ`. -/
def ext0 {n : ℕ} (f : Fin n → F2) (i : ℕ) : F2 := if h : i < n then f ⟨i, h⟩ else 0

@[simp] theorem ext0_val {n : ℕ} (f : Fin n → F2) (i : Fin n) : ext0 f i.val = f i := by
  simp [ext0]

/-- Column sums of the open repetition check matrix. -/
theorem sum_mul_openRepCheck (n : ℕ) (g : ℕ → F2) (r : Fin (n + 1)) :
    ∑ i : Fin n, g i.val * openRepCheck n i r =
      (if 0 < r.val then g (r.val - 1) else 0) + (if r.val < n then g r.val else 0) := by
  have key : ∀ i : Fin n, g i.val * openRepCheck n i r =
      (if i.val + 1 = r.val then g i.val else 0) + (if i.val = r.val then g i.val else 0) := by
    intro i
    simp only [openRepCheck, Matrix.of_apply]
    split_ifs <;> first | (exfalso; omega) | simp
  simp_rw [key, Finset.sum_add_distrib]
  congr 1
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨r.val - 1, by omega⟩]
      · simp [show r.val - 1 + 1 = r.val by omega]
      · intro i _ hi
        have : i.val + 1 ≠ r.val := fun e => hi (Fin.ext (by simp; omega))
        simp [this]
      · simp
    · exact Finset.sum_eq_zero fun i _ => by simp [show i.val + 1 ≠ r.val by omega]
  · split_ifs with h
    · rw [Finset.sum_eq_single ⟨r.val, h⟩]
      · simp
      · intro i _ hi
        have : i.val ≠ r.val := fun e => hi (Fin.ext e)
        simp [this]
      · simp
    · exact Finset.sum_eq_zero fun i _ => by simp [show i.val ≠ r.val by omega]

/-- Row sums of the open repetition check matrix. -/
theorem sum_mul_openRepCheck_row (n : ℕ) (g : Fin (n + 1) → F2) (j : Fin n) :
    ∑ c, g c * openRepCheck n j c = g j.castSucc + g j.succ := by
  have := openRepCheck_mulVec_apply n g j
  simpa [Matrix.mulVec, dotProduct, mul_comm] using this

end Local

/-! ### The rough merge of two rectangular patches -/

namespace Rect

/-- The qubits of the patch `(a, b)`: `a + 1` rows of `b + 1` qubits and `a` rows of `b`. -/
abbrev Qubit (a b : ℕ) : Type := (Fin (a + 1) × Fin (b + 1)) ⊕ (Fin a × Fin b)

/-- **The rectangular patch** `(a, b)`, with rough top and bottom and smooth sides
(`Planar.patch a b .rough .rough .smooth .smooth`). -/
abbrev code (a b : ℕ) : CSSCode (Qubit a b) :=
  CSSCode.hgp (openRepCheck a) (openRepCheck b)

/-- The logical `X` string along row `r` of the patch. -/
def xRow (a b : ℕ) (r : Fin (a + 1)) : Qubit a b → F2 :=
  Sum.elim (fun p => if p.1 = r then 1 else 0) 0

/-- The logical `Z` string along column `c` of the patch. -/
def zCol (a b : ℕ) (c : Fin (b + 1)) : Qubit a b → F2 :=
  Sum.elim (fun p => if p.2 = c then 1 else 0) 0

/-- The `X` stabilizers of the patch are the combinations of its vertex operators. -/
theorem mem_C_X {a b : ℕ} {v : Qubit a b → F2} : v ∈ (code a b).C_X ↔
    ∃ w, w ᵥ* hgpHX (openRepCheck a) (openRepCheck b) = v := by
  unfold code CSSCode.hgp
  rw [CSSCode.ofCheck_C_X, LinearCode.mem_ofGenerator]

/-- The `Z` stabilizers of the patch are the combinations of its face operators. -/
theorem mem_C_Z {a b : ℕ} {v : Qubit a b → F2} : v ∈ (code a b).C_Z ↔
    ∃ w, w ᵥ* hgpHZ (openRepCheck a) (openRepCheck b) = v := by
  unfold code CSSCode.hgp
  rw [CSSCode.ofCheck_C_Z, LinearCode.mem_ofGenerator]

/-- The `X` string along any row commutes with the face operators. -/
theorem xRow_mem_dual (a b : ℕ) (r : Fin (a + 1)) : xRow a b r ∈ (code a b).C_Z.dual := by
  refine LinearCode.mem_dual.2 fun v hv => ?_
  obtain ⟨w, rfl⟩ := mem_C_Z.mp hv
  rw [← dotProduct_mulVec]
  convert dotProduct_zero w
  funext ⟨r', j⟩
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    hgpHZ_apply_inl, xRow, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, mul_zero,
    Finset.sum_const_zero, add_zero]
  rw [Finset.sum_eq_single r']
  · by_cases h : r' = r
    · simp only [h, ite_true, mul_one]
      have := openRepCheck_mulVec_apply b (fun _ => 1) j
      simp only [Matrix.mulVec, dotProduct, mul_one] at this
      rw [this, F2.add_self]
    · simp [h]
  · intro r'' _ hr''; exact Finset.sum_eq_zero fun c _ => by simp [Ne.symm hr'']
  · simp

/-- The `X` string along a row and the `Z` string along a column cross once. -/
theorem xRow_dotProduct_zCol (a b : ℕ) (r : Fin (a + 1)) (c : Fin (b + 1)) :
    xRow a b r ⬝ᵥ zCol a b c = 1 := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, xRow, zCol, Sum.elim_inl,
    Sum.elim_inr, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero]
  simp

section Rough

variable {n a₁ a₂ b : ℕ} (h : n = a₁ + a₂ + 1)

/-- Placing the top patch `u₁`, the bottom patch `u₂` and the seam qubits `s` in the merged
patch with `n = a₁ + a₂ + 1`. -/
def glue (u₁ : Qubit a₁ b → F2) (u₂ : Qubit a₂ b → F2) (s : Fin b → F2) : Qubit n b → F2
  | .inl (r, c) =>
    if h' : r.val ≤ a₁ then u₁ (.inl (⟨r.val, by omega⟩, c))
    else u₂ (.inl (⟨r.val - (a₁ + 1), by have := r.isLt; omega⟩, c))
  | .inr (i, j) =>
    if h' : i.val < a₁ then u₁ (.inr (⟨i.val, h'⟩, j))
    else if h'' : i.val = a₁ then s j
    else u₂ (.inr (⟨i.val - (a₁ + 1), by have := i.isLt; omega⟩, j))

/-- The seam qubit `j`. -/
def seam (j : Fin b) : Qubit n b := .inr (⟨a₁, by omega⟩, j)

theorem glue_seam (u₁ : Qubit a₁ b → F2) (u₂ : Qubit a₂ b → F2) (s : Fin b → F2) (j : Fin b) :
    glue h u₁ u₂ s (seam h j) = s j := by
  simp [glue, seam]

/-- The coefficients of a combination of `X` checks of the merged patch, assembled from
coefficients `w₁` on the top patch, `w₂` on the bottom patch, and `κ` on every seam vertex,
as a function of the row index. -/
def combineRow (w₁ : Fin a₁ × Fin (b + 1) → F2) (w₂ : Fin a₂ × Fin (b + 1) → F2) (κ : F2)
    (c : Fin (b + 1)) (i : ℕ) : F2 :=
  if i < a₁ then ext0 (fun k => w₁ (k, c)) i
  else if i = a₁ then κ else ext0 (fun k => w₂ (k, c)) (i - (a₁ + 1))

/-- The coefficients of `combineRow` on the vertices of the merged patch with `n` rows of
vertices. -/
def combine (n : ℕ) (w₁ : Fin a₁ × Fin (b + 1) → F2) (w₂ : Fin a₂ × Fin (b + 1) → F2) (κ : F2) :
    Fin n × Fin (b + 1) → F2 := fun p => combineRow w₁ w₂ κ p.2 p.1.val

private theorem patch_vecMul_inl {a : ℕ} (w : Fin a × Fin (b + 1) → F2) (r : Fin (a + 1))
    (c : Fin (b + 1)) :
    (w ᵥ* hgpHX (openRepCheck a) (openRepCheck b)) (Sum.inl (r, c)) =
      (if 0 < r.val then ext0 (fun k => w (k, c)) (r.val - 1) else 0) +
        (if r.val < a then ext0 (fun k => w (k, c)) r.val else 0) := by
  rw [vecMul_hgpHX_inl, ← sum_mul_openRepCheck a (ext0 fun k => w (k, c))]
  simp

private theorem patch_vecMul_inr {a : ℕ} (w : Fin a × Fin (b + 1) → F2) (i : Fin a)
    (j : Fin b) :
    (w ᵥ* hgpHX (openRepCheck a) (openRepCheck b)) (Sum.inr (i, j)) =
      w (i, j.castSucc) + w (i, j.succ) := by
  rw [vecMul_hgpHX_inr, sum_mul_openRepCheck_row b (fun c => w (i, c))]

/-- **The key identity of the rough merge.** A combination of `X` checks of the merged patch
equals the corresponding combinations of `X` checks of the two patches plus `κ` times the
string `X̄_top X̄_bottom` along the two rows next to the seam. -/
theorem combine_vecMul (w₁ : Fin a₁ × Fin (b + 1) → F2)
    (w₂ : Fin a₂ × Fin (b + 1) → F2) (κ : F2) :
    combine n w₁ w₂ κ ᵥ* hgpHX (openRepCheck n) (openRepCheck b) =
      glue h (w₁ ᵥ* hgpHX (openRepCheck a₁) (openRepCheck b))
        (w₂ ᵥ* hgpHX (openRepCheck a₂) (openRepCheck b)) 0 +
      κ • glue h (xRow a₁ b (Fin.last a₁)) (xRow a₂ b 0) 0 := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩
  · have hl : (combine n w₁ w₂ κ ᵥ* hgpHX (openRepCheck n) (openRepCheck b)) (Sum.inl (r, c)) =
        (if 0 < r.val then combineRow w₁ w₂ κ c (r.val - 1) else 0) +
          (if r.val < n then combineRow w₁ w₂ κ c r.val else 0) := by
      rw [vecMul_hgpHX_inl, ← sum_mul_openRepCheck]
      rfl
    rw [hl]
    simp only [Pi.add_apply, Pi.smul_apply, glue, xRow, Sum.elim_inl, smul_eq_mul]
    have hr := r.isLt
    by_cases hrm : r.val ≤ a₁
    · simp only [hrm, dite_true, patch_vecMul_inl, Fin.ext_iff, Fin.val_last]
      by_cases hlt : r.val < a₁
      · have e1 : r.val - 1 < a₁ := by omega
        simp [combineRow, hlt, e1, show r.val < n by omega, show r.val ≠ a₁ by omega]
      · have e : r.val = a₁ := by omega
        have e1 : r.val - 1 < a₁ ∨ r.val = 0 := by omega
        rcases e1 with e1 | e1
        · simp [combineRow, e, show a₁ - 1 < a₁ by omega, show a₁ < n by omega]
        · simp [combineRow, e1, show a₁ = 0 by omega, show 0 < n by omega]
    · simp only [hrm, dite_false, patch_vecMul_inl, Fin.ext_iff, Fin.val_zero]
      have hs : r.val - (a₁ + 1) < a₂ + 1 := by omega
      by_cases h1 : r.val = a₁ + 1
      · have e2 : r.val - (a₁ + 1) = 0 := by omega
        have e3 : r.val - 1 = a₁ := by omega
        by_cases h2 : 0 < a₂
        · simp only [show r.val < n by omega, show 0 < r.val by omega, ite_true, e2,
            e3]
          simp [combineRow, h2, show ¬ r.val < a₁ by omega, show r.val ≠ a₁ by omega, add_comm, e2]
        · simp [e2, e3, combineRow, show 0 < r.val by omega,
            show ¬ r.val < n by omega, h2]
      · have e2 : 0 < r.val - (a₁ + 1) := by omega
        simp only [show r.val - (a₁ + 1) ≠ 0 by omega, ite_false, mul_zero, add_zero, e2,
          ite_true, combineRow, show 0 < r.val by omega, show ¬ r.val - 1 < a₁ by omega,
          show r.val - 1 ≠ a₁ by omega]
        rw [show r.val - 1 - (a₁ + 1) = r.val - (a₁ + 1) - 1 by omega]
        by_cases h3 : r.val < n
        · simp [h3, show r.val - (a₁ + 1) < a₂ by omega, show ¬ r.val < a₁ by omega,
            show r.val ≠ a₁ by omega]
        · simp [h3, show ¬ r.val - (a₁ + 1) < a₂ by omega]
  · have hl : (combine n w₁ w₂ κ ᵥ* hgpHX (openRepCheck n) (openRepCheck b)) (Sum.inr (i, j)) =
        combineRow w₁ w₂ κ j.castSucc i.val + combineRow w₁ w₂ κ j.succ i.val := by
      rw [vecMul_hgpHX_inr, sum_mul_openRepCheck_row b
        (fun c => combine n w₁ w₂ κ (i, c))]
      rfl
    rw [hl]
    simp only [Pi.add_apply, Pi.smul_apply, glue, xRow, Sum.elim_inr, Pi.zero_apply,
      smul_eq_mul]
    by_cases hi : i.val < a₁
    · simp [hi, patch_vecMul_inr, combineRow, ext0]
    · by_cases him : i.val = a₁
      · simp [him, combineRow, F2.add_self]
      · simp [hi, him, patch_vecMul_inr, combineRow, ext0, show i.val - (a₁ + 1) < a₂ by
          have := i.isLt; omega]

/-- **The seam measures `X̄_top X̄_bottom` (§17.3.3).** The sum of the `b + 1` new vertex checks
on the seam is the logical `X` string along the bottom row of the top patch plus the one along
the top row of the bottom patch; the seam qubits cancel. -/
theorem seam_sum :
    ∑ c : Fin (b + 1), (hgpHX (openRepCheck n) (openRepCheck b)).row (⟨a₁, by omega⟩, c) =
      glue h (xRow a₁ b (Fin.last a₁)) (xRow a₂ b 0) 0 := by
  have hc := combine_vecMul (b := b) h 0 0 1
  have hg : glue h (0 ᵥ* hgpHX (openRepCheck a₁) (openRepCheck b))
      (0 ᵥ* hgpHX (openRepCheck a₂) (openRepCheck b)) 0 = 0 := by
    funext q
    rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> simp only [glue, Matrix.zero_vecMul] <;> split_ifs <;> rfl
  rw [hg, zero_add, one_smul] at hc
  rw [← hc]
  funext q
  simp only [Finset.sum_apply, Matrix.row_apply, Matrix.vecMul, dotProduct,
    Fintype.sum_prod_type]
  rw [Finset.sum_eq_single (⟨a₁, by omega⟩ : Fin n)]
  · simp [combine, combineRow]
  · intro i _ hi
    have hne : i.val ≠ a₁ := fun e => hi (Fin.ext e)
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [combine, combineRow, hne, ext0]
  · simp

/-- `X̄_top X̄_bottom` is an `X` stabilizer of the merged patch. -/
theorem XX_mem :
    glue h (xRow a₁ b (Fin.last a₁)) (xRow a₂ b 0) 0 ∈ (code n b).C_X := by
  rw [← seam_sum]
  exact Submodule.sum_mem _ fun c _ => LinearCode.row_mem_ofGenerator _ _

include h in
/-- **The parameters of the merged patch**: one logical qubit (two patches minus the measured
one), `X` distance `b + 1` as before, and the `Z` distances of the two patches added. -/
theorem merge_parameters :
    (code n b).toStabCode.numLogical = 1 ∧ (code n b).xDistance = (b + 1 : ℕ) ∧
      (code n b).zDistance = ((a₁ + 1) + (a₂ + 1) : ℕ) ∧
      (code n b).toStabCode.distance = (min (a₁ + a₂ + 1) b + 1 : ℕ) := by
  refine ⟨Planar.numLogical_book_patch n b, Planar.xDistance_book_patch n b, ?_, ?_⟩
  · rw [show (a₁ + 1) + (a₂ + 1) = n + 1 by omega]
    exact Planar.zDistance_book_patch n b
  · rw [← h]
    exact Planar.distance_book_patch n b

/-- **The rough split (§17.3.3).** Measuring `Z` on the seam qubits keeps exactly the `X`-type
stabilizers of the merged patch that vanish on the seam. These are the sums of an `X`
stabilizer of the top patch, an `X` stabilizer of the bottom patch, and possibly
`X̄_top X̄_bottom`. So after the split the two patches are in a `+1` eigenstate of
`X̄_top X̄_bottom`, and of nothing else beyond their own stabilizers. -/
theorem split_iff (v : Qubit n b → F2) :
    (v ∈ (code n b).C_X ∧ ∀ j, v (seam h j) = 0) ↔
      ∃ u₁ ∈ (code a₁ b).C_X, ∃ u₂ ∈ (code a₂ b).C_X, ∃ κ : F2,
        v = glue h u₁ u₂ 0 + κ • glue h (xRow a₁ b (Fin.last a₁)) (xRow a₂ b 0) 0 := by
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨w, rfl⟩ := mem_C_X.mp hv
    -- the seam coefficients are constant
    have hstep : ∀ j : Fin b, w (⟨a₁, by omega⟩, j.castSucc) = w (⟨a₁, by omega⟩, j.succ) := by
      intro j
      have hj := hs j
      rw [seam, vecMul_hgpHX_inr, sum_mul_openRepCheck_row b (fun c => w (⟨a₁, by omega⟩, c))]
        at hj
      exact CharTwo.add_eq_zero.mp hj
    have hconst : ∀ c : Fin (b + 1), w (⟨a₁, by omega⟩, c) = w (⟨a₁, by omega⟩, 0) := by
      intro c
      induction c using Fin.induction with
      | zero => rfl
      | succ j ih => rw [← hstep j, ← ih]
    let w₁ : Fin a₁ × Fin (b + 1) → F2 := fun p => w (⟨p.1.val, by omega⟩, p.2)
    let w₂ : Fin a₂ × Fin (b + 1) → F2 := fun p => w (⟨p.1.val + (a₁ + 1), by omega⟩, p.2)
    have hw : w = combine n w₁ w₂ (w (⟨a₁, by omega⟩, 0)) := by
      funext ⟨i, c⟩
      have hi := i.isLt
      simp only [combine, combineRow, ext0]
      by_cases h1 : i.val < a₁
      · simp only [h1, ite_true, dite_true]
        rfl
      · by_cases h2 : i.val = a₁
        · simp only [h2, lt_irrefl, ite_false, ite_true]
          rw [← hconst c]
          have : i = ⟨a₁, by omega⟩ := Fin.ext h2
          rw [this]
        · have h3 : i.val - (a₁ + 1) < a₂ := by omega
          simp only [h1, h2, h3, ite_false, dite_true, w₂]
          exact congrArg w (Prod.ext (Fin.ext (by simp; omega)) rfl)
    refine ⟨_, mem_C_X.mpr ⟨w₁, rfl⟩, _, mem_C_X.mpr ⟨w₂, rfl⟩, w (⟨a₁, by omega⟩, 0), ?_⟩
    have key := combine_vecMul h w₁ w₂ (w (⟨a₁, by omega⟩, 0))
    rw [← hw] at key
    exact key
  · rintro ⟨u₁, hu₁, u₂, hu₂, κ, rfl⟩
    obtain ⟨w₁, rfl⟩ := mem_C_X.mp hu₁
    obtain ⟨w₂, rfl⟩ := mem_C_X.mp hu₂
    refine ⟨?_, fun j => ?_⟩
    · rw [← combine_vecMul]
      exact mem_C_X.mpr ⟨_, rfl⟩
    · simp [glue_seam, xRow]

/-- **The new face operators need not be measured (§17.3.3).** Every `Z` check of the merged
patch acts on the two patches as a `Z` stabilizer of the top patch times one of the bottom
patch, and otherwise only on seam qubits. With the patches in their code spaces and the seam
qubits in `|0⟩`, these checks already have eigenvalue `+1`. -/
theorem Z_check (r : Fin (n + 1)) (j : Fin b) :
    ∃ z₁ ∈ (code a₁ b).C_Z, ∃ z₂ ∈ (code a₂ b).C_Z, ∃ s : Fin b → F2,
      (hgpHZ (openRepCheck n) (openRepCheck b)).row (r, j) = glue h z₁ z₂ s := by
  have hrow : ∀ (a : ℕ) p, (hgpHZ (openRepCheck a) (openRepCheck b)).row p ∈ (code a b).C_Z :=
    fun a p => LinearCode.row_mem_ofGenerator _ p
  have hr := r.isLt
  by_cases hrm : r.val ≤ a₁
  · refine ⟨_, hrow a₁ (⟨r.val, by omega⟩, j), 0, zero_mem _,
      fun j' => if r.val = a₁ ∧ j = j' then 1 else 0, ?_⟩
    funext q
    rcases q with ⟨r', c⟩ | ⟨i, j'⟩
    · have hr' := r'.isLt
      simp only [Matrix.row_apply, hgpHZ_apply_inl, glue]
      by_cases hr1 : r'.val ≤ a₁
      · simp only [hr1, dite_true, Fin.ext_iff]
      · have hne : r ≠ r' := fun e => hr1 (e ▸ hrm)
        simp only [hr1, dite_false, hne, ite_false, Pi.zero_apply]
    · have hi := i.isLt
      simp only [Matrix.row_apply, hgpHZ_apply_inr, glue, openRepCheck, Matrix.of_apply]
      by_cases h1 : i.val < a₁
      · simp only [h1, dite_true]
      · by_cases h2 : i.val = a₁
        · simp only [h2, dite_true]
          by_cases hj : j = j'
          · simp only [hj, ite_true]
            by_cases h3 : r.val = a₁
            · simp [h3]
            · simp [h3, show r.val ≠ a₁ + 1 by omega]
          · simp [hj]
        · simp only [h1, h2, dite_false, Pi.zero_apply]
          by_cases hj : j = j'
          · simp [hj, show r.val ≠ i.val by omega, show r.val ≠ i.val + 1 by omega]
          · simp [hj]
  · have hlt : r.val - (a₁ + 1) < a₂ + 1 := by omega
    refine ⟨0, zero_mem _, _, hrow a₂ (⟨r.val - (a₁ + 1), hlt⟩, j),
      fun j' => if r.val = a₁ + 1 ∧ j = j' then 1 else 0, ?_⟩
    funext q
    rcases q with ⟨r', c⟩ | ⟨i, j'⟩
    · have hr' := r'.isLt
      simp only [Matrix.row_apply, hgpHZ_apply_inl, glue]
      by_cases hr1 : r'.val ≤ a₁
      · have hne : r ≠ r' := fun e => hrm (e ▸ hr1)
        simp only [hr1, dite_true, hne, ite_false, Pi.zero_apply]
      · simp only [hr1, dite_false, Fin.ext_iff]
        by_cases e : r.val = r'.val
        · simp [e]
        · simp [e, show r.val - (a₁ + 1) ≠ r'.val - (a₁ + 1) by omega]
    · have hi := i.isLt
      simp only [Matrix.row_apply, hgpHZ_apply_inr, glue, openRepCheck, Matrix.of_apply]
      by_cases h1 : i.val < a₁
      · simp only [h1, dite_true, Pi.zero_apply]
        by_cases hj : j = j'
        · simp [hj, show r.val ≠ i.val by omega, show r.val ≠ i.val + 1 by omega]
        · simp [hj]
      · by_cases h2 : i.val = a₁
        · simp only [h2, dite_true]
          by_cases hj : j = j'
          · simp only [hj, ite_true]
            by_cases h3 : r.val = a₁ + 1
            · simp [h3]
            · simp [h3, show r.val ≠ a₁ by omega]
          · simp [hj]
        · simp only [h1, h2, dite_false]
          by_cases hj : j = j'
          · simp only [hj, ite_true]
            congr 1
            apply propext
            omega
          · simp [hj]

end Rough

/-! ### The smooth merge of two rectangular patches -/

section Smooth

/-- The exchange of the two sides of a patch, which turns rough boundaries into smooth ones. -/
abbrev flip (a b : ℕ) : Qubit a b ≃ Qubit b a :=
  hgpSwapEquiv (Fin a) (Fin (a + 1)) (Fin b) (Fin (b + 1))

/-- The `Z` stabilizers of the patch `(a, b)` are the `X` stabilizers of `(b, a)`. -/
theorem mem_C_Z_iff_flip {a b : ℕ} {v : Qubit a b → F2} :
    v ∈ (code a b).C_Z ↔ ∃ u ∈ (code b a).C_X, v = u ∘ flip a b := by
  simp only [mem_C_Z, mem_C_X, hgpHZ_eq_submatrix_hgpHX]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨_, ⟨w ∘ Prod.swap, rfl⟩, ?_⟩
    funext q
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl
  · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨w ∘ Prod.swap, ?_⟩
    funext q
    simp only [vecMul, dotProduct, submatrix_apply, Function.comp_apply]
    exact Fintype.sum_equiv (Equiv.prodComm _ _) _ _ fun _ => rfl

variable {n a b₁ b₂ : ℕ} (h : n = b₁ + b₂ + 1)

/-- Placing the left patch `u₁`, the right patch `u₂` and the seam qubits `s` in the merged
patch with `n = b₁ + b₂ + 1`. -/
def glueH (u₁ : Qubit a b₁ → F2) (u₂ : Qubit a b₂ → F2) (s : Fin a → F2) : Qubit a n → F2
  | .inl (r, c) =>
    if h' : c.val ≤ b₁ then u₁ (.inl (r, ⟨c.val, by omega⟩))
    else u₂ (.inl (r, ⟨c.val - (b₁ + 1), by have := c.isLt; omega⟩))
  | .inr (i, j) =>
    if h' : j.val < b₁ then u₁ (.inr (i, ⟨j.val, h'⟩))
    else if h'' : j.val = b₁ then s i
    else u₂ (.inr (i, ⟨j.val - (b₁ + 1), by have := j.isLt; omega⟩))

/-- The seam qubit in row `i`. -/
def seamH (i : Fin a) : Qubit a n := .inr (i, ⟨b₁, by omega⟩)

/-- Gluing side by side is gluing on top of each other after the exchange of the sides. -/
theorem glueH_flip (u₁ : Qubit b₁ a → F2) (u₂ : Qubit b₂ a → F2) (s : Fin a → F2) :
    glueH h (u₁ ∘ flip a b₁) (u₂ ∘ flip a b₂) s = glue h u₁ u₂ s ∘ flip a n := by
  funext q
  rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> rfl

/-- **The seam measures `Z̄_left Z̄_right` (§17.3.3).** The sum of the `a + 1` new face checks on
the seam is the logical `Z` string along the right column of the left patch plus the one along
the left column of the right patch; the seam qubits cancel. -/
theorem smooth_seam_sum :
    ∑ r : Fin (a + 1), (hgpHZ (openRepCheck a) (openRepCheck n)).row (r, ⟨b₁, by omega⟩) =
      glueH h (zCol a b₁ (Fin.last b₁)) (zCol a b₂ 0) 0 := by
  have key := congrArg (· ∘ flip a n) (seam_sum (b := a) h)
  refine (Eq.trans ?_ key).trans (glueH_flip h _ _ _).symm
  funext q
  simp only [hgpHZ_eq_submatrix_hgpHX, Finset.sum_apply, Function.comp_apply]
  rfl

/-- `Z̄_left Z̄_right` is a `Z` stabilizer of the merged patch. -/
theorem ZZ_mem : glueH h (zCol a b₁ (Fin.last b₁)) (zCol a b₂ 0) 0 ∈ (code a n).C_Z :=
  mem_C_Z_iff_flip.mpr
    ⟨_, XX_mem h, glueH_flip h (xRow b₁ a (Fin.last b₁)) (xRow b₂ a 0) 0⟩

include h in
/-- **The parameters of the merged patch**: one logical qubit, `Z` distance `a + 1` as before, and
the `X` distances of the two patches added. -/
theorem smooth_merge_parameters :
    (code a n).toStabCode.numLogical = 1 ∧ (code a n).zDistance = (a + 1 : ℕ) ∧
      (code a n).xDistance = ((b₁ + 1) + (b₂ + 1) : ℕ) ∧
      (code a n).toStabCode.distance = (min a (b₁ + b₂ + 1) + 1 : ℕ) := by
  refine ⟨Planar.numLogical_book_patch a n, Planar.zDistance_book_patch a n, ?_, ?_⟩
  · rw [show (b₁ + 1) + (b₂ + 1) = n + 1 by omega]
    exact Planar.xDistance_book_patch a n
  · rw [← h]
    exact Planar.distance_book_patch a n

/-- **The smooth split (§17.3.3).** Measuring `X` on the seam qubits keeps exactly the `Z`-type
stabilizers of the merged patch that vanish on the seam: the sums of a `Z` stabilizer of the left
patch, one of the right patch, and possibly `Z̄_left Z̄_right`. After the split the two patches
are in a `+1` eigenstate of `Z̄_left Z̄_right`. -/
theorem smooth_split_iff (v : Qubit a n → F2) :
    (v ∈ (code a n).C_Z ∧ ∀ i, v (seamH h i) = 0) ↔
      ∃ u₁ ∈ (code a b₁).C_Z, ∃ u₂ ∈ (code a b₂).C_Z, ∃ κ : F2,
        v = glueH h u₁ u₂ 0 + κ • glueH h (zCol a b₁ (Fin.last b₁)) (zCol a b₂ 0) 0 := by
  constructor
  · rintro ⟨hv, hs⟩
    obtain ⟨u, hu, rfl⟩ := mem_C_Z_iff_flip.mp hv
    obtain ⟨u₁, hu₁, u₂, hu₂, κ, rfl⟩ := (split_iff h u).mp ⟨hu, hs⟩
    refine ⟨_, mem_C_Z_iff_flip.mpr ⟨u₁, hu₁, rfl⟩, _, mem_C_Z_iff_flip.mpr ⟨u₂, hu₂, rfl⟩, κ, ?_⟩
    rw [glueH_flip]
    exact congrArg (fun x => glue h u₁ u₂ 0 ∘ flip a n + κ • x)
      (glueH_flip h (xRow b₁ a (Fin.last b₁)) (xRow b₂ a 0) 0).symm
  · rintro ⟨u₁, hu₁, u₂, hu₂, κ, rfl⟩
    obtain ⟨w₁, hw₁, rfl⟩ := mem_C_Z_iff_flip.mp hu₁
    obtain ⟨w₂, hw₂, rfl⟩ := mem_C_Z_iff_flip.mp hu₂
    obtain ⟨hm, hs⟩ := (split_iff h _).mpr ⟨w₁, hw₁, w₂, hw₂, κ, rfl⟩
    have e : glueH h (w₁ ∘ flip a b₁) (w₂ ∘ flip a b₂) 0 +
        κ • glueH h (zCol a b₁ (Fin.last b₁)) (zCol a b₂ 0) 0 =
        (glue h w₁ w₂ 0 + κ • glue h (xRow b₁ a (Fin.last b₁)) (xRow b₂ a 0) 0) ∘ flip a n := by
      rw [glueH_flip]
      exact congrArg (fun x => glue h w₁ w₂ 0 ∘ flip a n + κ • x)
        (glueH_flip h (xRow b₁ a (Fin.last b₁)) (xRow b₂ a 0) 0)
    rw [e]
    exact ⟨mem_C_Z_iff_flip.mpr ⟨_, hm, rfl⟩, hs⟩

/-- **The new vertex operators need not be measured (§17.3.3).** Every `X` check of the merged
patch acts on the two patches as an `X` stabilizer of the left patch times one of the right patch,
and otherwise only on seam qubits: it has eigenvalue `+1` when the seam starts in `|+⟩`. -/
theorem X_check (i : Fin a) (c : Fin (n + 1)) :
    ∃ x₁ ∈ (code a b₁).C_X, ∃ x₂ ∈ (code a b₂).C_X, ∃ s : Fin a → F2,
      (hgpHX (openRepCheck a) (openRepCheck n)).row (i, c) = glueH h x₁ x₂ s := by
  have hX : ∀ {b : ℕ} {z : Qubit b a → F2}, z ∈ (code b a).C_Z →
      z ∘ flip a b ∈ (code a b).C_X := by
    intro b z hz
    obtain ⟨u, hu, rfl⟩ := mem_C_Z_iff_flip.mp hz
    convert hu using 1
    funext q
    rcases q with ⟨r, c⟩ | ⟨i, j⟩ <;> rfl
  obtain ⟨z₁, hz₁, z₂, hz₂, s, hs⟩ := Z_check h c i
  refine ⟨_, hX hz₁, _, hX hz₂, s, ?_⟩
  rw [glueH_flip, ← hs, hgpHX_eq_submatrix_hgpHZ]
  rfl

/-- The `Z` string along any column commutes with the vertex operators. -/
theorem zCol_mem_dual (a b : ℕ) (c : Fin (b + 1)) : zCol a b c ∈ (code a b).C_X.dual := by
  refine LinearCode.mem_dual.2 fun v hv => ?_
  have hv' : v ∘ (flip b a) ∈ (code b a).C_Z := mem_C_Z_iff_flip.mpr ⟨v, hv, rfl⟩
  have key := LinearCode.mem_dual.1 (xRow_mem_dual b a c) _ hv'
  rw [← key]
  exact (Fintype.sum_equiv (flip b a) _ _ fun q => by
    rcases q with ⟨r, c'⟩ | ⟨i, j⟩ <;> rfl).symm

/-- **The rectangular patch as a logical block**: the logical operators `X̄` along the row `r`
and `Z̄` along the column `c`. The merges, splits, teleportations and the CNOT of
`FTQCLean.FT.LatticeSurgery` are stated for any logical blocks, so they hold for patches of any
rectangular sizes. -/
noncomputable def block (a b : ℕ) (r : Fin (a + 1)) (c : Fin (b + 1)) :
    LogicalBlock (Qubit a b) :=
  LogicalBlock.ofCSS (code a b) (xRow a b r) (zCol a b c) (xRow_mem_dual a b r)
    (zCol_mem_dual a b c) (xRow_dotProduct_zCol a b r c)

end Smooth

end Rect

end LatticeSurgery
