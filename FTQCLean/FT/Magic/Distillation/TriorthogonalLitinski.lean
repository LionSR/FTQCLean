/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.TriorthogonalRotations
import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Triorthogonality modulo 8, 4 and 2, and puncturing

Litinski (*A Game of Surface Codes*, arXiv:1808.02892, §3.2, eq. `triorth`) calls a binary
matrix `G` triorthogonal when every row has weight `0 mod 8`, every pair of rows overlaps in
`0 mod 4` entries and every triple of rows in `0 mod 2` entries (rows may repeat), and
*semi-triorthogonal* when the three conditions hold modulo `2` only. Bravyi–Haah's
triorthogonality (`Triorthogonal.IsTriorthogonal`) asks only that distinct pairs and triples
overlap evenly and allows rows of odd weight; it is the notion that the punctured matrices
satisfy.

* `IsTriorthogonal842`, `IsSemiTriorthogonal`: the two predicates, with the overlap counts
  `weight`, `overlap`, `overlap3` as natural numbers;
  `IsTriorthogonal842.isSemiTriorthogonal`, `IsSemiTriorthogonal.isTriorthogonal`: the
  implications mod 8/4/2 ⟹ mod 2 ⟹ Bravyi–Haah.
* `puncture`, `isTriorthogonal_puncture`: removing columns that have at most one `1` from a
  semi-triorthogonal matrix gives a triorthogonal matrix in the sense of Bravyi–Haah. Each
  removed column with its `1` in row `a` changes the parity of row `a` only; the rows of odd
  weight are the logical rows.
* The printed matrices: `gMat` (eq. `15to1`) and `gTilde` (eq. `15to12`) are triorthogonal
  mod 8/4/2, and `gTilde` is `gMat` after row operations and a permutation of the columns
  (`gTilde_eq`); `m15` (`TriorthogonalRotations.m15`) and `m14` (eq. `14to2`) are `gTilde`
  punctured once and twice (`m15_eq_puncture`, `m14_eq_puncture`), with odd rows `{3, 4}`
  for `m14`; the 24-column matrix `semi24` is semi-triorthogonal but not triorthogonal
  mod 8/4/2, `m20` (eq. `semitriorth1`) is `semi24` punctured four times, and `semi24` with
  the eight correction columns `corr8` (eq. `semitriorth2`) appended is triorthogonal
  mod 8/4/2 (`semi24Corrected_isTriorthogonal842`).

Source: D. Litinski, *A Game of Surface Codes: large-scale quantum computing with lattice
surgery*, Quantum 3 (2019) 128, arXiv:1808.02892, §3.2, eqs. `15to1`, `triorth`, `15to12`,
`14to2`, `semitriorth1`, `semitriorth2`; S. Bravyi, J. Haah, arXiv:1209.2426, Definition 1.
-/

open Matrix

namespace LitinskiTriorthogonal

variable {ρ ι : Type*} [Fintype ι]

/-- The weight of row `a`, as a natural number. -/
def weight (G : ρ → ι → F2) (a : ρ) : ℕ := ∑ j, (G a j).val

/-- `weight G a` is the Hamming weight of the row `a`. -/
theorem weight_eq_hammingNorm (G : ρ → ι → F2) (a : ρ) : weight G a = hammingNorm (G a) := by
  unfold weight hammingNorm
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  generalize G a j = b
  fin_cases b <;> rfl

/-- The number of columns where rows `a` and `b` both have a `1`. -/
def overlap (G : ρ → ι → F2) (a b : ρ) : ℕ := ∑ j, (G a j).val * (G b j).val

/-- The number of columns where rows `a`, `b` and `c` all have a `1`. -/
def overlap3 (G : ρ → ι → F2) (a b c : ρ) : ℕ := ∑ j, (G a j).val * (G b j).val * (G c j).val

/-- **Triorthogonality mod 8/4/2** (Litinski, arXiv:1808.02892, §3.2, eq. `triorth`): every row
weight is `0 mod 8`, every pair overlap `0 mod 4`, every triple overlap `0 mod 2`. -/
def IsTriorthogonal842 (G : ρ → ι → F2) : Prop :=
  (∀ a, 8 ∣ weight G a) ∧ (∀ a b, 4 ∣ overlap G a b) ∧ ∀ a b c, 2 ∣ overlap3 G a b c

/-- **Semi-triorthogonality** (Litinski, arXiv:1808.02892, §3.2): the three conditions of
eq. `triorth` modulo `2` only. -/
def IsSemiTriorthogonal (G : ρ → ι → F2) : Prop :=
  (∀ a, 2 ∣ weight G a) ∧ (∀ a b, 2 ∣ overlap G a b) ∧ ∀ a b c, 2 ∣ overlap3 G a b c

theorem IsTriorthogonal842.isSemiTriorthogonal {G : ρ → ι → F2} (h : IsTriorthogonal842 G) :
    IsSemiTriorthogonal G :=
  ⟨fun a => (Nat.dvd_trans (by norm_num) (h.1 a)), fun a b =>
    (Nat.dvd_trans (by norm_num) (h.2.1 a b)), h.2.2⟩

theorem cast_overlap (G : ρ → ι → F2) (a b : ρ) :
    ((overlap G a b : ℕ) : F2) = G a ⬝ᵥ G b := by
  simp [overlap, dotProduct]

theorem cast_overlap3 (G : ρ → ι → F2) (a b c : ρ) :
    ((overlap3 G a b c : ℕ) : F2) = ∑ j, G a j * G b j * G c j := by
  simp [overlap3]

/-- Semi-triorthogonality implies triorthogonality in the sense of Bravyi–Haah
(arXiv:1209.2426, Definition 1). -/
theorem IsSemiTriorthogonal.isTriorthogonal {G : ρ → ι → F2} (h : IsSemiTriorthogonal G) :
    Triorthogonal.IsTriorthogonal G :=
  ⟨fun a b _ => by rw [← cast_overlap, ZMod.natCast_eq_zero_iff]; exact h.2.1 a b,
    fun a b c _ _ _ => by rw [← cast_overlap3, ZMod.natCast_eq_zero_iff]; exact h.2.2 a b c⟩

/-- The matrix keeping the columns `e j` (Litinski, arXiv:1808.02892, §3.2: puncturing removes
the other columns). -/
def puncture {κ : Type*} (e : κ → ι) (G : ρ → ι → F2) : ρ → κ → F2 := fun a j => G a (e j)

/-- **Puncturing** (Litinski, arXiv:1808.02892, §3.2): removing from a semi-triorthogonal matrix
columns that have a `1` in at most one row gives a triorthogonal matrix in the sense of
Bravyi–Haah. -/
theorem isTriorthogonal_puncture {κ : Type*} [Fintype κ] {e : κ → ι}
    (he : Function.Injective e) {G : ρ → ι → F2} (hG : IsSemiTriorthogonal G)
    (hcol : ∀ i, i ∉ Set.range e → ∀ a b, a ≠ b → G a i * G b i = 0) :
    Triorthogonal.IsTriorthogonal (puncture e G) := by
  classical
  have key : ∀ f : ι → F2, (∀ i, i ∉ Set.range e → f i = 0) →
      ∑ j, f (e j) = ∑ i, f i := by
    intro f hf
    rw [← Finset.sum_add_sum_compl (Finset.univ.map ⟨e, he⟩) f, Finset.sum_map]
    rw [Finset.sum_eq_zero (s := (Finset.univ.map ⟨e, he⟩)ᶜ), add_zero]
    · rfl
    · intro i hi
      refine hf i fun ⟨j, hj⟩ => ?_
      exact (Finset.mem_compl.1 hi) (Finset.mem_map.2 ⟨j, Finset.mem_univ _, hj⟩)
  have hT := hG.isTriorthogonal
  refine ⟨fun a b hab => ?_, fun a b c hab hac hbc => ?_⟩
  · change ∑ j, G a (e j) * G b (e j) = 0
    rw [key (fun i => G a i * G b i) fun i hi => hcol i hi a b hab]
    exact hT.1 a b hab
  · change ∑ j, G a (e j) * G b (e j) * G c (e j) = 0
    rw [key (fun i => G a i * G b i * G c i) fun i hi => by rw [hcol i hi a b hab, zero_mul]]
    exact hT.2 a b c hab hac hbc

/-! ### The printed matrices -/

/-- Litinski's `G` (arXiv:1808.02892, eq. `15to1`): the rows `1, x₁, x₂, x₃, x₄` of the
first-order Reed–Muller code of length `16`. -/
def gMat : Matrix (Fin 5) (Fin 16) F2 :=
  !![1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1, 0, 0, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1]

/-- Litinski's `G̃` (arXiv:1808.02892, eq. `15to12`), the row echelon form of `G`. -/
def gTilde : Matrix (Fin 5) (Fin 16) F2 :=
  !![0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1;
     0, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1;
     0, 1, 0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1;
     1, 0, 0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1]

/-- `G` is triorthogonal mod 8/4/2 (Litinski, arXiv:1808.02892, §3.2). -/
theorem gMat_isTriorthogonal842 : IsTriorthogonal842 (fun a => gMat a) := by
  unfold IsTriorthogonal842 weight overlap overlap3; decide

/-- `G̃` is triorthogonal mod 8/4/2 (Litinski, arXiv:1808.02892, §3.2). -/
theorem gTilde_isTriorthogonal842 : IsTriorthogonal842 (fun a => gTilde a) := by
  unfold IsTriorthogonal842 weight overlap overlap3; decide

/-- The row operations taking `G` to `G̃`. -/
def rowOp : Matrix (Fin 5) (Fin 5) F2 :=
  !![0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0; 0, 0, 0, 0, 1; 1, 1, 1, 1, 1]

/-- The inverse of `rowOp`. -/
def rowOpInv : Matrix (Fin 5) (Fin 5) F2 :=
  !![1, 1, 1, 1, 1; 1, 0, 0, 0, 0; 0, 1, 0, 0, 0; 0, 0, 1, 0, 0; 0, 0, 0, 1, 0]

/-- The column permutation taking `G` to `G̃`. -/
def colPerm : Fin 16 → Fin 16 := ![0, 1, 2, 4, 8, 3, 5, 6, 7, 9, 10, 11, 12, 13, 14, 15]

theorem rowOp_mul_rowOpInv : rowOp * rowOpInv = 1 := by decide

theorem colPerm_bijective : Function.Bijective colPerm := by decide

/-- `G̃` is `G` after the invertible row operations `rowOp` and the column permutation `colPerm`
(Litinski, arXiv:1808.02892, §3.2, "row echelon form by Gaussian elimination"). -/
theorem gTilde_eq (a : Fin 5) (i : Fin 16) : gTilde a i = (rowOp * gMat) a (colPerm i) := by
  fin_cases a <;> fin_cases i <;> decide

/-- `M_{15-to-1}` is `G̃` punctured at its first column (Litinski, arXiv:1808.02892, §3.2). -/
theorem m15_eq_puncture :
    (fun a => TriorthogonalRotations.m15 a) =
      puncture (fun j : Fin 15 => j.succ) (fun a => gTilde a) := by
  funext a j; fin_cases a <;> fin_cases j <;> rfl

/-- `M_{14-to-2}` (Litinski, arXiv:1808.02892, eq. `14to2`). -/
def m14 : Matrix (Fin 5) (Fin 14) F2 :=
  !![0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1;
     0, 1, 0, 0, 1, 1, 1, 0, 0, 0, 1, 1, 1, 1;
     1, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 1, 1;
     0, 0, 0, 1, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1;
     0, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 0, 0, 1]

/-- `M_{14-to-2}` is `G̃` punctured at its first two columns (Litinski, arXiv:1808.02892,
§3.2). -/
theorem m14_eq_puncture :
    (fun a => m14 a) = puncture (fun j : Fin 14 => j.succ.succ) (fun a => gTilde a) := by
  funext a j; fin_cases a <;> fin_cases j <;> rfl

/-- `M_{14-to-2}` is triorthogonal in the sense of Bravyi–Haah, by puncturing. -/
theorem m14_isTriorthogonal : Triorthogonal.IsTriorthogonal (fun a => m14 a) := by
  rw [m14_eq_puncture]
  refine isTriorthogonal_puncture (fun i j h => Fin.succ_injective _ (Fin.succ_injective _ h))
    gTilde_isTriorthogonal842.isSemiTriorthogonal ?_
  intro i hi
  have : i = 0 ∨ i = 1 := by
    by_contra hne
    push Not at hne
    refine hi ⟨⟨i.val - 2, by omega⟩, ?_⟩
    ext
    simp only [Fin.val_succ]
    have h0 : i.val ≠ 0 := fun h => hne.1 (Fin.ext h)
    have h1 : i.val ≠ 1 := fun h => hne.2 (Fin.ext h)
    omega
  rcases this with rfl | rfl <;> decide

/-- The odd rows of `M_{14-to-2}` are the last two: two logical qubits and `5 − 2 = 3` `X`
stabilizers on `16 − 2 = 14` qubits (Litinski, arXiv:1808.02892, §3.2). -/
theorem m14_oddRows : Triorthogonal.oddRows (fun a => m14 a) = {3, 4} := by
  ext a
  simp only [Triorthogonal.oddRows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a; decide

/-- The semi-triorthogonal `7 × 24` matrix of Litinski (arXiv:1808.02892, §3.2). -/
def semi24 : Matrix (Fin 7) (Fin 24) F2 :=
  !![0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1;
     0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1;
     0, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0;
     0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1;
     0, 0, 1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0;
     0, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0;
     1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- The `7 × 24` matrix is semi-triorthogonal (Litinski, arXiv:1808.02892, §3.2). -/
theorem semi24_isSemiTriorthogonal : IsSemiTriorthogonal (fun a => semi24 a) := by
  unfold IsSemiTriorthogonal weight overlap overlap3; decide

/-- The `7 × 24` matrix is not triorthogonal mod 8/4/2: its first row has weight `12`. -/
theorem weight_semi24_zero : weight (fun a => semi24 a) 0 = 12 := by
  unfold weight; decide

theorem semi24_not_isTriorthogonal842 : ¬ IsTriorthogonal842 (fun a => semi24 a) := fun h => by
  have := h.1 0
  rw [weight_semi24_zero] at this
  omega

/-- `M_{20-to-4}` (Litinski, arXiv:1808.02892, eq. `semitriorth1`). -/
def m20 : Matrix (Fin 7) (Fin 20) F2 :=
  !![0, 0, 1, 1, 0, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1;
     0, 1, 0, 1, 0, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1;
     1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 1, 1, 0, 1, 1, 0, 1, 1, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 1, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 1, 1, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- `M_{20-to-4}` is the `7 × 24` matrix punctured at its first four columns (Litinski,
arXiv:1808.02892, §3.2). -/
theorem m20_eq_puncture :
    (fun a => m20 a) = puncture (fun j : Fin 20 => Fin.addNat j 4) (fun a => semi24 a) := by
  funext a j; fin_cases a <;> fin_cases j <;> rfl

/-- `M_{20-to-4}` is triorthogonal in the sense of Bravyi–Haah, by puncturing. -/
theorem m20_isTriorthogonal : Triorthogonal.IsTriorthogonal (fun a => m20 a) := by
  rw [m20_eq_puncture]
  refine isTriorthogonal_puncture (fun i j h => Fin.ext (by simpa using congrArg Fin.val h))
    semi24_isSemiTriorthogonal ?_
  rintro ⟨n, hn⟩ hi
  have : n < 4 := by
    by_contra hne
    exact hi ⟨⟨n - 4, by omega⟩, Fin.ext (by simp only [Fin.val_addNat]; omega)⟩
  interval_cases n <;> decide +revert

/-- The odd rows of `M_{20-to-4}` are the last four: four logical qubits and `7 − 4 = 3` `X`
stabilizers on `24 − 4 = 20` qubits (Litinski, arXiv:1808.02892, §3.2). -/
theorem m20_oddRows : Triorthogonal.oddRows (fun a => m20 a) = {3, 4, 5, 6} := by
  ext a
  simp only [Triorthogonal.oddRows, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  revert a; decide

/-- The eight correction columns (Litinski, arXiv:1808.02892, eq. `semitriorth2`): four pairs of
equal columns, supported on the first three rows. -/
def corr8 : Matrix (Fin 7) (Fin 8) F2 :=
  !![0, 0, 0, 0, 1, 1, 1, 1;
     0, 0, 1, 1, 0, 0, 1, 1;
     1, 1, 0, 0, 0, 0, 1, 1;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0;
     0, 0, 0, 0, 0, 0, 0, 0]

/-- **The corrected matrix is triorthogonal mod 8/4/2** (Litinski, arXiv:1808.02892, §3.2):
appending `corr8` to the `7 × 24` matrix gives row weights `16, 16, 16, 8, 8, 8, 8`, pair
overlaps `0 mod 4` and triple overlaps `0 mod 2`. -/
theorem semi24Corrected_isTriorthogonal842 :
    IsTriorthogonal842 (fun a => Matrix.fromCols semi24 corr8 a) := by
  unfold IsTriorthogonal842 weight overlap overlap3; decide

/-- The columns of `corr8` come in equal pairs `2k`, `2k + 1`. -/
theorem corr8_pairs (a : Fin 7) (k : Fin 4) :
    corr8 a ⟨2 * k, by omega⟩ = corr8 a ⟨2 * k + 1, by omega⟩ := by
  revert a k; decide

end LitinskiTriorthogonal
