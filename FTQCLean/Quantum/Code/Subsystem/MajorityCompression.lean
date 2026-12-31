/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.Quantum.Code.Subsystem.MajorityCoordinates

/-!
# Compressing a physical Pauli to two majority coordinates

The compressed entries use FTQCLean's matrix representation of the qubit Pauli group.
A spare row excludes off-diagonal entries. A spare column identifies the two diagonal
entries. Both arguments allow unrelated incoming and outgoing gauge labels.
-/

open Matrix Finset LinearCode

noncomputable section

namespace Reliability.Majority

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r s : ℕ}

/-- Row parities after specifying the logical bit. -/
def parity (t : F2) (g : Gauge ι r) : Word ι := fun i ↦ g.1.val i + t

/-- For fixed row parities and relative entries, the remaining word carries
one Fourier character. Normalize by the square root of the number of such words. -/
def amplitude (t : F2) (g : Gauge ι r) (x : Bits ι) : ℂ :=
  if rows x = parity t g ∧ relative x = g.2.2 then
    ((Real.sqrt (Fintype.card (ι → F2) : ℝ) : ℂ)⁻¹) * F2.sign ℂ (g.2.1.val ⬝ᵥ top x)
  else 0

/-- The encoding matrix, with one logical bit for each gauge label. -/
def enc (ι : Type*) [Fintype ι] [DecidableEq ι] (r : ℕ) :
    Matrix (Bits ι) (F2 × Gauge ι r) ℂ :=
  Matrix.of fun x i ↦ amplitude i.1 i.2 x

/-- Every row contributing to the amplitude has the prescribed parity and tag. -/
theorem constraints {t : F2} {g : Gauge ι r} {x : Bits ι}
    (h : amplitude t g x ≠ 0) : rows x = parity t g ∧ relative x = g.2.2 := by
  by_contra hn
  simp [amplitude, hn] at h

theorem flip_amplitude (t : F2) (g : Gauge ι r) (x : Bits ι) (j : Option ι) :
    amplitude (t + 1) g (x + flip j) = F2.sign ℂ (g.2.1.val j) * amplitude t g x := by
  have hp : parity (t + 1) g = parity t g + 1 := by
    funext i
    simp [parity, add_assoc]
  simp only [amplitude, hp, rows_flip, add_left_inj, relative_flip, top_flip,
    dotProduct_add, dotProduct_single, mul_one, F2.sign_add]
  split <;> ring

/-- A matrix element with a physical Pauli between the two encoded vectors. -/
def entry (P : Pauli (Sites ι)) (t : F2) (g : Gauge ι r) (v : F2) (h : Gauge ι s) : ℂ :=
  ((enc ι r)ᴴ * P.toMatrix * enc ι s) (t, g) (v, h)

theorem entry_eq (P : Pauli (Sites ι)) (t : F2) (g : Gauge ι r) (v : F2) (h : Gauge ι s) :
    entry P t g v h = ∑ x, star (amplitude t g (x + P.x)) *
      (Complex.I ^ P.phase.val * F2.sign ℂ (P.z ⬝ᵥ x)) * amplitude v h x := by
  rw [entry, Matrix.mul_apply]
  apply sum_congr rfl
  intro x _
  rw [Matrix.mul_apply, sum_eq_single (x + P.x)]
  · rw [Pauli.toMatrix_apply, ite_eq_left rfl, Matrix.conjTranspose_apply]
    rfl
  · intro y _ hne
    rw [Pauli.toMatrix_apply, ite_eq_right hne, mul_zero]
  · simp

theorem entry_one (t : F2) (g : Gauge ι r) (v : F2) (h : Gauge ι s) :
    entry 1 t g v h = ∑ x, star (amplitude t g x) * amplitude v h x := by
  simp only [entry, map_one, Matrix.mul_one, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rfl

theorem overlap_self (t : F2) (g : Gauge ι r) : entry 1 t g t g = 1 := by
  let c := (Real.sqrt (Fintype.card (ι → F2) : ℝ) : ℂ)
  have he (x : Bits ι) :
      star (amplitude t g x) * amplitude t g x =
        if rows x = parity t g ∧ relative x = g.2.2 then (c ^ 2)⁻¹ else 0 := by
    simp only [amplitude]
    split
    · rcases F2.eq_zero_or_eq_one (g.2.1.val ⬝ᵥ top x) with h | h <;>
        simp [h, c, sq, mul_comm]
    · simp
  rw [entry_one]
  simp only [he, ← Finset.sum_filter, sum_const, nsmul_eq_mul, card_fiber]
  have hc : c ^ 2 = (Fintype.card (ι → F2) : ℂ) := by
    unfold c
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity), Complex.ofReal_natCast]
  rw [hc, mul_inv_cancel₀]
  exact_mod_cast Fintype.card_ne_zero

/-- A column flip with no physical phase error gives the same matrix element up to
the two column signs. -/
theorem entry_flip (P : Pauli (Sites ι)) (t : F2) (g : Gauge ι r) (v : F2)
    (h : Gauge ι s) (j : Option ι) (hz : ∀ i, P.z (i, j) = 0) :
    entry P (t + 1) g (v + 1) h =
      F2.sign ℂ (g.2.1.val j) * F2.sign ℂ (h.2.1.val j) * entry P t g v h := by
  have he : P.z ⬝ᵥ flip j = 0 := by
    apply Finset.sum_eq_zero
    rintro ⟨i, k⟩ _
    by_cases hkj : k = j
    · subst k
      simp [hz]
    · simp [flip, hkj]
  rw [entry_eq, entry_eq, Finset.mul_sum, ← Equiv.sum_comp (Equiv.addRight (flip j))]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Equiv.coe_addRight, add_right_comm x (flip j) P.x, flip_amplitude,
    dotProduct_add, he, add_zero, star_mul]
  have hs (a : F2) : star (F2.sign ℂ a) = F2.sign ℂ a := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> simp
  rw [hs]
  ring

/-- At least one coordinate is clear of the projected support and both negative sets. -/
theorem spare (a : Short ι r) (b : Short ι s) (P : Pauli (Sites ι)) (π : Sites ι → Option ι)
    (h : r + s + P.weight ≤ Fintype.card ι) :
    ∃ i, a.val i = 0 ∧ b.val i = 0 ∧ i ∉ P.support.image π := by
  let A := univ.filter fun i ↦ a.val i ≠ 0
  let B := univ.filter fun i ↦ b.val i ≠ 0
  let C := P.support.image π
  have ha : A.card ≤ r := a.property
  have hb : B.card ≤ s := b.property
  have hc : C.card ≤ P.weight := Finset.card_image_le
  have hs : (A ∪ B ∪ C).card ≤ r + s + P.weight := by
    have := card_union_le A B
    have := card_union_le (A ∪ B) C
    omega
  by_contra! hcon
  have hu : (univ : Finset (Option ι)) ⊆ A ∪ B ∪ C := by
    intro i _
    by_cases hai : a.val i = 0
    · by_cases hbi : b.val i = 0
      · exact mem_union_right _ (hcon i hai hbi)
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, hbi⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, hai⟩))
  have hcard := (card_le_card hu).trans (hs.trans h)
  simp at hcard

theorem entry_off (P : Pauli (Sites ι)) (g : Gauge ι r) (h : Gauge ι s) {t v : F2} (htv : t ≠ v)
    (hw : r + s + P.weight ≤ Fintype.card ι) : entry P t g v h = 0 := by
  obtain ⟨i, hi, hi', hiP⟩ := spare g.1 h.1 P Prod.fst hw
  have hx (j : Option ι) : P.x (i, j) = 0 := by
    by_contra hn
    exact hiP (mem_image.mpr ⟨(i, j), GenPauli.mem_support.mpr (.inl hn), rfl⟩)
  rw [entry_eq]
  refine sum_eq_zero fun x _ ↦ ?_
  by_cases ha : amplitude t g (x + P.x) = 0
  · simp [ha]
  by_cases hb : amplitude v h x = 0
  · simp [hb]
  have hs : rows (x + P.x) i = rows x i := by simp [rows, hx]
  rw [(constraints ha).1, (constraints hb).1] at hs
  exact (htv (by simpa [parity, hi, hi'] using hs)).elim

theorem entry_diag (P : Pauli (Sites ι)) (g : Gauge ι r) (h : Gauge ι s) (t : F2)
    (hw : r + s + P.weight ≤ Fintype.card ι) : entry P t g t h = entry P 0 g 0 h := by
  obtain ⟨j, hj, hj', hjP⟩ := spare g.2.1 h.2.1 P Prod.snd hw
  have hz (i : Option ι) : P.z (i, j) = 0 := by
    by_contra hn
    exact hjP (mem_image.mpr ⟨(i, j), GenPauli.mem_support.mpr (.inr hn), rfl⟩)
  rcases F2.eq_zero_or_eq_one t with rfl | rfl
  · rfl
  · simpa [hj, hj'] using entry_flip P 0 g 0 h j hz

end Reliability.Majority
