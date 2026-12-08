/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.ToricDual
import FTQCLean.Classical.Linear

/-!
# The classical codes of the surface code, and the checkerboard layout

§17.3.2 says that destructive logical measurement of a surface-code patch decodes the outcome
with the classical code whose parity checks are one type of stabilizer generator, and that
"the two classical codes comprising the surface code have very low distance (just 4)". The two
classical codes are the kernels of the two check matrices: the cycle code (words with no
endpoint at any vertex check) and the cocycle code (words with no endpoint at any face check).

§17.3.4 proposes laying out the logical patches as the black squares of a checkerboard and the
ancillas as the white squares, with all vertical boundaries rough and all horizontal boundaries
smooth, so that a CNOT between diagonal neighbours uses the ancilla directly above or below the
control.

## Main results

* `Toric.four_le_hammingNorm_of_boundary_eq_zero`: on the `L × L` torus with `L ≥ 4` every
  nonzero cycle has at least four edges. The proof uses the parity of each column of horizontal
  edges and of each row of vertical edges, which a cycle keeps constant
  (`Toric.colPar_rotate`, `Toric.rowPar_rotate`).
* `Toric.hammingNorm_faceLoop`: the boundary of one face is a cycle with four edges.
* `Toric.minDist_cycleCode`, `Toric.minDist_cocycleCode`: **both classical codes of the toric
  code have distance exactly `4` for `L ≥ 4`**, as stated in the book.
* `Toric.minDist_cycleCode_three`: for `L = 3` the non-contractible loop of length three gives
  distance at most `3`, so the bound `L ≥ 4` is needed.
* `Planar.minDist_cycleCode_le_three`, `Planar.minDist_cocycleCode_le_three`: for a planar
  patch `surfaceCode m` with `m ≥ 1` both classical codes contain a word of weight `3` (an
  incomplete face or vertex at the boundary), so their distance is at most `3`. The value `4`
  printed in the book holds in the bulk and on the torus, but not for the rectangular patches
  with boundaries that the paragraph is about.
* `Checkerboard.cnot_layout`: in the checkerboard layout, for every data patch and every
  diagonally adjacent data patch there is an ancilla patch sharing a smooth boundary with the
  first and a rough boundary with the second, as the CNOT of Fig. 17.23 needs (a smooth merge
  measures `Z̄ Z̄`, `LatticeSurgery.surfaceMerge_seam_prod_eq_ZZ`; a rough merge measures
  `X̄ X̄`, `LatticeSurgery.roughMerge_seam_sum`). `Checkerboard.book_cnot_down` and
  `Checkerboard.book_cnot_up` are the two placements described in the text.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3.2 (destructive measurement) and §17.3.4 (the checkerboard layout).
-/

open Finset Matrix

namespace Toric

variable {L : ℕ}

/-! ### Column and row parities of a cycle -/

theorem boundary_apply (e : Edge L → F2) (i j : Fin L) :
    boundary e (i, j) = e (.inl (i, j)) + e (.inl (finRotate L i, j)) +
      (e (.inr (i, j)) + e (.inr (i, (finRotate L).symm j))) := rfl

theorem rotate_val' (i : Fin L) : (finRotate L i).val = (i.val + 1) % L := by
  have := i.neZero
  rw [finRotate_apply]
  simp [Fin.val_add, Nat.add_mod_mod]

theorem rotate_ne' (hL : 2 ≤ L) (i : Fin L) : finRotate L i ≠ i := by
  intro heq
  have h := congrArg Fin.val heq
  rw [rotate_val'] at h
  by_cases hi : i.val + 1 < L
  · rw [Nat.mod_eq_of_lt hi] at h
    omega
  · have hi' : i.val + 1 = L := by omega
    rw [hi', Nat.mod_self] at h
    omega

theorem finRotate_symm_ne (hL : 2 ≤ L) (j : Fin L) : (finRotate L).symm j ≠ j := by
  intro h
  apply rotate_ne' hL ((finRotate L).symm j)
  rw [Equiv.apply_symm_apply, h]

/-- The parity of the horizontal edges in column `i`. -/
def colPar (e : Edge L → F2) (i : Fin L) : F2 := ∑ j, e (.inl (i, j))

/-- The parity of the vertical edges in row `j`. -/
def rowPar (e : Edge L → F2) (j : Fin L) : F2 := ∑ i, e (.inr (i, j))

theorem colPar_rotate {e : Edge L → F2} (he : boundary e = 0) (i : Fin L) :
    colPar e (finRotate L i) = colPar e i := by
  have hsum : ∑ j, boundary e (i, j) = 0 := by simp [he]
  have hre : ∑ j, e (.inr (i, (finRotate L).symm j)) = ∑ j, e (.inr (i, j)) :=
    Equiv.sum_comp (finRotate L).symm (fun j => e (.inr (i, j)))
  simp only [boundary_apply, sum_add_distrib, hre, CharTwo.add_self_eq_zero, add_zero] at hsum
  exact (CharTwo.add_eq_zero.mp hsum).symm

theorem rowPar_rotate {e : Edge L → F2} (he : boundary e = 0) (j : Fin L) :
    rowPar e (finRotate L j) = rowPar e j := by
  have hsum : ∑ i, boundary e (i, finRotate L j) = 0 := by simp [he]
  have hre : ∑ i, e (.inl (finRotate L i, finRotate L j)) =
      ∑ i, e (.inl (i, finRotate L j)) :=
    Equiv.sum_comp (finRotate L) (fun i => e (.inl (i, finRotate L j)))
  simp only [boundary_apply, sum_add_distrib, hre, CharTwo.add_self_eq_zero, zero_add,
    Equiv.symm_apply_apply] at hsum
  exact CharTwo.add_eq_zero.mp hsum

theorem const_of_rotate {f : Fin L → F2} (hf : ∀ i, f (finRotate L i) = f i) (hL : 0 < L) :
    ∀ i : Fin L, f i = f ⟨0, hL⟩ := by
  rintro ⟨k, hk⟩
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk' : k < L := by omega
    have hrot : finRotate L ⟨k, hk'⟩ = ⟨k + 1, hk⟩ :=
      Fin.ext (by rw [rotate_val']; exact Nat.mod_eq_of_lt hk)
    rw [← hrot, hf]
    exact ih hk'

theorem exists_other_of_sum_eq_zero {f : Fin L → F2} (hs : ∑ j, f j = 0) {j₁ : Fin L}
    (h₁ : f j₁ ≠ 0) : ∃ j₂, j₂ ≠ j₁ ∧ f j₂ ≠ 0 := by
  by_contra hnone
  push Not at hnone
  rw [sum_eq_single j₁ (fun j _ hj => hnone j hj) (by simp)] at hs
  exact h₁ hs

theorem four_le_hammingNorm {e : Edge L → F2} {a b c d : Edge L} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) (ha : e a ≠ 0) (hb : e b ≠ 0)
    (hc : e c ≠ 0) (hd : e d ≠ 0) : 4 ≤ hammingNorm e := by
  have hsub : ({a, b, c, d} : Finset (Edge L)) ⊆ univ.filter (e · ≠ 0) := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> simp [*]
  have hcard : ({a, b, c, d} : Finset (Edge L)).card = 4 := by
    rw [card_insert_of_notMem (by simp [hab, hac, had]),
      card_insert_of_notMem (by simp [hbc, hbd]), card_pair hcd]
  unfold hammingNorm
  rw [← hcard]
  exact card_le_card hsub

theorem le_hammingNorm_of_cols {e : Edge L → F2} (h : ∀ i, ∃ j, e (.inl (i, j)) ≠ 0) :
    L ≤ hammingNorm e := by
  choose f hf using h
  have := Finset.card_le_card_of_injOn (fun i => (Sum.inl (i, f i) : Edge L))
    (s := (univ : Finset (Fin L))) (t := univ.filter (e · ≠ 0))
    (fun i _ => by simp [hf i]) (fun i _ j _ hij => (Prod.ext_iff.mp (Sum.inl_injective hij)).1)
  simpa [hammingNorm] using this

theorem le_hammingNorm_of_rows {e : Edge L → F2} (h : ∀ j, ∃ i, e (.inr (i, j)) ≠ 0) :
    L ≤ hammingNorm e := by
  choose f hf using h
  have := Finset.card_le_card_of_injOn (fun j => (Sum.inr (f j, j) : Edge L))
    (s := (univ : Finset (Fin L))) (t := univ.filter (e · ≠ 0))
    (fun j _ => by simp [hf j]) (fun i _ j _ hij => (Prod.ext_iff.mp (Sum.inr_injective hij)).2)
  simpa [hammingNorm] using this

theorem inl_ne_of_fst {a b : Site L} (h : a.1 ≠ b.1) : (Sum.inl a : Edge L) ≠ .inl b :=
  fun h' => h (congrArg Prod.fst (Sum.inl_injective h'))

theorem inl_ne_of_snd {a b : Site L} (h : a.2 ≠ b.2) : (Sum.inl a : Edge L) ≠ .inl b :=
  fun h' => h (congrArg Prod.snd (Sum.inl_injective h'))

theorem inr_ne_of_fst {a b : Site L} (h : a.1 ≠ b.1) : (Sum.inr a : Edge L) ≠ .inr b :=
  fun h' => h (congrArg Prod.fst (Sum.inr_injective h'))

theorem inr_ne_of_snd {a b : Site L} (h : a.2 ≠ b.2) : (Sum.inr a : Edge L) ≠ .inr b :=
  fun h' => h (congrArg Prod.snd (Sum.inr_injective h'))

/-! ### The distance of the cycle code -/

/-- **Every nonzero cycle on the `L × L` torus with `L ≥ 4` has at least four edges.** -/
theorem four_le_hammingNorm_of_boundary_eq_zero (hL : 4 ≤ L) {e : Edge L → F2}
    (he : boundary e = 0) (hne : e ≠ 0) : 4 ≤ hammingNorm e := by
  have hL2 : 2 ≤ L := by omega
  have hL0 : 0 < L := by omega
  -- an odd column parity forces a horizontal edge in every column
  by_cases hc : ∃ i, colPar e i ≠ 0
  · obtain ⟨i₀, hi₀⟩ := hc
    have hall : ∀ i, colPar e i ≠ 0 := fun i => by
      rw [const_of_rotate (colPar_rotate he) hL0 i]
      rwa [← const_of_rotate (colPar_rotate he) hL0 i₀]
    exact le_trans hL (le_hammingNorm_of_cols fun i => by
      obtain ⟨j, -, hj⟩ := exists_ne_zero_of_sum_ne_zero (hall i)
      exact ⟨j, hj⟩)
  by_cases hr : ∃ j, rowPar e j ≠ 0
  · obtain ⟨j₀, hj₀⟩ := hr
    have hall : ∀ j, rowPar e j ≠ 0 := fun j => by
      rw [const_of_rotate (rowPar_rotate he) hL0 j]
      rwa [← const_of_rotate (rowPar_rotate he) hL0 j₀]
    exact le_trans hL (le_hammingNorm_of_rows fun j => by
      obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero (hall j)
      exact ⟨i, hi⟩)
  push Not at hc hr
  have hbd : ∀ i j, boundary e (i, j) = 0 := fun i j => by rw [he]; rfl
  by_cases hh : ∃ i j, e (.inl (i, j)) ≠ 0
  · obtain ⟨i, j₁, h₁⟩ := hh
    obtain ⟨j₂, hj₂, h₂⟩ := exists_other_of_sum_eq_zero (hc i) h₁
    have hb := hbd i j₁
    rw [boundary_apply] at hb
    have hri := rotate_ne' hL2 i
    by_cases X1 : e (.inl (finRotate L i, j₁)) ≠ 0
    · obtain ⟨j₃, hj₃, h₃⟩ := exists_other_of_sum_eq_zero (hc (finRotate L i)) X1
      exact four_le_hammingNorm (a := .inl (i, j₁)) (b := .inl (i, j₂))
        (c := .inl (finRotate L i, j₁)) (d := .inl (finRotate L i, j₃))
        (inl_ne_of_snd hj₂.symm) (inl_ne_of_fst hri.symm) (inl_ne_of_fst hri.symm)
        (inl_ne_of_fst hri.symm) (inl_ne_of_fst hri.symm) (inl_ne_of_snd hj₃.symm) h₁ h₂ X1 h₃
    push Not at X1
    by_cases X2 : e (.inr (i, j₁)) ≠ 0
    · obtain ⟨i', hi', h₃⟩ := exists_other_of_sum_eq_zero (hr j₁) X2
      exact four_le_hammingNorm (a := .inl (i, j₁)) (b := .inl (i, j₂)) (c := .inr (i, j₁))
        (d := .inr (i', j₁)) (inl_ne_of_snd hj₂.symm) Sum.inl_ne_inr Sum.inl_ne_inr
        Sum.inl_ne_inr Sum.inl_ne_inr (inr_ne_of_fst hi'.symm) h₁ h₂ X2 h₃
    push Not at X2
    have X3 : e (.inr (i, (finRotate L).symm j₁)) ≠ 0 := by
      intro h3
      rw [X1, X2, h3, add_zero, add_zero, add_zero] at hb
      exact h₁ hb
    obtain ⟨i', hi', h₃⟩ := exists_other_of_sum_eq_zero (hr ((finRotate L).symm j₁)) X3
    exact four_le_hammingNorm (a := .inl (i, j₁)) (b := .inl (i, j₂))
      (c := .inr (i, (finRotate L).symm j₁)) (d := .inr (i', (finRotate L).symm j₁))
      (inl_ne_of_snd hj₂.symm) Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr Sum.inl_ne_inr
      (inr_ne_of_fst hi'.symm) h₁ h₂ X3 h₃
  · push Not at hh
    obtain ⟨q, hq⟩ : ∃ q, e q ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    rcases q with ⟨i, j⟩ | ⟨i, j⟩
    · exact absurd (hh i j) hq
    obtain ⟨i', hi', h₂⟩ := exists_other_of_sum_eq_zero (hr j) hq
    have hb := hbd i j
    rw [boundary_apply, hh, hh, zero_add, zero_add] at hb
    have X : e (.inr (i, (finRotate L).symm j)) ≠ 0 := by
      rw [← CharTwo.add_eq_zero.mp hb]; exact hq
    obtain ⟨i'', hi'', h₃⟩ := exists_other_of_sum_eq_zero (hr ((finRotate L).symm j)) X
    have hrj := finRotate_symm_ne hL2 j
    exact four_le_hammingNorm (a := .inr (i, j)) (b := .inr (i', j))
      (c := .inr (i, (finRotate L).symm j)) (d := .inr (i'', (finRotate L).symm j))
      (inr_ne_of_fst hi'.symm) (inr_ne_of_snd hrj.symm) (inr_ne_of_snd hrj.symm)
      (inr_ne_of_snd hrj.symm) (inr_ne_of_snd hrj.symm) (inr_ne_of_fst hi''.symm) hq h₂ X h₃

/-- The boundary of the single face `p`. -/
def faceLoop (p : Site L) : Edge L → F2 := faceBoundary (Pi.single p 1)

theorem boundary_faceLoop (hL : 2 ≤ L) (p : Site L) : boundary (faceLoop p) = 0 :=
  boundary_faceBoundary hL _

theorem faceLoop_ne_zero (hL : 2 ≤ L) (p : Site L) : faceLoop p ≠ 0 := by
  intro h
  obtain ⟨i, j⟩ := p
  have h1 := congrFun h (.inl (i, j))
  have hne : (i, (finRotate L).symm j) ≠ (i, j) := fun heq =>
    finRotate_symm_ne hL j (congrArg Prod.snd heq)
  change (Pi.single (i, j) 1 : Site L → F2) (i, j) +
    (Pi.single (i, j) 1 : Site L → F2) (i, (finRotate L).symm j) = 0 at h1
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne, add_zero] at h1
  exact one_ne_zero h1

theorem hammingNorm_faceLoop_le (p : Site L) : hammingNorm (faceLoop p) ≤ 4 := by
  have hsub : univ.filter (faceLoop p · ≠ 0) ⊆
      {.inl p, .inl (p.1, finRotate L p.2), .inr p, .inr ((finRotate L).symm p.1, p.2)} := by
    intro q hq
    rw [mem_filter] at hq
    obtain ⟨-, hq⟩ := hq
    simp only [mem_insert, mem_singleton]
    rcases q with ⟨i, j⟩ | ⟨i, j⟩
    · change (Pi.single p 1 : Site L → F2) (i, j) +
        (Pi.single p 1 : Site L → F2) (i, (finRotate L).symm j) ≠ 0 at hq
      by_cases h1 : (i, j) = p
      · left; rw [h1]
      · right; left
        have h2 : (i, (finRotate L).symm j) = p := by
          by_contra h2
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at hq
          exact hq rfl
        rw [← h2, Equiv.apply_symm_apply]
    · change (Pi.single p 1 : Site L → F2) (i, j) +
        (Pi.single p 1 : Site L → F2) (finRotate L i, j) ≠ 0 at hq
      by_cases h1 : (i, j) = p
      · right; right; left; rw [h1]
      · right; right; right
        have h2 : (finRotate L i, j) = p := by
          by_contra h2
          rw [Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero] at hq
          exact hq rfl
        rw [← h2, Equiv.symm_apply_apply]
  exact (card_le_card hsub).trans card_le_four

/-- The boundary of a face is a cycle with four edges. -/
theorem hammingNorm_faceLoop (hL : 4 ≤ L) (p : Site L) : hammingNorm (faceLoop p) = 4 :=
  le_antisymm (hammingNorm_faceLoop_le p) (four_le_hammingNorm_of_boundary_eq_zero hL
    (boundary_faceLoop (by omega) p) (faceLoop_ne_zero (by omega) p))

/-- The classical cycle code: words with no endpoint at any vertex (`X`) check. -/
def cycleCode (L : ℕ) (hL : 2 ≤ L) : LinearCode F2 (Edge L) :=
  LinearCode.ofCheck (hgpHX (ringRepCheck L hL) (ringRepCheck L hL))

/-- The classical cocycle code: words with no endpoint at any face (`Z`) check. -/
def cocycleCode (L : ℕ) (hL : 2 ≤ L) : LinearCode F2 (Edge L) :=
  LinearCode.ofCheck (hgpHZ (ringRepCheck L hL) (ringRepCheck L hL))

theorem mem_cycleCode (hL : 2 ≤ L) (e : Edge L → F2) : e ∈ cycleCode L hL ↔ boundary e = 0 := by
  rw [cycleCode, LinearCode.mem_ofCheck, checks_mulVec_eq_boundary]

theorem mem_cocycleCode (hL : 2 ≤ L) (e : Edge L → F2) :
    e ∈ cocycleCode L hL ↔ boundary (dualChain e) = 0 := by
  rw [cocycleCode, LinearCode.mem_ofCheck, zChecks_mulVec_eq_plaquetteBoundary]
  constructor
  · intro h
    funext v
    have := congrFun h v.swap
    simpa [plaquetteBoundary] using this
  · intro h
    funext p
    simp [plaquetteBoundary, h]

/-- **The cycle code of the toric code has distance `4`** for `L ≥ 4`. -/
theorem minDist_cycleCode (hL : 4 ≤ L) :
    ClassicalCode.minDist ((cycleCode L (by omega) : Set (Edge L → F2))) = 4 := by
  have hL2 : 2 ≤ L := by omega
  apply le_antisymm
  · have p : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have := LinearCode.minDist_le_hammingNorm (cycleCode L hL2)
      ((mem_cycleCode hL2 _).mpr (boundary_faceLoop hL2 p)) (faceLoop_ne_zero hL2 p)
    rwa [hammingNorm_faceLoop hL p] at this
  · have := (LinearCode.natCast_le_minDist_iff (cycleCode L hL2) (d := 4)).mpr
      fun x hx hx0 => four_le_hammingNorm_of_boundary_eq_zero hL ((mem_cycleCode hL2 x).mp hx)
        hx0
    exact_mod_cast this

/-- **The cocycle code of the toric code has distance `4`** for `L ≥ 4`. -/
theorem minDist_cocycleCode (hL : 4 ≤ L) :
    ClassicalCode.minDist ((cocycleCode L (by omega) : Set (Edge L → F2))) = 4 := by
  have hL2 : 2 ≤ L := by omega
  apply le_antisymm
  · have p : Site L := (⟨0, by omega⟩, ⟨0, by omega⟩)
    have hmem : dualChain (faceLoop p) ∈ cocycleCode L hL2 := by
      rw [mem_cocycleCode, dualChain_dualChain]
      exact boundary_faceLoop hL2 p
    have hne : dualChain (faceLoop p) ≠ 0 := by
      intro h
      apply faceLoop_ne_zero hL2 p
      rw [← dualChain_dualChain (faceLoop p), h]
      rfl
    have := LinearCode.minDist_le_hammingNorm (cocycleCode L hL2) hmem hne
    rwa [hammingNorm_dualChain, hammingNorm_faceLoop hL p] at this
  · have := (LinearCode.natCast_le_minDist_iff (cocycleCode L hL2) (d := 4)).mpr
      fun x hx hx0 => by
        have hne : dualChain x ≠ 0 := by
          intro h
          apply hx0
          rw [← dualChain_dualChain x, h]
          rfl
        have := four_le_hammingNorm_of_boundary_eq_zero hL ((mem_cocycleCode hL2 x).mp hx) hne
        rwa [hammingNorm_dualChain] at this
    exact_mod_cast this

/-- For `L = 3` the bound fails: a straight non-contractible loop has three edges. -/
theorem minDist_cycleCode_three :
    ClassicalCode.minDist ((cycleCode 3 (by omega) : Set (Edge 3 → F2))) ≤ 3 := by
  let e : Edge 3 → F2 := Sum.elim (fun p => if p.2 = 0 then 1 else 0) 0
  have hb : boundary e = 0 := by
    funext ⟨i, j⟩
    rw [boundary_apply]
    simp only [e, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
    exact CharTwo.add_self_eq_zero _
  have hne : e ≠ 0 := fun h => by simpa [e] using congrFun h (.inl (0, 0))
  have hw : hammingNorm e = 3 := by decide
  have := LinearCode.minDist_le_hammingNorm (cycleCode 3 (by omega))
    ((mem_cycleCode (by omega) e).mpr hb) hne
  rwa [hw] at this

end Toric

namespace Planar

/-- The qubits of `surfaceCode m`. -/
abbrev Q (m : ℕ) : Type := (Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)

/-- The cycle code of the planar patch `surfaceCode m`: the kernel of its vertex checks. -/
def cycleCode (m : ℕ) : LinearCode F2 ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) :=
  LinearCode.ofCheck (hgpHX (openRepCheck m) (openRepCheck m))

/-- The cocycle code of the planar patch `surfaceCode m`: the kernel of its face checks. -/
def cocycleCode (m : ℕ) : LinearCode F2 ((Fin (m + 1) × Fin (m + 1)) ⊕ (Fin m × Fin m)) :=
  LinearCode.ofCheck (hgpHZ (openRepCheck m) (openRepCheck m))

theorem openRepCheck_zero_left (m : ℕ) (j : Fin (m + 2)) :
    openRepCheck (m + 1) 0 j = if j.val = 0 ∨ j.val = 1 then 1 else 0 := by
  simp [openRepCheck]

theorem openRepCheck_zero_right (m : ℕ) (i : Fin (m + 1)) :
    openRepCheck (m + 1) i 0 = if i.val = 0 then 1 else 0 := by
  simp only [openRepCheck, Matrix.of_apply, Fin.val_zero]
  congr 1
  apply propext
  omega

/-- **A planar patch has classical distance at most `3`** in its cycle code: the incomplete face
at a rough boundary has three edges. The value `4` printed in §17.3.2 holds only away from the
boundaries. -/
theorem minDist_cycleCode_le_three (m : ℕ) :
    ClassicalCode.minDist ((cycleCode (m + 1) : Set (Q (m + 1) → F2))) ≤ 3 := by
  set H := openRepCheck (m + 1)
  let w := hgpHZ H H (0, 0)
  have hmem : w ∈ cycleCode (m + 1) := by
    rw [cycleCode, LinearCode.mem_ofCheck]
    funext i
    have := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) i) (0, 0)
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w] using this
  have hne : w ≠ 0 := by
    intro h
    have := congrFun h (.inl (0, 0))
    simp [w, H, openRepCheck_zero_left] at this
  have hw : hammingNorm w ≤ 3 := by
    have hsub : univ.filter (w · ≠ 0) ⊆ {.inl (0, 0), .inl (0, 1), .inr (0, 0)} := by
      intro q hq
      obtain ⟨-, hq⟩ := mem_filter.mp hq
      simp only [mem_insert, mem_singleton]
      rcases q with ⟨a, b⟩ | ⟨a, b⟩
      · simp only [w, hgpHZ_apply_inl, H, openRepCheck_zero_left] at hq
        split_ifs at hq with h1 h2
        · subst h1
          rcases h2 with h2 | h2
          · left; congr; exact Fin.ext h2
          · right; left; congr; exact Fin.ext h2
        · exact absurd rfl hq
        · exact absurd rfl hq
      · simp only [w, hgpHZ_apply_inr, H, openRepCheck_zero_right] at hq
        split_ifs at hq with h1 h2
        · subst h1
          right; right; congr; exact Fin.ext h2
        · exact absurd rfl hq
        · exact absurd rfl hq
    exact (card_le_card hsub).trans card_le_three
  exact (LinearCode.minDist_le_hammingNorm _ hmem hne).trans (by exact_mod_cast hw)

/-- **The cocycle code of a planar patch has distance at most `3`**: the vertex check at a
smooth boundary has three edges. -/
theorem minDist_cocycleCode_le_three (m : ℕ) :
    ClassicalCode.minDist ((cocycleCode (m + 1) : Set (Q (m + 1) → F2))) ≤ 3 := by
  set H := openRepCheck (m + 1)
  let w := hgpHX H H (0, 0)
  have hmem : w ∈ cocycleCode (m + 1) := by
    rw [cocycleCode, LinearCode.mem_ofCheck]
    funext i
    have := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) (0, 0)) i
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, w, mul_comm] using this
  have hne : w ≠ 0 := by
    intro h
    have := congrFun h (.inl (0, 0))
    simp [w, H, openRepCheck_zero_right] at this
  have hw : hammingNorm w ≤ 3 := by
    have hsub : univ.filter (w · ≠ 0) ⊆ {.inl (0, 0), .inl (1, 0), .inr (0, 0)} := by
      intro q hq
      obtain ⟨-, hq⟩ := mem_filter.mp hq
      simp only [mem_insert, mem_singleton]
      rcases q with ⟨a, b⟩ | ⟨a, b⟩
      · simp only [w, hgpHX_apply_inl, H, openRepCheck_zero_left] at hq
        split_ifs at hq with h1 h2
        · subst h1
          rcases h2 with h2 | h2
          · left; congr; exact Fin.ext h2
          · right; left; congr; exact Fin.ext h2
        · exact absurd rfl hq
        · exact absurd rfl hq
      · simp only [w, hgpHX_apply_inr, H, openRepCheck_zero_right] at hq
        split_ifs at hq with h1 h2
        · subst h1
          right; right; congr; exact Fin.ext h2
        · exact absurd rfl hq
        · exact absurd rfl hq
    exact (card_le_card hsub).trans card_le_three
  exact (LinearCode.minDist_le_hammingNorm _ hmem hne).trans (by exact_mod_cast hw)

end Planar

namespace Checkerboard

/-- A square of the checkerboard. -/
abbrev Cell := ℤ × ℤ

/-- Black squares hold logical data patches; white squares hold ancilla patches. -/
def IsData (p : Cell) : Prop := Even (p.1 + p.2)

/-- The two boundary types of a surface-code patch. -/
inductive Boundary
  | rough
  | smooth
  deriving DecidableEq

/-- The boundary shared by two squares when every patch has rough vertical (left and right)
boundaries and smooth horizontal (top and bottom) boundaries; `none` if the squares are not
edge-adjacent. -/
def shared (p q : Cell) : Option Boundary :=
  if q = (p.1 + 1, p.2) ∨ q = (p.1 - 1, p.2) then some .rough
  else if q = (p.1, p.2 + 1) ∨ q = (p.1, p.2 - 1) then some .smooth
  else none

/-- **The checkerboard CNOT layout.** For a data patch `c` and a diagonally adjacent square `t`,
`t` is also a data patch, and the square `a` directly above or below `c` in the direction of
`t` is an ancilla patch that shares a smooth boundary with `c` (for the `Z̄_C Z̄_A` merge) and
a rough boundary with `t` (for the `X̄_T X̄_A` merge). -/
theorem cnot_layout (c : Cell) (hc : IsData c) (dx dy : ℤ) (hdx : dx = 1 ∨ dx = -1)
    (hdy : dy = 1 ∨ dy = -1) :
    IsData (c.1 + dx, c.2 + dy) ∧ ¬ IsData (c.1, c.2 + dy) ∧
      shared c (c.1, c.2 + dy) = some .smooth ∧
      shared (c.1, c.2 + dy) (c.1 + dx, c.2 + dy) = some .rough := by
  obtain ⟨k, hk⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases hdx with rfl | rfl <;> rcases hdy with rfl | rfl
    · exact ⟨k + 1, by simp only; omega⟩
    · exact ⟨k, by simp only; omega⟩
    · exact ⟨k, by simp only; omega⟩
    · exact ⟨k - 1, by simp only; omega⟩
  · rintro ⟨k', hk'⟩
    rcases hdy with rfl | rfl <;> simp only at hk' <;> omega
  · rcases hdy with rfl | rfl
    · simp [shared, Prod.ext_iff]
    · simp [shared, Prod.ext_iff, sub_eq_add_neg]
  · rcases hdx with rfl | rfl
    · simp [shared, Prod.ext_iff]
    · simp [shared, Prod.ext_iff, sub_eq_add_neg]

/-- The placement in the text: control in the upper left, target in the lower right, and the
ancilla directly below the control. -/
theorem book_cnot_down (x y : ℤ) (hc : IsData (x, y + 1)) :
    IsData (x + 1, y) ∧ ¬ IsData (x, y) ∧ shared (x, y + 1) (x, y) = some .smooth ∧
      shared (x, y) (x + 1, y) = some .rough := by
  have h := cnot_layout (x, y + 1) hc 1 (-1) (.inl rfl) (.inr rfl)
  simpa using h

/-- The reverse placement in the text: control in the lower right, target in the upper left,
and the ancilla directly above the control. -/
theorem book_cnot_up (x y : ℤ) (hc : IsData (x + 1, y)) :
    IsData (x, y + 1) ∧ ¬ IsData (x + 1, y + 1) ∧
      shared (x + 1, y) (x + 1, y + 1) = some .smooth ∧
      shared (x + 1, y + 1) (x, y + 1) = some .rough := by
  have h := cnot_layout (x + 1, y) hc (-1) 1 (.inr rfl) (.inl rfl)
  simpa using h

end Checkerboard
