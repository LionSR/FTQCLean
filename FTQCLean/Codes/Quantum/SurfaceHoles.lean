/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.BoundedSurfaceCodes
import FTQCLean.Codes.Quantum.PlanarBoundaries

/-!
# Planar surface codes with holes: distances and the example of Fig. 17.12

Gottesman (§17.1.4, 2026 draft, pp. 334–335) leaves holes in a planar surface code to encode
more qubits: "Some of the holes consist of rough boundaries and some consist of smooth
boundaries", the logical operators either stretch between holes (or from a hole to the outer
boundary) or circle holes, and "the distance of the code is then either the smallest distance
between holes of the same type or between a hole and an outer boundary of the same type, or it is
the circumference of the smallest hole". Fig. 17.12 shows two smooth holes in a patch with smooth
outer boundary, with a logical `Z̄₁` of eight `Z`'s around a hole and a logical `X̄₂` of three
`X`'s from a hole to the outer boundary: "The code pictured has distance 3."

The general theory (number of logical qubits, the exact distance formula for holes of any size
and type) is in `BoundedSurfaceCodes.lean`. This file gives the distance of planar codes with
holes in the square lattice.

## Main results

* `SurfaceHoles.exists_faces_of_mem_C_X_dual`, `SurfaceHoles.exists_hole_of_mem_C_Z_dual`: in
  `Planar.holeCode` (the smooth patch with single-face smooth holes) a logical `Z` operator is
  the boundary of a set of faces containing a hole, and a logical `X` operator ends on a hole.
* `SurfaceHoles.le_zDistance_holeCode`, `SurfaceHoles.le_xDistance_holeCode`,
  `SurfaceHoles.xDistance_holeCode_le`: distance bounds for planar codes with holes from
  edge-disjoint dual paths (hole to outer boundary) and edge-disjoint loops around each hole.
* `SurfaceHoles.roughHoleCode`, `SurfaceHoles.numLogical_roughHoleCode`: rough holes, as the
  code of the dual lattice; `h` rough holes give `h` logical qubits.
* `SurfaceHoles.Fig1712.numLogical`, `SurfaceHoles.Fig1712.zDistance`,
  `SurfaceHoles.Fig1712.xDistance`, `SurfaceHoles.Fig1712.distance`: two single-face smooth holes
  in a `5 × 8` patch give a `[[93, 2, 3]]` code (`Z` distance `4`, the circumference of a hole;
  `X` distance `3`, the distance from a hole to the outer boundary); `rough_parameters`: the same
  with rough holes and rough outer boundary.
* `SurfaceHoles.Fig1712Large.numLogical`, `SurfaceHoles.Fig1712Large.zDistance`,
  `SurfaceHoles.Fig1712Large.xDistance`, `SurfaceHoles.Fig1712Large.distance`: **Fig. 17.12 with
  larger holes**. Two `2 × 2` smooth holes (their inner vertex and four inner edges removed) in a
  `10 × 6` patch with smooth outer boundary, as a `BoundedSurface.Cellulation` of the sphere: a
  `[[128, 2, 3]]` code whose shortest logical `Z` is the loop of eight `Z`'s around a hole and
  whose shortest logical `X` is a string of three `X`'s from a hole to the outer boundary, as
  drawn. `dual_parameters`: the dual surface, with rough holes and a rough outer boundary, is also
  `[[128, 2, 3]]`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
§17.1.4 (Fig. 17.12).
-/

open Finset Matrix

namespace SurfaceHoles

open Planar

/-! ### Lower bounds from disjoint witnesses -/

open BoundedSurface (le_hammingNorm_of_disjoint)

/-- A CSS code with no logical qubit has no nontrivial logical `X` operator. -/
theorem mem_C_X_of_numLogical_eq_zero {ι : Type*} [Fintype ι] (C : CSSCode ι)
    (h0 : C.toStabCode.numLogical = 0) {x : ι → F2} (hx : x ∈ C.C_Z.dual) : x ∈ C.C_X :=
  BoundedSurface.mem_C_Z_of_numLogical_eq_zero C.dual (by rw [CSSCode.numLogical_dual, h0]) hx

/-! ### Smooth holes in a planar patch -/

section Holes

variable {a b : ℕ}

/-- The smooth patch without holes. -/
abbrev smoothCode (a b : ℕ) : CSSCode (SmoothQubit a b) :=
  patch a b .smooth .smooth .smooth .smooth

theorem smoothCode_eq (a b : ℕ) :
    smoothCode a b = CSSCode.ofCheck (smoothHX a b) (smoothHZ a b)
      (hgpHX_mul_hgpHZ_transpose (openRepCheck a)ᵀ (openRepCheck b)) := rfl

/-- Removing faces does not change the `X` checks. -/
theorem holeCode_C_X (F : Finset (Fin a × Fin b)) :
    (holeCode a b F).C_X = (smoothCode a b).C_X := rfl

/-- **Every logical `Z` operator of a patch with smooth holes is the boundary of a set of
faces**: on the patch without holes every cycle bounds. -/
theorem exists_faces_of_mem_C_X_dual (F : Finset (Fin a × Fin b)) {z : SmoothQubit a b → F2}
    (hz : z ∈ (holeCode a b F).C_X.dual) : ∃ c : Fin a × Fin b → F2, c ᵥ* smoothHZ a b = z := by
  rw [holeCode_C_X] at hz
  have := BoundedSurface.mem_C_Z_of_numLogical_eq_zero _ (numLogical_smooth_patch a b) hz
  change z ∈ LinearCode.ofGenerator (smoothHZ a b) at this
  rwa [LinearCode.mem_ofGenerator] at this

/-- A boundary of faces is a stabilizer of the code with holes `F` exactly when it can be
written with no hole. -/
theorem vecMul_mem_C_Z_iff (F : Finset (Fin a × Fin b)) (c : Fin a × Fin b → F2) :
    c ᵥ* smoothHZ a b ∈ (holeCode a b F).C_Z ↔ ∀ f ∈ F, c f = 0 := by
  rw [holeCode, CSSCode.ofCheck_C_Z, holeHZ, BoundedSurface.mem_ofGenerator_submatrix_iff]
  constructor
  · rintro ⟨c', hc', heq⟩
    have hli := linearIndependent_smoothHZ a b
    have : c' = c := by
      have h0 : (c' - c) ᵥ* smoothHZ a b = 0 := by rw [sub_vecMul, heq, sub_self]
      have := Fintype.linearIndependent_iff.1 hli (c' - c) (by
        rw [← h0]; ext q; simp [Matrix.vecMul, dotProduct, Finset.sum_apply, Matrix.row])
      funext f; exact sub_eq_zero.1 (this f)
    subst this
    exact hc'
  · intro h
    exact ⟨c, h, rfl⟩

/-- **A logical `X` operator of a patch with smooth holes must end on a hole**: if it is not a
stabilizer, its dual boundary meets some hole. -/
theorem exists_hole_of_mem_C_Z_dual (F : Finset (Fin a × Fin b)) {x : SmoothQubit a b → F2}
    (hx : x ∈ (holeCode a b F).C_Z.dual) (hnt : x ∉ (holeCode a b F).C_X) :
    ∃ f ∈ F, (smoothHZ a b *ᵥ x) f = 1 ∧ ∀ g ∉ F, (smoothHZ a b *ᵥ x) g = 0 := by
  rw [holeCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hx
  have hout : ∀ g ∉ F, (smoothHZ a b *ᵥ x) g = 0 := fun g hg => congrFun hx ⟨g, hg⟩
  by_cases hex : ∃ f ∈ F, (smoothHZ a b *ᵥ x) f = 1
  · obtain ⟨f, hf, h1⟩ := hex
    exact ⟨f, hf, h1, hout⟩
  exfalso
  apply hnt
  rw [holeCode_C_X]
  apply mem_C_X_of_numLogical_eq_zero _ (numLogical_smooth_patch a b)
  change x ∈ (LinearCode.ofGenerator (smoothHZ a b)).dual
  rw [LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
  funext g
  by_cases hg : g ∈ F
  · rcases F2.eq_zero_or_eq_one ((smoothHZ a b *ᵥ x) g) with h | h
    · exact h
    · exact absurd ⟨g, hg, h⟩ hex
  · exact hout g hg

/-- **Lower bound on the `Z` distance from dual paths.** If from every hole there are `d`
edge-disjoint dual paths to the outer smooth boundary (`X` strings whose only dual defect is the
hole), every nontrivial logical `Z` operator crosses each of them, so has weight at least `d`. -/
theorem le_zDistance_holeCode (F : Finset (Fin a × Fin b)) {d : ℕ}
    (cert : ∀ f ∈ F, ∃ P : Fin d → SmoothQubit a b → F2,
      (∀ j, smoothHZ a b *ᵥ P j = Pi.single f 1) ∧
        ∀ i j, i ≠ j → ∀ q, P i q = 0 ∨ P j q = 0) :
    (d : ℕ∞) ≤ (holeCode a b F).zDistance := by
  refine CSSCode.le_zDistance_iff.2 fun z hz hw => ?_
  obtain ⟨c, rfl⟩ := exists_faces_of_mem_C_X_dual F hz
  rw [vecMul_mem_C_Z_iff]
  by_contra hno
  push Not at hno
  obtain ⟨f, hf, hcf⟩ := hno
  obtain ⟨P, hP, hdisj⟩ := cert f hf
  refine absurd (le_hammingNorm_of_disjoint P hdisj _ fun j => ?_) (not_le.2 hw)
  rw [← Matrix.dotProduct_mulVec, hP j, dotProduct_single, mul_one]
  exact hcf

/-- **Lower bound on the `X` distance from loops around the holes.** If every hole is
surrounded by `d` edge-disjoint loops (boundaries of sets of faces containing that hole and no
other), every nontrivial logical `X` operator crosses each of them, so has weight at least `d`. -/
theorem le_xDistance_holeCode (F : Finset (Fin a × Fin b)) {d : ℕ}
    (cert : ∀ f ∈ F, ∃ A : Fin d → Fin a × Fin b → F2,
      (∀ j, A j f = 1) ∧ (∀ j, ∀ g ∈ F, g ≠ f → A j g = 0) ∧
        ∀ i j, i ≠ j → ∀ q, (A i ᵥ* smoothHZ a b) q = 0 ∨ (A j ᵥ* smoothHZ a b) q = 0) :
    (d : ℕ∞) ≤ (holeCode a b F).xDistance := by
  refine CSSCode.le_xDistance_iff.2 fun x hx hw => ?_
  by_contra hnt
  obtain ⟨f, hf, hxf, hout⟩ := exists_hole_of_mem_C_Z_dual F hx hnt
  obtain ⟨A, hAf, hAF, hdisj⟩ := cert f hf
  refine absurd (le_hammingNorm_of_disjoint (fun j => A j ᵥ* smoothHZ a b) hdisj _
    fun j => ?_) (not_le.2 hw)
  rw [dotProduct_comm, ← Matrix.dotProduct_mulVec, dotProduct,
    Finset.sum_eq_single f, hAf j, hxf, one_mul]
  · exact one_ne_zero
  · intro g _ hgf
    by_cases hg : g ∈ F
    · rw [hAF j g hg hgf, zero_mul]
    · rw [hout g hg, mul_zero]
  · exact fun h => absurd (Finset.mem_univ f) h

/-- **A dual path from a hole to the outer boundary is a logical `X` operator**: an `X` string
whose only dual defect is the removed face `f` commutes with the stabilizer and anticommutes with
the loop around `f`. -/
theorem xDistance_holeCode_le (F : Finset (Fin a × Fin b)) {f : Fin a × Fin b} (hf : f ∈ F)
    {x : SmoothQubit a b → F2} (hx : smoothHZ a b *ᵥ x = Pi.single f 1) :
    (holeCode a b F).xDistance ≤ hammingNorm x := by
  refine iInf_le_of_le ⟨x, ?_, ?_⟩ le_rfl
  · rw [holeCode, CSSCode.ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    funext g
    change (smoothHZ a b *ᵥ x) g.val = 0
    have hg : g.val ≠ f := fun h => g.property (h ▸ hf)
    rw [hx, Pi.single_eq_of_ne hg]
  · intro hmem
    obtain ⟨hloop, -, -⟩ := hole_loop_logical a b F hf
    have h0 := LinearCode.mem_dual.1 hloop x hmem
    have h1 : x ⬝ᵥ (smoothHZ a b).row f = (smoothHZ a b *ᵥ x) f := by
      rw [dotProduct_comm]; rfl
    rw [h1, hx, Pi.single_eq_same] at h0
    exact one_ne_zero h0

end Holes

/-! ### Rough holes -/

/-- **A planar code with rough holes**: the code of the dual lattice of `holeCode a b F`. The
smooth outer boundary becomes rough, and every removed face `Z_f` (a smooth hole) becomes a
removed vertex `X_v` of the dual lattice, a rough hole (§17.1.4: the dual of a smooth boundary is
a rough boundary, `BoundedSurface.Cellulation.code_dual`). -/
abbrev roughHoleCode (a b : ℕ) (F : Finset (Fin a × Fin b)) : CSSCode (SmoothQubit a b) :=
  (holeCode a b F).dual

/-- `h` rough holes in a rough patch give `h` logical qubits. -/
theorem numLogical_roughHoleCode (a b : ℕ) (F : Finset (Fin a × Fin b)) :
    (roughHoleCode a b F).toStabCode.numLogical = F.card := by
  rw [CSSCode.numLogical_dual, numLogical_holeCode]

/-! ### Fast certificates

The kernel decides `∀ x ∈ l, p x` on a list by a recursion that is slow; a Boolean `List.all`
over a representative list of `Finset.univ` is much faster. -/

/-- `∀ x ∈ s, p x` as a Boolean, by `List.all` on a representative list. -/
private def mAll {α : Type*} (s : Multiset α) (p : α → Bool) : Bool :=
  Quot.liftOn s (fun l => l.all p) fun _ _ h => List.Perm.all_eq h

private theorem of_mAll {α : Type*} [Fintype α] {p : α → Bool}
    (h : mAll (Finset.univ : Finset α).val p = true) (x : α) : p x = true := by
  obtain ⟨l, hl⟩ := Quot.exists_rep (Finset.univ : Finset α).val
  have hx : x ∈ l := by
    have := Finset.mem_univ x
    rw [← Finset.mem_val, ← hl] at this
    exact this
  rw [← hl] at h
  exact List.all_eq_true.1 h x hx

/-- Indicators of lists with no element in common have disjoint supports. -/
private theorem disj_of_nodup {E G : Type*} {d : ℕ} (f : E → G) (ind : List G → E → F2)
    (hind : ∀ l q, ind l q ≠ 0 → f q ∈ l) (P : Fin d → E → F2) (L : Fin d → List G)
    (hP : ∀ i, P i = ind (L i)) (h : (List.ofFn L).flatten.Nodup) :
    ∀ i j, i ≠ j → ∀ q, P i q = 0 ∨ P j q = 0 := by
  intro i j hij q
  rw [List.nodup_flatten, List.pairwise_ofFn] at h
  rw [hP, hP, or_iff_not_imp_left]
  intro hi
  by_contra hj
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact h.2 hlt (hind _ _ hi) (hind _ _ hj)
  · exact h.2 hlt (hind _ _ hj) (hind _ _ hi)

/-- Pairwise disjoint supports, from at most one nonzero value at each point. -/
private theorem disj_of_countP {E : Type*} [Fintype E] {d : ℕ} (P : Fin d → E → F2)
    (h : mAll (Finset.univ : Finset E).val
      (fun q => decide ((List.finRange d).countP (fun j => P j q != 0) ≤ 1)) = true) :
    ∀ i j, i ≠ j → ∀ q, P i q = 0 ∨ P j q = 0 := by
  intro i j hij q
  by_contra hc
  push Not at hc
  have h1 := of_decide_eq_true (of_mAll h q)
  rw [List.countP_eq_length_filter] at h1
  have hsub : ({i, j} : Finset (Fin d)) ⊆
      ((List.finRange d).filter fun j => P j q != 0).toFinset := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl <;> simp [hc.1, hc.2]
  have := (Finset.card_le_card hsub).trans (List.toFinset_card_le _)
  rw [Finset.card_pair hij] at this
  omega

/-- A sum of points of `ℤ₂^V` vanishes when every point occurs an even number of times. -/
private theorem sum_single_eq_zero {V : Type*} [DecidableEq V] [BEq V] [LawfulBEq V]
    (l : List V) (h : ∀ v ∈ l, Even (l.count v)) :
    (l.map fun v => (Pi.single v 1 : V → F2)).sum = 0 := by
  funext v
  have hc : ∀ l : List V,
      (l.map fun v => (Pi.single v 1 : V → F2)).sum v = (l.count v : F2) := by
    intro l
    induction l with
    | nil => simp
    | cons w l ih =>
      rw [List.map_cons, List.sum_cons, Pi.add_apply, ih, List.count_cons, Nat.cast_add]
      by_cases hvw : v = w
      · subst hvw; simp [add_comm]
      · simp [hvw, Ne.symm hvw]
  rw [hc, Pi.zero_apply]
  by_cases hv : v ∈ l
  · exact (ZMod.natCast_eq_zero_iff_even).2 (h v hv)
  · rw [List.count_eq_zero_of_not_mem hv, Nat.cast_zero]

/-- The incidence of a vertex and an edge, by a Boolean. -/
private theorem incid_eq_ite {V E : Type*} [DecidableEq V] (ends : E → V × V) (v : V) (e : E) :
    BoundedSurface.incid ends v e =
      if (decide (v = (ends e).1) ^^ decide (v = (ends e).2)) then 1 else 0 := by
  simp only [BoundedSurface.incid, EndpointPairing.mark, Pi.add_apply, Pi.single_apply]
  by_cases h1 : v = (ends e).1 <;> by_cases h2 : v = (ends e).2
  · rw [ite_eq_left h1, ite_eq_left h2, decide_eq_true h1, decide_eq_true h2]; rfl
  · rw [ite_eq_left h1, ite_eq_right h2, decide_eq_true h1, decide_eq_false h2]; rfl
  · rw [ite_eq_right h1, ite_eq_left h2, decide_eq_false h1, decide_eq_true h2]; rfl
  · rw [ite_eq_right h1, ite_eq_right h2, decide_eq_false h1, decide_eq_false h2]; rfl

private theorem sum_ite_eq_zero {E : Type*} (l : List E) (P : E → Bool)
    (h : l.countP P % 2 = 0) : (l.map fun e => (if P e then 1 else 0 : F2)).sum = 0 := by
  have : (l.map fun e => (if P e then 1 else 0 : F2)).sum = (l.countP P : F2) := by
    clear h
    induction l with
    | nil => simp
    | cons e l ih =>
      rw [List.map_cons, List.sum_cons, ih, List.countP_cons]
      cases P e <;> simp [add_comm]
  rw [this]
  exact (ZMod.natCast_eq_zero_iff_even).2 (Nat.even_iff.2 h)

/-- A sum over the edges is a sum over the edges at a vertex `v`, if `nbr v` lists them. -/
private theorem sum_incid_eq {W E : Type*} [Fintype E] [DecidableEq W]
    (ends : E → W × W) (nbr : W → List E) (v : W) (hnd : (nbr v).Nodup)
    (hn : ∀ e, e ∈ nbr (ends e).1 ∧ e ∈ nbr (ends e).2) (X : E → F2) :
    ∑ e, BoundedSurface.incid ends v e * X e =
      ((nbr v).map fun e => BoundedSurface.incid ends v e * X e).sum := by
  classical
  rw [← List.sum_toFinset _ hnd]
  refine (Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_).symm
  rw [List.mem_toFinset] at he
  have h1 : v ≠ (ends e).1 := fun h => he (h ▸ (hn e).1)
  have h2 : v ≠ (ends e).2 := fun h => he (h ▸ (hn e).2)
  simp [BoundedSurface.incid, EndpointPairing.mark, h1, h2]

/-! ### Fig. 17.12 -/

namespace Fig1712

/-- The two holes of Fig. 17.12 in a patch of `5 × 8` faces with smooth outer boundary: each is
two faces away from the outer boundary and the two are two faces apart. -/
def holes : Finset (Fin 5 × Fin 8) := {(2, 2), (2, 5)}

/-- The indicator of a list of qubits. -/
def ind (l : List (SmoothQubit 5 8)) : SmoothQubit 5 8 → F2 := fun q => if q ∈ l then 1 else 0

/-- The indicator of a rectangle of faces. -/
def box (r₀ r₁ c₀ c₁ : ℕ) : Fin 5 × Fin 8 → F2 := fun g =>
  if r₀ ≤ g.1.val ∧ g.1.val ≤ r₁ ∧ c₀ ≤ g.2.val ∧ g.2.val ≤ c₁ then 1 else 0

/-- Four edge-disjoint dual paths from the left hole to the outer boundary: up, down, left, and
right-then-up. -/
def pathsLeft : Fin 4 → SmoothQubit 5 8 → F2 :=
  ![ind [.inr (2, 2), .inr (1, 2), .inr (0, 2)], ind [.inr (3, 2), .inr (4, 2), .inr (5, 2)],
    ind [.inl (2, 2), .inl (2, 1), .inl (2, 0)],
    ind [.inl (2, 3), .inr (2, 3), .inr (1, 3), .inr (0, 3)]]

/-- Four edge-disjoint dual paths from the right hole to the outer boundary: up, down, right,
and left-then-down. -/
def pathsRight : Fin 4 → SmoothQubit 5 8 → F2 :=
  ![ind [.inr (2, 5), .inr (1, 5), .inr (0, 5)], ind [.inr (3, 5), .inr (4, 5), .inr (5, 5)],
    ind [.inl (2, 6), .inl (2, 7), .inl (2, 8)],
    ind [.inl (2, 5), .inr (3, 4), .inr (4, 4), .inr (5, 4)]]

/-- Three nested rectangles of faces around the left hole, avoiding the right hole. -/
def loopsLeft : Fin 3 → Fin 5 × Fin 8 → F2 := ![box 2 2 2 2, box 1 3 1 3, box 0 4 0 4]

/-- Three nested rectangles of faces around the right hole, avoiding the left hole. -/
def loopsRight : Fin 3 → Fin 5 × Fin 8 → F2 := ![box 2 2 5 5, box 1 3 4 6, box 0 4 3 7]

/-- `smoothHZ 5 8 *ᵥ ind l` is a sum of columns; checked pointwise. -/
private theorem mulVec_ind_eq_single (l : List (SmoothQubit 5 8)) (f : Fin 5 × Fin 8)
    (hl : l.Nodup)
    (h : mAll (Finset.univ : Finset (Fin 5 × Fin 8)).val
      (fun x => decide ((l.map fun q => smoothHZ 5 8 x q).sum =
        (Pi.single f 1 : Fin 5 × Fin 8 → F2) x)) = true) :
    smoothHZ 5 8 *ᵥ ind l = Pi.single f 1 := by
  funext x
  rw [← of_decide_eq_true (of_mAll h x)]
  simp only [mulVec, dotProduct, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter, ← List.sum_toFinset _ hl]
  congr 1
  ext q
  simp

/-- `c ᵥ* smoothHZ 5 8`, summed over the faces of one row or one column only. -/
private def vecMulHZ (c : Fin 5 × Fin 8 → F2) : SmoothQubit 5 8 → F2
  | .inl (r, j) => ∑ i, c (r, i) * openRepCheck 8 i j
  | .inr (r, j) => ∑ i, c (i, j) * openRepCheck 5 i r

private theorem vecMul_smoothHZ_eq (c : Fin 5 × Fin 8 → F2) : c ᵥ* smoothHZ 5 8 = vecMulHZ c := by
  funext q
  rcases q with ⟨r, j⟩ | ⟨r, j⟩ <;>
    simp [vecMulHZ, smoothHZ, vecMul, dotProduct, Fintype.sum_prod_type]

theorem paths_cert : ∀ f ∈ holes, ∃ P : Fin 4 → SmoothQubit 5 8 → F2,
    (∀ j, smoothHZ 5 8 *ᵥ P j = Pi.single f 1) ∧ ∀ i j, i ≠ j → ∀ q, P i q = 0 ∨ P j q = 0 := by
  intro f hf
  simp only [holes, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · refine ⟨pathsLeft, fun j => ?_, disj_of_nodup id ind
      (fun _ _ h => by_contra fun hn => h (ite_eq_right_of_eq_false _ _ (eq_false hn))) _
      ![_, _, _, _] (fun i => by fin_cases i <;> rfl) (by decide +kernel)⟩
    fin_cases j <;> exact mulVec_ind_eq_single _ _ (by decide) (by decide +kernel)
  · refine ⟨pathsRight, fun j => ?_, disj_of_nodup id ind
      (fun _ _ h => by_contra fun hn => h (ite_eq_right_of_eq_false _ _ (eq_false hn))) _
      ![_, _, _, _] (fun i => by fin_cases i <;> rfl) (by decide +kernel)⟩
    fin_cases j <;> exact mulVec_ind_eq_single _ _ (by decide) (by decide +kernel)

theorem loops_cert : ∀ f ∈ holes, ∃ A : Fin 3 → Fin 5 × Fin 8 → F2,
    (∀ j, A j f = 1) ∧ (∀ j, ∀ g ∈ holes, g ≠ f → A j g = 0) ∧
      ∀ i j, i ≠ j → ∀ q, (A i ᵥ* smoothHZ 5 8) q = 0 ∨ (A j ᵥ* smoothHZ 5 8) q = 0 := by
  intro f hf
  simp only [holes, Finset.mem_insert, Finset.mem_singleton] at hf
  rcases hf with rfl | rfl
  · refine ⟨loopsLeft, by decide +kernel, by decide +kernel, ?_⟩
    simp only [vecMul_smoothHZ_eq]
    exact disj_of_countP (fun i => vecMulHZ (loopsLeft i)) (by decide +kernel)
  · refine ⟨loopsRight, by decide +kernel, by decide +kernel, ?_⟩
    simp only [vecMul_smoothHZ_eq]
    exact disj_of_countP (fun i => vecMulHZ (loopsRight i)) (by decide +kernel)

/-- **Fig. 17.12: two smooth holes give two logical qubits.** -/
theorem numLogical : (holeCode 5 8 holes).toStabCode.numLogical = 2 := by
  rw [numLogical_holeCode]; rfl

/-- The `Z` distance is `4`, the circumference of a hole: the logical `Z̄₁` of Fig. 17.12 is the
loop around a hole. -/
theorem zDistance : (holeCode 5 8 holes).zDistance = 4 :=
  le_antisymm (zDistance_holeCode_le 5 8 ⟨(2, 2), by decide⟩)
    (le_zDistance_holeCode holes paths_cert)

/-- The `X` distance is `3`, the distance from a hole to the outer smooth boundary: the logical
`X̄₂` of Fig. 17.12 is a string of three `X`'s from a hole to the outer boundary. -/
theorem xDistance : (holeCode 5 8 holes).xDistance = 3 := by
  refine le_antisymm ?_ (le_xDistance_holeCode holes loops_cert)
  have h := xDistance_holeCode_le holes (f := (2, 2)) (by decide)
    (x := pathsLeft 0) (mulVec_ind_eq_single _ _ (by decide) (by decide +kernel))
  have hw : hammingNorm (pathsLeft 0) = 3 := by decide +kernel
  rw [hw] at h
  exact h

/-- **Fig. 17.12: "The code pictured has distance 3."** Two smooth holes in a patch with smooth
outer boundary give a `[[93, 2, 3]]` code. -/
theorem distance : (holeCode 5 8 holes).toStabCode.distance = 3 := by
  rw [CSSCode.distance_toStabCode, xDistance, zDistance]
  rfl

theorem card_qubits : Fintype.card (SmoothQubit 5 8) = 93 := by decide

/-- The same picture with rough holes and a rough outer boundary is also a `[[93, 2, 3]]` code,
with the roles of `X` and `Z` exchanged. -/
theorem rough_parameters :
    (roughHoleCode 5 8 holes).toStabCode.numLogical = 2 ∧
      (roughHoleCode 5 8 holes).xDistance = 4 ∧ (roughHoleCode 5 8 holes).zDistance = 3 ∧
        (roughHoleCode 5 8 holes).toStabCode.distance = 3 := by
  refine ⟨by rw [numLogical_roughHoleCode]; rfl, zDistance, xDistance, ?_⟩
  rw [CSSCode.distance_dual, distance]

end Fig1712

/-! ### Fig. 17.12 with larger holes, as a cellulated surface -/

namespace Fig1712Large

open BoundedSurface

/-- A grid point: row `0 … 6`, column `0 … 10`. -/
abbrev Pt := Fin 7 × Fin 11

/-- The two grid points inside the `2 × 2` holes; they are removed with their four edges. -/
def centers : List Pt := [(3, 3), (3, 7)]

/-- The vertices. -/
abbrev Vx := {p : Pt // p ∉ centers}

instance : Fintype Vx := Subtype.fintype _

instance : Nonempty Vx := ⟨⟨(0, 0), by decide⟩⟩

/-- Grid edges: `inl (r, c)` is horizontal, from `(r, c)` to `(r, c + 1)`; `inr (r, c)` is
vertical, from `(r, c)` to `(r + 1, c)`. -/
abbrev GEdge := (Fin 7 × Fin 10) ⊕ (Fin 6 × Fin 11)

/-- The ends of a grid edge. -/
def gends : GEdge → Pt × Pt
  | .inl (r, c) => ((r, c.castSucc), (r, c.succ))
  | .inr (r, c) => ((r.castSucc, c), (r.succ, c))

/-- The edges (qubits): the grid edges not inside a hole. -/
abbrev Ed := {e : GEdge // (gends e).1 ∉ centers ∧ (gends e).2 ∉ centers}

instance : Fintype Ed := Subtype.fintype _

/-- The ends of an edge. -/
def ends (e : Ed) : Vx × Vx := (⟨(gends e.val).1, e.property.1⟩, ⟨(gends e.val).2, e.property.2⟩)

/-- A grid cell: row `0 … 5`, column `0 … 9`. -/
abbrev Cell := Fin 6 × Fin 10

/-- The representative of the face containing a cell: each `2 × 2` hole is a single face. -/
def canon (p : Cell) : Cell :=
  if (p.1 = 2 ∨ p.1 = 3) ∧ (p.2 = 2 ∨ p.2 = 3) then (2, 2)
  else if (p.1 = 2 ∨ p.1 = 3) ∧ (p.2 = 6 ∨ p.2 = 7) then (2, 6) else p

theorem canon_canon : ∀ p, canon (canon p) = canon p := by decide

/-- The faces: the outer face `none` and the representative cells. -/
abbrev Fc := {x : Option Cell // ∀ p, x = some p → canon p = p}

instance : Fintype Fc := Subtype.fintype _

/-- The outer face, outside the smooth outer boundary. -/
def outer : Fc := ⟨none, fun _ h => by cases h⟩

instance : Nonempty Fc := ⟨outer⟩

/-- The face containing a cell. -/
def cellF (p : Cell) : Fc := ⟨some (canon p), fun q h => by cases h; exact canon_canon p⟩

/-- The left hole. -/
def holeA : Fc := cellF (2, 2)

/-- The right hole. -/
def holeB : Fc := cellF (2, 6)

/-- The faces on either side of a grid edge. -/
def gsides : GEdge → Fc × Fc
  | .inl (r, c) =>
    (if h : r.val = 0 then outer else cellF (⟨r.val - 1, by have := r.isLt; omega⟩, c),
      if h : r.val = 6 then outer else cellF (⟨r.val, by have := r.isLt; omega⟩, c))
  | .inr (r, c) =>
    (if h : c.val = 0 then outer else cellF (r, ⟨c.val - 1, by have := c.isLt; omega⟩),
      if h : c.val = 10 then outer else cellF (r, ⟨c.val, by have := c.isLt; omega⟩))

/-- The grid edges at a grid point. -/
private def gnbr (p : Pt) : List GEdge :=
  (if 0 < p.2.val then
    [Sum.inl (p.1, ⟨p.2.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le_pred (Nat.le_of_lt_succ p.2.isLt))
      (by decide)⟩)] else []) ++
  (if h : p.2.val < 10 then [Sum.inl (p.1, ⟨p.2.val, h⟩)] else []) ++
  (if 0 < p.1.val then
    [Sum.inr (⟨p.1.val - 1, Nat.lt_of_le_of_lt (Nat.pred_le_pred (Nat.le_of_lt_succ p.1.isLt))
      (by decide)⟩, p.2)] else []) ++
  (if h : p.1.val < 6 then [Sum.inr (⟨p.1.val, h⟩, p.2)] else [])

/-- A grid point is not the center of a hole. -/
private def okPt (p : Pt) : Bool := !(p.1.val == 3 && (p.2.val == 3 || p.2.val == 7))

private theorem not_mem_centers {p : Pt} (h : okPt p = true) : p ∉ centers := by
  intro hp
  simp only [centers, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl <;> simp [okPt] at h

/-- The edges at a vertex. -/
private def nbr (v : Vx) : List Ed :=
  (gnbr v.val).filterMap fun g =>
    if h : okPt (gends g).1 = true ∧ okPt (gends g).2 = true then
      some ⟨g, not_mem_centers h.1, not_mem_centers h.2⟩ else none

/-- A code of a vertex. -/
private def codeV (v : Vx) : ℕ := v.val.1.val * 11 + v.val.2.val

private theorem decide_eq_codeV (v w : Vx) : decide (v = w) = (codeV v == codeV w) := by
  by_cases h : v = w
  · subst h; simp
  · rw [decide_eq_false h]
    refine (beq_eq_false_iff_ne.2 fun hc => h ?_).symm
    have := v.val.2.isLt
    have := w.val.2.isLt
    simp only [codeV] at hc
    exact Subtype.ext (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

/-- A code of a face. -/
private def codeF (f : Fc) : ℕ :=
  match f.val with
  | none => 0
  | some p => p.1.val * 10 + p.2.val + 1

private theorem decide_eq_codeF (f g : Fc) : decide (f = g) = (codeF f == codeF g) := by
  by_cases h : f = g
  · subst h; simp
  · rw [decide_eq_false h]
    refine (beq_eq_false_iff_ne.2 fun hc => h ?_).symm
    obtain ⟨_ | ⟨a, b⟩, hf⟩ := f <;> obtain ⟨_ | ⟨c, d⟩, hg⟩ := g <;>
      simp only [codeF] at hc
    · rfl
    · omega
    · omega
    · have := b.isLt
      have := d.isLt
      exact Subtype.ext (congrArg some (Prod.ext (Fin.ext (show a.val = c.val by omega))
        (Fin.ext (show b.val = d.val by omega))))

private theorem mem_nbr : ∀ e, e ∈ nbr (ends e).1 ∧ e ∈ nbr (ends e).2 := fun e => by
  simpa using of_mAll (p := fun e : Ed => decide (e ∈ nbr (ends e).1 ∧ e ∈ nbr (ends e).2))
    (by decide +kernel) e

private theorem nodup_nbr : ∀ v, (nbr v).Nodup := fun v => by
  simpa using of_mAll (p := fun v : Vx => decide (nbr v).Nodup) (by decide +kernel) v

/-- `∂₁ ∂₂ = 0` at the ends and sides of an edge, by counting the edges at each end. -/
private def closedCheck (e : Ed) : Bool :=
  [(ends e).1, (ends e).2].all fun v => [(gsides e.val).1, (gsides e.val).2].all fun f =>
    (nbr v).countP (fun e' => ((codeV v == codeV (ends e').1) ^^ (codeV v == codeV (ends e').2)) &&
      ((codeF f == codeF (gsides e'.val).1) ^^ (codeF f == codeF (gsides e'.val).2))) % 2 == 0

/-- **The surface of Fig. 17.12**: a `10 × 6` patch whose outer boundary is smooth, with two
`2 × 2` holes, closed up into a sphere by the outer face and the two hole faces. -/
theorem closed : incid ends * (incid (fun e : Ed => gsides e.val))ᵀ = 0 := by
  refine incid_mul_transpose_eq_zero_of_local _ _ fun e => ?_
  have h := of_mAll (p := closedCheck) (by decide +kernel) e
  simp only [closedCheck, List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true,
    beq_iff_eq] at h
  rw [sum_incid_eq ends nbr _ (nodup_nbr _) mem_nbr, sum_incid_eq ends nbr _ (nodup_nbr _) mem_nbr,
    sum_incid_eq ends nbr _ (nodup_nbr _) mem_nbr, sum_incid_eq ends nbr _ (nodup_nbr _) mem_nbr]
  simp only [incid_eq_ite, ite_mul, one_mul, zero_mul, ← Bool.and_eq_true, ← ite_and,
    decide_eq_codeV, decide_eq_codeF]
  exact ⟨sum_ite_eq_zero _ _ h.1.1, sum_ite_eq_zero _ _ h.1.2, sum_ite_eq_zero _ _ h.2.1,
    sum_ite_eq_zero _ _ h.2.2⟩

def cell : Cellulation Vx Ed Fc := ⟨ends, fun e => gsides e.val, closed⟩

/-- The three smooth boundaries: the outer boundary and the two holes. -/
def smooth : Finset Fc := {outer, holeA, holeB}

theorem card_Vx : Fintype.card Vx = 75 := by decide +kernel

theorem card_Ed : Fintype.card Ed = 128 := by decide +kernel

theorem card_Fc : Fintype.card Fc = 55 := by
  rw [Fintype.card_subtype]
  have : (univ.filter fun x : Option Cell => ∀ p, x = some p → canon p = p) =
      univ.filter fun x => x.all fun p => decide (canon p = p) := by
    ext x
    rcases x with _ | p
    · simp
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Option.all_some,
        decide_eq_true_eq]
      exact ⟨fun h => h p rfl, fun h q hq => Option.some_injective _ hq ▸ h⟩
  rw [this]
  decide +kernel

/-- The edge from a grid point to the point on its left, or else to the point above it. -/
private def parentE (p : Pt) : GEdge :=
  if h : 0 < p.2.val ∧ (p.1, (⟨p.2.val - 1, by omega⟩ : Fin 11)) ∉ centers then
    Sum.inl (p.1, ⟨p.2.val - 1, by omega⟩)
  else Sum.inr (⟨p.1.val - 1, by omega⟩, p.2)

/-- The graph is connected: a spanning tree reaching every vertex from the corner. -/
theorem stars_rel : ∀ a : Vx → F2, a ᵥ* incid cell.ends = 0 ↔ a = 0 ∨ a = 1 := by
  refine vecMul_incid_eq_zero_iff_of_tree cell.ends ⟨(0, 0), by decide⟩
    (fun v => v.val.1.val * 11 + v.val.2.val) fun v hv => ?_
  have h := of_mAll (p := fun v : Vx => decide (v = ⟨(0, 0), by decide⟩) ||
    decide (((gends (parentE v.val)).1 ∉ centers ∧ (gends (parentE v.val)).2 ∉ centers) ∧
      (gends (parentE v.val)).2 = v.val ∧
      (gends (parentE v.val)).1.1.val * 11 + (gends (parentE v.val)).1.2.val <
        v.val.1.val * 11 + v.val.2.val)) (by decide +kernel) v
  simp only [Bool.or_eq_true, decide_eq_true_eq, hv, false_or] at h
  obtain ⟨hval, h2, hd⟩ := h
  exact ⟨⟨parentE v.val, hval⟩, Or.inl ⟨Subtype.ext h2, hd⟩⟩

/-- The dual graph is connected: a spanning tree reaching every face from the outer face. -/
theorem faces_rel : ∀ a : Fc → F2, a ᵥ* incid cell.sides = 0 ↔ a = 0 ∨ a = 1 := by
  refine vecMul_incid_eq_zero_iff_of_tree cell.sides outer
    (fun f => match f.val with | none => 0 | some p => p.1.val + 1) fun f hf => ?_
  obtain ⟨_ | p, hp⟩ := f
  · exact absurd rfl hf
  have h := of_mAll (p := fun p : Cell => !decide (canon p = p) ||
    decide (((gends (.inl (p.1.castSucc, p.2))).1 ∉ centers ∧
        (gends (.inl (p.1.castSucc, p.2))).2 ∉ centers) ∧
      (gsides (.inl (p.1.castSucc, p.2))).2.val = some p ∧
      (match (gsides (.inl (p.1.castSucc, p.2))).1.val with | none => 0 | some q => q.1.val + 1)
        < p.1.val + 1)) (by decide +kernel) p
  simp only [Bool.or_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not,
    decide_eq_true_eq, hp p rfl, not_true_eq_false, false_or] at h
  obtain ⟨hval, h2, hd⟩ := h
  exact ⟨⟨_, hval⟩, Or.inl ⟨Subtype.ext h2, hd⟩⟩

/-- The closed-up surface is a sphere: it encodes nothing. -/
theorem numLogical_closed : (cell.code ∅ ∅).toStabCode.numLogical = 0 := by
  have h := cell.numLogical_add ∅ ∅ stars_rel faces_rel
  rw [card_Vx, card_Ed, card_Fc] at h
  simp only [Finset.card_empty] at h
  omega

/-- **Fig. 17.12: two holes with smooth boundaries, and a smooth outer boundary, give two
logical qubits** (`k = 2g + (r - 1) + (s - 1)` with `g = 0`, `r = 0`, `s = 3`). -/
theorem numLogical : (cell.code ∅ smooth).toStabCode.numLogical = 2 := by
  have h := cell.numLogical_add ∅ smooth stars_rel faces_rel
  rw [card_Vx, card_Ed, card_Fc] at h
  have hs : smooth.card = 3 := by decide +kernel
  simp only [Finset.card_empty, hs] at h
  omega

/-- The indicator of a list of grid edges. -/
def indE (l : List GEdge) : Ed → F2 := fun e => if e.val ∈ l then 1 else 0

/-- The indicator of a rectangle of faces (by their representative cells). -/
def faceBox (r₀ r₁ c₀ c₁ : ℕ) : Fc → F2 := fun f =>
  match f.val with
  | none => 0
  | some p => if r₀ ≤ p.1.val ∧ p.1.val ≤ r₁ ∧ c₀ ≤ p.2.val ∧ p.2.val ≤ c₁ then 1 else 0

/-- Eight edge-disjoint dual paths from the left hole to the outer face. -/
def pathsA : Fin 8 → Ed → F2 :=
  ![indE [.inl (2, 2), .inl (1, 2), .inl (0, 2)], indE [.inl (2, 3), .inl (1, 3), .inl (0, 3)],
    indE [.inl (4, 2), .inl (5, 2), .inl (6, 2)], indE [.inl (4, 3), .inl (5, 3), .inl (6, 3)],
    indE [.inr (2, 2), .inr (2, 1), .inr (2, 0)], indE [.inr (3, 2), .inr (3, 1), .inr (3, 0)],
    indE [.inr (2, 4), .inl (2, 4), .inl (1, 4), .inl (0, 4)],
    indE [.inr (3, 4), .inl (4, 4), .inl (5, 4), .inl (6, 4)]]

/-- Eight edge-disjoint dual paths from the right hole to the outer face. -/
def pathsB : Fin 8 → Ed → F2 :=
  ![indE [.inl (2, 6), .inl (1, 6), .inl (0, 6)], indE [.inl (2, 7), .inl (1, 7), .inl (0, 7)],
    indE [.inl (4, 6), .inl (5, 6), .inl (6, 6)], indE [.inl (4, 7), .inl (5, 7), .inl (6, 7)],
    indE [.inr (2, 8), .inr (2, 9), .inr (2, 10)], indE [.inr (3, 8), .inr (3, 9), .inr (3, 10)],
    indE [.inr (2, 6), .inl (2, 5), .inl (1, 5), .inl (0, 5)],
    indE [.inr (3, 6), .inl (4, 5), .inl (5, 5), .inl (6, 5)]]

/-- Three nested rectangles of faces around the left hole, avoiding the right one. -/
def loopsA : Fin 3 → Fc → F2 := ![faceBox 2 3 2 3, faceBox 1 4 1 4, faceBox 0 5 0 5]

/-- Three nested rectangles of faces around the right hole, avoiding the left one. -/
def loopsB : Fin 3 → Fc → F2 := ![faceBox 2 3 6 7, faceBox 1 4 5 8, faceBox 0 5 4 9]

/-- The boundary of the indicator of a list of grid edges. -/
private theorem bd_indE (l : List GEdge) (hl : l.Nodup)
    (hv : ∀ g ∈ l, (gends g).1 ∉ centers ∧ (gends g).2 ∉ centers) :
    bd cell.sides (indE l) =
      (l.map fun g => EndpointPairing.mark (gsides g).1 (gsides g).2).sum := by
  funext f
  rw [Pi.list_sum_apply, List.map_map, ← List.sum_toFinset _ hl]
  simp only [bd, mulVec, dotProduct, indE, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  have hs : (univ.filter fun e : Ed => e.val ∈ l).map (Function.Embedding.subtype _) =
      l.toFinset := by
    ext g
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.coe_subtype, List.mem_toFinset]
    exact ⟨fun ⟨e, he, hg⟩ => hg ▸ he, fun hg => ⟨⟨g, hv g hg⟩, hg, rfl⟩⟩
  rw [← hs, Finset.sum_map]
  rfl

/-- A path of grid edges from `a` to `b`, checked by counting the faces on its sides: each face
other than `a` and `b` is met an even number of times. -/
private theorem bd_indE_eq_mark (l : List GEdge) (a b : Fc) (hl : l.Nodup)
    (hv : ∀ g ∈ l, (gends g).1 ∉ centers ∧ (gends g).2 ∉ centers)
    (h : ((l.flatMap fun g => [(gsides g).1, (gsides g).2]) ++ [a, b]).all
      (fun v => ((l.flatMap fun g => [(gsides g).1, (gsides g).2]) ++ [a, b]).count v % 2 == 0)) :
    bd cell.sides (indE l) = EndpointPairing.mark a b := by
  have h0 := sum_single_eq_zero _ fun v hv =>
    Nat.even_iff.2 (beq_iff_eq.1 (List.all_eq_true.1 h v hv))
  rw [bd_indE l hl hv]
  rw [List.map_append, List.sum_append] at h0
  have hl' : (l.map fun g => EndpointPairing.mark (gsides g).1 (gsides g).2).sum =
      ((l.flatMap fun g => [(gsides g).1, (gsides g).2]).map
        fun v => (Pi.single v 1 : Fc → F2)).sum := by
    clear h h0 hl hv
    induction l with
    | nil => rfl
    | cons g l ih =>
      rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]
      simp [EndpointPairing.mark, add_assoc]
  rw [hl']
  have hab : ([a, b].map fun v => (Pi.single v 1 : Fc → F2)).sum =
      EndpointPairing.mark a b := by
    simp [EndpointPairing.mark]
  rw [← hab, ← add_zero (List.sum _), ← F2.vec_add_self (List.sum (List.map _ [a, b])),
    ← add_assoc, h0, zero_add]

theorem mem_smooth {s : Fc} (hs : s ∈ smooth) : s = outer ∨ s = holeA ∨ s = holeB := by
  simpa [smooth] using hs

theorem pathsA_bd : ∀ j, bd cell.sides (pathsA j) = EndpointPairing.mark holeA outer := by
  intro j
  fin_cases j <;> exact bd_indE_eq_mark _ _ _ (by decide) (by decide) (by decide +kernel)

theorem pathsA_disj : ∀ i j : Fin 8, i ≠ j → ∀ q, pathsA i q = 0 ∨ pathsA j q = 0 :=
  disj_of_nodup Subtype.val indE
    (fun _ _ h => by_contra fun hn => h (ite_eq_right_of_eq_false _ _ (eq_false hn))) _
    ![_, _, _, _, _, _, _, _] (fun i => by fin_cases i <;> rfl) (by decide +kernel)

theorem pathsB_bd : ∀ j, bd cell.sides (pathsB j) = EndpointPairing.mark holeB outer := by
  intro j
  fin_cases j <;> exact bd_indE_eq_mark _ _ _ (by decide) (by decide) (by decide +kernel)

theorem pathsB_disj : ∀ i j : Fin 8, i ≠ j → ∀ q, pathsB i q = 0 ∨ pathsB j q = 0 :=
  disj_of_nodup Subtype.val indE
    (fun _ _ h => by_contra fun hn => h (ite_eq_right_of_eq_false _ _ (eq_false hn))) _
    ![_, _, _, _, _, _, _, _] (fun i => by fin_cases i <;> rfl) (by decide +kernel)

theorem loopsA_cert :
    (∀ j, loopsA j holeA = 1) ∧ ∀ j, ∀ s' ∈ smooth, s' ≠ holeA → loopsA j s' = 0 := by
  refine ⟨by decide +kernel, fun j s' hs => ?_⟩
  rcases mem_smooth hs with rfl | rfl | rfl <;> revert j <;> decide +kernel

theorem loopsA_disj : ∀ i j : Fin 3, i ≠ j → ∀ q,
    (loopsA i ᵥ* incid cell.sides) q = 0 ∨ (loopsA j ᵥ* incid cell.sides) q = 0 := by
  simp only [vecMul_incid_apply]
  exact disj_of_countP (fun i q => loopsA i (cell.sides q).1 + loopsA i (cell.sides q).2)
    (by decide +kernel)

theorem loopsB_cert :
    (∀ j, loopsB j holeB = 1) ∧ ∀ j, ∀ s' ∈ smooth, s' ≠ holeB → loopsB j s' = 0 := by
  refine ⟨by decide +kernel, fun j s' hs => ?_⟩
  rcases mem_smooth hs with rfl | rfl | rfl <;> revert j <;> decide +kernel

theorem loopsB_disj : ∀ i j : Fin 3, i ≠ j → ∀ q,
    (loopsB i ᵥ* incid cell.sides) q = 0 ∨ (loopsB j ᵥ* incid cell.sides) q = 0 := by
  simp only [vecMul_incid_apply]
  exact disj_of_countP (fun i q => loopsB i (cell.sides q).1 + loopsB i (cell.sides q).2)
    (by decide +kernel)

/-- The loop around a hole has eight edges. -/
theorem circumference_holeA : hammingNorm (Pi.single holeA 1 ᵥ* incid cell.sides) = 8 := by
  rw [show (Pi.single holeA 1 : Fc → F2) ᵥ* incid cell.sides = fun e =>
    Pi.single holeA 1 (cell.sides e).1 + Pi.single holeA 1 (cell.sides e).2 from
    funext (vecMul_incid_apply _ _)]
  decide +kernel

/-- Three `X`'s from the left hole straight up to the outer boundary. -/
def xBar : Ed → F2 := indE [.inl (2, 2), .inl (1, 2), .inl (0, 2)]

theorem xBar_bd : bd cell.sides xBar = EndpointPairing.mark holeA outer :=
  bd_indE_eq_mark _ _ _ (by decide) (by decide) (by decide +kernel)

theorem xBar_weight : hammingNorm xBar = 3 := by decide +kernel

theorem holeA_mem : holeA ∈ smooth := by decide +kernel

theorem outer_mem : outer ∈ smooth := by decide +kernel

theorem holeA_ne_outer : holeA ≠ outer := by decide +kernel

/-- **The `Z` distance is `8`**: the logical `Z̄₁` of Fig. 17.12, the loop of eight `Z`'s around
a hole, is a shortest one. -/
theorem zDistance : (cell.code ∅ smooth).zDistance = 8 := by
  apply le_antisymm
  · have h := cell.zDistance_le_circumference ∅ smooth faces_rel holeA_mem outer_mem
      holeA_ne_outer.symm
    rwa [circumference_holeA] at h
  · refine cell.le_zDistance_of_dualPaths smooth faces_rel
      (cell.acyclic_of_numLogical_eq_zero numLogical_closed) (s₀ := outer) ?_
    intro s hs hso
    rcases mem_smooth hs with rfl | rfl | rfl
    · exact absurd rfl hso
    · exact ⟨pathsA, pathsA_bd, pathsA_disj⟩
    · exact ⟨pathsB, pathsB_bd, pathsB_disj⟩

/-- **The `X` distance is `3`**: the logical `X̄₂` of Fig. 17.12, a string of three `X`'s from a
hole to the outer boundary, is a shortest one. -/
theorem xDistance : (cell.code ∅ smooth).xDistance = 3 := by
  apply le_antisymm
  · have h := cell.xDistance_le_of_bd_eq_mark ∅ smooth holeA_mem outer_mem holeA_ne_outer
      xBar_bd
    rwa [xBar_weight] at h
  · refine cell.le_xDistance_of_loops smooth
      (cell.coacyclic_of_numLogical_eq_zero numLogical_closed) (s₀ := outer) ?_
    intro s hs hso
    rcases mem_smooth hs with rfl | rfl | rfl
    · exact absurd rfl hso
    · exact ⟨loopsA, loopsA_cert.1, loopsA_cert.2, loopsA_disj⟩
    · exact ⟨loopsB, loopsB_cert.1, loopsB_cert.2, loopsB_disj⟩

/-- **Fig. 17.12: "The code pictured has distance 3."** The patch with two `2 × 2` smooth holes
is a `[[128, 2, 3]]` code. -/
theorem distance : (cell.code ∅ smooth).toStabCode.distance = 3 := by
  rw [CSSCode.distance_toStabCode, xDistance, zDistance]
  rfl

/-- The same surface with rough holes and a rough outer boundary (the dual cellulation, with the
three smooth faces as rough vertices) is a `[[128, 2, 3]]` code as well. -/
theorem dual_parameters :
    (cell.dual.code smooth ∅).toStabCode.numLogical = 2 ∧
      (cell.dual.code smooth ∅).toStabCode.distance = 3 := by
  rw [Cellulation.code_dual, CSSCode.numLogical_dual, CSSCode.distance_dual]
  exact ⟨numLogical, distance⟩

end Fig1712Large

end SurfaceHoles
