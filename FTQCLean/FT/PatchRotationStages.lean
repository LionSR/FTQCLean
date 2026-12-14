/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PatchRotationAllL
import FTQCLean.Codes.Quantum.BoundedSurfaceCodes

/-!
# The patch rotation encodes one qubit at distance `L` in every stage, for every `L ≥ 2`

`FTQCLean.FT.PatchRotation` follows the rotation of a distance-`L` surface-code patch through
four lattice-surgery merges and four splits (§17.3 of Gottesman's book, Figure 17.24), and
checks by kernel computation, at
`L = 3` only, that every stage encodes one logical qubit with distance `≥ 3`
(`PatchRotation.encodesOne_stages`) and that the final data region is the rotated patch
(`PatchRotation.data4_eq`). `FTQCLean.FT.PatchRotationAllL` proves for all `L` that the check
regions commute (`*_diag`). This file proves the **k = 1 and distance ≥ L certificates for
every `L ≥ 2`**.

## Main results

* `CSSCode.xDistGE_of_crossing`, `CSSCode.zDistGE_of_crossing`: in a CSS code with one logical
  qubit, `d` pairwise disjoint `Z`-type (resp. `X`-type) operators commuting with the checks,
  each overlapping one fixed logical operator oddly, give `X`-distance (resp. `Z`-distance)
  at least `d`.
* `PatchRotation.RegionCode.encodesOneIn_of`: a certificate for a region of the doubled
  lattice (qubits at `x + y` odd, `X` checks at even sites, `Z` checks at odd sites) to encode
  one qubit with distance `≥ d`: diagonal closedness (the checks commute), Euler
  characteristic `#qubits − #checks = 1` together with a sweep direction for each check type
  (the checks are independent, so `k = 1`), and `d` disjoint strings of each type crossing a
  fixed string of the other type once.
* `PatchRotation.RegionCode.data1_eq`, `data2_eq`, `data3_eq`, and
  **`data4_eq_allL`**: the data part after each split is an explicit union of boxes; after
  the four splits it is the rotated patch `patchDRot L`, for every `L ≥ 2`.
* `patchD_encodesOne`, `merged1_encodesOne` … `merged4_encodesOne`, `D1_encodesOne` …
  `D3_encodesOne`, `patchDRot_encodesOne`: each of the nine code regions of the rotation
  encodes one qubit with `X`- and `Z`-distance `≥ L`.
* **`encodesOne_stages_allL`**: the conjunction over the nine stages, with the data regions
  given by the split construction itself (`data1 L`, `data2 L`, `data3 L`, `data4 L`).

## Model and restrictions

The code of a region `R` is the CSS code `CSSCode.ofCheck` on the qubits of `R` inside the
bounding box `W L × H L`, with one check per check site of `R` supported on its qubit neighbours
in `R` (`EncodesOneIn`). The certificates are statements about these stabilizer codes; the
fault-tolerance of the merge/split rounds (measurement errors, cluster witnesses) is not
treated here. `encodesNoneIn_of` gives the matching `k = 0` certificate, but it is not applied
to the ancilla regions here.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
§17.3 (lattice surgery, patch rotation, Figure 17.24).
-/

open Matrix Finset

/-! ### Distance from crossing strings -/

namespace CSSCode

variable {ι ρX ρZ : Type*} [Fintype ι] [Fintype ρX] [Fintype ρZ]

/-- **`X`-distance from `d` disjoint `Z` strings.** In a CSS code with one logical qubit, if a
logical `X` operator `xb` overlaps oddly each of `d` pairwise disjoint `Z`-type operators that
commute with the `X` checks, then every `X`-type logical candidate of weight `< d` is an
`X` stabilizer. -/
theorem xDistGE_of_crossing {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} (hc : HX * HZᵀ = 0)
    (hk : (ofCheck HX HZ hc).toStabCode.numLogical = 1) {d : ℕ} {xb : ι → F2}
    (hxb : HZ *ᵥ xb = 0) {zs : Fin d → ι → F2} (hzs : ∀ i, HX *ᵥ zs i = 0)
    (hcross : ∀ i, xb ⬝ᵥ zs i = 1) (hdisj : ∀ i j, i ≠ j → ∀ q, zs i q = 0 ∨ zs j q = 0) :
    (ofCheck HX HZ hc).XDistGE d := by
  intro x hx hw
  obtain ⟨i, hi⟩ : ∃ i, x ⬝ᵥ zs i = 0 := by
    by_contra h
    push Not at h
    exact absurd (BoundedSurface.le_hammingNorm_of_disjoint zs hdisj x h) (not_le.2 hw)
  set C := ofCheck HX HZ hc with hC
  have hzi : zs i ∈ C.C_X.dual := by
    rw [hC, ofCheck_C_X, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hzs i
  have hxbK : xb ∈ C.C_Z.dual := by
    rw [hC, ofCheck_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck]
    exact hxb
  by_contra hxS
  have hlt : C.C_X < C.C_X ⊔ Submodule.span F2 {x} :=
    lt_of_le_of_ne le_sup_left fun h =>
      hxS (h ▸ Submodule.mem_sup_right (Submodule.mem_span_singleton_self x))
  have hle : C.C_X ⊔ Submodule.span F2 {x} ≤ C.C_Z.dual :=
    sup_le C.orth ((Submodule.span_singleton_le_iff_mem _ _).2 hx)
  have h1 := C.numLogical_toStabCode_add
  have h2 := LinearCode.finrank_dual_add_finrank C.C_Z
  have h3 := Submodule.finrank_lt_finrank_of_lt hlt
  have h4 := Submodule.finrank_mono hle
  have heq : C.C_X ⊔ Submodule.span F2 {x} = C.C_Z.dual :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  rw [← heq, Submodule.mem_sup] at hxbK
  obtain ⟨s, hs, y, hy, rfl⟩ := hxbK
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
  have hs0 : s ⬝ᵥ zs i = 0 := LinearCode.mem_dual.1 hzi s hs
  have := hcross i
  rw [add_dotProduct, hs0, smul_dotProduct, hi, smul_zero, zero_add] at this
  exact zero_ne_one this

/-- **`Z`-distance from `d` disjoint `X` strings**: the dual statement. -/
theorem zDistGE_of_crossing {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} (hc : HX * HZᵀ = 0)
    (hk : (ofCheck HX HZ hc).toStabCode.numLogical = 1) {d : ℕ} {zb : ι → F2}
    (hzb : HX *ᵥ zb = 0) {xs : Fin d → ι → F2} (hxs : ∀ i, HZ *ᵥ xs i = 0)
    (hcross : ∀ i, zb ⬝ᵥ xs i = 1) (hdisj : ∀ i j, i ≠ j → ∀ q, xs i q = 0 ∨ xs j q = 0) :
    (ofCheck HX HZ hc).ZDistGE d := by
  have hc' : HZ * HXᵀ = 0 := by
    rw [← Matrix.transpose_transpose (HZ * HXᵀ), Matrix.transpose_mul, Matrix.transpose_transpose,
      hc, Matrix.transpose_zero]
  have hk' : (ofCheck HZ HX hc').toStabCode.numLogical = 1 := by
    have a1 := numLogical_ofCheck_add HX HZ hc
    have a2 := numLogical_ofCheck_add HZ HX hc'
    omega
  exact xDistGE_of_crossing hc' hk' hzb hxs hcross hdisj

end CSSCode

namespace PatchRotation

namespace RegionCode

/-! ### The code of a region -/

section Defs

variable (Wb Hb : ℕ)

/-- The sites of the box `[0, Wb) × [0, Hb)`. -/
def bx : Finset Site := Finset.range Wb ×ˢ Finset.range Hb

/-- The qubit sites of a region in the box. -/
def qs (R : Region) : Finset Site := (bx Wb Hb).filter fun p => (R p.1 p.2 && isQ p.1 p.2) = true

/-- The check sites of type `t` of a region in the box. -/
def cs (R : Region) (t : Bool) : Finset Site :=
  (bx Wb Hb).filter fun p => (R p.1 p.2 && isCheck t p.1 p.2) = true

/-- The check matrix of type `t` of a region: each check acts on its neighbours in the region. -/
def hm (R : Region) (t : Bool) : Matrix (cs Wb Hb R t) (qs Wb Hb R) F2 :=
  fun c q => ind (adj q.val c.val)

/-- **The patch of a region encodes one qubit with distance at least `d`**: its `X` and `Z`
checks commute, it has exactly one logical qubit, and both distances are at least `d`. -/
def EncodesOneIn (R : Region) (d : ℕ) : Prop :=
  ∃ hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0,
    (CSSCode.ofCheck _ _ hc).toStabCode.numLogical = 1 ∧ (CSSCode.ofCheck _ _ hc).XDistGE d ∧
      (CSSCode.ofCheck _ _ hc).ZDistGE d

/-- The patch of a region encodes no qubit. -/
def EncodesNoneIn (R : Region) : Prop :=
  ∃ hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0,
    (CSSCode.ofCheck _ _ hc).toStabCode.numLogical = 0

/-- The vector of a string `P` on the qubits of `R`. -/
def sv (R P : Region) : qs Wb Hb R → F2 := fun q => ind (P q.val.1 q.val.2)

/-- A region inside the box and away from the two axes. -/
def Inside (R : Region) : Prop := ∀ x y, R x y = true → 1 ≤ x ∧ 1 ≤ y ∧ x < Wb ∧ y < Hb

end Defs

variable {Wb Hb : ℕ}

theorem mem_qs {R : Region} {p : Site} :
    p ∈ qs Wb Hb R ↔ p.1 < Wb ∧ p.2 < Hb ∧ R p.1 p.2 = true ∧ isQ p.1 p.2 = true := by
  simp [qs, bx, and_assoc]

theorem mem_cs {R : Region} {t : Bool} {p : Site} :
    p ∈ cs Wb Hb R t ↔ p.1 < Wb ∧ p.2 < Hb ∧ R p.1 p.2 = true ∧ isCheck t p.1 p.2 = true := by
  simp [cs, bx, and_assoc]

theorem mem_qs_of {R : Region} (hR : Inside Wb Hb R) {x y : ℕ} (h : R x y = true)
    (hq : isQ x y = true) : (x, y) ∈ qs Wb Hb R :=
  mem_qs.2 ⟨(hR x y h).2.2.1, (hR x y h).2.2.2, h, hq⟩


theorem adj_iff {p1 p2 q1 q2 : ℕ} : adj (p1, p2) (q1, q2) = true ↔
    (p1 = q1 ∧ (p2 + 1 = q2 ∨ q2 + 1 = p2)) ∨ (p2 = q2 ∧ (p1 + 1 = q1 ∨ q1 + 1 = p1)) := by
  simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]

/-! ### Sums around a check -/

/-- A sum over the qubits of a region of a function supported on the neighbours of a site is
the sum of its four values there. -/
theorem sum_qs_eq_nbrs {R : Region} (hR : Inside Wb Hb R) {x y : ℕ} (hx : 1 ≤ x) (hy : 1 ≤ y)
    (g : Site → F2)
    (hg : ∀ p : Site, g p ≠ 0 → R p.1 p.2 = true ∧ isQ p.1 p.2 = true ∧ adj p (x, y) = true) :
    ∑ p ∈ qs Wb Hb R, g p = g (x + 1, y) + g (x - 1, y) + g (x, y + 1) + g (x, y - 1) := by
  set T : Finset Site := {(x + 1, y), (x - 1, y), (x, y + 1), (x, y - 1)} with hT
  have hgT : ∀ p, g p ≠ 0 → p ∈ T := by
    rintro ⟨u, v⟩ hp
    obtain ⟨-, -, h⟩ := hg _ hp
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h
    simp only [hT, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
    omega
  have hgQ : ∀ p, g p ≠ 0 → p ∈ qs Wb Hb R := by
    rintro ⟨u, v⟩ hp
    obtain ⟨h1, h2, -⟩ := hg _ hp
    exact mem_qs_of hR h1 h2
  rw [← Finset.sum_subset (Finset.inter_subset_left (s₁ := qs Wb Hb R) (s₂ := T))
      (fun p _ hp => by
        by_contra hne
        exact hp (Finset.mem_inter.2 ⟨by assumption, hgT p hne⟩)),
    Finset.sum_subset (Finset.inter_subset_right (s₁ := qs Wb Hb R) (s₂ := T))
      (fun p hpT hp => by
        by_contra hne
        exact hp (Finset.mem_inter.2 ⟨hgQ p hne, hpT⟩))]
  have h1 : (x + 1, y) ∉ ({(x - 1, y), (x, y + 1), (x, y - 1)} : Finset Site) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h2 : (x - 1, y) ∉ ({(x, y + 1), (x, y - 1)} : Finset Site) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega
  have h3 : (x, y + 1) ∉ ({(x, y - 1)} : Finset Site) := by
    simp only [Finset.mem_singleton, Prod.mk.injEq]; omega
  rw [hT, Finset.sum_insert h1, Finset.sum_insert h2, Finset.sum_insert h3,
    Finset.sum_singleton, add_assoc, add_assoc]

theorem isQ_nb {t : Bool} {x y : ℕ} (h : isCheck t x y = true) (hx : 1 ≤ x) (hy : 1 ≤ y) :
    isQ (x + 1) y = true ∧ isQ (x - 1) y = true ∧ isQ x (y + 1) = true ∧
      isQ x (y - 1) = true := by
  cases t <;> simp only [isCheck, isQ, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
    beq_iff_eq] at h ⊢ <;> omega

/-- The parity of the overlap of a string with a check: the number of its four neighbours in
the region and in the string. -/
def nbPar (R P : Region) (x y : ℕ) : F2 :=
  ind (R (x + 1) y && P (x + 1) y) + ind (R (x - 1) y && P (x - 1) y) +
    ind (R x (y + 1) && P x (y + 1)) + ind (R x (y - 1) && P x (y - 1))

/-- **A string commuting with the checks of type `t`**: if every check of type `t` of the region
has an even number of neighbours in the string, the string vector is in the kernel of the
check matrix. -/
theorem mulVec_sv_eq_zero {R P : Region} {t : Bool} (hR : Inside Wb Hb R)
    (h : ∀ x y, R x y = true → isCheck t x y = true → nbPar R P x y = 0) :
    hm Wb Hb R t *ᵥ sv Wb Hb R P = 0 := by
  funext ⟨⟨x, y⟩, hc⟩
  obtain ⟨-, -, hRc, hct⟩ := mem_cs.1 hc
  obtain ⟨hx, hy, -, -⟩ := hR x y hRc
  obtain ⟨q1, q2, q3, q4⟩ := isQ_nb hct hx hy
  simp only [mulVec, dotProduct, hm, sv, Pi.zero_apply]
  rw [Finset.sum_coe_sort (qs Wb Hb R)
    (fun p => ind (adj p (x, y)) * ind (P p.1 p.2))]
  rw [← h x y hRc hct, nbPar]
  have key : ∀ p ∈ qs Wb Hb R, ind (adj p (x, y)) * ind (P p.1 p.2) =
      ind (R p.1 p.2 && isQ p.1 p.2 && adj p (x, y) && P p.1 p.2) := by
    intro p hp
    obtain ⟨-, -, h1, h2⟩ := mem_qs.1 hp
    rw [h1, h2, ind_and]
    simp
  rw [Finset.sum_congr rfl key, sum_qs_eq_nbrs hR hx hy]
  · simp only [q1, q2, q3, q4, adj_xp, adj_xm hx, adj_yp, adj_ym _ hy, Bool.and_true]
  · intro p hp
    by_contra hn
    apply hp
    cases h1 : R p.1 p.2 <;> cases h2 : isQ p.1 p.2 <;> cases h3 : adj p (x, y) <;>
      simp_all [ind]

/-- The overlap of two strings meeting in exactly one qubit of the region. -/
theorem sv_dot_sv_eq_one {R P Q : Region} (hR : Inside Wb Hb R) {x y : ℕ} (h : R x y = true)
    (hq : isQ x y = true) (hP : P x y = true) (hQ : Q x y = true)
    (huniq : ∀ u v, R u v = true → isQ u v = true → P u v = true → Q u v = true →
      u = x ∧ v = y) :
    sv Wb Hb R P ⬝ᵥ sv Wb Hb R Q = 1 := by
  simp only [dotProduct, sv]
  rw [Finset.sum_coe_sort (qs Wb Hb R) (fun p => ind (P p.1 p.2) * ind (Q p.1 p.2)),
    Finset.sum_eq_single (x, y)]
  · simp [hP, hQ, ind]
  · rintro ⟨u, v⟩ hp hne
    obtain ⟨-, -, h1, h2⟩ := mem_qs.1 hp
    cases hPu : P u v <;> cases hQu : Q u v <;> simp only [ind, Bool.false_eq_true,
      ↓reduceIte, mul_zero, zero_mul]
    obtain ⟨rfl, rfl⟩ := huniq u v h1 h2 hPu hQu
    exact absurd rfl hne
  · intro hn
    exact absurd (mem_qs_of hR h hq) hn

theorem sv_disj {R P Q : Region} (h : ∀ u v, P u v = true → Q u v = true → False)
    (q : qs Wb Hb R) : sv Wb Hb R P q = 0 ∨ sv Wb Hb R Q q = 0 := by
  simp only [sv, ind]
  cases hP : P q.val.1 q.val.2
  · simp
  · cases hQ : Q q.val.1 q.val.2
    · simp
    · exact (h _ _ hP hQ).elim

/-! ### The checks commute -/

/-- **The `X` and `Z` checks of a diagonally closed region commute.** -/
theorem hm_mul_transpose {R : Region} (hR : Inside Wb Hb R) (hd : DiagClosed R) :
    hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0 := by
  ext ⟨⟨x, y⟩, hv⟩ ⟨⟨u, w⟩, hf⟩
  obtain ⟨-, -, hRv, hvt⟩ := mem_cs.1 hv
  obtain ⟨-, -, hRf, hff⟩ := mem_cs.1 hf
  simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq] at hvt hff
  simp only [Matrix.mul_apply, transpose_apply, hm, Matrix.zero_apply]
  rw [Finset.sum_coe_sort (qs Wb Hb R)
    (fun p => ind (adj p (x, y)) * ind (adj p (u, w)))]
  have hadj : ∀ p : Site, adj p (x, y) = true → adj p (u, w) = true →
      (x = u + 1 ∨ u = x + 1) ∧ (y = w + 1 ∨ w = y + 1) ∧ (p = (u, y) ∨ p = (x, w)) := by
    rintro ⟨p1, p2⟩ h1 h2
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at h1 h2
    simp only [Prod.mk.injEq]
    omega
  by_cases hdiag : (x = u + 1 ∨ u = x + 1) ∧ (y = w + 1 ∨ w = y + 1)
  · have hq : isQ x y = false := by simp only [isQ, beq_eq_false_iff_ne]; omega
    obtain ⟨h1, h2⟩ := hd x y u w hRv hRf hq hdiag.1 hdiag.2
    have hq1 : isQ u y = true := by simp only [isQ, beq_iff_eq]; omega
    have hq2 : isQ x w = true := by simp only [isQ, beq_iff_eq]; omega
    have hne : (u, y) ≠ (x, w) := by simp only [ne_eq, Prod.mk.injEq]; omega
    rw [Finset.sum_eq_add (u, y) (x, w) hne]
    · have e1 : adj (u, y) (x, y) = true := by
        rw [adj_iff]; omega
      have e2 : adj (u, y) (u, w) = true := by
        rw [adj_iff]; omega
      have e3 : adj (x, w) (x, y) = true := by
        rw [adj_iff]; omega
      have e4 : adj (x, w) (u, w) = true := by
        rw [adj_iff]; omega
      rw [e1, e2, e3, e4]
      decide
    · intro p _ hp
      cases h1 : adj p (x, y)
      · simp [ind]
      · cases h2 : adj p (u, w)
        · simp [ind]
        · exact absurd ((hadj p h1 h2).2.2) (by tauto)
    · exact fun hn => absurd (mem_qs_of hR h1 hq1) hn
    · exact fun hn => absurd (mem_qs_of hR h2 hq2) hn
  · refine Finset.sum_eq_zero fun p _ => ?_
    cases h1 : adj p (x, y)
    · simp [ind]
    · cases h2 : adj p (u, w)
      · simp [ind]
      · exact absurd ⟨(hadj p h1 h2).1, (hadj p h1 h2).2.1⟩ hdiag

/-! ### Independent checks -/

/-- A step along a coordinate: forward for `true`, backward for `false`. -/
def mv (s : Bool) (x : ℕ) : ℕ := if s then x + 1 else x - 1

/-- **Independent checks from a sweep direction.** If every check of type `t` of the region has
a neighbouring qubit of the region in one of the two directions of a fixed quadrant, the checks
of type `t` are linearly independent: in a vanishing combination, the extreme check of the
combination in that quadrant is the only one acting on that qubit. -/
theorem linearIndependent_hm {R : Region} {t : Bool} (hR : Inside Wb Hb R) (sx sy : Bool)
    (h : ∀ x y, R x y = true → isCheck t x y = true →
      R (mv sx x) y = true ∨ R x (mv sy y) = true) :
    LinearIndependent F2 (hm Wb Hb R t).row := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg c0
  by_contra hc0
  let φ : cs Wb Hb R t → ℕ := fun c =>
    (if sx then c.val.1 else Wb - c.val.1) + (if sy then c.val.2 else Hb - c.val.2)
  obtain ⟨c, hcS, hmax⟩ := (Finset.univ.filter fun c => g c ≠ 0).exists_max_image φ
    ⟨c0, Finset.mem_filter.2 ⟨Finset.mem_univ _, hc0⟩⟩
  obtain ⟨⟨x, y⟩, hc⟩ := c
  have hgc : g ⟨(x, y), hc⟩ ≠ 0 := (Finset.mem_filter.1 hcS).2
  obtain ⟨hxW, hyH, hRc, hct⟩ := mem_cs.1 hc
  obtain ⟨hx, hy, -, -⟩ := hR x y hRc
  -- the neighbour qubit `n` and its other neighbour of type `t`
  have hfar : ∀ n : Site, adj n (x, y) = true →
      (n = (mv sx x, y) ∨ n = (x, mv sy y)) →
      ∀ c' : cs Wb Hb R t, c' ≠ ⟨(x, y), hc⟩ → adj n c'.val = true →
        φ ⟨(x, y), hc⟩ < φ c' := by
    rintro ⟨n1, n2⟩ - hn ⟨⟨u, v⟩, hc'⟩ hne hadj
    obtain ⟨huW, hvH, -, hct'⟩ := mem_cs.1 hc'
    have hne' : ¬(u = x ∧ v = y) := by
      rintro ⟨rfl, rfl⟩
      exact hne rfl
    simp only [φ, mv, Prod.mk.injEq] at hn ⊢
    simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
    cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
      beq_iff_eq] at hct hct' <;> cases sx <;> cases sy <;>
      simp only [Bool.false_eq_true, ↓reduceIte] at hn ⊢ <;> omega
  have hmain : ∀ n : Site, R n.1 n.2 = true → adj n (x, y) = true →
      (n = (mv sx x, y) ∨ n = (x, mv sy y)) → False := by
    intro n hRn hadj hn
    have hnq : isQ n.1 n.2 = true := by
      obtain ⟨n1, n2⟩ := n
      simp only [adj, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hadj
      cases t <;> simp only [isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true,
        beq_iff_eq] at hct <;> simp only [isQ, beq_iff_eq] <;> omega
    have hnQ : n ∈ qs Wb Hb R := mem_qs_of hR hRn hnq
    have := congrFun hg ⟨n, hnQ⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Matrix.row, hm,
      Pi.zero_apply] at this
    rw [Finset.sum_eq_single ⟨(x, y), hc⟩] at this
    · rw [hadj] at this
      simp only [ind, ↓reduceIte, mul_one] at this
      exact hgc this
    · intro c' _ hne
      by_cases hg0 : g c' = 0
      · rw [hg0, zero_mul]
      · have hle := hmax c' (Finset.mem_filter.2 ⟨Finset.mem_univ _, hg0⟩)
        cases hadj' : adj n c'.val
        · simp [ind]
        · exact absurd (hfar n hadj hn c' hne hadj') (not_lt.2 hle)
    · exact fun h => absurd (Finset.mem_univ _) h
  rcases h x y hRc hct with h1 | h1
  · refine hmain (mv sx x, y) h1 ?_ (Or.inl rfl)
    cases sx <;> simp only [mv, Bool.false_eq_true, ↓reduceIte] <;> rw [adj_iff] <;> omega
  · refine hmain (x, mv sy y) h1 ?_ (Or.inr rfl)
    cases sy <;> simp only [mv, Bool.false_eq_true, ↓reduceIte] <;> rw [adj_iff] <;> omega


/-! ### Counting: the Euler characteristic of a region -/

section Count

variable (Wb Hb)

/-- The weight of a site: `+1` for a qubit, `-1` for a check. -/
def wt (p : Site) : ℤ :=
  (if isQ p.1 p.2 = true then 1 else 0) - (if isCheck true p.1 p.2 = true then 1 else 0) -
    (if isCheck false p.1 p.2 = true then 1 else 0)

/-- The Euler characteristic of a region: qubits minus checks. -/
def chi (R : Region) : ℤ := ∑ p ∈ (bx Wb Hb).filter (fun p => R p.1 p.2 = true), wt p

/-- The signed sum `∑_{x₀ ≤ x ≤ x₁} (-1)^x`. -/
def alt (x0 x1 : ℕ) : ℤ := ∑ x ∈ Finset.Icc x0 x1, (-1 : ℤ) ^ x

variable {Wb Hb}

theorem chi_eq (R : Region) :
    chi Wb Hb R = (qs Wb Hb R).card - (cs Wb Hb R true).card - (cs Wb Hb R false).card := by
  simp only [chi, wt, Finset.sum_sub_distrib, Finset.sum_boole, Finset.filter_filter, qs, cs,
    Bool.and_eq_true]

theorem chi_uni {A B : Region} (h : ∀ x y, A x y = true → B x y = false) :
    chi Wb Hb (uni A B) = chi Wb Hb A + chi Wb Hb B := by
  simp only [chi, uni, Bool.or_eq_true]
  rw [Finset.filter_or, Finset.sum_union]
  rw [Finset.disjoint_filter]
  intro p _ hA hB
  rw [h _ _ hA] at hB
  exact Bool.false_ne_true hB

theorem wt_eq (x y : ℕ) : wt (x, y) = -((-1 : ℤ) ^ x * (-1) ^ y) := by
  rcases Nat.even_or_odd x with hx | hx <;> rcases Nat.even_or_odd y with hy | hy <;>
    simp only [hx.neg_one_pow, hy.neg_one_pow] <;>
    simp only [wt, isQ, isCheck, ↓reduceIte, Bool.false_eq_true, Bool.and_eq_true, beq_iff_eq,
      Nat.even_iff, Nat.odd_iff] at hx hy ⊢ <;> simp [hx, hy] <;> omega

theorem chi_box {x0 x1 y0 y1 : ℕ} (hx : x1 < Wb) (hy : y1 < Hb) :
    chi Wb Hb (box x0 x1 y0 y1) = -(alt x0 x1 * alt y0 y1) := by
  have hf : (bx Wb Hb).filter (fun p => box x0 x1 y0 y1 p.1 p.2 = true) =
      Finset.Icc x0 x1 ×ˢ Finset.Icc y0 y1 := by
    ext ⟨x, y⟩
    simp only [bx, box, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_Icc, Bool.and_eq_true, decide_eq_true_eq]
    omega
  rw [chi, hf, Finset.sum_product, alt, alt, Finset.sum_mul_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => wt_eq x y

theorem alt_eq {x0 x1 : ℕ} (h : x0 ≤ x1) :
    alt x0 x1 = if x0 % 2 = x1 % 2 then (if x0 % 2 = 0 then 1 else -1) else 0 := by
  induction x1, h using Nat.le_induction with
  | base =>
    rw [alt, Finset.Icc_self, Finset.sum_singleton]
    rcases Nat.even_or_odd x0 with hx | hx <;> simp only [hx.neg_one_pow] <;>
      simp only [Nat.even_iff, Nat.odd_iff] at hx <;> simp [hx]
  | succ n hn ih =>
    rw [alt, Finset.sum_Icc_succ_top (by omega), ← alt, ih]
    rcases Nat.even_or_odd (n + 1) with hx | hx <;> simp only [hx.neg_one_pow] <;>
      simp only [Nat.even_iff, Nat.odd_iff] at hx <;> split_ifs <;> omega

end Count

/-! ### Assembly -/

theorem numLogical_eq_one {R : Region} (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0)
    (hX : LinearIndependent F2 (hm Wb Hb R true).row)
    (hZ : LinearIndependent F2 (hm Wb Hb R false).row) (hchi : chi Wb Hb R = 1) :
    (CSSCode.ofCheck _ _ hc).toStabCode.numLogical = 1 := by
  have h := CSSCode.numLogical_ofCheck_add _ _ hc
  rw [hX.rank_matrix, hZ.rank_matrix, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  rw [chi_eq] at hchi
  omega

theorem numLogical_eq_zero {R : Region} (hc : hm Wb Hb R true * (hm Wb Hb R false)ᵀ = 0)
    (hX : LinearIndependent F2 (hm Wb Hb R true).row)
    (hZ : LinearIndependent F2 (hm Wb Hb R false).row) (hchi : chi Wb Hb R = 0) :
    (CSSCode.ofCheck _ _ hc).toStabCode.numLogical = 0 := by
  have h := CSSCode.numLogical_ofCheck_add _ _ hc
  rw [hX.rank_matrix, hZ.rank_matrix, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe] at h
  rw [chi_eq] at hchi
  omega

/-- The overlap parity of a string with the check at `(x, y)`, for a string inside the
region. -/
def nbP (P : Region) (x y : ℕ) : F2 :=
  ind (P (x + 1) y) + ind (P (x - 1) y) + ind (P x (y + 1)) + ind (P x (y - 1))

theorem nbPar_eq_nbP {R P : Region} (h : ∀ u v, P u v = true → R u v = true) (x y : ℕ) :
    nbPar R P x y = nbP P x y := by
  have key : ∀ u v, (R u v && P u v) = P u v := by
    intro u v
    cases hP : P u v
    · simp
    · simp [h u v hP]
  simp only [nbPar, nbP, key]

/-- Two strings meet in exactly one site, a qubit. -/
def Crosses (P Q : Region) : Prop :=
  ∃ x y, isQ x y = true ∧ P x y = true ∧ Q x y = true ∧
    ∀ u v, P u v = true → Q u v = true → u = x ∧ v = y

/-- **Certificate of a patch encoding one qubit with distance `≥ d`.** A diagonally closed
region of Euler characteristic `1` whose checks of each type admit a sweep direction encodes one
qubit; if moreover it carries `d` disjoint `X` strings and `d` disjoint `Z` strings, commuting
with the checks of the other type, each `Z` string crossing the first `X` string once and each
`X` string crossing the first `Z` string once, both distances are at least `d`. -/
theorem encodesOneIn_of {R : Region} {d : ℕ} (hR : Inside Wb Hb R) (hd : DiagClosed R)
    (hchi : chi Wb Hb R = 1) (sxX syX sxZ syZ : Bool)
    (hqX : ∀ x y, R x y = true → isCheck true x y = true →
      R (mv sxX x) y = true ∨ R x (mv syX y) = true)
    (hqZ : ∀ x y, R x y = true → isCheck false x y = true →
      R (mv sxZ x) y = true ∨ R x (mv syZ y) = true)
    (Xf Zf : ℕ → Region)
    (hXR : ∀ j < d, ∀ u v, Xf j u v = true → R u v = true)
    (hZR : ∀ i < d, ∀ u v, Zf i u v = true → R u v = true)
    (hXc : ∀ j < d, ∀ x y, R x y = true → isCheck false x y = true → nbP (Xf j) x y = 0)
    (hZc : ∀ i < d, ∀ x y, R x y = true → isCheck true x y = true → nbP (Zf i) x y = 0)
    (hXd : ∀ i < d, ∀ j < d, i ≠ j → ∀ x y, Xf i x y = true → Xf j x y = true → False)
    (hZd : ∀ i < d, ∀ j < d, i ≠ j → ∀ x y, Zf i x y = true → Zf j x y = true → False)
    (hXZ : ∀ i < d, Crosses (Xf 0) (Zf i)) (hZX : ∀ j < d, Crosses (Xf j) (Zf 0))
    (hd0 : 0 < d) :
    EncodesOneIn Wb Hb R d := by
  have hXc' : ∀ j < d, ∀ x y, R x y = true → isCheck false x y = true →
      nbPar R (Xf j) x y = 0 := fun j hj x y h1 h2 => by
    rw [nbPar_eq_nbP (hXR j hj)]; exact hXc j hj x y h1 h2
  have hZc' : ∀ i < d, ∀ x y, R x y = true → isCheck true x y = true →
      nbPar R (Zf i) x y = 0 := fun i hi x y h1 h2 => by
    rw [nbPar_eq_nbP (hZR i hi)]; exact hZc i hi x y h1 h2
  have hc := hm_mul_transpose hR hd
  have hk := numLogical_eq_one hc (linearIndependent_hm hR sxX syX hqX)
    (linearIndependent_hm hR sxZ syZ hqZ) hchi
  refine ⟨hc, hk, ?_, ?_⟩
  · refine CSSCode.xDistGE_of_crossing hc hk (xb := sv Wb Hb R (Xf 0))
      (zs := fun i => sv Wb Hb R (Zf i.val)) (mulVec_sv_eq_zero hR (hXc' 0 hd0))
      (fun i => mulVec_sv_eq_zero hR (hZc' i.val i.isLt)) (fun i => ?_)
      (fun i j hij => sv_disj (hZd i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij)))
    obtain ⟨x, y, h2, h3, h4, h5⟩ := hXZ i.val i.isLt
    exact sv_dot_sv_eq_one hR (hXR 0 hd0 x y h3) h2 h3 h4 fun u v _ _ hp hq => h5 u v hp hq
  · refine CSSCode.zDistGE_of_crossing hc hk (zb := sv Wb Hb R (Zf 0))
      (xs := fun i => sv Wb Hb R (Xf i.val)) (mulVec_sv_eq_zero hR (hZc' 0 hd0))
      (fun i => mulVec_sv_eq_zero hR (hXc' i.val i.isLt)) (fun i => ?_)
      (fun i j hij => sv_disj (hXd i.val i.isLt j.val j.isLt (Fin.val_ne_of_ne hij)))
    obtain ⟨x, y, h2, h3, h4, h5⟩ := hZX i.val i.isLt
    rw [dotProduct_comm]
    exact sv_dot_sv_eq_one hR (hXR i.val i.isLt x y h3) h2 h3 h4 fun u v _ _ hp hq => h5 u v hp hq

/-- **Certificate of a patch encoding no qubit**: Euler characteristic `0` and sweep
directions for both types of checks. -/
theorem encodesNoneIn_of {R : Region} (hR : Inside Wb Hb R) (hd : DiagClosed R)
    (hchi : chi Wb Hb R = 0) (sxX syX sxZ syZ : Bool)
    (hqX : ∀ x y, R x y = true → isCheck true x y = true →
      R (mv sxX x) y = true ∨ R x (mv syX y) = true)
    (hqZ : ∀ x y, R x y = true → isCheck false x y = true →
      R (mv sxZ x) y = true ∨ R x (mv syZ y) = true) :
    EncodesNoneIn Wb Hb R :=
  ⟨hm_mul_transpose hR hd, numLogical_eq_zero _ (linearIndependent_hm hR sxX syX hqX)
    (linearIndependent_hm hR sxZ syZ hqZ) hchi⟩


/-! ### Strings -/

/-- The horizontal run of sites `(x, y)`, `x₀ ≤ x ≤ x₁`, `x ≡ x₀ (mod 2)`. -/
def hrun (x0 x1 y0 : ℕ) : Region := fun x y => decide (y = y0 ∧ x0 ≤ x ∧ x ≤ x1 ∧ x % 2 = x0 % 2)

/-- The vertical run of sites `(x, y)`, `y₀ ≤ y ≤ y₁`, `y ≡ y₀ (mod 2)`. -/
def vrun (x0 y0 y1 : ℕ) : Region := fun x y => decide (x = x0 ∧ y0 ≤ y ∧ y ≤ y1 ∧ y % 2 = y0 % 2)

/-- The data part after the upper split, as a union of boxes. -/
def D1 (L : ℕ) : Region :=
  uni (box (a L - 1) (a L + 2 * L - 2) (b L - 2 * L) (b L - 1))
    (uni (box (a L - 1) (a L + 4 * L - 1) (b L) (b L))
      (uni (box (a L - 2 * L - 1) (a L + 4 * L - 1) (b L + 1) (b L + 2 * L - 2))
        (uni (box (a L - 2 * L - 1) (a L - 2) (b L + 2 * L - 1) (b L + 2 * L))
          (box (a L + 2 * L) (a L + 4 * L - 1) (b L + 2 * L - 1) (b L + 2 * L - 1)))))

/-- The data part after the right split, as a union of boxes. -/
def D2 (L : ℕ) : Region :=
  uni (box (a L - 1) (a L + 2 * L - 2) (b L - 2 * L) (b L - 1))
    (uni (box (a L - 1) (a L + 2 * L - 3) (b L) (b L))
      (uni (box (a L - 2 * L - 1) (a L + 2 * L - 3) (b L + 1) (b L + 2 * L - 2))
        (box (a L - 2 * L - 1) (a L - 2) (b L + 2 * L - 1) (b L + 2 * L))))

/-- The data part after the lower split, as a union of boxes. -/
def D3 (L : ℕ) : Region :=
  uni (box (a L - 1) (a L + 2 * L - 3) (b L) (b L))
    (uni (box (a L - 2 * L - 1) (a L + 2 * L - 3) (b L + 1) (b L + 2 * L - 2))
      (box (a L - 2 * L - 1) (a L - 2) (b L + 2 * L - 1) (b L + 2 * L)))

/-- The `Z` strings of the cross and of the data parts: the rows `b + 2i` from the rough left
side to `x₁` (the lowest one from the lower ancilla). -/
def zRow (L x1 i : ℕ) : Region := fun x y =>
  decide (y = b L + 2 * i ∧ x % 2 = 1 ∧ x ≤ x1 ∧ (a L - 1 ≤ x ∨ (1 ≤ i ∧ a L - 2 * L - 1 ≤ x)))

/-! ### Subtraction-free coordinates

The layout coordinates are written with truncated subtractions such as `a L + 2 * L - 2`;
`omega` case-splits on each of them. These rewrite rules remove all of them. -/

section NormSub

variable {L : ℕ}

theorem aS1 : a L - 1 = 2 * L + 1 := by rw [a_def]; omega
theorem aS2 : a L - 2 = 2 * L := by rw [a_def]; omega
theorem aS2L : a L - 2 * L = 2 := by rw [a_def]; omega
theorem aP2S1 : a L + 2 * L - 1 = 4 * L + 1 := by rw [a_def]; omega
theorem aP2S2 : a L + 2 * L - 2 = 4 * L := by rw [a_def]; omega
theorem aP2S3 : a L + 2 * L - 3 = 4 * L - 1 := by rw [a_def]; omega
theorem aP4S1 : a L + 4 * L - 1 = 6 * L + 1 := by rw [a_def]; omega
theorem aPjS1 (j : ℕ) : a L + 2 * j - 1 = 2 * L + 2 * j + 1 := by rw [a_def]; omega
theorem bS1 : b L - 1 = 2 * L + 1 := by rw [b_def]; omega
theorem bS2 : b L - 2 = 2 * L := by rw [b_def]; omega
theorem bS2L : b L - 2 * L = 2 := by rw [b_def]; omega
theorem bP2S1 : b L + 2 * L - 1 = 4 * L + 1 := by rw [b_def]; omega
theorem bP2S2 : b L + 2 * L - 2 = 4 * L := by rw [b_def]; omega
theorem bP2PjS1 (j : ℕ) : b L + 2 * L + 2 * j - 1 = 4 * L + 2 * j + 1 := by rw [b_def]; omega
theorem bPjS1 (j : ℕ) : b L + 2 * j - 1 = 2 * L + 2 * j + 1 := by rw [b_def]; omega

end NormSub

/-- Unfold regions, strings and checks into linear arithmetic. -/
macro "reg_simp" : tactic => `(tactic| (
  simp only [uni, box, patchD, ancT, seamT, ancR, seamR, ancB, seamB, ancL, seamL, start,
    merged1, merged2, merged3, merged4, patchDRot, hrun, vrun, D1, D2, D3, zRow, isQ, isCheck,
    adj, mv,
    Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Bool.not_eq_true',
    Bool.false_eq_true, decide_eq_false_iff_not, Bool.or_eq_false_iff,
    Bool.and_eq_false_imp, ne_eq, ↓reduceIte, true_and, and_true, and_self, Bool.true_eq_false,
    Bool.not_true, Bool.not_false, beq_eq_false_iff_ne, or_assoc] at * <;>
  (try simp only [aS1, aS2, aS2L, aP2S1, aP2S2, aP2S3, aP4S1, aPjS1, bS1, bS2, bS2L, bP2S1,
    bP2S2, bP2PjS1, bPjS1] at *) <;>
  (try simp only [a_def, b_def, W_def, H_def, true_and, and_true, and_self] at *)))

/-- Prove that a string meets the checks of a region evenly: unfold, split the four
neighbours, and close every case by `decide` or `omega`. -/
macro "par_omega" : tactic => `(tactic| (
  simp only [nbP, hrun, vrun, zRow, uni, ← Bool.decide_and, ← Bool.decide_or, ind_decide] <;>
  split_ifs <;> reg_simp <;> first | decide | (exfalso; omega)))

/-- Prove that a site of a union of boxes satisfies one of a disjunction: split the
hypothesis into boxes and try the disjuncts. -/
macro "box_pick" : tactic => `(tactic| (reg_simp <;> split_or h <;> pick_disj))

/-- Two strings meet in exactly one site. -/
macro "cross_tac " x:term:max y:term:max : tactic => `(tactic| (
  refine ⟨$x, $y, ?_, ?_, ?_, ?_⟩ <;> (try intro u v h1 h2) <;> reg_simp <;> omega))

/-- The value of `∑_{x₀ ≤ x ≤ x₁} (-1)^x` from the parities of the ends. -/
def pv : ℕ → ℕ → ℤ
  | 0, 0 => 1
  | 1, 1 => -1
  | _, _ => 0

theorem chi_box_of {x0 x1 y0 y1 : ℕ} (p q r s : ℕ) (hx : x1 < Wb) (hy : y1 < Hb)
    (h1 : x0 ≤ x1) (h2 : y0 ≤ y1) (e1 : x0 % 2 = p) (e2 : x1 % 2 = q) (e3 : y0 % 2 = r)
    (e4 : y1 % 2 = s) : chi Wb Hb (box x0 x1 y0 y1) = -(pv p q * pv r s) := by
  rw [chi_box hx hy, alt_eq h1, alt_eq h2]
  have hp : p = 0 ∨ p = 1 := by omega
  have hq : q = 0 ∨ q = 1 := by omega
  have hr : r = 0 ∨ r = 1 := by omega
  have hs : s = 0 ∨ s = 1 := by omega
  rcases hp with rfl | rfl <;> rcases hq with rfl | rfl <;> rcases hr with rfl | rfl <;>
    rcases hs with rfl | rfl <;> simp [e1, e2, e3, e4, pv]

end RegionCode

end PatchRotation

namespace PatchRotation

namespace RegionCode

/-! ## The stages of the rotation for every `L` -/

section Stages

variable {L : ℕ}

/-- A region of the cross is inside the bounding box. -/
theorem inside_of_le {R : Region} (h : ∀ x y, R x y = true → merged4 L x y = true) :
    Inside (W L) (H L) R := fun x y hR => merged4_bounds (h x y hR)

/-- Compute the Euler characteristic of a box of the layout with the given parities of its
ends. -/
macro "chi_eval " p:term:max q:term:max r:term:max s:term:max : tactic => `(tactic| (
  rw [chi_box_of $p $q $r $s] <;> first | (norm_num [pv]; done) |
    (simp only [a_def, b_def, W_def, H_def]; omega)))

/-! ### The data patch -/

theorem patchD_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (patchD L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) ?_ ?_ true true true true
    ?_ ?_ (fun j => hrun (a L) (a L + 2 * L - 2) (b L + 1 + 2 * j))
    (fun i => vrun (a L + 2 * i) (b L + 1) (b L + 2 * L - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    (by omega)
  · intro x y u v hc hf _ _ _
    reg_simp
    omega
  · rw [patchD]; chi_eval 0 0 1 1
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L + 2 * i) (b L + 1)
  · intro j hj; cross_tac (a L) (b L + 1 + 2 * j)

/-! ### The data parts after the splits -/

theorem any_hline (k x0 y0 x y : ℕ) :
    ((List.range k).map fun i => (x0 + 2 * i, y0)).any (adj (x, y)) =
      decide (((y + 1 = y0 ∨ y0 + 1 = y) ∧ x0 ≤ x ∧ x < x0 + 2 * k ∧ x % 2 = x0 % 2) ∨
        (y = y0 ∧ ((x0 ≤ x + 1 ∧ x + 1 < x0 + 2 * k ∧ (x + 1) % 2 = x0 % 2) ∨
          (x0 + 1 ≤ x ∧ x < x0 + 2 * k + 1 ∧ (x + 1) % 2 = x0 % 2)))) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    rw [adj_iff] at h
    omega
  · rintro (⟨h1, h2, h3, h4⟩ | ⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩)
    · exact ⟨_, ⟨(x - x0) / 2, by omega, rfl⟩, by rw [adj_iff]; omega⟩
    · exact ⟨_, ⟨(x + 1 - x0) / 2, by omega, rfl⟩, by rw [adj_iff]; omega⟩
    · exact ⟨_, ⟨(x - 1 - x0) / 2, by omega, rfl⟩, by rw [adj_iff]; omega⟩

theorem any_vline (k x0 y0 x y : ℕ) :
    ((List.range k).map fun i => (x0, y0 + 2 * i)).any (adj (x, y)) =
      decide ((x = x0 ∧ ((y0 ≤ y + 1 ∧ y + 1 < y0 + 2 * k ∧ (y + 1) % 2 = y0 % 2) ∨
          (y0 + 1 ≤ y ∧ y < y0 + 2 * k + 1 ∧ (y + 1) % 2 = y0 % 2))) ∨
        ((x + 1 = x0 ∨ x0 + 1 = x) ∧ y0 ≤ y ∧ y < y0 + 2 * k ∧ y % 2 = y0 % 2)) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq, List.any_eq_true]
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨_, ⟨i, hi, rfl⟩, h⟩
    rw [adj_iff] at h
    omega
  · rintro (⟨h1, ⟨h2, h3, h4⟩ | ⟨h2, h3, h4⟩⟩ | ⟨h1, h2, h3, h4⟩)
    · exact ⟨_, ⟨(y + 1 - y0) / 2, by omega, rfl⟩, by rw [adj_iff]; omega⟩
    · exact ⟨_, ⟨(y - 1 - y0) / 2, by omega, rfl⟩, by rw [adj_iff]; omega⟩
    · exact ⟨_, ⟨(y - y0) / 2, by omega, rfl⟩, by rw [adj_iff]; omega⟩

/-- Unfold the data parts after the splits into linear arithmetic. -/
macro "cut_simp" : tactic => `(tactic| (
  simp only [data1, data2, data3, data4, split1, split2, split3, split4, cut, remT, remR, remB,
    remL, contains_cutT, contains_cutR, contains_cutB, contains_cutL] at * <;>
  simp only [cutT, cutR, cutB, cutL, List.any_append, List.any_cons, List.any_nil, any_hline,
    any_vline, Bool.or_false, hseg, vseg] at * <;>
  reg_simp <;> simp only [or_assoc, and_assoc] at *))

/-- Prove an identity of two regions given as unions of boxes cut by linear conditions:
split the hypothesis into its boxes and try the disjuncts of the goal one by one. -/
macro "region_iff" : tactic => `(tactic| (
  constructor
  · intro h
    (try casesm* _ ∧ _, _ ∨ _) <;> pick_disj
  · intro h
    (try casesm* _ ∨ _) <;> repeat' apply And.intro
    all_goals first | omega | pick_disj))

set_option maxHeartbeats 2000000 in
-- `omega` over the case split of the cut regions
theorem data1_eq (hL : 2 ≤ L) : data1 L = D1 L := by
  funext x y
  rw [Bool.eq_iff_iff]
  simp only [D1]
  cut_simp
  region_iff


theorem data2_step (x y : ℕ) : data2 L x y = (data1 L x y && !((cutR L).contains (x, y)) &&
    !(isCheck true x y && (cutR L).any (adj (x, y))) && !remR L x y) := by
  simp only [data2, data1, split2, cut, Bool.not_false]
  cases split1 L x y <;> cases remT L x y <;> cases remR L x y <;> simp

theorem data3_step (x y : ℕ) : data3 L x y = (data2 L x y && !((cutB L).contains (x, y)) &&
    !(isCheck false x y && (cutB L).any (adj (x, y))) && !remB L x y) := by
  simp only [data3, data2, split3, cut, Bool.not_true]
  cases split2 L x y <;> cases remT L x y <;> cases remR L x y <;> cases remB L x y <;> simp

theorem data4_step (x y : ℕ) : data4 L x y = (data3 L x y && !((cutL L).contains (x, y)) &&
    !(isCheck true x y && (cutL L).any (adj (x, y))) && !remL L x y) := by
  simp only [data4, data3, split4, cut, Bool.not_false]
  cases split3 L x y <;> cases remT L x y <;> cases remR L x y <;> cases remB L x y <;>
    cases remL L x y <;> simp

theorem data2_eq (hL : 2 ≤ L) : data2 L = D2 L := by
  funext x y
  rw [data2_step, data1_eq hL, Bool.eq_iff_iff]
  simp only [D1, D2]
  cut_simp
  region_iff

theorem data3_eq (hL : 2 ≤ L) : data3 L = D3 L := by
  funext x y
  rw [data3_step, data2_eq hL, Bool.eq_iff_iff]
  simp only [D2, D3]
  cut_simp
  region_iff

/-- **The data part after the four splits is the rotated patch, for every `L ≥ 2`**
(`PatchRotation.data4_eq` checks it at `L = 3`). -/
theorem data4_eq_allL (hL : 2 ≤ L) : data4 L = patchDRot L := by
  funext x y
  rw [data4_step, data3_eq hL, Bool.eq_iff_iff]
  simp only [D3]
  cut_simp
  region_iff


/-! ### Euler characteristics of the pieces -/

theorem chi_patchD (hL : 2 ≤ L) : chi (W L) (H L) (patchD L) = 1 := by
  rw [patchD]; chi_eval 0 0 1 1

theorem chi_seamT (hL : 2 ≤ L) : chi (W L) (H L) (seamT L) = 0 := by
  rw [seamT]; chi_eval 0 1 0 0

theorem chi_ancT (hL : 2 ≤ L) : chi (W L) (H L) (ancT L) = 0 := by
  rw [ancT]; chi_eval 0 1 1 0

theorem chi_seamR (hL : 2 ≤ L) : chi (W L) (H L) (seamR L) = 0 := by
  rw [seamR]; chi_eval 1 1 0 1

theorem chi_ancR (hL : 2 ≤ L) : chi (W L) (H L) (ancR L) = 0 := by
  rw [ancR]; chi_eval 0 1 0 1

theorem chi_seamB (hL : 2 ≤ L) : chi (W L) (H L) (seamB L) = 0 := by
  rw [seamB]; chi_eval 1 0 0 0

theorem chi_ancB (hL : 2 ≤ L) : chi (W L) (H L) (ancB L) = 0 := by
  rw [ancB]; chi_eval 1 0 0 1

theorem chi_seamL (hL : 2 ≤ L) : chi (W L) (H L) (seamL L) = 0 := by
  rw [seamL]; chi_eval 1 1 1 0

theorem chi_ancL (hL : 2 ≤ L) : chi (W L) (H L) (ancL L) = 0 := by
  rw [ancL]; chi_eval 1 0 1 0

theorem chi_patchDRot (hL : 2 ≤ L) : chi (W L) (H L) (patchDRot L) = 1 := by
  rw [patchDRot]; chi_eval 1 1 0 0

/-- Disjointness of two regions of the layout. -/
macro "disj_tac" : tactic => `(tactic| (intro x y h; reg_simp; omega))

theorem chi_merged1 (hL : 2 ≤ L) : chi (W L) (H L) (merged1 L) = 1 := by
  rw [merged1, chi_uni (by disj_tac), chi_uni (by disj_tac), chi_patchD hL, chi_seamT hL,
    chi_ancT hL]
  norm_num

theorem chi_merged2 (hL : 2 ≤ L) : chi (W L) (H L) (merged2 L) = 1 := by
  rw [merged2, chi_uni (by disj_tac), chi_uni (by disj_tac), chi_merged1 hL, chi_seamR hL,
    chi_ancR hL]
  norm_num

theorem chi_merged3 (hL : 2 ≤ L) : chi (W L) (H L) (merged3 L) = 1 := by
  rw [merged3, chi_uni (by disj_tac), chi_uni (by disj_tac), chi_merged2 hL, chi_seamB hL,
    chi_ancB hL]
  norm_num

theorem chi_merged4 (hL : 2 ≤ L) : chi (W L) (H L) (merged4 L) = 1 := by
  rw [merged4, chi_uni (by disj_tac), chi_uni (by disj_tac), chi_merged3 hL, chi_seamL hL,
    chi_ancL hL]
  norm_num

theorem chi_D1 (hL : 2 ≤ L) : chi (W L) (H L) (D1 L) = 1 := by
  rw [D1, chi_uni (by disj_tac), chi_uni (by disj_tac), chi_uni (by disj_tac),
    chi_uni (by disj_tac)]
  rw [chi_box_of 1 0 0 1, chi_box_of 1 1 0 0, chi_box_of 1 1 1 0, chi_box_of 1 0 1 0,
    chi_box_of 0 1 1 1] <;> first | (norm_num [pv]; done) |
    (simp only [a_def, b_def, W_def, H_def]; omega)

theorem chi_D2 (hL : 2 ≤ L) : chi (W L) (H L) (D2 L) = 1 := by
  rw [D2, chi_uni (by disj_tac), chi_uni (by disj_tac), chi_uni (by disj_tac)]
  rw [chi_box_of 1 0 0 1, chi_box_of 1 1 0 0, chi_box_of 1 1 1 0, chi_box_of 1 0 1 0] <;>
    first | (norm_num [pv]; done) | (simp only [a_def, b_def, W_def, H_def]; omega)

theorem chi_D3 (hL : 2 ≤ L) : chi (W L) (H L) (D3 L) = 1 := by
  rw [D3, chi_uni (by disj_tac), chi_uni (by disj_tac)]
  rw [chi_box_of 1 1 0 0, chi_box_of 1 1 1 0, chi_box_of 1 0 1 0] <;>
    first | (norm_num [pv]; done) | (simp only [a_def, b_def, W_def, H_def]; omega)

/-! ### Diagonal closedness -/

/-- A union of boxes is diagonally closed. -/
macro "diag_tac" : tactic => `(tactic| (
  intro x y u v hc hf _ _ _
  reg_simp
  split_or hc <;> split_or hf <;> exact ⟨by pick_disj, by pick_disj⟩))

theorem patchD_diag : DiagClosed (patchD L) := by diag_tac

theorem patchDRot_diag : DiagClosed (patchDRot L) := by diag_tac

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D1_diag (hL : 2 ≤ L) : DiagClosed (D1 L) := by diag_tac

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D2_diag (hL : 2 ≤ L) : DiagClosed (D2 L) := by diag_tac

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D3_diag (hL : 2 ≤ L) : DiagClosed (D3 L) := by diag_tac


/-! ### Sweep directions of the `Z` checks of the merged patches -/

/-- Every check of type `t` of `R` has a qubit of `R` in direction `sx` or `sy`. -/
def Quad (R : Region) (t sx sy : Bool) : Prop :=
  ∀ x y, R x y = true → isCheck t x y = true → R (mv sx x) y = true ∨ R x (mv sy y) = true

/-- Sweep directions for a union: those of `A`, and for the checks of `B`, neighbours in a
subregion `C` of the union. -/
theorem quad_uni {A B C : Region} {t sx sy : Bool} (hA : Quad A t sx sy)
    (hB : ∀ x y, B x y = true → isCheck t x y = true →
      C (mv sx x) y = true ∨ C x (mv sy y) = true)
    (hC : ∀ x y, C x y = true → uni A B x y = true) : Quad (uni A B) t sx sy := by
  intro x y h hc
  simp only [uni, Bool.or_eq_true] at h
  rcases h with h | h
  · rcases hA x y h hc with h' | h'
    · exact Or.inl (by simp [uni, h'])
    · exact Or.inr (by simp [uni, h'])
  · rcases hB x y h hc with h' | h'
    · exact Or.inl (hC _ _ h')
    · exact Or.inr (hC _ _ h')

/-- Checks of `B` with a neighbour in `B` itself. -/
theorem sub_uni_right {A B : Region} (x y : ℕ) (h : B x y = true) : uni A B x y = true := by
  simp [uni, h]

/-- Checks of `B` with a neighbour in `B` or in the data patch. -/
theorem sub_uni_patchD {A B : Region} (hA : ∀ x y, patchD L x y = true → A x y = true)
    (x y : ℕ) (h : uni (patchD L) B x y = true) : uni A B x y = true := by
  simp only [uni, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · exact Or.inl (hA x y h)
  · exact Or.inr h

theorem merged1_quadZ : Quad (merged1 L) false true false := by
  intro x y h _; box_pick

theorem merged1_quadX : Quad (merged1 L) true true true := by
  intro x y h _; box_pick

theorem merged2_quadZ : Quad (merged2 L) false true false := by
  rw [merged2]
  exact quad_uni merged1_quadZ (fun x y h _ => by box_pick) sub_uni_right

theorem merged2_quadX : Quad (merged2 L) true true true := by
  rw [merged2]
  exact quad_uni merged1_quadX (fun x y h _ => by box_pick) sub_uni_right

theorem merged3_quadZ : Quad (merged3 L) false true false := by
  rw [merged3]
  exact quad_uni merged2_quadZ (fun x y h _ => by box_pick) sub_uni_right

theorem merged3_quadX : Quad (merged3 L) true true true := by
  rw [merged3]
  exact quad_uni merged2_quadX (C := uni (patchD L) (uni (seamB L) (ancB L)))
    (fun x y h _ => by box_pick)
    (sub_uni_patchD fun x y h => by simp [merged2, merged1, uni, h])

theorem merged4_quadZ : Quad (merged4 L) false true false := by
  rw [merged4]
  exact quad_uni merged3_quadZ (C := uni (patchD L) (uni (seamL L) (ancL L)))
    (fun x y h _ => by box_pick)
    (sub_uni_patchD fun x y h => by simp [merged3, merged2, merged1, uni, h])

theorem merged4_quadX : Quad (merged4 L) true true true := by
  rw [merged4]
  exact quad_uni merged3_quadX (fun x y h _ => by box_pick) sub_uni_right

/-! ### The patches after the merges -/

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged1_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged1 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) (merged1_diag hL)
    (chi_merged1 hL) true true true true ?_ ?_
    (fun j => hrun (a L) (a L + 2 * L - 2) (b L + 1 + 2 * j))
    (fun i => uni (vrun (a L + 2 * i) (b L + 1) (b L + 2 * L + 2 * i - 1))
      (hrun (a L + 2 * i + 1) (a L + 2 * L - 1) (b L + 2 * L + 2 * i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L + 2 * i) (b L + 1)
  · intro j hj; cross_tac (a L) (b L + 1 + 2 * j)

set_option maxHeartbeats 4000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged2_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged2 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) (merged2_diag hL)
    (chi_merged2 hL) true true true false ?_ ?_
    (fun j => uni (hrun (a L) (a L + 2 * L - 2 + 2 * j) (b L + 1 + 2 * j))
      (vrun (a L + 2 * L - 1 + 2 * j) (b L) (b L + 2 * j)))
    (fun i => uni (vrun (a L + 2 * i) (b L + 1) (b L + 2 * L + 2 * i - 1))
      (hrun (a L + 2 * i + 1) (a L + 2 * L - 1) (b L + 2 * L + 2 * i)))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · exact merged2_quadX
  · exact merged2_quadZ
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L + 2 * i) (b L + 1)
  · intro j hj; cross_tac (a L) (b L + 1 + 2 * j)

/-- The `X` strings after the lower merge: the column `a - 1` across the lower ancilla, and
the columns `a + 2j - 1` (`j ≥ 1`) across the whole cross. -/
def m3X (L j : ℕ) : Region :=
  if j = 0 then vrun (a L - 1) (b L - 2 * L) (b L)
  else vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem merged3_xpar0 (x y : ℕ) (h : merged3 L x y = true) (hc : isCheck false x y = true) :
    nbP (vrun (a L - 1) (b L - 2 * L) (b L)) x y = 0 := by
  par_omega

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the string
theorem merged3_xpar (j : ℕ) (hj : j < L) (x y : ℕ) (h : merged3 L x y = true)
    (hc : isCheck false x y = true) :
    nbP (vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 4 * L)) x y = 0 := by
  par_omega

/-- The patch after the lower merge lies in the box `[a - 1, a + 4L - 1] × [b - 2L, b + 4L]`. -/
theorem merged3_bbox {x y : ℕ} (h : merged3 L x y = true) :
    a L - 1 ≤ x ∧ x ≤ a L + 4 * L - 1 ∧ b L - 2 * L ≤ y ∧ y ≤ b L + 4 * L := by
  reg_simp; omega

/-- The overlap parity is additive over disjoint strings. -/
theorem nbP_uni {P Q : Region} (hd : ∀ u v, P u v = true → Q u v = true → False) (x y : ℕ) :
    nbP (uni P Q) x y = nbP P x y + nbP Q x y := by
  have key : ∀ u v, ind (uni P Q u v) = ind (P u v) + ind (Q u v) := by
    intro u v
    simp only [uni]
    cases hP : P u v <;> cases hQ : Q u v
    · decide
    · decide
    · decide
    · exact (hd u v hP hQ).elim
  simp only [nbP, key]
  ring

/-- A horizontal run meets a check between its qubits evenly, except next to its two ends. -/
theorem nbP_hrun {x0 x1 y0 x y : ℕ} (hx : x % 2 ≠ x0 % 2) (hy : y % 2 = y0 % 2)
    (h01 : x0 ≤ x1 + 2) (hp : x1 % 2 = x0 % 2) (hx0 : 1 ≤ x0) :
    nbP (hrun x0 x1 y0) x y =
      ind (decide (y = y0 ∧ x + 1 = x0)) + ind (decide (y = y0 ∧ x = x1 + 1)) := by
  simp only [nbP, hrun, ind_decide]
  split_ifs <;> first | decide | (exfalso; omega)

/-- A vertical run meets a check between its qubits evenly, except next to its two ends. -/
theorem nbP_vrun {x0 y0 y1 x y : ℕ} (hx : x % 2 = x0 % 2) (hy : y % 2 ≠ y0 % 2)
    (h01 : y0 ≤ y1 + 2) (hp : y1 % 2 = y0 % 2) (hy0 : 1 ≤ y0) :
    nbP (vrun x0 y0 y1) x y =
      ind (decide (x = x0 ∧ y + 1 = y0)) + ind (decide (x = x0 ∧ y = y1 + 1)) := by
  simp only [nbP, vrun, ind_decide]
  split_ifs <;> first | decide | (exfalso; omega)

theorem merged3_zpar (i : ℕ) (hi : i < L) (x y : ℕ)
    (h : a L - 1 ≤ x ∧ x ≤ a L + 4 * L - 1 ∧ b L - 2 * L ≤ y ∧ y ≤ b L + 4 * L)
    (hc : isCheck true x y = true) :
    nbP (uni (hrun (a L - 1) (a L + 2 * i - 1) (b L - 2 * i))
      (uni (vrun (a L + 2 * i) (b L - 2 * i + 1) (b L + 2 * i - 1))
        (hrun (a L + 2 * i + 1) (a L + 4 * L - 1) (b L + 2 * i)))) x y = 0 := by
  simp only [isCheck, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hc
  simp only [a_def, b_def] at h ⊢
  rw [nbP_uni (fun u v h1 h2 => by reg_simp; omega), nbP_uni (fun u v h1 h2 => by reg_simp; omega),
    nbP_hrun (by omega) (by omega) (by omega) (by omega) (by omega),
    nbP_vrun (by omega) (by omega) (by omega) (by omega) (by omega),
    nbP_hrun (by omega) (by omega) (by omega) (by omega) (by omega)]
  simp only [ind_decide]
  split_ifs <;> first | decide | (exfalso; omega)

set_option maxHeartbeats 4000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged3_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged3 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) (merged3_diag hL)
    (chi_merged3 hL) true true true false merged3_quadX merged3_quadZ (m3X L)
    (fun i => uni (hrun (a L - 1) (a L + 2 * i - 1) (b L - 2 * i))
      (uni (vrun (a L + 2 * i) (b L - 2 * i + 1) (b L + 2 * i - 1))
        (hrun (a L + 2 * i + 1) (a L + 4 * L - 1) (b L + 2 * i))))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro j hj u v h; simp only [m3X] at h; split_ifs at h <;> box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc
    simp only [m3X]
    split_ifs with h0
    · exact merged3_xpar0 x y h hc
    · exact merged3_xpar j hj x y h hc
  · intro i hi x y h hc; exact merged3_zpar i hi x y (merged3_bbox h) hc
  · intro i hi j hj hij x y h1 h2
    simp only [m3X] at h1 h2
    split_ifs at h1 h2 <;> reg_simp <;> omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; simp only [m3X, ↓reduceIte]; cross_tac (a L - 1) (b L - 2 * i)
  · intro j hj
    simp only [m3X]
    split_ifs with h0
    · subst h0; cross_tac (a L - 1) (b L)
    · cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 4000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem merged4_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (merged4 L) L := by
  refine encodesOneIn_of (fun x y h => merged4_bounds h) (merged4_diag hL)
    (chi_merged4 hL) true true true false ?_ ?_
    (fun j x y => decide (x = a L + 2 * j - 1 ∧ b L - 2 * L ≤ y ∧ y % 2 = 0 ∧
      (y ≤ b L + 2 * L ∨ (1 ≤ j ∧ y ≤ b L + 4 * L))))
    (zRow L (a L + 4 * L - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · exact merged4_quadX
  · exact merged4_quadZ
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

/-! ### The data parts after the splits -/

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D1_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (D1 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega)
    (D1_diag hL) (chi_D1 hL) false true true false ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 2 * L - 2))
    (zRow L (a L + 4 * L - 1)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D2_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (D2 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega)
    (D2_diag hL) (chi_D2 hL) false true true true ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L - 2 * L) (b L + 2 * L - 2))
    (zRow L (a L + 2 * L - 3)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem D3_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (D3 L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega)
    (D3_diag hL) (chi_D3 hL) false true true true ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L) (b L + 2 * L - 2))
    (zRow L (a L + 2 * L - 3)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

set_option maxHeartbeats 1000000 in
-- case analysis over the boxes of the region and the sites of the strings
theorem patchDRot_encodesOne (hL : 2 ≤ L) : EncodesOneIn (W L) (H L) (patchDRot L) L := by
  refine encodesOneIn_of (fun x y h => by reg_simp; omega) patchDRot_diag
    (chi_patchDRot hL) true true true true ?_ ?_
    (fun j => vrun (a L + 2 * j - 1) (b L) (b L + 2 * L - 2))
    (fun i => hrun (a L - 1) (a L + 2 * L - 3) (b L + 2 * i)) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (by omega)
  · intro x y h _; box_pick
  · intro x y h _; box_pick
  · intro j hj u v h; box_pick
  · intro i hi u v h; box_pick
  · intro j hj x y h hc; par_omega
  · intro i hi x y h hc; par_omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi j hj hij x y h1 h2; reg_simp; omega
  · intro i hi; cross_tac (a L - 1) (b L + 2 * i)
  · intro j hj; cross_tac (a L + 2 * j - 1) (b L)

/-! ### All stages -/

/-- **Every stage of the patch rotation encodes one logical qubit with `X`- and `Z`-distance at
least `L`, for every `L ≥ 2`**: the data patch, the four merged patches, the data parts after
the first three splits, and the final data part (`PatchRotation.encodesOne_stages` is the case
`L = 3`, by kernel computation). -/
theorem encodesOne_stages_allL (hL : 2 ≤ L) :
    EncodesOneIn (W L) (H L) (patchD L) L ∧ EncodesOneIn (W L) (H L) (merged1 L) L ∧
      EncodesOneIn (W L) (H L) (merged2 L) L ∧ EncodesOneIn (W L) (H L) (merged3 L) L ∧
      EncodesOneIn (W L) (H L) (merged4 L) L ∧ EncodesOneIn (W L) (H L) (data1 L) L ∧
      EncodesOneIn (W L) (H L) (data2 L) L ∧ EncodesOneIn (W L) (H L) (data3 L) L ∧
      EncodesOneIn (W L) (H L) (data4 L) L := by
  rw [data1_eq hL, data2_eq hL, data3_eq hL, data4_eq_allL hL]
  exact ⟨patchD_encodesOne hL, merged1_encodesOne hL, merged2_encodesOne hL,
    merged3_encodesOne hL, merged4_encodesOne hL, D1_encodesOne hL, D2_encodesOne hL,
    D3_encodesOne hL, patchDRot_encodesOne hL⟩

/-- An instance beyond the kernel-checked `L = 3`: the rotated distance-`10` patch encodes one
qubit with distance `≥ 10`. -/
example : EncodesOneIn (W 10) (H 10) (data4 10) 10 :=
  (encodesOne_stages_allL (by norm_num)).2.2.2.2.2.2.2.2

end Stages

end RegionCode

end PatchRotation
