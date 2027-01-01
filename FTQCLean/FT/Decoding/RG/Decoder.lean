/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.FT.Decoding.RG.ClusterInequality
import FTQCLean.FT.Decoding.RG.HierarchicalSets

/-!
# The renormalization group decoder of Bravyi and Haah corrects `Ω(L_tqo ^ log_6 3)` errors

The decoder of S. Bravyi and J. Haah, *Analytic and numerical demonstration of quantum
self-correction in the 3D cubic code*, arXiv:1112.3252, for every stabilizer code with topological
order at scale `Lt`. In step `p = 0, 1, …` the defects are divided into connected components at the
distance `2 ^ p`, and every neutral component is annihilated by an operator near its enclosing box.

* `RGCode`: a stabilizer code with topological order at scale `Lt` (Definition 1 of the source), in
  terms of an abstract distance between the checks and an abstract enclosing box.
* `RGCode.Steps`: the decoder. The operator that annihilates a neutral cluster is arbitrary.
* `RGCode.exists_hier_of_fail`: if the decoder fails on the error `e`, the sites of `e` contain a
  hierarchically linked set `T` with `Lt < 6 |T| ^ β + 2`, where `β = log_3 6`.
* `RGCode.rpow_lt_card_of_fail`: so every error on at most `((Lt - 2) / 6) ^ log_6 3` sites is
  corrected.

## The argument

The residual error is followed as a list of *groups* (`Group`), sets of errors with the operators
that have been applied near them. A group has a size `u` with the diameter `2 u ^ β` of its main
part, and sizes `r` of small parts hanging on the main part, whose diameters `2 r ^ β` are at most
the present scale; all sizes add up to the number of errors. Two groups at the present distance `ρ`
are united. If both have a diameter more than `ρ`, the union is one new main part, by the inequality
`rgExp_sum_le`. Otherwise the smaller one becomes a small part of the other. A group alone at the
scale `ρ` with diameter at most `ρ` is a neutral component, and is removed.

## Comparison with the source

The universal threshold theorem in the appendix of the source has the exponent `γ log_10 2` for
`Lt ≥ L ^ γ`; here it is `γ log_6 3`, about `0.61 γ` in place of `0.30 γ`. The probabilistic
statement is in `FTQCLean/FT/Decoding/RG/Threshold.lean`. We do not know the best exponent: for the
toric code Hutter, Loss and Wootton, arXiv:1410.4478, describe failing errors with the exponent
`2/3`.
-/

open Finset

namespace RGDecoder

/-- **A stabilizer code with topological order at scale `Lt`** (Bravyi–Haah, arXiv:1112.3252,
Definition 1). The binary vectors on `ι` are the Pauli operators, `H` gives the syndrome, `S` are
the stabilizers. The qubits have a site in `X`; the checks `κ` have a distance. `nbr x` contains the
checks that act on the site `x`, and `hull M` are the sites in the `1`-neighborhood of the smallest
box that encloses `M`. -/
structure RGCode (ι κ X : Type*) [Fintype ι] [Fintype κ] [DecidableEq ι] where
  /-- The syndrome map. -/
  H : (ι → F2) →ₗ[F2] (κ → F2)
  /-- The stabilizers. -/
  S : Submodule F2 (ι → F2)
  /-- The site of a qubit. -/
  loc : ι → X
  /-- The distance of two checks. -/
  dist : κ → κ → ℕ
  /-- The checks near a site. -/
  nbr : X → Finset κ
  /-- The sites in the neighborhood of the enclosing box of a set of checks. -/
  hull : Finset κ → Set X
  /-- The scale of the topological order. -/
  Lt : ℕ
  dist_self : ∀ c, dist c c = 0
  dist_comm : ∀ c c', dist c c' = dist c' c
  dist_triangle : ∀ a b c, dist a c ≤ dist a b + dist b c
  /-- Stabilizers commute with the checks. -/
  H_eq_zero : ∀ s ∈ S, H s = 0
  /-- The checks are local. -/
  mem_nbr : ∀ i c, H (Pi.single i 1) c ≠ 0 → c ∈ nbr (loc i)
  dist_nbr : ∀ x, ∀ c ∈ nbr x, ∀ c' ∈ nbr x, dist c c' ≤ 2
  nbr_nonempty : ∀ x, (nbr x).Nonempty
  mem_hull : ∀ x, x ∈ hull (nbr x)
  /-- Enclosing boxes of sets that are small compared to the lattice are monotone. -/
  hull_mono : ∀ M M', M ⊆ M' → (∀ c ∈ M', ∀ c' ∈ M', dist c c' + 2 ≤ Lt) → hull M ⊆ hull M'
  /-- Condition (1): a local operator with trivial syndrome is a stabilizer. -/
  tqo_one : ∀ M y, M.Nonempty → (∀ c ∈ M, ∀ c' ∈ M, dist c c' + 2 ≤ Lt) →
    (∀ i, y i ≠ 0 → loc i ∈ hull M) →
    H y = 0 → y ∈ S
  /-- Condition (2): a local operator can be moved to the enclosing box of its syndrome. -/
  tqo_two : ∀ M y, M.Nonempty → (∀ c ∈ M, ∀ c' ∈ M, dist c c' + 2 ≤ Lt) →
    (∀ i, y i ≠ 0 → loc i ∈ hull M) →
    H y ≠ 0 → ∃ g ∈ S, ∀ i, (y + g) i ≠ 0 → loc i ∈ hull (univ.filter (H y · ≠ 0))

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-! ### Components of a set of defects -/

section Components

variable (dist : κ → κ → ℕ)

/-- `a` and `b` are connected by steps of length at most `ρ` to defects in `σ`. -/
def Conn (ρ : ℕ) (σ : Finset κ) : κ → κ → Prop :=
  Relation.ReflTransGen fun a b => b ∈ σ ∧ dist a b ≤ ρ

open Classical in
/-- The connected component of `a` in `σ` at the scale `ρ`. -/
noncomputable def comp (ρ : ℕ) (σ : Finset κ) (a : κ) : Finset κ :=
  σ.filter (Conn dist ρ σ a)

open Classical in
/-- The connected components of `σ` at the scale `ρ`. -/
noncomputable def comps (ρ : ℕ) (σ : Finset κ) : Finset (Finset κ) := σ.image (comp dist ρ σ)

variable {dist} {ρ : ℕ} {σ τ : Finset κ} {a b c : κ}

omit [Fintype κ] in
theorem Conn.mem (h : Conn dist ρ σ a b) (ha : a ∈ σ) : b ∈ σ := by
  induction h with
  | refl => exact ha
  | tail _ h _ => exact h.1

omit [Fintype κ] in
theorem Conn.symm (hc : ∀ a b, dist a b = dist b a) (h : Conn dist ρ σ a b) (ha : a ∈ σ) :
    Conn dist ρ σ b a := by
  induction h with
  | refl => exact .refl
  | @tail b c hab hbc ih =>
    exact Relation.ReflTransGen.head ⟨Conn.mem hab ha, by rw [hc]; exact hbc.2⟩ ih

omit [Fintype κ] in
theorem Conn.mono {ρ' : ℕ} (hσ : σ ⊆ τ) (hρ : ρ ≤ ρ') (h : Conn dist ρ σ a b) :
    Conn dist ρ' τ a b := by
  induction h with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail ⟨hσ h.1, h.2.trans hρ⟩

omit [Fintype κ] in
theorem mem_comp : b ∈ comp dist ρ σ a ↔ b ∈ σ ∧ Conn dist ρ σ a b := by
  classical exact mem_filter

omit [Fintype κ] in
theorem mem_comps {K : Finset κ} : K ∈ comps dist ρ σ ↔ ∃ a ∈ σ, comp dist ρ σ a = K := by
  classical exact mem_image

omit [Fintype κ] in
theorem self_mem_comp (ha : a ∈ σ) : a ∈ comp dist ρ σ a := mem_comp.2 ⟨ha, .refl⟩

omit [Fintype κ] in
theorem comp_eq (hc : ∀ a b, dist a b = dist b a) (ha : a ∈ σ) (h : Conn dist ρ σ a b) :
    comp dist ρ σ a = comp dist ρ σ b := by
  ext x
  rw [mem_comp, mem_comp]
  exact and_congr_right fun _ => ⟨(h.symm hc ha).trans, h.trans⟩

omit [Fintype κ] in
/-- The components of a part of `σ` that is far from the rest. -/
theorem comp_of_separated (hτ : τ ⊆ σ) (hsep : ∀ x ∈ τ, ∀ y ∈ σ, y ∉ τ → ρ < dist x y)
    (ha : a ∈ τ) : comp dist ρ σ a = comp dist ρ τ a := by
  ext x
  rw [mem_comp, mem_comp]
  constructor
  · rintro ⟨-, h⟩
    have key : x ∈ τ ∧ Conn dist ρ τ a x := by
      induction h with
      | refl => exact ⟨ha, .refl⟩
      | @tail y z _ hyz ih =>
        have hz : z ∈ τ := by
          by_contra hz
          exact absurd hyz.2 (not_le.2 (hsep y ih.1 z hyz.1 hz))
        exact ⟨hz, ih.2.tail ⟨hz, hyz.2⟩⟩
    exact key
  · exact fun ⟨h1, h2⟩ => ⟨hτ h1, h2.mono hτ le_rfl⟩

end Components

/-! ### The decoder -/

namespace RGCode

variable (C : RGCode ι κ X)

/-- The defects of an operator. -/
def synd (y : ι → F2) : Finset κ := univ.filter (C.H y · ≠ 0)

/-- `z` annihilates the cluster `K` near its enclosing box. -/
def Annihilates (z : ι → F2) (K : Finset κ) : Prop :=
  C.synd z = K ∧ ∀ i, z i ≠ 0 → C.loc i ∈ C.hull K

/-- The test of the decoder for a **neutral** cluster (`TestNeutral` in the source): the cluster has
diameter at most `Lt`, and is annihilated by an operator near its enclosing box. -/
def Neutral (K : Finset κ) : Prop :=
  (∀ c ∈ K, ∀ c' ∈ K, C.dist c c' ≤ C.Lt) ∧ ∃ z, C.Annihilates z K

/-- The **level `p` error correction** at the distance `ρ = 2 ^ p`: the correction `c` is the sum
over all components of an operator that annihilates it, if it is neutral. -/
def IsEC (ρ : ℕ) (σ : Finset κ) (c : ι → F2) : Prop :=
  ∃ z : Finset κ → ι → F2, (∀ K ∈ comps C.dist ρ σ, C.Neutral K → C.Annihilates (z K) K) ∧
    (∀ K ∈ comps C.dist ρ σ, ¬ C.Neutral K → z K = 0) ∧ c = ∑ K ∈ comps C.dist ρ σ, z K

/-- The first `p` steps of the decoder, from the residual error `e` to the residual error `y`. A
step depends only on the present defects. -/
inductive Steps (e : ι → F2) : ℕ → (ι → F2) → Prop
  | zero : Steps e 0 e
  | succ {p : ℕ} {y c : ι → F2} : Steps e p y → C.IsEC (2 ^ p) (C.synd y) c →
      Steps e (p + 1) (y + c)

/-- **The renormalization group decoder** leaves the residual error `y` on the error `e`: it runs
through all levels `p` with `2 ^ p < Lt`. -/
def Decodes (e y : ι → F2) : Prop := C.Steps e (Nat.clog 2 C.Lt) y

variable {C}

theorem mem_synd {y : ι → F2} {c : κ} : c ∈ C.synd y ↔ C.H y c ≠ 0 := by simp [synd]

theorem exists_isEC (ρ : ℕ) (σ : Finset κ) : ∃ c, C.IsEC ρ σ c := by
  classical
  refine ⟨_, fun K => if h : C.Neutral K then h.2.choose else 0, fun K _ h => ?_, fun K _ h => ?_,
    rfl⟩
  · simp only [h, dite_true]
    exact h.2.choose_spec
  · simp only [h, dite_false]

/-- The decoder always has a result. -/
theorem exists_decodes (e : ι → F2) : ∃ y, C.Decodes e y := by
  have key : ∀ p, ∃ y, C.Steps e p y := by
    intro p
    induction p with
    | zero => exact ⟨e, .zero⟩
    | succ p ih =>
      obtain ⟨y, hy⟩ := ih
      obtain ⟨c, hc⟩ := C.exists_isEC (2 ^ p) (C.synd y)
      exact ⟨_, .succ hy hc⟩
  exact key _

/-! ### Groups of errors -/

section Groups

variable [DecidableEq κ] [DecidableEq X] (C)

/-- A **group** of errors: the sites `E`, the residual operator `y` near them, the size `u` of the
main part and the sizes `R` of the small parts. -/
structure Group (ι X : Type*) where
  /-- The sites of the errors. -/
  E : Finset X
  /-- The residual operator. -/
  y : ι → F2
  /-- The size of the main part. -/
  u : ℝ
  /-- The sizes of the small parts. -/
  R : Multiset ℝ

/-- The checks near a set of sites. -/
def area (E : Finset X) : Finset κ := E.biUnion C.nbr

/-- Two sites have checks nearby at distance at most `r`. -/
def near (r : ℕ) (x x' : X) : Prop := ∃ c ∈ C.nbr x, ∃ c' ∈ C.nbr x', C.dist c c' ≤ r

/-- The bound for the diameter of a group at the scale `ρ`. -/
noncomputable def span (ρ : ℕ) (u : ℝ) (R : Multiset ℝ) : ℝ :=
  2 * u ^ rgExp + (R.map fun r : ℝ => 2 * r ^ rgExp + min (4 * r ^ rgExp) (ρ : ℝ)).sum

/-- The invariants of a group before the error correction at the scale `ρ`. -/
structure Valid (E₀ : Finset X) (ρ : ℕ) (g : Group ι X) : Prop where
  subset : g.E ⊆ E₀
  hier : Hier C.near g.E
  size : g.u + g.R.sum = #g.E
  supp : ∀ i, g.y i ≠ 0 → C.loc i ∈ C.hull (C.area g.E)
  synd_subset : C.synd g.y ⊆ C.area g.E
  u_nonneg : 0 ≤ g.u
  lt : (ρ : ℝ) / 2 < 2 * g.u ^ rgExp
  small : ∀ r ∈ g.R, 0 ≤ r ∧ 2 * r ^ rgExp ≤ ρ
  diam : ∀ c ∈ C.area g.E, ∀ c' ∈ C.area g.E, (C.dist c c' : ℝ) ≤ span ρ g.u g.R
  main : ∃ P : Finset κ, (∀ c ∈ P, ∀ c' ∈ P, (C.dist c c' : ℝ) ≤ 2 * g.u ^ rgExp) ∧
    ∀ s ∈ C.synd g.y, ∃ s' ∈ C.synd g.y ∩ P, Conn C.dist ρ (C.synd g.y) s s'

variable {C} {E₀ : Finset X} {ρ : ℕ} {g h : Group ι X}

omit [DecidableEq X] in
theorem synd_add_subset (y z : ι → F2) : C.synd (y + z) ⊆ C.synd y ∪ C.synd z := by
  intro c hc
  rw [mem_synd, map_add, Pi.add_apply] at hc
  rw [mem_union, mem_synd, mem_synd]
  by_contra hno
  push Not at hno
  exact hc (by rw [hno.1, hno.2, add_zero])

omit [DecidableEq X] in
theorem synd_add_of_disjoint {y z : ι → F2} (hd : Disjoint (C.synd y) (C.synd z)) :
    C.synd (y + z) = C.synd y ∪ C.synd z := by
  refine Subset.antisymm (synd_add_subset y z) fun c hc => ?_
  rw [mem_synd, map_add, Pi.add_apply]
  rcases mem_union.1 hc with hc | hc
  · have h2 : C.H z c = 0 := by
      by_contra h2
      exact disjoint_left.1 hd hc (mem_synd.2 h2)
    rw [h2, add_zero]
    exact mem_synd.1 hc
  · have h2 : C.H y c = 0 := by
      by_contra h2
      exact disjoint_left.1 hd (mem_synd.2 h2) hc
    rw [h2, zero_add]
    exact mem_synd.1 hc

theorem term_nonneg (ρ : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    0 ≤ 2 * r ^ rgExp + min (4 * r ^ rgExp) (ρ : ℝ) := by
  have := Real.rpow_nonneg hr rgExp
  exact add_nonneg (by linarith) (le_min (by linarith) (Nat.cast_nonneg _))

theorem span_nonneg {u : ℝ} {R : Multiset ℝ} (hu : 0 ≤ u) (hR : ∀ r ∈ R, 0 ≤ r) :
    0 ≤ span ρ u R := by
  refine add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hu _)) (Multiset.sum_nonneg ?_)
  intro x hx
  obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
  exact term_nonneg ρ (hR r hr)

theorem span_mono {ρ' : ℕ} (hρ : ρ ≤ ρ') (u : ℝ) (R : Multiset ℝ) : span ρ u R ≤ span ρ' u R := by
  refine add_le_add_right (Multiset.sum_map_le_sum_map _ _ fun r _ => ?_) _
  exact add_le_add_right (min_le_min_left _ (Nat.cast_le.2 hρ)) _

theorem sum_small_le (ρ : ℕ) (R : Multiset ℝ) :
    (R.map fun r : ℝ => 2 * r ^ rgExp + min (4 * r ^ rgExp) (ρ : ℝ)).sum ≤
      6 * (R.map (· ^ rgExp)).sum := by
  rw [← Multiset.sum_map_mul_left]
  refine Multiset.sum_map_le_sum_map _ _ fun r _ => ?_
  linarith [min_le_left (4 * r ^ rgExp) (ρ : ℝ)]

/-- The diameter of a group in terms of its number of errors. -/
theorem Valid.span_le (hg : C.Valid E₀ ρ g) : span ρ g.u g.R ≤ 6 * (#g.E : ℝ) ^ rgExp := by
  have h1 := sum_small_le ρ g.R
  have h2 := rgExp_three_sum_le hg.u_nonneg fun r hr => (hg.small r hr).1
  rw [hg.size] at h2
  unfold span
  linarith

theorem Valid.u_le (hg : C.Valid E₀ ρ g) : g.u ≤ #g.E := by
  rw [← hg.size]
  exact le_add_of_nonneg_right (Multiset.sum_nonneg fun r hr => (hg.small r hr).1)

theorem Valid.mono {ρ' : ℕ} (hg : C.Valid E₀ ρ g) (hρ : ρ ≤ ρ')
    (hlt : (ρ' : ℝ) / 2 < 2 * g.u ^ rgExp) : C.Valid E₀ ρ' g where
  subset := hg.subset
  hier := hg.hier
  size := hg.size
  supp := hg.supp
  synd_subset := hg.synd_subset
  u_nonneg := hg.u_nonneg
  lt := hlt
  small r hr := ⟨(hg.small r hr).1, (hg.small r hr).2.trans (Nat.cast_le.2 hρ)⟩
  diam c hc c' hc' := (hg.diam c hc c' hc').trans (span_mono hρ _ _)
  main := by
    obtain ⟨P, h1, h2⟩ := hg.main
    refine ⟨P, h1, fun s hs => ?_⟩
    obtain ⟨s', hs', h⟩ := h2 s hs
    exact ⟨s', hs', h.mono Subset.rfl hρ⟩

/-- No hierarchically linked set of errors is as large as the topological order allows. -/
def Sparse (C : RGCode ι κ X) (E₀ : Finset X) : Prop :=
  ∀ T ⊆ E₀, Hier C.near T → 6 * (#T : ℝ) ^ rgExp + 2 ≤ C.Lt

theorem Valid.dist_add_le (hs : C.Sparse E₀) (hg : C.Valid E₀ ρ g) :
    ∀ c ∈ C.area g.E, ∀ c' ∈ C.area g.E, C.dist c c' + 2 ≤ C.Lt := by
  intro c hc c' hc'
  have h1 := hg.diam c hc c' hc'
  have h2 := hg.span_le
  have h3 := hs g.E hg.subset hg.hier
  have : ((C.dist c c' + 2 : ℕ) : ℝ) ≤ C.Lt := by push_cast; linarith
  exact_mod_cast this

theorem Valid.area_nonempty (hg : C.Valid E₀ ρ g) : (C.area g.E).Nonempty := by
  obtain ⟨x, hx⟩ := hg.hier.nonempty
  obtain ⟨c, hc⟩ := C.nbr_nonempty x
  exact ⟨c, mem_biUnion.2 ⟨x, hx, hc⟩⟩

/-- **Two groups at distance at most `ρ` are united.** If the diameter of a main part is at most
`ρ`, the defects of the groups are assumed to be disjoint. -/
theorem Valid.union (hs : C.Sparse E₀) (hg : C.Valid E₀ ρ g) (hh : C.Valid E₀ ρ h)
    (hE : Disjoint g.E h.E) {c c' : κ} (hc : c ∈ C.synd g.y) (hc' : c' ∈ C.synd h.y)
    (hcc : C.dist c c' ≤ ρ)
    (hd : ((ρ : ℝ) < 2 * g.u ^ rgExp ∧ (ρ : ℝ) < 2 * h.u ^ rgExp) ∨
      Disjoint (C.synd g.y) (C.synd h.y)) :
    ∃ k, C.Valid E₀ ρ k ∧ k.E = g.E ∪ h.E ∧ k.y = g.y + h.y ∧
      (((ρ : ℝ) < 2 * g.u ^ rgExp ∧ (ρ : ℝ) < 2 * h.u ^ rgExp) → (ρ : ℝ) < 2 * k.u ^ rgExp) := by
  -- the smaller one is the second
  wlog hle : h.u ^ rgExp ≤ g.u ^ rgExp generalizing g h c c'
  · obtain ⟨k, h1, h2, h3, h4⟩ := this hh hg hE.symm hc' hc (by rwa [C.dist_comm])
      (hd.imp And.symm fun h => h.symm) (not_le.1 hle).le
    exact ⟨k, h1, by rw [h2, union_comm], by rw [h3, add_comm], fun h => h4 h.symm⟩
  have hsub : g.E ∪ h.E ⊆ E₀ := union_subset hg.subset hh.subset
  have harea : C.area (g.E ∪ h.E) = C.area g.E ∪ C.area h.E := by
    ext c; simp only [area, mem_biUnion, mem_union, or_and_right, exists_or]
  have hρ0 : (0 : ℝ) ≤ ρ := Nat.cast_nonneg ρ
  have hcard : (#(g.E ∪ h.E) : ℝ) = #g.E + #h.E := by
    rw [card_union_of_disjoint hE, Nat.cast_add]
  have hier : Hier C.near (g.E ∪ h.E) := by
    obtain ⟨x, hx, hcx⟩ := mem_biUnion.1 (hg.synd_subset hc)
    obtain ⟨x', hx', hcx'⟩ := mem_biUnion.1 (hh.synd_subset hc')
    refine .join hg.hier hh.hier hE hx hx' ⟨c, hcx, c', hcx', hcc⟩ ?_
    have key : ∀ k : Group ι X, C.Valid E₀ ρ k → ρ ≤ 4 * #k.E ^ 2 := by
      intro k hk
      have h1 := hk.lt
      have h2 : k.u ^ rgExp ≤ (#k.E : ℝ) ^ (2 : ℕ) := by
        have h3 : (1 : ℝ) ≤ #k.E := by exact_mod_cast hk.hier.nonempty.card_pos
        rw [← Real.rpow_natCast]
        refine (Real.rpow_le_rpow hk.u_nonneg hk.u_le rgExp_pos.le).trans
          (Real.rpow_le_rpow_of_exponent_le h3 ?_)
        have := rgExp_le
        push_cast
        linarith
      have : (ρ : ℝ) ≤ ((4 * #k.E ^ 2 : ℕ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    rcases le_total #g.E #h.E with h' | h'
    · rw [min_eq_left h']; exact key g hg
    · rw [min_eq_right h']; exact key h hh
  -- the diameter of the union
  have hdiam : ∀ a ∈ C.area (g.E ∪ h.E), ∀ a' ∈ C.area (g.E ∪ h.E),
      (C.dist a a' : ℝ) ≤ span ρ g.u g.R + span ρ h.u h.R + ρ := by
    have h0g := span_nonneg (ρ := ρ) hg.u_nonneg fun r hr => (hg.small r hr).1
    have h0h := span_nonneg (ρ := ρ) hh.u_nonneg fun r hr => (hh.small r hr).1
    have cross : ∀ a ∈ C.area g.E, ∀ a' ∈ C.area h.E,
        (C.dist a a' : ℝ) ≤ span ρ g.u g.R + span ρ h.u h.R + ρ := by
      intro a ha a' ha'
      have h1 := hg.diam a ha c (hg.synd_subset hc)
      have h2 := hh.diam c' (hh.synd_subset hc') a' ha'
      have h3 : C.dist a a' ≤ C.dist a c + (C.dist c c' + C.dist c' a') :=
        (C.dist_triangle a c a').trans (Nat.add_le_add_left (C.dist_triangle c c' a') _)
      have h4 : (C.dist a a' : ℝ) ≤ C.dist a c + (C.dist c c' + C.dist c' a') := by
        exact_mod_cast h3
      have h5 : (C.dist c c' : ℝ) ≤ ρ := Nat.cast_le.2 hcc
      linarith
    intro a ha a' ha'
    rw [harea] at ha ha'
    rcases mem_union.1 ha with ha | ha <;> rcases mem_union.1 ha' with ha' | ha'
    · linarith [hg.diam a ha a' ha']
    · exact cross a ha a' ha'
    · rw [C.dist_comm]
      exact cross a' ha' a ha
    · linarith [hh.diam a ha a' ha']
  have hsynd : C.synd (g.y + h.y) ⊆ C.area (g.E ∪ h.E) := by
    rw [harea]
    exact (synd_add_subset _ _).trans (union_subset_union hg.synd_subset hh.synd_subset)
  have hlt2 : ∀ a ∈ C.area (g.E ∪ h.E), ∀ a' ∈ C.area (g.E ∪ h.E),
      (C.dist a a' : ℝ) ≤ 6 * (#(g.E ∪ h.E) : ℝ) ^ rgExp → C.dist a a' + 2 ≤ C.Lt := by
    intro a _ a' _ h1
    have h3 := hs _ hsub hier
    have : ((C.dist a a' + 2 : ℕ) : ℝ) ≤ C.Lt := by push_cast; linarith
    exact_mod_cast this
  have hsupp : (∀ a ∈ C.area (g.E ∪ h.E), ∀ a' ∈ C.area (g.E ∪ h.E),
      (C.dist a a' : ℝ) ≤ 6 * (#(g.E ∪ h.E) : ℝ) ^ rgExp) →
      ∀ i, (g.y + h.y) i ≠ 0 → C.loc i ∈ C.hull (C.area (g.E ∪ h.E)) := by
    intro hall i hi
    have hm : ∀ a ∈ C.area (g.E ∪ h.E), ∀ a' ∈ C.area (g.E ∪ h.E), C.dist a a' + 2 ≤ C.Lt :=
      fun a ha a' ha' => hlt2 a ha a' ha' (hall a ha a' ha')
    by_cases h1 : g.y i = 0
    · have h2 : h.y i ≠ 0 := fun h2 => hi (by simp [h1, h2])
      exact C.hull_mono _ _ (harea ▸ subset_union_right) hm (hh.supp i h2)
    · exact C.hull_mono _ _ (harea ▸ subset_union_left) hm (hg.supp i h1)
  have hRg : ∀ r ∈ g.R + h.R, 0 ≤ r ∧ 2 * r ^ rgExp ≤ ρ := fun r hr =>
    (Multiset.mem_add.1 hr).elim (hg.small r) (hh.small r)
  have hsize : g.u + (h.u ::ₘ (g.R + h.R)).sum = #(g.E ∪ h.E) := by
    rw [hcard, ← hg.size, ← hh.size, Multiset.sum_cons, Multiset.sum_add]
    ring
  by_cases hbig : (ρ : ℝ) < 2 * h.u ^ rgExp
  · -- both main parts are large
    have hule : h.u ≤ g.u := (Real.rpow_le_rpow_iff hh.u_nonneg hg.u_nonneg rgExp_pos).1 hle
    have hRh : ∀ r ∈ g.R + h.R, 0 ≤ r ∧ r ≤ h.u := fun r hr =>
      ⟨(hRg r hr).1, (Real.rpow_le_rpow_iff (hRg r hr).1 hh.u_nonneg rgExp_pos).1
        (by linarith [(hRg r hr).2])⟩
    have h1 := rgExp_sum_le hh.u_nonneg hule hRh
    have h2 : g.u + h.u + (g.R + h.R).sum = #(g.E ∪ h.E) := by
      rw [← hsize, Multiset.sum_cons, add_assoc]
    rw [h2] at h1
    have h3 := sum_small_le ρ (g.R + h.R)
    have hbound : span ρ g.u g.R + span ρ h.u h.R + ρ ≤ 2 * (#(g.E ∪ h.E) : ℝ) ^ rgExp := by
      unfold span
      rw [Multiset.map_add, Multiset.sum_add] at h3
      linarith
    have hall := fun a ha a' ha' => (hdiam a ha a' ha').trans hbound
    have hn0 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) #(g.E ∪ h.E)) rgExp
    have hlt' : (ρ : ℝ) < 2 * (#(g.E ∪ h.E) : ℝ) ^ rgExp := by
      have := span_nonneg (ρ := ρ) hg.u_nonneg fun r hr => (hg.small r hr).1
      have h5 : 2 * h.u ^ rgExp ≤ span ρ h.u h.R := by
        refine le_add_of_nonneg_right (Multiset.sum_nonneg fun x hx => ?_)
        obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
        exact term_nonneg ρ (hh.small r hr).1
      linarith
    refine ⟨⟨g.E ∪ h.E, g.y + h.y, #(g.E ∪ h.E), 0⟩, ⟨hsub, hier, by simp, ?_, hsynd,
      Nat.cast_nonneg _, by dsimp only; linarith, by simp, fun a ha a' ha' => ?_, ?_⟩, rfl, rfl,
      fun _ => hlt'⟩
    · exact hsupp fun a ha a' ha' => (hall a ha a' ha').trans (by linarith)
    · simpa [span] using hall a ha a' ha'
    · exact ⟨C.area (g.E ∪ h.E), hall, fun s hs => ⟨s, mem_inter.2 ⟨hs, hsynd hs⟩, .refl⟩⟩
  · -- the second main part becomes a small part of the first
    rw [not_lt] at hbig
    have hdis : Disjoint (C.synd g.y) (C.synd h.y) :=
      hd.resolve_left fun h => absurd h.2 (not_lt.2 hbig)
    have hsyndE := synd_add_of_disjoint hdis
    have hspan : span ρ g.u (h.u ::ₘ (g.R + h.R)) = span ρ g.u g.R + span ρ h.u h.R + ρ := by
      have : min (4 * h.u ^ rgExp) (ρ : ℝ) = ρ := min_eq_right (by linarith [hh.lt])
      unfold span
      rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_add, Multiset.sum_add, this]
      ring
    have hsm : ∀ r ∈ h.u ::ₘ (g.R + h.R), 0 ≤ r ∧ 2 * r ^ rgExp ≤ ρ := by
      intro r hr
      rcases Multiset.mem_cons.1 hr with rfl | hr
      · exact ⟨hh.u_nonneg, hbig⟩
      · exact hRg r hr
    have hall : ∀ a ∈ C.area (g.E ∪ h.E), ∀ a' ∈ C.area (g.E ∪ h.E),
        (C.dist a a' : ℝ) ≤ span ρ g.u (h.u ::ₘ (g.R + h.R)) := fun a ha a' ha' =>
      hspan ▸ hdiam a ha a' ha'
    have hspan6 : span ρ g.u (h.u ::ₘ (g.R + h.R)) ≤ 6 * (#(g.E ∪ h.E) : ℝ) ^ rgExp := by
      have h1 := sum_small_le ρ (h.u ::ₘ (g.R + h.R))
      have h2 := rgExp_three_sum_le hg.u_nonneg fun r hr => (hsm r hr).1
      rw [hsize] at h2
      unfold span
      linarith
    refine ⟨⟨g.E ∪ h.E, g.y + h.y, g.u, h.u ::ₘ (g.R + h.R)⟩, ⟨hsub, hier, hsize, ?_, hsynd,
      hg.u_nonneg, hg.lt, hsm, hall, ?_⟩, rfl, rfl, fun h => h.1⟩
    · exact hsupp fun a ha a' ha' => (hall a ha a' ha').trans hspan6
    · obtain ⟨P, hP, hgP⟩ := hg.main
      obtain ⟨Q, hQ, hhQ⟩ := hh.main
      have hgsub : C.synd g.y ⊆ C.synd (g.y + h.y) := hsyndE ▸ subset_union_left
      have hhsub : C.synd h.y ⊆ C.synd (g.y + h.y) := hsyndE ▸ subset_union_right
      have hgc : ∀ s ∈ C.synd g.y, ∃ s' ∈ C.synd (g.y + h.y) ∩ P,
          Conn C.dist ρ (C.synd (g.y + h.y)) s s' := by
        intro s hs
        obtain ⟨s', hs', hcon⟩ := hgP s hs
        exact ⟨s', mem_inter.2 ⟨hgsub (mem_inter.1 hs').1, (mem_inter.1 hs').2⟩,
          hcon.mono hgsub le_rfl⟩
      refine ⟨P, hP, fun s hs => ?_⟩
      dsimp only at hs ⊢
      rw [hsyndE] at hs
      rcases mem_union.1 hs with hs | hs
      · exact hgc s hs
      · -- from `s` to the main part of `h`, to `c'`, to `c`, and to the main part of `g`
        obtain ⟨q, hq, hsq⟩ := hhQ s hs
        obtain ⟨q', hq', hcq'⟩ := hhQ c' hc'
        obtain ⟨s', hs', hcs'⟩ := hgc c hc
        have hqq : C.dist q q' ≤ ρ := by
          have := (hQ q (mem_inter.1 hq).2 q' (mem_inter.1 hq').2).trans hbig
          exact_mod_cast this
        have h1 : Conn C.dist ρ (C.synd h.y) s c' :=
          (hsq.tail ⟨(mem_inter.1 hq').1, hqq⟩).trans (hcq'.symm C.dist_comm hc')
        refine ⟨s', hs', ((h1.mono hhsub le_rfl).tail ⟨hgsub hc, ?_⟩).trans hcs'⟩
        rwa [C.dist_comm]

end Groups

/-! ### Lists of groups -/

section Lists

variable [DecidableEq κ] [DecidableEq X] {E₀ : Finset X} {ρ : ℕ}

theorem exists_perm_of_not_pairwise {α : Type*} {r : α → α → Prop} {l : List α}
    (h : ¬ l.Pairwise r) : ∃ a b l', l.Perm (a :: b :: l') ∧ ¬ r a b := by
  induction l with
  | nil => exact absurd .nil h
  | cons x l ih =>
    by_cases hl : l.Pairwise r
    · have : ¬ ∀ b ∈ l, r x b := fun h' => h (List.pairwise_cons.2 ⟨h', hl⟩)
      push Not at this
      obtain ⟨b, hb, hxb⟩ := this
      obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hb
      exact ⟨x, b, l₁ ++ l₂, List.perm_middle.cons x, hxb⟩
    · obtain ⟨a, b, l', hp, hab⟩ := ih hl
      exact ⟨a, b, x :: l', (hp.cons x).trans
        ((List.Perm.swap a x (b :: l')).trans ((List.Perm.swap b x l').cons a)), hab⟩

/-- The defects of two groups are at distance more than `ρ`. -/
def Separated (C : RGCode ι κ X) (ρ : ℕ) (g h : Group ι X) : Prop :=
  ∀ c ∈ C.synd g.y, ∀ c' ∈ C.synd h.y, ρ < C.dist c c'

/-- **The invariant of the decoder** before the step at the scale `ρ`: up to a stabilizer the
residual error `y` is the sum of the groups `L`. -/
structure Inv (C : RGCode ι κ X) (E₀ : Finset X) (ρ : ℕ) (y : ι → F2) (L : List (Group ι X)) :
    Prop where
  sum_mem : y + (L.map Group.y).sum ∈ C.S
  valid : ∀ g ∈ L, C.Valid E₀ ρ g
  disjoint : L.Pairwise fun g h => Disjoint g.E h.E
  synd_disjoint : (∀ g ∈ L, (ρ : ℝ) < 2 * g.u ^ rgExp) ∨
    L.Pairwise fun g h => Disjoint (C.synd g.y) (C.synd h.y)

/-- Uniting groups until all of them are separated. -/
theorem Inv.exists_separated (hs : C.Sparse E₀) {y : ι → F2} {L : List (Group ι X)}
    (h : C.Inv E₀ ρ y L) : ∃ L', C.Inv E₀ ρ y L' ∧ L'.Pairwise (C.Separated ρ) := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    by_cases hsep : L.Pairwise (C.Separated ρ)
    · exact ⟨L, h, hsep⟩
    obtain ⟨a, b, l, hp, hab⟩ := exists_perm_of_not_pairwise hsep
    simp only [Separated, not_forall, not_lt] at hab
    obtain ⟨c, hc, c', hc', hcc⟩ := hab
    have hE := (hp.pairwise_iff (fun h => Disjoint.symm h)).1 h.disjoint
    have hS : (∀ g ∈ a :: b :: l, (ρ : ℝ) < 2 * g.u ^ rgExp) ∨
        (a :: b :: l).Pairwise fun g h => Disjoint (C.synd g.y) (C.synd h.y) :=
      h.synd_disjoint.imp (fun h g hg => h g (hp.mem_iff.2 hg))
        (hp.pairwise_iff (fun h => Disjoint.symm h)).1
    have hv : ∀ g ∈ a :: b :: l, C.Valid E₀ ρ g := fun g hg => h.valid g (hp.mem_iff.2 hg)
    rw [List.pairwise_cons, List.pairwise_cons] at hE
    obtain ⟨hEa, hEb, hEl⟩ := hE
    have hd : ((ρ : ℝ) < 2 * a.u ^ rgExp ∧ (ρ : ℝ) < 2 * b.u ^ rgExp) ∨
        Disjoint (C.synd a.y) (C.synd b.y) :=
      hS.imp (fun h => ⟨h a (by simp), h b (by simp)⟩)
        fun h => (List.pairwise_cons.1 h).1 b (by simp)
    obtain ⟨k, hk, hkE, hky, hku⟩ := (hv a (by simp)).union hs (hv b (by simp)) (hEa b (by simp))
      hc hc' hcc hd
    refine ih (k :: l).length ?_ (L := k :: l) ⟨?_, ?_, ?_, ?_⟩ rfl
    · rw [← hn, hp.length_eq]
      simp
    · have := h.sum_mem
      rw [(hp.map _).sum_eq] at this
      simpa [hky, add_assoc] using this
    · intro g hg
      rcases List.mem_cons.1 hg with rfl | hg
      · exact hk
      · exact hv g (by simp [hg])
    · refine List.pairwise_cons.2 ⟨fun g hg => ?_, hEl⟩
      rw [hkE]
      exact disjoint_union_left.2 ⟨hEa g (by simp [hg]), hEb g hg⟩
    · refine hS.imp (fun h g hg => ?_) fun h => ?_
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact hku ⟨h a (by simp), h b (by simp)⟩
        · exact h g (by simp [hg])
      · rw [List.pairwise_cons, List.pairwise_cons] at h
        refine List.pairwise_cons.2 ⟨fun g hg => ?_, h.2.2⟩
        rw [hky]
        exact (disjoint_union_left.2 ⟨h.1 g (by simp [hg]), h.2.1 g hg⟩).mono_left
          (synd_add_subset _ _)

end Lists

/-! ### One step of the decoder -/

section Step

variable [DecidableEq κ] [DecidableEq X] {E₀ : Finset X} {ρ : ℕ}

omit [DecidableEq X] in
theorem H_eq_of_annihilates {z : ι → F2} {K : Finset κ} (h : C.Annihilates z K) (c : κ) :
    C.H z c = if c ∈ K then 1 else 0 := by
  rw [← h.1]
  split_ifs with hc
  · exact F2.eq_one_of_ne_zero (mem_synd.1 hc)
  · by_contra h0
    exact hc (mem_synd.2 h0)

open Classical in
/-- A group after the error correction `z`. -/
noncomputable def correct (C : RGCode ι κ X) (ρ : ℕ) (z : Finset κ → ι → F2) (g : Group ι X) :
    Group ι X :=
  { g with y := g.y + ∑ K ∈ comps C.dist ρ (C.synd g.y), z K }

omit [DecidableEq κ] [DecidableEq X] in
/-- The defects after the error correction: the charged components remain. -/
theorem mem_synd_correct {z : Finset κ → ι → F2} {g : Group ι X}
    (h1 : ∀ K ∈ comps C.dist ρ (C.synd g.y), C.Neutral K → C.Annihilates (z K) K)
    (h2 : ∀ K ∈ comps C.dist ρ (C.synd g.y), ¬ C.Neutral K → z K = 0) {c : κ} :
    c ∈ C.synd (C.correct ρ z g).y ↔
      c ∈ C.synd g.y ∧ ¬ C.Neutral (comp C.dist ρ (C.synd g.y) c) := by
  classical
  set σ := C.synd g.y with hσ
  have hH : C.H (C.correct ρ z g).y c =
      C.H g.y c + ∑ K ∈ comps C.dist ρ σ, C.H (z K) c := by
    simp only [correct, map_add, map_sum, Pi.add_apply, Finset.sum_apply]
    rfl
  have hterm : ∀ K ∈ comps C.dist ρ σ, C.H (z K) c =
      if c ∈ K ∧ C.Neutral K then 1 else 0 := by
    intro K hK
    by_cases hN : C.Neutral K
    · rw [H_eq_of_annihilates (h1 K hK hN)]
      simp [hN]
    · rw [h2 K hK hN]
      simp [hN]
  rw [mem_synd, hH, sum_congr rfl hterm]
  by_cases hc : c ∈ σ
  · have hKc : comp C.dist ρ σ c ∈ comps C.dist ρ σ :=
      mem_comps.2 ⟨c, hc, rfl⟩
    rw [sum_eq_single_of_mem _ hKc]
    · have hc1 : C.H g.y c = 1 := F2.eq_one_of_ne_zero (mem_synd.1 hc)
      by_cases hN : C.Neutral (comp C.dist ρ σ c)
      · simp [hc1, hN, self_mem_comp hc, F2.add_self]
      · simp [hc1, hN, hc]
    · intro K hK hne
      refine ite_eq_right fun h => hne ?_
      obtain ⟨a, ha, rfl⟩ := mem_comps.1 hK
      exact comp_eq C.dist_comm ha (mem_comp.1 h.1).2
  · have hc0 : C.H g.y c = 0 := by
      by_contra h
      exact hc (mem_synd.2 h)
    rw [hc0, sum_eq_zero]
    · simp [hc]
    · intro K hK
      refine ite_eq_right fun h => hc ?_
      obtain ⟨a, ha, rfl⟩ := mem_comps.1 hK
      exact (mem_comp.1 h.1).1

variable {z : Finset κ → ι → F2} {g : Group ι X}

theorem supp_correct (hs : C.Sparse E₀) (hg : C.Valid E₀ ρ g)
    (h1 : ∀ K ∈ comps C.dist ρ (C.synd g.y), C.Neutral K → C.Annihilates (z K) K)
    (h2 : ∀ K ∈ comps C.dist ρ (C.synd g.y), ¬ C.Neutral K → z K = 0) :
    ∀ i, (C.correct ρ z g).y i ≠ 0 → C.loc i ∈ C.hull (C.area g.E) := by
  classical
  intro i hi
  by_cases h0 : g.y i = 0
  · have h3 : ∑ K ∈ comps C.dist ρ (C.synd g.y), z K i ≠ 0 := by
      intro h
      refine hi ?_
      simp only [correct, Pi.add_apply, Finset.sum_apply, h0, zero_add]
      exact h
    obtain ⟨K, hK, hne⟩ := exists_ne_zero_of_sum_ne_zero h3
    have hN : C.Neutral K := by
      by_contra hN
      exact hne (by rw [h2 K hK hN]; rfl)
    have hKs : K ⊆ C.area g.E := by
      obtain ⟨a, ha, rfl⟩ := mem_comps.1 hK
      exact fun x hx => hg.synd_subset (mem_comp.1 hx).1
    exact C.hull_mono _ _ hKs (hg.dist_add_le hs) ((h1 K hK hN).2 i hne)
  · exact hg.supp i h0

/-- A group with a large main part remains valid at the next scale. -/
theorem Valid.correct (hs : C.Sparse E₀) (hg : C.Valid E₀ ρ g)
    (h1 : ∀ K ∈ comps C.dist ρ (C.synd g.y), C.Neutral K → C.Annihilates (z K) K)
    (h2 : ∀ K ∈ comps C.dist ρ (C.synd g.y), ¬ C.Neutral K → z K = 0)
    (hlt : (ρ : ℝ) < 2 * g.u ^ rgExp) : C.Valid E₀ (2 * ρ) (C.correct ρ z g) := by
  have hsub : C.synd (C.correct ρ z g).y ⊆ C.synd g.y := fun c hc =>
    ((mem_synd_correct h1 h2).1 hc).1
  refine Valid.mono (ρ := ρ) ⟨hg.subset, hg.hier, hg.size, supp_correct hs hg h1 h2,
    hsub.trans hg.synd_subset, hg.u_nonneg, hg.lt, hg.small, hg.diam, ?_⟩ (by omega)
    (by
      change ((2 * ρ : ℕ) : ℝ) / 2 < 2 * g.u ^ rgExp
      push_cast
      linarith)
  obtain ⟨P, hP, hgP⟩ := hg.main
  refine ⟨P, hP, fun s hsy => ?_⟩
  obtain ⟨hs1, hs2⟩ := (mem_synd_correct h1 h2).1 hsy
  obtain ⟨s', hs', hcon⟩ := hgP s hs1
  have key : ∀ t, Conn C.dist ρ (C.synd g.y) s t → t ∈ C.synd (C.correct ρ z g).y := by
    intro t ht
    refine (mem_synd_correct h1 h2).2 ⟨Conn.mem ht hs1, ?_⟩
    rwa [← comp_eq C.dist_comm hs1 ht]
  have hcon' : Conn C.dist ρ (C.synd (C.correct ρ z g).y) s s' := by
    clear hs'
    induction hcon with
    | refl => exact .refl
    | @tail t t' ht htt ih => exact ih.tail ⟨key t' (ht.tail htt), htt.2⟩
  exact ⟨s', mem_inter.2 ⟨key s' hcon, (mem_inter.1 hs').2⟩, hcon'⟩

/-- **A group with a small main part is neutral**, and is removed. -/
theorem Valid.correct_mem (hs : C.Sparse E₀) (hg : C.Valid E₀ ρ g)
    (h1 : ∀ K ∈ comps C.dist ρ (C.synd g.y), C.Neutral K → C.Annihilates (z K) K)
    (h2 : ∀ K ∈ comps C.dist ρ (C.synd g.y), ¬ C.Neutral K → z K = 0)
    (hle : 2 * g.u ^ rgExp ≤ ρ) : (C.correct ρ z g).y ∈ C.S := by
  classical
  refine C.tqo_one _ _ hg.area_nonempty (hg.dist_add_le hs) (supp_correct hs hg h1 h2) ?_
  suffices hem : ∀ c, c ∉ C.synd (C.correct ρ z g).y by
    funext c
    by_contra h
    exact hem c (mem_synd.2 h)
  intro c hc
  obtain ⟨hc1, hc2⟩ := (mem_synd_correct h1 h2).1 hc
  refine hc2 ?_
  -- the component is the whole group
  obtain ⟨P, hP, hgP⟩ := hg.main
  have hall : comp C.dist ρ (C.synd g.y) c = C.synd g.y := by
    ext t
    rw [mem_comp, and_iff_left_iff_imp]
    intro ht
    obtain ⟨p, hp, hcp⟩ := hgP c hc1
    obtain ⟨q, hq, htq⟩ := hgP t ht
    have hpq : C.dist p q ≤ ρ := by
      have := (hP p (mem_inter.1 hp).2 q (mem_inter.1 hq).2).trans hle
      exact_mod_cast this
    exact (hcp.tail ⟨(mem_inter.1 hq).1, hpq⟩).trans (htq.symm C.dist_comm ht)
  rw [hall]
  have hdist := hg.dist_add_le hs
  refine ⟨fun a ha b hb => ?_, ?_⟩
  · have := hdist a (hg.synd_subset ha) b (hg.synd_subset hb)
    omega
  · have hne : C.H g.y ≠ 0 := fun h0 => mem_synd.1 hc1 (congrFun h0 c)
    obtain ⟨s, hsS, hsupp⟩ := C.tqo_two _ _ hg.area_nonempty hdist hg.supp hne
    refine ⟨g.y + s, ?_, hsupp⟩
    ext t
    rw [mem_synd, mem_synd, map_add, C.H_eq_zero s hsS, add_zero]

omit [DecidableEq κ] [DecidableEq X] in
/-- The components of separated groups. -/
theorem comps_sum {y : ι → F2} {L : List (Group ι X)} (z : Finset κ → ι → F2)
    (hsep : L.Pairwise (C.Separated ρ)) (hy : C.synd y = C.synd (L.map Group.y).sum) :
    (∀ g ∈ L, comps C.dist ρ (C.synd g.y) ⊆ comps C.dist ρ (C.synd y)) ∧
      ∑ K ∈ comps C.dist ρ (C.synd y), z K =
        (L.map fun g => ∑ K ∈ comps C.dist ρ (C.synd g.y), z K).sum := by
  classical
  induction L generalizing y with
  | nil =>
    have h0 : C.synd y = ∅ := by
      rw [hy]
      ext c
      simp [mem_synd]
    refine ⟨by simp, ?_⟩
    rw [h0]
    simp [comps]
  | cons g L ih =>
    obtain ⟨hgL, hL⟩ := List.pairwise_cons.1 hsep
    obtain ⟨ih1, ih2⟩ := ih (y := (L.map Group.y).sum) hL rfl
    set τ := C.synd (L.map Group.y).sum with hτ
    have hmem : ∀ L : List (Group ι X), ∀ c ∈ C.synd (L.map Group.y).sum,
        ∃ h ∈ L, c ∈ C.synd h.y := by
      intro L
      induction L with
      | nil => intro c hc; simp [mem_synd] at hc
      | cons a L ih =>
        intro c hc
        rw [List.map_cons, List.sum_cons] at hc
        rcases mem_union.1 (synd_add_subset _ _ hc) with hc | hc
        · exact ⟨a, by simp, hc⟩
        · obtain ⟨h, hh, hch⟩ := ih c hc
          exact ⟨h, by simp [hh], hch⟩
    have hfar : ∀ a ∈ C.synd g.y, ∀ b ∈ τ, ρ < C.dist a b := by
      intro a ha b hb
      obtain ⟨h, hh, hbh⟩ := hmem L b hb
      exact hgL h hh a ha b hbh
    have hdis : Disjoint (C.synd g.y) τ := by
      refine disjoint_left.2 fun a ha hb => ?_
      have := hfar a ha a hb
      rw [C.dist_self] at this
      omega
    have hun : C.synd y = C.synd g.y ∪ τ := by
      rw [hy, List.map_cons, List.sum_cons]
      exact synd_add_of_disjoint hdis
    have hc1 : ∀ a ∈ C.synd g.y, comp C.dist ρ (C.synd y) a = comp C.dist ρ (C.synd g.y) a := by
      intro a ha
      refine comp_of_separated (hun ▸ subset_union_left) (fun x hx w hw hwg => ?_) ha
      rw [hun] at hw
      exact hfar x hx w ((mem_union.1 hw).resolve_left hwg)
    have hc2 : ∀ a ∈ τ, comp C.dist ρ (C.synd y) a = comp C.dist ρ τ a := by
      intro a ha
      refine comp_of_separated (hun ▸ subset_union_right) (fun x hx w hw hwg => ?_) ha
      rw [hun] at hw
      rw [C.dist_comm]
      exact hfar w ((mem_union.1 hw).resolve_right hwg) x hx
    have hcomps : comps C.dist ρ (C.synd y) =
        comps C.dist ρ (C.synd g.y) ∪ comps C.dist ρ τ := by
      ext K
      rw [mem_union, mem_comps, mem_comps, mem_comps]
      constructor
      · rintro ⟨a, ha, rfl⟩
        have ha' := ha
        rw [hun] at ha'
        exact (mem_union.1 ha').imp (fun h => ⟨a, h, (hc1 a h).symm⟩)
          fun h => ⟨a, h, (hc2 a h).symm⟩
      · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
        · exact ⟨a, hun ▸ mem_union_left _ ha, hc1 a ha⟩
        · exact ⟨a, hun ▸ mem_union_right _ ha, hc2 a ha⟩
    have hcd : Disjoint (comps C.dist ρ (C.synd g.y)) (comps C.dist ρ τ) := by
      refine disjoint_left.2 fun K hK hK' => ?_
      obtain ⟨a, ha, rfl⟩ := mem_comps.1 hK
      obtain ⟨b, hb, hab⟩ := mem_comps.1 hK'
      have : a ∈ comp C.dist ρ τ b := hab ▸ self_mem_comp ha
      exact disjoint_left.1 hdis ha (mem_comp.1 this).1
    refine ⟨fun h hh => ?_, ?_⟩
    · rw [hcomps]
      rcases List.mem_cons.1 hh with rfl | hh
      · exact subset_union_left
      · exact (ih1 h hh).trans subset_union_right
    · rw [hcomps, sum_union hcd, ih2, List.map_cons, List.sum_cons]

/-- **One step of the decoder** takes the invariant from the scale `ρ` to the scale `2 ρ`. -/
theorem Inv.step (hs : C.Sparse E₀) {y c : ι → F2} {L : List (Group ι X)} (h : C.Inv E₀ ρ y L)
    (hc : C.IsEC ρ (C.synd y) c) : ∃ L', C.Inv E₀ (2 * ρ) (y + c) L' := by
  classical
  obtain ⟨L, h, hsep⟩ := h.exists_separated hs
  obtain ⟨z, h1, h2, rfl⟩ := hc
  have hy : C.synd y = C.synd (L.map Group.y).sum := by
    have h0 := C.H_eq_zero _ h.sum_mem
    ext a
    have ha := congrFun h0 a
    rw [map_add, Pi.add_apply, Pi.zero_apply] at ha
    rw [mem_synd, mem_synd, eq_neg_of_add_eq_zero_left ha, F2.neg_eq]
  obtain ⟨hsub, hsum⟩ := comps_sum z hsep hy
  have h1' : ∀ g ∈ L, ∀ K ∈ comps C.dist ρ (C.synd g.y), C.Neutral K → C.Annihilates (z K) K :=
    fun g hg K hK => h1 K (hsub g hg hK)
  have h2' : ∀ g ∈ L, ∀ K ∈ comps C.dist ρ (C.synd g.y), ¬ C.Neutral K → z K = 0 :=
    fun g hg K hK => h2 K (hsub g hg hK)
  let big : Group ι X → Bool := fun g => decide ((ρ : ℝ) < 2 * g.u ^ rgExp)
  refine ⟨(L.filter big).map (C.correct ρ z), ?_, ?_, ?_, Or.inr ?_⟩
  · -- the small groups are stabilizers
    have key : ∀ L : List (Group ι X), (∀ g ∈ L, ¬ (ρ : ℝ) < 2 * g.u ^ rgExp →
        (C.correct ρ z g).y ∈ C.S) →
        (L.map fun g => (C.correct ρ z g).y).sum +
          (((L.filter big).map (C.correct ρ z)).map Group.y).sum ∈ C.S := by
      intro L
      induction L with
      | nil => intro _; simp
      | cons g L ih =>
        intro hL
        have ih' := ih fun g hg => hL g (by simp [hg])
        by_cases hb : (ρ : ℝ) < 2 * g.u ^ rgExp
        · have hb' : big g = true := decide_eq_true hb
          rw [List.filter_cons_of_pos hb']
          simp only [List.map_cons, List.sum_cons]
          rw [add_add_add_comm, F2.vec_add_self, zero_add]
          exact ih'
        · have hb' : ¬ big g = true := by simpa [big] using hb
          rw [List.filter_cons_of_neg hb']
          simp only [List.map_cons, List.sum_cons]
          rw [add_assoc]
          exact C.S.add_mem (hL g (by simp) hb) ih'
    have h3 := key L fun g hg hb =>
      (h.valid g hg).correct_mem hs (h1' g hg) (h2' g hg) (not_lt.1 hb)
    have h4 : (L.map fun g => (C.correct ρ z g).y).sum =
        (L.map Group.y).sum + ∑ K ∈ comps C.dist ρ (C.synd y), z K := by
      rw [hsum, ← List.sum_map_add]
      rfl
    have h5 := C.S.add_mem h.sum_mem h3
    rw [h4] at h5
    have e : ∀ a b c d : ι → F2, a + b + (b + c + d) = a + c + d := fun a b c d => by
      have := F2.vec_add_self b
      linear_combination (exp := 1) this
    rwa [e] at h5
  · intro g hg
    obtain ⟨g, hg', rfl⟩ := List.mem_map.1 hg
    obtain ⟨hgL, hb⟩ := List.mem_filter.1 hg'
    exact (h.valid g hgL).correct hs (h1' g hgL) (h2' g hgL) (of_decide_eq_true hb)
  · rw [List.pairwise_map]
    exact h.disjoint.filter _
  · rw [List.pairwise_map]
    refine ((List.Pairwise.and_mem.1 hsep).filter big).imp fun {g k} ⟨hg, hk, hgk⟩ => ?_
    refine disjoint_left.2 fun a ha hb => ?_
    have ha' := ((mem_synd_correct (h1' g hg) (h2' g hg)).1 ha).1
    have hb' := ((mem_synd_correct (h1' k hk) (h2' k hk)).1 hb).1
    have := hgk a ha' a hb'
    rw [C.dist_self] at this
    omega

end Step

/-! ### Correctness -/

section Main

variable [DecidableEq κ] [DecidableEq X]

variable (C) in
/-- The sites on which an operator acts. -/
def sites (e : ι → F2) : Finset X := (univ.filter (e · ≠ 0)).image C.loc

/-- The part of an operator on one site. -/
def atSite (C : RGCode ι κ X) (e : ι → F2) (x : X) : ι → F2 :=
  fun i => if C.loc i = x then e i else 0

omit [DecidableEq κ] in
theorem synd_atSite_subset (e : ι → F2) (x : X) : C.synd (C.atSite e x) ⊆ C.nbr x := by
  intro c hc
  have h1 : C.atSite e x = ∑ i, C.atSite e x i • Pi.single i (1 : F2) := by
    funext j
    rw [Finset.sum_apply, Fintype.sum_eq_single j fun i hi => by simp [Ne.symm hi]]
    simp
  rw [mem_synd, h1, map_sum, Finset.sum_apply] at hc
  obtain ⟨i, -, hi⟩ := exists_ne_zero_of_sum_ne_zero hc
  rw [map_smul, Pi.smul_apply, smul_eq_mul] at hi
  have h2 := C.mem_nbr i c (right_ne_zero_of_mul hi)
  have h3 : C.loc i = x := by
    by_contra h
    exact left_ne_zero_of_mul hi (by simp [atSite, h])
  rwa [h3] at h2

/-- The invariant holds before the first step, for the single errors. -/
theorem inv_init (e : ι → F2) : C.Inv (C.sites e) 1 e
    ((C.sites e).toList.map fun x => ⟨{x}, C.atSite e x, 1, 0⟩) := by
  have harea : ∀ x : X, C.area {x} = C.nbr x := fun x => by simp [area]
  refine ⟨?_, ?_, ?_, Or.inl ?_⟩
  · have h1 : (((C.sites e).toList.map fun x => (⟨{x}, C.atSite e x, 1, 0⟩ : Group ι X)).map
        Group.y).sum = e := by
      rw [List.map_map]
      change ((C.sites e).toList.map fun x => C.atSite e x).sum = e
      rw [Finset.sum_map_toList]
      funext i
      rw [Finset.sum_apply]
      simp only [atSite, sum_ite_eq]
      split_ifs with h
      · rfl
      · by_contra h0
        exact h (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, fun h' => h0 h'.symm⟩))
    rw [h1, F2.vec_add_self]
    exact C.S.zero_mem
  · intro g hg
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hg
    rw [mem_toList] at hx
    have hd : ∀ c ∈ C.area {x}, ∀ c' ∈ C.area {x}, (C.dist c c' : ℝ) ≤ 2 := by
      intro c hc c' hc'
      rw [harea] at hc hc'
      exact_mod_cast C.dist_nbr x c hc c' hc'
    refine ⟨singleton_subset_iff.2 hx, .single x, by simp, ?_, ?_, zero_le_one, by norm_num,
      by simp, by simpa [span] using hd, C.area {x}, by simpa using hd, fun s hs => ?_⟩
    · intro i hi
      have : C.loc i = x := by
        by_contra h
        exact hi (by simp [atSite, h])
      dsimp only
      rw [harea, this]
      exact C.mem_hull x
    · dsimp only
      rw [harea]
      exact synd_atSite_subset e x
    · refine ⟨s, mem_inter.2 ⟨hs, ?_⟩, .refl⟩
      rw [harea]
      exact synd_atSite_subset e x hs
  · rw [List.pairwise_map]
    exact (C.sites e).nodup_toList.imp fun h => disjoint_singleton.2 h
  · intro g hg
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hg
    norm_num

omit [DecidableEq κ] in
/-- **If the decoder fails, the error contains a large hierarchically linked set of sites.** -/
theorem exists_hier_of_fail {e y : ι → F2} (h : C.Decodes e y) (hfail : y ∉ C.S) :
    ∃ T ⊆ C.sites e, Hier C.near T ∧ (C.Lt : ℝ) < 6 * (#T : ℝ) ^ rgExp + 2 := by
  classical
  by_contra hno
  push Not at hno
  have hs : C.Sparse (C.sites e) := fun T hT hH => hno T hT hH
  have key : ∀ p y, C.Steps e p y → ∃ L, C.Inv (C.sites e) (2 ^ p) y L := by
    intro p y hp
    induction hp with
    | zero => exact ⟨_, inv_init e⟩
    | @succ p y c _ hc ih =>
      obtain ⟨L, hL⟩ := ih
      obtain ⟨L', hL'⟩ := hL.step hs hc
      exact ⟨L', by rwa [pow_succ, mul_comm]⟩
  obtain ⟨L, hL⟩ := key _ y h
  have hempty : L = [] := by
    by_contra hne
    obtain ⟨g, hg⟩ := List.exists_mem_of_ne_nil L hne
    have hv := hL.valid g hg
    have h1 := hv.lt
    have h2 := Real.rpow_le_rpow hv.u_nonneg hv.u_le rgExp_pos.le
    have h3 := hs g.E hv.subset hv.hier
    have h4 : (C.Lt : ℝ) ≤ ((2 ^ Nat.clog 2 C.Lt : ℕ) : ℝ) :=
      Nat.cast_le.2 (Nat.le_pow_clog (by norm_num) _)
    have h5 := Real.rpow_nonneg (Nat.cast_nonneg (α := ℝ) #g.E) rgExp
    linarith
  have := hL.sum_mem
  rw [hempty] at this
  exact hfail (by simpa using this)

/-- The exponent `1 / β = log_6 3`. -/
theorem lt_of_rgExp {x : ℝ} (hx : 0 ≤ x) {n : ℕ} (h : x < (n : ℝ) ^ rgExp) :
    x ^ Real.logb 6 3 < n := by
  have h0 : 0 < Real.logb 6 3 := Real.logb_pos (by norm_num) (by norm_num)
  refine (Real.rpow_lt_rpow hx h h0).trans_eq ?_
  rw [← Real.rpow_mul (Nat.cast_nonneg n), rgExp, Real.logb, Real.logb, div_mul_div_comm,
    mul_comm (Real.log 6), div_self (by positivity), Real.rpow_one]

omit [DecidableEq κ] in
/-- **The Bravyi–Haah decoder corrects every error on at most `((Lt - 2) / 6) ^ log_6 3` sites**,
for every stabilizer code with topological order at scale `Lt ≥ 2`. -/
theorem rpow_lt_card_of_fail {e y : ι → F2} (hLt : 2 ≤ C.Lt) (h : C.Decodes e y)
    (hfail : y ∉ C.S) : (((C.Lt : ℝ) - 2) / 6) ^ Real.logb 6 3 < #(C.sites e) := by
  obtain ⟨T, hT, -, hlt⟩ := exists_hier_of_fail h hfail
  have h1 : (2 : ℝ) ≤ C.Lt := by exact_mod_cast hLt
  exact (lt_of_rgExp (div_nonneg (by linarith) (by norm_num)) (by linarith)).trans_le
    (Nat.cast_le.2 (card_le_card hT))

end Main

end RGCode

end RGDecoder
