/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.RegularCodes

/-!
# The Klein quartic code and a `{5,4}` hyperbolic surface code

Breuckmann and Eberhardt (arXiv:2103.06309v2, §3.1.1, main.tex L345 and Fig. 5) give the
hyperbolic surface code of the Klein quartic, the `{7,3}` tessellation by `24` heptagons, as an
example with `n = 84`, `k = 6`, `d_X = 4`, `d_Z = 8`, and note that hyperbolic surface codes
with check weights five and four exist. This file builds both as combinatorial maps.

The darts of a map with `F` faces of `r` darts are `Fin (F r)`, numbered face by face, so that the
face permutation `φ` is the rotation `d ↦ d + 1` inside each block of `r`; the edge involution
`α` is a table and the vertex rotation is `σ = φ α` (`CombinatorialMap.ofFaceEdge`). The tables
were produced from the regular action of the rotation groups `PSL(2, 7)` (Klein quartic, `168`
darts) and `S₅` (the `{5,4}` map on Bring's surface, `120` darts) on themselves, with generators
`a`, `t` of orders `2` and `3` (resp. `4`) and `a t` of order `7` (resp. `5`).

All facts about the instances are finite checks against certificates proved generic once:

* the size of the cycle of `π` through `d` is the least period of `d`
  (`CombinatorialMap.card_fiber_of_period`);
* connectivity from a spanning tree of the dart graph (`CombinatorialMap.connected_of_tree`);
* `d_Z ≤ |z|` and `d_X ≤ |x|` from a cycle `z` and a cocycle `x` with odd overlap
  (`CSSCode.zDistance_le_and_xDistance_le_of_dotProduct_ne_zero`), with edge sets given by
  darts (`CombinatorialMap.incidence_mulVec_indicator_eq_zero`,
  `CombinatorialMap.indicator_dotProduct_indicator`).

## Main statements

* `KleinQuartic.map_isRegular`, `KleinQuartic.card_edge`, `KleinQuartic.numLogical_code`:
  a connected `{7,3}` map with `84` edges and `k = 6` (through the count of
  `CombinatorialMap.mul_numLogical_of_isRegular`).
* `KleinQuartic.zDistance_code_le`, `KleinQuartic.xDistance_code_le`: `d_Z ≤ 8`, `d_X ≤ 4`.
* `BringSurface.map_isRegular`, `BringSurface.card_edge`, `BringSurface.numLogical_code`,
  `BringSurface.zDistance_code_le`, `BringSurface.xDistance_code_le`: a connected `{5,4}` map
  with `60` edges, `k = 8`, `Z`-checks of weight `5`, `X`-checks of weight `4`, `d_Z ≤ 6`,
  `d_X ≤ 4`.

Only the upper bounds `d_Z ≤ 8` and `d_X ≤ 4` of Fig. 5 are proved in this file; the matching
lower bounds are proved in `FTQCLean/Codes/Quantum/Surface/HyperbolicDistance.lean`
(`KleinQuartic.zDistance_code`, `KleinQuartic.xDistance_code`).
-/

open Equiv Equiv.Perm Finset Matrix

/-- **A distance certificate for CSS codes.** A vector `z` orthogonal to the `X`-checks and a
vector `x` orthogonal to the `Z`-checks with `z ⬝ x = 1` are nontrivial logical operators: `z` is
not a `Z`-stabilizer since `x` is orthogonal to all of them, and symmetrically. So
`d_Z ≤ |z|` and `d_X ≤ |x|`. -/
theorem CSSCode.zDistance_le_and_xDistance_le_of_dotProduct_ne_zero {ι : Type*} [Fintype ι]
    (C : CSSCode ι) {z x : ι → F2} (hz : z ∈ C.C_X.dual) (hx : x ∈ C.C_Z.dual)
    (hzx : z ⬝ᵥ x ≠ 0) :
    C.zDistance ≤ hammingNorm z ∧ C.xDistance ≤ hammingNorm x := by
  refine ⟨iInf_le_of_le ⟨z, hz, fun hmem => hzx (LinearCode.mem_dual.1 hx z hmem)⟩ le_rfl,
    iInf_le_of_le ⟨x, hx, fun hmem => hzx ?_⟩ le_rfl⟩
  rw [dotProduct_comm]
  exact LinearCode.mem_dual.1 hz x hmem

namespace SurfaceCode

section Period

variable {D : Type*} [Fintype D] [DecidableEq D]

omit [Fintype D] [DecidableEq D] in
/-- If `π^[r] d = d` with `r > 0`, the points in the cycle of `π` through `d` are
`π^[i] d` for `i < r`. -/
theorem sameCycle_iff_exists_lt_of_iterate [Finite D] {π : Perm D} {r : ℕ} {d : D}
    (hr : π^[r] d = d)
    (hr0 : 0 < r) {d' : D} : SameCycle π d d' ↔ ∃ i < r, π^[i] d = d' := by
  constructor
  · intro h
    obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
    have hp : Function.IsPeriodicPt π r d := hr
    refine ⟨i % r, Nat.mod_lt _ hr0, ?_⟩
    rw [hp.iterate_mod_apply, ← hi, Perm.iterate_eq_pow]
  · rintro ⟨i, -, rfl⟩
    rw [Perm.iterate_eq_pow]
    exact (sameCycle_pow_right).2 (SameCycle.refl _ _)

omit [Fintype D] [DecidableEq D] in
/-- The points `π^[i] d`, `i < r`, are distinct when no `0 < i < r` fixes `d`. -/
theorem injOn_iterate_of_period {π : Perm D} {r : ℕ} {d : D}
    (hmin : ∀ i < r, 0 < i → π^[i] d ≠ d) :
    Set.InjOn (fun i => π^[i] d) (range r : Set ℕ) := by
  have key : ∀ i j, i < j → j < r → π^[i] d = π^[j] d → False := by
    intro i j hlt hj hij
    apply hmin (j - i) (by omega) (by omega)
    apply π.injective.iterate i
    rw [← Function.iterate_add_apply, Nat.add_sub_cancel' hlt.le]
    exact hij.symm
  intro i hi j hj hij
  simp only [coe_range, Set.mem_Iio] at hi hj hij
  rcases lt_trichotomy i j with h | h | h
  · exact (key i j h hj hij).elim
  · exact h
  · exact (key j i h hi hij.symm).elim

/-- **The cycle of `π` through `d` has `r` points** when `r > 0` is the least period of `d`.
A finite check certifies the size of a cycle without computing cycle types. -/
theorem card_fiber_of_period {π : Perm D} {r : ℕ} {d : D} (hr0 : 0 < r) (hr : π^[r] d = d)
    (hmin : ∀ i < r, 0 < i → π^[i] d ≠ d) :
    (univ.filter fun d' => orbit π d' = orbit π d).card = r := by
  have hfib : (univ.filter fun d' => orbit π d' = orbit π d) =
      (range r).image fun i => π^[i] d := by
    ext d'
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    rw [orbit_eq_orbit_iff, sameCycle_comm, sameCycle_iff_exists_lt_of_iterate hr hr0]
  rw [hfib, card_image_of_injOn, card_range]
  exact injOn_iterate_of_period hmin

/-- The sum of a function over the cycle of `π` through `d` is its sum along `π^[i] d`,
`i < r`, when `r > 0` is the least period of `d`. -/
theorem sum_fiber_of_period {M : Type*} [AddCommMonoid M] {π : Perm D} {r : ℕ} {d : D}
    (hr0 : 0 < r) (hr : π^[r] d = d) (hmin : ∀ i < r, 0 < i → π^[i] d ≠ d) (g : D → M) :
    ∑ d', (if orbit π d' = orbit π d then g d' else 0) = ∑ i ∈ range r, g (π^[i] d) := by
  rw [← Finset.sum_filter]
  have hfib : (univ.filter fun d' => orbit π d' = orbit π d) =
      (range r).image fun i => π^[i] d := by
    ext d'
    simp only [mem_filter, mem_univ, true_and, mem_image, mem_range]
    rw [orbit_eq_orbit_iff, sameCycle_comm, sameCycle_iff_exists_lt_of_iterate hr hr0]
  rw [hfib, sum_image]
  exact injOn_iterate_of_period hmin

end Period

namespace CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D]

/-- The combinatorial map with face permutation `φ` and edge involution `α`; its vertex
rotation is `σ = φ α`, so that `σ α = φ`. -/
def ofFaceEdge (φ α : Perm D) (hα : ∀ d, α (α d) = d) (hne : ∀ d, α d ≠ d) :
    CombinatorialMap D where
  σ := φ * α
  α := α
  φ := φ
  α_α := hα
  α_ne := hne
  mul_eq := by
    ext d
    simp [Perm.mul_apply, hα]

/-- **Connectivity from a spanning tree.** If every dart other than a root is `σ` or `α` of a
parent dart of smaller rank, the map is connected. -/
theorem connected_of_tree (M : CombinatorialMap D) (root : D) (parent : D → D) (rank : D → ℕ)
    (h : ∀ d, d = root ∨
      (rank (parent d) < rank d ∧ (M.σ (parent d) = d ∨ M.α (parent d) = d))) :
    M.Connected := by
  intro S hσ hα ⟨s, hs⟩
  have hpow : ∀ n : ℕ, ∀ d ∈ S, (M.σ ^ n) d ∈ S := by
    intro n
    induction n with
    | zero => intro d hd; simpa using hd
    | succ n ih => intro d hd; rw [pow_succ', Perm.mul_apply]; exact hσ _ (ih d hd)
  have hinv : ∀ d ∈ S, M.σ⁻¹ d ∈ S := by
    intro d hd
    have h1 : M.σ ^ (orderOf M.σ - 1) * M.σ = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos M.σ), pow_orderOf_eq_one]
    rw [← eq_inv_of_mul_eq_one_left h1]
    exact hpow _ d hd
  have hpar : ∀ d ∈ S, d ≠ root → parent d ∈ S := by
    intro d hd hne
    rcases h d with h' | ⟨-, h' | h'⟩
    · exact absurd h' hne
    · have hp : M.σ⁻¹ d = parent d := by
        calc M.σ⁻¹ d = M.σ⁻¹ (M.σ (parent d)) := by rw [h']
          _ = parent d := by simp
      rw [← hp]
      exact hinv d hd
    · have hp : M.α d = parent d := by
        calc M.α d = M.α (M.α (parent d)) := by rw [h']
          _ = parent d := M.α_α _
      rw [← hp]
      exact hα d hd
  have hroot : ∀ n, ∀ d, rank d = n → d ∈ S → root ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hdn hd
      by_cases hdr : d = root
      · exact hdr ▸ hd
      rcases h d with h' | ⟨hlt, -⟩
      · exact absurd h' hdr
      exact ih _ (hdn ▸ hlt) _ rfl (hpar d hd hdr)
  have hall : ∀ n, ∀ d, rank d = n → d ∈ S := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro d hdn
      rcases h d with h' | ⟨hlt, h' | h'⟩
      · exact h' ▸ hroot _ s rfl hs
      · rw [← h']
        exact hσ _ (ih _ (hdn ▸ hlt) _ rfl)
      · rw [← h']
        exact hα _ (ih _ (hdn ▸ hlt) _ rfl)
  exact Set.eq_univ_of_forall fun d => hall _ d rfl

variable (M : CombinatorialMap D)

/-- The set of edges carrying the darts of `S`. -/
def edgesOf (S : Finset D) : Finset M.Edge := S.image (orbit M.α)

theorem mem_edgesOf (S : Finset D) (d : D) :
    orbit M.α d ∈ M.edgesOf S ↔ d ∈ S ∨ M.α d ∈ S := by
  simp only [edgesOf, mem_image]
  constructor
  · rintro ⟨d', hd', h⟩
    rcases (sameCycle_iff_of_involution M.α_α).1 (orbit_eq_orbit_iff.1 h) with h' | h'
    · exact Or.inl (h' ▸ hd')
    · right
      rw [h', M.α_α]
      exact hd'
  · rintro (h | h)
    · exact ⟨d, h, rfl⟩
    · refine ⟨M.α d, h, orbit_eq_orbit_iff.2 ?_⟩
      exact (sameCycle_iff_of_involution M.α_α).2 (Or.inr (M.α_α d).symm)

theorem injOn_orbit_α {S : Finset D} (hS : ∀ d ∈ S, M.α d ∉ S) :
    Set.InjOn (orbit M.α) S := by
  intro d hd d' hd' h
  rcases (sameCycle_iff_of_involution M.α_α).1 (orbit_eq_orbit_iff.1 h) with h' | h'
  · exact h'.symm
  · rw [h'] at hd'
    exact absurd hd' (hS d hd)

/-- The weight of the edge set of `S` is `|S|` when `S` contains at most one dart of each
edge. -/
theorem hammingNorm_indicator_edgesOf {S : Finset D} (hS : ∀ d ∈ S, M.α d ∉ S) :
    hammingNorm (F2.indicator (M.edgesOf S)) = S.card := by
  rw [F2.hammingNorm_indicator, edgesOf, card_image_of_injOn (M.injOn_orbit_α hS)]

/-- **Boundaries of edge sets given by darts.** If every dart has least period `r` under `π`
and every cycle of `π` meets the edges of `S` an even number of times, the edge set of `S` is
annihilated by the incidence matrix of `π`. -/
theorem incidence_mulVec_indicator_eq_zero (π : Perm D) {r : ℕ} (hr0 : 0 < r) (S : Finset D)
    (hper : ∀ d, π^[r] d = d ∧ ∀ i < r, 0 < i → π^[i] d ≠ d)
    (hsum : ∀ d,
      ∑ i ∈ range r, (if π^[i] d ∈ S ∨ M.α (π^[i] d) ∈ S then (1 : F2) else 0) = 0) :
    M.incidence π *ᵥ F2.indicator (M.edgesOf S) = 0 := by
  funext v
  induction v using Quotient.ind with | _ d => ?_
  rw [Pi.zero_apply, incidence_mulVec]
  change (∑ d', if orbit π d' = orbit π d then _ else _) = 0
  rw [sum_fiber_of_period hr0 (hper d).1 (hper d).2, ← hsum d]
  refine sum_congr rfl fun i _ => ?_
  simp only [F2.indicator, M.mem_edgesOf]

/-- The overlap of two edge sets given by darts. -/
theorem indicator_dotProduct_indicator {S : Finset D} (S' : Finset D)
    (hS : ∀ d ∈ S, M.α d ∉ S) :
    F2.indicator (M.edgesOf S) ⬝ᵥ F2.indicator (M.edgesOf S') =
      ∑ d ∈ S, if d ∈ S' ∨ M.α d ∈ S' then (1 : F2) else 0 := by
  simp only [dotProduct, F2.indicator, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_mem, univ_inter, show M.edgesOf S = S.image (orbit M.α) from rfl,
    sum_image (M.injOn_orbit_α hS)]
  refine sum_congr rfl fun d _ => ?_
  simp only [M.mem_edgesOf]

/-- **A distance certificate for a surface code**, from a set `S` of darts whose edges form a
cycle of the graph and a set `S'` whose edges form a cycle of the dual graph, meeting in an odd
number of edges: `d_Z ≤ |S|` and `d_X ≤ |S'|`. -/
theorem distance_certificate {S S' : Finset D} (hS : ∀ d ∈ S, M.α d ∉ S)
    (hS' : ∀ d ∈ S', M.α d ∉ S') (hz : M.starCheck *ᵥ F2.indicator (M.edgesOf S) = 0)
    (hx : M.faceCheck *ᵥ F2.indicator (M.edgesOf S') = 0)
    (hodd : ∑ d ∈ S, (if d ∈ S' ∨ M.α d ∈ S' then (1 : F2) else 0) ≠ 0) :
    M.code.zDistance ≤ S.card ∧ M.code.xDistance ≤ S'.card := by
  rw [← M.hammingNorm_indicator_edgesOf hS, ← M.hammingNorm_indicator_edgesOf hS']
  refine CSSCode.zDistance_le_and_xDistance_le_of_dotProduct_ne_zero _
    ((M.mem_dual_C_X_iff _).2 hz) ((M.mem_dual_C_Z_iff _).2 hx) ?_
  rwa [M.indicator_dotProduct_indicator S' hS]

/-- **Regularity from periods.** If every dart has least period `r` under `φ` and `s` under
`σ`, the map is regular of type `{r, s}`. -/
theorem isRegular_of_period {r s : ℕ} (hr0 : 0 < r) (hs0 : 0 < s)
    (hφ : ∀ d, M.φ^[r] d = d ∧ ∀ i < r, 0 < i → M.φ^[i] d ≠ d)
    (hσ : ∀ d, M.σ^[s] d = d ∧ ∀ i < s, 0 < i → M.σ^[i] d ≠ d) : M.IsRegular r s :=
  ⟨fun d => card_fiber_of_period hr0 (hφ d).1 (hφ d).2,
    fun d => card_fiber_of_period hs0 (hσ d).1 (hσ d).2⟩

/-- **The logical count of a regular map from its number of edges**: a form of
`mul_numLogical_of_isRegular` whose last step is a numeral identity `r s k = (rs − 2r − 2s) n +
2rs`, to be closed by `norm_num` for explicit maps. -/
theorem numLogical_code_eq [Nonempty D] (hc : M.Connected) {r s n k : ℕ} (hM : M.IsRegular r s)
    (hn : Fintype.card M.Edge = n) (hrs : 0 < r * s)
    (hk : ((r * s * k : ℕ) : ℤ) = (r * s - 2 * r - 2 * s) * n + 2 * r * s) :
    M.code.toStabCode.numLogical = k := by
  have h := mul_numLogical_of_isRegular hc hM
  rw [hn, ← hk] at h
  exact Nat.eq_of_mul_eq_mul_left hrs (by exact_mod_cast h)

/-- No edge lies twice on a cycle of `π` when the least period is `r` and `α d` is not among
the `π^[i] d`, `i < r`. -/
theorem not_sameCycle_α (π : Perm D) {r : ℕ} (hr0 : 0 < r)
    (hper : ∀ d, π^[r] d = d ∧ ∀ i < r, π^[i] d ≠ M.α d) (d : D) :
    ¬SameCycle π d (M.α d) := by
  rw [sameCycle_iff_exists_lt_of_iterate (hper d).1 hr0]
  rintro ⟨i, hi, h⟩
  exact (hper d).2 i hi h

/-- The rotation `d ↦ d + 1` inside consecutive blocks of `r` darts of `Fin n` (the face
permutation of a map whose darts are numbered face by face). -/
def blockNext (r n : ℕ) (d : Fin n) : Fin n :=
  ⟨(if (d.val + 1) % r = 0 then d.val + 1 - r else d.val + 1) % n, Nat.mod_lt _ d.pos⟩

/-- The inverse rotation of `blockNext`. -/
def blockPrev (r n : ℕ) (d : Fin n) : Fin n :=
  ⟨(if d.val % r = 0 then d.val + r - 1 else d.val - 1) % n, Nat.mod_lt _ d.pos⟩

end CombinatorialMap

namespace KleinQuartic

open CombinatorialMap

/-- The table of the edge involution of the Klein quartic, dart by dart. -/
def alphaTable : List ℕ :=
  [34, 73, 157, 134, 96, 130, 84, 125, 59, 150, 22, 75, 32, 63, 132, 94, 164, 113, 61, 123, 42,
    76, 10, 149, 127, 47, 144, 49, 90, 115, 162, 64, 12, 74, 0, 146, 45, 160, 99, 117, 88, 105,
    20, 122, 154, 36, 145, 25, 126, 27, 143, 166, 92, 82, 102, 70, 104, 80, 151, 8, 124, 18, 112,
    13, 31, 161, 141, 110, 137, 119, 55, 101, 158, 1, 33, 11, 21, 139, 108, 152, 57, 103, 53, 91,
    6, 129, 147, 106, 40, 116, 28, 83, 52, 165, 15, 131, 4, 133, 118, 38, 159, 71, 54, 81, 56,
    41, 87, 153, 78, 138, 67, 140, 62, 17, 163, 29, 89, 39, 98, 69, 136, 155, 43, 19, 60, 7, 48,
    24, 148, 85, 5, 95, 14, 97, 3, 156, 120, 68, 109, 77, 111, 66, 167, 50, 26, 46, 35, 86, 128,
    23, 9, 58, 79, 107, 44, 121, 135, 2, 72, 100, 37, 65, 30, 114, 16, 93, 51, 142]

/-- The edge involution of the Klein quartic: the dart `7 f + i` (face `f`,
position `i`) is sent to the dart on the other side of its edge. -/
def alpha (d : Fin 168) : Fin 168 := ⟨alphaTable.getD d 0 % 168, Nat.mod_lt _ (by norm_num)⟩

/-- The face permutation: rotation inside blocks of `7`. -/
def facePerm : Perm (Fin 168) where
  toFun := blockNext 7 168
  invFun := blockPrev 7 168
  left_inv := by intro d; revert d; decide +kernel
  right_inv := by intro d; revert d; decide +kernel

/-- The edge involution as a permutation. -/
def edgePerm : Perm (Fin 168) where
  toFun := alpha
  invFun := alpha
  left_inv := by intro d; revert d; decide +kernel
  right_inv := by intro d; revert d; decide +kernel

/-- The `{7,3}` map of the Klein quartic (Breuckmann–Eberhardt, arXiv:2103.06309v2, Fig. 5): `24`
heptagons, `84` edges, `56` vertices of degree `3`, genus `3`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hurwitz_surface> -/
def map : CombinatorialMap (Fin 168) :=
  ofFaceEdge facePerm edgePerm (by decide +kernel) (by decide +kernel)

/-- The table of parents in the spanning tree. -/
def parentTable : List ℕ :=
  [0, 34, 73, 157, 134, 130, 84, 63, 125, 150, 22, 75, 75, 32, 132, 132, 164, 164, 113, 61, 42,
    76, 76, 149, 149, 127, 47, 49, 0, 90, 115, 162, 12, 74, 0, 105, 146, 160, 99, 117, 117, 88,
    126, 122, 154, 154, 36, 25, 126, 70, 27, 166, 166, 82, 102, 70, 112, 104, 151, 8, 8, 18, 112,
    13, 31, 31, 161, 141, 137, 119, 21, 101, 158, 1, 1, 33, 11, 91, 108, 108, 152, 103, 103, 91,
    28, 6, 129, 147, 40, 116, 28, 133, 83, 165, 15, 131, 131, 4, 118, 118, 159, 159, 71, 54, 56,
    41, 87, 87, 153, 78, 67, 140, 98, 17, 163, 29, 29, 89, 39, 7, 136, 136, 155, 19, 19, 7, 14,
    24, 148, 85, 85, 5, 95, 97, 3, 3, 156, 120, 68, 77, 35, 66, 66, 167, 50, 26, 35, 86, 86, 128,
    23, 9, 79, 107, 37, 121, 135, 2, 2, 72, 100, 65, 30, 30, 114, 16, 93, 142]

/-- The parent of each dart in a breadth-first spanning tree from dart `0`. -/
def parent (d : Fin 168) : Fin 168 := ⟨parentTable.getD d 0 % 168, Nat.mod_lt _ (by norm_num)⟩

/-- The table of depths in the spanning tree. -/
def rankTable : List ℕ :=
  [0, 2, 4, 6, 8, 6, 3, 10, 12, 12, 9, 6, 6, 8, 10, 10, 9, 9, 11, 13, 13, 8, 8, 10, 10, 12, 14,
    11, 1, 3, 5, 7, 7, 4, 1, 11, 13, 10, 10, 7, 7, 9, 12, 13, 12, 12, 14, 13, 12, 10, 12, 13, 13,
    14, 11, 10, 11, 13, 14, 13, 13, 12, 11, 9, 8, 8, 10, 12, 12, 12, 9, 9, 6, 3, 3, 5, 7, 12, 12,
    12, 14, 13, 13, 12, 2, 4, 6, 8, 8, 5, 2, 11, 13, 11, 11, 8, 8, 9, 9, 9, 8, 8, 10, 12, 12, 10,
    9, 9, 11, 13, 13, 13, 10, 10, 7, 4, 4, 6, 8, 11, 10, 10, 12, 14, 14, 11, 11, 11, 8, 5, 5, 7,
    9, 10, 7, 7, 9, 11, 13, 13, 12, 11, 11, 13, 13, 15, 12, 7, 7, 9, 11, 13, 13, 10, 11, 11, 8,
    5, 5, 7, 9, 9, 6, 6, 8, 10, 12, 12]

/-- The depth of each dart in the spanning tree. -/
def rank (d : Fin 168) : ℕ := rankTable.getD d 0

theorem map_connected : map.Connected :=
  connected_of_tree map 0 parent rank (by decide +kernel)

theorem map_isRegular : map.IsRegular 7 3 :=
  map.isRegular_of_period (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem card_edge : Fintype.card map.Edge = 84 := by
  have h := map.card_darts
  rw [Fintype.card_fin] at h
  generalize Fintype.card map.Edge = e at h ⊢
  omega

/-- **`k = 6`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343 with E2): from
`rs · k = (rs − 2r − 2s) n + 2rs` with `r = 7`, `s = 3`, `n = 84`. -/
theorem numLogical_code : map.code.toStabCode.numLogical = 6 :=
  map.numLogical_code_eq map_connected map_isRegular card_edge (by norm_num) (by norm_num)

/-- Every `Z`-check (face) has weight `7`. -/
theorem hammingNorm_faceCheck (f : map.Face) : hammingNorm (map.faceCheck f) = 7 :=
  hammingNorm_faceCheck_of_isRegular map_isRegular
    (map.not_sameCycle_α map.φ (r := 7) (by norm_num) (by decide +kernel)) f

/-- Every `X`-check (vertex) has weight `3`. -/
theorem hammingNorm_starCheck (v : map.Vertex) : hammingNorm (map.starCheck v) = 3 :=
  hammingNorm_starCheck_of_isRegular map_isRegular
    (map.not_sameCycle_α map.σ (r := 3) (by norm_num) (by decide +kernel)) v

/-- Darts of a homologically nontrivial cycle of `8` edges of the graph. -/
def zLoop : Finset (Fin 168) := {0, 1, 28, 38, 39, 72, 89, 100}

/-- Darts of a cycle of `4` edges of the dual graph, meeting `zLoop` once. -/
def xLoop : Finset (Fin 168) := {0, 4, 30, 93}

theorem distance_certificate :
    map.code.zDistance ≤ zLoop.card ∧ map.code.xDistance ≤ xLoop.card :=
  map.distance_certificate (by decide +kernel) (by decide +kernel)
    (map.incidence_mulVec_indicator_eq_zero map.σ (r := 3) (by norm_num) _ (by decide +kernel)
      (by decide +kernel))
    (map.incidence_mulVec_indicator_eq_zero map.φ (r := 7) (by norm_num) _ (by decide +kernel)
      (by decide +kernel))
    (by decide +kernel)

/-- **`d_Z ≤ 8`**: a nontrivial cycle of the graph of length `8`. -/
theorem zDistance_code_le : map.code.zDistance ≤ 8 := by
  have h := distance_certificate.1
  rwa [show zLoop.card = 8 by decide, Nat.cast_ofNat] at h

/-- **`d_X ≤ 4`**: a nontrivial cycle of the dual graph of length `4`. -/
theorem xDistance_code_le : map.code.xDistance ≤ 4 := by
  have h := distance_certificate.2
  rwa [show xLoop.card = 4 by decide, Nat.cast_ofNat] at h

end KleinQuartic

namespace BringSurface

open CombinatorialMap

/-- The table of the edge involution of the `{5,4}` map on Bring's surface, dart by dart. -/
def alphaTable : List ℕ :=
  [5, 67, 51, 33, 29, 0, 97, 41, 38, 19, 15, 37, 81, 63, 24, 10, 92, 71, 68, 9, 25, 32, 111, 93,
    14, 20, 62, 101, 98, 4, 35, 77, 21, 3, 59, 30, 107, 11, 8, 49, 45, 7, 86, 73, 54, 40, 102,
    61, 78, 39, 55, 2, 116, 103, 44, 50, 72, 91, 108, 34, 65, 47, 26, 13, 89, 60, 117, 1, 18, 79,
    75, 17, 56, 43, 84, 70, 112, 31, 48, 69, 85, 12, 106, 113, 74, 80, 42, 96, 118, 64, 95, 57,
    16, 23, 119, 90, 87, 6, 28, 109, 105, 27, 46, 53, 114, 100, 82, 36, 58, 99, 115, 22, 76, 83,
    104, 110, 52, 66, 88, 94]

/-- The edge involution of the `{5,4}` map on Bring's surface: the dart `5 f + i` (face `f`,
position `i`) is sent to the dart on the other side of its edge. -/
def alpha (d : Fin 120) : Fin 120 := ⟨alphaTable.getD d 0 % 120, Nat.mod_lt _ (by norm_num)⟩

/-- The face permutation: rotation inside blocks of `5`. -/
def facePerm : Perm (Fin 120) where
  toFun := blockNext 5 120
  invFun := blockPrev 5 120
  left_inv := by intro d; revert d; decide +kernel
  right_inv := by intro d; revert d; decide +kernel

/-- The edge involution as a permutation. -/
def edgePerm : Perm (Fin 120) where
  toFun := alpha
  invFun := alpha
  left_inv := by intro d; revert d; decide +kernel
  right_inv := by intro d; revert d; decide +kernel

/-- A `{5,4}` map with rotation group `S₅` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1,
L345): `24` pentagons, `60` edges, `30` vertices of degree `4`, genus `4`.

Error Correction Zoo: <https://errorcorrectionzoo.org/c/hyperbolic_surface> -/
def map : CombinatorialMap (Fin 120) :=
  ofFaceEdge facePerm edgePerm (by decide +kernel) (by decide +kernel)

/-- The table of parents in the spanning tree. -/
def parentTable : List ℕ :=
  [0, 5, 67, 51, 29, 0, 0, 97, 41, 19, 15, 15, 37, 63, 63, 9, 10, 71, 68, 68, 25, 25, 32, 111,
    14, 4, 20, 101, 98, 98, 35, 35, 21, 21, 3, 49, 107, 11, 8, 8, 45, 7, 7, 86, 73, 39, 102, 102,
    61, 39, 44, 2, 2, 116, 44, 34, 50, 91, 91, 34, 65, 65, 26, 26, 13, 79, 117, 1, 1, 18, 75, 75,
    17, 43, 43, 69, 70, 112, 31, 69, 74, 85, 106, 106, 74, 80, 42, 42, 96, 118, 95, 95, 57, 16,
    119, 109, 87, 6, 6, 28, 105, 105, 27, 53, 53, 99, 100, 82, 58, 99, 104, 22, 22, 83, 83, 94,
    52, 52, 88, 88]

/-- The parent of each dart in a breadth-first spanning tree from dart `0`. -/
def parent (d : Fin 120) : Fin 120 := ⟨parentTable.getD d 0 % 120, Nat.mod_lt _ (by norm_num)⟩

/-- The table of depths in the spanning tree. -/
def rankTable : List ℕ :=
  [0, 2, 4, 6, 4, 1, 1, 3, 5, 5, 7, 7, 9, 9, 9, 6, 8, 8, 4, 4, 6, 6, 8, 10, 10, 5, 7, 7, 3, 3,
    9, 9, 7, 7, 7, 8, 10, 8, 6, 6, 8, 4, 4, 6, 8, 7, 9, 9, 9, 7, 9, 5, 5, 7, 9, 8, 10, 8, 8, 8,
    8, 8, 8, 8, 10, 7, 7, 3, 3, 5, 7, 7, 9, 7, 7, 6, 8, 10, 10, 6, 8, 10, 8, 8, 8, 9, 5, 5, 7, 9,
    7, 7, 9, 9, 9, 6, 6, 2, 2, 4, 6, 6, 8, 8, 8, 5, 7, 9, 9, 5, 9, 9, 9, 9, 9, 10, 6, 6, 8, 8]

/-- The depth of each dart in the spanning tree. -/
def rank (d : Fin 120) : ℕ := rankTable.getD d 0

theorem map_connected : map.Connected :=
  connected_of_tree map 0 parent rank (by decide +kernel)

theorem map_isRegular : map.IsRegular 5 4 :=
  map.isRegular_of_period (by norm_num) (by norm_num) (by decide +kernel) (by decide +kernel)

theorem card_edge : Fintype.card map.Edge = 60 := by
  have h := map.card_darts
  rw [Fintype.card_fin] at h
  generalize Fintype.card map.Edge = e at h ⊢
  omega

/-- **`k = 8`** (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L343 with E2): from
`rs · k = (rs − 2r − 2s) n + 2rs` with `r = 5`, `s = 4`, `n = 60`. -/
theorem numLogical_code : map.code.toStabCode.numLogical = 8 :=
  map.numLogical_code_eq map_connected map_isRegular card_edge (by norm_num) (by norm_num)

/-- Every `Z`-check (face) has weight `5`. -/
theorem hammingNorm_faceCheck (f : map.Face) : hammingNorm (map.faceCheck f) = 5 :=
  hammingNorm_faceCheck_of_isRegular map_isRegular
    (map.not_sameCycle_α map.φ (r := 5) (by norm_num) (by decide +kernel)) f

/-- Every `X`-check (vertex) has weight `4`. -/
theorem hammingNorm_starCheck (v : map.Vertex) : hammingNorm (map.starCheck v) = 4 :=
  hammingNorm_starCheck_of_isRegular map_isRegular
    (map.not_sameCycle_α map.σ (r := 4) (by norm_num) (by decide +kernel)) v

/-- Darts of a homologically nontrivial cycle of `6` edges of the graph. -/
def zLoop : Finset (Fin 120) := {0, 1, 28, 52, 100, 104}

/-- Darts of a cycle of `4` edges of the dual graph, meeting `zLoop` once. -/
def xLoop : Finset (Fin 120) := {0, 2, 7, 44}

theorem distance_certificate :
    map.code.zDistance ≤ zLoop.card ∧ map.code.xDistance ≤ xLoop.card :=
  map.distance_certificate (by decide +kernel) (by decide +kernel)
    (map.incidence_mulVec_indicator_eq_zero map.σ (r := 4) (by norm_num) _ (by decide +kernel)
      (by decide +kernel))
    (map.incidence_mulVec_indicator_eq_zero map.φ (r := 5) (by norm_num) _ (by decide +kernel)
      (by decide +kernel))
    (by decide +kernel)

/-- **`d_Z ≤ 6`**: a nontrivial cycle of the graph of length `6`. -/
theorem zDistance_code_le : map.code.zDistance ≤ 6 := by
  have h := distance_certificate.1
  rwa [show zLoop.card = 6 by decide, Nat.cast_ofNat] at h

/-- **`d_X ≤ 4`**: a nontrivial cycle of the dual graph of length `4`. -/
theorem xDistance_code_le : map.code.xDistance ≤ 4 := by
  have h := distance_certificate.2
  rwa [show xLoop.card = 4 by decide, Nat.cast_ofNat] at h

end BringSurface

end SurfaceCode
