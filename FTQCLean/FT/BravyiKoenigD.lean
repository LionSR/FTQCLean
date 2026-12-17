/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.LocalCodeGrid
import FTQCLean.FT.LogicalHierarchyEncoded

/-!
# The Bravyi–König theorem in `D` dimensions

**Theorem** (Bravyi–König). Let `S` be a stabilizer code on the grid `Fin D → Fin L` (`D ≥ 1`)
whose generators have supports of `ℓ^∞`-diameter less than `r`, with distance at least `d`. If a
logical gate is implemented by a unitary that spreads operators by at most `ρ` (for instance a
circuit of depth `t` of gates of diameter at most `r'`, with `ρ = t r'`), and `d` is large enough
(`2 D r (2 s r)^(D - 1) < d` with `s = 4 D (r + 2^D ρ) + 3 r + 1`), then the gate is at level `D`
of the Clifford hierarchy of the encoded qubits. Consequently, such gates are never universal.

## The skeleton decomposition

The grid is cut by the hyperplanes `x_i ≡ 0 (mod s)` into cubes of side `s`. For a point `p` and a
threshold `t`, let `nearSet t p` be the set of coordinates `i` with `p_i` at distance at most `t`
from a hyperplane `x_i ≡ 0`. For `k ≤ D` and thresholds `α + r ≤ β`, the region

  `region k α β = {p | k ≤ #nearSet α p ∧ #nearSet β p ≤ k}`

consists of the points within `α` of exactly `k` families of hyperplanes and farther than `β`
from the others: a thickened `(D - k)`-skeleton minus the lower skeleta. Its pieces, indexed by
the near coordinates, the hyperplanes and the cubes of the far coordinates, are `r`-separated and
fit in cubes of side `s` (`BravyiKoenig.GridD.correctsErasure_region`).

With `h = r + 2^D ρ`, take `A_j = region j ((2j+1) h) ((2j+1) h + r)` for `j < D`. A point in the
ball of radius `2^j ρ` around the complement of each `A_j` is, by induction on `j`, within `2 j h`
of at least `j` families of hyperplanes; hence the core region of the iterated Bravyi–König
argument lies in `region D (2 D h) (2 D h + r)` (`BravyiKoenig.GridD.coreBall_subset`), which is
correctable. The abstract theorem `BravyiKoenig.logicalLevel_of_correctsErasure_list` concludes.

## Main results

* `BravyiKoenig.GridD.logicalLevel_of_isLocal`: the theorem for locality-preserving logical
  unitaries.
* `BravyiKoenig.GridD.logicalLevel_of_circuit`: the theorem for constant-depth circuits.
* `BravyiKoenig.GridD.logicalU_mem_hierarchy`: the action on the encoded qubits lies in the
  `D`-th level of the Clifford hierarchy.
* `BravyiKoenig.GridD.not_dense_logicalActions`: these logical actions are not dense in the
  logical unitary group.

Source: S. Bravyi and R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609.
-/

open Finset LocalCode

namespace BravyiKoenig

namespace GridD

variable {D L : ℕ}

theorem isDist_gridDist : IsDist (gridDist (D := D) (L := L)) :=
  ⟨gridDist_self, gridDist_comm, gridDist_triangle⟩

/-! ### Near coordinates -/

/-- The coordinates of `p` at distance at most `t` from a hyperplane `x_i ≡ 0 (mod s)`. -/
def nearSet (L s t : ℕ) (p : Fin D → Fin L) : Finset (Fin D) :=
  Finset.univ.filter fun i => ∃ g ∈ Finset.range L, g % s = 0 ∧ ad (p i).val g ≤ t

theorem mem_nearSet {s t : ℕ} {p : Fin D → Fin L} {i : Fin D} :
    i ∈ nearSet L s t p ↔ ∃ g < L, g % s = 0 ∧ ad (p i).val g ≤ t := by
  simp [nearSet]

theorem nearSet_mono {s t t' : ℕ} (h : t ≤ t') (p : Fin D → Fin L) :
    nearSet L s t p ⊆ nearSet L s t' p := fun i hi => by
  obtain ⟨g, hg, hgs, hpg⟩ := mem_nearSet.mp hi
  exact mem_nearSet.mpr ⟨g, hg, hgs, hpg.trans h⟩

theorem nearSet_of_gridDist {s t ρ : ℕ} {p q : Fin D → Fin L} (hpq : gridDist p q ≤ ρ) :
    nearSet L s t q ⊆ nearSet L s (t + ρ) p := fun i hi => by
  obtain ⟨g, hg, hgs, hqg⟩ := mem_nearSet.mp hi
  refine mem_nearSet.mpr ⟨g, hg, hgs, ?_⟩
  have := ad_triangle (p i).val (q i).val g
  have := (ad_le_gridDist p q i).trans hpq
  omega

theorem lt_ad_of_notMem_nearSet {s t : ℕ} {p : Fin D → Fin L} {i : Fin D}
    (hi : i ∉ nearSet L s t p) {g : ℕ} (hg : g < L) (hgs : g % s = 0) : t < ad (p i).val g := by
  by_contra h
  exact hi (mem_nearSet.mpr ⟨g, hg, hgs, not_lt.mp h⟩)

theorem card_nearSet_le (s t : ℕ) (p : Fin D → Fin L) : (nearSet L s t p).card ≤ D := by
  simpa using Finset.card_le_univ (nearSet L s t p)

/-! ### Arithmetic of the hyperplanes -/

/-- Two distinct multiples of `s` are at least `s` apart. -/
theorem sep_of_mod {s x x' : ℕ} (hx : x % s = 0) (hx' : x' % s = 0) (hne : x ≠ x') :
    x + s ≤ x' ∨ x' + s ≤ x := by
  have e1 := Nat.div_add_mod x s
  have e2 := Nat.div_add_mod x' s
  rw [hx, add_zero] at e1
  rw [hx', add_zero] at e2
  rcases Nat.lt_or_gt_of_ne (fun h : x / s = x' / s => hne (by rw [← e1, ← e2, h])) with h | h
  · left
    have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega
  · right
    have := Nat.mul_le_mul_left s (Nat.succ_le_of_lt h)
    rw [Nat.mul_succ] at this
    omega

/-- A point within `α` of the hyperplane `g ≡ 0` has `(x + α) / s = g / s` when `2 α < s`. -/
theorem add_div_eq_of_near {s α x g : ℕ} (hgs : g % s = 0) (hxg : ad x g ≤ α)
    (hs : 2 * α < s) : (x + α) / s = g / s := by
  have e := Nat.div_add_mod g s
  rw [hgs, add_zero] at e
  unfold ad at hxg
  refine Nat.div_eq_of_lt_le ?_ ?_
  · rw [mul_comm]
    omega
  · rw [Nat.succ_mul, mul_comm]
    omega

theorem mul_div_eq_of_mod {s g : ℕ} (hgs : g % s = 0) : g / s * s = g := by
  have e := Nat.div_add_mod g s
  rw [hgs, add_zero, mul_comm] at e
  exact e

/-! ### The regions -/

/-- The points within `α` of at least `k` families of hyperplanes and within `β` of at most
`k`. -/
def region (L s k α β : ℕ) : Finset (Fin D → Fin L) :=
  Finset.univ.filter fun p => k ≤ (nearSet L s α p).card ∧ (nearSet L s β p).card ≤ k

theorem mem_region {s k α β : ℕ} {p : Fin D → Fin L} :
    p ∈ region L s k α β ↔ k ≤ (nearSet L s α p).card ∧ (nearSet L s β p).card ≤ k := by
  simp [region]

/-- In a region, the near coordinates for the two thresholds coincide. -/
theorem nearSet_eq_of_mem_region {s k α β : ℕ} (hαβ : α ≤ β) {p : Fin D → Fin L}
    (hp : p ∈ region L s k α β) : nearSet L s α p = nearSet L s β p := by
  rw [mem_region] at hp
  exact Finset.eq_of_subset_of_card_le (nearSet_mono hαβ p) (by omega)

theorem card_nearSet_of_mem_region {s k α β : ℕ} (hαβ : α ≤ β) {p : Fin D → Fin L}
    (hp : p ∈ region L s k α β) : (nearSet L s α p).card = k := by
  have h := nearSet_eq_of_mem_region hαβ hp
  rw [mem_region, ← h] at hp
  omega

/-- The index of the piece of a point: its near coordinates and, for each coordinate, the
hyperplane it is near or the cube it lies in. -/
def idx (L s α : ℕ) (p : Fin D → Fin L) : Finset (Fin D) × (Fin D → ℕ) :=
  (nearSet L s α p, fun i => if i ∈ nearSet L s α p then ((p i).val + α) / s else (p i).val / s)

section Region

variable {r s k α β : ℕ} (hr : 1 ≤ r) (hαβ : α + r ≤ β) (hs : 2 * β + r < s)
include hr hαβ hs

/-- Points of a region in different pieces are `r`-separated. -/
theorem le_gridDist_of_idx_ne {p q : Fin D → Fin L} (hp : p ∈ region L s k α β)
    (hq : q ∈ region L s k α β) (hne : idx L s α p ≠ idx L s α q) : r ≤ gridDist p q := by
  have epq := nearSet_eq_of_mem_region (by omega) hp
  have eq' := nearSet_eq_of_mem_region (by omega) hq
  have cp := card_nearSet_of_mem_region (by omega) hp
  have cq := card_nearSet_of_mem_region (by omega) hq
  by_cases hI : nearSet L s α p = nearSet L s α q
  · -- same near coordinates: the values differ at some coordinate
    have hv : ∃ i, (if i ∈ nearSet L s α p then ((p i).val + α) / s else (p i).val / s) ≠
        (if i ∈ nearSet L s α q then ((q i).val + α) / s else (q i).val / s) := by
      by_contra h
      push Not at h
      exact hne (Prod.ext hI (funext h))
    obtain ⟨i, hi⟩ := hv
    refine le_gridDist_of_coord i ?_
    by_cases hiI : i ∈ nearSet L s α p
    · have hiI' : i ∈ nearSet L s α q := hI ▸ hiI
      simp only [hiI, hiI', ite_true] at hi
      obtain ⟨g, hg, hgs, hpg⟩ := mem_nearSet.mp hiI
      obtain ⟨g', hg', hgs', hqg'⟩ := mem_nearSet.mp hiI'
      rw [add_div_eq_of_near hgs hpg (by omega), add_div_eq_of_near hgs' hqg' (by omega)] at hi
      have hgg : g ≠ g' := fun h => hi (by rw [h])
      have := sep_of_mod hgs hgs' hgg
      unfold ad at hpg hqg' ⊢
      omega
    · have hiI' : i ∉ nearSet L s α q := hI ▸ hiI
      simp only [hiI, hiI', ite_false] at hi
      have hpβ : i ∉ nearSet L s β p := epq ▸ hiI
      have hqβ : i ∉ nearSet L s β q := eq' ▸ hiI'
      rcases Nat.lt_or_gt_of_ne hi with h | h
      · have e1 := Nat.lt_div_mul_add (a := (p i).val) (by omega : 0 < s)
        have e2 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
        have e3 := Nat.div_mul_le_self (q i).val s
        have m1 := lt_ad_of_notMem_nearSet hpβ (g := ((p i).val / s + 1) * s)
          (by rw [Nat.succ_eq_add_one] at e2; omega) (Nat.mul_mod_left _ _)
        have m2 := lt_ad_of_notMem_nearSet hqβ (g := ((p i).val / s + 1) * s)
          (by rw [Nat.succ_eq_add_one] at e2; omega) (Nat.mul_mod_left _ _)
        rw [Nat.succ_eq_add_one] at e2
        rw [add_mul, one_mul] at m1 m2 e2
        unfold ad at m1 m2 ⊢
        omega
      · have e1 := Nat.lt_div_mul_add (a := (q i).val) (by omega : 0 < s)
        have e2 := Nat.mul_le_mul_right s (Nat.succ_le_of_lt h)
        have e3 := Nat.div_mul_le_self (p i).val s
        have m1 := lt_ad_of_notMem_nearSet hqβ (g := ((q i).val / s + 1) * s)
          (by rw [Nat.succ_eq_add_one] at e2; omega) (Nat.mul_mod_left _ _)
        have m2 := lt_ad_of_notMem_nearSet hpβ (g := ((q i).val / s + 1) * s)
          (by rw [Nat.succ_eq_add_one] at e2; omega) (Nat.mul_mod_left _ _)
        rw [Nat.succ_eq_add_one] at e2
        rw [add_mul, one_mul] at m1 m2 e2
        unfold ad at m1 m2 ⊢
        omega
  · -- different near coordinates: some coordinate is near for one point and far for the other
    have key : ∀ (u v : Fin D → Fin L), nearSet L s α v = nearSet L s β v →
        ¬ nearSet L s α u ⊆ nearSet L s α v → r ≤ gridDist u v := by
      intro u v hv huv
      obtain ⟨i, hiu, hiv⟩ := Finset.not_subset.mp huv
      obtain ⟨g, hg, hgs, hug⟩ := mem_nearSet.mp hiu
      have m := lt_ad_of_notMem_nearSet (hv ▸ hiv) hg hgs
      refine le_gridDist_of_coord i ?_
      have := ad_triangle (v i).val (u i).val g
      rw [ad_comm (v i).val (u i).val] at this
      omega
    by_cases hsub : nearSet L s α p ⊆ nearSet L s α q
    · have hsub' : ¬ nearSet L s α q ⊆ nearSet L s α p := fun h =>
        hI (Finset.Subset.antisymm hsub h)
      rw [gridDist_comm]
      exact key q p epq hsub'
    · exact key p q eq' hsub

/-- **A region is correctable**: it is a union of `r`-separated pieces, each inside a cube of
side `s`. -/
theorem correctsErasure_region (hD : 1 ≤ D) {d T : ℕ} {S : StabCode (Fin D → Fin L)}
    (hloc : LocalCode.IsLocal gridDist r S) (hd : S.DistGE d)
    (hTr : 2 * D * r * (2 * T * r) ^ (D - 1) < d) (hsT : s ≤ 2 * T * r) :
    S.CorrectsErasure (region L s k α β) := by
  set R := region (D := D) L s k α β
  set F : Finset (Fin D) × (Fin D → ℕ) → Finset (Fin D → Fin L) := fun j =>
    R.filter fun p => idx L s α p = j
  have hsub : R ⊆ (R.image (idx L s α)).biUnion F := fun p hp =>
    Finset.mem_biUnion.mpr ⟨_, Finset.mem_image_of_mem _ hp, Finset.mem_filter.mpr ⟨hp, rfl⟩⟩
  refine correctsErasure_of_subset hsub
    (correctsErasure_biUnion_of_separated gridDist_self hloc hr _ F (fun j _ => ?_) ?_)
  · refine correctsErasure_of_subset_cube hD hloc hd hTr
      (fun i => if i ∈ j.1 then j.2 i * s - α else j.2 i * s) s hsT fun p hp i => ?_
    obtain ⟨-, rfl⟩ := Finset.mem_filter.mp hp
    simp only [idx]
    by_cases hi : i ∈ nearSet L s α p
    · simp only [hi, ite_true]
      obtain ⟨g, -, hgs, hpg⟩ := mem_nearSet.mp hi
      rw [add_div_eq_of_near hgs hpg (by omega), mul_div_eq_of_mod hgs]
      unfold ad at hpg
      omega
    · simp only [hi, ite_false]
      have e1 := Nat.lt_div_mul_add (a := (p i).val) (by omega : 0 < s)
      have e2 := Nat.div_mul_le_self (p i).val s
      omega
  · intro j _ j' _ hjj p hp q hq
    obtain ⟨hpR, rfl⟩ := Finset.mem_filter.mp hp
    obtain ⟨hqR, rfl⟩ := Finset.mem_filter.mp hq
    exact le_gridDist_of_idx_ne hr hαβ hs hpR hqR hjj

end Region

/-! ### The core region -/

theorem mem_coreBall {ι : Type*} [Fintype ι] [DecidableEq ι] {dist : ι → ι → ℕ} :
    ∀ (As : List (Finset ι)) (ρ : ℕ) (T : Finset ι) (p : ι), p ∈ coreBall dist ρ As T →
      p ∈ T ∧ ∀ (m : ℕ) (hm : m < As.length),
        p ∈ ball dist (2 ^ m * ρ) (Finset.univ \ As[m])
  | [], _, _, _, hp => ⟨hp, fun m hm => absurd hm (Nat.not_lt_zero m)⟩
  | A :: As, ρ, T, p, hp => by
    obtain ⟨hT, hrest⟩ := mem_coreBall As (2 * ρ) _ p hp
    obtain ⟨hT', hA⟩ := Finset.mem_inter.mp hT
    refine ⟨hT', fun m hm => ?_⟩
    rcases m with _ | m
    · simpa using hA
    · have := hrest m (by simpa using hm)
      rw [pow_succ, mul_assoc, mul_comm 2 ρ] at *
      simpa [mul_comm, mul_assoc, mul_left_comm] using this

/-- The regions `A_j` of the decomposition, for `j < D`. -/
def regions (D L s h r : ℕ) : List (Finset (Fin D → Fin L)) :=
  (List.range D).map fun j => region L s j ((2 * j + 1) * h) ((2 * j + 1) * h + r)

theorem length_regions (D L s h r : ℕ) : (regions D L s h r).length = D := by
  simp [regions]

/-- **The covering inclusion.** With `h ≥ r + 2^D ρ`, the core region of the iterated
Bravyi–König argument lies in the neighbourhood of the corners. -/
theorem coreBall_subset {s h r ρ : ℕ} (hh : r + 2 ^ D * ρ ≤ h) :
    coreBall gridDist ρ (regions D L s h r) Finset.univ ⊆
      region L s D (2 * D * h) (2 * D * h + r) := by
  intro p hp
  obtain ⟨-, hball⟩ := mem_coreBall _ ρ _ p hp
  have inv : ∀ j ≤ D, j ≤ (nearSet L s (2 * j * h) p).card := by
    intro j
    induction j with
    | zero => intro _; exact Nat.zero_le _
    | succ j ih =>
      intro hj
      have ihj := ih (by omega)
      have hm : j < (regions D L s h r).length := by rw [length_regions]; omega
      obtain ⟨q, hq, hpq⟩ := mem_ball.mp (hball j hm)
      have hreg : (regions D L s h r)[j] =
          region L s j ((2 * j + 1) * h) ((2 * j + 1) * h + r) := by
        simp [regions]
      rw [hreg, Finset.mem_sdiff, mem_region] at hq
      have hpow : 2 ^ j * ρ ≤ 2 ^ D * ρ :=
        Nat.mul_le_mul_right ρ (Nat.pow_le_pow_right (by norm_num) (by omega))
      have hqp : gridDist q p ≤ 2 ^ j * ρ := by rw [gridDist_comm]; exact hpq
      -- `q` is near at least `j` families at threshold `(2j+1) h`
      have h1 : j ≤ (nearSet L s ((2 * j + 1) * h) q).card := by
        refine ihj.trans (Finset.card_le_card ?_)
        refine (nearSet_of_gridDist hqp).trans (nearSet_mono ?_ q)
        nlinarith
      have h2 : j + 1 ≤ (nearSet L s ((2 * j + 1) * h + r) q).card := by
        by_contra hc
        exact hq.2 ⟨h1, by omega⟩
      refine h2.trans (Finset.card_le_card ?_)
      refine (nearSet_of_gridDist hpq).trans (nearSet_mono ?_ p)
      nlinarith
  rw [mem_region]
  exact ⟨by simpa [mul_assoc] using inv D le_rfl, card_nearSet_le _ _ _⟩

/-! ### The theorem -/

/-- The side of the cubes of the decomposition. -/
def side (D r ρ : ℕ) : ℕ := 4 * D * (r + 2 ^ D * ρ) + 3 * r + 1

variable {S : StabCode (Fin D → Fin L)} {r d : ℕ}

/-- **Bravyi–König in `D` dimensions.** On a `D`-dimensional range-`r` local stabilizer code of
distance at least `d`, every logical unitary that spreads operators by at most `ρ` in the
`ℓ^∞` distance is at level `D` of the logical hierarchy, provided
`2 D r (2 s r)^(D - 1) < d` with `s = 4 D (r + 2^D ρ) + 3 r + 1`. -/
theorem logicalLevel_of_isLocal (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {ρ : ℕ}
    (hdρ : 2 * D * r * (2 * side D r ρ * r) ^ (D - 1) < d) {U : Op (Fin D → Fin L)}
    (hUl : IsLogical S.codeSpace U) (hU : IsLocal U (ball gridDist ρ)) :
    LogicalLevel S.codeSpace (logicalPaulis S) D U := by
  set h := r + 2 ^ D * ρ
  set s := side D r ρ
  have hsT : s ≤ 2 * s * r := by
    have := Nat.mul_le_mul_left (2 * s) hr
    omega
  have hs2 : 2 * (2 * D * h + r) + r < s := by
    have e : 4 * D * (r + 2 ^ D * ρ) = 2 * (2 * D * h) := by simp only [h]; ring
    simp only [s, side]
    omega
  have hs1 : ∀ j, j < D → 2 * ((2 * j + 1) * h + r) + r < s := by
    intro j hj
    have : (2 * j + 1) * h ≤ 2 * D * h := Nat.mul_le_mul_right h (by omega)
    omega
  have hAs : ∀ A ∈ regions D L s h r, S.CorrectsErasure A := by
    intro A hA
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hA
    rw [List.mem_range] at hj
    exact correctsErasure_region hr le_rfl (hs1 j hj) hD hloc hd hdρ hsT
  have hcore : S.CorrectsErasure (core (ball gridDist ρ) (regions D L s h r) Finset.univ) :=
    correctsErasure_of_subset
      ((core_subset_coreBall isDist_gridDist _ _ ρ _ _ (fun _ => subset_rfl) subset_rfl).trans
        (coreBall_subset le_rfl))
      (correctsErasure_region hr le_rfl hs2 hD hloc hd hdρ hsT)
  have := logicalLevel_of_correctsErasure_list hUl hU (ball_monotone ρ) _ hAs hcore
  rwa [length_regions] at this

/-- **Bravyi–König for constant-depth circuits in `D` dimensions.** A logical gate implemented by
a circuit of `t` layers of gates of diameter at most `r'` on a `D`-dimensional range-`r` local
stabilizer code is at level `D` of the logical hierarchy when
`2 D r (2 s r)^(D - 1) < d` with `s = 4 D (r + 2^D t r') + 3 r + 1`. -/
theorem logicalLevel_of_circuit (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {r' : ℕ} {Ls : List (List (Gate (Fin D → Fin L)))}
    (hLs : ∀ l ∈ Ls, IsLayer l ∧ HasDiam gridDist r' l)
    (hdρ : 2 * D * r * (2 * side D r (Ls.length * r') * r) ^ (D - 1) < d)
    (hUl : IsLogical S.codeSpace (circuitMat Ls)) :
    LogicalLevel S.codeSpace (logicalPaulis S) D (circuitMat Ls) :=
  logicalLevel_of_isLocal hD hloc hr hd hdρ hUl (isLocal_circuitMat isDist_gridDist hLs)

variable {lam : Type*} [Fintype lam] [DecidableEq lam]

/-- **On the encoded qubits.** The logical action of such a gate lies in the `D`-th level of the
Clifford hierarchy of the encoded qubits. -/
theorem logicalU_mem_hierarchy (hD : 1 ≤ D) (hloc : LocalCode.IsLocal gridDist r S)
    (hr : 1 ≤ r) (hd : S.DistGE d) {ρ : ℕ}
    (hdρ : 2 * D * r * (2 * side D r ρ * r) ^ (D - 1) < d) (Lf : S.LogicalFrame lam)
    (z : Lf.ZeroState) {U : Op (Fin D → Fin L)} (hUl : IsLogical S.codeSpace U)
    (hU : IsLocal U (ball gridDist ρ)) :
    logicalU (Lf.encoder z) hUl ∈ Clifford.hierarchy lam D :=
  (logicalLevel_iff_mem_hierarchy_encoder Lf z D hUl).1
    (logicalLevel_of_isLocal hD hloc hr hd hdρ hUl hU)

/-- **No universality.** With at least one encoded qubit, the logical actions of the logical
gates implemented by unitaries spreading operators by at most `ρ` are not dense in the logical
unitary group. -/
theorem not_dense_logicalActions [Nonempty lam] (hD : 1 ≤ D)
    (hloc : LocalCode.IsLocal gridDist r S) (hr : 1 ≤ r) (hd : S.DistGE d) {ρ : ℕ}
    (hdρ : 2 * D * r * (2 * side D r ρ * r) ^ (D - 1) < d) (Lf : S.LogicalFrame lam)
    (z : Lf.ZeroState) : ¬ Dense (logicalActions Lf z (ball gridDist ρ)) := by
  intro hdense
  refine Clifford.hierarchy_not_dense D (hdense.mono ?_)
  rintro _ ⟨_, hUl, hU, rfl⟩
  exact logicalU_mem_hierarchy hD hloc hr hd hdρ Lf z hUl hU

end GridD

end BravyiKoenig
