/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.BPT.TopologicalGatesLattice

/-!
# Bravyi–König, Theorem 1 and Corollary 1, on the torus `(ℤ/L)^D`

The qubits `V` sit at the sites of the torus `(ℤ/L)^D` through a position map
`pos : V → (Fin D → Fin L)` with at most `μ` qubits at each site (for the toric code the qubits
are the edges, two at each vertex). Distances are cyclic in every coordinate (`CycLe`, `CycLt`):
the generators of the stabilizer have range `w` (`IsCycLocal`), and the gates act along a graph
whose edges join qubits at cyclic distance at most one.

**The partition.** It is the cubical colouring of
`FTQCLean/Stabilizer/BPT/TopologicalGatesLattice.lean` (cells of length `p = (2D+3) g`,
`g = 2R + w`, colour `m` with offset `m g`), read on the cycle: the last cell, which may be
shorter, is merged with the first (`cycPiece`). Pieces of one colour are then at cyclic distance
at least `g` also across the wrap-around (`not_cycLt_of_cycPiece_ne`), and the `R`-neighbourhood
of a piece lies in a box of side at most `2p + 2R` (`mem_cycWindow`, `card_cycWindow_le`). Each
thickened piece is correctable because it has fewer qubits than the distance, and the Union
Lemma glues the pieces of one colour.

**The theorem.** With these regions, `BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_stabCode`
gives Theorem 1 (`BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_torus`) and
`BravyiKoenig.closure_protectedGates_subset_hierarchy` gives Corollary 1
(`BravyiKoenig.closure_protectedGates_subset_hierarchy_torus`) under the single size condition
`μ (2 (2D+3)(2R+w) + 2R)^D < d`, `R = 2^{D-1} ρ`: this is the source's `(hr + ξ)^D ≪ d`. Open
boundaries are a special case, since grid distances bound cyclic distances; the open-grid
theorems of `TopologicalGatesLattice.lean`, with their weaker size condition, are unchanged.

Source: S. Bravyi, R. König, *Classification of topologically protected gates for local
stabilizer codes*, Phys. Rev. Lett. 110, 170503 (2013), arXiv:1206.1609v1, Theorem 1, its proof
(the partition into `D + 1` correctable regions), Corollary 1, and the toric-code example.

## Main definitions

* `BravyiKoenig.CycLe`, `BravyiKoenig.CycLt`: cyclic distance on `ℤ/L`.
* `BravyiKoenig.IsCycLocal`: generators of range `w` on the torus.
* `BravyiKoenig.cycPiece`, `BravyiKoenig.cycColour`, `BravyiKoenig.cycThicken`.

## Main statements

* `BravyiKoenig.isCorrectable_cycThicken_cycColour`
* `BravyiKoenig.mem_hierarchy_of_isLocalityPreserving_torus`: Theorem 1.
* `BravyiKoenig.closure_protectedGates_subset_hierarchy_torus`: Corollary 1.
-/

namespace BravyiKoenig

/-- For `x, y < L`, the cyclic distance of `x` and `y` in `ℤ/L` is at most `r`: either
`|x - y| ≤ r` or `L - |x - y| ≤ r` (Bravyi–König, arXiv:1206.1609, Theorem 1 for codes on a
torus: the distance on the periodic lattice). -/
def CycLe (L r x y : ℕ) : Prop :=
  (x ≤ y + r ∧ y ≤ x + r) ∨ x + L ≤ y + r ∨ y + L ≤ x + r
/-- For `x, y < L`, the cyclic distance of `x` and `y` in `ℤ/L` is less than `r`
(Bravyi–König, arXiv:1206.1609: generators of range `r` on the periodic lattice). -/
def CycLt (L r x y : ℕ) : Prop := (x < y + r ∧ y < x + r) ∨ x + L < y + r ∨ y + L < x + r
/-- `CycLe` is decidable. -/
instance (L r x y : ℕ) : Decidable (CycLe L r x y) := by unfold CycLe; infer_instance

/-- The piece of the coordinate value `x` for the colour with offset `c` and cells of length
`p` on the cycle `ℤ/L`: its cell index `(x + c) / p`, except that the last cell is merged with
the first, so that pieces do not meet across the wrap-around
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
def cycPiece (L p c x : ℕ) : ℕ := if (x + c) / p = (L - 1 + c) / p then 0 else (x + c) / p

/-- The triangle inequality for the cyclic distance. -/
theorem cycLe_trans {L a b x y z : ℕ} (hx : x < L) (hy : y < L) (hz : z < L)
    (h1 : CycLe L a x y) (h2 : CycLe L b y z) : CycLe L (a + b) x z := by
  unfold CycLe at *; omega

/-- Points at cyclic distance at least `2R + w`, each moved by at most `R`, stay at cyclic
distance at least `w`
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
theorem not_cycLt_of_far {L R w x y x' y' : ℕ} (hx : x < L) (hy : y < L) (hx' : x' < L)
    (hy' : y' < L) (h : ¬CycLt L (2 * R + w) x y) (h1 : CycLe L R x x') (h2 : CycLe L R y y') :
    ¬CycLt L w x' y' := by
  unfold CycLe CycLt at *; omega

/-- **Pieces of one colour are separated on the cycle.** Two coordinate values good for the
offset `c` that lie in different pieces (`cycPiece`) are at cyclic distance at least `g`, also
across the wrap-around
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
theorem not_cycLt_of_cycPiece_ne {L p g c x y : ℕ} (hp : 2 * c + 2 * g ≤ p) (hg : 0 < g)
    (hx : x < L) (hy : y < L) (gx : IsGoodCoord p g c x) (gy : IsGoodCoord p g c y)
    (hne : cycPiece L p c x ≠ cycPiece L p c y) : ¬CycLt L g x y := by
  unfold cycPiece at hne
  unfold IsGoodCoord at gx gy
  unfold CycLt
  have hp0 : 0 < p := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := div_pair_facts p (x + c) (y + c) hp0
  obtain ⟨-, -, k3, k4, k5, k6⟩ := div_pair_facts p (x + c) (L - 1 + c) hp0
  obtain ⟨-, -, -, -, m5, m6⟩ := div_pair_facts p (y + c) (L - 1 + c) hp0
  obtain ⟨-, -, -, -, z5, -⟩ := div_pair_facts p 0 (x + c) hp0
  obtain ⟨-, -, -, -, w5, -⟩ := div_pair_facts p 0 (y + c) hp0
  have ha : (x + c) / p ≤ (L - 1 + c) / p := Nat.div_le_div_right (by omega)
  have hb : (y + c) / p ≤ (L - 1 + c) / p := Nat.div_le_div_right (by omega)
  simp only [Nat.zero_div, mul_zero] at z5 w5
  generalize (x + c) / p = A at *
  generalize (y + c) / p = B at *
  generalize (L - 1 + c) / p = N at *
  split_ifs at hne <;> omega

/-- A window of coordinate values containing the `R`-neighbourhood of the piece `k`: for the
merged piece `0`, the values below `p + R` and those from the last cell on; otherwise the cell
`k` widened by `R` on both sides
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
def cycWindow (L p c R k : ℕ) : Finset ℕ :=
  if k = 0 then Finset.range (p + R) ∪ Finset.Ico (p * ((L - 1 + c) / p) - c - R) L
  else Finset.Ico (p * k - c - R) (p * k + p - c + R)

/-- A window has at most `2p + 2R` values. -/
theorem card_cycWindow_le {L p c R k : ℕ} (hp : 0 < p) (hR : R ≤ p) :
    (cycWindow L p c R k).card ≤ 2 * p + 2 * R := by
  unfold cycWindow
  split_ifs
  · refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_range, Nat.card_Ico]
    obtain ⟨h1, h2, -, -, -, -⟩ := div_pair_facts p (L - 1 + c) 0 hp
    generalize (L - 1 + c) / p = N at *
    omega
  · rw [Nat.card_Ico]
    omega

/-- The `R`-neighbourhood on the cycle of a good value lies in the window of its piece, when
`R` is smaller than the gap `g`
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
theorem mem_cycWindow {L p g c R x v : ℕ} (hp : 2 * c + 2 * g ≤ p) (hRg : R < g) (hx : x < L)
    (hv : v < L) (gx : IsGoodCoord p g c x) (h : CycLe L R x v) :
    v ∈ cycWindow L p c R (cycPiece L p c x) := by
  unfold cycPiece cycWindow
  unfold IsGoodCoord at gx
  unfold CycLe at h
  have hp0 : 0 < p := by omega
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := div_pair_facts p (x + c) (L - 1 + c) hp0
  obtain ⟨-, -, -, -, z5, -⟩ := div_pair_facts p 0 (x + c) hp0
  have ha : (x + c) / p ≤ (L - 1 + c) / p := Nat.div_le_div_right (by omega)
  simp only [Nat.zero_div, mul_zero] at z5
  generalize (x + c) / p = A at *
  generalize (L - 1 + c) / p = N at *
  by_cases e1 : A = N
  · subst e1
    rw [ite_eq_left rfl, ite_eq_left rfl, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
    generalize p * A = PA at *
    omega
  · rw [ite_eq_right e1]
    by_cases e2 : A = 0
    · subst e2
      rw [ite_eq_left rfl, Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
      simp only [mul_zero, zero_add] at h1 h5
      generalize p * N = PN at *
      omega
    · rw [ite_eq_right e2, Finset.mem_Ico]
      generalize p * N = PN at *
      generalize p * A = PA at *
      omega

/-- The piece index of a value below `L` is below `L + c`. -/
theorem cycPiece_lt {L p c x : ℕ} (hx : x < L) : cycPiece L p c x < L + c := by
  unfold cycPiece
  have := Nat.div_le_self (x + c) p
  split_ifs <;> omega

/-- The cyclic distance bound can be enlarged. -/
theorem cycLe_mono {L a b x y : ℕ} (h : CycLe L a x y) (hab : a ≤ b) : CycLe L b x y := by
  unfold CycLe at *; omega

open Matrix Pauli Clifford ManyBody StabCode

variable {D L : ℕ} {V : Type*}

/-- The generators `G` of a stabilizer on qubits `V` placed at the sites of the torus
`(ℤ/L)^D` by `pos` are **local with range `w`**: any two qubits in the support of a generator
are at cyclic distance less than `w` in every coordinate (Bravyi–König, arXiv:1206.1609: a
topological stabilizer code, generators of bounded diameter, here with periodic boundary
conditions). -/
def IsCycLocal [Fintype V] {κ : Type*} (pos : V → Fin D → Fin L) (G : κ → Pauli V)
    (w : ℕ) : Prop :=
  ∀ a, ∀ u ∈ (G a).support, ∀ v ∈ (G a).support, ∀ i, CycLt L w (pos u i) (pos v i)

/-- The qubits of the colour with offset `c`: every coordinate of their position is good
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
def cycColour [Fintype V] (pos : V → Fin D → Fin L) (p g c : ℕ) : Finset V :=
  Finset.univ.filter fun v => ∀ i, IsGoodCoord p g c (pos v i)

/-- The neighbourhood of radius `R` of a set of qubits in the cyclic `ℓ^∞`-distance of their
positions
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
def cycThicken [Fintype V] (pos : V → Fin D → Fin L) (R : ℕ) (A : Finset V) : Finset V :=
  Finset.univ.filter fun v' => ∃ v ∈ A, ∀ i, CycLe L R (pos v i) (pos v' i)

/-- **The `D + 1` colours cover the qubits** (`exists_mem_colourRegion` applied to the
position)
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
theorem exists_mem_cycColour [Fintype V] (pos : V → Fin D → Fin L) {p g : ℕ} (hg : 0 < g)
    (hp : (2 * D + 2) * g ≤ p) (v : V) : ∃ m ≤ D, v ∈ cycColour pos p g (m * g) := by
  obtain ⟨m, hm, h⟩ := exists_mem_colourRegion (L := L) hg hp (pos v)
  exact ⟨m, hm, by simpa [cycColour, colourRegion] using h⟩

/-- If adjacent qubits have positions at cyclic distance at most one in every coordinate, the
ends of a walk are at cyclic distance at most its length. -/
theorem walk_cycLe {pos : V → Fin D → Fin L} {Γ : SimpleGraph V}
    (hΓ : ∀ u v, Γ.Adj u v → ∀ i, CycLe L 1 (pos u i) (pos v i))
    {x y : V} (q : Γ.Walk x y) (i : Fin D) : CycLe L q.length (pos x i) (pos y i) := by
  induction q with
  | nil => unfold CycLe; omega
  | cons h q ih =>
    rw [SimpleGraph.Walk.length_cons, add_comm]
    exact cycLe_trans (pos _ i).isLt (pos _ i).isLt (pos _ i).isLt (hΓ _ _ h i) ih

/-- A graph neighbourhood of radius `R` lies in the cyclic neighbourhood of radius `R` when
adjacent qubits have positions at cyclic distance at most one. -/
theorem graphNeighborhood_subset_cycThicken [Fintype V] [DecidableEq V]
    {pos : V → Fin D → Fin L} {Γ : SimpleGraph V}
    (hΓ : ∀ u v, Γ.Adj u v → ∀ i, CycLe L 1 (pos u i) (pos v i)) (A : Finset V) (R : ℕ) :
    graphNeighborhood Γ A R ⊆ cycThicken pos R A := by
  intro v hv
  obtain ⟨u, hu, q, hq⟩ := mem_graphNeighborhood_iff_exists_walk.1 hv
  simp only [cycThicken, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨u, hu, fun i => cycLe_mono (walk_cycLe hΓ q i) hq⟩

/-- If at most `μ` qubits sit at each site, at most `μ |A|` qubits sit in a set `A` of sites. -/
theorem card_filter_pos_mem_le [Fintype V] (pos : V → Fin D → Fin L) {μ : ℕ}
    (hμ : ∀ x, (Finset.univ.filter fun v => pos v = x).card ≤ μ)
    (A : Finset (Fin D → Fin L)) :
    (Finset.univ.filter fun v => pos v ∈ A).card ≤ μ * A.card := by
  refine Finset.card_le_mul_card_image_of_maps_to (f := pos) (fun v hv => ?_) μ
    (fun x _ => (Finset.card_le_card fun v hv => ?_).trans (hμ x))
  · simpa using hv
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact hv.2

/-- **Correctability of a thickened colour class on the torus** (Bravyi–König,
arXiv:1206.1609, proof of Theorem 1: each region of the partition, thickened by `R`, is a union
of well-separated chunks, correctable by the Union Lemma). The `R`-neighbourhood of a colour
class splits into the neighbourhoods of its pieces; two of them are at cyclic distance at least
`w`, so no generator of range `w` meets both, and each has at most `μ (2p + 2R)^D` qubits, fewer
than the distance `d`. -/
theorem isCorrectable_cycThicken_cycColour [Fintype V] [DecidableEq V] {α : Type*}
    {pos : V → Fin D → Fin L} {μ : ℕ}
    (hμ : ∀ x, (Finset.univ.filter fun v => pos v = x).card ≤ μ) {S : StabCode V}
    {Gs : α → Pauli V} (hGs : S.IsGeneratedBy Gs) {w d : ℕ} (hloc : IsCycLocal pos Gs w)
    (hw : 0 < w) (hd : S.DistGE d) {p c R : ℕ} (hp : 2 * c + 2 * (2 * R + w) ≤ p)
    (hsize : μ * (2 * p + 2 * R) ^ D < d) :
    S.IsCorrectable (cycThicken pos R (cycColour pos p (2 * R + w) c) : Set V) := by
  classical
  set g := 2 * R + w with hgdef
  let piece : (Fin D → ℕ) → Finset V := fun n =>
    Finset.univ.filter fun v' => ∃ v ∈ cycColour pos p g c,
      (∀ i, cycPiece L p c (pos v i) = n i) ∧ ∀ i, CycLe L R (pos v i) (pos v' i)
  refine (isCorrectable_biUnion hGs (Fintype.piFinset fun _ => Finset.range (L + c))
    (M := fun n => (piece n : Set V)) (fun n _ => ?_) (fun a n _ n' _ h h' => ?_)).mono ?_
  · refine isCorrectable_of_subset_of_card_lt hd
      (Finset.univ.filter fun v => pos v ∈ (Finset.univ.filter fun u : Fin D → Fin L =>
        ∀ i, (u i : ℕ) ∈ cycWindow L p c R (n i))) (fun v' hv' => ?_) ?_
    · simp only [piece, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hv'
      obtain ⟨v, hv, hkey, hclose⟩ := hv'
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq,
        Finset.mem_filter]
      intro i
      rw [← hkey i]
      exact mem_cycWindow (g := g) (by omega) (by omega) (pos v i).isLt (pos v' i).isLt
        ((Finset.mem_filter.1 hv).2 i) (hclose i)
    · refine lt_of_le_of_lt ((card_filter_pos_mem_le pos hμ _).trans
        (Nat.mul_le_mul_left _ ((card_filter_forall_mem_le _).trans ?_))) hsize
      refine (Finset.prod_le_pow_card _ _ _ fun i _ => card_cycWindow_le (by omega)
        (by omega)).trans ?_
      simp
  · by_contra hne
    obtain ⟨u, hu, hut⟩ := h
    obtain ⟨u', hu', hut'⟩ := h'
    simp only [piece, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hut hut'
    obtain ⟨v, hv, hkey, hclose⟩ := hut
    obtain ⟨v', hv', hkey', hclose'⟩ := hut'
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
    have hsep := not_cycLt_of_cycPiece_ne (L := L) (g := g) (by omega) (by omega)
      (pos v i).isLt (pos v' i).isLt ((Finset.mem_filter.1 hv).2 i)
      ((Finset.mem_filter.1 hv').2 i) (by rw [hkey i, hkey' i]; exact hi)
    exact not_cycLt_of_far (pos v i).isLt (pos v' i).isLt (pos u i).isLt (pos u' i).isLt
      hsep (hclose i) (hclose' i) (hloc a u hu u' hu' i)
  · intro v' hv'
    simp only [cycThicken, Finset.coe_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq] at hv'
    obtain ⟨v, hv, hclose⟩ := hv'
    simp only [Set.mem_iUnion, Fintype.mem_piFinset, Finset.mem_range, piece,
      Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq]
    exact ⟨fun i => cycPiece L p c (pos v i), fun i => cycPiece_lt (pos v i).isLt, v, hv,
      fun i => rfl, hclose⟩

/-- The thickened colour classes `0, …, D` of the partition with `R`, `w` and cells of length
`(2D+3)(2R+w)` are correctable
(Bravyi–König, arXiv:1206.1609, proof of Theorem 1, the partition, on the torus). -/
theorem isCorrectable_graphNeighborhood_cycColour [Fintype V] [DecidableEq V] {α : Type*}
    {pos : V → Fin D → Fin L} {μ : ℕ}
    (hμ : ∀ x, (Finset.univ.filter fun v => pos v = x).card ≤ μ) {S : StabCode V}
    {Gs : α → Pauli V} (hGs : S.IsGeneratedBy Gs) {w d : ℕ} (hloc : IsCycLocal pos Gs w)
    (hw : 0 < w) (hd : S.DistGE d) {Γ : SimpleGraph V}
    (hΓ : ∀ u v, Γ.Adj u v → ∀ i, CycLe L 1 (pos u i) (pos v i)) {R : ℕ}
    (hsize : μ * (2 * ((2 * D + 3) * (2 * R + w)) + 2 * R) ^ D < d) {m : ℕ} (hm : m ≤ D) :
    S.IsCorrectable (graphNeighborhood Γ
      (cycColour pos ((2 * D + 3) * (2 * R + w)) (2 * R + w) (m * (2 * R + w))) R : Set V) := by
  refine (isCorrectable_cycThicken_cycColour hμ hGs hloc hw hd ?_ hsize).mono
    (Finset.coe_subset.2 (graphNeighborhood_subset_cycThicken hΓ _ R))
  have := Nat.mul_le_mul_right (2 * R + w) (show 2 * m + 2 ≤ 2 * D + 3 by omega)
  calc 2 * (m * (2 * R + w)) + 2 * (2 * R + w) = (2 * m + 2) * (2 * R + w) := by ring
    _ ≤ (2 * D + 3) * (2 * R + w) := this

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- **Bravyi–König, Theorem 1, for local stabilizer codes on the torus `(ℤ/L)^D`.** Let the
qubits `V` sit at the sites of `(ℤ/L)^D` through `pos`, at most `μ` of them at each site. Let
`S₁`, `S₂` be stabilizer codes on `V`, `D ≥ 1`, generated by Pauli operators of range `w ≥ 1` in
the cyclic distance (`IsCycLocal`), of distance at least `d`, with logical frames of the same
logical qubits `κ` and encoders `J₁`, `J₂`. Let `U` be a unitary with `U Π₁ U† = Π₂`, locality
preserving with radius `ρ` for a graph whose edges join qubits at cyclic distance at most one
in every coordinate. Then `J₂† U J₁` lies in the level `D` of the Clifford hierarchy, provided,
with `R = 2^{D-1} ρ`, `μ (2 (2D+3)(2R+w) + 2R)^D < d`.

The open grid `[L]^D` is a special case: distances on the grid bound the cyclic ones from
above (`cycLt_of_lt`, `cycLe_of_le`), so open-boundary codes satisfy the hypotheses too. The
size condition is the source's `(h r + ξ)^D ≪ d` with explicit constants.

**Local fix (asymptotic condition made explicit):** the source requires `ξ, h r ≪ d^{1/D}`;
here this is the explicit condition on `d` above
(`docs/paper-gaps/bravyi_koenig_topological_gates.tex`). -/
theorem mem_hierarchy_of_isLocalityPreserving_torus [Fintype V] [DecidableEq V] {α β : Type*}
    (pos : V → Fin D → Fin L) {μ : ℕ}
    (hμ : ∀ x, (Finset.univ.filter fun v => pos v = x).card ≤ μ) {S₁ S₂ : StabCode V}
    {G₁ : α → Pauli V} {G₂ : β → Pauli V} (hG₁ : S₁.IsGeneratedBy G₁)
    (hG₂ : S₂.IsGeneratedBy G₂) {w d : ℕ} (hloc₁ : IsCycLocal pos G₁ w)
    (hloc₂ : IsCycLocal pos G₂ w) (hw : 0 < w) (hd₁ : S₁.DistGE d) (hd₂ : S₂.DistGE d)
    (L₁ : S₁.LogicalFrame κ) (L₂ : S₂.LogicalFrame κ) (z₁ : L₁.ZeroState) (z₂ : L₂.ZeroState)
    {Γ : SimpleGraph V} (hΓ : ∀ u v, Γ.Adj u v → ∀ i, CycLe L 1 (pos u i) (pos v i))
    {U : Matrix (V → F2) (V → F2) ℂ} (hU : U ∈ Matrix.unitaryGroup (V → F2) ℂ)
    (hmor : U * S₁.projector * Uᴴ = S₂.projector) {ρ : ℕ} (hloc : IsLocalityPreserving Γ U ρ)
    (hD : 1 ≤ D)
    (hsize : μ * (2 * ((2 * D + 3) * (2 * (2 ^ (D - 1) * ρ) + w)) + 2 * (2 ^ (D - 1) * ρ)) ^ D
      < d) :
    (⟨(L₂.encoderMatrix z₂)ᴴ * U * L₁.encoderMatrix z₁,
        logical_mem_unitaryGroup (L₁.conjTranspose_encoderMatrix_mul_self z₁)
          (L₂.conjTranspose_encoderMatrix_mul_self z₂) hU
          (by rw [← L₁.projector_eq z₁, ← L₂.projector_eq z₂]; exact hmor)⟩ :
      Matrix.unitaryGroup (κ → F2) ℂ) ∈ hierarchy κ D := by
  set R := 2 ^ (D - 1) * ρ with hRdef
  set g := 2 * R + w with hgdef
  set p := (2 * D + 3) * g with hpdef
  refine mem_hierarchy_of_isLocalityPreserving_stabCode L₁ L₂ z₁ z₂ hU hmor hloc hD
    (fun j => cycColour pos p g (j * g)) (cycColour pos p g (D * g)) (fun v => ?_) le_rfl
    (isCorrectable_graphNeighborhood_cycColour hμ hG₁ hloc₁ hw hd₁ hΓ hsize (by omega))
    (fun j hj => isCorrectable_graphNeighborhood_cycColour hμ hG₂ hloc₂ hw hd₂ hΓ hsize hj.le)
    ((isCorrectable_graphNeighborhood_cycColour hμ hG₂ hloc₂ hw hd₂ hΓ hsize
      le_rfl).mono (Finset.coe_subset.2 subset_graphNeighborhood))
  obtain ⟨m, hm, hv⟩ := exists_mem_cycColour pos (p := p) (g := g) (by omega)
    (Nat.mul_le_mul_right g (by omega)) v
  rcases Nat.lt_or_eq_of_le hm with h | rfl
  · exact Or.inr ⟨m, h, hv⟩
  · exact Or.inl hv

/-- **Bravyi–König, Corollary 1, for a local stabilizer code on the torus `(ℤ/L)^D`.** With
the hypotheses of `mem_hierarchy_of_isLocalityPreserving_torus` for one code, gates of range `r`
and `R = 2^{D-1} (N + 1) h r` with `N` the number of phase classes of the level `D` of the
Clifford hierarchy on `κ` qubits, the group generated by the logical gates of the automorphisms
of the code implemented by circuits of depth at most `h` lies in the level `D` of the Clifford
hierarchy.

**Local fix (asymptotic condition made explicit):** the source takes a family with fixed `k` and
`L` large; here the explicit condition `μ (2 (2D+3)(2R+w) + 2R)^D < d` replaces it
(`docs/paper-gaps/bravyi_koenig_topological_gates.tex`). -/
theorem closure_protectedGates_subset_hierarchy_torus [Fintype V] [DecidableEq V] {α : Type*}
    (pos : V → Fin D → Fin L) {μ : ℕ}
    (hμ : ∀ x, (Finset.univ.filter fun v => pos v = x).card ≤ μ) {S : StabCode V}
    {Gs : α → Pauli V} (hGs : S.IsGeneratedBy Gs) {w d : ℕ} (hloc : IsCycLocal pos Gs w)
    (hw : 0 < w) (hd : S.DistGE d) (L₀ : S.LogicalFrame κ) (z : L₀.ZeroState)
    {Γ : SimpleGraph V} (hΓ : ∀ u v, Γ.Adj u v → ∀ i, CycLe L 1 (pos u i) (pos v i))
    {r h : ℕ} (hD : 1 ≤ D)
    (hsize : μ * (2 * ((2 * D + 3) * (2 * (2 ^ (D - 1) *
      (((phaseClasses (hierarchy κ D)).ncard + 1) * h * r)) + w)) +
      2 * (2 ^ (D - 1) * (((phaseClasses (hierarchy κ D)).ncard + 1) * h * r))) ^ D < d) :
    (Subgroup.closure (protectedGates Γ (L₀.encoderMatrix z) r h) :
        Set (Matrix.unitaryGroup (κ → F2) ℂ)) ⊆ hierarchy κ D := by
  set R := 2 ^ (D - 1) * (((phaseClasses (hierarchy κ D)).ncard + 1) * h * r) with hRdef
  set g := 2 * R + w with hgdef
  set p := (2 * D + 3) * g with hpdef
  refine closure_protectedGates_subset_hierarchy (L₀.conjTranspose_encoderMatrix_mul_self z) hD
    (fun j => cycColour pos p g (j * g)) (cycColour pos p g (D * g)) (fun v => ?_) le_rfl
    (fun j hj q => (isCorrectable_graphNeighborhood_cycColour hμ hGs hloc hw hd hΓ hsize
      hj.le).exists_toMatrix_mul_encoderMatrix L₀ z q)
    (fun _ hO => ((isCorrectable_graphNeighborhood_cycColour hμ hGs hloc hw hd hΓ hsize
      le_rfl).mono (Finset.coe_subset.2 subset_graphNeighborhood)).exists_compress_eq_smul
        L₀ z hO)
  obtain ⟨m, hm, hv⟩ := exists_mem_cycColour pos (p := p) (g := g) (by omega)
    (Nat.mul_le_mul_right g (by omega)) v
  rcases Nat.lt_or_eq_of_le hm with h | rfl
  · exact Or.inr ⟨m, h, hv⟩
  · exact Or.inl hv

end BravyiKoenig
