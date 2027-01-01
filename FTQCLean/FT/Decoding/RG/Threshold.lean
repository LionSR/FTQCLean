/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.RG.Decoder
import Mathlib.Data.ZMod.ValMinAbs

/-!
# The threshold theorem for the renormalization group decoder with exponent `log_6 3`

* `RGCode.prob_fail_le`: for a stabilizer code with topological order at scale `Lt`, whose sites
  have at most `Λ r ^ D` sites near them at every scale `r`, and local stochastic noise of rate `p`,
  the decoder of Bravyi and Haah fails with probability at most
  `|X| (K p) ^ (((Lt - 2) / 6) ^ log_6 3)`, where `K = 2 ^ (4 D + 5) Λ`.
* `torusCode`, `torus_prob_fail_le`: the codes of the source, with local generators on the periodic
  lattice `(ℤ / L) ^ D` and topological order in the sense of its Definition 1. Here
  `K = 2 ^ (4 D + 5) 5 ^ D`.
* `torus_rpow_lt_card_of_fail`: every error on at most `((Lt - 2) / 6) ^ log_6 3` sites is
  corrected.
* `torus_prob_fail_le_source`: so the bound holds with the exponent `((Lt - 2) / 6) ^ log_10 2` of
  the proof in the source.

## Comparison with the source

S. Bravyi and J. Haah, *Analytic and numerical demonstration of quantum self-correction in the 3D
cubic code*, arXiv:1112.3252, universal threshold theorem in the appendix: for independent errors of
rate below `30 ^ (-2 D)` the failure probability is `exp(-Ω(L ^ η))` with `η ≈ γ log_10 2 ≈ 0.30 γ`,
if `Lt ≥ L ^ γ`. Here `η = γ log_6 3 ≈ 0.61 γ`, and the noise is local stochastic. The rate below
which the bound is nontrivial is `1 / K`.

The source assumes `Lt ≤ L / 2`. We assume `3 Lt ≤ L`: three points of a circle of length `L` at
mutual distances `L / 3` lie in no arc of length less than `L / 2`, so the enclosing box of a
cluster of diameter less than `L / 2` need not be small. As topological order at a scale implies
topological order at all smaller ones, this changes only the constant in front of `Lt`.
-/

open Finset

namespace RGDecoder

namespace RGCode

variable {ι κ X : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι] {C : RGCode ι κ X}

theorem near_symm (r : ℕ) (x y : X) (h : C.near r x y) : C.near r y x := by
  obtain ⟨c, hc, c', hc', h⟩ := h
  exact ⟨c', hc', c, hc, by rwa [C.dist_comm]⟩

theorem near_mono (r r' : ℕ) (x y : X) (hr : r ≤ r') (h : C.near r x y) : C.near r' x y := by
  obtain ⟨c, hc, c', hc', h⟩ := h
  exact ⟨c, hc, c', hc', h.trans hr⟩

variable [Fintype X] [DecidableEq X]

variable (C) in
/-- The decoder can **fail** on the set `Φ` of faulty sites: for some error on sites of `Φ` and some
choice of the operators that annihilate the neutral clusters, the residual error is not a
stabilizer. -/
def Fails (Φ : Finset X) : Prop := ∃ e y, C.sites e ⊆ Φ ∧ C.Decodes e y ∧ y ∉ C.S

open Classical in
/-- **The threshold theorem for the renormalization group decoder with exponent `log_6 3`.** Let
the code have topological order at scale `Lt ≥ 2`, and let at most `Λ r ^ D` sites be near a given
one at every scale `r ≥ 1`. Under local stochastic noise of rate `p` on the sites with `K p ≤ 1`,
where `K = 2 ^ (4 D + 5) Λ`, the decoder fails with probability at most
`|X| (K p) ^ (((Lt - 2) / 6) ^ log_6 3)`. -/
theorem prob_fail_le (hLt : 2 ≤ C.Lt) {Λ : ℝ} {D : ℕ} (hΛ : 1 ≤ Λ)
    (hgrowth : ∀ x r, 1 ≤ r → (#(univ.filter (C.near r x)) : ℝ) ≤ Λ * (r : ℝ) ^ D)
    {w : Finset X → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 < p)
    (hp : 2 ^ (4 * D + 5) * Λ * p ≤ 1) :
    ∑ Φ with C.Fails Φ, w Φ ≤ Fintype.card X *
      (2 ^ (4 * D + 5) * Λ * p) ^ ((((C.Lt : ℝ) - 2) / 6) ^ Real.logb 6 3) := by
  have h1 : (2 : ℝ) ≤ C.Lt := by exact_mod_cast hLt
  set t := (((C.Lt : ℝ) - 2) / 6) ^ Real.logb 6 3 with ht
  have hr0 : 0 < 2 ^ (4 * D + 5) * Λ * p := by positivity
  refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ)
    ((prob_exists_hier_le hΛ near_symm near_mono hgrowth h hp0.le hp ⌈t⌉₊).trans ?_)
  · obtain ⟨e, y, he, hdec, hfail⟩ := (mem_filter.1 hΦ).2
    obtain ⟨T, hT, hH, hlt⟩ := exists_hier_of_fail hdec hfail
    refine mem_filter.2 ⟨mem_univ _, T, hH, hT.trans he, Nat.ceil_le.2 ?_⟩
    exact (lt_of_rgExp (div_nonneg (by linarith) (by norm_num)) (by linarith)).le
  · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hr0 hp (Nat.le_ceil t)

end RGCode

/-! ### The periodic lattice -/

section Torus

variable {L D : ℕ} [NeZero L]

/-- The distance of a point of the circle `ℤ / L` from `0`. -/
def cyc (x : ZMod L) : ℕ := x.valMinAbs.natAbs

omit [NeZero L] in
theorem cyc_zero : cyc (0 : ZMod L) = 0 := by simp [cyc]

omit [NeZero L] in
theorem cyc_neg (x : ZMod L) : cyc (-x) = cyc x := ZMod.natAbs_valMinAbs_neg x

omit [NeZero L] in
theorem cyc_add_le (x y : ZMod L) : cyc (x + y) ≤ cyc x + cyc y :=
  (ZMod.natAbs_valMinAbs_add_le x y).trans (Int.natAbs_add_le _ _)

theorem cyc_intCast_le (n : ℤ) : cyc (n : ZMod L) ≤ n.natAbs := by
  refine ZMod.natAbs_min_of_le_div_two L _ _ ?_ (ZMod.natAbs_valMinAbs_le _)
  rw [ZMod.coe_valMinAbs]

omit [NeZero L] in
/-- A small integer is as far from `0` on the circle as on the line. -/
theorem cyc_natCast {n : ℕ} (h : 2 * n ≤ L) : cyc (n : ZMod L) = n := by
  have : ((n : ZMod L)).valMinAbs = n := ZMod.valMinAbs_natCast_of_le_half (by omega)
  rw [cyc, this]
  rfl

omit [NeZero L] in
/-- **Small sets on a circle lie in short arcs.** -/
theorem exists_arc {M : Finset (ZMod L)} {δ : ℕ} (hδ : 3 * δ < L)
    (h : ∀ a ∈ M, ∀ b ∈ M, cyc (a - b) ≤ δ) :
    ∃ a : ZMod L, ∀ m ∈ M, ∃ n ≤ δ, m = a + (n : ℕ) := by
  rcases M.eq_empty_or_nonempty with rfl | ⟨m₀, hm₀⟩
  · exact ⟨0, by simp⟩
  obtain ⟨a, ha, hmin⟩ := M.exists_min_image (fun m => (m - m₀).valMinAbs) ⟨m₀, hm₀⟩
  refine ⟨a, fun m hm => ?_⟩
  have h1 := hmin m hm
  have h2 := h m hm m₀ hm₀
  have h3 := h a ha m₀ hm₀
  have h4 := h m hm a ha
  unfold cyc at h2 h3
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 h1)
  have hmn : m = a + (n : ℕ) := by
    have e : ((m - m₀).valMinAbs - (a - m₀).valMinAbs : ℤ) = (n : ℤ) := hn
    have e2 := congrArg (Int.cast : ℤ → ZMod L) e
    push_cast [ZMod.coe_valMinAbs] at e2
    linear_combination e2
  refine ⟨n, ?_, hmn⟩
  by_contra hlt
  rw [not_le] at hlt
  -- the distance of `m` from `a` is `min n (L - n)`
  have h5 : n ≤ 2 * δ := by omega
  rw [hmn, add_sub_cancel_left] at h4
  by_cases h6 : 2 * n ≤ L
  · rw [cyc_natCast h6] at h4
    omega
  · have h7 : cyc ((n : ℕ) : ZMod L) = L - n := by
      have e : ((n : ℕ) : ZMod L) = -((L - n : ℕ) : ZMod L) := by
        rw [Nat.cast_sub (by omega)]
        simp
      rw [e, cyc_neg, cyc_natCast (by omega)]
    omega

/-- The sites of the lattice; elementary cubes are given by their lowest corner. -/
abbrev LatticeSite (L D : ℕ) : Type := Fin D → ZMod L

/-- `x` is a vertex of the elementary cube `c`. -/
def IsVertex (x c : LatticeSite L D) : Prop := ∀ i, x i = c i ∨ x i = c i + 1

/-- The sites of the box of elementary cubes with lowest cube `a` and `ℓ i + 1` cubes in the
direction `i`; it is the `1`-neighborhood of the box spanned by the centers of these cubes. -/
def boxSites (a : LatticeSite L D) (ℓ : Fin D → ℕ) : Set (LatticeSite L D) :=
  {x | ∀ i, ∃ n ≤ ℓ i + 1, x i = a i + (n : ℕ)}

/-- The cube `c` belongs to the box. -/
def InBox (a : LatticeSite L D) (ℓ : Fin D → ℕ) (c : LatticeSite L D) : Prop :=
  ∀ i, ∃ n ≤ ℓ i, c i = a i + (n : ℕ)

/-- The `1`-neighborhood of the smallest box that encloses the cubes `M`: the intersection of the
`1`-neighborhoods of all enclosing boxes with sides at most `Lt`. -/
def boxHull (Lt : ℕ) (M : Set (LatticeSite L D)) : Set (LatticeSite L D) :=
  {x | ∀ a ℓ, (∀ i, ℓ i ≤ Lt) → (∀ c ∈ M, InBox a ℓ c) → x ∈ boxSites a ℓ}

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]

/-- **A topological stabilizer code** on the periodic lattice (Bravyi–Haah, arXiv:1112.3252,
Section "Topological stabilizer codes"). The qubit `i` is at the site `loc i`, the generator `c` at
the elementary cube `pos c`; there is a generator, possibly trivial, at every cube. -/
structure TorusData (L D : ℕ) [NeZero L] (ι κ : Type*) [Fintype ι] [Fintype κ]
    [DecidableEq ι] where
  /-- The syndrome map. -/
  H : (ι → F2) →ₗ[F2] (κ → F2)
  /-- The stabilizers. -/
  S : Submodule F2 (ι → F2)
  /-- The site of a qubit. -/
  loc : ι → LatticeSite L D
  /-- The elementary cube of a generator. -/
  pos : κ → LatticeSite L D
  /-- The scale of the topological order. -/
  Lt : ℕ
  pos_surjective : Function.Surjective pos
  H_eq_zero : ∀ s ∈ S, H s = 0
  /-- A generator acts only on the vertices of its cube. -/
  isVertex : ∀ i c, H (Pi.single i 1) c ≠ 0 → IsVertex (loc i) (pos c)
  three_mul_le : 3 * Lt ≤ L
  /-- Condition (1) of the topological order, for operators on a cube of linear size `Lt`. -/
  tqo_one : ∀ (a : LatticeSite L D) (y : ι → F2),
    (∀ i, y i ≠ 0 → ∀ j, ∃ n ≤ Lt, loc i j = a j + (n : ℕ)) → H y = 0 → y ∈ S
  /-- Condition (2) of the topological order, for operators on a cube of linear size `Lt`. -/
  tqo_two : ∀ (a : LatticeSite L D) (y : ι → F2),
    (∀ i, y i ≠ 0 → ∀ j, ∃ n ≤ Lt, loc i j = a j + (n : ℕ)) → H y ≠ 0 →
    ∃ g ∈ S, ∀ i, (y + g) i ≠ 0 → loc i ∈ boxHull Lt (pos '' {c | H y c ≠ 0})

/-- The distance of two cubes: the largest distance of their coordinates. -/
def cubeDist (c c' : LatticeSite L D) : ℕ := univ.sup fun i => cyc (c i - c' i)

omit [NeZero L] in
theorem cubeDist_le {c c' : LatticeSite L D} {r : ℕ} :
    cubeDist c c' ≤ r ↔ ∀ i, cyc (c i - c' i) ≤ r := by simp [cubeDist]

/-- The enclosing box of a small set is small. -/
theorem boxHull_subset_cube {Lt : ℕ} (hL : 3 * Lt ≤ L) {κ : Type*} (pos : κ → LatticeSite L D)
    (M : Finset κ) (hM : ∀ c ∈ M, ∀ c' ∈ M, cubeDist (pos c) (pos c') + 2 ≤ Lt) (hne : M.Nonempty) :
    ∃ a : LatticeSite L D, ∀ x ∈ boxHull Lt (pos '' (M : Set κ)),
      ∀ j, ∃ n ≤ Lt, x j = a j + (n : ℕ) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hne
  have hLt : 2 ≤ Lt := by have := hM c₀ hc₀ c₀ hc₀; omega
  have harc : ∀ j, ∃ a : ZMod L, ∀ m ∈ M.image fun c => pos c j, ∃ n ≤ Lt - 2, m = a + (n : ℕ) := by
    intro j
    refine exists_arc (by have := NeZero.pos L; omega) fun a ha b hb => ?_
    obtain ⟨c, hc, rfl⟩ := mem_image.1 ha
    obtain ⟨c', hc', rfl⟩ := mem_image.1 hb
    have h1 := cubeDist_le.1 (le_refl (cubeDist (pos c) (pos c'))) j
    have h2 := hM c hc c' hc'
    omega
  choose a ha using harc
  refine ⟨a, fun x hx j => ?_⟩
  obtain ⟨n, hn, hxn⟩ := hx a (fun _ => Lt - 2) (fun _ => by omega) (by
    rintro _ ⟨c, hc, rfl⟩ i
    exact ha i _ (mem_image_of_mem (fun c => pos c i) (mem_coe.1 hc))) j
  have hn' : n ≤ Lt - 2 + 1 := hn
  exact ⟨n, by omega, hxn⟩

open Classical in
/-- A topological stabilizer code on the periodic lattice as an `RGCode`. -/
noncomputable def torusCode (T : TorusData L D ι κ) : RGCode ι κ (LatticeSite L D) where
  H := T.H
  S := T.S
  loc := T.loc
  dist c c' := cubeDist (T.pos c) (T.pos c')
  nbr x := univ.filter fun c => IsVertex x (T.pos c)
  hull M := boxHull T.Lt (T.pos '' (M : Set κ))
  Lt := T.Lt
  dist_self c := by simp [cubeDist, cyc_zero]
  dist_comm c c' := by
    unfold cubeDist
    refine sup_congr rfl fun i _ => ?_
    rw [← cyc_neg, neg_sub]
  dist_triangle a b c := by
    refine cubeDist_le.2 fun i => ?_
    have h1 := cubeDist_le.1 (le_refl (cubeDist (T.pos a) (T.pos b))) i
    have h2 := cubeDist_le.1 (le_refl (cubeDist (T.pos b) (T.pos c))) i
    have h3 := cyc_add_le (T.pos a i - T.pos b i) (T.pos b i - T.pos c i)
    rw [sub_add_sub_cancel] at h3
    omega
  H_eq_zero := T.H_eq_zero
  mem_nbr i c h := mem_filter.2 ⟨mem_univ _, T.isVertex i c h⟩
  dist_nbr x c hc c' hc' := by
    refine cubeDist_le.2 fun i => ?_
    have h1 := (mem_filter.1 hc).2 i
    have h2 := (mem_filter.1 hc').2 i
    have h3 : ∃ n : ℤ, n.natAbs ≤ 1 ∧ T.pos c i - T.pos c' i = (n : ZMod L) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨0, by simp, by push_cast; linear_combination h2 - h1⟩
      · exact ⟨1, by simp, by push_cast; linear_combination h2 - h1⟩
      · exact ⟨-1, by simp, by push_cast; linear_combination h2 - h1⟩
      · exact ⟨0, by simp, by push_cast; linear_combination h2 - h1⟩
    obtain ⟨n, hn, h3⟩ := h3
    rw [h3]
    exact (cyc_intCast_le n).trans (by omega)
  nbr_nonempty x := by
    obtain ⟨c, hc⟩ := T.pos_surjective x
    exact ⟨c, mem_filter.2 ⟨mem_univ _, fun i => Or.inl (by rw [hc])⟩⟩
  mem_hull x := by
    intro a ℓ _ hbox i
    obtain ⟨c, hc⟩ := T.pos_surjective x
    obtain ⟨n, hn, h⟩ := hbox (T.pos c)
      ⟨c, mem_coe.2 (mem_filter.2 ⟨mem_univ _, fun i => Or.inl (by rw [hc])⟩), rfl⟩ i
    exact ⟨n, by omega, by rw [← h, hc]⟩
  hull_mono M M' hMM' _ x hx a ℓ hℓ hbox :=
    hx a ℓ hℓ fun c hc => hbox c (Set.image_mono (coe_subset.2 hMM') hc)
  tqo_one M y hne hM hy h0 := by
    obtain ⟨a, ha⟩ := boxHull_subset_cube T.three_mul_le T.pos M hM hne
    exact T.tqo_one a y (fun i hi => ha _ (hy i hi)) h0
  tqo_two M y hne hM hy h0 := by
    obtain ⟨a, ha⟩ := boxHull_subset_cube T.three_mul_le T.pos M hM hne
    obtain ⟨g, hg, h⟩ := T.tqo_two a y (fun i hi => ha _ (hy i hi)) h0
    refine ⟨g, hg, fun i hi => ?_⟩
    simpa using h i hi

/-- The growth of the periodic lattice. -/
theorem card_near_le (T : TorusData L D ι κ) {r : ℕ} {x : LatticeSite L D}
    [DecidablePred ((torusCode T).near r x)]
    (hr : 1 ≤ r) :
    (#(univ.filter ((torusCode T).near r x)) : ℝ) ≤ 5 ^ D * (r : ℝ) ^ D := by
  classical
  have key : ∀ x' ∈ univ.filter ((torusCode T).near r x), ∀ i,
      (x' i - x i).valMinAbs ∈ Icc (-((r : ℤ) + 1)) (r + 1) := by
    intro x' hx' i
    obtain ⟨c, hc, c', hc', h⟩ := (mem_filter.1 hx').2
    have h1 := (mem_filter.1 hc).2 i
    have h2 := (mem_filter.1 hc').2 i
    have h3 := cubeDist_le.1 h i
    have h4 : ∃ n : ℤ, n.natAbs ≤ 1 ∧ x' i - x i = -(T.pos c i - T.pos c' i) + (n : ZMod L) := by
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
      · exact ⟨0, by simp, by push_cast; linear_combination h2 - h1⟩
      · exact ⟨1, by simp, by push_cast; linear_combination h2 - h1⟩
      · exact ⟨-1, by simp, by push_cast; linear_combination h2 - h1⟩
      · exact ⟨0, by simp, by push_cast; linear_combination h2 - h1⟩
    obtain ⟨n, hn, h4⟩ := h4
    have h5 := cyc_add_le (-(T.pos c i - T.pos c' i)) (n : ZMod L)
    rw [← h4, cyc_neg] at h5
    have h6 := (cyc_intCast_le (L := L) n)
    have h7 : (x' i - x i).valMinAbs.natAbs ≤ r + 1 := h5.trans (by omega)
    rw [mem_Icc]
    omega
  have h1 : #(univ.filter ((torusCode T).near r x)) ≤ (2 * r + 3) ^ D := by
    have hcard : #(Fintype.piFinset fun _ : Fin D => Icc (-((r : ℤ) + 1)) (r + 1)) =
        (2 * r + 3) ^ D := by
      rw [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Int.card_Icc]
      congr 1
      omega
    rw [← hcard]
    refine card_le_card_of_injOn (fun x' i => (x' i - x i).valMinAbs)
      (fun x' hx' => Fintype.mem_piFinset.2 (key x' hx')) fun a _ b _ hab => funext fun i => ?_
    have h2 := congrArg (Int.cast : ℤ → ZMod L) (congrFun hab i)
    simp only [ZMod.coe_valMinAbs] at h2
    exact sub_left_injective h2
  calc (#(univ.filter ((torusCode T).near r x)) : ℝ) ≤ ((2 * r + 3 : ℕ) : ℝ) ^ D := by
        exact_mod_cast h1
    _ ≤ (5 * r : ℝ) ^ D := by
        refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ D
        have : (1 : ℝ) ≤ r := by exact_mod_cast hr
        push_cast
        linarith
    _ = _ := mul_pow _ _ _

/-- **The decoder of Bravyi and Haah corrects every error on at most `((Lt - 2) / 6) ^ log_6 3`
sites**, for every topological stabilizer code on a periodic lattice. -/
theorem torus_rpow_lt_card_of_fail (T : TorusData L D ι κ) (hLt : 2 ≤ T.Lt) {e y : ι → F2}
    (h : (torusCode T).Decodes e y) (hfail : y ∉ T.S) :
    (((T.Lt : ℝ) - 2) / 6) ^ Real.logb 6 3 < #((torusCode T).sites e) := by
  have hl : (torusCode T).Lt = T.Lt := rfl
  have hS : (torusCode T).S = T.S := rfl
  rw [← hS] at hfail
  have h1 := RGCode.rpow_lt_card_of_fail (hl ▸ hLt) h hfail
  rwa [hl] at h1

open Classical in
/-- **The universal threshold theorem of Bravyi and Haah with the exponent `log_6 3`**
(arXiv:1112.3252, appendix, where the exponent is `log_10 2`). For every topological stabilizer
code on the periodic lattice `(ℤ / L) ^ D` with topological order at scale `Lt`, and local
stochastic noise of rate `p` on the sites with `K p ≤ 1`, `K = 2 ^ (4 D + 5) 5 ^ D`, the
renormalization group decoder fails with probability at most `L ^ D (K p) ^ (((Lt - 2) / 6) ^ log_6
3)`. -/
theorem torus_prob_fail_le (T : TorusData L D ι κ) (hLt : 2 ≤ T.Lt)
    {w : Finset (LatticeSite L D) → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 < p) (hp : 2 ^ (4 * D + 5) * 5 ^ D * p ≤ 1) :
    ∑ Φ with (torusCode T).Fails Φ, w Φ ≤ (L : ℝ) ^ D *
      (2 ^ (4 * D + 5) * 5 ^ D * p) ^ ((((T.Lt : ℝ) - 2) / 6) ^ Real.logb 6 3) := by
  have hl : (torusCode T).Lt = T.Lt := rfl
  have hΛ : (1 : ℝ) ≤ 5 ^ D := one_le_pow₀ (by norm_num)
  have h1 := RGCode.prob_fail_le (C := torusCode T) (hl ▸ hLt) hΛ
    (fun x r hr => card_near_le T hr) h hp0 hp
  have h2 : Fintype.card (LatticeSite L D) = L ^ D := by simp [ZMod.card]
  rw [h2, Nat.cast_pow, hl] at h1
  exact h1

open Classical in
/-- The bound with the exponent `log_10 2` of the proof in the source, for `Lt ≥ 8`. -/
theorem torus_prob_fail_le_source (T : TorusData L D ι κ) (hLt : 8 ≤ T.Lt)
    {w : Finset (LatticeSite L D) → ℝ} {p : ℝ} (h : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 < p) (hp : 2 ^ (4 * D + 5) * 5 ^ D * p ≤ 1) :
    ∑ Φ with (torusCode T).Fails Φ, w Φ ≤ (L : ℝ) ^ D *
      (2 ^ (4 * D + 5) * 5 ^ D * p) ^ ((((T.Lt : ℝ) - 2) / 6) ^ Real.logb 10 2) := by
  refine (torus_prob_fail_le T (by omega) h hp0 hp).trans
    (mul_le_mul_of_nonneg_left ?_ (by positivity))
  refine Real.rpow_le_rpow_of_exponent_ge (by positivity) hp ?_
  have h1 : (8 : ℝ) ≤ T.Lt := by exact_mod_cast hLt
  refine Real.rpow_le_rpow_of_exponent_le (by linarith) ?_
  have h2 : Real.logb 10 2 ≤ 1 / 2 := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
    exact Real.le_sqrt_of_sq_le (by norm_num)
  have h3 : 1 / 2 ≤ Real.logb 6 3 := by
    rw [Real.le_logb_iff_rpow_le (by norm_num) (by norm_num), ← Real.sqrt_eq_rpow]
    exact Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  exact h2.trans h3

end Torus

end RGDecoder
