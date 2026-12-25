/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.InformationTheory.Hamming
import FTQCLean.Classical.Linear

/-!
# The expander mixing lemma and the distance of Tanner codes

Let `G` be a `d`-regular graph on `n` vertices. Write `B(x, y) = ∑ᵤ x u ∑_{w ~ u} y w` for the
bilinear form of its adjacency matrix. The graph is a *`λ`-spectral expander* when
`B(x, y)² ≤ λ² ‖x‖² ‖y‖²` for all real vectors `x`, `y` orthogonal to the all-ones vector; for a
symmetric adjacency matrix this says every eigenvalue other than the top one `d` has absolute
value at most `λ`. We state it as this inequality, so nothing below needs the spectral theorem.

* `ExpanderMixing.mixing`: the expander mixing lemma (Alon–Chung),
  `(e(S, T) - d |S| |T| / n)² ≤ λ² |S| |T|`, where `e(S, T) = B(1_S, 1_T)` counts the ordered
  edges from `S` to `T`.
* `ExpanderMixing.le_card_of_minDegree`: a nonempty vertex set inducing minimum degree `δ`
  has at least `n (δ - λ) / d` vertices.

A *Tanner code* puts one symbol on every edge of `G` and asks that, at every vertex `v`, the
symbols on the edges at `v` form a codeword of a local code `C v`. Indexing the edges at `v` by
the neighbours of `v` avoids choosing an order on them.

* `TannerCode.sum_hammingNorm_localView`: each edge is seen from both its ends, so the local
  weights add up to twice the weight of the word.
* `TannerCode.le_hammingNorm`: if every local code has distance at least `δ` and `G` is a
  `λ`-spectral expander, every nonzero codeword has weight at least `n δ (δ - λ) / (2 d)`.
  Since `G` has `n d / 2` edges, the relative distance is at least `(δ / d) ((δ - λ) / d)`.

## References

* N. Alon and F. R. K. Chung, *Explicit construction of linear sized tolerant networks*,
  Discrete Math. 72 (1988) 15–19.
* R. M. Tanner, *A recursive approach to low complexity codes*, IEEE Trans. Inf. Theory 27
  (1981) 533–547.
* M. Sipser and D. A. Spielman, *Expander codes*, IEEE Trans. Inf. Theory 42 (1996) 1710–1722,
  Theorem 24.
* G. Zémor, *On expander codes*, IEEE Trans. Inf. Theory 47 (2001) 835–837.
-/

open Finset

namespace ExpanderMixing

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The bilinear form `B(x, y) = ∑ᵤ x u ∑_{w ~ u} y w` of the adjacency matrix. -/
noncomputable def bil (x y : V → ℝ) : ℝ := ∑ u, x u * ∑ w ∈ G.neighborFinset u, y w

/-- `G` is a `λ`-spectral expander: the adjacency form is bounded by `λ` on vectors
orthogonal to the all-ones vector. -/
def IsSpectralExpander (lam : ℝ) : Prop :=
  ∀ x y : V → ℝ, ∑ v, x v = 0 → ∑ v, y v = 0 →
    bil G x y ^ 2 ≤ lam ^ 2 * (∑ v, x v ^ 2) * ∑ v, y v ^ 2

/-- A bound `‖A y‖ ≤ λ ‖y‖` on vectors orthogonal to the all-ones vector makes `G` a
`λ`-spectral expander, by Cauchy–Schwarz. -/
theorem isSpectralExpander_of_norm_le {lam : ℝ}
    (h : ∀ y : V → ℝ, ∑ v, y v = 0 →
      ∑ u, (∑ w ∈ G.neighborFinset u, y w) ^ 2 ≤ lam ^ 2 * ∑ v, y v ^ 2) :
    IsSpectralExpander G lam := by
  intro x y _ hy
  calc bil G x y ^ 2 ≤ (∑ u, x u ^ 2) * ∑ u, (∑ w ∈ G.neighborFinset u, y w) ^ 2 :=
        Finset.sum_mul_sq_le_sq_mul_sq _ _ _
    _ ≤ (∑ u, x u ^ 2) * (lam ^ 2 * ∑ v, y v ^ 2) := by
        have : 0 ≤ ∑ u, x u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        gcongr
        exact h y hy
    _ = lam ^ 2 * (∑ v, x v ^ 2) * ∑ v, y v ^ 2 := by ring

/-- The complete graph is a `1`-spectral expander: on vectors summing to zero its adjacency
matrix acts as `-1`. -/
theorem isSpectralExpander_top [DecidableEq V] : IsSpectralExpander (⊤ : SimpleGraph V) 1 := by
  refine isSpectralExpander_of_norm_le _ fun y hy => ?_
  have h : ∀ u, ∑ w ∈ (⊤ : SimpleGraph V).neighborFinset u, y w = -y u := by
    intro u
    rw [SimpleGraph.neighborFinset_top]
    have := Finset.sum_compl_add_sum {u} y
    rw [Finset.sum_singleton, hy] at this
    linarith
  simp only [h, neg_sq, one_pow, one_mul, le_refl]

variable {G}

/-- Summing over neighbourhoods counts every vertex with multiplicity its degree. -/
theorem sum_sum_neighborFinset (f : V → ℝ) :
    ∑ u, ∑ w ∈ G.neighborFinset u, f w = ∑ w, G.degree w * f w := by
  simp only [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  congr 2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
  congr 1
  ext u
  simp [G.adj_comm]

variable {d : ℕ}

/-- Expanding `B` on vectors shifted by constants, for a `d`-regular graph. -/
theorem bil_add_const (hd : G.IsRegularOfDegree d) (x y : V → ℝ) (a b : ℝ) :
    bil G (fun u => x u + a) (fun w => y w + b) =
      bil G x y + d * b * ∑ u, x u + a * d * ∑ w, y w + Fintype.card V * a * d * b := by
  have hY : ∑ u, ∑ w ∈ G.neighborFinset u, y w = d * ∑ w, y w := by
    rw [sum_sum_neighborFinset, Finset.mul_sum]
    simp [hd.degree_eq]
  have hinner : ∀ u, ∑ w ∈ G.neighborFinset u, (y w + b) =
      (∑ w ∈ G.neighborFinset u, y w) + d * b := by
    intro u
    rw [Finset.sum_add_distrib, Finset.sum_const, SimpleGraph.card_neighborFinset_eq_degree,
      hd.degree_eq, nsmul_eq_mul]
  unfold bil
  simp only [hinner, add_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
    hY, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

variable [DecidableEq V]

variable (G) in
/-- The indicator vector of a vertex set. -/
def ind (S : Finset V) (v : V) : ℝ := if v ∈ S then 1 else 0

theorem sum_ind (S : Finset V) : ∑ v, ind S v = S.card := by
  simp [ind, Finset.sum_ite_mem]

theorem sum_ind_sq (S : Finset V) : ∑ v, ind S v ^ 2 = S.card := by
  rw [← sum_ind]
  refine Finset.sum_congr rfl fun v _ => ?_
  unfold ind
  split_ifs <;> norm_num

/-- `B(1_S, 1_T)` counts, for each vertex of `S`, its neighbours in `T`. -/
theorem bil_ind (S T : Finset V) :
    bil G (ind S) (ind T) = ∑ u ∈ S, ((G.neighborFinset u ∩ T).card : ℝ) := by
  unfold bil ind
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_mem, Finset.univ_inter]
  refine Finset.sum_congr rfl fun u _ => ?_
  simp

/-- **The expander mixing lemma** (Alon–Chung): for a `d`-regular `λ`-spectral expander on
`n` vertices, `(e(S, T) - d |S| |T| / n)² ≤ λ² |S| |T|`. -/
theorem mixing [Nonempty V] (hd : G.IsRegularOfDegree d) {lam : ℝ}
    (hG : IsSpectralExpander G lam) (S T : Finset V) :
    (bil G (ind S) (ind T) - d * S.card * T.card / Fintype.card V) ^ 2 ≤
      lam ^ 2 * S.card * T.card := by
  set n : ℝ := ((Fintype.card V : ℕ) : ℝ) with hn
  have hn0 : 0 < n := by rw [hn]; exact_mod_cast Fintype.card_pos
  set a : ℝ := S.card / n
  set b : ℝ := T.card / n
  set x : V → ℝ := fun v => ind S v - a
  set y : V → ℝ := fun v => ind T v - b
  have hsx : ∑ v, x v = 0 := by
    simp only [x, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, a]
    field_simp
    ring
  have hsy : ∑ v, y v = 0 := by
    simp only [y, Finset.sum_sub_distrib, sum_ind, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, b]
    field_simp
    ring
  have hnorm : ∀ (U : Finset V) (c : ℝ), c = U.card / n →
      ∑ v, (ind U v - c) ^ 2 ≤ U.card := by
    intro U c hc
    have hexp : ∑ v, (ind U v - c) ^ 2 =
        ∑ v, ind U v ^ 2 - 2 * c * ∑ v, ind U v + n * c ^ 2 := by
      simp only [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
        Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hn]
      rw [← Finset.mul_sum]
      ring
    rw [hexp, sum_ind_sq, sum_ind, hc]
    have : (U.card : ℝ) / n * (U.card / n) * n = U.card / n * U.card := by
      field_simp
    have h0 : 0 ≤ (U.card : ℝ) / n * U.card := by positivity
    nlinarith
  have hx : ind S = fun u => x u + a := by funext u; simp [x]
  have hy : ind T = fun w => y w + b := by funext w; simp [y]
  have hB : bil G (ind S) (ind T) - d * S.card * T.card / n = bil G x y := by
    rw [hx, hy, bil_add_const hd, hsx, hsy]
    simp only [a, b]
    field_simp
    ring
  rw [hB]
  calc bil G x y ^ 2 ≤ lam ^ 2 * (∑ v, x v ^ 2) * ∑ v, y v ^ 2 := hG x y hsx hsy
    _ ≤ lam ^ 2 * S.card * T.card := by
        have h1 := hnorm S a rfl
        have h2 := hnorm T b rfl
        have h3 : 0 ≤ ∑ v, x v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h4 : 0 ≤ ∑ v, y v ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
        have h5 : 0 ≤ lam ^ 2 := sq_nonneg _
        calc lam ^ 2 * (∑ v, x v ^ 2) * ∑ v, y v ^ 2
            ≤ lam ^ 2 * S.card * ∑ v, y v ^ 2 := by gcongr
          _ ≤ lam ^ 2 * S.card * T.card := by gcongr

/-- In a `d`-regular `λ`-spectral expander, a set `W` has at most `d |W|² / n + λ |W|` ordered
edges inside it. -/
theorem bil_ind_self_le [Nonempty V] (hd : G.IsRegularOfDegree d) {lam : ℝ} (hlam : 0 ≤ lam)
    (hG : IsSpectralExpander G lam) (W : Finset V) :
    bil G (ind W) (ind W) ≤ d * W.card * W.card / Fintype.card V + lam * W.card := by
  have h := mixing hd hG W W
  have h' : (bil G (ind W) (ind W) - d * W.card * W.card / Fintype.card V) ^ 2 ≤
      (lam * W.card) ^ 2 := by
    calc _ ≤ lam ^ 2 * W.card * W.card := h
      _ = (lam * W.card) ^ 2 := by ring
  have := (abs_le_of_sq_le_sq' h' (by positivity)).2
  linarith

/-- A nonempty vertex set `W` in which every vertex has at least `δ` neighbours inside `W` has
at least `n (δ - λ) / d` vertices, for a `d`-regular `λ`-spectral expander. -/
theorem le_card_of_minDegree [Nonempty V] (hd : G.IsRegularOfDegree d) (hd0 : 0 < d)
    {lam : ℝ} (hlam : 0 ≤ lam) (hG : IsSpectralExpander G lam) {W : Finset V}
    (hW0 : W.Nonempty) {δ : ℝ} (hW : ∀ w ∈ W, δ ≤ (G.neighborFinset w ∩ W).card) :
    Fintype.card V * (δ - lam) / d ≤ W.card := by
  have hlow : δ * W.card ≤ bil G (ind W) (ind W) := by
    rw [bil_ind]
    calc δ * W.card = ∑ _w ∈ W, δ := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := Finset.sum_le_sum hW
  have hup := bil_ind_self_le hd hlam hG W
  have hn0 : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < W.card := by exact_mod_cast hW0.card_pos
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  -- divide `δ |W| ≤ d |W|² / n + λ |W|` by `|W|`
  have key : δ ≤ d * W.card / Fintype.card V + lam := by
    have : δ * W.card ≤ (d * W.card / Fintype.card V + lam) * W.card := by
      calc δ * W.card ≤ _ := hlow
        _ ≤ _ := hup
        _ = (d * W.card / Fintype.card V + lam) * W.card := by ring
    exact le_of_mul_le_mul_right this hW
  rw [div_le_iff₀ hd0']
  have : d * (W.card : ℝ) / Fintype.card V * Fintype.card V = d * W.card := by
    field_simp
  nlinarith

end ExpanderMixing

namespace TannerCode

open ExpanderMixing

variable {V : Type*} {G : SimpleGraph V} {K : Type*} [Field K]

variable (G) in
/-- The symbols a word on the edges of `G` puts on the edges at `v`, indexed by the
neighbours of `v`. -/
def localView (x : G.edgeSet → K) (v : V) : G.neighborSet v → K :=
  fun u => x ⟨s(v, u), (SimpleGraph.mem_edgeSet G).2 u.property⟩

/-- The Tanner code of a graph and local codes: the words on the edges whose local view at
every vertex `v` lies in `C v`. -/
def tannerCode (C : ∀ v, LinearCode K (G.neighborSet v)) : LinearCode K G.edgeSet where
  carrier := {x | ∀ v, localView G x v ∈ C v}
  add_mem' hx hy v := (C v).add_mem (hx v) (hy v)
  zero_mem' v := (C v).zero_mem
  smul_mem' c _ hx v := (C v).smul_mem c (hx v)

theorem mem_tannerCode {C : ∀ v, LinearCode K (G.neighborSet v)} {x : G.edgeSet → K} :
    x ∈ tannerCode C ↔ ∀ v, localView G x v ∈ C v := Iff.rfl

variable (G) in
/-- The local view at `v` as a linear map. -/
def localViewₗ (v : V) : (G.edgeSet → K) →ₗ[K] (G.neighborSet v → K) where
  toFun x := localView G x v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- **Rate of Tanner codes**: each vertex imposes at most `deg v - dim C v` linear constraints,
so `|E| ≤ dim (tannerCode C) + ∑ᵥ (deg v - dim C v)`. For a `d`-regular graph with local
codes of rate `r` this gives rate at least `2 r - 1`. -/
theorem card_edgeSet_le_finrank_tannerCode [Fintype V] [DecidableRel G.Adj]
    (C : ∀ v, LinearCode K (G.neighborSet v)) :
    Fintype.card G.edgeSet ≤
      Module.finrank K (tannerCode C) + ∑ v, (G.degree v - Module.finrank K (C v)) := by
  let f : (G.edgeSet → K) →ₗ[K] ∀ v, (G.neighborSet v → K) ⧸ C v :=
    LinearMap.pi fun v => (C v).mkQ ∘ₗ localViewₗ G v
  have hker : LinearMap.ker f = tannerCode C := by
    ext x
    simp only [LinearMap.mem_ker, f, funext_iff, LinearMap.pi_apply, LinearMap.coe_comp,
      Function.comp_apply, Submodule.mkQ_apply, Pi.zero_apply, Submodule.Quotient.mk_eq_zero,
      mem_tannerCode]
    rfl
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  rw [hker, Module.finrank_pi] at hrn
  have hrange : Module.finrank K (LinearMap.range f) ≤
      ∑ v, (G.degree v - Module.finrank K (C v)) := by
    refine (Submodule.finrank_le _).trans ?_
    rw [Module.finrank_pi_fintype]
    refine Finset.sum_le_sum fun v _ => ?_
    have := (C v).finrank_quotient_add_finrank
    rw [Module.finrank_pi, SimpleGraph.card_neighborSet_eq_degree] at this
    omega
  omega

variable [Fintype V] [DecidableRel G.Adj] [DecidableEq K]

/-- The local weight at `v` counts the darts out of `v` that carry a nonzero symbol. -/
theorem hammingNorm_localView [DecidableEq V] (x : G.edgeSet → K) (v : V) :
    hammingNorm (localView G x v) =
      #{d : G.Dart | d.fst = v ∧ x ⟨d.edge, d.edge_mem⟩ ≠ 0} := by
  unfold hammingNorm
  refine Finset.card_bij (fun u _ => G.dartOfNeighborSet v u) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    exact ⟨rfl, hu⟩
  · intro u _ w _ h
    exact G.dartOfNeighborSet_injective v h
  · intro d hd
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
    obtain ⟨hdv, hd⟩ := hd
    refine ⟨⟨d.snd, by rw [← hdv]; exact d.adj⟩, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      subst hdv
      exact hd
    · subst hdv
      rfl

/-- Each edge is seen from both of its ends: the local weights add up to twice the weight. -/
theorem sum_hammingNorm_localView (x : G.edgeSet → K) :
    ∑ v, hammingNorm (localView G x v) = 2 * hammingNorm x := by
  classical
  simp only [hammingNorm_localView]
  have h1 : #{d : G.Dart | x ⟨d.edge, d.edge_mem⟩ ≠ 0} =
      ∑ v, #{d : G.Dart | d.fst = v ∧ x ⟨d.edge, d.edge_mem⟩ ≠ 0} := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun d : G.Dart => d.fst) (t := Finset.univ)
      (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _))]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.filter_filter]
    congr 1
    ext d
    simp [and_comm]
  have h2 : #{d : G.Dart | x ⟨d.edge, d.edge_mem⟩ ≠ 0} = 2 * hammingNorm x := by
    unfold hammingNorm
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun d : G.Dart => (⟨d.edge, d.edge_mem⟩ : G.edgeSet))
      (t := {e : G.edgeSet | x e ≠ 0})]
    · rw [mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun e he => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
      rw [Finset.filter_filter, ← G.dart_edge_fiber_card e.val e.property]
      congr 1
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨-, h⟩
        exact congrArg Subtype.val h
      · intro h
        have : (⟨d.edge, d.edge_mem⟩ : G.edgeSet) = e := Subtype.ext h
        exact ⟨this ▸ he, this⟩
    · intro d hd
      simpa using hd
  rw [← h1, h2]

/-- **Distance of Tanner codes** (Sipser–Spielman, Zémor): if every local code has distance at
least `δ` and `G` is a `d`-regular `λ`-spectral expander on `n` vertices, every nonzero
codeword has weight at least `n δ (δ - λ) / (2 d)`. -/
theorem le_hammingNorm [Nonempty V] {d : ℕ} (hd : G.IsRegularOfDegree d) (hd0 : 0 < d)
    {lam : ℝ} (hlam : 0 ≤ lam) (hG : IsSpectralExpander G lam) {δ : ℕ}
    {C : ∀ v, LinearCode K (G.neighborSet v)}
    (hC : ∀ v, ∀ y ∈ C v, y ≠ 0 → δ ≤ hammingNorm y)
    {x : G.edgeSet → K} (hx : x ∈ tannerCode C) (hx0 : x ≠ 0) :
    Fintype.card V * δ * (δ - lam) / (2 * d) ≤ hammingNorm x := by
  classical
  set W : Finset V := {v | localView G x v ≠ 0}
  have hsum := sum_hammingNorm_localView x
  -- vertices outside `W` see weight zero
  have hsumW : ∑ v ∈ W, hammingNorm (localView G x v) = 2 * hammingNorm x := by
    rw [← hsum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · rw [not_not.1 h, hammingNorm_zero]
  have hW0 : W.Nonempty := by
    rw [← Finset.ne_empty_iff_nonempty]
    intro h
    rw [h, Finset.sum_empty] at hsumW
    exact hx0 (hammingNorm_eq_zero.1 (by omega))
  -- every nonzero local view has weight at least `δ`, all inside `W`
  have hloc : ∀ w ∈ W, δ ≤ hammingNorm (localView G x w) := by
    intro w hw
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hw
    exact hC w _ (hx w) hw
  have hdeg : ∀ w ∈ W, (δ : ℝ) ≤ (G.neighborFinset w ∩ W).card := by
    intro w hw
    have h1 := hloc w hw
    have h2 : hammingNorm (localView G x w) ≤ (G.neighborFinset w ∩ W).card := by
      unfold hammingNorm
      refine Finset.card_le_card_of_injOn (fun u => u.val) ?_ ?_
      · intro u hu
        simp only [Finset.coe_filter, Finset.mem_univ, true_and] at hu
        simp only [Finset.coe_inter, Set.mem_inter_iff, SimpleGraph.coe_neighborFinset,
          Finset.mem_coe, W, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨u.property, ?_⟩
        intro h0
        have : localView G x u.val ⟨w, G.adj_symm u.property⟩ = 0 := by rw [h0]; rfl
        apply hu
        rw [← this]
        unfold localView
        congr 2
        exact Sym2.eq_swap
      · intro u _ w _ h
        exact Subtype.ext h
    exact_mod_cast h1.trans h2
  have hcard := le_card_of_minDegree hd hd0 hlam hG hW0 hdeg
  have hlow : (δ : ℝ) * W.card ≤ 2 * hammingNorm x := by
    have : δ * W.card ≤ 2 * hammingNorm x := by
      rw [← hsumW, mul_comm, ← smul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum hloc
    exact_mod_cast this
  have hd0' : (0 : ℝ) < d := by exact_mod_cast hd0
  have hδ : (0 : ℝ) ≤ δ := Nat.cast_nonneg _
  rw [div_le_iff₀ (by positivity)]
  have h3 : (δ : ℝ) * (Fintype.card V * (δ - lam) / d) ≤ δ * W.card :=
    mul_le_mul_of_nonneg_left hcard hδ
  have h4 : (δ : ℝ) * (Fintype.card V * (δ - lam) / d) * d =
      Fintype.card V * δ * (δ - lam) := by
    field_simp
  nlinarith

end TannerCode
