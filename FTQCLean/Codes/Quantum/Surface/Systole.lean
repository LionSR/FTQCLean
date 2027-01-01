/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Codes.Quantum.Surface.KleinQuartic

/-!
# Lower bounds on the systole of a surface code from local potentials

The `Z`-distance of the surface code of a combinatorial map is the length of the shortest
simple loop that is not a boundary (`CombinatorialMap.zDistance_eq_iInf_simpleLoop`). This file
gives a certificate for a **lower** bound `L ≤ d_Z`, checkable by finitely many local tests:

* **cocycles detecting homology.** Cocycles `x_i` (`H_Z x_i = 0`) and cycles `z_j`
  (`H_X z_j = 0`) with `z_j · x_i = δ_ij`, as many as the logical qubits. Then a cycle is a
  boundary as soon as it is orthogonal to every `x_i` (`CSSCode.mem_C_Z_of_dotProduct_eq_zero`,
  for any CSS code): the pairing of homology with cohomology is perfect.
* **local potentials.** For every vertex `a`, a function `t_a` on the vertices, `0` at `a` and
  changing by at most one along every edge (so `t_a ≤` graph distance from `a`), and a potential
  `f_a` with `x_i(e) = f_a(u) + f_a(w)` on every edge `e = uw` with `t_a(u) + t_a(w) + 2 ≤ L`.

A simple loop of length `ℓ < L` through `a` has every edge `uw` within `t_a(u) + t_a(w) + 1 ≤ ℓ`
(`LabelledCycles.walk_potential_bound`, walking along the loop in both directions), so its
overlap with `x_i` is `Σ (f_a(u) + f_a(w)) = 0`: every vertex of a loop meets it twice. Hence
the loop is a boundary, and `L ≤ d_Z` (`CombinatorialMap.le_zDistance_of_potential`). The `X`
distance is the `Z` distance of the dual map.

The dart-level form `CombinatorialMap.le_zDistance_of_dartPotential` takes the potentials as
tables indexed by vertex numbers, so that all hypotheses are decidable statements about darts.

Source: N. P. Breuckmann and J. N. Eberhardt, *Quantum low-density parity-check codes*,
arXiv:2103.06309v2, §3.1.1 (L340–345, Fig. 5: the distance of a hyperbolic surface code is the
length of the shortest homologically nontrivial loop); D. Gottesman, *Surviving as a Quantum
Computer in a Classical World* (2026 draft), §17.1.4.

## Main statements

* `CSSCode.mem_C_Z_of_dotProduct_eq_zero`: a dual basis of cocycles detects homology.
* `LabelledCycles.walk_potential_bound`: potentials along a walk.
* `CombinatorialMap.exists_potential_bound_of_isSimpleLoop`: the bound on a simple loop.
* `CombinatorialMap.le_zDistance_of_potential`: `L ≤ d_Z` from cocycles and potentials.
* `CombinatorialMap.le_zDistance_of_dartPotential`: the same from dart-level tables.
-/

open Equiv Equiv.Perm Finset Matrix

namespace CSSCode

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

/-- **A dual basis of cocycles detects homology** (the perfect pairing of homology and
cohomology; Breuckmann–Eberhardt, arXiv:2103.06309v2, §2.3, L250–260: logical `Z` operators are
the homology classes, logical `X` operators the cohomology classes). If `x_i ∈ C_Zᗮ` and
`z_j ∈ C_Xᗮ` satisfy `z_j · x_i = δ_ij` and there are as many as logical qubits, then every
`z ∈ C_Xᗮ` orthogonal to all `x_i` lies in `C_Z`. -/
theorem mem_C_Z_of_dotProduct_eq_zero (C : CSSCode ι) (x z : κ → ι → F2)
    (hx : ∀ i, x i ∈ C.C_Z.dual) (hz : ∀ j, z j ∈ C.C_X.dual)
    (hzx : ∀ i j, z j ⬝ᵥ x i = if i = j then 1 else 0)
    (hk : C.toStabCode.numLogical = Fintype.card κ) {y : ι → F2} (hy : y ∈ C.C_X.dual)
    (hyx : ∀ i, y ⬝ᵥ x i = 0) : y ∈ C.C_Z := by
  classical
  let Φ : (ι → F2) →ₗ[F2] (κ → F2) :=
    { toFun := fun v i ↦ v ⬝ᵥ x i
      map_add' := fun v w ↦ by funext i; simp [add_dotProduct]
      map_smul' := fun c v ↦ by funext i; simp [smul_dotProduct] }
  let Ψ := Φ.comp C.C_X.dual.subtype
  have hsurj : Function.Surjective Ψ := by
    intro w
    refine ⟨⟨∑ j, w j • z j, Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (hz j)⟩, ?_⟩
    funext i
    change (∑ j, w j • z j) ⬝ᵥ x i = w i
    rw [sum_dotProduct]
    simp only [smul_dotProduct, hzx, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq]
    simp
  have hle : C.C_Z.comap C.C_X.dual.subtype ≤ LinearMap.ker Ψ := by
    intro v hv
    rw [LinearMap.mem_ker]
    funext i
    exact (LinearCode.mem_dual.1 (hx i)) _ hv
  have hrank := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_fintype_fun_eq_card] at hrank
  have h1 := (Submodule.comapSubtypeEquivOfLe C.C_Z_le_C_X_dual).finrank_eq
  have h2 := LinearCode.finrank_dual_add_finrank C.C_X
  have h3 := C.numLogical_toStabCode_add
  have heq : C.C_Z.comap C.C_X.dual.subtype = LinearMap.ker Ψ :=
    Submodule.eq_of_le_of_finrank_eq hle (by omega)
  have hmem : (⟨y, hy⟩ : C.C_X.dual) ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker]
    funext i
    exact hyx i
  rw [← heq] at hmem
  exact hmem

end CSSCode

namespace LabelledCycles

variable {ι V : Type*} [DecidableEq V]

omit [DecidableEq V] in
/-- **Potentials along a walk.** Let `t` change by at most one across every edge. Along a walk
`u ⇝ v` whose edges are the footprints of the labels `ls`, `t v ≤ t u + ℓ`, `t u ≤ t v + ℓ`
(`ℓ` the length), and every traversed edge `i` satisfies
`t (ends i).1 + t (ends i).2 + 1 ≤ t u + t v + ℓ` (Breuckmann–Eberhardt, arXiv:2103.06309v2,
§3.1.1, L340–345: an edge of a short loop is close to every vertex of the loop). -/
theorem walk_potential_bound (ends : ι → V × V) (t : V → ℕ)
    (ht : ∀ i, t (ends i).1 ≤ t (ends i).2 + 1 ∧ t (ends i).2 ≤ t (ends i).1 + 1) :
    ∀ {u v : V} (p : (⊤ : SimpleGraph V).Walk u v) (ls : List ι),
      ls.map (footprint ends) = p.edges →
        (t v ≤ t u + p.length ∧ t u ≤ t v + p.length) ∧
          ∀ i ∈ ls, t (ends i).1 + t (ends i).2 + 1 ≤ t u + t v + p.length := by
  intro u v p
  induction p with
  | nil =>
    intro ls h
    rw [SimpleGraph.Walk.edges_nil, List.map_eq_nil_iff] at h
    subst h
    simp
  | @cons u w v hadj q ih =>
    intro ls h
    cases ls with
    | nil => simp at h
    | cons i ls =>
      rw [List.map_cons, SimpleGraph.Walk.edges_cons, List.cons.injEq] at h
      obtain ⟨⟨h1, h2⟩, h3⟩ := ih ls h.2
      have huw : t u ≤ t w + 1 ∧ t w ≤ t u + 1 := by
        have hi := ht i
        rcases Sym2.eq_iff.mp h.1 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b] at hi; exact hi
        · rw [a, b] at hi; exact ⟨hi.2, hi.1⟩
      have hi' : t (ends i).1 + t (ends i).2 = t u + t w := by
        rcases Sym2.eq_iff.mp h.1 with ⟨a, b⟩ | ⟨a, b⟩
        · rw [a, b]
        · rw [a, b, add_comm]
      rw [SimpleGraph.Walk.length_cons]
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.1 hj with rfl | hj
      · omega
      · have := h3 j hj
        omega

end LabelledCycles

namespace SurfaceCode

namespace CombinatorialMap

variable {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialMap D)

/-- **Every edge of a simple loop is close to one of its vertices.** For every family of
potentials `t_a`, vanishing at `a` and changing by at most one across every edge, some vertex
`a` of a simple loop `C` satisfies `t_a(u) + t_a(w) + 1 ≤ |C|` for every edge `uw` of `C`
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L340–345). -/
theorem exists_potential_bound_of_isSimpleLoop (t : M.Vertex → M.Vertex → ℕ)
    (ht0 : ∀ a, t a a = 0)
    (hlip : ∀ a e, t a (M.ends e).1 ≤ t a (M.ends e).2 + 1 ∧
      t a (M.ends e).2 ≤ t a (M.ends e).1 + 1)
    {C : Finset M.Edge} (hC : M.IsSimpleLoop C) :
    ∃ a, ∀ e ∈ C, t a (M.ends e).1 + t a (M.ends e).2 + 1 ≤ C.card := by
  rcases hC with ⟨e, rfl, he⟩ | ⟨r, hrC, hne, p, -, ls, hls, hnd, hC⟩
  · refine ⟨(M.ends e).1, fun e' he' ↦ ?_⟩
    rw [Finset.mem_singleton] at he'
    subst he'
    rw [← he, ht0, card_singleton]
  · refine ⟨(M.ends r).1, fun e he ↦ ?_⟩
    obtain ⟨⟨hb, -⟩, hedge⟩ :=
      LabelledCycles.walk_potential_bound M.ends (t (M.ends r).1) (hlip _) p ls hls
    have hlen : p.length = ls.length := by
      rw [← SimpleGraph.Walk.length_edges, ← hls, List.length_map]
    have hcard : C.card = ls.length + 1 := by
      rw [← hC, List.toFinset_card_of_nodup hnd, List.length_cons]
    have hpos : 0 < p.length := by
      rcases Nat.eq_zero_or_pos p.length with h | h
      · exact absurd (SimpleGraph.Walk.eq_of_length_eq_zero h) hne
      · exact h
    have h0 := ht0 (M.ends r).1
    rw [← hC, List.mem_toFinset, List.mem_cons] at he
    rcases he with he | he
    · subst he
      have := (hlip (M.ends e).1 e).1
      omega
    · have := hedge e he
      have := (hlip (M.ends r).1 r).2
      omega

/-- **Short loops are orthogonal to locally exact cocycles.** If `x(e) = f_a(u) + f_a(w)` on
every edge `uw` with `t_a(u) + t_a(w) + 2 ≤ L`, then every simple loop of length less than `L`
has even overlap with `x` (Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L340–345). -/
theorem indicator_dotProduct_eq_zero_of_potential {L : ℕ} (x : M.Edge → F2)
    (t : M.Vertex → M.Vertex → ℕ) (f : M.Vertex → M.Vertex → F2) (ht0 : ∀ a, t a a = 0)
    (hlip : ∀ a e, t a (M.ends e).1 ≤ t a (M.ends e).2 + 1 ∧
      t a (M.ends e).2 ≤ t a (M.ends e).1 + 1)
    (hpot : ∀ a e, t a (M.ends e).1 + t a (M.ends e).2 + 2 ≤ L →
      x e = f a (M.ends e).1 + f a (M.ends e).2)
    {C : Finset M.Edge} (hC : M.IsSimpleLoop C) (hCL : C.card < L) :
    F2.indicator C ⬝ᵥ x = 0 := by
  obtain ⟨a, ha⟩ := M.exists_potential_bound_of_isSimpleLoop t ht0 hlip hC
  have hdot : F2.indicator C ⬝ᵥ x = ∑ e ∈ C, x e := by
    simp only [dotProduct, F2.indicator, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_mem, univ_inter]
  have hmark : ∀ e ∈ C, x e = f a ⬝ᵥ LabelledCycles.edgeMark M.ends e := by
    intro e he
    rw [hpot a e (by have := ha e he; omega), LabelledCycles.edgeMark, EndpointPairing.mark,
      dotProduct_add, dotProduct_single, dotProduct_single, mul_one, mul_one]
  have hcyc : ∑ e ∈ C, LabelledCycles.edgeMark M.ends e = 0 := by
    rw [← starCheck_mulVec_indicator]
    exact M.starCheck_mulVec_indicator_of_isSimpleLoop hC
  rw [hdot, Finset.sum_congr rfl hmark, ← dotProduct_sum, hcyc, dotProduct_zero]

/-- **A lower bound on the `Z`-distance of a surface code from local potentials**
(Breuckmann–Eberhardt, arXiv:2103.06309v2, §3.1.1, L340–345 and Fig. 5; Gottesman, §17.1.4).
Let `x_i` be cocycles and `z_j` cycles in duality, as many as the logical qubits, and for every
vertex `a` let `t_a` vanish at `a` and change by at most one across every edge, with
`x_i(e) = f_a(u)_i + f_a(w)_i` on every edge `uw` with `t_a(u) + t_a(w) + 2 ≤ L`. Then every
homologically nontrivial loop has length at least `L`: `L ≤ d_Z`. -/
theorem le_zDistance_of_potential {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
    (x z : κ → M.Edge → F2) (hx : ∀ i, M.faceCheck *ᵥ x i = 0)
    (hz : ∀ j, M.starCheck *ᵥ z j = 0) (hzx : ∀ i j, z j ⬝ᵥ x i = if i = j then 1 else 0)
    (hk : M.code.toStabCode.numLogical = Fintype.card κ)
    (t : M.Vertex → M.Vertex → ℕ) (f : M.Vertex → M.Vertex → κ → F2) (ht0 : ∀ a, t a a = 0)
    (hlip : ∀ a e, t a (M.ends e).1 ≤ t a (M.ends e).2 + 1 ∧
      t a (M.ends e).2 ≤ t a (M.ends e).1 + 1)
    (hpot : ∀ a e, t a (M.ends e).1 + t a (M.ends e).2 + 2 ≤ L →
      ∀ i, x i e = f a (M.ends e).1 i + f a (M.ends e).2 i) :
    (L : ℕ∞) ≤ M.code.zDistance := by
  rw [zDistance_eq_iInf_simpleLoop]
  refine le_iInf fun ⟨C, hC, hnt⟩ ↦ ?_
  by_contra hlt
  have hCL : C.card < L := by exact_mod_cast not_le.1 hlt
  apply hnt
  rw [← mem_C_Z_iff]
  refine M.code.mem_C_Z_of_dotProduct_eq_zero x z (fun i ↦ (M.mem_dual_C_Z_iff _).2 (hx i))
    (fun j ↦ (M.mem_dual_C_X_iff _).2 (hz j)) hzx hk
    ((M.mem_dual_C_X_iff _).2 (M.starCheck_mulVec_indicator_of_isSimpleLoop hC)) fun i ↦ ?_
  exact M.indicator_dotProduct_eq_zero_of_potential (x i) t (fun a v ↦ f a v i) ht0 hlip
    (fun a e h ↦ hpot a e h i) hC hCL

/-! ### Dart-level certificates -/

omit [Fintype D] [DecidableEq D] in
/-- A function invariant under `σ` is constant on the cycles of `σ`. -/
theorem eq_of_sameCycle_of_invariant [Finite D] {β : Type*} {π : Perm D} (g : D → β)
    (hg : ∀ d, g (π d) = g d) {d d' : D} (h : SameCycle π d d') : g d' = g d := by
  obtain ⟨i, -, hi⟩ := h.exists_pow_eq'
  rw [← hi]
  clear hi
  induction i with
  | zero => rfl
  | succ i ih => rw [pow_succ', Perm.mul_apply, hg, ih]

/-- The function on vertices induced by a vertex numbering of the darts. -/
theorem vid_out_orbit {β : Type*} (vid : D → β) (hvid : ∀ d, vid (M.σ d) = vid d) (d : D) :
    vid (orbit M.σ d).out = vid d :=
  eq_of_sameCycle_of_invariant vid hvid (orbit_eq_orbit_iff.1 (Quotient.out_eq _)).symm

/-- **A lower bound on the `Z`-distance from dart-level tables** (Breuckmann–Eberhardt,
arXiv:2103.06309v2, §3.1.1, L340–345 and Fig. 5). The cocycles and cycles are the edge sets of
dart sets `S i` and `Z j` (`Z j` with at most one dart per edge); the vertices are numbered by
`vid : D → ℕ`, invariant under `σ`, with values below `N`; `T a v` and `F a v` are the
potentials of the vertex numbered `a` at the vertex numbered `v`, and `X i d` is the value
of the `i`-th cocycle on the edge of the dart `d`. All hypotheses but `hk` are statements
about darts, decidable for an explicit map. -/
theorem le_zDistance_of_dartPotential {κ : Type*} [Fintype κ] [DecidableEq κ] {L : ℕ}
    (S Z : κ → Finset D)
    (hZ : ∀ j, ∀ d ∈ Z j, M.α d ∉ Z j)
    (hx : ∀ i, M.faceCheck *ᵥ F2.indicator (M.edgesOf (S i)) = 0)
    (hz : ∀ j, M.starCheck *ᵥ F2.indicator (M.edgesOf (Z j)) = 0)
    (hzx : ∀ i j, (∑ d ∈ Z j, if d ∈ S i ∨ M.α d ∈ S i then (1 : F2) else 0) =
      if i = j then 1 else 0)
    (hk : M.code.toStabCode.numLogical = Fintype.card κ)
    (N : ℕ) (vid : D → ℕ) (hvid : ∀ d, vid (M.σ d) = vid d) (hN : ∀ d, vid d < N)
    (T : ℕ → ℕ → ℕ) (F : ℕ → ℕ → κ → F2) (X : κ → D → F2)
    (hX : ∀ i d, X i d = if d ∈ S i ∨ M.α d ∈ S i then 1 else 0)
    (ht0 : ∀ d, T (vid d) (vid d) = 0)
    (hlip : ∀ a < N, ∀ d, T a (vid d) ≤ T a (vid (M.α d)) + 1)
    (hpot : ∀ a < N, ∀ d, T a (vid d) + T a (vid (M.α d)) + 2 ≤ L →
      ∀ i, X i d = F a (vid d) i + F a (vid (M.α d)) i) :
    (L : ℕ∞) ≤ M.code.zDistance := by
  have hends1 : ∀ e : M.Edge, vid (M.ends e).1.out = vid e.out := fun e ↦
    M.vid_out_orbit vid hvid _
  have hends2 : ∀ e : M.Edge, vid (M.ends e).2.out = vid (M.α e.out) := fun e ↦
    M.vid_out_orbit vid hvid _
  have hxe : ∀ i (e : M.Edge), F2.indicator (M.edgesOf (S i)) e = X i e.out := by
    intro i e
    conv_lhs => rw [← Quotient.out_eq e]
    rw [hX]
    simp only [F2.indicator, M.mem_edgesOf]
  refine M.le_zDistance_of_potential (fun i ↦ F2.indicator (M.edgesOf (S i)))
    (fun j ↦ F2.indicator (M.edgesOf (Z j))) hx hz ?_ hk
    (fun a v ↦ T (vid a.out) (vid v.out)) (fun a v ↦ F (vid a.out) (vid v.out))
    (fun a ↦ ht0 _) (fun a e ↦ ?_) (fun a e h i ↦ ?_)
  · intro i j
    rw [M.indicator_dotProduct_indicator _ (hZ j), hzx]
  · simp only [hends1, hends2]
    refine ⟨hlip _ (hN _) _, ?_⟩
    have := hlip _ (hN a.out) (M.α e.out)
    rwa [M.α_α] at this
  · simp only [hends1, hends2] at h ⊢
    rw [hxe]
    exact hpot _ (hN _) _ h i

end CombinatorialMap

end SurfaceCode
