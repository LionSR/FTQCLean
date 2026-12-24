/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Rat.Defs

/-!
# The perfect graph theorem

A graph is *perfect* if every induced subgraph `G[s]` can be properly coloured with `ω(G[s])`
colours, its clique number.

**Theorem** (`PerfectGraph.perfect_iff`, Lovász 1972). `G` is perfect if and only if
`|s| ≤ α(G[s]) ω(G[s])` for every vertex set `s`.

**Corollary** (`PerfectGraph.perfect_compl_iff`, the weak perfect graph theorem, Lovász 1972,
conjectured by Berge 1961). The complement of a perfect graph is perfect: the condition
`|s| ≤ α ω` is symmetric under complementation, which exchanges `α` and `ω`.

**Proof** (Gasparian 1996). A perfect graph satisfies `|s| ≤ χ α = ω α`, as colour classes are
independent. Conversely let `s` be a minimal vertex set that cannot be coloured with
`ω = ω(G[s])` colours, and `α = α(G[s])`.

* If `A ⊆ s` is independent and nonempty, then `ω(G[s ∖ A]) = ω`: otherwise colour `s ∖ A` with
  `ω - 1` colours and give `A` the last one (`PerfectGraph.exists_clique_sdiff`).
* Take a maximum independent set `A₀` and, for each `v ∈ A₀`, colour `s - v` with `ω` colours,
  with colour classes `A_{v,1}, …, A_{v,ω}`; all are nonempty, else `v` could take the missing
  colour. This gives a family of `α ω + 1` nonempty independent sets.
* A maximum clique `C` meets every member of the family at most once and in total `α ω` times
  (`PerfectGraph.sum_card_inter`), so it misses exactly one member. Choosing for each member
  `A_i` a maximum clique `C_i ⊆ s ∖ A_i`, the incidence matrices satisfy `M Nᵀ = J - I`, which
  is invertible. Hence `α ω + 1 = rank (J - I) ≤ rank M ≤ |s| ≤ α ω`, a contradiction.

## References

* L. Lovász, *Normal hypergraphs and the perfect graph conjecture*, Discrete Math. 2 (1972), and
  *A characterization of perfect graphs*, J. Combin. Theory Ser. B 13 (1972).
* G. S. Gasparian, *Minimal imperfect graphs: a simple approach*, Combinatorica 16 (1996).
-/

open Finset

namespace PerfectGraph

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- `t` is a clique. -/
def Clq (t : Finset V) : Prop := ∀ u ∈ t, ∀ v ∈ t, u ≠ v → G.Adj u v

/-- `t` is independent. -/
def Ind (t : Finset V) : Prop := ∀ u ∈ t, ∀ v ∈ t, ¬ G.Adj u v

instance (t : Finset V) : Decidable (Clq G t) := by unfold Clq; infer_instance

instance (t : Finset V) : Decidable (Ind G t) := by unfold Ind; infer_instance

/-- The clique number `ω(G[s])`. -/
def omega (s : Finset V) : ℕ := {t ∈ s.powerset | Clq G t}.sup card

/-- The independence number `α(G[s])`. -/
def alpha (s : Finset V) : ℕ := {t ∈ s.powerset | Ind G t}.sup card

/-- `G[s]` can be properly coloured with `k` colours. -/
def Col (s : Finset V) (k : ℕ) : Prop :=
  ∃ f : V → ℕ, (∀ v ∈ s, f v < k) ∧ ∀ u ∈ s, ∀ v ∈ s, G.Adj u v → f u ≠ f v

/-- `G` is perfect: every induced subgraph is `ω`-colourable. -/
def Perfect : Prop := ∀ s : Finset V, Col G s (omega G s)

variable {G}

theorem card_le_omega {s t : Finset V} (hts : t ⊆ s) (ht : Clq G t) : #t ≤ omega G s :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hts, ht⟩)

theorem card_le_alpha {s t : Finset V} (hts : t ⊆ s) (ht : Ind G t) : #t ≤ alpha G s :=
  le_sup (f := card) (mem_filter.2 ⟨mem_powerset.2 hts, ht⟩)

theorem exists_clique (s : Finset V) : ∃ t ⊆ s, Clq G t ∧ #t = omega G s := by
  obtain ⟨t, ht, h⟩ := exists_mem_eq_sup {t ∈ s.powerset | Clq G t}
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset s, by simp [Clq]⟩⟩ card
  rw [mem_filter, mem_powerset] at ht
  exact ⟨t, ht.1, ht.2, h.symm⟩

theorem exists_indep (s : Finset V) : ∃ t ⊆ s, Ind G t ∧ #t = alpha G s := by
  obtain ⟨t, ht, h⟩ := exists_mem_eq_sup {t ∈ s.powerset | Ind G t}
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset s, by simp [Ind]⟩⟩ card
  rw [mem_filter, mem_powerset] at ht
  exact ⟨t, ht.1, ht.2, h.symm⟩

theorem omega_mono {s t : Finset V} (h : t ⊆ s) : omega G t ≤ omega G s := by
  obtain ⟨c, hc, hcl, hcard⟩ := exists_clique (G := G) t
  rw [← hcard]
  exact card_le_omega (hc.trans h) hcl

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Col.mono {s : Finset V} {k k' : ℕ} (h : Col G s k) (hk : k ≤ k') : Col G s k' := by
  obtain ⟨f, hfk, hf⟩ := h
  exact ⟨f, fun v hv => (hfk v hv).trans_le hk, hf⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem Col.subset {s t : Finset V} {k : ℕ} (h : Col G s k) (hts : t ⊆ s) : Col G t k := by
  obtain ⟨f, hfk, hf⟩ := h
  exact ⟨f, fun v hv => hfk v (hts hv), fun u hu v hv => hf u (hts hu) v (hts hv)⟩

omit [Fintype V] [DecidableRel G.Adj] in
theorem card_inter_le_one {C A : Finset V} (hC : Clq G C) (hA : Ind G A) : #(C ∩ A) ≤ 1 := by
  rw [card_le_one]
  intro u hu v hv
  rw [mem_inter] at hu hv
  by_contra huv
  exact hA u hu.2 v hv.2 (hC u hu.1 v hv.1 huv)

/-- A `k`-colourable vertex set has at most `k α` vertices. -/
theorem card_le_of_col {s : Finset V} {k : ℕ} (h : Col G s k) : #s ≤ k * alpha G s := by
  obtain ⟨f, hfk, hf⟩ := h
  rw [card_eq_sum_card_fiberwise (f := f) (t := range k) (fun v hv => mem_range.2 (hfk v hv))]
  calc ∑ j ∈ range k, #{v ∈ s | f v = j} ≤ ∑ _j ∈ range k, alpha G s := by
        refine sum_le_sum fun j _ => card_le_alpha (filter_subset _ _) ?_
        intro u hu v hv huv
        rw [mem_filter] at hu hv
        exact hf u hu.1 v hv.1 huv (hu.2.trans hv.2.symm)
    _ = k * alpha G s := by simp

/-- **The easy direction.** In a perfect graph, `|s| ≤ α(G[s]) ω(G[s])`. -/
theorem card_le_of_perfect (hG : Perfect G) (s : Finset V) :
    #s ≤ alpha G s * omega G s := by
  rw [mul_comm]
  exact card_le_of_col (hG s)


/-- The matrix `J - I` is invertible over `ℚ` when it has at least two rows. -/
theorem isUnit_P {ι : Type*} [Fintype ι] [DecidableEq ι] (hι : 2 ≤ Fintype.card ι) :
    IsUnit (Matrix.of fun i j : ι => if i = j then (0 : ℚ) else 1) := by
  set m : ℚ := (Fintype.card ι : ℚ) with hmdef
  have hm : m - 1 ≠ 0 := by
    have : (2 : ℚ) ≤ m := by rw [hmdef]; exact_mod_cast hι
    linarith
  refine (Matrix.isUnit_iff_isUnit_det _).2 (Matrix.isUnit_det_of_right_inverse
    (B := Matrix.of fun i j : ι => 1 / (m - 1) - if i = j then 1 else 0) ?_)
  ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have : ∀ k, (if i = k then (0:ℚ) else 1) * (1 / (m - 1) - if k = j then 1 else 0) =
      1 / (m - 1) - (if k = j then 1 else 0) - (if i = k then 1 / (m - 1) else 0) +
        (if i = k then (if k = j then 1 else 0) else 0) := by
    intro k; split_ifs <;> ring
  simp only [this, sum_add_distrib, sum_sub_distrib, sum_ite_eq', sum_ite_eq, mem_univ,
    ite_true, sum_const, card_univ, nsmul_eq_mul]
  split_ifs <;> field_simp <;> ring

omit [Fintype V] in
/-- **Gasparian's rank bound.** If `F i ⊆ s` and the sets `C j` satisfy
`|C j ∩ F i| = [i ≠ j]`, then the index type has at most `|s|` elements: the incidence matrices
multiply to the invertible matrix `J - I`. -/
theorem card_le_of_inter {ι : Type*} [Fintype ι] [DecidableEq ι]
    (s : Finset V) (F C : ι → Finset V) (hF : ∀ i, F i ⊆ s)
    (h : ∀ i j, #(C j ∩ F i) = if i = j then 0 else 1) (hι : 2 ≤ Fintype.card ι) :
    Fintype.card ι ≤ #s := by
  let M : Matrix ι s ℚ := Matrix.of fun i x => if (x : V) ∈ F i then 1 else 0
  let N : Matrix s ι ℚ := Matrix.of fun x j => if (x : V) ∈ C j then 1 else 0
  have hMN : M * N = Matrix.of fun i j : ι => if i = j then (0 : ℚ) else 1 := by
    ext i j
    simp only [M, N, Matrix.mul_apply, Matrix.of_apply, ite_mul, one_mul, zero_mul]
    rw [Finset.sum_coe_sort s (fun x => if x ∈ F i then (if x ∈ C j then (1:ℚ) else 0) else 0)]
    have : ∀ x, (if x ∈ F i then (if x ∈ C j then (1:ℚ) else 0) else 0) =
        if x ∈ C j ∩ F i then 1 else 0 := by
      intro x; simp only [mem_inter]; split_ifs <;> tauto
    simp only [this, sum_boole]
    rw [filter_mem_eq_inter, inter_eq_right.2 (inter_subset_right.trans (hF i)), h]
    split_ifs <;> simp
  have := (Matrix.rank_mul_le_left M N).trans (Matrix.rank_le_card_width M)
  rw [hMN, Matrix.rank_of_isUnit _ (isUnit_P hι)] at this
  simpa using this

omit [Fintype V] [DecidableRel G.Adj] in
/-- Adding an independent set as a new colour class. -/
theorem col_of_sdiff {s A : Finset V} {k : ℕ} (hA : Ind G A) (h : Col G (s \ A) k) :
    Col G s (k + 1) := by
  obtain ⟨f, hfk, hf⟩ := h
  refine ⟨fun v => if v ∈ A then k else f v, fun v hv => ?_, fun u hu v hv huv => ?_⟩
  · by_cases hvA : v ∈ A
    · simp [hvA]
    · simp only [hvA, ↓reduceIte]
      exact (hfk v (mem_sdiff.2 ⟨hv, hvA⟩)).trans (Nat.lt_succ_self k)
  · by_cases huA : u ∈ A <;> by_cases hvA : v ∈ A <;> simp only [huA, hvA, ↓reduceIte]
    · exact absurd huv (hA u huA v hvA)
    · exact (hfk v (mem_sdiff.2 ⟨hv, hvA⟩)).ne'
    · exact (hfk u (mem_sdiff.2 ⟨hu, huA⟩)).ne
    · exact hf u (mem_sdiff.2 ⟨hu, huA⟩) v (mem_sdiff.2 ⟨hv, hvA⟩) huv

omit [Fintype V] [DecidableRel G.Adj] in
/-- If a colouring of `s - v` leaves colour `j` unused, `v` can take colour `j`. -/
theorem col_of_erase {s : Finset V} {v : V} {k j : ℕ} {f : V → ℕ}
    (hfk : ∀ u ∈ s.erase v, f u < k)
    (hf : ∀ u ∈ s.erase v, ∀ w ∈ s.erase v, G.Adj u w → f u ≠ f w) (hj : j < k)
    (hempty : ∀ u ∈ s.erase v, f u ≠ j) : Col G s k := by
  refine ⟨Function.update f v j, fun u hu => ?_, fun u hu w hw huw => ?_⟩
  · by_cases huv : u = v
    · subst huv; simpa using hj
    · rw [Function.update_of_ne huv]; exact hfk u (mem_erase.2 ⟨huv, hu⟩)
  · by_cases huv : u = v <;> by_cases hwv : w = v
    · subst huv; subst hwv; exact absurd huw G.irrefl
    · subst huv
      rw [Function.update_self, Function.update_of_ne hwv]
      exact (hempty w (mem_erase.2 ⟨hwv, hw⟩)).symm
    · subst hwv
      rw [Function.update_self, Function.update_of_ne huv]
      exact hempty u (mem_erase.2 ⟨huv, hu⟩)
    · rw [Function.update_of_ne huv, Function.update_of_ne hwv]
      exact hf u (mem_erase.2 ⟨huv, hu⟩) w (mem_erase.2 ⟨hwv, hw⟩) huw

/-- The family of `α ω + 1` independent sets of Gasparian's argument: a maximum independent set
`A₀`, and the colour classes of colourings `g v` of `s - v`, `v ∈ A₀`. -/
def fam (s A₀ : Finset V) (g : V → V → ℕ) (k : ℕ) : Option (A₀ × Fin k) → Finset V
  | none => A₀
  | some p => {u ∈ s.erase p.1 | g p.1 u = p.2}

omit [Fintype V] in
theorem sum_card_inter_fam {s A₀ C : Finset V} {g : V → V → ℕ} {k : ℕ}
    (hg : ∀ v ∈ A₀, ∀ u ∈ s.erase v, g v u < k) (hC : C ⊆ s) :
    ∑ i, #(C ∩ fam s A₀ g k i) = #A₀ * #C := by
  have hv : ∀ v : A₀, ∑ j : Fin k, #(C ∩ fam s A₀ g k (some (v, j))) = #(C.erase v) := by
    intro v
    rw [card_eq_sum_card_fiberwise (f := g v) (t := range k) (s := C.erase v)
      (fun u hu => mem_range.2 (hg v v.property u (erase_subset_erase _ hC hu))),
      ← Fin.sum_univ_eq_sum_range (fun j => #{u ∈ C.erase v | g v u = j})]
    refine sum_congr rfl fun j _ => congrArg card ?_
    ext u
    simp only [fam, mem_inter, mem_filter, mem_erase]
    constructor
    · rintro ⟨huC, ⟨hu, -⟩, hgu⟩; exact ⟨⟨hu, huC⟩, hgu⟩
    · rintro ⟨⟨hu, huC⟩, hgu⟩; exact ⟨huC, ⟨hu, hC huC⟩, hgu⟩
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [hv]
  rw [sum_coe_sort A₀ (fun v => #(C.erase v))]
  have h1 : ∀ v, (if v ∈ C then 1 else 0) + #(C.erase v) = #C := by
    intro v
    split_ifs with h
    · rw [add_comm]; exact card_erase_add_one h
    · rw [erase_eq_of_notMem h, zero_add]
  have h2 : ∑ v ∈ A₀, (if v ∈ C then 1 else 0) = #(C ∩ fam s A₀ g k none) := by
    rw [sum_boole, filter_mem_eq_inter, inter_comm]
    rfl
  rw [← h2, ← sum_add_distrib, sum_congr rfl fun v _ => h1 v, sum_const, smul_eq_mul]

omit [Fintype V] [DecidableEq V] in
theorem eq_one_of_sum {ι : Type*} [Fintype ι] {t : ι → ℕ} {j : ι}
    (h1 : ∀ i, t i ≤ 1) (hj : t j = 0) (hsum : ∑ i, t i + 1 = Fintype.card ι) :
    ∀ i ≠ j, t i = 1 := by
  classical
  intro i hij
  by_contra hti
  have hti' : t i < 1 := lt_of_le_of_ne (h1 i) hti
  have hlt : ∑ i ∈ univ.erase j, t i < ∑ _i ∈ univ.erase j, 1 :=
    sum_lt_sum (fun i _ => h1 i) ⟨i, mem_erase.2 ⟨hij, mem_univ _⟩, hti'⟩
  rw [← add_sum_erase _ _ (mem_univ j), hj, zero_add] at hsum
  rw [sum_const, card_erase_of_mem (mem_univ _), card_univ, smul_eq_mul, mul_one] at hlt
  omega

/-- **Lovász's theorem**, the hard direction (proof by Gasparian). If `|s| ≤ α(G[s]) ω(G[s])` for
every `s`, then `G` is perfect. -/
theorem perfect_of_card_le (h : ∀ s : Finset V, #s ≤ alpha G s * omega G s) : Perfect G := by
  intro s
  induction s using Finset.strongInduction with
  | H s ih =>
  by_contra hs
  -- Every nonempty independent `A ⊆ s` misses some maximum clique.
  have ha : ∀ A ⊆ s, A.Nonempty → Ind G A → ∃ C ⊆ s \ A, Clq G C ∧ #C = omega G s := by
    intro A hAs hA hAi
    obtain ⟨C, hC, hCc, hCcard⟩ := exists_clique (G := G) (s \ A)
    refine ⟨C, hC, hCc, hCcard.trans (le_antisymm (omega_mono sdiff_subset) ?_)⟩
    by_contra hlt
    exact hs ((col_of_sdiff hAi (ih _ (sdiff_ssubset hAs hA))).mono (by omega))
  have hne : s.Nonempty := by
    rw [← ne_empty_iff_nonempty]
    rintro rfl
    exact hs ⟨fun _ => 0, by simp, by simp⟩
  obtain ⟨A₀, hA₀s, hA₀i, hA₀c⟩ := exists_indep (G := G) s
  have hα : 1 ≤ alpha G s := by
    obtain ⟨x, hx⟩ := hne
    have := card_le_alpha (G := G) (singleton_subset_iff.2 hx) (by simp [Ind])
    simpa using this
  -- Colourings of `s - v` for `v ∈ A₀`.
  have hb : ∀ v, ∃ g : V → ℕ, v ∈ A₀ → (∀ u ∈ s.erase v, g u < omega G s) ∧
      ∀ u ∈ s.erase v, ∀ w ∈ s.erase v, G.Adj u w → g u ≠ g w := by
    intro v
    by_cases hv : v ∈ A₀
    · obtain ⟨g, hg1, hg2⟩ :=
        (ih _ (erase_ssubset (hA₀s hv))).mono (omega_mono (erase_subset v s))
      exact ⟨g, fun _ => ⟨hg1, hg2⟩⟩
    · exact ⟨fun _ => 0, fun h => absurd h hv⟩
  choose g hg using hb
  set F := fam s A₀ g (omega G s)
  have hFs : ∀ i, F i ⊆ s := by
    rintro (_ | ⟨v, j⟩)
    · exact hA₀s
    · exact (filter_subset _ _).trans (erase_subset _ _)
  have hFi : ∀ i, Ind G (F i) := by
    rintro (_ | ⟨v, j⟩)
    · exact hA₀i
    · intro u hu w hw huw
      simp only [F, fam, mem_filter] at hu hw
      exact (hg v v.property).2 u hu.1 w hw.1 huw (hu.2.trans hw.2.symm)
  have hFne : ∀ i, (F i).Nonempty := by
    rintro (_ | ⟨v, j⟩)
    · rw [← card_pos]; simp only [F, fam]; omega
    · by_contra hem
      rw [not_nonempty_iff_eq_empty] at hem
      refine hs (col_of_erase (hg v v.property).1 (hg v v.property).2 j.isLt fun u hu hgu => ?_)
      have : u ∈ F (some (v, j)) := by simp only [F, fam, mem_filter]; exact ⟨hu, hgu⟩
      rw [hem] at this
      exact notMem_empty u this
  have hcard : Fintype.card (Option (A₀ × Fin (omega G s))) = alpha G s * omega G s + 1 := by
    simp [hA₀c]
  choose C hC hCc hCcard using fun i => ha (F i) (hFs i) (hFne i) (hFi i)
  have hinter : ∀ i j, #(C j ∩ F i) = if i = j then 0 else 1 := by
    intro i j
    split_ifs with hij
    · subst hij
      rw [card_eq_zero, eq_empty_iff_forall_notMem]
      intro x hx
      rw [mem_inter] at hx
      exact (mem_sdiff.1 (hC i hx.1)).2 hx.2
    · refine eq_one_of_sum (t := fun i => #(C j ∩ F i)) (fun i => card_inter_le_one (hCc j)
        (hFi i)) ?_ ?_ i hij
      · rw [card_eq_zero, eq_empty_iff_forall_notMem]
        intro x hx
        rw [mem_inter] at hx
        exact (mem_sdiff.1 (hC j hx.1)).2 hx.2
      · rw [hcard, sum_card_inter_fam (fun v hv => (hg v hv).1) ((hC j).trans sdiff_subset),
          hCcard, hA₀c]
  have := card_le_of_inter s F C hFs hinter (by
    rw [hcard]; have := h s; have := hne.card_pos; omega)
  have := h s
  omega

/-- **Lovász's perfect graph theorem.** `G` is perfect if and only if `|s| ≤ α(G[s]) ω(G[s])`
for every vertex set `s`. -/
theorem perfect_iff : Perfect G ↔ ∀ s : Finset V, #s ≤ alpha G s * omega G s :=
  ⟨card_le_of_perfect, perfect_of_card_le⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem clq_compl_iff (t : Finset V) : Clq Gᶜ t ↔ Ind G t := by
  simp only [Clq, Ind, SimpleGraph.compl_adj]
  constructor
  · intro h u hu v hv
    by_cases huv : u = v
    · subst huv; exact G.irrefl
    · exact (h u hu v hv huv).2
  · intro h u hu v hv huv
    exact ⟨huv, h u hu v hv⟩

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
theorem ind_compl_iff (t : Finset V) : Ind Gᶜ t ↔ Clq G t := by
  simp only [Clq, Ind, SimpleGraph.compl_adj, not_and, not_not]

theorem omega_compl (s : Finset V) : omega Gᶜ s = alpha G s := by
  unfold omega alpha
  rw [filter_congr fun t _ => clq_compl_iff (G := G) t]

theorem alpha_compl (s : Finset V) : alpha Gᶜ s = omega G s := by
  unfold omega alpha
  rw [filter_congr fun t _ => ind_compl_iff (G := G) t]

/-- **The weak perfect graph theorem** (Lovász 1972). A graph is perfect if and only if its
complement is. -/
theorem perfect_compl_iff : Perfect Gᶜ ↔ Perfect G := by
  rw [perfect_iff, perfect_iff]
  simp only [omega_compl, alpha_compl, mul_comm]

end PerfectGraph
