/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import Mathlib

/-!
# Dependent random choice

**Lemma** (`DependentRandomChoice.drc`).  Let `G` be a graph on `n` vertices, and `r, t, m`
natural numbers with `r > 0`.  There is a set `U` of vertices with
`nᵗ |U| ≥ ∑_v deg(v)ᵗ - C(n, r) mᵗ` in which every `r`-subset has at least `m` common
neighbours.

*Proof.*  Pick `t` vertices `T` uniformly at random (with repetition) and let `N(T)` be their
common neighbourhood.  A vertex `v` lies in `N(T)` iff all of `T` lies in `N(v)`, so
`∑_T |N(T)| = ∑_v deg(v)ᵗ`.  An `r`-set `S` with fewer than `m` common neighbours lies in `N(T)`
for fewer than `mᵗ` choices of `T`, so the expected number of such *bad* sets inside `N(T)` is at
most `C(n, r) mᵗ / nᵗ`.  Delete one vertex of each bad set from a good `N(T)`.

**Theorem** (`DependentRandomChoice.contains_of_sum_degree`; Füredi 1991,
Alon–Krivelevich–Sudakov 2003).  Let `H` be a bipartite graph with sides `A` and `B` in which
every vertex of `B` has at most `r ≥ 1` neighbours.  If
`(∑_v deg v)ʳ ≥ ((|A| + |B|)ʳ + |A| + r) n^{2r - 1}`, i.e. `G` has at least
`c_H n^{2 - 1/r}` edges, then `G` contains `H`.  Hence `ex(n, H) = O(n^{2 - 1/r})`.

*Proof.*  Dependent random choice with `t = r` and `m = |A| + |B|` gives a set `U` with
`|U| ≥ |A| + r` whose `r`-subsets have `|A| + |B|` common neighbours.  Embed `A` into `U`
arbitrarily, then embed the vertices of `B` one at a time into the common neighbourhood of the
images of their neighbours, avoiding the vertices already used (`DependentRandomChoice.embed`).

## References

* J. Fox and B. Sudakov, *Dependent random choice*, Random Structures Algorithms 38 (2011).
* N. Alon, M. Krivelevich and B. Sudakov, *Turán numbers of bipartite graphs and related
  Ramsey-type questions*, Combin. Probab. Comput. 12 (2003).
-/

open Finset SimpleGraph

namespace DependentRandomChoice

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The common neighbourhood of a set of vertices. -/
def cN (S : Finset V) : Finset V := univ.filter fun v => ∀ u ∈ S, G.Adj u v

/-- The common neighbourhood of a sequence of vertices. -/
def cNs {t : ℕ} (T : Fin t → V) : Finset V := univ.filter fun v => ∀ i, G.Adj (T i) v

omit [DecidableRel G.Adj] in
theorem card_seq_mem (S : Finset V) (t : ℕ) [DecidablePred fun T : Fin t → V => ∀ i, T i ∈ S] :
    #(univ.filter fun T : Fin t → V => ∀ i, T i ∈ S) = #S ^ t := by
  rw [← Fintype.card_piFinset_const S t]
  congr 1
  ext T
  simp [Fintype.mem_piFinset]

/-- `∑_T |N(T)| = ∑_v deg(v)ᵗ`. -/
theorem sum_card_cNs (t : ℕ) : ∑ T : Fin t → V, #(cNs G T) = ∑ v, G.degree v ^ t := by
  classical
  simp only [cNs, card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [← card_filter, ← card_neighborFinset_eq_degree, ← card_seq_mem (G.neighborFinset v) t]
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_neighborFinset]
  exact forall_congr' fun i => ⟨fun h => h.symm, fun h => h.symm⟩

/-- An `r`-set lies in `N(T)` for exactly `|N(S)|ᵗ` sequences `T`. -/
theorem card_subset_cNs [DecidableEq V] (S : Finset V) (t : ℕ) :
    #(univ.filter fun T : Fin t → V => S ⊆ cNs G T) = #(cN G S) ^ t := by
  classical
  rw [← card_seq_mem (cN G S) t]
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and, cNs, cN, subset_iff]
  exact ⟨fun h i u hu => (h hu i).symm, fun h u hu i => (h i u hu).symm⟩

/-- **Dependent random choice.**  For `r > 0` there is a set `U` with
`nᵗ |U| ≥ ∑_v deg(v)ᵗ - C(n, r) mᵗ` in which every `r`-subset has at least `m` common
neighbours. -/
theorem drc [Nonempty V] {r : ℕ} (hr : 0 < r) (t m : ℕ) :
    ∃ U : Finset V, (∑ v, (G.degree v : ℝ) ^ t) - ((Fintype.card V).choose r : ℝ) * m ^ t ≤
        (Fintype.card V : ℝ) ^ t * #U ∧
      ∀ S ⊆ U, #S = r → m ≤ #(cN G S) := by
  classical
  set n := Fintype.card V
  set Bad : Finset (Finset V) := (powersetCard r univ).filter fun S => #(cN G S) < m
  set bad : (Fin t → V) → Finset (Finset V) := fun T => Bad.filter (· ⊆ cNs G T)
  -- the expected number of bad sets
  have hbad : ∑ T : Fin t → V, (#(bad T) : ℝ) ≤ (n.choose r : ℝ) * m ^ t := by
    have h1 : ∑ T : Fin t → V, (#(bad T) : ℝ) =
        ∑ S ∈ Bad, (#(univ.filter fun T : Fin t → V => S ⊆ cNs G T) : ℝ) := by
      simp only [bad, card_filter, Nat.cast_sum]
      rw [sum_comm]
    rw [h1]
    calc ∑ S ∈ Bad, (#(univ.filter fun T : Fin t → V => S ⊆ cNs G T) : ℝ)
        ≤ ∑ _S ∈ Bad, (m : ℝ) ^ t := by
          refine sum_le_sum fun S hS => ?_
          rw [card_subset_cNs]
          have := (mem_filter.1 hS).2
          push_cast
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast this.le) t
      _ = #Bad * (m : ℝ) ^ t := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (n.choose r : ℝ) * m ^ t := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          have : #Bad ≤ n.choose r := by
            calc #Bad ≤ #(powersetCard r (univ : Finset V)) := card_filter_le _ _
              _ = n.choose r := by rw [card_powersetCard, card_univ]
          exact_mod_cast this
  -- the averaging step
  have hsum : ∑ T : Fin t → V, ((#(cNs G T) : ℝ) - #(bad T)) ≥
      (∑ v, (G.degree v : ℝ) ^ t) - (n.choose r : ℝ) * m ^ t := by
    rw [sum_sub_distrib]
    have : ∑ T : Fin t → V, (#(cNs G T) : ℝ) = ∑ v, (G.degree v : ℝ) ^ t := by
      exact_mod_cast sum_card_cNs G t
    linarith
  have hcardT : (Fintype.card (Fin t → V) : ℝ) = (n : ℝ) ^ t := by
    rw [Fintype.card_fun, Fintype.card_fin]
    push_cast
    rfl
  obtain ⟨T, -, hT⟩ := exists_le_of_sum_le (s := univ) univ_nonempty
    (f := fun _ : Fin t → V => ((∑ v, (G.degree v : ℝ) ^ t) - (n.choose r : ℝ) * m ^ t) /
      (n : ℝ) ^ t)
    (g := fun T => (#(cNs G T) : ℝ) - #(bad T)) (by
      rw [sum_const, card_univ, nsmul_eq_mul, hcardT, mul_div_cancel₀ _ (by positivity)]
      exact hsum)
  -- delete one vertex of each bad set
  obtain ⟨v₀⟩ := ‹Nonempty V›
  let pick : Finset V → V := fun S => if h : S.Nonempty then h.choose else v₀
  have hpick : ∀ S : Finset V, S.Nonempty → pick S ∈ S := fun S h => by
    simp only [pick, h, ↓reduceDIte]
    exact h.choose_spec
  refine ⟨cNs G T \ (bad T).image pick, ?_, ?_⟩
  · have h1 : #(cNs G T) ≤ #(cNs G T \ (bad T).image pick) + #((bad T).image pick) :=
      card_le_card_sdiff_add_card
    have h2 : #((bad T).image pick) ≤ #(bad T) := card_image_le
    have h3 : (#(cNs G T) : ℝ) - #(bad T) ≤ #(cNs G T \ (bad T).image pick) := by
      have : (#(cNs G T) : ℝ) ≤ #(cNs G T \ (bad T).image pick) + #(bad T) := by
        exact_mod_cast h1.trans (add_le_add le_rfl h2)
      linarith
    have hn : (0 : ℝ) < (n : ℝ) ^ t := by
      have : 0 < n := Fintype.card_pos
      positivity
    rw [div_le_iff₀ hn] at hT
    nlinarith
  · intro S hS hSr
    by_contra hlt
    push Not at hlt
    have hSne : S.Nonempty := by
      rw [← card_pos, hSr]
      exact hr
    have hSbad : S ∈ bad T := by
      refine mem_filter.2 ⟨mem_filter.2 ⟨mem_powersetCard.2 ⟨subset_univ _, hSr⟩, hlt⟩, ?_⟩
      exact hS.trans sdiff_subset
    have hp := hS (hpick S hSne)
    exact (mem_sdiff.1 hp).2 (mem_image_of_mem pick hSbad)

/-- **Greedy embedding.**  Let `H` be bipartite with sides `A, B` (adjacency `R`), every vertex
of `B` having at most `r` neighbours.  If `U` has at least `|A|` and at least `r` vertices and
every `r`-subset of `U` has `|A| + |B|` common neighbours, then `G` contains `H`. -/
theorem embed {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {r : ℕ}
    (hdeg : ∀ b, #(univ.filter fun a => R a b) ≤ r) (U : Finset V)
    (hUA : Fintype.card A ≤ #U) (hUr : r ≤ #U)
    (hcN : ∀ S ⊆ U, #S = r → Fintype.card A + Fintype.card B ≤ #(cN G S)) :
    ∃ f : A → V, ∃ g : B → V, Function.Injective f ∧ Function.Injective g ∧
      (∀ a b, f a ≠ g b) ∧ ∀ a b, R a b → G.Adj (f a) (g b) := by
  classical
  obtain ⟨e⟩ : Nonempty (A ↪ U) := Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_coe]
    exact hUA)
  set f : A → V := fun a => (e a).val with hf
  have hfU : ∀ a, f a ∈ U := fun a => (e a).property
  have hfinj : Function.Injective f := fun a a' h => e.injective (Subtype.ext h)
  rcases isEmpty_or_nonempty B with hB | hB
  · exact ⟨f, isEmptyElim, hfinj, fun x => isEmptyElim x, fun _ b => isEmptyElim b,
      fun _ b => isEmptyElim b⟩
  obtain ⟨v₀⟩ : Nonempty V := by
    obtain ⟨S₁, hS₁U, hS₁r⟩ := exists_subset_card_eq hUr
    have h1 := hcN S₁ hS₁U hS₁r
    have h2 : 0 < Fintype.card B := Fintype.card_pos
    obtain ⟨v, -⟩ := card_pos.1 (show 0 < #(cN G S₁) by omega)
    exact ⟨v⟩
  -- embed `B` one vertex at a time
  have key : ∀ s : Finset B, ∃ g : B → V, Set.InjOn g s ∧ ∀ b ∈ s,
      (∀ a, f a ≠ g b) ∧ ∀ a, R a b → G.Adj (f a) (g b) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨fun _ => v₀, by simp, by simp⟩
    | insert b s hb ih =>
      obtain ⟨g, hginj, hg⟩ := ih
      set S₀ := (univ.filter fun a => R a b).image f
      have hS₀U : S₀ ⊆ U := by
        intro v hv
        obtain ⟨a, -, rfl⟩ := mem_image.1 hv
        exact hfU a
      have hS₀r : #S₀ ≤ r := card_image_le.trans (hdeg b)
      obtain ⟨S, hS₀S, hSU, hSr⟩ := exists_subsuperset_card_eq hS₀U hS₀r hUr
      have hbig := hcN S hSU hSr
      set used := (univ.image f) ∪ s.image g
      have hused : #used < Fintype.card A + Fintype.card B := by
        have h1 : #used ≤ Fintype.card A + #s := by
          refine (card_union_le _ _).trans (add_le_add ?_ card_image_le)
          exact card_image_le.trans (by rw [card_univ])
        have h2 : #s < Fintype.card B := by
          rw [← card_univ]
          exact card_lt_card
            (Finset.ssubset_iff_subset_ne.2 ⟨subset_univ _, fun h => hb (h ▸ mem_univ b)⟩)
        omega
      obtain ⟨v, hv, hvu⟩ : ∃ v ∈ cN G S, v ∉ used := by
        by_contra hall
        push Not at hall
        have : #(cN G S) ≤ #used := card_le_card hall
        omega
      refine ⟨Function.update g b v, ?_, ?_⟩
      · intro x hx y hy hxy
        simp only [coe_insert, Set.mem_insert_iff, mem_coe] at hx hy
        rcases hx with rfl | hx <;> rcases hy with rfl | hy
        · rfl
        · have hyb : y ≠ x := fun h => hb (h ▸ hy)
          simp only [Function.update_self, Function.update_of_ne hyb] at hxy
          exact absurd (mem_union_right _ (mem_image_of_mem g hy)) (hxy ▸ hvu)
        · have hxb : x ≠ y := fun h => hb (h ▸ hx)
          simp only [Function.update_self, Function.update_of_ne hxb] at hxy
          exact absurd (mem_union_right _ (mem_image_of_mem g hx)) (hxy.symm ▸ hvu)
        · have hxb : x ≠ b := fun h => hb (h ▸ hx)
          have hyb : y ≠ b := fun h => hb (h ▸ hy)
          simp only [Function.update_of_ne hxb, Function.update_of_ne hyb] at hxy
          exact hginj hx hy hxy
      · intro b' hb'
        rcases mem_insert.1 hb' with rfl | hb'
        · simp only [Function.update_self]
          refine ⟨fun a h => hvu (mem_union_left _ (h ▸ mem_image_of_mem f (mem_univ a))),
            fun a hab => ?_⟩
          have hfa : f a ∈ S := hS₀S (mem_image_of_mem f (mem_filter.2 ⟨mem_univ a, hab⟩))
          simp only [cN, mem_filter, mem_univ, true_and] at hv
          exact hv _ hfa
        · have hb'b : b' ≠ b := fun h => hb (h ▸ hb')
          simp only [Function.update_of_ne hb'b]
          exact hg b' hb'
  obtain ⟨g, hginj, hg⟩ := key univ
  refine ⟨f, g, hfinj, fun x y h => hginj (mem_coe.2 (mem_univ x)) (mem_coe.2 (mem_univ y)) h,
    fun a b => (hg b (mem_univ b)).1 a, fun a b hab => (hg b (mem_univ b)).2 a hab⟩

/-- **Füredi / Alon–Krivelevich–Sudakov.**  Let `H` be bipartite with sides `A, B`, every
vertex of `B` having at most `r ≥ 1` neighbours, and put `m = |A| + |B|`.  If
`(∑_v deg v)ʳ ≥ (mʳ + |A| + r) n^{2r - 1}` then `G` contains `H`. -/
theorem contains_of_sum_degree [Nonempty V] {A B : Type*} [Fintype A] [Fintype B]
    (R : A → B → Prop) [DecidableRel R] {r : ℕ} (hr : 0 < r)
    (hdeg : ∀ b, #(univ.filter fun a => R a b) ≤ r)
    (hG : (((Fintype.card A + Fintype.card B : ℕ) : ℝ) ^ r + Fintype.card A + r) *
      (Fintype.card V : ℝ) ^ (2 * r - 1) ≤ (∑ v, (G.degree v : ℝ)) ^ r) :
    ∃ f : A → V, ∃ g : B → V, Function.Injective f ∧ Function.Injective g ∧
      (∀ a b, f a ≠ g b) ∧ ∀ a b, R a b → G.Adj (f a) (g b) := by
  classical
  set n := Fintype.card V
  set m := Fintype.card A + Fintype.card B
  obtain ⟨U, hU, hUcN⟩ := drc G hr r m
  have hn : (0 : ℝ) < n := by exact_mod_cast Fintype.card_pos
  -- the power mean inequality
  have hpm : (∑ v, (G.degree v : ℝ)) ^ r ≤ (n : ℝ) ^ (r - 1) * ∑ v, (G.degree v : ℝ) ^ r := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    have := pow_sum_le_card_mul_sum_pow (s := univ) (f := fun v => (G.degree v : ℝ))
      (fun v _ => by positivity) k
    simpa [card_univ] using this
  have hexp : (n : ℝ) ^ (2 * r - 1) = (n : ℝ) ^ (r - 1) * (n : ℝ) ^ r := by
    rw [← pow_add]
    congr 1
    omega
  have hdeg_sum : ((m : ℝ) ^ r + Fintype.card A + r) * (n : ℝ) ^ r ≤ ∑ v, (G.degree v : ℝ) ^ r := by
    have h1 := hG.trans hpm
    rw [hexp] at h1
    have hpos : (0 : ℝ) < (n : ℝ) ^ (r - 1) := by positivity
    nlinarith
  have hchoose : (n.choose r : ℝ) ≤ (n : ℝ) ^ r := by
    exact_mod_cast Nat.choose_le_pow n r
  have hUsize : ((Fintype.card A : ℝ) + r) * (n : ℝ) ^ r ≤ (n : ℝ) ^ r * #U := by
    have : (n.choose r : ℝ) * (m : ℝ) ^ r ≤ (n : ℝ) ^ r * (m : ℝ) ^ r :=
      mul_le_mul_of_nonneg_right hchoose (by positivity)
    nlinarith
  have hU' : (Fintype.card A : ℝ) + r ≤ #U := by
    have hpos : (0 : ℝ) < (n : ℝ) ^ r := by positivity
    nlinarith
  have hU'' : Fintype.card A + r ≤ #U := by exact_mod_cast hU'
  exact embed G R hdeg U (by omega) (by omega) hUcN

end DependentRandomChoice
