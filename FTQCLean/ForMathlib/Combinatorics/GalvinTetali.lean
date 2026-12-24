/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Combinatorics.KahnIndependent

/-!
# The Galvin–Tetali theorem

Let `G` be a bipartite graph with sides `A` and `B`, where every `b ∈ B` has exactly `d`
neighbours and every `a ∈ A` has at least `d`. Let `H` be any graph, given by an adjacency
relation `adj` on a finite set `W`; loops are allowed. Then the number of homomorphisms
`G → H` satisfies

`hom(G, H)^d ≤ hom(K_{d,d}, H)^|B|`.

For a `d`-regular bipartite `G` on `n` vertices this is `hom(G, H) ≤ hom(K_{d,d}, H)^(n/2d)`.
Taking `H` to be an edge with one loop recovers Kahn's bound on independent sets.

The proof is the entropy argument of Kahn's theorem. Given the images of the neighbours of `b`,
the image of `b` ranges over their common neighbourhood in `H`.

## Main results

* `DiscreteEntropy.ent_add_mul_le_log'`: weighted Gibbs with weights positive almost surely.
* `GalvinTetali.card_homs_pow_le`: **the Galvin–Tetali theorem**.

## References

* D. Galvin and P. Tetali, *On weighted graph homomorphisms*, DIMACS Ser. 63 (2004).
-/

open Finset Real

namespace DiscreteEntropy

variable {Ω U : Type*} [Fintype Ω] [Fintype U] [DecidableEq U] {r : Ω → ℝ}

/-- Weighted Gibbs bound with `c ≥ 0` and `c(Z) > 0` almost surely:
`H(Z) + d · E[log c(Z)] ≤ log ∑_u c(u)^d`. -/
theorem ent_add_mul_le_log' (hr : ∀ ω, 0 ≤ r ω) (hr1 : ∑ ω, r ω = 1) (Z : Ω → U)
    (c : U → ℝ) (hc0 : ∀ u, 0 ≤ c u) (hc : ∀ ω, 0 < r ω → 0 < c (Z ω)) (d : ℕ) :
    ent r Z + d * ∑ ω, r ω * log (c (Z ω)) ≤ log (∑ u, c u ^ d) := by
  obtain ⟨ω₀, hω₀⟩ : ∃ ω, 0 < r ω := by
    by_contra h
    push Not at h
    have : ∑ ω, r ω ≤ 0 := sum_nonpos fun ω _ => h ω
    linarith
  set M := ∑ u, c u ^ d with hMdef
  have hM : 0 < M := lt_of_lt_of_le (pow_pos (hc ω₀ hω₀) d)
    (single_le_sum (fun u _ => pow_nonneg (hc0 u) d) (mem_univ (Z ω₀)))
  have key := gibbs (law_nonneg hr Z) (by rw [sum_law, hr1]) (q := fun u => c u ^ d / M)
    (fun u => div_nonneg (pow_nonneg (hc0 u) d) hM.le)
    (le_of_eq (by rw [← sum_div, div_self hM.ne']))
    (fun u hu => by
      obtain ⟨ω, rfl, hω⟩ := exists_of_law_pos hu
      exact div_pos (pow_pos (hc ω hω) d) hM)
  rw [sum_law_mul r Z (fun u => log (c u ^ d / M))] at key
  have : ∀ ω, r ω * log (c (Z ω) ^ d / M) = d * (r ω * log (c (Z ω))) - r ω * log M := by
    intro ω
    rcases (hr ω).eq_or_lt with h | h
    · rw [← h]
      ring
    · rw [log_div (pow_pos (hc ω h) d).ne' hM.ne', log_pow]
      ring
  simp_rw [this] at key
  rw [sum_sub_distrib, ← mul_sum, ← sum_mul, hr1] at key
  change H (law r Z) + _ ≤ _
  linarith

end DiscreteEntropy

namespace GalvinTetali

open DiscreteEntropy

variable {A B W : Type*} [Fintype A] [Fintype B] [Fintype W] [DecidableEq A] [DecidableEq B]
  [DecidableEq W] (adj : W → W → Prop) [DecidableRel adj]

/-- `(x, y)` is a homomorphism from the bipartite graph with neighbourhoods `N b ⊆ A` to `H`. -/
def IsHom (N : B → Finset A) (ω : (A → W) × (B → W)) : Prop :=
  ∀ b, ∀ a ∈ N b, adj (ω.1 a) (ω.2 b)

instance (N : B → Finset A) : DecidablePred (IsHom adj N) := fun _ => by
  unfold IsHom
  infer_instance

/-- The homomorphisms `G → H`. -/
def homs (N : B → Finset A) : Finset ((A → W) × (B → W)) := univ.filter (IsHom adj N)

/-- The common neighbourhood in `H` of the values of `z`. -/
def common {ι : Type*} [Fintype ι] (z : ι → W) : Finset W := univ.filter fun w => ∀ i, adj (z i) w

/-- `hom(K_{d,d}, H) = ∑_{z ∈ W^d} |common(z)|^d`. -/
def homKdd (d : ℕ) : ℕ := ∑ z : Fin d → W, #(common adj z) ^ d

omit [DecidableEq W] in
theorem sum_common_pow {ι : Type*} [Fintype ι] [DecidableEq ι] {d : ℕ} (h : Fintype.card ι = d) :
    ∑ z : ι → W, #(common adj z) ^ d = homKdd adj d := by
  classical
  let e : ι ≃ Fin d := Fintype.equivFinOfCardEq h
  rw [homKdd, ← (Equiv.arrowCongr e (Equiv.refl W)).sum_comp]
  refine sum_congr rfl fun z _ => ?_
  congr 2
  ext w
  simp only [common, mem_filter, mem_univ, true_and, Equiv.arrowCongr_apply, Equiv.coe_refl,
    Function.comp_apply, id_eq]
  exact ⟨fun hz i => by simpa using hz (e.symm i), fun hz i => by simpa using hz (e i)⟩

omit [DecidableEq W] in
/-- **The Galvin–Tetali theorem.** If every `b ∈ B` has exactly `d` neighbours and every
`a ∈ A` has at least `d`, then `hom(G, H)^d ≤ hom(K_{d,d}, H)^|B|`. -/
theorem card_homs_pow_le (N : B → Finset A) (d : ℕ) (hN : ∀ b, #(N b) = d)
    (hdeg : ∀ a, d ≤ #(univ.filter fun b => a ∈ N b)) :
    #(homs adj N) ^ d ≤ homKdd adj d ^ Fintype.card B := by
  classical
  rcases (homs adj N).eq_empty_or_nonempty with he | hne
  · rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp [homKdd, common]
    · rw [he, card_empty, zero_pow hd.ne']
      exact Nat.zero_le _
  set r := unif (homs adj N) with hrdef
  have hr : ∀ ω, 0 ≤ r ω := unif_nonneg _
  have hr1 : ∑ ω, r ω = 1 := sum_unif hne
  have h2 := ent_pair_pi_le hr hr1 (fun ω => ω.1) (fun ω => ω.2)
  have h3 : ∀ b, ent r (fun ω => (ω.1, ω.2 b)) - ent r (fun ω => ω.1) ≤
      ent r (fun ω => (res (N b) ω.1, ω.2 b)) - ent r (fun ω => res (N b) ω.1) := by
    intro b
    have hs := ent_submod hr hr1 (fun ω => res (N b) ω.1) (fun ω => ω.1) (fun ω => ω.2 b)
    have e1 : ent r (fun ω => (res (N b) ω.1, ω.1, ω.2 b)) = ent r (fun ω => (ω.1, ω.2 b)) :=
      ent_eq_of_factor hr (fun t => (res (N b) t.1, t.1, t.2)) (fun t => (t.2.1, t.2.2))
        (fun _ => rfl) fun _ => rfl
    have e2 : ent r (fun ω => (res (N b) ω.1, ω.1)) = ent r (fun ω => ω.1) :=
      ent_eq_of_factor hr (fun x => (res (N b) x, x)) (fun t => t.2) (fun _ => rfl) fun _ => rfl
    linarith
  have h4 := shearer hr hr1 (fun ω => ω.1) N univ d hdeg
  set M : ℝ := (homKdd adj d : ℝ) with hMdef
  have h5 : ∀ b, ent r (fun ω => res (N b) ω.1) + d * (ent r (fun ω => (res (N b) ω.1, ω.2 b)) -
      ent r (fun ω => res (N b) ω.1)) ≤ log M := by
    intro b
    have hT : ∀ ω, 0 < r ω → ω.2 b ∈ common adj (res (N b) ω.1) := by
      intro ω hω
      have hmem : ω ∈ homs adj N := by
        by_contra h
        rw [hrdef, unif_eq_zero h] at hω
        exact lt_irrefl _ hω
      have hhom := (mem_filter.1 hmem).2
      exact mem_filter.2 ⟨mem_univ _, fun a => hhom b a a.property⟩
    have hL1 := ent_pair_le_of_mem hr hr1 (fun ω => res (N b) ω.1) (fun ω => ω.2 b)
      (common adj) hT
    have hL2 := ent_add_mul_le_log' hr hr1 (fun ω => res (N b) ω.1)
      (fun z => (#(common adj z) : ℝ)) (fun z => by positivity)
      (fun ω hω => by exact_mod_cast card_pos.2 ⟨_, hT ω hω⟩) d
    have hsum : ∑ z : ↥(N b) → W, ((#(common adj z) : ℕ) : ℝ) ^ d = M := by
      rw [hMdef, ← sum_common_pow adj (by rw [Fintype.card_coe, hN b])]
      push_cast
      rfl
    rw [hsum] at hL2
    have := mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hL1) (Nat.cast_nonneg d)
    linarith
  have hI : (0 : ℝ) < #(homs adj N) := by exact_mod_cast hne.card_pos
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp [homKdd]
  rcases isEmpty_or_nonempty B with hB | hB
  · have hA : IsEmpty A := ⟨fun a => by
      have := hdeg a
      simp only [univ_eq_empty, filter_empty, card_empty] at this
      omega⟩
    have hle : #(homs adj N) ≤ 1 := (card_le_univ _).trans (by simp)
    rw [Fintype.card_eq_zero (α := B), pow_zero]
    calc #(homs adj N) ^ d ≤ 1 ^ d := Nat.pow_le_pow_left hle d
      _ = 1 := one_pow d
  obtain ⟨b₀⟩ := hB
  have hMpos : 0 < M := by
    obtain ⟨ω, hω⟩ := hne
    have hz : ω.2 b₀ ∈ common adj (res (N b₀) ω.1) :=
      mem_filter.2 ⟨mem_univ _, fun a => (mem_filter.1 hω).2 b₀ a a.property⟩
    have h1 : 1 ≤ homKdd adj d := by
      rw [← sum_common_pow adj (ι := N b₀) (by rw [Fintype.card_coe, hN b₀])]
      exact le_trans (Nat.one_le_pow d _ (card_pos.2 ⟨_, hz⟩))
        (single_le_sum (f := fun z : ↥(N b₀) → W => #(common adj z) ^ d)
          (fun _ _ => Nat.zero_le _) (mem_univ (res (N b₀) ω.1)))
    rw [hMdef]
    exact_mod_cast h1
  have hent : (d : ℝ) * log #(homs adj N) ≤ Fintype.card B * log M := by
    rw [← ent_unif hne]
    have h3' := mul_le_mul_of_nonneg_left (sum_le_sum fun b (_ : b ∈ univ) => h3 b)
      (Nat.cast_nonneg (α := ℝ) d)
    have h2' := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) d)
    have h5' := sum_le_sum fun b (_ : b ∈ univ) => h5 b
    rw [sum_add_distrib, ← mul_sum] at h5'
    rw [sum_const, card_univ, nsmul_eq_mul] at h5'
    change (d : ℝ) * ent r (fun ω => (ω.1, ω.2)) ≤ _
    linarith
  rw [← log_pow, ← log_pow] at hent
  have := (log_le_log_iff (by positivity) (by positivity)).1 hent
  rw [hMdef] at this
  exact_mod_cast this

end GalvinTetali
