/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.FaultPaths.BathAmplitudes
import FTQCLean.FT.Hamiltonian.FaultPaths.LocalFamilies
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Products of operators that act on a common environment

The operator of a location `s` is `∑ x, P s x ⊗ v s x`, where the `P s x` act on the system and the
matrices `v s x` on an environment `E`, the same for all locations. The matrices of different
locations need not commute, so that the order of the locations matters.

* `ordProd o v ω`: the product of the matrices `v s (ω s)` in the order `o`.
* `BathExpansion o F f`: `F v = ∑ ω, f ω ⊗ ordProd o v ω`, where `f` is the operator without
  environment. It holds for a product if it holds for the factors (`BathExpansion.mul`).
* `sum_ordProd_superset`: **the sum over all fault paths that contain `S`** is the product with the
  faulty parts at `S` and the full operators at the other locations.
* `Bounded c K`: a family of operators, one for every outcome, does not increase norms by more than
  `c`. It is multiplicative (`Bounded.comp`). `Preserves K`: the family preserves norms.
-/

open Finset Matrix LocalFamilies BathAmplitudes
open scoped Kronecker

namespace BathFamilies

variable {S X E : Type} [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype E]
  [DecidableEq E]

/-! ### Ordered products -/

/-- The product of the matrices on the environment in the order `o`. -/
def ordProd (o : List S) (v : S → X → Matrix E E ℂ) (ω : S → X) : Matrix E E ℂ :=
  (o.map fun s => v s (ω s)).prod

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] in
theorem ordProd_append (o o' : List S) (v : S → X → Matrix E E ℂ) (ω : S → X) :
    ordProd (o ++ o') v ω = ordProd o v ω * ordProd o' v ω := by
  simp [ordProd]

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] in
theorem ordProd_congr {o : List S} {v v' : S → X → Matrix E E ℂ} {ω ω' : S → X}
    (h : ∀ s ∈ o, v s (ω s) = v' s (ω' s)) : ordProd o v ω = ordProd o v' ω' := by
  unfold ordProd
  rw [List.map_congr_left h]

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] in
theorem ordProd_eq_zero {o : List S} {v : S → X → Matrix E E ℂ} {ω : S → X} {s : S} (hs : s ∈ o)
    (h : v s (ω s) = 0) : ordProd o v ω = 0 :=
  List.prod_eq_zero (List.mem_map.2 ⟨s, hs, h⟩)

omit [Fintype S] in
/-- A sum over subsets of a list. -/
theorem sum_subset_prod (Q : Finset S) (d g : S → Matrix E E ℂ) {o : List S} (ho : o.Nodup) :
    ∑ Φ ∈ o.toFinset.powerset with Q ∩ o.toFinset ⊆ Φ,
      (o.map fun s => if s ∈ Φ then d s else g s).prod =
        (o.map fun s => if s ∈ Q then d s else d s + g s).prod := by
  induction o with
  | nil => simp
  | cons s o ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 ho
    have hs : s ∉ o.toFinset := by simpa using h1
    have key : ∀ Φ ∈ o.toFinset.powerset,
        ((o.map fun t => if t ∈ insert s Φ then d t else g t).prod =
          (o.map fun t => if t ∈ Φ then d t else g t).prod) ∧ s ∉ Φ := by
      intro Φ hΦ
      refine ⟨congrArg List.prod (List.map_congr_left fun t ht => ?_),
        fun h => hs (mem_powerset.1 hΦ h)⟩
      have : t ≠ s := fun h => h1 (h ▸ ht)
      simp [this]
    rw [List.toFinset_cons, sum_filter, sum_powerset_insert hs, ← sum_add_distrib]
    simp only [List.map_cons, List.prod_cons]
    rw [← ih h2, sum_filter, Finset.mul_sum]
    refine sum_congr rfl fun Φ hΦ => ?_
    obtain ⟨h3, h4⟩ := key Φ hΦ
    have h5 : Q ∩ insert s o.toFinset ⊆ insert s Φ ↔ Q ∩ o.toFinset ⊆ Φ := by
      constructor
      · intro h t ht
        have h6 := h (mem_inter.2 ⟨(mem_inter.1 ht).1, mem_insert_of_mem (mem_inter.1 ht).2⟩)
        rcases mem_insert.1 h6 with rfl | h6
        · exact absurd (mem_inter.1 ht).2 hs
        · exact h6
      · intro h t ht
        rcases mem_insert.1 (mem_inter.1 ht).2 with rfl | h6
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (h (mem_inter.2 ⟨(mem_inter.1 ht).1, h6⟩))
    have h6 : Q ∩ insert s o.toFinset ⊆ Φ ↔ s ∉ Q ∧ Q ∩ o.toFinset ⊆ Φ := by
      constructor
      · exact fun h => ⟨fun hQ => h4 (h (mem_inter.2 ⟨hQ, mem_insert_self _ _⟩)),
          fun t ht => h (mem_inter.2 ⟨(mem_inter.1 ht).1, mem_insert_of_mem (mem_inter.1 ht).2⟩)⟩
      · rintro ⟨hQ, h⟩ t ht
        rcases mem_insert.1 (mem_inter.1 ht).2 with rfl | h7
        · exact absurd (mem_inter.1 ht).1 hQ
        · exact h (mem_inter.2 ⟨(mem_inter.1 ht).1, h7⟩)
    simp only [h5, h6, h3, h4, mem_insert_self, ite_true, ite_false]
    by_cases hQ : s ∈ Q <;> by_cases h7 : Q ∩ o.toFinset ⊆ Φ <;> simp [hQ, h7, add_mul, add_comm]

omit [Fintype X] [DecidableEq X] in
/-- **The sum over all fault paths that contain `Q`**, for an order of all locations. -/
theorem sum_ordProd_superset {o : List S} (ho : o.Nodup) (hall : ∀ s, s ∈ o) (Q : Finset S)
    (d g : S → X → Matrix E E ℂ) (ω : S → X) :
    ∑ Φ with Q ⊆ Φ, ordProd o (fun s => if s ∈ Φ then d s else g s) ω =
      ordProd o (fun s => if s ∈ Q then d s else d s + g s) ω := by
  have hu : o.toFinset = univ := eq_univ_of_forall fun s => List.mem_toFinset.2 (hall s)
  have h := sum_subset_prod Q (fun s => d s (ω s)) (fun s => g s (ω s)) ho
  rw [hu, powerset_univ, inter_univ] at h
  unfold ordProd
  refine Eq.trans (sum_congr rfl fun Φ _ => ?_) (h.trans ?_)
  · refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
    by_cases hs : s ∈ Φ <;> simp [hs]
  · refine congrArg List.prod (List.map_congr_left fun s _ => ?_)
    by_cases hs : s ∈ Q <;> simp [hs]

/-! ### Expansions -/

variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l]

/-- **The expansion of an operator on system and environment** in the operators `f (basis ω)` on the
system and the ordered products on the environment. -/
structure BathExpansion (x₀ : X) (o : List S)
    (F : (S → X → Matrix E E ℂ) → Matrix (n × E) (m × E) ℂ)
    (f : (S → X → ℂ) → Matrix n m ℂ) : Prop where
  nodup : o.Nodup
  depends : DependsOn o.toFinset f
  eq_sum : ∀ v, F v = ∑ ω ∈ choices o.toFinset x₀, f (basis ω) ⊗ₖ ordProd o v ω

omit [Fintype n] [Fintype l] in
theorem BathExpansion.mul {x₀ : X} {o o' : List S} (hd : ∀ s ∈ o, s ∉ o')
    {F : (S → X → Matrix E E ℂ) → Matrix (n × E) (m × E) ℂ} {f : (S → X → ℂ) → Matrix n m ℂ}
    {G : (S → X → Matrix E E ℂ) → Matrix (m × E) (l × E) ℂ} {g : (S → X → ℂ) → Matrix m l ℂ}
    (hF : BathExpansion x₀ o F f) (hG : BathExpansion x₀ o' G g) :
    BathExpansion x₀ (o ++ o') (fun v => F v * G v) fun v => f v * g v where
  nodup := List.nodup_append.2 ⟨hF.nodup, hG.nodup, fun a ha b hb hab => hd a ha (hab ▸ hb)⟩
  depends := by rw [List.toFinset_append]; exact hF.depends.mul hG.depends
  eq_sum v := by
    have hd' : Disjoint o.toFinset o'.toFinset := Finset.disjoint_left.2 fun s h h' =>
      hd s (List.mem_toFinset.1 h) (List.mem_toFinset.1 h')
    rw [List.toFinset_append, sum_choices_union hd']
    conv_lhs => rw [hF.eq_sum v, hG.eq_sum v, Matrix.sum_mul]
    refine sum_congr rfl fun ω _ => ?_
    rw [Matrix.mul_sum]
    refine sum_congr rfl fun ω' _ => ?_
    have h1 : f (basis (merge o.toFinset ω ω')) = f (basis ω) := hF.depends _ _ fun s hs => by
      unfold basis; rw [merge_left hs]
    have h2 : g (basis (merge o.toFinset ω ω')) = g (basis ω') := hG.depends _ _ fun s hs => by
      unfold basis; rw [merge_right hd' hs]
    have h3 : ordProd o v (merge o.toFinset ω ω') = ordProd o v ω := ordProd_congr fun s hs => by
      rw [merge_left (List.mem_toFinset.2 hs)]
    have h4 : ordProd o' v (merge o.toFinset ω ω') = ordProd o' v ω' :=
      ordProd_congr fun s hs => by rw [merge_right hd' (List.mem_toFinset.2 hs)]
    rw [h1, h2, ordProd_append, h3, h4, mul_kronecker_mul]

omit [Fintype n] [Fintype m] in
/-- An operator without location. -/
theorem bathExpansion_const (x₀ : X) (C : Matrix n m ℂ) :
    BathExpansion (S := S) (E := E) x₀ [] (fun _ => C ⊗ₖ 1) fun _ => C where
  nodup := List.nodup_nil
  depends _ _ _ := rfl
  eq_sum v := by rw [List.toFinset_nil, choices_empty, sum_singleton]; rfl

omit [Fintype n] [Fintype m] in
/-- The operator of one location. -/
theorem bathExpansion_single (x₀ : X) (s : S) (P : X → Matrix n m ℂ) :
    BathExpansion (E := E) x₀ [s] (fun v => ∑ x, P x ⊗ₖ v s x) fun v => ∑ x, v s x • P x where
  nodup := List.nodup_singleton s
  depends := by simpa using (expansion_single x₀ s P).depends
  eq_sum v := by
    have h : ∀ ω : S → X, ∑ x, basis ω s x • P x = P (ω s) := fun ω => by
      rw [sum_eq_single_of_mem (ω s) (mem_univ _) fun x _ hx => by simp [basis, hx]]
      simp [basis]
    have h2 : ([s] : List S).toFinset = {s} := by simp
    simp only [h, h2, ordProd, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
    exact (sum_choices_singleton s x₀ fun x => P x ⊗ₖ v s x).symm

/-- The product of the operators of the locations in a list, where only those with `p` act. -/
theorem bathExpansion_list [DecidableEq n] (x₀ : X) (P : S → X → Matrix n n ℂ) (p : S → Prop)
    [DecidablePred p] {ls : List S} (hl : ls.Nodup) :
    BathExpansion (E := E) x₀ (ls.filter fun s => p s)
      (fun v => (ls.map fun s => if p s then ∑ x, P s x ⊗ₖ v s x else 1).prod)
      fun v => (ls.map fun s => if p s then ∑ x, v s x • P s x else 1).prod := by
  induction ls with
  | nil =>
    have := bathExpansion_const (S := S) (E := E) x₀ (1 : Matrix n n ℂ)
    simpa [one_kronecker_one] using this
  | cons s ls ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h3 := ih h2
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    by_cases hp : p s
    · simp only [hp, ite_true, decide_true]
      exact (bathExpansion_single x₀ s (P s)).mul (fun t ht h => by
        rw [List.mem_singleton.1 ht] at h; exact h1 (List.mem_filter.1 h).1) h3
    · simp only [hp, ite_false, one_mul, decide_false, Bool.false_eq_true]
      exact h3

/-! ### Norms -/

omit [Fintype S] [DecidableEq S] [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E] in
theorem nsq_unit {N : Type} [Fintype N] (x : N → ℂ) :
    nsq (fun _ : Unit => x) = (star x ⬝ᵥ x).re := by simp [nsq]

/-- **A family of operators, one for every outcome, that does not increase norms by more than
`c`.** -/
def Bounded {R : Type} [Fintype R] (c : ℝ) (K : R → Matrix n m ℂ) : Prop :=
  0 ≤ c ∧ ∀ x : m → ℂ, nsq (fun r => K r *ᵥ x) ≤ c ^ 2 * (star x ⬝ᵥ x).re

variable {R R' : Type} [Fintype R] [Fintype R']

theorem Bounded.comp {c d : ℝ} {K : R → Matrix n m ℂ} {K' : R' → Matrix m l ℂ} (h : Bounded c K)
    (h' : Bounded d K') : Bounded (c * d) fun q : R × R' => K q.1 * K' q.2 := by
  refine ⟨mul_nonneg h.1 h'.1, fun x => ?_⟩
  calc nsq (fun q : R × R' => (K q.1 * K' q.2) *ᵥ x) =
        ∑ r', nsq fun r => K r *ᵥ (K' r' *ᵥ x) := by
          simp only [nsq, Fintype.sum_prod_type, mulVec_mulVec]
          exact sum_comm
    _ ≤ ∑ r', c ^ 2 * (star (K' r' *ᵥ x) ⬝ᵥ (K' r' *ᵥ x)).re := sum_le_sum fun r' _ => h.2 _
    _ = c ^ 2 * nsq fun r' => K' r' *ᵥ x := by rw [← mul_sum]; rfl
    _ ≤ c ^ 2 * (d ^ 2 * (star x ⬝ᵥ x).re) := by gcongr; exact h'.2 x
    _ = _ := by ring

/-- The same family with other names for the outcomes. -/
theorem Bounded.reindex {c : ℝ} {K : R → Matrix n m ℂ} (h : Bounded c K) (e : R' ≃ R) :
    Bounded c fun r => K (e r) :=
  ⟨h.1, fun x => by
    refine le_trans (le_of_eq ?_) (h.2 x)
    exact e.sum_comp fun r => (star (K r *ᵥ x) ⬝ᵥ (K r *ᵥ x)).re⟩

theorem Bounded.mul_left {c d : ℝ} {A : Matrix n m ℂ} {K : R → Matrix m l ℂ}
    (h : Bounded c fun _ : Unit => A) (h' : Bounded d K) : Bounded (c * d) fun r => A * K r :=
  (h.comp h').reindex (Equiv.punitProd R).symm

theorem Bounded.mul_right {c d : ℝ} {K : R → Matrix n m ℂ} {A : Matrix m l ℂ} (h : Bounded c K)
    (h' : Bounded d fun _ : Unit => A) : Bounded (c * d) fun r => K r * A :=
  (h.comp h').reindex (Equiv.prodPUnit R).symm

theorem bounded_one [DecidableEq n] : Bounded 1 fun _ : Unit => (1 : Matrix n n ℂ) :=
  ⟨zero_le_one, fun x => by rw [nsq_unit, one_mulVec, one_pow, one_mul]⟩

omit [Fintype S] in
/-- The product of the operators in a list. -/
theorem bounded_list [DecidableEq n] (O : S → Matrix n n ℂ) (c : S → ℝ) (p : S → Prop)
    [DecidablePred p] (h : ∀ s, p s → Bounded (c s) fun _ : Unit => O s) {ls : List S}
    (hl : ls.Nodup) : Bounded (∏ s ∈ ls.toFinset with p s, c s)
      fun _ : Unit => (ls.map fun s => if p s then O s else 1).prod := by
  induction ls with
  | nil => simpa using bounded_one
  | cons s ls ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.1 hl
    have h3 := ih h2
    simp only [List.map_cons, List.prod_cons, List.toFinset_cons, filter_insert]
    by_cases hp : p s
    · simp only [hp, ite_true]
      rw [prod_insert (by simp [h1])]
      exact (h s hp).mul_left h3
    · simp only [hp, ite_false, one_mul]
      exact h3

/-! ### Families that preserve norms -/

/-- The family preserves norms: the probabilities of all outcomes have the sum `1`. -/
def Preserves {R : Type} [Fintype R] (K : R → Matrix n m ℂ) : Prop :=
  ∀ x : m → ℂ, nsq (fun r => K r *ᵥ x) = (star x ⬝ᵥ x).re

theorem Preserves.bounded {K : R → Matrix n m ℂ} (h : Preserves K) : Bounded 1 K :=
  ⟨zero_le_one, fun x => by rw [h x, one_pow, one_mul]⟩

theorem Preserves.comp {K : R → Matrix n m ℂ} {K' : R' → Matrix m l ℂ} (h : Preserves K)
    (h' : Preserves K') : Preserves fun q : R × R' => K q.1 * K' q.2 := by
  intro x
  calc nsq (fun q : R × R' => (K q.1 * K' q.2) *ᵥ x) =
        ∑ r', nsq fun r => K r *ᵥ (K' r' *ᵥ x) := by
          simp only [nsq, Fintype.sum_prod_type, mulVec_mulVec]
          exact sum_comm
    _ = ∑ r', (star (K' r' *ᵥ x) ⬝ᵥ (K' r' *ᵥ x)).re := sum_congr rfl fun r' _ => h _
    _ = _ := h' x

theorem Preserves.reindex {K : R → Matrix n m ℂ} (h : Preserves K) (e : R' ≃ R) :
    Preserves fun r => K (e r) := fun x =>
  (e.sum_comp fun r => (star (K r *ᵥ x) ⬝ᵥ (K r *ᵥ x)).re).trans (h x)

theorem Preserves.mul_left {A : Matrix n m ℂ} {K : R → Matrix m l ℂ}
    (h : Preserves fun _ : Unit => A) (h' : Preserves K) : Preserves fun r => A * K r :=
  (h.comp h').reindex (Equiv.punitProd R).symm

theorem Preserves.mul_right {K : R → Matrix n m ℂ} {A : Matrix m l ℂ} (h : Preserves K)
    (h' : Preserves fun _ : Unit => A) : Preserves fun r => K r * A :=
  (h.comp h').reindex (Equiv.prodPUnit R).symm

theorem preserves_of_complete [DecidableEq m] {K : R → Matrix n m ℂ}
    (h : ∑ r, (K r)ᴴ * K r = 1) : Preserves fun r => K r ⊗ₖ (1 : Matrix E E ℂ) := by
  intro x
  unfold nsq
  rw [← Complex.re_sum]
  have h1 : ∀ r, star ((K r ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ x) ⬝ᵥ ((K r ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ x) =
      star x ⬝ᵥ ((((K r)ᴴ * K r) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ x) := by
    intro r
    rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
      ← mul_kronecker_mul, conjTranspose_one, Matrix.one_mul]
  have h2 : ∑ r, ((K r)ᴴ * K r) ⊗ₖ (1 : Matrix E E ℂ) = 1 := by
    rw [← one_kronecker_one, ← h]
    ext i j
    simp only [Matrix.sum_apply, kroneckerMap_apply, sum_mul]
  simp only [h1]
  rw [← dotProduct_sum, ← sum_mulVec, h2, one_mulVec]

/-- An isometry preserves norms. -/
theorem preserves_of_isometry [DecidableEq m] {A : Matrix n m ℂ} (h : Aᴴ * A = 1) :
    Preserves fun _ : Unit => A := fun x => by
  rw [nsq_unit, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, h, one_mulVec]

omit [Fintype S] [DecidableEq S] in
theorem preserves_list [DecidableEq n] (O : S → Matrix n n ℂ) (p : S → Prop) [DecidablePred p]
    (h : ∀ s, p s → Preserves fun _ : Unit => O s) (ls : List S) :
    Preserves fun _ : Unit => (ls.map fun s => if p s then O s else 1).prod := by
  induction ls with
  | nil => exact preserves_of_isometry (by simp)
  | cons s ls ih =>
    simp only [List.map_cons, List.prod_cons]
    by_cases hp : p s
    · simp only [hp, ite_true]
      exact (h s hp).mul_left ih
    · simp only [hp, ite_false, one_mul]
      exact ih

end BathFamilies
