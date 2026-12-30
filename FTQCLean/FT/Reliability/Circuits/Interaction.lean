/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Circuits.Insertions
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Star.Basic
import Mathlib.Data.List.Sublists

/-!
# Cancellation in a layer with several insertions

To average the squared error of a layer one must add the terms indexed by
the recorded outcomes before bounding them. The result depends linearly on
the map from the observable after the layer to the observable before it.
If this map commutes with right multiplication by one insertion, and that
insertion commutes with all later ones, the expression vanishes. The order
of the other insertions is arbitrary.
-/

namespace Reliability.Insertions

variable {ι R : Type*} [Ring R]

/-- With the adjoint half fixed, sum over all divisions of the insertions
on the right of an observable. -/
def right (W : ι → R) (Φ : R → R) : List ι → R → R
  | [], x => Φ x
  | i :: l, x => right W Φ l x * W i - right W Φ l (x * W i)

/-- A sufficient condition for the commuting property to pass through
a string of later insertions. -/
theorem right_commutes (W : ι → R) (Φ : R → R) (u : R) (l : List ι)
    (hΦ : ∀ x, Φ (x * u) = Φ x * u) (h : ∀ j ∈ l, W j * u = u * W j) (x : R) :
    right W Φ l (x * u) = right W Φ l x * u := by
  induction l generalizing x with
  | nil => exact hΦ x
  | cons i l ih =>
    have hu := h i List.mem_cons_self
    have hl : ∀ j ∈ l, W j * u = u * W j := fun j hj ↦ h j (List.mem_cons_of_mem _ hj)
    rw [right, right, ih hl, mul_assoc x u, ← hu, ← mul_assoc x, ih hl, sub_mul]
    rw [mul_assoc, ← hu, ← mul_assoc]

/-- Cancellation is exact even when the earlier operators do not commute. -/
theorem right_cancel (W : ι → R) (Φ : R → R) (i : ι) (a b : List ι)
    (hΦ : ∀ x, Φ (x * W i) = Φ x * W i) (h : ∀ j ∈ b, W j * W i = W i * W j) :
    right W Φ (a ++ i :: b) = fun _ ↦ 0 := by
  funext x
  induction a generalizing x with
  | nil => simp only [List.nil_append, right, right_commutes W Φ (W i) b hΦ h, sub_self]
  | cons k a ih => simp only [List.cons_append, right, ih, zero_mul, sub_zero]

theorem right_add (W : ι → R) (Φ Ψ : R → R) (l : List ι) :
    right W (fun x ↦ Φ x + Ψ x) l = fun x ↦ right W Φ l x + right W Ψ l x := by
  funext x
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    simp only [right, ih, add_mul]
    abel

variable [StarRing R]

/-- Sum over the adjoint half of the same expression. -/
def left (W : ι → R) (Φ : R → R) : List ι → R → R
  | [], x => Φ x
  | i :: l, x => star (W i) * left W Φ l x - left W Φ l (star (W i) * x)

/-- The expression with two ordered lists after summing the outcome
operators of a layer. -/
def pair (W : ι → R) (Φ : R → R) (l r : List ι) : R :=
  left W (right W Φ r) l 1

theorem pair_cancel (W : ι → R) (Φ : R → R) (l : List ι) (i : ι) (a b : List ι)
    (hΦ : ∀ x, Φ (x * W i) = Φ x * W i) (h : ∀ j ∈ b, W j * W i = W i * W j) :
    pair W Φ l (a ++ i :: b) = 0 := by
  have hz (x : R) : left W (fun _ ↦ 0) l x = 0 := by
    induction l generalizing x with
    | nil => rfl
    | cons j t ih => simp only [left, ih, mul_zero, sub_zero]
  rw [pair, right_cancel W Φ i a b hΦ h, hz]

theorem pair_add (W : ι → R) (Φ Ψ : R → R) (l r : List ι) :
    pair W (fun x ↦ Φ x + Ψ x) l r = pair W Φ l r + pair W Ψ l r := by
  have h (u v : R → R) (x : R) :
      left W (fun y ↦ u y + v y) l x = left W u l x + left W v l x := by
    induction l generalizing x with
    | nil => rfl
    | cons i t ih =>
      simp only [left, ih, mul_add]
      abel
  rw [pair, right_add, h]
  rfl

theorem pair_zero (W : ι → R) (l r : List ι) :
    pair W (fun _ ↦ 0) l r = 0 := by
  have h := pair_add W (fun _ ↦ 0) (fun _ ↦ 0) l r
  simp only [add_zero] at h
  exact add_left_cancel (show _ + _ = _ + 0 from h.symm.trans (add_zero _).symm)

/-- Evaluation for two single operators. In applications `K = L`. -/
theorem pair_single (W : ι → R) (K L : R) (l r : List ι) :
    pair W (fun x ↦ star K * x * L) l r = star (layer W W K l) * layer W W L r := by
  have hr : right W (fun y ↦ star K * y * L) r =
      fun x ↦ star K * x * layer W W L r := by
    funext x
    induction r generalizing x with
    | nil => rw [layer_nil, right]
    | cons i t ih =>
      rw [layer_cons, right, ih, ih]
      simp only [mul_sub, mul_assoc]
  have hl (x : R) :
      left W (fun y ↦ star K * y * layer W W L r) l x =
        star (layer W W K l) * x * layer W W L r := by
    induction l generalizing x with
    | nil => rw [layer_nil, left]
    | cons i t ih =>
      rw [layer_cons, left, ih, ih]
      simp only [star_sub, star_mul, sub_mul, mul_assoc]
  rw [pair, hr, hl, mul_one]

/-- Evaluation for an entire list of Kraus operators of a fixed layer. -/
theorem outcome_sum (W : ι → R) (K : List R) (l r : List ι) :
    pair W (fun x ↦ (K.map fun a ↦ star a * x * a).sum) l r =
      (K.map fun a ↦ star (layer W W a l) * layer W W a r).sum := by
  induction K with
  | nil => simp only [List.map_nil, List.sum_nil, pair_zero]
  | cons a t ih => simp only [List.map_cons, List.sum_cons, pair_add, pair_single, ih]

variable {γ : Type*}

/-- Ordered product of maps acting on observables. -/
def chain (D : γ → R →+ R) : List γ → R → R
  | [], x => x
  | d :: t, x => D d (chain D t x)

/-- A list of gate contributions covers the insertions if each one
commuting with all later insertions can affect one of the indicated gates. -/
def Covers (W : ι → R) (D : γ → R →+ R) (l : List ι) (s : List γ) : Prop :=
  ∀ (a b : List ι) (i : ι), l = a ++ i :: b → (∀ j ∈ b, W j * W i = W i * W j) →
    ∃ d ∈ s, ∃ x, D d (x * W i) ≠ D d x * W i

omit [StarRing R] in
theorem chain_commutes (D : γ → R →+ R) (s : List γ) (u : R)
    (h : ∀ d ∈ s, ∀ x, D d (x * u) = D d x * u) (x : R) :
    chain D s (x * u) = chain D s x * u := by
  induction s with
  | nil => rfl
  | cons d t ih =>
    rw [chain, chain, ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)), h d List.mem_cons_self]

theorem covers_of_ne_zero (W : ι → R) (D : γ → R →+ R) (s : List γ) (l r : List ι)
    (h : pair W (chain D s) l r ≠ 0) : Covers W D r s := by
  classical
  intro a b i hr hb
  subst r
  by_contra hn
  apply h
  apply pair_cancel W _ l i a b _ hb
  apply chain_commutes
  intro d hd x
  exact not_ne_iff.mp fun hn' ↦ hn ⟨d, hd, x, hn'⟩

omit [StarRing R] in
/-- Expand the product of identity plus each gate contribution. -/
theorem chain_expand (D : γ → R →+ R) (s : List γ) (x : R) :
    chain (fun d ↦ AddMonoidHom.id R + D d) s x =
      (s.sublists'.map fun t ↦ chain D t x).sum := by
  induction s with
  | nil => simp [chain]
  | cons d t ih =>
    simp only [chain, AddMonoidHom.add_apply, AddMonoidHom.id_apply, ih,
      List.sublists'_cons, List.map_append, List.sum_append, List.map_map,
      Function.comp_def, map_list_sum, List.sum_map_add]

private theorem pair_list (W : ι → R) (D : γ → R → R) (s : List γ) (l r : List ι) :
    pair W (fun x ↦ (s.map fun d ↦ D d x).sum) l r =
      (s.map fun d ↦ pair W (D d) l r).sum := by
  induction s with
  | nil => simp only [List.map_nil, List.sum_nil, pair_zero]
  | cons d t ih => simp only [List.map_cons, List.sum_cons, pair_add, ih]

/-- Every uncovered term can be dropped from the expansion. No positivity
or independence of the insertion operators is needed here. -/
theorem covered_expansion (W : ι → R) (D : γ → R →+ R) (s : List γ) (l r : List ι)
    [DecidablePred (Covers W D r)] :
    pair W (chain (fun d ↦ AddMonoidHom.id R + D d) s) l r =
      ((s.sublists'.filter (fun t ↦ decide (Covers W D r t))).map
        fun t ↦ pair W (chain D t) l r).sum := by
  rw [funext (chain_expand D s), pair_list W (chain D)]
  generalize s.sublists' = terms
  induction terms with
  | nil => rfl
  | cons t ts ih =>
    by_cases h : Covers W D r t
    · simp [h, ih]
    · have hz := not_ne_iff.mp (mt (covers_of_ne_zero W D t l r) h)
      simp [h, hz, ih]

/-- For an actual list of outcome operators, the sum of squares is exactly
the sum over the terms satisfying the coverage condition. The hypothesis on
the layer is the factorization of its action on observables into local maps. -/
theorem sum_squares (W : ι → R) (D : γ → R →+ R) (s : List γ) (l : List ι)
    (K : List R) (hK : ∀ x, (K.map fun a ↦ star a * x * a).sum =
      chain (fun d ↦ AddMonoidHom.id R + D d) s x) [DecidablePred (Covers W D l)] :
    (K.map fun a ↦ star (layer W W a l) * layer W W a l).sum =
      ((s.sublists'.filter (fun t ↦ decide (Covers W D l t))).map
        fun t ↦ pair W (chain D t) l l).sum := by
  rw [← outcome_sum, funext hK, covered_expansion]

/-- Action on observables of a finite family of outcome operators. -/
def observe (K : List R) : R →+ R where
  toFun x := (K.map fun a ↦ star a * x * a).sum
  map_zero' := by simp
  map_add' x y := by simp only [mul_add, add_mul, List.sum_map_add]

/-- Difference of this action from the identity. -/
def change (K : List R) : R →+ R := observe K - AddMonoidHom.id R

/-- All possible products, in the order of application of the layers. -/
def outcomes : List (List R) → List R
  | [] => [1]
  | K :: t => K.flatMap fun a ↦ (outcomes t).map fun b ↦ b * a

theorem conjugate_sum (K : List R) (a x : R) :
    observe (K.map fun b ↦ b * a) x = star a * observe K x * a := by
  induction K with
  | nil => simp [observe]
  | cons b t ih =>
    change star (b * a) * x * (b * a) + observe (t.map fun c ↦ c * a) x =
      star a * (star b * x * b + observe t x) * a
    rw [ih, star_mul, mul_add, add_mul]
    simp only [mul_assoc]

theorem observe_append (K L : List R) (x : R) :
    observe (K ++ L) x = observe K x + observe L x := by
  simp only [observe, AddMonoidHom.coe_mk, ZeroHom.coe_mk, List.map_append, List.sum_append]

theorem observe_cons (K : List R) (t : List (List R)) (x : R) :
    observe (outcomes (K :: t)) x = observe K (observe (outcomes t) x) := by
  induction K with
  | nil => simp [outcomes, observe]
  | cons a K ih =>
    change observe (((outcomes t).map fun b ↦ b * a) ++ outcomes (K :: t)) x =
      star a * observe (outcomes t) x * a + observe K (observe (outcomes t) x)
    rw [observe_append, conjugate_sum, ih]

/-- The factorization used for the expansion holds for any finite sequence
of instruments. Each Kraus path occurs with its multiplicity. -/
theorem factorization (s : List (List R)) (x : R) :
    observe (outcomes s) x = chain (fun d ↦ AddMonoidHom.id R + change d) s x := by
  induction s with
  | nil => simp [observe, outcomes, chain]
  | cons K t ih =>
    rw [observe_cons, ih, chain, change, add_sub_cancel]

/-- A gate whose operators commute with an insertion cannot be needed to
cover that insertion. -/
theorem unaffected (K : List R) (u : R) (h : ∀ a ∈ K, a * u = u * a) (x : R) :
    change K (x * u) = change K x * u := by
  suffices hh : observe K (x * u) = observe K x * u by
    simp only [change, AddMonoidHom.sub_apply, AddMonoidHom.id_apply, hh, sub_mul]
  induction K with
  | nil => simp [observe]
  | cons a t ih =>
    change star a * (x * u) * a + observe t (x * u) =
      (star a * x * a + observe t x) * u
    rw [ih (fun j hj ↦ h j (List.mem_cons_of_mem _ hj)), add_mul]
    simp only [mul_assoc, h a List.mem_cons_self]

/-- The sum of squares formula with the actual outcome operators. -/
theorem instrument_sum (W : ι → R) (s : List (List R)) (l : List ι)
    [DecidablePred (Covers W change l)] :
    ((outcomes s).map fun a ↦ star (layer W W a l) * layer W W a l).sum =
      ((s.sublists'.filter (fun t ↦ decide (Covers W change l t))).map
        fun t ↦ pair W (chain change t) l l).sum :=
  sum_squares W change s l (outcomes s) (factorization s)

/-- A necessary incidence for each place in a nonzero summand. -/
theorem reaches (W : ι → R) (t : List (List R)) (l a b : List ι) (i : ι)
    (h : pair W (chain change t) l (a ++ i :: b) ≠ 0) :
    (∃ j ∈ b, W j * W i ≠ W i * W j) ∨ ∃ K ∈ t, ∃ k ∈ K, k * W i ≠ W i * k := by
  classical
  by_cases hu : ∀ j ∈ b, W j * W i = W i * W j
  · obtain ⟨K, hK, x, hx⟩ := covers_of_ne_zero W change t l _ h a b i rfl hu
    right
    refine ⟨K, hK, ?_⟩
    by_contra hn
    exact hx (unaffected K (W i) (fun k hk ↦ not_ne_iff.mp fun h' ↦ hn ⟨k, hk, h'⟩) x)
  · left
    by_contra hn
    exact hu fun j hj ↦ not_ne_iff.mp fun h' ↦ hn ⟨j, hj, h'⟩

end Reliability.Insertions
