/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import FTQCLean.FT.Noise.Models.GroupedInteractions
import FTQCLean.Machine.Transport.Array.Echo

/-!
# Dephasing controlled by a quantum register

Each bath basis state selects a spatial profile of rotation angles.
The operator remains coherent on superpositions. The norm charge
for any particular atom is bounded by the maximum magnitude of its
angle, independently of the dimension of the bath.
-/

open Finset Matrix AmplitudeMasks
open PersistentEnv (Joint envBlock Couplings Burst)
open scoped MatrixOrder Kronecker ComplexOrder Matrix.Norms.L2Operator

namespace AtomArray.Transport.Rail

noncomputable section

namespace FieldBath

variable {R A B E L : Type} [Fintype R] [DecidableEq R] [Fintype E] [DecidableEq E]

open Echo (rotation turn)

def field (θ : E → R → ℝ) : Joint R E :=
  diagonal fun x => ∏ i, turn (θ x.2 i) (x.1 i) (x.1 i)

omit [Fintype E] [DecidableEq R] in
theorem block (θ : E → R → ℝ) (i j : E) :
    envBlock (field θ) i j = if i = j then rotation (θ i) else 0 := by
  ext x y
  rw [envBlock, Matrix.of_apply, field, diagonal_apply]
  by_cases hi : i = j
  · simp [hi, Echo.rotation_diagonal, diagonal_apply]
  · simp [hi]

omit [Fintype E] [DecidableEq R] in
theorem field_zero : field (0 : E → R → ℝ) = 1 := by
  simp [field, Echo.turn_zero]

theorem field_add (θ φ : E → R → ℝ) : field (θ + φ) = field θ * field φ := by
  simp only [field, Pi.add_apply, diagonal_mul_diagonal]
  refine congrArg diagonal (funext fun x => ?_)
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  rw [Echo.turn_add, turn, turn, diagonal_mul_diagonal]
  simp

omit [Fintype E] [DecidableEq R] in
theorem star (θ : E → R → ℝ) : (field θ)ᴴ = field (-θ) := by
  ext x y
  by_cases h : x = y
  · subst y
    rw [field, field, conjTranspose_apply, diagonal_apply_eq, diagonal_apply_eq, star_prod]
    refine prod_congr rfl fun i _ => ?_
    exact congrFun (congrFun (Echo.turn_star (θ x.2 i)) _) _
  · simp [field, h, Ne.symm h]

theorem gram (θ : E → R → ℝ) : (field θ)ᴴ * field θ = 1 := by
  rw [star, ← field_add, neg_add_cancel, field_zero]

omit [Fintype E] [DecidableEq R] in
theorem support [Finite E] {S : Finset R} {θ : E → R → ℝ} (hs : ∀ i x, x ∉ S → θ i x = 0) :
    field θ ∈ PersistentEnv.interactionsOn S := by
  classical
  refine PersistentEnv.supported_joint fun i j => ?_
  rw [block]
  split
  · have he : (fun x => turn (θ i x)) = fun x => if x ∈ S then turn (θ i x) else 1 := by
      funext x
      split
      · rfl
      · simp [hs i x ‹_›, Echo.turn_zero]
    rw [rotation, he]
    exact Matrix.isSupportedOn_piKron_ite S _
  · exact Matrix.IsSupportedOn.zero _

theorem small {θ : E → R → ℝ} {a : R} {ε : ℝ} (he : 0 ≤ ε) (h : ∀ i, ‖θ i a‖ ≤ ε)
    (hz : ∀ i x, x ≠ a → θ i x = 0) : ‖field θ - 1‖ ≤ ε := by
  classical
  rw [field, ← diagonal_one, diagonal_sub, Matrix.l2_opNorm_diagonal]
  apply (pi_norm_le_iff_of_nonneg he).mpr
  rintro ⟨x, i⟩
  rw [prod_eq_single_of_mem a (mem_univ _)]
  · rw [turn, diagonal_apply_eq, mul_comm _ Complex.I]
    refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
    split <;> simpa using h i
  · intro j _ hj
    simp [hz i j hj, Echo.turn_zero]

variable [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

def primary (B : Type) (θ : E → A → ℝ) : E → A ⊕ B → ℝ :=
  fun i => Sum.elim (θ i) 0

def site (B : Type) [DecidableEq B] (θ : E → A → ℝ) (a : A) : E → A ⊕ B → ℝ :=
  fun i b => if b = .inl a then θ i a else 0

omit [Fintype A] [Fintype B] [Fintype E] [DecidableEq E] in
theorem away (θ : E → A → ℝ) (a : A) (i : E) (b : A ⊕ B) (hb : b ≠ .inl a) :
    site B θ a i b = 0 := by simp [site, hb]

omit [Fintype B] [Fintype E] [DecidableEq E] in
theorem sum_site (θ : E → A → ℝ) :
    ∑ a, site B θ a = primary B θ := by
  funext i a
  rw [Finset.sum_apply, Finset.sum_apply]
  rcases a with a | b
  · rw [sum_eq_single_of_mem a (mem_univ _)]
    · simp [site, primary]
    · exact fun j _ hj => away _ _ _ _ (fun h => hj (Sum.inl.inj h.symm))
  · simp [site, primary]

variable {θ : E → A → ℝ} {ε : ℝ}

/-- A physical coupling per primary, with no independent baths. -/
def sites (B : Type) [Fintype B] [DecidableEq B] (θ : E → A → ℝ) (he : 0 ≤ ε)
    (h : ∀ i a, ‖θ i a‖ ≤ ε) :
    Couplings (fun a : A => ({Sum.inl a} : Finset (A ⊕ B))) E (fun _ => ε) where
  order := univ.toList
  once := nodup_toList _
  all _ := by simp
  U a := field (site B θ a)
  neutral _ := 1
  support a := support fun i x hx => away _ _ _ _ (by simpa using hx)
  unitary _ := gram _
  contract _ := by simp
  small a := by
    rw [one_kronecker_one]
    exact small (a := .inl a) he (fun i => by simpa only [site, ite_true] using h i a)
      (away θ a)

private theorem product (l : List A) :
    (l.map fun a => field (site B θ a)).prod = field ((l.map (site B θ)).sum) := by
  induction l with
  | nil => simp [field_zero]
  | cons a l ih => rw [List.map_cons, List.map_cons, List.prod_cons, List.sum_cons, field_add, ih]

theorem sites_actual (he : 0 ≤ ε) (h : ∀ i a, ‖θ i a‖ ≤ ε) :
    (sites B θ he h).eval (fun _ => .actual) = field (primary B θ) := by
  change (univ.toList.map fun a => field (site B θ a)).prod = _
  rw [product, ← List.sum_toFinset _ (nodup_toList _), toList_toFinset, sum_site]

variable [Fintype L] [DecidableEq L] {S : L → Finset (A ⊕ B)} (f : A → L)

omit [Fintype B] [Fintype E] [DecidableEq B] [DecidableEq A] [DecidableEq E] [Fintype L] in
theorem cell_load (l : L) :
    Grouped.load f (fun _ => ε) l = (univ.filter (fun a => f a = l)).card * ε := by
  rw [Grouped.load, ← sum_filter, sum_const, nsmul_eq_mul]

def grouped (hs : ∀ a, Sum.inl a ∈ S (f a)) {N : ℕ}
    (hn : ∀ l, (univ.filter fun a => f a = l).card ≤ N) (he : 0 ≤ ε)
    (h : ∀ i a, ‖θ i a‖ ≤ ε) : Burst S E (fun _ => N * ε) :=
  (sites B θ he h).burst.collect f (fun a => singleton_subset_iff.mpr (hs a))
    (mul_nonneg (Nat.cast_nonneg _) he) (fun l => by
      rw [cell_load]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn l) he)

theorem grouped_actual (hs : ∀ a, Sum.inl a ∈ S (f a)) {N : ℕ}
    (hn : ∀ l, (univ.filter fun a => f a = l).card ≤ N) (he : 0 ≤ ε)
    (h : ∀ i a, ‖θ i a‖ ≤ ε) :
    (grouped f hs hn he h).eval (fun _ => .actual) = field (primary B θ) := by
  rw [grouped, Burst.collect_actual]
  exact sites_actual _ _

end FieldBath

end

end AtomArray.Transport.Rail
