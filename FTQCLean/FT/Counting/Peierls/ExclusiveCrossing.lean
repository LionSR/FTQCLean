/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Decoding.Matching.WeightedMatching
import FTQCLean.FT.Noise.Risk.BalancedAlternatives

/-!
# Indistinguishable crossings in an exclusive noise model

A location can have several mechanisms with the same link and several
with no observable effect. Keep all of their probability mass. Two
assignments that differ by all links of a boundary crossing have the
same detector record and opposite logical answers. This fact holds for
every common assignment outside the selected locations.
-/

open Finset Matrix IndependentAmbiguity

namespace MatchingGraph

variable {Con Obs ι V I : Type*} [Fintype Con] [Fintype Obs] [Fintype ι]
  {P : DistProblem Con Obs ι} (G : MatchingGraph P V) [DecidableEq I]

/-- A choice at a single site, evaluated only through its matching
graph label. Choices of a mechanism belonging elsewhere have zero
probability and zero effect. -/
def choiceLabel (σ : ι → I) (i : I) (o : Option ι) : Option (Sym2 V) :=
  o.bind fun μ => if σ μ = i then G.lab μ else none

def bitChoice (σ : ι → I) (i : I) (e : Sym2 V) (b : Bool) (o : Option ι) : Prop :=
  G.choiceLabel σ i o = if b then some e else none

theorem bitChoice_unique {σ : ι → I} {i : I} {e : Sym2 V} {a b : Bool} {o : Option ι}
    (ha : G.bitChoice σ i e a o) (hb : G.bitChoice σ i e b o) : a = b := by
  have h := ha.symm.trans hb
  cases a <;> cases b <;> simp_all


open Classical in
/-- If a site can affect the record along only one link, its effective
bit has the sum of the rates of all mechanisms with that label. -/
theorem bitChoice_mass (σ : ι → I) (q : ι → ℝ) (i : I) (e : Sym2 V)
    (hl : ∀ μ, σ μ = i → G.lab μ = none ∨ G.lab μ = some e) (b : Bool) :
    ∑ x with G.bitChoice σ i e b x, siteProb σ q i x =
      bernoulliWeight (∑ μ with σ μ = i, if G.lab μ = some e then q μ else 0) b := by
  have ht : ∑ x with G.bitChoice σ i e true x, siteProb σ q i x =
      ∑ μ with σ μ = i, if G.lab μ = some e then q μ else 0 := by
    rw [sum_filter,Fintype.sum_option,sum_filter]
    simp only [bitChoice,choiceLabel,Option.bind_none,Option.bind_some,ite_true,
      reduceCtorEq,ite_false,zero_add]
    refine sum_congr rfl fun μ _ => ?_
    by_cases hs : σ μ = i <;> simp [hs,siteProb]
  cases b
  · have eq (x : Option ι) : G.bitChoice σ i e false x ↔ ¬ G.bitChoice σ i e true x := by
      cases x with
      | none => simp [bitChoice,choiceLabel]
      | some μ =>
        by_cases hs : σ μ = i
        · rcases hl μ hs with h | h <;> simp [bitChoice,choiceLabel,hs,h]
        · simp [bitChoice,choiceLabel,hs]
    have h1 := sum_filter_add_sum_filter_not univ (G.bitChoice σ i e true) (siteProb σ q i)
    simp_rw [eq]
    rw [ht,sum_siteProb,add_comm] at h1
    exact eq_sub_of_add_eq h1
  · exact ht

variable [Fintype I] [DecidableEq ι]

/-- Regroup the contributions of a row of the detector or logical
matrix by the site where an independent choice is made. -/
theorem dotProduct_choicePath (σ : ι → I) (c : I → Option ι) (U : Set V) {a : ι → F2}
    (ha : ∀ μ, a μ = (G.lab μ).elim 0 (Sym2.incidence U)) :
    a ⬝ᵥ F2.indicator (choicePath σ c) =
      ∑ i, (G.choiceLabel σ i (c i)).elim 0 (Sym2.incidence U) := by
  unfold dotProduct
  rw [← sum_fiberwise _ σ]
  refine sum_congr rfl fun i _ => ?_
  have e (μ : ι) (hμ : μ ∈ univ.filter fun μ => σ μ = i) :
      a μ * F2.indicator (choicePath σ c) μ = if c i = some μ then a μ else 0 := by
    simp [F2.indicator_apply,mem_choicePath,(mem_filter.mp hμ).2]
  rw [sum_congr rfl e]
  cases hc : c i with
  | none => simp [choiceLabel]
  | some μ =>
    by_cases h : σ μ = i <;> simp [choiceLabel,h,ha]

/-- Modulo two the internal points of a string cancel, including
repeated vertices and either orientation of every link. -/
theorem incidence_string (U : Set V) (v : ℕ → V) (d : ℕ) :
    ∑ i : Fin d, s(v i, v (i + 1 : ℕ)).incidence U = s(v 0, v d).incidence U := by
  classical
  induction d with
  | zero => simp [Sym2.incidence_mk,CharTwo.add_self_eq_zero]
  | succ d ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc,Fin.val_last,ih]
    simp only [Sym2.incidence_mk,add_assoc]
    rw [CharTwo.add_cancel_left]

variable {m : ℕ} {σ : ι → I} {site : Fin (m + 1) → I} {v : ℕ → V}

/-- The events that realize a pair of complementary rows. -/
noncomputable def rowEvent (σ : ι → I) (site : Fin (m + 1) → I)
    (v : ℕ → V) (z : Patterns m × Bool) :=
  cylinder site (fun i => G.bitChoice σ (site i) s(v i, v (i + 1 : ℕ)) (mask z i))

private theorem dot_row (hinj : Function.Injective site) (z : I → Option ι) {a : Patterns m}
    {x y : I → Option ι} (hx : x ∈ G.rowEvent σ site v (a, false))
    (hy : y ∈ G.rowEvent σ site v (a, true))
    (U : Set V) {f : ι → F2} (hf : ∀ μ, f μ = (G.lab μ).elim 0 (Sym2.incidence U)) :
    f ⬝ᵥ (F2.indicator (choicePath σ ((univ.image site).piecewise x z)) +
      F2.indicator (choicePath σ ((univ.image site).piecewise y z))) =
        s(v 0, v (m + 1)).incidence U := by
  rw [dotProduct_add,G.dotProduct_choicePath _ _ U hf,G.dotProduct_choicePath _ _ U hf,
    ← sum_add_distrib,← sum_subset (subset_univ (univ.image site))
      (by intro i _ hi; simp [Finset.piecewise,hi,CharTwo.add_self_eq_zero]),sum_image hinj.injOn,
    ← incidence_string]
  refine sum_congr rfl fun i _ => ?_
  have hi : site i ∈ univ.image site := mem_image_of_mem _ (mem_univ _)
  have ex := mem_cylinder.mp hx i
  have ey := mem_cylinder.mp hy i
  unfold bitChoice at ex ey
  simp only [Finset.piecewise,hi,ite_true,ex,ey]
  have h := mask_compl a i
  cases e : mask (a, false) i <;> cases e' : mask (a, true) i <;> simp_all only
    [ne_eq,not_true_eq_false,Bool.false_eq_true,Bool.true_eq_false,ite_true,ite_false,
      Option.elim_some,Option.elim_none,zero_add,add_zero]

/-- **Every complementary pair differs by a logical fault.**
The common choices off the crossing are unrestricted. -/
theorem logical_row (o : Obs) (hinj : Function.Injective site)
    (hA : v 0 ∈ G.A) (hB : v (m + 1) ∈ G.B) (hsep : v (m + 1) ∉ G.A)
    (z : I → Option ι) {a : Patterns m}
    {x y : I → Option ι} (hx : x ∈ G.rowEvent σ site v (a, false))
    (hy : y ∈ G.rowEvent σ site v (a, true)) :
    P.IsLogical (F2.indicator (choicePath σ ((univ.image site).piecewise x z)) +
      F2.indicator (choicePath σ ((univ.image site).piecewise y z))) := by
  classical
  constructor
  · funext d
    have ha : v 0 ≠ G.pos d := fun e => G.pos_notMem d (Or.inl (e ▸ hA))
    have hb : v (m + 1) ≠ G.pos d := fun e => G.pos_notMem d (Or.inr (e ▸ hB))
    rw [mulVec,G.dot_row hinj z hx hy {G.pos d} (G.H_eq d)]
    simp [Sym2.incidence_mk,ha,hb]
  · intro he
    have eq := congrFun he o
    rw [mulVec,G.dot_row hinj z hx hy G.A (G.L_eq o)] at eq
    simp [Sym2.incidence_mk,hA,hsep] at eq

end MatchingGraph
