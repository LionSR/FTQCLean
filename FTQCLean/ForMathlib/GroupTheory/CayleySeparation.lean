/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.GroupTheory.CayleyFamily
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Group
import Mathlib.Tactic.Positivity

/-!
# Amplifying Cayley families without repeated elements

A plain product of labelled generators can have collisions. Insert
a fixed group element between successive factors instead. If every
nontrivial quotient of two generators has at least `q` conjugates,
fewer than `|G|` choices are bad whenever the square of the new degree
is less than `q`. Translation preserves the operator norm. In this way
the usual spectral amplification yields genuine sets of generators.

This is a new elementary counting argument for use with the finite
special linear groups in `SLThreeGap`.
-/

open Finset

namespace CayleyFamily

variable {G ι κ T : Type*} [Group G] [Fintype G] [Fintype ι] [Fintype κ] [Fintype T]

/-- Distinct generator labels have quotients with many conjugates.
A witness is a family of conjugating elements indexed by `T`. -/
def Separated (a : ι → G) (T : Type*) : Prop :=
  ∀ i j, i ≠ j → ∃ f : T → G,
    Function.Injective fun t => f t * (a i * (a j)⁻¹) * (f t)⁻¹

omit [Fintype ι] [Fintype κ] in
private theorem fiber_le {x y : G} {f : T → G}
    (hf : Function.Injective fun t => f t * x * (f t)⁻¹) (S : Finset G)
    (h : ∀ g ∈ S, g * x * g⁻¹ = y) :
    #S * Fintype.card T ≤ Fintype.card G := by
  let φ (u : S × T) := u.1.val * (f u.2)⁻¹
  have hφ (u : S × T) : (φ u)⁻¹ * y * φ u = f u.2 * x * (f u.2)⁻¹ := by
    rw [← h u.1 u.1.property]
    unfold φ
    group
  have hin : Function.Injective φ := by
    rintro ⟨g,t⟩ ⟨g',t'⟩ he
    have hh : t = t' := hf ((hφ (g,t)).symm.trans
      ((congrArg (fun z => z⁻¹ * y * z) he).trans (hφ (g',t'))))
    subst t'
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  simpa only [Fintype.card_prod,Fintype.card_coe] using Fintype.card_le_of_injective φ hin

omit [Fintype G] [Fintype ι] [Fintype κ] in
private theorem collision_eq {x y u v g : G} (he : x * g * u = y * g * v) :
    g * (u * v⁻¹) * g⁻¹ = x⁻¹ * y := by
  have h : y = x * g * u * (g*v)⁻¹ := by rw [he]; group
  rw [h]
  group

omit [Fintype G] in
/-- One translation suffices simultaneously for every pair of labels. -/
theorem separated_product [Finite G] {a : ι → G} {b : κ → G} (ha : Separated a T)
    (hb : Function.Injective b) (hq : (Fintype.card κ * Fintype.card ι) ^ 2 < Fintype.card T) :
    ∃ g : G, Function.Injective fun u : κ × ι => b u.1 * g * a u.2 := by
  let := Fintype.ofFinite G
  classical
  let P := (κ × ι) × (κ × ι)
  let bad (u : P) := univ.filter fun g : G =>
    u.1.2 ≠ u.2.2 ∧ b u.1.1 * g * a u.1.2 = b u.2.1 * g * a u.2.2
  have hbad (u : P) : (bad u).card * Fintype.card T ≤ Fintype.card G := by
    by_cases hu : u.1.2 = u.2.2
    · simp [bad,hu]
    obtain ⟨f,hf⟩ := ha _ _ hu
    exact fiber_le (y := (b u.1.1)⁻¹ * b u.2.1) hf (bad u)
      (fun g hg => collision_eq (mem_filter.mp hg).2.2)
  let S := univ.biUnion bad
  have hs : S.card < Fintype.card G := by
    have ht : Fintype.card P < Fintype.card T := by
      simpa [P,Fintype.card_prod,sq] using hq
    have hv : S.card * Fintype.card T < Fintype.card G * Fintype.card T := by
      calc
        _ ≤ (∑ u, (bad u).card) * Fintype.card T :=
          Nat.mul_le_mul_right _ card_biUnion_le
        _ ≤ ∑ _u : P, Fintype.card G := by
          rw [sum_mul]
          exact sum_le_sum fun u _ => hbad u
        _ = Fintype.card G * Fintype.card P := by
          rw [sum_const,card_univ,smul_eq_mul,mul_comm]
        _ < _ := Nat.mul_lt_mul_of_pos_left ht Fintype.card_pos
    exact lt_of_mul_lt_mul_right hv (Nat.zero_le _)
  obtain ⟨g,hg⟩ := exists_mem_notMem_of_card_lt_card
    (show #S < #(univ : Finset G) by rwa [card_univ])
  refine ⟨g,?_⟩
  rintro ⟨x,i⟩ ⟨y,j⟩ e
  change b x * g * a i = b y * g * a j at e
  have hij : i = j := by
    by_contra hn
    exact hg.2 (mem_biUnion.mpr ⟨((x,i),(y,j)),mem_univ _,mem_filter.mpr ⟨mem_univ _,hn,e⟩⟩)
  subst j
  exact Prod.ext (hb (mul_right_cancel (mul_right_cancel e))) rfl

/-- Right translation of all labels does not change the spectral bound. -/
theorem SpectralBound.translate {a : ι → G} {L : ℝ} (ha : SpectralBound a L) (g : G) :
    SpectralBound (fun i => a i * g) L := by
  intro w hw
  have h := ha (fun x => w (x*g)) ((sum_mul_right_eq w g).trans hw)
  rw [sum_mul_right_eq (fun x => w x ^ 2) g] at h
  simpa only [mul_assoc] using h

/-- **Distinct-product amplification.** The resulting labels form a set
of degree `|ι|^k` with contraction bounded by the `k`-th power of the
original contraction, even when the ordinary words have repetitions. -/
theorem SpectralBound.distinct {a : ι → G} {L : ℝ} (hL : 0 ≤ L) (ha : SpectralBound a L)
    (hi : Nonempty ι) (hs : Separated a T) (k : ℕ)
    (hk : (Fintype.card ι ^ k) ^ 2 < Fintype.card T) :
    ∃ b : (Fin k → ι) → G, Function.Injective b ∧ SpectralBound b (L ^ k) := by
  induction k with
  | zero =>
    refine ⟨fun _ => 1,fun _ _ _ => Subsingleton.elim _ _,?_⟩
    intro w _
    simp
  | succ k ih =>
    have hsmall : (Fintype.card ι ^ k) ^ 2 < Fintype.card T :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.pow_le_pow_right Fintype.card_pos
        (Nat.le_succ _)) _) hk
    obtain ⟨b,hb,hb'⟩ := ih hsmall
    obtain ⟨g,hg⟩ := separated_product hs hb (by
      simpa only [Fintype.card_fun,Fintype.card_fin,pow_succ] using hk)
    let e := (Fin.consEquiv fun _ : Fin (k+1) => ι).symm.trans (Equiv.prodComm _ _)
    refine ⟨_,hg.comp e.injective,?_⟩
    rw [pow_succ]
    exact ((hb'.translate g).mul (pow_nonneg hL k) ha).of_equiv e fun _ => rfl

end CayleyFamily
