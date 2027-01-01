/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Gates
/-!
# The numbers of locations and the logical outcome of the gadgets (Sections 12.2.3, 13.3)

Gottesman, Sections 12.2.3 and 13.3. The numbers of locations of the programs for the
measurement of logical operators depend on the operators only, not on the qubits on which the
programs act, nor on the parameters. Hence the logical outcome is one function of the outcomes of
the locations for all blocks. This file proves this, and bounds the numbers of locations.

## Main statements

* `iL`, `length_items`: the number of locations of a controlled Pauli operator.
* `jO_indep`, `mzV_indep`: the logical outcome does not depend on the qubits.
* `lmB`, `length_lm_le`: a bound of the number of locations of a logical measurement.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 13.3.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

/-! ### Independence of the qubits -/

section Lists

variable {A A' Bc Bc' K : Type}

/-- Programs of equal lengths, one after the other, have equal lengths. -/
theorem length_forE_eq {P : K → ℕ → List (MLoc A Bc)} {P' : K → ℕ → List (MLoc A' Bc')}
    (hP : ∀ k l, (P k l).length = (P' k l).length) (ks : List K) (l : ℕ) :
    (forE P ks l).length = (forE P' ks l).length := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih => rw [forE, forE, List.length_append, List.length_append, hP, ih]

/-- The outcomes of programs of equal lengths are read from the same locations. -/
theorem valE_indep [DecidableEq K] {P : K → ℕ → List (MLoc A Bc)}
    {P' : K → ℕ → List (MLoc A' Bc')} (hP : ∀ k l, (P k l).length = (P' k l).length)
    {v v' : K → ℕ → (ℕ → F2) → F2} (hv : ∀ k l r, v k l r = v' k l r) (ks : List K) (l : ℕ)
    (r : ℕ → F2) : valE P v ks l r = valE P' v' ks l r := by
  induction ks generalizing l with
  | nil => rfl
  | cons k ks ih => rw [valE, valE, hP, hv, ih]

end Lists

section Items

variable {D V V' Bc Bc' : Type} [DecidableEq D] [Fintype D]

/-- **The number of locations of a controlled Pauli operator.** -/
def iL (P : Pauli D) : ℕ :=
  (univ.filter fun x => P.z x = 1).card * 5 + ((univ.filter fun x => P.x x = 1).card * 7 + 1)

omit [DecidableEq D] in
/-- The number of locations of a controlled Pauli operator. -/
theorem length_itemsP (w : D ⊕ D ⊕ Unit ↪ V) (x₀ : D) (e : Option Bc) (P : Pauli D) :
    ((itemsP x₀ e P).flatMap (Item.prog w)).length = iL P := by
  have h : ∀ (ks : List D) (k : Knd) (c : ℕ), (∀ x, ((⟨e, x, k⟩ : Item D Bc).prog w).length = c) →
      ((ks.map fun x => (⟨e, x, k⟩ : Item D Bc)).flatMap (Item.prog w)).length =
        ks.length * c := by
    intro ks k c hc
    induction ks with
    | nil => simp
    | cons x ks ih =>
      rw [List.map_cons, List.flatMap_cons, List.length_append, ih, hc, List.length_cons,
        Nat.succ_mul, add_comm]
  rw [itemsP, List.flatMap_append, List.flatMap_append, List.length_append, List.length_append,
    h _ .Z 5 fun _ => rfl, h _ .X 7 fun _ => rfl, length_toList, length_toList]
  rfl

omit [DecidableEq D] in
/-- **The number of locations of a product of controlled Pauli operators.** -/
theorem length_items (w : D ⊕ D ⊕ Unit ↪ V) (x₀ : D) (en : List (Option Bc × Pauli D)) :
    ((enI x₀ en).flatMap (Item.prog w)).length = ((en.map Prod.snd).map iL).sum := by
  induction en with
  | nil => rfl
  | cons f fs ih =>
    rw [enI, List.flatMap_cons, List.flatMap_append, List.length_append, length_itemsP, ← enI, ih]
    rfl

omit [Fintype D] in
/-- The outcomes of the measurement of the cat qubits do not depend on the qubits. -/
theorem roO_indep (w : D ⊕ D ⊕ Unit ↪ V) (w' : D ⊕ D ⊕ Unit ↪ V') (ks : List D) (l : ℕ)
    (r : ℕ → F2) : roO Bc w ks l r = roO Bc' w' ks l r := by
  have h : ∀ (k : D) (l : ℕ), ([MLoc.had (Bc := Bc) (cW w k), .meas (cW w k)]).length =
      ([MLoc.had (Bc := Bc') (cW w' k), .meas (cW w' k)]).length := fun _ _ => rfl
  exact valE_indep (P := fun x _ => [MLoc.had (Bc := Bc) (cW w x), .meas (cW w x)])
    (P' := fun x _ => [MLoc.had (Bc := Bc') (cW w' x), .meas (cW w' x)]) h
    (fun _ _ _ => rfl) ks l r

/-- The outcome of the measurement of a Pauli operator does not depend on the qubits. -/
theorem cmV_indep (w : D ⊕ D ⊕ Unit ↪ V) (w' : D ⊕ D ⊕ Unit ↪ V') (t : ℕ) (x₀ : D)
    {en : List (Option Bc × Pauli D)} {en' : List (Option Bc' × Pauli D)}
    (hen : en.map Prod.snd = en'.map Prod.snd) (l : ℕ) (r : ℕ → F2) :
    cmV w t x₀ en l r = cmV w' t x₀ en' l r := by
  rw [cmV, cmV, length_items, length_items, length_prepCat, length_prepCat, hen]
  exact sum_congr rfl fun x _ => congrFun (roO_indep w w' (Fintype.univList D) _ r) x

/-- The number of locations of the measurement does not depend on the qubits. -/
theorem length_cm_indep (w : D ⊕ D ⊕ Unit ↪ V) (w' : D ⊕ D ⊕ Unit ↪ V') (t : ℕ) (x₀ : D)
    {en : List (Option Bc × Pauli D)} {en' : List (Option Bc' × Pauli D)}
    (hen : en.map Prod.snd = en'.map Prod.snd) (l : ℕ) :
    (cm w t x₀ en l).length = (cm w' t x₀ en' l).length := by
  rw [length_cm, length_cm, length_items, length_items, hen]

/-- **The outcomes decided do not depend on the qubits.** -/
theorem jO_indep {K : Type} [DecidableEq K] [Fintype K] (w : D ⊕ D ⊕ Unit ↪ V)
    (w' : D ⊕ D ⊕ Unit ↪ V') (t : ℕ) (x₀ : D) {en : K → List (Option Bc × Pauli D)}
    {en' : K → List (Option Bc' × Pauli D)}
    (hen : ∀ k, (en k).map Prod.snd = (en' k).map Prod.snd) (ks : List K) (l : ℕ) (r : ℕ → F2) :
    jO w t x₀ en ks l r = jO w' t x₀ en' ks l r := by
  have h1 : (jr w t x₀ en ks 0).length = (jr w' t x₀ en' ks 0).length :=
    length_forE_eq (fun k l => length_cm_indep w w' t x₀ (hen k) l) ks 0
  have h2 : jV w t x₀ en ks = jV w' t x₀ en' ks := funext fun l => funext fun r =>
    valE_indep (fun k l => length_cm_indep w w' t x₀ (hen k) l)
      (fun k l r => cmV_indep w w' t x₀ (hen k) l r) ks l r
  rw [jO, jO, h1, h2]

end Items

section Logical

variable {ι κ N lam V V' Bc Bc' : Type} [Fintype ι] [DecidableEq ι] [Fintype N] [DecidableEq N]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} (F : S.Frame lam κ) [Fintype κ] [DecidableEq κ]

/-- **The logical outcome of the measurement of `Z` does not depend on the qubits.** -/
theorem mzV_indep (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V)
    (w' : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V') (t : ℕ) (x₀ : (Fin 2 × N) × ι)
    (n : N × lam) (l : ℕ) (r : ℕ → F2) :
    mzV F w t x₀ n Bc l r = mzV F w' t x₀ n Bc' l r := by
  have h := jO_indep w w' t x₀ (en := lEn F (one Bc (eb 0 (aZ n))))
    (en' := lEn F (one Bc' (eb 0 (aZ n)))) (fun k => by cases k <;> rfl)
    (lK (Fin 2 × N) κ) l r
  unfold mzV lB lS
  rw [h]

end Logical

/-! ### Bounds -/

section Bounds

variable {ι κ Λ lam V Bc : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [Fintype lam] [DecidableEq lam] {S : StabCode ι} (F : S.Frame lam κ) [Fintype κ] [DecidableEq κ]

/-- **A bound of the number of locations of a logical measurement** with the generators, for `d`
qubits and `m` operators. -/
def lmB (t d m : ℕ) : ℕ :=
  nR t * (m * (2 * d + (nR t * (d * 4) + d) + (2 * (12 * d + 1) + d * 2)))

/-- The number of locations of a controlled Pauli operator. -/
theorem iL_le {D : Type} [Fintype D] (P : Pauli D) : iL P ≤ 12 * Fintype.card D + 1 := by
  have h1 : (univ.filter fun x => P.z x = 1).card ≤ Fintype.card D := card_filter_le _ _
  have h2 : (univ.filter fun x => P.x x = 1).card ≤ Fintype.card D := card_filter_le _ _
  rw [iL]
  omega

omit [DecidableEq κ] in
/-- **The number of locations of a logical measurement.** -/
theorem length_lm_le (w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V) (t : ℕ) (x₀ : Λ × ι)
    {Lc : List (Option Bc × Pauli (Λ × lam))} (hLc : Lc.length ≤ 2) (l : ℕ) :
    (lm F w t x₀ Lc l).length ≤ lmB t (Fintype.card (Λ × ι)) (Fintype.card (Λ × κ) + 1) := by
  have h1 : ∀ en : List (Option Bc × Pauli (Λ × ι)), en.length ≤ 2 →
      ((en.map Prod.snd).map iL).sum ≤ 2 * (12 * Fintype.card (Λ × ι) + 1) := fun en hen => by
    refine (List.sum_le_length_nsmul _ (12 * Fintype.card (Λ × ι) + 1) fun y hy => ?_).trans ?_
    · obtain ⟨P, -, rfl⟩ := List.mem_map.1 hy
      exact iL_le P
    · rw [List.length_map, List.length_map, smul_eq_mul]
      exact Nat.mul_le_mul_right _ hen
  have h2 : (lK Λ κ).length = Fintype.card (Λ × κ) + 1 := by
    rw [lK, List.length_cons, List.length_map, length_toList, card_univ]
  rw [lm, jm, length_rds length_jr, lmB, ← h2]
  refine Nat.mul_le_mul_left _ (length_forE_le (fun k _ l => ?_) 0)
  rw [length_cm, length_items]
  have h3 := h1 (lEn F Lc k) (by cases k <;> simp [lEn, hLc])
  omega

end Bounds

end StabKit

end HilbertMB
