/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Amplitude
import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.Complex.Basic

/-!
# Random Pauli frames square the non-Markovian noise rate

H. K. Ng and J. Preskill (*Fault-tolerant quantum computation versus Gaussian noise*,
PRA 79, 032318 (2009), arXiv:0810.4953, §II.3) note that "in the non-Markovian noise model ε is
really an error amplitude". They call it "an important open problem for the theory of quantum
fault tolerance … to put this phase-randomization hypothesis on a rigorous footing". This file
settles the question **in the twirled setting**, where random Pauli frames surround every noise
period. Paper version, including several periods: `docs/research/baths/frame_squaring.md`.

## The abstract part (this section)

* `E` is a C*-algebra (system ⊗ bath operators).
* Every site `a` carries three unitaries `pauli a i`, the Paulis `X_a, Y_a, Z_a`. Unitaries at
  different sites commute.
* The projector `D a X = ¾ X − ¼ ∑_i P X P*` keeps the Pauli components that are non-identity at
  `a`. `piS l = D a₁ ∘ ⋯ ∘ D a_k` keeps those that are non-identity on all of `l`.

Results:
* `norm_D_le`: `‖D a X‖ ≤ (3/2) ‖X‖`.
* `D_eq_zero_of_commute`: `D a X = 0` when `X` commutes with the Paulis at `a`.
* `norm_piS_sum_le`: **if the fault-path operators `W Ω` are locally bounded with rate `ε`, and
  `W Ω` commutes with the Paulis at every site outside `Ω`, then the part of `U = ∑_Ω W Ω`
  non-identity on all of `S` has norm at most `((3/2) ε) ^ #S`.**

The twirled error probability `P(error set ⊇ S)` equals the mean square of this part (the
concrete part below), so it is at most `((3/2) ε) ^ (2 #S)`.
-/

open Finset

namespace FrameSquaring

variable {E : Type*} [NormedRing E] [StarRing E] [CStarRing E] [NormedAlgebra ℂ E]
  {Loc : Type*}

/-- The Pauli unitaries of the sites, three per site. -/
structure Paulis (E Loc : Type*) [NormedRing E] [StarRing E] where
  u : Loc → Fin 3 → unitary E
  comm : ∀ a b, a ≠ b → ∀ i j, (u a i : E) * u b j = u b j * u a i

omit [NormedAlgebra ℂ E] in
/-- Conjugation by a unitary preserves the norm. -/
theorem norm_conj (U : unitary E) (X : E) : ‖(U : E) * X * star (U : E)‖ = ‖X‖ := by
  have hs : star (U : E) = ((star U : unitary E) : E) := rfl
  rw [hs, CStarRing.norm_mul_coe_unitary, CStarRing.norm_coe_unitary_mul]

namespace Paulis

variable (π : Paulis E Loc)

/-- The projector on the Pauli components non-identity at `a`. -/
noncomputable def D (a : Loc) : E →ₗ[ℂ] E where
  toFun X := (3 / 4 : ℂ) • X - (1 / 4 : ℂ) • ∑ i, (π.u a i : E) * X * star (π.u a i : E)
  map_add' X Y := by
    simp only [smul_add, mul_add, add_mul, sum_add_distrib]
    abel
  map_smul' c X := by
    simp only [RingHom.id_apply, mul_smul_comm, smul_mul_assoc, ← smul_sum, smul_sub]
    rw [smul_comm c (3 / 4 : ℂ) X, smul_comm c (1 / 4 : ℂ)]

omit [CStarRing E] in
theorem D_apply (a : Loc) (X : E) :
    π.D a X = (3 / 4 : ℂ) • X - (1 / 4 : ℂ) • ∑ i, (π.u a i : E) * X * star (π.u a i : E) :=
  rfl

theorem norm_D_le (a : Loc) (X : E) : ‖π.D a X‖ ≤ (3 / 2) * ‖X‖ := by
  rw [D_apply]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h1 : ‖∑ i, (π.u a i : E) * X * star (π.u a i : E)‖ ≤ 3 * ‖X‖ := by
    refine (norm_sum_le _ _).trans ?_
    simp only [norm_conj, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
  have h34 : ‖(3 / 4 : ℂ)‖ = 3 / 4 := by norm_num
  have h14 : ‖(1 / 4 : ℂ)‖ = 1 / 4 := by norm_num
  rw [h34, h14]
  nlinarith [norm_nonneg X]

/-- `X` commutes with the Paulis at `a`. -/
def CommAt (a : Loc) (X : E) : Prop := ∀ i, (π.u a i : E) * X = X * π.u a i

omit [CStarRing E] in
theorem D_eq_zero_of_commute {a : Loc} {X : E} (h : π.CommAt a X) : π.D a X = 0 := by
  rw [D_apply]
  have h1 : ∀ i, (π.u a i : E) * X * star (π.u a i : E) = X := fun i => by
    rw [h i, mul_assoc, Unitary.mul_star_self_of_mem (π.u a i).prop, mul_one]
  simp only [h1, sum_const, card_univ, Fintype.card_fin]
  have h3 : (3 : ℕ) • X = (3 : ℂ) • X := by rw [← Nat.cast_smul_eq_nsmul ℂ]; norm_num
  rw [h3, smul_smul, ← sub_smul]
  norm_num

omit [CStarRing E] in
/-- `D b` preserves commutation with the Paulis at another site `a`. -/
theorem commAt_D {a b : Loc} (hab : a ≠ b) {X : E} (h : π.CommAt a X) : π.CommAt a (π.D b X) := by
  intro i
  rw [D_apply, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc,
    mul_sum, sum_mul]
  congr 2
  · exact h i
  · refine sum_congr rfl fun j _ => ?_
    have hc := π.comm a b hab i j
    have hcs : (π.u a i : E) * star (π.u b j : E) = star (π.u b j : E) * π.u a i := by
      have e1 : star (π.u b j : E) * π.u b j = 1 :=
        Unitary.star_mul_self_of_mem (π.u b j).prop
      have e2 : (π.u b j : E) * star (π.u b j : E) = 1 :=
        Unitary.mul_star_self_of_mem (π.u b j).prop
      calc (π.u a i : E) * star (π.u b j : E)
          = star (π.u b j : E) * π.u b j * π.u a i * star (π.u b j : E) := by
            rw [e1, one_mul]
        _ = star (π.u b j : E) * ((π.u a i : E) * π.u b j) * star (π.u b j : E) := by
            rw [hc]; simp only [mul_assoc]
        _ = star (π.u b j : E) * π.u a i := by
            rw [mul_assoc, mul_assoc, e2, mul_one]
    calc (π.u a i : E) * ((π.u b j : E) * X * star (π.u b j : E))
        = (π.u b j : E) * ((π.u a i : E) * X) * star (π.u b j : E) := by
          rw [← mul_assoc, ← mul_assoc, hc, mul_assoc (π.u b j : E)]
      _ = (π.u b j : E) * (X * π.u a i) * star (π.u b j : E) := by rw [h i]
      _ = (π.u b j : E) * X * ((π.u a i : E) * star (π.u b j : E)) := by
          simp only [mul_assoc]
      _ = _ := by rw [hcs]; simp only [mul_assoc]

/-- The projector on the Pauli components non-identity at every site of the list. -/
noncomputable def piS : List Loc → E →ₗ[ℂ] E
  | [] => LinearMap.id
  | a :: l => (π.D a).comp (piS l)

theorem norm_piS_le (l : List Loc) (X : E) : ‖π.piS l X‖ ≤ (3 / 2) ^ l.length * ‖X‖ := by
  induction l with
  | nil => simp [piS]
  | cons a l ih =>
    simp only [piS, LinearMap.comp_apply, List.length_cons, pow_succ]
    calc ‖π.D a (π.piS l X)‖ ≤ 3 / 2 * ‖π.piS l X‖ := π.norm_D_le a _
      _ ≤ 3 / 2 * ((3 / 2) ^ l.length * ‖X‖) := by gcongr
      _ = _ := by ring

omit [CStarRing E] in
theorem piS_eq_zero {l : List Loc} (hl : l.Nodup) {a : Loc} (ha : a ∈ l) {X : E}
    (h : π.CommAt a X) : π.piS l X = 0 := by
  induction l with
  | nil => simp at ha
  | cons b l ih =>
    simp only [piS, LinearMap.comp_apply]
    rcases List.mem_cons.1 ha with rfl | ha'
    · -- `a ∉ l`: the inner part still commutes with the Paulis at `a`
      have hnot : a ∉ l := (List.nodup_cons.1 hl).1
      have hcomm : ∀ l' : List Loc, a ∉ l' → π.CommAt a (π.piS l' X) := by
        intro l'
        induction l' with
        | nil => intro _; simpa [piS] using h
        | cons c l' ih' =>
          intro hc
          simp only [piS, LinearMap.comp_apply]
          exact π.commAt_D (fun h' => hc (by rw [h']; exact List.mem_cons_self)) (ih' fun h' =>
            hc (List.mem_cons_of_mem _ h'))
      exact π.D_eq_zero_of_commute (hcomm l hnot)
    · rw [ih (List.nodup_cons.1 hl).2 ha', map_zero]

/-- **The part of `U` non-identity on all of `S`.** Let `U = ∑_Ω W Ω`, where `W Ω` commutes with
the Paulis at every site outside `Ω`, and let the `W Ω` be locally bounded with rate `ε`. Then
`‖piS S U‖ ≤ ((3/2) ε) ^ #S`. -/
theorem norm_piS_sum_le [Fintype Loc] [DecidableEq Loc] (W : Finset Loc → E)
    (hW : ∀ Ω a, a ∉ Ω → π.CommAt a (W Ω)) {ε : ℝ}
    (hloc : IsLocallyBounded W fun _ => ε) (S : Finset Loc) :
    ‖π.piS S.toList (∑ Ω, W Ω)‖ ≤ ((3 / 2) * ε) ^ #S := by
  classical
  have h1 : π.piS S.toList (∑ Ω, W Ω) = π.piS S.toList (∑ Ω with S ⊆ Ω, W Ω) := by
    rw [map_sum, map_sum, sum_filter]
    refine sum_congr rfl fun Ω _ => ?_
    split_ifs with h
    · rfl
    · obtain ⟨a, haS, haΩ⟩ := not_subset.1 h
      exact π.piS_eq_zero (nodup_toList S) (mem_toList.2 haS) (hW Ω a haΩ)
  rw [h1]
  refine (π.norm_piS_le _ _).trans ?_
  rw [length_toList, mul_pow]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have := hloc S
  rwa [prod_const] at this

end Paulis

end FrameSquaring
