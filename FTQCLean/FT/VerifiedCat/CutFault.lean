/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.VerifiedCat.TreeCheck

/-!
# A cut of the cat and its masked parities

A fault on one CNOT gate of the growth of the cat may flip the cat qubit it creates; the flip
spreads to the whole subtree `S` grown from it. The parities with one end in `S` and one outside
then give `1`; a fault on the measurement of each of them may make it read `0`. With these faults,
`1 + (the number of masked measurements)` in all, the check couples `U X U†` to the data of `S`
when the cat is `|0…0⟩` and to the other data qubits when it is `|1…1⟩`
(`VerifiedCat.Check.tree_cut`).

## Main definitions

* `VerifiedCat.Check.faulty`: the operator of a list of locations with some of them replaced.

## Main statements

* `VerifiedCat.Check.run_faulty`, `VerifiedCat.Check.tree_cut`.
-/

open Matrix

namespace VerifiedCat

variable {ι E : Type*} [DecidableEq ι] [DecidableEq E] [Fintype ι] [Fintype E]

/-- The operator of the locations `l` with the locations `ℓ` with `F ℓ = some A` replaced by `A`. -/
noncomputable def Check.faulty (c : Check ι E)
    (F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)) :
    List (Loc ι E) → Matrix (Site ι E → F2) (Site ι E → F2) ℂ
  | [] => 1
  | ℓ :: l => c.faulty F l * (F ℓ).getD (c.op ℓ)

variable {c : Check ι E}

/-- The replaced locations are faults. -/
theorem Check.run_faulty {F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)}
    (hF : ∀ ℓ A, F ℓ = some A → A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ)) :
    ∀ l, c.Run l (l.countP fun ℓ => (F ℓ).isSome) (c.faulty F l)
  | [] => .nil
  | ℓ :: l => by
    rcases h : F ℓ with _ | A
    · have := (Check.run_faulty hF l).ok ℓ
      simp only [Check.faulty, h, Option.getD_none]
      rwa [List.countP_cons_of_neg (by simp [h])]
    · have := (Check.run_faulty hF l).fault ℓ A (hF ℓ A h)
      simp only [Check.faulty, h, Option.getD_some]
      rwa [List.countP_cons_of_pos (by simp [h])]

theorem Check.faulty_append (F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ))
    (l l' : List (Loc ι E)) : c.faulty F (l ++ l') = c.faulty F l' * c.faulty F l := by
  induction l with
  | nil => exact (Matrix.mul_one _).symm
  | cons ℓ l ih => rw [List.cons_append, Check.faulty, ih, Check.faulty, Matrix.mul_assoc]

theorem Check.faulty_eq_ideal {F : Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)} :
    ∀ l : List (Loc ι E), (∀ ℓ ∈ l, F ℓ = none) → c.faulty F l = c.ideal l
  | [], _ => rfl
  | ℓ :: l, h => by
    rw [Check.faulty, Check.ideal, h ℓ List.mem_cons_self, Option.getD_none,
      Check.faulty_eq_ideal l fun ℓ' h' => h ℓ' (List.mem_cons_of_mem _ h')]

/-! ### The faults -/

/-- The faults of a cut: the CNOT gate `pq₀` of the growth followed by a flip of the qubit it
creates, and the measurements of the parities `X` preceded by a flip of their ancillas. -/
noncomputable def cutFaults (pq₀ : ι × ι) (X : Finset E) :
    Loc ι E → Option (Matrix (Site ι E → F2) (Site ι E → F2) ℂ)
  | .grow p q => if (p, q) = pq₀ then some (single (cat q) (xpow 1) * cnot (cat p) (cat q))
      else none
  | .verify e => if e ∈ X then some (single (anc e) (projZero * xpow 1)) else none
  | _ => none

theorem cutFaults_supported (pq₀ : ι × ι) (X : Finset E) (ℓ : Loc ι E) (A : Matrix _ _ ℂ)
    (h : cutFaults pq₀ X ℓ = some A) :
    A.IsSupportedOn (X := fun _ : Site ι E => F2) (c.support ℓ) := by
  cases ℓ with
  | grow p q =>
    simp only [cutFaults] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact ((isSupportedOn_single _ _).mono (by simp [Check.support])).mul
      ((isSupportedOn_cnot _ _).mono (by simp [Check.support]))
  | verify e =>
    simp only [cutFaults] at h
    split_ifs at h
    obtain rfl := Option.some.inj h
    exact (isSupportedOn_single _ _).mono (by simp [Check.support])
  | _ => simp [cutFaults] at h

/-! ### Basis states -/

theorem ket_flip (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) :
    single (Sum.inr j) (xpow 1) *ᵥ ket m₀ v = ket (Function.update m₀ j (m₀ j + 1)) v := by
  rw [single_other_ket]
  rcases F2.eq_zero_or_eq_one (m₀ j) with h | h <;>
    simp [xpow, h, show (1 : F2) + 1 = 0 from rfl]

theorem ket_mask (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) (h : m₀ j = 1) :
    single (Sum.inr j) (projZero * xpow 1) *ᵥ ket m₀ v = ket (Function.update m₀ j 0) v := by
  rw [single_other_ket, h]
  have h0 : (projZero * xpow 1 : Matrix F2 F2 ℂ) 0 1 = 1 := by
    simp [Matrix.mul_apply, projZero, xpow]
  have h1 : (projZero * xpow 1 : Matrix F2 F2 ℂ) 1 1 = 0 := by
    simp [Matrix.mul_apply, projZero, xpow]
  rw [h0, h1, one_smul, zero_smul, add_zero]

theorem ket_projZero (j : ι ⊕ E) (m₀ : ι ⊕ E → F2) (v : (ι → F2) → ℂ) (h : m₀ j = 0) :
    single (Sum.inr j) projZero *ᵥ ket m₀ v = ket m₀ v := by
  rw [single_other_ket, h, Function.update_eq_self_iff.2 h.symm]
  simp [projZero]

/-- `1` on `S`. -/
def ind (S : Finset ι) (q : ι) : F2 := if q ∈ S then 1 else 0

/-- The cat qubits of `T` with the value `β`, flipped on `S`; all else `0`. -/
def valOn (S T : Finset ι) (β : F2) : ι ⊕ E → F2 :=
  Sum.elim (fun q => if q ∈ T then β + ind S q else 0) 0

end VerifiedCat
