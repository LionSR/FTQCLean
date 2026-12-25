/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Injection.CornerCircuit
import FTQCLean.FT.Postselection.MagicState

/-!
# Corner injection of a magic state into the surface code

The quantum side of `CornerCircuit.lean`. The input is the product of a state `α |0⟩ + β |1⟩` on the
corner qubit with `|0⟩` and `|+⟩` on the other data qubits and `|0⟩` on the ancillas
(`cornerKet`). The same input serves the experiments of both bases.

For depolarizing noise of rate `p ≤ 1/62720` on every operation of the printed circuit of Fowler
(`1206.0800v2`), the code distance `d = m + 1 ≥ 3` and `T + 1` rounds, let

  `δ = 430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d`, `ρ = √(980 p)`.

* `tvDist_injectedLaw_le`: the decoded logical operator of each basis has the law of the same Pauli
  operator in the state `α |0⟩ + β |1⟩`, up to `δ` in total variation;
* `abs_injectedExpectation_sub_le`: so the expectations of the logical `Z` and `X` are within `2 δ`
  of `|α|² - |β|²` and `2 Re (ᾱ β)`;
* `injected_magic_fidelity_ge`: for the magic state `|H⟩ = cos (π/8) |0⟩ + sin (π/8) |1⟩` the
  fidelity computed from the two logical expectations, `(1 + (⟨X⟩ + ⟨Z⟩) / √2) / 2`, is at least
  `1 - √2 δ`.

An error `ε` of the raw magic state in trace distance adds `ε` to `δ`
(`tvDist_injectedLaw_perturbed_le`). No run is rejected, so the probability of acceptance is one.

The linear scaling of the injection error is well known from simulations and from counting faults.

## What is not proved

* A bound in trace distance for the state of the code after the last round. The library has no
  model of the decoded logical qubit as a state, and the two expectations come from two experiments
  that end with a transversal measurement in the basis `Z` or `X`. The number
  `(1 + (⟨X⟩ + ⟨Z⟩) / √2) / 2` is the expectation of the projector on `|H⟩` in every single-qubit
  state with these two expectations (`trace_magic_projector`). The logical `Y` is not bounded.
* In the circuit of the basis `b` the error of a preparation flips the eigenstates of `b`, also for
  the qubits that are prepared in the other basis. Such a flip acts trivially on the state.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT
open scoped ComplexOrder

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis}

/-! ### States with a definite value of the checks on one side of the diagonal -/

/-- The data qubits, by their roles, on the side of the diagonal with a definite state of the basis
`b`. -/
def IsPrepared : Qubit m T → Prop
  | .h X Y => X.val < Y.val
  | .v i Y => i.val < Y.val
  | _ => False

/-- **An input state of the injection experiment** in the basis `b`: a unit vector in which the
prepared data qubits are in the eigenstate `|0⟩` or `|+⟩` of `b` and the ancillas in `|0⟩`. The
state of the other qubits is arbitrary. -/
structure IsInjectionInput (b : CheckBasis) (m T : ℕ) (ψ : (Qubit m T → F2) → ℂ) : Prop where
  /-- The state is normalized. -/
  norm : star ψ ⬝ᵥ ψ = 1
  /-- The prepared data qubits are in `|0⟩` or `|+⟩`. -/
  prepared : ∀ q : Qubit m T, IsPrepared q →
    Pauli.toMatrix (startOp b (Pi.single q 1)) *ᵥ ψ = ψ
  /-- The ancillas of the checks are in `|0⟩`. -/
  ancilla : ∀ r i Y, Pauli.toMatrix (startOp b (Pi.single (Qubit.za r i Y) 1)) *ᵥ ψ = ψ

/-- Operators on prepared qubits fix the state. -/
theorem IsInjectionInput.fixed_of_support {ψ : (Qubit m T → F2) → ℂ} (h : IsInjectionInput b m T ψ)
    {r : Qubit m T → F2} (hr : ∀ q, r q ≠ 0 → IsPrepared q ∨ ∃ r' i Y, q = .za r' i Y) :
    Pauli.toMatrix (startOp b r) *ᵥ ψ = ψ := by
  classical
  have hsplit : r = ∑ q : Qubit m T, if r q ≠ 0 then Pi.single q 1 else 0 := by
    funext q
    rw [Finset.sum_apply, sum_eq_single q]
    · rcases F2.eq_zero_or_eq_one (r q) with h2 | h2 <;> simp [h2]
    · intro q' _ hq
      split_ifs
      · exact Pi.single_eq_of_ne (Ne.symm hq) _
      · rfl
    · simp
  rw [hsplit]
  refine sum_induction _ (fun r => Pauli.toMatrix (startOp b r) *ᵥ ψ = ψ) ?_ ?_ fun q _ => ?_
  · intro r r' h1 h2
    rw [startOp_add, map_mul, ← mulVec_mulVec, h2, h1]
  · rw [startOp_zero, map_one, one_mulVec]
  · split_ifs with hq
    · rcases hr q hq with h1 | ⟨r', i, Y, rfl⟩
      · exact h.prepared q h1
      · exact h.ancilla r' i Y
    · rw [startOp_zero, map_one, one_mulVec]

/-- The detectors of the injection experiment are deterministic. -/
theorem IsInjectionInput.fixed {ψ : (Qubit m T → F2) → ℂ} (h : IsInjectionInput b m T ψ)
    (d : InjDet m T) : Pauli.toMatrix (FlatCircuit.backPropPauli (circuit b m T).flat
      ((injDetectors b m T).det d)) *ᵥ ψ = ψ := by
  classical
  obtain ⟨⟨t, i, Y⟩, hd⟩ := d
  have hreg := ((isRegion_detParity (b := b) ((t, i, Y) : Det m T)).hasRegion_tail
    (Nat.zero_le _)).backProp
  have hstart : FlatCircuit.backPropPauli (circuit b m T).flat
      ((injDetectors b m T).det ⟨(t, i, Y), hd⟩) = startOp b fun q => potential b
        (fun v => if v ∈ ({detPos ((t, i, Y) : Det m T)} : Set _) then (1 : F2) else 0) 0 q := hreg
  rw [hstart, potential_zero_eq]
  refine h.fixed_of_support fun q hq => ?_
  by_contra hno
  push Not at hno
  refine hq ?_
  rw [Pi.add_apply, Finset.sum_apply]
  have h1 : ∑ r : Fin (T + 1), (if t.val = r ∨ t.val = r + 1 then
      Pi.single (Qubit.za r i Y) 1 else 0 : Qubit m T → F2) q = 0 := by
    refine sum_eq_zero fun r _ => ?_
    split_ifs
    · exact Pi.single_eq_of_ne (hno.2 r i Y) _
    · rfl
  rw [h1, add_zero]
  split_ifs with ht
  · have hlt : i.val + 1 < Y.val := by
      simp only [ht, true_and, not_le] at hd
      exact hd
    have hq1 := hno.1
    cases q with
    | h X Y' =>
      simp only [IsPrepared, checkSupport] at hq1 ⊢
      refine ite_eq_right ?_
      rintro ⟨h2, rfl⟩
      omega
    | v i' Y' =>
      simp only [IsPrepared, checkSupport] at hq1 ⊢
      refine ite_eq_right ?_
      rintro ⟨rfl, h2⟩
      omega
    | _ => rfl
  · rfl

/-! ### The law of the logical operator -/

theorem IsInjectionInput.cleanDetObsProb_eq_zero {ψ : (Qubit m T → F2) → ℂ}
    (h : IsInjectionInput b m T ψ) (d : InjDet m T → F2) (o : Fin 1 → F2) (hd : d ≠ 0) :
    FlatCircuit.cleanDetObsProb (circuit b m T).flat (injDetectors b m T)
      (vecMulVec ψ (star ψ)) (d, o) = 0 :=
  FlatCircuit.cleanDetObsProb_eq_zero_of_fixed (circuit b m T).measHermitian_flat _
    (fun d => isCommutingCheck_det d.val) h.fixed d o hd

/-- The noiseless law of the logical operator in the injection experiment. -/
noncomputable def injectedIdealLaw (b : CheckBasis) (m T : ℕ) (ψ : (Qubit m T → F2) → ℂ) :
    (Fin 1 → F2) → ℝ :=
  cleanObsLaw (circuit b m T).flat (injDetectors b m T) (vecMulVec ψ (star ψ)) 0

theorem IsInjectionInput.isProbDist {ψ : (Qubit m T → F2) → ℂ} (h : IsInjectionInput b m T ψ) :
    IsProbDist (injectedIdealLaw b m T ψ) :=
  isProbDist_cleanObsLaw _ (circuit b m T).measHermitian_flat _ h.norm 0
    h.cleanDetObsProb_eq_zero

/-- The Pauli operator of the basis `b` on the corner qubit. -/
def cornerOp (b : CheckBasis) (m T : ℕ) : Pauli (Qubit m T) := startOp b (Pi.single (.h 0 0) 1)

/-- **The logical operator reads the corner qubit**: on an input state the logical operator of the
basis `b` acts as the Pauli operator of `b` on the corner qubit. -/
theorem IsInjectionInput.toMatrix_obs {ψ : (Qubit m T → F2) → ℂ} (h : IsInjectionInput b m T ψ) :
    Pauli.toMatrix (startOp b obsParity) *ᵥ ψ = Pauli.toMatrix (cornerOp b m T) *ᵥ ψ := by
  classical
  have hsplit : (obsParity : Qubit m T → F2) = Pi.single (.h 0 0) 1 +
      fun q => if q = .h 0 0 then 0 else obsParity q := by
    funext q
    by_cases hq : q = .h 0 0
    · subst hq
      simp [obsParity]
    · simp [hq]
  rw [hsplit, startOp_add, map_mul, ← mulVec_mulVec, h.fixed_of_support, cornerOp]
  intro q hq
  left
  by_cases hq0 : q = .h 0 0
  · simp [hq0] at hq
  · simp only [hq0, ite_false] at hq
    cases q with
    | h X Y =>
      simp only [obsParity] at hq
      have hX : X.val = 0 := by
        by_contra hX
        exact hq (ite_eq_right hX)
      have hY : Y.val ≠ 0 := fun hY => hq0 (by
        rw [show X = 0 from Fin.ext hX, show Y = 0 from Fin.ext hY])
      simp only [IsPrepared]
      omega
    | _ => exact (hq rfl).elim

/-- **The Born rule**: the noiseless law of the logical operator is the law of the Pauli operator of
the basis `b` on the corner qubit. -/
theorem IsInjectionInput.idealLaw_eq {ψ : (Qubit m T → F2) → ℂ} (h : IsInjectionInput b m T ψ)
    (o : Fin 1 → F2) : injectedIdealLaw b m T ψ o =
      (1 + (-1) ^ (o 0).val *
        (star ψ ⬝ᵥ (Pauli.toMatrix (cornerOp b m T) *ᵥ ψ)).re) / 2 := by
  rw [← h.toMatrix_obs]
  exact cleanObsLaw_obs_eq (injDetectors b m T) rfl h.norm h.cleanDetObsProb_eq_zero o

/-! ### The product input state -/

/-- The bases of the product state: `|0⟩` on and above the diagonal, `|+⟩` below. -/
def cornerBasis : Qubit m T → CheckBasis
  | .h X Y => if Y.val < X.val then .X else .Z
  | .v i Y => if Y.val < i.val then .X else .Z
  | _ => .Z

/-- **The input of corner injection**: the state `α |0⟩ + β |1⟩` on the corner qubit, and `|0⟩` or
`|+⟩` on all others. -/
noncomputable def cornerKet (m T : ℕ) (α β : ℂ) : (Qubit m T → F2) → ℂ :=
  α • productKet cornerBasis + β • (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis)

theorem startOp_mul_self (r : Qubit m T → F2) :
    Pauli.toMatrix (startOp b r) * Pauli.toMatrix (startOp b r) = 1 := by
  rw [← map_mul, ← startOp_add, show r + r = 0 from F2.vec_add_self r, startOp_zero, map_one]

theorem conjTranspose_startOp (r : Qubit m T → F2) :
    (Pauli.toMatrix (startOp b r))ᴴ = Pauli.toMatrix (startOp b r) := by
  refine Pauli.isHermitian_toMatrix_iff.2 (GenPauli.isHermitian_iff_mul_self.2 ?_)
  rw [← startOp_add, show r + r = 0 from F2.vec_add_self r, startOp_zero]

/-- The form of an operator with the `X` operator of the corner qubit. -/
theorem form_cornerOp_X (P : Pauli (Qubit m T)) :
    Symp.form P.toSymp (cornerOp .X m T).toSymp = P.z (.h 0 0) := by
  rw [cornerOp, startOp, Pauli.form_toSymp_framed, sum_eq_single (.h 0 0)]
  · simp [Qubit.role, Qubit.transpose, frame, CheckBasis.flips]
  · intro q _ hq
    have h : q.role .X ≠ .h 0 0 := fun h => hq (by
      rw [← Qubit.role_role .X q, h]
      rfl)
    rw [Pi.single_eq_of_ne h, mul_zero]
  · simp

theorem prepared_fixed {q : Qubit m T} (hq : IsPrepared q ∨ ∃ r i Y, q = .za r i Y) :
    Pauli.toMatrix (startOp b (Pi.single q 1)) *ᵥ productKet cornerBasis =
      productKet cornerBasis := by
  refine toMatrix_framed_mulVec_productKet fun q' hq' => ?_
  have h : q'.role b = q := by
    by_contra h
    exact hq' (Pi.single_eq_of_ne h _)
  obtain rfl : q' = q.role b := by rw [← h, Qubit.role_role]
  rcases hq with hq | ⟨r, i, Y, rfl⟩
  · cases b <;> cases q <;> simp only [IsPrepared] at hq <;>
      simp only [Qubit.role, Qubit.transpose, frame, cornerBasis] <;> first
      | exact (ite_eq_right (by omega)).symm
      | exact (ite_eq_left (by omega)).symm
  · cases b <;> simp [Qubit.role, Qubit.transpose, frame, cornerBasis]

theorem prepared_commute {q : Qubit m T} (hq : IsPrepared q ∨ ∃ r i Y, q = .za r i Y) :
    Pauli.toMatrix (startOp b (Pi.single q 1)) * Pauli.toMatrix (cornerOp .X m T) =
      Pauli.toMatrix (cornerOp .X m T) * Pauli.toMatrix (startOp b (Pi.single q 1)) := by
  rw [Pauli.toMatrix_mul_eq_iff, form_cornerOp_X]
  have h : (Qubit.h 0 0 : Qubit m T).role b ≠ q := by
    rintro rfl
    rcases hq with hq | ⟨r, i, Y, h⟩
    · cases b <;> simp [Qubit.role, Qubit.transpose, IsPrepared] at hq
    · cases b <;> simp [Qubit.role, Qubit.transpose] at h
  simp only [startOp, Pauli.framed]
  rw [Pi.single_eq_of_ne h, ite_self]

theorem cornerOp_Z_mulVec : Pauli.toMatrix (cornerOp .Z m T) *ᵥ productKet cornerBasis =
    productKet cornerBasis := by
  refine toMatrix_framed_mulVec_productKet fun q' hq' => ?_
  obtain rfl : q' = .h 0 0 := by
    by_contra h
    exact hq' (Pi.single_eq_of_ne h _)
  simp [frame, cornerBasis]

theorem cornerOp_Z_mul_X : Pauli.toMatrix (cornerOp .Z m T) * Pauli.toMatrix (cornerOp .X m T) =
    -(Pauli.toMatrix (cornerOp .X m T) * Pauli.toMatrix (cornerOp .Z m T)) := by
  rw [Pauli.toMatrix_mul_eq_neg_iff, form_cornerOp_X]
  simp [cornerOp, startOp, Pauli.framed, frame, Qubit.role]

/-- A Hermitian matrix moves to the other side of the inner product. -/
theorem star_mulVec_dotProduct {n : Type*} [Fintype n] {M : Matrix n n ℂ} (hM : Mᴴ = M)
    (v w : n → ℂ) : star (M *ᵥ v) ⬝ᵥ w = star v ⬝ᵥ (M *ᵥ w) := by
  rw [star_mulVec, hM, dotProduct_mulVec]

/-- The four inner products of `|0⟩` and `|1⟩` on the corner qubit. -/
theorem corner_inner :
    star (productKet cornerBasis) ⬝ᵥ
        (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) = 0 ∧
      star (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) ⬝ᵥ
        productKet cornerBasis = 0 ∧
      star (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) ⬝ᵥ
        (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) = 1 := by
  have h1 : star (productKet cornerBasis) ⬝ᵥ
      (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) = 0 := by
    have h := star_mulVec_dotProduct (conjTranspose_startOp (b := .Z) (m := m) (T := T)
      (Pi.single (.h 0 0) 1)) (productKet cornerBasis)
      (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis)
    change star (Pauli.toMatrix (cornerOp .Z m T) *ᵥ _) ⬝ᵥ _ =
      _ ⬝ᵥ (Pauli.toMatrix (cornerOp .Z m T) *ᵥ _) at h
    rw [cornerOp_Z_mulVec, mulVec_mulVec, cornerOp_Z_mul_X, neg_mulVec, ← mulVec_mulVec,
      cornerOp_Z_mulVec, dotProduct_neg] at h
    exact CharZero.eq_neg_self_iff.1 h
  have hX : (Pauli.toMatrix (cornerOp .X m T))ᴴ = Pauli.toMatrix (cornerOp .X m T) :=
    conjTranspose_startOp _
  have hX2 : Pauli.toMatrix (cornerOp .X m T) * Pauli.toMatrix (cornerOp .X m T) = 1 :=
    startOp_mul_self _
  refine ⟨h1, ?_, ?_⟩
  · rw [star_mulVec_dotProduct hX, h1]
  · rw [star_mulVec_dotProduct hX, mulVec_mulVec, hX2, one_mulVec, star_productKet_dotProduct]

variable {α β : ℂ}

/-- **The product state is an input of the injection experiment for both bases.** -/
theorem isInjectionInput_cornerKet (h : star α * α + star β * β = 1) :
    IsInjectionInput b m T (cornerKet m T α β) := by
  have hfix : ∀ q : Qubit m T, (IsPrepared q ∨ ∃ r i Y, q = .za r i Y) →
      Pauli.toMatrix (startOp b (Pi.single q 1)) *ᵥ cornerKet m T α β = cornerKet m T α β := by
    intro q hq
    rw [cornerKet, mulVec_add, mulVec_smul, mulVec_smul, prepared_fixed hq, mulVec_mulVec,
      prepared_commute hq, ← mulVec_mulVec, prepared_fixed hq]
  refine ⟨?_, fun q hq => hfix q (Or.inl hq), fun r i Y => hfix _ (Or.inr ⟨r, i, Y, rfl⟩)⟩
  obtain ⟨h1, h2, h3⟩ := corner_inner (m := m) (T := T)
  simp only [cornerKet, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h1, h2, h3, star_productKet_dotProduct, smul_eq_mul]
  linear_combination h

/-- The expectation of `Z` on the corner qubit is `|α|² - |β|²`. -/
theorem cornerKet_Z : star (cornerKet m T α β) ⬝ᵥ
    (Pauli.toMatrix (cornerOp .Z m T) *ᵥ cornerKet m T α β) = star α * α - star β * β := by
  obtain ⟨h1, h2, h3⟩ := corner_inner (m := m) (T := T)
  have h4 : Pauli.toMatrix (cornerOp .Z m T) *ᵥ cornerKet m T α β = α • productKet cornerBasis -
      β • (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) := by
    rw [cornerKet, mulVec_add, mulVec_smul, mulVec_smul, cornerOp_Z_mulVec, mulVec_mulVec,
      cornerOp_Z_mul_X, neg_mulVec, ← mulVec_mulVec, cornerOp_Z_mulVec, smul_neg, sub_eq_add_neg]
  rw [h4]
  simp only [cornerKet, star_add, star_smul, add_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, h1, h2, h3, star_productKet_dotProduct, smul_eq_mul]
  ring

/-- The expectation of `X` on the corner qubit is `2 Re (ᾱ β)`. -/
theorem cornerKet_X : star (cornerKet m T α β) ⬝ᵥ
    (Pauli.toMatrix (cornerOp .X m T) *ᵥ cornerKet m T α β) = star α * β + star β * α := by
  obtain ⟨h1, h2, h3⟩ := corner_inner (m := m) (T := T)
  have hX2 : Pauli.toMatrix (cornerOp .X m T) * Pauli.toMatrix (cornerOp .X m T) = 1 :=
    startOp_mul_self _
  have h4 : Pauli.toMatrix (cornerOp .X m T) *ᵥ cornerKet m T α β = β • productKet cornerBasis +
      α • (Pauli.toMatrix (cornerOp .X m T) *ᵥ productKet cornerBasis) := by
    rw [cornerKet, mulVec_add, mulVec_smul, mulVec_smul, mulVec_mulVec, hX2, one_mulVec, add_comm]
  rw [h4]
  simp only [cornerKet, star_add, star_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
    dotProduct_smul, h1, h2, h3, star_productKet_dotProduct, smul_eq_mul]
  ring

/-! ### The output of the noisy circuit -/

/-- **The bound for the error of corner injection**,
`430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d` with `ρ = √(980 p)` and `d = m + 1`. -/
noncomputable def injectionError (m T : ℕ) (p : ℝ) : ℝ :=
  430 * p + 1080 * √(p * 980) ^ 3 + 6 * (T + 2) * (m + 1) * √(p * 980) ^ (m + 1)

/-- The law of the decoded logical operator of the basis `b` for the input `ρ`, by the Born rule for
the noisy circuit. -/
noncomputable def injectedLaw (p : ℝ) (dec : Decoder (injProblem b m T))
    (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) : OptionOutLaw (Fin 1 → F2) :=
  mixedDecodedOutLaw (circuit b m T).flat (injDetectors b m T) (circuit b m T).faultModel dec 0 ρ
    ((circuit b m T).depolWeight (strength p p))

/-- **The law of the injected logical operator**: for every input state of the injection experiment
the decoded logical operator has the law of the Pauli operator on the corner qubit, up to
`injectionError m T p` in total variation. -/
theorem tvDist_injectedLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjectionInput b m T ψ) :
    tvDist (injectedLaw p dec (vecMulVec ψ (star ψ))) (liftIdeal (injectedIdealLaw b m T ψ)) ≤
      injectionError m T p := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  exact (tvDist_mixedDecodedOutLaw_le _ _ _ hdec.1 _ 0 hψ.cleanDetObsProb_eq_zero hψ.isProbDist
    hw.nonneg hw.sum_eq_one).trans (injectionFail_le hp hp0 hm hdec)

/-- **A noisy raw state adds its error**: if the input `σ` is within trace distance `ε` of the
input state `ψ`, the law of the decoded logical operator is within `ε + injectionError m T p`. -/
theorem tvDist_injectedLaw_perturbed_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjectionInput b m T ψ)
    {σ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ} (hσ : σ.PosSemidef) (hσ1 : σ.trace = 1)
    {ε : ℝ} (hε : traceDistance σ (vecMulVec ψ (star ψ)) ≤ ε) :
    tvDist (injectedLaw p dec σ) (liftIdeal (injectedIdealLaw b m T ψ)) ≤
      ε + injectionError m T p := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have hρ1 : (vecMulVec ψ (star ψ)).trace = 1 := by
    rw [trace_vecMulVec, dotProduct_comm, hψ.norm]
  have h := tvDist_mixedPostselectedLaw_le_traceDistance (circuit b m T).flat
    (circuit b m T).measHermitian_flat (injDetectors b m T) (circuit b m T).faultModel dec
    (fun _ => False) 0 hσ.isHermitian (posSemidef_vecMulVec_self_star ψ).isHermitian
    (hσ1.trans hρ1.symm) hw.nonneg hw.sum_eq_one
  have heq : ∀ ρ, mixedPostselectedLaw (circuit b m T).flat (injDetectors b m T)
      (circuit b m T).faultModel dec (fun _ => False) 0 ρ
        ((circuit b m T).depolWeight (strength p p)) = injectedLaw p dec ρ := fun ρ =>
    mixedPostselectedLaw_false _ _ _ _ ρ 0 _
  rw [heq, heq] at h
  exact (tvDist_triangle _ _ _).trans
    (add_le_add (h.trans hε) (tvDist_injectedLaw_le hp hp0 hm hdec hψ))

/-- The expectation of the decoded logical operator: the probability of the value `0` minus that of
the value `1`. -/
noncomputable def injectedExpectation (p : ℝ) (dec : Decoder (injProblem b m T))
    (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) : ℝ :=
  injectedLaw p dec ρ (some 0) - injectedLaw p dec ρ (some 1)

/-- **The expectations of the injected logical operators** are within `2 (430 p + …)` of those of
the state on the corner qubit. -/
theorem abs_injectedExpectation_sub_le {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {dec : Decoder (injProblem b m T)} (hdec : IsInjectionDecoder p dec)
    {ψ : (Qubit m T → F2) → ℂ} (hψ : IsInjectionInput b m T ψ) :
    |injectedExpectation p dec (vecMulVec ψ (star ψ)) -
      (star ψ ⬝ᵥ (Pauli.toMatrix (cornerOp b m T) *ᵥ ψ)).re| ≤ 2 * injectionError m T p := by
  have h := tvDist_injectedLaw_le hp hp0 hm hdec hψ
  rw [tvDist_eq_statDist] at h
  unfold statDist at h
  rw [Fintype.sum_option] at h
  have hsub : ({0, 1} : Finset (Fin 1 → F2)) ⊆ univ := subset_univ _
  have h2 := sum_le_sum_of_subset_of_nonneg hsub (f := fun o =>
    |injectedLaw p dec (vecMulVec ψ (star ψ)) (some o) -
      liftIdeal (injectedIdealLaw b m T ψ) (some o)|) fun _ _ _ => abs_nonneg _
  rw [sum_pair zero_ne_one] at h2
  simp only [liftIdeal_some, hψ.idealLaw_eq] at h h2
  simp only [Pi.zero_apply, Pi.one_apply] at h2
  rw [show ((0 : F2).val) = 0 from rfl, show ((1 : F2).val) = 1 from rfl, pow_zero, pow_one,
    one_mul] at h2
  have h3 := abs_nonneg (injectedLaw p dec (vecMulVec ψ (star ψ)) none -
    liftIdeal (injectedIdealLaw b m T ψ) none)
  unfold injectedExpectation
  set e := (star ψ ⬝ᵥ (Pauli.toMatrix (cornerOp b m T) *ᵥ ψ)).re
  set a := injectedLaw p dec (vecMulVec ψ (star ψ)) (some 0)
  set c := injectedLaw p dec (vecMulVec ψ (star ψ)) (some 1)
  have h4 : |a - c - e| ≤ |a - (1 + e) / 2| + |c - (1 + -1 * e) / 2| := by
    rw [show a - c - e = (a - (1 + e) / 2) - (c - (1 + -1 * e) / 2) by ring]
    exact abs_sub _ _
  linarith

/-- **The fidelity with `|H⟩` from two expectations**: for every single-qubit matrix `τ`, the
expectation of the projector on `cos (π/8) |0⟩ + sin (π/8) |1⟩` is
`(tr τ + (tr (X τ) + tr (Z τ)) / √2) / 2`. -/
theorem trace_magic_projector (τ : Matrix (Fin 2) (Fin 2) ℂ) :
    ((vecMulVec ![((Real.cos (Real.pi / 8) : ℝ) : ℂ), ((Real.sin (Real.pi / 8) : ℝ) : ℂ)]
        ![((Real.cos (Real.pi / 8) : ℝ) : ℂ), ((Real.sin (Real.pi / 8) : ℝ) : ℂ)]) * τ).trace =
      (τ.trace + ((!![0, 1; 1, 0] * τ).trace + (!![1, 0; 0, -1] * τ).trace) *
        ((√2 / 2 : ℝ) : ℂ)) / 2 := by
  have h1 : (Real.cos (Real.pi / 8) : ℂ) * Real.cos (Real.pi / 8) =
      (1 + ((√2 / 2 : ℝ) : ℂ)) / 2 := by
    rw [← Real.cos_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul]
    push_cast
    ring
  have h2 : (Real.sin (Real.pi / 8) : ℂ) * Real.sin (Real.pi / 8) =
      (1 - ((√2 / 2 : ℝ) : ℂ)) / 2 := by
    have h : (Real.sin (Real.pi / 8) : ℂ) * Real.sin (Real.pi / 8) =
        1 - Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8) := by
      exact_mod_cast (by nlinarith [Real.cos_sq_add_sin_sq (Real.pi / 8)] :
        Real.sin (Real.pi / 8) * Real.sin (Real.pi / 8) =
          1 - Real.cos (Real.pi / 8) * Real.cos (Real.pi / 8))
    rw [h, h1]
    ring
  have h3 : (Real.sin (Real.pi / 8) : ℂ) * Real.cos (Real.pi / 8) = ((√2 / 2 : ℝ) : ℂ) / 2 := by
    rw [← Real.sin_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.sin_two_mul]
    push_cast
    ring
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, vecMulVec_apply]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply, Matrix.cons_val',
    Matrix.cons_val_fin_one]
  linear_combination τ 0 0 * h1 + τ 1 1 * h2 + (τ 1 0 + τ 0 1) * h3

/-- **Injection of the magic state `|H⟩ = cos (π/8) |0⟩ + sin (π/8) |1⟩`** (circuit-level noise).
The state on the corner qubit is injected into the surface code of distance `d = m + 1 ≥ 3` by
`T + 1` rounds of the printed circuit with depolarizing noise of rate `p ≤ 1/62720`. From the
decoded expectations of the logical `X` and `Z` the fidelity `(1 + (⟨X⟩ + ⟨Z⟩) / √2) / 2` with `|H⟩`
is at least `1 - √2 (430 p + 1080 ρ ^ 3 + 6 (T + 2) d ρ ^ d)`, `ρ = √(980 p)`. -/
theorem injected_magic_fidelity_ge {p : ℝ} (hp : 0 < p) (hp0 : p ≤ 1 / 62720) (hm : 2 ≤ m)
    {decX : Decoder (injProblem .X m T)} (hdecX : IsInjectionDecoder p decX)
    {decZ : Decoder (injProblem .Z m T)} (hdecZ : IsInjectionDecoder p decZ)
    {ψ : (Qubit m T → F2) → ℂ}
    (hψ : ψ = cornerKet m T (Real.cos (Real.pi / 8) : ℝ) (Real.sin (Real.pi / 8) : ℝ)) :
    1 - √2 * injectionError m T p ≤
      (1 + (injectedExpectation p decX (vecMulVec ψ (star ψ)) +
        injectedExpectation p decZ (vecMulVec ψ (star ψ))) / √2) / 2 := by
  have hcs := Real.cos_sq_add_sin_sq (Real.pi / 8)
  have hnorm : star ((Real.cos (Real.pi / 8) : ℝ) : ℂ) * (Real.cos (Real.pi / 8) : ℝ) +
      star ((Real.sin (Real.pi / 8) : ℝ) : ℂ) * (Real.sin (Real.pi / 8) : ℝ) = 1 := by
    rw [RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal]
    exact_mod_cast (by rw [← hcs]; ring)
  have hX := abs_injectedExpectation_sub_le hp hp0 hm hdecX
    (isInjectionInput_cornerKet (b := .X) (m := m) (T := T) hnorm)
  have hZ := abs_injectedExpectation_sub_le hp hp0 hm hdecZ
    (isInjectionInput_cornerKet (b := .Z) (m := m) (T := T) hnorm)
  rw [cornerKet_X, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    ← hψ] at hX
  rw [cornerKet_Z, RCLike.star_def, Complex.conj_ofReal, Complex.conj_ofReal,
    ← hψ] at hZ
  have eX : ((Real.cos (Real.pi / 8) : ℝ) * (Real.sin (Real.pi / 8) : ℝ) +
      (Real.sin (Real.pi / 8) : ℝ) * (Real.cos (Real.pi / 8) : ℝ) : ℂ).re = √2 / 2 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re,
      ← Real.sin_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.sin_two_mul]
    ring
  have eZ : ((Real.cos (Real.pi / 8) : ℝ) * (Real.cos (Real.pi / 8) : ℝ) -
      (Real.sin (Real.pi / 8) : ℝ) * (Real.sin (Real.pi / 8) : ℝ) : ℂ).re = √2 / 2 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
      ← Real.cos_pi_div_four, show Real.pi / 4 = 2 * (Real.pi / 8) by ring, Real.cos_two_mul']
    ring
  rw [eX] at hX
  rw [eZ] at hZ
  have h1 := (abs_le.1 hX).1
  have h2 := (abs_le.1 hZ).1
  have hs : 0 < √(2 : ℝ) := by positivity
  have hs2 : √(2 : ℝ) * √2 = 2 := Real.mul_self_sqrt (by norm_num)
  have h3 : 1 - 2 * √2 * injectionError m T p ≤
      (injectedExpectation p decX (vecMulVec ψ (star ψ)) +
        injectedExpectation p decZ (vecMulVec ψ (star ψ))) / √2 := by
    rw [le_div_iff₀ hs, show (1 - 2 * √2 * injectionError m T p) * √2 =
      √2 - 2 * (√2 * √2) * injectionError m T p by ring, hs2]
    linarith
  linarith

end FowlerCircuit
