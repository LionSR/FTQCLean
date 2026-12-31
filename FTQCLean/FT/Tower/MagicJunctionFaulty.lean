/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicJunctionDelivers

/-!
# The faulty junction on states

Gottesman (`arXiv:1310.2984v3`, Section 6, lines 441–449) teleports a logical gate through an
encoded ancilla and prepares the ancilla of the `T` gate in a concatenated code. This library
instead joins a circuit `X'`, whose output qubits are `O ⊕ {a'}`, to a raw one-qubit state by
the four locations of the junction (`FTQCLean.Tower.magicOut`): the preparation of the raw
qubit, a controlled-NOT from the raw qubit to `a'`, a measurement of `X` on the raw qubit and a
measurement of `Z` on `a'`. This file computes the effect of Pauli faults at these locations on
states.

The faulty junction (`FTQCLean.Tower.junctionKraus`) applies the fault `E 0` to the supplied raw
state, then the controlled-NOT and its fault `E 1`, then the measurement of `X` preceded by its
fault `E 2` and the measurement of `Z` preceded by its fault `E 3`: a fault acts after a
preparation or a gate and before a measurement, as in `FTQCLean.Tower.Frag`. The state left on
`O` by the faulty junction (`FTQCLean.Tower.junctionFaulty`) is the junction state
`FTQCLean.Tower.junctionState` at the two outcomes shifted by the flips `junctionFrag.flip E 3`
and `junctionFrag.flip E 2` of the two measurements (`FTQCLean.Tower.junctionFaulty_eq`). No
Pauli operator remains on `O`, and no condition on the faults is needed: the faults act on the
two junction qubits, which are measured and discarded.

A Pauli operator on the raw state shifts the outcomes in the same way
(`FTQCLean.Tower.ppCoef_junctionState_pauli_conj`), so the delivered output `magicDelivered` of
`MagicJunctionDelivers`, which conjugates the raw magic state by `junctionRawPauli`, is exactly
the faulty junction acting on the raw magic state (`FTQCLean.Tower.magicDelivered_eq`).

The circuit `magicOut X'` prepares the raw qubit in `|+⟩`. Its output state at a noisy record is
the faulty junction acting on the output state of `X'` and on `|+⟩⟨+|`, with the faults of the
composite at the junction locations (`FTQCLean.Tower.towerOut_magicOut`); without faults this is
`FTQCLean.Tower.outTrace_recState_magicOut`.

## Main definitions

* `FTQCLean.Tower.junctionKraus`: the faulty junction on its two qubits at given outcomes.
* `FTQCLean.Tower.junctionInput`: a state of `O ⊕ {a'}` beside a raw one-qubit state.
* `FTQCLean.Tower.junctionFaulty`: the state left on `O` by the faulty junction.

## Main statements

* `FTQCLean.Tower.junctionFaulty_eq`: the faulty junction is the junction state at the outcomes
  shifted by the flips of the junction faults.
* `FTQCLean.Tower.junctionState_pauli_conj_input`: a Pauli operator on the input moves through
  the junction.
* `FTQCLean.Tower.magicDelivered_eq`: the delivered output of the junction composite is the
  faulty junction acting on the raw magic state.
* `FTQCLean.Tower.outTrace_recState_magicOut`, `FTQCLean.Tower.towerOut_magicOut`: the output of
  the circuit `magicOut X'` is the faulty junction acting on the output of `X'` and on `|+⟩⟨+|`.
-/

open Matrix Finset CSSTower CSSInput PhaseTeleport CircuitMemory

namespace FTQCLean.Tower

section Partial

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]

/-- The qubits of `A ⊕ B` outside `A` are those of `B`. -/
def outRestInl : OutRest (Function.Embedding.inl : A ↪ A ⊕ B) ≃ B where
  toFun q := match q with
    | ⟨Sum.inl a, h⟩ => (h a rfl).elim
    | ⟨Sum.inr b, _⟩ => b
  invFun b := ⟨Sum.inr b, fun _ h => Sum.inl_ne_inr h⟩
  left_inv q := by
    rcases q with ⟨a | b, h⟩
    · exact (h a rfl).elim
    · rfl
  right_inv _ := rfl

/-- The partial trace onto `A` of a matrix on `A ⊕ B` sums over the configurations of `B`. -/
theorem outTrace_inl_apply (M : Matrix (A ⊕ B → F2) (A ⊕ B → F2) ℂ) (a b : A → F2) :
    outTrace (Function.Embedding.inl : A ↪ A ⊕ B) M a b =
      ∑ r : B → F2, M (Sum.elim a r) (Sum.elim b r) := by
  have hj : ∀ (x : A → F2) (c : OutRest (Function.Embedding.inl : A ↪ A ⊕ B) → F2),
      outJoin Function.Embedding.inl x c = Sum.elim x fun b => c (outRestInl.symm b) := by
    intro x c
    funext q
    rcases q with a | b
    · exact outJoin_out (out := Function.Embedding.inl) x c a
    · exact outJoin_rest x c (outRestInl.symm b)
  simp only [outTrace, hj]
  exact Fintype.sum_equiv (Equiv.arrowCongr outRestInl (Equiv.refl F2)) _ _ fun c => rfl

/-- The entries of an operator on `B` placed on `A ⊕ B`. -/
theorem placeAlong_inr_apply (K : Matrix (B → F2) (B → F2) ℂ) (a b : A → F2)
    (r r' : B → F2) :
    ManyBody.placeAlong (X := fun _ : A ⊕ B => F2) Function.Embedding.inr K (Sum.elim a r)
      (Sum.elim b r') = if a = b then K r r' else 0 := by
  rw [ManyBody.placeAlong_apply]
  refine if_congr ⟨fun h => funext fun x => h (Sum.inl x) fun _ h' => Sum.inr_ne_inl h',
    fun h v hv => ?_⟩ rfl rfl
  rcases v with x | y
  · exact congrFun h x
  · exact absurd rfl (hv y)

/-- **The partial trace after an operator on the traced qubits**: tracing out `B` from
`K ρ K†`, with `K` acting on `B` only, pairs `ρ` with the matrix `K† K`. -/
theorem outTrace_inl_placeAlong_inr_conj (K : Matrix (B → F2) (B → F2) ℂ)
    (ρ : Matrix (A ⊕ B → F2) (A ⊕ B → F2) ℂ) (a b : A → F2) :
    outTrace (Function.Embedding.inl : A ↪ A ⊕ B)
        (ManyBody.placeAlong (X := fun _ : A ⊕ B => F2) Function.Embedding.inr K * ρ *
          (ManyBody.placeAlong (X := fun _ : A ⊕ B => F2) Function.Embedding.inr K)ᴴ) a b =
      ∑ r' : B → F2, ∑ r'' : B → F2, (Kᴴ * K) r'' r' * ρ (Sum.elim a r') (Sum.elim b r'') := by
  rw [outTrace_inl_apply]
  simp only [Matrix.mul_apply, conjTranspose_apply, Finset.sum_mul]
  simp only [sum_sumArrow (ι := A) (κ := B), placeAlong_inr_apply, ite_mul, zero_mul,
    apply_ite star, star_zero, mul_ite, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r'' _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r' _ => Finset.sum_congr rfl fun r _ => by ring

end Partial

section Push

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- Multiplying by a controlled-NOT on the right permutes the columns. -/
theorem mul_cnot_apply_cmap (c t : Q) (N : Matrix (Q → F2) (Q → F2) ℂ) (u v : Q → F2) :
    (N * Clifford.cnot c t) u v = N u (cmap c t v) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (cmap c t v)]
  · rw [show Clifford.cnot c t (cmap c t v) v = 1 from ite_eq_left rfl, mul_one]
  · intro k _ hk
    rw [show Clifford.cnot c t k v = 0 from ite_eq_right hk, mul_zero]
  · simp

/-- Commuting a `Z` operator on one qubit past a Pauli operator gives the sign of its `X` bit
there. -/
theorem pmatZ_mul_pmat (q : Q) (a c : Q → F2) :
    pmat 0 (Pi.single q 1) * pmat a c = F2.sign ℂ (a q) • (pmat a c * pmat 0 (Pi.single q 1)) := by
  ext u v
  rw [Matrix.smul_apply, pmat_mul_apply, mul_pmat_apply, add_zero, add_zero, pmat_apply,
    single_dotProduct, single_dotProduct, one_mul, one_mul, smul_eq_mul]
  split_ifs with h
  · rw [h, Pi.add_apply, F2.sign_add]
    ring
  · simp

/-- Commuting an `X` operator on one qubit past a Pauli operator gives the sign of its `Z` bit
there. -/
theorem pmatX_mul_pmat (q : Q) (a c : Q → F2) :
    pmat (Pi.single q 1) 0 * pmat a c = F2.sign ℂ (c q) • (pmat a c * pmat (Pi.single q 1) 0) := by
  ext u v
  rw [Matrix.smul_apply, pmat_mul_apply, mul_pmat_apply, zero_dotProduct, zero_dotProduct,
    F2.sign_zero, one_mul, mul_one, pmat_apply, pmat_apply, smul_eq_mul]
  have hiff : u + Pi.single q 1 = v + a ↔ u = v + Pi.single q 1 + a := by
    constructor <;> intro h <;> funext i <;> have hi := congrFun h i <;>
      simp only [Pi.add_apply] at hi ⊢
    · linear_combination hi - (Pi.single q 1 : Q → F2) i * F2.add_self 1
    · linear_combination hi + (Pi.single q 1 : Q → F2) i * F2.add_self 1
  rw [if_congr hiff rfl rfl]
  split_ifs
  · rw [dotProduct_add, dotProduct_single, mul_one, F2.sign_add]
    linear_combination (-F2.sign ℂ (c ⬝ᵥ v)) * F2.sign_mul_self (R := ℂ) (c q)
  · simp

/-- Moving a Pauli operator to the left of the projection of a measurement of `Z`: the outcome
is shifted by the `X` bit of the Pauli operator at the measured qubit. -/
theorem measProj_Z_mul_pmat (q : Q) (b : F2) (a c : Q → F2) :
    Pauli.measProj (Pauli.Z q) b * pmat a c = pmat a c * Pauli.measProj (Pauli.Z q) (b + a q) := by
  rw [measProj_Z, measProj_Z, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    pmatZ_mul_pmat, smul_smul, ← F2.sign_add, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul]

/-- Moving a Pauli operator to the left of the projection of a measurement of `X`: the outcome
is shifted by the `Z` bit of the Pauli operator at the measured qubit. -/
theorem measProj_X_mul_pmat (q : Q) (b : F2) (a c : Q → F2) :
    Pauli.measProj (Pauli.X q) b * pmat a c = pmat a c * Pauli.measProj (Pauli.X q) (b + c q) := by
  rw [measProj_X, measProj_X, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    pmatX_mul_pmat, smul_smul, ← F2.sign_add, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
    Matrix.mul_smul]

/-- Moving a Pauli operator to the left of a controlled-NOT: its `X` part is carried from the
control to the target and its `Z` part from the target to the control. -/
theorem cnot_mul_pmat {c t : Q} (h : c ≠ t) (a z : Q → F2) :
    Clifford.cnot c t * pmat a z =
      pmat (cmap c t a) (Function.update z c (z c + z t)) * Clifford.cnot c t := by
  ext u v
  rw [cnot_mul_apply h, mul_cnot_apply_cmap, pmat_apply, pmat_apply, ← dot_cmap, cmap_cmap h]
  refine if_congr ⟨fun h' => ?_, fun h' => ?_⟩ rfl rfl
  · rw [← cmap_add, ← h', cmap_cmap h]
  · rw [h', cmap_add, cmap_cmap h, cmap_cmap h]

end Push

section Faulty

/-- **The faulty junction on its two qubits**, for the outcome `t` of `Z` on the qubit `1` (the
qubit `a'`) and the outcome `s` of `X` on the qubit `0` (the raw qubit): the Pauli fault `E 0`
on the supplied raw state, the controlled-NOT from `0` to `1` followed by its fault `E 1`, and
the two measurements, each preceded by its fault (`E 2`, then `E 3`). This is the fault
convention of `FTQCLean.Tower.Frag`: a fault acts after a preparation or a gate and before a
measurement. -/
noncomputable def junctionKraus (E : Fin 4 → Symp (Fin 2) F2) (t s : F2) :
    Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ :=
  Pauli.measProj (Pauli.Z (1 : Fin 2)) t * Pauli.toMatrix (GenPauli.ofSymp (E 3) : Pauli (Fin 2)) *
    Pauli.measProj (Pauli.X (0 : Fin 2)) s *
    Pauli.toMatrix (GenPauli.ofSymp (E 2) : Pauli (Fin 2)) *
    Pauli.toMatrix (GenPauli.ofSymp (E 1) : Pauli (Fin 2)) * Clifford.cnot 0 1 *
    Pauli.toMatrix (GenPauli.ofSymp (E 0) : Pauli (Fin 2))

/-- **The flip of the measurement of `X` on the raw qubit** caused by faults `E` at the four
junction locations: the `Z` bits on the raw qubit of `E 1`, `E 2` and of `E 0` carried back
from the qubit `1` by the controlled-NOT. -/
theorem junction_flip_two (E : Fin 4 → Symp (Fin 2) F2) :
    junctionFrag.flip E 2 = E 0 (.inr 0) + E 0 (.inr 1) + E 1 (.inr 0) + E 2 (.inr 0) := by
  have hw : (List.finRange 4).takeWhile (fun x => decide (x ≠ (2 : Fin 4))) = [0, 1] := by
    decide
  rw [← Frag.flipIn_zero, Frag.flipIn_eq]
  simp only [Frag.errBefore, hw, List.foldl_cons, List.foldl_nil, errStep, junction_act_zero,
    junction_act_one, junction_bit_two]
  simp [cnotAct, hAct]

/-- **The flip of the measurement of `Z` on the qubit `1`** caused by faults `E` at the four
junction locations: the `X` bits on the qubit `1` of `E 1`, `E 2`, `E 3` and of `E 0` carried
forward from the raw qubit by the controlled-NOT. -/
theorem junction_flip_three (E : Fin 4 → Symp (Fin 2) F2) :
    junctionFrag.flip E 3 =
      E 0 (.inl 1) + E 0 (.inl 0) + E 1 (.inl 1) + E 2 (.inl 1) + E 3 (.inl 1) := by
  have hw : (List.finRange 4).takeWhile (fun x => decide (x ≠ (3 : Fin 4))) = [0, 1, 2] := by
    decide
  rw [← Frag.flipIn_zero, Frag.flipIn_eq]
  simp only [Frag.errBefore, hw, List.foldl_cons, List.foldl_nil, errStep, junction_act_zero,
    junction_act_one, junction_act_two, junction_bit_three]
  simp [cnotAct, hAct]

/-- Moving a Pauli operator to the left of the two junction measurements. -/
theorem measProj_ZX_mul_pmat (t s : F2) (a c : Fin 2 → F2)
    (N : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ) :
    Pauli.measProj (Pauli.Z (1 : Fin 2)) t * (Pauli.measProj (Pauli.X (0 : Fin 2)) s *
        (pmat a c * N)) =
      pmat a c * (Pauli.measProj (Pauli.Z (1 : Fin 2)) (t + a 1) *
        (Pauli.measProj (Pauli.X (0 : Fin 2)) (s + c 0) * N)) := by
  rw [← Matrix.mul_assoc (Pauli.measProj _ s), measProj_X_mul_pmat, Matrix.mul_assoc,
    ← Matrix.mul_assoc (Pauli.measProj _ t), measProj_Z_mul_pmat, Matrix.mul_assoc]

/-- **The faulty junction is a Pauli operator times the fault-free junction at the shifted
outcomes**: the faults `E` move to the left of the two measurements, shifting the outcome of `Z`
by the flip `junctionFrag.flip E 3` and that of `X` by `junctionFrag.flip E 2`. -/
theorem junctionKraus_eq (E : Fin 4 → Symp (Fin 2) F2) (t s : F2) :
    junctionKraus E t s = pmat (Symp.x (E 3)) (Symp.z (E 3)) *
      (pmat (Symp.x (E 2)) (Symp.z (E 2)) *
      (pmat (Symp.x (E 1)) (Symp.z (E 1)) * (pmat (cmap 0 1 (Symp.x (E 0)))
        (Function.update (Symp.z (E 0)) 0 (Symp.z (E 0) 0 + Symp.z (E 0) 1)) *
          junctionKraus 0 (t + junctionFrag.flip E 3) (s + junctionFrag.flip E 2)))) := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  simp only [junctionKraus, toMatrix_ofSymp, Pi.zero_apply, map_zero, QCoh.pmat_zero_zero,
    Matrix.mul_one, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Pauli.measProj _ t), measProj_Z_mul_pmat, Matrix.mul_assoc,
    measProj_ZX_mul_pmat, measProj_ZX_mul_pmat, cnot_mul_pmat h01, measProj_ZX_mul_pmat,
    junction_flip_three, junction_flip_two]
  have ht : t + Symp.x (E 3) 1 + Symp.x (E 2) 1 + Symp.x (E 1) 1 + cmap 0 1 (Symp.x (E 0)) 1 =
      t + (E 0 (.inl 1) + E 0 (.inl 0) + E 1 (.inl 1) + E 2 (.inl 1) + E 3 (.inl 1)) := by
    simp only [cmap, Function.update_self, Symp.x_apply]; ring
  have hs : s + Symp.z (E 2) 0 + Symp.z (E 1) 0 +
      Function.update (Symp.z (E 0)) 0 (Symp.z (E 0) 0 + Symp.z (E 0) 1) 0 =
      s + (E 0 (.inr 0) + E 0 (.inr 1) + E 1 (.inr 0) + E 2 (.inr 0)) := by
    simp only [Function.update_self, Symp.z_apply]; ring
  rw [ht, hs]

end Faulty

section Ideal

/-- A sum over the configurations of two qubits. -/
theorem sum_fin_two_arrow {M : Type} [AddCommMonoid M] (f : (Fin 2 → F2) → M) :
    ∑ r, f r = ∑ a : F2, ∑ b : F2, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => F2).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- The entries of the product of the two measurement projections of the junction. -/
theorem measProj_Z_mul_measProj_X_apply (t s : F2) (p q : Fin 2 → F2) :
    (Pauli.measProj (Pauli.Z (1 : Fin 2)) t * Pauli.measProj (Pauli.X (0 : Fin 2)) s) p q =
      if p 1 = t ∧ q 1 = t then 2⁻¹ * F2.sign ℂ (s * (p 0 + q 0)) else 0 := by
  rw [GateTeleportation.measProj_Z_eq_diagonal, diagonal_mul, measProj_X, Matrix.smul_apply,
    Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, pmat_apply, zero_dotProduct,
      F2.sign_zero,
    smul_eq_mul, smul_eq_mul]
  obtain ⟨a, b, rfl⟩ : ∃ a b, p = ![a, b] := ⟨p 0, p 1, by ext i; fin_cases i <;> rfl⟩
  obtain ⟨c, d, rfl⟩ : ∃ c d, q = ![c, d] := ⟨q 0, q 1, by ext i; fin_cases i <;> rfl⟩
  have e1 : (![a, b] = ![c, d]) ↔ a = c ∧ b = d := by
    simp [funext_iff, Fin.forall_fin_two]
  have e2 : (![a, b] = ![c, d] + Pi.single 0 1) ↔ a = c + 1 ∧ b = d := by
    rw [funext_iff, Fin.forall_fin_two]
    simp
  simp only [e1, e2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h11 : (1 : F2) + 1 = 0 := rfl
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    simp [F2.sign, h11]

/-- The fault-free junction: the controlled-NOT followed by the two measurement projections. -/
theorem junctionKraus_zero (t s : F2) :
    junctionKraus 0 t s = Pauli.measProj (Pauli.Z (1 : Fin 2)) t *
      Pauli.measProj (Pauli.X (0 : Fin 2)) s * Clifford.cnot 0 1 := by
  simp only [junctionKraus, Pi.zero_apply, toMatrix_ofSymp, map_zero, QCoh.pmat_zero_zero,
    Matrix.mul_one]

/-- The entries of `K† K` for the fault-free junction `K`. -/
theorem junctionKraus_zero_gram_apply (t s : F2) (r'' r' : Fin 2 → F2) :
    ((junctionKraus 0 t s)ᴴ * junctionKraus 0 t s) r'' r' =
      if r'' 1 + r'' 0 = t ∧ r' 1 + r' 0 = t then 2⁻¹ * F2.sign ℂ (s * (r'' 0 + r' 0)) else 0 := by
  rw [junctionKraus_zero, Matrix.mul_apply]
  simp only [conjTranspose_apply, mul_cnot_apply_cmap, measProj_Z_mul_measProj_X_apply]
  rw [sum_fin_two_arrow]
  simp only [cmap, Function.update_self, Function.update_of_ne (show (0 : Fin 2) ≠ 1 by decide),
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, apply_ite star,
    star_zero, star_mul', star_sg, ite_mul, mul_ite, mul_zero, zero_mul]
  split_ifs with h
  · simp only [h.1, h.2, and_true, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [F2.sum_eq]
    simp only [zero_add, mul_add, mul_one, F2.sign_add, star_inv₀, star_ofNat]
    linear_combination (2⁻¹ * 2⁻¹ * F2.sign ℂ (s * r'' 0) * F2.sign ℂ (s * r' 0) : ℂ) *
      F2.sign_mul_self
      s
  · refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    split_ifs with h1 h2
    · exact absurd ⟨h2.2, h1.2⟩ h
    · rfl
    · rfl

end Ideal

section Model

variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The input of the junction**: a state `σ` of the qubits `O ⊕ {a'}` and a raw one-qubit state
`τ`, as one state of the qubits `O ⊕ {0, 1}`, with the raw qubit at `0` and the qubit `a'` at
`1`. -/
def junctionInput (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) : Matrix (O ⊕ Fin 2 → F2) (O ⊕ Fin 2 → F2) ℂ :=
  Matrix.of fun x y =>
    σ (Sum.elim (fun o => x (.inl o)) fun _ => x (.inr 1))
        (Sum.elim (fun o => y (.inl o)) fun _ => y (.inr 1)) *
      τ (fun _ => x (.inr 0)) (fun _ => y (.inr 0))

/-- **The faulty junction acting on a state**: the unnormalized state left on `O` when the
faulty junction `junctionKraus E t s` acts on the junction qubits of `junctionInput σ τ` and the
two junction qubits are discarded, at the outcome `t` of `Z` on `a'` and `s` of `X` on the raw
qubit. -/
noncomputable def junctionFaulty (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (E : Fin 4 → Symp (Fin 2) F2) (t s : F2) :
    Matrix (O → F2) (O → F2) ℂ :=
  outTrace Function.Embedding.inl
    (ManyBody.placeAlong (X := fun _ : O ⊕ Fin 2 => F2) Function.Embedding.inr
        (junctionKraus E t s) * junctionInput σ τ *
      (ManyBody.placeAlong (X := fun _ : O ⊕ Fin 2 => F2) Function.Embedding.inr
        (junctionKraus E t s))ᴴ)

/-- A sum over the configurations of one qubit. -/
theorem sum_unit_arrow {M : Type} [AddCommMonoid M] (f : (Unit → F2) → M) :
    ∑ c, f c = ∑ a : F2, f fun _ => a :=
  Fintype.sum_equiv (Equiv.funUnique Unit F2) _ _ fun c =>
    congrArg f (funext fun u => by cases u; rfl)

/-- **The fault-free junction acting on a state is the junction state.** -/
theorem junctionFaulty_zero (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (t s : F2) :
    junctionFaulty σ τ 0 t s = junctionState σ τ t s := by
  have hc : ∀ a b : F2, (b + a = t) ↔ b = t + a := fun a b => by
    constructor <;> intro h
    · linear_combination h - a * F2.add_self 1
    · linear_combination h + a * F2.add_self 1
  ext u v
  rw [junctionFaulty, outTrace_inl_placeAlong_inr_conj, junctionState_apply]
  simp only [junctionKraus_zero_gram_apply, junctionInput, Matrix.of_apply, Sum.elim_inl,
    Sum.elim_inr, sum_fin_two_arrow, sum_unit_arrow, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, hc, ite_and, ite_mul, zero_mul, Finset.sum_ite_eq',
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a' _ => ?_
  have e : ∀ b : F2, ((fun _ : Unit => b) + fun _ => t) = fun _ => t + b := fun b =>
    funext fun _ => add_comm _ _
  rw [e, e, add_comm a' a]
  ring

/-- **The faulty junction acting on a state** (this library's construction; Gottesman,
`arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic ancilla in a concatenated
code): with arbitrary Pauli faults `E` at the four junction locations, the state left on `O` at
the outcomes `(t, s)` is the junction state at the outcomes shifted by the flips of the two
junction measurements, `t + junctionFrag.flip E 3` and `s + junctionFrag.flip E 2`. No Pauli
operator remains on `O`: the faults act on the two junction qubits, which are measured. -/
theorem junctionFaulty_eq (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (E : Fin 4 → Symp (Fin 2) F2) (t s : F2) :
    junctionFaulty σ τ E t s =
      junctionState σ τ (t + junctionFrag.flip E 3) (s + junctionFrag.flip E 2) := by
  have hU : ∀ (a c : Fin 2 → F2) (N : Matrix (Fin 2 → F2) (Fin 2 → F2) ℂ),
      (pmat a c)ᴴ * (pmat a c * N) = N := fun a c N => by
    rw [← Matrix.mul_assoc, pmat_conjTranspose_mul_self, Matrix.one_mul]
  have hG : (junctionKraus E t s)ᴴ * junctionKraus E t s =
      (junctionKraus 0 (t + junctionFrag.flip E 3) (s + junctionFrag.flip E 2))ᴴ *
        junctionKraus 0 (t + junctionFrag.flip E 3) (s + junctionFrag.flip E 2) := by
    rw [junctionKraus_eq]
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, hU]
  rw [← junctionFaulty_zero]
  ext u v
  rw [junctionFaulty, junctionFaulty, outTrace_inl_placeAlong_inr_conj,
    outTrace_inl_placeAlong_inr_conj, hG]

end Model

section Embedding

private theorem fin_two_cases (j : Fin 2) : j = 0 ∨ j = 1 := by
  fin_cases j <;> simp

open Noiseless

variable {Q O : Type} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]

/-- The qubits `O ⊕ {0, 1}` of the junction model inside the qubits of a circuit followed by the
junction: `O` and the qubit `1` (that is, `a'`) along the output qubits `out` of the circuit, and
the raw qubit `0` as the new qubit of the junction. -/
noncomputable def junctionEmb (out : O ⊕ Unit ↪ Q) : O ⊕ Fin 2 ↪ Q ⊕ Fin 2 :=
  ⟨Sum.elim (fun o => Sum.inl (out (Sum.inl o)))
      (Frag.glueMap (Function.Embedding.inr.trans out) junctionIn),
    Function.Injective.sumElim
      (fun _ _ h => Sum.inl_injective (out.injective (Sum.inl_injective h)))
      (Frag.glueMap (Function.Embedding.inr.trans out) junctionIn).injective fun _ =>
        Fin.forall_fin_two.2
          ⟨fun h => Sum.inl_ne_inr (h.trans (glueMap_junction_zero _)),
            fun h => Sum.inl_ne_inr (out.injective
              (Sum.inl_injective (h.trans (glueMap_junction_one _))))⟩⟩

omit [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] in
/-- The qubits of `O` along `junctionEmb`. -/
theorem junctionEmb_inl (out : O ⊕ Unit ↪ Q) (o : O) :
    junctionEmb out (Sum.inl o) = Sum.inl (out (Sum.inl o)) := rfl

omit [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] in
/-- The raw qubit along `junctionEmb`. -/
theorem junctionEmb_zero (out : O ⊕ Unit ↪ Q) : junctionEmb out (Sum.inr 0) = Sum.inr 0 :=
  glueMap_junction_zero _

omit [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O] in
/-- The qubit `1` along `junctionEmb` is `a'`. -/
theorem junctionEmb_one (out : O ⊕ Unit ↪ Q) :
    junctionEmb out (Sum.inr 1) = Sum.inl (out (Sum.inr ())) :=
  glueMap_junction_one _

/-- The qubits outside the junction model: those of the circuit outside its output qubits, and
the qubit `1` of the junction, which is identified with `a'`. -/
noncomputable def outRestJunction (out : O ⊕ Unit ↪ Q) :
    OutRest (junctionEmb out) ≃ OutRest out ⊕ Unit where
  toFun q := match q with
    | ⟨Sum.inl q, h⟩ => Sum.inl ⟨q, fun i hi => by
        rcases i with o | u
        · exact h (Sum.inl o) (by rw [junctionEmb_inl, hi])
        · cases u
          exact h (Sum.inr 1) (by rw [junctionEmb_one, hi])⟩
    | ⟨Sum.inr _, _⟩ => Sum.inr ()
  invFun r := match r with
    | Sum.inl ⟨q, hq⟩ => ⟨Sum.inl q, fun i hi => by
        rcases i with o | j
        · rw [junctionEmb_inl] at hi
          exact hq _ (Sum.inl_injective hi)
        · rcases fin_two_cases j with rfl | rfl
          · rw [junctionEmb_zero] at hi
            exact Sum.inr_ne_inl hi
          · rw [junctionEmb_one] at hi
            exact hq _ (Sum.inl_injective hi)⟩
    | Sum.inr _ => ⟨Sum.inr 1, fun i hi => by
        rcases i with o | j
        · rw [junctionEmb_inl] at hi
          exact Sum.inl_ne_inr hi
        · rcases fin_two_cases j with rfl | rfl
          · rw [junctionEmb_zero] at hi
            exact absurd (Sum.inr_injective hi) (by decide)
          · rw [junctionEmb_one] at hi
            exact Sum.inl_ne_inr hi⟩
  left_inv q := by
    rcases q with ⟨q | j, h⟩
    · rfl
    · rcases fin_two_cases j with rfl | rfl
      · exact absurd (junctionEmb_zero out) (h (Sum.inr 0))
      · rfl
  right_inv r := by
    rcases r with ⟨q, hq⟩ | u
    · rfl
    · rfl

end Embedding

section Extension

open Noiseless

variable {Q O : Type} [Fintype Q] [DecidableEq Q] [Fintype O] [DecidableEq O]

omit [Fintype Q] [DecidableEq O] in
/-- A configuration joined along `junctionEmb out`, with the qubits outside read through
`outRestJunction`. -/
theorem outJoin_junctionEmb (out : O ⊕ Unit ↪ Q) (x : O ⊕ Fin 2 → F2)
    (c : OutRest out ⊕ Unit → F2) :
    outJoin (junctionEmb out) x (fun q => c (outRestJunction out q)) =
      Sum.elim (outJoin out (Sum.elim (fun o => x (.inl o)) fun _ => x (.inr 1)) (c ∘ Sum.inl))
        ![x (.inr 0), c (.inr ())] := by
  funext q
  rcases q with q | j
  · by_cases h : ∃ i, out i = q
    · obtain ⟨i | u, rfl⟩ := h
      · rw [Sum.elim_inl, outJoin_out]
        exact outJoin_out (out := junctionEmb out) x _ (Sum.inl i)
      · cases u
        have h1 := outJoin_out (out := junctionEmb out) x (fun q => c (outRestJunction out q))
          (Sum.inr 1)
        rw [junctionEmb_one] at h1
        rw [Sum.elim_inl, outJoin_out]
        exact h1
    · have h' : ∀ i, out i ≠ q := fun i hi => h ⟨i, hi⟩
      have h1 := outJoin_rest (out := junctionEmb out) x (fun q => c (outRestJunction out q))
        ((outRestJunction out).symm (Sum.inl ⟨q, h'⟩))
      rw [Equiv.apply_symm_apply] at h1
      rw [Sum.elim_inl, outJoin_rest (out := out) _ _ ⟨q, h'⟩]
      exact h1
  · rcases fin_two_cases j with rfl | rfl
    · have h1 := outJoin_out (out := junctionEmb out) x (fun q => c (outRestJunction out q))
        (Sum.inr 0)
      rw [junctionEmb_zero] at h1
      exact h1
    · have h1 := outJoin_rest (out := junctionEmb out) x (fun q => c (outRestJunction out q))
        ((outRestJunction out).symm (Sum.inr ()))
      rw [Equiv.apply_symm_apply] at h1
      exact h1

omit [DecidableEq O] in
/-- **The reduced state of a pure state extended by `|00⟩`**: on the output qubits `O` and the
two junction qubits, it is the reduced state of `|ψ⟩⟨ψ|` on `O ⊕ {a'}` beside the state `|0⟩⟨0|`
of the raw qubit. -/
theorem outTrace_junctionEmb_zeroExt (out : O ⊕ Unit ↪ Q) (ψ : (Q → F2) → ℂ) :
    outTrace (junctionEmb out)
        (vecMulVec (zeroExt (Z₂ := Fin 2) *ᵥ ψ) (star (zeroExt (Z₂ := Fin 2) *ᵥ ψ))) =
      junctionInput (outTrace out (vecMulVec ψ (star ψ))) (Matrix.single 0 0 1) := by
  ext x y
  refine Eq.trans (Fintype.sum_equiv (Equiv.arrowCongr (outRestJunction out) (Equiv.refl F2)).symm
    (fun c => vecMulVec (zeroExt (Z₂ := Fin 2) *ᵥ ψ) (star (zeroExt (Z₂ := Fin 2) *ᵥ ψ))
      (outJoin (junctionEmb out) x (fun q => c (outRestJunction out q)))
      (outJoin (junctionEmb out) y (fun q => c (outRestJunction out q)))) _ fun _ => rfl).symm ?_
  simp only [outJoin_junctionEmb, vecMulVec_apply, Pi.star_apply, zeroExt_mulVec_apply,
    Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Sum.elim_inl, Sum.elim_inr, junctionInput, Matrix.of_apply, outTrace]
  rw [sum_sumArrow (ι := OutRest out) (κ := Unit), Finset.sum_mul]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_unit_arrow, F2.sum_eq]
  simp only [Function.comp_def, Sum.elim_inl, Sum.elim_inr, Matrix.single_apply]
  rcases F2.eq_zero_or_eq_one (x (.inr 0)) with hx | hx <;>
    rcases F2.eq_zero_or_eq_one (y (.inr 0)) with hy | hy <;>
    simp [hx, hy, funext_iff]

end Extension

section Hadamard

variable {O : Type} [Fintype O] [DecidableEq O]

/-- **The Hadamard gate prepares `|+⟩` from `|0⟩` on the raw qubit**: conjugating the input with
the raw qubit in `|0⟩⟨0|` by the Hadamard gate on the raw qubit gives the input with the raw
qubit in `|+⟩⟨+|`. -/
theorem placeAlong_hadamard_junctionInput (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ) :
    ManyBody.placeAlong (X := fun _ : O ⊕ Fin 2 => F2) Function.Embedding.inr
        (Clifford.hadamard (0 : Fin 2)) * junctionInput σ (Matrix.single 0 0 1) *
      (ManyBody.placeAlong (X := fun _ : O ⊕ Fin 2 => F2) Function.Embedding.inr
        (Clifford.hadamard (0 : Fin 2)))ᴴ = junctionInput σ (cssRho ⊤) := by
  ext x y
  obtain ⟨a, r, rfl⟩ : ∃ a r, x = Sum.elim a r := ⟨_, _, (Sum.elim_comp_inl_inr x).symm⟩
  obtain ⟨b, r', rfl⟩ : ∃ b r', y = Sum.elim b r' := ⟨_, _, (Sum.elim_comp_inl_inr y).symm⟩
  simp only [Matrix.mul_apply, conjTranspose_apply, sum_sumArrow (ι := O) (κ := Fin 2),
    placeAlong_inr_apply, Finset.sum_mul, ite_mul, zero_mul, apply_ite star, star_zero, mul_ite,
    mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq,
    Finset.mem_univ, ite_true]
  simp only [junctionInput, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr, sum_fin_two_arrow,
    Clifford.hadamard, Qubit.onSite_apply, Fin.forall_fin_two, Matrix.single_apply,
    cssRho_apply, Submodule.mem_top, and_self, ite_true]
  have hcard : (Nat.card {x : Unit → F2 // True} : ℂ) = 2 := by
    rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ => trivial), Nat.card_eq_fintype_card,
      Fintype.card_fun, ZMod.card, Fintype.card_unit]
    norm_num
  have hs : ∀ z : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * z * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = z * 2⁻¹ :=
    fun z => by
      rw [mul_comm _ z, mul_assoc, ← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt zero_le_two]
      norm_num
  simp only [F2.sum_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    ne_eq, not_true_eq_false, false_implies, true_and, one_ne_zero, not_false_eq_true,
    forall_const, funext_iff, Pi.zero_apply, hcard, Qubit.hadamard, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul, ZMod.val_zero, mul_zero, pow_zero, mul_one, Complex.star_def]
  rcases F2.eq_zero_or_eq_one (r 1) with h1 | h1 <;>
    rcases F2.eq_zero_or_eq_one (r' 1) with h1' | h1' <;>
    simp [h1, h1', hs]

end Hadamard

section Record

open Noiseless

/-- **The branch operator of the junction**: at the record `s₂`, the Hadamard gate on the raw
qubit, the controlled-NOT from the raw qubit to the qubit `1`, the projection for the outcome
`s₂ 2` of `X` on the raw qubit and that for the outcome `s₂ 3` of `Z` on the qubit `1`; it
vanishes unless the two gate locations record `0`. -/
theorem junctionFrag_locOp (s₂ : Fin 4 → F2) :
    junctionFrag.locOp s₂ =
      Pauli.measProj (Pauli.Z (1 : Fin 2)) (s₂ 3) * Pauli.measProj (Pauli.X (0 : Fin 2)) (s₂ 2) *
        (if s₂ 1 = 0 then Clifford.cnot (0 : Fin 2) 1 else 0) *
        (if s₂ 0 = 0 then Clifford.hadamard (0 : Fin 2) else 0) := by
  have hJ : junctionFrag.locOp s₂ =
      instrMat (junctionOp 3).instr (s₂ 3) * instrMat (junctionOp 2).instr (s₂ 2) *
        instrMat (junctionOp 1).instr (s₂ 1) * instrMat (junctionOp 0).instr (s₂ 0) := by
    simp [Frag.locOp, List.finRange, List.ofFn, Fin.foldr, Fin.foldr.loop, mul_assoc]
  rw [hJ]
  rfl

end Record

section Circuit

open Noiseless

variable {Out O : Type} [Fintype O] (X' : OutCirc Out (O ⊕ Unit))

private theorem mul_mul_conjTranspose_mul {n : Type} [Fintype n] (A B M : Matrix n n ℂ) :
    A * B * M * (A * B)ᴴ = A * (B * M * Bᴴ) * Aᴴ := by
  simp only [conjTranspose_mul, Matrix.mul_assoc]

/-- The fault-free junction composite at a record, stated on the glued fragment. -/
theorem outTrace_recState_glue_junction
    (s : (X'.circ.frag.glue junctionFrag (choiIn X') junctionIn).Loc → F2) :
    outTrace (Function.Embedding.inl.trans (junctionEmb X'.out))
        ((X'.circ.frag.glue junctionFrag (choiIn X') junctionIn).recState s) =
      if s (Sum.inr 0) = 0 ∧ s (Sum.inr 1) = 0 then
        junctionState (outTrace X'.out (X'.circ.frag.recState fun l => s (Sum.inl l)))
          (cssRho ⊤) (s (Sum.inr 3)) (s (Sum.inr 2))
      else 0 := by
  classical
  have hglue : Frag.glueMap (choiIn X') junctionIn =
      Function.Embedding.inr.trans (junctionEmb X'.out) := by
    ext j
    rfl
  rw [Frag.recState_eq_vecMulVec, Frag.recState_eq_vecMulVec, Frag.locOp_glue, ← mulVec_mulVec,
    placeAlong_inl_mulVec_vac, hglue, ← ManyBody.placeAlong_placeAlong, outTrace_trans,
    outTrace_placeAlong_mulVec, outTrace_junctionEmb_zeroExt, junctionFrag_locOp]
  by_cases h0 : s (Sum.inr 0) = 0
  · by_cases h1 : s (Sum.inr 1) = 0
    · simp only [h0, h1, and_self, ↓reduceIte]
      rw [← junctionKraus_zero, ManyBody.placeAlong_mul, mul_mul_conjTranspose_mul,
        placeAlong_hadamard_junctionInput]
      exact junctionFaulty_zero _ _ _ _
    · simp only [h1, and_false, ↓reduceIte]
      ext a b
      simp [ManyBody.placeAlong_zero, outTrace]
  · simp only [h0, false_and, ↓reduceIte]
    ext a b
    simp [ManyBody.placeAlong_zero, outTrace]

/-- **The fault-free composite at a record**: the reduced state on `O` of the composite at the
record `s` is `0` unless the two gate locations of the junction record `0`, and otherwise the
junction state of the reduced state of `X'` on `O ⊕ {a'}` at its part of the record, with the raw
qubit in `|+⟩⟨+|`, at the outcome `s 3` of `Z` on `a'` and `s 2` of `X` on the raw qubit. -/
theorem outTrace_recState_magicOut (s : (magicOut X').circ.Loc → F2) :
    outTrace (magicOut X').out ((magicOut X').circ.frag.recState s) =
      if s (Sum.inr 0) = 0 ∧ s (Sum.inr 1) = 0 then
        junctionState (outTrace X'.out (X'.circ.frag.recState fun l => s (Sum.inl l)))
          (cssRho ⊤) (s (Sum.inr 3)) (s (Sum.inr 2))
      else 0 :=
  outTrace_recState_glue_junction X' s

end Circuit

section Covariance

variable {O : Type} [Fintype O] [DecidableEq O]

/-- **A Pauli operator on the input moves through the junction**: conjugating the state `σ` of
`O ⊕ {a'}` by the Pauli operator of `e` gives the junction state of `σ`, conjugated by the part
of `e` on `O`, at the outcome `t` of `Z` on `a'` plus the `X` bit of `e` at `a'` and the outcome
`s` of `X` on the raw qubit plus its `Z` bit at `a'`. -/
theorem junctionState_pauli_conj_input (σ : Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (τ : Matrix (Unit → F2) (Unit → F2) ℂ) (e : Symp (O ⊕ Unit) F2) (t s : F2) :
    junctionState (Pauli.toMatrix (GenPauli.ofSymp e : Pauli (O ⊕ Unit)) * σ *
        (Pauli.toMatrix (GenPauli.ofSymp e : Pauli (O ⊕ Unit)))ᴴ) τ t s =
      Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inl e) : Pauli O) *
        junctionState σ τ (t + Symp.x e (Sum.inr ())) (s + Symp.z e (Sum.inr ())) *
        (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inl e) : Pauli O))ᴴ := by
  rw [← sum_ppCoef_smul (junctionState (Pauli.toMatrix (GenPauli.ofSymp e : Pauli (O ⊕ Unit)) * σ *
      (Pauli.toMatrix (GenPauli.ofSymp e : Pauli (O ⊕ Unit)))ᴴ) τ t s),
    ← sum_ppCoef_smul (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inl e) : Pauli O) *
      junctionState σ τ (t + Symp.x e (Sum.inr ())) (s + Symp.z e (Sum.inr ())) *
      (Pauli.toMatrix (GenPauli.ofSymp (Symp.comap Sum.inl e) : Pauli O))ᴴ)]
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun z _ => ?_
  rw [ppCoef_junctionState, ppCoef_pauli_conj, ppCoef_junctionState]
  simp only [ppCoef_pauli_conj, elim_add_ofF]
  rfl

end Covariance

section Delivered

variable {Out O : Type} [Fintype O] [DecidableEq O] (X' : OutCirc Out (O ⊕ Unit))

/-- **The delivered output of the junction composite is the faulty junction**: with faults `F`
at the noisy record `s'`, `magicDelivered` is `0` if a gate location of the junction records
`1`, and otherwise the faulty junction with the junction faults acting on `out` at the faults
and record of `X'` and on the raw magic state, at the outcome `s' 3` of `Z` on `a'` and `s' 2`
of `X` on the raw qubit. The Pauli operator `junctionRawPauli` on the raw state shifts the two
outcomes by the flips of the junction faults, as the faults themselves do. -/
theorem magicDelivered_eq
    (out : (X'.circ.Loc → Symp X'.circ.Q F2) → (X'.circ.Loc → F2) →
      Matrix (O ⊕ Unit → F2) (O ⊕ Unit → F2) ℂ)
    (F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2)
    (s' : (magicOut X').circ.Loc → F2) :
    magicDelivered X' out F s' =
      if s' (Sum.inr 0) = 0 ∧ s' (Sum.inr 1) = 0 then
        junctionFaulty (out (choiFaults X' F) fun l => s' (Sum.inl l)) magicRho
          (junctionFaults X' F) (s' (Sum.inr 3)) (s' (Sum.inr 2))
      else 0 := by
  rw [magicDelivered]
  split_ifs
  · rw [junctionFaulty_eq,
      ← sum_ppCoef_smul (junctionState (out (choiFaults X' F) fun l => s' (Sum.inl l))
        (Pauli.toMatrix (GenPauli.ofSymp (junctionRawPauli X' F) : Pauli Unit) * magicRho *
          (Pauli.toMatrix (GenPauli.ofSymp (junctionRawPauli X' F) : Pauli Unit))ᴴ)
        (s' (Sum.inr 3)) (s' (Sum.inr 2)))]
    simp only [ppCoef_junctionState_pauli_conj]
    exact sum_ppCoef_smul _
  · rfl

/-- **The output of the junction composite is the faulty junction** (this library's
construction; Gottesman, `arXiv:1310.2984v3`, Section 6, lines 441–449, prepares the magic
ancilla in a concatenated code). For faults `F` on the qubits of their locations, the output
state of the composite at the noisy record `s'` is `0` if a gate location of the junction
records `1`, and otherwise the faulty junction with the junction faults acting on the output
state of `X'` at its faults and record and on the raw qubit in `|+⟩⟨+|`, at the outcome `s' 3`
of `Z` on `a'` and `s' 2` of `X` on the raw qubit. -/
theorem towerOut_magicOut {F : (magicOut X').circ.Loc → Symp (magicOut X').circ.Q F2}
    (hF : ∀ l, Symp.support (F l) ⊆ ((magicOut X').circ.frag.op l).support)
    (s' : (magicOut X').circ.Loc → F2) :
    (magicOut X').towerOut F s' =
      if s' (Sum.inr 0) = 0 ∧ s' (Sum.inr 1) = 0 then
        junctionFaulty (X'.towerOut (choiFaults X' F) fun l => s' (Sum.inl l)) (cssRho ⊤)
          (junctionFaults X' F) (s' (Sum.inr 3)) (s' (Sum.inr 2))
      else 0 := by
  set G := choiFaults X' F
  set s₁ : X'.circ.Loc → F2 := fun l => s' (Sum.inl l)
  have hrec : (fun l => (s' + (magicOut X').circ.frag.flip F) (Sum.inl l)) =
      s₁ + X'.circ.frag.flip G := by
    funext l
    exact congrArg (s' (Sum.inl l) + ·)
      (Frag.flip_glue_inl X'.circ.frag junctionFrag (choiIn X') junctionIn F l)
  have hg : ∀ j : Fin 4, j = 0 ∨ j = 1 →
      (s' + (magicOut X').circ.frag.flip F) (Sum.inr j) = s' (Sum.inr j) := by
    rintro j (rfl | rfl) <;>
      exact (congrArg (s' _ + ·)
        ((congrFun (Frag.flipIn_zero (magicOut X').circ.frag F) _).symm.trans
          ((Frag.flipIn_eq (magicOut X').circ.frag 0 F _).trans rfl))).trans (add_zero _)
  have h2 : (s' + (magicOut X').circ.frag.flip F) (Sum.inr 2) = s' (Sum.inr 2) +
      (X'.circ.frag.outFrame 0 G (.inr (X'.out (.inr ()))) +
        junctionFrag.flip (junctionFaults X' F) 2) :=
    congrArg (s' (Sum.inr 2) + ·)
      (flip_glue_junction_two (P₁ := X'.circ.frag) (ι₁ := choiIn X') hF)
  have h3 : (s' + (magicOut X').circ.frag.flip F) (Sum.inr 3) = s' (Sum.inr 3) +
      (X'.circ.frag.outFrame 0 G (.inl (X'.out (.inr ()))) +
        junctionFrag.flip (junctionFaults X' F) 3) :=
    congrArg (s' (Sum.inr 3) + ·)
      (flip_glue_junction_three (P₁ := X'.circ.frag) (ι₁ := choiIn X') hF)
  have hout : Symp.comap (magicOut X').out ((magicOut X').circ.frag.outFrame 0 F) =
      Symp.comap (fun o => X'.out (Sum.inl o)) (X'.circ.frag.outFrame 0 G) :=
    comap_outFrame_glue_junction (P₁ := X'.circ.frag) (ι₁ := choiIn X')
      (fun o => X'.out (Sum.inl o)) (fun o h => Sum.inl_ne_inr (X'.out.injective h)) hF
  rw [OutCirc.towerOut_eq, outTrace_recState_magicOut, hg 0 (.inl rfl), hg 1 (.inr rfl), hrec,
    hout]
  by_cases hc : s' (Sum.inr 0) = 0 ∧ s' (Sum.inr 1) = 0
  · simp only [hc, and_self, ↓reduceIte]
    rw [junctionFaulty_eq, OutCirc.towerOut_eq, junctionState_pauli_conj_input, h2, h3]
    congr 3 <;> simp only [Symp.x_apply, Symp.z_apply, Symp.comap_apply_inl,
      Symp.comap_apply_inr] <;> ring
  · simp only [hc, ↓reduceIte, Matrix.mul_zero, Matrix.zero_mul]

end Delivered

end FTQCLean.Tower
