/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Extraction
import FTQCLean.FT.Gadget.ECGadgets

/-!
# The circuit-level memory: fault mechanisms, measurement labels and input states

For a schedule `S` (`FT/CircuitMemory/Extraction.lean`) this file defines

* the fault mechanisms `Mech` of the circuit-level memory: an arbitrary single-qubit Pauli on every
  data qubit at the start of every round (`idle`), an arbitrary two-qubit Pauli after every `CNOT`
  slot (`xg`, `zg`), an arbitrary Pauli on every fresh ancilla (`prepX`, `prepZ`), and a readout
  flip of every `Z`-ancilla measurement (`roZ`) and every final data readout (`roF`)
  (Fowler–Mariantoni–Martinis–Cleland `1208.0928`, Section IV);
* the labels `MLabel` of the `Z`-type measurements;
* the `X`-stabilizer space `inputCX A` of an input state whose data are in a stabilizer state with
  `X`-stabilizer space `A`.

## Main results

* `CSSExtraction.card_mech`: the number of fault mechanisms.
* `CSSExtraction.code_xs_lt_code_zs_iff`, `CSSExtraction.code_xs_lt_code_zm_iff`: the `X`-check
  gates of a round precede the `Z`-check gates and readouts of the same and later rounds.
-/

open Matrix FlatCircuit

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ}

/-! ### Measurement labels -/

/-- The `Z`-type measurements: the ancilla of `Z`-check `b` in round `r`, and the final readout of
data qubit `q`. -/
abbrev MLabel (V : Type) (S : Sched V) (T : ℕ) : Type := (Fin (T + 1) × Fin S.nZ) ⊕ V

/-- The slot of a `Z`-type measurement. -/
def MLabel.slot : MLabel V S T → Slot V S T
  | Sum.inl (r, b) => Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b)))
  | Sum.inr q => Sum.inr q

/-- The measured qubit of a `Z`-type measurement. -/
def MLabel.qubit : MLabel V S T → Qb V S T
  | Sum.inl (r, b) => zb r b
  | Sum.inr q => dq q

theorem MLabel.slot_injective : Function.Injective (MLabel.slot : MLabel V S T → Slot V S T) := by
  rintro (⟨r, b⟩ | q) (⟨r', b'⟩ | q') h <;> simp_all [MLabel.slot]

variable [DecidableEq V] [Fintype V]

/-! ### The fault model -/

/-- The fault mechanisms of the circuit-level `Z`-memory. -/
inductive Mech (V : Type) (nX nZ W T : ℕ) where
  /-- A single-qubit Pauli `τ` on data qubit `q` at the start of round `r`. -/
  | idle (r : Fin (T + 1)) (q : V) (τ : SinglePauliType)
  /-- A two-qubit Pauli `τa ⊗ τq` after slot `k` of `X`-check `a` in round `r`. -/
  | xg (r : Fin (T + 1)) (a : Fin nX) (k : Fin W) (τa τq : Option SinglePauliType)
  /-- A two-qubit Pauli `τq ⊗ τb` after slot `k` of `Z`-check `b` in round `r`. -/
  | zg (r : Fin (T + 1)) (b : Fin nZ) (k : Fin W) (τq τb : Option SinglePauliType)
  /-- A single-qubit Pauli `τ` on the fresh ancilla of `X`-check `a` of round `r`. -/
  | prepX (r : Fin (T + 1)) (a : Fin nX) (τ : SinglePauliType)
  /-- A single-qubit Pauli `τ` on the fresh ancilla of `Z`-check `b` of round `r`. -/
  | prepZ (r : Fin (T + 1)) (b : Fin nZ) (τ : SinglePauliType)
  /-- A readout flip of the ancilla measurement of `Z`-check `b` in round `r`. -/
  | roZ (r : Fin (T + 1)) (b : Fin nZ)
  /-- A readout flip of the final readout of data qubit `q`. -/
  | roF (q : V)
  deriving DecidableEq

/-- The fault mechanisms as a sum type. -/
abbrev MechSum (V : Type) (nX nZ W T : ℕ) : Type :=
  (Fin (T + 1) × V × SinglePauliType) ⊕
  (Fin (T + 1) × Fin nX × Fin W × Option SinglePauliType × Option SinglePauliType) ⊕
  (Fin (T + 1) × Fin nZ × Fin W × Option SinglePauliType × Option SinglePauliType) ⊕
  (Fin (T + 1) × Fin nX × SinglePauliType) ⊕ (Fin (T + 1) × Fin nZ × SinglePauliType) ⊕
  (Fin (T + 1) × Fin nZ) ⊕ V

/-- The fault mechanisms are the sum type `MechSum`. -/
def Mech.equivSum {V : Type} {nX nZ W T : ℕ} : Mech V nX nZ W T ≃ MechSum V nX nZ W T where
  toFun
    | .idle r q τ => Sum.inl (r, q, τ)
    | .xg r a k τa τq => Sum.inr (Sum.inl (r, a, k, τa, τq))
    | .zg r b k τq τb => Sum.inr (Sum.inr (Sum.inl (r, b, k, τq, τb)))
    | .prepX r a τ => Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, a, τ))))
    | .prepZ r b τ => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, τ)))))
    | .roZ r b => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b))))))
    | .roF q => Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q)))))
  invFun
    | Sum.inl (r, q, τ) => .idle r q τ
    | Sum.inr (Sum.inl (r, a, k, τa, τq)) => .xg r a k τa τq
    | Sum.inr (Sum.inr (Sum.inl (r, b, k, τq, τb))) => .zg r b k τq τb
    | Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, a, τ)))) => .prepX r a τ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b, τ))))) => .prepZ r b τ
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (r, b)))))) => .roZ r b
    | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))) => .roF q
  left_inv μ := by cases μ <;> rfl
  right_inv x := by
    rcases x with ⟨_, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _, _, _⟩ | ⟨_, _, _⟩ | ⟨_, _, _⟩ |
      ⟨_, _⟩ | _ <;> rfl

noncomputable instance {V : Type} [Fintype V] {nX nZ W T : ℕ} :
    Fintype (Mech V nX nZ W T) :=
  Fintype.ofEquiv _ Mech.equivSum.symm

/-- The Pauli operator of an optional single-qubit Pauli type. -/
def optP (o : Option SinglePauliType) (j : Qb V S T) : Pauli (Qb V S T) :=
  match o with
  | none => 1
  | some τ => τ.toPauli j

/-- The `X` bit of a single-qubit Pauli type. -/
def xBit : SinglePauliType → F2
  | .X => 1
  | .Z => 0
  | .Y => 1

/-- The `X` bit of an optional single-qubit Pauli type. -/
def oxBit : Option SinglePauliType → F2
  | none => 0
  | some τ => xBit τ

theorem toPauli_x_dotProduct (τ : SinglePauliType) (j : Qb V S T) (w : Qb V S T → F2) :
    (τ.toPauli j).x ⬝ᵥ w = xBit τ * w j := by
  cases τ <;> simp [SinglePauliType.toPauli, xBit, GenPauli.X_def, GenPauli.Z_def, Pauli.Y,
    GenPauli.ofX, GenPauli.ofZ, single_dotProduct]

theorem optP_x_dotProduct (o : Option SinglePauliType) (j : Qb V S T) (w : Qb V S T → F2) :
    (optP o j).x ⬝ᵥ w = oxBit o * w j := by
  cases o with
  | none => simp [optP, oxBit]
  | some τ => exact toPauli_x_dotProduct τ j w

omit [DecidableEq V] in
theorem le_code_fin_of_le {s : ℕ} (hs : s ≤ (T + 1) * S.K) (q : V) :
    s ≤ code (Sum.inr q : Slot V S T) := by
  rw [code_fin]; omega

omit [DecidableEq V] in
/-- The number of fault mechanisms of the `(T + 1)`-round memory circuit. -/
theorem card_mech : Fintype.card (Mech V S.nX S.nZ S.W T) =
    (T + 1) * (3 * Fintype.card V + 16 * S.W * S.nX + 16 * S.W * S.nZ + 3 * S.nX + 4 * S.nZ) +
      Fintype.card V := by
  have h3 : Fintype.card SinglePauliType = 3 := by decide
  rw [Fintype.card_congr Mech.equivSum]
  simp only [MechSum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_option,
    h3]
  ring

/-! ### The order of the measurements and the gates -/

omit [Fintype V] in
theorem single_qubit_xa (ℓ : MLabel V S T) (r : Fin (T + 1)) (a : Fin S.nX) :
    (Pi.single ℓ.qubit 1 : Qb V S T → F2) (xa r a) = 0 := by
  rcases ℓ with ⟨r', b'⟩ | q <;> simp [MLabel.qubit]

omit [DecidableEq V] in
theorem code_xs_lt_code_xm (r : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W) :
    code (Sum.inl (r, Sum.inl (a, k)) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inl a))) : Slot V S T) := by
  have := off_xs_lt (S := S) a k
  simp only [code_round, off_xm] at this ⊢
  omega

omit [DecidableEq V] in
theorem code_zs_lt_code_zm (r : Fin (T + 1)) (b : Fin S.nZ) (k : Fin S.W) :
    code (Sum.inl (r, Sum.inr (Sum.inl (b, k))) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S T) := by
  have := off_zs_lt (S := S) b k
  simp only [code_round, off_zm] at this ⊢
  omega

omit [DecidableEq V] in
/-- An `X`-slot of round `r'` precedes a `Z`-slot of round `r` iff `r' ≤ r`. -/
theorem code_xs_lt_code_zs_iff (r r' : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W)
    (b : Fin S.nZ) (k' : Fin S.W) :
    code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inl (b, k'))) : Slot V S T) ↔ r' ≤ r := by
  have h1 := off_xs_lt (S := S) a k
  have h2 := off_zs_lt (S := S) b k'
  simp only [code_round]
  rw [lt_iff_of_off (off_lt _) (off_lt _), Fin.le_iff_val_le_val]
  simp only [off_zs] at h2 ⊢
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩

omit [DecidableEq V] in
/-- An `X`-slot of round `r'` precedes the readout of a `Z`-check of round `r` iff `r' ≤ r`. -/
theorem code_xs_lt_code_zm_iff (r r' : Fin (T + 1)) (a : Fin S.nX) (k : Fin S.W)
    (b : Fin S.nZ) :
    code (Sum.inl (r', Sum.inl (a, k)) : Slot V S T) <
      code (Sum.inl (r, Sum.inr (Sum.inr (Sum.inr b))) : Slot V S T) ↔ r' ≤ r := by
  have h1 := off_xs_lt (S := S) a k
  simp only [code_round]
  rw [lt_iff_of_off (off_lt _) (off_lt _), Fin.le_iff_val_le_val]
  simp only [off_zm]
  constructor
  · rintro (h | ⟨h, -⟩)
    · exact h.le
    · exact h.le
  · intro h
    rcases Nat.lt_or_eq_of_le h with h | h
    · exact Or.inl h
    · exact Or.inr ⟨h, by omega⟩

/-! ### The input state -/

/-- The `X`-stabilizer space of the input state: data in `A`, `Z`-check ancillas trivial (and
`X`-check ancillas arbitrary). -/
def inputCX (A : LinearCode F2 V) : LinearCode F2 (Qb V S T) where
  carrier := {x | (fun q => x (dq q)) ∈ A ∧ ∀ r b, x (zb r b) = 0}
  add_mem' := by
    rintro x y ⟨hx, hx'⟩ ⟨hy, hy'⟩
    exact ⟨A.add_mem hx hy, fun r b => by simp [hx' r b, hy' r b]⟩
  zero_mem' := ⟨A.zero_mem, fun _ _ => rfl⟩
  smul_mem' := by
    rintro c x ⟨hx, hx'⟩
    exact ⟨A.smul_mem c hx, fun r b => by simp [hx' r b]⟩

omit [DecidableEq V] in
theorem dotProduct_qb (x y : Qb V S T → F2) :
    x ⬝ᵥ y = (∑ q, x (dq q) * y (dq q)) + ((∑ r, ∑ a, x (xa r a) * y (xa r a)) +
      ∑ r, ∑ b, x (zb r b) * y (zb r b)) := by
  simp only [dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type]

end CSSExtraction
