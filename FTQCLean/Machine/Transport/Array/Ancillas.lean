/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Array.Layers
import FTQCLean.FT.ExRec.Hilbert.Steane.TInjection

/-!
# Ancilla preparation and basis change on the physical wires

The physical Hadamard layer is the tensor product over precisely the X-check ancillas.
Its rows give both boundary maps in the CSS extraction circuit, for arbitrary input states.
-/

open Matrix Finset ConstantOverheadCSS PauliFrame PauliFrame.ECCircuit

namespace AtomArray.Transport

variable {A : Type} [Fintype A] [DecidableEq A]

theorem zeroOp_hadamards {qs : List A} (hd : qs.Nodup) :
    zeroOp (hadamards qs) = piKron (fun i : A ↦ if i ∈ qs then Qubit.hadamard else 1) := by
  induction qs with
  | nil =>
    simp only [hadamards, List.map_nil, zeroOp_nil, List.not_mem_nil, ite_false]
    exact piKron_one.symm
  | cons i qs ih =>
    obtain ⟨hi, hd⟩ := List.nodup_cons.mp hd
    change zeroOp (.gate (.H i) :: hadamards qs) = _
    rw [zeroOp_gate, ih hd, CliffordGate.toMatrix, Clifford.hadamard, Qubit.onSite, piKron_mul]
    congr 1
    funext j
    by_cases hj : j = i
    · simp [hj, hi]
    · simp [hj]

theorem zeroOp_hadamards_mul_self {qs : List A} (hd : qs.Nodup) :
    zeroOp (hadamards qs) * zeroOp (hadamards qs) = 1 := by
  have hh : Qubit.hadamard * Qubit.hadamard = 1 := by
    have h := Clifford.hadamard_mul_self ()
    rw [Clifford.hadamard, Qubit.onSite_mul, ← Qubit.onSite_one ()] at h
    ext i j
    simpa [Qubit.onSite_apply] using
      congrArg (fun M : Matrix (Unit → F2) (Unit → F2) ℂ ↦ M (fun _ ↦ i) (fun _ ↦ j)) h
  rw [zeroOp_hadamards hd, piKron_mul]
  convert (piKron_one (X := fun _ : A ↦ F2)) using 2
  funext i
  split <;> simp [hh]

variable {Q X Z : Type}

/-- A basis string with its data, X ancilla and Z ancilla coordinates displayed. -/
abbrev wires (d : Q → F2) (a : X → F2) (b : Z → F2) : Wire Q X Z → F2 :=
  Sum.elim d (Sum.elim a b)

theorem wires_cases (s : Wire Q X Z → F2) : ∃ d a b, s = wires d a b := by
  refine ⟨fun q ↦ s (.inl q), fun i ↦ s (.inr (.inl i)), fun j ↦ s (.inr (.inr j)), ?_⟩
  funext i
  rcases i with i | i | i <;> rfl

theorem wires_inj {d d' : Q → F2} {a a' : X → F2} {b b' : Z → F2} :
    wires d a b = wires d' a' b' ↔ d = d' ∧ a = a' ∧ b = b' := by
  constructor
  · intro h
    exact ⟨funext fun q ↦ congrFun h (.inl q), funext fun i ↦ congrFun h (.inr (.inl i)),
      funext fun j ↦ congrFun h (.inr (.inr j))⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

theorem fill_data (d : Q → F2) (s : Wire Q X Z → F2) :
    fill .inl s d = wires d (fun i ↦ s (.inr (.inl i))) (fun j ↦ s (.inr (.inr j))) := by
  funext i
  rcases i with i | i
  · exact (Function.Embedding.inl (α := Q) (β := X ⊕ Z)).injective.extend_apply d s i
  · rw [fill, Function.extend_apply' _ _ _ (by simp)]
    cases i <;> rfl

variable [Fintype X]

/-- The sites of all X-check ancillas, in an arbitrary fixed order. -/
noncomputable def xSites (Q X Z : Type) [Fintype X] : List (Wire Q X Z) :=
  (univ : Finset X).toList.map (fun i ↦ .inr (.inl i))

theorem xSites_nodup : (xSites Q X Z).Nodup :=
  (nodup_toList _).map (fun _ _ h ↦ Sum.inl.inj (Sum.inr.inj h))

private theorem prod_hadamard (a a' : X → F2) :
    (∏ i, Qubit.hadamard (a i) (a' i)) = hadRow a a' := by
  have h (x y : F2) : Qubit.hadamard x y = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (x * y) := by
    rcases F2.eq_zero_or_eq_one x with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one y with rfl | rfl <;>
      simp [Qubit.hadamard, sgn_one, show (1 : F2).val = 1 from rfl]
  simp only [h, prod_mul_distrib, prod_const, card_univ, hadRow, dotProduct,
    TInjection.sgn_sum]

variable [Fintype Q] [Fintype Z] [DecidableEq Q] [DecidableEq X] [DecidableEq Z]

private theorem xSites_entry (d d' : Q → F2) (a a' : X → F2) (b b' : Z → F2) :
    zeroOp (hadamards (xSites Q X Z)) (wires d a b) (wires d' a' b') =
      if d = d' ∧ b = b' then hadRow a a' else 0 := by
  rw [zeroOp_hadamards xSites_nodup, piKron_apply, Fintype.prod_sum_type,
    Fintype.prod_sum_type]
  have hp {I : Type} [Fintype I] [DecidableEq I] (x y : I → F2) :
      (∏ i, (1 : Matrix F2 F2 ℂ) (x i) (y i)) = if x = y then (1 : ℂ) else 0 := by
    change (piKron (fun _ : I ↦ (1 : Matrix F2 F2 ℂ))) x y = _
    rw [piKron_one, Matrix.one_apply]
  by_cases hd : d = d' <;> by_cases hb : b = b' <;>
    simp [xSites, wires, prod_hadamard, hp, hd, hb]

/-- The terminal basis change gives the exact X measurement amplitude of every record. -/
theorem xSites_measure (Ψ : (Wire Q X Z → F2) → ℂ) (d : Q → F2) (a : X → F2) (b : Z → F2) :
    (zeroOp (hadamards (xSites Q X Z)) *ᵥ Ψ) (wires d a b) = measure a b Ψ d := by
  symm
  refine Fintype.sum_of_injective (fun y ↦ wires d y b)
    (fun _ _ h ↦ (wires_inj.mp h).2.1) _ _ ?_ ?_
  · intro s hs
    obtain ⟨d', a', b', rfl⟩ := wires_cases s
    have h : ¬(d = d' ∧ b = b') := by
      rintro ⟨rfl, rfl⟩
      exact hs ⟨a', rfl⟩
    simp only [xSites_entry, h, ite_false, zero_mul]
  · intro y
    simp only [xSites_entry, and_self, ite_true]

omit [DecidableEq X] [DecidableEq Z] in
/-- Computational ancillas have the indicated string on both blocks. -/
theorem init_data (ψ : (Q → F2) → ℂ) (m : X ⊕ Z → F2) (d : Q → F2) (a : X → F2) (b : Z → F2) :
    (initAncilla .inl (Sum.elim 0 m) *ᵥ ψ) (wires d a b) =
      if a = (fun i ↦ m (.inl i)) ∧ b = (fun j ↦ m (.inr j)) then ψ d else 0 := by
  simp [mulVec, dotProduct, initAncilla, fill_data, Matrix.one_apply, wires_inj, ite_mul, ite_and]

theorem xSites_initial (ψ : (Q → F2) → ℂ) (m : X ⊕ Z → F2) (d : Q → F2)
    (a : X → F2) (b : Z → F2) :
    (zeroOp (hadamards (xSites Q X Z)) *ᵥ (initAncilla .inl (Sum.elim 0 m) *ᵥ ψ)) (wires d a b) =
      hadRow a (fun i ↦ m (.inl i)) * if b = (fun j ↦ m (.inr j)) then ψ d else 0 := by
  rw [xSites_measure]
  change (∑ y, hadRow a y * ((initAncilla .inl (Sum.elim 0 m) *ᵥ ψ) (wires d y b))) = _
  simp [init_data, ite_and, mul_ite]

theorem zero_wires (Q X Z : Type) :
    (0 : Wire Q X Z → F2) = Sum.elim (0 : Q → F2) (0 : X ⊕ Z → F2) := by
  ext (_ | _) <;> rfl

/-- The initial basis change on zero ancillas prepares the state used in the CSS proof. -/
theorem xSites_prepare (ψ : (Q → F2) → ℂ) :
    zeroOp (hadamards (xSites Q X Z)) *ᵥ (initAncilla .inl 0 *ᵥ ψ) = prepare ψ := by
  funext s
  obtain ⟨d, a, b, rfl⟩ := wires_cases s
  rw [zero_wires Q X Z, xSites_initial]
  change (hadRow a 0 * if b = 0 then ψ d else 0) =
    hadRow 0 a * if b = 0 then ψ d else 0
  simp [hadRow]

end AtomArray.Transport
