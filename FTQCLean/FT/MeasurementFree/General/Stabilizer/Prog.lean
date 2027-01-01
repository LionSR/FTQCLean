/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Outcome
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Magic
import FTQCLean.FT.MeasurementFree.General.Stabilizer.Layout
import FTQCLean.FT.MeasurementFree.General.Measured.Gadgets
/-!
# The programs of the gadgets of a stabilizer code (Sections 12.2, 12.4, 13.3, 13.4)

Gottesman, Sections 12.2.3, 12.4, 13.3 and 13.4. For a stabilizer code with one logical qubit this
file lists the programs of the gadgets of all elementary locations and of the error correction.
They consist of cat states, controlled Pauli operators, one-qubit measurements and Pauli
operators.

## Main statements

* `prg`: the programs of the gadgets; `ecL`: the program of the error correction.
* `Nice`, `nice_cg`, `nice_mz`, `nice_pz`, `nice_ecL`: the locations are well formed, and no magic
  state is prepared; `magic_split`: the only magic state of the gadget of a magic state.
* `gB`, `length_prg_le`: a bound of the number of locations.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 12.4, 13.3, 13.4.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

/-- **The locations are well formed and prepare no magic state.** -/
def Nice {A Bc : Type} (P : List (MLoc A Bc)) : Prop := ∀ m ∈ P, m.Ok ∧ ∀ a, m ≠ .prepT a

/-- One program after another. -/
theorem Nice.append {A Bc : Type} {P Q : List (MLoc A Bc)} (hP : Nice P) (hQ : Nice Q) :
    Nice (P ++ Q) := fun m hm => (List.mem_append.1 hm).elim (hP m) (hQ m)

/-- Programs of a list. -/
theorem nice_forE {A Bc K : Type} {P : K → ℕ → List (MLoc A Bc)} {ks : List K}
    (h : ∀ k ∈ ks, ∀ l, Nice (P k l)) (l : ℕ) : Nice (forE P ks l) := fun m hm => by
  obtain ⟨k, hk, l', h'⟩ := mem_forE hm
  exact h k hk l' m h'

/-- Rounds of a program. -/
theorem nice_rds {A Bc : Type} {R : ℕ → List (MLoc A Bc)} (h : ∀ l, Nice (R l)) (n N l : ℕ) :
    Nice (rds R n N l) := fun m hm => by
  obtain ⟨l', h'⟩ := mem_rds hm
  exact h l' m h'

section Cat

variable {D V Bc : Type} [DecidableEq D] [Fintype D] (w : D ⊕ D ⊕ Unit ↪ V)

omit [Fintype D] [DecidableEq D] in
/-- The controlled Pauli operators. -/
theorem nice_items (is : List (Item D Bc)) : Nice (is.flatMap (Item.prog w)) := by
  have hph : ∀ (a : V) (j : ZMod 4) (e : Option Bc), (phG a j e).Ok ∧ ∀ a', phG a j e ≠ .prepT a' :=
    fun a j e => by cases e <;> exact ⟨trivial, fun _ h => nomatch h⟩
  intro m hm
  obtain ⟨⟨e, x, k⟩, -, hi⟩ := List.mem_flatMap.1 hm
  have hc : (MLoc.cnot (cW w x) (dW w x) : MLoc V Bc).Ok ∧
      ∀ a', (MLoc.cnot (cW w x) (dW w x) : MLoc V Bc) ≠ .prepT a' :=
    ⟨cW_ne_dW w x x, fun _ h => nomatch h⟩
  have hh : (MLoc.had (dW w x) : MLoc V Bc).Ok ∧
      ∀ a', (MLoc.had (dW w x) : MLoc V Bc) ≠ .prepT a' := ⟨trivial, fun _ h => nomatch h⟩
  rcases k with _ | _ | j <;>
    simp only [Item.prog, czG, List.mem_cons, List.cons_append, List.nil_append,
      List.not_mem_nil, or_false] at hi
  · rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      first | exact hh | exact hc | exact hph _ _ _
  · rcases hi with rfl | rfl | rfl | rfl | rfl <;> first | exact hc | exact hph _ _ _
  · subst hi
    exact hph _ _ _

omit [DecidableEq D] in
/-- The measurement of the cat qubits. -/
theorem nice_ro (l : ℕ) : Nice (ro (Bc := Bc) w l) := nice_forE (fun x _ l => by
  intro m hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl <;> exact ⟨trivial, fun _ h => nomatch h⟩) l

omit [DecidableEq D] in
/-- Pauli operators. -/
theorem nice_pau (d : D ↪ V) (C : (ℕ → F2) → (Bc → F2) → Pauli D) : Nice (pau d C) := by
  intro m hm
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
  exact ⟨trivial, fun _ h => nomatch h⟩

omit [DecidableEq D] in
/-- The identity on the ancillas. -/
theorem nice_anT : Nice (anT (Bc := Bc) w) := by
  intro m hm
  rcases (mem_anT w).1 hm with rfl | ⟨x, rfl⟩ <;> exact ⟨trivial, fun _ h => nomatch h⟩

/-- The measurement of a Pauli operator with a cat state. -/
theorem nice_cm (t : ℕ) (x₀ : D) (en : List (Option Bc × Pauli D)) (l : ℕ) :
    Nice (cm w t x₀ en l) := by
  refine Nice.append (Nice.append ?_ (Nice.append (nice_rds (fun l => nice_forE
    (fun x _ l => ?_) l) _ _ _) ?_)) ((nice_items w _).append (nice_ro w _))
  · intro m hm
    rcases List.mem_append.1 hm with h | h <;> obtain ⟨x, -, rfl⟩ := List.mem_map.1 h <;>
      exact ⟨trivial, fun _ h => nomatch h⟩
  · intro m hm
    simp only [chk, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl | rfl
    · exact ⟨trivial, fun _ h => nomatch h⟩
    · exact ⟨cW_ne_qW w _, fun _ h => nomatch h⟩
    · exact ⟨cW_ne_qW w _, fun _ h => nomatch h⟩
    · exact ⟨trivial, fun _ h => nomatch h⟩
  · intro m hm
    obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
    exact ⟨trivial, fun _ h => nomatch h⟩

end Cat

section Logical

variable {ι κ Λ N lam V Bc : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [Fintype N] [DecidableEq N] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  (F : S.Frame lam κ) [Fintype κ]

/-- The measurement of a logical operator. -/
theorem nice_lm (w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V) (t : ℕ) (x₀ : Λ × ι)
    (Lc : List (Option Bc × Pauli (Λ × lam))) (l : ℕ) : Nice (lm F w t x₀ Lc l) :=
  nice_rds (fun l => nice_forE (fun _ _ l => nice_cm w t x₀ _ l) l) _ _ _

variable [DecidableEq κ]

/-- The error correction. -/
theorem nice_ecL (w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V) (t : ℕ) (x₀ : Λ × ι) :
    Nice (ecL (Bc := Bc) F w t x₀) := (nice_lm F w t x₀ _ _).append (nice_pau _ _)

variable (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V) (t : ℕ) (x₀ : (Fin 2 × N) × ι)
  (n : N × lam)

/-- Sequences of rotations. -/
theorem nice_cg (Pls : List (List (Option Bc × Pauli (N × lam))))
    (C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)) : Nice (cg F w t x₀ n Pls C) :=
  (nice_forE (fun _ _ _ => (nice_lm F w t x₀ _ _).append ((nice_lm F w t x₀ _ _).append
    ((nice_lm F w t x₀ _ _).append (nice_pau _ _)))) 0).append (nice_pau _ _)

omit [DecidableEq κ] in
/-- The measurement of `Z`. -/
theorem nice_mz (l : ℕ) : Nice (mz (Bc := Bc) F w t x₀ n l) := nice_lm F w t x₀ _ _

/-- The preparation of `|0⟩`. -/
theorem nice_pz (l : ℕ) : Nice (pz (Bc := Bc) F w t x₀ n l) :=
  (nice_mz F w t x₀ n l).append (nice_pau _ _)

/-- **The gadget of a magic state**: error correction, the preparation of `|0⟩`, and the
preparation of the magic state (Gottesman, Section 13.4). -/
noncomputable def mg (Bc : Type) : List (MLoc V Bc) :=
  ecL F w t x₀ ++ (pz F w t x₀ n (ecL (Bc := Bc) F w t x₀).length ++
    tg F w x₀ n ((ecL (Bc := Bc) F w t x₀).length +
      (pz (Bc := Bc) F w t x₀ n (ecL (Bc := Bc) F w t x₀).length).length))

/-- The number of the first location of the preparation of the magic state. -/
noncomputable def mgl (Bc : Type) : ℕ :=
  (ecL (Bc := Bc) F w t x₀).length +
    (pz (Bc := Bc) F w t x₀ n (ecL (Bc := Bc) F w t x₀).length).length

/-- The locations before the preparation of the magic state. -/
noncomputable def mg₁ (Bc : Type) : List (MLoc V Bc) :=
  ecL F w t x₀ ++ (pz F w t x₀ n (ecL (Bc := Bc) F w t x₀).length ++
    (Fintype.univList ((Fin 2 × N) × ι)).map fun x => .prep0 (cW w x))

/-- The locations after the preparation of the magic state. -/
noncomputable def mg₂ (Bc : Type) : List (MLoc V Bc) :=
  ((Fintype.univList ((Fin 2 × N) × ι)).filter fun x => x ≠ x₀).map (fun x => .cnot (cW w x₀)
      (cW w x)) ++
    (cx F w x₀ n Bc ++ (ro w (ml F w x₀ n (mgl F w t x₀ n Bc) Bc) ++
      pau (dW w) fun r _ => lop F (Fin 2 × N)
        (eb 0 (pw (aZ n) (tV F w x₀ n (mgl F w t x₀ n Bc) Bc r)))))

/-- **The gadget of a magic state prepares one magic state.** -/
theorem mg_eq : mg F w t x₀ n Bc = mg₁ F w t x₀ n Bc ++ .prepT (cW w x₀) :: mg₂ F w t x₀ n Bc := by
  rw [mg, tg, fan, mg₁, mg₂]
  simp only [List.append_assoc, List.cons_append]
  rfl

/-- The locations before the preparation of the magic state. -/
theorem nice_mg₁ : Nice (mg₁ F w t x₀ n Bc) := by
  refine (nice_ecL F w t x₀).append ((nice_pz F w t x₀ n _).append fun m hm => ?_)
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
  exact ⟨trivial, fun _ h => nomatch h⟩

/-- The locations after the preparation of the magic state. -/
theorem nice_mg₂ : Nice (mg₂ F w t x₀ n Bc) := by
  refine Nice.append (fun m hm => ?_) ((nice_items w _).append
    ((nice_ro w _).append (nice_pau _ _)))
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hm
  have hx' : x ≠ x₀ := by simpa using (List.mem_filter.1 hx).2
  exact ⟨fun h => hx' ((cW w).injective h).symm, fun _ h => nomatch h⟩

end Logical

end StabKit

end HilbertMB
