/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFGeneral.StabProg
/-!
# The gadgets of the locations of a circuit for a stabilizer code (Sections 12.2, 13.3, 13.4)

Gottesman, Sections 12.2.3, 12.4, 13.3 and 13.4. This file bounds the numbers of locations of the
programs, and lists the gadget of every elementary location of a circuit.

* The Hadamard gate, the powers of the phase gate and the `CNOT` gate are products of rotations
  `1 + i P` by logical Pauli operators, each done by three measurements with an ancilla block.
* Preparation and measurement are measurements of the logical `Z`.
* The magic state is prepared by a controlled logical `X`.

## Main statements

* `gB`, `length_cg_le`, `length_mg_le`, `length_ecL_le`: bounds of the numbers of locations.
* `prg`: the gadget of a location.
* `length_prg_le`, `prg_ok`, `prg_prepT`, `prg_unique`, `prg_pauli`: its properties.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 12.4, 13.3, 13.4.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

section Lengths

variable {ι κ Λ N V Bc : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [Fintype N] [DecidableEq N] {S : StabCode ι} (F : S.Frame Unit κ) [Fintype κ] [DecidableEq κ]
  {t : ℕ}

/-- **A bound of the numbers of locations of the gadgets** on the data `N`. -/
def gB (ι κ N : Type) [Fintype ι] [Fintype κ] [Fintype N] (t : ℕ) : ℕ :=
  9 * lmB t (Fintype.card ((Fin 2 × N) × ι)) (Fintype.card ((Fin 2 × N) × κ) + 1) +
    19 * Fintype.card ((Fin 2 × N) × ι) + 2

omit [Fintype N] [DecidableEq N] in
/-- The number of locations of a Pauli operator. -/
theorem length_pau {D : Type} [Fintype D] (d : D ↪ V) (C : (ℕ → F2) → (Bc → F2) → Pauli D) :
    (pau d C).length = Fintype.card D := by
  rw [pau, List.length_map, length_sites]

/-- The number of locations of the error correction. -/
theorem length_ecL_le' (w : (Λ × ι) ⊕ (Λ × ι) ⊕ Unit ↪ V) (x₀ : Λ × ι) :
    (ecL (Bc := Bc) F w t x₀).length ≤
      lmB t (Fintype.card (Λ × ι)) (Fintype.card (Λ × κ) + 1) + Fintype.card (Λ × ι) := by
  rw [ecL, List.length_append, length_pau]
  exact Nat.add_le_add_right (length_lm_le F w t x₀ (by simp) 0) _

variable (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V) (x₀ : (Fin 2 × N) × ι) (n : N)

/-- **The number of locations of the error correction.** -/
theorem length_ecL_le : (ecL (Bc := Bc) F w t x₀).length ≤ gB ι κ N t := by
  have h := length_ecL_le' (Bc := Bc) (t := t) F w x₀
  rw [gB]
  omega

/-- The number of locations of a rotation. -/
theorem length_rot_le {Pl : List (Option Bc × Pauli N)} (hPl : Pl.length ≤ 1) (l : ℕ) :
    (rot F w t x₀ n Pl l).length ≤
      3 * lmB t (Fintype.card ((Fin 2 × N) × ι)) (Fintype.card ((Fin 2 × N) × κ) + 1) +
        Fintype.card ((Fin 2 × N) × ι) := by
  have h1 := length_lm_le F w t x₀ (Lc := one Bc (embedBlock 1 (aZ n))) (by simp [one]) l
  have h2 := length_lm_le F w t x₀ (Lc := mid n Pl) (by simpa [mid, up] using hPl)
    (rl₁ (Bc := Bc) F w t x₀ n l)
  have h3 := length_lm_le F w t x₀ (Lc := one Bc (embedBlock 1 (aX n))) (by simp [one])
    (rl₂ F w t x₀ n Pl l)
  rw [rot, List.length_append, List.length_append, List.length_append, length_pau]
  omega

/-- **The number of locations of at most three rotations.** -/
theorem length_cg_le {Pls : List (List (Option Bc × Pauli N))} (hPls : Pls.length ≤ 3)
    (hPl : ∀ Pl ∈ Pls, Pl.length ≤ 1) (C : (ℕ → F2) → (Bc → F2) → Pauli N) :
    (cg F w t x₀ n Pls C).length ≤ gB ι κ N t := by
  have h := length_forE_le (P := rot F w t x₀ n) (ks := Pls)
    (fun Pl h l => length_rot_le (t := t) F w x₀ n (hPl Pl h) l) 0
  rw [cg, List.length_append, length_pau, gB]
  have h2 := Nat.mul_le_mul_right (3 * lmB t (Fintype.card ((Fin 2 × N) × ι))
    (Fintype.card ((Fin 2 × N) × κ) + 1) + Fintype.card ((Fin 2 × N) × ι)) hPls
  omega

omit [DecidableEq κ] in
/-- **The number of locations of the measurement of `Z`.** -/
theorem length_mz_le (l : ℕ) : (mz (Bc := Bc) F w t x₀ n l).length ≤ gB ι κ N t := by
  have h := length_lm_le F w t x₀ (Lc := one Bc (embedBlock 0 (aZ n))) (by simp [one]) l
  rw [mz, gB]
  omega

/-- The number of locations of the preparation of `|0⟩`. -/
theorem length_pz_le' (l : ℕ) : (pz (Bc := Bc) F w t x₀ n l).length ≤
    lmB t (Fintype.card ((Fin 2 × N) × ι)) (Fintype.card ((Fin 2 × N) × κ) + 1) +
      Fintype.card ((Fin 2 × N) × ι) := by
  rw [pz, List.length_append, length_pau]
  exact Nat.add_le_add_right (length_lm_le F w t x₀ (by simp [one]) l) _

/-- **The number of locations of the preparation of `|0⟩`.** -/
theorem length_pz_le (l : ℕ) : (pz (Bc := Bc) F w t x₀ n l).length ≤ gB ι κ N t := by
  have h := length_pz_le' (Bc := Bc) (t := t) F w x₀ n l
  rw [gB]
  omega

omit [Fintype κ] [DecidableEq κ] in
/-- The number of locations of the preparation of the magic state. -/
theorem length_tg_le (l : ℕ) :
    (tg (Bc := Bc) F w x₀ n l).length ≤ 17 * Fintype.card ((Fin 2 × N) × ι) + 2 := by
  have h1 : (cx F w x₀ n Bc).length ≤ 12 * Fintype.card ((Fin 2 × N) × ι) + 1 := by
    rw [cx, length_items]
    simpa [one] using iL_le (F.toLogicalFrame.encodeTop (embedBlock (0 : Fin 2) (aX n)))
  have h2 : ((sites ((Fin 2 × N) × ι)).filter fun x => x ≠ x₀).length ≤
      Fintype.card ((Fin 2 × N) × ι) := (List.length_filter_le _ _).trans length_sites.le
  have h3 : (ro (Bc := Bc) w (ml F w x₀ n l Bc)).length = Fintype.card ((Fin 2 × N) × ι) * 2 := by
    rw [ro, length_ro_aux, length_sites]
  rw [tg, fan]
  simp only [List.length_append, List.length_cons, List.length_map, length_sites, length_pau, h3]
  omega

/-- **The number of locations of the gadget of a magic state.** -/
theorem length_mg_le : (mg F w t x₀ n Bc).length ≤ gB ι κ N t := by
  have h1 := length_ecL_le' (Bc := Bc) (t := t) F w x₀
  have h2 := length_pz_le' (Bc := Bc) (t := t) F w x₀ n (ecL (Bc := Bc) F w t x₀).length
  have h3 := length_tg_le (Bc := Bc) F w x₀ n ((ecL (Bc := Bc) F w t x₀).length +
    (pz (Bc := Bc) F w t x₀ n (ecL (Bc := Bc) F w t x₀).length).length)
  rw [mg, List.length_append, List.length_append, gB]
  omega

end Lengths

/-! ### The gadgets -/

section Prg

variable {ι κ : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} (F : S.Frame Unit κ)
  [Fintype κ] [DecidableEq κ] (t : ℕ) (i₀ : ι) {B Bc : Type}

/-- The wires of a gadget on one logical qubit. -/
def w₁ (b : B) : ((Fin 2 × Unit) × ι) ⊕ ((Fin 2 × Unit) × ι) ⊕ Unit ↪ B × LA ι :=
  wB ⟨fun _ => b, fun _ _ _ => rfl⟩ ()

/-- Two different logical qubits. -/
def e₂ {a b : B} (h : a ≠ b) : Fin 2 ↪ B where
  toFun := ![a, b]
  inj' x y hxy := by
    fin_cases x <;> fin_cases y
    · rfl
    · exact absurd hxy h
    · exact absurd hxy.symm h
    · rfl

/-- The rotations of the power `S^j` of the phase gate, under the condition `c` if there is
one. -/
def phP (c : Option Bc) (j : ZMod 4) : List (List (Option Bc × Pauli Unit)) :=
  if j.val % 2 = 1 then [[(c, nZ ())]] else []

/-- The Pauli operator of the power `S^j` of the phase gate. -/
def phC (j : ZMod 4) : F2 := if j.val / 2 = 1 then 1 else 0

open Classical in
/-- **The gadget of a location** of a circuit for a stabilizer code with one logical qubit
(Gottesman, Sections 12.2.3, 13.3, 13.4). -/
noncomputable def prg : MLoc B Bc → List (MLoc (B × LA ι) Bc)
  | .idle _ => []
  | .cnot a b => if h : a = b then [] else
      cg F (wB (e₂ h) 0) t ((0, 0), i₀) 0 [one Bc (GenPauli.scalar 2 * zx 0 1), one Bc (aX 1),
        one Bc (aZ 0)] fun _ _ => 1
  | .had a => cg F (w₁ a) t ((0, ()), i₀) () [one Bc (nZ ()), one Bc (nX ()), one Bc (nZ ())]
      fun _ _ => 1
  | .prep0 a => pz F (w₁ a) t ((0, ()), i₀) () 0
  | .prepT a => mg F (w₁ a) t ((0, ()), i₀) () Bc
  | .phase a j => cg F (w₁ a) t ((0, ()), i₀) () (phP none j) fun _ _ => pw (aZ ()) (phC j)
  | .cphase c a j => cg F (w₁ a) t ((0, ()), i₀) () (phP (some c) j) fun _ θ =>
      pw (aZ ()) (θ c * phC j)
  | .meas a => mz F (w₁ a) t ((0, ()), i₀) () 0
  | .pauli a f g => cg F (w₁ a) t ((0, ()), i₀) () [] fun r θ =>
      GenPauli.ofX (Pi.single () (f r θ)) * GenPauli.ofZ (Pi.single () (g r θ))

omit [DecidableEq κ] in
/-- The rotations of a phase gate. -/
theorem phP_le (c : Option Bc) (j : ZMod 4) :
    (phP c j).length ≤ 3 ∧ ∀ Pl ∈ phP c j, Pl.length ≤ 1 := by
  unfold phP
  split_ifs <;> simp

/-- **The number of locations of a gadget.** -/
theorem length_prg_le (k : MLoc B Bc) :
    (prg F t i₀ k).length ≤ gB ι κ Unit t + gB ι κ (Fin 2) t := by
  have h1 : ∀ m : ℕ, m ≤ gB ι κ Unit t → m ≤ gB ι κ Unit t + gB ι κ (Fin 2) t :=
    fun m hm => hm.trans (Nat.le_add_right _ _)
  cases k with
  | idle a => exact Nat.zero_le _
  | cnot a b =>
    rw [prg]
    split_ifs with h
    · exact Nat.zero_le _
    · exact (length_cg_le F _ _ _ (by simp) (by simp [one]) _).trans (Nat.le_add_left _ _)
  | had a => exact h1 _ (length_cg_le F _ _ _ (by simp) (by simp [one]) _)
  | prep0 a => exact h1 _ (length_pz_le F _ _ _ _)
  | prepT a => exact h1 _ (length_mg_le F _ _ _)
  | phase a j => exact h1 _ (length_cg_le F _ _ _ (phP_le _ j).1 (phP_le _ j).2 _)
  | cphase c a j => exact h1 _ (length_cg_le F _ _ _ (phP_le _ j).1 (phP_le _ j).2 _)
  | meas a => exact h1 _ (length_mz_le F _ _ _ _)
  | pauli a f g => exact h1 _ (length_cg_le F _ _ _ (by simp) (by simp) _)

/-- The gadgets of the locations that prepare no magic state. -/
theorem nice_prg {k : MLoc B Bc} (hk : ∀ b, k ≠ .prepT b) : Nice (prg F t i₀ k) := by
  cases k with
  | idle a => exact fun _ h => absurd h List.not_mem_nil
  | cnot a b =>
    rw [prg]
    split_ifs with h
    · exact fun _ h => absurd h List.not_mem_nil
    · exact nice_cg F _ _ _ _ _ _
  | had a => exact nice_cg F _ _ _ _ _ _
  | prep0 a => exact nice_pz F _ _ _ _ _
  | prepT a => exact absurd rfl (hk a)
  | phase a j => exact nice_cg F _ _ _ _ _ _
  | cphase c a j => exact nice_cg F _ _ _ _ _ _
  | meas a => exact nice_mz F _ _ _ _ _
  | pauli a f g => exact nice_cg F _ _ _ _ _ _

/-- **The locations of the gadgets are well formed.** -/
theorem prg_ok (k : MLoc B Bc) : ∀ m ∈ prg F t i₀ k, m.Ok := by
  classical
  by_cases hk : ∀ b, k ≠ .prepT b
  · exact fun m hm => (nice_prg F t i₀ hk m hm).1
  · obtain ⟨b, hb⟩ := not_forall_not.1 hk
    subst hb
    intro m hm
    rw [prg, mg_eq] at hm
    rcases List.mem_append.1 hm with h | h
    · exact (nice_mg₁ F _ _ _ _ m h).1
    · rcases List.mem_cons.1 h with rfl | h
      · trivial
      · exact (nice_mg₂ F _ _ _ _ m h).1

/-- **Only the gadget of a magic state prepares a magic state.** -/
theorem prg_prepT (k : MLoc B Bc) (hk : ∀ b, k ≠ .prepT b) (a : B × LA ι) :
    .prepT a ∉ prg F t i₀ k := fun h => (nice_prg F t i₀ hk _ h).2 a rfl

/-- **The gadget of a magic state prepares one magic state.** -/
theorem prg_unique (b : B) (i j : ℕ) (a a' : B × LA ι)
    (hi : (prg (Bc := Bc) F t i₀ (.prepT b))[i]? = some (.prepT a))
    (hj : (prg (Bc := Bc) F t i₀ (.prepT b))[j]? = some (.prepT a')) : i = j := by
  classical
  have key : ∀ (i : ℕ) (a : B × LA ι), (prg (Bc := Bc) F t i₀ (.prepT b))[i]? = some (.prepT a) →
      i = (mg₁ F (w₁ b) t ((0, ()), i₀) () Bc).length := by
    intro i a hi
    rw [prg, mg_eq] at hi
    rcases lt_trichotomy i (mg₁ F (w₁ b) t ((0, ()), i₀) () Bc).length with h | h | h
    · rw [List.getElem?_append_left h] at hi
      exact absurd rfl ((nice_mg₁ F _ _ _ _ _ (List.mem_of_getElem? hi)).2 a)
    · exact h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [List.getElem?_append_right (by omega), add_assoc, Nat.add_sub_cancel_left,
        List.getElem?_cons_succ] at hi
      exact absurd rfl ((nice_mg₂ F _ _ _ _ _ (List.mem_of_getElem? hi)).2 a)
  rw [key i a hi, key j a' hj]

/-- **The gadget of a Pauli operator measures nothing.** -/
theorem prg_pauli (b : B) (f g : (ℕ → F2) → (Bc → F2) → F2) :
    ∀ m ∈ prg F t i₀ (.pauli b f g), m.isMeas = false := by
  intro m hm
  rw [prg, cg, forE, List.nil_append] at hm
  obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
  rfl

end Prg

end StabKit

end HilbertMB
