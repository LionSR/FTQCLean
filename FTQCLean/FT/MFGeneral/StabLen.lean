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
* The qubits of the circuit are the logical qubits of the blocks, so a `CNOT` gate acts on two
  blocks or on two logical qubits of one block.

## Main statements

* `gB`, `length_cg_le`, `length_mg_le`, `length_ecL_le`: bounds of the numbers of locations.
* `prg`: the gadget of a location.
* `length_prg_le`, `prg_ok`, `prg_prepT`, `prg_unique`, `prg_pauli`: its properties.
* `mem_prg_pauli`, `exists_mem_prg_pauli`: the gadget of a Pauli operator consists of Pauli
  locations and acts on every qubit of the block.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 12.2.3, 12.4, 13.3, 13.4.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open Pauli HilbertStrip SteaneCh Wire

section Lengths

variable {ι κ Λ N lam V Bc : Type} [Fintype ι] [DecidableEq ι] [Fintype Λ] [DecidableEq Λ]
  [Fintype N] [DecidableEq N] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  (F : S.Frame lam κ) [Fintype κ] [DecidableEq κ] {t : ℕ}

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

variable (w : ((Fin 2 × N) × ι) ⊕ ((Fin 2 × N) × ι) ⊕ Unit ↪ V) (x₀ : (Fin 2 × N) × ι)
  (n : N × lam)

/-- **The number of locations of the error correction.** -/
theorem length_ecL_le : (ecL (Bc := Bc) F w t x₀).length ≤ gB ι κ N t := by
  have h := length_ecL_le' (Bc := Bc) (t := t) F w x₀
  rw [gB]
  omega

/-- The number of locations of a rotation. -/
theorem length_rot_le {Pl : List (Option Bc × Pauli (N × lam))} (hPl : Pl.length ≤ 1) (l : ℕ) :
    (rot F w t x₀ n Pl l).length ≤
      3 * lmB t (Fintype.card ((Fin 2 × N) × ι)) (Fintype.card ((Fin 2 × N) × κ) + 1) +
        Fintype.card ((Fin 2 × N) × ι) := by
  have h1 := length_lm_le F w t x₀ (Lc := one Bc (eb 1 (aZ n))) (by simp [one]) l
  have h2 := length_lm_le F w t x₀ (Lc := mid n Pl) (by simpa [mid, up] using hPl)
    (rl₁ (Bc := Bc) F w t x₀ n l)
  have h3 := length_lm_le F w t x₀ (Lc := one Bc (eb 1 (aX n))) (by simp [one])
    (rl₂ F w t x₀ n Pl l)
  rw [rot, List.length_append, List.length_append, List.length_append, length_pau]
  omega

/-- **The number of locations of at most three rotations.** -/
theorem length_cg_le {Pls : List (List (Option Bc × Pauli (N × lam)))} (hPls : Pls.length ≤ 3)
    (hPl : ∀ Pl ∈ Pls, Pl.length ≤ 1) (C : (ℕ → F2) → (Bc → F2) → Pauli (N × lam)) :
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
  have h := length_lm_le F w t x₀ (Lc := one Bc (eb 0 (aZ n))) (by simp [one]) l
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
    simpa [one] using iL_le (lop F (Fin 2 × N) (eb 0 (aX n)))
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

variable {ι κ lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  {S : StabCode ι} (F : S.Frame lam κ) [Fintype κ] [DecidableEq κ] (t : ℕ) (i₀ : ι)
  {U : Type} (u₀ : U) {B Q Bc : Type} (g : Q → B × lam)

/-- The wires of a gadget on one block. -/
def w₁ (b : B) : ((Fin 2 × Unit) × ι) ⊕ ((Fin 2 × Unit) × ι) ⊕ Unit ↪ B × LA ι U :=
  wB ⟨fun _ => b, fun _ _ _ => rfl⟩ ((), u₀)

/-- Two different blocks. -/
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
def phP {N : Type} [Fintype N] [DecidableEq N] (n : N) (c : Option Bc) (j : ZMod 4) :
    List (List (Option Bc × Pauli N)) :=
  if j.val % 2 = 1 then [[(c, nZ n)]] else []

/-- The rotations of the `CNOT` gate. -/
def cnP (Bc : Type) {N : Type} [Fintype N] [DecidableEq N] (n m : N) :
    List (List (Option Bc × Pauli N)) :=
  [one Bc (GenPauli.scalar 2 * zx n m), one Bc (aX m), one Bc (aZ n)]

/-- The rotations of the Hadamard gate. -/
def hdP (Bc : Type) {N : Type} [Fintype N] [DecidableEq N] (n : N) :
    List (List (Option Bc × Pauli N)) :=
  [one Bc (nZ n), one Bc (nX n), one Bc (nZ n)]

/-- The Pauli operator of the power `S^j` of the phase gate. -/
def phC (j : ZMod 4) : F2 := if j.val / 2 = 1 then 1 else 0

open Classical in
/-- **The gadget of a location** of a circuit on the logical qubits of the blocks of a stabilizer
code (Gottesman, Sections 12.2.3, 13.3, 13.4): the qubit `a` of the circuit is the logical qubit
`(g a).2` of the block `(g a).1`, and `u₀` is the ancilla of the parity checks. The gadget of a
Pauli operator applies the identity to the ancillas, so that it acts on every qubit. -/
noncomputable def prg : MLoc Q Bc → List (MLoc (B × LA ι U) Bc)
  | .idle _ => []
  | .cnot a b => if h : (g a).1 = (g b).1 then
      if (g a).2 = (g b).2 then [] else
        cg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) (cnP Bc ((), (g a).2) ((), (g b).2))
          fun _ _ => 1
      else cg F (wB (e₂ h) (0, u₀)) t ((0, 0), i₀) (0, (g a).2) (cnP Bc (0, (g a).2) (1, (g b).2))
        fun _ _ => 1
  | .had a => cg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) (hdP Bc ((), (g a).2))
      fun _ _ => 1
  | .prep0 a => pz F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) 0
  | .prepT a => mg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) Bc
  | .phase a j => cg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) (phP ((), (g a).2) none j)
      fun _ _ => pw (aZ ((), (g a).2)) (phC j)
  | .cphase c a j => cg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2)
      (phP ((), (g a).2) (some c) j) fun _ θ => pw (aZ ((), (g a).2)) (θ c * phC j)
  | .meas a => mz F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) 0
  | .pauli a f g' => cg F (w₁ u₀ (g a).1) t ((0, ()), i₀) ((), (g a).2) [] (fun r θ =>
      GenPauli.ofX (Pi.single ((), (g a).2) (f r θ)) *
        GenPauli.ofZ (Pi.single ((), (g a).2) (g' r θ))) ++ anT (w₁ u₀ (g a).1)

/-- The rotations of a phase gate. -/
theorem phP_le {N : Type} [Fintype N] [DecidableEq N] (n : N) (c : Option Bc) (j : ZMod 4) :
    (phP n c j).length ≤ 3 ∧ ∀ Pl ∈ phP n c j, Pl.length ≤ 1 := by
  unfold phP
  split_ifs <;> simp

/-- **The number of locations of a gadget.** -/
theorem length_prg_le (k : MLoc Q Bc) :
    (prg F t i₀ u₀ g k).length ≤ gB ι κ Unit t + gB ι κ (Fin 2) t := by
  have h1 : ∀ m : ℕ, m ≤ gB ι κ Unit t → m ≤ gB ι κ Unit t + gB ι κ (Fin 2) t :=
    fun m hm => hm.trans (Nat.le_add_right _ _)
  cases k with
  | idle a => exact Nat.zero_le _
  | cnot a b =>
    rw [prg]
    split_ifs with h h'
    · exact Nat.zero_le _
    · exact h1 _ (length_cg_le F _ _ _ (by simp [cnP]) (by simp [cnP, one]) _)
    · exact (length_cg_le F _ _ _ (by simp [cnP]) (by simp [cnP, one]) _).trans
        (Nat.le_add_left _ _)
  | had a => exact h1 _ (length_cg_le F _ _ _ (by simp [hdP]) (by simp [hdP, one]) _)
  | prep0 a => exact h1 _ (length_pz_le F _ _ _ _)
  | prepT a => exact h1 _ (length_mg_le F _ _ _)
  | phase a j => exact h1 _ (length_cg_le F _ _ _ (phP_le _ _ j).1 (phP_le _ _ j).2 _)
  | cphase c a j => exact h1 _ (length_cg_le F _ _ _ (phP_le _ _ j).1 (phP_le _ _ j).2 _)
  | meas a => exact h1 _ (length_mz_le F _ _ _ _)
  | pauli a f g =>
    refine h1 _ ?_
    rw [prg, List.length_append, cg, forE, List.nil_append, length_pau, length_anT, gB]
    omega

/-- The gadgets of the locations that prepare no magic state. -/
theorem nice_prg {k : MLoc Q Bc} (hk : ∀ b, k ≠ .prepT b) : Nice (prg F t i₀ u₀ g k) := by
  cases k with
  | idle a => exact fun _ h => absurd h List.not_mem_nil
  | cnot a b =>
    rw [prg]
    split_ifs with h h'
    · exact fun _ h => absurd h List.not_mem_nil
    · exact nice_cg F _ _ _ _ _ _
    · exact nice_cg F _ _ _ _ _ _
  | had a => exact nice_cg F _ _ _ _ _ _
  | prep0 a => exact nice_pz F _ _ _ _ _
  | prepT a => exact absurd rfl (hk a)
  | phase a j => exact nice_cg F _ _ _ _ _ _
  | cphase c a j => exact nice_cg F _ _ _ _ _ _
  | meas a => exact nice_mz F _ _ _ _ _
  | pauli a f g => exact (nice_cg F _ _ _ _ _ _).append (nice_anT _)

/-- **The locations of the gadgets are well formed.** -/
theorem prg_ok (k : MLoc Q Bc) : ∀ m ∈ prg F t i₀ u₀ g k, m.Ok := by
  classical
  by_cases hk : ∀ b, k ≠ .prepT b
  · exact fun m hm => (nice_prg F t i₀ u₀ g hk m hm).1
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
theorem prg_prepT (k : MLoc Q Bc) (hk : ∀ b, k ≠ .prepT b) (a : B × LA ι U) :
    .prepT a ∉ prg F t i₀ u₀ g k := fun h => (nice_prg F t i₀ u₀ g hk _ h).2 a rfl

/-- **The gadget of a magic state prepares one magic state.** -/
theorem prg_unique (b : Q) (i j : ℕ) (a a' : B × LA ι U)
    (hi : (prg (Bc := Bc) F t i₀ u₀ g (.prepT b))[i]? = some (.prepT a))
    (hj : (prg (Bc := Bc) F t i₀ u₀ g (.prepT b))[j]? = some (.prepT a')) : i = j := by
  classical
  have key : ∀ (i : ℕ) (a : B × LA ι U), (prg (Bc := Bc) F t i₀ u₀ g (.prepT b))[i]? = some
    (.prepT a) →
      i = (mg₁ F (w₁ u₀ (g b).1) t ((0, ()), i₀) ((), (g b).2) Bc).length := by
    intro i a hi
    rw [prg, mg_eq] at hi
    rcases lt_trichotomy i
      (mg₁ F (w₁ u₀ (g b).1) t ((0, ()), i₀) ((), (g b).2) Bc).length with h | h | h
    · rw [List.getElem?_append_left h] at hi
      exact absurd rfl ((nice_mg₁ F _ _ _ _ _ (List.mem_of_getElem? hi)).2 a)
    · exact h
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
      rw [List.getElem?_append_right (by omega), add_assoc, Nat.add_sub_cancel_left,
        List.getElem?_cons_succ] at hi
      exact absurd rfl ((nice_mg₂ F _ _ _ _ _ (List.mem_of_getElem? hi)).2 a)
  rw [key i a hi, key j a' hj]

/-- **The gadget of a Pauli operator measures nothing.** -/
theorem prg_pauli (b : Q) (f f' : (ℕ → F2) → (Bc → F2) → F2) :
    ∀ m ∈ prg F t i₀ u₀ g (.pauli b f f'), m.isMeas = false := by
  intro m hm
  rw [prg, cg, forE, List.nil_append] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
    rfl
  · rcases (mem_anT _).1 hm with rfl | ⟨x, rfl⟩ <;> rfl

/-- **The gadget of a Pauli operator consists of Pauli locations**, which apply the identity if the
operator is the identity. -/
theorem mem_prg_pauli {b : Q} {f f' : (ℕ → F2) → (Bc → F2) → F2} {m : MLoc (B × LA ι U) Bc}
    (hm : m ∈ prg F t i₀ u₀ g (.pauli b f f')) : ∃ v h h', m = .pauli v h h' ∧
      ∀ r θ, f r θ = 0 → f' r θ = 0 → h r θ = 0 ∧ h' r θ = 0 := by
  rw [prg, cg, forE, List.nil_append] at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨x, -, rfl⟩ := List.mem_map.1 hm
    refine ⟨_, _, _, rfl, fun r θ h1 h2 => ?_⟩
    have h3 : lop F (Fin 2 × Unit) (eb 0 (GenPauli.ofX (Pi.single ((), (g b).2) (f r θ)) *
        GenPauli.ofZ (Pi.single ((), (g b).2) (f' r θ)))) = 1 := by
      rw [h1, h2, Pi.single_zero, GenPauli.ofX_zero, GenPauli.ofZ_zero, mul_one,
        map_one, map_one]
    beta_reduce
    rw [h3]
    exact ⟨rfl, rfl⟩
  · rcases (mem_anT _).1 hm with rfl | ⟨x, rfl⟩ <;> exact ⟨_, _, _, rfl, fun _ _ _ _ => ⟨rfl, rfl⟩⟩

/-- **The gadget of a Pauli operator acts on every qubit of the block** apart from the ancillas
`U` other than `u₀`. -/
theorem exists_mem_prg_pauli (b : Q) (f f' : (ℕ → F2) → (Bc → F2) → F2) {v : LA ι U}
    (hv : ∀ u, v = .inr (.inr u) → u = u₀) :
    ∃ h h', .pauli ((g b).1, v) h h' ∈ prg F t i₀ u₀ g (.pauli b f f') := by
  rw [prg, cg, forE, List.nil_append]
  rcases v with ⟨j, i⟩ | ⟨j, i⟩ | u
  · exact ⟨_, _, List.mem_append_left _ (List.mem_map_of_mem (mem_sites ((j, ()), i)))⟩
  · exact ⟨_, _, List.mem_append_right _ ((mem_anT _).2 (.inr ⟨((j, ()), i), rfl⟩))⟩
  · obtain rfl := hv u rfl
    exact ⟨_, _, List.mem_append_right _ ((mem_anT _).2 (.inl rfl))⟩

end Prg

end StabKit

end HilbertMB
