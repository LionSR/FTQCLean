/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.MemoryModel

/-!
# The circuits of Clifford + `T` words are covered by the translation, and their size

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3.2 (the `π/8`
gadget), 13.4 (the 15-qubit distillation) and 14.7.5 (the count of locations).

The circuit with feed-forward of a Clifford + `T` word with `r` rounds of distillation
(`FProg.wordCirc`) prepares and measures in the `Z` basis only, has Hadamard gates at fixed
locations, and chooses on the record only phase gates: it satisfies `FProg.Plain`. Its program
has at most `56 · 15 ^ r k + 7 m + 3` locations for a word of `k` gates on `m` qubits.

## Main statements

* `FProg.plain_circ`, `plain_ccirc`, `fac_excl_depth`, `plain_comp`, `plain_wordCirc`.
* `FProg.card_Q_depth`, `FProg.length_bodyKs_le`, `FProg.length_uProg_le`.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

namespace FProg

open CSSTower MTower MInj DistillTower MagicRealize CDist

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The circuit of a word with one `π/8` gadget per `T` gate is covered by the translation. -/
theorem plain_circ (g : Fin k → RGate ι) : Plain (circ g) where
  basis _ := rfl
  had _ _ := rfl
  excl κ l h := by
    rcases l with ⟨i, j⟩ | q
    · change ((g i).isHad && j == 0) = true at h
      change (j == 2 && (g i).ff (κ (.inl (i, 1)))) = false
      obtain rfl : j = 0 := by simpa using (Bool.and_eq_true _ _).mp h |>.2
      rfl
    · rfl

/-- A circuit covered by the translation stays covered after a prefix in the `Z` basis. -/
theorem plain_withPre {A : FCircuit Out} (E : Pre A.C.Q) (hE : ∀ l, E.basis l = false)
    (hA : Plain A) : Plain (withPre A E) where
  basis
    | .inl l => hE l
    | .inr l => hA.basis l
  had
    | _, .inl _ => rfl
    | κ, .inr l => hA.had (κ ∘ Sum.inr) l
  excl
    | _, .inl _, _ => rfl
    | κ, .inr l, h => hA.excl (κ ∘ Sum.inr) l h

/-- A circuit covered by the translation stays covered after input waits. -/
theorem plain_withWaits {R : Type} [Fintype R] [DecidableEq R] {A : FCircuit Out}
    (ι' : R → A.C.Q) (hA : Plain A) : Plain (withWaits A ι') :=
  plain_withPre (waitPre ι') (fun _ => rfl) hA

/-- The circuit of a word preceded by its preparations and input waits is covered by the
translation. -/
theorem plain_ccirc (g : Fin k → RGate ι) : Plain (ccirc g) :=
  plain_withWaits (A := pcirc g) _
    (plain_withPre (A := circ g) (prepPre (pQ g)) (fun _ => rfl) (plain_circ g))

/-- In the gadget of a round of distillation a location with the Hadamard flag has no phase
flag. -/
theorem phF_of_hadF (κ : DistillCircuit.DL → Bool) (d : DistillCircuit.DL)
    (h : DistillCircuit.hadF d = true) : DistillCircuit.phF κ d = false := by
  cases d <;> first | rfl | exact absurd h Bool.false_ne_true

/-- In the factory of `r` rounds a location with the Hadamard flag has no phase flag. -/
theorem fac_excl_depth (r : ℕ) (κ : (Fac.depth r).L → Bool) (l : (Fac.depth r).L)
    (h : (Fac.depth r).had l = true) : (Fac.depth r).ph κ l = false := by
  induction r with
  | zero => exact l.elim
  | succ r ih =>
    rcases l with ⟨p, l⟩ | d
    · exact ih _ l h
    · exact phF_of_hadF (fun d => κ (.inr d)) d h

/-- The composite of a consumer covered by the translation with factories whose Hadamard flags
exclude the phase flags is covered by the translation. -/
theorem plain_comp (A : FCircuit Out) (M : MagicIn A Rm) (F : Fac) (hA : Plain A)
    (hF : ∀ κ l, F.had l = true → F.ph κ l = false) : Plain (comp A M F) where
  basis
    | .inl _ => rfl
    | .inr l => hA.basis l
  had
    | _, .inl _ => rfl
    | κ, .inr l => hA.had (κ ∘ Sum.inr) l
  excl
    | _, .inl rl, h => hF _ rl.2 h
    | κ, .inr l, h => hA.excl (κ ∘ Sum.inr) l h

/-- **The circuit of a Clifford + `T` word with `r` rounds of distillation is covered by the
translation.** -/
theorem plain_wordCirc (gl : List (RGate ι)) (r : ℕ) : Plain (wordCirc gl r) :=
  plain_comp _ _ _ (plain_ccirc gl.get) (fac_excl_depth r)

/-- The number of qubits of the program. -/
theorem card_UQ (A : FCircuit Out) :
    Fintype.card (UQ A) = Fintype.card A.C.Q + Fintype.card A.C.L + 1 := by
  rw [Fintype.card_sum, Fintype.card_option, add_assoc]

/-- A location of the circuit gives at most two locations of the program. -/
theorem length_trOp_le (A : FCircuit Out) (x : A.C.L × Op A.C.Q) : (trOp A x).length ≤ 2 := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => simp [trOp]
  | cnot a b h => simp [trOp]
  | meas q => simp [trOp]
  | wait q =>
    simp only [trOp]
    split_ifs <;> simp

/-- The body of the program has at most two locations per location of the circuit. -/
theorem length_bodyKs_le (A : FCircuit Out) : (bodyKs A).length ≤ 2 * Fintype.card A.C.L := by
  have hp : A.C.prog.length ≤ Fintype.card A.C.L := by
    simpa using A.C.nodup.length_le_card
  rw [bodyKs, List.length_flatMap]
  calc (A.C.prog.map fun x => (trOp A x).length).sum ≤ A.C.prog.length * 2 := by
        simpa using List.sum_le_length_nsmul (A.C.prog.map fun x => (trOp A x).length) 2
          fun n hn => by
            obtain ⟨x, -, rfl⟩ := List.mem_map.mp hn
            exact length_trOp_le A x
    _ ≤ 2 * Fintype.card A.C.L := by rw [mul_comm]; exact Nat.mul_le_mul_left 2 hp

/-- The qubits of the gadget of a round of distillation over the qubits `R` of its inputs. -/
def dqEquiv (R : Type) :
    DistillCircuit.DQ R ≃ ({x : Fin 4 → ZMod 2 // x ≠ 0} ⊕ {x : Fin 4 → ZMod 2 // x ≠ 0}) ⊕
      (Fin 5 ⊕ R) where
  toFun
    | .code p => .inl (.inl p)
    | .mag p => .inl (.inr p)
    | .info i => .inr (.inl i)
    | .env r => .inr (.inr r)
  invFun
    | .inl (.inl p) => .code p
    | .inl (.inr p) => .mag p
    | .inr (.inl i) => .info i
    | .inr (.inr r) => .env r
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with (p | p) | (i | r) <;> rfl

/-- The gadget of a round of distillation has `35` qubits besides those of its inputs. -/
theorem card_DQ (R : Type) [Fintype R] :
    Fintype.card (DistillCircuit.DQ R) = 35 + Fintype.card R := by
  rw [Fintype.card_congr (dqEquiv R)]
  simp only [Fintype.card_sum, Fintype.card_fin, QRM15.card]
  omega

/-- The factory of `r` rounds has `(7 · 15 ^ r - 5) / 2` qubits. -/
theorem card_Q_depth (r : ℕ) : 2 * Fintype.card (Fac.depth r).Q + 5 = 7 * 15 ^ r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    have e : Fintype.card (Fac.depth (r + 1)).Q = 35 + 15 * Fintype.card (Fac.depth r).Q := by
      change Fintype.card
        (DistillCircuit.DQ ({x : Fin 4 → ZMod 2 // x ≠ 0} × (Fac.depth r).Q)) = _
      rw [card_DQ, Fintype.card_prod, QRM15.card]
    rw [e, pow_succ]
    omega

/-- **The size of the program of a word** of `k` gates on `m` qubits with `r` rounds of
distillation, idle locations included. -/
def locU (r k m : ℕ) : ℕ := 56 * 15 ^ r * k + 7 * m + 3

/-- **The program of a Clifford + `T` word has at most `56 · 15 ^ r k + 7 m + 3` locations**
(Gottesman, Section 14.7.5 at the logical level), `k` the length of the word and `m` the size of
the register. -/
theorem length_uProg_le (gl : List (RGate ι)) (r : ℕ) :
    (progKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2 ≤
      locU r gl.length (Fintype.card ι) := by
  have hb := length_bodyKs_le (wordCirc gl r)
  have hQ : Fintype.card (wordCirc gl r).C.Q = Fintype.card ι + gl.length +
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).Q := by
    change Fintype.card ((ι ⊕ Fin gl.length) ⊕ (TIdx gl.get × (Fac.depth r).Q)) = _
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have hL : Fintype.card (wordCirc gl r).C.L =
      Fintype.card (TIdx gl.get) * Fintype.card (Fac.depth r).L +
        (4 * gl.length + 2 * Fintype.card ι) := by
    change Fintype.card ((TIdx gl.get × (Fac.depth r).L) ⊕ (ccirc gl.get).C.L) = _
    rw [Fintype.card_sum, Fintype.card_prod, card_ccirc_L]
  have ht := card_TIdx_le gl.get
  have h1 := card_Q_depth r
  have h2 := card_L_depth r
  have hx : 1 ≤ 15 ^ r := Nat.one_le_pow _ _ (by norm_num)
  rw [progKs, List.length_append, length_resetKs, card_UQ, locU]
  rw [hL] at hb
  rw [hQ, hL]
  nlinarith [Nat.mul_le_mul hx ht]

end FProg

end MemTower

end HilbertMB
