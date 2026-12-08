/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.Tracked
import FTQCLean.FT.Tower.Steane.LogicalEnc
import FTQCLean.FT.Tower.Reflect.Cert
import FTQCLean.FT.Tower.Tableau.Gadgets

/-!
# Initial tableaus of the fragments of the Steane code

The inputs of the fragments of the Steane gadgets at frame `0`, in the Choi picture with one
reference qubit per block, are indicators of kernels (`Reflect.vec_encLoc_eq_kerInd`): every
ancilla is `0`, every block satisfies the three checks of the Hamming code, and the parity of
every block equals its reference qubit; for a preparation every qubit is `0`. The initial
tableaus are the stabilizers of these indicators, written as bit masks; that they fix the inputs
is a finite check (`Reflect.indCheck`).

The qubits of a fragment and its reference qubits are numbered by `Steane.NG` (gate fragments:
the numbers of `Steane.numG`, then the reference qubits from `7 · arity + 14`) and `Steane.NE`
(error correction: the numbers of `Steane.numE`, then the reference qubit `42`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 3.2 and
Section 12.3 (the stabilizer of the Steane code).

## Main definitions

* `FTQCLean.Tower.Steane.S0m`, `FTQCLean.Tower.Steane.ecS0m`: the initial tableaus as masks.

## Main statements

* `FTQCLean.Tower.Steane.fixes_S0m`, `FTQCLean.Tower.Steane.fixes_S0m_prep`,
  `FTQCLean.Tower.Steane.fixes_ecS0m`: the initial tableaus fix the inputs.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Numberings -/

theorem numG_lt (k : Kind) (q : Fin k.arity × Fin 7 ⊕ Fin 14) :
    (numG k).ι q < 7 * k.arity + 14 := by
  rcases q with ⟨j, b⟩ | a
  · have := j.isLt
    have := b.isLt
    change 7 * j.val + b.val < _
    omega
  · have := a.isLt
    change 7 * k.arity + a.val < _
    omega

/-- The numbering of the qubits and the reference qubits of the gate fragment of a kind. -/
def NG (k : Kind) : Num ((Fin k.arity × Fin 7 ⊕ Fin 14) ⊕ Fin k.arity) :=
  Num.sum (numG k) (Num.fin k.arity k.arity_pos) (7 * k.arity + 14) (numG_lt k)

/-- The numbering of the qubits and the reference qubit of error correction. -/
def NE : Num ((Fin 7 ⊕ Fin 35) ⊕ Unit) :=
  Num.sum numE Num.unit 42 fun q => by
    rcases q with b | a
    · exact lt_of_lt_of_le b.isLt (by norm_num)
    · change 7 + a.val < 42
      have := a.isLt
      omega

/-- The numbers of the gate fragment of a kind. -/
def gpos (k : Kind) : List ℕ := List.range (8 * k.arity + 14)

/-- The numbers of error correction. -/
def epos : List ℕ := List.range 43

theorem enum_NG (k : Kind) : Enum (NG k) (gpos k) := by
  cases k <;> exact enum_range _ _ (by decide) (by decide)

theorem enum_NE : Enum NE epos := enum_range _ _ (by decide) (by decide)

/-! ### The inputs as indicators -/

/-- The checks of the Steane code: the rows of the Hamming matrix. -/
def stChecks : List (List (Fin 7)) := [[0, 2, 4, 6], [0, 1, 4, 5], [0, 1, 2, 3]]

/-- The logical operator of the Steane code: all seven qubits. -/
def stLg : List (Fin 7) := [0, 1, 2, 3, 4, 5, 6]

theorem steaneV_eq_ite (y : Fin 7 → F2) (w : F2) : steaneV y w =
    if (∀ ch ∈ stChecks, (ch.map y).sum = 0) ∧ (stLg.map y).sum + w = 0 then c8 else 0 := by
  unfold steaneV
  refine if_congr ?_ rfl rfl
  revert y w
  decide +kernel

/-- The checks of a fresh block: every qubit. -/
def frChecks : List (List (Fin 7)) := (List.finRange 7).map ([·])

theorem freshEnc_eq_ite (y : Fin 7 → F2) (w : F2) : freshEnc (Fin 7) y w =
    if (∀ ch ∈ frChecks, (ch.map y).sum = 0) ∧ (([] : List (Fin 7)).map y).sum + w = 0 then 1
      else 0 := by
  unfold freshEnc
  refine if_congr ?_ rfl rfl
  revert y w
  decide +kernel

theorem steaneEnc_zero : steaneEnc 0 = steaneV := by
  have h : (GenPauli.ofSymp (0 : Symp (Fin 7) F2) : Pauli (Fin 7)) = 1 := by
    ext <;> simp
  rw [steaneEnc, h, map_one, Matrix.one_mul]

/-- The checks of the input of the gate fragment of a kind. -/
def HG (k : Kind) : List ℕ :=
  encH (NG k) (fun j (b : Fin 7) => .inl (j, b)) Sum.inr stChecks stLg (List.finRange 14)
    (List.finRange k.arity)

/-- The checks of the fresh input of a preparation. -/
def HF (k : Kind) : List ℕ :=
  encH (NG k) (fun j (b : Fin 7) => .inl (j, b)) Sum.inr frChecks [] (List.finRange 14)
    (List.finRange k.arity)

/-- The checks of the input of error correction. -/
def HE : List ℕ :=
  encH NE (fun (_ : Unit) (b : Fin 7) => .inl b) Sum.inr stChecks stLg (List.finRange 35) [()]

theorem vec_gIn (k : Kind) :
    Tableau.vec (encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0)) =
      kerInd (NG k) (HG k) (c8 ^ k.arity) := by
  rw [steaneEnc_zero]
  have h := vec_encLoc_eq_kerInd (NG k) (fun j (b : Fin 7) => .inl (j, b)) Sum.inr steaneV
    stChecks stLg c8 steaneV_eq_ite (List.finRange 14) (List.mem_finRange)
    (List.finRange k.arity) (List.mem_finRange)
  rw [Fintype.card_fin] at h
  exact h

theorem vec_gFresh (k : Kind) :
    Tableau.vec (encLoc (steane.gateBlk k) Sum.inr (fun _ => freshEnc steane.B)) =
      kerInd (NG k) (HF k) 1 := by
  have h := vec_encLoc_eq_kerInd (NG k) (fun j (b : Fin 7) => .inl (j, b)) Sum.inr
    (freshEnc (Fin 7)) frChecks [] 1 freshEnc_eq_ite (List.finRange 14) (List.mem_finRange)
    (List.finRange k.arity) (List.mem_finRange)
  rw [one_pow] at h
  exact h

theorem vec_eIn :
    Tableau.vec (encLoc steane.ecBlk Sum.inr (fun _ => steaneEnc 0)) = kerInd NE HE c8 := by
  rw [steaneEnc_zero]
  have h := vec_encLoc_eq_kerInd NE (fun (_ : Unit) (b : Fin 7) => .inl b) Sum.inr steaneV
    stChecks stLg c8 steaneV_eq_ite (List.finRange 35) (List.mem_finRange) [()]
    (fun _ => List.mem_singleton_self _)
  rw [Fintype.card_unit, pow_one] at h
  exact h

/-! ### The initial tableaus -/

/-- The stabilizer of one encoded block with qubits from `b` and reference qubit `r`: the three
`X` checks, the three `Z` checks, and the logical `X` and `Z` times their reference operators. -/
def blockM (b r : ℕ) : List MP :=
  [85, 51, 15].map (fun m => (⟨m <<< b, 0, 0, []⟩ : MP)) ++
    [85, 51, 15].map (fun m => (⟨0, m <<< b, 0, []⟩ : MP)) ++
    [⟨(127 <<< b) ||| 2 ^ r, 0, 0, []⟩, ⟨0, (127 <<< b) ||| 2 ^ r, 0, []⟩]

/-- The masked operator `Z` on the qubit numbered `n`. -/
def zM (n : ℕ) : MP := ⟨0, 2 ^ n, 0, []⟩

/-- The initial tableau of the gate fragment of a kind, as masks. -/
def S0m (k : Kind) : List MP :=
  match k with
  | .prep0 | .prepPlus => (List.range 22).map zM
  | _ => (List.range k.arity).flatMap (fun j => blockM (7 * j) (7 * k.arity + 14 + j)) ++
      (List.range 14).map (fun a => zM (7 * k.arity + a))

/-- The stabilizer of the input with frame `0` of a gate fragment of arity `1` or `2`, as
masks (for a preparation, of the output it describes). -/
def encS0m (a : ℕ) : List MP :=
  (List.range a).flatMap (fun j => blockM (7 * j) (7 * a + 14 + j)) ++
    (List.range 14).map (fun i => zM (7 * a + i))

/-- The initial tableau of error correction, as masks. -/
def ecS0m : List MP := blockM 0 42 ++ (List.range 35).map (fun a => zM (7 + a))

theorem indCheck_S0m (k : Kind) (hk : ¬k.IsPrep) :
    ((S0m k).all fun m => indCheck (gpos k) (HG k) m (indSearch (HG k) m)) = true := by
  cases k <;> first | exact absurd trivial hk | decide +kernel

theorem indCheck_S0m_prep (k : Kind) (hk : k.IsPrep) :
    ((S0m k).all fun m => indCheck (gpos k) (HF k) m (indSearch (HF k) m)) = true := by
  cases k <;> first | exact absurd hk id | decide +kernel

theorem indCheck_encS0m (k : Kind) (hk : k.arity = 1) :
    ((encS0m 1).all fun m => indCheck (gpos k) (HG k) m (indSearch (HG k) m)) = true := by
  cases k <;> first | exact absurd hk (by decide) | decide +kernel

theorem indCheck_ecS0m : (ecS0m.all fun m => indCheck epos HE m (indSearch HE m)) = true := by
  decide +kernel

theorem fixes_of_all {Q' : Type} [Fintype Q'] [DecidableEq Q'] (N : Num Q') {pos : List ℕ}
    (hpos : Enum N pos) (H : List ℕ) (c : ℂ) (L : List MP)
    (h : (L.all fun m => indCheck pos H m (indSearch H m)) = true) :
    ∀ e ∈ L.map (decP N), ∀ τ, e.Fixes τ (kerInd N H c) := by
  intro e he τ
  obtain ⟨m, hm, rfl⟩ := List.mem_map.1 he
  exact fixes_of_indCheck N hpos H c m _ (List.all_eq_true.1 h m hm) τ

/-- **The initial tableau of a gate fragment that does not prepare fixes its input.** -/
theorem fixes_S0m (k : Kind) (hk : ¬k.IsPrep) :
    ∀ e ∈ (S0m k).map (decP (NG k)), ∀ τ,
      e.Fixes τ (Tableau.vec (encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0))) := by
  intro e he τ
  have h := fixes_of_all _ (enum_NG k) _ (c8 ^ k.arity) _ (indCheck_S0m k hk) e he τ
  rw [← vec_gIn k] at h
  exact h

/-- **The initial tableau of a preparation fixes its fresh input.** -/
theorem fixes_S0m_prep (k : Kind) (hk : k.IsPrep) :
    ∀ e ∈ (S0m k).map (decP (NG k)), ∀ τ,
      e.Fixes τ (Tableau.vec (encLoc (steane.gateBlk k) Sum.inr (fun _ => freshEnc steane.B))) := by
  intro e he τ
  have h := fixes_of_all _ (enum_NG k) _ 1 _ (indCheck_S0m_prep k hk) e he τ
  rw [← vec_gFresh k] at h
  exact h

/-- The encoded input of a gate fragment of arity `1` is fixed by `encS0m 1`. -/
theorem fixes_encS0m (k : Kind) (hk : k.arity = 1) :
    ∀ e ∈ (encS0m 1).map (decP (NG k)), ∀ τ,
      e.Fixes τ (Tableau.vec (encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0))) := by
  intro e he τ
  have h := fixes_of_all _ (enum_NG k) _ (c8 ^ k.arity) _ (indCheck_encS0m k hk) e he τ
  rw [← vec_gIn k] at h
  exact h

/-- **The initial tableau of error correction fixes its input.** -/
theorem fixes_ecS0m :
    ∀ e ∈ ecS0m.map (decP NE), ∀ τ,
      e.Fixes τ (Tableau.vec (encLoc steane.ecBlk Sum.inr (fun _ => steaneEnc 0))) := by
  intro e he τ
  have h := fixes_of_all _ enum_NE _ c8 _ indCheck_ecS0m e he τ
  rw [← vec_eIn] at h
  exact h

end FTQCLean.Tower.Steane
