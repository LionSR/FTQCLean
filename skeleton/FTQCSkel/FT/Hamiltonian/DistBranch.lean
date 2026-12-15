/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.DistFine

/-!
# Leaf-faulty runs as combinations of Pauli-instrument runs

This file reduces Lemma 15.7 (p. 312) in Gram form, for leaf-faulty runs of the scheduled tower
with injection, to runs whose faulty locations carry *Pauli instruments*. At a location with
Kraus operators `K(m)` of the Pauli fault `f`, the Pauli instrument `(f, d, e)` is the pair of
operators `b ↦ (-1)^{e b} K_f(b + d)`: the record bit `b`, read with the relabelling `d` and the
sign `e`. Every location operator allowed on a fault path is a linear combination of Pauli
instruments (Theorem 10.1 in operator form, `QCoh.mem_span_skraus`, one record bit at a time).
The fault run is multilinear in the location operators, so it is a finite combination of runs
with Pauli instruments on the same fault path.

Pauli instruments are what the frames of the tower preserve: conjugating one by a Pauli frame
gives the same instrument up to a sign, since `K_f` is a Pauli operator times an ideal Kraus
operator, and the ideal Kraus operators are covariant.

The target form of the Gram form is the predicate `QHam.IsLeafGram`: operators on the bad
leaves of each side, around the ideal level-`0` effect `gR`. It is closed under sums and
scalar multiples, so it passes from Pauli-instrument runs to all fault runs.

## Main definitions

* `QHam.pinstOp`: the Pauli instrument `(f, d, e)` at a location.
* `QHam.pinstM`: Pauli instruments on a fault path, ideal operators elsewhere.
* `QHam.IsLeafGram`: the Gram form of Lemma 15.7 with one bad leaf set per side.

## Main statements

* `QHam.exists_pinst_expansion`: a fault run is a combination of Pauli-instrument runs.
* `QHam.isLeafGram_of_pinst`: the Gram form for Pauli-instrument runs gives it for all runs.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Theorem 10.1 (Pauli expansion of local errors), Section 15.8.3, Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QIn CSSTower HTower STower ATower CoherentTower NonMarkovianModel NonMarkovianLimit
  MTower MInj QFF DistillTower

/-! ### Pauli instruments -/

section Inst

variable {Out : Type}

/-- **The Pauli instrument `(f, d, e)` at the location `l` of `D`**: on the record bit `b`, the
Kraus operator of the location with the Pauli fault `f` and outcome `b + d`, with the sign
`(-1)^{e b}`. -/
noncomputable def pinstOp (D : STower.Circuit Out) (l : D.L) (g : Fault × Bool × Bool) :
    Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun b => (if g.2.2 && b then (-1 : ℂ) else 1) •
    skraus (D.basis l) (D.had l) (D.ph l) (D.dg l) (opOf D l) g.1 (xor b g.2.1)

/-- **Pauli instruments on a fault path**: the instrument `g l` at the locations of `Φ`, the
ideal operators elsewhere. -/
noncomputable def pinstM (D : STower.Circuit Out) (Φ : Finset D.L)
    (g : D.L → Fault × Bool × Bool) : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  fun l => if l ∈ Φ then pinstOp D l (g l) else idealM D l

/-- Pauli instruments on `Φ` are location operators allowed on the fault path `Φ`. -/
theorem pinstM_mem_frames (D : STower.Circuit Out) (Φ : Finset D.L)
    (g : D.L → Fault × Bool × Bool) : pinstM D Φ g ∈ Frames D Φ := by
  intro x hx
  refine ⟨fun hxΦ => ?_, fun hxΦ b => ?_⟩
  · simp only [pinstM, hxΦ, ↓reduceIte]
    exact idealM_eq D hx
  · simp only [pinstM, hxΦ, ↓reduceIte, pinstOp]
    rw [opOf_eq' D hx]
    exact (isLocalMat_skraus_fault _ _ _ _ _ _ _).smul _

end Inst

/-! ### The Gram form with one bad leaf set per side -/

variable {Out Rm : Type} [Fintype Rm] [DecidableEq Rm] (A : FCircuit Out) (M : MagicIn A Rm)
  (F : Fac)

/-- **The Gram form of Lemma 15.7 with one bad leaf set per side**: the sesquilinear family `G`
of the raw inputs and logical records is `∑_i ⟨X_i ψ, gR κ' κ (Y_i φ)⟩`, with `X_i` acting on
the raw qubits of `S₁` and `Y_i` on those of `S₂`. -/
def IsLeafGram (κ' : (compW A M F).C.L → Bool) (S₁ S₂ : Finset (Rm × F.Lv))
    (G : ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ) :
    Prop :=
  ∃ (m : ℕ) (X Y : Fin m → Matrix (Rm × F.Lv → F2) (Rm × F.Lv → F2) ℂ),
    (∀ i, IsLocalMat S₁ (X i)) ∧ (∀ i, IsLocalMat S₂ (Y i)) ∧
    ∀ (ψ φ : (Rm × F.Lv → F2) → ℂ) (κ : (compW A M F).C.L → Bool),
      G ψ φ κ = ∑ i, star (X i *ᵥ ψ) ⬝ᵥ (gR A M F κ' κ *ᵥ (Y i *ᵥ φ))

variable {A M F}

/-- The zero family has the Gram form of Lemma 15.7. -/
theorem isLeafGram_zero (κ' : (compW A M F).C.L → Bool) (S₁ S₂ : Finset (Rm × F.Lv)) :
    IsLeafGram A M F κ' S₁ S₂ (fun _ _ _ => 0) :=
  ⟨0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ _ _ => by simp⟩

/-- The Gram form of Lemma 15.7 is closed under sums. -/
theorem IsLeafGram.add {κ' : (compW A M F).C.L → Bool} {S₁ S₂ : Finset (Rm × F.Lv)}
    {G G' : ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ}
    (h : IsLeafGram A M F κ' S₁ S₂ G) (h' : IsLeafGram A M F κ' S₁ S₂ G') :
    IsLeafGram A M F κ' S₁ S₂ (fun ψ φ κ => G ψ φ κ + G' ψ φ κ) := by
  obtain ⟨m, X, Y, hX, hY, hG⟩ := h
  obtain ⟨m', X', Y', hX', hY', hG'⟩ := h'
  refine ⟨m + m', Fin.append X X', Fin.append Y Y', fun i => ?_, fun i => ?_,
    fun ψ φ κ => ?_⟩
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hX i
    · rw [Fin.append_right]
      exact hX' i
  · refine Fin.addCases (fun i => ?_) (fun i => ?_) i
    · rw [Fin.append_left]
      exact hY i
    · rw [Fin.append_right]
      exact hY' i
  · simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, hG, hG']

/-- The Gram form of Lemma 15.7 is closed under scalar multiples. -/
theorem IsLeafGram.smul {κ' : (compW A M F).C.L → Bool} {S₁ S₂ : Finset (Rm × F.Lv)}
    {G : ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ}
    (c : ℂ) (h : IsLeafGram A M F κ' S₁ S₂ G) :
    IsLeafGram A M F κ' S₁ S₂ (fun ψ φ κ => c * G ψ φ κ) := by
  obtain ⟨m, X, Y, hX, hY, hG⟩ := h
  refine ⟨m, X, fun i => c • Y i, hX, fun i => (hY i).smul c, fun ψ φ κ => ?_⟩
  simp only [hG, Matrix.smul_mulVec, Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    Finset.mul_sum]

/-- The Gram form of Lemma 15.7 is closed under finite sums. -/
theorem IsLeafGram.sum {κ' : (compW A M F).C.L → Bool} {S₁ S₂ : Finset (Rm × F.Lv)}
    {ι : Type*} (s : Finset ι)
    {G : ι → ((Rm × F.Lv → F2) → ℂ) → ((Rm × F.Lv → F2) → ℂ) → ((compW A M F).C.L → Bool) → ℂ}
    (h : ∀ i ∈ s, IsLeafGram A M F κ' S₁ S₂ (G i)) :
    IsLeafGram A M F κ' S₁ S₂ (fun ψ φ κ => ∑ i ∈ s, G i ψ φ κ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLeafGram_zero κ' S₁ S₂
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (h j (mem_insert_self j s)).add (ih fun i hi => h i (mem_insert_of_mem hi))

/-! ### Expansion of a fault run into Pauli-instrument runs -/

-- SKEL unit=g15.dsup_branch size=M route=mem_span_skraus per record bit; runF multilinear in Φ
/-- **A fault run is a finite combination of Pauli-instrument runs** on the same fault path,
with coefficients that do not depend on the raw input (Theorem 10.1 in operator form). -/
theorem exists_pinst_expansion (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ : Finset (jlevelW (compMagic A M F) n).B.L}
    {N : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ) :
    ∃ (m : ℕ) (c : Fin m → ℂ) (g : Fin m → (jlevelW (compMagic A M F) n).B.L →
      Fault × Bool × Bool), ∀ ψ : (Rm × F.Lv → F2) → ℂ,
      runW A M F n N ψ = ∑ j, c j • runW A M F n (pinstM ((lvn A M F n).slice κ') Φ (g j)) ψ := by
  sorry

-- SKEL unit=g15.dsup_branch size=S route=exists_pinst_expansion both sides; gramQ sesquilinear
/-- **From Pauli-instrument runs to all fault runs.** If the decoded Gram forms of all pairs of
Pauli-instrument runs on `Φ` and `Φ'` have the form of Lemma 15.7 on the sets `S₁` and `S₂`, so
do those of all pairs of fault runs on `Φ` and `Φ'`. -/
theorem isLeafGram_of_pinst (κ' : (compW A M F).C.L → Bool) (n : ℕ)
    {Φ Φ' : Finset (jlevelW (compMagic A M F) n).B.L} {S₁ S₂ : Finset (Rm × F.Lv)}
    {N N' : (jlevelW (compMagic A M F) n).B.L → Bool →
      Matrix ((jlevelW (compMagic A M F) n).B.Q → F2)
        ((jlevelW (compMagic A M F) n).B.Q → F2) ℂ}
    (hN : N ∈ Frames ((lvn A M F n).slice κ') Φ)
    (hN' : N' ∈ Frames ((lvn A M F n).slice κ') Φ')
    (h : ∀ g g' : (jlevelW (compMagic A M F) n).B.L → Fault × Bool × Bool,
      IsLeafGram A M F κ' S₁ S₂ fun ψ φ κ =>
        gramQ (readQ ((lvn A M F n).slice κ'))
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ g) ψ)
          (runW A M F n (pinstM ((lvn A M F n).slice κ') Φ' g') φ) κ) :
    IsLeafGram A M F κ' S₁ S₂ fun ψ φ κ =>
      gramQ (readQ ((lvn A M F n).slice κ')) (runW A M F n N ψ) (runW A M F n N' φ) κ := by
  sorry

end QHam
