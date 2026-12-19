/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.DistGramLeaf
import FTQCLean.FT.Hamiltonian.DistFactor

/-!
# Bit flips of unprepared qubits are absorbed in the Gram form of fault runs

In the Hamiltonian model of Definition 15.2 (p. 308) a qubit is coupled to the bath before its
preparation. On a qubit in `|0⟩` the effect of such a coupling is a combination of the identity
and of a bit flip. This file shows that a bit flip of the input on a qubit that the circuit
prepares before using it does not change the Gram form of two fault runs on the records, up to
a constant and a change of the operators at the faulty locations (Lemma 15.7, p. 312, uses only
this form).

Up to its first preparation, the locations on such a qubit are plain waits. A run with a faulty
location on the qubit there absorbs the flip in the first one. In a run that is ideal there, the
flip relabels the cell of the preparation or changes its sign, and the record does not read this
cell; the sum over the cell carries the flip to the other run, which absorbs it, or, if both
runs are ideal there, gives `1` for equal flips and `0` otherwise.

## Main statements

* `QHam.exists_gram_shift_single`: one flipped qubit.
* `QHam.exists_gram_shift`: several flipped qubits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.3, Definition 15.2 (p. 308), Lemma 15.7 (p. 312).
-/

open Matrix Finset

namespace QHam

open QCoh QRead CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit
  DistillTower

variable {Out : Type}

-- SKEL unit=g15.pw_shift size=L route=absorb the flip in a faulty location or the preparation cell
/-- **A bit flip of an unprepared qubit of the inputs is absorbed in the Gram form.** Let the
locations of `D` act on prepared qubits, `S` being prepared initially, and let `q ∉ S`. For two
fault runs of `D` on the fault paths `Ψ`, `Ψ'` and flips `ε`, `ε'` of `q`, there are a constant
`c` and fault runs on the same fault paths such that, for all inputs `ψ`, `ψ'` that are `|0⟩`
on `q`, the Gram form on the records of the runs from `ψ` and `ψ'` flipped at `q` is `c` times
the Gram form of the new runs from `ψ` and `ψ'`. -/
theorem exists_gram_shift_single (D : STower.Circuit Out) {S : Set D.Q}
    (hD : PrepFirstH D.gates S D.prog) {q : D.Q} (hq : q ∉ S) (ε ε' : F2)
    {Ψ Ψ' : Finset D.L} {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hN' : N' ∈ Frames D Ψ') :
    ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
      ∀ ψ ψ' : (D.Q → F2) → ℂ, ZeroAt ψ q → ZeroAt ψ' q → ∀ r : D.L → Bool,
        gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf fun y => ψ (y + Pi.single q ε)) D.prog N)
            (runF (cfgOf fun y => ψ' (y + Pi.single q ε')) D.prog N') r =
          c * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf ψ) D.prog N₁) (runF (cfgOf ψ') D.prog N₂) r := by
  sorry

/-- **Bit flips of unprepared qubits of the inputs are absorbed in the Gram form.** As
`QHam.exists_gram_shift_single`, for flips `a`, `a'` of several qubits outside `S` and inputs
that are `|0⟩` on the flipped qubits. -/
theorem exists_gram_shift (D : STower.Circuit Out) {S : Set D.Q}
    (hD : PrepFirstH D.gates S D.prog) (a a' : D.Q → F2)
    (ha : ∀ q, a q ≠ 0 ∨ a' q ≠ 0 → q ∉ S)
    {Ψ Ψ' : Finset D.L} {N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hN : N ∈ Frames D Ψ) (hN' : N' ∈ Frames D Ψ') :
    ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
      N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
      ∀ ψ ψ' : (D.Q → F2) → ℂ, (∀ q, a q ≠ 0 ∨ a' q ≠ 0 → ZeroAt ψ q ∧ ZeroAt ψ' q) →
        ∀ r : D.L → Bool,
        gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf fun y => ψ (y + a)) D.prog N)
            (runF (cfgOf fun y => ψ' (y + a')) D.prog N') r =
          c * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
            (runF (cfgOf ψ) D.prog N₁) (runF (cfgOf ψ') D.prog N₂) r := by
  classical
  suffices key : ∀ (s : Finset D.Q) (a a' : D.Q → F2), (∀ q, a q ≠ 0 ∨ a' q ≠ 0 → q ∈ s) →
      (∀ q ∈ s, q ∉ S) → ∀ N N' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ,
      N ∈ Frames D Ψ → N' ∈ Frames D Ψ' →
      ∃ (c : ℂ) (N₁ N₂ : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ),
        N₁ ∈ Frames D Ψ ∧ N₂ ∈ Frames D Ψ' ∧
        ∀ ψ ψ' : (D.Q → F2) → ℂ, (∀ q ∈ s, ZeroAt ψ q ∧ ZeroAt ψ' q) → ∀ r : D.L → Bool,
          gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
              (runF (cfgOf fun y => ψ (y + a)) D.prog N)
              (runF (cfgOf fun y => ψ' (y + a')) D.prog N') r =
            c * gramQ (fun p : Cfg D.L D.Q => regRec D.prog p.1)
              (runF (cfgOf ψ) D.prog N₁) (runF (cfgOf ψ') D.prog N₂) r by
    obtain ⟨c, N₁, N₂, h1, h2, h3⟩ := key (univ.filter fun q => a q ≠ 0 ∨ a' q ≠ 0) a a'
      (fun q hq => mem_filter.mpr ⟨mem_univ q, hq⟩) (fun q hq => ha q (mem_filter.mp hq).2)
      N N' hN hN'
    exact ⟨c, N₁, N₂, h1, h2, fun ψ ψ' hψ r =>
      h3 ψ ψ' (fun q hq => hψ q (mem_filter.mp hq).2) r⟩
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro a a' hs _ N N' hN hN'
    have e : a = 0 := funext fun q => by
      by_contra h
      exact absurd (hs q (Or.inl h)) (notMem_empty q)
    have e' : a' = 0 := funext fun q => by
      by_contra h
      exact absurd (hs q (Or.inr h)) (notMem_empty q)
    subst e e'
    exact ⟨1, N, N', hN, hN', fun ψ ψ' _ r => by simp⟩
  | insert q s hq ih =>
    intro a a' hs hS N N' hN hN'
    obtain ⟨c₁, N₁, N₂, h1, h2, h3⟩ := exists_gram_shift_single D hD
      (hS q (mem_insert_self q s)) (a q) (a' q) hN hN'
    have hb : ∀ x : D.Q → F2, ∀ t, Function.update x q 0 t ≠ 0 → x t ≠ 0 ∧ t ≠ q := by
      intro x t ht
      by_cases htq : t = q
      · rw [htq, Function.update_self] at ht
        exact absurd rfl ht
      · rw [Function.update_of_ne htq] at ht
        exact ⟨ht, htq⟩
    obtain ⟨c₂, N₃, N₄, h4, h5, h6⟩ := ih (Function.update a q 0) (Function.update a' q 0)
      (fun t ht => by
        rcases ht with ht | ht
        · exact (mem_insert.mp (hs t (Or.inl (hb a t ht).1))).resolve_left (hb a t ht).2
        · exact (mem_insert.mp (hs t (Or.inr (hb a' t ht).1))).resolve_left (hb a' t ht).2)
      (fun t ht => hS t (mem_insert_of_mem ht)) N₁ N₂ h1 h2
    refine ⟨c₁ * c₂, N₃, N₄, h4, h5, fun ψ ψ' hψ r => ?_⟩
    have hsplit : ∀ x : D.Q → F2, ∀ y : D.Q → F2,
        y + x = y + Pi.single q (x q) + Function.update x q 0 := by
      intro x y
      funext t
      by_cases htq : t = q
      · subst htq
        simp
      · simp [Pi.single_eq_of_ne htq, Function.update_of_ne htq]
    have hz : ∀ (χ : (D.Q → F2) → ℂ) (x : D.Q → F2), ZeroAt χ q →
        ZeroAt (fun y => χ (y + Function.update x q 0)) q := by
      intro χ x hχ τ hτ
      exact hχ _ (by simpa using hτ)
    have e1 : (fun y => ψ (y + a)) = fun y =>
        (fun y => ψ (y + Function.update a q 0)) (y + Pi.single q (a q)) :=
      funext fun y => congrArg ψ (hsplit a y)
    have e2 : (fun y => ψ' (y + a')) = fun y =>
        (fun y => ψ' (y + Function.update a' q 0)) (y + Pi.single q (a' q)) :=
      funext fun y => congrArg ψ' (hsplit a' y)
    rw [e1, e2, h3 _ _ (hz ψ a (hψ q (mem_insert_self q s)).1)
      (hz ψ' a' (hψ q (mem_insert_self q s)).2) r,
      h6 ψ ψ' (fun t ht => hψ t (mem_insert_of_mem ht)) r, mul_assoc]

end QHam
