/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Clifford.Ancilla
import FTQCLean.FT.Tower.Magic.WordOutput

/-!
# The ancillas of encoded Clifford + `T` circuits

The gate `U` on a code with the projector `Π` is teleported with the ancilla `vecState (U Π)`.
`FTQCLean.FT.Tower.Clifford.Ancilla` prepares it for a Clifford circuit `U`. Here `U` is any circuit
of Hadamard, `T`, `T†` and controlled-NOT gates, for example an encoded `T` gate.

## Main statements

* `MagicRealize.wordVec_ofGates`: a Clifford circuit as a word. The phase gate is `T ^ 2`.
* `MagicRealize.exists_word_ancilla`: `vecState (U Π)` is up to a nonzero scalar the output of a
  word of at most `238 n ^ 2 + |D|` gates on `|0…0⟩`, for every word `D` with the matrix `U` and
  every stabilizer code on `n` qubits.
* `MagicRealize.exists_factory_word_ancilla`: the Steane tower over this word delivers the ancilla
  with a Pauli error. Its only quantum inputs are raw magic states, which are distilled inside it.

Writing the phase gate as `T ^ 2` costs two magic states. This keeps the set of gates small and
changes the bound by a constant factor.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5 and 6 (gates by teleportation). The source does not count the gates
of the circuit.
-/

open Finset Matrix

namespace MagicRealize

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open STower CSSTower PauliFrame.ECCircuit

/-- The vector `U |0…0⟩` of a word with the matrix `U`. -/
noncomputable def wordVec (W : List (RGate Q)) (v : (Q → F2) → ℂ) : (Q → F2) → ℂ :=
  W.foldl (fun φ G => G.mat *ᵥ φ) v

theorem wordVec_append (W W' : List (RGate Q)) (v : (Q → F2) → ℂ) :
    wordVec (W ++ W') v = wordVec W' (wordVec W v) := List.foldl_append

theorem wordVec_smul (c : ℂ) : ∀ (W : List (RGate Q)) (v : (Q → F2) → ℂ),
    wordVec W (c • v) = c • wordVec W v
  | [], _ => rfl
  | _ :: W, _ => (congrArg (wordVec W) (Matrix.mulVec_smul _ _ _)).trans (wordVec_smul c W _)

/-- A Clifford gate as a word; the phase gate is `T ^ 2`. -/
def ofGate : Gate Q → List (RGate Q)
  | ⟨.H j, _⟩ => [.had j]
  | ⟨.S j, _⟩ => [.t j, .t j]
  | ⟨.CNOT c t h, _⟩ => [.cx c t h]

theorem length_ofGate (g : Gate Q) : (ofGate g).length ≤ 2 := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | H j => exact one_le_two
  | S j => exact le_rfl
  | CNOT c t h => exact one_le_two
  | CZ a b h => exact hg.elim
  | pauli P => exact hg.elim

theorem wordVec_ofGate (g : Gate Q) (v : (Q → F2) → ℂ) :
    wordVec (ofGate g) v = g.val.toMatrix *ᵥ v := by
  obtain ⟨g, hg⟩ := g
  cases g with
  | H j => rfl
  | S j =>
    change Clifford.rot (Real.pi / 8) j *ᵥ (Clifford.rot (Real.pi / 8) j *ᵥ v) =
      Clifford.rot (Real.pi / 4) j *ᵥ v
    rw [Matrix.mulVec_mulVec, Clifford.rot, Clifford.rot, Qubit.onSite_mul]
    congr 2
    rw [rot_eq_diagonal, rot_eq_diagonal, Matrix.diagonal_mul_diagonal]
    congr 1
    funext a
    rw [rf, rf, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  | CNOT c t h => rfl
  | CZ a b h => exact hg.elim
  | pauli P => exact hg.elim

theorem wordVec_ofGates : ∀ (W : List (Gate Q)) (v : (Q → F2) → ℂ),
    wordVec (W.flatMap ofGate) v = gatesMat W *ᵥ v
  | [], v => by simp [wordVec, gatesMat, CliffordCircuit.toMatrix]
  | g :: W, v => by
    rw [List.flatMap_cons, wordVec_append, wordVec_ofGate, wordVec_ofGates W, gatesMat_cons,
      Matrix.mulVec_mulVec]

theorem length_ofGates (W : List (Gate Q)) : (W.flatMap ofGate).length ≤ 2 * W.length := by
  induction W with
  | nil => exact le_rfl
  | cons g W ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := length_ofGate g
    omega

/-- The matrix of a word, in time order. -/
noncomputable def wordMat (W : List (RGate Q)) : Matrix (Q → F2) (Q → F2) ℂ :=
  (W.reverse.map RGate.mat).prod

/-- A gate of a word on the second of two blocks. -/
def RGate.second : RGate Q → RGate (Fin 2 × Q)
  | .had j => .had (1, j)
  | RGate.t j => .t (1, j)
  | .tdg j => .tdg (1, j)
  | .cx c u h => .cx (1, c) (1, u) fun e => h (congrArg Prod.snd e)

theorem second_mulVec (G : RGate Q) (A : Matrix (Q → F2) (Q → F2) ℂ) :
    G.second.mat *ᵥ vecState A = vecState (G.mat * A) := by
  cases G with
  | had j => exact onSite_mulVec_vecState_one j _ A
  | t j => exact onSite_mulVec_vecState_one j _ A
  | tdg j => exact onSite_mulVec_vecState_one j _ A
  | cx c t h => exact blockGate_one ⟨.CNOT c t h, trivial⟩ A

/-- **A word on the second block** of a vectorized operator. -/
theorem wordVec_second : ∀ (W : List (RGate Q)) (A : Matrix (Q → F2) (Q → F2) ℂ),
    wordVec (W.map RGate.second) (vecState A) = vecState (wordMat W * A)
  | [], A => by simp [wordVec, wordMat]
  | G :: W, A => by
    have h : wordMat (G :: W) = wordMat W * G.mat := by simp [wordMat]
    refine (congrArg (wordVec _) (second_mulVec G A)).trans ?_
    rw [wordVec_second W, h, Matrix.mul_assoc]

/-- **The ancilla of a Clifford + `T` circuit is prepared by a word.** For a word `D` with the
matrix `U` and a stabilizer code with the projector `Π` on `n` qubits, the vector `vecState (U Π)`
is up to a nonzero scalar the output of a word of at most `238 n ^ 2 + |D|` gates on `|0…0⟩`. -/
theorem exists_word_ancilla (S : StabCode Q) (D : List (RGate Q)) :
    ∃ (W : List (RGate (Fin 2 × Q))) (c : ℂ), c ≠ 0 ∧
      W.length ≤ 238 * Fintype.card Q ^ 2 + D.length ∧
      wordVec W (Pi.single 0 1) = c • vecState (wordMat D * S.projector) := by
  obtain ⟨W, c, hc, hl, h⟩ := exists_prepare_ancilla S []
  refine ⟨W.flatMap ofGate ++ D.map RGate.second, c, hc, ?_, ?_⟩
  · have := length_ofGates W
    rw [List.length_append, List.length_map]
    omega
  · have h0 : (Pi.single 0 1 : (Fin 2 × Q → F2) → ℂ) = Pi.single 0 1 := by
      funext u
      simp [Pi.single_apply]
    have h1 : gatesMat ([] : List (Gate Q)) = 1 := rfl
    rw [wordVec_append, wordVec_ofGates, h0, h, wordVec_smul, wordVec_second, h1, Matrix.one_mul]

open DistillTower MInj in
/-- **A factory of the ancilla of a Clifford + `T` circuit, from noisy magic states** (Gottesman
`1310.2984v3`, Sections 5 and 6). Let `D` be a word of Hadamard, `T`, `T†` and controlled-NOT gates
with the matrix `U`, and `S` a stabilizer code on `n` qubits with the projector `Π`. There are a
word `W` of at most `238 n ^ 2 + |D|` gates on `2 n` qubits and a number `c ≠ 0` with the following
property. Take the tower with any number `k` of levels over `W`, whose magic states are distilled
inside it from raw ones in any number `r` of rounds. If the locations that fail contain no malignant
set, the output, corrected as the record says and averaged over the records, is a mixture of the
vectors `c vecState (U Π)`, each with a Pauli error `e x`. The error is zero at the output `q`
unless there is a fault next to it. The waits that the tower needs are not listed. -/
theorem exists_factory_word_ancilla (S : StabCode Q) (D : List (RGate Q)) :
    ∃ (W : List (RGate (Fin 2 × Q))) (c : ℂ), c ≠ 0 ∧
      W.length ≤ 238 * Fintype.card Q ^ 2 + D.length ∧
      ∀ r k : ℕ, Fintype.card (((CDist.wordConsumer W.get).distilled (Fac.depth r)).tower k).C.L ≤
          462 ^ k * CDist.locB r W.length (2 * Fintype.card Q) ∧
        ∀ {Φ : Finset (((CDist.wordConsumer W.get).distilled (Fac.depth r)).tower k).C.L}
          {E : (((CDist.wordConsumer W.get).distilled (Fac.depth r)).tower k).C.L → Fault},
          (∀ s, s ∉ Φ → E s = 0) →
          (∀ M ∈ malSet (CDist.wordConsumer W.get).A (CDist.wordConsumer W.get).M (Fac.depth r),
            ¬ M ⊆ ((CDist.wordConsumer W.get).distilled (Fac.depth r)).fail k Φ) →
          ∃ (X : Type) (_ : Fintype X) (w : X → ℝ)
            (e : X → (Fin 2 × Q → Bool) × (Fin 2 × Q → Bool)),
            (∀ x, 0 ≤ w x) ∧ ∑ x, w x = 1 ∧
            (∀ x q, ¬ ((CDist.wordConsumer W.get).distilled (Fac.depth r)).hit q k Φ →
              (e x).1 q = false ∧ (e x).2 q = false) ∧
            ∀ a a' : Fin 2 × Q → Bool,
              ∑ s, (((CDist.wordConsumer W.get).distilled (Fac.depth r)).tower k).physVal
                  sigmaT E a a' s =
                (∑ x, (w x : ℂ) * F2.sign ℂ (F2.ofBool (sgnI (e x) a a'))) *
                  (star (c • vecState (wordMat D * S.projector)) ⬝ᵥ
                    pmat (toF a) (toF a') *ᵥ (c • vecState (wordMat D * S.projector))) := by
  obtain ⟨W, c, hc, hl, h⟩ := exists_word_ancilla S D
  refine ⟨W, c, hc, hl, fun r k => ⟨?_, fun {Φ E} hF hm => ?_⟩⟩
  · have h1 := CDist.card_word_le W.get r k
    rwa [Fintype.card_prod, Fintype.card_fin] at h1
  · obtain ⟨w, e, h1, h2, h3, h4⟩ := CDist.word_out W.get (Fac.depth r) k hF hm
    have h5 : CDist.wordState W.get = c • vecState (wordMat D * S.projector) :=
      (foldl_finRange_get W _).trans h
    rw [h5] at h4
    exact ⟨_, inferInstance, w, e, h1, h2, h3, h4⟩

end MagicRealize
