/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertKnillCircuit
import FTQCLean.FT.FTPreparation

/-!
# Shor error correction and Shor-verified preparation as Hilbert-space circuits

`FTQCLean.FT.FTErrorCorrection` and `FTQCLean.FT.FTPreparation` prove Theorem 12.3 (Shor EC
satisfies the ECRP and ECCP), Theorem 13.1 (preparation by Shor verification satisfies the PPP and
PCP) and the variants of Section 13.1.1 in the Pauli-frame model. This file builds the Shor EC
circuit and the verified preparations as concrete circuits with locations in Hilbert space, in the
style of `FTQCLean.FT.HilbertECCircuits`, proves that their Pauli branches realize the frame
gadgets, and deduces the Hilbert-space theorems under arbitrary CP faults at every location of a
fault path (Theorem 10.1 and Corollary 10.2, `LocGadget.krausOp_mem_of_forall_pauli`).

## The model

* **Register.** Data `ι` and one cat register `κ`, reused by every cat-state measurement:
  `ι ⊕ κ`. A circuit from the data block to itself is a
  `LocGadget (ι ⊕ κ) L (Matrix (ι → F2) (ι → F2) ℂ)` whose value, for one fixed record of all its
  readouts, is the Kraus operator of the noisy circuit.
* **One cat-state measurement** (`stepGadget`, Gottesman, Section 12.1.2, Figure 12.2): a cat
  preparation circuit `Pc` (any circuit with locations on `κ`), a layer of controlled Paulis
  (`CtrlLayer`: ancilla qubit `k` controls a Hermitian Pauli `op k`; its matrix `CtrlLayer.mat`
  applies `word c = ∏_{c_k = 1} op k` on the ancilla basis state `c`), a fault location after
  each controlled gate (on its two qubits) and before each readout, and the transversal `X`
  readout of the ancilla with a record `r` (`contractX`). The reported bit is `∑_k r_k`. The
  same circuit with the layer of `CNOT`s from a copy and the copy as ancilla is the phase
  comparison of Figure 13.1 (`FTQCLean.FT.HilbertVerifiedPrep`).
* **Rounds and Shor EC** (`roundGadget`, `shorCircuit`): `m` measurements in a row
  (`seqGadget`), `N` rounds, the syndrome rule `agreed` (last run of `t + 1` agreeing rounds) and a
  transversal Pauli correction followed by a fault location on each data qubit (`corrGadget`).
* **Preparations** (Section 13.1.1): Shor EC applied to any input (`shorCircuit_hilbert_isPrep`),
  `t + 1` agreeing rounds and a correction (`agreeCircuit`), and an arbitrary encoder followed by
  `t` rounds post-selected on the trivial syndrome (`detectCircuit`).
* **Realization.** `RealizesTr X T ok f s op`: for every input frame `e` there is a branch `b`
  with `f b ≤ s` faults and an amplitude `c` such that `op` maps `e χ` to `c` times the frame state
  of `T e b` on every `χ ∈ X`, and `c ≠ 0` forces the branch to be consistent with the records.
  Sequential composition (`seqGadget_realizes`, `thenGadget_realizes`) builds the trajectories
  `roundTraj`, `shorTraj` of the frame model.

The proofs push the Pauli faults through the controlled layer (`CtrlLayer.mat_mulVec_toMatrix`:
data errors anticommuting with a controlled Pauli put a `Z` error on its control, `X` errors of
the ancilla copy the controlled Paulis onto the data), use that the ideal layer fixes `χ ⊗ |cat⟩`
when the measured Pauli `word 1` is in the stabilizer, and evaluate the readout: Paulis before it
shift the record (`contractX_mulVec_toMatrix`), and the `X` readout of the state of a code only
returns words of the dual code (`mem_dual_of_ampX_subState_ne_zero`), here words of even parity.

## Main statements

* `PauliFrame.AncCircuit.stepGadget_realizes`: a cat-state measurement circuit realizes the
  frame step `CatCircuit.gadget` (Lemma 12.2, Claim 12.4) with as many faults as faulty
  locations.
* `PauliFrame.AncCircuit.shorCircuit_realizesEC`: the Pauli branches of the Shor EC circuit
  realize `PauliFrame.shorEC`.
* `PauliFrame.AncCircuit.shorCircuit_hilbert_isFTECH` (**Theorem 12.3 in Hilbert space**,
  arbitrary CP faults) and `PauliFrame.AncCircuit.exists_shorCircuit_hilbert_isFTECH` (every
  stabilizer code of distance `2 t + 1`: generators measured by full cats whose controlled gates
  multiply exactly to the generator, `exists_fullLayer_word`; ideal cat preparations with a fault
  location per cat qubit; minimum-weight decoder; `(t + 1)²` rounds).
* `PauliFrame.AncCircuit.shorCircuit_hilbert_isPrep`,
  `PauliFrame.AncCircuit.exists_shorCircuit_hilbert_isPrep` (**Theorem 13.1 in Hilbert space**,
  applied to **any** input state: a non-fault-tolerant encoder with any number of faults, or
  "random junk"; Section 13.1.1, first simplification).
* `PauliFrame.AncCircuit.agreeCircuit_hilbert_isPrep` (Section 13.1.1, `t + 1` agreeing rounds
  on any input and a Pauli correction) and `PauliFrame.AncCircuit.detectCircuit_hilbert_isPrep`
  (Section 13.1.1, error detection: an encoder that is exact when fault-free and `t` rounds
  post-selected on the trivial syndrome; the faults of the encoder count).
* `PauliFrame.AncCircuit.mem_span_frameState`, `PauliFrame.AncCircuit.isPrep_of_realizesTr`:
  every state is a combination of Pauli frames on a nonzero state, and realizations of frame
  preparation gadgets with PPP and PCP give the Hilbert PPP and PCP on every combination.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 10.1, Corollary 10.2, Sections 12.1.2, 12.2.1–12.2.3 (Theorem 12.3),
13.1.1 (Theorem 13.1).
-/

open Finset Matrix

namespace PauliFrame

namespace AncCircuit

open ECCircuit

/-! ### Sub-registers -/

section Restrict

variable {Q Q₁ L W : Type*} [Fintype Q] [DecidableEq Q] [Fintype Q₁] [DecidableEq Q₁]
  [AddCommMonoid W] [Module ℂ W]

/-- **A sub-circuit on a sub-register.** Pauli faults of a big circuit at the locations of a
circuit `P` placed on the sub-register `e (Q₁)` restrict to a Pauli branch of `P`, and the
restricted operators are the matrices of these Pauli operators. -/
theorem restrict_pauli (P : LocGadget Q₁ L W) {e : Q₁ → Q} (he : Function.Injective e)
    {Pf : L → Pauli Q} {Φ' : Finset L}
    (h1 : ∀ l ∈ Φ', (Pf l).support ⊆ (P.supp l).image e) (h2 : ∀ l ∉ Φ', Pf l = 1) :
    P.IsPauliFault Φ' (fun l => pullP e (Pf l)) ∧
      (fun l => restrictLin e (Pauli.toMatrix (Pf l))) =
        fun l => Pauli.toMatrix (pullP e (Pf l)) := by
  refine ⟨⟨fun l hl j hj => ?_, fun l hl => ?_⟩, funext fun l => restrictLin_toMatrix he ?_⟩
  · have hq : e j ∈ (Pf l).support := by
      simpa [GenPauli.mem_support] using hj
    obtain ⟨j', hj', hjj⟩ := Finset.mem_image.1 (h1 l hl hq)
    rw [he hjj] at hj'
    exact hj'
  · change pullP _ (Pf l) = 1
    rw [h2 l hl]
    rfl
  · intro q hq
    by_cases hl : l ∈ Φ'
    · by_contra hne
      have hq' : q ∈ (Pf l).support := by
        rw [GenPauli.mem_support]
        tauto
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 (h1 l hl hq')
      exact hq ⟨j, rfl⟩
    · rw [h2 l hl]
      exact ⟨rfl, rfl⟩

end Restrict

/-! ### Sequential composition of circuits from the data block to itself -/

section Seq

universe u

/-- The locations of `n` circuits in a row, each with the locations `L`. -/
def SeqLoc (L : Type u) : ℕ → Type u
  | 0 => PEmpty
  | n + 1 => SeqLoc L n ⊕ L

/-- The locations of `n` circuits in a row form a finite type. -/
@[instance_reducible] def SeqLoc.fintype (L : Type u) [Fintype L] : (n : ℕ) → Fintype (SeqLoc L n)
  | 0 => inferInstanceAs (Fintype PEmpty)
  | n + 1 => @instFintypeSum _ _ (SeqLoc.fintype L n) _

instance (L : Type u) [Fintype L] (n : ℕ) : Fintype (SeqLoc L n) := SeqLoc.fintype L n

instance (L : Type u) : IsEmpty (SeqLoc L 0) := inferInstanceAs (IsEmpty PEmpty)

variable {Q ι L : Type*} [Fintype Q] [DecidableEq Q] [Fintype ι] [DecidableEq ι]

/-- Sequential composition of operators of the data block, `(A, B) ↦ B A` (first `A`). -/
noncomputable def mulFlip :
    Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (ι → F2) ℂ :=
  (LinearMap.mul ℂ _).flip

/-- **`n` circuits in a row.** The circuits `G 0, …, G (n - 1)` on the register `Q`, each from the
data block to itself, applied one after the other: `N ↦ G_{n-1} ⋯ G_0`. -/
noncomputable def seqGadget (G : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)) :
    (n : ℕ) → LocGadget Q (SeqLoc L n) (Matrix (ι → F2) (ι → F2) ℂ)
  | 0 => { supp := fun l => (show PEmpty from l).elim
           eval := MultilinearMap.constOfIsEmpty (RingHom.id ℂ) _ 1 }
  | n + 1 => { supp := Sum.elim (seqGadget G n).supp (G n).supp
               eval := mlSumElim mulFlip (seqGadget G n).eval (G n).eval }

/-- The Pauli branch of `n + 1` circuits in a row: the last circuit after the first `n`. -/
theorem seqGadget_succ_pauliBranch (G : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ))
    (n : ℕ) (Pf : SeqLoc L (n + 1) → Pauli Q) :
    (seqGadget G (n + 1)).pauliBranch Pf =
      (G n).pauliBranch (fun l => Pf (Sum.inr l)) *
        (seqGadget G n).pauliBranch (fun l => Pf (Sum.inl l)) :=
  rfl

/-- A Pauli branch of `n + 1` circuits in a row splits into Pauli branches of the first `n` and
of the last. -/
theorem seqGadget_succ_isPauliFault {G : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ)}
    {n : ℕ} {Φ : Finset (SeqLoc L (n + 1))} {Pf : SeqLoc L (n + 1) → Pauli Q}
    (h : (seqGadget G (n + 1)).IsPauliFault Φ Pf) :
    (seqGadget G n).IsPauliFault Φ.toLeft (fun l => Pf (Sum.inl l)) ∧
      (G n).IsPauliFault Φ.toRight (fun l => Pf (Sum.inr l)) :=
  ⟨⟨fun l hl => h.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => h.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩,
    ⟨fun l hl => h.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
      fun l hl => h.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩⟩

end Seq

/-! ### Realizations of frame transitions -/

section Real

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- The frames of a trajectory through the frame transitions `T 0, T 1, …` with the branches
`ψ 0, ψ 1, …`. -/
def genTraj (T : ℕ → Symp ι F2 → β → Symp ι F2) (e : Symp ι F2) (ψ : ℕ → β) :
    ℕ → Symp ι F2
  | 0 => e
  | n + 1 => T n (genTraj T e ψ n) (ψ n)

omit [Fintype ι] [DecidableEq ι] in
/-- The frame after `n` transitions only depends on the first `n` branches. -/
theorem genTraj_congr (T : ℕ → Symp ι F2 → β → Symp ι F2) (e : Symp ι F2) {ψ ψ' : ℕ → β} :
    ∀ n, (∀ j < n, ψ j = ψ' j) → genTraj T e ψ n = genTraj T e ψ' n
  | 0, _ => rfl
  | n + 1, h => by
    change T n (genTraj T e ψ n) (ψ n) = T n (genTraj T e ψ' n) (ψ' n)
    rw [genTraj_congr T e n fun j hj => h j (by omega), h n (by omega)]

/-- **An operator realizes a frame transition with `s` faults** on the vectors `X` (the
codewords, or one ideal state): for every input frame `e` there is a branch `b` with at most `s`
faults such that the operator maps the frame state of `e` on every `χ ∈ X` to a multiple of the
frame state of `T e b`; the multiple does not depend on `χ`, and when it does not vanish the
branch is consistent with the recorded outcomes (`ok e b`). -/
def RealizesTr (X : Set ((ι → F2) → ℂ)) (T : Symp ι F2 → β → Symp ι F2)
    (ok : Symp ι F2 → β → Prop) (f : β → ℕ) (s : ℕ) (op : Matrix (ι → F2) (ι → F2) ℂ) : Prop :=
  ∀ e : Symp ι F2, ∃ b : β, f b ≤ s ∧ ∃ c : ℂ, (c ≠ 0 → ok e b) ∧
    ∀ χ ∈ X, op *ᵥ frameState e χ = c • frameState (T e b) χ

/-- **Realization of `n` circuits in a row.** If the Pauli branches of every circuit `G j` on a
fault path `Φ` realize the frame transition `T j` with `#Φ` faults, the Pauli branches of the
first `n` circuits in a row realize the trajectory through `T 0, …, T (n - 1)`, with as many
faults as faulty locations, consistently with all the recorded outcomes. -/
theorem seqGadget_realizes {Q L : Type*} [Fintype Q] [DecidableEq Q] [Nonempty β]
    (X : Set ((ι → F2) → ℂ)) (G : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ))
    (T : ℕ → Symp ι F2 → β → Symp ι F2) (ok : ℕ → Symp ι F2 → β → Prop) (f : ℕ → β → ℕ)
    (hG : ∀ n (Φ : Finset L) (Pf : L → Pauli Q), (G n).IsPauliFault Φ Pf →
      RealizesTr X (T n) (ok n) (f n) Φ.card ((G n).pauliBranch Pf)) :
    ∀ (n : ℕ) (Φ : Finset (SeqLoc L n)) (Pf : SeqLoc L n → Pauli Q),
      (seqGadget G n).IsPauliFault Φ Pf → ∀ e : Symp ι F2, ∃ ψ : ℕ → β,
        ∑ j ∈ range n, f j (ψ j) ≤ Φ.card ∧ ∃ c : ℂ,
          (c ≠ 0 → ∀ j < n, ok j (genTraj T e ψ j) (ψ j)) ∧
          ∀ χ ∈ X, (seqGadget G n).pauliBranch Pf *ᵥ frameState e χ =
            c • frameState (genTraj T e ψ n) χ
  | 0, Φ, Pf, _, e => by
    refine ⟨fun _ => Classical.arbitrary β, by simp, 1, fun _ j hj => absurd hj (by omega),
      fun χ _ => ?_⟩
    change (MultilinearMap.constOfIsEmpty (RingHom.id ℂ) _ 1 : MultilinearMap (RingHom.id ℂ)
      (fun _ : SeqLoc L 0 => Matrix (Q → F2) (Q → F2) ℂ) (Matrix (ι → F2) (ι → F2) ℂ))
        (fun l => Pauli.toMatrix (Pf l)) *ᵥ frameState e χ = _
    rw [MultilinearMap.constOfIsEmpty_apply, Function.const_apply, Matrix.one_mulVec, one_smul]
    rfl
  | n + 1, Φ, Pf, hPf, e => by
    classical
    obtain ⟨h1, h2⟩ := seqGadget_succ_isPauliFault hPf
    obtain ⟨ψ, hψ, c, hok, hχ⟩ := seqGadget_realizes X G T ok f hG n _ _ h1 e
    obtain ⟨b, hb, c', hok', hχ'⟩ := hG n _ _ h2 (genTraj T e ψ n)
    set ψ' := Function.update ψ n b with hψ'
    have hψψ' : ∀ j < n, ψ j = ψ' j := fun j hj => by
      rw [hψ', Function.update_of_ne (by omega)]
    have hψn : ψ' n = b := by rw [hψ', Function.update_self]
    have htraj : ∀ j ≤ n, genTraj T e ψ' j = genTraj T e ψ j := fun j hj =>
      (genTraj_congr T e j fun i hi => hψψ' i (by omega)).symm
    refine ⟨ψ', ?_, c * c', fun hc j hj => ?_, fun χ hχX => ?_⟩
    · rw [Finset.sum_range_succ, hψn]
      have hs : ∑ j ∈ range n, f j (ψ' j) = ∑ j ∈ range n, f j (ψ j) :=
        Finset.sum_congr rfl fun j hj => by rw [hψψ' j (Finset.mem_range.1 hj)]
      rw [hs]
      have : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
      omega
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
      · rw [htraj j hj.le, ← hψψ' j hj]
        exact hok (left_ne_zero_of_mul hc) j hj
      · rw [htraj j le_rfl, hψn]
        exact hok' (right_ne_zero_of_mul hc)
    · rw [seqGadget_succ_pauliBranch, ← Matrix.mulVec_mulVec, hχ χ hχX, Matrix.mulVec_smul,
        hχ' χ hχX, smul_smul]
      change _ = (c * c') • frameState (T n (genTraj T e ψ' n) (ψ' n)) χ
      rw [htraj n le_rfl, hψn]

/-- Composition of two realizations: first `op₁`, then `op₂`. -/
theorem RealizesTr.comp {β₂ : Type*} {X : Set ((ι → F2) → ℂ)} {T₁ : Symp ι F2 → β → Symp ι F2}
    {ok₁ : Symp ι F2 → β → Prop} {f₁ : β → ℕ} {s₁ : ℕ} {op₁ : Matrix (ι → F2) (ι → F2) ℂ}
    {T₂ : Symp ι F2 → β₂ → Symp ι F2} {ok₂ : Symp ι F2 → β₂ → Prop} {f₂ : β₂ → ℕ} {s₂ : ℕ}
    {op₂ : Matrix (ι → F2) (ι → F2) ℂ} (h₁ : RealizesTr X T₁ ok₁ f₁ s₁ op₁)
    (h₂ : RealizesTr X T₂ ok₂ f₂ s₂ op₂) :
    RealizesTr X (fun e (b : β × β₂) => T₂ (T₁ e b.1) b.2)
      (fun e (b : β × β₂) => ok₁ e b.1 ∧ ok₂ (T₁ e b.1) b.2)
      (fun b : β × β₂ => f₁ b.1 + f₂ b.2) (s₁ + s₂) (op₂ * op₁) := by
  intro e
  obtain ⟨b₁, hb₁, c₁, hok₁, hχ₁⟩ := h₁ e
  obtain ⟨b₂, hb₂, c₂, hok₂, hχ₂⟩ := h₂ (T₁ e b₁)
  refine ⟨(b₁, b₂), Nat.add_le_add hb₁ hb₂, c₁ * c₂, fun hc =>
    ⟨hok₁ (left_ne_zero_of_mul hc), hok₂ (right_ne_zero_of_mul hc)⟩, fun χ hχ => ?_⟩
  rw [← Matrix.mulVec_mulVec, hχ₁ χ hχ, Matrix.mulVec_smul, hχ₂ χ hχ, smul_smul]

/-- A realization on the codewords of a stabilizer code with the trivial consistency condition
is a realization of the frame EC gadget (`PauliFrame.RealizesEC`). -/
theorem RealizesTr.realizesEC {Φ : Type*} {S : StabCode ι} {G : ECGadget ι Φ} {s : ℕ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} {ok : Symp ι F2 → Φ → Prop}
    (h : RealizesTr S.codeSpace G.out ok G.faults s op) : RealizesEC S G s op := by
  intro E
  obtain ⟨b, hb, c, -, hχ⟩ := h E.toSymp
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp E
  refine ⟨b, hb, μ * c, fun χ hχS => ?_⟩
  rw [hμ, Matrix.smul_mulVec, Matrix.mulVec_smul, ← frameState, hχ χ hχS, smul_smul]

end Real

/-! ### Pauli matrices: commutation signs and the joint register of data and ancilla -/

section Joint

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Two Pauli matrices commute up to the sign of their symplectic form.** -/
theorem toMatrix_mul_toMatrix (P R : Pauli ι) :
    Pauli.toMatrix P * Pauli.toMatrix R =
      sgn (Symp.form P.toSymp R.toSymp) • (Pauli.toMatrix R * Pauli.toMatrix P) := by
  rcases F2.eq_zero_or_eq_one (Symp.form P.toSymp R.toSymp) with h | h
  · rw [h, sgn_zero, one_smul]
    exact Pauli.toMatrix_mul_eq_iff.2 h
  · rw [h, sgn_one, neg_one_smul]
    exact Pauli.toMatrix_mul_eq_neg_iff.2 h

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem sumElim_add (a a' : ι → F2) (b b' : κ → F2) :
    (Sum.elim a b : ι ⊕ κ → F2) + Sum.elim a' b' = Sum.elim (a + a') (b + b') := by
  funext q
  rcases q with i | k <;> rfl

omit [DecidableEq ι] [DecidableEq κ] in
theorem dotProduct_sumElim (u : ι ⊕ κ → F2) (a : ι → F2) (b : κ → F2) :
    u ⬝ᵥ Sum.elim a b = (fun i => u (Sum.inl i)) ⬝ᵥ a + (fun k => u (Sum.inr k)) ⬝ᵥ b := by
  simp only [dotProduct, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem eq_sumElim (t : ι ⊕ κ → F2) :
    t = Sum.elim (fun i => t (Sum.inl i)) (fun k => t (Sum.inr k)) := by
  funext q
  rcases q with i | k <;> rfl

/-- **A Pauli operator on data and ancilla, read on a fixed ancilla basis state.** The ancilla
part shifts the ancilla basis state and contributes a sign; the data part acts on the data
(without phase). -/
theorem toMatrix_mulVec_sumElim (R : Pauli (ι ⊕ κ)) (f : (ι ⊕ κ → F2) → ℂ) (d : ι → F2)
    (c : κ → F2) :
    (Pauli.toMatrix R *ᵥ f) (Sum.elim d c) =
      Pauli.phaseChar R.phase * sgn ((fun k => R.z (Sum.inr k)) ⬝ᵥ
        (c + fun k => R.x (Sum.inr k))) *
        (Pauli.toMatrix (pullP0 Sum.inl R) *ᵥ
          fun d' => f (Sum.elim d' (c + fun k => R.x (Sum.inr k)))) d := by
  rw [toMatrix_mulVec_apply, toMatrix_mulVec_apply]
  conv_lhs => rw [eq_sumElim R.x, eq_sumElim R.z, sumElim_add, dotProduct_sumElim, sgn_add]
  simp only [pullP0_phase, pullP0_x, pullP0_z, AddChar.map_zero_eq_one, one_mul,
    Function.comp_def, Sum.elim_inl, Sum.elim_inr]
  ring

end Joint

/-! ### A layer of controlled Pauli gates from the ancilla to the data -/

section Ctrl

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **A layer of controlled Pauli gates** from the ancilla qubits `κ` to the data qubits `ι`:
ancilla qubit `k` controls the Hermitian Pauli operator `op k` on the data. The operators commute
(in a cat-state measurement they act on distinct data qubits). -/
structure CtrlLayer (ι κ : Type*) [Fintype ι] where
  /-- The Pauli operator controlled by each ancilla qubit. -/
  op : κ → Pauli ι
  /-- The controlled operators are Hermitian. -/
  isHermitian : ∀ k, (op k).IsHermitian
  /-- The controlled operators commute. -/
  commute : ∀ k l, Commute (op k) (op l)

namespace CtrlLayer

variable (L : CtrlLayer ι κ)

/-- The operator controlled by ancilla qubit `k` on the ancilla basis state `c`. -/
def factor (c : κ → F2) (k : κ) : Pauli ι := if c k = 1 then L.op k else 1

omit [Fintype κ] in
theorem factor_commute (c c' : κ → F2) (k l : κ) : Commute (L.factor c k) (L.factor c' l) := by
  unfold factor
  split_ifs
  exacts [L.commute k l, Commute.one_right _, Commute.one_left _, Commute.one_left _]

/-- **The data operator of the layer on the ancilla basis state `c`**: the product of the
operators controlled by the ancilla qubits in state `1`. -/
noncomputable def word (c : κ → F2) : Pauli ι :=
  univ.noncommProd (L.factor c) fun k _ l _ _ => L.factor_commute c c k l

omit [Fintype κ] in
theorem factor_add (c c' : κ → F2) (k : κ) :
    L.factor (c + c') k = L.factor c k * L.factor c' k := by
  have hh := GenPauli.isHermitian_iff_mul_self.1 (L.isHermitian k)
  unfold factor
  rcases F2.eq_zero_or_eq_one (c k) with h | h <;>
    rcases F2.eq_zero_or_eq_one (c' k) with h' | h' <;>
    simp [Pi.add_apply, h, h', hh]

/-- The data operators of the layer form a representation of the ancilla basis states. -/
theorem word_add (c c' : κ → F2) : L.word (c + c') = L.word c * L.word c' := by
  unfold word
  exact (Finset.noncommProd_congr rfl (fun k _ => L.factor_add c c' k) _).trans
    (Finset.noncommProd_mul_distrib _ _ _ _ (fun k _ l _ _ => L.factor_commute c' c k l))

theorem word_zero : L.word 0 = 1 := by
  have h := L.word_add 0 0
  rw [add_zero] at h
  exact (mul_eq_left.1 h.symm)

/-- The symplectic vector as a homomorphism to the multiplicative group of vectors. -/
def toSympHom : Pauli ι →* Multiplicative (Symp ι F2) where
  toFun P := Multiplicative.ofAdd P.toSymp
  map_one' := by simp
  map_mul' P Q := by simp

/-- The symplectic vector of the data operator on `c`. -/
theorem toSymp_word (c : κ → F2) :
    (L.word c).toSymp = ∑ k, c k • (L.op k).toSymp := by
  have h := Finset.map_noncommProd univ (L.factor c) (fun k _ l _ _ => L.factor_commute c c k l)
    (toSympHom (ι := ι))
  rw [Finset.noncommProd_eq_prod] at h
  have h' := congrArg Multiplicative.toAdd h
  change (L.word c).toSymp = _ at h'
  rw [h', toAdd_prod]
  refine Finset.sum_congr rfl fun k _ => ?_
  change (L.factor c k).toSymp = _
  unfold factor
  rcases F2.eq_zero_or_eq_one (c k) with h | h <;> simp [h]

variable [DecidableEq ι] [DecidableEq κ]

/-- **The layer as a matrix on data and ancilla**: on the ancilla basis state `c` it applies the
data operator `word c`. -/
noncomputable def lin : ((ι ⊕ κ → F2) → ℂ) →ₗ[ℂ] ((ι ⊕ κ → F2) → ℂ) where
  toFun f t := (Pauli.toMatrix (L.word fun k => t (Sum.inr k)) *ᵥ
    fun d => f (Sum.elim d fun k => t (Sum.inr k))) fun i => t (Sum.inl i)
  map_add' f g := by
    funext t
    simp only [Pi.add_apply]
    exact congrFun (Matrix.mulVec_add _ (fun d => f _) (fun d => g _)) _
  map_smul' c f := by
    funext t
    simp only [Pi.smul_apply, RingHom.id_apply]
    exact congrFun (Matrix.mulVec_smul _ c (fun d => f _)) _

/-- The matrix of the layer. -/
noncomputable def mat : Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ :=
  LinearMap.toMatrix' L.lin

theorem mat_mulVec_sumElim (f : (ι ⊕ κ → F2) → ℂ) (d : ι → F2) (c : κ → F2) :
    (L.mat *ᵥ f) (Sum.elim d c) =
      (Pauli.toMatrix (L.word c) *ᵥ fun d' => f (Sum.elim d' c)) d := by
  rw [mat, LinearMap.toMatrix'_mulVec]
  rfl

/-- The commutation bits of a data Pauli operator with the controlled operators. -/
def omega (P : Pauli ι) (k : κ) : F2 := Symp.form (L.op k).toSymp P.toSymp

/-- **The conjugate of a Pauli operator by the layer** (up to phase): `X` errors of the ancilla
copy the controlled operators onto the data, and data errors anticommuting with a controlled
operator put a `Z` error on its control. -/
noncomputable def conj (R : Pauli (ι ⊕ κ)) : Pauli (ι ⊕ κ) :=
  ⟨Sum.elim (pullP0 Sum.inl R * L.word fun k => R.x (Sum.inr k)).x fun k => R.x (Sum.inr k),
    Sum.elim (pullP0 Sum.inl R * L.word fun k => R.x (Sum.inr k)).z
      ((fun k => R.z (Sum.inr k)) + L.omega (pullP0 Sum.inl R)), 0⟩

omit [DecidableEq ι] [DecidableEq κ] in
theorem form_word (c : κ → F2) (P : Pauli ι) :
    Symp.form (L.word c).toSymp P.toSymp = c ⬝ᵥ L.omega P := by
  rw [toSymp_word, map_sum, dotProduct, LinearMap.sum_apply]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, omega]

/-- **Pushing a Pauli operator through the layer**: `U R = λ R' U` with `R' = conj R`. -/
theorem mat_mulVec_toMatrix (R : Pauli (ι ⊕ κ)) :
    ∃ c : ℂ, ∀ f : (ι ⊕ κ → F2) → ℂ,
      L.mat *ᵥ (Pauli.toMatrix R *ᵥ f) = c • (Pauli.toMatrix (L.conj R) *ᵥ (L.mat *ᵥ f)) := by
  set Rd := pullP0 Sum.inl R
  set xa : κ → F2 := fun k => R.x (Sum.inr k)
  set za : κ → F2 := fun k => R.z (Sum.inr k)
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp (Rd * L.word xa)
  refine ⟨Pauli.phaseChar R.phase * μ * sgn (L.omega Rd ⬝ᵥ xa), fun f => ?_⟩
  funext t
  rw [eq_sumElim t]
  set d : ι → F2 := fun i => t (Sum.inl i)
  set c : κ → F2 := fun k => t (Sum.inr k)
  have hvec : (fun d' => (Pauli.toMatrix R *ᵥ f) (Sum.elim d' c)) =
      (Pauli.phaseChar R.phase * sgn (za ⬝ᵥ (c + xa))) •
        (Pauli.toMatrix Rd *ᵥ fun d'' => f (Sum.elim d'' (c + xa))) := by
    funext d'
    rw [toMatrix_mulVec_sumElim]
    rfl
  have hw : L.word c = L.word xa * L.word (c + xa) := by
    rw [← word_add]
    congr 1
    funext k
    simp only [Pi.add_apply]
    rw [add_comm (c k), ← add_assoc, f2_add_self, zero_add]
  have hU : (fun d'' => (L.mat *ᵥ f) (Sum.elim d'' (c + xa))) =
      Pauli.toMatrix (L.word (c + xa)) *ᵥ fun d'' => f (Sum.elim d'' (c + xa)) := by
    funext d''
    rw [mat_mulVec_sumElim]
  set V := (Rd * L.word xa).toSymp
  have key : Pauli.toMatrix (L.word c) * Pauli.toMatrix Rd =
      (sgn (c ⬝ᵥ L.omega Rd) * μ) • (Pauli.toMatrix (GenPauli.ofSymp V) *
        Pauli.toMatrix (L.word (c + xa))) := by
    rw [toMatrix_mul_toMatrix, form_word, hw, map_mul, ← Matrix.mul_assoc, ← map_mul, hμ,
      Matrix.smul_mul, smul_smul]
  have lhs : (L.mat *ᵥ (Pauli.toMatrix R *ᵥ f)) (Sum.elim d c) =
      Pauli.phaseChar R.phase * sgn (za ⬝ᵥ (c + xa)) * (sgn (c ⬝ᵥ L.omega Rd) * μ) *
        (Pauli.toMatrix (GenPauli.ofSymp V) *ᵥ
          fun d'' => (L.mat *ᵥ f) (Sum.elim d'' (c + xa))) d := by
    rw [mat_mulVec_sumElim, hvec, Matrix.mulVec_smul, Matrix.mulVec_mulVec, key,
      Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, ← hU, Pi.smul_apply, Pi.smul_apply,
      smul_eq_mul, smul_eq_mul]
    ring
  have rhs : (Pauli.toMatrix (L.conj R) *ᵥ (L.mat *ᵥ f)) (Sum.elim d c) =
      sgn ((za + L.omega Rd) ⬝ᵥ (c + xa)) * (Pauli.toMatrix (GenPauli.ofSymp V) *ᵥ
        fun d'' => (L.mat *ᵥ f) (Sum.elim d'' (c + xa))) d := by
    rw [toMatrix_mulVec_sumElim]
    have hp : (L.conj R).phase = 0 := rfl
    rw [hp, AddChar.map_zero_eq_one, one_mul]
    rfl
  rw [Pi.smul_apply, smul_eq_mul, lhs, rhs, add_dotProduct, sgn_add, dotProduct_add (L.omega Rd),
    sgn_add, dotProduct_comm c]
  have h1 := sgn_mul_self (L.omega Rd ⬝ᵥ xa)
  linear_combination (-(Pauli.phaseChar R.phase * μ * sgn (za ⬝ᵥ (c + xa))) *
    sgn (L.omega Rd ⬝ᵥ c) * (Pauli.toMatrix (GenPauli.ofSymp V) *ᵥ
      fun d'' => (L.mat *ᵥ f) (Sum.elim d'' (c + xa))) d) * h1

end CtrlLayer

end Ctrl

/-! ### Transported Pauli operators of a cat-state circuit -/

section Push

variable {ι κ : Type*} [DecidableEq ι] [Fintype κ]

/-- The controlled Paulis of the cat qubits, added up along an `X` pattern `c`, give the mask
of `c`. -/
theorem sum_smul_push_mask [DecidableEq κ] (pos : κ → ι) (c : κ → F2) (v : Symp κ F2) :
    ∑ k, c k • push pos (mask (Pi.single k 1) v) = push pos (mask c v) := by
  simp_rw [← map_smul (push pos)]
  rw [← map_sum (push pos)]
  congr 1
  apply Symp.ext_xz <;> funext j <;>
    simp [mask, Finset.sum_apply, Pi.single_apply, Pi.mul_apply]

/-- The commutation bit of a data frame with the Pauli controlled by cat qubit `k`. -/
theorem form_push_mask_single [Fintype ι] [DecidableEq κ] {pos : κ → ι} (v : Symp κ F2)
    (e : Symp ι F2) (k : κ) :
    Symp.form (push pos (mask (Pi.single k 1) v)) e =
      Symp.z e (pos k) * Symp.x v k + Symp.x e (pos k) * Symp.z v k := by
  rw [Symp.form_comm, form_push, Finset.sum_eq_single k]
  · simp [mask]
  · intro k' _ hk'
    simp [mask, hk']
  · intro h
    exact absurd (Finset.mem_univ k) h

/-- Transport along an injective map: the value at `pos k`. -/
theorem push_apply_pos {pos : κ → ι} (hpos : Function.Injective pos) (w : Symp κ F2) (k : κ) :
    Symp.x (push pos w) (pos k) = Symp.x w k ∧ Symp.z (push pos w) (pos k) = Symp.z w k := by
  have hf : univ.filter (fun k' => pos k' = pos k) = {k} := by
    ext k'
    simp [hpos.eq_iff]
  exact ⟨by rw [x_push, hf, Finset.sum_singleton], by rw [z_push, hf, Finset.sum_singleton]⟩

/-- Transport vanishes off the image. -/
theorem push_apply_of_notMem {pos : κ → ι} (w : Symp κ F2) {i : ι} (hi : ∀ k, pos k ≠ i) :
    Symp.x (push pos w) i = 0 ∧ Symp.z (push pos w) i = 0 := by
  have hf : univ.filter (fun k' => pos k' = i) = ∅ := by
    ext k'
    simp [hi k']
  exact ⟨by rw [x_push, hf, Finset.sum_empty], by rw [z_push, hf, Finset.sum_empty]⟩

end Push

/-! ### One ancilla-assisted step: preparation, controlled layer, faults, `X` readout -/

section Step

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **The transversal `X` readout of the ancilla**, keeping the data: with the record `r`,
`Ψ ↦ ∑_c ⟨r| H^{⊗κ} |c⟩ Ψ(·, c)`. -/
noncomputable def contractXLin (r : κ → F2) :
    ((ι ⊕ κ → F2) → ℂ) →ₗ[ℂ] ((ι → F2) → ℂ) where
  toFun Ψ d := ∑ c, hadRow r c * Ψ (Sum.elim d c)
  map_add' Ψ Ψ' := by
    funext d
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' a Ψ := by
    funext d
    simp [Finset.mul_sum, mul_left_comm]

/-- The Kraus operator of the transversal `X` readout of the ancilla with the record `r`. -/
noncomputable def contractX (r : κ → F2) : Matrix (ι → F2) (ι ⊕ κ → F2) ℂ :=
  LinearMap.toMatrix' (contractXLin r)

theorem contractX_mulVec (r : κ → F2) (Ψ : (ι ⊕ κ → F2) → ℂ) (d : ι → F2) :
    (contractX r *ᵥ Ψ) d = ∑ c, hadRow r c * Ψ (Sum.elim d c) := by
  rw [contractX, LinearMap.toMatrix'_mulVec]
  rfl

/-- The data block of a Pauli operator on data and ancilla, as a symplectic vector. -/
def dataSymp (P : Pauli (ι ⊕ κ)) : Symp ι F2 :=
  Symp.mk (fun i => P.x (Sum.inl i)) (fun i => P.z (Sum.inl i))

/-- **Pauli operators before the `X` readout of the ancilla**: they shift the record by their
ancilla `Z` part, contribute a sign independent of the state and act on the data by their data
part (without phase). -/
theorem contractX_mulVec_toMatrix (r : κ → F2) (P : Pauli (ι ⊕ κ)) (Ψ : (ι ⊕ κ → F2) → ℂ) :
    contractX r *ᵥ (Pauli.toMatrix P *ᵥ Ψ) =
      (Pauli.phaseChar P.phase * sgn (r ⬝ᵥ fun k => P.x (Sum.inr k))) •
        (Pauli.toMatrix (GenPauli.ofSymp (dataSymp P)) *ᵥ
          (contractX (r + fun k => P.z (Sum.inr k)) *ᵥ Ψ)) := by
  funext d
  set xa : κ → F2 := fun k => P.x (Sum.inr k)
  set za : κ → F2 := fun k => P.z (Sum.inr k)
  set xd : ι → F2 := fun i => P.x (Sum.inl i)
  set zd : ι → F2 := fun i => P.z (Sum.inl i)
  rw [contractX_mulVec, Pi.smul_apply, smul_eq_mul, toMatrix_mulVec_apply, contractX_mulVec]
  have hx : P.x = Sum.elim xd xa := eq_sumElim P.x
  have hz : P.z = Sum.elim zd za := eq_sumElim P.z
  simp only [toMatrix_mulVec_apply, hx, hz, sumElim_add, dotProduct_sumElim, Sum.elim_inl,
    Sum.elim_inr]
  rw [← Equiv.sum_comp (Equiv.addRight xa), Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [Equiv.coe_addRight, add_assoc, f2_add_self, add_zero, dataSymp, GenPauli.ofSymp_phase,
    GenPauli.ofSymp_x, GenPauli.ofSymp_z, Symp.x_mk, Symp.z_mk, AddChar.map_zero_eq_one, one_mul,
    hadRow_add_right, hadRow_add_left, sgn_add]
  ring

/-- The readout of a product state: the amplitude of the record on the ancilla state times the
data state. -/
theorem contractX_mulVec_tensor (r : κ → F2) (χ : (ι → F2) → ℂ) (ζ : (κ → F2) → ℂ) :
    contractX r *ᵥ tensor (Equiv.refl (ι ⊕ κ)) χ ζ = ampX r ζ • χ := by
  funext d
  rw [contractX_mulVec, Pi.smul_apply, smul_eq_mul, ampX, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [tensor, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr]
  ring

/-- **The ancilla attached to the data**: the matrix of `χ ↦ χ ⊗ ζ`, linear in `ζ`. -/
noncomputable def embedX : ((κ → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ κ → F2) (ι → F2) ℂ where
  toFun ζ := Matrix.of fun t d =>
    if (fun i => t (Sum.inl i)) = d then ζ (fun k => t (Sum.inr k)) else 0
  map_add' ζ ζ' := by
    ext t d
    simp only [Matrix.of_apply, Pi.add_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c ζ := by
    ext t d
    simp only [Matrix.of_apply, Pi.smul_apply, Matrix.smul_apply, RingHom.id_apply]
    split_ifs <;> simp

omit [Fintype κ] [DecidableEq κ] in
theorem embedX_mulVec (ζ : (κ → F2) → ℂ) (χ : (ι → F2) → ℂ) :
    embedX ζ *ᵥ χ = tensor (Equiv.refl (ι ⊕ κ)) χ ζ := by
  funext t
  simp only [Matrix.mulVec, dotProduct, embedX, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, tensor,
    Equiv.refl_apply]
  ring

/-- **The ideal controlled layer leaves `χ ⊗ ζ` invariant** when every data operator `word c`
for an ancilla basis state `c` in the support of `ζ` fixes `χ`. -/
theorem CtrlLayer.mat_mulVec_tensor (L : CtrlLayer ι κ) {χ : (ι → F2) → ℂ}
    {ζ : (κ → F2) → ℂ} (h : ∀ c, ζ c ≠ 0 → Pauli.toMatrix (L.word c) *ᵥ χ = χ) :
    L.mat *ᵥ tensor (Equiv.refl (ι ⊕ κ)) χ ζ = tensor (Equiv.refl (ι ⊕ κ)) χ ζ := by
  funext t
  rw [eq_sumElim t, L.mat_mulVec_sumElim]
  simp only [tensor, Equiv.refl_apply, Sum.elim_inl, Sum.elim_inr]
  by_cases hc : ζ (fun k => t (Sum.inr k)) = 0
  · have h0 : (fun d' => χ d' * ζ fun k => t (Sum.inr k)) = 0 := by
      funext d'
      rw [hc, mul_zero]
      rfl
    rw [h0, Matrix.mulVec_zero, hc, mul_zero]
    rfl
  · have h' : (fun d' => χ d' * ζ fun k => t (Sum.inr k)) =
        (ζ fun k => t (Sum.inr k)) • χ := by
      funext d'
      rw [Pi.smul_apply, smul_eq_mul, mul_comm]
    rw [h', Matrix.mulVec_smul, h _ hc, Pi.smul_apply, smul_eq_mul, mul_comm]

/-- The input Pauli operator of a step: the data frame `e` and the ancilla frame `a`. -/
def inPauli (e : Symp ι F2) (a : Symp κ F2) : Pauli (ι ⊕ κ) :=
  glueP (Equiv.refl (ι ⊕ κ)) (GenPauli.ofSymp e) (GenPauli.ofSymp a)

/-- The total Pauli operator of a branch of a step pushed to the readout: the input frames, the
controlled layer, the gate faults `G` and the readout faults `M`. -/
noncomputable def stepTotal (L : CtrlLayer ι κ) (G M : Pauli (ι ⊕ κ)) (e : Symp ι F2)
    (a : Symp κ F2) : Pauli (ι ⊕ κ) :=
  M * (G * L.conj (inPauli e a))

/-- **One step on a Pauli branch, in Hilbert space.** With the data frame `e` on `χ`, the
ancilla frame `a` on `ζ`, the gate faults `G` and the readout faults `M`, the step maps
`χ` to an amplitude (independent of `χ`) times the frame state of the data part of the total
Pauli operator; the amplitude contains the amplitude of the shifted record on `ζ`. -/
theorem step_chain (L : CtrlLayer ι κ) (r : κ → F2) (ζ : (κ → F2) → ℂ) (G M : Pauli (ι ⊕ κ))
    (e : Symp ι F2) (a : Symp κ F2) :
    ∃ c : ℂ, ∀ χ : (ι → F2) → ℂ, (∀ c', ζ c' ≠ 0 → Pauli.toMatrix (L.word c') *ᵥ χ = χ) →
      contractX r *ᵥ (Pauli.toMatrix M *ᵥ (Pauli.toMatrix G *ᵥ (L.mat *ᵥ
        tensor (Equiv.refl (ι ⊕ κ)) (frameState e χ) (frameState a ζ)))) =
        (c * ampX (r + fun k => (stepTotal L G M e a).z (Sum.inr k)) ζ) •
          frameState (dataSymp (stepTotal L G M e a)) χ := by
  simp only [stepTotal]
  obtain ⟨c₁, hc₁⟩ := L.mat_mulVec_toMatrix (inPauli e a)
  refine ⟨c₁ * (Pauli.phaseChar (stepTotal L G M e a).phase *
    sgn (r ⬝ᵥ fun k => (stepTotal L G M e a).x (Sum.inr k))), fun χ hχ => ?_⟩
  rw [frameState, frameState, toMatrix_glueP_mulVec_tensor (Equiv.refl (ι ⊕ κ)) _
    (GenPauli.ofSymp_phase a), ← inPauli, hc₁, L.mat_mulVec_tensor hχ, Matrix.mulVec_smul,
    Matrix.mulVec_smul, Matrix.mulVec_smul, toMatrix_mulVec_toMatrix, toMatrix_mulVec_toMatrix,
    ← stepTotal, contractX_mulVec_toMatrix, contractX_mulVec_tensor, Matrix.mulVec_smul,
    smul_smul, smul_smul, frameState, mul_assoc M]
  rfl

end Step

/-! ### The step as a circuit with locations -/

section StepGadget

variable {ι κ Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

open Classical in
/-- **The ideal state of a binary linear code** (unnormalized): the uniform superposition of its
words. For the repetition code `{0, 1}` it is the cat state `|0…0⟩ + |1…1⟩`; for `C_X` it is
`|0̄⟩` of a CSS code. -/
noncomputable def subState (A : Submodule F2 (κ → F2)) : (κ → F2) → ℂ :=
  fun x => if x ∈ A then 1 else 0

/-- **The transversal `X` readout of the state of a code only gives words of its dual.** -/
theorem mem_dual_of_ampX_subState_ne_zero {A : Submodule F2 (κ → F2)} {m : κ → F2}
    (h : ampX m (subState A) ≠ 0) : m ∈ LinearCode.dual A := by
  classical
  by_contra hm
  rw [LinearCode.mem_dual] at hm
  push Not at hm
  obtain ⟨c, hc, hmc⟩ := hm
  apply h
  have hneg : ampX m (subState A) = -ampX m (subState A) := by
    conv_lhs => rw [ampX, ← Equiv.sum_comp (Equiv.addRight c)]
    rw [ampX, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hmem : a + c ∈ A ↔ a ∈ A :=
      ⟨fun h' => by simpa [add_assoc, f2_add_self] using A.add_mem h' hc,
        fun h' => A.add_mem h' hc⟩
    simp only [Equiv.coe_addRight, hadRow_add_right, subState, hmem,
      dotProduct_comm m c, F2.eq_one_of_ne_zero hmc, sgn_one]
    ring
  exact CharZero.eq_neg_self_iff.1 hneg

/-- The locations of one step: those of the ancilla preparation, one controlled gate and one
readout location per ancilla qubit. -/
abbrev StepLoc (Lc κ : Type*) := Lc ⊕ (κ ⊕ κ)

/-- The qubits of the locations of one step (data `Sum.inl`, ancilla `Sum.inr`): the gate of
ancilla qubit `k` acts on it and on the data qubit `pos k`. -/
def stepSupp (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (pos : κ → ι) :
    StepLoc Lc κ → Finset (ι ⊕ κ)
  | Sum.inl l => (Pc.supp l).image Sum.inr
  | Sum.inr (Sum.inl k) => {Sum.inl (pos k), Sum.inr k}
  | Sum.inr (Sum.inr k) => {Sum.inr k}

/-- A layer of fault locations on the register `Q` after the matrix `F`. -/
noncomputable def layerQ {Q L : Type*} [Fintype Q] [DecidableEq Q] [Fintype L]
    (F : Matrix (Q → F2) (Q → F2) ℂ) :
    MultilinearMap (RingHom.id ℂ) (fun _ : L => Matrix (Q → F2) (Q → F2) ℂ)
      (Matrix (Q → F2) (Q → F2) ℂ) :=
  (LinearMap.mulRight ℂ F).compMultilinearMap (prodML L _)

theorem layerQ_pauli {Q L : Type*} [Fintype Q] [DecidableEq Q] [Fintype L]
    (F : Matrix (Q → F2) (Q → F2) ℂ) (P : L → Pauli Q) :
    layerQ F (fun i => Pauli.toMatrix (P i)) = Pauli.toMatrix (lprod P) * F := by
  rw [layerQ, LinearMap.compMultilinearMap_apply, prodML_toMatrix_lprod]
  rfl

/-- Sequential composition `(A, B) ↦ B A` on a register. -/
noncomputable def seqBilQ {Q : Type*} [Fintype Q] [DecidableEq Q] :
    Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ]
      Matrix (Q → F2) (Q → F2) ℂ :=
  (LinearMap.mul ℂ _).flip

/-- The bilinear map `(ζ, M) ↦ K_r M (· ⊗ ζ)` of a step with the record `r`. -/
noncomputable def stepBil (r : κ → F2) :
    ((κ → F2) → ℂ) →ₗ[ℂ] Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ →ₗ[ℂ]
      Matrix (ι → F2) (ι → F2) ℂ :=
  LinearMap.mk₂ ℂ (fun ζ M => contractX r * M * embedX ζ)
    (fun ζ ζ' M => by rw [map_add, Matrix.mul_add])
    (fun c ζ M => by rw [map_smul, Matrix.mul_smul])
    (fun ζ M M' => by rw [Matrix.mul_add, Matrix.add_mul])
    (fun c ζ M => by rw [Matrix.mul_smul, Matrix.smul_mul])

/-- **One ancilla-assisted step as a circuit** with the record `r` of the ancilla readout: the
preparation circuit `Pc` of the ancilla, the controlled layer `L` (gate of ancilla qubit `k` on
the data qubit `pos k`), its faults, the faults before the readout and the transversal `X`
readout of the ancilla. Its value is the Kraus operator from the data block to itself. -/
noncomputable def stepGadget (L : CtrlLayer ι κ) (pos : κ → ι)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (r : κ → F2) :
    LocGadget (ι ⊕ κ) (StepLoc Lc κ) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := stepSupp Pc pos
  eval := mlSumElim (stepBil r) (Pc.eval.compLinearMap fun _ => restrictLin Sum.inr)
    (mlSumElim seqBilQ (layerQ L.mat) (layerQ 1))

theorem stepGadget_pauliBranch (L : CtrlLayer ι κ) (pos : κ → ι)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (r : κ → F2) (Pf : StepLoc Lc κ → Pauli (ι ⊕ κ)) :
    (stepGadget L pos Pc r).pauliBranch Pf =
      contractX r * (Pauli.toMatrix (lprod fun k => Pf (Sum.inr (Sum.inr k))) * 1 *
        (Pauli.toMatrix (lprod fun k => Pf (Sum.inr (Sum.inl k))) * L.mat)) *
        embedX (Pc.eval fun l => restrictLin Sum.inr (Pauli.toMatrix (Pf (Sum.inl l)))) := by
  simp only [LocGadget.pauliBranch, stepGadget, mlSumElim_apply, seqBilQ, LinearMap.flip_apply,
    LinearMap.mul_apply', layerQ_pauli, stepBil, LinearMap.mk₂_apply,
    MultilinearMap.compLinearMap_apply]

end StepGadget

/-! ### The step realizes the frame cat-state measurement -/

section StepReal

variable {ι κ Lc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- A Pauli operator vanishes at every qubit outside its support. -/
theorem pauli_eq_zero_of_support {Q : Type*} [Fintype Q] {P : Pauli Q} {q : Q} (h : q ∉ P.support) :
    P.x q = 0 ∧ P.z q = 0 := by
  rw [GenPauli.mem_support] at h
  push Not at h
  exact h

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The input Pauli operator restricted to the data is the data frame. -/
theorem pullP0_inPauli (e : Symp ι F2) (a : Symp κ F2) :
    pullP0 Sum.inl (inPauli e a) = GenPauli.ofSymp e :=
  rfl

/-- The data part of the conjugated input: the data frame and the controlled Paulis of the
ancilla `X` errors. -/
theorem conj_inPauli_data (L : CtrlLayer ι κ) (C : CatCircuit ι κ)
    (hLC : ∀ k, (L.op k).toSymp = push C.pos (mask (Pi.single k 1) C.ctrl))
    (e : Symp ι F2) (a : Symp κ F2) :
    (pullP0 Sum.inl (inPauli e a) * L.word (Symp.x a)).toSymp =
      e + push C.pos (mask (Symp.x a) C.ctrl) := by
  rw [GenPauli.toSymp_mul, pullP0_inPauli, GenPauli.toSymp_ofSymp, CtrlLayer.toSymp_word]
  simp_rw [hLC]
  rw [sum_smul_push_mask]

/-- The commutation bits of the data frame with the controlled Paulis. -/
theorem omega_inPauli (L : CtrlLayer ι κ) (C : CatCircuit ι κ)
    (hLC : ∀ k, (L.op k).toSymp = push C.pos (mask (Pi.single k 1) C.ctrl))
    (e : Symp ι F2) (a : Symp κ F2) (k : κ) :
    L.omega (pullP0 Sum.inl (inPauli e a)) k =
      Symp.z e (C.pos k) * Symp.x C.ctrl k + Symp.x e (C.pos k) * Symp.z C.ctrl k := by
  rw [CtrlLayer.omega, hLC, pullP0_inPauli, GenPauli.toSymp_ofSymp, form_push_mask_single]

/-- **The Pauli branches of a step realize the frame cat-state measurement step.** Let the
controlled layer `L` implement the cat-state circuit `C` (ancilla qubit `k` controls a Pauli on
the data qubit `C.pos k` whose vector is that of `C.ctrl` at `k`), let the data operators of the
layer on the words of the code `A` fix the vectors `X`, and let the Pauli branches of the
ancilla preparation `Pc` realize a frame preparation gadget `Ga` of the state of `A`. Then every
Pauli branch of the step with the record `r` realizes the frame step `C.dataOut` with as many
faults as faulty locations: when its amplitude does not vanish, the record shifted by the
ancilla `Z` frame (`C.catZ` and the readout flips) is a word of the dual of `A`. -/
theorem stepGadget_realizes (L : CtrlLayer ι κ) (C : CatCircuit ι κ)
    (hLC : ∀ k, (L.op k).toSymp = push C.pos (mask (Pi.single k 1) C.ctrl))
    (A : Submodule F2 (κ → F2)) {X : Set ((ι → F2) → ℂ)}
    (hX : ∀ χ ∈ X, ∀ c ∈ A, Pauli.toMatrix (L.word c) *ᵥ χ = χ)
    {Φa : Type*} {Ga : PrepGadget κ Φa} {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Ga Ψ.card (subState A) (Pc.pauliBranch Pf))
    (r : κ → F2) {Φ : Finset (StepLoc Lc κ)} {Pf : StepLoc Lc κ → Pauli (ι ⊕ κ)}
    (hPf : (stepGadget L C.pos Pc r).IsPauliFault Φ Pf) :
    RealizesTr X (fun e (b : Φa × CatFaults κ) => C.dataOut e (Ga.out b.1) b.2)
      (fun e b => (r + fun k => C.catZ e (Ga.out b.1) b.2 k + b.2.flip k) ∈ LinearCode.dual A)
      (fun b => Ga.faults b.1 + b.2.count) Φ.card
      ((stepGadget L C.pos Pc r).pauliBranch Pf) := by
  obtain ⟨hPf1, hPf2⟩ := hPf
  obtain ⟨hF, hr⟩ := restrict_pauli Pc Sum.inr_injective (Pf := fun l => Pf (Sum.inl l))
    (Φ' := Φ.toLeft) (fun l hl => hPf1 _ (by simpa using hl))
    (fun l hl => hPf2 _ (by simpa using hl))
  obtain ⟨φa, hφa, cα, hα⟩ := hPc _ _ hF
  set G := lprod fun k => Pf (Sum.inr (Sum.inl k))
  set Mf := lprod fun k => Pf (Sum.inr (Sum.inr k))
  have hG : ∀ q ∈ G.support, ∃ k ∈ Φ.toRight.toLeft,
      q ∈ ({Sum.inl (C.pos k), Sum.inr k} : Finset (ι ⊕ κ)) :=
    fun q hq => mem_support_lprod (supp := fun k => {Sum.inl (C.pos k), Sum.inr k})
      (fun k hk => hPf1 _ (by simpa using hk)) (fun k hk => hPf2 _ (by simpa using hk)) hq
  have hM : ∀ q ∈ Mf.support, ∃ k ∈ Φ.toRight.toRight, q ∈ ({Sum.inr k} : Finset (ι ⊕ κ)) :=
    fun q hq => mem_support_lprod (supp := fun k => {Sum.inr k})
      (fun k hk => hPf1 _ (by simpa using hk)) (fun k hk => hPf2 _ (by simpa using hk)) hq
  have hGd : ∀ i, (∀ k, C.pos k ≠ i) → G.x (Sum.inl i) = 0 ∧ G.z (Sum.inl i) = 0 := by
    intro i hi
    refine pauli_eq_zero_of_support fun hq => ?_
    obtain ⟨k, -, hk⟩ := hG _ hq
    simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, reduceCtorEq,
      or_false] at hk
    exact hi k hk.symm
  have hGk : ∀ k ∉ Φ.toRight.toLeft, (G.x (Sum.inl (C.pos k)) = 0 ∧
      G.z (Sum.inl (C.pos k)) = 0) ∧ (G.x (Sum.inr k) = 0 ∧ G.z (Sum.inr k) = 0) := by
    intro k hk
    constructor <;> refine pauli_eq_zero_of_support fun hq => ?_ <;>
      obtain ⟨k', hk', hq'⟩ := hG _ hq <;>
      simp only [Finset.mem_insert, Finset.mem_singleton, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq, or_false, false_or, C.pos_injective.eq_iff] at hq' <;>
      exact hk (hq' ▸ hk')
  have hMd : ∀ i, Mf.x (Sum.inl i) = 0 ∧ Mf.z (Sum.inl i) = 0 := fun i =>
    pauli_eq_zero_of_support fun hq => by
      obtain ⟨k, -, hk⟩ := hM _ hq
      simp at hk
  have hMk : ∀ k ∉ Φ.toRight.toRight, Mf.z (Sum.inr k) = 0 := fun k hk =>
    (pauli_eq_zero_of_support fun hq => by
      obtain ⟨k', hk', hq'⟩ := hM _ hq
      simp only [Finset.mem_singleton, Sum.inr.injEq] at hq'
      exact hk (hq' ▸ hk')).2
  -- the frame branch
  set ψ : CatFaults κ := ⟨Symp.mk (fun k => G.x (Sum.inr k)) (fun k => G.z (Sum.inr k)),
    Symp.mk (fun k => G.x (Sum.inl (C.pos k))) (fun k => G.z (Sum.inl (C.pos k))),
    fun k => Mf.z (Sum.inr k)⟩ with hψ
  have hcount : Ga.faults φa + ψ.count ≤ Φ.card := by
    have h1 : (Symp.support ψ.gateCat ∪ Symp.support ψ.gateData).card ≤
        Φ.toRight.toLeft.card := by
      refine Finset.card_le_card fun k hk => ?_
      by_contra hk'
      have h := hGk k hk'
      simp only [Finset.mem_union, Symp.mem_support, hψ] at hk
      simp [h.1.1, h.1.2, h.2.1, h.2.2] at hk
    have h2 : hammingNorm ψ.flip ≤ Φ.toRight.toRight.card :=
      hammingNorm_le_card_of_forall _ fun k hk => hMk k hk
    have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
    have h4 : #Φ.toRight.toLeft + #Φ.toRight.toRight = #Φ.toRight :=
      Finset.card_toLeft_add_card_toRight (u := Φ.toRight)
    unfold CatFaults.count
    omega
  -- the data part of the gate faults
  have hGdata : ∀ i, G.x (Sum.inl i) = Symp.x (push C.pos ψ.gateData) i ∧
      G.z (Sum.inl i) = Symp.z (push C.pos ψ.gateData) i := by
    intro i
    by_cases hi : ∃ k, C.pos k = i
    · obtain ⟨k, rfl⟩ := hi
      obtain ⟨h1, h2⟩ := push_apply_pos C.pos_injective ψ.gateData k
      rw [h1, h2]
      exact ⟨rfl, rfl⟩
    · push Not at hi
      obtain ⟨h1, h2⟩ := push_apply_of_notMem (pos := C.pos) ψ.gateData hi
      rw [h1, h2]
      exact hGd i hi
  intro e
  refine ⟨(φa, ψ), hcount, ?_⟩
  obtain ⟨c₂, hc₂⟩ := step_chain L r (subState A) G Mf e (Ga.out φa)
  have hconjd := conj_inPauli_data L C hLC e (Ga.out φa)
  have hz : (fun k => (stepTotal L G Mf e (Ga.out φa)).z (Sum.inr k)) =
      fun k => C.catZ e (Ga.out φa) ψ k + ψ.flip k := by
    funext k
    simp only [stepTotal, GenPauli.mul_z, Pi.add_apply, CtrlLayer.conj, Sum.elim_inr,
      omega_inPauli L C hLC, CatCircuit.catZ, hψ, Symp.z_mk]
    change Mf.z (Sum.inr k) + (G.z (Sum.inr k) + (Symp.z (Ga.out φa) k + _)) = _
    ring
  have hdata : dataSymp (stepTotal L G Mf e (Ga.out φa)) = C.dataOut e (Ga.out φa) ψ := by
    have hx := congrArg Symp.x hconjd
    have hz' := congrArg Symp.z hconjd
    rw [GenPauli.x_toSymp] at hx
    rw [GenPauli.z_toSymp] at hz'
    apply Symp.ext_xz <;> funext i
    · have := congrFun hx i
      simp only [dataSymp, Symp.x_mk, stepTotal, GenPauli.mul_x, Pi.add_apply, CtrlLayer.conj,
        Sum.elim_inl, (hMd i).1, (hGdata i).1, CatCircuit.dataOut, map_add]
      change 0 + (_ + (pullP0 Sum.inl (inPauli e (Ga.out φa)) *
        L.word (Symp.x (Ga.out φa))).x i) = _
      rw [this, map_add, Pi.add_apply]
      ring
    · have := congrFun hz' i
      simp only [dataSymp, Symp.z_mk, stepTotal, GenPauli.mul_z, Pi.add_apply, CtrlLayer.conj,
        Sum.elim_inl, (hMd i).2, (hGdata i).2, CatCircuit.dataOut, map_add]
      change 0 + (_ + (pullP0 Sum.inl (inPauli e (Ga.out φa)) *
        L.word (Symp.x (Ga.out φa))).z i) = _
      rw [this, map_add, Pi.add_apply]
      ring
  refine ⟨cα * (c₂ * ampX (r + fun k => (stepTotal L G Mf e (Ga.out φa)).z (Sum.inr k))
    (subState A)), fun hc => ?_, fun χ hχ => ?_⟩
  · have := mem_dual_of_ampX_subState_ne_zero (right_ne_zero_of_mul (right_ne_zero_of_mul hc))
    rwa [hz] at this
  · have hχ' : ∀ c', subState A c' ≠ 0 → Pauli.toMatrix (L.word c') *ᵥ χ = χ := by
      intro c' hc'
      refine hX χ hχ c' ?_
      by_contra hA
      exact hc' (by simp [subState, hA])
    have hanc : Pc.eval (fun l => restrictLin Sum.inr (Pauli.toMatrix (Pf (Sum.inl l)))) =
        cα • frameState (Ga.out φa) (subState A) := by
      rw [← hα]
      exact congrArg Pc.eval hr
    rw [stepGadget_pauliBranch, hanc, map_smul, Matrix.mul_smul, Matrix.smul_mulVec,
      Matrix.mul_one, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, embedX_mulVec, hc₂ χ hχ', hdata, smul_smul]

end StepReal

/-! ### Composition tools -/

section Compose

variable {ι β : Type*} [Fintype ι] [DecidableEq ι]

/-- `seqGadget_realizes` as a realization of one frame transition, the whole trajectory. -/
theorem seqGadget_realizesTr {Q L : Type*} [Fintype Q] [DecidableEq Q] [Nonempty β]
    (X : Set ((ι → F2) → ℂ)) (G : ℕ → LocGadget Q L (Matrix (ι → F2) (ι → F2) ℂ))
    (T : ℕ → Symp ι F2 → β → Symp ι F2) (ok : ℕ → Symp ι F2 → β → Prop) (f : ℕ → β → ℕ)
    (hG : ∀ n (Φ : Finset L) (Pf : L → Pauli Q), (G n).IsPauliFault Φ Pf →
      RealizesTr X (T n) (ok n) (f n) Φ.card ((G n).pauliBranch Pf))
    (n : ℕ) {Φ : Finset (SeqLoc L n)} {Pf : SeqLoc L n → Pauli Q}
    (hPf : (seqGadget G n).IsPauliFault Φ Pf) :
    RealizesTr X (fun e (ψ : ℕ → β) => genTraj T e ψ n)
      (fun e ψ => ∀ j < n, ok j (genTraj T e ψ j) (ψ j))
      (fun ψ => ∑ j ∈ range n, f j (ψ j)) Φ.card ((seqGadget G n).pauliBranch Pf) :=
  fun e => seqGadget_realizes X G T ok f hG n Φ Pf hPf e

/-- **One circuit after another**, both from the data block to itself. -/
noncomputable def thenGadget {Q L₁ L₂ : Type*} [Fintype Q] [DecidableEq Q]
    (A : LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ))
    (B : LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)) :
    LocGadget Q (L₁ ⊕ L₂) (Matrix (ι → F2) (ι → F2) ℂ) where
  supp := Sum.elim A.supp B.supp
  eval := mlSumElim mulFlip A.eval B.eval

/-- The realization of one circuit after another. -/
theorem thenGadget_realizes {Q L₁ L₂ β₂ : Type*} [Fintype Q] [DecidableEq Q]
    {X : Set ((ι → F2) → ℂ)} {A : LocGadget Q L₁ (Matrix (ι → F2) (ι → F2) ℂ)}
    {B : LocGadget Q L₂ (Matrix (ι → F2) (ι → F2) ℂ)} {T₁ : Symp ι F2 → β → Symp ι F2}
    {ok₁ : Symp ι F2 → β → Prop} {f₁ : β → ℕ} {T₂ : Symp ι F2 → β₂ → Symp ι F2}
    {ok₂ : Symp ι F2 → β₂ → Prop} {f₂ : β₂ → ℕ}
    (hA : ∀ (Φ : Finset L₁) Pf, A.IsPauliFault Φ Pf →
      RealizesTr X T₁ ok₁ f₁ Φ.card (A.pauliBranch Pf))
    (hB : ∀ (Φ : Finset L₂) Pf, B.IsPauliFault Φ Pf →
      RealizesTr X T₂ ok₂ f₂ Φ.card (B.pauliBranch Pf))
    {Φ : Finset (L₁ ⊕ L₂)} {Pf : L₁ ⊕ L₂ → Pauli Q} (hPf : (thenGadget A B).IsPauliFault Φ Pf) :
    RealizesTr X (fun e (b : β × β₂) => T₂ (T₁ e b.1) b.2)
      (fun e (b : β × β₂) => ok₁ e b.1 ∧ ok₂ (T₁ e b.1) b.2)
      (fun b : β × β₂ => f₁ b.1 + f₂ b.2) Φ.card ((thenGadget A B).pauliBranch Pf) := by
  have h1 : A.IsPauliFault Φ.toLeft fun l => Pf (Sum.inl l) :=
    ⟨fun l hl => hPf.1 (Sum.inl l) (Finset.mem_toLeft.1 hl),
      fun l hl => hPf.2 (Sum.inl l) fun h' => hl (Finset.mem_toLeft.2 h')⟩
  have h2 : B.IsPauliFault Φ.toRight fun l => Pf (Sum.inr l) :=
    ⟨fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
      fun l hl => hPf.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩
  have h := (hA _ _ h1).comp (hB _ _ h2)
  rw [← Finset.card_toLeft_add_card_toRight (u := Φ)]
  exact h

/-- A realization whose consistency condition identifies the output frame with another one
realizes the other output frame. -/
theorem RealizesTr.of_ok {X : Set ((ι → F2) → ℂ)} {T T' : Symp ι F2 → β → Symp ι F2}
    {ok : Symp ι F2 → β → Prop} {f : β → ℕ} {s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : RealizesTr X T ok f s op) (hT : ∀ e b, ok e b → T e b = T' e b) :
    RealizesTr X T' (fun _ _ => True) f s op := by
  intro e
  obtain ⟨b, hb, c, hok, hχ⟩ := h e
  by_cases hc : c = 0
  · exact ⟨b, hb, 0, fun _ => trivial, fun χ hχX => by rw [hχ χ hχX, hc, zero_smul, zero_smul]⟩
  · exact ⟨b, hb, c, fun _ => trivial, fun χ hχX => by rw [hχ χ hχX, hT e b (hok hc)]⟩

end Compose

/-! ### A transversal Pauli correction of the data with faults -/

section Corr

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **A transversal Pauli correction of the data** by the frame `D`, followed by one fault
location on each data qubit, on the register of data and ancilla. -/
noncomputable def corrGadget (D : Symp ι F2) :
    LocGadget (ι ⊕ κ) ι (Matrix (ι → F2) (ι → F2) ℂ) where
  supp i := {Sum.inl i}
  eval := (LinearMap.mulRight ℂ (Pauli.toMatrix (GenPauli.ofSymp D))).compMultilinearMap
    ((prodML ι _).compLinearMap fun _ => restrictLin Sum.inl)

/-- **The correction realizes the frame transition `e ↦ e + D + w`** with a fault `w` of weight at
most the number of faulty locations. -/
theorem corrGadget_realizes (X : Set ((ι → F2) → ℂ)) (D : Symp ι F2) {Ψ : Finset ι}
    {Pf : ι → Pauli (ι ⊕ κ)} (hPf : (corrGadget (κ := κ) D).IsPauliFault Ψ Pf) :
    RealizesTr X (fun e w => e + D + w) (fun _ _ => True) Symp.weight Ψ.card
      ((corrGadget D).pauliBranch Pf) := by
  have hr : ∀ i, restrictLin Sum.inl (Pauli.toMatrix (Pf i)) =
      Pauli.toMatrix (pullP Sum.inl (Pf i)) := by
    intro i
    refine restrictLin_toMatrix Sum.inl_injective fun q hq => ?_
    by_cases hi : i ∈ Ψ
    · refine pauli_eq_zero_of_support fun hq' => ?_
      have := hPf.1 i hi hq'
      simp only [corrGadget, Finset.mem_singleton] at this
      exact hq ⟨i, this.symm⟩
    · rw [hPf.2 i hi]
      exact ⟨rfl, rfl⟩
  set W := lprod fun i => pullP Sum.inl (Pf i)
  have hsupp : ∀ l ∈ Ψ, (pullP Sum.inl (Pf l)).support ⊆ ({l} : Finset ι) := by
    intro l hl j hj
    rw [Finset.mem_singleton]
    by_contra hjl
    have hj' : Sum.inl j ∈ (Pf l).support := by
      simpa [GenPauli.mem_support] using hj
    have := hPf.1 l hl hj'
    simp only [corrGadget, Finset.mem_singleton, Sum.inl.injEq] at this
    exact hjl this
  have hW : Symp.weight W.toSymp ≤ Ψ.card := by
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨l, hl, hil⟩ := mem_support_lprod (supp := fun i : ι => ({i} : Finset ι))
      (P := fun i => pullP Sum.inl (Pf i)) (Φ := Ψ) hsupp
      (fun l hl => by rw [hPf.2 l hl]; rfl) hi
    exact Finset.mem_singleton.1 hil ▸ hl
  have hval : (corrGadget (κ := κ) D).pauliBranch Pf =
      Pauli.toMatrix W * Pauli.toMatrix (GenPauli.ofSymp D) := by
    change prodML ι _ (fun i => restrictLin Sum.inl (Pauli.toMatrix (Pf i))) * _ = _
    simp_rw [hr]
    rw [prodML_toMatrix_lprod]
  intro e
  obtain ⟨c₁, hc₁⟩ := toMatrix_ofSymp_mul D e
  obtain ⟨c₂, hc₂⟩ := toMatrix_eq_smul_ofSymp W
  obtain ⟨c₃, hc₃⟩ := toMatrix_ofSymp_mul W.toSymp (D + e)
  refine ⟨W.toSymp, hW, c₂ * c₁ * c₃, fun _ => trivial, fun χ _ => ?_⟩
  rw [hval, frameState, frameState, Matrix.mulVec_mulVec, Matrix.mul_assoc, hc₁, hc₂,
    Matrix.mul_smul, Matrix.smul_mul, hc₃, smul_smul, smul_smul, Matrix.smul_mulVec,
    show W.toSymp + (D + e) = e + D + W.toSymp by abel, mul_comm c₁ c₂]

end Corr

/-! ### Shor error correction as a circuit -/

section Shor

variable {ι κ Lc Φc : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

omit [DecidableEq κ] in
/-- A realization with a stronger consistency condition. -/
theorem RealizesTr.mono_ok {β : Type*} {X : Set ((ι → F2) → ℂ)} {T : Symp ι F2 → β → Symp ι F2}
    {ok ok' : Symp ι F2 → β → Prop} {f : β → ℕ} {s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : RealizesTr X T ok f s op) (hok : ∀ e b, ok e b → ok' e b) : RealizesTr X T ok' f s op :=
  fun e => by
    obtain ⟨b, hb, c, h1, h2⟩ := h e
    exact ⟨b, hb, c, fun hc => hok e b (h1 hc), h2⟩

variable (κ) in
/-- The repetition code `{0…0, 1…1}`, whose state is the cat state `|0…0⟩ + |1…1⟩`. -/
def catCode : Submodule F2 (κ → F2) := Submodule.span F2 {fun _ => 1}

omit [Fintype κ] [DecidableEq κ] in
theorem eq_zero_or_eq_one_of_mem_catCode {c : κ → F2} (h : c ∈ catCode κ) :
    c = 0 ∨ c = fun _ => 1 := by
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 h
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · left
    simp
  · right
    simp

omit [DecidableEq κ] in
/-- The dual of the repetition code: the words of even parity. -/
theorem mem_dual_catCode {m : κ → F2} : m ∈ LinearCode.dual (catCode κ) ↔ ∑ k, m k = 0 := by
  rw [LinearCode.mem_dual]
  constructor
  · intro h
    have := h _ (Submodule.mem_span_singleton_self _)
    simpa [dotProduct] using this
  · intro h x hx
    obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp [dotProduct, ← Finset.mul_sum, h]

omit [DecidableEq ι] [DecidableEq κ] in
/-- **The record of a cat-state readout and the frame bit.** The record shifted by the ancilla
`Z` frame has even parity exactly when the parity of the record is the reported bit of the frame
cat-state measurement. -/
theorem catStep_ok_iff (C : CatCircuit ι κ) (r : κ → F2) (e : Symp ι F2) (cat : Symp κ F2)
    (ψ : CatFaults κ) :
    (r + fun k => C.catZ e cat ψ k + ψ.flip k) ∈ LinearCode.dual (catCode κ) ↔
      C.bit e cat ψ = ∑ k, r k := by
  rw [mem_dual_catCode, CatCircuit.bit]
  simp only [Pi.add_apply, Finset.sum_add_distrib]
  rw [add_eq_zero_iff_eq_neg, f2_neg]
  exact eq_comm

/-- **One round of syndrome extraction as a circuit**: the cat-state measurements of the
generators `0, …, m - 1` in a row (records `ρ j`), all with the same cat preparation circuit `Pc`
and the same cat register. -/
noncomputable def roundGadget (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (m : ℕ) (ρ : ℕ → κ → F2) :
    LocGadget (ι ⊕ κ) (SeqLoc (StepLoc Lc κ) m) (Matrix (ι → F2) (ι → F2) ℂ) :=
  seqGadget (fun j => stepGadget (L j) (C j).pos Pc (ρ j)) m

/-- The syndrome reported by round `i` of a record: the parities of the cat readouts. -/
def recSynd (m : ℕ) (ρ : ℕ → ℕ → κ → F2) (i : ℕ) : Fin m → F2 :=
  fun j => ∑ k, ρ i j k

/-- **The Shor EC circuit in Hilbert space** for the records `ρ i j` of the cat readouts
(Gottesman, Sections 12.2.1–12.2.2): `N` rounds of cat-state measurements of the `m`
generators, the syndrome rule `agreed` (the last run of `t + 1` agreeing rounds) and the
transversal Pauli correction by the decoder `δ`. Every location (cat preparation, controlled
gate, cat readout, correction) carries a fault operator. -/
noncomputable def shorCircuit (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (m : ℕ) (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ)
    (ρ : ℕ → ℕ → κ → F2) :
    LocGadget (ι ⊕ κ) (SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι) (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (seqGadget (fun i => roundGadget L C Pc m (ρ i)) N)
    (corrGadget (δ (agreed N t (recSynd m ρ))))

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem genTraj_eq_roundTraj {Ψ : Type*} [Fintype ι] (G : ℕ → StepGadget ι Ψ)
    (e : Symp ι F2) (ψ : ℕ → Ψ) :
    ∀ n, genTraj (fun j => (G j).out) e ψ n = roundTraj G e ψ n
  | 0 => rfl
  | n + 1 => by
    change (G n).out (genTraj _ e ψ n) (ψ n) = (G n).out (roundTraj G e ψ n) (ψ n)
    rw [genTraj_eq_roundTraj G e ψ n]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
theorem genTraj_eq_shorTraj {Ψ : Type*} [Fintype ι] (G : ℕ → StepGadget ι Ψ) (m : ℕ)
    (e : Symp ι F2) (ψ : ℕ → ℕ → Ψ) :
    ∀ n, genTraj (fun _ e ψ => roundTraj G e ψ m) e ψ n = shorTraj G m e ψ n
  | 0 => rfl
  | n + 1 => by
    change roundTraj G (genTraj _ e ψ n) (ψ n) m = roundTraj G (shorTraj G m e ψ n) (ψ n) m
    rw [genTraj_eq_shorTraj G m e ψ n]

omit [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] in
/-- The syndrome rule only reads the first `N` rounds. -/
theorem agreed_congr {m N t : ℕ} {σ σ' : ℕ → Fin m → F2} (h : ∀ i < N, σ i = σ' i) :
    agreed N t σ = agreed N t σ' := by
  have hR : runStarts N t σ = runStarts N t σ' := by
    ext i
    simp only [mem_runStarts]
    constructor <;> rintro ⟨h1, h2, h3⟩ <;> refine ⟨h1, h2, fun k hk => ?_⟩
    · rw [← h _ (by omega), ← h _ h1]
      exact h3 k hk
    · rw [h _ (by omega), h _ h1]
      exact h3 k hk
  unfold agreed
  simp only [hR]
  split_ifs with hne
  · exact h _ (mem_runStarts.1 (Finset.max'_mem _ hne)).1
  · rfl

/-- **The Pauli branches of `n` rounds of cat-state syndrome extraction realize the frame
trajectory** `shorTraj` of the cat-state measurement steps `(C j).gadget Gc`, consistently with
the recorded syndromes. -/
theorem rounds_realizes (S : StabCode ι) (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ S) {Gc : PrepGadget κ Φc}
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (m : ℕ) (ρ : ℕ → ℕ → κ → F2) (n : ℕ) {Φ : Finset (SeqLoc (SeqLoc (StepLoc Lc κ) m) n)}
    {Pf : SeqLoc (SeqLoc (StepLoc Lc κ) m) n → Pauli (ι ⊕ κ)}
    (hPf : (seqGadget (fun i => roundGadget L C Pc m (ρ i)) n).IsPauliFault Φ Pf) :
    RealizesTr S.codeSpace (fun e ψ => shorTraj (fun j => (C j).gadget Gc) m e ψ n)
      (fun e ψ => ∀ i < n, shorSynd (fun j => (C j).gadget Gc) m e ψ i = recSynd m ρ i)
      (fun ψ => ∑ i ∈ range n, roundFaults (fun j => (C j).gadget Gc) m (ψ i)) Φ.card
      ((seqGadget (fun i => roundGadget L C Pc m (ρ i)) n).pauliBranch Pf) := by
  have : Nonempty (Φc × CatFaults κ) := ⟨((hPc ∅ (fun _ => 1)
    ⟨fun l hl => absurd hl (Finset.notMem_empty l), fun _ _ => rfl⟩).choose, ⟨0, 0, 0⟩)⟩
  set G : ℕ → StepGadget ι (Φc × CatFaults κ) := fun j => (C j).gadget Gc
  have hX : ∀ j, ∀ χ ∈ S.codeSpace, ∀ c ∈ catCode κ,
      Pauli.toMatrix ((L j).word c) *ᵥ χ = χ := by
    intro j χ hχ c hc
    rcases eq_zero_or_eq_one_of_mem_catCode hc with rfl | rfl
    · rw [(L j).word_zero, map_one, Matrix.one_mulVec]
    · exact StabCode.mem_codeSpace.1 hχ _ (hS j)
  have hstep : ∀ i j (Φ' : Finset (StepLoc Lc κ)) Pf', (stepGadget (L j) (C j).pos Pc
      (ρ i j)).IsPauliFault Φ' Pf' → RealizesTr S.codeSpace (G j).out
        (fun e b => (G j).bit e b = ∑ k, ρ i j k) (G j).faults Φ'.card
        ((stepGadget (L j) (C j).pos Pc (ρ i j)).pauliBranch Pf') := fun i j Φ' Pf' h =>
    (stepGadget_realizes (L j) (C j) (hLC j) (catCode κ) (hX j) hPc (ρ i j) h).mono_ok
      fun e b hb => (catStep_ok_iff (C j) (ρ i j) e (Gc.out b.1) b.2).1 hb
  have hround : ∀ i (Φ' : Finset (SeqLoc (StepLoc Lc κ) m)) Pf',
      (roundGadget L C Pc m (ρ i)).IsPauliFault Φ' Pf' →
      RealizesTr S.codeSpace (fun e ψ => roundTraj G e ψ m)
        (fun e ψ => roundBits G m e ψ = recSynd m ρ i) (fun ψ => roundFaults G m ψ) Φ'.card
        ((roundGadget L C Pc m (ρ i)).pauliBranch Pf') := by
    intro i Φ' Pf' h
    have h' := seqGadget_realizesTr S.codeSpace _ (fun j => (G j).out)
      (fun j e b => (G j).bit e b = ∑ k, ρ i j k) (fun j => (G j).faults) (hstep i) m h
    intro e
    obtain ⟨ψ, hψ, c, hok, hχ⟩ := h' e
    refine ⟨ψ, hψ, c, fun hc => ?_, fun χ hχS => ?_⟩
    · funext j
      have := hok hc j j.isLt
      rw [genTraj_eq_roundTraj] at this
      exact this
    · have := hχ χ hχS
      simp only [genTraj_eq_roundTraj] at this
      exact this
  have h := seqGadget_realizesTr S.codeSpace _ (fun _ e ψ => roundTraj G e ψ m)
    (fun i e ψ => roundBits G m e ψ = recSynd m ρ i) (fun _ ψ => roundFaults G m ψ) hround n hPf
  intro e
  obtain ⟨ψ, hψ, c, hok, hχ⟩ := h e
  refine ⟨ψ, hψ, c, fun hc i hi => ?_, fun χ hχS => ?_⟩
  · have := hok hc i hi
    simp only [genTraj_eq_shorTraj] at this
    exact this
  · have := hχ χ hχS
    simp only [genTraj_eq_shorTraj] at this
    exact this

/-- **The Pauli branches of the Shor EC circuit realize the frame Shor EC gadget**
(`PauliFrame.shorEC` with the cat-state measurement steps `(C j).gadget Gc`). Let the
controlled layer `L j` implement the cat-state circuit `C j` and measure an element `word 1` of
the stabilizer `S`, and let the Pauli branches of the cat preparation circuit `Pc` realize a
frame preparation gadget `Gc` of the cat state. Then for all records of the cat readouts, every
Pauli branch of the Shor EC circuit on a fault path `Φ` realizes the frame gadget with `#Φ`
faults. -/
theorem shorCircuit_realizesEC (S : StabCode ι) (L : ℕ → CtrlLayer ι κ)
    (C : ℕ → CatCircuit ι κ)
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ S) {Gc : PrepGadget κ Φc}
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (m : ℕ) (δ : (Fin m → F2) → Symp ι F2) (t N : ℕ) (ρ : ℕ → ℕ → κ → F2)
    {Φ : Finset (SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι)}
    {Pf : SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι → Pauli (ι ⊕ κ)}
    (hPf : (shorCircuit L C Pc m δ t N ρ).IsPauliFault Φ Pf) :
    RealizesEC S (shorEC (fun j => (C j).gadget Gc) m δ t N) Φ.card
      ((shorCircuit L C Pc m δ t N ρ).pauliBranch Pf) := by
  have hfull := thenGadget_realizes (X := S.codeSpace)
    (fun Φ' Pf' h => rounds_realizes S L C hLC hS hPc m ρ N h)
    (fun Φ' Pf' h => corrGadget_realizes S.codeSpace
      (δ (agreed N t (recSynd m ρ))) h) hPf
  intro E
  obtain ⟨⟨ψ, w⟩, hf, c, hok, hχ⟩ := hfull E.toSymp
  obtain ⟨μ, hμ⟩ := toMatrix_eq_smul_ofSymp E
  refine ⟨⟨ψ, w⟩, hf, μ * c, fun χ hχS => ?_⟩
  rw [hμ, Matrix.smul_mulVec, Matrix.mulVec_smul, ← frameState]
  have hχ' : (shorCircuit L C Pc m δ t N ρ).pauliBranch Pf *ᵥ frameState E.toSymp χ = _ :=
    hχ χ hχS
  rw [hχ', smul_smul]
  by_cases hc : c = 0
  · rw [hc, mul_zero, zero_smul, zero_smul]
  · have hsyn := (hok hc).1
    congr 2
    change _ + δ (agreed N t (recSynd m ρ)) + w = _ + δ (agreed N t (shorSynd _ m E.toSymp ψ)) + w
    rw [agreed_congr hsyn]

end Shor

/-! ### Cat-state circuits with one cat qubit per data qubit -/

section Full

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The part of a Pauli vector on the qubit `k`. -/
def siteVec (M : Symp ι F2) (k : ι) : Symp ι F2 := push id (mask (Pi.single k 1) M)

theorem form_siteVec (M : Symp ι F2) {k l : ι} (h : k ≠ l) :
    Symp.form (siteVec M k) (siteVec M l) = 0 := by
  rw [siteVec, form_push_mask_single, siteVec, push_id]
  simp [mask, h]

/-- The controlled Pauli of cat qubit `k`: the Hermitian operator on qubit `k`, with a sign
flipped at the qubit `k₀` if any. -/
noncomputable def signedOp (M : Symp ι F2) (k₀ : Option ι) (k : ι) : Pauli ι :=
  if k₀ = some k then -Pauli.herm (siteVec M k) else Pauli.herm (siteVec M k)

theorem toSymp_signedOp (M : Symp ι F2) (k₀ : Option ι) (k : ι) :
    (signedOp M k₀ k).toSymp = siteVec M k := by
  unfold signedOp
  split_ifs <;> simp

theorem isHermitian_signedOp (M : Symp ι F2) (k₀ : Option ι) (k : ι) :
    (signedOp M k₀ k).IsHermitian := by
  rw [Pauli.isHermitian_iff_eq_herm, toSymp_signedOp]
  unfold signedOp
  split_ifs <;> simp

/-- **The controlled layer of the cat-state measurement of `M` with one cat qubit per data
qubit** (Gottesman, Figure 12.2, `CatCircuit.full`), with an optional sign flip. -/
noncomputable def fullLayer (M : Symp ι F2) (k₀ : Option ι) : CtrlLayer ι ι where
  op := signedOp M k₀
  isHermitian := isHermitian_signedOp M k₀
  commute k l := by
    by_cases h : k = l
    · rw [h]
    · exact Pauli.commute_iff.2 (by rw [toSymp_signedOp, toSymp_signedOp, form_siteVec M h])

theorem fullLayer_toSymp (M : Symp ι F2) (k₀ : Option ι) (k : ι) :
    ((fullLayer M k₀).op k).toSymp = push (CatCircuit.full M).pos
      (mask (Pi.single k 1) (CatCircuit.full M).ctrl) :=
  toSymp_signedOp M k₀ k

/-- The word of the full layer on the all-ones pattern is the product of the controlled
operators. -/
theorem fullLayer_word_one (M : Symp ι F2) (k₀ : Option ι) :
    (fullLayer M k₀).word (fun _ => 1) = univ.noncommProd (signedOp M k₀)
      (fun k _ l _ _ => (fullLayer M k₀).commute k l) :=
  Finset.noncommProd_congr rfl (fun k _ => by simp [CtrlLayer.factor, fullLayer]) _

/-- **The full layer measures any Hermitian Pauli `g` of the stabilizer** for a suitable sign:
the product of the controlled operators is `g`. -/
theorem exists_fullLayer_word {S : StabCode ι} {g : Pauli ι} (hg : g ∈ S) :
    ∃ k₀ : Option ι, (fullLayer g.toSymp k₀).word (fun _ => 1) = g := by
  have hgh := S.isHermitian hg
  rw [Pauli.isHermitian_iff_eq_herm] at hgh
  generalize hv : g.toSymp = v at hgh ⊢
  set W := (fullLayer v none).word fun _ => 1
  have hWs : W.toSymp = v := by
    rw [CtrlLayer.toSymp_word]
    simp only [fullLayer, toSymp_signedOp, siteVec]
    rw [sum_smul_push_mask, push_id, mask_const, one_smul]
  have hWh : W.IsHermitian := by
    rw [GenPauli.isHermitian_iff_mul_self, ← CtrlLayer.word_add]
    have : (fun _ : ι => (1 : F2)) + (fun _ => 1) = 0 := by
      funext k
      exact f2_add_self 1
    rw [this, CtrlLayer.word_zero]
  rw [Pauli.isHermitian_iff_eq_herm, hWs] at hWh
  have hWg : W = g ∨ W = -g := by
    rcases hWh with h1 | h1 <;> rcases hgh with h2 | h2
    · exact Or.inl (h1.trans h2.symm)
    · right
      rw [h1, h2, neg_neg]
    · right
      rw [h1, h2]
    · exact Or.inl (h1.trans h2.symm)
  rcases hWg with h | h
  · exact ⟨none, h⟩
  · by_cases hι : Nonempty ι
    · obtain ⟨k₀⟩ := hι
      refine ⟨some k₀, ?_⟩
      have e1 := Finset.mul_noncommProd_erase univ (Finset.mem_univ k₀) (signedOp v none)
        (fun k _ l _ _ => (fullLayer v none).commute k l)
      have e2 := Finset.mul_noncommProd_erase univ (Finset.mem_univ k₀) (signedOp v (some k₀))
        (fun k _ l _ _ => (fullLayer v (some k₀)).commute k l)
      have hrest : (univ.erase k₀).noncommProd (signedOp v (some k₀))
          (fun k _ l _ _ => (fullLayer v (some k₀)).commute k l) =
          (univ.erase k₀).noncommProd (signedOp v none)
            (fun k _ l _ _ => (fullLayer v none).commute k l) :=
        Finset.noncommProd_congr rfl (fun k hk => by
          have hk' : some k₀ ≠ some k := fun h' =>
            (Finset.mem_erase.1 hk).1 (Option.some_inj.1 h').symm
          simp [signedOp, hk']) _
      have h0 : signedOp v (some k₀) k₀ = -signedOp v none k₀ := by
        simp [signedOp]
      rw [fullLayer_word_one, ← e2, hrest, h0, neg_mul, e1, ← fullLayer_word_one]
      change -W = g
      rw [h, neg_neg]
    · have hι' : IsEmpty ι := not_nonempty_iff.1 hι
      have h0 : g.toSymp = 0 := by
        funext q
        rcases q with i | i <;> exact hι'.elim i
      refine ⟨none, ?_⟩
      have hg1 : g = 1 := Pauli.neg_one_notMem_iff.1 S.neg_one_notMem' g hg h0
      have hW1 : W = 1 := by
        have : (fun _ : ι => (1 : F2)) = 0 := funext fun i => hι'.elim i
        change (fullLayer v none).word _ = 1
        rw [this, CtrlLayer.word_zero]
      change W = g
      rw [hW1, hg1]

end Full

/-! ### Theorem 12.3 in Hilbert space -/

section ShorHilbert

variable {ι κ Lc Φc lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype lam] [DecidableEq lam]

/-- **Theorem 12.3 in Hilbert space for the Shor EC circuit, arbitrary CP faults.** Let the
cat-state circuits `C j` measure generators `(C j).pauli` (`j < m`) of the stabilizer of a code
`S` of distance at least `2 t + 1`, with controlled layers `L j` measuring elements of `S`; let
the cat preparation circuit `Pc` realize a frame preparation `Gc` of the cat state that is at
most as many errors away from the cat state as it has faults (a verified cat state); let `δ` be a
syndrome decoder and `N ≥ (t + 1)²`. For all records of the cat readouts, every fault path `Φ`
of the Shor EC circuit and every choice of Kraus operators of arbitrary CP maps at the locations
of `Φ`, the Kraus operator of the noisy Shor EC circuit satisfies the Hilbert ECRP and ECCP with
`#Φ` faults, for every frame of least weight of the code. -/
theorem shorCircuit_hilbert_isFTECH [Fintype κs] [DecidableEq κs] [Finite Lc]
    {S : StabCode ι} {L : ℕ → CtrlLayer ι κ} {C : ℕ → CatCircuit ι κ}
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ S) {m t N : ℕ} {δ : (Fin m → F2) → Symp ι F2}
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = S.hat)
    (hd : S.DistGE (2 * t + 1)) (hN : (t + 1) * (t + 1) ≤ N)
    (hδ : IsSympDecoder (fun j : Fin m => (C j).pauli) t δ) {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (ρ : ℕ → ℕ → κ → F2) {Φ : Finset (SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι)}
    {A : SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ}
    (hK : (shorCircuit L C Pc m δ t N ρ).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsFTECH F z t ((shorCircuit L C Pc m δ t N ρ).krausOp K a) Φ.card :=
  letI := Fintype.ofFinite Lc
  isFTECH_of_realizesEC' _ F z hMin hd
    (catShorEC_isFTEC (κ := fun _ => κ) S.hat_le_dual hM (StabCode.distGE_iff_frame.1 hd) hN C
      (fun _ => rfl) (fun _ => Gc) (fun _ => hGc) hδ)
    (fun _ hPf => shorCircuit_realizesEC S L C hLC hS hPc m δ t N ρ hPf) (hK a)

/-- The ideal cat state is the state of the repetition code, and the ideal preparation of it with
a fault location on each cat qubit is a verified cat state. -/
theorem idealCat_hyps (t : ℕ) :
    (∀ φ, (PrepGadget.idealWithError κ).faults φ ≤ t →
      Decodes (catHat κ) ((PrepGadget.idealWithError κ).faults φ)
        ((PrepGadget.idealWithError κ).out φ) 0) ∧
    ∀ (Ψ : Finset κ) (Pf : κ → Pauli κ), (idealPrep (subState (catCode κ))).IsPauliFault Ψ Pf →
      RealizesPrep (PrepGadget.idealWithError κ) Ψ.card (subState (catCode κ))
        ((idealPrep (subState (catCode κ))).pauliBranch Pf) :=
  ⟨fun φ _ => PrepGadget.idealWithError_decodes _ φ, fun _ _ hPf => idealPrep_realizesPrep _ hPf⟩

/-- **Cat-state measurements of generators of any stabilizer**: generators `g j ∈ S` (`j < m`)
spanning its stabilizer space, and signs `k₀ j` such that the full cat-state circuit of `g j`
multiplies to `g j`. -/
theorem exists_fullCat_generators (S : StabCode ι) :
    ∃ (m : ℕ) (g : ℕ → Pauli ι) (k₀ : ℕ → Option ι),
      Submodule.span F2 (Set.range fun j : Fin m => (g j).toSymp) = S.hat ∧ (∀ j, g j ∈ S) ∧
      ∀ j, (fullLayer (g j).toSymp (k₀ j)).word (fun _ => 1) = g j := by
  classical
  obtain ⟨m, M, hM⟩ := exists_generators S.hat
  have hmem : ∀ j, ∃ g : Pauli ι, g ∈ S ∧ (j < m → g.toSymp = M j) := by
    intro j
    by_cases hj : j < m
    · obtain ⟨g, hg, hgM⟩ := StabCode.mem_hat.1 (generators_mem hM ⟨j, hj⟩)
      exact ⟨g, hg, fun _ => hgM⟩
    · exact ⟨1, one_mem _, fun h => absurd h hj⟩
  choose g hgS hgM using hmem
  choose k₀ hk₀ using fun j => exists_fullLayer_word (hgS j)
  refine ⟨m, g, k₀, ?_, hgS, hk₀⟩
  rw [← hM]
  congr 2
  funext j
  exact hgM j j.isLt

/-- **Theorem 12.3 in Hilbert space, unconditionally.** Every stabilizer code `S` of distance at
least `2 t + 1` has generators `g j ∈ S` (`j < m`) spanning its stabilizer such that the Shor EC
circuit with one cat qubit per data qubit (`CatCircuit.full`, with signs `k₀ j` making the
controlled gates multiply to `g j`), cats from the ideal cat preparation followed by a fault
location on each cat qubit, the minimum-weight decoder and `(t + 1)²` rounds satisfies the
Hilbert ECRP and ECCP: for all records, every fault path `Φ` and every choice of Kraus operators
of arbitrary CP maps at the locations of `Φ`, its Kraus operator is a Hilbert FTEC branch with
`#Φ` faults, for every frame of least weight. -/
theorem exists_shorCircuit_hilbert_isFTECH [Fintype κs] [DecidableEq κs] (S : StabCode ι)
    {t : ℕ} (hd : S.DistGE (2 * t + 1)) :
    ∃ (m : ℕ) (g : ℕ → Pauli ι) (k₀ : ℕ → Option ι),
      Submodule.span F2 (Set.range fun j : Fin m => (g j).toSymp) = S.hat ∧ (∀ j, g j ∈ S) ∧
      ∀ (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState), F.IsMinWeight →
        ∀ (ρ : ℕ → ℕ → ι → F2) (Φ : Finset (SeqLoc (SeqLoc (StepLoc ι ι) m)
          ((t + 1) * (t + 1)) ⊕ ι)) (A : SeqLoc (SeqLoc (StepLoc ι ι) m)
            ((t + 1) * (t + 1)) ⊕ ι → Type*)
          (K : ∀ l, A l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ),
          (shorCircuit (fun j => fullLayer (g j).toSymp (k₀ j))
            (fun j => CatCircuit.full (g j).toSymp) (idealPrep (subState (catCode ι))) m
            (minWeightSympDecoder fun j : Fin m => (g j).toSymp) t ((t + 1) * (t + 1))
            ρ).IsKrausFault Φ K →
          ∀ a : ∀ l, A l, Gadget.IsFTECH F z t
            ((shorCircuit (fun j => fullLayer (g j).toSymp (k₀ j))
              (fun j => CatCircuit.full (g j).toSymp) (idealPrep (subState (catCode ι))) m
              (minWeightSympDecoder fun j : Fin m => (g j).toSymp) t ((t + 1) * (t + 1))
              ρ).krausOp K a) Φ.card := by
  obtain ⟨m, g, k₀, hspan, hgS, hk₀⟩ := exists_fullCat_generators S
  refine ⟨m, g, k₀, hspan, hgS, fun F z hMin ρ Φ A K hK a => ?_⟩
  obtain ⟨hGc, hPc⟩ := idealCat_hyps (κ := ι) t
  exact shorCircuit_hilbert_isFTECH (fun j k => fullLayer_toSymp _ _ k)
    (fun j => (hk₀ j).symm ▸ hgS j)
    (by simpa only [CatCircuit.full_pauli] using hspan) hd le_rfl
    (by simpa only [CatCircuit.full_pauli] using isSympDecoder_minWeightSympDecoder _ t)
    hGc hPc F z hMin ρ hK a

end ShorHilbert

/-! ### Preparation gadgets: from realizations to the Hilbert PPP and PCP -/

section Prep

variable {ι lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

open scoped ComplexOrder in
/-- **Every state is a combination of Pauli frames on a nonzero state** (the Pauli operators span
all operators). -/
theorem mem_span_frameState {ζ : (ι → F2) → ℂ} (hζ : ζ ≠ 0) (ψ : (ι → F2) → ℂ) :
    ψ ∈ Submodule.span ℂ (Set.range fun w : Symp ι F2 => frameState w ζ) := by
  set A : Matrix (ι → F2) (ι → F2) ℂ := (star ζ ⬝ᵥ ζ)⁻¹ • Matrix.vecMulVec ψ (star ζ)
  have hn : star ζ ⬝ᵥ ζ ≠ 0 := fun h => hζ (dotProduct_star_self_eq_zero.1 h)
  have hA : A *ᵥ ζ = ψ := by
    rw [Matrix.smul_mulVec, Matrix.vecMulVec_mulVec, op_smul_eq_smul, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  have hmem : A ∈ Submodule.span ℂ (Set.range fun v : Symp ι F2 => Pauli.toMatrix (Pauli.herm v))
    := by rw [Pauli.span_range_toMatrix_herm]; exact Submodule.mem_top
  rw [← hA]
  have h := Submodule.mem_map_of_mem (f := applyLin ζ) hmem
  rw [Submodule.map_span] at h
  refine Submodule.span_le.2 ?_ h
  rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
  change Pauli.toMatrix (Pauli.herm v) *ᵥ ζ ∈ _
  rw [Pauli.toMatrix_herm, Matrix.smul_mulVec]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, rfl⟩)

/-- **From a realization to the Hilbert preparation properties.** Let `op` map every frame state
`w ζ`, `w ∈ W`, of the target state `ζ = enc v` to a multiple of a frame state whose frame is
(when the multiple does not vanish) the output of a branch of a frame preparation gadget `Gp`
with at most `s` faults satisfying PPP and PCP. Then `op` maps every combination of the frame
states `w ζ`, `w ∈ W`, to a vector satisfying the Hilbert PPP and PCP with `s` faults. -/
theorem isPrep_of_realizesTr [Finite κs] {S T : StabCode ι} (hST : S ≤ T)
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {t s : ℕ}
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ} (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace)
    {β Φp : Type*} {Gp : PrepGadget ι Φp} (hP : Gp.IsPPP S.hat t) (hC : Gp.IsPCP T.hat t)
    {Tr : Symp ι F2 → β → Symp ι F2} {ok : Symp ι F2 → β → Prop} {f : β → ℕ} {s₀ : ℕ}
    {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : RealizesTr {F.encoderMatrix z *ᵥ v} Tr ok f s₀ op) (W : Set (Symp ι F2))
    (hmap : ∀ w ∈ W, ∀ b, ok w b → f b ≤ s₀ → ∃ φ, Gp.faults φ ≤ s ∧ Gp.out φ = Tr w b)
    {ψ : (ι → F2) → ℂ}
    (hψ : ψ ∈ Submodule.span ℂ ((fun w => frameState w (F.encoderMatrix z *ᵥ v)) '' W)) :
    Gadget.IsPrep F z t v (op *ᵥ ψ) s := by
  rw [← Gadget.mem_prepSpace]
  refine Submodule.span_induction (p := fun ψ _ => op *ᵥ ψ ∈ Gadget.prepSpace F z t v s)
    ?_ ?_ ?_ ?_ hψ
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨b, hb, c, hok, hχ⟩ := h w
    rw [hχ _ rfl]
    by_cases hc : c = 0
    · rw [hc, zero_smul]
      exact Submodule.zero_mem _
    · obtain ⟨φ, hφ, hout⟩ := hmap w hw b (hok hc) hb
      rw [Gadget.mem_prepSpace]
      exact RealizesPrep.isPrep hST F z hMin hd hv hP hC ⟨φ, hφ, c, by rw [hout]⟩
  · rw [Matrix.mulVec_zero]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    rw [Matrix.mulVec_add]
    exact Submodule.add_mem _ hx hy
  · intro a x _ hx
    rw [Matrix.mulVec_smul]
    exact Submodule.smul_mem _ a hx

/-- A realization of a frame EC gadget is a realization of its frame transition. -/
theorem RealizesEC.realizesTr {Φ : Type*} {S : StabCode ι} {G : ECGadget ι Φ} {s : ℕ}
    {op : Matrix (ι → F2) (ι → F2) ℂ} (h : RealizesEC S G s op) :
    RealizesTr S.codeSpace G.out (fun _ _ => True) G.faults s op := by
  intro e
  obtain ⟨φ, hφ, c, hχ⟩ := h (GenPauli.ofSymp e)
  refine ⟨φ, hφ, c, fun _ => trivial, fun χ hχS => ?_⟩
  have := hχ χ hχS
  rwa [GenPauli.toSymp_ofSymp] at this

/-- A realization on a set of vectors is one on every subset. -/
theorem RealizesTr.mono {β : Type*} {X Y : Set ((ι → F2) → ℂ)} {T : Symp ι F2 → β → Symp ι F2}
    {ok : Symp ι F2 → β → Prop} {f : β → ℕ} {s : ℕ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    (h : RealizesTr X T ok f s op) (hXY : Y ⊆ X) : RealizesTr Y T ok f s op := fun e => by
  obtain ⟨b, hb, c, h1, h2⟩ := h e
  exact ⟨b, hb, c, h1, fun χ hχ => h2 χ (hXY hχ)⟩

end Prep

/-! ### Theorem 13.1 and Section 13.1.1 in Hilbert space -/

section ShorPrepHilbert

variable {ι κ Lc Φc lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype lam] [DecidableEq lam]

variable (ι) in
/-- The frame preparation gadget of an arbitrary input state: every frame, with no fault (the
encoder before Shor verification is arbitrary, Section 13.1.1). -/
def anyFrame : PrepGadget ι (Symp ι F2) where
  out := id
  faults _ := 0

omit [DecidableEq ι] in
/-- The stabilizer of the code lies in the dual of the stabilizer of an encoded state. -/
theorem hat_le_dual_of_le {S T : StabCode ι} (hST : S ≤ T) (hT : IsStateHat T.hat) :
    T.hat ≤ Symp.dual S.hat :=
  hT.le_dual.trans (Symp.dual_le_dual (StabCode.hat_mono hST))

/-- **Theorem 13.1 in Hilbert space, arbitrary CP faults, any input** (Gottesman,
Section 13.1.1): Shor error correction for the full stabilizer `T ≥ S` of an encoded stabilizer
state `enc v` (cat-state measurements of generators of `T`, `(t + 1)²` rounds, decoder of `T`)
applied to **any** state `ψ` (the output of a non-fault-tolerant encoder with any number of
faults, or "random junk") satisfies the Hilbert PPP and PCP for the code `S` and the target `v`,
with as many faults as faulty locations of the Shor EC circuit: for all records, every fault
path `Φ` and every choice of Kraus operators of arbitrary CP maps at the locations of `Φ`. -/
theorem shorCircuit_hilbert_isPrep [Finite κs] [Finite Lc] {S T : StabCode ι}
    (hST : S ≤ T) (hT : IsStateHat T.hat) {L : ℕ → CtrlLayer ι κ} {C : ℕ → CatCircuit ι κ}
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ T) {m t N : ℕ} {δ : (Fin m → F2) → Symp ι F2}
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = T.hat)
    (hN : (t + 1) * (t + 1) ≤ N) (hδ : IsSympDecoder (fun j : Fin m => (C j).pauli) t δ)
    {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ}
    (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hv0 : F.encoderMatrix z *ᵥ v ≠ 0)
    (ρ : ℕ → ℕ → κ → F2) {Φ : Finset (SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι)}
    {A : SeqLoc (SeqLoc (StepLoc Lc κ) m) N ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ}
    (hK : (shorCircuit L C Pc m δ t N ρ).IsKrausFault Φ K) (a : ∀ l, A l)
    (ψ : (ι → F2) → ℂ) :
    Gadget.IsPrep F z t v ((shorCircuit L C Pc m δ t N ρ).krausOp K a *ᵥ ψ) Φ.card := by
  let := Fintype.ofFinite Lc
  have hG : ∀ j, ((C j).gadget Gc).IsMeasStep (C j).pauli t :=
    fun j => (C j).gadget_isMeasStep hGc
  have hP := shorPrep_isPPP (hat_le_dual_of_le hST hT) hT hM hN hG hδ (anyFrame ι)
  have hC := shorPrep_isPCP hT hM hN hG hδ (anyFrame ι)
  have key := LocGadget.krausOp_mem_of_forall_pauli (shorCircuit L C Pc m δ t N ρ)
    (P := (Gadget.prepSpace F z t v Φ.card).comap (applyLin ψ)) (fun Pf hPf => ?_) hK a
  · exact Gadget.mem_prepSpace.1 key
  · rw [Submodule.mem_comap, Gadget.mem_prepSpace]
    have hreal := (RealizesEC.realizesTr
      (shorCircuit_realizesEC T L C hLC hS hPc m δ t N ρ hPf)).mono
      (Set.singleton_subset_iff.2 hv)
    refine isPrep_of_realizesTr hST F z hMin hd hv hP hC hreal Set.univ
      (fun w _ b _ hb => ⟨(w, b), by simpa [shorPrep, anyFrame] using hb, rfl⟩) ?_
    rw [Set.image_univ]
    exact mem_span_frameState hv0 ψ

/-- **Section 13.1.1, agreement, as a circuit**: `t + 1` rounds of cat-state syndrome
extraction followed by the Pauli correction `δ` of the syndrome of the first round (the records
are post-selected so that all rounds agree). -/
noncomputable def agreeCircuit (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ)
    (Pc : LocGadget κ Lc ((κ → F2) → ℂ)) (m : ℕ) (δ : (Fin m → F2) → Symp ι F2) (t : ℕ)
    (ρ : ℕ → ℕ → κ → F2) :
    LocGadget (ι ⊕ κ) (SeqLoc (SeqLoc (StepLoc Lc κ) m) (t + 1) ⊕ ι)
      (Matrix (ι → F2) (ι → F2) ℂ) :=
  thenGadget (seqGadget (fun i => roundGadget L C Pc m (ρ i)) (t + 1))
    (corrGadget (δ (recSynd m ρ 0)))

/-- **Section 13.1.1, agreement, in Hilbert space, arbitrary CP faults, any input.** Measure the
generators of the full stabilizer `T` of the target `t + 1` times on an arbitrary state `ψ`,
keep the state when all the reported syndromes agree, and apply the Pauli correction of the
agreed syndrome: for every accepted record, every fault path and every choice of Kraus operators
of arbitrary CP maps at its locations, the output satisfies the Hilbert PPP and PCP. -/
theorem agreeCircuit_hilbert_isPrep [Finite κs] [Finite Lc] {S T : StabCode ι}
    (hST : S ≤ T) (hT : IsStateHat T.hat) {L : ℕ → CtrlLayer ι κ} {C : ℕ → CatCircuit ι κ}
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ T) {m t : ℕ} {δ : (Fin m → F2) → Symp ι F2}
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = T.hat)
    (hδ : IsSympDecoder (fun j : Fin m => (C j).pauli) t δ) {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ}
    (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hv0 : F.encoderMatrix z *ᵥ v ≠ 0)
    (ρ : ℕ → ℕ → κ → F2) (hρ : ∀ i ≤ t, recSynd m ρ i = recSynd m ρ 0)
    {Φ : Finset (SeqLoc (SeqLoc (StepLoc Lc κ) m) (t + 1) ⊕ ι)}
    {A : SeqLoc (SeqLoc (StepLoc Lc κ) m) (t + 1) ⊕ ι → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ}
    (hK : (agreeCircuit L C Pc m δ t ρ).IsKrausFault Φ K) (a : ∀ l, A l)
    (ψ : (ι → F2) → ℂ) :
    Gadget.IsPrep F z t v ((agreeCircuit L C Pc m δ t ρ).krausOp K a *ᵥ ψ) Φ.card := by
  let := Fintype.ofFinite Lc
  have hG : ∀ j, ((C j).gadget Gc).IsMeasStep (C j).pauli t :=
    fun j => (C j).gadget_isMeasStep hGc
  obtain ⟨hP, hC⟩ := agreePrep_isPPP_isPCP (hat_le_dual_of_le hST hT) hT hM hG hδ (anyFrame ι)
  have key := LocGadget.krausOp_mem_of_forall_pauli (agreeCircuit L C Pc m δ t ρ)
    (P := (Gadget.prepSpace F z t v Φ.card).comap (applyLin ψ)) (fun Pf hPf => ?_) hK a
  · exact Gadget.mem_prepSpace.1 key
  · rw [Submodule.mem_comap, Gadget.mem_prepSpace]
    have hreal := (thenGadget_realizes (X := T.codeSpace)
      (fun Φ' Pf' h => rounds_realizes T L C hLC hS hPc m ρ (t + 1) h)
      (fun Φ' Pf' h => corrGadget_realizes T.codeSpace (δ (recSynd m ρ 0)) h) hPf).mono
        (Set.singleton_subset_iff.2 hv)
    refine isPrep_of_realizesTr hST F z hMin hd hv hP hC hreal Set.univ
      (fun w _ b hok hb => ?_) ?_
    · have hacc : AgreeFaults.Accepted (anyFrame ι) (fun j => (C j).gadget Gc) m t
          ⟨w, b.1, b.2⟩ := fun i hi => by
        change shorSynd _ m w b.1 i = shorSynd _ m w b.1 0
        rw [hok.1 i (by omega), hok.1 0 (by omega), hρ i hi]
      refine ⟨⟨⟨w, b.1, b.2⟩, hacc⟩, hb, ?_⟩
      change _ + δ (shorSynd _ m w b.1 0) + b.2 = _ + δ (recSynd m ρ 0) + b.2
      rw [hok.1 0 (by omega)]
      rfl
    · rw [Set.image_univ]
      exact mem_span_frameState hv0 ψ

/-- **Theorem 13.1 in Hilbert space, unconditionally.** For every encoded stabilizer state
`enc v ≠ 0` of a code `S` of distance at least `2 t + 1`, with full stabilizer `T ≥ S`, there are
generators `g j ∈ T` of `T` such that Shor EC for `T` with one cat qubit per data qubit, ideal
cat preparations with a fault location on each cat qubit, the minimum-weight decoder of `T` and
`(t + 1)²` rounds, applied to any input state, satisfies the Hilbert PPP and PCP with as many
faults as faulty locations, under arbitrary CP faults. -/
theorem exists_shorCircuit_hilbert_isPrep [Finite κs] {S T : StabCode ι} (hST : S ≤ T)
    (hT : IsStateHat T.hat) (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ}
    (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hv0 : F.encoderMatrix z *ᵥ v ≠ 0) :
    ∃ (m : ℕ) (g : ℕ → Pauli ι) (k₀ : ℕ → Option ι),
      Submodule.span F2 (Set.range fun j : Fin m => (g j).toSymp) = T.hat ∧ (∀ j, g j ∈ T) ∧
      ∀ (ρ : ℕ → ℕ → ι → F2) (Φ : Finset (SeqLoc (SeqLoc (StepLoc ι ι) m)
          ((t + 1) * (t + 1)) ⊕ ι)) (A : SeqLoc (SeqLoc (StepLoc ι ι) m)
            ((t + 1) * (t + 1)) ⊕ ι → Type*)
          (K : ∀ l, A l → Matrix (ι ⊕ ι → F2) (ι ⊕ ι → F2) ℂ),
          (shorCircuit (fun j => fullLayer (g j).toSymp (k₀ j))
            (fun j => CatCircuit.full (g j).toSymp) (idealPrep (subState (catCode ι))) m
            (minWeightSympDecoder fun j : Fin m => (g j).toSymp) t ((t + 1) * (t + 1))
            ρ).IsKrausFault Φ K →
          ∀ (a : ∀ l, A l) (ψ : (ι → F2) → ℂ), Gadget.IsPrep F z t v
            ((shorCircuit (fun j => fullLayer (g j).toSymp (k₀ j))
              (fun j => CatCircuit.full (g j).toSymp) (idealPrep (subState (catCode ι))) m
              (minWeightSympDecoder fun j : Fin m => (g j).toSymp) t ((t + 1) * (t + 1))
              ρ).krausOp K a *ᵥ ψ) Φ.card := by
  obtain ⟨m, g, k₀, hspan, hgS, hk₀⟩ := exists_fullCat_generators T
  refine ⟨m, g, k₀, hspan, hgS, fun ρ Φ A K hK a ψ => ?_⟩
  obtain ⟨hGc, hPc⟩ := idealCat_hyps (κ := ι) t
  exact shorCircuit_hilbert_isPrep hST hT (fun j k => fullLayer_toSymp _ _ k)
    (fun j => (hk₀ j).symm ▸ hgS j) (by simpa only [CatCircuit.full_pauli] using hspan) le_rfl
    (by simpa only [CatCircuit.full_pauli] using isSympDecoder_minWeightSympDecoder _ t)
    hGc hPc F z hMin hd hv hv0 ρ hK a ψ

end ShorPrepHilbert

/-! ### A preparation circuit followed by a circuit on the data -/

section Apply

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `(v, M) ↦ M v`. -/
noncomputable def applyBil :
    ((ι → F2) → ℂ) →ₗ[ℂ] Matrix (ι → F2) (ι → F2) ℂ →ₗ[ℂ] ((ι → F2) → ℂ) :=
  LinearMap.mk₂ ℂ (fun v M => M *ᵥ v) (fun _ _ _ => Matrix.mulVec_add _ _ _)
    (fun _ _ _ => Matrix.mulVec_smul _ _ _) (fun _ _ _ => Matrix.add_mulVec _ _ _)
    (fun _ _ _ => Matrix.smul_mulVec _ _ _)

/-- **A preparation circuit `P` (on a sub-register `ep (Qp)`) followed by a circuit `D` from the
data block to itself**, as a preparation circuit on the register `Q`. -/
noncomputable def applyGadget {Q Qp Lp Ld : Type*} [Fintype Q] [DecidableEq Q] [Fintype Qp]
    [DecidableEq Qp] (P : LocGadget Qp Lp ((ι → F2) → ℂ)) (ep : Qp → Q)
    (D : LocGadget Q Ld (Matrix (ι → F2) (ι → F2) ℂ)) :
    LocGadget Q (Lp ⊕ Ld) ((ι → F2) → ℂ) where
  supp := Sum.elim (fun l => (P.supp l).image ep) D.supp
  eval := mlSumElim applyBil (P.eval.compLinearMap fun _ => restrictLin ep) D.eval

/-- The Pauli branch of a preparation followed by a circuit, and its two parts. -/
theorem applyGadget_pauli {Q Qp Lp Ld : Type*} [Fintype Q] [DecidableEq Q] [Fintype Qp]
    [DecidableEq Qp] (P : LocGadget Qp Lp ((ι → F2) → ℂ)) {ep : Qp → Q}
    (hep : Function.Injective ep) (D : LocGadget Q Ld (Matrix (ι → F2) (ι → F2) ℂ))
    {Φ : Finset (Lp ⊕ Ld)} {Pf : Lp ⊕ Ld → Pauli Q} (hPf : (applyGadget P ep D).IsPauliFault Φ Pf) :
    P.IsPauliFault Φ.toLeft (fun l => pullP ep (Pf (Sum.inl l))) ∧
      D.IsPauliFault Φ.toRight (fun l => Pf (Sum.inr l)) ∧
      (applyGadget P ep D).pauliBranch Pf =
        D.pauliBranch (fun l => Pf (Sum.inr l)) *ᵥ
          P.pauliBranch (fun l => pullP ep (Pf (Sum.inl l))) := by
  obtain ⟨hF, hr⟩ := restrict_pauli P hep (Pf := fun l => Pf (Sum.inl l)) (Φ' := Φ.toLeft)
    (fun l hl => hPf.1 _ (Finset.mem_toLeft.1 hl))
    (fun l hl => hPf.2 _ fun h' => hl (Finset.mem_toLeft.2 h'))
  refine ⟨hF, ⟨fun l hl => hPf.1 (Sum.inr l) (Finset.mem_toRight.1 hl),
    fun l hl => hPf.2 (Sum.inr l) fun h' => hl (Finset.mem_toRight.2 h')⟩, ?_⟩
  change D.pauliBranch _ *ᵥ P.eval (fun l => restrictLin ep (Pauli.toMatrix (Pf (Sum.inl l)))) = _
  rw [congrArg P.eval hr]
  rfl

end Apply

/-! ### Section 13.1.1: verification by error detection, in Hilbert space -/

section Detect

variable {ι κ Lc Le Φc lam κs : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype lam] [DecidableEq lam]

/-- The frame preparation gadget of a non-fault-tolerant encoder (Section 13.1.1): a branch is an
output frame and a number of faults, and the frame is in the stabilizer `V` of the target when
there is no fault. -/
def encFrame (V : Submodule F2 (Symp ι F2)) :
    PrepGadget ι {p : Symp ι F2 × ℕ // p.2 = 0 → p.1 ∈ V} where
  out p := p.val.1
  faults p := p.val.2

/-- **Section 13.1.1, error detection, as a circuit**: a non-fault-tolerant encoder `Pe` of the
data block followed by `t` rounds of cat-state syndrome extraction of the generators of the full
stabilizer of the target. -/
noncomputable def detectCircuit [Fintype Le] (Pe : LocGadget ι Le ((ι → F2) → ℂ))
    (L : ℕ → CtrlLayer ι κ) (C : ℕ → CatCircuit ι κ) (Pc : LocGadget κ Lc ((κ → F2) → ℂ))
    (m t : ℕ) (ρ : ℕ → ℕ → κ → F2) :
    LocGadget (ι ⊕ κ) (Le ⊕ SeqLoc (SeqLoc (StepLoc Lc κ) m) t) ((ι → F2) → ℂ) :=
  applyGadget Pe Sum.inl (seqGadget (fun i => roundGadget L C Pc m (ρ i)) t)

/-- **Section 13.1.1, error detection, in Hilbert space, arbitrary CP faults.** Let the encoder
circuit `Pe` be any circuit preparing (a multiple of) the target `enc v` when it has no fault,
and keep the state only when each of the `t` rounds of syndrome measurement of the full
stabilizer `T` of the target reports the trivial syndrome. For every accepted record, every fault
path `Φ` (encoder and verification) and every choice of Kraus operators of arbitrary CP maps at
the locations of `Φ`, the prepared vector satisfies the Hilbert PPP and PCP with `#Φ` faults. -/
theorem detectCircuit_hilbert_isPrep [Finite κs] [Finite Lc] [Fintype Le] {S T : StabCode ι}
    (hST : S ≤ T) (hT : IsStateHat T.hat) {L : ℕ → CtrlLayer ι κ} {C : ℕ → CatCircuit ι κ}
    (hLC : ∀ j k, ((L j).op k).toSymp = push (C j).pos (mask (Pi.single k 1) (C j).ctrl))
    (hS : ∀ j, (L j).word (fun _ => 1) ∈ T) {m t : ℕ}
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = T.hat)
    {Gc : PrepGadget κ Φc}
    (hGc : ∀ φ, Gc.faults φ ≤ t → Decodes (catHat κ) (Gc.faults φ) (Gc.out φ) 0)
    {Pc : LocGadget κ Lc ((κ → F2) → ℂ)}
    (hPc : ∀ (Ψ : Finset Lc) (Pf : Lc → Pauli κ), Pc.IsPauliFault Ψ Pf →
      RealizesPrep Gc Ψ.card (subState (catCode κ)) (Pc.pauliBranch Pf))
    (F : S.Frame lam κs) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
    (hd : S.DistGE (2 * t + 1)) {v : (lam → F2) → ℂ}
    (hv : F.encoderMatrix z *ᵥ v ∈ T.codeSpace) (hv0 : F.encoderMatrix z *ᵥ v ≠ 0)
    {Pe : LocGadget ι Le ((ι → F2) → ℂ)}
    (hPe : ∃ c : ℂ, Pe.eval (fun _ => 1) = c • (F.encoderMatrix z *ᵥ v))
    (ρ : ℕ → ℕ → κ → F2) (hρ : ∀ i < t, recSynd m ρ i = 0)
    {Φ : Finset (Le ⊕ SeqLoc (SeqLoc (StepLoc Lc κ) m) t)}
    {A : Le ⊕ SeqLoc (SeqLoc (StepLoc Lc κ) m) t → Type*}
    {K : ∀ l, A l → Matrix (ι ⊕ κ → F2) (ι ⊕ κ → F2) ℂ}
    (hK : (detectCircuit Pe L C Pc m t ρ).IsKrausFault Φ K) (a : ∀ l, A l) :
    Gadget.IsPrep F z t v ((detectCircuit Pe L C Pc m t ρ).krausOp K a) Φ.card := by
  let := Fintype.ofFinite Lc
  have hG : ∀ j, ((C j).gadget Gc).IsMeasStep (C j).pauli t :=
    fun j => (C j).gadget_isMeasStep hGc
  obtain ⟨hP, hC⟩ := detectPrep_isPPP_isPCP (hat_le_dual_of_le hST hT) hT hM hG
    (E := encFrame T.hat) fun φ h => φ.property h
  refine Gadget.mem_prepSpace.1 (LocGadget.krausOp_mem_of_forall_pauli _
    (fun Pf hPf => Gadget.mem_prepSpace.2 ?_) hK a)
  obtain ⟨hF, h2, hval⟩ := applyGadget_pauli Pe Sum.inl_injective _ hPf
  rw [detectCircuit, hval]
  have hreal := (rounds_realizes T L C hLC hS hPc m ρ t h2).mono
    (Set.singleton_subset_iff.2 hv)
  set ζ := F.encoderMatrix z *ᵥ v
  set W : Set (Symp ι F2) := if Φ.toLeft.card = 0 then {0} else Set.univ
  have hu : Pe.pauliBranch (fun l => pullP Sum.inl (Pf (Sum.inl l))) ∈
      Submodule.span ℂ ((fun w => frameState w ζ) '' W) := by
    by_cases h0 : Φ.toLeft.card = 0
    · have hW : W = {0} := by simp only [W, h0, ↓reduceIte]
      rw [hW, Set.image_singleton]
      have hone : (fun l => Pauli.toMatrix (pullP Sum.inl (Pf (Sum.inl l)))) = fun _ => 1 := by
        funext l
        have h1 := hF.2 l (by rw [Finset.card_eq_zero.1 h0]; exact Finset.notMem_empty l)
        dsimp only at h1
        rw [h1, map_one]
      obtain ⟨c, hc⟩ := hPe
      change Pe.eval _ ∈ _
      rw [hone, hc]
      refine Submodule.smul_mem _ c (Submodule.subset_span ?_)
      change ζ = Pauli.toMatrix (GenPauli.ofSymp 0) *ᵥ ζ
      rw [show (GenPauli.ofSymp 0 : Pauli ι) = 1 from rfl, map_one, Matrix.one_mulVec]
    · have hW : W = Set.univ := by simp only [W, h0, ↓reduceIte]
      rw [hW, Set.image_univ]
      exact mem_span_frameState hv0 _
  refine isPrep_of_realizesTr hST F z hMin hd hv hP hC hreal W (fun w hw b hok hb => ?_) hu
  have hw0 : Φ.toLeft.card = 0 → w ∈ T.hat := fun h0 => by
    have hW : W = {0} := by simp only [W, h0, ↓reduceIte]
    rw [hW] at hw
    rw [Set.mem_singleton_iff.1 hw]
    exact T.hat.zero_mem
  have hacc : DetectFaults.Accepted (encFrame T.hat) (fun j => (C j).gadget Gc) m t
      ⟨⟨(w, Φ.toLeft.card), hw0⟩, b⟩ := fun i hi => by
    change shorSynd _ m w b i = 0
    rw [hok i hi, hρ i hi]
  refine ⟨⟨⟨⟨(w, Φ.toLeft.card), hw0⟩, b⟩, hacc⟩, ?_, rfl⟩
  have h3 : #Φ.toLeft + #Φ.toRight = #Φ := Finset.card_toLeft_add_card_toRight (u := Φ)
  change Φ.toLeft.card + ∑ i ∈ range t, roundFaults _ m (b i) ≤ _
  change ∑ i ∈ range t, roundFaults _ m (b i) ≤ #Φ.toRight at hb
  omega

end Detect

end AncCircuit

end PauliFrame
