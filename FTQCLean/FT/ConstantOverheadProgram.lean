/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadAdaptive

/-!
# Computations by teleported gates with corrections

A teleported gate acts after a known logical Pauli operator, the decoded Bell outcome. If the gate
is not a Clifford gate, this operator does not pass it as a Pauli operator, and the next step
corrects the error. Here a gate takes two steps: in the first the gate acts, in the second a
correction, which depends on the outcomes.

## Main statements

* `ConstantOverheadProtocol.Compiled`: the gates and their corrections.
* `ConstantOverheadProtocol.Compiled.exists_regIdeal_eq`: on every record, the state is that after
  the gates without teleportations, up to a phase and a known Pauli operator.
* `ConstantOverheadProtocol.Compiled.exists_controller`: one controller, which knows only the
  measurement outcomes, chooses the corrections for every noise. The ideal final state is that
  of the gates, up to a Pauli operator that the controller knows (`AdaptiveRun.HasIdealState`).

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 6 and 7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadProtocol

/-! ### Operators up to a phase and a Pauli operator -/

section Phase

variable {Q : Type*} [Fintype Q] [DecidableEq Q]

/-- The Pauli operator of a symplectic vector on a state. -/
noncomputable def pauliOn (f : Symp Q F2) (Ψ : (Q → F2) → ℂ) : (Q → F2) → ℂ :=
  Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ Ψ

theorem exists_unit_smul {P P' : Pauli Q} (h : P.toSymp = P'.toSymp) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Pauli.toMatrix P' = c • Pauli.toMatrix P := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  exact ⟨Complex.I ^ a.val, by rw [norm_pow, Complex.norm_I, one_pow], by
    rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]⟩

/-- Two Pauli operators multiply, up to a phase, to that of the sum. -/
theorem pauliOn_pauliOn (f g : Symp Q F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ Ψ, pauliOn f (pauliOn g Ψ) = c • pauliOn (f + g) Ψ := by
  obtain ⟨c, hc, h⟩ := exists_unit_smul (P := (GenPauli.ofSymp (f + g) : Pauli Q))
    (P' := GenPauli.ofSymp f * GenPauli.ofSymp g) (by simp)
  exact ⟨c, hc, fun Ψ => by
    rw [pauliOn, pauliOn, Matrix.mulVec_mulVec, ← map_mul, h, Matrix.smul_mulVec, pauliOn]⟩

theorem pauliOn_smul (f : Symp Q F2) (c : ℂ) (Ψ : (Q → F2) → ℂ) :
    pauliOn f (c • Ψ) = c • pauliOn f Ψ := Matrix.mulVec_smul _ _ _

theorem pauliOn_zero (Ψ : (Q → F2) → ℂ) : pauliOn 0 Ψ = Ψ := by
  rw [pauliOn, ofSymp_zero, map_one, Matrix.one_mulVec]

/-- A Pauli operator shifts the probabilities of the outcomes of the `Z` measurement. -/
theorem norm_pauliOn (f : Symp Q F2) (Ψ : (Q → F2) → ℂ) (y : Q → F2) :
    ‖pauliOn f Ψ y‖ = ‖Ψ (y + Symp.x f)‖ := by
  rw [pauliOn, Pauli.toMatrix_mulVec_apply, norm_mul, norm_mul, norm_pow, norm_pow, Complex.norm_I,
    norm_neg, norm_one, one_pow, one_pow, one_mul, one_mul]
  rfl

end Phase

section Program

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D : ℕ}

/-- A gate on the active blocks of step `t`, as an operation on the register. -/
noncomputable def blockOp (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (t : ℕ)
    (U : Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (Ψ : (β × Q → F2) → ℂ) : (β × Q → F2) → ℂ :=
  onPart (blockSplit Q (act t)) (fun χ => U *ᵥ χ) Ψ

theorem blockOp_smul (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (t : ℕ)
    (U : Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ) (c : ℂ)
    (Ψ : (β × Q → F2) → ℂ) : blockOp act t U (c • Ψ) = c • blockOp act t U Ψ :=
  onPart_smul _ (fun _ _ => Matrix.mulVec_smul _ _ _) _ _

/-- The symplectic vector `g` on the active blocks of step `t`. -/
def extS (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (t : ℕ)
    (g : Symp ({b // act t b} × Q) F2) : Symp (β × Q) F2 :=
  glueS (blockSplit Q (act t)) g 0

/-- The logical Pauli operator of a decoded Bell outcome comes before the gate of the step. -/
theorem onPart_pauli_eq (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (t : ℕ)
    (U : Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ)
    (g : Symp ({b // act t b} × Q) F2) (Ψ : (β × Q → F2) → ℂ) :
    onPart (blockSplit Q (act t)) (fun χ => U *ᵥ (Pauli.toMatrix (GenPauli.ofSymp g) *ᵥ χ)) Ψ =
      blockOp act t U (pauliOn (extS act t g) Ψ) := by
  have h : onPart (blockSplit Q (act t)) (fun χ => Pauli.toMatrix (GenPauli.ofSymp g) *ᵥ χ) Ψ =
      pauliOn (extS act t g) Ψ := by
    have h1 := onPart_toMatrix (blockSplit Q (act t)) (f := 0) (g := g) (z := 1) (V := Set.univ)
      (K := fun χ => Pauli.toMatrix (GenPauli.ofSymp g) *ᵥ χ) (L := id)
      (fun c χ => Matrix.mulVec_smul _ _ _) (fun χ _ => by
        have h2 : onA (blockSplit Q (act t)) 0 = 0 := by
          funext x
          cases x <;> rfl
        rw [h2, ofSymp_zero, map_one, Matrix.one_mulVec, one_smul, id]) (Ψ := Ψ)
      fun _ => Set.mem_univ _
    rw [ofSymp_zero, map_one, Matrix.one_mulVec, one_smul] at h1
    refine h1.trans (congrArg _ ?_)
    exact ext_fiber _ fun y => by rw [fiber_onPart, id]
  refine ext_fiber (blockSplit Q (act t)) fun y => ?_
  rw [← h, blockOp, fiber_onPart, fiber_onPart, fiber_onPart]

/-- **The two steps of a gate.** In the step `2 j` the gate `U j` acts, whatever the outcomes. In
the step `2 j + 1` one of the gates `W j i` acts: it corrects what `U j` makes of the Pauli operator
`f` before it (`corr`), up to a phase and a Pauli operator `push`, and maps Pauli operators to Pauli
operators (`conj`). -/
structure Compiled (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (a : ℕ) where
  /-- The gates. -/
  U : ∀ j, Matrix ({b // act (2 * j) b} × Q → F2) ({b // act (2 * j) b} × Q → F2) ℂ
  /-- The possible corrections. -/
  W : ∀ j, Fin a →
    Matrix ({b // act (2 * j + 1) b} × Q → F2) ({b // act (2 * j + 1) b} × Q → F2) ℂ
  /-- The correction for the Pauli operator before the gate. -/
  corr : ℕ → Symp (β × Q) F2 → Fin a
  /-- The Pauli operator after gate and correction. -/
  push : ℕ → Symp (β × Q) F2 → Symp (β × Q) F2
  /-- The Pauli operator after a correction, for one before it. -/
  conj : ℕ → Fin a → Symp (β × Q) F2 → Symp (β × Q) F2
  corr_spec : ∀ j f, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ Ψ, blockOp act (2 * j + 1) (W j (corr j f))
    (blockOp act (2 * j) (U j) (pauliOn f Ψ)) =
      c • pauliOn (push j f) (blockOp act (2 * j) (U j) Ψ)
  conj_spec : ∀ j i f, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ Ψ, blockOp act (2 * j + 1) (W j i) (pauliOn f Ψ) =
    c • pauliOn (conj j i f) (blockOp act (2 * j + 1) (W j i) Ψ)

namespace Compiled

variable {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {a : ℕ}
  (G : Compiled (Q := Q) act a)

/-- The state after `j` gates without noise and without teleportations. -/
noncomputable def target (Ψ₀ : (β × Q → F2) → ℂ) : ℕ → (β × Q → F2) → ℂ
  | 0 => Ψ₀
  | j + 1 => blockOp act (2 * j) (G.U j) (target Ψ₀ j)

/-- The known Pauli operator before the gate `j`, if the decoded Bell outcome of step `t` is
`o t`. -/
def frame (o : ∀ t, Symp ({b // act t b} × Q) F2) : ℕ → Symp (β × Q) F2
  | 0 => 0
  | j + 1 =>
    let f := extS act (2 * j) (o (2 * j)) + frame o j
    G.conj j (G.corr j f) (extS act (2 * j + 1) (o (2 * j + 1))) + G.push j f

/-- The gate of the step `t` for the decoded Bell outcomes `o`. -/
def gate (o : ∀ t, Symp ({b // act t b} × Q) F2) (t : ℕ) :
    Matrix ({b // act t b} × Q → F2) ({b // act t b} × Q → F2) ℂ :=
  if h : t % 2 = 0 then
    (show 2 * (t / 2) = t by omega) ▸ G.U (t / 2)
  else (show 2 * (t / 2) + 1 = t by omega) ▸
    G.W (t / 2) (G.corr (t / 2) (extS act (2 * (t / 2)) (o (2 * (t / 2))) + G.frame o (t / 2)))

theorem gate_even (o : ∀ t, Symp ({b // act t b} × Q) F2) (j : ℕ) :
    G.gate o (2 * j) = G.U j := by
  have h : ∀ i (h : 2 * i = 2 * j), i = j → h ▸ G.U i = G.U j := by
    rintro i h rfl
    rfl
  rw [gate, dite_eq_left (show 2 * j % 2 = 0 by omega)]
  exact h _ _ (by omega)

theorem gate_odd (o : ∀ t, Symp ({b // act t b} × Q) F2) (j : ℕ) :
    G.gate o (2 * j + 1) = G.W j (G.corr j (extS act (2 * j) (o (2 * j)) + G.frame o j)) := by
  have h : ∀ i (h : 2 * i + 1 = 2 * j + 1), i = j →
      h ▸ G.W i (G.corr i (extS act (2 * i) (o (2 * i)) + G.frame o i)) =
        G.W j (G.corr j (extS act (2 * j) (o (2 * j)) + G.frame o j)) := by
    rintro i h rfl
    rfl
  rw [gate, dite_eq_right (show ¬ (2 * j + 1) % 2 = 0 by omega)]
  exact h _ _ (by omega)

theorem frame_congr {o o' : ∀ t, Symp ({b // act t b} × Q) F2} {j : ℕ}
    (h : ∀ t < 2 * j, o t = o' t) : G.frame o j = G.frame o' j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [frame]
    rw [ih fun t ht => h t (by omega), h (2 * j) (by omega), h (2 * j + 1) (by omega)]

/-- The gate of a step depends only on the decoded outcomes of earlier steps. -/
theorem gate_congr {o o' : ∀ t, Symp ({b // act t b} × Q) F2} {t : ℕ}
    (h : ∀ i < t, o i = o' i) : G.gate o t = G.gate o' t := by
  obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
  · rw [gate_even, gate_even]
  · rw [gate_odd, gate_odd, G.frame_congr fun i hi => h i (by omega), h (2 * j) (by omega)]

/-- **The corrections work**: on every record the state after `2 j` steps is the state after `j`
gates, up to a phase and the known Pauli operator. -/
theorem exists_regIdeal_eq {C : CSSCode Q} {steps : ℕ → RegStep (blockCSS β C).toStabCode}
    {o : ∀ t, Symp ({b // act t b} × Q) F2}
    {N : ℕ} (hs : ∀ t < 2 * N, ∀ Ψ₀, regIdeal steps Ψ₀ (t + 1) =
      blockOp act t (G.gate o t) (pauliOn (extS act t (o t)) (regIdeal steps Ψ₀ t)))
    (Ψ₀ : (β × Q → F2) → ℂ) {j : ℕ} (hj : j ≤ N) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ regIdeal steps Ψ₀ (2 * j) = c • pauliOn (G.frame o j) (G.target Ψ₀ j) := by
  induction j with
  | zero => exact ⟨1, norm_one, by rw [one_smul, frame, pauliOn_zero]; rfl⟩
  | succ j ih =>
    obtain ⟨c, hc, h⟩ := ih (by omega)
    set f := extS act (2 * j) (o (2 * j)) + G.frame o j with hf
    set g := extS act (2 * j + 1) (o (2 * j + 1)) with hg
    obtain ⟨c₁, hc₁, h₁⟩ := pauliOn_pauliOn (extS act (2 * j) (o (2 * j))) (G.frame o j)
    obtain ⟨c₂, hc₂, h₂⟩ := G.conj_spec j (G.corr j f) g
    obtain ⟨c₃, hc₃, h₃⟩ := G.corr_spec j f
    obtain ⟨c₄, hc₄, h₄⟩ := pauliOn_pauliOn (G.conj j (G.corr j f) g) (G.push j f)
    refine ⟨c * c₁ * c₂ * c₃ * c₄, by simp only [norm_mul, hc, hc₁, hc₂, hc₃, hc₄, mul_one], ?_⟩
    rw [show 2 * (j + 1) = 2 * j + 1 + 1 by ring, hs _ (by omega), hs _ (by omega), h,
      gate_even, gate_odd, pauliOn_smul, h₁, ← hf, smul_smul, blockOp_smul, pauliOn_smul,
      blockOp_smul, h₂, h₃, pauliOn_smul, h₄, smul_smul, smul_smul, smul_smul]
    simp only [mul_assoc]
    rfl

/-! ### The adaptive computation -/

variable {Pp : DistProblem Cp Op Q} {τp : Cp → Q → Fin S} {Pb : DistProblem Cb Ob Q}
  {τb : Cb → Q → Fin S}

section IdealState

variable {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)}
  {decB : ∀ T, Decoder (spacetime Pb T)}
  {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} {V : Type}

/-- **The final state of the ideal computation is `Ξ`** up to a phase and the Pauli operator
`frame r`, which the controller computes from the record: on every record that the noise can
cause. -/
def _root_.ConstantOverheadProtocol.AdaptiveRun.HasIdealState
    (R : AdaptiveRun Pp τp Pb τb C decP decB act e V) (Ψ₀ : (β × Q → F2) → ℂ)
    (frame : Record β Q Cp Cb act D → Symp (β × Q) F2) (Ξ : (β × Q → F2) → ℂ) : Prop :=
  ∀ r, Caused Pp τp Pb τb act (e r) r → ∃ c : ℂ, ‖c‖ = 1 ∧
    regIdeal (regSteps C Pp τp Pb τb act (e r) (R.steps r)) Ψ₀ D = c • pauliOn (frame r) Ξ

/-- A readout that first corrects the Pauli operator of the final state has the law of `Ξ`. -/
theorem _root_.ConstantOverheadProtocol.AdaptiveRun.HasIdealState.hasIdealLaw [DecidableEq V]
    {R : AdaptiveRun Pp τp Pb τb C decP decB act e V} {Ψ₀ Ξ : (β × Q → F2) → ℂ}
    {frame : Record β Q Cp Cb act D → Symp (β × Q) F2} (h : R.HasIdealState Ψ₀ frame Ξ)
    {g : (β × Q → F2) → V} (hR : R.read = fun r y => g (y + Symp.x (frame r))) :
    R.HasIdealLaw Ψ₀ fun v => ∑ y with g y = v, ‖Ξ y‖ ^ 2 := by
  intro r hr _ v
  obtain ⟨c, hc, h⟩ := h r hr
  rw [h, hR]
  simp only [sum_filter]
  refine Fintype.sum_equiv (Equiv.addRight (Symp.x (frame r))) _ _ fun y => ?_
  rw [Pi.smul_apply, norm_smul, hc, one_mul, norm_pauliOn]
  rfl

end IdealState

/-- **Every compiled circuit has one controller for all noises.** The correction `ctrl r j` of the
gate `j` is a function of the outcomes before it, and the Pauli frame `frame` a function of the
outcomes. For every noise `e` that depends only on earlier outcomes there are computations with the
gates `U j` and `W j (ctrl r j)` that read `g` after the correction of the frame. Each computation
with these gates has as its ideal final state that after all gates, up to the frame. -/
theorem exists_controller {N : ℕ} (hD : D = 2 * N) {C : CSSCode Q}
    (hU : ∀ j, ∀ χ ∈ (blockCSS {b // act (2 * j) b} C).toStabCode.codeSpace,
      G.U j *ᵥ χ ∈ (blockCSS {b // act (2 * j) b} C).toStabCode.codeSpace)
    (hW : ∀ j i, ∀ χ ∈ (blockCSS {b // act (2 * j + 1) b} C).toStabCode.codeSpace,
      G.W j i *ᵥ χ ∈ (blockCSS {b // act (2 * j + 1) b} C).toStabCode.codeSpace)
    (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    {V : Type} (g : (β × Q → F2) → V)
    (hg : ∀ y, ∀ c ∈ (blockCSS β C).C_X, g (y + c) = g y) (Ψ₀ : (β × Q → F2) → ℂ) :
    ∃ (ctrl : Record β Q Cp Cb act D → ℕ → Fin a)
      (frame : Record β Q Cp Cb act D → Symp (β × Q) F2),
      (∀ (j : ℕ) r r', (∀ i : Fin D, i.val ≤ 2 * j → r i = r' i) → ctrl r j = ctrl r' j) ∧
      ∀ e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2,
        (IsCausal e → ∃ R : AdaptiveRun Pp τp Pb τb C decP decB act e V,
          (∀ r j, (R.steps r (2 * j)).U = G.U j ∧
            (R.steps r (2 * j + 1)).U = G.W j (ctrl r j)) ∧
          R.read = fun r y => g (y + Symp.x (frame r))) ∧
        ∀ R : AdaptiveRun Pp τp Pb τb C decP decB act e V,
          (∀ r, ∀ j < N, (R.steps r (2 * j)).U = G.U j ∧
            (R.steps r (2 * j + 1)).U = G.W j (ctrl r j)) →
          R.HasIdealState Ψ₀ frame (G.target Ψ₀ N) := by
  let o := recOut (D := D) Pp Pb decP decB act
  have ho : ∀ (t : ℕ) r r', (∀ i : Fin D, i.val < t → r i = r' i) → ∀ i < t, o r i = o r' i :=
    fun t r r' h i hi => recOut_congr Pp Pb decP decB act fun k hk => h k (hk.trans_lt hi)
  refine ⟨fun r j => G.corr j (extS act (2 * j) (o r (2 * j)) + G.frame (o r) j),
    fun r => G.frame (o r) N, fun j r r' h => ?_, fun e => ⟨fun he => ?_, ?_⟩⟩
  · have h1 := ho (2 * j + 1) r r' fun i hi => h i (by omega)
    beta_reduce
    rw [h1 _ (by omega), G.frame_congr fun i hi => h1 i (by omega)]
  · obtain ⟨R, hR, hread⟩ := exists_adaptiveRun (τp := τp) (τb := τb) C decP decB act he
      (fun r t => G.gate (o r) t)
      (fun r t => by
        obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
        · rw [gate_even]
          exact hU j
        · rw [gate_odd]
          exact hW j _)
      (fun t r r' h _ => G.gate_congr (ho t r r' fun i hi => h i hi))
      (fun r y => g (y + Symp.x (G.frame (o r) N)))
      (fun r y c hc => by rw [add_right_comm]; exact hg _ c hc)
    exact ⟨R, fun r j => ⟨(hR _ _).trans (G.gate_even _ j), (hR _ _).trans (G.gate_odd _ j)⟩, hread⟩
  · intro R hR r hr
    subst hD
    exact G.exists_regIdeal_eq (o := o r)
      (steps := regSteps C Pp τp Pb τb act (e r) (R.steps r)) (N := N) (fun t ht Ψ => by
        have h1 : (R.steps r t).U = G.gate (o r) t := by
          obtain ⟨j, rfl | rfl⟩ : ∃ j, t = 2 * j ∨ t = 2 * j + 1 := ⟨t / 2, by omega⟩
          · exact (hR r j (by omega)).1.trans (G.gate_even _ j).symm
          · exact (hR r j (by omega)).2.trans (G.gate_odd _ j).symm
        have h2 : o r t = (R.steps r t).out := (R.out_eq_recOut hr ht).symm
        rw [← onPart_pauli_eq, regIdeal, ← h1, h2]
        rfl) Ψ₀ le_rfl

end Compiled

end Program

end ConstantOverheadProtocol
