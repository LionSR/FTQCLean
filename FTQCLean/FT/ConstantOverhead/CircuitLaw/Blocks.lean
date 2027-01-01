/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Adaptive

/-!
# An extraction round on two sets of blocks

The syndrome extraction acts on every block separately. So a round on the product of a state of the
blocks `γ` and a state of the blocks `δ` is the product of two rounds.

In the model of the constant-overhead theorem all blocks are in the encoded state from the start. In
a real circuit a block exists only after its factory has ended. The two agree for a round without
errors on the blocks that do not exist yet.

## Main statements

* `ConstantOverheadProtocol.extractionRound_blkTensor`: a round on a product of two sets of blocks
  is the product of two rounds, for all faults and all outcomes.
* `ConstantOverheadProtocol.extractionRound_idle`: blocks in a code state, without errors in the
  round, have the check outcomes zero and keep their state. The other blocks go through a round of
  their own.

`FTQCLean.FT.ConstantOverhead.CircuitLaw.Delivery` has the same for the whole computation, with
teleportations between the rounds.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7. The source does not state this separately.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadProtocol

section Split

variable {β γ δ Q A B : Type*} {S : ℕ}

/-- The values on the blocks `j c`. -/
def onBlk (j : γ → β) (x : β × A → F2) : γ × A → F2 := fun y => x (j y.1, y.2)

/-- The values on the qubits of the blocks `j c` with their check qubits. -/
def onBlkWire (j : γ → β) (s : Wire (β × Q) (β × A) (β × B) → F2) :
    Wire (γ × Q) (γ × A) (γ × B) → F2 :=
  Sum.elim (onBlk j fun q => s (.inl q))
    (Sum.elim (onBlk j fun i => s (.inr (.inl i))) (onBlk j fun i => s (.inr (.inr i))))

/-- The part of a Pauli operator on the blocks `j c`, with the phase `a`. -/
def blkPauli (j : γ → β) (a : ZMod 4) (P : Pauli (Wire (β × Q) (β × A) (β × B))) :
    Pauli (Wire (γ × Q) (γ × A) (γ × B)) :=
  ⟨onBlkWire j P.x, onBlkWire j P.z, a⟩

/-- **The product** of a state of the blocks `γ` and a state of the blocks `δ`. -/
def blkTensor (e : γ ⊕ δ ≃ β) (χ : (γ × A → F2) → ℂ) (ψ : (δ × A → F2) → ℂ) :
    (β × A → F2) → ℂ :=
  fun d => χ (onBlk (e ∘ .inl) d) * ψ (onBlk (e ∘ .inr) d)

/-- The product of two states of blocks with their check qubits. -/
def wireTensor (e : γ ⊕ δ ≃ β) (Ψ : (Wire (γ × Q) (γ × A) (γ × B) → F2) → ℂ)
    (Θ : (Wire (δ × Q) (δ × A) (δ × B) → F2) → ℂ) : (Wire (β × Q) (β × A) (β × B) → F2) → ℂ :=
  fun s => Ψ (onBlkWire (e ∘ .inl) s) * Θ (onBlkWire (e ∘ .inr) s)

theorem onBlkWire_add (j : γ → β) (s t : Wire (β × Q) (β × A) (β × B) → F2) :
    onBlkWire j (s + t) = onBlkWire j s + onBlkWire j t := by
  funext w
  rcases w with w | w | w <;> rfl

variable [Fintype β] [Fintype γ] [Fintype δ] [Fintype A]

theorem sum_splitBlk {M : Type*} [AddCommMonoid M] (e : γ ⊕ δ ≃ β) (f : β × A → M) :
    ∑ x, f x = ∑ x : γ × A, f (e (.inl x.1), x.2) + ∑ x : δ × A, f (e (.inr x.1), x.2) := by
  rw [Fintype.sum_prod_type, ← e.sum_comp, Fintype.sum_sum_type, Fintype.sum_prod_type,
    Fintype.sum_prod_type]

theorem dotProduct_onBlk (e : γ ⊕ δ ≃ β) (x y : β × A → F2) :
    x ⬝ᵥ y = onBlk (e ∘ .inl) x ⬝ᵥ onBlk (e ∘ .inl) y +
      onBlk (e ∘ .inr) x ⬝ᵥ onBlk (e ∘ .inr) y :=
  sum_splitBlk e _

variable [Fintype Q] [Fintype B]

theorem dotProduct_onBlkWire (e : γ ⊕ δ ≃ β) (x y : Wire (β × Q) (β × A) (β × B) → F2) :
    x ⬝ᵥ y = onBlkWire (e ∘ .inl) x ⬝ᵥ onBlkWire (e ∘ .inl) y +
      onBlkWire (e ∘ .inr) x ⬝ᵥ onBlkWire (e ∘ .inr) y := by
  simp only [dotProduct, Fintype.sum_sum_type, onBlkWire, Sum.elim_inl, Sum.elim_inr]
  rw [sum_splitBlk e, sum_splitBlk e (A := A), sum_splitBlk e (A := B)]
  simp only [onBlk, Function.comp_apply]
  abel

variable [DecidableEq β] [DecidableEq γ] [DecidableEq δ]

omit [Fintype B] in
/-- The gates of a step act on every block separately. -/
theorem onBlkWire_layerMap (j : γ → β) (HA : Matrix A Q F2)
    (τA : A → Q → Fin S) (HB : Matrix B Q F2) (τB : B → Q → Fin S) (n : ℕ)
    (s : Wire (β × Q) (β × A) (β × B) → F2) :
    onBlkWire j (layerMap (blockMat β HA) (blockSched β τA) (blockMat β HB) (blockSched β τB)
      n s) = layerMap (blockMat γ HA) (blockSched γ τA) (blockMat γ HB) (blockSched γ τB) n
        (onBlkWire j s) := by
  funext w
  rcases w with ⟨c, q⟩ | ⟨c, i⟩ | ⟨c, i⟩ <;>
    simp only [onBlkWire, onBlk, layerMap, Sum.elim_inl, Sum.elim_inr, sum_blockMat_col,
      sum_blockMat_row] <;> rfl

variable [DecidableEq Q] [DecidableEq A] [DecidableEq B]

theorem toMatrix_mulVec_wireTensor (e : γ ⊕ δ ≃ β) (P : Pauli (Wire (β × Q) (β × A) (β × B)))
    (Ψ : (Wire (γ × Q) (γ × A) (γ × B) → F2) → ℂ)
    (Θ : (Wire (δ × Q) (δ × A) (δ × B) → F2) → ℂ) :
    Pauli.toMatrix P *ᵥ wireTensor e Ψ Θ =
      wireTensor e (Pauli.toMatrix (blkPauli (e ∘ .inl) P.phase P) *ᵥ Ψ)
        (Pauli.toMatrix (blkPauli (e ∘ .inr) 0 P) *ᵥ Θ) := by
  funext s
  rw [wireTensor, toMatrix_mulVec_apply, toMatrix_mulVec_apply, toMatrix_mulVec_apply,
    dotProduct_onBlkWire e, sgn_add, wireTensor, onBlkWire_add, onBlkWire_add]
  simp only [blkPauli, AddChar.map_zero_eq_one]
  ring

/-- **The gates and the faults of a round keep a product of two sets of blocks.** -/
theorem roundState_wireTensor (e : γ ⊕ δ ≃ β) (HA : Matrix A Q F2) (τA : A → Q → Fin S)
    (HB : Matrix B Q F2) (τB : B → Q → Fin S) (F G : ℕ → Pauli (Wire (β × Q) (β × A) (β × B)))
    (Ψ : (Wire (γ × Q) (γ × A) (γ × B) → F2) → ℂ)
    (Θ : (Wire (δ × Q) (δ × A) (δ × B) → F2) → ℂ) (n : ℕ) :
    roundState (blockMat β HA) (blockSched β τA) (blockMat β HB) (blockSched β τB) F G
        (wireTensor e Ψ Θ) n =
      wireTensor e
        (roundState (blockMat γ HA) (blockSched γ τA) (blockMat γ HB) (blockSched γ τB)
          (fun k => blkPauli (e ∘ .inl) (F k).phase (F k))
          (fun k => blkPauli (e ∘ .inl) (G k).phase (G k)) Ψ n)
        (roundState (blockMat δ HA) (blockSched δ τA) (blockMat δ HB) (blockSched δ τB)
          (fun k => blkPauli (e ∘ .inr) 0 (F k)) (fun k => blkPauli (e ∘ .inr) 0 (G k)) Θ n) := by
  induction n with
  | zero => exact toMatrix_mulVec_wireTensor e _ _ _
  | succ n ih =>
    have h : ∀ Ψ' Θ', wireTensor e Ψ' Θ' ∘ layerMap (blockMat β HA) (blockSched β τA)
        (blockMat β HB) (blockSched β τB) n =
        wireTensor e (Ψ' ∘ layerMap (blockMat γ HA) (blockSched γ τA) (blockMat γ HB)
          (blockSched γ τB) n) (Θ' ∘ layerMap (blockMat δ HA) (blockSched δ τA) (blockMat δ HB)
          (blockSched δ τB) n) := fun Ψ' Θ' => by
      funext s
      simp only [Function.comp_apply, wireTensor]
      rw [onBlkWire_layerMap,
        onBlkWire_layerMap]
    rw [roundState, ih, h, toMatrix_mulVec_wireTensor, toMatrix_mulVec_wireTensor]
    rfl

omit [Fintype Q] [Fintype B] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq Q]
  [DecidableEq A] [DecidableEq B] in
theorem hadRow_onBlk (e : γ ⊕ δ ≃ β) (m a : β × A → F2) :
    hadRow m a = hadRow (onBlk (e ∘ .inl) m) (onBlk (e ∘ .inl) a) *
      hadRow (onBlk (e ∘ .inr) m) (onBlk (e ∘ .inr) a) := by
  have h : Fintype.card (β × A) = Fintype.card (γ × A) + Fintype.card (δ × A) := by
    rw [← Fintype.card_sum]
    exact Fintype.card_congr ((e.prodCongr (Equiv.refl A)).symm.trans (Equiv.sumProdDistrib γ δ A))
  rw [hadRow, hadRow, hadRow, dotProduct_onBlk e, sgn_add, h, pow_add]
  ring

/-- **An extraction round on all blocks is the product of two rounds**, on the blocks `γ` and the
blocks `δ`, with the outcomes and the faults of these blocks. -/
theorem extractionRound_blkTensor (e : γ ⊕ δ ≃ β) (HA : Matrix A Q F2) (τA : A → Q → Fin S)
    (HB : Matrix B Q F2) (τB : B → Q → Fin S) (F G : ℕ → Pauli (Wire (β × Q) (β × A) (β × B)))
    (mA : β × A → F2) (mB : β × B → F2) (χ : (γ × Q → F2) → ℂ) (ψ : (δ × Q → F2) → ℂ) :
    extractionRound (blockMat β HA) (blockSched β τA) (blockMat β HB) (blockSched β τB) F G mA mB
        (blkTensor e χ ψ) =
      blkTensor e
        (extractionRound (blockMat γ HA) (blockSched γ τA) (blockMat γ HB) (blockSched γ τB)
          (fun k => blkPauli (e ∘ .inl) (F k).phase (F k))
          (fun k => blkPauli (e ∘ .inl) (G k).phase (G k))
          (onBlk (e ∘ .inl) mA) (onBlk (e ∘ .inl) mB) χ)
        (extractionRound (blockMat δ HA) (blockSched δ τA) (blockMat δ HB) (blockSched δ τB)
          (fun k => blkPauli (e ∘ .inr) 0 (F k)) (fun k => blkPauli (e ∘ .inr) 0 (G k))
          (onBlk (e ∘ .inr) mA) (onBlk (e ∘ .inr) mB) ψ) := by
  have h0 : prepare (Cp := β × A) (Cb := β × B) (blkTensor e χ ψ) =
      wireTensor e (prepare χ) (prepare ψ) := by
    funext s
    rw [prepare, hadRow_onBlk e, wireTensor, prepare, prepare]
    have h1 : (fun j => s (.inr (.inr j))) = 0 ↔
        (fun j => onBlkWire (e ∘ .inl) s (.inr (.inr j))) = 0 ∧
          (fun j => onBlkWire (e ∘ .inr) s (.inr (.inr j))) = 0 := by
      refine ⟨fun h => ⟨funext fun j => congrFun h _, funext fun j => congrFun h _⟩, fun h => ?_⟩
      funext ⟨b, i⟩
      obtain ⟨c | c, rfl⟩ := e.surjective b
      · exact congrFun h.1 (c, i)
      · exact congrFun h.2 (c, i)
    by_cases h2 : (fun j => onBlkWire (e ∘ .inl) s (.inr (.inr j))) = 0 <;>
      by_cases h3 : (fun j => onBlkWire (e ∘ .inr) s (.inr (.inr j))) = 0
    · rw [ite_eq_left (h1.2 ⟨h2, h3⟩), ite_eq_left h2, ite_eq_left h3]
      exact mul_mul_mul_comm _ _ _ _
    · rw [ite_eq_right fun h => h3 (h1.1 h).2, ite_eq_right h3]
      simp
    · rw [ite_eq_right fun h => h2 (h1.1 h).1, ite_eq_right h2]
      simp
    · rw [ite_eq_right fun h => h2 (h1.1 h).1, ite_eq_right h2]
      simp
  rw [extractionRound, h0, roundState_wireTensor]
  funext d
  let E : (β × A → F2) ≃ (γ × A → F2) × (δ × A → F2) :=
    (((e.prodCongr (Equiv.refl A)).symm.trans (Equiv.sumProdDistrib γ δ A)).arrowCongr
      (Equiv.refl F2)).trans (Equiv.sumArrowEquivProdArrow _ _ _)
  have hE : ∀ a, E a = (onBlk (e ∘ .inl) a, onBlk (e ∘ .inr) a) := fun a => rfl
  rw [ConstantOverheadCSS.measure, blkTensor, extractionRound, extractionRound,
    ConstantOverheadCSS.measure, ConstantOverheadCSS.measure, sum_mul_sum,
    ← Fintype.sum_prod_type', ← E.sum_comp]
  refine sum_congr rfl fun a _ => ?_
  rw [hE, hadRow_onBlk e]
  exact mul_mul_mul_comm _ _ _ _

end Split

section Idle

variable {β γ δ Q Cp Cb : Type} [Fintype β] [Fintype γ] [Fintype δ] [Fintype Q] [Fintype Cp]
  [Fintype Cb] [DecidableEq β] [DecidableEq γ] [DecidableEq δ] [DecidableEq Q] [DecidableEq Cp]
  [DecidableEq Cb] {S D : ℕ}

omit [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] in
/-- Without errors the frame of a round is zero. -/
theorem roundFrame_zero (HA : Matrix Cp Q F2) (τA : Cp → Q → Fin S) (HB : Matrix Cb Q F2)
    (τB : Cb → Q → Fin S) (t : Fin D) (n : ℕ) (h : n < S + 1) :
    roundFrame HA τA HB τB (0 : SecLoc Q Cp Cb S D → F2 × F2) t 0 n h = ⟨0, 0, 0⟩ := by
  induction n with
  | zero => ext <;> simp [roundFrame, idleStep]
  | succ n ih =>
    rw [roundFrame, ih (Nat.lt_of_succ_lt h)]
    ext <;> simp [idleStep, gateStep]

omit [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] in
/-- If the errors of a round are zero on the blocks `j c`, then its faults have no effect there. -/
theorem roundFaults_onBlk {HX : Matrix Cp Q F2} {τX : Cp → Q → Fin S} {HZ : Matrix Cb Q F2}
    {τZ : Cb → Q → Fin S} {e : RegLoc β Q Cp Cb S D → Pauli2} {t : Fin D}
    {F G : ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))}
    (hFG : RoundFaults (blockMat β HX) (blockSched β τX) (blockMat β HZ) (blockSched β τZ)
      (regErr e) t F G) (j : γ → β) (a b : ℕ → ZMod 4)
    (he : ∀ c l, roundOf l = t → e (.inl (j c, l)) = 0) :
    RoundFaults (blockMat γ HX) (blockSched γ τX) (blockMat γ HZ) (blockSched γ τZ) 0 t
      (fun k => blkPauli j (a k) (F k)) (fun k => blkPauli j (b k) (G k)) := by
  have h1 : ∀ c q (k : Fin (S + 1)), e (.inl (j c, .inl (q, k, t))) = 0 :=
    fun c q k => he c _ rfl
  have h2 : ∀ c i (k : Fin (S + 1)), e (.inl (j c, .inr (.inl (i, k, t)))) = 0 :=
    fun c i k => he c _ rfl
  have h3 : ∀ c i (k : Fin (S + 1)), e (.inl (j c, .inr (.inr (.inl (i, k, t))))) = 0 :=
    fun c i k => he c _ rfl
  have h4 : ∀ c i q, e (.inl (j c, .inr (.inr (.inr (.inl (i, q, t)))))) = 0 :=
    fun c i q => he c _ rfl
  have h5 : ∀ c i q, e (.inl (j c, .inr (.inr (.inr (.inr (.inl (i, q, t))))))) = 0 :=
    fun c i q => he c _ rfl
  refine ⟨fun k => ?_, fun k hk => ?_⟩
  · have hx : (F k).x = _ := congrArg Symp.x (hFG.idle k)
    have hz : (F k).z = _ := congrArg Symp.z (hFG.idle k)
    refine sympExt ?_ ?_
    · change onBlkWire j (F k).x = _
      rw [hx]
      funext w
      rcases w with ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩ <;>
        simp [onBlkWire, onBlk, wireSymp, idleStep, bitErr, regErr, blockOf, swapLoc, h1, h2, h3]
    · change onBlkWire j (F k).z = _
      rw [hz]
      funext w
      rcases w with ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩ <;>
        simp [onBlkWire, onBlk, wireSymp, idleStep, phaseErr, regErr, blockOf, h1, h2, h3]
  · have hx : (G k).x = _ := congrArg Symp.x (hFG.gate k hk)
    have hz : (G k).z = _ := congrArg Symp.z (hFG.gate k hk)
    refine sympExt ?_ ?_
    · change onBlkWire j (G k).x = _
      rw [hx]
      funext w
      rcases w with ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩ <;>
        simp only [onBlkWire, onBlk, wireSymp, gateStep, sum_blockMat_col, sum_blockMat_row,
          Symp.x_mk, Sum.elim_inl, Sum.elim_inr] <;>
        simp [bitErr, regErr, blockOf, swapLoc, h4, h5]
    · change onBlkWire j (G k).z = _
      rw [hz]
      funext w
      rcases w with ⟨c, w⟩ | ⟨c, w⟩ | ⟨c, w⟩ <;>
        simp only [onBlkWire, onBlk, wireSymp, gateStep, sum_blockMat_col, sum_blockMat_row,
          Symp.z_mk, Sum.elim_inl, Sum.elim_inr] <;>
        simp [phaseErr, regErr, blockOf, h4, h5]

/-- **Blocks without errors do not take part in a round.** The blocks `γ` are in the code state `χ`
and the other blocks `δ` in any state `ψ`, also one with errors. If the round has no errors on the
blocks `γ`, then their check outcomes are zero, their state is unchanged up to a phase, and the
other blocks go through a round of their own. -/
theorem extractionRound_idle (r : γ ⊕ δ ≃ β) {Op Ob : Type} [Fintype Op] [Fintype Ob]
    {Pp : DistProblem Cp Op Q} {Pb : DistProblem Cb Ob Q}
    {τp : Cp → Q → Fin S} {τb : Cb → Q → Fin S}
    {C : CSSCode Q}
    (hC : IsCodeOf C Pp Pb) (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {e : RegLoc β Q Cp Cb S D → Pauli2} {t : Fin D}
    {F G : ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))}
    (hFG : RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
      (regErr e) t F G) (he : ∀ c l, roundOf l = t → e (.inl (r (.inl c), l)) = 0)
    {χ : (γ × Q → F2) → ℂ} (hχ : χ ∈ (blockCSS γ C).toStabCode.codeSpace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mP mB (ψ : (δ × Q → F2) → ℂ),
      extractionRound (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb) F G
          mP mB (blkTensor r χ ψ) =
        if onBlk (r ∘ .inl) mP = 0 ∧ onBlk (r ∘ .inl) mB = 0 then
          c • blkTensor r χ (extractionRound (blockMat δ Pp.H) (blockSched δ τp) (blockMat δ Pb.H)
            (blockSched δ τb) (fun k => blkPauli (r ∘ .inr) 0 (F k))
            (fun k => blkPauli (r ∘ .inr) 0 (G k)) (onBlk (r ∘ .inr) mP) (onBlk (r ∘ .inr) mB) ψ)
        else 0 := by
  obtain ⟨c, hc, h⟩ := extractionRound_eq (isMeasuringCSS_block (β := γ) hτ)
    (C := blockCSS γ C) (fun i => mem_blockCSS_X.2 fun b => blockRow_mem hC.rowp i.1 b i.2)
    (fun j => mem_blockCSS_Z.2 fun b => blockRow_mem hC.rowb j.1 b j.2)
    (roundFaults_onBlk hFG (r ∘ .inl) (fun k => (F k).phase) (fun k => (G k).phase) he) 0 hχ
  refine ⟨c, hc, fun mP mB ψ => ?_⟩
  have hx := roundFrame_zero (D := D) (blockMat γ Pb.H) (blockSched γ τb) (blockMat γ Pp.H)
    (blockSched γ τp) t S (Nat.lt_succ_self S)
  have hz := roundFrame_zero (D := D) (blockMat γ Pp.H) (blockSched γ τp) (blockMat γ Pb.H)
    (blockSched γ τb) t S (Nat.lt_succ_self S)
  have h0 : ∀ u v : γ × Q → F2, u = 0 → v = 0 →
      Pauli.toMatrix (GenPauli.ofSymp (Symp.mk u v) : Pauli (γ × Q)) = 1 := by
    rintro _ _ rfl rfl
    exact map_one _
  have h1 : extractionRound (blockMat γ Pp.H) (blockSched γ τp) (blockMat γ Pb.H)
      (blockSched γ τb) (fun k => blkPauli (r ∘ .inl) (F k).phase (F k))
      (fun k => blkPauli (r ∘ .inl) (G k).phase (G k)) (onBlk (r ∘ .inl) mP) (onBlk (r ∘ .inl) mB)
      χ = if onBlk (r ∘ .inl) mP = 0 ∧ onBlk (r ∘ .inl) mB = 0 then c • χ else 0 := by
    have h2 := h (onBlk (r ∘ .inl) mP) (onBlk (r ∘ .inl) mB)
    have h3 : Pauli.toMatrix (GenPauli.ofSymp (0 : Symp (γ × Q) F2)) *ᵥ χ = χ :=
      (congrArg (· *ᵥ χ) (h0 0 0 rfl rfl)).trans (one_mulVec χ)
    rw [h3] at h2
    refine h2.trans (if_congr (and_congr ?_ ?_) (congrArg (c • ·) ?_) rfl)
    · exact iff_of_eq (congrArg (_ = ·) (congrArg SecFrame.a hz))
    · exact iff_of_eq (congrArg (_ = ·) (congrArg SecFrame.a hx))
    · exact (congrArg (· *ᵥ χ) (h0 _ _ (congrArg SecFrame.d hx) (congrArg SecFrame.d hz))).trans
        (one_mulVec χ)
  rw [extractionRound_blkTensor r]
  funext d
  simp only [blkTensor]
  rw [h1]
  split_ifs
  · simp only [Pi.smul_apply, smul_eq_mul, blkTensor, mul_assoc]
  · simp

end Idle

end ConstantOverheadProtocol
