/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Blocks

/-!
# Blocks that exist only after their delivery

The model `ConstantOverheadProtocol.circRun` of the constant-overhead theorem has all code blocks
from the start, and every step has a noisy extraction round on every block. In a real circuit the
block `b` comes from a factory that delivers it at the start of the round `pt b`, and there are no
locations on `b` before. This file defines the computation with a growing register and proves that
the model has the same outcome law, for errors that are zero on a block before its delivery.

## Main statements

* `ConstantOverheadProtocol.bornRun`: the computation in which a block exists only from its delivery
  on.
* `ConstantOverheadProtocol.circRun_eq_bornRun`: the states of the two computations.
* `ConstantOverheadProtocol.AdaptiveRun.recLaw_eq_bornRun`: the probabilities of the records.

The factories are not part of `bornRun`: a block is delivered in a given code state, without
correlations. Its error at the delivery is an error of the first idle step of the round `pt b`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7. The source does not state this comparison.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadProtocol

section Defs

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S : ℕ}

/-- The blocks that are delivered before the round `n`. The block `b` is delivered at the start of
the round `pt b`. -/
abbrev Born (pt : β → ℕ) (n : ℕ) : Type := {b // pt b < n}

/-- The product of the states `χ c` of the blocks. -/
def prodBlk {γ : Type*} [Fintype γ] (χ : γ → (Q → F2) → ℂ) : (γ × Q → F2) → ℂ :=
  fun d => ∏ c, χ c fun q => d (c, q)

/-- **The delivery** at the start of the round `n`: the blocks `b` with `pt b = n` are added to the
register, in the states `χ b`. -/
def deliver (χ : β → (Q → F2) → ℂ) (pt : β → ℕ) (n : ℕ) (ψ : (Born pt n × Q → F2) → ℂ) :
    (Born pt (n + 1) × Q → F2) → ℂ :=
  fun d => (∏ b : Born pt (n + 1), if pt b = n then χ b fun q => d (b, q) else 1) *
    ψ fun x => d (⟨x.1, Nat.lt_succ_of_lt x.1.property⟩, x.2)

/-- The register of the delivered blocks, split into the active blocks and the others. -/
def bornSplit (Q : Type) (pt : β → ℕ) (n : ℕ) (p : β → Prop) [DecidablePred p]
    (h : ∀ b, p b → pt b < n) :
    ({b // p b} × Q) ⊕ ({b : Born pt n // ¬ p b} × Q) ≃ Born pt n × Q :=
  (Equiv.sumCongr ((Equiv.subtypeSubtypeEquivSubtype (h _)).symm.prodCongr (Equiv.refl Q))
    (Equiv.refl _)).trans (blockSplit Q fun b : Born pt n => p b)

/-- **The computation in which a block exists only from its delivery on.** In step `t` the new
blocks are delivered, then all blocks that exist go through a noisy extraction round, and then the
active blocks are teleported. It is `circRun` with the faults and the outcomes of the blocks that
exist. -/
noncomputable def bornRun (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
    (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S) (C : CSSCode Q) (act : ℕ → β → Prop)
    [∀ t, DecidablePred (act t)] (pt : β → ℕ) (hact : ∀ t b, act t b → pt b < t + 1)
    (steps : ∀ t, Step ({b // act t b} × Q))
    (F G : ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))) (mP : ℕ → β × Cp → F2)
    (mB : ℕ → β × Cb → F2) (χ : β → (Q → F2) → ℂ) : ∀ n, (Born pt n × Q → F2) → ℂ
  | 0 => fun _ => 1
  | t + 1 => onPart (bornSplit Q pt (t + 1) (act t) (hact t))
      ((steps t).apply (blockCSS {b // act t b} C).toStabCode)
      (extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H) (blockSched _ τb)
        (fun k => blkPauli Subtype.val 0 (F t k)) (fun k => blkPauli Subtype.val 0 (G t k))
        (onBlk Subtype.val (mP t)) (onBlk Subtype.val (mB t))
        (deliver χ pt t (bornRun Pp τp Pb τb C act pt hact steps F G mP mB χ t)))

end Defs

section Proofs

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S D : ℕ}

/-- A product of code states of the blocks is a code state of the block code. -/
theorem prodBlk_mem {C : CSSCode Q} {χ : β → (Q → F2) → ℂ}
    (h : ∀ b, χ b ∈ C.toStabCode.codeSpace) :
    prodBlk χ ∈ (blockCSS β C).toStabCode.codeSpace := by
  refine StabCode.mem_codeSpace.2 fun P hP => ?_
  obtain ⟨hx, hz, hp⟩ := CSSCode.mem_toStabCode.1 hP
  funext t
  have h1 : ∀ b, sgn ((fun q => P.z (b, q)) ⬝ᵥ ((fun q => t (b, q)) + fun q => P.x (b, q))) *
      χ b ((fun q => t (b, q)) + fun q => P.x (b, q)) = χ b fun q => t (b, q) := fun b => by
    have h2 := congrFun (StabCode.mem_codeSpace.1 (h b)
      ⟨fun q => P.x (b, q), fun q => P.z (b, q), 0⟩
      (CSSCode.mem_toStabCode.2 ⟨mem_blockCSS_X.1 hx b, mem_blockCSS_Z.1 hz b, rfl⟩))
      fun q => t (b, q)
    rw [toMatrix_mulVec_apply, AddChar.map_zero_eq_one, one_mul] at h2
    exact h2
  have h3 : ∀ (s : Finset β) (f : β → F2), sgn (∑ b ∈ s, f b) = ∏ b ∈ s, sgn (f b) := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, sgn_add, ih]
  rw [toMatrix_mulVec_apply, hp, AddChar.map_zero_eq_one, one_mul, dotProduct,
    Fintype.sum_prod_type, h3, prodBlk, prodBlk, ← prod_mul_distrib]
  exact prod_congr rfl fun b _ => h1 b

/-- The blocks that are not delivered before the round `n`, and those that are. -/
def bornCompl (pt : β → ℕ) (n : ℕ) : {b // ¬ pt b < n} ⊕ Born pt n ≃ β :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl _)

omit [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem blkTensor_deliver (χ : β → (Q → F2) → ℂ) (pt : β → ℕ) (n : ℕ)
    (ψ : (Born pt n × Q → F2) → ℂ) :
    blkTensor (bornCompl pt n) (prodBlk fun c => χ c) ψ =
      blkTensor (bornCompl pt (n + 1)) (prodBlk fun c => χ c) (deliver χ pt n ψ) := by
  funext d
  have h : ∀ (p : β → Prop) [DecidablePred p] (f : β → ℂ),
      ∏ c : {b // p b}, f c = ∏ b, if p b then f b else 1 := fun p _ f => by
    rw [← prod_filter]
    exact (prod_subtype _ (fun b => by simp) f).symm
  have h1 : ∏ c : {b // ¬ pt b < n}, χ c (fun q => d (c, q)) =
      (∏ c : {b // ¬ pt b < n + 1}, χ c fun q => d (c, q)) *
        ∏ c : Born pt (n + 1), if pt c = n then χ c fun q => d (c, q) else 1 := by
    rw [h _ fun b => χ b fun q => d (b, q), h _ fun b => χ b fun q => d (b, q),
      h (fun b => pt b < n + 1) fun b => if pt b = n then χ b fun q => d (b, q) else 1,
      ← prod_mul_distrib]
    refine prod_congr rfl fun b _ => ?_
    rcases lt_trichotomy (pt b) n with h2 | h2 | h2
    · simp [h2, h2.ne, Nat.lt_succ_of_lt h2]
    · simp [h2]
    · simp [show ¬ pt b < n by omega, show ¬ pt b < n + 1 by omega]
  exact (congrArg (· * _) h1).trans (mul_assoc _ _ _)

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
theorem elim_blockSplit {γ : Type*} (p : γ → Prop) [DecidablePred p] (a : {b // p b} × Q → F2)
    (y : {b // ¬ p b} × Q → F2) (b : γ) (q : Q) :
    Sum.elim a y ((blockSplit Q p).symm (b, q)) =
      if h : p b then a (⟨b, h⟩, q) else y (⟨b, h⟩, q) := by
  split_ifs with h
  · rw [show (b, q) = blockSplit Q p (.inl (⟨b, h⟩, q)) from rfl, Equiv.symm_apply_apply]
    rfl
  · rw [show (b, q) = blockSplit Q p (.inr (⟨b, h⟩, q)) from rfl, Equiv.symm_apply_apply]
    rfl

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] in
/-- An operation on active blocks does not act on the blocks that are not delivered. -/
theorem onPart_blkTensor (pt : β → ℕ) (n : ℕ) (p : β → Prop) [DecidablePred p]
    (hp : ∀ b, p b → pt b < n)
    {K : (({b // p b} × Q → F2) → ℂ) → ({b // p b} × Q → F2) → ℂ}
    (hK : ∀ (c : ℂ) χ, K (c • χ) = c • K χ) (χ : ({b // ¬ pt b < n} × Q → F2) → ℂ)
    (ψ : (Born pt n × Q → F2) → ℂ) :
    onPart (blockSplit Q p) K (blkTensor (bornCompl pt n) χ ψ) =
      blkTensor (bornCompl pt n) χ (onPart (bornSplit Q pt n p hp) K ψ) := by
  funext d
  have h : fiber (blockSplit Q p) (blkTensor (bornCompl pt n) χ ψ)
      (fun r => d (blockSplit Q p (.inr r))) =
      χ (onBlk (bornCompl pt n ∘ .inl) d) • fiber (bornSplit Q pt n p hp) ψ
        fun r => onBlk (bornCompl pt n ∘ .inr) d (bornSplit Q pt n p hp (.inr r)) := by
    funext a
    refine congrArg₂ (· * ·) (congrArg χ ?_) (congrArg ψ ?_)
    · funext ⟨c, q⟩
      refine (elim_blockSplit p _ _ c.val q).trans ?_
      rw [dite_eq_right fun h => c.property (hp _ h)]
      rfl
    · funext ⟨c, q⟩
      refine (elim_blockSplit p _ _ c.val q).trans ?_
      have h1 := elim_blockSplit (fun b : Born pt n => p b)
        (fun x => a (⟨x.1.val, x.1.property⟩, x.2))
        (fun r => onBlk (bornCompl pt n ∘ .inr) d (bornSplit Q pt n p hp (.inr r))) c q
      refine Eq.trans ?_ (h1.symm.trans ?_)
      · split_ifs <;> rfl
      · rw [bornSplit, Equiv.symm_trans_apply]
        rcases (blockSplit Q fun b : Born pt n => p b).symm (c, q) with x | x <;> rfl
  rw [onPart, h, hK]
  rfl

theorem step_apply_smul {ι : Type*} [Fintype ι] [DecidableEq ι] (T : StabCode ι) (s : Step ι)
    (c : ℂ) (χ : (ι → F2) → ℂ) : s.apply T (c • χ) = c • s.apply T χ := by
  rw [Step.apply, Matrix.mulVec_smul, teleBranch_smul]
  rfl

/-- **The model covers the circuit in which a block exists only from its delivery on**
(`bornRun`). Let the block `b` be delivered at the start of the round `pt b` in the code state
`χ b`, and let the errors `e` be zero on `b` before that round, because the circuit has no locations
there. Let no block be active before its delivery. Then a branch of the model `circRun` has the
amplitude zero if a check outcome of a block is not zero before its delivery. On every other branch
the state is the product of the undelivered blocks and the state of `bornRun`, up to one phase for
all branches. -/
theorem circRun_eq_bornRun {Pp : DistProblem Cp Op Q} {Pb : DistProblem Cb Ob Q}
    {τp : Cp → Q → Fin S} {τb : Cb → Q → Fin S} {C : CSSCode Q}
    (hC : IsCodeOf C Pp Pb) (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {pt : β → ℕ}
    (hact : ∀ t b, act t b → pt b < t + 1) (steps : ∀ t, Step ({b // act t b} × Q))
    {e : RegLoc β Q Cp Cb S D → Pauli2}
    {F G : ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))}
    (hFG : ∀ t : Fin D, RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
      (blockSched β τb) (regErr e) t (F t) (G t))
    (he : ∀ b l, roundOf l < pt b → e (.inl (b, l)) = 0)
    {χ : β → (Q → F2) → ℂ} (hχ : ∀ b, χ b ∈ C.toStabCode.codeSpace) {n : ℕ} (hn : n ≤ D) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mP mB,
      ((∀ t < n, ∀ b, t < pt b → (∀ i, mP t (b, i) = 0) ∧ ∀ j, mB t (b, j) = 0) →
        circRun Pp τp Pb τb C act steps F G mP mB (prodBlk χ) n =
          c • blkTensor (bornCompl pt n) (prodBlk fun b => χ b)
            (bornRun Pp τp Pb τb C act pt hact steps F G mP mB χ n)) ∧
      ((¬ ∀ t < n, ∀ b, t < pt b → (∀ i, mP t (b, i) = 0) ∧ ∀ j, mB t (b, j) = 0) →
        circRun Pp τp Pb τb C act steps F G mP mB (prodBlk χ) n = 0) := by
  induction n with
  | zero =>
    refine ⟨1, norm_one, fun mP mB => ⟨fun _ => ?_, fun h => absurd (fun t ht => ?_) h⟩⟩
    · funext d
      rw [one_smul, circRun, blkTensor, bornRun, mul_one]
      exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun b => Nat.not_lt_zero _).symm _ _
        fun b => rfl
    · exact absurd ht (Nat.not_lt_zero t)
  | succ n ih =>
    obtain ⟨c, hc, h⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨c', hc', h'⟩ := extractionRound_idle (bornCompl pt (n + 1)) hC hτ (hFG ⟨n, hn⟩)
      (fun b l hl => he _ l (by
        have := b.property
        change _ < pt b.val
        rw [hl]
        change n < _
        omega))
      (prodBlk_mem fun b : {b // ¬ pt b < n + 1} => hχ b)
    refine ⟨c * c', by rw [norm_mul, hc, hc', one_mul], fun mP mB => ?_⟩
    have hz : ∀ mA mB', extractionRound (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
        (blockSched β τb) (F n) (G n) mA mB' 0 = 0 := fun mA mB' => by
      have := extractionRound_smul (HX := blockMat β Pp.H) (τX := blockSched β τp)
        (HZ := blockMat β Pb.H) (τZ := blockSched β τb) (F n) (G n) mA mB' 0 0
      simpa using this
    have hs : ∀ (c : ℂ) Ψ, onPart (blockSplit Q (act n))
        ((steps n).apply (blockCSS {b // act n b} C).toStabCode) (c • Ψ) = c • onPart
          (blockSplit Q (act n)) ((steps n).apply (blockCSS {b // act n b} C).toStabCode) Ψ :=
      onPart_smul _ (step_apply_smul _ _)
    have hs0 : onPart (blockSplit Q (act n))
        ((steps n).apply (blockCSS {b // act n b} C).toStabCode) 0 = 0 := by
      simpa using hs 0 0
    have h2 := h' (mP n) (mB n) (deliver χ pt n (bornRun Pp τp Pb τb C act pt hact steps F G mP mB
      χ n))
    by_cases h0 : ∀ t < n, ∀ b, t < pt b → (∀ i, mP t (b, i) = 0) ∧ ∀ j, mB t (b, j) = 0
    · rw [circRun, (h mP mB).1 h0, blkTensor_deliver, extractionRound_smul]
      rw [show (F n) = F (⟨n, hn⟩ : Fin D) from rfl, show (G n) = G (⟨n, hn⟩ : Fin D) from rfl, h2]
      refine ⟨fun h3 => ?_, fun h3 => ?_⟩
      · rw [ite_eq_left ⟨funext fun x => (h3 n (Nat.lt_succ_self n) x.1 (by
          have := x.1.property
          omega)).1 x.2, funext fun x => (h3 n (Nat.lt_succ_self n) x.1 (by
          have := x.1.property
          omega)).2 x.2⟩, smul_smul, hs, onPart_blkTensor pt (n + 1) (act n) (hact n)
            (step_apply_smul _ _)]
        rfl
      · rw [ite_eq_right fun h4 => h3 fun t ht b hb => ?_, smul_zero, hs0]
        rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
        · exact h0 t ht b hb
        · exact ⟨fun i => congrFun h4.1 (⟨b, by omega⟩, i),
            fun j => congrFun h4.2 (⟨b, by omega⟩, j)⟩
    · have h3 : ¬ ∀ t < n + 1, ∀ b, t < pt b → (∀ i, mP t (b, i) = 0) ∧ ∀ j, mB t (b, j) = 0 :=
        fun h3 => h0 fun t ht => h3 t (Nat.lt_succ_of_lt ht)
      refine ⟨fun h4 => absurd h4 h3, fun _ => ?_⟩
      rw [circRun, (h mP mB).2 h0, hz, hs0]

open Classical in
/-- **The outcome law of the model is that of the circuit in which a block exists only from its
delivery on.** The assumptions are those of `circRun_eq_bornRun`, for every record, and all blocks
are delivered before the end. The probability of a record and a value is computed from the final
state of `bornRun`. A record with an outcome that is not zero on a block before its delivery has the
probability zero. -/
theorem AdaptiveRun.recLaw_eq_bornRun {Pp : DistProblem Cp Op Q} {Pb : DistProblem Cb Ob Q}
    {τp : Cp → Q → Fin S} {τb : Cb → Q → Fin S} {C : CSSCode Q}
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    (hC : IsCodeOf C Pp Pb) (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {pt : β → ℕ}
    (hact : ∀ t b, act t b → pt b < t + 1) (hpt : ∀ b, pt b < D)
    {e : Record β Q Cp Cb act D → RegLoc β Q Cp Cb S D → Pauli2} {V : Type} [DecidableEq V]
    (R : AdaptiveRun Pp τp Pb τb C decP decB act e V) (r : Record β Q Cp Cb act D)
    (he : ∀ b l, roundOf l < pt b → e r (.inl (b, l)) = 0)
    {χ : β → (Q → F2) → ℂ} (hχ : ∀ b, χ b ∈ C.toStabCode.codeSpace) (v : V) :
    R.recLaw (prodBlk χ) r v =
      if ∀ t < D, ∀ b, t < pt b → (∀ i, recP r t (b, i) = 0) ∧ ∀ j, recB r t (b, j) = 0 then
        (∑ y with R.read r (recDecode Pb decB act r y) = v,
          ‖bornRun Pp τp Pb τb C act pt hact (R.steps r) (R.F r) (R.G r) (recP r) (recB r) χ D
            fun x => y (x.1, x.2) + outErr Pp τp Pb τb (e r) x.1 x.2‖ ^ 2) / R.ancNorm r D
      else 0 := by
  obtain ⟨c, hc, h⟩ := circRun_eq_bornRun hC hτ hact (R.steps r) (R.round r) he hχ le_rfl
  have h1 := h (recP r) (recB r)
  rw [AdaptiveRun.recLaw]
  split_ifs with h0
  · refine congrArg (· / _) (sum_congr rfl fun y _ => ?_)
    have : IsEmpty {b // ¬ pt b < D} := ⟨fun b => b.property (hpt b)⟩
    rw [AdaptiveRun.state, h1.1 h0, Pi.smul_apply, norm_smul, hc, one_mul, blkTensor, prodBlk,
      univ_eq_empty, prod_empty, one_mul]
    rfl
  · rw [AdaptiveRun.state, h1.2 h0]
    simp

end Proofs

end ConstantOverheadProtocol
