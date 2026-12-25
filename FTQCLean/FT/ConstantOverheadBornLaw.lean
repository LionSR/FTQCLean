/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadBornFactory
import FTQCLean.FT.ConstantOverheadBornStep

/-!
# The joint law from one circuit

`circuitProb` is the Born probability of a record and a value of the readout in one circuit on all
qubits. `JointRun.law` is defined as a product of probabilities of the parts. This file proves that
they agree.

## Main statements

* `ConstantOverheadProtocol.circuitProb_eq_mul`: `circuitProb` is the product form.
* `ConstantOverheadProtocol.sum_circuitProb`: its sum over all records is `JointRun.law`.
* `ConstantOverheadProtocol.sum_sum_circuitProb`: it is a probability law.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2–7. The source describes one
computation in words and does not state these theorems.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule CSSTower
  STower MTower MagicRealize CDist DistillTower QCoh
open scoped ComplexOrder

namespace ConstantOverheadProtocol

section Main

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob]
  {S D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {G : ∀ x, List (RGate (FacReg act Q D a x))} {k : ℕ}
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)
  {pt : β → Fin D} {clk : JointClock G k pt}
  {Z : Type} [Fintype Z] [DecidableEq Z] {d : Z → RegLoc β Q Cp Cb S D}
  {Φ : Finset (Z ⊕ Σ x, FacLoc G k x)} {V : Type} [DecidableEq V]
  {C : CSSCode Q} {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}

open Classical in
/-- **The probabilities of one circuit are the product form.** -/
theorem circuitProb_eq_mul (hC : IsCodeOf C Pp Pb) (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (hd : ∀ z b l, d z = .inl (b, l) → (pt b).val ≤ roundOf l)
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x))
    {U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ}
    (hG : ∀ x, ∃ z : ℂ, wordState (G (.inl x)).get = z • vecState (U x *
      (blockCSS {b // act x.1 b} C).toStabCode.projector))
    (hχ : ∀ b, wordState (G (.inr b)).get ∈ C.toStabCode.codeSpace)
    (J : JointRun Pp τp Pb τb C decP decB act clk (jointErr ctrl E B) V)
    (hU : ∀ s r (t : Fin D), ((J.run s).steps r t).U = U (t, ctrl r t))
    {w : List (Event G k)} (hw : IsCausalOrder clk w) (y : JointRecord G k Cp Cb) (v : V) :
    circuitProb Pp τp Pb τb decB ctrl (J.run y.1).read E w y v =
      (((∏ x, (B x).weight (E.fac y x) (y.1 x)) * (J.run y.1).recLaw
        (prodBlk fun b => wordState (G (.inr b)).get) y.2 v : ℝ) : ℂ) := by
  have ho := outPl_injective G k
  -- the final measurement as an operator on the outputs
  let P : (β × Q → F2) → Prop := fun s => (J.run y.1).read y.2 (recDecode Pb decB act y.2 fun x =>
    s x + outErr Pp τp Pb τb (ownErr E y) x.1 x.2) = v
  let N : Matrix (OutReg act Q D a → F2) (OutReg act Q D a → F2) ℂ :=
    diagonal fun u => if P (u ∘ homeO act (ctrl y.2) D) then 1 else 0
  let M := mainO Pp τp Pb τb pt (ctrl y.2) (ownErr E y) (corO G k y.1) y.2 D
  have hN : ∀ ρ : Matrix (Phy G k → F2) (Phy G k → F2) ℂ,
      ∑ u with P (fun x => u (home G k (ctrl y.2) D x)), ρ u u =
        trace (ρ * DistillTower.liftM (outPl G k) N) := fun ρ => by
    have h1 : DistillTower.liftM (outPl G k) N = diagonal fun u =>
        if P (fun x => u (home G k (ctrl y.2) D x)) then 1 else 0 := by
      ext σ τ
      simp only [DistillTower.liftM, of_apply, N, diagonal_apply]
      by_cases h : σ = τ
      · subst h
        simp only [off_refl, ite_true, home_eq]
        rfl
      · rw [ite_eq_right h]
        split_ifs with h2 h3 <;> try rfl
        refine absurd ?_ h
        rw [eq_extend_of_off ho h2, ← h3, ← eq_extend_of_off ho (off_refl σ)]
    rw [h1, trace]
    simp [mul_diagonal, sum_filter]
  rw [circuitProb_eq Pp τp Pb τb hact decB ctrl _ E hw (isCausalOrder_facL clk)]
  have h1 : circuitProb Pp τp Pb τb decB ctrl (J.run y.1).read E
      ((facL G k).map .inl ++ (mainL D D).map .inr) y v = ∑ m : FacRecord G k,
      if ∀ x, ((facC G k x).slice ((facC G k x).dec (y.1 x))).qrecord (E.fac y x) (m x) = y.1 x
        then trace (facState E y m * DistillTower.liftM (outPl G k) (Mᴴ * N * M)) else 0 := by
    refine sum_congr rfl fun m _ => ?_
    split_ifs
    · refine (hN _).trans ?_
      rw [endState_append, liftM_mul ho, liftM_mul ho, ← conjTranspose_liftM, Matrix.mul_assoc,
        Matrix.mul_assoc, trace_mul_comm]
      simp only [Matrix.mul_assoc]
      rfl
    · rfl
  rw [h1, sum_facState E B y, Complex.ofReal_mul]
  refine congrArg _ ?_
  set Ψ := outAll G (corO G k y.1) (errO E B y)
  have h2 : star Ψ ⬝ᵥ ((Mᴴ * N * M) *ᵥ Ψ) =
      ((∑ u with P (u ∘ homeO act (ctrl y.2) D), ‖(M *ᵥ Ψ) u‖ ^ 2 : ℝ) : ℂ) := by
    rw [Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, ← star_mulVec,
      dotProduct, sum_filter]
    push_cast
    refine sum_congr rfl fun u _ => ?_
    simp only [N, mulVec_diagonal, Pi.star_apply]
    split_ifs
    · rw [one_mul, RCLike.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow]
    · simp
  rw [h2]
  refine congrArg _ ?_
  have hown : ∀ b l, roundOf l < (pt b).val → jointErr ctrl E B y (.inl (b, l)) = 0 := by
    intro b l hl
    unfold jointErr
    rw [sum_eq_zero, sum_eq_zero, add_zero]
    · rintro ⟨x | b', q⟩ hj
      · have := (mem_filter.1 hj).2.1
        simp only [facPlace, ancPlaceC, ancPlace] at this
        split_ifs at this
      · have := (mem_filter.1 hj).2.1
        simp only [facPlace, Sum.inl.injEq, Prod.mk.injEq] at this
        obtain ⟨rfl, rfl⟩ := this
        exact absurd hl (lt_irrefl _)
    · exact fun z hz => absurd (hd z b l (mem_filter.1 hz).2) (not_le.2 hl)
  have hout : ∀ x : β × Q, outErr Pp τp Pb τb (ownErr E y) x.1 x.2 =
      outErr Pp τp Pb τb (jointErr ctrl E B y) x.1 x.2 := fun x => by
    rw [outErr_eq, outErr_eq]
    unfold jointErr
    rw [sum_eq_zero (s := filter _ (univ : Finset (Σ x, FacReg act Q D a x))), add_zero]
    · rfl
    · rintro ⟨x' | b', q⟩ hj
      · have := (mem_filter.1 hj).2.1
        simp only [facPlace, ancPlaceC, ancPlace] at this
        split_ifs at this
      · have := (mem_filter.1 hj).2.1
        simp [facPlace] at this
  refine Eq.trans ?_ ((J.run y.1).recLaw_eq_bornRun hC hτ hact (fun b => (pt b).isLt) y.2 hown hχ
    v).symm
  have h4 : (∀ t < D, ∀ b, t < (pt b).val → (∀ i, recP y.2 t (b, i) = 0) ∧
      ∀ j, recB y.2 t (b, j) = 0) ↔
      ∀ t b, t < pt b → (∀ i, (y.2 t).1.1 (b, i) = 0) ∧ ∀ j, (y.2 t).1.2 (b, j) = 0 := by
    refine ⟨fun h t b hb => ?_, fun h t ht b hb => ?_⟩
    · simpa [recP, recB] using h t t.isLt b hb
    · simpa [recP, recB, ht] using h ⟨t, ht⟩ b hb
  by_cases h0 : ∀ t b, t < pt b → (∀ i, (y.2 t).1.1 (b, i) = 0) ∧ ∀ j, (y.2 t).1.2 (b, j) = 0
  · obtain ⟨c, r, hc, hr, hf, h3⟩ := mainO_mulVec Pp τp Pb τb hact E B hΦ y hG rfl (J.run y.1)
      (hU y.1 y.2) h0
    rw [ite_eq_left (h4.2 h0)]
    have hA : (J.run y.1).ancNorm y.2 D ≠ 0 := fun h => by simp [h] at hc
    set b := bornRun Pp τp Pb τb C act (fun b => (pt b).val) hact ((J.run y.1).steps y.2)
      ((J.run y.1).F y.2) ((J.run y.1).G y.2) (recP y.2) (recB y.2)
      (fun b => wordState (G (.inr b)).get) D
    let f : (β × Q → F2) → ℝ := fun s => if P s then ‖b fun x => s (x.1.val, x.2)‖ ^ 2 else 0
    have h5 : ∑ u with P (u ∘ homeO act (ctrl y.2) D), ‖(M *ᵥ Ψ) u‖ ^ 2 =
        ‖c‖ ^ 2 * ∑ u, f (u ∘ homeO act (ctrl y.2) D) * ‖r u‖ ^ 2 := by
      rw [sum_filter, mul_sum]
      refine sum_congr rfl fun u _ => ?_
      rw [show (M *ᵥ Ψ) u = _ from congrFun h3 u]
      simp only [f]
      split_ifs
      · rw [norm_mul, norm_mul, mul_pow, mul_pow, mul_assoc]
        rfl
      · simp
    have h6 := sum_mul_free (homeO_injective (Q := Q) (D := D) (act := act) (ctrl y.2) D) f
      (r := fun u => ‖r u‖ ^ 2) fun u u' h => by rw [hf u u' h]
    rw [hr, mul_comm] at h6
    have h7 := mul_right_cancel₀ (by positivity) h6
    rw [h5, h7, eq_div_iff hA, mul_right_comm, hc, one_mul, sum_filter,
      ← Equiv.sum_comp (Equiv.addRight fun x : β × Q =>
        outErr Pp τp Pb τb (jointErr ctrl E B y) x.1 x.2)]
    refine sum_congr rfl fun s _ => ?_
    simp only [f, P, hout]
    refine if_congr (Eq.congr_left (congrArg (fun z => (J.run y.1).read y.2
      (recDecode Pb decB act y.2 z)) (funext fun x => ?_))) rfl rfl
    simp [add_assoc, CharTwo.add_self_eq_zero]
  · rw [ite_eq_right fun h => h0 (h4.1 h)]
    simp only [M, mainO_eq_zero Pp τp Pb τb _ _ _ _ h0]
    simp

/-- **The outcome law of one circuit is the joint law.** -/
theorem sum_circuitProb (hC : IsCodeOf C Pp Pb) (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (hd : ∀ z b l, d z = .inl (b, l) → (pt b).val ≤ roundOf l)
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x))
    {U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ}
    (hG : ∀ x, ∃ z : ℂ, wordState (G (.inl x)).get = z • vecState (U x *
      (blockCSS {b // act x.1 b} C).toStabCode.projector))
    (hχ : ∀ b, wordState (G (.inr b)).get ∈ C.toStabCode.codeSpace)
    (J : JointRun Pp τp Pb τb C decP decB act clk (jointErr ctrl E B) V)
    (hU : ∀ s r (t : Fin D), ((J.run s).steps r t).U = U (t, ctrl r t))
    {read : Record β Q Cp Cb act D → (β × Q → F2) → V} (hread : ∀ s, (J.run s).read = read)
    {w : List (Event G k)} (hw : IsCausalOrder clk w) (v : V) :
    ∑ y, circuitProb Pp τp Pb τb decB ctrl read E w y v =
      (J.law E B (prodBlk fun b => wordState (G (.inr b)).get) v : ℂ) := by
  rw [JointRun.law, Complex.ofReal_sum]
  exact sum_congr rfl fun y _ => hread y.1 ▸
    circuitProb_eq_mul Pp τp Pb τb hC hτ hact hd E B hΦ hG hχ J hU hw y v

/-- **The probabilities of one circuit have the sum one.** -/
theorem sum_sum_circuitProb [Fintype V] (hC : IsCodeOf C Pp Pb)
    (hτ : IsMeasuringCSS Pp.H Pb.H τp τb) (hact : ∀ t b, act t b → (pt b).val < t + 1)
    (hd : ∀ z b l, d z = .inl (b, l) → (pt b).val ≤ roundOf l)
    {ctrl : Record β Q Cp Cb act D → ℕ → Fin a} (E : JointStrategy clk d Φ)
    (B : ∀ x, Branch (G x).get k k (inPart Φ x))
    (hΦ : ∀ x, ¬ Fails (G x).get k k (inPart Φ x))
    {U : ∀ x : Fin D × Fin a, Matrix (ActReg act Q x.1 → F2) (ActReg act Q x.1 → F2) ℂ}
    (hG : ∀ x, ∃ z : ℂ, wordState (G (.inl x)).get = z • vecState (U x *
      (blockCSS {b // act x.1 b} C).toStabCode.projector))
    (hχ : ∀ b, wordState (G (.inr b)).get ∈ C.toStabCode.codeSpace)
    (J : JointRun Pp τp Pb τb C decP decB act clk (jointErr ctrl E B) V)
    (hU : ∀ s r (t : Fin D), ((J.run s).steps r t).U = U (t, ctrl r t))
    {read : Record β Q Cp Cb act D → (β × Q → F2) → V} (hread : ∀ s, (J.run s).read = read)
    {w : List (Event G k)} (hw : IsCausalOrder clk w) :
    ∑ v, ∑ y, circuitProb Pp τp Pb τb decB ctrl read E w y v = 1 := by
  rw [sum_congr rfl fun v _ => sum_circuitProb Pp τp Pb τb hC hτ hact hd E B hΦ hG hχ J hU hread
    hw v, ← Complex.ofReal_sum]
  refine (congrArg _ (J.sum_law hτ E B hΦ (fun s r t h => ?_)
    (sqNorm_prodBlk fun b => sqNorm_wordState (hΦ (.inr b))))).trans Complex.ofReal_one
  obtain ⟨z, hz⟩ := hG (t, ctrl r t)
  have h1 := sqNorm_wordState (hΦ (.inl (t, ctrl r t)))
  rw [hz, ← hU s, h, smul_zero] at h1
  have h2 : sqNorm (0 : (Fin 2 × ActReg act Q t → F2) → ℂ) = 0 := by simp [sqNorm]
  exact zero_ne_one (h2.symm.trans h1)

end Main

end ConstantOverheadProtocol
