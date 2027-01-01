/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.BornOrder

/-!
# Operators on a part of a register

The blocks of the main computation are at places in the register of all factories, and a
teleportation moves them. The lemmas of this file describe one operator on a state that is a product
of the state at some places and the state of the other qubits.

## Main statements

* `ConstantOverheadProtocol.liftM_mulVec_mul`: an operator at some places acts on their state only.
* `ConstantOverheadProtocol.liftM_tele`: a teleportation moves a part of a register.
* `ConstantOverheadProtocol.extractionRound_dataErr`: an error of the data before a round is one of
  the faults of the round.
* `ConstantOverheadProtocol.tele_eq_step`: the teleportation with the known correction of its
  ancilla is that of the model.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7. The source does not state these lemmas.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule MTower
  CSSTower DistillTower

namespace ConstantOverheadProtocol

section Free

variable {A B P : Type}

/-- The function `r` of the bits of a register does not depend on the qubits `g a`. -/
def Free (g : A → P) (r : (P → F2) → ℂ) : Prop := ∀ u u', F2.EqOffRange g u u' → r u = r u'

theorem Free.mono {g : A → P} {g' : B → P} {r : (P → F2) → ℂ} (h : Free g r)
    (hg : ∀ b, ∃ a, g a = g' b) : Free g' r := fun u u' hu =>
  h u u' fun q hq => hu q fun b hb => by
    obtain ⟨a, ha⟩ := hg b
    exact hq a (ha.trans hb)

theorem Free.mul {g : A → P} {r s : (P → F2) → ℂ} (hr : Free g r) (hs : Free g s) :
    Free g fun u => r u * s u := fun u u' h => congrArg₂ _ (hr u u' h) (hs u u' h)

theorem free_comp {g : A → P} {h : B → P} (hgh : ∀ a b, g a ≠ h b) (f : (B → F2) → ℂ) :
    Free g fun u => f (u ∘ h) := fun _ _ hu =>
  congrArg f (funext fun b => hu _ fun a => hgh a b)

variable [Fintype A] [Fintype P] [DecidableEq P]

/-- **An operator on some qubits acts on their state only.** -/
theorem liftM_mulVec_mul [DecidableEq A] {g : A → P} (hg : Function.Injective g)
    (K : Matrix (A → F2) (A → F2) ℂ) (f : (A → F2) → ℂ) {r : (P → F2) → ℂ} (hr : Free g r) :
    DistillTower.liftM g K *ᵥ (fun u => f (u ∘ g) * r u) = fun u => (K *ᵥ f) (u ∘ g) * r u := by
  funext u
  rw [liftM_mulVec hg, mulVec, dotProduct, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  rw [Function.extend_comp hg, hr _ _ (F2.eqOffRange_symm (off_extend a u)), mul_assoc]

/-- **The norm of a product state of two parts of a register.** -/
theorem sum_mul_free [DecidableEq A] {g : A → P} (hg : Function.Injective g)
    (f : (A → F2) → ℝ) {r : (P → F2) → ℝ} (hr : ∀ u u', F2.EqOffRange g u u' → r u = r u') :
    2 ^ Fintype.card A * ∑ u, f (u ∘ g) * r u = (∑ a, f a) * ∑ u, r u := by
  have h1 : ∀ a : A → F2, ∑ u, f ((u + Function.extend g a 0) ∘ g) * r u =
      ∑ u, f (u ∘ g) * r u := fun a => by
    rw [← Equiv.sum_comp (Equiv.addRight (Function.extend g a 0)) fun u => f (u ∘ g) * r u]
    refine sum_congr rfl fun u _ => congrArg _ (hr _ _ fun q hq => ?_)
    simp [Function.extend_apply' _ _ _ fun ⟨x, h⟩ => hq x h]
  have h2 : ∑ a : A → F2, ∑ u, f ((u + Function.extend g a 0) ∘ g) * r u =
      (∑ a, f a) * ∑ u, r u := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun u _ => ?_
    rw [← sum_mul, ← Equiv.sum_comp (Equiv.addLeft (u ∘ g)) f]
    refine congrArg (· * _) (sum_congr rfl fun a _ => congrArg f (funext fun x => ?_))
    simp [hg.extend_apply]
  rw [← h2, sum_congr rfl fun a _ => h1 a, sum_const, card_univ, Fintype.card_fun, ZMod.card,
    nsmul_eq_mul]
  push_cast
  rfl

/-- **Teleportation of a part of a register.** The register `K` with the state `X` is at the places
`f`, and the ancilla `φ` at the places `h`. The operator acts on the part `I` of the register and on
the ancilla. It measures `I` and the first half of the ancilla and leaves them in the basis states
`p` and `s`. Then the register is at the places `f'`, with the part `I` at the second half of the
ancilla. -/
theorem liftM_tele {I J K : Type} [Fintype I] [DecidableEq I] (σ : I ⊕ J ≃ K)
    {f f' : K → P} {h : Fin 2 × I → P} (w : Fin 3 × I → P) (hw : Function.Injective w)
    (h0 : ∀ i, w (0, i) = f (σ (.inl i))) (h1 : ∀ i, w (1, i) = h (0, i))
    (h2 : ∀ i, w (2, i) = h (1, i)) (hf : ∀ x j, w x ≠ f (σ (.inr j)))
    (h3 : ∀ i, f' (σ (.inl i)) = h (1, i)) (h4 : ∀ j, f' (σ (.inr j)) = f (σ (.inr j)))
    (M : Matrix (I → F2) (Fin 3 × I → F2) ℂ) (p s : I → F2) (X : (K → F2) → ℂ)
    (φ : (Fin 2 × I → F2) → ℂ) {r : (P → F2) → ℂ} (hr : Free w r) :
    DistillTower.liftM w (fun u v => if (fun i => u (0, i)) = p ∧ (fun i => u (1, i)) = s
        then M (fun i => u (2, i)) v else 0) *ᵥ (fun u => X (u ∘ f) * (φ (u ∘ h) * r u)) =
      fun u => onPart σ (fun ψ => M *ᵥ tensor (dataAncEquiv I) ψ φ) X (u ∘ f') *
        ((if (fun i => u (f (σ (.inl i)))) = p ∧ (fun i => u (h (0, i))) = s then 1 else 0) *
          r u) := by
  funext u
  refine (liftM_mulVec hw _ _ _).trans ?_
  have e1 : ∀ a : Fin 3 × I → F2, Function.extend w a u ∘ f =
      fun k => Sum.elim (fun i => a (0, i)) (fun j => u (f (σ (.inr j)))) (σ.symm k) := fun a => by
    funext k
    obtain ⟨i | j, rfl⟩ := σ.surjective k
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl]
      rw [← h0, hw.extend_apply]
    · simp only [Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inr]
      exact Function.extend_apply' _ _ _ fun ⟨x, hx⟩ => hf x j hx
  have e2 : ∀ a : Fin 3 × I → F2, Function.extend w a u ∘ h = fun x => a (x.1.succ, x.2) :=
    fun a => by
      funext ⟨l, i⟩
      fin_cases l
      · exact (congrArg _ (h1 i).symm).trans (hw.extend_apply _ _ _)
      · exact (congrArg _ (h2 i).symm).trans (hw.extend_apply _ _ _)
  have e3 : ∀ a, r (Function.extend w a u) = r u := fun a =>
    hr _ _ (F2.eqOffRange_symm (off_extend a u))
  simp only [e1, e2, e3, Function.comp_apply, h0, h1, h2, onPart, h3, h4]
  split_ifs
  · rw [one_mul, mulVec, dotProduct, sum_mul]
    refine sum_congr rfl fun a _ => ?_
    exact (by intros; ring : ∀ m x p r : ℂ, m * (x * (p * r)) = m * (x * p) * r) _ _ _ _
  · simp

end Free
section Round

/-- The matrix of a linear operator acts as the operator. -/
theorem matOf_mulVec {I J : Type} [Fintype I] [DecidableEq I]
    {K : ((I → F2) → ℂ) → (J → F2) → ℂ} (h1 : ∀ χ ψ, K (χ + ψ) = K χ + K ψ)
    (h2 : ∀ (c : ℂ) χ, K (c • χ) = c • K χ) (χ : (I → F2) → ℂ) : matOf K *ᵥ χ = K χ := by
  let L : ((I → F2) → ℂ) →ₗ[ℂ] (J → F2) → ℂ := ⟨⟨K, h1⟩, h2⟩
  have h3 : matOf K = LinearMap.toMatrix' L := by
    ext u v
    rw [LinearMap.toMatrix'_apply]
    exact congrArg (fun f => K f u) (funext fun w => by simp [Pi.single_apply])
  rw [h3, LinearMap.toMatrix'_mulVec]
  rfl

variable {Q Cp Cb : Type} [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp] [Fintype Cb]
  [DecidableEq Cb] {S : ℕ} (HX : Matrix Cp Q F2) (τX : Cp → Q → Fin S) (HZ : Matrix Cb Q F2)
  (τZ : Cb → Q → Fin S)

theorem extractionRound_add (F G : ℕ → Pauli (Wire Q Cp Cb)) (mX : Cp → F2) (mZ : Cb → F2)
    (χ ψ : (Q → F2) → ℂ) : extractionRound HX τX HZ τZ F G mX mZ (χ + ψ) =
      extractionRound HX τX HZ τZ F G mX mZ χ + extractionRound HX τX HZ τZ F G mX mZ ψ := by
  have h1 : prepare (Cp := Cp) (Cb := Cb) (χ + ψ) = prepare χ + prepare ψ := by
    funext s
    simp only [prepare, Pi.add_apply]
    split_ifs <;> ring
  have h2 : ∀ n Ψ Ψ', roundState HX τX HZ τZ F G (Ψ + Ψ') n =
      roundState HX τX HZ τZ F G Ψ n + roundState HX τX HZ τZ F G Ψ' n := fun n Ψ Ψ' => by
    induction n with
    | zero => rw [roundState, roundState, roundState, Matrix.mulVec_add]
    | succ n ih =>
      rw [roundState, ih, roundState, roundState, ← Matrix.mulVec_add, ← Matrix.mulVec_add]
      rfl
  funext d
  simp only [extractionRound, h1, h2, ConstantOverheadCSS.measure, Pi.add_apply, mul_add,
    sum_add_distrib]

/-- **An error of the data before a round.** If the faults `F'`, `G'` are `F`, `G` with the error
`(a, b)` of the data before the first step, then the round acts as with `F`, `G` on the state with
this error, up to one phase for all outcomes. -/
theorem extractionRound_dataErr {F G F' G' : ℕ → Pauli (Wire Q Cp Cb)} (a b : Q → F2)
    (h0 : (F' 0).toSymp = (F 0).toSymp + Symp.mk (Sum.elim a 0) (Sum.elim b 0))
    (hF : ∀ k < S, (F' (k + 1)).toSymp = (F (k + 1)).toSymp)
    (hG : ∀ k < S, (G' k).toSymp = (G k).toSymp) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mX mZ χ, extractionRound HX τX HZ τZ F' G' mX mZ χ =
      c • extractionRound HX τX HZ τZ F G mX mZ (pmat a b *ᵥ χ) := by
  have h1 : ∀ χ, Pauli.toMatrix (⟨Sum.elim a 0, Sum.elim b 0, 0⟩ : Pauli (Wire Q Cp Cb)) *ᵥ
      prepare χ = prepare (pmat a b *ᵥ χ) := fun χ => by
    funext s
    have e : ∀ s : Wire Q Cp Cb → F2, (Sum.elim b 0 : Wire Q Cp Cb → F2) ⬝ᵥ s =
        b ⬝ᵥ fun q => s (.inl q) := fun s => by simp [dotProduct, Fintype.sum_sum_type]
    rw [toMatrix_mulVec_apply, prepare, prepare, pmat, toMatrix_mulVec_apply]
    simp only [e, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, add_zero]
    split_ifs
    · rw [mul_left_comm]
      rfl
    · simp
  have h2 : ∀ n ≤ S, ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ χ, roundState HX τX HZ τZ F' G' (prepare χ) n =
      c • roundState HX τX HZ τZ F G (prepare (pmat a b *ᵥ χ)) n := by
    intro n hn
    induction n with
    | zero =>
      obtain ⟨c, hc, h⟩ := exists_unit_of_toSymp_eq (P := F 0 * ⟨Sum.elim a 0, Sum.elim b 0, 0⟩)
        (R := F' 0) (by rw [h0, GenPauli.toSymp_mul]; rfl)
      refine ⟨c, hc, fun χ => ?_⟩
      rw [roundState, roundState, h, map_mul, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, h1]
    | succ n ih =>
      obtain ⟨c, hc, h⟩ := ih (Nat.le_of_succ_le hn)
      obtain ⟨c1, hc1, h3⟩ := exists_unit_of_toSymp_eq (hF n hn).symm
      obtain ⟨c2, hc2, h4⟩ := exists_unit_of_toSymp_eq (hG n hn).symm
      refine ⟨c1 * (c2 * c), by simp [hc, hc1, hc2], fun χ => ?_⟩
      rw [roundState, roundState, h, h3, h4]
      simp only [Matrix.smul_mulVec, mul_smul]
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
      simp only [Matrix.mulVec_smul]
      congr 2
      rw [← Matrix.mulVec_smul, ← Matrix.mulVec_smul]
      rfl
  obtain ⟨c, hc, h⟩ := h2 S le_rfl
  refine ⟨c, hc, fun mX mZ χ => ?_⟩
  funext d
  simp only [extractionRound, h, ConstantOverheadCSS.measure, Pi.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun a _ => by ring

end Round

section Tele

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The teleportation of the circuit is that of the model.** The ancilla is
`z (I ⊗ U Π) |Φ⟩` with the Pauli operator `v + c`, where `v` is its error and `c` the known
correction. The circuit applies the correction `c`, the error `e₁` at the measured half and the
error `e₂` at the output. In the model the step `s` has the total errors. -/
theorem tele_eq_step (T : StabCode ι) (s : Step ι) (z : ℂ)
    (hs : FaultSupports s.G s.Mx s.Mz s.Cf) (v c : Fin 2 × ι → F2 × F2) (e₁ e₂ : ι → F2 × F2)
    (ho : s.outErr = Symp.mk (fun q => (e₂ q).1 + (v (1, q)).1) fun q => (e₂ q).2 + (v (1, q)).2)
    (hr : recErr s.mem.toSymp s.a₁ s.G s.Mx s.Mz =
      Symp.mk (fun q => (e₁ q).1 + (v (0, q)).1) fun q => (e₁ q).2 + (v (0, q)).2)
    (P : Fin 3 × ι → F2 × F2) (h0 : ∀ q, P (0, q) = 0) (h1 : ∀ q, P (1, q) = c (0, q) + e₁ q)
    (h2 : ∀ q, P (2, q) = c (1, q)) :
    ∃ w : ℂ, ‖w‖ = 1 ∧ ∀ X, (pmat (fun q => (e₂ q).1) (fun q => (e₂ q).2) *
        (contract (knillEquiv _) s.mz s.mx * (cnotMat 0 1 *
          pmat (fun w => (P w).1) fun w => (P w).2))) *ᵥ
        tensor (dataAncEquiv ι) X (pmat (fun x => (c x).1 + (v x).1) (fun x => (c x).2 + (v x).2) *ᵥ
          (z • vecState (s.U * T.projector))) = (w * z) • s.apply T X := by
  set A := s.U * T.projector
  set a₁ : Symp ι F2 := Symp.mk (fun q => (e₁ q).1 + (v (0, q)).1) fun q =>
    (e₁ q).2 + (v (0, q)).2 with ha₁
  set a₂ : Symp ι F2 := Symp.mk (fun q => (v (1, q)).1) fun q => (v (1, q)).2 with ha₂
  have hR : (blockPauli 2 0 : Pauli (Fin 3 × ι)) = 1 := by ext <;> simp [blockPauli]
  -- the errors before the gates
  obtain ⟨c1, hc1, h3⟩ := exists_unit_of_toSymp_eq
    (P := glueP (dataAncEquiv ι) 1 (glueP (pairEquiv ι) (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)))
    (R := (⟨fun w => (P w).1, fun w => (P w).2, 0⟩ : Pauli (Fin 3 × ι)) * glueP (dataAncEquiv ι) 1
      ⟨fun x => (c x).1 + (v x).1, fun x => (c x).2 + (v x).2, 0⟩) (by
      refine sympExt ?_ ?_ <;> funext ⟨l, q⟩ <;> fin_cases l <;>
        simp only [GenPauli.toSymp, glueP, GenPauli.one_x, GenPauli.ofSymp, ha₁, Fin.isValue,
          Symp.x_mk, Symp.z_mk, ha₂, GenPauli.one_z, GenPauli.one_phase, Fin.zero_eta, Fin.mk_one,
          Fin.reduceFinMk, Symp.x_apply, Symp.z_apply, Symp.mk_inl, Symp.mk_inr,
          dataAncEquiv_symm_zero, dataAncEquiv_symm_one, dataAncEquiv_symm_two, Sum.elim_inl,
          Sum.elim_inr, pairEquiv_symm_zero, pairEquiv_symm_one, Pi.zero_apply, GenPauli.mul_x,
          GenPauli.mul_z, Pi.add_apply, h0, h1, h2, Prod.fst_zero, Prod.snd_zero, Prod.fst_add,
          Prod.snd_add, add_zero] <;> f2_abel)
  obtain ⟨c2, hc2, h4⟩ := exists_unit_of_toSymp_eq (P := GenPauli.ofSymp s.outErr)
    (R := (⟨fun q => (e₂ q).1, fun q => (e₂ q).2, 0⟩ : Pauli ι) * GenPauli.ofSymp a₂) (by
      rw [ho]
      refine sympExt ?_ ?_ <;> funext q <;> simp [GenPauli.toSymp, ha₂, GenPauli.ofSymp])
  have hn : ∀ R : Pauli (Fin 3 × ι), ‖knillAmp s.mx s.mz R‖ =
      ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι‖ := fun R => by
    have hsgn : ∀ a : F2, ‖sgn a‖ = 1 := fun a => by
      have h2 : ∀ a : F2, a = 0 ∨ a = 1 := by decide
      rcases h2 a with rfl | rfl <;> simp [sgn]
    rw [knillAmp, norm_mul, norm_mul, norm_mul, hsgn, hsgn]
    simp [Pauli.phaseChar]
  have hn0 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ Fintype.card ι‖ ≠ 0 := by simp
  set k₁ := knillAmp s.mx s.mz (knillTotal 1 1 1 1 (blockPauli 2 0) 1 a₁ a₂)
  set k₂ := knillAmp s.mx s.mz (knillTotal s.G s.Mx s.Mz s.Cf (blockPauli 2 s.c) s.mem s.a₁ s.a₂)
  have hk₂ : k₂ ≠ 0 := fun h => hn0 ((hn _).symm.trans (norm_eq_zero.2 h))
  refine ⟨c1 * k₁ * c2 / k₂, ?_, fun X => ?_⟩
  · rw [norm_div, norm_mul, norm_mul, hc1, hc2, hn, hn, one_mul, mul_one, div_self hn0]
  · have h5 : s.apply T X = k₂ • (Pauli.toMatrix (GenPauli.ofSymp s.outErr) *ᵥ (A *ᵥ
        (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk s.mx s.mz + a₁)) *ᵥ X))) := by
      rw [Step.apply, teleBranch_toMatrix, blkSymp_two_total _ _ _ _ _ _ _ _ hs.hG hs.hMx hs.hMz,
        knillRecord_total _ _ _ _ _ _ _ _ _ _ hs.hMx hs.hMz hs.hCf, hr]
      rfl
    have h6 : contract (knillEquiv ι) s.mz s.mx *ᵥ (cnotMat 0 1 *ᵥ tensor (dataAncEquiv ι) X
        (Pauli.toMatrix (glueP (pairEquiv ι) (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)) *ᵥ
          vecState A)) = k₁ • (Pauli.toMatrix (GenPauli.ofSymp a₂) *ᵥ (A *ᵥ
        (Pauli.toMatrix (GenPauli.ofSymp (Symp.mk s.mx s.mz + a₁)) *ᵥ X))) := by
      have h7 := teleBranch_toMatrix A 0 1 1 1 1 1 a₁ a₂ s.mx s.mz X
      have h8 := faultSupports_one (ι := ι)
      rw [blkSymp_two_total _ _ _ _ _ _ _ _ h8.hG h8.hMx h8.hMz,
        knillRecord_total _ _ _ _ _ _ _ _ _ _ h8.hMx h8.hMz h8.hCf] at h7
      have h9 : recErr (1 : Pauli ι).toSymp a₁ (1 : Pauli (Fin 3 × ι)) 1 1 = a₁ := by
        refine sympExt ?_ ?_ <;> funext q <;>
          simp [recErr, bellRecord, blkSymp, GenPauli.toSymp]
      have h10 : blkSymp 2 (1 : Pauli (Fin 3 × ι)) + 0 + a₂ = a₂ := by
        refine sympExt ?_ ?_ <;> funext q <;> simp [blkSymp]
      rw [h9, h10] at h7
      rw [← h7, teleBranch, hR]
      simp only [map_one, Matrix.one_mulVec]
    have h7 : pmat (fun w => (P w).1) (fun w => (P w).2) *ᵥ tensor (dataAncEquiv ι) X
        (pmat (fun x => (c x).1 + (v x).1) (fun x => (c x).2 + (v x).2) *ᵥ (z • vecState A)) =
          (c1 * z) • tensor (dataAncEquiv ι) X (Pauli.toMatrix (glueP (pairEquiv ι)
            (GenPauli.ofSymp a₁) (GenPauli.ofSymp a₂)) *ᵥ vecState A) := by
      have e : ∀ (R : Pauli (Fin 2 × ι)) φ, R.phase = 0 → tensor (dataAncEquiv ι) X
          (Pauli.toMatrix R *ᵥ φ) = Pauli.toMatrix (glueP (dataAncEquiv ι) 1 R) *ᵥ
            tensor (dataAncEquiv ι) X φ := fun R φ hR => by
        rw [← toMatrix_glueP_mulVec_tensor (dataAncEquiv ι) _ hR, map_one, Matrix.one_mulVec]
      rw [pmat, pmat, e _ _ rfl, e _ _ (by simp [glueP]), Matrix.mulVec_mulVec, ← map_mul, h3,
        Matrix.smul_mulVec, mul_smul]
      refine congrArg _ ?_
      rw [← Matrix.mulVec_smul]
      refine congrArg _ (funext fun t => ?_)
      simp only [tensor, Pi.smul_apply, smul_eq_mul]
      ring
    clear_value k₁ k₂ A a₁ a₂
    clear hn hr ho ha₁ ha₂ h3
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, h7,
      Matrix.mulVec_smul, Matrix.mulVec_smul, h6, h5, Matrix.mulVec_smul, Matrix.mulVec_smul, pmat,
      Matrix.mulVec_mulVec, ← map_mul, h4, Matrix.smul_mulVec, smul_smul, smul_smul, smul_smul]
    congr 1
    field_simp

end Tele

end ConstantOverheadProtocol
