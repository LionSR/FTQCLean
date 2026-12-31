/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadDef

/-!
# Magic state injection without measurement (Section 15.3.1)

Gottesman, Section 15.3.1 (p. 288): in a magic state injection gadget for a `C₃` gate, a
Clifford group operation is conditioned on a classical measurement outcome; without
measurement the outcome is a bit, and after one level of encoding a block of the repetition
code whose copy `i` controls the gate on the qubit `i` (`MFGad.gadL_cphase`).

This file writes the injection of the gate `T = diag(1, e^{iπ/4})` as locations of a circuit
with classical wires: with the ancilla `a` in the state `T|+⟩`, the `CNOT` from the data qubit
`q` to `a`, the copy of `a` onto a fresh bit `c`, and the phase gate on `q` controlled by `c`.
Every product of Kraus operators of the ideal channels of these locations is the gate `T` on
`q` times an operator on `a` and `c`: the data qubit undergoes `T` whatever is read.

## Main definitions

* `MFGad.tM`, `MFGad.tState`, `MFGad.prepT`: the gate `T`, the state `T|+⟩`, its preparation.
* `MFGad.phaseL`: the phase gate as a location.
* `MFGad.injL`: the locations of the injection, after the preparation of the magic state.

## Main statements

* `MFGad.mem_mfDom_of_mem_injL`: the locations of the injection have measurement-free gadgets.
* `MFGad.exists_injT_eq`: the injection is the gate `T` on the data qubit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Section 13.3.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [DecidableEq W]

/-- **The gate `T = diag(1, e^{iπ/4})`.** -/
noncomputable def tM : Matrix F2 F2 ℂ :=
  Matrix.diagonal fun x => if x = 1 then Complex.exp (↑(Real.pi / 4) * Complex.I) else 1

/-- **The magic state `T|+⟩ = (|0⟩ + e^{iπ/4}|1⟩)/√2`** of the qubit `a`. -/
noncomputable def tState (a : W) (s : Lab ({a} : Finset W)) : ℂ :=
  (if s.val a = 1 then Complex.exp (↑(Real.pi / 4) * Complex.I) else 1) / ((√2 : ℝ) : ℂ)

/-- **The preparation of the qubit `a` in the magic state `T|+⟩`.** -/
noncomputable def prepT (a : W) : WLoc W := WLoc.prep {a} (tState a)

/-- **The phase gate `S` on the qubit `q`.** -/
def phaseL (q : W) : WLoc W := WLoc.cphase none q 1

/-- **The injection of the gate `T` on the qubit `q`** (Gottesman, Sections 13.3, 15.3.1) from
the magic state on the qubit `a`, through the bit `c`: the reset of `c`, the `CNOT` from `q`
to `a`, the copy of `a` onto `c`, and the phase gate on `q` controlled by `c`. -/
def injL (q a c : W) : List (WLoc W) :=
  [WLoc.reset c, WLoc.cnot q a, WLoc.copy a c, WLoc.cphase (some c) q 1]

/-- The copy of the injection writes onto the bit reset at its beginning. -/
theorem copyFresh_injL {q a c : W} (hqc : q ≠ c) (hac : a ≠ c) : CopyFresh (injL q a c) := by
  intro l q' c' h
  rcases l with _ | _ | _ | _ | l
  · simp [injL] at h
  · simp [injL] at h
  · simp only [injL, List.getD_cons_succ, List.getD_cons_zero, WLoc.copy.injEq] at h
    obtain ⟨-, rfl⟩ := h
    refine ⟨0, by norm_num, rfl, fun m h1 h2 => ?_⟩
    obtain rfl : m = 1 := by omega
    simp [injL, WLoc.supp, hqc.symm, hac.symm]
  · simp [injL] at h
  · simp [injL] at h

/-- The values of a single wire are the elements of `F2`. -/
def labSingleEquiv (a : W) : Lab ({a} : Finset W) ≃ F2 where
  toFun s := s.val a
  invFun x := labOf {a} fun _ => x
  left_inv s := labOf_eq_iff.2 fun w hw => by rw [Finset.mem_singleton.1 hw]
  right_inv x := by simp [labOf]

variable [Fintype W]

/-- The magic state is normalized. -/
theorem sum_normSq_tState (a : W) : ∑ s, Complex.normSq (tState a s) = 1 := by
  have h : ∀ s, Complex.normSq (tState a s) = 1 / 2 := fun s => by
    rw [tState, Complex.normSq_div, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
    split_ifs
    · rw [Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]
    · rw [Complex.normSq_one]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_congr (labSingleEquiv a)]
  norm_num

/-- The preparation of a qubit in the magic state is well typed. -/
theorem prepT_ok {bit : W → Bool} {a : W} (ha : bit a = false) : (prepT a).Ok bit :=
  ⟨fun w hw => by rw [Finset.mem_singleton.1 hw]; exact ha, sum_normSq_tState a⟩

/-- The phase gate on a qubit has a measurement-free gadget. -/
theorem phaseL_mem_mfDom {bit : W → Bool} {q : W} (hq : bit q = false) :
    phaseL q ∈ mfDom bit :=
  ⟨⟨fun _ hw => absurd hw (by simp), hq⟩, fun _ _ e => nomatch e⟩

/-- **The locations of the injection have measurement-free gadgets**: only the preparation of
the magic state has none. -/
theorem mem_mfDom_of_mem_injL {bit : W → Bool} {q a c : W} (hq : bit q = false)
    (ha : bit a = false) (hc : bit c = true) (hqa : q ≠ a) {k : WLoc W}
    (hk : k ∈ injL q a c) : k ∈ mfDom bit := by
  simp only [injL, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · exact ⟨hc, fun _ _ e => nomatch e⟩
  · exact ⟨⟨hqa, hq, ha⟩, fun _ _ e => nomatch e⟩
  · exact ⟨⟨ha, hc⟩, fun _ _ e => nomatch e⟩
  · exact ⟨⟨fun w hw => by rw [Option.mem_toFinset.1 hw |> Option.some.inj |>.symm]; exact hc,
      hq⟩, fun _ _ e => nomatch e⟩

/-- The column of the matrix of a map of basis states. -/
theorem permM_mulVec_single (f : (W → F2) → W → F2) (ρ : W → F2) :
    DepthOne.permM f *ᵥ Pi.single ρ 1 = Pi.single (f ρ) 1 := by
  funext σ
  rw [mulVec_single_one, col_apply, DepthOne.permM_apply, Pi.single_apply]

/-- A controlled operator on the wire `q` that is diagonal multiplies a basis state by a
diagonal entry. -/
theorem ctl1_mulVec_single {S : Finset W} {q : W} {P : Lab S → Matrix F2 F2 ℂ}
    (hP : ∀ s x y, x ≠ y → P s x y = 0) (ρ : W → F2) :
    ctl1 S q P *ᵥ Pi.single ρ 1 = P (labOf S ρ) (ρ q) (ρ q) • Pi.single ρ 1 := by
  funext σ
  rw [mulVec_single_one, col_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  simp only [ctl1, of_apply]
  by_cases hσ : σ = ρ
  · subst hσ
    simp
  · rw [ite_eq_right hσ, mul_zero]
    split_ifs with h
    · exact hP _ _ _ fun hq => hσ (funext fun w => if hw : w = q then hw ▸ hq else h w hw)
    · rfl

/-- A controlled power of the phase gate multiplies a basis state by a phase. -/
theorem ctl1_phaseM_mulVec_single (S : Finset W) (q : W) (j : Lab S → ZMod 4) (ρ : W → F2) :
    ctl1 S q (fun s => phaseM (j s)) *ᵥ Pi.single ρ 1 =
      phaseM (j (labOf S ρ)) (ρ q) (ρ q) • Pi.single ρ 1 :=
  ctl1_mulVec_single (fun _ _ _ hxy => diagonal_apply_ne _ hxy) ρ

/-- A diagonal operator on the wire `q` multiplies a basis state by a diagonal entry. -/
theorem on1_diagonal_mulVec_single (q : W) (g : F2 → ℂ) (ρ : W → F2) :
    on1 q (diagonal g) *ᵥ Pi.single ρ 1 = g (ρ q) • Pi.single ρ 1 := by
  rw [on1_eq_ctl1, ctl1_mulVec_single (fun _ _ _ hxy => diagonal_apply_ne _ hxy),
    diagonal_apply_eq]

/-- The column of the Kraus operator `|ζ⟩⟨x|` on one wire. -/
theorem eraseOp_mulVec_single {w : W} (ζ : Lab ({w} : Finset W) → ℂ) (x : Lab ({w} : Finset W))
    (ρ : W → F2) :
    eraseOp {w} ζ x *ᵥ Pi.single ρ 1 = if labOf {w} ρ = x then
      ∑ t : F2, ζ (labOf {w} (Function.update ρ w t)) • Pi.single (Function.update ρ w t) 1
      else 0 := by
  funext σ
  rw [mulVec_single_one, col_apply]
  simp only [eraseOp, of_apply, Finset.mem_singleton]
  by_cases hx : labOf {w} ρ = x
  · rw [ite_eq_left hx, Finset.sum_apply]
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero, hx,
      and_true]
    by_cases h : ∀ v, ¬v = w → σ v = ρ v
    · have hσ : σ = Function.update ρ w (σ w) :=
        funext fun v => if hv : v = w then by rw [hv, Function.update_self]
          else (h v hv).trans (Function.update_of_ne hv _ _).symm
      rw [ite_eq_left h, Finset.sum_eq_single (σ w) (fun t _ ht => ite_eq_right fun e => ht (by
        rw [e, Function.update_self])) (fun h' => absurd (Finset.mem_univ _) h'), ← hσ,
        ite_eq_left rfl]
    · rw [ite_eq_right h]
      refine (Finset.sum_eq_zero fun t _ => ite_eq_right fun e => h fun v hv => ?_).symm
      rw [e, Function.update_of_ne hv]
  · rw [ite_eq_right hx, ite_eq_right fun h => hx h.2]
    rfl

/-- The column of the reset of the wire `c`. -/
theorem reset_mulVec_single (c : W) (x : Lab ({c} : Finset W)) (ρ : W → F2) :
    eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) x *ᵥ Pi.single ρ 1 =
      if labOf {c} ρ = x then Pi.single (Function.update ρ c 0) 1 else 0 := by
  rw [eraseOp_mulVec_single]
  split_ifs
  · rw [Finset.sum_eq_single 0 (fun t _ ht => by simp [labOf, ht])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp [labOf]
  · rfl

/-- A projector on a value of wires keeps or kills a basis state. -/
theorem projOn_mulVec_single (D : Finset W) (s : Lab D) (ρ : W → F2) :
    projOn D s *ᵥ Pi.single ρ 1 = if labOf D ρ = s then Pi.single ρ 1 else 0 := by
  rw [projOn, diagonal_mulVec_single, mul_one]
  split_ifs <;> simp

omit [Fintype W] in
/-- Changing a wire outside `D` does not change the value of the wires of `D`. -/
theorem labOf_update_of_notMem {D : Finset W} {w : W} (hw : w ∉ D) (ρ : W → F2) (x : F2) :
    labOf D (Function.update ρ w x) = labOf D ρ :=
  labOf_eq_labOf_iff.2 fun _ hv => Function.update_of_ne (by rintro rfl; exact hw hv) _ _

omit [DecidableEq W] [Fintype W] in
/-- **The phase identity of the injection**: `T_{m + u} (S^m)_{uu} = T_m T_u` on the diagonal,
where `T_x = ω^x` and `ω² = i`. -/
theorem tPhase_mul_phaseM {ω : ℂ} (hω : ω * ω = Complex.I) (m u : F2) :
    (if m + u = 1 then ω else 1) * phaseM (if m = 1 then 1 else 0) u u =
      (if m = 1 then ω else 1) * (if u = 1 then ω else 1) := by
  rcases F2.eq_zero_or_eq_one m with rfl | rfl <;> rcases F2.eq_zero_or_eq_one u with rfl | rfl <;>
    simp [phaseM, hω, show (1 : F2) + 1 = 0 from rfl, show (1 : ZMod 4).val = 1 from rfl]

/-- The square of `e^{iπ/4}` is `i`. -/
theorem exp_pi_div_four_mul_I_mul_self :
    Complex.exp (↑(Real.pi / 4) * Complex.I) * Complex.exp (↑(Real.pi / 4) * Complex.I) =
      Complex.I := by
  rw [← Complex.exp_add]
  convert Complex.exp_pi_div_two_mul_I using 2
  push_cast
  ring

/-- The gates of the injection after the preparation of the magic state, on a basis state. -/
theorem injGates_mulVec_single {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    (s₁ : Lab ({c} : Finset W)) (s₂ : Lab (∅ : Finset W)) (s₃ : Lab ({a, c} : Finset W))
    (s₄ : Lab ({c} : Finset W)) (ρ : W → F2) :
    (ctl1 {c} q fun s => phaseM (if ∀ w ∈ ({c} : Finset W), s.val w = 1 then 1 else 0)) *ᵥ
      (projOn {c} s₄ *ᵥ (DepthOne.permM (cnotMap a c) *ᵥ (projOn {a, c} s₃ *ᵥ
        (DepthOne.permM (cnotMap q a) *ᵥ (projOn ∅ s₂ *ᵥ
          (eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) s₁ *ᵥ Pi.single ρ 1)))))) =
      if labOf {c} ρ = s₁ ∧ s₃.val c = 0 ∧ ρ a + ρ q = s₃.val a ∧ s₄.val c = s₃.val a then
        phaseM (if s₃.val a = 1 then 1 else 0) (ρ q) (ρ q) •
          Pi.single (Function.update (Function.update ρ a (s₃.val a)) c (s₃.val a)) 1
      else 0 := by
  rw [reset_mulVec_single]
  by_cases h₁ : labOf {c} ρ = s₁
  swap
  · simp only [mulVec_zero, h₁, false_and, ite_false]
  rw [ite_eq_left h₁, projOn_mulVec_single, ite_eq_left (labOf_eq_iff.2 fun w hw =>
    absurd hw (Finset.notMem_empty w)), permM_mulVec_single, projOn_mulVec_single]
  have e₂ : labOf {a, c} (cnotMap q a (Function.update ρ c 0)) = s₃ ↔
      s₃.val c = 0 ∧ ρ a + ρ q = s₃.val a := by
    simp only [labOf_eq_iff, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
      forall_eq, cnotMap, Function.update_apply, hac, hac.symm, hqc, ite_true, ite_false]
    exact and_comm.trans (and_congr_left' eq_comm)
  by_cases h₂ : s₃.val c = 0 ∧ ρ a + ρ q = s₃.val a
  swap
  · rw [ite_eq_right (mt e₂.1 h₂), ite_eq_right fun h => h₂ ⟨h.2.1, h.2.2.1⟩]
    simp only [mulVec_zero]
  rw [ite_eq_left (e₂.2 h₂), permM_mulVec_single, projOn_mulVec_single]
  have hρ₃ : cnotMap a c (cnotMap q a (Function.update ρ c 0)) =
      Function.update (Function.update ρ a (s₃.val a)) c (s₃.val a) := by
    funext w
    simp only [cnotMap, Function.update_apply, hac, hac.symm, hqc, ite_true, ite_false,
      zero_add, h₂.2]
    by_cases hw : w = c <;> simp only [hw, ite_true, ite_false]
  rw [hρ₃]
  have e₄ : labOf {c} (Function.update (Function.update ρ a (s₃.val a)) c (s₃.val a)) = s₄ ↔
      s₄.val c = s₃.val a := by
    simp only [labOf_eq_iff, Finset.mem_singleton, forall_eq, Function.update_self]
    exact eq_comm
  by_cases h₄ : s₄.val c = s₃.val a
  swap
  · rw [ite_eq_right (mt e₄.1 h₄), mulVec_zero, ite_eq_right fun h => h₄ h.2.2.2]
  rw [ite_eq_left (e₄.2 h₄), ctl1_phaseM_mulVec_single, ite_eq_left (show labOf {c} ρ = s₁ ∧
    s₃.val c = 0 ∧ ρ a + ρ q = s₃.val a ∧ s₄.val c = s₃.val a from ⟨h₁, h₂.1, h₂.2, h₄⟩)]
  simp [labOf, Function.update_of_ne hqc, Function.update_of_ne hqa]

/-- **Magic state injection without measurement is the gate `T`** (Gottesman, Sections 13.3,
15.3.1): for three different wires, every product of Kraus operators of the ideal channels of
the preparation of the magic state on `a` and of the locations of the injection (the reset of
`c`, the `CNOT` from `q` to `a`, the copy of `a` onto `c`, the phase gate on `q` controlled by
`c`) is the gate `T` on `q` times an operator on the wires `a` and `c`. -/
theorem exists_injT_eq {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    (s₀ : (prepT a).fam.idx) (s₁ : (WLoc.reset c).fam.idx) (s₂ : (WLoc.cnot q a).fam.idx)
    (s₃ : (WLoc.copy a c).fam.idx) (s₄ : (WLoc.cphase (some c) q 1).fam.idx) :
    ∃ R : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R {a, c} ∧
        (WLoc.cphase (some c) q 1).fam.op s₄ * (WLoc.copy a c).fam.op s₃ *
            (WLoc.cnot q a).fam.op s₂ * (WLoc.reset c).fam.op s₁ * (prepT a).fam.op s₀ =
          on1 q tM * R := by
  change Lab ({a} : Finset W) at s₀
  change Lab ({c} : Finset W) at s₁
  change Lab (∅ : Finset W) at s₂
  change Lab ({a, c} : Finset W) at s₃
  change Lab ({c} : Finset W) at s₄
  set m : F2 := s₃.val a with hm
  let ω : ℂ := Complex.exp (↑(Real.pi / 4) * Complex.I)
  let upd : (W → F2) → W → F2 := fun τ => Function.update (Function.update τ a m) c m
  let κ : ℂ := if s₃.val c = 0 ∧ s₄.val c = m then (if m = 1 then ω else 1) / ((√2 : ℝ) : ℂ)
    else 0
  refine ⟨κ • (DepthOne.permM upd * (projOn {c} s₁ * projOn {a} s₀)), ?_, ?_⟩
  · refine ((isSupportedOn_permM upd {a, c} (fun τ v hv => ?_) fun τ τ' _ v hv => ?_).mul
      (((isSupportedOn_projOn {c} s₁).mono ?_).mul
        ((isSupportedOn_projOn {a} s₀).mono ?_))).smul κ
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
      simp only [upd, Function.update_of_ne hv.2, Function.update_of_ne hv.1]
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with rfl | rfl
      · simp only [upd, Function.update_of_ne hac, Function.update_self]
      · simp only [upd, Function.update_self]
    · simp
    · simp
  change (ctl1 {c} q (fun s => phaseM (if ∀ w ∈ ({c} : Finset W), s.val w = 1 then 1 else 0)) *
      projOn {c} s₄) * (DepthOne.permM (cnotMap a c) * projOn {a, c} s₃) *
      (DepthOne.permM (cnotMap q a) * projOn ∅ s₂) *
      eraseOp {c} (fun s => if s.val c = 0 then 1 else 0) s₁ * eraseOp {a} (tState a) s₀ = _
  refine Matrix.ext_of_mulVec_single fun τ => ?_
  simp only [← Matrix.mulVec_mulVec, eraseOp_mulVec_single, smul_mulVec, mulVec_smul]
  by_cases h₀ : labOf {a} τ = s₀
  swap
  · simp only [ite_eq_right h₀, projOn_mulVec_single, mulVec_zero, smul_zero]
  simp only [ite_eq_left h₀, mulVec_sum, mulVec_smul, injGates_mulVec_single hqa hqc hac,
    projOn_mulVec_single, tM, labOf_update_of_notMem (show a ∉ ({c} : Finset W) by simpa using hac),
    Function.update_self, Function.update_of_ne hqa, Function.update_idem]
  by_cases h₁ : labOf {c} τ = s₁
  swap
  · simp [h₁]
  simp only [h₁, true_and, ite_true, permM_mulVec_single, on1_diagonal_mulVec_single]
  have h2 : s₃.val a + τ q + τ q = s₃.val a := by
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
  rw [Finset.sum_eq_single (s₃.val a + τ q) (fun x _ hx => by
    rw [ite_eq_right fun h => hx (by rw [← h.2.1, add_assoc, CharTwo.add_self_eq_zero,
      add_zero]), smul_zero]) (fun h => absurd (Finset.mem_univ _) h)]
  have hupd : upd τ q = τ q := by
    simp only [upd, Function.update_of_ne hqc, Function.update_of_ne hqa]
  rw [hupd]
  simp only [h2, true_and]
  by_cases hκ : s₃.val c = 0 ∧ s₄.val c = s₃.val a
  swap
  · simp only [κ, hm, ite_eq_right hκ, smul_zero, zero_smul]
  simp only [κ, hm, ite_eq_left hκ, smul_smul]
  congr 1
  rw [tState, show (labOf {a} (Function.update τ a (s₃.val a + τ q))).val a = s₃.val a + τ q by
    simp [labOf], div_mul_eq_mul_div, tPhase_mul_phaseM exp_pi_div_four_mul_I_mul_self]
  ring

/-- A trace-preserving family applied after `M`: `∑ (K M)† (K M) = M† M`. -/
theorem sum_conjTranspose_op_mul_mul {X : Type} [Fintype X] [DecidableEq X] {F : KFam X}
    (hF : F.IsTP) (M : Matrix X X ℂ) : ∑ s, (F.op s * M)ᴴ * (F.op s * M) = Mᴴ * M := by
  calc ∑ s, (F.op s * M)ᴴ * (F.op s * M) = ∑ s, Mᴴ * ((F.op s)ᴴ * F.op s) * M :=
        Finset.sum_congr rfl fun s _ => by simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = Mᴴ * M := by rw [← Finset.sum_mul, ← Finset.mul_sum, hF, Matrix.mul_one]

/-- **The injection reads both outcomes**: for three different wires, the products of Kraus
operators of the preparation of the magic state and of the locations of the injection form a
trace-preserving family, so that with `exists_injT_eq` the injection is the channel of the
gate `T` on `q` tensored with a channel on `a` and `c`. -/
theorem sum_injT_gram {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c) :
    ∑ s₀ : (prepT a).fam.idx, ∑ s₁ : (WLoc.reset c).fam.idx,
      ∑ s₂ : (WLoc.cnot q a).fam.idx, ∑ s₃ : (WLoc.copy a c).fam.idx,
      ∑ s₄ : (WLoc.cphase (some c) q 1).fam.idx,
        ((WLoc.cphase (some c) q 1).fam.op s₄ * (WLoc.copy a c).fam.op s₃ *
            (WLoc.cnot q a).fam.op s₂ * (WLoc.reset c).fam.op s₁ * (prepT a).fam.op s₀)ᴴ *
          ((WLoc.cphase (some c) q 1).fam.op s₄ * (WLoc.copy a c).fam.op s₃ *
            (WLoc.cnot q a).fam.op s₂ * (WLoc.reset c).fam.op s₁ * (prepT a).fam.op s₀) = 1 := by
  let bit : W → Bool := fun w => decide (w = c)
  have hq : bit q = false := decide_eq_false hqc
  have ha : bit a = false := decide_eq_false hac
  have hc : bit c = true := decide_eq_true rfl
  have h0 := (WLoc.isProj_fam (prepT_ok (bit := bit) ha)).tp
  have h1 := (WLoc.isProj_fam (k := WLoc.reset c) hc).tp
  have h2 := (WLoc.isProj_fam (k := WLoc.cnot q a) ⟨hqa, hq, ha⟩).tp
  have h3 := (WLoc.isProj_fam (k := WLoc.copy a c) ⟨ha, hc⟩).tp
  have h4 := (WLoc.isProj_fam (k := WLoc.cphase (some c) q 1) (bit := bit)
    ⟨fun w hw => by rw [Option.mem_toFinset.1 hw |> Option.some.inj |>.symm]; exact hc, hq⟩).tp
  simp only [Matrix.mul_assoc, sum_conjTranspose_op_mul_mul h4, sum_conjTranspose_op_mul_mul h3,
    sum_conjTranspose_op_mul_mul h2, sum_conjTranspose_op_mul_mul h1]
  exact h0

end MFGad

end HilbertMB
