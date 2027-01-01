/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Magic.Slot
import FTQCLean.FT.MeasurementFree.Universal.Magic.PhaseInject
/-!
# Magic state injection without measurement from a faulty magic state (Section 15.3.1)

Gottesman, Sections 13.3, 13.5 and 15.3.1 (p. 288): a magic state injection without
measurement applies the gate `T` to the data qubit; if the magic state is wrong, the data
qubit undergoes `T` or `Z T`, since every state of a qubit is a combination of `T|+⟩` and
`Z T|+⟩` and a `Z` on the magic state before the injection is a `Z` on the data qubit after it.
This is what a distillation protocol built from the injection has to correct: phase errors
on the qubits of a code after a transversal `T`.

## Main definitions

* `MFGad.tInjL`: the preparation of the magic state followed by the injection.

## Main statements

* `MFGad.listProds_tInjL`: without fault, the injection is `T` on the data qubit.
* `MFGad.listProds_tInjL_fault`: with a faulty magic state it is a combination of `T` and
  `Z T`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Sections 13.3, 13.5.
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type} [DecidableEq W]

/-- **The injection of the gate `T` on the qubit `q` with its magic state** (Gottesman,
Sections 13.3, 15.3.1): the preparation of `T|+⟩` on the qubit `a`, then the reset of the bit
`c`, the `CNOT` from `q` to `a`, the copy of `a` onto `c` and the phase gate on `q` controlled
by `c`. -/
noncomputable def tInjL (q a c : W) : List (WLoc W) :=
  prepT a :: injL q a c

omit [DecidableEq W] in
/-- The injection with its magic state has five locations. -/
theorem length_tInjL (q a c : W) : (tInjL q a c).length = 5 :=
  rfl

/-- The copy of the injection writes onto the bit reset before it. -/
theorem copyFresh_tInjL {q a c : W} (hqc : q ≠ c) (hac : a ≠ c) :
    CopyFresh (tInjL q a c) := by
  intro l q' c' h
  rcases l with _ | l
  · simp [tInjL, prepT] at h
  · obtain ⟨i, hi, h1, h2⟩ := copyFresh_injL hqc hac l q' c' (by simpa [tInjL] using h)
    refine ⟨i + 1, by omega, by simpa [tInjL] using h1, fun m hm hm' => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    simpa [tInjL] using h2 m (by omega) (by omega)

variable [Fintype W]

/-- **The operators of the locations of the injection**, in time order: a product of one
operator per location of the injection is `Y₄ Y₃ Y₂ Y₁ Y₀`, with `Y₀` an operator of the
preparation of the magic state. -/
theorem exists_of_mem_listProds_tInjL {q a c : W} {F : Finset ℕ}
    {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds (tInjL q a c) F) :
    ∃ Y₀ Y₁ Y₂ Y₃ Y₄ : Matrix (W → F2) (W → F2) ℂ,
      Y₀ ∈ locSet (prepT a) (0 ∈ F) ∧ Y₁ ∈ locSet (WLoc.reset c) (1 ∈ F) ∧
        Y₂ ∈ locSet (WLoc.cnot q a) (2 ∈ F) ∧ Y₃ ∈ locSet (WLoc.copy a c) (3 ∈ F) ∧
        Y₄ ∈ locSet (WLoc.cphase (some c) q 1) (4 ∈ F) ∧ P = Y₄ * Y₃ * Y₂ * Y₁ * Y₀ := by
  obtain ⟨Y, hY, rfl⟩ := hP
  refine ⟨Y 0, Y 1, Y 2, Y 3, Y 4, hY 0 (by norm_num [length_tInjL]),
    hY 1 (by norm_num [length_tInjL]), hY 2 (by norm_num [length_tInjL]),
    hY 3 (by norm_num [length_tInjL]), hY 4 (by norm_num [length_tInjL]), ?_⟩
  change Y 4 * (Y 3 * (Y 2 * (Y 1 * (Y 0 * 1)))) = _
  simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- The operators of an ideal location are its Kraus operators. -/
theorem locSet_of_not (k : WLoc W) {p : Prop} [Decidable p] (h : ¬p) :
    locSet k p = Set.range k.fam.op :=
  ite_eq_right h

/-- **Magic state injection without measurement is the gate `T`** (Gottesman, Sections 13.3,
15.3.1), for products of one Kraus operator per location: for three different wires, each
product is the gate `T` on the data qubit `q` times an operator on the magic qubit `a` and the
bit `c`. -/
theorem listProds_tInjL {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds (tInjL q a c) ∅) :
    ∃ R : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R {a, c} ∧ P = on1 q tM * R := by
  obtain ⟨Y₀, Y₁, Y₂, Y₃, Y₄, h₀, h₁, h₂, h₃, h₄, rfl⟩ := exists_of_mem_listProds_tInjL hP
  rw [locSet_of_not _ (Finset.notMem_empty _)] at h₀ h₁ h₂ h₃ h₄
  obtain ⟨s₀, rfl⟩ := h₀
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  obtain ⟨s₃, rfl⟩ := h₃
  obtain ⟨s₄, rfl⟩ := h₄
  exact exists_injT_eq hqa hqc hac s₀ s₁ s₂ s₃ s₄

/-- The gate `T` on a qubit is unitary. -/
theorem conjTranspose_on1_tM_mul_self (q : W) :
    (on1 q tM)ᴴ * on1 q tM = (1 : Matrix (W → F2) (W → F2) ℂ) := by
  rw [on1_eq_ctl1]
  refine conjTranspose_ctl1_mul_self (Finset.notMem_empty q) fun _ => ?_
  rw [tM, diagonal_conjTranspose, diagonal_mul_diagonal, ← diagonal_one]
  congr 1
  funext x
  simp only [Pi.star_apply]
  split_ifs
  · rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I, Complex.ofReal_one,
      one_pow]
  · simp

/-- A diagonal operator on the wire `q` is the diagonal matrix of its entries at the value of
`q`. -/
theorem on1_diagonal (q : W) (g : F2 → ℂ) :
    on1 q (diagonal g) = diagonal fun σ : W → F2 => g (σ q) := by
  ext σ τ
  simp only [on1, of_apply, diagonal_apply]
  by_cases h : σ = τ
  · subst h
    simp
  · rw [ite_eq_right h]
    split_ifs with h' hq
    · exact absurd (funext fun w => if hw : w = q then hw ▸ hq else h' w hw) h
    · rfl
    · rfl

/-- A product of operators that do not change the wire `q` does not change it. -/
theorem mul_apply_eq_zero_of_ne {q : W} {A B : Matrix (W → F2) (W → F2) ℂ}
    (hA : ∀ σ τ : W → F2, σ q ≠ τ q → A σ τ = 0) (hB : ∀ σ τ : W → F2, σ q ≠ τ q → B σ τ = 0)
    (σ τ : W → F2) (h : σ q ≠ τ q) : (A * B) σ τ = 0 := by
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun ρ _ => ?_
  by_cases hρ : σ q = ρ q
  · rw [hB ρ τ fun e => h (hρ.trans e), mul_zero]
  · rw [hA σ ρ hρ, zero_mul]

/-- **An operator on the wires `T` and on a qubit `q` that does not change `q` is
`R₀ + Z_q R₁`**, with `R₀` and `R₁` on the wires `T`. -/
theorem exists_eq_add_on1_pauliZ_mul {q : W} {T : Finset W} (hq : q ∉ T)
    {X : Matrix (W → F2) (W → F2) ℂ}
    (hX : Matrix.IsSupportedOn (X := fun _ : W => F2) X (insert q T))
    (hXq : ∀ σ τ : W → F2, σ q ≠ τ q → X σ τ = 0) :
    ∃ R₀ R₁ : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R₀ T ∧
        Matrix.IsSupportedOn (X := fun _ : W => F2) R₁ T ∧
        X = R₀ + on1 q (pauli1 0 1) * R₁ := by
  let Xb : F2 → Matrix (W → F2) (W → F2) ℂ := fun b => Matrix.of fun σ τ =>
    if σ q = τ q then X (Function.update σ q b) (Function.update τ q b) else 0
  have hXb : ∀ b, Matrix.IsSupportedOn (X := fun _ : W => F2) (Xb b) T := by
    intro b
    have hin : ∀ {ρ ρ' : W → F2}, (∀ v ∈ T, ρ v = ρ' v) →
        ∀ v ∈ insert q T, Function.update ρ q b v = Function.update ρ' q b v := by
      intro ρ ρ' h v hv
      by_cases hvq : v = q
      · subst hvq
        simp
      · rw [Function.update_of_ne hvq, Function.update_of_ne hvq]
        exact h v ((Finset.mem_insert.1 hv).resolve_left hvq)
    have hout : ∀ {ρ ρ' : W → F2}, (∀ v ∉ T, ρ v = ρ' v) →
        ∀ v ∉ insert q T, Function.update ρ q b v = Function.update ρ' q b v := by
      intro ρ ρ' h v hv
      have hvq : v ≠ q := fun e => hv (e ▸ Finset.mem_insert_self q T)
      rw [Function.update_of_ne hvq, Function.update_of_ne hvq]
      exact h v fun hvT => hv (Finset.mem_insert_of_mem hvT)
    refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · simp only [Xb, of_apply]
      split_ifs with h
      · have hvq : v ≠ q := fun e => hne (e ▸ h)
        refine hX.1 _ _ ⟨v, fun hm => hv ((Finset.mem_insert.1 hm).resolve_left hvq), ?_⟩
        rwa [Function.update_of_ne hvq, Function.update_of_ne hvq]
      · rfl
    · simp only [Xb, of_apply, h3 q hq, h4 q hq, ite_true]
      exact hX.2 _ _ _ _ (hin h1) (hin h2) (hout h3) (hout h4)
  refine ⟨(1 / 2 : ℂ) • (Xb 0 + Xb 1), (1 / 2 : ℂ) • (Xb 0 - Xb 1),
    ((hXb 0).add (hXb 1)).smul _, ((hXb 0).sub (hXb 1)).smul _, ?_⟩
  rw [← phaseM_two, phaseM, on1_diagonal]
  ext σ τ
  simp only [Matrix.add_apply, Matrix.diagonal_mul, Matrix.smul_apply, Matrix.sub_apply, Xb,
    of_apply, smul_eq_mul]
  by_cases h : σ q = τ q
  · simp only [ite_eq_left h]
    rcases F2.eq_zero_or_eq_one (σ q) with h0 | h0
    · have e1 : Function.update σ q 0 = σ := by rw [← h0, Function.update_eq_self]
      have e2 : Function.update τ q 0 = τ := by rw [← h0, h, Function.update_eq_self]
      rw [e1, e2, h0, ite_eq_right zero_ne_one]
      ring
    · have e1 : Function.update σ q 1 = σ := by rw [← h0, Function.update_eq_self]
      have e2 : Function.update τ q 1 = τ := by rw [← h0, h, Function.update_eq_self]
      rw [e1, e2, h0, ite_eq_left rfl, show (2 : ZMod 4).val = 2 from rfl, Complex.I_sq]
      ring
  · simp only [ite_eq_right h, hXq σ τ h]
    ring

/-- The gate `T` on a qubit followed by `Z` on the same qubit is the gate `Z T`. -/
theorem on1_tM_mul_on1_pauliZ (q : W) :
    on1 q tM * on1 q (pauli1 0 1) = on1 q (pauli1 0 1 * tM) := by
  rw [← phaseM_two, phaseM, tM, diagonal_mul_diagonal, on1_diagonal, on1_diagonal,
    on1_diagonal, diagonal_mul_diagonal]
  congr 1
  funext σ
  exact mul_comm _ _

/-- **An operator on the wires `T` and on a qubit `q` that does not change `q` is
`T_q R₀ + (Z T)_q R₁`**, with `R₀` and `R₁` on the wires `T`. -/
theorem exists_eq_on1_tM_mul_add {q : W} {T : Finset W} (hq : q ∉ T)
    {P : Matrix (W → F2) (W → F2) ℂ}
    (hP : Matrix.IsSupportedOn (X := fun _ : W => F2) P (insert q T))
    (hPq : ∀ σ τ : W → F2, σ q ≠ τ q → P σ τ = 0) :
    ∃ R₀ R₁ : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R₀ T ∧
        Matrix.IsSupportedOn (X := fun _ : W => F2) R₁ T ∧
        P = on1 q tM * R₀ + on1 q (pauli1 0 1 * tM) * R₁ := by
  have hUs : Matrix.IsSupportedOn (X := fun _ : W => F2) (on1 q tM)ᴴ (insert q T) := by
    rw [on1_eq_ctl1]
    exact (isSupportedOn_ctl1 (Finset.mem_insert_self q T) (Finset.empty_subset _)).conjTranspose
  have hUq : ∀ σ τ : W → F2, σ q ≠ τ q → (on1 q tM)ᴴ σ τ = 0 := fun σ τ h => by
    rw [tM, on1_diagonal, diagonal_conjTranspose]
    exact diagonal_apply_ne _ fun e => h (congrFun e q)
  obtain ⟨R₀, R₁, hR₀, hR₁, hX⟩ :=
    exists_eq_add_on1_pauliZ_mul hq (hUs.mul hP) (mul_apply_eq_zero_of_ne hUq hPq)
  refine ⟨R₀, R₁, hR₀, hR₁, ?_⟩
  calc P = on1 q tM * ((on1 q tM)ᴴ * P) := by
        rw [← Matrix.mul_assoc, mul_eq_one_comm.1 (conjTranspose_on1_tM_mul_self q),
          Matrix.one_mul]
    _ = _ := by rw [hX, Matrix.mul_add, ← Matrix.mul_assoc, on1_tM_mul_on1_pauliZ]

-- The statement holds without `a ≠ c`: only `q ≠ a` and `q ≠ c` are used.
set_option linter.unusedVariables false in
/-- **Magic state injection without measurement from a faulty magic state** (Gottesman,
Sections 13.3, 13.5, 15.3.1): for three different wires, if the preparation of the magic state
is replaced by any operator on the qubit `a`, each product of one Kraus operator per location
of the injection is a combination of the gates `T` and `Z T` on the data qubit `q` with
operators on the magic qubit `a` and the bit `c`. -/
theorem listProds_tInjL_fault {q a c : W} (hqa : q ≠ a) (hqc : q ≠ c) (hac : a ≠ c)
    {P : Matrix (W → F2) (W → F2) ℂ} (hP : P ∈ listProds (tInjL q a c) {0}) :
    ∃ R₀ R₁ : Matrix (W → F2) (W → F2) ℂ,
      Matrix.IsSupportedOn (X := fun _ : W => F2) R₀ {a, c} ∧
        Matrix.IsSupportedOn (X := fun _ : W => F2) R₁ {a, c} ∧
        P = on1 q tM * R₀ + on1 q (pauli1 0 1 * tM) * R₁ := by
  obtain ⟨Y₀, Y₁, Y₂, Y₃, Y₄, h₀, h₁, h₂, h₃, h₄, rfl⟩ := exists_of_mem_listProds_tInjL hP
  rw [locSet, ite_eq_left (Finset.mem_singleton_self 0)] at h₀
  rw [locSet_of_not _ (show 1 ∉ ({0} : Finset ℕ) by simp)] at h₁
  rw [locSet_of_not _ (show 2 ∉ ({0} : Finset ℕ) by simp)] at h₂
  rw [locSet_of_not _ (show 3 ∉ ({0} : Finset ℕ) by simp)] at h₃
  rw [locSet_of_not _ (show 4 ∉ ({0} : Finset ℕ) by simp)] at h₄
  obtain ⟨s₁, rfl⟩ := h₁
  obtain ⟨s₂, rfl⟩ := h₂
  obtain ⟨s₃, rfl⟩ := h₃
  obtain ⟨s₄, rfl⟩ := h₄
  have hq : ∀ {M : Matrix (W → F2) (W → F2) ℂ} {S : Finset W},
      Matrix.IsSupportedOn (X := fun _ : W => F2) M S → q ∉ S →
        ∀ σ τ : W → F2, σ q ≠ τ q → M σ τ = 0 :=
    fun hM hS _ _ h => hM.apply_eq_zero hS h
  refine exists_eq_on1_tM_mul_add (by simp [hqa, hqc]) ?_ ?_
  · refine (((((WLoc.fam_local _ s₄).mono ?_).mul ((WLoc.fam_local _ s₃).mono ?_)).mul
      ((WLoc.fam_local _ s₂).mono ?_)).mul ((WLoc.fam_local _ s₁).mono ?_)).mul (h₀.mono ?_) <;>
    · intro x hx
      simp only [WLoc.supp, prepT, Option.toFinset_some, Finset.mem_insert,
        Finset.mem_singleton] at hx ⊢
      tauto
  · have h₄q : ∀ σ τ : W → F2, σ q ≠ τ q → (WLoc.cphase (some c) q 1).fam.op s₄ σ τ = 0 := by
      intro σ τ h
      change (ctl1 _ q _ * projOn _ s₄) σ τ = 0
      refine mul_apply_eq_zero_of_ne (fun σ τ h => ?_)
        (hq (isSupportedOn_projOn _ s₄) (by simpa using hqc)) σ τ h
      simp only [ctl1, of_apply]
      exact ite_eq_right_iff.2 fun _ => diagonal_apply_ne _ h
    have h₂q : ∀ σ τ : W → F2, σ q ≠ τ q → (WLoc.cnot q a).fam.op s₂ σ τ = 0 := by
      intro σ τ h
      change (DepthOne.permM (F2.cnotMap q a) * projOn ∅ s₂) σ τ = 0
      refine mul_apply_eq_zero_of_ne (fun σ τ h => ?_)
        (hq (isSupportedOn_projOn _ s₂) (Finset.notMem_empty q)) σ τ h
      rw [DepthOne.permM_apply, ite_eq_right]
      rintro rfl
      exact h (Function.update_of_ne hqa _ _)
    exact mul_apply_eq_zero_of_ne (mul_apply_eq_zero_of_ne (mul_apply_eq_zero_of_ne
      (mul_apply_eq_zero_of_ne h₄q (hq (WLoc.fam_local _ s₃) (by simp [WLoc.supp, hqa, hqc])))
      h₂q) (hq (WLoc.fam_local _ s₁) (by simpa [WLoc.supp] using hqc)))
      (hq h₀ (by simpa [WLoc.supp, prepT] using hqa))

end MFGad

end HilbertMB
