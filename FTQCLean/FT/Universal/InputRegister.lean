/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Lemma157Confined
import FTQCLean.FT.Generic.Lemma157Terminal
import FTQCLean.FT.Tower.CoherentDistill
import FTQCLean.FT.Universal.AnyInput
import FTQCLean.FT.Universal.Bridge
import FTQCLean.FT.Universal.IdealTail
import FTQCLean.Machine.Schedule

/-!
# Programs with an input register

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3-13.5 with
Definition 10.1 and Section 15.8.3. The program of a circuit with feed-forward (`FProg.prog`)
resets all its qubits. Here the preparations on a register are replaced by waits and the register
starts in a given state `φ`, the other qubits in `|0…0⟩`.

The locations that act before the gates on the register commute with the operator that prepares
`φ` from `|0…0⟩`, whatever the faults at the injections of raw magic states do: after the resets the
state is `φ ⊗ w`, `w` with the magic state on the qubits of the injections that are not faulty and
`|0⟩` on the qubits that are prepared.

## Main definitions

* `regM reg φ`: the operator that maps `|0…0⟩` of a register to `φ`; `regInp reg φ`: the state `φ`
  of the register, the other qubits in `|0⟩`.
* `QSpec.withRegister`: a circuit whose preparations on a register are replaced by waits, on the
  input `φ` of the register.
* `FProg.unprep`: a circuit with feed-forward whose preparations on a set of qubits are replaced
  by waits.

## Main statements

* `resets_run`: the fault runs of the resets of a circuit with an input register.
* `FProg.qrec_unprep`, `FProg.bodyKs_unprep`: the record and the program without preparations.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode DistillTower QDistill

/-! ### The states of a register -/

section Reg

variable {Q κ : Type} [Fintype Q] [DecidableEq Q] [Fintype κ] (reg : κ → Q)

/-- The configuration with zeros on the register. -/
def clr [DecidableEq κ] (τ : Q → F2) : Q → F2 := fun q => if ∃ i, reg i = q then 0 else τ q

variable [DecidableEq κ]

/-- **The operator that prepares `φ`** on a register in `|0…0⟩`. -/
def regM (φ : (κ → F2) → ℂ) : Matrix (Q → F2) (Q → F2) ℂ :=
  Matrix.of fun τ σ => if σ = clr reg τ then φ (τ ∘ reg) else 0

theorem regM_mulVec (φ : (κ → F2) → ℂ) (v : (Q → F2) → ℂ) (τ : Q → F2) :
    (regM reg φ *ᵥ v) τ = φ (τ ∘ reg) * v (clr reg τ) := by
  simp [regM, mulVec, dotProduct]

/-- The operator that prepares `φ` acts on the register. -/
theorem isSupportedOn_regM (φ : (κ → F2) → ℂ) :
    Matrix.IsSupportedOn (X := fun _ : Q => F2) (regM reg φ) (univ.image reg) := by
  have hm : ∀ q, q ∈ univ.image reg ↔ ∃ i, reg i = q := fun q => by simp
  constructor
  · rintro σ τ ⟨v, hv, hne⟩
    refine ite_eq_right fun h => hne ?_
    rw [h, clr, ite_eq_right (mt (hm v).2 hv)]
  · intro σ τ σ' τ' h1 h2 h3 h4
    have hr : σ ∘ reg = σ' ∘ reg := funext fun i => h1 _ (mem_image_of_mem _ (mem_univ i))
    have key : ∀ ρ ρ' : Q → F2, (∀ v ∉ univ.image reg, ρ v = ρ' v) →
        (ρ' = clr reg ρ ↔ ∀ v ∈ univ.image reg, ρ' v = 0) := fun ρ ρ' h => by
      constructor
      · rintro rfl v hv
        exact ite_eq_left ((hm v).1 hv)
      · intro h'
        funext v
        by_cases hv : v ∈ univ.image reg
        · rw [h' v hv, clr, ite_eq_left ((hm v).1 hv)]
        · rw [← h v hv, clr, ite_eq_right (mt (hm v).2 hv)]
    have h5 : τ = clr reg σ ↔ τ' = clr reg σ' := by
      rw [key σ τ h3, key σ' τ' h4]
      exact forall₂_congr fun v hv => by rw [h2 v hv]
    simp only [regM, of_apply, h5, hr]

/-- **The state `φ` of the register**, the other qubits in `|0⟩`. -/
def regInp (φ : (κ → F2) → ℂ) (τ : Q → F2) : ℂ :=
  if clr reg τ = 0 then φ (τ ∘ reg) else 0

theorem regInp_eq (φ : (κ → F2) → ℂ) : regInp reg φ = regM reg φ *ᵥ Pi.single 0 1 := by
  funext τ
  rw [regM_mulVec, regInp, Pi.single_apply]
  split_ifs <;> simp

omit [Fintype κ] in
/-- The state `φ` of the register, as a linear map of `φ`. -/
theorem regInp_sum {α : Type} (s : Finset α) (c : α → ℂ) (φ : α → (κ → F2) → ℂ) [Fintype κ] :
    regInp reg (∑ a ∈ s, c a • φ a) = ∑ a ∈ s, c a • regInp reg (φ a) := by
  funext τ
  simp only [regInp, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

variable {reg}

theorem regInp_norm (hreg : Function.Injective reg) {φ : (κ → F2) → ℂ} (hφ : star φ ⬝ᵥ φ = 1) :
    star (regInp reg φ) ⬝ᵥ regInp reg φ = 1 := by
  let g : (κ → F2) → Q → F2 := fun a => Function.extend reg a 0
  have hg : ∀ a, g a ∘ reg = a := fun a => funext fun i => hreg.extend_apply a 0 i
  rw [← hφ, dotProduct, dotProduct]
  refine (Fintype.sum_of_injective g (fun a b h => by rw [← hg a, h, hg b]) _ _ (fun τ hτ => ?_)
    fun a => ?_).symm
  · rw [regInp, ite_eq_right fun h => hτ ⟨τ ∘ reg, funext fun q => ?_⟩, mul_zero]
    by_cases hq : ∃ i, reg i = q
    · obtain ⟨i, rfl⟩ := hq
      exact hreg.extend_apply _ 0 i
    · refine (Function.extend_apply' _ _ _ hq).trans ?_
      have h1 := congrFun h q
      rw [clr, ite_eq_right hq] at h1
      exact h1.symm
  · have h1 : clr reg (g a) = 0 := funext fun q => by
      rw [clr]
      split_ifs with hq
      · rfl
      · exact Function.extend_apply' _ _ _ hq
    rw [Pi.star_apply, Pi.star_apply, regInp, ite_eq_left h1, hg]

end Reg

/-! ### Operators on other qubits keep the factor at a qubit -/

section Keep

variable {Q : Type} [Fintype Q] [DecidableEq Q] {S : Finset Q}
  {N : Matrix (Q → F2) (Q → F2) ℂ}

/-- An operator of the qubits beside a trivial environment. -/
theorem mulVec_unit (N : Matrix (Q → F2) (Q → F2) ℂ) (v : (Q → F2) → ℂ) (τ : Q → F2) :
    ((Matrix.of fun p p' : (Q → F2) × Unit => N p.1 p'.1) *ᵥ fun p => v p.1) (τ, ()) =
      (N *ᵥ v) τ := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type]

/-- An operator on other qubits keeps the factor `|0⟩`. -/
theorem zeroAt_mulVec (hN : Matrix.IsSupportedOn (X := fun _ : Q => F2) N S) {q : Q} (hq : q ∉ S)
    {v : (Q → F2) → ℂ} (hv : ZeroAt v q) : ZeroAt (N *ᵥ v) q := fun τ hτ => by
  rw [← mulVec_unit]
  exact zeroAtE_mulVec (E := Unit) (fun _ _ => hN) hq (fun _ => hv) () τ hτ

/-- An operator on other qubits keeps the factor `|T⟩`. -/
theorem facT_mulVec (hN : Matrix.IsSupportedOn (X := fun _ : Q => F2) N S) {q : Q} (hq : q ∉ S)
    {v : (Q → F2) → ℂ} (hv : FacT v q) : FacT (N *ᵥ v) q := fun τ => by
  rw [← mulVec_unit, ← mulVec_unit]
  exact facTE_mulVec (E := Unit) (K := Matrix.of fun p p' => N p.1 p'.1) (fun _ _ => hN) hq
    (fun _ => hv) () τ

/-- An operator on the qubits beside a trivial environment, as a Kronecker product. -/
theorem kron_unit_mulVec (N : Matrix (Q → F2) (Q → F2) ℂ) (v : (Q → F2) → ℂ) (τ : Q → F2) :
    (kroneckerMap (· * ·) N (1 : Matrix Unit Unit ℂ) *ᵥ fun p => v p.1) (τ, ()) =
      (N *ᵥ v) τ := by
  simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply]

/-- An ideal preparation leaves its qubit in `|0⟩`. -/
theorem zeroAt_prep (q : Q) (x : F2) (v : (Q → F2) → ℂ) :
    ZeroAt (place1 q (ket0bra x) *ᵥ v) q := fun τ hτ => by
  rw [← kron_unit_mulVec]
  exact zeroAtE_prep (E := Unit) q x 1 (fun p => v p.1) () τ hτ

/-- An ideal preparation of the magic state leaves its qubit in the magic state. -/
theorem facT_inj (q : Q) (x : F2) (v : (Q → F2) → ℂ) :
    FacT (place1 q (ketAbra x) *ᵥ v) q := fun τ => by
  rw [← kron_unit_mulVec, ← kron_unit_mulVec]
  exact facTE_inj (E := Unit) q x 1 (fun p => v p.1) () τ

/-- The operator of an idle location is the identity. -/
theorem gate_idle (q : Q) (m : Q → F2) (o : (QK.idle q).op.O) : (QK.idle q).op.gate m o = 1 := by
  have h0 : phaseM 0 = 1 := by
    ext a b
    by_cases hab : a = b <;> simp [phaseM, Matrix.one_apply, hab]
  change place1 q (phaseM 0) = 1
  rw [h0, place1_one]

end Keep

/-! ### Circuits with an input register -/

section Register

variable {Q κ : Type} [Fintype Q] [DecidableEq Q] [Fintype κ] [DecidableEq κ] {n : ℕ} {Out : Type}

omit [Fintype Q] in
/-- A location, a preparation on the qubits of `R` being replaced by a wait. -/
def unK (R : Finset Q) : QK Q → QK Q
  | .prep q => if q ∈ R then QK.idle q else .prep q
  | a => a

omit [Fintype Q] in
theorem unK_prep (R : Finset Q) (q : Q) :
    unK R (.prep q) = if q ∈ R then QK.idle q else .prep q := rfl

omit [Fintype Q] in
theorem valid_unK (R : Finset Q) {a : QK Q} (h : a.Valid) : (unK R a).Valid := by
  cases a with
  | prep q =>
    rw [unK_prep]
    split_ifs
    · exact QK.valid_phase _ _
    · exact h
  | _ => exact h

omit [Fintype Q] in
theorem isInj_unK (R : Finset Q) (a : QK Q) : (unK R a).IsInj ↔ a.IsInj := by
  cases a with
  | prep q =>
    rw [unK_prep]
    split_ifs <;> exact Iff.rfl
  | _ => exact Iff.rfl

/-- **A circuit with an input register**: the preparations on the register are replaced by waits,
the register starts in the state `φ` and the other qubits in `|0⟩`. -/
noncomputable def QSpec.withRegister (S : QSpec Q n Out) {reg : κ → Q}
    (hreg : Function.Injective reg) (φ : (κ → F2) → ℂ) (hφ : star φ ⬝ᵥ φ = 1) : QSpec Q n Out where
  kind j := unK (univ.image reg) (S.kind j)
  valid j := valid_unK _ (S.valid j)
  input := regInp reg φ
  input_norm := regInp_norm hreg hφ
  read := S.read

/-- **The end of a circuit** from the location `a` on, started in the state `v`. -/
def QSpec.tail (S : QSpec Q n Out) {a b : ℕ} (h : a + (b + 2) = n + 2) (v : (Q → F2) → ℂ)
    (hv : star v ⬝ᵥ v = 1) : QSpec Q b Out where
  kind j := S.kind ⟨a + j, by omega⟩
  valid j := S.valid _
  input := v
  input_norm := hv
  read := S.read

theorem QSpec.steps_drop (S : QSpec Q n Out) {a b : ℕ} (h : a + (b + 2) = n + 2)
    {v : (Q → F2) → ℂ} (hv : star v ⬝ᵥ v = 1) (Φ : Finset (Fin (n + 2)))
    (hΦ : ∀ j ∈ Φ, j.val < a) (oo : ∀ j, (S.kind j).op.O) :
    (S.steps Φ oo).drop a = (S.tail h v hv).steps ∅ fun j => oo ⟨a + j, by omega⟩ := by
  refine List.ext_getElem (by simp [QSpec.steps]; omega) fun i h1 h2 => ?_
  simp only [QSpec.steps, List.length_drop, List.length_map, List.length_finRange] at h1
  have h3 : (⟨a + i, by omega⟩ : Fin (n + 2)) ∉ Φ := fun hj => by
    have := hΦ _ hj
    simp at this
  simp only [QSpec.steps, ← List.ofFn_eq_map, List.getElem_drop, List.getElem_ofFn]
  refine Prod.ext rfl (Prod.ext (propext ⟨fun h' => absurd h' h3, fun h' => ?_⟩) rfl)
  exact absurd h' (Finset.notMem_empty _)

end Register

/-! ### The resets -/

section Resets

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}

/-- The operators of a location that is not faulty have the linear properties of its gates. -/
theorem sp_induction {a : QOp Q (Q → F2)} {F : Prop} (hF : ¬ F) {r : Q → F2} {x : F2}
    {P : Matrix (Q → F2) (Q → F2) ℂ → Prop} (h0 : P 0) (hadd : ∀ M M', P M → P M' → P (M + M'))
    (hsmul : ∀ (c : ℂ) M, P M → P (c • M)) (hg : ∀ o, P (a.gate r o))
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : M ∈ a.sp F r x) : P M := by
  induction hM using Submodule.span_induction with
  | mem M hM =>
    rcases hM with ⟨h, -⟩ | ⟨o, -, rfl⟩
    · exact absurd h hF
    · exact hg o
  | zero => exact h0
  | add M M' _ _ h h' => exact hadd M M' h h'
  | smul c M _ h => exact hsmul c M h

theorem zeroAt_of_mem_sp {F : Prop} (hF : ¬ F) {r : Q → F2} {x : F2} {q : Q}
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : M ∈ (QK.prep q).op.sp F r x) (v : (Q → F2) → ℂ) :
    ZeroAt (M *ᵥ v) q := by
  have hg : ∀ o, ZeroAt ((QK.prep q).op.gate r o *ᵥ v) q := fun o => zeroAt_prep q o v
  refine sp_induction hF (P := fun M => ZeroAt (M *ᵥ v) q) ?_ (fun M M' h h' => ?_)
    (fun c M h => ?_) hg hM
  · rw [zero_mulVec]
    exact fun _ _ => rfl
  · rw [add_mulVec]
    exact zeroAt_add h h'
  · rw [smul_mulVec]
    exact zeroAt_smul h c

theorem facT_of_mem_sp {F : Prop} (hF : ¬ F) {r : Q → F2} {x : F2} {q : Q}
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : M ∈ (QK.inj q).op.sp F r x) (v : (Q → F2) → ℂ) :
    FacT (M *ᵥ v) q := by
  have hg : ∀ o, FacT ((QK.inj q).op.gate r o *ᵥ v) q := fun o => facT_inj q o v
  refine sp_induction hF (P := fun M => FacT (M *ᵥ v) q) ?_ (fun M M' h h' => ?_)
    (fun c M h => ?_) hg hM
  · rw [zero_mulVec]
    exact facT_zero q
  · rw [add_mulVec]
    exact facT_add h h'
  · rw [smul_mulVec]
    exact facT_smul h c

theorem eq_smul_one_of_mem_sp {F : Prop} (hF : ¬ F) {r : Q → F2} {x : F2} {q : Q}
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : M ∈ (QK.idle q).op.sp F r x) :
    ∃ c : ℂ, M = c • (1 : Matrix (Q → F2) (Q → F2) ℂ) :=
  sp_induction hF (P := fun M => ∃ c : ℂ, M = c • (1 : Matrix (Q → F2) (Q → F2) ℂ))
    ⟨0, (zero_smul _ _).symm⟩
    (fun M M' => by rintro ⟨c, rfl⟩ ⟨c', rfl⟩; exact ⟨c + c', (add_smul _ _ _).symm⟩)
    (fun a M => by rintro ⟨c, rfl⟩; exact ⟨a * c, smul_smul _ _ _⟩)
    (fun o => ⟨1, by rw [gate_idle, one_smul]⟩) hM

/-- **The resets of a program with an input register** `R`, with faults at the injections: their
operators commute with the operators on the register, and lead from `|0…0⟩` to vectors with `|0⟩`
on the qubits outside `J` and the magic state on the qubits of `J` whose injections are not
faulty. -/
theorem resets_run (S : QSpec Q n Out) {R J : Finset Q} (hR : ∀ q ∈ R, q ∉ J)
    (hk : ∀ (t : ℕ) (h : t < (univ : Finset Q).toList.length) (h' : t < n + 2),
      S.kind ⟨t, h'⟩ = unK R (resetK J (univ : Finset Q).toList[t]))
    {Φ : Finset (Fin (n + 2))} (hΦ : ∀ j ∈ Φ, ∃ q ∈ J, (j : ℕ) = resetLoc q)
    (oo : ∀ j, (S.kind j).op.O) {X : Matrix (Q → F2) (Q → F2) ℂ}
    (hX : Matrix.IsSupportedOn (X := fun _ : Q => F2) X R) (hn : Fintype.card Q ≤ n + 2)
    (r : Q → F2) : ∀ t ≤ Fintype.card Q, ∀ N ∈ runOps ((S.steps Φ oo).take t) r,
      N * X = X * N ∧ ∀ v₀ : (Q → F2) → ℂ, (∀ q, ZeroAt v₀ q) →
        (∀ q ∉ J, ZeroAt (N *ᵥ v₀) q) ∧
          ∀ q ∈ J, resetLoc q < t → (∀ j ∈ Φ, (j : ℕ) ≠ resetLoc q) → FacT (N *ᵥ v₀) q := by
  have hlen : (univ : Finset Q).toList.length = Fintype.card Q := by simp
  have hsl : (S.steps Φ oo).length = n + 2 := by simp [QSpec.steps]
  intro t
  induction t with
  | zero =>
    intro _ N hN
    rw [List.take_zero, runOps_nil] at hN
    obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
    rw [Algebra.algebraMap_eq_smul_one]
    refine ⟨by rw [smul_mul_assoc, one_mul, mul_smul_comm, mul_one], fun v₀ hv => ⟨fun q _ => ?_,
      fun q _ h => absurd h (Nat.not_lt_zero _)⟩⟩
    rw [smul_mulVec, one_mulVec]
    exact zeroAt_smul (hv q) c
  | succ t ih =>
    intro ht N hN
    have htn : t < n + 2 := by omega
    have htQ : t < (univ : Finset Q).toList.length := by omega
    rw [List.take_succ_eq_append_getElem (by rw [hsl]; exact htn), runOps_append,
      runOps_singleton] at hN
    refine Submodule.mul_induction_on hN (fun M hM N hN => ?_) fun N N' h h' => ?_
    · obtain ⟨h1, h2⟩ := ih (by omega) N hN
      set q₁ := (univ : Finset Q).toList[t] with hq₁
      have hq₁t : resetLoc q₁ = t := resetLoc_getElem htQ
      generalize runMem ((S.steps Φ oo).take t) r = r' at hM
      simp only [QSpec.steps, List.getElem_map, List.getElem_finRange, Fin.cast_mk] at hM
      generalize (S.kind ⟨t, htn⟩).op.bit (oo ⟨t, htn⟩) = x at hM
      rw [hk t htQ htn, ← hq₁] at hM
      have hnf : q₁ ∉ J → ¬ (⟨t, htn⟩ : Fin (n + 2)) ∈ Φ := fun hJ hj => by
        obtain ⟨q, hq, e⟩ := hΦ _ hj
        exact hJ (FProg.resetLoc_injective (hq₁t.trans e) ▸ hq)
      have hlt : ∀ q, q ≠ q₁ → resetLoc q < t + 1 → resetLoc q < t := fun q hq h =>
        lt_of_le_of_ne (Nat.lt_succ_iff.1 h) fun e =>
          hq (FProg.resetLoc_injective (e.trans hq₁t.symm))
      by_cases hr : q₁ ∈ R
      · have e : unK R (resetK J q₁) = QK.idle q₁ := by
          rw [resetK, ite_eq_right (hR _ hr), unK_prep, ite_eq_left hr]
        rw [e] at hM
        obtain ⟨c, rfl⟩ := eq_smul_one_of_mem_sp (hnf (hR _ hr)) hM
        refine ⟨by rw [smul_mul_assoc, one_mul, smul_mul_assoc, h1, mul_smul_comm], fun v₀ hv =>
          ⟨fun q hq => ?_, fun q hq hqt hqf => ?_⟩⟩
        · rw [smul_mul_assoc, one_mul, smul_mulVec]
          exact zeroAt_smul ((h2 v₀ hv).1 q hq) c
        · rw [smul_mul_assoc, one_mul, smul_mulVec]
          exact facT_smul ((h2 v₀ hv).2 q hq (hlt q (fun e => hR _ hr (e ▸ hq)) hqt) hqf) c
      · have hsupp : Matrix.IsSupportedOn (X := fun _ : Q => F2) M {q₁} := by
          have h := QOp.isSupportedOn_of_mem_sp hM
          have e : (unK R (resetK J q₁)).op.supp = {q₁} := by
            unfold resetK
            split_ifs
            · rfl
            · rw [unK_prep, ite_eq_right hr]
              rfl
          rwa [e] at h
        have hne : ∀ q, q ≠ q₁ → q ∉ ({q₁} : Finset Q) := fun q hq h => hq (mem_singleton.1 h)
        refine ⟨by rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          hsupp.commute_of_disjoint hX (disjoint_singleton_left.2 hr)], fun v₀ hv =>
          ⟨fun q hq => ?_, fun q hq hqt hqf => ?_⟩⟩
        · rw [← mulVec_mulVec]
          by_cases e : q = q₁
          · subst e
            rw [resetK, ite_eq_right hq, unK_prep, ite_eq_right hr] at hM
            exact zeroAt_of_mem_sp (hnf hq) hM _
          · exact zeroAt_mulVec hsupp (hne q e) ((h2 v₀ hv).1 q hq)
        · rw [← mulVec_mulVec]
          by_cases e : q = q₁
          · subst e
            rw [resetK, ite_eq_left hq] at hM
            exact facT_of_mem_sp (fun hj => hqf _ hj hq₁t.symm) hM _
          · exact facT_mulVec hsupp (hne q e) ((h2 v₀ hv).2 q hq (hlt q e hqt) hqf)
    · refine ⟨by rw [Matrix.add_mul, h.1, h'.1, Matrix.mul_add], fun v₀ hv =>
        ⟨fun q hq => ?_, fun q hq hqt hqf => ?_⟩⟩
      · rw [add_mulVec]
        exact zeroAt_add ((h.2 v₀ hv).1 q hq) ((h'.2 v₀ hv).1 q hq)
      · rw [add_mulVec]
        exact facT_add ((h.2 v₀ hv).2 q hq hqt hqf) ((h'.2 v₀ hv).2 q hq hqt hqf)

end Resets

namespace FProg

open CSSTower HTower STower MTower

/-! ### Preparations replaced by waits -/

section Unprep

/-- A location of a circuit, a preparation on the qubits of `R` being replaced by a wait. -/
def unOp {Q : Type} [DecidableEq Q] (R : Finset Q) : Op Q → Op Q
  | .prep q => if q ∈ R then .wait q else .prep q
  | op => op

theorem unOp_prep {Q : Type} [DecidableEq Q] (R : Finset Q) (q : Q) :
    unOp R (.prep q) = if q ∈ R then .wait q else .prep q := rfl

variable {O : Type} (B : FCircuit O) (R : Finset B.C.Q)

/-- **The circuit without its preparations on the qubits of `R`**: they are replaced by waits. -/
abbrev unprep : FCircuit O where
  C :=
    { B.C with
      prog := B.C.prog.map fun x => (x.1, unOp R x.2)
      nodup := by
        rw [List.map_map]
        exact B.C.nodup
      complete := fun l => by
        rw [List.map_map]
        exact B.C.complete l }
  had := B.had
  ph := B.ph
  rk := B.rk
  causal :=
    { sorted := List.pairwise_map.2 B.causal.sorted
      flags := B.causal.flags }

/-- The circuit without some preparations is covered by the translation. -/
theorem plain_unprep (hB : Plain B) : Plain (unprep B R) :=
  ⟨hB.basis, hB.had, hB.excl⟩

/-- The record of a branch does not depend on the preparations. -/
theorem qrec_unprep (m : B.C.L → Bool) :
    qrec B.C.basis 0 (unprep B R).C.prog m = qrec B.C.basis 0 B.C.prog m := by
  unfold qrec
  rw [List.foldl_map]
  congr 1
  funext r x
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    simp only [unOp_prep]
    split_ifs <;> rfl
  | _ => rfl

/-- The locations of the memory model of the circuit without its preparations on `R`. -/
theorem bodyKs_unprep (hf : ∀ x ∈ B.C.prog, ∀ q ∈ R, x.2 = .prep q → ∀ κ,
    B.had κ x.1 = false ∧ B.ph κ x.1 = false) :
    bodyKs (unprep B R) = (bodyKs B).map (unK (R.map ⟨Sum.inl, Sum.inl_injective⟩)) := by
  unfold bodyKs
  rw [List.map_flatMap, List.flatMap_map]
  refine List.flatMap_congr fun x hx => ?_
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q =>
    have hm : (Sum.inl q : UQ B) ∈ R.map ⟨Sum.inl, Sum.inl_injective⟩ ↔ q ∈ R := by simp
    by_cases hq : q ∈ R
    · have h := hf _ hx q hq rfl
      have h1 : B.had (fun _ => false) l = false := (h _).1
      have h2 : ∀ κ, B.ph κ l = false := fun κ => (h κ).2
      simp only [trOp, unOp_prep, hq, ↓reduceIte, List.map_cons, List.map_nil, unK_prep, hm, h1,
        h2, Bool.false_eq_true]
      rfl
    · simp only [trOp, unOp_prep, hq, ↓reduceIte, List.map_cons, List.map_nil, unK_prep, hm]
  | cnot a b h => rfl
  | meas q => rfl
  | wait q =>
    simp only [trOp, unOp]
    split_ifs <;> rfl

end Unprep

end FProg

end MemTower

end HilbertMB
