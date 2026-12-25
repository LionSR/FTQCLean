/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.InputRegister

/-!
# The fault runs of a program with an input register

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 13.3-13.5 with
Section 15.8.3. The fault runs of a program with an input register, for faults at the injections of
raw magic states, end in the final states of the branches of the circuit on the vectors `φ ⊗ w`,
`φ` the state of the register, `w` with the magic state on the qubits of the injections that are not
faulty and `|0⟩` on the qubits that are prepared.

## Main statements

* `FProg.confined_body`: the final states of the body of a program.
* `FProg.runsIn_withRegister`: **the final states of the fault runs of a program with an input
  register.**
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode DistillTower QDistill

namespace FProg

open CSSTower HTower STower MTower

/-! ### The body of the program -/

section Body

variable {O Out : Type}

/-- **The final states of the body of a program without faults**, on a vector of the qubits of the
circuit, lie in the subspaces that contain the final states of all branches of the circuit. -/
theorem confined_body (B : FCircuit O) (hB : Plain B) {b : ℕ} (S : QSpec (UQ B) b Out)
    (hk : ∀ j : Fin (b + 2), S.kind j = kindOfList (.inr none) (bodyKs B) j)
    (hb : (bodyKs B).length ≤ b + 2) {ψ : (B.C.Q → F2) → ℂ} (hS : S.input = liftQ B ψ)
    {E : (UQ B → F2) → Submodule ℂ ((UQ B → F2) → ℂ)}
    (h : ∀ m, liftR B (cfgOf B (qrec B.C.basis 0 B.C.prog m)) (consK B m *ᵥ ψ) ∈
      E (memOf B (qrec B.C.basis 0 B.C.prog m))) : S.Confined ∅ E := by
  intro r m
  set R := r.real.toViewRealization.toRealization with hR
  refine col_mem_of_partialTraceRight (R.posSemidef_state _ m) fun y => ?_
  have hm : partialTraceRight (R.state (b + 2) m) =
      runK (bodyKs B) (Pi.single 0 (MagicTwirl.ketBra (liftQ B ψ))) m := by
    have h1 := CMCircuit.Realization.ptr_state_of_empty R (b + 2) m
    change ∑ mr ∈ univ.filter (fun mr : UQ B → F2 => mr = m),
        partialTraceRight (R.state (b + 2) mr) =
      (CKFam.chain S.circuit.idealN 0 (b + 2)).step
        (Pi.single 0 (MagicTwirl.ketBra S.input)) m at h1
    simp only [filter_eq', mem_univ, ite_true, sum_singleton] at h1
    rw [h1, hS]
    refine congrFun (step_chain_eq_runK (.inr none) _ _ 0 _ _ (fun i => ?_) hb) m
    unfold CMCircuit.idealN
    split_ifs with hi
    · have h2 : S.kind ⟨0 + i, hi⟩ = (bodyKs B).getD i (QK.idle (.inr none)) :=
        (hk ⟨0 + i, hi⟩).trans (congrArg (kindOfList _ _) (Nat.zero_add i))
      rw [← h2]
      rfl
    · rw [List.getD_eq_default _ _ (by omega), QK.ck_idle]
  have hcol : (fun x => partialTraceRight (R.state (b + 2) m) x y) =
      ∑ m' ∈ branches B B.C.prog, fun x => brTerm B ψ B.C.prog m' m x y := by
    rw [hm, bodyKs, runK_prefix B hB ψ B.C.prog [] (List.append_nil _).symm, Finset.sum_apply]
    funext x
    rw [Matrix.sum_apply, Finset.sum_apply]
  refine hcol ▸ Submodule.sum_mem _ fun m' _ => ?_
  unfold brTerm
  by_cases e : m = memOf B (qrec B.C.basis 0 B.C.prog m')
  · subst e
    rw [Pi.single_eq_same]
    have h1 := (E _).smul_mem (star (liftR B (cfgOf B (qrec B.C.basis 0 B.C.prog m'))
      (brKP B B.C.prog m' *ᵥ ψ) y)) (h m')
    refine Set.mem_of_eq_of_mem (funext fun x => ?_) h1
    exact mul_comm _ _
  · rw [Pi.single_eq_of_ne e]
    exact (E m).zero_mem

end Body

/-! ### The runs of the program -/

section Runs

variable {O Out κ : Type} [Fintype κ] [DecidableEq κ]

/-- The operator that prepares `φ` on a vector of the qubits of the circuit. -/
theorem regM_mulVec_liftQ (B : FCircuit O) (reg : κ → B.C.Q) (φ : (κ → F2) → ℂ)
    (ψ : (B.C.Q → F2) → ℂ) : regM (fun i => (Sum.inl (reg i) : UQ B)) φ *ᵥ liftQ B ψ =
      liftQ B (regM reg φ *ᵥ ψ) := by
  funext τ
  have h1 : clr (fun i => (Sum.inl (reg i) : UQ B)) τ ∘ Sum.inr = τ ∘ Sum.inr := by
    funext q
    simp [clr]
  have h2 : clr (fun i => (Sum.inl (reg i) : UQ B)) τ ∘ Sum.inl = clr reg (τ ∘ Sum.inl) := by
    funext q
    simp [clr]
  rw [regM_mulVec, liftQ, liftQ, h1, h2, regM_mulVec, mul_ite, mul_zero]
  rfl

/-- **The final states of the fault runs of a program with an input register** (Gottesman,
Sections 13.3-13.5 with Section 15.8.3), for faults at the injections: they lie in the subspaces
that contain the final states of all branches of the circuit without its preparations on the
register, on the states `φ` of the register times vectors with `|0⟩` on the other qubits outside
`J` and the magic state on the qubits of `J` whose injections are not faulty. -/
theorem runsIn_withRegister (B : FCircuit O) (hB : Plain B) (J : Finset B.C.Q) {reg : κ → B.C.Q}
    (hreg : Function.Injective reg) (hJ : ∀ i, reg i ∉ J)
    (hf : ∀ x ∈ B.C.prog, ∀ q ∈ univ.image reg, x.2 = .prep q → ∀ κ,
      B.had κ x.1 = false ∧ B.ph κ x.1 = false)
    (read : (UQ B → F2) → (UQ B → F2) → Out) {φ : (κ → F2) → ℂ} (hφ : star φ ⬝ᵥ φ = 1)
    {Φ : Finset (Fin ((progKs B J).length + 2))}
    (hΦ : ∀ j ∈ Φ, ∃ q ∈ J, (j : ℕ) = resetLoc (Sum.inl q : UQ B))
    {E : (UQ B → F2) → Submodule ℂ ((UQ B → F2) → ℂ)}
    (h : ∀ ψ : (B.C.Q → F2) → ℂ, (∀ q ∉ J, ZeroAt ψ q) →
      (∀ q ∈ J, (∀ j ∈ Φ, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B)) → FacT ψ q) →
      ∀ m, liftR B (cfgOf B (qrec B.C.basis 0 B.C.prog m))
        (consK (unprep B (univ.image reg)) m *ᵥ (regM reg φ *ᵥ ψ)) ∈
          E (memOf B (qrec B.C.basis 0 B.C.prog m))) :
    ((QSpec.ofList (.inr none) (progKs B J) (valid_progKs B J) read).withRegister
      (reg := fun i => (Sum.inl (reg i) : UQ B)) (Sum.inl_injective.comp hreg) φ hφ).RunsIn
        Φ E := by
  set S := (QSpec.ofList (.inr none) (progKs B J) (valid_progKs B J) read).withRegister
    (reg := fun i => (Sum.inl (reg i) : UQ B)) (Sum.inl_injective.comp hreg) φ hφ with hS
  intro oo N hN
  set J' : Finset (UQ B) := J.map ⟨Sum.inl, Sum.inl_injective⟩ with hJ'
  set R' : Finset (UQ B) := univ.image fun i => (Sum.inl (reg i) : UQ B) with hR'
  have hRR : R' = (univ.image reg).map ⟨Sum.inl, Sum.inl_injective⟩ := by
    ext q
    simp [hR']
  have hlen : (univ : Finset (UQ B)).toList.length = Fintype.card (UQ B) := by simp
  have hpl : (progKs B J).length = Fintype.card (UQ B) + (bodyKs B).length := by
    rw [progKs, List.length_append, length_resetKs]
  have hab : Fintype.card (UQ B) + ((bodyKs B).length + 2) = (progKs B J).length + 2 := by omega
  have hΦ' : ∀ j ∈ Φ, ∃ q ∈ J', (j : ℕ) = resetLoc q := fun j hj => by
    obtain ⟨q, hq, e⟩ := hΦ j hj
    exact ⟨_, mem_map_of_mem _ hq, e⟩
  have hdis : ∀ q ∈ R', q ∉ J' := fun q hq hq' => by
    obtain ⟨i, -, rfl⟩ := mem_image.1 hq
    obtain ⟨q, hq, e⟩ := mem_map.1 hq'
    exact hJ i (Sum.inl_injective e ▸ hq)
  have hkR : ∀ (t : ℕ) (h : t < (univ : Finset (UQ B)).toList.length)
      (h' : t < (progKs B J).length + 2),
      S.kind ⟨t, h'⟩ = unK R' (resetK J' (univ : Finset (UQ B)).toList[t]) := fun t h h' =>
    congrArg (unK R') (kindOfList_resetKs _ J' (bodyKs B) h)
  have hkB : ∀ j : Fin ((bodyKs B).length + 2), S.kind ⟨Fintype.card (UQ B) + j,
      lt_of_lt_of_eq (Nat.add_lt_add_left j.isLt _) hab⟩ =
      kindOfList (.inr none) (bodyKs (unprep B (univ.image reg))) j := fun j => by
    have h1 : (kindOfList (.inr none) (progKs B J) (Fintype.card (UQ B) + j) : QK (UQ B)) =
        kindOfList (.inr none) (bodyKs B) j := by
      unfold kindOfList
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, progKs,
        List.getElem?_append_right (by rw [length_resetKs]; exact Nat.le_add_right _ _),
        length_resetKs, Nat.add_sub_cancel_left]
    change unK R' (kindOfList (.inr none) (progKs B J) (Fintype.card (UQ B) + j)) = _
    rw [h1, bodyKs_unprep B _ hf, ← hRR]
    exact (List.getD_map (bodyKs B) (QK.idle (.inr none)) (unK R')).symm
  have hmem : runMem ((S.steps Φ oo).take (Fintype.card (UQ B))) 0 = 0 := by
    refine runMem_of_noMeas (fun s hs => ?_) 0
    obtain ⟨t, ht, rfl⟩ := List.mem_take_iff_getElem.1 hs
    simp only [QSpec.steps, List.length_map, List.length_finRange, lt_min_iff] at ht
    simp only [QSpec.steps, ← List.ofFn_eq_map, List.getElem_ofFn]
    rw [hkR t (ht.1.trans_eq hlen.symm) ht.2]
    unfold resetK
    split_ifs
    · trivial
    · rw [unK_prep]
      split_ifs <;> trivial
  rw [← List.take_append_drop (Fintype.card (UQ B)) (S.steps Φ oo), runOps_append, hmem] at hN
  rw [← List.take_append_drop (Fintype.card (UQ B)) (S.steps Φ oo), runMem_append, hmem]
  refine Submodule.mul_induction_on hN (fun N₂ hN₂ N₁ hN₁ => ?_) fun N N' h h' => by
    rw [add_mulVec]
    exact Submodule.add_mem _ h h'
  have hz0 : ∀ q : UQ B, ZeroAt (Pi.single 0 1 : (UQ B → F2) → ℂ) q := fun q τ hτ =>
    Pi.single_eq_of_ne (fun e => hτ (congrFun e q)) _
  obtain ⟨hc, hv⟩ := resets_run S hdis hkR hΦ' oo
    (isSupportedOn_regM (fun i => (Sum.inl (reg i) : UQ B)) φ) (by omega) 0 _ le_rfl N₁ hN₁
  obtain ⟨hz, hT⟩ := hv _ hz0
  set v₀ : (UQ B → F2) → ℂ := N₁ *ᵥ Pi.single 0 1 with hv₀
  let ψ : (B.C.Q → F2) → ℂ := fun σ => v₀ (Sum.elim σ 0)
  have hlift : v₀ = liftQ B ψ := by
    funext τ
    simp only [liftQ, ψ]
    split_ifs with h
    · congr 1
      funext x
      cases x with
      | inl a => rfl
      | inr b => exact congrFun h b
    · obtain ⟨b, hb⟩ : ∃ b, τ (Sum.inr b) ≠ 0 := by
        by_contra hc
        push Not at hc
        exact h (funext hc)
      exact hz (Sum.inr b) (by simp [hJ']) τ hb
  have hψz : ∀ q ∉ J, ZeroAt ψ q := fun q hq τ hτ =>
    hz (Sum.inl q) (by simpa [hJ'] using hq) _ hτ
  have hψT : ∀ q ∈ J, (∀ j ∈ Φ, (j : ℕ) ≠ resetLoc (Sum.inl q : UQ B)) → FacT ψ q :=
    fun q hq hnf τ => by
      have h := hT (Sum.inl q) (Finset.mem_map_of_mem _ hq) (resetLoc_lt _) hnf (Sum.elim τ 0)
      simpa only [ψ, Sum.update_elim_inl] using h
  have hin : (N₂ * N₁) *ᵥ S.input = N₂ *ᵥ liftQ B (regM reg φ *ᵥ ψ) := by
    change (N₂ * N₁) *ᵥ regInp _ φ = _
    rw [regInp_eq, ← mulVec_mulVec, mulVec_mulVec _ N₁, hc, ← mulVec_mulVec, ← hv₀, hlift,
      regM_mulVec_liftQ]
  rw [hin]
  by_cases h0 : regM reg φ *ᵥ ψ = 0
  · have e : liftQ B (0 : (B.C.Q → F2) → ℂ) = 0 := funext fun τ => ite_self _
    rw [h0, e, mulVec_zero]
    exact Submodule.zero_mem _
  have h0' : liftQ B (regM reg φ *ᵥ ψ) ≠ 0 := fun e => h0 (funext fun σ => by
    have := congrFun e (Sum.elim σ 0)
    rwa [liftQ, ite_eq_left (by rfl)] at this)
  obtain ⟨c, v, hv1, hcv, hc0⟩ := Kit.exists_smul_eq_of_ne_zero h0'
  have hvL : v = liftQ B (c⁻¹ • (regM reg φ *ᵥ ψ)) := by
    have h1 : v = c⁻¹ • liftQ B (regM reg φ *ᵥ ψ) := by
      rw [hcv, smul_smul, inv_mul_cancel₀ hc0, one_smul]
    rw [h1]
    funext τ
    simp [liftQ]
  have hconf := confined_body (unprep B (univ.image reg)) (plain_unprep B _ hB)
    (S.tail hab v hv1) hkB (by rw [bodyKs_unprep B _ hf, List.length_map]; omega)
    (ψ := c⁻¹ • (regM reg φ *ᵥ ψ)) hvL (E := E) fun m => by
      have h1 := (E (memOf B (qrec B.C.basis 0 B.C.prog m))).smul_mem c⁻¹ (h ψ hψz hψT m)
      rw [mulVec_smul]
      change liftR B (cfgOf B (qrec B.C.basis 0 (unprep B (univ.image reg)).C.prog m)) _ ∈
        E (memOf B (qrec B.C.basis 0 (unprep B (univ.image reg)).C.prog m))
      rw [qrec_unprep]
      refine Set.mem_of_eq_of_mem (funext fun τ => ?_) h1
      simp [liftR]
  rw [hcv, mulVec_smul]
  refine Submodule.smul_mem _ _ ?_
  rw [S.steps_drop hab hv1 Φ (fun j hj => by
    obtain ⟨q, -, e⟩ := hΦ j hj
    rw [e]
    exact resetLoc_lt _) oo] at hN₂ ⊢
  exact hconf.runsIn _ N₂ hN₂

end Runs

end FProg

end MemTower

end HilbertMB
