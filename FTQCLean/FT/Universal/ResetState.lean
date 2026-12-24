/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.ViewClass
import FTQCLean.FT.Universal.Program

/-!
# The state after the resets of a program

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.5 (the raw magic
states are prepared by physical locations; a faulty preparation leaves its qubit in any state,
possibly entangled with the environment) and Definition 10.2.

A program that begins with a reset of every qubit is run by a realization whose locations act on
the registers of their qubits and on one environment, shared by all the locations; block-local
faults are a case. After the resets the memory is still `0` and the reduced state of the register
is a mixture of vectors which, at every qubit whose reset is not faulty, are `|0⟩` (after a
preparation) or `|A⟩` (after a preparation of the magic state) times a vector of the other
qubits, whatever the faults at the other resets do.

## Main statements

* `HilbertMB.MemTower.zeroAtE_mulVec`, `facTE_mulVec`: an operator on the registers of other qubits
  and the environment keeps the factor at a qubit.
* `zeroAtE_prep`, `facTE_inj`: an ideal reset produces the factor.
* `exists_resetState_shared`, `exists_resetState`: the reduced state after the resets.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

variable {Q : Type} [Fintype Q] [DecidableEq Q] {E : Type} [Fintype E]

/-- The qubit `q` of a vector of the register and the environment is in `|0⟩`, whatever the
state of the environment. -/
def ZeroAtE (Φ : (Q → F2) × E → ℂ) (q : Q) : Prop :=
  ∀ e, DistillTower.ZeroAt (fun τ => Φ (τ, e)) q

/-- The qubit `q` of a vector of the register and the environment is in the magic state,
whatever the state of the environment. -/
def FacTE (Φ : (Q → F2) × E → ℂ) (q : Q) : Prop :=
  ∀ e, DistillTower.FacT (fun τ => Φ (τ, e)) q

omit [Fintype Q] in
/-- The entries of an operator on the registers of `S` do not depend on a common value at a qubit
outside `S`. -/
theorem isSupportedOn_apply_update {K : Matrix (Q → F2) (Q → F2) ℂ} {S : Finset Q}
    (hK : Matrix.IsSupportedOn (X := fun _ : Q => F2) K S) {q : Q} (hq : q ∉ S) (τ τ' : Q → F2)
    (a b : F2) :
    K (Function.update τ q a) (Function.update τ' q a) =
      K (Function.update τ q b) (Function.update τ' q b) := by
  have hS : ∀ v ∈ S, v ≠ q := fun v hv h => hq (h ▸ hv)
  refine Matrix.IsSupportedOn.apply_eq (X := fun _ : Q => F2) hK (fun v hv => ?_) (fun v hv => ?_)
    (fun v _ => ?_)
  · simp [Function.update_of_ne (hS v hv)]
  · simp [Function.update_of_ne (hS v hv)]
  · by_cases hv : v = q
    · subst hv; simp
    · simp [Function.update_of_ne hv]

/-- An operator on the registers of other qubits and the environment keeps the qubit `q` in
`|0⟩`. -/
theorem zeroAtE_mulVec {K : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ} {S : Finset Q}
    (hK : ∀ u u', Matrix.IsSupportedOn (X := fun _ : Q => F2) (fun σ τ => K (σ, u) (τ, u')) S)
    {q : Q} (hq : q ∉ S) {Φ : (Q → F2) × E → ℂ} (h : ZeroAtE Φ q) : ZeroAtE (K *ᵥ Φ) q := by
  intro e τ hτ
  simp only [mulVec, dotProduct]
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨τ', e'⟩ := p
  by_cases h' : τ' q = 0
  · rw [show K (τ, e) (τ', e') = 0 from (hK e e').apply_eq_zero hq (by rwa [h']), zero_mul]
  · rw [show Φ (τ', e') = 0 from h e' τ' h', mul_zero]

/-- An operator on the registers of other qubits and the environment keeps the qubit `q` in the
magic state. -/
theorem facTE_mulVec {K : Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ} {S : Finset Q}
    (hK : ∀ u u', Matrix.IsSupportedOn (X := fun _ : Q => F2) (fun σ τ => K (σ, u) (τ, u')) S)
    {q : Q} (hq : q ∉ S) {Φ : (Q → F2) × E → ℂ} (h : FacTE Φ q) : FacTE (K *ᵥ Φ) q := by
  intro e τ
  let f : (Q → F2) ≃ (Q → F2) := Function.Involutive.toPerm
    (fun τ' => Function.update τ' q (τ' q + 1)) fun τ' => by
      funext v
      by_cases hv : v = q
      · subst hv
        simp only [Function.update_self]
        rw [add_assoc, show (1 : F2) + 1 = 0 by decide, add_zero]
      · simp [Function.update_of_ne hv]
  simp only [mulVec, dotProduct, Finset.sum_mul]
  rw [← (f.prodCongr (Equiv.refl _)).sum_comp]
  refine Finset.sum_congr rfl fun p _ => ?_
  obtain ⟨τ', e'⟩ := p
  simp only [Equiv.prodCongr_apply, Equiv.coe_refl, Prod.map_apply, id_eq]
  change K _ (Function.update τ' q (τ' q + 1), e') * Φ (Function.update τ' q (τ' q + 1), e') *
    _ = _
  rcases F2.eq_zero_or_eq_one (τ' q) with h0 | h0
  · have hτ' : τ' = Function.update τ' q 0 := by rw [← h0]; simp
    rw [h0, zero_add]
    conv_rhs => rw [hτ']
    rw [mul_assoc, h e' τ', ← mul_assoc, show K (Function.update τ q 1, e)
      (Function.update τ' q 1, e') = _ from isSupportedOn_apply_update (hK e e') hq τ τ' 1 0,
      mul_assoc]
  · have h1 : (1 : F2) + 1 = 0 := by decide
    have h2 : ∀ σ σ' : Q → F2, σ q ≠ σ' q → K (σ, e) (σ', e') = 0 := fun σ σ' hne =>
      (hK e e').apply_eq_zero hq hne
    rw [h0, h1, h2 _ _ (by simp), h2 _ τ' (by simp [h0])]
    ring

/-- An ideal preparation of `|0⟩` leaves its qubit in `|0⟩`, on every vector. -/
theorem zeroAtE_prep (q : Q) (x : F2) (A : Matrix E E ℂ)
    (Φ : (Q → F2) × E → ℂ) :
    ZeroAtE ((place1 q (ket0bra x) ⊗ₖ A) *ᵥ Φ) q := by
  intro e τ hτ
  refine Finset.sum_eq_zero fun p _ => ?_
  obtain ⟨τ', e'⟩ := p
  simp [kroneckerMap_apply, CompiledEC.place1_apply, ket0bra, hτ]

/-- An ideal preparation of the magic state leaves its qubit in the magic state, on every
vector. -/
theorem facTE_inj (q : Q) (x : F2) (A : Matrix E E ℂ)
    (Φ : (Q → F2) × E → ℂ) :
    FacTE ((place1 q (ketAbra x) ⊗ₖ A) *ᵥ Φ) q := by
  intro e τ
  have key : ∀ c, ((place1 q (ketAbra x) ⊗ₖ A) *ᵥ Φ) (Function.update τ q c, e) =
      magicAmp c * ∑ p : (Q → F2) × E,
        (if (∀ c', c' ≠ q → τ c' = p.1 c') ∧ p.1 q = x then A e p.2 * Φ p else 0) := by
    intro c
    simp only [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [kroneckerMap_apply, CompiledEC.place1_apply]
    have : (∀ c', c' ≠ q → Function.update τ q c c' = p.1 c') ↔ ∀ c', c' ≠ q → τ c' = p.1 c' :=
      forall_congr' fun c' => imp_congr_right fun hc => by rw [Function.update_of_ne hc]
    simp only [this, Function.update_self, ketAbra, of_apply]
    split_ifs <;> simp_all [mul_assoc]
  beta_reduce
  rw [key, key, mul_right_comm, mul_right_comm (magicAmp 0)]
  congr 1
  simp only [magicAmp, GateTeleportation.magicStateT_apply]
  simp only [one_ne_zero, ↓reduceIte]
  have h0 : (ZMod.val (0 : F2)) = 0 := rfl
  have h1 : (ZMod.val (1 : F2)) = 1 := rfl
  have he : Complex.exp (Real.pi / 4 * Complex.I) * Complex.exp (-1 * (Real.pi / 8 : ℝ) * Complex.I)
      = Complex.exp (1 * (Real.pi / 8 : ℝ) * Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [h0, h1]
  norm_num at he ⊢
  linear_combination ((↑√2 : ℂ)⁻¹) ^ 2 * he


omit [Fintype Q] in
/-- The qubits of a reset. -/
theorem supp_resetK (J : Finset Q) (q : Q) : (resetK J q).supp = {q} := by
  unfold resetK
  split_ifs <;> rfl

omit [Fintype Q] in
/-- A preparation or an injection does not write the memory. -/
theorem upd_op_of_reset {a : QK Q} (h : ∃ q, a = .prep q ∨ a = .inj q) (m : Q → F2)
    (o : a.op.O) : a.op.upd m o = m := by
  obtain ⟨q, rfl | rfl⟩ := h <;> rfl

omit [Fintype Q] in
/-- A reset is a preparation or an injection. -/
theorem resetK_eq (J : Finset Q) (q : Q) : ∃ q', resetK J q = .prep q' ∨ resetK J q = .inj q' :=
  ⟨q, by unfold resetK; split_ifs <;> simp⟩

/-- The location at the position `t` of a list beginning with the resets. -/
theorem kindOfList_resetKs (q₀ : Q) (J : Finset Q) (body : List (QK Q)) {t : ℕ}
    (ht : t < (Finset.univ : Finset Q).toList.length) :
    kindOfList q₀ (resetKs J ++ body) t = resetK J ((Finset.univ : Finset Q).toList[t]) := by
  have h1 : t < (resetKs J).length := by simpa [resetKs] using ht
  unfold kindOfList
  rw [List.getD_eq_getElem _ _ (by simp only [List.length_append]; omega),
    List.getElem_append_left h1]
  simp [resetKs]

/-- The position of the reset of the qubit at the position `t`. -/
theorem resetLoc_getElem {t : ℕ} (ht : t < (Finset.univ : Finset Q).toList.length) :
    resetLoc ((Finset.univ : Finset Q).toList[t]) = t :=
  (Finset.nodup_toList _).idxOf_getElem t ht

/-- The qubit at the position of its reset. -/
theorem getElem_resetLoc (q : Q) :
    (Finset.univ : Finset Q).toList[resetLoc q]'(by simpa using resetLoc_lt q) = q :=
  List.getElem_idxOf _

/-- An ideal preparation of `|0⟩`, read as a location of a list. -/
theorem zeroAtE_gate_prep {a : QK Q} {q : Q} (h : a = .prep q) (m : Q → F2) (o : a.op.O)
    (A : Matrix E E ℂ) (Φ : (Q → F2) × E → ℂ) :
    ZeroAtE ((a.op.gate m o ⊗ₖ A) *ᵥ Φ) q := by
  subst h
  exact zeroAtE_prep q o A Φ

/-- An ideal preparation of the magic state, read as a location of a list. -/
theorem facTE_gate_inj {a : QK Q} {q : Q} (h : a = .inj q) (m : Q → F2) (o : a.op.O)
    (A : Matrix E E ℂ) (Φ : (Q → F2) × E → ℂ) :
    FacTE ((a.op.gate m o ⊗ₖ A) *ᵥ Φ) q := by
  subst h
  exact facTE_inj q o A Φ

/-- The conjugation of the projector onto `v` by `M` is the projector onto `M v`. -/
theorem mul_vecMulVec_star_mul_conjTranspose {X : Type} [Fintype X] (M : Matrix X X ℂ)
    (v : X → ℂ) :
    M * vecMulVec v (star v) * Mᴴ = vecMulVec (M *ᵥ v) (star (M *ᵥ v)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

variable {Out : Type}

/-- **The reduced state after the resets** (Gottesman, Section 13.5): for a realization
of a program beginning with a reset of every qubit whose faulty locations `j` act on the qubits of
the sets `S j` and on one environment shared by all of them, after the resets the memory is `0` and
the reduced state of the register is a mixture of vectors `ψ k` of total weight `1`; at every qubit
whose reset is not faulty and on which no faulty reset acts, every `ψ k` has the factor `|0⟩` (reset
by a preparation) or the magic state (reset by an injection). -/
theorem exists_resetState_shared (q₀ : Q) (J : Finset Q) (body : List (QK Q))
    (hv : ∀ a ∈ resetKs J ++ body, a.Valid) (read : (Q → F2) → (Q → F2) → Out)
    [DecidableEq E] {F : Finset (Fin ((resetKs J ++ body).length + 2))}
    (r : (QSpec.ofList q₀ (resetKs J ++ body) hv read).circuit.ViewRealization E F)
    {S : Fin ((resetKs J ++ body).length + 2) → Finset Q}
    (hr : ∀ j ∈ F, ∀ m k, ∀ u u' : E, Matrix.IsSupportedOn (X := fun _ : Q => F2) (fun σ τ =>
      r.op j ((QSpec.ofList q₀ (resetKs J ++ body) hv read).circuit.gate j m) k (σ, u) (τ, u'))
        (S j)) :
    ∃ (n : ℕ) (ψ : Fin n → (Q → F2) → ℂ),
      (fun m : Q → F2 => partialTraceRight
        (r.toRealization.state (Fintype.card Q) m)) =
        (Pi.single (0 : Q → F2) (∑ k, vecMulVec (ψ k) (star (ψ k))) :
          (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      ∀ q, (∀ j ∈ F, (j : ℕ) ≠ resetLoc q) → (∀ j ∈ F, (j : ℕ) < Fintype.card Q → q ∉ S j) →
        (q ∉ J → ∀ k, DistillTower.ZeroAt (ψ k) q) ∧
        (q ∈ J → ∀ k, DistillTower.FacT (ψ k) q) := by
  let A := QSpec.ofList q₀ (resetKs J ++ body) hv read
  set R := r.toRealization with hR
  have hlen : (Finset.univ : Finset Q).toList.length = Fintype.card Q := by simp
  have inv : ∀ t ≤ Fintype.card Q, ∃ (ι : Type) (_ : Fintype ι)
      (Φ : ι → (Q → F2) × E → ℂ),
      (∀ m : Q → F2, R.state t m =
        (Pi.single (0 : Q → F2) (∑ i, vecMulVec (Φ i) (star (Φ i))) :
          (Q → F2) → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ) m) ∧
      ∀ q, resetLoc q < t → (∀ j ∈ F, (j : ℕ) ≠ resetLoc q) →
        (∀ j ∈ F, (j : ℕ) < Fintype.card Q → q ∉ S j) →
        (q ∉ J → ∀ i, ZeroAtE (Φ i) q) ∧ (q ∈ J → ∀ i, FacTE (Φ i) q) := by
    intro t ht
    induction t with
    | zero =>
      obtain ⟨k, v, hvenv⟩ := Matrix.posSemidef_iff_eq_sum_vecMulVec.mp r.env_psd
      refine ⟨Fin k, inferInstance,
        fun a p => (Pi.single (0 : Q → F2) 1 : (Q → F2) → ℂ) p.1 * v a p.2, fun m => ?_,
        fun q hq => absurd hq (Nat.not_lt_zero _)⟩
      change ((CKFam.one : CKFam _ R.Mr).step _ m) = _
      rw [CKFam.step_one]
      change (Pi.single (0 : Q → F2) (A.circuit.inState ⊗ₖ r.env) :
        (Q → F2) → Matrix _ _ ℂ) m = _
      rcases eq_or_ne m 0 with rfl | hm
      · rw [Pi.single_eq_same, Pi.single_eq_same]
        ext ⟨τ, e⟩ ⟨τ', e'⟩
        simp only [CMCircuit.inState, hvenv, kroneckerMap_apply, vecMulVec_apply, Matrix.sum_apply,
          Finset.mul_sum, Pi.star_apply, star_mul']
        refine Finset.sum_congr rfl fun a _ => ?_
        change (Pi.single 0 1 : (Q → F2) → ℂ) τ *
          star ((Pi.single 0 1 : (Q → F2) → ℂ) τ') * _ = _
        ring
      · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm]
    | succ t ih =>
      obtain ⟨ι, _, Φ, hst, hP⟩ := ih (Nat.le_of_succ_le ht)
      have htQ : t < (Finset.univ : Finset Q).toList.length := by rw [hlen]; omega
      have hlt : t < (resetKs J ++ body).length + 2 := by
        simp only [List.length_append, length_resetKs]; omega
      set j : Fin ((resetKs J ++ body).length + 2) := ⟨t, hlt⟩ with hj
      have hkind : A.kind j = resetK J ((Finset.univ : Finset Q).toList[t]) :=
        kindOfList_resetKs q₀ J body htQ
      have hupd : ∀ m (k : r.I j), A.circuit.upd j m (r.outc j (A.circuit.gate j m) k) = m :=
        fun m k => upd_op_of_reset (by rw [hkind]; exact resetK_eq J _) m _
      refine ⟨r.I j × ι, inferInstance, fun p => r.op j (A.circuit.gate j 0) p.1 *ᵥ Φ p.2,
        fun m' => ?_, fun q hq hF hS => ?_⟩
      · rw [R.state_succ, show R.locN t = r.loc j from dite_eq_left hlt]
        change ∑ m : Q → F2, ∑ k : r.I j,
          (if A.circuit.upd j m (r.outc j (A.circuit.gate j m) k) = m' then
            r.op j (A.circuit.gate j m) k * R.state t m * (r.op j (A.circuit.gate j m) k)ᴴ
          else 0) = _
        simp only [hupd, hst]
        rw [Finset.sum_eq_single 0 (fun m _ hm => by simp [Pi.single_eq_of_ne hm])
          (fun h => absurd (mem_univ _) h)]
        rcases eq_or_ne m' 0 with rfl | hm'
        · simp only [Pi.single_eq_same, ↓reduceIte]
          rw [Fintype.sum_prod_type]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_sum, Matrix.sum_mul]
          exact Finset.sum_congr rfl fun i _ => mul_vecMulVec_star_mul_conjTranspose _ _
        · simp [Ne.symm hm']
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hq with hq | hq
        · have hqne : q ∉ A.layout.blk j := by
            change q ∉ (A.kind j).supp
            rw [hkind, supp_resetK, Finset.mem_singleton]
            rintro rfl
            rw [resetLoc_getElem htQ] at hq
            exact lt_irrefl _ hq
          obtain ⟨h1, h2⟩ := hP q hq hF hS
          obtain ⟨Y, hqY, hY⟩ : ∃ Y : Finset Q, q ∉ Y ∧ ∀ k, ∀ u u' : E,
              Matrix.IsSupportedOn (X := fun _ : Q => F2)
                (fun σ τ => r.op j (A.circuit.gate j 0) k (σ, u) (τ, u')) Y := by
            by_cases hjF : j ∈ F
            · exact ⟨S j, hS j hjF (Nat.lt_of_succ_le ht), hr j hjF 0⟩
            · obtain ⟨Aenv, hAenv, -⟩ := r.ideal j hjF 0
              refine ⟨A.layout.blk j, hqne, fun k u u' => ?_⟩
              have h3 : (fun σ τ => r.op j (A.circuit.gate j 0) k (σ, u) (τ, u')) =
                  Aenv k u u' • A.circuit.gate j 0 (r.outc j (A.circuit.gate j 0) k) := by
                ext σ τ
                exact (congrFun (congrFun (hAenv k) (σ, u)) (τ, u')).trans (mul_comm _ _)
              exact (congrArg (fun N => Matrix.IsSupportedOn (X := fun _ : Q => F2) N
                (A.layout.blk j)) h3).mpr ((A.gateLocal j 0 _).smul _)
          exact ⟨fun hJ p => zeroAtE_mulVec (hY p.1) hqY (h1 hJ p.2),
            fun hJ p => facTE_mulVec (hY p.1) hqY (h2 hJ p.2)⟩
        · have hjF : j ∉ F := fun hjF => hF j hjF hq.symm
          obtain ⟨Aenv, hAenv, -⟩ := r.ideal j hjF 0
          have hqq : (Finset.univ : Finset Q).toList[t] = q := by
            simp only [← hq]
            exact getElem_resetLoc q
          have hk : A.kind j = resetK J q := hkind.trans (by rw [hqq])
          have e : ∀ p : r.I j × ι, r.op j (A.circuit.gate j 0) p.1 =
              (A.kind j).op.gate 0 (r.outc j (A.circuit.gate j 0) p.1) ⊗ₖ Aenv p.1 :=
            fun p => hAenv p.1
          refine ⟨fun hJ p => ?_, fun hJ p => ?_⟩
          · change ZeroAtE (r.op j (A.circuit.gate j 0) p.1 *ᵥ Φ p.2) q
            rw [e p]
            exact zeroAtE_gate_prep (by rw [hk, resetK, ite_eq_right hJ]) 0 _ _ _
          · change FacTE (r.op j (A.circuit.gate j 0) p.1 *ᵥ Φ p.2) q
            rw [e p]
            exact facTE_gate_inj (by rw [hk, resetK, ite_eq_left hJ]) 0 _ _ _
  obtain ⟨ι, _, Φ, hst, hP⟩ := inv _ le_rfl
  let eq := Fintype.equivFin (ι × E)
  let ψ : Fin (Fintype.card (ι × E)) → (Q → F2) → ℂ :=
    fun k τ => Φ (eq.symm k).1 (τ, (eq.symm k).2)
  have hpt : partialTraceRight (∑ i, vecMulVec (Φ i) (star (Φ i))) =
      ∑ k, vecMulVec (ψ k) (star (ψ k)) := by
    ext x y
    rw [partialTraceRight_apply, Matrix.sum_apply]
    simp only [Matrix.sum_apply, vecMulVec_apply, Pi.star_apply, ψ]
    rw [Equiv.sum_comp eq.symm (fun p => Φ p.1 (x, p.2) * star (Φ p.1 (y, p.2))),
      Fintype.sum_prod_type, Finset.sum_comm]
  refine ⟨_, ψ, funext fun m => ?_, ?_, fun q hF hS => ?_⟩
  · refine (congrArg partialTraceRight (hst m)).trans ?_
    rcases eq_or_ne m 0 with rfl | hm
    · rw [Pi.single_eq_same, Pi.single_eq_same, hpt]
    · rw [Pi.single_eq_of_ne hm, Pi.single_eq_of_ne hm]
      ext x y
      simp
  · have h1 : ∑ m : Q → F2, (R.state (Fintype.card Q) m).trace = 1 :=
      R.sum_trace_state (Fintype.card Q)
    rw [Finset.sum_eq_single (0 : Q → F2) (fun m _ hm => by
      rw [hst m, Pi.single_eq_of_ne hm, trace_zero]) (fun h => absurd (mem_univ _) h), hst,
      Pi.single_eq_same, ← trace_partialTraceRight, hpt] at h1
    rw [trace_sum] at h1
    simp only [trace, diag_apply, vecMulVec_apply, Pi.star_apply] at h1
    have h2 : (((∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 : ℝ)) : ℂ) = 1 := by
      rw [← h1]
      push_cast
      simp only [Complex.mul_conj', RCLike.star_def]
    exact_mod_cast h2
  · obtain ⟨h1, h2⟩ := hP q (resetLoc_lt q) hF hS
    exact ⟨fun hJ k => h1 hJ (eq.symm k).1 (eq.symm k).2,
      fun hJ k => h2 hJ (eq.symm k).1 (eq.symm k).2⟩

/-- **The reduced state after the resets, block-local faults** (Gottesman, Section 13.5):
`exists_resetState_shared` for the environments of all the qubits. -/
theorem exists_resetState (q₀ : Q) (J : Finset Q) (body : List (QK Q))
    (hv : ∀ a ∈ resetKs J ++ body, a.Valid) (read : (Q → F2) → (Q → F2) → Out)
    {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    {F : Finset (Fin ((resetKs J ++ body).length + 2))}
    (r : (QSpec.ofList q₀ (resetKs J ++ body) hv read).circuit.ViewLocalRealization
      (QSpec.ofList q₀ (resetKs J ++ body) hv read).layout.blk Eb F) :
    ∃ (n : ℕ) (ψ : Fin n → (Q → F2) → ℂ),
      (fun m : Q → F2 => partialTraceRight
        (r.toViewRealization.toRealization.state (Fintype.card Q) m)) =
        (Pi.single (0 : Q → F2) (∑ k, vecMulVec (ψ k) (star (ψ k))) :
          (Q → F2) → Matrix (Q → F2) (Q → F2) ℂ) ∧
      ∑ k, ∑ τ, ‖ψ k τ‖ ^ 2 = 1 ∧
      ∀ q, (∀ j ∈ F, (j : ℕ) ≠ resetLoc q) →
        (q ∉ J → ∀ k, DistillTower.ZeroAt (ψ k) q) ∧
        (q ∈ J → ∀ k, DistillTower.FacT (ψ k) q) := by
  obtain ⟨n, ψ, h1, h2, h3⟩ := exists_resetState_shared q₀ J body hv read r.toViewRealization
    fun j _ m k u u' => (r.loc_local j m k).isSupportedOn_slice u u'
  refine ⟨n, ψ, h1, h2, fun q hq => h3 q hq fun j hj hlt hqj => hq j hj ?_⟩
  have hl : (j : ℕ) < (Finset.univ : Finset Q).toList.length := by simpa using hlt
  have h4 : q ∈ (kindOfList q₀ (resetKs J ++ body) j).supp := hqj
  rw [kindOfList_resetKs q₀ J body hl, supp_resetK, Finset.mem_singleton] at h4
  rw [h4]
  exact (resetLoc_getElem hl).symm

end MemTower

end HilbertMB
