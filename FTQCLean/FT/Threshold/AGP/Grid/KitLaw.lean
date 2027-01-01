/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewNoise
import FTQCLean.FT.Threshold.AGP.Grid.Kit
import FTQCLean.FT.Threshold.Noise.RealizedIn
import FTQCLean.FT.Tower.CSS.Circuits.BornBridge

/-!
# The placed circuits with Pauli faults as noisy circuits on the square grid

The thresholds of the placed circuits (`AGP.Grid.grid_threshold_ge`) are statements about the noisy
circuits `CSSTower.noisy`, whose faults are Pauli operators and whose outcomes are sampled from the
classical model of the CSS circuits. This file proves that these are the noisy quantum circuits on
the grid. The circuit `AGP.Grid.kitOf` over the gate alphabet, with every fault a completely
positive map on the systems of its location (`CMCircuit.noisyViewAny`), has for every pattern of
Pauli faults the outcome distribution of the sampling model (`AGP.Grid.out_faultReal`), by the
Born rule for the state of the systems.

## Main definitions

* `AGP.Grid.faultReal`: the realization of a pattern of Pauli faults.
* `AGP.Grid.locEquiv`: the labels of the locations as their numbers.

## Main statements

* `AGP.Grid.out_faultReal`: its outcome distribution is the Born rule of the circuit.
* `AGP.Grid.realizedAlong_kitOf`: **the noisy placed circuit is realized in the noisy circuit on
  the grid**, location by location.
* `AGP.Grid.lev_onGridInTime`, `AGP.Grid.lev_onLines`: **every level of the simulation is a noisy
  circuit on the square grid, or on two of its rows, in time steps.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.2, 14.1, Sections 12.3 and 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace AGP

namespace Grid

open CSSTower (Sch QSt live Walk wend WPre wpost Fault kraus kprod qrec qupd flipOf PrepFirst)
open HilbertStrip HilbertMB HilbertMB.Kit MInj

/-! ### Mixtures under a memory-controlled instrument -/

/-- **An instrument acts on a mixture term by term**: if the state is, up to a factor, the sum of
the terms `V ω` with the memories `r ω`, so is the state after the instrument. -/
theorem step_sum {X M Ω : Type} [Fintype X] [Fintype M] [DecidableEq M] [Fintype Ω]
    (F : CKFam X M) (c : ℂ) (ρ : M → Matrix X X ℂ) (r : Ω → M) (V : Ω → Matrix X X ℂ)
    (h : ∀ m, c • ρ m = ∑ ω, if r ω = m then V ω else 0) (m' : M) :
    c • F.step ρ m' = ∑ ω, ∑ k, if F.nxt (r ω) k = m' then
      (F.fam (r ω)).op k * V ω * ((F.fam (r ω)).op k)ᴴ else 0 := by
  have h1 : ∀ m k, c • (if F.nxt m k = m' then (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ else 0) =
      ∑ ω, if r ω = m then (if F.nxt m k = m' then
        (F.fam m).op k * V ω * ((F.fam m).op k)ᴴ else 0) else 0 := by
    intro m k
    split_ifs with hk
    · rw [← Matrix.smul_mul, ← Matrix.mul_smul, h, Matrix.mul_sum, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs <;> simp
    · simp
  rw [CKFam.step, Finset.smul_sum]
  simp only [Finset.smul_sum, h1]
  refine (Finset.sum_congr rfl fun m _ => Finset.sum_comm).trans (Finset.sum_comm.trans ?_)
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_eq_single (r ω) (fun m _ hm => ?_) fun hm => absurd (mem_univ _) hm]
  · simp
  · simp [Ne.symm hm]

/-- **A location without fault is an ideal location.** -/
theorem idealCM_faultOp {Q B R : Type} [DecidableEq Q] [Fintype B] [DecidableEq B] [Fintype R]
    [DecidableEq R] {κ κ' : Q → B} (hκ : Function.Injective κ) (β mv : Bool) (op : CSSTower.Op Q)
    (h : NextSeat κ κ' mv op) {f : Fault} (hf : f = 0) :
    IdealCM ⟨_, fun k => Kit.lift (sysOf hκ β mv op h) ((shOf β mv op).gate k)⟩
      (KFam.extOne (R := R) ⟨_, faultOp hκ β mv op h f⟩) (flipO β f mv op) := by
  subst hf
  rw [flipO_zero, show faultOp hκ β mv op h 0 = _ from funext (faultOp_zero hκ β mv op h)]
  exact idealCM_extOne _

/-- **A location acts on the state of the systems as on the state of its qubits**, summed over its
outcomes with the record `m` after it. -/
theorem sum_location {Q B R L Y : Type} [Fintype Q] [DecidableEq Q] [Fintype B] [DecidableEq B]
    [Fintype R] [DecidableEq R] [Fintype L] [DecidableEq L] [Fintype Y] {κ κ' : Q → B}
    (hκ : Function.Injective κ) {β mv : Bool} {op : CSSTower.Op Q}
    (hβ : ∀ a c h, op = .cnot a c h → β = false) (h : NextSeat κ κ' mv op) (f : Fault) (l : L)
    (r m : L → Bool) (A : Matrix (Q → F2) Y ℂ) (S : Matrix Y Y ℂ) :
    (∑ k, if updOf β l mv op ((shOf β mv op).vis (flipO β f mv op k)) r = m then
      (faultOp hκ β mv op h f k ⊗ₖ (1 : Matrix R R ℂ)) *
        ((isoM κ * A * S * (isoM κ * A)ᴴ) ⊗ₖ (1 : Matrix R R ℂ)) *
        (faultOp hκ β mv op h f k ⊗ₖ (1 : Matrix R R ℂ))ᴴ else 0) =
      ∑ b, if qupd l op (b + flipOf β f) r = m then
        (isoM κ' * (kraus β op f b * A) * S * (isoM κ' * (kraus β op f b * A))ᴴ) ⊗ₖ
          (1 : Matrix R R ℂ) else 0 := by
  rw [← sum_outcomes β mv op _ fun b hb => ?_]
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [updOf_flipO]
    refine ite_congr rfl (fun _ => ?_) fun _ => rfl
    have h1 : isoM κ' * (kraus β op f ((shOf β mv op).bit k) * A) =
        faultOp hκ β mv op h f k * (isoM κ * A) := by
      rw [← Matrix.mul_assoc, ← faultOp_mul_isoM hκ hβ h, Matrix.mul_assoc]
    rw [h1, conjTranspose_kronecker, ← mul_kronecker_mul, ← mul_kronecker_mul, conjTranspose_one,
      Matrix.mul_one, Matrix.mul_one, conjTranspose_mul (faultOp hκ β mv op h f k)]
    simp only [Matrix.mul_assoc]
  · have h1 : kraus β op f b = 0 := by rw [kraus, hb, Matrix.mul_zero]
    simp [h1]

/-! ### The realization of a pattern of Pauli faults -/

section Law

variable {Out : Type} {C : CSSTower.Circuit Out} {σ : C.L → Sch}
  {hw : Walk σ (fun _ => none) C.prog} {h2 : 2 ≤ C.prog.length}

variable (hw h2) in
/-- **The Kraus operators of a location of the circuit on the grid** with the Pauli faults `F`. -/
noncomputable def kOp (F : C.L → Fault) (j : Fin (C.prog.length - 2 + 2))
    (k : ((kitOf C σ hw h2).circ.cm).O j) :
    Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q × Fin (C.prog.length + 1) → F2) ℂ :=
  faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j))
    (F (C.prog[j.val]'(lt_length h2 j)).1) k

variable (hw h2) in
/-- **A pattern of Pauli faults as a realization of the noisy circuit on the grid**: after every
location the Pauli operator of its fault acts on its systems, and a measured bit may be flipped;
there is no environment. -/
noncomputable def faultReal (F : C.L → Fault) (Φ : Finset (Fin (C.prog.length - 2 + 2)))
    (hF : ∀ j ∉ Φ, F (C.prog[j.val]'(lt_length h2 j)).1 = 0) :
    (kitOf C σ hw h2).circ.cm.ViewLocalRealization (kitOf C σ hw h2).circ.blk Unit Φ where
  env := 1
  env_psd := PosSemidef.one
  env_trace := by simp
  I := (kitOf C σ hw h2).circ.cm.O
  op j _ k := kOp hw h2 F j k ⊗ₖ 1
  outc j _ k := flipO _ (F (C.prog[j.val]'(lt_length h2 j)).1) _ _ k
  tp j _ := (KFam.idealOn_extOne ⟨_, kOp hw h2 F j⟩).isTP
    (sum_faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) _)
  ideal j hj _ := idealCM_faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j))
    (hF j hj)
  loc_local j _ k := isBlockLocal_kronecker
    (isSupportedOn_faultOp (seat_injective j.val) _ _ _ (nextSeat hw (lt_length h2 j)) _ k)
    (Matrix.isSupportedOn_one _)

variable {F : C.L → Fault} {Φ : Finset (Fin (C.prog.length - 2 + 2))}
  {hF : ∀ j ∉ Φ, F (C.prog[j.val]'(lt_length h2 j)).1 = 0}

variable (hw F) in
/-- The location `t` with its Pauli fault as an instrument on the systems, with the record as its
classical memory. -/
noncomputable def locK {t : ℕ} (ht : t < C.prog.length) :
    CKFam ((C.Q × Fin (C.prog.length + 1) → F2) × (C.Q × Fin (C.prog.length + 1) → Unit))
      (C.L → Bool) :=
  ⟨fun _ => ⟨(shOf (C.basis C.prog[t].1) (mvOf (σ C.prog[t].1)) C.prog[t].2).O, fun k =>
      faultOp (seat_injective t) _ _ _ (nextSeat hw ht) (F C.prog[t].1) k ⊗ₖ 1⟩,
    fun r k => updOf _ C.prog[t].1 _ _ ((shOf _ _ _).vis (flipO _ (F C.prog[t].1) _ _ k)) r⟩

variable (hw h2 hF) in
/-- The state of the circuit on the grid after `t` locations, for every record. -/
noncomputable def gridSt (t : ℕ) : (C.L → Bool) →
    Matrix ((C.Q × Fin (C.prog.length + 1) → F2) × (C.Q × Fin (C.prog.length + 1) → Unit))
      ((C.Q × Fin (C.prog.length + 1) → F2) × (C.Q × Fin (C.prog.length + 1) → Unit)) ℂ :=
  (faultReal hw h2 F Φ hF).toRealization.state t

theorem gridSt_zero (m : C.L → Bool) : gridSt hw h2 hF 0 m =
    if m = 0 then vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) ⊗ₖ 1 else 0 := by
  have h : gridSt hw h2 hF 0 = Function.update (fun _ : C.L → Bool => 0) (0 : C.L → Bool)
      (vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) ⊗ₖ 1) :=
    CKFam.step_one (M := C.L → Bool) (Function.update _ _ _)
  rw [h, Function.update_apply]

theorem gridSt_succ {t : ℕ} (ht : t < C.prog.length) :
    gridSt hw h2 hF (t + 1) = (locK hw F ht).step (gridSt hw h2 hF t) := by
  have hj : t < C.prog.length - 2 + 2 := by omega
  refine ((faultReal hw h2 F Φ hF).toRealization.state_succ t).trans ?_
  have h4 : (faultReal hw h2 F Φ hF).toRealization.locN t =
      (faultReal hw h2 F Φ hF).loc ⟨t, hj⟩ := dite_eq_left hj
  rw [h4]
  rfl

variable (σ F) in
/-- The Kraus operator of the branch `ω` of the first `t` locations, on the systems. -/
noncomputable def branchOp (t : ℕ) (ω : C.L → Bool) :
    Matrix (C.Q × Fin (C.prog.length + 1) → F2) (C.Q → F2) ℂ :=
  isoM (seat σ C.prog t) * kprod C.basis F (C.prog.take t) ω

variable (σ F) in
/-- The state of the systems in the branch `ω` after `t` locations, not normalized. -/
noncomputable def branchSt (t : ℕ) (ω : C.L → Bool) :
    Matrix ((C.Q × Fin (C.prog.length + 1) → F2) × (C.Q × Fin (C.prog.length + 1) → Unit))
      ((C.Q × Fin (C.prog.length + 1) → F2) × (C.Q × Fin (C.prog.length + 1) → Unit)) ℂ :=
  (branchOp σ F t ω * Matrix.single (0 : C.Q → F2) (0 : C.Q → F2) (1 : ℂ) *
    (branchOp σ F t ω)ᴴ) ⊗ₖ 1

theorem branchSt_zero (ω : C.L → Bool) :
    branchSt σ F 0 ω = vecMulVec (Pi.single 0 1) (star (Pi.single 0 1)) ⊗ₖ 1 := by
  have h0 : ext (seat σ C.prog 0) (0 : C.Q → F2) = 0 := by
    funext z
    by_cases hz : z ∈ Set.range (seat σ C.prog 0)
    · obtain ⟨q, rfl⟩ := hz
      exact congrFun (ext_comp (seat_injective 0) 0) q
    · exact ext_off _ hz
  have h1 : branchOp σ F 0 ω = isoM (seat σ C.prog 0) := by
    simp [branchOp, kprod]
  rw [branchSt, h1]
  congr 1
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single (0 : C.Q → F2)
    (fun t _ ht => by simp [Matrix.mul_apply, Ne.symm ht])
    fun h => absurd (mem_univ _) h]
  simp [Matrix.mul_apply, Matrix.single_apply, isoM, h0, vecMulVec_apply, Pi.single_apply]

/-- **The state of the circuit on the grid with the Pauli faults `F`** after `t` locations: the
mixture of the branches of the circuit, on the systems of its qubits. -/
theorem smul_gridSt
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    ∀ t ≤ C.prog.length, ∀ m : C.L → Bool, (2 : ℂ) ^ (C.prog.length - t) •
      gridSt hw h2 hF t m =
        ∑ ω, if qrec C.basis F (C.prog.take t) ω = m then branchSt σ F t ω else 0
  | 0, _, m => by
    have h4 : ∀ ω, qrec C.basis F (C.prog.take 0) ω = 0 := fun ω => rfl
    simp only [branchSt_zero, h4, gridSt_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, ← C.length_prog, Nat.sub_zero]
    rw [← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_pow, Nat.cast_ofNat]
    by_cases hm : m = 0
    · subst hm
      simp
    · rw [ite_eq_right hm, ite_eq_right (Ne.symm hm), smul_zero]
  | t + 1, ht, m => by
    have ht' : t < C.prog.length := ht
    have ih := smul_gridSt hcx t ht'.le
    refine (smul_right_injective _ (two_ne_zero : (2 : ℂ) ≠ 0)) ?_
    have h3 : (2 : ℂ) * 2 ^ (C.prog.length - (t + 1)) = 2 ^ (C.prog.length - t) := by
      rw [← pow_succ']
      congr 1
      omega
    have hl : (C.prog[t]).1 ∉ (C.prog.take t).map Prod.fst := by
      have h5 := C.nodup
      rw [← List.take_append_drop t C.prog, List.drop_eq_getElem_cons ht', List.map_append,
        List.nodup_append] at h5
      exact fun h6 => h5.2.2 _ h6 _ (List.mem_cons_self ..) rfl
    simp only
    rw [smul_smul, h3, gridSt_succ ht', step_sum _ _ _ _ _ ih m]
    have h5 : C.prog.take (t + 1) = C.prog.take t ++ [C.prog[t]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem ht']
      rfl
    simp only [branchSt, branchOp, h5, CSSTower.qrec_snoc, CSSTower.kprod_snoc]
    rw [CSSTower.sum_flip (C.prog[t]).1 (fun ω b =>
      if qupd (C.prog[t]).1 (C.prog[t]).2 (b + flipOf (C.basis (C.prog[t]).1) (F (C.prog[t]).1))
        (qrec C.basis F (C.prog.take t) ω) = m then
        (isoM (seat σ C.prog (t + 1)) * (kraus (C.basis (C.prog[t]).1) (C.prog[t]).2
          (F (C.prog[t]).1) b * kprod C.basis F (C.prog.take t) ω) *
          Matrix.single (0 : C.Q → F2) (0 : C.Q → F2) (1 : ℂ) *
          (isoM (seat σ C.prog (t + 1)) * (kraus (C.basis (C.prog[t]).1) (C.prog[t]).2
            (F (C.prog[t]).1) b * kprod C.basis F (C.prog.take t) ω))ᴴ) ⊗ₖ
          (1 : Matrix (C.Q × Fin (C.prog.length + 1) → Unit) _ ℂ) else 0)
      fun ω c b => by
        simp only [CSSTower.qrec_update _ _ hl, CSSTower.kprod_update _ _ hl]]
    refine Finset.sum_congr rfl fun ω _ => ?_
    exact sum_location (seat_injective t) (fun a c h h6 => hcx _ a c h (by
      rw [← h6]
      exact List.getElem_mem ht')) (nextSeat hw ht') _ _ _ m _ _

theorem trace_branchSt (ω : C.L → Bool) :
    (branchSt σ F C.prog.length ω).trace = (C.branchProb F ω : ℂ) := by
  rw [CSSTower.Circuit.branchProb, ← CSSTower.Circuit.trace_conj_single, branchSt,
    Matrix.trace_kronecker, Matrix.trace_one, branchOp, List.take_length, conjTranspose_mul]
  have h1 : isoM (seat σ C.prog C.prog.length) * kprod C.basis F C.prog ω *
      Matrix.single (0 : C.Q → F2) (0 : C.Q → F2) (1 : ℂ) *
        ((kprod C.basis F C.prog ω)ᴴ * (isoM (seat σ C.prog C.prog.length))ᴴ) =
      isoM (seat σ C.prog C.prog.length) * (kprod C.basis F C.prog ω *
        Matrix.single (0 : C.Q → F2) (0 : C.Q → F2) (1 : ℂ) * (kprod C.basis F C.prog ω)ᴴ *
          (isoM (seat σ C.prog C.prog.length))ᴴ) := by
    simp only [Matrix.mul_assoc]
  rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc, isoM_iso (seat_injective _), Matrix.mul_one]
  simp [CSSTower.Circuit.krausOf]

/-- **The outcome distribution of a pattern of Pauli faults on the grid is the Born rule of the
circuit with these faults.** -/
theorem out_faultReal [DecidableEq Out]
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    (faultReal hw h2 F Φ hF).toViewRealization.out = C.bornLaw F := by
  funext o
  have h1 : (faultReal hw h2 F Φ hF).toViewRealization.out o =
      ∑ m : C.L → Bool, ∑ x with C.readout m = o,
        ∑ e, (gridSt hw h2 hF (C.prog.length - 2 + 2) m (x, e) (x, e)).re := rfl
  have h3 : ∀ m : C.L → Bool, gridSt hw h2 hF (C.prog.length - 2 + 2) m =
      ∑ ω, if C.qrecord F ω = m then branchSt σ F C.prog.length ω else 0 := by
    intro m
    have h4 := smul_gridSt (hw := hw) (h2 := h2) (hF := hF) hcx _ le_rfl m
    rw [Nat.sub_self, pow_zero, one_smul, List.take_length] at h4
    rw [show C.prog.length - 2 + 2 = C.prog.length by omega]
    exact h4
  have h5 : ∀ m : C.L → Bool, (∑ x with C.readout m = o,
      ∑ e, (gridSt hw h2 hF (C.prog.length - 2 + 2) m (x, e) (x, e)).re) =
        ∑ ω, if C.qrecord F ω = m then
          (if C.readout m = o then C.branchProb F ω else 0) else 0 := by
    intro m
    by_cases hm : C.readout m = o
    · have h6 : ∑ x, ∑ e, (gridSt hw h2 hF (C.prog.length - 2 + 2) m (x, e) (x, e)).re =
          (gridSt hw h2 hF (C.prog.length - 2 + 2) m).trace.re := by
        rw [Matrix.trace, Complex.re_sum, Fintype.sum_prod_type]
        rfl
      simp only [hm, Finset.filter_true, ↓reduceIte]
      rw [h6, h3, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun ω _ => ?_
      split_ifs
      · rw [trace_branchSt, Complex.ofReal_re]
      · simp
    · simp [hm]
  rw [h1, Finset.sum_congr rfl fun m _ => h5 m, Finset.sum_comm, CSSTower.Circuit.bornLaw,
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun ω _ => ?_
  rw [Finset.sum_ite_eq, ite_eq_left (mem_univ _)]

end Law

/-! ### The noisy circuits -/

/-- **In a circuit with a walk every `CNOT` and every measurement acts on prepared qubits.** -/
theorem prepFirst_of_walk {Q L : Type} [DecidableEq Q] {σ : L → Sch} :
    ∀ (P : List (L × CSSTower.Op Q)) (s : Q → QSt) (S : Set Q), Walk σ s P →
      (∀ q t p, s q = live t p → q ∈ S) → PrepFirst S P
  | [], _, _, _, _ => trivial
  | (l, .prep q) :: P, s, S, h, hS => prepFirst_of_walk P _ (insert q S) h.2 fun q' t p hq' => by
      by_cases h1 : q' = q
      · exact Or.inl h1
      · exact Or.inr (hS q' t p (by simpa [wpost, h1] using hq'))
  | (l, .wait q) :: P, s, S, h, hS => prepFirst_of_walk P _ _ h.2 fun q' t p hq' => by
      by_cases h1 : q' = q
      · exact h1 ▸ hS q _ _ h.1
      · exact hS q' t p (by simpa [wpost, h1] using hq')
  | (l, .meas q) :: P, s, S, h, hS =>
      ⟨hS q _ _ h.1.2, prepFirst_of_walk P _ _ h.2 fun q' t p hq' => by
        by_cases h1 : q' = q
        · subst h1
          simp [wpost] at hq'
        · exact hS q' t p (by simpa [wpost, h1] using hq')⟩
  | (l, .cnot a c hac) :: P, s, S, h, hS =>
      ⟨hS a _ _ h.1.2.1, hS c _ _ h.1.2.2, prepFirst_of_walk P _ _ h.2 fun q' t p hq' => by
        by_cases h1 : q' = c
        · exact h1 ▸ hS c _ _ h.1.2.2
        · by_cases h3 : q' = a
          · exact h3 ▸ hS a _ _ h.1.2.1
          · exact hS q' t p (by simpa [wpost, h1, h3] using hq')⟩

section Noisy

variable {Out : Type} {C : CSSTower.Circuit Out} {σ : C.L → Sch}

/-- **The labels of the locations as their numbers.** -/
def locEquiv (h2 : 2 ≤ C.prog.length) : C.L ≃ Fin (C.prog.length - 2 + 2) :=
  (C.nodup.getEquivOfForallMemList _ C.complete).symm.trans
    (finCongr (by rw [List.length_map]; omega))

theorem locEquiv_apply (h2 : 2 ≤ C.prog.length) (j : Fin (C.prog.length - 2 + 2)) :
    locEquiv h2 (C.prog[j.val]'(lt_length h2 j)).1 = j := by
  rw [← Equiv.eq_symm_apply]
  simp [locEquiv]

variable [Fintype Out] [DecidableEq Out] {hw : Walk σ (fun _ => none) C.prog}
  {h2 : 2 ≤ C.prog.length}

/-- **The noisy placed circuit is realized in the noisy circuit on the grid**, with the locations
in their order: a pattern of Pauli faults has the outcome distribution of a realization with
completely positive maps on the systems of the same locations. -/
theorem realizedAlong_kitOf
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    (CSSTower.noisy C).RealizedAlong
      ((kitOf C σ hw h2).circ.cm.noisyViewAny (kitOf C σ hw h2).circ.blk)
      (locEquiv h2).toEmbedding ∅ := by
  rintro Φ ⟨F, hF⟩
  have hF' : ∀ j ∉ Φ.map (locEquiv h2).toEmbedding,
      F (C.prog[j.val]'(lt_length h2 j)).1 = 0 := fun j hj =>
    hF _ fun h => hj (mem_map.mpr ⟨_, h, locEquiv_apply h2 j⟩)
  exact ⟨_, ⟨Unit, faultReal hw h2 F _ hF'⟩, subset_union_right,
    (out_faultReal (hF := hF') hcx).trans
      (C.bornLaw_eq_lawOf (prepFirst_of_walk _ _ _ hw fun _ _ _ h => by simp at h) F)⟩

/-- The circuit on the grid has the ideal outcome distribution of the placed circuit. -/
theorem ideal_kitOf
    (hcx : ∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) :
    (kitOf C σ hw h2).circ.cm.ideal = (CSSTower.noisy C).ideal := by
  have h := (faultReal hw h2 (0 : C.L → Fault) ∅ fun _ _ => rfl).toViewRealization
    |>.out_eq_ideal_of_empty
  exact h.symm.trans <| (out_faultReal hcx).trans <|
    C.bornLaw_zero (prepFirst_of_walk _ _ _ hw fun _ _ _ h => by simp at h)

end Noisy

/-! ### The levels of the simulation -/

section Levels

variable {Out : Type} {tw : Bool} {C : CSSTower.Circuit Out}

/-- A gadget has a location. -/
theorem gadE_ne_nil {Q : Type} : ∀ (tw b : Bool) (g : Option (Fin 4) × Bool) (op : CSSTower.Op Q),
    gadE tw b g op ≠ []
  | tw, b, g, .prep _ => (by decide +kernel : ∀ tw b d, prepG tw b d ≠ []) tw b _
  | tw, b, _, .meas _ => (by decide +kernel : ∀ tw b, measL tw b ≠ []) tw b
  | tw, _, g, .cnot _ _ _ => (by decide +kernel : ∀ tw d u, cnotL tw d u ≠ []) tw _ g.2
  | tw, _, g, .wait _ => (by decide +kernel : ∀ tw d u, goL tw d u ≠ []) tw g.1 g.2

/-- **The simulation has at least as many locations as the circuit.** -/
theorem card_le_ft (g : C.L → Option (Fin 4) × Bool) :
    Fintype.card C.L ≤ Fintype.card (ft C g tw).L := by
  have h1 : ∀ j, 0 < (gadAt C.prog C.basis g tw j).length := by
    intro j
    obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (C.complete j)
    rw [List.length_pos_iff, gadAt, Compile.lookup_eq_of_mem C.nodup hx]
    exact gadE_ne_nil _ _ _ _
  exact Fintype.card_le_of_injective (β := (ft C g tw).L) (fun j => Sum.inr ⟨j, ⟨0, h1 j⟩⟩)
    fun j j' h => (Sigma.mk.inj (Sum.inr.inj h)).1

variable {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}

theorem two_le_length_lev (h2 : 2 ≤ x.1.prog.length) : ∀ k, 2 ≤ (lev tw x k).1.prog.length
  | 0 => h2
  | k + 1 => by
    have h3 := two_le_length_lev h2 k
    rw [CSSTower.Circuit.length_prog] at h3 ⊢
    exact h3.trans (card_le_ft _)

variable [Fintype Out] [DecidableEq Out]

/-- **Every level of the simulation is a noisy circuit on the square grid in time steps**
(Gottesman, Definition 10.1, Section 15.2.2): for a placed circuit with at least two
locations, the level `k` is a circuit over the gate alphabet of the CSS circuits and the exchange of
two qubits, with gates between neighbours, a location on every system in use in every time step and
one system in use at every site at a time. Its locations are those of the level `k`, a pattern of
Pauli faults is a pattern of completely positive maps on the systems of the same locations with the
same outcome distribution, and the ideal circuits have the same outcome distribution. -/
theorem lev_onGridInTime (h : Placed tw x.1 x.2) (h2 : 2 ≤ x.1.prog.length) (k : ℕ) :
    ∃ (s : KSpec cssAlphabet Out) (e : (lev tw x k).1.L ≃ Fin (s.n + 2)), s.OnGridInTime ∧
      (CSSTower.noisy (lev tw x k).1).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (CSSTower.noisy (lev tw x k).1).ideal :=
  have h3 := h.lev k
  ⟨kitOf _ _ h3.1.2.1 (two_le_length_lev h2 k), locEquiv (two_le_length_lev h2 k),
    kitOf_onGridInTime h3.1.2.2.1, realizedAlong_kitOf h3.1.1, ideal_kitOf h3.1.1⟩

/-- **Every level of the simulation on two lines is a noisy circuit on two rows of the square grid
in time steps** (Gottesman, Section 15.2.2): the statement `AGP.Grid.lev_onGridInTime` with
the sites of all locations in the rows `0` and `1`. -/
theorem lev_onLines (h : Placed true x.1 x.2) (h2 : 2 ≤ x.1.prog.length) (k : ℕ) :
    ∃ (s : KSpec cssAlphabet Out) (e : (lev true x k).1.L ≃ Fin (s.n + 2))
      (site : s.B → ℕ × ℕ) (τ : Fin (s.n + 2) → ℕ),
      s.circ.prog.IsSched id τ ∧ s.circ.prog.IsFull τ ∧
      (∀ x y q, s.circ.prog.InUse τ x q → s.circ.prog.InUse τ y q → site x = site y → x = y) ∧
      (∀ i c c', c ≠ c' →
        Geometry.GridAdj (site (s.circ.prog.pos i c)) (site (s.circ.prog.pos i c'))) ∧
      (∀ i c, (site (s.circ.prog.pos i c)).2 < 2) ∧
      (CSSTower.noisy (lev true x k).1).RealizedAlong (s.circ.cm.noisyViewAny s.circ.blk)
        e.toEmbedding ∅ ∧
      s.circ.cm.ideal = (CSSTower.noisy (lev true x k).1).ideal := by
  have h3 := h.lev k
  have h4 := two_le_length_lev (tw := true) h2 k
  obtain ⟨site, h5, h6, h7⟩ := exists_site_kitOf (hw := h3.1.2.1) (h2 := h4) h3.1.2.2.1
  exact ⟨kitOf _ _ h3.1.2.1 h4, locEquiv h4, site, timeOf _ h4, isSched_kitOf, isFull_kitOf, h5, h6,
    fun i c => h7 (h3.1.2.2.2 rfl) i _ (mem_map_of_mem _ (mem_univ c)), realizedAlong_kitOf h3.1.1,
    ideal_kitOf h3.1.1⟩

end Levels

end Grid

end AGP
