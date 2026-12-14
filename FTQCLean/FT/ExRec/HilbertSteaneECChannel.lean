/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneECOps

/-!
# The Steane EC gadget as channel locations of the level below

`HilbertMB.Stab.steaneEC_envExt_isECb` proves the decoded ECRP and ECCP of the Steane code with
environments for every operator whose environment slices are combinations of Kraus operators of
the Steane EC gadget `PauliFrame.TInjection.steaneEC` with at most `s` faulty locations. This file
writes the Steane EC gadget as a circuit of **channel locations of the level below**, with its
ancillas, classical registers and environments in the syndrome register of the block
(`BlockCode.envExt`), and proves that hypothesis for its realizations with block-local faults (the
analogue of `HilbertMB.DepthOne.tsl_chain_mem` for the measurement circuit of Theorem 12.5).

## The gadget

The `37` locations, in time order, on the register `ECQ → F2` of
`FTQCLean.FT.ExRec.HilbertSteaneECOps` (data block, ancilla blocks, classical registers):

* `0`, `1`: the preparations of the ancillas `|0̄⟩` and `|+̄⟩` (normalized), each a projective
  instrument with Kraus operators `|ζ⟩⟨x|` on the seven qubits of the ancilla block;
* `2 + k`: the `CNOT` from the qubit `k` of the `|0̄⟩` ancilla to the data qubit `k`;
* `9 + k`: the `CNOT` from the data qubit `k` to the qubit `k` of the `|+̄⟩` ancilla;
* `16 + t`: the measurement of the qubit `t` of the `|0̄⟩` ancilla in the `X` basis (`t < 7`), or of
  the qubit `t - 7` of the `|+̄⟩` ancilla in the `Z` basis, writing the outcome into the seven
  dephased classical registers `(κ, t mod 7, i)`, one private copy for each data qubit `i`
  (Kraus operators `|m⟩⟨m|H ⊗ |m…m⟩⟨r|`, labelled by the outcome and the old register values);
* `30 + k`: the Pauli correction `X^{δ(H b)_k} Z^{δ(H a)_k}` of the data qubit `k`, classically
  controlled by its private copies `a`, `b` of the two records (`δ` the minimum-weight decoder of
  the Hamming code).

A realization (`ECReal`) puts at each location a family of Kraus operators acting on the qubits
of the location and their environments (block-local, Definitions 10.2, 10.3), ideal outside the
fault path `F`.

## Main results

* `esl_chain_mem`: the environment slices of a chain of maps are combinations of products of the
  environment slices of the maps.
* `restSl_mem`: the slices of a product of one operator per location (ideal operators outside `F`,
  arbitrary operators on the qubits of the location in `F`), between configurations of the ancillas
  and registers, are combinations of Kraus operators of `steaneEC` with `#F` faults, if `#F ≤ 1` and
  no preparation is faulty. One faulty `CNOT`, correction or measurement becomes one fault of
  `steaneEC` (a faulty measurement: a fault on the correction of one data qubit or a fault before
  the measurement, `decision`).
* `esl_gad_mem_steaneECOps` (**the hypothesis of `steaneEC_envExt_isECb` discharged**): the
  environment slices of every Kraus operator of a realization with at most one faulty location,
  not a preparation, lie in `span (steaneECOps #F)`.
* `ecGad_isECb` (**Theorem 12.5 for the gadget written as channel locations**, `t = 1`): every Kraus
  operator of every realization satisfies the decoded ECRP and ECCP of the Steane code with the
  ancillas, registers and environments in the syndrome register, with the fault count
  `ecWeight F` (a faulty preparation counts as seven faults).
* `ecGate_local`, `idealECReal`: the ideal locations act on their qubits; realizations exist.

## Restrictions

* **Ancilla preparation.** The preparations are single locations preparing the encoded ancillas
  (Definition 10.1 allows multi-qubit preparation locations); a faulty preparation counts as a
  fault on each of its seven qubits, exactly the ancilla model of `steaneEC` (ideal preparation
  followed by a fault location on each qubit). Under the plain location count a single faulty
  preparation may put an arbitrary state on the ancilla and the gadget is not fault tolerant; a
  fault-tolerant (verified or corrected) ancilla preparation (Section 13.1) is not constructed.
* **Classical registers.** Faulty locations may corrupt the registers on their qubits. This is why
  every correction reads private copies of the records: with shared registers one faulty
  correction could corrupt the record read by the other corrections. Inconsistent copies written
  by one faulty measurement are handled by `decision` (the Hamming decoder returns words of weight
  at most one). Classical processing is part of the controlled corrections.
* Trace preservation of the ideal locations (that they are projective instruments in the sense of
  `HilbertStrip.KFam.IsProj`) is not proved here; the results hold for arbitrary block-local Kraus
  families.
* The gadget is not yet inserted between the locations of a compiled circuit: a tower of channel
  circuits with EC gadgets of this form (`HilbertMB.ChWitness`, `toleratesRate_chTower`) needs a
  fault-tolerant ancilla preparation and the compilation of measurements and classically
  controlled locations of the level below.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, Theorem 10.1, Corollary 10.2, Definitions 10.17, 10.18,
Section 12.3.1 (Figures 12.8–12.9), Theorem 12.5, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace SteaneCh

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice

/-! ### The Kraus operators of the Steane EC gadget of `PauliFrame.TInjection.steaneEC` -/

/-- The operator of the Steane EC gadget with the records `mA`, `mB`, the fault operators `Cf`
(after the correction), `M2` (before the measurement of the `|+̄⟩` ancilla), `G2` (after the
second transversal `CNOT`), `M1` (before the measurement of the `|0̄⟩` ancilla) and `G1` (after the
first transversal `CNOT`), and the ideal ancillas. -/
noncomputable def ecE (mA mB : Fin 7 → F2) (Cf M2 G2 M1 G1 : Matrix V V ℂ) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  contract (steaneEquiv (Fin 7)) mA mB *
    (Cf * Pauli.toMatrix (steaneCorr checkMatrix checkMatrix
      (LinearCode.minWeightDecoder checkMatrix) (LinearCode.minWeightDecoder checkMatrix) mA mB) *
      M2 * G2 * cnotMat 0 2 * M1 * G1 * cnotMat 1 0) *
    embedLin (tensor (pairEquiv (Fin 7)) (zeroState css) (plusState css))

theorem list_prod_ofFn_ite {A : Type} [Monoid A] : ∀ {n : ℕ} (k0 : Fin n) (X : A),
    (List.ofFn fun k : Fin n => if k = k0 then X else 1).prod = X
  | 0, k0, _ => k0.elim0
  | n + 1, k0, X => by
    rw [List.ofFn_succ, List.prod_cons]
    by_cases h : k0 = 0
    · subst h
      rw [ite_eq_left rfl, List.prod_eq_one, mul_one]
      intro x hx
      obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hx
      exact ite_eq_right (Fin.succ_ne_zero k)
    · obtain ⟨j, rfl⟩ := Fin.exists_succ_eq.2 h
      rw [ite_eq_right (Fin.succ_ne_zero j).symm, one_mul]
      have e : (fun k : Fin n => if k.succ = j.succ then X else 1) =
          fun k => if k = j then X else 1 :=
        funext fun k => by simp [Fin.succ_inj]
      rw [e, list_prod_ofFn_ite j X]

theorem prodML_update_one {L A : Type} [Fintype L] [DecidableEq L] [Ring A] [Algebra ℂ A]
    (l : L) (X : A) : PauliFrame.prodML L A (Function.update (fun _ => 1) l X) = X := by
  rw [PauliFrame.prodML_apply]
  set e := Fintype.equivFin L
  have h : (List.ofFn fun k => Function.update (fun _ : L => (1 : A)) l X (e.symm k)) =
      List.ofFn fun k => if k = e l then X else 1 := by
    congr 1
    funext k
    by_cases hk : k = e l
    · subst hk
      simp
    · rw [Function.update_of_ne (fun h => hk (by rw [← h, e.apply_symm_apply])), ite_eq_right hk]
  rw [h, list_prod_ofFn_ite]

section Generic

variable {ι L0 Lp ρX ρZ : Type} [Fintype ι] [DecidableEq ι]

/-- The Kraus operators of the Steane EC circuit, layer by layer (generic). -/
theorem steaneCircuit_eval (HX : Matrix ρX ι F2) (HZ : Matrix ρZ ι F2)
    (δX : (ρX → F2) → ι → F2) (δZ : (ρZ → F2) → ι → F2) (P0 : LocGadget ι L0 ((ι → F2) → ℂ))
    (Pp : LocGadget ι Lp ((ι → F2) → ℂ)) (mA mB : ι → F2)
    (N : SteaneLoc ι L0 Lp → Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) :
    (steaneCircuit HX HZ δX δZ P0 Pp mA mB).eval N = contract (steaneEquiv ι) mA mB *
      ((((PauliFrame.prodML ι _
          (fun i => N (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) *
        Pauli.toMatrix (steaneCorr HX HZ δX δZ mA mB))
        * (PauliFrame.prodML ι _ (fun i => N (Sum.inr (Sum.inr (Sum.inr (Sum.inr
          (Sum.inl i)))))) * 1) *
        (PauliFrame.prodML ι _ (fun i => N (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) *
          cnotMat 0 2)) *
        (PauliFrame.prodML ι _ (fun i => N (Sum.inr (Sum.inr (Sum.inl i)))) * 1)) *
        (PauliFrame.prodML ι _ (fun i => N (Sum.inr (Sum.inl i))) * cnotMat 1 0)) *
      embedLin (steaneAnc P0 Pp fun l => N (Sum.inl l)) := rfl

omit [DecidableEq ι] in
theorem restrictLin_one_gen (b : Fin 3) :
    restrictLin (fun i : ι => (b, i)) (1 : Matrix (Fin 3 × ι → F2) (Fin 3 × ι → F2) ℂ) = 1 := by
  ext u v
  simp only [restrictLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply, Matrix.one_apply]
  have hinj : Function.Injective fun i : ι => (b, i) := fun i j h => (Prod.ext_iff.1 h).2
  have e : extendZero (fun i : ι => (b, i)) u = extendZero (fun i : ι => (b, i)) v ↔ u = v := by
    constructor
    · intro h
      funext i
      have := congrFun h (b, i)
      simpa [extendZero, hinj.extend_apply] using this
    · rintro rfl
      rfl
  by_cases h : u = v
  · rw [ite_eq_left (e.2 h), ite_eq_left h]
  · rw [ite_eq_right (fun h' => h (e.1 h')), ite_eq_right h]

theorem steaneAnc_idealPrep_one (ζ0 ζp : (ι → F2) → ℂ) :
    steaneAnc (idealPrep ζ0) (idealPrep ζp) (fun _ => 1) = tensor (pairEquiv ι) ζ0 ζp := by
  change tensor (pairEquiv ι)
    (PauliFrame.prodML ι _ (fun _ => restrictLin (fun i : ι => ((1 : Fin 3), i)) 1) *ᵥ ζ0)
    (PauliFrame.prodML ι _ (fun _ => restrictLin (fun i : ι => ((2 : Fin 3), i)) 1) *ᵥ ζp) = _
  rw [restrictLin_one_gen, restrictLin_one_gen, prodML_one, Matrix.one_mulVec, Matrix.one_mulVec]

end Generic

/-- **The Kraus operators of the Steane EC gadget with ideal ancillas**, layer by layer. -/
theorem steaneEC_eval (mA mB : Fin 7 → F2) (N : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Matrix V V ℂ)
    (hanc : ∀ l, N (Sum.inl l) = 1) :
    (steaneEC mA mB).eval N = contract (steaneEquiv (Fin 7)) mA mB *
      (PauliFrame.prodML (Fin 7) _
          (fun i => N (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))))) *
        Pauli.toMatrix (steaneCorr checkMatrix checkMatrix
          (LinearCode.minWeightDecoder checkMatrix) (LinearCode.minWeightDecoder checkMatrix)
          mA mB) *
        PauliFrame.prodML (Fin 7) _
          (fun i => N (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))))) *
        PauliFrame.prodML (Fin 7) _ (fun i => N (Sum.inr (Sum.inr (Sum.inr (Sum.inl i))))) *
        cnotMat 0 2 * PauliFrame.prodML (Fin 7) _ (fun i => N (Sum.inr (Sum.inr (Sum.inl i)))) *
        PauliFrame.prodML (Fin 7) _ (fun i => N (Sum.inr (Sum.inl i))) * cnotMat 1 0) *
      embedLin (tensor (pairEquiv (Fin 7)) (zeroState css) (plusState css)) := by
  rw [steaneEC, steaneCircuit_eval]
  have h : (fun l => N (Sum.inl l)) = fun _ => 1 := funext hanc
  rw [h, steaneAnc_idealPrep_one]
  simp only [Matrix.mul_one, Matrix.mul_assoc]

/-- The fault operators of the Steane EC gadget given layer by layer (ideal ancillas). -/
def mkN (Cf M2 G2 M1 G1 : Fin 7 → Matrix V V ℂ) :
    SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Matrix V V ℂ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => G1 i
  | Sum.inr (Sum.inr (Sum.inl i)) => M1 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl i))) => G2 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl i)))) => M2 i
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr i)))) => Cf i

theorem ecE_eq_eval (mA mB : Fin 7 → F2) (Cf M2 G2 M1 G1 : Fin 7 → Matrix V V ℂ) :
    ecE mA mB (PauliFrame.prodML (Fin 7) _ Cf) (PauliFrame.prodML (Fin 7) _ M2)
      (PauliFrame.prodML (Fin 7) _ G2) (PauliFrame.prodML (Fin 7) _ M1)
      (PauliFrame.prodML (Fin 7) _ G1) = (steaneEC mA mB).eval (mkN Cf M2 G2 M1 G1) := by
  rw [steaneEC_eval _ _ _ fun _ => rfl, ecE]
  rfl

theorem eval_mem_steaneECOps (mA mB : Fin 7 → F2) {Φ : Finset (SteaneLoc (Fin 7) (Fin 7) (Fin 7))}
    {N : SteaneLoc (Fin 7) (Fin 7) (Fin 7) → Matrix V V ℂ}
    (hN : (steaneEC mA mB).IsFaultFamily Φ N) {s : ℕ} (hs : Φ.card ≤ s) :
    (steaneEC mA mB).eval N ∈ Stab.steaneECOps s :=
  ⟨mA, mB, Φ, fun _ => Unit, fun l _ => N l, fun _ => (), fun _ => hN, hs, rfl⟩

theorem one_mem_span_one : (1 : Matrix V V ℂ) ∈ Submodule.span ℂ {(1 : Matrix V V ℂ)} :=
  Submodule.mem_span_singleton_self _

/-- **The ideal Steane EC gadget** is a Kraus operator of `steaneEC` without faults. -/
theorem ecE_one_mem (mA mB : Fin 7 → F2) (s : ℕ) :
    ecE mA mB 1 1 1 1 1 ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  have h := ecE_eq_eval mA mB (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
  simp only [prodML_one] at h
  rw [h]
  refine Submodule.subset_span (eval_mem_steaneECOps mA mB (Φ := ∅) ⟨fun l hl => absurd hl
    (Finset.notMem_empty l), fun l _ => ?_⟩ (by simp))
  rcases l with l | l | l | l | l | l <;> exact one_mem_span_one

/-- A Kraus operator of `steaneEC` with one faulty location. -/
theorem ecE_mem_of_one (mA mB : Fin 7 → F2) {s : ℕ} (hs : 1 ≤ s)
    (l : SteaneLoc (Fin 7) (Fin 7) (Fin 7)) (Cf M2 G2 M1 G1 : Fin 7 → Matrix V V ℂ)
    (hl : ∀ l', l' ≠ l → mkN Cf M2 G2 M1 G1 l' = 1)
    (hsupp : ManyBody.IsSupportedOn (mkN Cf M2 G2 M1 G1 l) ((steaneEC mA mB).supp l)) :
    ecE mA mB (PauliFrame.prodML (Fin 7) _ Cf) (PauliFrame.prodML (Fin 7) _ M2)
      (PauliFrame.prodML (Fin 7) _ G2) (PauliFrame.prodML (Fin 7) _ M1)
      (PauliFrame.prodML (Fin 7) _ G1) ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  rw [ecE_eq_eval]
  refine Submodule.subset_span (eval_mem_steaneECOps mA mB (Φ := {l}) ⟨fun l' hl' => ?_,
    fun l' hl' => ?_⟩ (by simpa using hs))
  · rw [Finset.mem_singleton.1 hl']
    exact hsupp
  · rw [hl l' (by simpa using hl')]
    exact one_mem_span_one

theorem ecE_G1_mem (mA mB : Fin 7 → F2) {s : ℕ} (hs : 1 ≤ s) (k : Fin 7) {G : Matrix V V ℂ}
    (hG : ManyBody.IsSupportedOn G {(0, k), (1, k)}) :
    ecE mA mB 1 1 1 1 G ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  have h := ecE_mem_of_one mA mB hs (Sum.inr (Sum.inl k)) (fun _ => 1) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (Function.update (fun _ => 1) k G)
    (fun l' hl' => by
      rcases l' with l' | i | i | i | i | i <;> simp only [mkN]
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq] at hl'
      exact Function.update_of_ne hl' _ _) (by simp only [mkN, Function.update_self]; exact hG)
  simpa only [prodML_one, prodML_update_one] using h

theorem ecE_G2_mem (mA mB : Fin 7 → F2) {s : ℕ} (hs : 1 ≤ s) (k : Fin 7) {G : Matrix V V ℂ}
    (hG : ManyBody.IsSupportedOn G {(0, k), (2, k)}) :
    ecE mA mB 1 1 G 1 1 ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  have h := ecE_mem_of_one mA mB hs (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))) (fun _ => 1)
    (fun _ => 1) (Function.update (fun _ => 1) k G) (fun _ => 1) (fun _ => 1)
    (fun l' hl' => by
      rcases l' with l' | i | i | i | i | i <;> simp only [mkN]
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq] at hl'
      exact Function.update_of_ne hl' _ _) (by simp only [mkN, Function.update_self]; exact hG)
  simpa only [prodML_one, prodML_update_one] using h

theorem ecE_M1_mem (mA mB : Fin 7 → F2) {s : ℕ} (hs : 1 ≤ s) (k : Fin 7) {G : Matrix V V ℂ}
    (hG : ManyBody.IsSupportedOn G {(1, k)}) :
    ecE mA mB 1 1 1 G 1 ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  have h := ecE_mem_of_one mA mB hs (Sum.inr (Sum.inr (Sum.inl k))) (fun _ => 1)
    (fun _ => 1) (fun _ => 1) (Function.update (fun _ => 1) k G) (fun _ => 1)
    (fun l' hl' => by
      rcases l' with l' | i | i | i | i | i <;> simp only [mkN]
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq] at hl'
      exact Function.update_of_ne hl' _ _) (by simp only [mkN, Function.update_self]; exact hG)
  simpa only [prodML_one, prodML_update_one] using h

theorem ecE_M2_mem (mA mB : Fin 7 → F2) {s : ℕ} (hs : 1 ≤ s) (k : Fin 7) {G : Matrix V V ℂ}
    (hG : ManyBody.IsSupportedOn G {(2, k)}) :
    ecE mA mB 1 G 1 1 1 ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  have h := ecE_mem_of_one mA mB hs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl k)))))
    (fun _ => 1) (Function.update (fun _ => 1) k G) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun l' hl' => by
      rcases l' with l' | i | i | i | i | i <;> simp only [mkN]
      simp only [ne_eq, Sum.inr.injEq, Sum.inl.injEq] at hl'
      exact Function.update_of_ne hl' _ _) (by simp only [mkN, Function.update_self]; exact hG)
  simpa only [prodML_one, prodML_update_one] using h

theorem ecE_Cf_mem (mA mB : Fin 7 → F2) {s : ℕ} (hs : 1 ≤ s) (k : Fin 7) {G : Matrix V V ℂ}
    (hG : ManyBody.IsSupportedOn G {(0, k)}) :
    ecE mA mB G 1 1 1 1 ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  have h := ecE_mem_of_one mA mB hs (Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr k)))))
    (Function.update (fun _ => 1) k G) (fun _ => 1) (fun _ => 1) (fun _ => 1) (fun _ => 1)
    (fun l' hl' => by
      rcases l' with l' | i | i | i | i | i <;> simp only [mkN]
      simp only [ne_eq, Sum.inr.injEq] at hl'
      exact Function.update_of_ne hl' _ _) (by simp only [mkN, Function.update_self]; exact hG)
  simpa only [prodML_one, prodML_update_one] using h

/-! ### Environment slices of a chain of maps -/

section Chain

variable {L R : Type} [Fintype L] [DecidableEq L] [Fintype R] [DecidableEq R]

omit [DecidableEq L] [DecidableEq R] in
theorem esl_mul (e e' : R) (M N : Matrix (L × R) (L × R) ℂ) :
    esl e e' (M * N) = ∑ e'', esl e e'' M * esl e'' e' N := by
  ext x y
  simp only [esl, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

omit [Fintype L] [Fintype R] in
theorem esl_one (e e' : R) :
    esl e e' (1 : Matrix (L × R) (L × R) ℂ) = (if e = e' then (1 : ℂ) else 0) • 1 := by
  ext x y
  simp only [esl, Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply]
  by_cases h : e = e' <;> by_cases h' : x = y <;> simp [h, h']

/-- The products, in time order, of one operator of `S l` for each of the first `m` steps. -/
def prodSet (S : ℕ → Set (Matrix L L ℂ)) (m : ℕ) : Set (Matrix L L ℂ) :=
  {M | ∃ Y : ℕ → Matrix L L ℂ, (∀ l < m, Y l ∈ S l) ∧ M = prodUpTo Y m}

/-- **The environment slices of a chain of maps** are combinations of products of the environment
slices of the maps (the analogue of `DepthOne.tsl_chain_mem` for arbitrary locations). -/
theorem esl_chain_mem (f : ℕ → KFam (L × R)) (a0 : ℕ) (S : ℕ → Set (Matrix L L ℂ)) (M : ℕ)
    (hf : ∀ l < M, ∀ k (e e' : R), esl e e' ((f (a0 + l)).op k) ∈ Submodule.span ℂ (S l)) :
    ∀ m ≤ M, ∀ p (e e' : R),
      esl e e' ((KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (prodSet S m)
  | 0, _, p, e, e' => by
    change esl e e' 1 ∈ _
    rw [esl_one]
    have h1 : (1 : Matrix L L ℂ) ∈ prodSet S 0 :=
      ⟨fun _ => 1, fun l hl => absurd hl (Nat.not_lt_zero _), rfl⟩
    exact Submodule.smul_mem (Submodule.span ℂ (prodSet S 0)) _ (Submodule.subset_span h1)
  | m + 1, hm, p, e, e' => by
    change esl e e' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ _
    rw [esl_mul]
    refine Submodule.sum_mem _ fun e'' _ => ?_
    have h := Submodule.mul_mem_mul (hf m (by omega) p.2 e e'')
      (esl_chain_mem f a0 S M hf m (by omega) p.1 e'' e')
    rw [Submodule.span_mul_span] at h
    refine Submodule.span_mono ?_ h
    rintro _ ⟨X, hX, _, ⟨Y, hY, rfl⟩, rfl⟩
    refine ⟨Function.update Y m X, fun l hl => ?_, ?_⟩
    · by_cases h : l = m
      · subst h
        simpa using hX
      · rw [Function.update_of_ne h]
        exact hY l (by omega)
    · rw [prodUpTo_succ, Function.update_self]
      congr 1
      exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm

end Chain

/-! ### The Steane EC gadget as channel locations -/

/-- The normalization `ζ / ‖ζ‖` of an ancilla state. -/
noncomputable def nrmz (ζ : (Fin 7 → F2) → ℂ) : (Fin 7 → F2) → ℂ :=
  ((Real.sqrt (∑ x, Complex.normSq (ζ x)) : ℝ) : ℂ)⁻¹ • ζ

/-- **The preparation of the ancilla block `c` in `ζ`**: the Kraus operator for the value `x` found
on the block. -/
noncomputable def prepOp (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    Matrix Reg Reg ℂ :=
  kr (resetV c ζ x) 1

/-- **The `CNOT` from the qubit `(c, k)` to the qubit `(g, k)`.** -/
noncomputable def cxOp (c g : Fin 3) (k : Fin 7) : Matrix Reg Reg ℂ := kr (cx1 c g k) 1

/-- The measured qubit of the measurement `t` of the gadget: the qubit `t` of the `|0̄⟩` ancilla
for `t < 7`, the qubit `t - 7` of the `|+̄⟩` ancilla otherwise. -/
def sV (t : ℕ) : Fin 3 × Fin 7 := (if t < 7 then 1 else 2, fin7 t)

/-- The measurement writing into the register `q`. -/
def idxR (q : RIdx) : ℕ := 7 * q.1.val + q.2.1.val

/-- The measurement of the qubit `q` (`14` for the data qubits). -/
def idxV (q : Fin 3 × Fin 7) : ℕ := if q.1 = 1 then q.2.val else if q.1 = 2 then 7 + q.2.val else 14

/-- The write `|m⟩⟨r₀|` of the outcome `m` into a register holding `r₀`. -/
def wrF (m r0 : F2) : Matrix F2 F2 ℂ := Matrix.of fun x y => if x = m ∧ y = r0 then 1 else 0

/-- The single-qubit factor of the measurement `t` with the outcome `m`. -/
noncomputable def mF (t : ℕ) (m : F2) : Matrix F2 F2 ℂ := if t < 7 then hX m else hZ m

/-- **The measurement `t` with the outcome `m`**, the registers `idxR q = t` holding `r`: the
measured qubit is projected (`X` basis for the `|0̄⟩` ancilla, `Z` basis for the `|+̄⟩` ancilla),
and the outcome is written into the seven copies of the record of the measurement. -/
noncomputable def measOp (t : ℕ) (m : F2) (r : Fin 7 → F2) : Matrix Reg Reg ℂ :=
  kr (piKronecker (Function.update (fun _ => 1) (sV t) (mF t m)))
    (piKronecker fun q => if idxR q = t then wrF m (r q.2.2) else 1)

/-- **The classically controlled correction of the data qubit `k`**, from its private copies of
the records. -/
noncomputable def corrOp (k : Fin 7) : Matrix Reg Reg ℂ :=
  ctrl fun ρ => lift0 (Pauli.toMatrix (cpS ρ fun i => i = k))

/-- The ideal channel of the location `l` of the gadget (`l < 37`): the preparations of the
ancillas (`0`, `1`), the `CNOT`s from the `|0̄⟩` ancilla to the data (`2 … 8`), the `CNOT`s from the
data to the `|+̄⟩` ancilla (`9 … 15`), the measurements (`16 … 29`) and the corrections
(`30 … 36`). -/
noncomputable def ecGate (l : ℕ) : KFam Reg :=
  if l = 0 then ⟨Fin 7 → F2, prepOp 1 (nrmz (zeroState css))⟩
  else if l = 1 then ⟨Fin 7 → F2, prepOp 2 (nrmz (plusState css))⟩
  else if l < 9 then KFam.unitFam (cxOp 1 0 (fin7 (l - 2)))
  else if l < 16 then KFam.unitFam (cxOp 0 2 (fin7 (l - 9)))
  else if l < 30 then ⟨F2 × (Fin 7 → F2), fun p => measOp (l - 16) p.1 p.2⟩
  else if l < 37 then KFam.unitFam (corrOp (fin7 (l - 30)))
  else KFam.one

/-- The qubits of the location `l` of the gadget. -/
def ecSupp (l : ℕ) : Finset ECQ :=
  if l = 0 then (univ.filter fun q : Fin 3 × Fin 7 => q.1 = 1).disjSum ∅
  else if l = 1 then (univ.filter fun q : Fin 3 × Fin 7 => q.1 = 2).disjSum ∅
  else if l < 9 then ({(1, fin7 (l - 2)), (0, fin7 (l - 2))} : Finset (Fin 3 × Fin 7)).disjSum ∅
  else if l < 16 then ({(0, fin7 (l - 9)), (2, fin7 (l - 9))} : Finset (Fin 3 × Fin 7)).disjSum ∅
  else if l < 30 then ({sV (l - 16)} : Finset (Fin 3 × Fin 7)).disjSum
    (univ.filter fun q : RIdx => idxR q = l - 16)
  else if l < 37 then ({(0, fin7 (l - 30))} : Finset (Fin 3 × Fin 7)).disjSum
    (univ.filter fun q : RIdx => q.2.2 = fin7 (l - 30))
  else ∅

/-- **A realization of the Steane EC gadget with block-local faults confined to `F`**
(Definitions 10.2, 10.3 with a persistent environment `Eb` per qubit of the level below): the maps
`f (a0 + l)` of the `37` locations `l` act on the qubits of the location and their environments,
and outside `F` they are ideal locations of their channels. -/
structure ECReal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (F : Finset ℕ) where
  /-- The maps at the locations of the level below. -/
  f : ℕ → KFam (Reg × (ECQ → Eb))
  /-- The first location of the gadget. -/
  a0 : ℕ
  /-- Every location acts on its qubits and their environments. -/
  loc_local : ∀ l < 37, ∀ k, IsBlockLocal ((f (a0 + l)).op k) (ecSupp l)
  /-- The locations outside `F` are ideal locations of their channels. -/
  loc_ideal : ∀ l < 37, l ∉ F → KFam.IdealOn (ecGate l) (f (a0 + l))

/-- **The Steane EC gadget of a realization**: the composition of its `37` locations. -/
noncomputable def ECReal.gad {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (R : ECReal Eb F) : KFam (Reg × (ECQ → Eb)) :=
  KFam.chain R.f R.a0 37

/-- The span of the product operators acting on the qubits of `S` is the algebra of the
operators supported on `S`. -/
theorem span_range_piKronecker_ite {ι : Type} [Fintype ι] [DecidableEq ι] (S : Finset ι) :
    Submodule.span ℂ (Set.range fun B : ι → Matrix F2 F2 ℂ =>
      piKronecker fun i => if i ∈ S then B i else 1) =
      (ManyBody.supportedOperators (fun _ : ι => F2) S).toSubmodule := by
  rw [ManyBody.supportedOperators_toSubmodule_eq_span]
  congr 1
  ext A
  constructor
  · rintro ⟨B, rfl⟩
    exact ⟨_, fun _ hi => ite_eq_right hi, rfl⟩
  · rintro ⟨m, hm, rfl⟩
    refine ⟨m, congrArg piKronecker (funext fun i => ?_)⟩
    by_cases hi : i ∈ S
    · exact ite_eq_left hi
    · rw [ite_eq_right hi, hm i hi]

/-- The product operators acting on the qubits of `T`. -/
def faultSet (T : Finset ECQ) : Set (Matrix Reg Reg ℂ) :=
  Set.range fun B : ECQ → Matrix F2 F2 ℂ => piKronecker fun q => if q ∈ T then B q else 1

/-- The environment slices of the maps at the location `l`. -/
noncomputable def locSet (F : Finset ℕ) (l : ℕ) : Set (Matrix Reg Reg ℂ) :=
  if l ∈ F then faultSet (ecSupp l) else Set.range (ecGate l).op

theorem esl_loc_mem {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ} (R : ECReal Eb F)
    {l : ℕ} (hl : l < 37) (k : (R.f (R.a0 + l)).idx) (e e' : ECQ → Eb) :
    esl e e' ((R.f (R.a0 + l)).op k) ∈ Submodule.span ℂ (locSet F l) := by
  by_cases hF : l ∈ F
  · rw [locSet, ite_eq_left hF, faultSet, HilbertMB.SteaneCh.span_range_piKronecker_ite]
    exact DepthOne.isSupportedOn_esl (R.loc_local l hl k) e e'
  · rw [locSet, ite_eq_right hF]
    obtain ⟨lab, A, hK, -⟩ := R.loc_ideal l hl hF
    rw [hK k, esl_kron]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lab k, rfl⟩)

theorem esl_gad_mem {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ} (R : ECReal Eb F)
    (p : R.gad.idx) (e e' : ECQ → Eb) :
    esl e e' (R.gad.op p) ∈ Submodule.span ℂ (prodSet (locSet F) 37) :=
  esl_chain_mem R.f R.a0 (locSet F) 37 (fun _ hl k e e' => esl_loc_mem R hl k e e') 37 le_rfl
    p e e'

/-! ### The gadget block by block -/

theorem prodUpTo_one' {X : Type} [Fintype X] [DecidableEq X] :
    ∀ n, prodUpTo (fun _ => (1 : Matrix X X ℂ)) n = 1
  | 0 => rfl
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_one' n, Matrix.one_mul]

theorem fin7_ne {t t' : ℕ} (ht : t < 7) (ht' : t' < 7) (h : t ≠ t') : fin7 t ≠ fin7 t' := by
  intro h'
  apply h
  have := congrArg Fin.val h'
  rwa [fin7_val_of_lt ht, fin7_val_of_lt ht'] at this

theorem piKron_disjSum_empty (S : Finset (Fin 3 × Fin 7)) (B : ECQ → Matrix F2 F2 ℂ) :
    (piKronecker fun q => if q ∈ S.disjSum (∅ : Finset RIdx) then B q else 1) =
      kr (piKronecker fun q => if q ∈ S then B (Sum.inl q) else 1) 1 := by
  rw [piKron_ECQ]
  refine congrArg₂ kr ?_ ?_
  · refine congrArg piKronecker ?_
    funext q
    simp only [Function.comp_apply, Finset.inl_mem_disjSum]
  · rw [← piKronecker_one]
    refine congrArg piKronecker ?_
    funext q
    simp only [Function.comp_apply, Finset.inr_mem_disjSum, Finset.notMem_empty, ite_false]

/-- **The transversal `CNOT`, one qubit pair at a time, without faults.** -/
theorem cx_chunk_ideal {c g : Fin 3} (h : c ≠ g) (Z : ℕ → Matrix Reg Reg ℂ)
    (hZ : ∀ t < 7, Z t = cxOp c g (fin7 t)) : prodUpTo Z 7 = kr (cnotMat c g) 1 := by
  rw [prodUpTo_congr hZ]
  simp only [cxOp]
  rw [prodUpTo_kr, prodUpTo_cx1 h, prodUpTo_one']

/-- **The transversal `CNOT` with one faulty qubit pair**: the fault after the ideal transversal
`CNOT`. -/
theorem cx_chunk_fault {c g : Fin 3} (h : c ≠ g) (Z : ℕ → Matrix Reg Reg ℂ) {t0 : ℕ}
    (ht0 : t0 < 7) (hZ : ∀ t < 7, t ≠ t0 → Z t = cxOp c g (fin7 t))
    (h0 : Z t0 ∈ faultSet ((({(c, fin7 t0), (g, fin7 t0)} : Finset (Fin 3 × Fin 7))).disjSum ∅)) :
    ∃ W : Matrix V V ℂ, ManyBody.IsSupportedOn W {(c, fin7 t0), (g, fin7 t0)} ∧
      prodUpTo Z 7 = kr (W * cnotMat c g) 1 := by
  obtain ⟨B, hB⟩ := h0
  simp only at hB
  rw [piKron_disjSum_empty] at hB
  set Xv := piKronecker fun q => if q ∈ ({(c, fin7 t0), (g, fin7 t0)} : Finset (Fin 3 × Fin 7)) then
    B (Sum.inl q) else 1
  have hXv : ManyBody.IsSupportedOn Xv {(c, fin7 t0), (g, fin7 t0)} :=
      (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
          ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  set W := Xv * cx1 c g (fin7 t0)
  have hW : ManyBody.IsSupportedOn W {(c, fin7 t0), (g, fin7 t0)} := hXv.mul (isSupportedOn_cx1 _)
  refine ⟨W, hW, ?_⟩
  set U : ℕ → Matrix Reg Reg ℂ := fun t => if t < 7 then cxOp c g (fin7 t) else 1
  have hZU : ∀ t < 7, Z t = Function.update U t0 (kr W 1 * U t0) t := by
    intro t ht
    by_cases htt : t = t0
    · subst htt
      rw [Function.update_self, ← hB]
      simp only [U, ite_eq_left ht, cxOp, kr_mul, Matrix.mul_one, W, Matrix.mul_assoc,
        cx1_mul_self h]
    · rw [Function.update_of_ne htt, hZ t ht htt]
      simp [U, ht]
  rw [prodUpTo_congr hZU, prodUpTo_update_mul U t0 (kr W 1) (fun t htt => ?_) 7, ite_eq_left ht0,
    prodUpTo_congr (fun t ht => show U t = cxOp c g (fin7 t) by simp [U, ht]),
    cx_chunk_ideal h _ (fun _ _ => rfl), kr_mul, Matrix.mul_one]
  by_cases ht : t < 7
  · simp only [U, ite_eq_left ht, cxOp, kr_mul, Matrix.mul_one]
    refine congrArg (kr · 1) ?_
    refine hW.commute_of_disjoint (isSupportedOn_cx1 (fin7 t)) ?_
    have hne := fin7_ne ht0 ht (Ne.symm htt)
    simp [Finset.disjoint_left, hne]
  · simp [U, ht]

theorem sV_eq_iff {t : ℕ} (ht : t < 14) (q : Fin 3 × Fin 7) : sV t = q ↔ idxV q = t := by
  obtain ⟨b, i⟩ := q
  have hi := i.isLt
  simp only [sV, idxV, fin7, Prod.mk.injEq, Fin.ext_iff]
  fin_cases b <;> by_cases h : t < 7 <;> simp [h] <;> omega

theorem idxR_lt (q : RIdx) : idxR q < 14 := by
  have h1 := q.1.isLt
  have h2 := q.2.1.isLt
  simp only [idxR]
  omega

/-- **The fourteen measurements**, each a product operator on its measured qubit and its seven
registers. -/
theorem meas_chunk (Z : ℕ → Matrix Reg Reg ℂ) (FV : ℕ → Matrix F2 F2 ℂ)
    (FR : ℕ → RIdx → Matrix F2 F2 ℂ)
    (hZ : ∀ t < 14, Z t = kr (piKronecker (Function.update (fun _ => 1) (sV t) (FV t)))
      (piKronecker fun q => if idxR q = t then FR t q else 1)) :
    prodUpTo Z 14 = kr (piKronecker fun q => if idxV q < 14 then FV (idxV q) else 1)
      (piKronecker fun q => FR (idxR q) q) := by
  rw [prodUpTo_congr hZ, prodUpTo_kr, prodUpTo_piKron, prodUpTo_piKron]
  refine congrArg₂ kr (congrArg piKronecker ?_) (congrArg piKronecker ?_)
  · funext q
    rw [← prodUpTo_ite_one]
    refine prodUpTo_congr fun t ht => ?_
    rw [Function.update_apply]
    by_cases h : q = sV t
    · rw [ite_eq_left h, ite_eq_left ((sV_eq_iff ht q).1 h.symm).symm, ← (sV_eq_iff ht q).1 h.symm]
    · rw [ite_eq_right h, ite_eq_right (fun h' => h ((sV_eq_iff ht q).2 h'.symm).symm)]
  · funext q
    rw [show FR (idxR q) q = if idxR q < 14 then FR (idxR q) q else 1 by
      rw [ite_eq_left (idxR_lt q)], ← prodUpTo_ite_one]
    refine prodUpTo_congr fun t _ => ?_
    by_cases h : idxR q = t
    · subst h
      simp
    · rw [ite_eq_right h, ite_eq_right (Ne.symm h)]

/-- **The seven corrections without faults.** -/
theorem corr_chunk_ideal (Z : ℕ → Matrix Reg Reg ℂ) (hZ : ∀ t < 7, Z t = corrOp (fin7 t)) :
    prodUpTo Z 7 = ctrl fun ρ => lift0 (Pauli.toMatrix (cpS ρ fun k => 0 ≤ k.val ∧
      k.val < 0 + 7)) := by
  rw [prodUpTo_congr hZ]
  simp only [corrOp]
  rw [prodUpTo_ctrl]
  refine congrArg ctrl ?_
  funext ρ
  rw [← prodUpTo_corr ρ 0 7 le_rfl]
  simp

/-- **The seven corrections with one faulty location `t0`.** -/
theorem corr_chunk_fault (Z : ℕ → Matrix Reg Reg ℂ) {t0 : ℕ} (ht0 : t0 < 7)
    (hZ : ∀ t < 7, t ≠ t0 → Z t = corrOp (fin7 t)) :
    prodUpTo Z 7 = ctrl (fun ρ => lift0 (Pauli.toMatrix (cpS ρ fun k => t0 + 1 ≤ k.val ∧
      k.val < t0 + 1 + (6 - t0)))) * Z t0 *
      ctrl (fun ρ => lift0 (Pauli.toMatrix (cpS ρ fun k => 0 ≤ k.val ∧ k.val < 0 + t0))) := by
  have e : prodUpTo Z 7 = prodUpTo Z (t0 + 1 + (6 - t0)) := by
    congr 1
    omega
  have hhi : prodUpTo (fun t => Z (t0 + 1 + t)) (6 - t0) = ctrl (fun ρ => lift0 (Pauli.toMatrix
      (cpS ρ fun k => t0 + 1 ≤ k.val ∧ k.val < t0 + 1 + (6 - t0)))) := by
    rw [prodUpTo_congr (Y' := fun t => corrOp (fin7 (t0 + 1 + t)))
      (fun t ht => hZ _ (by omega) (by omega))]
    simp only [corrOp]
    rw [prodUpTo_ctrl]
    congr 1
    funext ρ
    exact prodUpTo_corr ρ (t0 + 1) (6 - t0) (by omega)
  have hlo : prodUpTo Z t0 = ctrl (fun ρ => lift0 (Pauli.toMatrix
      (cpS ρ fun k => 0 ≤ k.val ∧ k.val < 0 + t0))) := by
    rw [prodUpTo_congr (Y' := fun t => corrOp (fin7 (0 + t)))
      (fun t ht => by rw [zero_add]; exact hZ _ (by omega) (by omega))]
    simp only [corrOp]
    rw [prodUpTo_ctrl]
    congr 1
    funext ρ
    exact prodUpTo_corr ρ 0 t0 (by omega)
  rw [e, prodUpTo_add, prodUpTo_succ, hhi, hlo, Matrix.mul_assoc]

/-! ### Slices of the gadget -/

theorem rslR_ctrl_mul_kr (P : Rg → Matrix V V ℂ) (A : Matrix V V ℂ) (B : Matrix Rg Rg ℂ)
    (r r' : Rg) : rslR r r' (ctrl P * kr A B) = B r r' • (P r * A) := by
  rw [rslR_mul, Finset.sum_eq_single r]
  · rw [rslR_ctrl, ite_eq_left rfl, rslR_kr, Matrix.mul_smul]
  · intro r'' _ h
    rw [rslR_ctrl, ite_eq_right (Ne.symm h), Matrix.zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem rslR_ctrl_kr_ctrl_kr (Phi Plo : Rg → Matrix V V ℂ) (A1 A : Matrix V V ℂ)
    (B1 B : Matrix Rg Rg ℂ) (r r' : Rg) :
    rslR r r' (ctrl Phi * kr A1 B1 * ctrl Plo * kr A B) =
      ∑ r'', (B1 r r'' * B r'' r') • (Phi r * A1 * Plo r'' * A) := by
  rw [Matrix.mul_assoc, Matrix.mul_assoc, rslR_mul, Finset.sum_eq_single r]
  · rw [rslR_ctrl, ite_eq_left rfl, rslR_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r'' _ => ?_
    rw [rslR_kr, rslR_ctrl_mul_kr]
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
    rw [mul_comm (B r'' r')]
  · intro r'' _ h
    rw [rslR_ctrl, ite_eq_right (Ne.symm h), Matrix.zero_mul]
  · intro h
    exact absurd (mem_univ _) h

theorem vsl_lift0_mul (a b a' b' : Fin 7 → F2) (pc : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (W : Matrix V V ℂ) : vsl a b a' b' (lift0 pc * W) = pc * (sel a b * W * inj a' b') := by
  rw [vsl_eq, ← Matrix.mul_assoc, sel, keep0_mul_lift0]
  simp only [Matrix.mul_assoc]

theorem tensor_nrmz (ζz ζp : (Fin 7 → F2) → ℂ) : ∃ c : ℂ,
    tensor (pairEquiv (Fin 7)) (nrmz ζz) (nrmz ζp) = c • tensor (pairEquiv (Fin 7)) ζz ζp :=
  ⟨_, by rw [nrmz, nrmz, tensor_smul_left, tensor_smul_right, smul_smul]⟩

/-! ### The locations of the gadget, decoded -/

theorem ecGate_zero : ecGate 0 = ⟨Fin 7 → F2, prepOp 1 (nrmz (zeroState css))⟩ := rfl

theorem ecGate_one : ecGate 1 = ⟨Fin 7 → F2, prepOp 2 (nrmz (plusState css))⟩ := rfl

theorem ecGate_cx1 {t : ℕ} (ht : t < 7) : ecGate (2 + t) = KFam.unitFam (cxOp 1 0 (fin7 t)) := by
  rw [ecGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem ecGate_cx2 {t : ℕ} (ht : t < 7) : ecGate (9 + t) = KFam.unitFam (cxOp 0 2 (fin7 t)) := by
  rw [ecGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ecGate_meas {t : ℕ} (ht : t < 14) :
    ecGate (16 + t) = ⟨F2 × (Fin 7 → F2), fun p => measOp t p.1 p.2⟩ := by
  rw [ecGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ecGate_corr {t : ℕ} (ht : t < 7) : ecGate (30 + t) = KFam.unitFam (corrOp (fin7 t)) := by
  rw [ecGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem ecSupp_cx1 {t : ℕ} (ht : t < 7) :
    ecSupp (2 + t) = ({(1, fin7 t), (0, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅ := by
  rw [ecSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem ecSupp_cx2 {t : ℕ} (ht : t < 7) :
    ecSupp (9 + t) = ({(0, fin7 t), (2, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅ := by
  rw [ecSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ecSupp_meas {t : ℕ} (ht : t < 14) :
    ecSupp (16 + t) = ({sV t} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => idxR q = t) := by
  rw [ecSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ecSupp_corr {t : ℕ} (ht : t < 7) :
    ecSupp (30 + t) = ({(0, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = fin7 t) := by
  rw [ecSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem locSet_ideal {F : Finset ℕ} {l : ℕ} {M : Matrix Reg Reg ℂ} (h : M ∈ locSet F l)
    (hl : l ∉ F) : M ∈ Set.range (ecGate l).op := by
  rw [locSet, ite_eq_right hl] at h
  exact h

theorem eq_of_mem_range_unitFam {X : Type} {M U : Matrix X X ℂ}
    (h : M ∈ Set.range (KFam.unitFam U).op) : M = U := by
  obtain ⟨_, rfl⟩ := h
  rfl

theorem locSet_fault {F : Finset ℕ} {l : ℕ} {M : Matrix Reg Reg ℂ} (h : M ∈ locSet F l)
    (hl : l ∈ F) : M ∈ faultSet (ecSupp l) := by
  rw [locSet, ite_eq_left hl] at h
  exact h

/-- The decomposition of the gadget into the preparations, the two transversal `CNOT`s, the
measurements and the corrections. -/
theorem prodUpTo_37 (Y : ℕ → Matrix Reg Reg ℂ) :
    prodUpTo Y 37 = prodUpTo (fun t => Y (30 + t)) 7 * (prodUpTo (fun t => Y (16 + t)) 14 *
      (prodUpTo (fun t => Y (9 + t)) 7 * (prodUpTo (fun t => Y (2 + t)) 7 * (Y 1 * Y 0)))) := by
  rw [show prodUpTo Y 37 = prodUpTo Y (30 + 7) from rfl, prodUpTo_add,
    show prodUpTo Y 30 = prodUpTo Y (16 + 14) from rfl, prodUpTo_add,
    show prodUpTo Y 16 = prodUpTo Y (9 + 7) from rfl, prodUpTo_add,
    show prodUpTo Y 9 = prodUpTo Y (2 + 7) from rfl, prodUpTo_add]
  rw [show prodUpTo Y 2 = Y 1 * (Y 0 * 1) from rfl, Matrix.mul_one]

/-! ### Consistent records -/

theorem wr_consistent {lab : ℕ → F2 × (Fin 7 → F2)} {r r' : Rg} {t0 : ℕ}
    {FB : RIdx → Matrix F2 F2 ℂ}
    (h : (piKronecker fun q => if idxR q = t0 then FB q else wrF (lab (idxR q)).1
      ((lab (idxR q)).2 q.2.2)) r r' ≠ 0) : ∀ q, idxR q ≠ t0 → r q = (lab (idxR q)).1 := by
  intro q hq
  rw [piKronecker_apply] at h
  have h1 := (Finset.prod_ne_zero_iff.1 h) q (mem_univ q)
  rw [ite_eq_right hq] at h1
  by_contra hne
  exact h1 (by simp [wrF, hne])

/-- **The corrections read from consistent copies of the records `m`, `m'`** are the correction
of `steaneEC`. -/
theorem lift0_cpS_eq (r : Rg) (m m' : Fin 7 → F2) (h0 : ∀ j k, r (0, j, k) = m j)
    (h1 : ∀ j k, r (1, j, k) = m' j) :
    lift0 (Pauli.toMatrix (cpS r fun k => 0 ≤ k.val ∧ k.val < 0 + 7)) =
      Pauli.toMatrix (steaneCorr checkMatrix checkMatrix (LinearCode.minWeightDecoder checkMatrix)
        (LinearCode.minWeightDecoder checkMatrix) m m') := by
  rw [steaneCorr, toMatrix_blockPauli_zero]
  refine congrArg lift0 (congrArg Pauli.toMatrix ?_)
  refine GenPauli.ext (funext fun k => ?_) (funext fun k => ?_) rfl
  · have e : (fun j => r (1, j, k)) = m' := funext fun j => h1 j k
    simp [cpS, corrX, e]
  · have e : (fun j => r (0, j, k)) = m := funext fun j => h0 j k
    simp [cpS, corrZ, e]

/-- **The target**: a fault on the data after the correction, the correction, the readout of the
ancillas and the rest of the circuit form a Kraus operator of `steaneEC`. -/
theorem pc_mul_contract (m m' : Fin 7 → F2) (g pc : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (hpc : lift0 pc = Pauli.toMatrix (steaneCorr checkMatrix checkMatrix
      (LinearCode.minWeightDecoder checkMatrix) (LinearCode.minWeightDecoder checkMatrix) m m'))
    (M2 G2 M1 G1 : Matrix V V ℂ) :
    g * pc * (contract (steaneEquiv (Fin 7)) m m' * (M2 * G2 * cnotMat 0 2 * M1 * G1 *
      cnotMat 1 0) * embedLin (tensor (pairEquiv (Fin 7)) (zeroState css) (plusState css))) =
      ecE m m' (lift0 g) M2 G2 M1 G1 := by
  rw [ecE, ← hpc, contract_eq_keep0]
  simp only [← Matrix.mul_assoc]
  rw [← keep0_mul_lift0, Matrix.mul_assoc _ (lift0 g), lift0_mul]

/-! ### The slices of the gadget, case by case -/

/-- The slices of the gadget when the corrections are fault free. -/
theorem core_ideal (Y : ℕ → Matrix Reg Reg ℂ) (Pc : Rg → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (AV T2 T1 T0 : Matrix V V ℂ) (BR : Matrix Rg Rg ℂ)
    (hC : prodUpTo (fun t => Y (30 + t)) 7 = ctrl fun ρ => lift0 (Pc ρ))
    (hM : prodUpTo (fun t => Y (16 + t)) 14 = kr AV BR)
    (h2 : prodUpTo (fun t => Y (9 + t)) 7 = kr T2 1)
    (h1 : prodUpTo (fun t => Y (2 + t)) 7 = kr T1 1) (h0 : Y 1 * Y 0 = kr T0 1)
    (a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Y 37)) =
      BR r r' • (Pc r * (sel a b * AV * T2 * T1 * (T0 * inj a' b'))) := by
  rw [prodUpTo_37, hC, hM, h2, h1, h0, kr_mul, kr_mul, kr_mul, rslR_ctrl_mul_kr]
  simp only [Matrix.mul_one]
  rw [vsl_smul, vsl_lift0_mul]
  simp only [Matrix.mul_assoc]

theorem prep_chunk {F : Finset ℕ} (h0 : 0 ∉ F) (h1 : 1 ∉ F) (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) : ∃ x y : Fin 7 → F2, Y 1 * Y 0 =
      kr (resetV 2 (nrmz (plusState css)) y * resetV 1 (nrmz (zeroState css)) x) 1 := by
  have hx0 := locSet_ideal (hY 0 (by norm_num)) h0
  have hy0 := locSet_ideal (hY 1 (by norm_num)) h1
  rw [ecGate_zero] at hx0
  rw [ecGate_one] at hy0
  obtain ⟨x, hx⟩ := hx0
  obtain ⟨y, hy⟩ := hy0
  refine ⟨x, y, ?_⟩
  rw [← hx, ← hy]
  dsimp only
  rw [prepOp, prepOp, kr_mul, Matrix.one_mul]

theorem cx1_chunk_ideal {F : Finset ℕ} (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) (hF : ∀ t < 7, 2 + t ∉ F) :
    prodUpTo (fun t => Y (2 + t)) 7 = kr (cnotMat 1 0) 1 := by
  refine cx_chunk_ideal (by decide) _ fun t ht => ?_
  have h := locSet_ideal (hY (2 + t) (by omega)) (hF t ht)
  rw [ecGate_cx1 ht] at h
  exact eq_of_mem_range_unitFam h

theorem cx2_chunk_ideal {F : Finset ℕ} (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) (hF : ∀ t < 7, 9 + t ∉ F) :
    prodUpTo (fun t => Y (9 + t)) 7 = kr (cnotMat 0 2) 1 := by
  refine cx_chunk_ideal (by decide) _ fun t ht => ?_
  have h := locSet_ideal (hY (9 + t) (by omega)) (hF t ht)
  rw [ecGate_cx2 ht] at h
  exact eq_of_mem_range_unitFam h

theorem corr_chunk_ideal' {F : Finset ℕ} (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) (hF : ∀ t < 7, 30 + t ∉ F) :
    prodUpTo (fun t => Y (30 + t)) 7 = ctrl fun ρ => lift0 (Pauli.toMatrix (cpS ρ fun k =>
      0 ≤ k.val ∧ k.val < 0 + 7)) := by
  refine corr_chunk_ideal _ fun t ht => ?_
  have h := locSet_ideal (hY (30 + t) (by omega)) (hF t ht)
  rw [ecGate_corr ht] at h
  exact eq_of_mem_range_unitFam h

/-- The labels (outcome, old values of the registers) of the ideal measurements. -/
theorem meas_labels {F : Finset ℕ} (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) :
    ∃ lab : ℕ → F2 × (Fin 7 → F2), ∀ t < 14, 16 + t ∉ F →
      Y (16 + t) = measOp t (lab t).1 (lab t).2 := by
  have : ∀ t, ∃ p : F2 × (Fin 7 → F2), t < 14 → 16 + t ∉ F →
      Y (16 + t) = measOp t p.1 p.2 := by
    intro t
    by_cases ht : t < 14
    · by_cases hF : 16 + t ∈ F
      · exact ⟨(0, 0), fun _ h => absurd hF h⟩
      · have h := locSet_ideal (hY (16 + t) (by omega)) hF
        rw [ecGate_meas ht] at h
        obtain ⟨k, hk⟩ := h
        exact ⟨k, fun _ _ => hk.symm⟩
    · exact ⟨(0, 0), fun h => absurd h ht⟩
  choose lab hlab using this
  exact ⟨lab, fun t ht hF => hlab t ht hF⟩

theorem measAV_eq (lab : ℕ → F2) :
    (piKronecker fun q => if idxV q < 14 then mF (idxV q) (lab (idxV q)) else 1) =
      piKronecker (measK (fun j => lab j.val) (fun j => lab (7 + j.val))) := by
  congr 1
  funext ⟨b, i⟩
  have hi := i.isLt
  fin_cases b
  · simp [idxV, measK]
  · simp [idxV, measK, mF, hi, show (i : ℕ) < 14 by omega]
  · simp [idxV, measK, mF, show 7 + (i : ℕ) < 14 by omega]

theorem wr_consistent' {lab : ℕ → F2 × (Fin 7 → F2)} {r r' : Rg}
    (h : (piKronecker fun q => wrF (lab (idxR q)).1 ((lab (idxR q)).2 q.2.2)) r r' ≠ 0) :
    ∀ q, r q = (lab (idxR q)).1 := by
  intro q
  rw [piKronecker_apply] at h
  have h1 := (Finset.prod_ne_zero_iff.1 h) q (mem_univ q)
  by_contra hne
  exact h1 (by simp [wrF, hne])

theorem embedLin_nrmz : ∃ c : ℂ, embedLin (tensor (pairEquiv (Fin 7)) (nrmz (zeroState css))
    (nrmz (plusState css))) = c • embedLin (tensor (pairEquiv (Fin 7)) (zeroState css)
      (plusState css)) := by
  obtain ⟨c, hc⟩ := tensor_nrmz (zeroState css) (plusState css)
  exact ⟨c, by rw [hc, map_smul]⟩

/-- **The slices of the fault-free gadget** are Kraus operators of `steaneEC` without faults. -/
theorem restSl_ideal {F : Finset ℕ} (h0 : 0 ∉ F) (h1 : 1 ∉ F) (hF : ∀ l < 37, l ∉ F)
    (Y : ℕ → Matrix Reg Reg ℂ) (hY : ∀ l < 37, Y l ∈ locSet F l) (a b a' b' : Fin 7 → F2)
    (r r' : Rg) (s : ℕ) :
    vsl a b a' b' (rslR r r' (prodUpTo Y 37)) ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  obtain ⟨x, y, hP⟩ := prep_chunk h0 h1 Y hY
  obtain ⟨lab, hlab⟩ := meas_labels Y hY
  have hM := meas_chunk (fun t => Y (16 + t)) (fun t => mF t (lab t).1)
    (fun t q => wrF (lab t).1 ((lab t).2 q.2.2)) (fun t ht => hlab t ht (hF _ (by omega)))
  set m : Fin 7 → F2 := fun j => (lab j.val).1
  set m' : Fin 7 → F2 := fun j => (lab (7 + j.val)).1
  rw [core_ideal Y _ _ _ _ _ _ (corr_chunk_ideal' Y hY fun t ht => hF _ (by omega)) hM
    (cx2_chunk_ideal Y hY fun t ht => hF _ (by omega))
    (cx1_chunk_ideal Y hY fun t ht => hF _ (by omega)) hP]
  by_cases hBR : (piKronecker fun q => wrF (lab (idxR q)).1 ((lab (idxR q)).2 q.2.2)) r r' = 0
  · rw [hBR, zero_smul]
    exact Submodule.zero_mem _
  have hcons := wr_consistent' hBR
  have hpc := lift0_cpS_eq r m m' (fun j k => by rw [hcons]; simp [idxR, m])
    (fun j k => by rw [hcons]; simp [idxR, m'])
  refine Submodule.smul_mem _ _ ?_
  rw [measAV_eq (fun t => (lab t).1), sel_mul_measAll, resetV_mul_inj]
  obtain ⟨c, hc⟩ := embedLin_nrmz
  rw [hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Submodule.smul_mem _ _ ?_
  have := pc_mul_contract m m' 1 _ hpc 1 1 1 1
  rw [Matrix.one_mul, lift0_one] at this
  convert ecE_one_mem m m' s using 1
  rw [← this]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rfl

/-! ### Pauli algebra for the faulty measurements and corrections -/

/-- A Pauli operator split into two factors, up to a phase. -/
theorem toMatrix_split {Q : Type} [Fintype Q] [DecidableEq Q] (w w' x z : Q → F2) :
    ∃ c : ℂ, Pauli.toMatrix (⟨w + x, w' + z, 0⟩ : Pauli Q) =
      c • (Pauli.toMatrix (⟨w, w', 0⟩ : Pauli Q) * Pauli.toMatrix (⟨x, z, 0⟩ : Pauli Q)) := by
  have e : (⟨w, w', 0⟩ : Pauli Q) * ⟨x, z, 0⟩ =
      ⟨w + x, w' + z, 0⟩ * GenPauli.scalar (F2.toPhase (w' ⬝ᵥ x)) := by
    rw [GenPauli.mul_scalar_eq]
    refine GenPauli.ext rfl rfl ?_
    simp
  rw [← map_mul, e, map_mul, Pauli.toMatrix_scalar, Matrix.mul_smul, Matrix.mul_one]
  refine ⟨(Complex.I ^ (F2.toPhase (w' ⬝ᵥ x)).val)⁻¹, ?_⟩
  rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ Complex.I_ne_zero), one_smul]

theorem toMatrix_conjTranspose_mul_self {Q : Type} [Fintype Q] [DecidableEq Q] (P : Pauli Q) :
    (Pauli.toMatrix P)ᴴ * Pauli.toMatrix P = 1 :=
  by
    have h := Pauli.toMatrix_mem_unitaryGroup P
    rw [Matrix.mem_unitaryGroup_iff'] at h
    exact h

/-- The `Z` operator on the qubit `j` of the `|0̄⟩` ancilla. -/
noncomputable def zOp (j : Fin 7) : Matrix V V ℂ :=
  Pauli.toMatrix (⟨0, Pi.single (1, j) 1, 0⟩ : Pauli (Fin 3 × Fin 7))

/-- The `X` operator on the qubit `j` of the `|+̄⟩` ancilla. -/
noncomputable def xOp (j : Fin 7) : Matrix V V ℂ :=
  Pauli.toMatrix (⟨Pi.single (2, j) 1, 0, 0⟩ : Pauli (Fin 3 × Fin 7))

theorem isSupportedOn_zOp (j : Fin 7) : ManyBody.IsSupportedOn (zOp j) {(1, j)} := by
  refine (Pauli.isSupportedOn_toMatrix _).mono fun q hq => ?_
  rw [GenPauli.mem_support] at hq
  by_contra h
  simp [show q ≠ (1, j) by simpa using h] at hq

theorem isSupportedOn_xOp (j : Fin 7) : ManyBody.IsSupportedOn (xOp j) {(2, j)} := by
  refine (Pauli.isSupportedOn_toMatrix _).mono fun q hq => ?_
  rw [GenPauli.mem_support] at hq
  by_contra h
  simp [show q ≠ (2, j) by simpa using h] at hq

theorem dot_single_one (j : Fin 7) (a : Fin 7 → F2) : Pi.single j 1 ⬝ᵥ a = a j := by
  simp [single_dotProduct]

/-- **A `Z` fault before the `X` measurement** flips the record. -/
theorem contract_mul_zOp (mX mZ : Fin 7 → F2) (j : Fin 7) :
    contract (steaneEquiv (Fin 7)) mX mZ * zOp j =
      contract (steaneEquiv (Fin 7)) (mX + Pi.single j 1) mZ := by
  rw [contract_eq_keep0, contract_eq_keep0]
  ext d v
  rw [Matrix.mul_apply, Finset.sum_eq_single v]
  · rw [zOp, Pauli.toMatrix_apply, ite_eq_left (by simp)]
    have hz : (Pi.single ((1 : Fin 3), j) (1 : F2) : Fin 3 × Fin 7 → F2) ⬝ᵥ v = b1 v j := by
      simp [single_dotProduct, b1]
    simp only [keep0, Matrix.of_apply, hz, hadRow_add_left, dot_single_one]
    have hs : sgn (b1 v j) = (-1) ^ (b1 v j).val := Pauli.phaseChar_toPhase _
    by_cases h0 : b0 v = d
    · rw [ite_eq_left h0, ite_eq_left h0, hs]
      simp [b1]
    · rw [ite_eq_right h0, ite_eq_right h0, zero_mul]
  · intro w _ hw
    rw [zOp, Pauli.toMatrix_apply, ite_eq_right (by simpa using hw), mul_zero]
  · intro h
    exact absurd (mem_univ _) h

/-- **An `X` fault before the `Z` measurement** flips the record. -/
theorem contract_mul_xOp (mX mZ : Fin 7 → F2) (j : Fin 7) :
    contract (steaneEquiv (Fin 7)) mX mZ * xOp j =
      contract (steaneEquiv (Fin 7)) mX (mZ + Pi.single j 1) := by
  rw [contract_eq_keep0, contract_eq_keep0]
  set xt : V := Pi.single ((2 : Fin 3), j) 1
  ext d v
  rw [Matrix.mul_apply, Finset.sum_eq_single (v + xt)]
  · rw [xOp, Pauli.toMatrix_apply, ite_eq_left rfl]
    have e0 : b0 (v + xt) = b0 v := funext fun i => by simp [b0, xt]
    have e1 : b1 (v + xt) = b1 v := funext fun i => by simp [b1, xt]
    have e2 : b2 (v + xt) = b2 v + Pi.single j 1 := funext fun i => by
      by_cases hi : i = j
      · subst hi
        simp [b2, xt]
      · simp [b2, xt, hi]
    have e3 : (b2 v + Pi.single j 1 = mZ) ↔ (b2 v = mZ + Pi.single j 1) := by
      constructor
      · rintro rfl
        rw [add_assoc, PauliFrame.f2_add_self, add_zero]
      · intro h
        rw [h, add_assoc, PauliFrame.f2_add_self, add_zero]
    simp only [keep0, Matrix.of_apply, e0, e1, e2, e3]
    simp
  · intro w _ hw
    rw [xOp, Pauli.toMatrix_apply, ite_eq_right hw, mul_zero]
  · intro h
    exact absurd (mem_univ _) h

theorem isSupportedOn_cnotMat02 :
    ManyBody.IsSupportedOn (cnotMat (ι := Fin 7) 0 2) (univ.filter fun q : Fin 3 × Fin 7 => q.1 ≠
        1) := by
  rw [cnotMat_eq_permM (by decide)]
  refine isSupportedOn_permM _ _ (fun τ q hq => ?_) (fun τ τ' he q hq => ?_)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hq
    simp [cnotMap, hq]
  · simp only [cnotMap]
    rw [he q hq, he (0, q.2) (by simp)]

theorem zOp_commute_cnotMat02 (j : Fin 7) : zOp j * cnotMat 0 2 = cnotMat 0 2 * zOp j :=
  (isSupportedOn_zOp j).commute_of_disjoint isSupportedOn_cnotMat02 (by simp)

theorem f2_eq_or (a v : F2) : a = v ∨ a = v + 1 := by
  rcases f2_cases a with rfl | rfl <;> rcases f2_cases v with rfl | rfl <;> decide

theorem f2_ne_add_one (v : F2) : v ≠ v + 1 := by
  rcases f2_cases v with rfl | rfl <;> decide

/-- **Inconsistent copies of one bit of the record** (Steane EC with one faulty measurement): the
decisions of the corrections read from the copies are those of one value `v` of the bit up to one
qubit, or exactly those of the other value. Only uses that the decoder returns words of weight at
most one. -/
theorem decision (D : (Fin 7 → F2) → Fin 7 → F2) (hD : ∀ μ, ∃ k1, ∀ k, k ≠ k1 → D μ k = 0)
    (m : Fin 7 → F2) (j : Fin 7) (α : Fin 7 → F2) (v : F2) :
    (∃ k0, ∀ k, k ≠ k0 → D (Function.update m j (α k)) k = D (Function.update m j v) k) ∨
      ∀ k, D (Function.update m j (α k)) k = D (Function.update m j (v + 1)) k := by
  obtain ⟨kv, hkv⟩ := hD (Function.update m j v)
  obtain ⟨kw, hkw⟩ := hD (Function.update m j (v + 1))
  by_cases h1 : α kv = v
  · refine Or.inl ⟨kw, fun k hk => ?_⟩
    rcases f2_eq_or (α k) v with h | h
    · rw [h]
    · rw [h, hkw k hk, hkv k fun hk' => f2_ne_add_one v (by rw [← h, hk', h1])]
  · by_cases h2 : α kw = v
    · refine Or.inl ⟨kv, fun k hk => ?_⟩
      rcases f2_eq_or (α k) v with h | h
      · rw [h]
      · rw [h, hkv k hk, hkw k fun hk' => f2_ne_add_one v (by rw [← h, hk', h2])]
    · refine Or.inr fun k => ?_
      rcases f2_eq_or (α k) v with h | h
      · have hk1 : k ≠ kv := fun hk => h1 (hk ▸ h)
        have hk2 : k ≠ kw := fun hk => h2 (hk ▸ h)
        rw [h, hkv k hk1, hkw k hk2]
      · rw [h]

theorem lift0_isSupportedOn {g : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {k : Fin 7}
    (hg : ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) g {k}) :
    ManyBody.IsSupportedOn (lift0 g) {(0, k)} := by
  rw [eq_piKron_update_of_isSupportedOn hg, ← piKron_block0]
  set f : Matrix F2 F2 ℂ := Matrix.of fun x y => g (Function.update 0 k x) (Function.update 0 k y)
  have e : (fun q : Fin 3 × Fin 7 => if q.1 = 0 then Function.update (fun _ : Fin 7 =>
      (1 : Matrix F2 F2 ℂ)) k f q.2 else 1) = fun q =>
      if q ∈ ({(0, k)} : Finset (Fin 3 × Fin 7)) then f else 1 := by
    funext ⟨b, i⟩
    by_cases hb : b = 0
    · subst hb
      by_cases hi : i = k
      · subst hi
        simp
      · simp [hi]
    · simp [hb]
  rw [e]
  exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then f else 1) _ from
      ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)

theorem isSupportedOn_cpS (ρ : Rg) (S : Fin 7 → Prop) [DecidablePred S] :
    ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) (Pauli.toMatrix (cpS ρ S))
      (univ.filter S) := by
  refine (Pauli.isSupportedOn_toMatrix _).mono fun k hk => ?_
  rw [GenPauli.mem_support] at hk
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_contra h
  simp [cpS, h] at hk

theorem cpS_congr_reg {r r'' : Rg} (S : Fin 7 → Prop) [DecidablePred S]
    (h : ∀ q : RIdx, S q.2.2 → r q = r'' q) : cpS r S = cpS r'' S := by
  refine GenPauli.ext (funext fun k => ?_) (funext fun k => ?_) rfl
  · by_cases hk : S k
    · have e : (fun j => r (1, j, k)) = fun j => r'' (1, j, k) := funext fun j => h _ hk
      simp [cpS, hk, corrX, e]
    · simp [cpS, hk]
  · by_cases hk : S k
    · have e : (fun j => r (0, j, k)) = fun j => r'' (0, j, k) := funext fun j => h _ hk
      simp [cpS, hk, corrZ, e]
    · simp [cpS, hk]

/-- **A fault on the correction of the data qubit `k`** moves past the other corrections. -/
theorem corr_fault_alg (r : Rg) {t0 : ℕ} (ht0 : t0 < 7)
    {af : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (haf : ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) af {fin7 t0}) :
    Pauli.toMatrix (cpS r fun i => t0 + 1 ≤ i.val ∧ i.val < t0 + 1 + (6 - t0)) * af *
      Pauli.toMatrix (cpS r fun i => 0 ≤ i.val ∧ i.val < 0 + t0) =
      (af * (Pauli.toMatrix (cpS r fun i => i = fin7 t0))ᴴ) *
        Pauli.toMatrix (cpS r fun i => 0 ≤ i.val ∧ i.val < 0 + 7) := by
  have hf := fin7_val_of_lt ht0
  have hfull : cpS r (fun i => 0 ≤ i.val ∧ i.val < 0 + 7) = cpS r (fun i => i = fin7 t0) *
      (cpS r (fun i => t0 + 1 ≤ i.val ∧ i.val < t0 + 1 + (6 - t0)) *
        cpS r (fun i => 0 ≤ i.val ∧ i.val < 0 + t0)) := by
    rw [cpS_mul _ _ _ (fun i h1 h2 => by omega), cpS_mul _ _ _ (fun i h1 h2 => by
      rcases h2 with h2 | h2
      · rw [h1, hf] at h2
        omega
      · rw [h1, hf] at h2
        omega)]
    refine cpS_congr r fun i => ?_
    have := i.isLt
    constructor
    · intro _
      by_cases hi : i.val = t0
      · exact Or.inl (Fin.ext (hi.trans hf.symm))
      · by_cases hi' : t0 < i.val
        · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
        · exact Or.inr (Or.inr ⟨by omega, by omega⟩)
    · intro _
      exact ⟨by omega, by omega⟩
  have hcomm : Pauli.toMatrix (cpS r fun i => t0 + 1 ≤ i.val ∧ i.val < t0 + 1 + (6 - t0)) * af =
      af * Pauli.toMatrix (cpS r fun i => t0 + 1 ≤ i.val ∧ i.val < t0 + 1 + (6 - t0)) := by
    refine (isSupportedOn_cpS r _).commute_of_disjoint haf ?_
    simp only [Finset.disjoint_singleton_right, Finset.mem_filter, Finset.mem_univ, true_and, hf]
    omega
  rw [hfull, map_mul, map_mul, hcomm, Matrix.mul_assoc af (Pauli.toMatrix _)ᴴ,
    ← Matrix.mul_assoc (Pauli.toMatrix _)ᴴ, toMatrix_conjTranspose_mul_self, Matrix.one_mul,
    Matrix.mul_assoc]

/-! ### One faulty measurement -/

/-- The full correction Pauli operator read from the registers. -/
theorem cpS_full (ρ : Rg) : cpS ρ (fun k => 0 ≤ k.val ∧ k.val < 0 + 7) =
    ⟨fun k => corrX ρ k, fun k => corrZ ρ k, 0⟩ := by
  refine GenPauli.ext (funext fun k => ?_) (funext fun k => ?_) rfl <;> simp [cpS]

theorem lift0_steane (x z : Fin 7 → F2) (mA mB : Fin 7 → F2)
    (hx : x = LinearCode.minWeightDecoder checkMatrix (checkMatrix *ᵥ mB))
    (hz : z = LinearCode.minWeightDecoder checkMatrix (checkMatrix *ᵥ mA)) :
    lift0 (Pauli.toMatrix (⟨x, z, 0⟩ : Pauli (Fin 7))) =
      Pauli.toMatrix (steaneCorr checkMatrix checkMatrix (LinearCode.minWeightDecoder checkMatrix)
        (LinearCode.minWeightDecoder checkMatrix) mA mB) := by
  rw [steaneCorr, toMatrix_blockPauli_zero, hx, hz]

theorem isSupportedOn_single_pauli (x z : Fin 7 → F2) (k0 : Fin 7) (hx : ∀ k, k ≠ k0 → x k = 0)
    (hz : ∀ k, k ≠ k0 → z k = 0) :
    ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) (Pauli.toMatrix (⟨x, z, 0⟩ : Pauli (Fin 7)))
      {k0} := by
  refine (Pauli.isSupportedOn_toMatrix _).mono fun k hk => ?_
  rw [GenPauli.mem_support] at hk
  by_contra h
  have h' : k ≠ k0 := by simpa using h
  simp [hx k h', hz k h'] at hk

theorem update_add_single (m : Fin 7 → F2) (j : Fin 7) (w : F2) :
    Function.update m j (w + 1) + Pi.single j 1 = Function.update m j w := by
  funext i
  by_cases hi : i = j
  · subst hi
    simp [add_assoc, PauliFrame.f2_add_self]
  · simp [hi]

/-- **A faulty measurement of the qubit `j` of the `|0̄⟩` ancilla**: the term of the ideal outcome
`w` of the faulty measurement, with the corrections read from inconsistent copies of the bit `j`, is
a Kraus operator of `steaneEC` with one fault. -/
theorem measA_term (r : Rg) (m m' : Fin 7 → F2) (j : Fin 7) (w : F2)
    (h0 : ∀ j' k, j' ≠ j → r (0, j', k) = m j') (h1 : ∀ j' k, r (1, j', k) = m' j')
    {s : ℕ} (hs : 1 ≤ s) :
    Pauli.toMatrix (cpS r fun k => 0 ≤ k.val ∧ k.val < 0 + 7) *
      (contract (steaneEquiv (Fin 7)) (Function.update m j w) m' * (cnotMat 0 2 *
        (cnotMat 1 0 * embedLin (tensor (pairEquiv (Fin 7)) (zeroState css) (plusState css))))) ∈
      Submodule.span ℂ (Stab.steaneECOps s) := by
  set D : (Fin 7 → F2) → Fin 7 → F2 := fun μ => LinearCode.minWeightDecoder checkMatrix
    (checkMatrix *ᵥ μ)
  have hX : (fun k => corrX r k) = D m' := funext fun k => by
    have e : (fun j' => r (1, j', k)) = m' := funext fun j' => h1 j' k
    simp [corrX, e, D]
  have hZ : (fun k => corrZ r k) = fun k => D (Function.update m j (r (0, j, k))) k :=
    funext fun k => by
      have e : (fun j' => r (0, j', k)) = Function.update m j (r (0, j, k)) := funext fun j' => by
        by_cases hj : j' = j
        · subst hj
          simp
        · rw [Function.update_of_ne hj, h0 j' k hj]
      simp [corrZ, e, D]
  rw [cpS_full, hX, hZ]
  rcases decision D (fun μ => decoder_eq_zero_off _) m j (fun k => r (0, j, k)) w with
    ⟨k0, hk0⟩ | hB
  · set zr := D (Function.update m j w)
    set w' : Fin 7 → F2 := (fun k => D (Function.update m j (r (0, j, k))) k) + zr
    have e : (⟨D m', fun k => D (Function.update m j (r (0, j, k))) k, 0⟩ : Pauli (Fin 7)) =
        ⟨0 + D m', w' + zr, 0⟩ := by
      refine GenPauli.ext (by simp) ?_ rfl
      simp only [w', add_assoc, PauliFrame.f2_add_self, add_zero]
    obtain ⟨c, hc⟩ := toMatrix_split 0 w' (D m') zr
    rw [e, hc, Matrix.smul_mul]
    refine Submodule.smul_mem _ _ ?_
    have hg := lift0_isSupportedOn (isSupportedOn_single_pauli 0 w' k0 (fun _ _ => rfl)
      (fun k hk => by simp only [w', Pi.add_apply]; rw [hk0 k hk, PauliFrame.f2_add_self]))
    have := pc_mul_contract (Function.update m j w) m' (Pauli.toMatrix (⟨0, w', 0⟩ : Pauli (Fin 7)))
      _ (lift0_steane (D m') zr _ _ rfl rfl) 1 1 1 1
    convert ecE_Cf_mem (Function.update m j w) m' hs k0 hg using 1
    rw [← this]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  · have e : (fun k => D (Function.update m j (r (0, j, k))) k) = D (Function.update m j (w + 1)) :=
      funext hB
    rw [e, ← update_add_single m j w, ← contract_mul_zOp]
    have := pc_mul_contract (Function.update m j (w + 1)) m' 1 _ (lift0_steane _ _ _ _ rfl rfl)
      1 1 (zOp j) 1
    rw [lift0_one] at this
    convert ecE_M1_mem (Function.update m j (w + 1)) m' hs j (isSupportedOn_zOp j) using 1
    rw [← this, Matrix.mul_assoc _ (zOp j), ← Matrix.mul_assoc (zOp j),
      zOp_commute_cnotMat02]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rfl

/-- **A faulty measurement of the qubit `j` of the `|+̄⟩` ancilla**, one ideal outcome `w`. -/
theorem measB_term (r : Rg) (m m' : Fin 7 → F2) (j : Fin 7) (w : F2)
    (h0 : ∀ j' k, r (0, j', k) = m j') (h1 : ∀ j' k, j' ≠ j → r (1, j', k) = m' j')
    {s : ℕ} (hs : 1 ≤ s) :
    Pauli.toMatrix (cpS r fun k => 0 ≤ k.val ∧ k.val < 0 + 7) *
      (contract (steaneEquiv (Fin 7)) m (Function.update m' j w) * (cnotMat 0 2 *
        (cnotMat 1 0 * embedLin (tensor (pairEquiv (Fin 7)) (zeroState css) (plusState css))))) ∈
      Submodule.span ℂ (Stab.steaneECOps s) := by
  set D : (Fin 7 → F2) → Fin 7 → F2 := fun μ => LinearCode.minWeightDecoder checkMatrix
    (checkMatrix *ᵥ μ)
  have hZ : (fun k => corrZ r k) = D m := funext fun k => by
    have e : (fun j' => r (0, j', k)) = m := funext fun j' => h0 j' k
    simp [corrZ, e, D]
  have hX : (fun k => corrX r k) = fun k => D (Function.update m' j (r (1, j, k))) k :=
    funext fun k => by
      have e : (fun j' => r (1, j', k)) = Function.update m' j (r (1, j, k)) := funext fun j' => by
        by_cases hj : j' = j
        · subst hj
          simp
        · rw [Function.update_of_ne hj, h1 j' k hj]
      simp [corrX, e, D]
  rw [cpS_full, hX, hZ]
  rcases decision D (fun μ => decoder_eq_zero_off _) m' j (fun k => r (1, j, k)) w with
    ⟨k0, hk0⟩ | hB
  · set xr := D (Function.update m' j w)
    set w' : Fin 7 → F2 := (fun k => D (Function.update m' j (r (1, j, k))) k) + xr
    have e : (⟨fun k => D (Function.update m' j (r (1, j, k))) k, D m, 0⟩ : Pauli (Fin 7)) =
        ⟨w' + xr, 0 + D m, 0⟩ := by
      refine GenPauli.ext ?_ (by simp) rfl
      simp only [w', add_assoc, PauliFrame.f2_add_self, add_zero]
    obtain ⟨c, hc⟩ := toMatrix_split w' 0 xr (D m)
    rw [e, hc, Matrix.smul_mul]
    refine Submodule.smul_mem _ _ ?_
    have hg := lift0_isSupportedOn (isSupportedOn_single_pauli w' 0 k0
      (fun k hk => by simp only [w', Pi.add_apply]; rw [hk0 k hk, PauliFrame.f2_add_self])
      (fun _ _ => rfl))
    have := pc_mul_contract m (Function.update m' j w) (Pauli.toMatrix (⟨w', 0, 0⟩ : Pauli (Fin 7)))
      _ (lift0_steane xr (D m) _ _ rfl rfl) 1 1 1 1
    convert ecE_Cf_mem m (Function.update m' j w) hs k0 hg using 1
    rw [← this]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  · have e : (fun k => D (Function.update m' j (r (1, j, k))) k) =
        D (Function.update m' j (w + 1)) := funext hB
    rw [e, ← update_add_single m' j w, ← contract_mul_xOp]
    have := pc_mul_contract m (Function.update m' j (w + 1)) 1 _ (lift0_steane _ _ _ _ rfl rfl)
      (xOp j) 1 1 1
    rw [lift0_one] at this
    convert ecE_M2_mem m (Function.update m' j (w + 1)) hs j (isSupportedOn_xOp j) using 1
    rw [← this]
    simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rfl

/-! ### The cases of one faulty location -/

/-- The slices of the gadget with fault-free measurements and corrections and the transversal
`CNOT`s followed by `W2`, `W1`. -/
theorem restSl_cx {F : Finset ℕ} (h0 : 0 ∉ F) (h1 : 1 ∉ F) (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) (hM : ∀ t < 14, 16 + t ∉ F) (hC : ∀ t < 7, 30 + t ∉ F)
    (W2 W1 : Matrix V V ℂ) (h2 : prodUpTo (fun t => Y (9 + t)) 7 = kr (W2 * cnotMat 0 2) 1)
    (h1' : prodUpTo (fun t => Y (2 + t)) 7 = kr (W1 * cnotMat 1 0) 1) {s : ℕ}
    (hmem : ∀ m m', ecE m m' (lift0 1) 1 W2 1 W1 ∈ Submodule.span ℂ (Stab.steaneECOps s))
    (a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Y 37)) ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  obtain ⟨x, y, hP⟩ := prep_chunk h0 h1 Y hY
  obtain ⟨lab, hlab⟩ := meas_labels Y hY
  have hMc := meas_chunk (fun t => Y (16 + t)) (fun t => mF t (lab t).1)
    (fun t q => wrF (lab t).1 ((lab t).2 q.2.2)) (fun t ht => hlab t ht (hM t ht))
  set m : Fin 7 → F2 := fun j => (lab j.val).1
  set m' : Fin 7 → F2 := fun j => (lab (7 + j.val)).1
  rw [core_ideal Y _ _ _ _ _ _ (corr_chunk_ideal' Y hY hC) hMc h2 h1' hP]
  by_cases hBR : (piKronecker fun q => wrF (lab (idxR q)).1 ((lab (idxR q)).2 q.2.2)) r r' = 0
  · rw [hBR, zero_smul]
    exact Submodule.zero_mem _
  have hcons := wr_consistent' hBR
  have hpc := lift0_cpS_eq r m m' (fun j k => by rw [hcons]; simp [idxR, m])
    (fun j k => by rw [hcons]; simp [idxR, m'])
  refine Submodule.smul_mem _ _ ?_
  rw [measAV_eq (fun t => (lab t).1), sel_mul_measAll, resetV_mul_inj]
  obtain ⟨c, hc⟩ := embedLin_nrmz
  rw [hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Submodule.smul_mem _ _ ?_
  have := pc_mul_contract m m' 1 _ hpc 1 W2 1 W1
  convert hmem m m' using 1
  rw [← this]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rfl

theorem fault_form_meas {M : Matrix Reg Reg ℂ} {t0 : ℕ}
    (h : M ∈ faultSet (({sV t0} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => idxR q = t0))) :
    ∃ (f : Matrix F2 F2 ℂ) (B : RIdx → Matrix F2 F2 ℂ),
      M = kr (piKronecker (Function.update (fun _ => 1) (sV t0) f))
        (piKronecker fun q => if idxR q = t0 then B q else 1) := by
  obtain ⟨B, rfl⟩ := h
  refine ⟨B (Sum.inl (sV t0)), fun q => B (Sum.inr q), ?_⟩
  simp only
  rw [piKron_ECQ]
  congr 2
  · funext q
    by_cases hq : q = sV t0
    · subst hq
      simp
    · simp [hq]
  · funext q
    simp

theorem measV_pt (lab : ℕ → F2) (q : Fin 3 × Fin 7) :
    (if idxV q < 14 then mF (idxV q) (lab (idxV q)) else 1) =
      measK (fun j => lab j.val) (fun j => lab (7 + j.val)) q := by
  obtain ⟨b, i⟩ := q
  have hi := i.isLt
  fin_cases b
  · simp [idxV, measK]
  · simp [idxV, measK, mF, hi, show (i : ℕ) < 14 by omega]
  · simp [idxV, measK, mF, show 7 + (i : ℕ) < 14 by omega]

theorem measAV_update (lab : ℕ → F2) {t0 : ℕ} (ht0 : t0 < 14) (f : Matrix F2 F2 ℂ) :
    (piKronecker fun q => if idxV q < 14 then Function.update (fun t => mF t (lab t)) t0 f (idxV q)
      else 1) = piKronecker (Function.update (measK (fun j => lab j.val) (fun j => lab (7 + j.val)))
        (sV t0) f) := by
  congr 1
  funext q
  by_cases hq : q = sV t0
  · have h := (sV_eq_iff ht0 q).1 hq.symm
    rw [hq, Function.update_self, ← hq, h, ite_eq_left ht0, Function.update_self]
  · have h : idxV q ≠ t0 := fun h' => hq ((sV_eq_iff ht0 q).2 h').symm
    rw [Function.update_of_ne hq, ← measV_pt]
    by_cases h14 : idxV q < 14
    · rw [ite_eq_left h14, ite_eq_left h14, Function.update_of_ne h]
    · rw [ite_eq_right h14, ite_eq_right h14]

theorem vsl_sum {ι : Type} (s : Finset ι) (a b a' b' : Fin 7 → F2) (X : ι → Matrix V V ℂ) :
    vsl a b a' b' (∑ i ∈ s, X i) = ∑ i ∈ s, vsl a b a' b' (X i) := by
  ext d d'
  simp [vsl, Matrix.sum_apply]

/-- **One faulty measurement.** -/
theorem restSl_meas {F : Finset ℕ} (h0 : 0 ∉ F) (h1 : 1 ∉ F) (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) {t0 : ℕ} (ht0 : t0 < 14) (hF0 : 16 + t0 ∈ F)
    (hF : ∀ l, l ≠ 16 + t0 → l ∉ F) {s : ℕ} (hs : 1 ≤ s) (a b a' b' : Fin 7 → F2)
    (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Y 37)) ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  obtain ⟨x, y, hP⟩ := prep_chunk h0 h1 Y hY
  obtain ⟨lab, hlab⟩ := meas_labels Y hY
  have hfault := locSet_fault (hY (16 + t0) (by omega)) hF0
  rw [ecSupp_meas ht0] at hfault
  obtain ⟨f, B, hf⟩ := fault_form_meas hfault
  have hMc := meas_chunk (fun t => Y (16 + t))
    (Function.update (fun t => mF t (lab t).1) t0 f)
    (Function.update (fun t q => wrF (lab t).1 ((lab t).2 q.2.2)) t0 B) (fun t ht => by
      by_cases htt : t = t0
      · subst htt
        rw [Function.update_self, Function.update_self]
        exact hf
      · rw [Function.update_of_ne htt, Function.update_of_ne htt]
        exact hlab t ht (hF _ (by omega)))
  set m : Fin 7 → F2 := fun j => (lab j.val).1
  set m' : Fin 7 → F2 := fun j => (lab (7 + j.val)).1
  rw [core_ideal Y _ _ _ _ _ _ (corr_chunk_ideal' Y hY fun t ht => hF _ (by omega)) hMc
    (cx2_chunk_ideal Y hY fun t ht => hF _ (by omega))
    (cx1_chunk_ideal Y hY fun t ht => hF _ (by omega)) hP]
  set BR := piKronecker fun q => Function.update (fun t q => wrF (lab t).1 ((lab t).2 q.2.2)) t0 B
    (idxR q) q
  by_cases hBR : BR r r' = 0
  · rw [hBR, zero_smul]
    exact Submodule.zero_mem _
  have hcons : ∀ q, idxR q ≠ t0 → r q = (lab (idxR q)).1 := by
    intro q hq
    simp only [BR, piKronecker_apply] at hBR
    have h := (Finset.prod_ne_zero_iff.1 hBR) q (mem_univ q)
    rw [Function.update_of_ne hq] at h
    by_contra hne
    exact h (by simp [wrF, hne])
  refine Submodule.smul_mem _ _ ?_
  rw [measAV_update (fun t => (lab t).1) ht0, resetV_mul_inj]
  obtain ⟨c, hc⟩ := embedLin_nrmz
  rw [hc]
  by_cases hA : t0 < 7
  · have hsv : sV t0 = (1, fin7 t0) := by simp [sV, hA]
    rw [hsv, sel_mul_measK_update_one]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    refine Submodule.smul_mem _ _ ?_
    refine measA_term r m m' (fin7 t0) w (fun j' k hj => ?_) (fun j' k => ?_) hs
    · rw [hcons]
      · simp [idxR, m]
      · simp only [idxR]
        intro h
        apply hj
        apply Fin.ext
        rw [fin7_val_of_lt hA]
        simp at h
        omega
    · rw [hcons]
      · simp [idxR, m']
      · simp only [idxR]
        simp
        omega
  · have hsv : sV t0 = (2, fin7 t0) := by simp [sV, hA]
    rw [hsv, sel_mul_measK_update_two]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    refine Submodule.smul_mem _ _ ?_
    rw [Matrix.sum_mul, Matrix.mul_sum]
    refine Submodule.sum_mem _ fun w _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul]
    refine Submodule.smul_mem _ _ ?_
    have hf7 : (fin7 t0).val = t0 - 7 := by simp [fin7]; omega
    refine measB_term r m m' (fin7 t0) w (fun j' k => ?_) (fun j' k hj => ?_) hs
    · rw [hcons]
      · simp [idxR, m]
      · simp only [idxR]
        simp
        omega
    · rw [hcons]
      · simp [idxR, m']
      · simp only [idxR]
        intro h
        apply hj
        apply Fin.ext
        rw [hf7]
        simp at h
        omega

theorem fault_form_corr {M : Matrix Reg Reg ℂ} {k : Fin 7}
    (h : M ∈ faultSet (({(0, k)} : Finset (Fin 3 × Fin 7)).disjSum
      (univ.filter fun q : RIdx => q.2.2 = k))) :
    ∃ (af : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (B : RIdx → Matrix F2 F2 ℂ),
      ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2) af {k} ∧
      M = kr (lift0 af) (piKronecker fun q => if q.2.2 = k then B q else 1) := by
  obtain ⟨B, rfl⟩ := h
  refine ⟨piKronecker fun i => if i ∈ ({k} : Finset (Fin 7)) then B (Sum.inl (0, k)) else 1,
    fun q => B (Sum.inr q), (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else
        1) _ from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi), ?_⟩
  simp only
  rw [piKron_ECQ, ← piKron_block0]
  congr 2
  · funext ⟨b, i⟩
    by_cases hb : b = 0
    · subst hb
      by_cases hi : i = k
      · subst hi
        simp
      · simp [hi]
    · simp [hb]
  · funext q
    simp

/-- **One faulty correction.** -/
theorem restSl_corr {F : Finset ℕ} (h0 : 0 ∉ F) (h1 : 1 ∉ F) (Y : ℕ → Matrix Reg Reg ℂ)
    (hY : ∀ l < 37, Y l ∈ locSet F l) {t0 : ℕ} (ht0 : t0 < 7) (hF0 : 30 + t0 ∈ F)
    (hF : ∀ l, l ≠ 30 + t0 → l ∉ F) {s : ℕ} (hs : 1 ≤ s) (a b a' b' : Fin 7 → F2)
    (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Y 37)) ∈ Submodule.span ℂ (Stab.steaneECOps s) := by
  obtain ⟨x, y, hP⟩ := prep_chunk h0 h1 Y hY
  obtain ⟨lab, hlab⟩ := meas_labels Y hY
  have hMc := meas_chunk (fun t => Y (16 + t)) (fun t => mF t (lab t).1)
    (fun t q => wrF (lab t).1 ((lab t).2 q.2.2)) (fun t ht => hlab t ht (hF _ (by omega)))
  set m : Fin 7 → F2 := fun j => (lab j.val).1
  set m' : Fin 7 → F2 := fun j => (lab (7 + j.val)).1
  have hfault := locSet_fault (hY (30 + t0) (by omega)) hF0
  rw [ecSupp_corr ht0] at hfault
  obtain ⟨af, Bq, haf, hYk⟩ := fault_form_corr hfault
  have hCR := corr_chunk_fault (fun t => Y (30 + t)) ht0 (fun t ht htt => by
    have h := locSet_ideal (hY (30 + t) (by omega)) (hF _ (by omega))
    rw [ecGate_corr ht] at h
    exact eq_of_mem_range_unitFam h)
  rw [prodUpTo_37, hCR, hMc, cx2_chunk_ideal Y hY fun t ht => hF _ (by omega),
    cx1_chunk_ideal Y hY fun t ht => hF _ (by omega), hP, kr_mul, kr_mul, kr_mul, hYk,
    Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, rslR_ctrl_kr_ctrl_kr, vsl_sum]
  refine Submodule.sum_mem _ fun r'' _ => ?_
  rw [vsl_smul]
  set BR := piKronecker fun q => wrF (lab (idxR q)).1 ((lab (idxR q)).2 q.2.2)
  by_cases hz : (piKronecker fun q => if q.2.2 = fin7 t0 then Bq q else 1) r r'' * BR r'' r' = 0
  · rw [hz, zero_smul]
    exact Submodule.zero_mem _
  obtain ⟨hz1, hz2⟩ := mul_ne_zero_iff.1 hz
  have hoff : ∀ q : RIdx, q.2.2 ≠ fin7 t0 → r q = r'' q := by
    intro q hq
    rw [piKronecker_apply] at hz1
    have h := (Finset.prod_ne_zero_iff.1 hz1) q (mem_univ q)
    rw [ite_eq_right hq] at h
    by_contra hne
    exact h (by simp [hne])
  have hcons := wr_consistent' hz2
  have hpc := lift0_cpS_eq r'' m m' (fun j k => by rw [hcons]; simp [idxR, m])
    (fun j k => by rw [hcons]; simp [idxR, m'])
  refine Submodule.smul_mem _ _ ?_
  have hf := fin7_val_of_lt ht0
  rw [cpS_congr_reg (r'' := r'') _ (fun q hq => hoff q (fun h => by rw [h, hf] at hq; omega)),
    lift0_mul, lift0_mul, corr_fault_alg r'' ht0 haf, vsl_lift0_mul]
  have hA : ∀ (AV T0 : Matrix V V ℂ), sel a b * (AV * (cnotMat 0 2 * (cnotMat 1 0 * T0))) *
      inj a' b' = sel a b * AV * (cnotMat 0 2 * (cnotMat 1 0 * (T0 * inj a' b'))) := by
    intro AV T0
    simp only [Matrix.mul_assoc]
  rw [hA, measAV_eq (fun t => (lab t).1), sel_mul_measAll, resetV_mul_inj]
  obtain ⟨c, hc⟩ := embedLin_nrmz
  rw [hc]
  simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  refine Submodule.smul_mem _ _ ?_
  have hpk : ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2)
      (Pauli.toMatrix (cpS r'' fun i => i = fin7 t0))ᴴ {fin7 t0} :=
    ((isSupportedOn_cpS r'' _).mono (fun i hi => by simpa using hi)).conjTranspose
  have := pc_mul_contract m m' (af * (Pauli.toMatrix (cpS r'' fun i => i = fin7 t0))ᴴ) _ hpc
    1 1 1 1
  convert ecE_Cf_mem m m' hs (fin7 t0) (lift0_isSupportedOn (haf.mul hpk)) using 1
  rw [← this]
  simp only [Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rfl

/-! ### The main theorem on the slices -/

/-- **The slices of the composite operators of the gadget with at most one faulty location
(not a preparation)** are combinations of Kraus operators of `steaneEC` with as many faults. -/
theorem restSl_mem {F : Finset ℕ} (hF1 : F.card ≤ 1) (h0 : 0 ∉ F) (h1 : 1 ∉ F)
    (Y : ℕ → Matrix Reg Reg ℂ) (hY : ∀ l < 37, Y l ∈ locSet F l) (a b a' b' : Fin 7 → F2)
    (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Y 37)) ∈ Submodule.span ℂ (Stab.steaneECOps F.card) := by
  by_cases hall : ∀ l < 37, l ∉ F
  · exact restSl_ideal h0 h1 hall Y hY a b a' b' r r' _
  push Not at hall
  obtain ⟨l0, hl0, hF0⟩ := hall
  have hF : ∀ l, l ≠ l0 → l ∉ F := fun l hl hlF => hl (Finset.card_le_one.1 hF1 l hlF l0 hF0)
  have hs : 1 ≤ F.card := Finset.card_pos.2 ⟨l0, hF0⟩
  have hne0 : l0 ≠ 0 := fun h => h0 (h ▸ hF0)
  have hne1 : l0 ≠ 1 := fun h => h1 (h ▸ hF0)
  by_cases hc1 : l0 < 9
  · obtain ⟨t0, rfl⟩ : ∃ t0, l0 = 2 + t0 := ⟨l0 - 2, by omega⟩
    have hfault := locSet_fault (hY (2 + t0) hl0) hF0
    rw [ecSupp_cx1 (by omega)] at hfault
    obtain ⟨W, hW, hch⟩ := cx_chunk_fault (c := 1) (g := 0) (by decide) (fun t => Y (2 + t))
      (by omega : t0 < 7) (fun t ht htt => by
        have h := locSet_ideal (hY (2 + t) (by omega)) (hF _ (by omega))
        rw [ecGate_cx1 ht] at h
        exact eq_of_mem_range_unitFam h) hfault
    refine restSl_cx h0 h1 Y hY (fun t _ => hF _ (by omega)) (fun t _ => hF _ (by omega)) 1 W
      (by rw [Matrix.one_mul]; exact cx2_chunk_ideal Y hY fun t _ => hF _ (by omega)) hch
      (fun m m' => ?_) a b a' b' r r'
    rw [lift0_one]
    exact ecE_G1_mem m m' hs _ (by rwa [Finset.pair_comm])
  by_cases hc2 : l0 < 16
  · obtain ⟨t0, rfl⟩ : ∃ t0, l0 = 9 + t0 := ⟨l0 - 9, by omega⟩
    have hfault := locSet_fault (hY (9 + t0) hl0) hF0
    rw [ecSupp_cx2 (by omega)] at hfault
    obtain ⟨W, hW, hch⟩ := cx_chunk_fault (c := 0) (g := 2) (by decide) (fun t => Y (9 + t))
      (by omega : t0 < 7) (fun t ht htt => by
        have h := locSet_ideal (hY (9 + t) (by omega)) (hF _ (by omega))
        rw [ecGate_cx2 ht] at h
        exact eq_of_mem_range_unitFam h) hfault
    refine restSl_cx h0 h1 Y hY (fun t _ => hF _ (by omega)) (fun t _ => hF _ (by omega)) W 1
      hch (by rw [Matrix.one_mul]; exact cx1_chunk_ideal Y hY fun t _ => hF _ (by omega))
      (fun m m' => ?_) a b a' b' r r'
    rw [lift0_one]
    exact ecE_G2_mem m m' hs _ hW
  by_cases hc3 : l0 < 30
  · obtain ⟨t0, rfl⟩ : ∃ t0, l0 = 16 + t0 := ⟨l0 - 16, by omega⟩
    exact restSl_meas h0 h1 Y hY (by omega) hF0 hF hs a b a' b' r r'
  · obtain ⟨t0, rfl⟩ : ∃ t0, l0 = 30 + t0 := ⟨l0 - 30, by omega⟩
    exact restSl_corr h0 h1 Y hY (by omega) hF0 hF hs a b a' b' r r'

/-! ### The gadget on the block with its environments -/

/-- The register of the block other than its data qubits: the ancilla blocks, the classical
registers and the environments of all the qubits of the gadget. -/
abbrev EnvE (Eb : Type) : Type := ((Fin 7 → F2) × (Fin 7 → F2) × Rg) × (ECQ → Eb)

noncomputable instance (Eb : Type) : DecidableEq (EnvE Eb) := Classical.decEq _

/-- The register of the level below as the data qubits of the block times the rest. -/
def blkEquiv (Eb : Type) : (Fin 7 → F2) × EnvE Eb ≃ Reg × (ECQ → Eb) where
  toFun p := (Sum.elim (gl p.1 p.2.1.1 p.2.1.2.1) p.2.1.2.2, p.2.2)
  invFun σ := (b0 (σ.1 ∘ Sum.inl), ((b1 (σ.1 ∘ Sum.inl), b2 (σ.1 ∘ Sum.inl), σ.1 ∘ Sum.inr), σ.2))
  left_inv p := by
    obtain ⟨d, ⟨a, b, r⟩, e⟩ := p
    simp [Sum.elim_comp_inl, Sum.elim_comp_inr]
  right_inv σ := by
    obtain ⟨v, e⟩ := σ
    simp only [Prod.mk.injEq, and_true]
    rw [gl_b, Sum.elim_comp_inl_inr]

/-- An operator of the level below, on the data qubits of the block times the rest. -/
def blkOp {Eb : Type} (N : Matrix (Reg × (ECQ → Eb)) (Reg × (ECQ → Eb)) ℂ) :
    Matrix ((Fin 7 → F2) × EnvE Eb) ((Fin 7 → F2) × EnvE Eb) ℂ :=
  N.submatrix (blkEquiv Eb) (blkEquiv Eb)

theorem esl_blkOp {Eb : Type} (N : Matrix (Reg × (ECQ → Eb)) (Reg × (ECQ → Eb)) ℂ)
    (a b a' b' : Fin 7 → F2) (r r' : Rg) (e e' : ECQ → Eb) :
    esl ((a, b, r), e) ((a', b', r'), e') (blkOp N) = vsl a b a' b' (rslR r r' (esl e e' N)) :=
  rfl

/-- **Discharging the hypothesis of `Stab.steaneEC_envExt_isECb`** (the analogue of
`DepthOne.tsl_chain_mem` for the Steane EC gadget): for every realization of the gadget with
block-local faults on at most one location, not an ancilla preparation, the slices of every Kraus
operator of the gadget between configurations of the ancillas, the classical registers and the
environments are combinations of Kraus operators of `steaneEC` with as many faulty locations. -/
theorem esl_gad_mem_steaneECOps {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (R : ECReal Eb F) (hF1 : F.card ≤ 1) (h0 : 0 ∉ F) (h1 : 1 ∉ F) (p : R.gad.idx)
    (u u' : EnvE Eb) :
    esl u u' (blkOp (R.gad.op p)) ∈ Submodule.span ℂ (Stab.steaneECOps F.card) := by
  obtain ⟨⟨a, b, r⟩, e⟩ := u
  obtain ⟨⟨a', b', r'⟩, e'⟩ := u'
  rw [esl_blkOp]
  have h := esl_gad_mem R p e e'
  generalize esl e e' (R.gad.op p) = M at h
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨Y, hY, rfl⟩ := hx
    exact restSl_mem hF1 h0 h1 Y hY a b a' b' r r'
  | zero =>
    have : vsl a b a' b' (rslR r r' 0) = 0 := by ext; rfl
    rw [this]
    exact Submodule.zero_mem _
  | add x y _ _ hx hy =>
    rw [rslR_add, vsl_add]
    exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    rw [rslR_smul, vsl_smul]
    exact Submodule.smul_mem _ c hx

/-- The fault count of the gadget: a faulty preparation of an encoded ancilla counts as a fault on
each of its seven qubits. -/
def ecWeight (F : Finset ℕ) : ℕ := F.card + 6 * (F.filter fun l => l < 2).card

theorem isECb_of_lt {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb]
    [Fintype Rb] [DecidableEq Rb] (Q : BlockCode Y Lb Rb) {t s : ℕ} (h : t < s)
    (N : Matrix Y Y ℂ) : Q.IsECb t N s :=
  ⟨fun hs => absurd hs (by omega), fun _ hr => absurd hr (by omega)⟩

/-- **The Steane EC gadget written as channel locations of the level below satisfies the decoded
ECRP and ECCP of the Steane code with the ancillas, the classical registers and the environments
carried in the syndrome register** (Theorem 12.5 with Definitions 10.2, 10.3 and 10.17, 10.18,
`t = 1`), with the fault count `ecWeight F` (a faulty preparation of an encoded ancilla counts as
seven faults). -/
theorem ecGad_isECb {κ : Type} [Fintype κ] [DecidableEq κ] {Fr : Steane713.code.Frame (Fin 1) κ}
    {z : Fr.toLogicalFrame.ZeroState} (hMin : Fr.IsMinWeight) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (e₀ : EnvE Eb) {F : Finset ℕ} (R : ECReal Eb F) (p : R.gad.idx) :
    ((Stab.blockCode Fr z).envExt (EnvE Eb) e₀).IsECb 1 (blkOp (R.gad.op p)) (ecWeight F) := by
  by_cases hw : ecWeight F ≤ 1
  · have hF1 : F.card ≤ 1 := by unfold ecWeight at hw; omega
    have hprep : (F.filter fun l => l < 2).card = 0 := by unfold ecWeight at hw; omega
    have h0 : 0 ∉ F := fun h => by
      rw [Finset.card_eq_zero] at hprep
      have : 0 ∈ F.filter fun l => l < 2 := Finset.mem_filter.2 ⟨h, by norm_num⟩
      rw [hprep] at this
      exact Finset.notMem_empty _ this
    have h1 : 1 ∉ F := fun h => by
      rw [Finset.card_eq_zero] at hprep
      have : 1 ∈ F.filter fun l => l < 2 := Finset.mem_filter.2 ⟨h, by norm_num⟩
      rw [hprep] at this
      exact Finset.notMem_empty _ this
    have hw' : ecWeight F = F.card := by unfold ecWeight; omega
    rw [hw']
    exact Stab.steaneEC_envExt_isECb hMin e₀ fun u u' =>
      esl_gad_mem_steaneECOps R hF1 h0 h1 p u u'
  · exact isECb_of_lt _ (t := 1) (s := ecWeight F) (by omega) _

/-! ### The ideal locations act on their qubits; a realization exists -/

theorem kr_isSupportedOn {A : Matrix V V ℂ} {B : Matrix Rg Rg ℂ} {SV : Finset (Fin 3 × Fin 7)}
    {SR : Finset RIdx} (hA : ManyBody.IsSupportedOn A SV) (hB : ManyBody.IsSupportedOn B SR) :
    ManyBody.IsSupportedOn (kr A B) (SV.disjSum SR) := by
  refine ⟨fun σ τ ⟨q, hq, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [kr_apply]
    rcases q with q | q
    · rw [hA.apply_eq_zero (σ := σ ∘ Sum.inl) (τ := τ ∘ Sum.inl) (v := q) (by simpa using hq) hne,
        zero_mul]
    · rw [hB.apply_eq_zero (σ := σ ∘ Sum.inr) (τ := τ ∘ Sum.inr) (v := q) (by simpa using hq) hne,
        mul_zero]
  · rw [kr_apply, kr_apply]
    congr 1
    · exact hA.2 _ _ _ _ (fun v hv => h1 (Sum.inl v) (by simpa using hv))
        (fun v hv => h2 (Sum.inl v) (by simpa using hv))
        (fun v hv => h3 (Sum.inl v) (by simpa using hv))
        (fun v hv => h4 (Sum.inl v) (by simpa using hv))
    · exact hB.2 _ _ _ _ (fun v hv => h1 (Sum.inr v) (by simpa using hv))
        (fun v hv => h2 (Sum.inr v) (by simpa using hv))
        (fun v hv => h3 (Sum.inr v) (by simpa using hv))
        (fun v hv => h4 (Sum.inr v) (by simpa using hv))

theorem ctrl_isSupportedOn {P : Rg → Matrix V V ℂ} {SV : Finset (Fin 3 × Fin 7)}
    {SR : Finset RIdx} (hP : ∀ ρ, ManyBody.IsSupportedOn (P ρ) SV)
    (hP' : ∀ ρ ρ', (∀ q ∈ SR, ρ q = ρ' q) → P ρ = P ρ') :
    ManyBody.IsSupportedOn (ctrl P) (SV.disjSum SR) := by
  refine ⟨fun σ τ ⟨q, hq, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [ctrl, Matrix.of_apply]
    split_ifs with h
    · rcases q with q | q
      · exact (hP _).apply_eq_zero (σ := σ ∘ Sum.inl) (τ := τ ∘ Sum.inl) (v := q)
          (by simpa using hq) hne
      · exact absurd (congrFun h q) hne
    · rfl
  · simp only [ctrl, Matrix.of_apply]
    have e : σ ∘ Sum.inr = τ ∘ Sum.inr ↔ σ' ∘ Sum.inr = τ' ∘ Sum.inr := by
      simp only [funext_iff, Function.comp_apply]
      constructor
      · intro h q
        by_cases hq : Sum.inr q ∈ SV.disjSum SR
        · rw [← h1 _ hq, ← h2 _ hq, h q]
        · exact h4 _ hq
      · intro h q
        by_cases hq : Sum.inr q ∈ SV.disjSum SR
        · rw [h1 _ hq, h2 _ hq, h q]
        · exact h3 _ hq
    by_cases h : σ ∘ Sum.inr = τ ∘ Sum.inr
    · rw [ite_eq_left h, ite_eq_left (e.1 h), hP' (τ ∘ Sum.inr) (τ' ∘ Sum.inr)
        (fun q hq => h2 (Sum.inr q) (by simpa using hq))]
      exact (hP _).2 _ _ _ _ (fun v hv => h1 (Sum.inl v) (by simpa using hv))
        (fun v hv => h2 (Sum.inl v) (by simpa using hv))
        (fun v hv => h3 (Sum.inl v) (by simpa using hv))
        (fun v hv => h4 (Sum.inl v) (by simpa using hv))
    · rw [ite_eq_right h, ite_eq_right (fun h' => h (e.2 h'))]

theorem resetV_isSupportedOn (c : Fin 3) (ζ : (Fin 7 → F2) → ℂ) (x : Fin 7 → F2) :
    ManyBody.IsSupportedOn (resetV c ζ x) (univ.filter fun q : Fin 3 × Fin 7 => q.1 = c) := by
  refine ⟨fun σ τ ⟨q, hq, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · simp only [resetV, Matrix.of_apply]
    rw [ite_eq_right]
    rintro ⟨-, h⟩
    exact hne (h q (by simpa using hq))
  · simp only [resetV, Matrix.of_apply]
    have hb : (fun i => τ (c, i)) = fun i => τ' (c, i) := funext fun i => h2 (c, i) (by simp)
    have ha : (fun i => σ (c, i)) = fun i => σ' (c, i) := funext fun i => h1 (c, i) (by simp)
    have hoff : (∀ q : Fin 3 × Fin 7, q.1 ≠ c → σ q = τ q) ∧
        (∀ q : Fin 3 × Fin 7, q.1 ≠ c → σ' q = τ' q) :=
      ⟨fun q hq => h3 q (by simpa using hq), fun q hq => h4 q (by simpa using hq)⟩
    rw [hb, ha]
    by_cases hx : (fun i => τ' (c, i)) = x
    · rw [ite_eq_left ⟨hx, hoff.1⟩, ite_eq_left ⟨hx, hoff.2⟩]
    · rw [ite_eq_right (fun h => hx h.1), ite_eq_right (fun h => hx h.1)]

theorem piKron_update_eq_ite {ι : Type} [Fintype ι] [DecidableEq ι] (s0 : ι)
    (X : Matrix F2 F2 ℂ) :
    piKronecker (Function.update (fun _ : ι => (1 : Matrix F2 F2 ℂ)) s0 X) =
      piKronecker fun q => if q ∈ ({s0} : Finset ι) then X else 1 := by
  congr 1
  funext q
  by_cases hq : q = s0
  · subst hq
    simp
  · simp [hq]

/-- **The ideal channels of the gadget act on the qubits of their locations.** -/
theorem ecGate_local {l : ℕ} (hl : l < 37) (k : (ecGate l).idx) :
    ManyBody.IsSupportedOn ((ecGate l).op k) (ecSupp l) := by
  by_cases h0 : l = 0
  · subst h0
    exact kr_isSupportedOn (resetV_isSupportedOn _ _ _) (ManyBody.isSupportedOn_one _)
  by_cases h1 : l = 1
  · subst h1
    exact kr_isSupportedOn (resetV_isSupportedOn _ _ _) (ManyBody.isSupportedOn_one _)
  by_cases hc1 : l < 9
  · obtain ⟨t, rfl⟩ : ∃ t, l = 2 + t := ⟨l - 2, by omega⟩
    rw [ecSupp_cx1 (by omega)]
    revert k
    rw [ecGate_cx1 (by omega)]
    intro k
    exact kr_isSupportedOn (isSupportedOn_cx1 _) (ManyBody.isSupportedOn_one _)
  by_cases hc2 : l < 16
  · obtain ⟨t, rfl⟩ : ∃ t, l = 9 + t := ⟨l - 9, by omega⟩
    rw [ecSupp_cx2 (by omega)]
    revert k
    rw [ecGate_cx2 (by omega)]
    intro k
    exact kr_isSupportedOn (isSupportedOn_cx1 _) (ManyBody.isSupportedOn_one _)
  by_cases hc3 : l < 30
  · obtain ⟨t, rfl⟩ : ∃ t, l = 16 + t := ⟨l - 16, by omega⟩
    rw [ecSupp_meas (by omega)]
    revert k
    rw [ecGate_meas (by omega)]
    intro k
    refine kr_isSupportedOn ?_ ?_
    · rw [piKron_update_eq_ite]
      exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
          ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
    · have e : (piKronecker fun q : RIdx => if idxR q = t then wrF k.1 (k.2 q.2.2) else 1) =
          piKronecker fun q => if q ∈ univ.filter (fun q : RIdx => idxR q = t) then
            wrF k.1 (k.2 q.2.2) else 1 := by
        congr 1
        funext q
        simp
      rw [e]
      exact ManyBody.piKronecker_mem_supportedOperators
        (D := univ.filter fun q : RIdx => idxR q = t) fun _ hi ↦ ite_eq_right hi
  · obtain ⟨t, rfl⟩ : ∃ t, l = 30 + t := ⟨l - 30, by omega⟩
    rw [ecSupp_corr (by omega)]
    revert k
    rw [ecGate_corr (by omega)]
    intro k
    refine ctrl_isSupportedOn (fun ρ => lift0_isSupportedOn ((isSupportedOn_cpS ρ _).mono
      (fun i hi => by simpa using hi))) (fun ρ ρ' h => ?_)
    rw [cpS_congr_reg (r'' := ρ') _ (fun q hq => h q (by simpa using hq))]

/-- **The fault-free realization of the gadget** (every location its ideal channel, the
environments untouched); it is a realization with faults confined to any `F`. -/
noncomputable def idealECReal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (F : Finset ℕ) :
    ECReal Eb F where
  f l := KFam.extOne (ecGate l)
  a0 := 0
  loc_local l hl := by
    rw [Nat.zero_add]
    exact fun k => isBlockLocal_kronecker (ecGate_local hl k) (ManyBody.isSupportedOn_one _)
  loc_ideal l _ _ := by
    rw [Nat.zero_add]
    exact KFam.idealOn_extOne _

/-- **Non-vacuity**: the fault-free realization, for the Steane code of the depth-one tower. -/
theorem idealECReal_isECb (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE Eb)
    (p : (idealECReal Eb ∅).gad.idx) :
    ((Stab.blockCode DepthOne.sFrame DepthOne.sZero).envExt (EnvE Eb) e₀).IsECb 1
      (blkOp ((idealECReal Eb ∅).gad.op p)) 0 := by
  simpa [ecWeight] using ecGad_isECb DepthOne.sFrame_isMinWeight e₀ (idealECReal Eb ∅) p

end SteaneCh

end HilbertMB
