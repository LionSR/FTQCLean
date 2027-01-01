/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewClass

/-!
# Runs from an arbitrary initial state, and the circuit with a loading location

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.1–10.3. A run
from an arbitrary joint state of the register, the environments and a reference is a run from the
input of the circuit after one more location, at which the joint state is prepared. The circuit
`C.load` has this location, ideally idle and acting on every block, before the locations of `C`. The
runs of `C` from a joint state with faults in `F` are the realizations `CMCircuit.ViewRealization`
of `C.load` confined to the loading location and to `F`. Nothing is asked of the circuit.

## Main definitions

* `CMCircuit.ViewRealization.stateFrom`, `outFrom`: the run of a realization from an arbitrary
  joint state of the register and the environment.
* `CKFam.beside`, `ViewRealization.stateRef`, `outRef`: the run beside a reference system that no
  location acts on.
* `KFam.prepFam`: the preparation of the state `Bᴴ B`.
* `CMCircuit.load`, `CMCircuit.loadBlk`, `CMCircuit.loadPath`: the circuit with a loading location,
  the blocks of its locations and its fault paths.
* `CMCircuit.ViewRealization.load`, `CMCircuit.ViewLocalRealization.load`: the realization with a
  given map at the loading location.
* `CMCircuit.ViewRealization.unload`, `CMCircuit.ViewRealization.loaded`: the locations after the
  loading location, and the state it produces.

## Main statements

* `ViewRealization.partialTraceRight_stateRef`, `outRef_eq_outFrom`: the reference is traced out.
* `CMCircuit.load_ideal`: loading does not change the ideal outcome distribution.
* `CMCircuit.ViewRealization.outFrom_unload`: every realization of the loaded circuit is a run of
  the circuit from the state the loading location produces.
* `CMCircuit.ViewLocalRealization.exists_outFrom`, `CMCircuit.ViewLocalRealization.exists_outRef`:
  every run from a joint state, with or without a reference, is a realization of the loaded circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 14.1.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

/-! ### Runs from a joint state -/

/-- **A memory-controlled instrument acting beside a system it does not touch**: every Kraus
operator is extended by the identity of the system `S`. -/
def CKFam.beside {X M : Type} (S : Type) [DecidableEq S] (G : CKFam X M) : CKFam (X × S) M :=
  ⟨fun m => KFam.extOne (R := S) (G.fam m), G.nxt⟩

/-- **Tracing out a system no Kraus operator acts on**: the reduced state after an instrument
acting beside the system `S` is the action of the instrument on the reduced state. -/
theorem CKFam.partialTraceRight_step_beside {X M : Type} [Fintype X]
    [Fintype M] [DecidableEq M] (S : Type) [Fintype S] [DecidableEq S] (G : CKFam X M)
    (ρ : M → Matrix (X × S) (X × S) ℂ) (m' : M) :
    partialTraceRight ((G.beside S).step ρ m') =
      G.step (fun m => partialTraceRight (ρ m)) m' := by
  change partialTraceRightLM (∑ m, ∑ k, _) = _
  simp only [map_sum]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => ?_
  rw [apply_ite partialTraceRightLM, map_zero]
  exact if_congr Iff.rfl (partialTraceRight_kronecker_conj_of_right_isometry _ _
      (by rw [conjTranspose_one, Matrix.one_mul]) _) rfl

/-! ### The preparation of a state -/

/-- **The preparation of the state `Bᴴ B`**: the Kraus operators `Bᴴ |a⟩⟨b|`. -/
def KFam.prepFam {X : Type} [Fintype X] [DecidableEq X] (B : Matrix X X ℂ) : KFam X :=
  ⟨X × X, fun p => Bᴴ * Matrix.single p.1 p.2 1⟩

/-- The preparation of `Bᴴ B` sends every operator of trace one to `Bᴴ B`. -/
theorem KFam.app_prepFam {X : Type} [Fintype X] [DecidableEq X] (B ρ : Matrix X X ℂ)
    (hρ : ρ.trace = 1) : (KFam.prepFam B).app ρ = Bᴴ * B := by
  have h1 : ∀ p : X × X, Bᴴ * Matrix.single p.1 p.2 1 * ρ * (Bᴴ * Matrix.single p.1 p.2 1)ᴴ =
      ρ p.2 p.2 • (Bᴴ * Matrix.single p.1 p.1 1 * B) := fun p => by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single, star_one]
    calc _ = Bᴴ * (Matrix.single p.1 p.2 1 * ρ * Matrix.single p.2 p.1 1) * B := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.single_mul_mul_single, one_mul, mul_one, ← Matrix.smul_mul,
            ← Matrix.mul_smul, Matrix.smul_single, smul_eq_mul, mul_one]
  change ∑ p : X × X, Bᴴ * Matrix.single p.1 p.2 1 * ρ * (Bᴴ * Matrix.single p.1 p.2 1)ᴴ = _
  rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type]
  simp only [← Finset.sum_smul]
  have h2 : ∑ b, ρ b b = 1 := hρ
  rw [h2]
  simp only [one_smul]
  rw [← Matrix.sum_mul, ← Matrix.mul_sum, Matrix.sum_single_one, Matrix.mul_one]

/-- The preparation of a state is trace preserving. -/
theorem KFam.isTP_prepFam {X : Type} [Fintype X] [DecidableEq X] {B : Matrix X X ℂ}
    (hB : (Bᴴ * B).trace = 1) : (KFam.prepFam B).IsTP := by
  have h1 : ∀ p : X × X, (Bᴴ * Matrix.single p.1 p.2 1)ᴴ * (Bᴴ * Matrix.single p.1 p.2 1) =
      (B * Bᴴ) p.1 p.1 • Matrix.single p.2 p.2 (1 : ℂ) := fun p => by
    rw [conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_single, star_one]
    calc _ = Matrix.single p.2 p.1 1 * (B * Bᴴ) * Matrix.single p.1 p.2 1 := by
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [Matrix.single_mul_mul_single, one_mul, mul_one, Matrix.smul_single, smul_eq_mul,
            mul_one]
  change ∑ p : X × X, (Bᴴ * Matrix.single p.1 p.2 1)ᴴ * (Bᴴ * Matrix.single p.1 p.2 1) = 1
  rw [Finset.sum_congr rfl fun p _ => h1 p, Fintype.sum_prod_type, Finset.sum_comm]
  simp only [← Finset.sum_smul]
  have h2 : ∑ a, (B * Bᴴ) a a = 1 := (Matrix.trace_mul_comm B Bᴴ).trans hB
  rw [h2]
  simp only [one_smul, Matrix.sum_single_one]

/-- A location that keeps the memory `m₀`, on a state with this memory. -/
theorem CKFam.step_single_of_idle {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]
    (G : CKFam X M) (m₀ : M) (h : ∀ k, G.nxt m₀ k = m₀) (ρ : Matrix X X ℂ) :
    G.step (Pi.single m₀ ρ) = Pi.single m₀ ((G.fam m₀).app ρ) := by
  funext m'
  rw [CKFam.step, Finset.sum_eq_single m₀ (fun m _ hm => ?_) fun h => absurd (mem_univ _) h]
  · rw [Pi.single_eq_same]
    by_cases hm : m' = m₀
    · subst hm
      rw [Pi.single_eq_same]
      exact Finset.sum_congr rfl fun k _ => ite_eq_left (h k)
    · rw [Pi.single_eq_of_ne hm]
      exact Finset.sum_eq_zero fun k _ => ite_eq_right fun h' => hm (h'.symm.trans (h k))
  · refine Finset.sum_eq_zero fun k _ => ?_
    rw [Pi.single_eq_of_ne hm, Matrix.mul_zero, Matrix.zero_mul, ite_self]

namespace CMCircuit

namespace ViewRealization

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] [Fintype M] [DecidableEq M]
  {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The run from an arbitrary joint state**: the classical-quantum state after the first `t`
locations of the realization, when the register and the environment start in the joint state
`ρ₀` (the initial state `env` of the environment recorded in the realization is not used). -/
def stateFrom (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ) (t : ℕ) :
    M → Matrix (L × R) (L × R) ℂ :=
  (CKFam.chain r.toRealization.locN 0 t).step (Pi.single C.m0 ρ₀)

/-- **The outcome distribution of the run from the joint state `ρ₀`.** -/
noncomputable def outFrom [DecidableEq Out] (r : C.ViewRealization R F)
    (ρ₀ : Matrix (L × R) (L × R) ℂ) (o : Out) : ℝ :=
  ∑ m, ∑ x with C.read m x = o, ∑ e, (r.stateFrom ρ₀ (n + 2) m (x, e) (x, e)).re

/-- The run from the product of the input of the circuit and the state of the environment is
the run of the realization. -/
theorem stateFrom_inState (r : C.ViewRealization R F) (t : ℕ) :
    r.stateFrom (C.inState ⊗ₖ r.env) t = r.toRealization.state t :=
  rfl

/-- The outcome distribution of the run from the product of the input of the circuit and the
state of the environment is that of the realization. -/
theorem outFrom_inState [DecidableEq Out] (r : C.ViewRealization R F) :
    r.outFrom (C.inState ⊗ₖ r.env) = r.out :=
  rfl

/-- The run from a joint state before the first location. -/
theorem stateFrom_zero (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ) :
    r.stateFrom ρ₀ 0 = Pi.single C.m0 ρ₀ :=
  CKFam.step_one (X := L × R) (M := M) (Pi.single C.m0 ρ₀)

/-- The run from a joint state after one more location of the circuit. -/
theorem stateFrom_succ_of_lt (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ)
    {t : ℕ} (ht : t < n + 2) (m' : M) :
    r.stateFrom ρ₀ (t + 1) m' = ∑ m, ∑ k,
      if C.upd ⟨t, ht⟩ m (r.outc ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k) = m' then
        r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k * r.stateFrom ρ₀ t m *
          (r.op ⟨t, ht⟩ (C.gate ⟨t, ht⟩ m) k)ᴴ else 0 := by
  rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add, CMCircuit.Realization.locN,
    dite_eq_left ht]
  rfl

/-- The run from a joint state is unchanged after the last location. -/
theorem stateFrom_succ_of_le (r : C.ViewRealization R F) (ρ₀ : Matrix (L × R) (L × R) ℂ)
    {t : ℕ} (ht : n + 2 ≤ t) : r.stateFrom ρ₀ (t + 1) = r.stateFrom ρ₀ t := by
  rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add, CMCircuit.Realization.locN,
    dite_eq_right (Nat.not_lt.2 ht), CKFam.step_one]
  rfl

/-- **The run beside a reference**: the classical-quantum state after the first `t` locations
when the register, the environment and a reference system `S` start in the joint state `ρ₀` and
no location acts on the reference. -/
def stateRef (r : C.ViewRealization R F) (S : Type) [Fintype S] [DecidableEq S]
    (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) (t : ℕ) :
    M → Matrix ((L × R) × S) ((L × R) × S) ℂ :=
  (CKFam.chain (fun t => (r.toRealization.locN t).beside S) 0 t).step (Pi.single C.m0 ρ₀)

/-- **The outcome distribution of the run beside a reference.** -/
noncomputable def outRef [DecidableEq Out] (r : C.ViewRealization R F) (S : Type) [Fintype S]
    [DecidableEq S] (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) (o : Out) : ℝ :=
  ∑ m, ∑ x with C.read m x = o, ∑ e, ∑ s,
    (r.stateRef S ρ₀ (n + 2) m ((x, e), s) ((x, e), s)).re

/-- **The reference is traced out**: the reduced state of the register and the environment in
the run beside a reference is the run from the reduced initial state. -/
theorem partialTraceRight_stateRef (r : C.ViewRealization R F) (S : Type) [Fintype S]
    [DecidableEq S] (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) (t : ℕ) (m : M) :
    partialTraceRight (r.stateRef S ρ₀ t m) = r.stateFrom (partialTraceRight ρ₀) t m := by
  induction t generalizing m with
  | zero =>
    have h0 : r.stateRef S ρ₀ 0 = Pi.single C.m0 ρ₀ :=
      CKFam.step_one (X := (L × R) × S) (M := M) (Pi.single C.m0 ρ₀)
    rw [h0, stateFrom_zero]
    by_cases hm : m = C.m0
    · subst hm
      simp only [Pi.single_eq_same]
    · simp only [Pi.single_eq_of_ne hm]
      exact map_zero (partialTraceRightLM (α := L × R) (β := S))
  | succ t ih =>
    have hR : r.stateRef S ρ₀ (t + 1) =
        ((r.toRealization.locN t).beside S).step (r.stateRef S ρ₀ t) := by
      rw [stateRef, CKFam.chain, CKFam.step_comp, zero_add]
      rfl
    have hF : r.stateFrom (partialTraceRight ρ₀) (t + 1) =
        (r.toRealization.locN t).step (r.stateFrom (partialTraceRight ρ₀) t) := by
      rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add]
      rfl
    rw [hR, hF]
    exact (CKFam.partialTraceRight_step_beside S _ _ m).trans
      (congrArg (fun ρ => (r.toRealization.locN t).step ρ m) (funext ih))

/-- **The outcome distribution does not see the reference**: it is that of the run from the
reduced initial state of the register and the environment. -/
theorem outRef_eq_outFrom [DecidableEq Out] (r : C.ViewRealization R F) (S : Type) [Fintype S]
    [DecidableEq S] (ρ₀ : Matrix ((L × R) × S) ((L × R) × S) ℂ) :
    r.outRef S ρ₀ = r.outFrom (partialTraceRight ρ₀) := by
  funext o
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun e _ => ?_
  rw [← partialTraceRight_stateRef, partialTraceRight_apply, Complex.re_sum]

end ViewRealization

/-! ### The circuit with a loading location -/

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L]

/-- **The circuit with a loading location**: an idle location before the locations of `C`. -/
noncomputable def load (C : CMCircuit n L M Out) : CMCircuit (n + 1) L M Out where
  O := Fin.cases Unit C.O
  instFintypeO := Fin.cases (inferInstanceAs (Fintype Unit)) C.instFintypeO
  instDecEqO := Fin.cases (inferInstanceAs (DecidableEq Unit)) C.instDecEqO
  gate := Fin.cases (motive := fun j => M → Fin.cases (motive := fun _ => Type) Unit C.O j →
    Matrix L L ℂ) (fun _ _ => 1) C.gate
  gate_proj := by
    refine Fin.cases (fun _ => ?_) C.gate_proj
    have : Nonempty L := by
      by_contra h
      rw [not_nonempty_iff] at h
      have h1 := C.input_norm
      simp [dotProduct] at h1
    exact KFam.isProj_unitFam (U := (1 : Matrix L L ℂ))
      (by rw [conjTranspose_one, Matrix.one_mul])
  upd := Fin.cases (motive := fun j => M → Fin.cases (motive := fun _ => Type) Unit C.O j → M)
    (fun m _ => m) C.upd
  input := C.input
  input_norm := C.input_norm
  m0 := C.m0
  read := C.read

/-- **The blocks of the locations of the loaded circuit**: the loading location acts on every
block. -/
def loadBlk {B : Type} [Fintype B] (blk : Fin (n + 2) → Finset B) : Fin (n + 1 + 2) → Finset B :=
  Fin.cases univ blk

/-- The fault paths of the loaded circuit: the loading location and the faults of the circuit. -/
def loadPath (F : Finset (Fin (n + 2))) : Finset (Fin (n + 1 + 2)) :=
  {0} ∪ F.map (Fin.succEmb (n + 2))

variable {C : CMCircuit n L M Out} {R : Type} [Fintype R] [DecidableEq R]
  {F : Finset (Fin (n + 2))}

/-- **The realization with the map `K` at the loading location** and the locations of `r` after
it. -/
noncomputable def ViewRealization.load (r : C.ViewRealization R F) (K : KFam (L × R))
    (hK : K.IsTP) : C.load.ViewRealization R (loadPath F) where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  I := Fin.cases K.idx r.I
  instFintypeI := Fin.cases K.instFintype r.instFintypeI
  instDecEqI := Fin.cases (Classical.decEq _) r.instDecEqI
  op := Fin.cases (motive := fun j => (C.load.O j → Matrix L L ℂ) →
    Fin.cases (motive := fun _ => Type) K.idx r.I j → Matrix (L × R) (L × R) ℂ)
      (fun _ => K.op) r.op
  outc := Fin.cases (motive := fun j => (C.load.O j → Matrix L L ℂ) →
    Fin.cases (motive := fun _ => Type) K.idx r.I j → C.load.O j) (fun _ _ => ()) r.outc
  tp := Fin.cases (fun _ => hK) r.tp
  ideal := by
    refine Fin.cases (fun h => absurd (mem_union_left _ (mem_singleton_self _)) h)
      fun j hj m => r.ideal j (fun h => hj (mem_union_right _ (mem_map_of_mem _ h))) m

/-- **The locations after the loading location** of a realization of the loaded circuit. -/
def ViewRealization.unload (r : C.load.ViewRealization R (loadPath F)) :
    C.ViewRealization R F where
  env := r.env
  env_psd := r.env_psd
  env_trace := r.env_trace
  I j := r.I j.succ
  instFintypeI j := r.instFintypeI j.succ
  instDecEqI j := r.instDecEqI j.succ
  op j := r.op j.succ
  outc j := r.outc j.succ
  tp j := r.tp j.succ
  ideal j hj := r.ideal j.succ fun h => by
    rcases mem_union.1 h with h | h
    · exact Fin.succ_ne_zero j (mem_singleton.1 h)
    · obtain ⟨j', hj', he⟩ := mem_map.1 h
      exact hj (Fin.succ_injective _ he ▸ hj')

variable [Fintype M] [DecidableEq M]

/-- The state after the loading location of a realization of the loaded circuit. -/
noncomputable def ViewRealization.loaded (r : C.load.ViewRealization R (loadPath F)) :
    Matrix (L × R) (L × R) ℂ :=
  ((r.loc 0).fam C.m0).app (C.inState ⊗ₖ r.env)

omit [Fintype M] [DecidableEq M] in
/-- The state the loading location produces is positive semidefinite. -/
theorem ViewRealization.posSemidef_loaded (r : C.load.ViewRealization R (loadPath F)) :
    r.loaded.PosSemidef :=
  KFam.posSemidef_app _ ((posSemidef_vecMulVec_self_star _).kronecker r.env_psd)

omit [Fintype M] [DecidableEq M] in
/-- The state the loading location produces has trace one. -/
theorem ViewRealization.trace_loaded (r : C.load.ViewRealization R (loadPath F)) :
    r.loaded.trace = 1 := by
  have htp : ((r.loc 0).fam C.m0).IsTP := r.tp 0 C.m0
  rw [ViewRealization.loaded, KFam.trace_app htp, trace_kronecker, C.inState_trace, r.env_trace,
    one_mul]

/-- **The states of a realization of the loaded circuit** are those of the run of the circuit
from the state its loading location produces. -/
theorem ViewRealization.state_succ_load (r : C.load.ViewRealization R (loadPath F)) :
    ∀ t, r.toRealization.state (t + 1) = r.unload.stateFrom r.loaded t
  | 0 => by
    rw [Realization.state_succ, stateFrom_zero]
    have h0 : r.toRealization.state 0 = Pi.single C.m0 (C.inState ⊗ₖ r.env) :=
      CKFam.step_one (X := L × R) (M := M) _
    rw [h0, Realization.locN, dite_eq_left (Nat.succ_pos _)]
    exact CKFam.step_single_of_idle (r.loc 0) C.m0 (fun _ => rfl) (C.inState ⊗ₖ r.env)
  | t + 1 => by
    rw [Realization.state_succ, state_succ_load r t]
    have h : r.unload.stateFrom r.loaded (t + 1) =
        (r.unload.toRealization.locN t).step (r.unload.stateFrom r.loaded t) := by
      rw [stateFrom, CKFam.chain, CKFam.step_comp, zero_add]
      rfl
    rw [h]
    refine congrArg (fun G : CKFam (L × R) M => G.step _) ?_
    by_cases ht : t < n + 2
    · rw [Realization.locN, Realization.locN, dite_eq_left ht,
        dite_eq_left (show t + 1 < n + 1 + 2 by omega)]
      rfl
    · rw [Realization.locN, Realization.locN, dite_eq_right ht,
        dite_eq_right (show ¬ t + 1 < n + 1 + 2 by omega)]
      rfl

/-- **The outcome distribution of a realization of the loaded circuit** is that of the run of the
circuit from the state its loading location produces. -/
theorem ViewRealization.outFrom_unload [DecidableEq Out]
    (r : C.load.ViewRealization R (loadPath F)) : r.unload.outFrom r.loaded = r.out := by
  funext o
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ =>
    Finset.sum_congr rfl fun e _ => ?_
  exact congrArg (fun ρ : M → Matrix (L × R) (L × R) ℂ => (ρ m (x, e) (x, e)).re)
    (r.state_succ_load (n + 2)).symm

/-- **The outcome distribution of a loaded realization** is that of the run from the state the
loading location produces. -/
theorem ViewRealization.out_load [DecidableEq Out] (r : C.ViewRealization R F)
    (K : KFam (L × R)) (hK : K.IsTP) :
    (r.load K hK).out = r.outFrom (K.app (C.inState ⊗ₖ r.env)) :=
  (r.load K hK).outFrom_unload.symm

/-- **Loading does not change the ideal states.** -/
theorem load_idealState (C : CMCircuit n L M Out) :
    ∀ t, C.load.idealState (t + 1) = C.idealState t
  | 0 => by
    rw [idealState_succ]
    have h0 : C.load.idealState 0 = Pi.single C.m0 C.inState := CKFam.step_one (X := L) (M := M) _
    have h1 : C.idealState 0 = Pi.single C.m0 C.inState := CKFam.step_one (X := L) (M := M) _
    rw [h0, h1, idealN, dite_eq_left (Nat.succ_pos _)]
    refine (CKFam.step_single_of_idle (C.load.idealLoc 0) C.m0 (fun _ => rfl) C.inState).trans ?_
    refine congrArg (Pi.single C.m0) ?_
    change ∑ _ : Unit, (1 : Matrix L L ℂ) * C.inState * (1 : Matrix L L ℂ)ᴴ = _
    rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Finset.univ_unique,
      Finset.sum_singleton]
  | t + 1 => by
    rw [idealState_succ, load_idealState C t, idealState_succ C]
    refine congrArg (fun G : CKFam L M => G.step _) ?_
    by_cases ht : t < n + 2
    · rw [idealN, idealN, dite_eq_left ht, dite_eq_left (show t + 1 < n + 1 + 2 by omega)]
      rfl
    · rw [idealN, idealN, dite_eq_right ht, dite_eq_right (show ¬ t + 1 < n + 1 + 2 by omega)]

/-- **Loading does not change the ideal outcome distribution.** -/
theorem load_ideal [DecidableEq Out] (C : CMCircuit n L M Out) : C.load.ideal = C.ideal := by
  funext o
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun x _ => ?_
  exact congrArg (fun ρ : M → Matrix L L ℂ => (ρ m x x).re) (load_idealState C (n + 2))

/-! ### Runs from a joint state -/

open scoped MatrixOrder in
/-- **A run from an arbitrary joint state of the register and the environment** is a run of the
loaded circuit on its own input, confined to the loading location and to the fault path. -/
theorem ViewRealization.exists_load [DecidableEq Out] (r : C.ViewRealization R F)
    {ρ₀ : Matrix (L × R) (L × R) ℂ} (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1) :
    ∃ (K : KFam (L × R)) (hK : K.IsTP), (r.load K hK).out = r.outFrom ρ₀ := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  refine ⟨KFam.prepFam B, KFam.isTP_prepFam htr, ?_⟩
  rw [r.out_load, KFam.app_prepFam _ _ (by
    rw [trace_kronecker, C.inState_trace, r.env_trace, one_mul])]
  rfl

section Local

variable {B Lb : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B}

/-- A loaded realization with block-local locations: the loading location may act on every
block. -/
noncomputable def ViewLocalRealization.load {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (r : C.ViewLocalRealization blk Eb F) (K : KFam ((B → Lb) × (B → Eb))) (hK : K.IsTP) :
    C.load.ViewLocalRealization (loadBlk blk) Eb (loadPath F) :=
  { r.toViewRealization.load K hK with
    loc_local := by
      refine Fin.cases (fun _ _ => Matrix.isSupportedOn_univ _) fun j m k => ?_
      exact r.loc_local j m k }

/-- **A run with block-local faults from an arbitrary joint state of the register and the
environments** is a run of the loaded circuit with block-local faults, confined to the loading
location and to the fault path. -/
theorem ViewLocalRealization.exists_outFrom [DecidableEq Out] {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (r : C.ViewLocalRealization blk Eb F)
    {ρ₀ : Matrix ((B → Lb) × (B → Eb)) ((B → Lb) × (B → Eb)) ℂ} (hρ : ρ₀.PosSemidef)
    (htr : ρ₀.trace = 1) : ∃ r' : C.load.AnyViewRealization (loadBlk blk) (loadPath F),
      r'.real.toViewRealization.out = r.toViewRealization.outFrom ρ₀ := by
  obtain ⟨K, hK, h⟩ := r.toViewRealization.exists_load hρ htr
  exact ⟨⟨Eb, r.load K hK⟩, h⟩

/-- **A run with block-local faults from an arbitrary joint state of the register, the environments
and a reference** no location acts on is a run of the loaded circuit with block-local faults,
confined to the loading location and to the fault path. -/
theorem ViewLocalRealization.exists_outRef [DecidableEq Out] {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (r : C.ViewLocalRealization blk Eb F) {S : Type} [Fintype S] [DecidableEq S]
    {ρ₀ : Matrix (((B → Lb) × (B → Eb)) × S) (((B → Lb) × (B → Eb)) × S) ℂ}
    (hρ : ρ₀.PosSemidef) (htr : ρ₀.trace = 1) :
    ∃ r' : C.load.AnyViewRealization (loadBlk blk) (loadPath F),
      r'.real.toViewRealization.out = r.toViewRealization.outRef S ρ₀ := by
  rw [r.toViewRealization.outRef_eq_outFrom S ρ₀]
  exact r.exists_outFrom hρ.partialTraceRight ((trace_partialTraceRight _).trans htr)

/-- The locations of a block-local realization of the loaded circuit after the loading location. -/
def ViewLocalRealization.unload {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (r : C.load.ViewLocalRealization (loadBlk blk) Eb (loadPath F)) :
    C.ViewLocalRealization blk Eb F :=
  { r.toViewRealization.unload with loc_local := fun j m k => r.loc_local j.succ m k }

end Local

end CMCircuit

end HilbertStrip
