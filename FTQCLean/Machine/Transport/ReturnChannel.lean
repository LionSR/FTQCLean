/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatTimeline

/-!
# Noisy return after ancilla measurement

The ancillas have been measured and the classical record has been
copied. They may still interact with the data and the bath while
returning to the home layout. A separate index resolves their final
state when we discard them. The decoder never receives this index.

Taking an arbitrary ancilla block preserves the remaining data
support. This is enough to absorb post-measurement interactions into
the fault accounting of the same round.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat PermutationCat.Syndrome
  AmplitudeMasks PauliFrame.ECCircuit
open PermutationCat.Quantum (MassBound)
open PersistentEnv (Joint envBlock envBlock_mul envBlock_kronecker_one_mul)
open scoped Kronecker MatrixOrder ComplexOrder

namespace AtomArray.Transport.Cat.Timeline

noncomputable section

open Contacts
open Cat.Cells

variable {J K Q U V E : Type} {r : ℕ}
  [Fintype Q] [Fintype U] [Fintype E]
  [DecidableEq Q] [DecidableEq U] [DecidableEq E] {full : Prop}

section Block

theorem select_entry (H : Quantum.Op (Q ⊕ U)) (z y : U → F2) (d e : Q → F2) :
    (select Q z * H * (select Q y)ᴴ) d e = H (Sum.elim d z) (Sum.elim e y) := by
  simp [Matrix.mul_apply, select, ite_mul, mul_ite]

theorem select_iso (y : U → F2) : select Q y * (select Q y)ᴴ = 1 := by
  ext d e
  have he : Sum.elim d y = Sum.elim e y ↔ d = e :=
    ⟨fun h => funext fun q => congrFun h (.inl q), by rintro rfl; rfl⟩
  simpa only [Matrix.mul_one, Matrix.one_apply, he] using select_entry 1 y y d e

/-- An arbitrary block between two ancilla words acts only on the
data support of the joint operator. -/
theorem select_support {H : Quantum.Op (Q ⊕ U)} {S : Finset Q}
    (h : H.IsSupportedOn (S.disjSum univ)) (z y : U → F2) :
    (select Q z * H * (select Q y)ᴴ).IsSupportedOn S := by
  constructor
  · rintro x x' ⟨q,hq,he⟩
    rw [select_entry]
    exact h.1 _ _ ⟨.inl q, fun h => hq (inl_mem_disjSum.mp h), he⟩
  · intro x t x' t' hx ht hxt hxt'
    rw [select_entry, select_entry]
    refine h.2 _ _ _ _ ?_ ?_ ?_ ?_
    · rintro (q | i) hi
      · exact hx q (inl_mem_disjSum.mp hi)
      · rfl
    · rintro (q | i) hi
      · exact ht q (inl_mem_disjSum.mp hi)
      · rfl
    · rintro (q | i) hi
      · exact hxt q fun h => hi (inl_mem_disjSum.mpr h)
      · exact (hi (inr_mem_disjSum.mpr (mem_univ _))).elim
    · rintro (q | i) hi
      · exact hxt' q fun h => hi (inl_mem_disjSum.mpr h)
      · exact (hi (inr_mem_disjSum.mpr (mem_univ _))).elim

/-- The actual selective measurement, before discarding any ancilla. -/
theorem select_projector (y : U → F2) :
    (select Q y)ᴴ * select Q y =
      (readoutLayer (auxiliary Q U)).branchOp (bits _ (Sum.elim 0 y)) := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec]
  funext x
  rw [readoutLayer_mulVec]
  simp only [forall_auxiliary, Sum.elim_inr]
  rw [mulVec, dotProduct]
  simp only [select_mulVec]
  by_cases h : ∀ i, x (.inr i) = y i
  · have he : ∀ d, Sum.elim d y = x ↔ d = fun q => x (.inl q) := by
      intro d
      refine ⟨fun hd => funext fun q => congrFun hd (.inl q), ?_⟩
      rintro rfl
      funext i
      rcases i with q | i
      · rfl
      · exact (h i).symm
    have hr := (he (fun q => x (.inl q))).mpr rfl
    simp [h, select, he, hr]
  · have he : ∀ d, Sum.elim d y ≠ x :=
      fun _ hd => h fun i => (congrFun hd (.inr i)).symm
    simp [select, he, h]

end Block

section Joint

/-- The recorded word is `y`. The unobserved index of the final trace is `z`. -/
def tailBlock (M : Joint (Q ⊕ U) E) (y z : U → F2) : Joint Q E :=
  (select Q z ⊗ₖ 1) * M * ((select Q y)ᴴ ⊗ₖ 1)

/-- Resolve the readout, then let the measured register interact again. -/
def returning (B M : Joint (Q ⊕ U) E) (x : (U → F2) × (U → F2)) :=
  tailBlock M x.1 x.2 * shot x.1 B

theorem projected (B M : Joint (Q ⊕ U) E) (y z : U → F2) :
    returning B M (y,z) = shot z (M *
      ((readoutLayer (auxiliary Q U)).branchOp (bits _ (Sum.elim 0 y)) ⊗ₖ 1) * B) := by
  rw [← select_projector, show (1 : Matrix E E ℂ) = 1 * 1 by simp, mul_kronecker_mul]
  simp only [returning, tailBlock, shot, PersistentEnv.sandwich, LinearMap.coe_mk,
    AddHom.coe_mk, Matrix.mul_assoc]

theorem tailBlock_entry (M : Joint (Q ⊕ U) E) (y z : U → F2) (i j : E) :
    envBlock (tailBlock M y z) i j =
      select Q z * envBlock M i j * (select Q y)ᴴ := by
  rw [tailBlock, Matrix.mul_assoc, envBlock_kronecker_one_mul, Matrix.mul_assoc]
  congr 1
  ext x w
  simp [envBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

theorem tail_bound {M : Joint (Q ⊕ U) E} (hm : Mᴴ * M ≤ 1) (he : full → Mᴴ * M = 1)
    (y : U → F2) (v : (Q → F2) × E → ℂ) :
    MassBound full (mass fun z => tailBlock M y z *ᵥ v) (star v ⬝ᵥ v) := by
  simp only [tailBlock, ← mulVec_mulVec]
  rw [select_mass]
  refine (MassBound.gram hm he _).trans (MassBound.of_eq ?_)
  rw [star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, conjTranspose_kronecker,
    conjTranspose_conjTranspose, conjTranspose_one, ← mul_kronecker_mul, select_iso,
    Matrix.one_mul, one_kronecker_one, one_mulVec]

theorem returning_bound {B M : Joint (Q ⊕ U) E}
    (hb : Bᴴ * B ≤ 1) (hb' : full → Bᴴ * B = 1)
    (hm : Mᴴ * M ≤ 1) (hm' : full → Mᴴ * M = 1)
    (v : (Q → F2) × E → ℂ) :
    MassBound full (mass fun x => returning B M x *ᵥ v) (star v ⬝ᵥ v) := by
  rw [mass, Fintype.sum_prod_type]
  simp only [returning, ← mulVec_mulVec]
  exact (MassBound.sum fun y => tail_bound hm hm' y (shot y B *ᵥ v)).trans
    (shot_bound hb hb' v)

end Joint

section Allowed

variable [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq V]
  {A : Matrix J Q F2} {B : Matrix K Q F2} {p : Fin r → Perm V}
  {a : Ports A V} {b : Ports B V} {c : Quantum.Round J K Q V r}

/-- A post-measurement error on the paid data qubits consumes no
further decoder locations. -/
theorem left_allowed {M H : Quantum.Op Q} (hm : c.allows p a b M)
    (hh : H.IsSupportedOn (damaged c.ok)) : c.allows p a b (H * M) := by
  have hs := LocGadget.isSupportedOn_mem_span_pauli hh
  clear hh
  unfold Quantum.Round.allows at hm ⊢
  induction hs using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨P,hP,rfl⟩ := h
    change P.support ⊆ damaged c.ok at hP
    induction hm using Submodule.span_induction with
    | mem _ h =>
      obtain ⟨w,D,hx,hz,hD,rfl⟩ := h
      refine Submodule.subset_span ⟨w,P * D,hx,hz,?_,?_⟩
      · intro q hq
        have he : q ∉ P.support := fun hh => (mem_damaged _ _).mp (hP hh) hq
        have hp : P.x q = 0 ∧ P.z q = 0 := by simpa [GenPauli.mem_support] using he
        change P.x q + D.x q = 0 ∧ P.z q + D.z q = 0
        simp [hp.1, hp.2, (hD q hq).1, (hD q hq).2]
      · rw [map_mul, Matrix.mul_assoc]
    | zero => rw [Matrix.mul_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [Matrix.mul_add]; exact Submodule.add_mem _ hx hy
    | smul k x _ hx => rw [Matrix.mul_smul]; exact Submodule.smul_mem _ k hx
  | zero => rw [Matrix.zero_mul]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [Matrix.add_mul]; exact Submodule.add_mem _ hx hy
  | smul k x _ hx => rw [Matrix.smul_mul]; exact Submodule.smul_mem _ k hx

/-- The recorded outcome is still `y`, regardless of the returned
ancillas' final state. The environment indices are arbitrary. -/
theorem returning_allowed {H M : Joint (Q ⊕ U) E} (y z : U → F2)
    (hh : ∀ i j, c.allows p a b (envBlock (shot y H) i j))
    (hm : ∀ i j, (envBlock M i j).IsSupportedOn ((damaged c.ok).disjSum univ)) (i j : E) :
    c.allows p a b (envBlock (returning H M (y,z)) i j) := by
  rw [returning, envBlock_mul]
  refine Submodule.sum_mem _ fun k _ => left_allowed (hh k j) ?_
  rw [tailBlock_entry]
  exact select_support (hm i k) _ _

end Allowed

namespace Return

open PersistentEnv (Couplings interactionsOn)

variable {n : ℕ}

/-- One final pulse layer. Each small perturbation can act jointly
on one data atom, *all* the measured ancillas, and the shared bath.
There is no smallness requirement on the additional dynamics `free`
of the ancillas and bath alone. -/
structure Pulse (U E : Type) [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E]
    (w : Q → ℝ) where
  live : Couplings (fun q => ({q} : Finset Q).disjSum (univ : Finset U)) E w
  free : Joint (Q ⊕ U) E
  ancilla : free ∈ interactionsOn ((∅ : Finset Q).disjSum (univ : Finset U))
  unitary : freeᴴ * free = 1

namespace Pulse

variable {w : Q → ℝ} (P : Pulse U E w)

def eval (a : Q → Mode) := P.free * P.live.eval a

theorem gram (a : Q → Mode) : (P.eval a)ᴴ * P.eval a ≤ 1 :=
  gram_mul_le P.unitary.le (P.live.gram a)

theorem complete : (P.eval fun _ => .actual)ᴴ * P.eval (fun _ => .actual) = 1 :=
  Bath.gram_mul P.unitary P.live.full

theorem support {S : Finset Q} {a : Q → Mode} (h : ∀ q, a q ≠ .ideal → q ∈ S)
    (i j : E) : (envBlock (P.eval a) i j).IsSupportedOn (S.disjSum univ) := by
  rw [eval, envBlock_mul]
  change _ ∈ supportedOperators (fun _ : Q ⊕ U => F2) _
  refine sum_mem fun k _ => ((PersistentEnv.supported_block P.ancilla i k).mono ?_).mul
    (P.live.block_support ?_ k j)
  · rintro (q | u) hh
    · exact (notMem_empty _ (inl_mem_disjSum.mp hh)).elim
    · exact inr_mem_disjSum.mpr (mem_univ _)
  · intro q hq
    rintro (r | u) hr
    · rw [inl_mem_disjSum, mem_singleton] at hr
      exact inl_mem_disjSum.mpr (hr.symm ▸ h q hq)
    · exact inr_mem_disjSum.mpr (mem_univ _)

end Pulse

variable {w : Fin n → Q → ℝ} (P : ∀ k, Pulse U E (w k))

def execute (a : Fin n × Q → Mode) := Quantum.evolve fun k => (P k).eval (fun q => a (k,q))

theorem varies : Grouped.Varying (execute P) (Function.uncurry w) := by
  rintro ⟨k,q⟩ a ha
  refine evolve_one (fun m i => (P i).eval (fun r => a m (i,r))) k ?_ ?_
  · refine ((P k).live.varies q (fun m r => a m (k,r)) ?_).left _
    exact ⟨ha.here, fun r hr => ha.away _ (by simpa using hr)⟩
  · intro i hi m
    exact congrArg (P i).eval (funext fun r => ha.away _ (by simp [hi]) _)

theorem gram (a : Fin n × Q → Mode) :
    (execute P a)ᴴ * execute P a ≤ 1 ∧
      (a = (fun _ => .actual) → (execute P a)ᴴ * execute P a = 1) := by
  refine evolve_gram _ fun i => ⟨(P i).gram _, ?_⟩
  rintro rfl
  exact (P i).complete

theorem support {S : Finset Q} {a : Fin n × Q → Mode}
    (h : ∀ k q, a (k, q) ≠ .ideal → q ∈ S) (i j : E) :
    (envBlock (execute P a) i j).IsSupportedOn (S.disjSum univ) := by
  induction n generalizing i j with
  | zero =>
    rw [execute, Quantum.evolve, List.ofFn_zero, List.reverse_nil, List.prod_nil,
      ← one_kronecker_one, PersistentEnv.envBlock_kronecker]
    exact (Matrix.isSupportedOn_one _).smul _
  | succ n ih =>
    rw [execute, Quantum.evolve_succ, envBlock_mul]
    change _ ∈ supportedOperators (fun _ : Q ⊕ U => F2) _
    refine sum_mem fun k _ => ?_
    have ht := ih (w := fun t => w t.succ) (fun t => P t.succ)
      (a := fun p => a (p.1.succ,p.2)) (fun t => h t.succ) i k
    exact ht.mul ((P 0).support (h 0) k j)

end Return

end

end AtomArray.Transport.Cat.Timeline
