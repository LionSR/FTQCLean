/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.CoherentNoise.Blocks
import FTQCLean.FT.Generic.CoherentNoise.Close
import FTQCLean.FT.ExRec.Hilbert.Memory.ViewNoise

/-!
# Final states confined to subspaces, and coherent faults

Gottesman, Section 15.8.3: the final state of computer and bath is a sum over fault paths, in which
the faulty locations perform arbitrary operators on their qubits. The bad fault paths have a small
total amplitude (Lemma 15.7). For the good ones it is not enough that each of them alone gives the
right outcome distribution, since different fault paths interfere. This file states a linear
property of the final states that excludes the interference: for every memory `m` the final state of
the register lies in a subspace `E m`, the same for all good fault paths, and all vectors of `E m`
have one outcome law `τ`. Then every superposition of good fault paths has the outcome law `τ`.

The confinement is stated for realizations with completely positive block-local faults
(Definitions 10.2 and 10.3). It passes to fault runs in which the faulty locations perform any
operators: an operator on the qubits of a location is a combination of unitary operators on these
qubits, so a fault run is a combination of runs in which every faulty location performs a unitary
operator and every other location one Kraus operator of its instrument, and such a run is one branch
of a realization.

## Main definitions

* `HilbertMB.MemTower.QSpec.Confined`: the final states under faults on `Φ` lie in given subspaces.
* `HilbertMB.MemTower.QSpec.HasLaw`: the vectors of the subspaces have one outcome law.
* `HilbertMB.MemTower.QSpec.SharpOn`: both, for all fault paths of a family.
* `HilbertMB.MemTower.QSpec.SharpRuns`: the same for the fault runs with arbitrary operators.
* `HilbertMB.AmpLE`: the fault paths outside a family have the total amplitude `e` for all locally
  bounded families with given rates.
* `HilbertMB.MemTower.QSpec.SharpClose`: good fault paths with the outcome law `τ`, bad ones with
  the total amplitude `e`.

## Main statements

* `HilbertMB.MemTower.QSpec.SharpOn.sharpRuns`: confinement of the realizations gives confinement of
  the fault runs.
* `HilbertMB.MemTower.QSpec.SharpClose.step`: a step of the level reduction.
* `HilbertMB.MemTower.QSpec.SharpClose.cohClose`: every coherent family is within `e (2 + 3 e)` of
  `τ`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Definitions 10.2 and 10.3, Section 15.8.3, Lemma 15.7, eqs. (15.55)-(15.60), (15.97)-(15.104).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

/-! ### Positive matrices with their range in a subspace -/

namespace HilbertMB

section Range

variable {X R : Type} [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- The vector on the register and the environment that tests the functional `φ` of the register at
the configuration `e` of the environment. -/
def testVec (φ : Module.Dual ℂ (X → ℂ)) (e : R) : X × R → ℂ :=
  fun p => if p.2 = e then star (φ (Pi.single p.1 1)) else 0

omit [Fintype R] in
theorem dual_apply_eq_sum (φ : Module.Dual ℂ (X → ℂ)) (v : X → ℂ) :
    φ v = ∑ x, φ (Pi.single x 1) * v x := by
  conv_lhs => rw [show v = ∑ x, v x • Pi.single (M := fun _ : X => ℂ) x 1 by
    funext y; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact sum_congr rfl fun x _ => by rw [map_smul, smul_eq_mul, mul_comm]

/-- The pairing with a test vector. -/
theorem star_testVec_dotProduct (φ : Module.Dual ℂ (X → ℂ)) (e : R) (w : X × R → ℂ) :
    star (testVec φ e) ⬝ᵥ w = φ fun x => w (x, e) := by
  rw [dual_apply_eq_sum, dotProduct, Fintype.sum_prod_type]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single e (fun e' _ he => ?_) fun h => absurd (mem_univ _) h]
  · simp [testVec]
  · simp [testVec, he]

/-- **A positive matrix of the register and the environment has its columns in `E`** as soon as the
quadratic form vanishes on the test vectors of the functionals that vanish on `E`. -/
theorem forall_col_mem_iff {A : Matrix (X × R) (X × R) ℂ} (hA : A.PosSemidef)
    (E : Submodule ℂ (X → ℂ)) :
    (∀ e z, (fun x => A (x, e) z) ∈ E) ↔
      ∀ φ ∈ E.dualAnnihilator, ∀ e : R, star (testVec φ e) ⬝ᵥ A *ᵥ testVec φ e = 0 := by
  constructor
  · intro h φ hφ e
    rw [star_testVec_dotProduct]
    refine (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_
    have h1 : (fun x => (A *ᵥ testVec φ e) (x, e)) =
        ∑ z, testVec φ e z • fun x => A (x, e) z := by
      funext x
      simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact sum_congr rfl fun z _ => mul_comm _ _
    rw [h1]
    exact E.sum_mem fun z _ => E.smul_mem _ (h e z)
  · intro h e z
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff E _).1 fun φ hφ => ?_
    have h1 := congrFun (hA.dotProduct_mulVec_zero_iff.1 (h φ hφ e)) z
    have h2 : star ((A *ᵥ testVec φ e) z) = star (testVec φ e) ⬝ᵥ fun p => A p z := by
      rw [mulVec, dotProduct, star_sum, dotProduct]
      refine sum_congr rfl fun p _ => ?_
      rw [star_mul', mul_comm]
      exact congrArg₂ (· * ·) rfl (hA.isHermitian.apply p z)
    rw [h1, Pi.zero_apply, star_zero, star_testVec_dotProduct] at h2
    exact h2.symm

omit [Fintype X] [DecidableEq X] [Fintype R] [DecidableEq R]

/-- **A part of a positive matrix with its columns in `E`** has its columns in `E`. -/
theorem col_mem_of_posSemidef_sub [Finite X] [Finite R] {A B : Matrix (X × R) (X × R) ℂ}
    (hB : B.PosSemidef)
    (hAB : (A - B).PosSemidef) {E : Submodule ℂ (X → ℂ)} (hA : ∀ e z, (fun x => A (x, e) z) ∈ E) :
    ∀ e z, (fun x => B (x, e) z) ∈ E := by
  classical
  cases nonempty_fintype X
  cases nonempty_fintype R
  have hA' : A.PosSemidef := by simpa using hAB.add hB
  refine (forall_col_mem_iff hB E).2 fun φ hφ e => ?_
  have h1 := (forall_col_mem_iff hA' E).1 hA φ hφ e
  have h2 := hAB.dotProduct_mulVec_nonneg (testVec φ e)
  rw [sub_mulVec, dotProduct_sub, h1, zero_sub] at h2
  exact le_antisymm (neg_nonneg.1 h2) (hB.dotProduct_mulVec_nonneg _)

/-- **A term of a sum of positive matrices with its columns in `E`** has its columns in `E`. -/
theorem col_mem_of_sum [Finite X] [Finite R] {ι : Type*} {s : Finset ι}
    {A : ι → Matrix (X × R) (X × R) ℂ} (hA : ∀ i ∈ s, (A i).PosSemidef) {E : Submodule ℂ (X → ℂ)}
    (h : ∀ e z, (fun x => (∑ i ∈ s, A i) (x, e) z) ∈ E) {i : ι} (hi : i ∈ s) :
    ∀ e z, (fun x => A i (x, e) z) ∈ E := by
  classical
  refine col_mem_of_posSemidef_sub (hA i hi) ?_ h
  rw [← add_sum_erase s A hi, add_sub_cancel_left]
  exact posSemidef_sum _ fun j hj => hA j (mem_of_mem_erase hj)

/-- **A positive matrix has its columns in `E`** if its reduced matrix on the register has. -/
theorem col_mem_of_partialTraceRight [Finite X] [Fintype R] {A : Matrix (X × R) (X × R) ℂ}
    (hA : A.PosSemidef)
    {E : Submodule ℂ (X → ℂ)} (h : ∀ y, (fun x => partialTraceRight A x y) ∈ E) :
    ∀ e z, (fun x => A (x, e) z) ∈ E := by
  classical
  cases nonempty_fintype X
  refine (forall_col_mem_iff hA E).2 fun φ hφ e => ?_
  have h0 : ∑ e, star (testVec φ e) ⬝ᵥ A *ᵥ testVec φ e = 0 := by
    have h1 : ∀ e : R, star (testVec φ e) ⬝ᵥ A *ᵥ testVec φ e =
        ∑ y, star (φ (Pi.single y 1)) * φ fun x => A (x, e) (y, e) := by
      intro e
      rw [star_testVec_dotProduct]
      have h2 : (fun x => (A *ᵥ testVec φ e) (x, e)) =
          ∑ y, star (φ (Pi.single y 1)) • fun x => A (x, e) (y, e) := by
        funext x
        rw [mulVec, dotProduct, Fintype.sum_prod_type, Finset.sum_apply]
        refine sum_congr rfl fun y _ => ?_
        rw [sum_eq_single e (fun e' _ he => by simp [testVec, he])
          fun h => absurd (mem_univ _) h]
        simp [testVec, mul_comm]
      rw [h2, map_sum]
      exact sum_congr rfl fun y _ => by rw [map_smul, smul_eq_mul]
    simp only [h1]
    rw [sum_comm]
    refine sum_eq_zero fun y _ => ?_
    rw [← mul_sum, ← map_sum]
    have h3 : (∑ e, fun x => A (x, e) (y, e)) = fun x => partialTraceRight A x y := by
      funext x
      rw [Finset.sum_apply, partialTraceRight_apply]
    rw [h3, (Submodule.mem_dualAnnihilator φ).1 hφ _ (h y), mul_zero]
  exact (sum_eq_zero_iff_of_nonneg fun e _ => hA.dotProduct_mulVec_nonneg _).1 h0 e (mem_univ _)

end Range

end HilbertMB

/-! ### One branch of the state of a realization -/

namespace HilbertStrip

/-- **One branch of a step**: the state after a memory-controlled instrument is at least the
contribution of one memory and one Kraus operator. -/
theorem CKFam.posSemidef_step_sub {X M : Type} [Fintype X] [Fintype M] [DecidableEq M]
    (F : CKFam X M) {ρ : M → Matrix X X ℂ} (hρ : ∀ m, (ρ m).PosSemidef) (m : M)
    (k : (F.fam m).idx) :
    (F.step ρ (F.nxt m k) - (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ).PosSemidef := by
  classical
  have hps : ∀ m' (k' : (F.fam m').idx), (if F.nxt m' k' = F.nxt m k then
      (F.fam m').op k' * ρ m' * ((F.fam m').op k')ᴴ else 0).PosSemidef := fun m' k' => by
    split_ifs
    · exact (hρ m').mul_mul_conjTranspose_same _
    · exact PosSemidef.zero
  have h : F.step ρ (F.nxt m k) = (F.fam m).op k * ρ m * ((F.fam m).op k)ᴴ +
      (∑ k' ∈ univ.erase k, if F.nxt m k' = F.nxt m k then
        (F.fam m).op k' * ρ m * ((F.fam m).op k')ᴴ else 0) +
      ∑ m' ∈ univ.erase m, ∑ k', if F.nxt m' k' = F.nxt m k then
        (F.fam m').op k' * ρ m' * ((F.fam m').op k')ᴴ else 0 := by
    rw [CKFam.step, ← add_sum_erase univ _ (mem_univ m), ← add_sum_erase univ _ (mem_univ k),
      ite_eq_left rfl]
  rw [h, add_assoc, add_sub_cancel_left]
  exact (posSemidef_sum _ fun k' _ => hps m k').add
    (posSemidef_sum _ fun m' _ => posSemidef_sum _ fun k' _ => hps m' k')

namespace CMCircuit.Realization

variable {n : ℕ} {L M Out R : Type} [Fintype L] [DecidableEq L] {C : CMCircuit n L M Out}
  [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))} (r : C.Realization R F)

/-- The initial state sits at the initial memory. -/
theorem state_zero_mr0 : r.state 0 r.mr0 = r.initState := by
  change (CKFam.one : CKFam (L × R) r.Mr).step _ r.mr0 = _
  rw [CKFam.step_one, Pi.single_eq_same]

/-- One branch of a location of a realization. -/
theorem posSemidef_state_succ_sub {t : ℕ} (ht : t < n + 2) (mr : r.Mr)
    (k : ((r.loc ⟨t, ht⟩).fam mr).idx) :
    (r.state (t + 1) ((r.loc ⟨t, ht⟩).nxt mr k) - ((r.loc ⟨t, ht⟩).fam mr).op k *
      r.state t mr * (((r.loc ⟨t, ht⟩).fam mr).op k)ᴴ).PosSemidef := by
  rw [r.state_succ, locN, dite_eq_left ht]
  exact CKFam.posSemidef_step_sub _ (r.posSemidef_state t) mr k

end CMCircuit.Realization

end HilbertStrip

namespace HilbertMB

open HilbertStrip

namespace MemEC

section Span

variable {V R : Type} [Fintype V] [DecidableEq V]

/-- **An operator on the qubits `S` is a combination of unitary operators on `S`.** -/
theorem mem_span_unitary_of_isSupportedOn {S : Finset V} {N : Matrix (V → F2) (V → F2) ℂ}
    (h : Matrix.IsSupportedOn (X := fun _ : V => F2) N S) :
    N ∈ Submodule.span ℂ {U | Uᴴ * U = 1 ∧ Matrix.IsSupportedOn (X := fun _ : V => F2) U S} := by
  let ι : S ↪ V := Function.Embedding.subtype _
  have hS : (univ : Finset S).map ι = S := by
    ext v
    simp [ι]
  obtain ⟨N₀, -, rfl⟩ := exists_lift_of_isSupportedOn ι (S := univ) (by rwa [hS])
  have h0 : N₀ ∈ Submodule.span ℂ {U : Matrix (S → F2) (S → F2) ℂ | Uᴴ * U = 1} := by
    rw [Kit.Prog.span_isometry_eq_top]
    trivial
  have h1 := Submodule.mem_map_of_mem (f := (Kit.liftA ι).toLinearMap) h0
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨U, hU, rfl⟩
  refine ⟨?_, ?_⟩
  · change (Kit.lift ι U)ᴴ * Kit.lift ι U = 1
    rw [Kit.lift_conjTranspose, ← Kit.lift_mul, hU, Kit.lift_one]
  · have h2 := Kit.isSupportedOn_lift ι U
    rwa [hS] at h2

/-- **The operators of a location**: a faulty location performs combinations of unitary operators
on its qubits, any other one combinations of its Kraus operators with the bit shown. -/
theorem QOp.sp_le_span (a : QOp V R) (F : Prop) (r : R) (x : F2) :
    a.sp F r x ≤ Submodule.span ℂ {N | (F ∧ Nᴴ * N = 1 ∧
      Matrix.IsSupportedOn (X := fun _ : V => F2) N a.supp) ∨
        (¬ F ∧ ∃ o, a.bit o = x ∧ N = a.gate r o)} := by
  refine Submodule.span_le.2 fun N hN => ?_
  by_cases hF : F
  · have h : Matrix.IsSupportedOn (X := fun _ : V => F2) N a.supp := by
      rcases hN with ⟨-, h⟩ | ⟨o, -, rfl⟩
      · exact h
      · exact a.isSupportedOn_gate r o
    exact Submodule.span_mono (fun U hU => Or.inl ⟨hF, hU⟩) (mem_span_unitary_of_isSupportedOn h)
  · exact Submodule.subset_span (Or.inr ⟨hF, (hN.resolve_left fun h => hF h.1)⟩)

end Span

end MemEC

namespace MemTower

open MemEC

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [DecidableEq Out]
  (S : QSpec Q n Out) (Φ : Finset (Fin (n + 2)))

/-- **Confinement of the final state** (Gottesman, Definitions 10.2 and 10.3): in every realization
of the circuit with block-local faults confined to `Φ`, whatever the environment, the final state at
the memory `m` has its range on the register in the subspace `E m`. -/
def Confined (E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)) : Prop :=
  ∀ (r : S.circuit.AnyViewRealization S.layout.blk Φ) (m : Q → F2) (e : Q → r.Eb)
    (z : (Q → F2) × (Q → r.Eb)),
    (fun x => r.real.toViewRealization.toRealization.state (n + 2) m (x, e) z) ∈ E m

/-- **One outcome law on the subspaces**: at every memory `m`, the Gram form of the vectors of `E m`
on the readouts is `τ` times the inner product. -/
def HasLaw (E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)) (τ : Out → ℝ) : Prop :=
  ∀ m, ∀ v ∈ E m, ∀ v' ∈ E m, ∀ o,
    ∑ x with S.read m x = o, star (v x) * v' x = (∑ x, star (v x) * v' x) * τ o

/-- **The outcome law `τ` for all superpositions of the fault paths of a family `𝒢`**: the final
states under faults on the paths of `𝒢` lie in common subspaces, whose vectors have the outcome law
`τ`. -/
def SharpOn (𝒢 : Set (Finset (Fin (n + 2)))) (τ : Out → ℝ) : Prop :=
  ∃ E, S.HasLaw E τ ∧ ∀ Φ ∈ 𝒢, S.Confined Φ E

/-- The steps of a run with the outcomes `oo` and the faulty locations `Φ`. -/
def steps (oo : ∀ j, (S.kind j).op.O) : List (Step Q (Q → F2)) :=
  (List.finRange (n + 2)).map fun j => ((S.kind j).op, j ∈ Φ, (S.kind j).op.bit (oo j))

/-- **Confinement of the fault runs**: every fault run on `Φ`, its faulty locations performing any
operators on their qubits, ends in the subspace `E m` of its final memory `m`. -/
def RunsIn (E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)) : Prop :=
  ∀ (oo : ∀ j, (S.kind j).op.O), ∀ N ∈ runOps (S.steps Φ oo) 0,
    N *ᵥ S.input ∈ E (runMem (S.steps Φ oo) 0)

/-- **The outcome law `τ` for all superpositions of the fault runs on the paths of `𝒢`**. -/
def SharpRuns (𝒢 : Set (Finset (Fin (n + 2)))) (τ : Out → ℝ) : Prop :=
  ∃ E, S.HasLaw E τ ∧ ∀ Φ ∈ 𝒢, S.RunsIn Φ E

section Path

variable (oo : ∀ j, (S.kind j).op.O)

/-- The memory of the run with the outcomes `oo` after its first `t` locations. -/
def memAt : ℕ → Q → F2
  | 0 => 0
  | t + 1 => if h : t < n + 2 then
      (S.kind ⟨t, h⟩).op.next (memAt t) ((S.kind ⟨t, h⟩).op.bit (oo ⟨t, h⟩)) else memAt t

/-- **The state of a branch** after the first `t` locations: the faulty locations perform the
operators `U`, the others the Kraus operators of the outcomes `k`, at the memory of the run with
the outcomes `oo`. -/
noncomputable def vecAt (U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ)
    (k : ∀ j, (S.kind j).op.O) : ℕ → (Q → F2) → ℂ
  | 0 => S.input
  | t + 1 => if h : t < n + 2 then
      (if ⟨t, h⟩ ∈ Φ then U ⟨t, h⟩ else (S.kind ⟨t, h⟩).op.gate (S.memAt oo t) (k ⟨t, h⟩)) *ᵥ
        vecAt U k t else vecAt U k t

omit [DecidableEq Out] in
theorem memAt_succ {t : ℕ} (h : t < n + 2) : S.memAt oo (t + 1) =
    (S.kind ⟨t, h⟩).op.next (S.memAt oo t) ((S.kind ⟨t, h⟩).op.bit (oo ⟨t, h⟩)) := by
  rw [memAt, dite_eq_left h]

omit [DecidableEq Out] in
theorem vecAt_succ {U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ} {k : ∀ j, (S.kind j).op.O}
    {t : ℕ} (h : t < n + 2) : S.vecAt Φ oo U k (t + 1) =
      (if (⟨t, h⟩ : Fin (n + 2)) ∈ Φ then U ⟨t, h⟩ else
        (S.kind ⟨t, h⟩).op.gate (S.memAt oo t) (k ⟨t, h⟩)) *ᵥ S.vecAt Φ oo U k t := by
  rw [vecAt, dite_eq_left h]

omit [DecidableEq Out] in
theorem vecAt_congr {U U' : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ}
    {k k' : ∀ j, (S.kind j).op.O} : ∀ t, (∀ j : Fin (n + 2), j.val < t → U j = U' j ∧ k j = k' j) →
      S.vecAt Φ oo U k t = S.vecAt Φ oo U' k' t
  | 0, _ => rfl
  | t + 1, h => by
    have ih := vecAt_congr t fun j hj => h j (Nat.lt_succ_of_lt hj)
    unfold vecAt
    split_ifs with h1 h2
    · rw [ih, (h ⟨t, h1⟩ (Nat.lt_succ_self t)).1]
    · rw [ih, (h ⟨t, h1⟩ (Nat.lt_succ_self t)).2]
    · exact ih

/-- **The operators of the realization of a branch**: a faulty location applies `U j`, reporting the
outcome `k j`, the others are ideal. -/
noncomputable def branchOp (U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ)
    (k : ∀ j, S.circuit.O j) (j : Fin (n + 2))
    (g : S.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) (o : S.circuit.O j) :
    Matrix ((Q → F2) × (Q → Unit)) ((Q → F2) × (Q → Unit)) ℂ :=
  if j ∈ Φ then (if o = k j then U j ⊗ₖ 1 else 0) else g o ⊗ₖ 1

section BranchOp

omit [DecidableEq Out]

variable {Φ} {U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ} {k : ∀ j, S.circuit.O j}
  {j : Fin (n + 2)}

theorem branchOp_of_mem (h : j ∈ Φ) (g : S.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ) :
    S.branchOp Φ U k j g (k j) = U j ⊗ₖ 1 := by
  rw [branchOp, ite_eq_left h, ite_eq_left rfl]

theorem branchOp_of_ne (h : j ∈ Φ) (g : S.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    {o : S.circuit.O j} (ho : o ≠ k j) : S.branchOp Φ U k j g o = 0 := by
  rw [branchOp, ite_eq_left h, ite_eq_right ho]

theorem branchOp_of_notMem (h : j ∉ Φ) (g : S.circuit.O j → Matrix (Q → F2) (Q → F2) ℂ)
    (o : S.circuit.O j) : S.branchOp Φ U k j g o = g o ⊗ₖ 1 := by
  rw [branchOp, ite_eq_right h]

end BranchOp

/-- **The realization of a branch**: a faulty location applies the unitary operator `U j` and
reports the outcome `k j`, the others are ideal. -/
noncomputable def branchReal {U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ}
    (hU : ∀ j ∈ Φ, (U j)ᴴ * U j = 1 ∧
      Matrix.IsSupportedOn (X := fun _ : Q => F2) (U j) (S.kind j).op.supp)
    (k : ∀ j, S.circuit.O j) : S.circuit.ViewLocalRealization S.layout.blk Unit Φ where
  env := 1
  env_psd := PosSemidef.one
  env_trace := by simp [trace]
  I j := S.circuit.O j
  op j g o := S.branchOp Φ U k j g o
  outc _ _ o := o
  tp j m := by
    by_cases h : j ∈ Φ
    · rw [sum_eq_single (k j) (fun o _ ho => by
        rw [S.branchOp_of_ne h _ ho, Matrix.mul_zero]) fun h' => absurd (mem_univ _) h',
        S.branchOp_of_mem h, conjTranspose_kronecker, ← mul_kronecker_mul, (hU j h).1,
        conjTranspose_one, Matrix.one_mul, one_kronecker_one]
    · simp only [S.branchOp_of_notMem h]
      exact (KFam.idealOn_extOne _).isTP (S.circuit.gate_proj j m).tp
  ideal j hj m := by
    have h : S.branchOp Φ U k j (S.circuit.gate j m) =
        fun o => S.circuit.gate j m o ⊗ₖ 1 := funext fun o => S.branchOp_of_notMem hj _ o
    change IdealCM _ (KFam.mk _ (S.branchOp Φ U k j (S.circuit.gate j m))) _
    rw [h]
    exact idealCM_extOne _
  loc_local j m o := by
    by_cases h : j ∈ Φ
    · by_cases ho : o = k j
      · subst ho
        rw [S.branchOp_of_mem h]
        exact isBlockLocal_kronecker (hU j h).2 (Matrix.isSupportedOn_one _)
      · rw [S.branchOp_of_ne h _ ho]
        exact CMCircuit.isBlockLocal_zero _
    · rw [S.branchOp_of_notMem h]
      exact isBlockLocal_kronecker (S.gateLocal j m o) (Matrix.isSupportedOn_one _)

omit [DecidableEq Out] in
/-- **The branch is part of the state of its realization.** -/
theorem posSemidef_state_sub {U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ}
    (hU : ∀ j ∈ Φ, (U j)ᴴ * U j = 1 ∧
      Matrix.IsSupportedOn (X := fun _ : Q => F2) (U j) (S.kind j).op.supp)
    {k : ∀ j, (S.kind j).op.O} (hk : ∀ j, (S.kind j).op.bit (k j) = (S.kind j).op.bit (oo j)) :
    ∀ t ≤ n + 2, ((S.branchReal Φ hU k).toRealization.state t (S.memAt oo t) -
      vecMulVec (S.vecAt Φ oo U k t) (star (S.vecAt Φ oo U k t)) ⊗ₖ 1).PosSemidef := by
  have key : ∀ t, t ≤ n + 2 → ((S.branchReal Φ hU k).toRealization.state t (S.memAt oo t) -
      vecMulVec (S.vecAt Φ oo U k t) (star (S.vecAt Φ oo U k t)) ⊗ₖ 1).PosSemidef := by
    intro t
    induction t with
    | zero =>
      intro _
      have h : (S.branchReal Φ hU k).toRealization.state 0 (S.memAt oo 0) =
          vecMulVec S.input (star S.input) ⊗ₖ 1 :=
        (S.branchReal Φ hU k).toRealization.state_zero_mr0
      rw [h]
      change (vecMulVec S.input (star S.input) ⊗ₖ 1 -
        vecMulVec S.input (star S.input) ⊗ₖ 1 : Matrix _ _ ℂ).PosSemidef
      rw [sub_self]
      exact PosSemidef.zero
    | succ t ih =>
      intro ht'
      have ht : t < n + 2 := by omega
      set K : Matrix ((Q → F2) × (Q → Unit)) ((Q → F2) × (Q → Unit)) ℂ :=
        (if (⟨t, ht⟩ : Fin (n + 2)) ∈ Φ then U ⟨t, ht⟩ else
          (S.kind ⟨t, ht⟩).op.gate (S.memAt oo t) (k ⟨t, ht⟩)) ⊗ₖ 1 with hK
      have hstep : ((S.branchReal Φ hU k).toRealization.state (t + 1) (S.memAt oo (t + 1)) -
          K * (S.branchReal Φ hU k).toRealization.state t (S.memAt oo t) * Kᴴ).PosSemidef := by
        have h := (S.branchReal Φ hU k).toRealization.posSemidef_state_succ_sub ht (S.memAt oo t)
          (k ⟨t, ht⟩)
        have hm : S.memAt oo (t + 1) = (S.kind ⟨t, ht⟩).op.upd (S.memAt oo t) (k ⟨t, ht⟩) := by
          rw [S.memAt_succ oo ht, QOp.upd_eq_next, hk]
        have hop : S.branchOp Φ U k ⟨t, ht⟩ ((S.kind ⟨t, ht⟩).op.gate (S.memAt oo t))
            (k ⟨t, ht⟩) = K := by
          rw [hK]
          split_ifs with hΦ
          · exact S.branchOp_of_mem hΦ _
          · exact S.branchOp_of_notMem hΦ _ _
        rw [hm, ← hop]
        exact h
      have hv : vecMulVec (S.vecAt Φ oo U k (t + 1)) (star (S.vecAt Φ oo U k (t + 1))) ⊗ₖ
          (1 : Matrix (Q → Unit) (Q → Unit) ℂ) =
          K * (vecMulVec (S.vecAt Φ oo U k t) (star (S.vecAt Φ oo U k t)) ⊗ₖ 1) * Kᴴ := by
        rw [S.vecAt_succ Φ oo ht, hK, conjTranspose_kronecker, ← mul_kronecker_mul,
          ← mul_kronecker_mul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
          conjTranspose_one, Matrix.one_mul, Matrix.one_mul]
      have h := hstep.add ((ih (by omega)).mul_mul_conjTranspose_same K)
      rw [Matrix.mul_sub, Matrix.sub_mul, ← hv, sub_add_sub_cancel] at h
      exact h
  exact key

variable {S Φ}

omit [DecidableEq Out] in
/-- **A branch ends in the subspace of its memory.** -/
theorem Confined.vecAt_mem {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} (h : S.Confined Φ E)
    {U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ}
    (hU : ∀ j ∈ Φ, (U j)ᴴ * U j = 1 ∧
      Matrix.IsSupportedOn (X := fun _ : Q => F2) (U j) (S.kind j).op.supp)
    {k : ∀ j, (S.kind j).op.O} (hk : ∀ j, (S.kind j).op.bit (k j) = (S.kind j).op.bit (oo j)) :
    S.vecAt Φ oo U k (n + 2) ∈ E (S.memAt oo (n + 2)) := by
  set v := S.vecAt Φ oo U k (n + 2) with hv
  have h1 := col_mem_of_posSemidef_sub
    ((posSemidef_vecMulVec_self_star v).kronecker PosSemidef.one)
    (S.posSemidef_state_sub Φ oo hU hk (n + 2) le_rfl)
    (h ⟨Unit, S.branchReal Φ hU k⟩ (S.memAt oo (n + 2)))
  by_cases h0 : v = 0
  · rw [h0]
    exact Submodule.zero_mem _
  · obtain ⟨y, hy⟩ := Function.ne_iff.1 h0
    have h2 := Submodule.smul_mem _ (star (v y))⁻¹ (h1 (fun _ => ()) (y, fun _ => ()))
    refine (congrArg (· ∈ E (S.memAt oo (n + 2))) ?_).mp h2
    funext x
    rw [Pi.smul_apply, kroneckerMap_apply, one_apply_eq, mul_one, vecMulVec_apply, Pi.star_apply,
      smul_eq_mul, mul_left_comm, inv_mul_cancel₀ (star_ne_zero.2 hy), mul_one]

omit [DecidableEq Out] in
/-- **Confinement passes to fault runs with arbitrary operators** (Gottesman, Section 15.8.3): if in
every realization with block-local faults on `Φ` the final state at the memory `m` has its range in
`E m`, then every fault run on `Φ`, its faulty locations performing any operators on their qubits,
ends in the subspace of its final memory. -/
theorem Confined.runsIn {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} (h : S.Confined Φ E) :
    S.RunsIn Φ E := by
  intro oo N hN
  classical
  have hlen : (S.steps Φ oo).length = n + 2 := by simp [steps]
  have hget : ∀ (t : ℕ) (ht : t < n + 2), (S.steps Φ oo)[t]'(hlen.symm ▸ ht) =
      ((S.kind ⟨t, ht⟩).op, (⟨t, ht⟩ : Fin (n + 2)) ∈ Φ,
        (S.kind ⟨t, ht⟩).op.bit (oo ⟨t, ht⟩)) := fun t ht => by
    have e : (List.finRange (n + 2))[t]'(by simpa using ht) = ⟨t, ht⟩ := by simp
    have e' : ∀ j : Fin (n + 2), j = ⟨t, ht⟩ →
        ((S.kind j).op, j ∈ Φ, (S.kind j).op.bit (oo j)) =
          ((S.kind ⟨t, ht⟩).op, (⟨t, ht⟩ : Fin (n + 2)) ∈ Φ,
            (S.kind ⟨t, ht⟩).op.bit (oo ⟨t, ht⟩)) := by
      rintro _ rfl
      rfl
    exact (List.getElem_map _).trans (e' _ e)
  have hdrop : ∀ (t : ℕ) (ht : t < n + 2), (S.steps Φ oo).drop t =
      ((S.kind ⟨t, ht⟩).op, (⟨t, ht⟩ : Fin (n + 2)) ∈ Φ,
        (S.kind ⟨t, ht⟩).op.bit (oo ⟨t, ht⟩)) :: (S.steps Φ oo).drop (t + 1) := fun t ht => by
    rw [← hget t ht]
    exact List.drop_eq_getElem_cons _
  have hnext : ∀ (t : ℕ) (ht : t < n + 2), S.memAt oo (t + 1) = (S.kind ⟨t, ht⟩).op.next
      (S.memAt oo t) ((S.kind ⟨t, ht⟩).op.bit (oo ⟨t, ht⟩)) := fun t ht => S.memAt_succ oo ht
  -- the memory
  have hmem : ∀ d t, t + d = n + 2 →
      runMem ((S.steps Φ oo).drop t) (S.memAt oo t) = S.memAt oo (n + 2) := by
    intro d
    induction d with
    | zero =>
      rintro t rfl
      rw [List.drop_of_length_le hlen.le]
      rfl
    | succ d ih =>
      intro t ht
      rw [hdrop t (by omega), runMem_cons, ← hnext t (by omega)]
      exact ih (t + 1) (by omega)
  have hx' : runMem (S.steps Φ oo) 0 = S.memAt oo (n + 2) := hmem (n + 2) 0 (Nat.zero_add _)
  rw [hx']
  -- the runs from the location `t` on
  have key : ∀ d t, t + d = n + 2 → ∀ (U : Fin (n + 2) → Matrix (Q → F2) (Q → F2) ℂ)
      (k : ∀ j, (S.kind j).op.O), (∀ j ∈ Φ, (U j)ᴴ * U j = 1 ∧
        Matrix.IsSupportedOn (X := fun _ : Q => F2) (U j) (S.kind j).op.supp) →
      (∀ j, (S.kind j).op.bit (k j) = (S.kind j).op.bit (oo j)) →
      ∀ N ∈ runOps ((S.steps Φ oo).drop t) (S.memAt oo t),
        N *ᵥ S.vecAt Φ oo U k t ∈ E (S.memAt oo (n + 2)) := by
    intro d
    induction d with
    | zero =>
      rintro t rfl U k hU hk N hN
      rw [List.drop_of_length_le hlen.le, runOps_nil] at hN
      obtain ⟨c, rfl⟩ := Submodule.mem_one.1 hN
      rw [Algebra.algebraMap_eq_smul_one, smul_mulVec, one_mulVec]
      exact Submodule.smul_mem _ _ (h.vecAt_mem oo hU hk)
    | succ d ih =>
      intro t ht U k hU hk N hN
      have ht' : t < n + 2 := by omega
      rw [hdrop t ht', runOps_cons, ← hnext t ht'] at hN
      refine Submodule.mul_induction_on hN (fun N₁ hN₁ N₂ hN₂ => ?_) fun N₁ N₂ h₁ h₂ => by
        rw [add_mulVec]
        exact Submodule.add_mem _ h₁ h₂
      have hN₂' := QOp.sp_le_span _ _ _ _ hN₂
      clear hN hN₂
      induction hN₂' using Submodule.span_induction with
      | mem G hG =>
        rw [← mulVec_mulVec]
        rcases hG with ⟨hF, hG⟩ | ⟨hF, o', ho', rfl⟩
        · have h1 : G *ᵥ S.vecAt Φ oo U k t =
              S.vecAt Φ oo (Function.update U ⟨t, ht'⟩ G) k (t + 1) := by
            rw [S.vecAt_succ Φ oo ht']
            rw [ite_eq_left hF, Function.update_self]
            exact congrArg _ (S.vecAt_congr Φ oo t fun j hj => ⟨(Function.update_of_ne
              (fun e => hj.ne (congrArg Fin.val e)) _ _).symm, rfl⟩)
          rw [h1]
          refine ih (t + 1) (by omega) _ k (fun j hj => ?_) hk N₁ hN₁
          by_cases hjt : j = ⟨t, ht'⟩
          · subst hjt
            rwa [Function.update_self]
          · rw [Function.update_of_ne hjt]
            exact hU j hj
        · have h1 : (S.kind ⟨t, ht'⟩).op.gate (S.memAt oo t) o' *ᵥ S.vecAt Φ oo U k t =
              S.vecAt Φ oo U (Function.update k ⟨t, ht'⟩ o') (t + 1) := by
            rw [S.vecAt_succ Φ oo ht']
            rw [ite_eq_right hF, Function.update_self]
            exact congrArg _ (S.vecAt_congr Φ oo t fun j hj => ⟨rfl, (Function.update_of_ne
              (fun e => hj.ne (congrArg Fin.val e)) _ _).symm⟩)
          rw [h1]
          refine ih (t + 1) (by omega) U _ hU (fun j => ?_) N₁ hN₁
          by_cases hjt : j = ⟨t, ht'⟩
          · subst hjt
            rw [Function.update_self, ho']
          · rw [Function.update_of_ne hjt]
            exact hk j
      | zero =>
        rw [Matrix.mul_zero, zero_mulVec]
        exact Submodule.zero_mem _
      | add G G' _ _ h₁ h₂ =>
        rw [Matrix.mul_add, add_mulVec]
        exact Submodule.add_mem _ h₁ h₂
      | smul c G _ h₁ =>
        rw [Matrix.mul_smul, smul_mulVec]
        exact Submodule.smul_mem _ _ h₁
  exact key (n + 2) 0 (Nat.zero_add _) (fun _ => 1) oo
    (fun j _ => ⟨by simp, Matrix.isSupportedOn_one _⟩) (fun _ => rfl) N hN

end Path

/-- **The outcome law of the realizations is that of the fault runs.** -/
theorem SharpOn.sharpRuns {S : QSpec Q n Out} {𝒢 : Set (Finset (Fin (n + 2)))} {τ : Out → ℝ}
    (h : S.SharpOn 𝒢 τ) : S.SharpRuns 𝒢 τ := by
  obtain ⟨E, hE, h⟩ := h
  exact ⟨E, hE, fun Φ hΦ => (h Φ hΦ).runsIn⟩

/-! ### Total amplitudes of the bad fault paths -/

universe w

open Classical in
/-- **The fault paths outside `𝒢` have the total amplitude `e` at the rates `ρ`**: for every family
of vectors of a normed space, locally bounded with the rates `ρ`, the sum over the fault paths
outside `𝒢` has norm at most `e` (Gottesman, Section 15.8.3, Lemma 15.7). -/
def _root_.HilbertMB.AmpLE {L : Type} [Fintype L] [DecidableEq L] (𝒢 : Set (Finset L))
    (ρ : L → ℝ) (e : ℝ) : Prop :=
  ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Finset L → V),
    IsLocallyBounded W ρ → ‖∑ Φ with Φ ∉ 𝒢, W Φ‖ ≤ e

/-- **The total amplitude of the fault paths whose bad locations do not form a good fault path**: it
is at most that of the bad fault paths at the rates `ρ`, if the sums over the fault paths with the
same bad locations are locally bounded with the rates `ρ`. -/
theorem _root_.HilbertMB.AmpLE.comap {L L' : Type} [Fintype L] [DecidableEq L] [Fintype L']
    [DecidableEq L'] {𝒢 : Set (Finset L)} {ρ : L → ℝ} {ρ' : L' → ℝ} {e : ℝ}
    (h : AmpLE.{w} 𝒢 ρ e) (bad : Finset L' → Finset L)
    (hb : ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Finset L' → V),
      IsLocallyBounded W ρ' → IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) ρ) :
    AmpLE.{w} {Φ | bad Φ ∈ 𝒢} ρ' e := by
  classical
  intro V _ _ W hW
  refine le_of_eq_of_le (congrArg norm ?_) (h V _ (hb V W hW))
  rw [← sum_fiberwise_of_maps_to (s := univ.filter fun Φ => Φ ∉ {Φ | bad Φ ∈ 𝒢})
    (t := univ.filter fun Ω => Ω ∉ 𝒢) (g := bad) fun Φ hΦ => by simpa using hΦ]
  refine sum_congr (filter_congr fun _ _ => Iff.rfl) fun Ω hΩ => ?_
  rw [filter_filter]
  refine sum_congr (filter_congr fun Φ _ => ?_) fun _ _ => rfl
  exact ⟨fun h => h.2, fun h => ⟨fun h' => (mem_filter.1 hΩ).2 (h ▸ h'), h⟩⟩

/-- **The good fault paths have the outcome law `τ`, the bad ones the total amplitude `e`** at the
rates `ρ` of the locations. -/
def SharpClose (S : QSpec Q n Out) (ρ : Fin (n + 2) → ℝ) (τ : Out → ℝ) (e : ℝ) : Prop :=
  ∃ 𝒢 : Set (Finset (Fin (n + 2))), S.SharpOn 𝒢 τ ∧ AmpLE.{w} 𝒢 ρ e

/-- **A step of the level reduction**: if the outcome law passes from the good fault paths of `S`
to those fault paths of `S'` whose bad locations form a good fault path of `S`, and the sums over
the fault paths with the same bad locations are locally bounded with the rates `ρ`, then the bounds
for `S` at the rates `ρ` hold for `S'` at the rates `ρ'`. -/
theorem SharpClose.step {S : QSpec Q n Out} {Q' : Type} [Fintype Q'] [DecidableEq Q'] {n' : ℕ}
    {S' : QSpec Q' n' Out} {ρ : Fin (n + 2) → ℝ} {ρ' : Fin (n' + 2) → ℝ} {τ : Out → ℝ} {e : ℝ}
    (h : SharpClose.{w} S ρ τ e) (bad : Finset (Fin (n' + 2)) → Finset (Fin (n + 2)))
    (hs : ∀ 𝒢, S.SharpOn 𝒢 τ → S'.SharpOn {Φ | bad Φ ∈ 𝒢} τ)
    (hb : ∀ (V : Type w) [NormedAddCommGroup V] [NormedSpace ℝ V] (W : Finset (Fin (n' + 2)) → V),
      IsLocallyBounded W ρ' → IsLocallyBounded (fun Ω => ∑ Φ with bad Φ = Ω, W Φ) ρ) :
    SharpClose.{w} S' ρ' τ e := by
  obtain ⟨𝒢, h𝒢, hA⟩ := h
  exact ⟨_, hs 𝒢 h𝒢, hA.comap bad hb⟩

end QSpec

end MemTower

/-! ### The final state of computer and bath -/

namespace SteaneKit

open Kit ACircuit MemEC MemTower HilbertStrip QHam QCoh CoherentTower NonMarkovianModel

universe w

variable {u : Prop} {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type}
  {S : QSpec Q n Out}

/-- The final memory of the run with a record. -/
noncomputable def memR (S : QSpec Q n Out) (h : ∀ j, InjOK u (S.kind j).op)
    (o : (circOf S h).Rec) : Q → F2 :=
  (circOf S h).prog.data.memL ((circOf S h).visR o) (List.finRange (n + 2)) (circOf S h).m0

/-- **The amplitude vectors on a fault path lie, record by record, in the subspaces of its
memories.** -/
theorem slice_mem_of_runsIn (h : ∀ j, InjOK u (S.kind j).op) {Φ : Finset (Fin (n + 2))}
    {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)} (hr : S.RunsIn Φ E)
    {ξ : (circOf S h).Rec × (Q → F2) → ℂ} (hξ : ξ ∈ (circOf S h).runSpan Φ)
    (o : (circOf S h).Rec) : (fun x => ξ (o, x)) ∈ E (memR S h o) := by
  obtain ⟨N, hN, hNe⟩ := hξ o
  let oo : ∀ j, (S.kind j).op.O := fun j => toO (S.kind j).op (h j) (o j)
  have hl : ((List.finRange (n + 2)).map fun j =>
      ((S.kind j).op, j ∈ Φ, ovb _ ((circOf S h).visR o j))) = S.steps Φ oo :=
    List.map_congr_left fun j _ => by
      rw [show ovb _ ((circOf S h).visR o j) = (S.kind j).op.bit (oo j) from
        (bit_toO (S.kind j).op (h j) (o j)).symm]
  have h1 : memR S h o = runMem (S.steps Φ oo) 0 :=
    (memL_circOf S h (· ∈ Φ) _ _ _).trans (congrArg (runMem · 0) hl)
  have h2 : N ∈ runOps (S.steps Φ oo) 0 :=
    (congrArg (N ∈ runOps · 0) hl).mp ((ops_circOf S h (· ∈ Φ) _ _ _).le hN)
  rw [h1, ← hNe]
  exact hr oo N h2

variable [DecidableEq Out]

/-- **The last step** (Gottesman, eqs. (15.97)-(15.104)): if the good fault paths have the outcome
law `τ` and the bad ones the total amplitude `e` at the rate `p` of every location, then every
coherent family of the rate `p` is within `e (2 + 3 e)` of `τ`. -/
theorem _root_.HilbertMB.MemTower.QSpec.SharpClose.cohClose [Fintype Out]
    (h : ∀ j, InjOK u (S.kind j).op) {p : ℝ} {τ : Out → ℝ} {e : ℝ}
    (hS : QSpec.SharpClose.{w} S (fun _ => p) τ e) (hτ : IsProbDist τ) :
    CohClose.{w} (circOf S h) p τ (e * (2 + 3 * e)) := by
  classical
  obtain ⟨𝒢, h𝒢, hA⟩ := hS
  obtain ⟨E, hE, hr⟩ := h𝒢.sharpRuns
  intro H₀ H _ _ _ _ Wt hW h₀ h1 hn
  -- the good part
  have hgood : (∑ Φ with Φ ∈ 𝒢, Wt Φ) h₀ ∈ Submodule.span ℂ {w | ∃ ξ ∈
      {ξ : (circOf S h).Rec × (Q → F2) → ℂ | ∀ o, (fun x => ξ (o, x)) ∈ E (memR S h o)},
        ∃ h : H, w = tensV ξ h} := by
    rw [_root_.sum_apply]
    refine Submodule.sum_mem _ fun Φ hΦ => Submodule.span_mono ?_ (hW.mem Φ h₀)
    rintro w ⟨ξ, hξ, hh, rfl⟩
    exact ⟨ξ, slice_mem_of_runsIn h (hr Φ (mem_filter.1 hΦ).2) hξ, hh, rfl⟩
  obtain ⟨κ, hκ⟩ := factor_of_gram (circOf S h).readR (P := τ) (fun ξ hξ ξ' hξ' => by
    refine ⟨∑ o, ∑ x, star (ξ (o, x)) * ξ' (o, x), fun out => ?_⟩
    rw [gramQ, sum_filter, Fintype.sum_prod_type, sum_mul]
    refine sum_congr rfl fun o _ => ?_
    rw [← sum_filter]
    exact hE (memR S h o) _ (hξ o) _ (hξ' o) out) hgood
  -- the bad part
  have hbad : ‖(∑ Φ with Φ ∉ 𝒢, Wt Φ) h₀‖ ≤ e :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) h1).trans (hA _ Wt hW.bound))
  have hsplit : (∑ Φ, Wt Φ) h₀ =
      (∑ Φ with Φ ∈ 𝒢, Wt Φ) h₀ + (∑ Φ with Φ ∉ 𝒢, Wt Φ) h₀ := by
    rw [← sum_filter_add_sum_filter_not univ (· ∈ 𝒢), _root_.add_apply]
  rw [hsplit] at hn ⊢
  exact statDist_outDistQ_le_of_factor _ hn hbad hτ hκ

end SteaneKit

end HilbertMB
