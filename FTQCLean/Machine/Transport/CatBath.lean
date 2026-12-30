/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.PermutationBath
import FTQCLean.Machine.Transport.CatPerturbations

/-!
# A permutation-cat round retaining the bath at every cut

The qubits in a cat factory are fresh. The bath can be entangled with
the data when a round starts, and can carry information between the
factory and the contacts. The final measurement retains only the data
and the bath as quantum systems. The internal bath indices in the
support proof never become additional measured bits.
-/

open Finset Matrix Equiv ConstantOverheadCSS PermutationCat AmplitudeMasks
open PermutationCat.Quantum (MassBound evolve evolve_succ)
open PersistentEnv (Joint envBlock envBlockLM envBlock_mul envBlock_kronecker_one_mul)
open scoped Kronecker MatrixOrder ComplexOrder

namespace AtomArray.Transport.Cat.Bath

noncomputable section

open Contacts Amplitude

variable {Q U R E : Type} [Fintype Q] [Fintype U] [Fintype R] [Fintype E]
  [DecidableEq Q] [DecidableEq U] [DecidableEq R] [DecidableEq E]
  {s n : ℕ} {full : Prop} {η : ℝ}

section Register

/-- Insert fresh zero ancillas and let a matrix act on them alone. -/
def attach (Q : Type) [Fintype Q] [DecidableEq Q] :
    Quantum.Op U →ₗ[ℂ] Matrix (Q ⊕ U → F2) (Q → F2) ℂ where
  toFun P := Matrix.of fun w d => if (fun q => w (.inl q)) = d
    then P (fun u => w (.inr u)) 0 else 0
  map_add' M N := by ext; simp; split <;> simp
  map_smul' c M := by ext; simp

/-- Joint version of `attach`. Data are spectators but the bath is
part of the incoming state, not reset with the ancillas. -/
def prepare (Q : Type) [Fintype Q] [DecidableEq Q] :
    Joint U E →ₗ[ℂ] Matrix ((Q ⊕ U → F2) × E) ((Q → F2) × E) ℂ where
  toFun P := Matrix.of fun w d => if (fun q => w.1 (.inl q)) = d.1
    then P ((fun u => w.1 (.inr u)), w.2) (0, d.2) else 0
  map_add' M N := by ext; simp; split <;> simp
  map_smul' c M := by ext; simp

omit [Fintype U] [DecidableEq U] [Fintype E] [DecidableEq E] in
theorem block_prepare (M : Joint U E) (i j : E) :
    envBlock (prepare Q M) i j = attach Q (envBlock M i j) := rfl

omit [Fintype U] [DecidableEq U] [DecidableEq E] in
theorem prepare_apply (M : Joint U E) (v : (Q → F2) × E → ℂ)
    (d : Q → F2) (u : U → F2) (i : E) :
    (prepare Q M *ᵥ v) (Sum.elim d u,i) = ∑ j, M (u,i) (0,j) * v (d,j) := by
  rw [mulVec, dotProduct, Fintype.sum_prod_type, sum_comm]
  change (∑ j, ∑ x : Q → F2, (if d = x then M (u,i) (0,j) else 0) * v (x,j)) = _
  simp [ite_mul]

omit [DecidableEq E] in
theorem zero_apply (M : Joint U E) (v : E → ℂ) (u : U → F2) (i : E) :
    (M *ᵥ fun x => if x.1 = 0 then v x.2 else 0) (u,i) =
       ∑ j, M (u,i) (0,j) * v j := by
  simp only [mulVec, dotProduct, Fintype.sum_prod_type, mul_ite, mul_zero]
  rw [sum_comm]
  simp

theorem prepare_bound (M : Joint U E) (hm : Mᴴ * M ≤ 1) (he : full → Mᴴ * M = 1)
    (v : (Q → F2) × E → ℂ) :
    MassBound full (star (prepare Q M *ᵥ v) ⬝ᵥ prepare Q M *ᵥ v) (star v ⬝ᵥ v) := by
  let w := fun d (x : (U → F2) × E) => if x.1 = 0 then v (d,x.2) else 0
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
  rw [← (sumArrowEquivProdArrow Q U F2).symm.sum_comp, Fintype.sum_prod_type]
  refine MassBound.sum fun d => ?_
  refine (MassBound.of_eq ?_).trans ((MassBound.gram hm he (w d)).trans (MassBound.of_eq ?_))
  · simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]
    refine sum_congr rfl fun u _ => sum_congr rfl fun i _ => ?_
    change star ((prepare Q M *ᵥ v) (Sum.elim d u, i)) *
      ((prepare Q M *ᵥ v) (Sum.elim d u, i)) = _
    rw [prepare_apply, zero_apply M (fun j => v (d,j))]
  · simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, w]
    rw [sum_eq_single_of_mem 0 (mem_univ _) (fun u _ hu => ?_)]
    · simp
    · simp [hu]

end Register

section Read

/-- The final measurement row on the combined register. -/
def acquire (Q : Type) [Fintype Q] [DecidableEq Q] (y : U → F2) (z : R → F2) :
    Matrix (Q → F2) (Wire Q U R → F2) ℂ :=
  Matrix.of (fun d w => measure y z (Pi.single w 1) d)

theorem acquire_mulVec (y : U → F2) (z : R → F2) (w : (Wire Q U R → F2) → ℂ) :
    acquire Q y z *ᵥ w = measure y z w := by
  funext d
  simp only [mulVec, dotProduct, acquire, Matrix.of_apply, ConstantOverheadCSS.measure,
    Finset.sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  simp [Pi.single_apply, mul_ite, ite_mul]

theorem read_apply (y : U → F2) (z : R → F2) (w : (Wire Q U R → F2) × E → ℂ)
    (d : Q → F2) (i : E) :
    ((acquire Q y z ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) (d,i) =
      measure y z (fun x => w (x,i)) d := by
  rw [← acquire_mulVec]
  simp [mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, ite_mul]

theorem read_mass (w : (Wire Q U R → F2) × E → ℂ) :
    mass (fun y : U ⊕ R → F2 =>
      (acquire Q (fun u => y (.inl u)) (fun r => y (.inr r)) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ w) =
      star w ⬝ᵥ w := by
  simp only [mass, dotProduct, Fintype.sum_prod_type, Pi.star_apply, read_apply]
  simp_rw [sum_comm (s := (univ : Finset (Q → F2))) (t := (univ : Finset E))]
  rw [sum_comm, sum_comm (s := (univ : Finset (Wire Q U R → F2))) (t := (univ : Finset E))]
  exact sum_congr rfl fun i _ => dot_measure (fun x => w (x,i))

end Read

section Combine

variable (F : Joint (U ⊕ R) E) (M : Joint (Wire Q U R) E)

/-- One resolved branch. The bath is present before the fresh ancillas
are installed and after those ancillas are measured. -/
def instrument (y : U ⊕ R → F2) : Joint Q E :=
  (acquire Q (fun u => y (.inl u)) (fun r => y (.inr r)) ⊗ₖ 1) * (M * prepare Q F)

theorem instrument_bound (hf : Fᴴ * F ≤ 1) (hf' : full → Fᴴ * F = 1)
    (hm : Mᴴ * M ≤ 1) (hm' : full → Mᴴ * M = 1) (v : (Q → F2) × E → ℂ) :
    MassBound full (mass fun y => instrument F M y *ᵥ v) (star v ⬝ᵥ v) := by
  simp only [instrument, ← mulVec_mulVec]
  rw [read_mass]
  exact (MassBound.gram hm hm' _).trans (prepare_bound F hf hf' v)

/-- The bath index between preparation and contacts has to be
summed, even for fixed observed values of every measured ancilla. -/
theorem block_instrument (y : U ⊕ R → F2) (i j : E) :
    envBlock (instrument F M y) i j =
      ∑ k, acquire Q (fun u => y (.inl u)) (fun r => y (.inr r)) *
        (envBlock M i k * attach Q (envBlock F k j)) := by
  rw [instrument, envBlock_kronecker_one_mul, envBlock_mul, Matrix.mul_sum]
  simp only [block_prepare]

theorem instrument_first (f : Mode → Joint (U ⊕ R) E) (y : U ⊕ R → F2)
    (h : Split f η) : Split (fun m => instrument (f m) M y) η := by
  rw [Split] at h ⊢
  simp only [instrument, h, map_add, map_smul, Matrix.mul_add, Matrix.mul_smul]

theorem instrument_second (m : Mode → Joint (Wire Q U R) E) (y : U ⊕ R → F2)
    (h : Split m η) : Split (fun a => instrument F (m a) y) η := by
  rw [Split] at h ⊢
  simp only [instrument, h, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_smul]

end Combine

section Coefficients

theorem attach_input (G : Quantum.Op (W U s)) (v : (Q → F2) → ℂ) :
    attach Q G *ᵥ v =
      input (fun z u => (G *ᵥ vacuum) (Sum.elim u z)) v := by
  funext w
  have he : Sum.elim (fun i => w (.inr (.inl i))) (fun i => w (.inr (.inr i))) =
      fun i => w (.inr i) := by
    funext i
    cases i <;> rfl
  simp only [mulVec, dotProduct, attach, LinearMap.coe_mk, AddHom.coe_mk, Matrix.of_apply,
    input, vacuum_apply, he, ite_mul, zero_mul, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

theorem contract_eq (G : Quantum.Op (W U s))
    (M : Quantum.Op (Wire Q U (Record U s))) (y : U → F2) (z : Record U s → F2) :
    acquire Q y z * (M * attach Q G) =
      contract (fun z u => (G *ᵥ vacuum) (Sum.elim u z)) y z M := by
  apply Matrix.mulVecLin_injective
  refine LinearMap.ext fun v => ?_
  rw [Matrix.mulVecLin_apply, Matrix.mulVecLin_apply, ← mulVec_mulVec, ← mulVec_mulVec,
    acquire_mulVec, attach_input, contract_apply]

end Coefficients
section Layers

variable {X : Type} [Fintype X] [DecidableEq X]
  (L : Fin n → FlatCircuit U) (P : Fin n → Joint U E)

/-- Execute the ideal matchings in order, with a system-bath operator
immediately after each matching. -/
def execute : Joint U E :=
  evolve fun t => P t * (zeroOp (L t) ⊗ₖ 1)

theorem lift_gram {M : Matrix X X ℂ} (h : Mᴴ * M = 1) :
    (M ⊗ₖ (1 : Matrix E E ℂ))ᴴ * (M ⊗ₖ (1 : Matrix E E ℂ)) = 1 := by
  rw [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul, h, Matrix.one_mul,
    one_kronecker_one]

theorem gram_mul {M N : Matrix X X ℂ} (h : Mᴴ * M = 1) (g : Nᴴ * N = 1) :
    (M * N)ᴴ * (M * N) = 1 := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Mᴴ, h, Matrix.one_mul, g]

theorem execute_split {I : Type}
    (G : Fin n → (I → Mode) → Joint U E) (h : ∀ t, Expands (G t) η) :
    Expands (fun a : Fin n × I → Mode =>
      execute L fun t => G t (fun i => a (t, i))) η :=
  Quantum.Process.evolve_split (fun t b => G t b * (zeroOp (L t) ⊗ₖ 1))
    (fun t i a ha => (h t i a ha).right _)

theorem execute_gram (hl : ∀ t, (L t).numMeas = 0)
    (hg : ∀ t, (P t)ᴴ * P t ≤ 1) (hu : full → ∀ t, (P t)ᴴ * P t = 1) :
    (execute L P)ᴴ * execute L P ≤ 1 ∧
      (full → (execute L P)ᴴ * execute L P = 1) := by
  unfold execute
  induction n with
  | zero => simp [evolve]
  | succ n ih =>
    rw [evolve_succ]
    obtain ⟨h, g⟩ := ih (fun t => L t.succ) (fun t => P t.succ) (fun t => hl t.succ)
      (fun t => hg t.succ) (fun a t => hu a t.succ)
    have hl' := lift_gram (E := E) (gram_zeroOp _ (hl 0))
    exact ⟨gram_mul_le h (gram_mul_le (hg 0) hl'.le),
      fun a => gram_mul (g a) (gram_mul (hu a 0) hl')⟩

theorem envBlock_right (M : Joint U E) (D : Quantum.Op U) (i j : E) :
    envBlock (M * (D ⊗ₖ 1)) i j = envBlock M i j * D := by
  ext x y
  simp [envBlock, Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, mul_ite]

theorem execute_blocks (Z : Fin n → Finset U)
    (hs : ∀ t i j, (envBlock (P t) i j).IsSupportedOn (Z t))
    {S : Submodule ℂ (Quantum.Op U)}
    (h : ∀ H : Fin n → Quantum.Op U, (∀ t, (H t).IsSupportedOn (Z t)) →
      (evolve fun t => H t * zeroOp (L t)) ∈ S)
    (i j : E) : envBlock (execute L P) i j ∈ S := by
  have hx := Quantum.envBlock_evolve (fun t => P t * (zeroOp (L t) ⊗ₖ 1))
    (fun t V => ∃ M : Quantum.Op U, M.IsSupportedOn (Z t) ∧ V = M * zeroOp (L t))
    (fun t a b => ⟨_, hs t a b, envBlock_right _ _ _ _⟩) (S := S) 1 1
    (fun M hM => ?_) i j
  · simpa only [execute, Matrix.one_mul, Matrix.mul_one] using hx
  · choose H hH he using hM
    rw [Matrix.one_mul, Matrix.mul_one, funext he]
    exact h H hH

theorem cascade_eq (H : Fin n → Quantum.Op U) (v : (U → F2) → ℂ) :
    (evolve fun t => H t * zeroOp (L t)) *ᵥ v = cascade L H v := by
  induction n generalizing v with
  | zero => exact Matrix.one_mulVec v
  | succ n ih =>
    rw [evolve_succ, cascade_succ, ← mulVec_mulVec, ← mulVec_mulVec, ih]

end Layers

open Perturbations

section Factory

variable (p : Fin (s + 1) → Perm U) (τ : Perm (Fin s))

/-- Time zero prepares all Bell pairs. The remaining times compare
and close the flags. -/
def gate : Cut s → FlatCircuit (W U s)
  | none => start
  | some j => pulse p τ j

theorem gate_unmeasured (c : Cut s) : (gate p τ c).numMeas = 0 := by
  cases c with
  | none => rw [gate, start, FlatCircuit.numMeas_append, numMeas_hadamards, numMeas_controlled]
  | some j => rw [gate, Cat.Array.pulse_eq, numMeas_controlled]

variable (P : Cut s → Joint (W U s) E)

def factory : Joint (W U s) E :=
  execute (fun t => gate p τ (finSuccEquiv (s + 1) t)) (fun t => P (finSuccEquiv (s + 1) t))

/-- A factory block is a coherent sum of preparations consistent with
one common set of faulty locations. -/
theorem factory_span (G : Finset (Loc U (s + 1)))
    (hs : ∀ c i j, (envBlock (P c) i j).IsSupportedOn (area p c G)) (i j : E) :
    envBlock (factory p τ P) i j ∈ Submodule.span ℂ {V : Quantum.Op (W U s) |
      ∃ H : Faults U s, Supported p G H ∧ V *ᵥ vacuum = prepared p τ H} := by
  apply execute_blocks _ _ (fun t => area p (finSuccEquiv (s + 1) t) G) (fun t => hs _)
  intro H hH
  refine Submodule.subset_span ⟨⟨H 0, fun j => H j.succ⟩, ⟨hH 0, fun j => hH j.succ⟩, ?_⟩
  rw [evolve_succ, ← mulVec_mulVec, ← mulVec_mulVec]
  exact cascade_eq (pulse p τ) (fun j => H j.succ) _

end Factory

section Allowed

open PermutationCat.Syndrome

variable {J K V : Type} [Fintype J] [Fintype K] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq V] {nx nz : ℕ}
  {A : Matrix J Q F2} {B : Matrix K Q F2}
  (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s)) (a : Ports A V) (b : Ports B V)
  (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))
  {c : Quantum.Round J K Q V (s + 1)}
  {P : Cut s → Joint (W (Tips J K V) s) E} {M : Joint (Register J K Q V s) E}

set_option synthInstance.maxSize 1024 in
/-- Contact and factory blocks can use different intermediate bath
paths. They are constrained only by the same marked locations. -/
theorem allows_instrument (hτ : ∀ j, τ j ≠ j)
    (hs : ∀ r i j, (envBlock (P r) i j).IsSupportedOn (area (Batch.parallel (J ⊕ K) p) r
      (Batch.faults (Sum.elim c.x.faults c.z.faults))))
    (hm : ∀ i j, envBlock M i j ∈ Submodule.span ℂ
      {N | Interleaved (region a b c.ok (Record (Tips J K V) s)) (Contacts.circuit a b cx cz _) N})
    {y : Raw J K V s}
    (hr : Batch.Reports c A B (fun i => y (.inr i)) (fun i => y (.inl i))) (i j : E) :
    c.allows p a b (envBlock (instrument (factory (Batch.parallel (J ⊕ K) p) τ P) M y) i j) := by
  unfold Quantum.Round.allows
  rw [block_instrument]
  refine Submodule.sum_mem _ fun k _ => ?_
  have hf := factory_span _ τ P _ hs k j
  generalize envBlock (factory (Batch.parallel (J ⊕ K) p) τ P) k j = U at hf ⊢
  induction hf using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨H, hH, he⟩ := hL
    have h := hm i k
    generalize envBlock M i k = V at h ⊢
    induction h using Submodule.span_induction with
    | mem N hN =>
      rw [contract_eq, he]
      exact Contacts.allows p τ a b cx cz hτ hH hr hN
    | zero =>
      rw [Matrix.zero_mul, Matrix.mul_zero]
      exact Submodule.zero_mem _
    | add x x' _ _ hx hx' =>
      rw [Matrix.add_mul, Matrix.mul_add]
      exact Submodule.add_mem _ hx hx'
    | smul k x _ hx =>
      rw [Matrix.smul_mul, Matrix.mul_smul]
      exact Submodule.smul_mem _ _ hx
  | zero =>
    rw [map_zero, Matrix.mul_zero, Matrix.mul_zero]
    exact Submodule.zero_mem _
  | add x x' _ _ hx hx' =>
    rw [map_add, Matrix.mul_add, Matrix.mul_add]
    exact Submodule.add_mem _ hx hx'
  | smul k x _ hx =>
    rw [map_smul, Matrix.mul_smul, Matrix.mul_smul]
    exact Submodule.smul_mem _ _ hx

end Allowed


end

end AtomArray.Transport.Cat.Bath
