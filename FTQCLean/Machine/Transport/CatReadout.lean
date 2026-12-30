/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.CatExposure
import FTQCLean.FT.HilbertLift
import FTQCLean.FT.PermutationMemory

/-!
# The noisy physical branch belongs to the coherent memory model

We contract the joint wave function of the prepared cats, the noisy
data contacts and the final measurement bras. The branch operator on
the data is defined by this matrix contraction, independently of the
combinatorial decoder.

The propagation lemma for interleaved faults reduces arbitrary gate-cut
noise to a supported operator. By linearity it suffices to analyze a Pauli
at this cut (Gottesman, Corollary 2.5). Its tip part changes the readout
record and a scalar phase. The data part stays on the charged wires.
-/

open Finset Matrix Equiv ConstantOverheadCSS PauliFrame.ECCircuit
  PermutationCat PermutationCat.Syndrome

namespace AtomArray.Transport.Cat.Contacts

noncomputable section

section Readout

variable {Q U R : Type}

/-- Product of the input data state with the *joint* cat state. -/
def input (χ : (R → F2) → (U → F2) → ℂ) (ψ : (Q → F2) → ℂ)
    (w : Wire Q U R → F2) : ℂ :=
  χ (fun i => w (.inr (.inr i))) (fun i => w (.inr (.inl i))) * ψ (fun i => w (.inl i))

theorem slice_input (χ : (R → F2) → (U → F2) → ℂ) (ψ : (Q → F2) → ℂ)
    (u : U → F2) (z : R → F2) :
    slice (input χ ψ) u z = χ z u • ψ := rfl

def data (P : Pauli (Wire Q U R)) : Pauli Q :=
  GenPauli.ofSymp (Symp.mk (fun i => P.x (.inl i)) (fun i => P.z (.inl i)))

def toggle (P : Pauli (Wire Q U R)) (y : U → F2) (i : U) := y i + P.z (.inr (.inl i))

variable [Fintype U] [Fintype R] [Fintype Q] [DecidableEq U] [DecidableEq R] [DecidableEq Q]

def factor (P : Pauli (Wire Q U R)) (y : U → F2) :=
  Complex.I ^ P.phase.val * sgn (y ⬝ᵥ fun i => P.x (.inr (.inl i)))

/-- A Pauli before readout toggles the affected X-basis outcomes
and leaves precisely its data part, up to a global phase. -/
theorem measure_pauli (P : Pauli (Wire Q U R))
    (hf : ∀ i, P.x (.inr (.inr i)) = 0 ∧ P.z (.inr (.inr i)) = 0)
    (y : U → F2) (z : R → F2) (Ψ : (Wire Q U R → F2) → ℂ) :
    ConstantOverheadCSS.measure y z (Pauli.toMatrix P *ᵥ Ψ) =
      factor P y • (Pauli.toMatrix (data P) *ᵥ ConstantOverheadCSS.measure (toggle P y) z Ψ) := by
  let t (i : U) := P.x (.inr (.inl i))
  let r (i : U) := P.z (.inr (.inl i))
  funext d
  rw [Pi.smul_apply, smul_eq_mul, Pauli.toMatrix_mulVec_apply, ConstantOverheadCSS.measure,
    ConstantOverheadCSS.measure, ← Equiv.sum_comp (Equiv.addRight t), mul_sum, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  have hw : wires d (u + t) z + P.x = wires (d + (data P).x) u z := by
    funext i
    rcases i with q | i | j
    · rfl
    · simp [wires, t, add_assoc, F2.add_self]
    · simp [wires, (hf j).1]
  have hd : P.z ⬝ᵥ wires (d + (data P).x) u z =
      (data P).z ⬝ᵥ (d + (data P).x) + r ⬝ᵥ u := by
    simp only [dotProduct, Fintype.sum_sum_type, wires, Sum.elim_inr, Sum.elim_inl,
      fun j => (hf j).2, zero_mul, sum_const_zero, add_zero]
    rfl
  change hadRow y (u + t) * (Pauli.toMatrix P *ᵥ Ψ) (wires d (u + t) z) =
    _ * (_ * (hadRow (y + r) u * _))
  rw [Pauli.toMatrix_mulVec_apply, hw, hd, F2.neg_one_pow_val_add,
    hadRow_add_left, hadRow_add_right]
  simp only [factor, sgn, Pauli.phaseChar_toPhase,
    show (data P).phase = 0 from rfl, ZMod.val_zero, pow_zero, one_mul]
  change _ = (Complex.I ^ P.phase.val * (-1 : ℂ) ^ (y ⬝ᵥ t).val) *
    (_ * (_ * Ψ (wires (d + (data P).x) u z)))
  ring

/-- The unnormalized data matrix defined by the actual input,
contact matrix and final measurement. -/
def contract (χ : (R → F2) → (U → F2) → ℂ) (y : U → F2) (z : R → F2)
    (M : Quantum.Op (Wire Q U R)) : Quantum.Op Q :=
  Matrix.of fun d e => ConstantOverheadCSS.measure y z
    (M *ᵥ input χ (Pi.single e 1)) d

theorem contract_pauli (P : Pauli (Wire Q U R))
    (hf : ∀ i, P.x (.inr (.inr i)) = 0 ∧ P.z (.inr (.inr i)) = 0)
    (χ : (R → F2) → (U → F2) → ℂ) (y : U → F2) (z : R → F2)
    (M : Quantum.Op (Wire Q U R)) :
    contract χ y z (Pauli.toMatrix P * M) =
      factor P y • (Pauli.toMatrix (data P) * contract χ (toggle P y) z M) := by
  ext d e
  rw [contract, Matrix.of_apply, ← Matrix.mulVec_mulVec, measure_pauli P hf,
    Pi.smul_apply, Matrix.smul_apply, Matrix.mul_apply]
  rfl

variable (χ : (R → F2) → (U → F2) → ℂ) (y : U → F2) (z : R → F2)

theorem contract_add (M N : Quantum.Op (Wire Q U R)) :
    contract χ y z (M + N) = contract χ y z M + contract χ y z N := by
  ext d e
  simp [contract, ConstantOverheadCSS.measure, Matrix.add_mulVec, mul_add, sum_add_distrib]

theorem contract_smul (c : ℂ) (M : Quantum.Op (Wire Q U R)) :
    contract χ y z (c • M) = c • contract χ y z M := by
  ext d e
  simp only [contract, ConstantOverheadCSS.measure, Matrix.smul_mulVec, Matrix.of_apply,
    Pi.smul_apply, Matrix.smul_apply, smul_eq_mul, mul_sum]
  exact sum_congr rfl fun u _ => mul_left_comm _ _ _

end Readout

section Physical

variable {J K Q V R : Type} {nx nz s : ℕ} {A : Matrix J Q F2} {B : Matrix K Q F2}
  [Fintype J] [Fintype K] [Fintype Q] [Fintype V] [Fintype R]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq R]
  {a : Ports A V} {b : Ports B V} {c : Quantum.Round J K Q V (s + 1)}
  {y : Tips J K V → F2} {z : Record (Tips J K V) s → F2}

theorem contract_ideal (a : Ports A V) (b : Ports B V)
    (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz))
    (χ : (R → F2) → (Tips J K V → F2) → ℂ) (y : Tips J K V → F2) (z : R → F2) :
    contract χ y z (zeroOp (circuit a b cx cz R)) = kernel a b (χ z) y := by
  ext d e
  rw [contract, Matrix.of_apply,
    measure_circuit a b cx cz (fun u => slice_input χ (Pi.single e 1) u z),
    Matrix.mulVec_single_one]
  rfl

omit [DecidableEq R] [Fintype R] in
theorem kernel_noisy (a : Ports A V) (b : Ports B V) (p : Fin (s + 1) → Perm V)
    (τ : Perm (Fin s)) (E : Faults (Tips J K V) s) (z : Record (Tips J K V) s → F2)
    (y : Tips J K V → F2) :
    kernel a b (noisy (Batch.parallel (J ⊕ K) p) τ E z) y =
      Quantum.joint a b (Batch.weights p τ E z y) := by
  unfold kernel
  congr 1
  funext u v
  simp only [Batch.weights, Batch.amplitude, hadRow, scale, sgn, Pauli.phaseChar_toPhase]

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq R] in
private theorem untouched {P : Pauli (Wire Q (Tips J K V) R)} {ok : Q → Prop}
    (hP : P.support ⊆ region a b ok R) {i : Wire Q (Tips J K V) R}
    (hi : i ∉ region a b ok R) : P.x i = 0 ∧ P.z i = 0 := by
  have h : i ∉ P.support := fun hx => hi (hP hx)
  simpa [GenPauli.mem_support] using h

omit [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V] [DecidableEq R] in
/-- All toggled reports are incident to marked data, so the same
clean-report laws apply to the toggled string. -/
theorem reports_toggle {P : Pauli (Wire Q (Tips J K V) R)}
    (hP : P.support ⊆ region a b c.ok R) (hr : Batch.Reports c A B z y) :
    Batch.Reports c A B z (toggle P y) := by
  refine ⟨hr.xf, hr.zf, ?_, ?_⟩
  · intro j hj
    rw [hr.xm j hj, Batch.report, Batch.report]
    refine sum_congr rfl fun v _ => ?_
    have h : Sum.inr (Sum.inl (.inl j, v)) ∉ region a b c.ok R := by
      rw [mem_x]
      exact fun ⟨q, hq, _, hf⟩ => hf (hj.2 q hq)
    rw [toggle, (untouched hP h).2, add_zero]
  · intro k hk
    rw [hr.zm k hk, Batch.report, Batch.report]
    refine sum_congr rfl fun v _ => ?_
    have h : Sum.inr (Sum.inl (.inr k, v)) ∉ region a b c.ok R := by
      rw [mem_z]
      exact fun ⟨q, hq, _, hf⟩ => hf (hk.2 q hq)
    rw [toggle, (untouched hP h).2, add_zero]

variable (p : Fin (s + 1) → Perm V) (τ : Perm (Fin s)) {E : Faults (Tips J K V) s}
  {M : Quantum.Op (Wire Q (Tips J K V) (Record (Tips J K V) s))}

/-- Unnormalized data branch of the physical round, with an arbitrary
sequence of noisy contact gates. -/
def branch (E : Faults (Tips J K V) s)
    (M : Quantum.Op (Wire Q (Tips J K V) (Record (Tips J K V) s)))
    (y : Tips J K V → F2) (z : Record (Tips J K V) s → F2) :=
  contract (noisy (Batch.parallel (J ⊕ K) p) τ E) y z M

-- The full function space contains repeated sums and products of the wire types.
set_option synthInstance.maxSize 1024 in
omit [Fintype R] [DecidableEq R] in
/-- **Faulty physical contacts refine the coherent round model.**
The preparation can have joint faults across rows and across the two
check banks. The contacts may have arbitrary joint faults on all marked
data wires and their incident tips at every elementary gate cut. -/
theorem allows (a : Ports A V) (b : Ports B V)
    (cx : Ports Aᵀ (Fin nx)) (cz : Ports Bᵀ (Fin nz)) (hτ : ∀ j, τ j ≠ j)
    (hE : Supported (Batch.parallel (J ⊕ K) p)
      (Batch.faults (Sum.elim c.x.faults c.z.faults)) E)
    (hr : Batch.Reports c A B z y)
    (hM : Interleaved (region a b c.ok (Record (Tips J K V) s))
      (circuit a b cx cz (Record (Tips J K V) s)) M) :
    c.allows p a b (branch p τ E M y z) := by
  obtain ⟨N, hN, rfl⟩ := hM.collect (closed_circuit a b cx cz c.ok)
  clear hM
  have hs := LocGadget.isSupportedOn_mem_span_pauli hN
  clear hN
  unfold branch Quantum.Round.allows
  induction hs using Submodule.span_induction with
  | mem L hL =>
    obtain ⟨P, hp, rfl⟩ := hL
    change P.support ⊆ region a b c.ok _ at hp
    rw [contract_pauli P (fun i => untouched hp (flag_notMem i)), contract_ideal, kernel_noisy]
    refine Submodule.smul_mem _ _ (Batch.allows p τ a b hτ hE (reports_toggle hp hr) ?_)
    intro q hq
    exact untouched hp (i := .inl q) (fun hh => (mem_data _).mp hh hq)
  | zero =>
    rw [Matrix.zero_mul]
    have hz : contract (noisy (Batch.parallel (J ⊕ K) p) τ E) y z
        (0 : Quantum.Op (Wire Q (Tips J K V) (Record (Tips J K V) s))) = 0 := by
      ext
      simp [contract, ConstantOverheadCSS.measure]
    rw [hz]
    exact Submodule.zero_mem _
  | add x x' _ _ hx hx' =>
    rw [Matrix.add_mul, contract_add]
    exact Submodule.add_mem _ hx hx'
  | smul k x _ hx =>
    rw [Matrix.smul_mul, contract_smul]
    exact Submodule.smul_mem _ k hx

end Physical

/-- All live wires of the combined round. -/
abbrev Register (J K Q V : Type) (s : ℕ) :=
  Wire Q (Tips J K V) (Record (Tips J K V) s)

/-- One resolved physical branch. The observer sees the tip outcomes
and the verification bits. The Kraus matrices are hidden. -/
structure Trial (J K Q V : Type) (s : ℕ) where
  factory : Faults (Tips J K V) s
  contact : Quantum.Op (Register J K Q V s)
  y : Tips J K V → F2
  z : Record (Tips J K V) s → F2

section Repeated

variable {J K Q V : Type} {s T nx nz : ℕ} [Fintype J] [Fintype K] [Fintype Q] [Fintype V]
  [DecidableEq J] [DecidableEq K] [DecidableEq Q] [DecidableEq V]
  {C : CSSCode Q} (D : Quantum.Design C J K V (s + 1))
  (τ : Perm (Fin s)) (cx : Ports D.Aᵀ (Fin nx)) (cz : Ports D.Bᵀ (Fin nz))
  (X : Fin T → Trial J K Q V s)

/-- Classical processing retains all flags and only the row parities of
the tip outcomes. -/
def observed : Quantum.Record J K V (s + 1) T where
  x t j := Batch.flags (X t).z (.inl j)
  z t k := Batch.flags (X t).z (.inr k)
  mx t j := Batch.report (X t).y (.inl j)
  mz t k := Batch.report (X t).y (.inr k)

def matrices (t : Fin T) : Quantum.Op Q :=
  branch D.p τ (X t).factory (X t).contact (X t).y (X t).z

set_option synthInstance.maxSize 1024 in
/-- Physical noise assumptions for every round, in terms of the
charged sites. Consecutive rounds need fresh zeroed factory inputs. -/
def Valid (F : Finset (Site J K Q V (s + 1) T)) : Prop :=
  ∀ t, let c := (observed X).round F t
    Supported (Batch.parallel (J ⊕ K) D.p)
        (Batch.faults (Sum.elim c.x.faults c.z.faults)) (X t).factory ∧
      Interleaved (region D.a D.b c.ok (Record (Tips J K V) s))
        (circuit D.a D.b cx cz (Record (Tips J K V) s)) (X t).contact

variable {F : Finset (Site J K Q V (s + 1) T)}

set_option synthInstance.maxSize 1024 in
theorem valid_allows (hτ : ∀ j, τ j ≠ j) (h : Valid D cx cz X F) (t : Fin T) :
    ((observed X).round F t).allows D.p D.a D.b (matrices D τ X t) :=
  allows D.p τ D.a D.b cx cz hτ (h t).1
    ⟨fun _ => rfl, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩ (h t).2

/-- The full restricted branch belongs to the response subspace used
for sums of amplitudes on one measurement transcript. -/
theorem response (hτ : ∀ j, τ j ≠ j) (h : Valid D cx cz X F) (σ : J ⊕ K → F2) :
    D.recovery (observed X) σ * Quantum.evolve (matrices D τ X) *
      C.toStabCode.projector ∈ D.responses (observed X) σ F :=
  D.response (valid_allows D τ cx cz X hτ h) σ

/-- **Coherent fault tolerance of the physical branches.** The excluded
sets have the bound in `Quantum.Design.threshold`, with no assumptions
on which transcript or Kraus branch occurs on the remaining sets. -/
theorem coherent (hτ : ∀ j, τ j ≠ j) (h : Valid D cx cz X F) (hg : ¬ D.Failure F)
    (σ : J ⊕ K → F2) :
    ∃ γ : ℂ, D.recovery (observed X) σ * Quantum.evolve (matrices D τ X) *
      C.toStabCode.projector = γ • C.toStabCode.projector :=
  not_not.mp fun hn => hg ⟨_, _, σ, valid_allows D τ cx cz X hτ h, hn⟩

/-- **Correct all fault paths below half the CSS distance**, even
when all Kraus matrices at the charged cuts are arbitrary. -/
theorem correct (hτ : ∀ j, τ j ≠ j) (h : Valid D cx cz X F)
    {d : ℕ} (hd : C.toStabCode.DistGE d) (hf : 2 * #F < d) (σ : J ⊕ K → F2) :
    ∃ γ : ℂ, D.recovery (observed X) σ * Quantum.evolve (matrices D τ X) *
      C.toStabCode.projector = γ • C.toStabCode.projector :=
  D.correct (valid_allows D τ cx cz X hτ h) hd hf σ

end Repeated

end

end AtomArray.Transport.Cat.Contacts
