/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Assumptions.Architecture
import FTQCLean.FT.PersistentEnvironment

/-!
# Safe SWAPs under CP faults: the ancillas are an environment of the data

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.1 and Figures 11.2, 15.1: qubits are moved by SWAP gates each of which touches at most
one data qubit, the other wire holding an ancilla whose value is irrelevant. A single faulty SWAP
then damages one data qubit only.

This file proves this for arbitrary CP faults, for every circuit. Let the wires `Q` of a circuit
hold data qubits `D` and ancillas `A`, the content of every wire at every time being given by a
bijection `Q ≃ D ⊕ A`. In the coordinates of the contents (`relabel`) a SWAP gate is the identity
(`relabel_swap_mul`), a gate on two data qubits is the gate on these qubits (`relabel_mul_twoSite`),
and a fault on some wires is a sum of products of an operator on the data qubits of these wires and
an operator on the ancillas (`relabel_mul_of_isSupportedOn`). So the ancillas, moved around by the
circuit and hit by all its faults, are a persistent environment of the data in the sense of
Theorem 10.3, and the noisy circuit on the wires is a noisy circuit on the data with an environment
(`Views.eval_mem`): a SWAP that touches one data qubit is a wait location of this qubit.

## Main definitions

* `contents`, `relabel`: the configurations of data and ancillas, and the change of coordinates.
* `withAnc`, `readAnc`: the input and output maps with an arbitrary state of the ancillas.
* `Views`: a gadget circuit on the wires that is a gadget circuit on the data, up to the contents
  of the wires.

## Main statements

* `Views.eval_mem`: **every fault-tolerance property of the circuit on the data holds for the
  circuit on the wires**, for the same fault path, with arbitrary faults.
* `Views.envBlock_mem`: the same with a persistent environment (Theorem 10.3).
-/

open Finset Matrix NearestNeighbor PersistentEnv
open scoped Kronecker

namespace SafeSwap

variable {Q D A : Type*} [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D] [Fintype A]
  [DecidableEq A]

/-! ### The coordinates of the contents -/

/-- **The configuration of the data and of the ancillas** when the wire `w` holds `e w`. -/
def contents (e : Q ≃ D ⊕ A) : (Q → F2) ≃ (D → F2) × (A → F2) :=
  (e.arrowCongr (Equiv.refl F2)).trans (Equiv.sumArrowEquivProdArrow D A F2)

omit [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem contents_apply (e : Q ≃ D ⊕ A) (x : Q → F2) :
    contents e x = (fun d => x (e.symm (Sum.inl d)), fun a => x (e.symm (Sum.inr a))) :=
  rfl

omit [Fintype Q] [DecidableEq Q] [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem contents_eq_iff (e : Q ≃ D ⊕ A) (x y : Q → F2) :
    contents e x = contents e y ↔ (∀ d, x (e.symm (Sum.inl d)) = y (e.symm (Sum.inl d))) ∧
      ∀ a, x (e.symm (Sum.inr a)) = y (e.symm (Sum.inr a)) := by
  rw [contents_apply, contents_apply, Prod.mk.injEq, funext_iff, funext_iff]

/-- **The change of coordinates** from the wires to the data and the ancillas they hold. -/
def relabel (e : Q ≃ D ⊕ A) : Matrix ((D → F2) × (A → F2)) (Q → F2) ℂ :=
  (1 : Matrix ((D → F2) × (A → F2)) ((D → F2) × (A → F2)) ℂ).submatrix id (contents e)

omit [DecidableEq D] [DecidableEq A] in
theorem relabel_mul {X : Type*} (e : Q ≃ D ⊕ A) (M : Matrix (Q → F2) X ℂ) :
    relabel e * M = M.submatrix (contents e).symm id :=
  Matrix.one_submatrix_mul _ _ _

omit [Fintype Q] [DecidableEq Q] in
theorem mul_relabel {Y : Type*} (e : Q ≃ D ⊕ A) (K : Matrix Y ((D → F2) × (A → F2)) ℂ) :
    K * relabel e = K.submatrix id (contents e) := by
  exact Matrix.mul_submatrix_one (Equiv.refl _) _ _

omit [DecidableEq D] [DecidableEq A] in
/-- **A SWAP gate moves the contents**: in the coordinates of the contents it is the identity. -/
theorem relabel_swap_mul (e : Q ≃ D ⊕ A) (u v : Q) :
    relabel ((Equiv.swap u v).trans e) * Clifford.swap u v = relabel e := by
  rw [relabel_mul]
  ext p x
  obtain ⟨y, rfl⟩ := (contents ((Equiv.swap u v).trans e)).surjective p
  rw [submatrix_apply, Equiv.symm_apply_apply, relabel, submatrix_apply, Matrix.one_apply, id, id,
    Clifford.swap, Matrix.of_apply]
  have h : contents ((Equiv.swap u v).trans e) y = contents e x ↔
      y = x ∘ Equiv.swap u v := by
    rw [show contents e x = contents ((Equiv.swap u v).trans e) (x ∘ Equiv.swap u v) by
      simp [contents_apply]]
    exact (contents _).injective.eq_iff
  simp only [h]

/-- **A gate on two wires holding data qubits is the gate on these qubits.** -/
theorem relabel_mul_twoSite (e : Q ≃ D ⊕ A) {u v : Q} {a b : D} (hu : e u = Sum.inl a)
    (hv : e v = Sum.inl b) (G : Matrix (F2 × F2) (F2 × F2) ℂ) :
    relabel e * twoSite u v G =
      (twoSite a b G ⊗ₖ (1 : Matrix (A → F2) (A → F2) ℂ)) * relabel e := by
  have hu' : e.symm (Sum.inl a) = u := by rw [← hu, Equiv.symm_apply_apply]
  have hv' : e.symm (Sum.inl b) = v := by rw [← hv, Equiv.symm_apply_apply]
  rw [relabel_mul, mul_relabel]
  ext p x
  obtain ⟨y, rfl⟩ := (contents e).surjective p
  rw [submatrix_apply, submatrix_apply, Equiv.symm_apply_apply, id, id, kroneckerMap_apply,
    contents_apply, contents_apply, Matrix.one_apply]
  simp only [twoSite, of_apply, hu', hv', mul_ite, mul_one, mul_zero]
  have h : (∀ k, k ≠ u → k ≠ v → y k = x k) ↔
      ((fun c => y (e.symm (Sum.inr c))) = fun c => x (e.symm (Sum.inr c))) ∧
        ∀ d, d ≠ a → d ≠ b → y (e.symm (Sum.inl d)) = x (e.symm (Sum.inl d)) := by
    constructor
    · intro h
      refine ⟨funext fun c => h _ (fun hc => ?_) fun hc => ?_, fun d hda hdb => h _ (fun hc => ?_)
        fun hc => ?_⟩
      · rw [← hu'] at hc
        exact Sum.inr_ne_inl (e.symm.injective hc)
      · rw [← hv'] at hc
        exact Sum.inr_ne_inl (e.symm.injective hc)
      · rw [← hu'] at hc
        exact hda (Sum.inl_injective (e.symm.injective hc))
      · rw [← hv'] at hc
        exact hdb (Sum.inl_injective (e.symm.injective hc))
    · rintro ⟨h1, h2⟩ k hku hkv
      rcases hk : e k with d | c
      · have hk' : e.symm (Sum.inl d) = k := by rw [← hk, Equiv.symm_apply_apply]
        rw [← hk']
        refine h2 d (fun hd => hku ?_) fun hd => hkv ?_
        · rw [← hk', hd, hu']
        · rw [← hk', hd, hv']
      · have hk' : e.symm (Sum.inr c) = k := by rw [← hk, Equiv.symm_apply_apply]
        rw [← hk']
        exact congrFun h1 c
  by_cases h1 : (fun c => y (e.symm (Sum.inr c))) = fun c => x (e.symm (Sum.inr c))
  · by_cases h2 : ∀ d, d ≠ a → d ≠ b → y (e.symm (Sum.inl d)) = x (e.symm (Sum.inl d))
    · rw [ite_eq_left (h.mpr ⟨h1, h2⟩), ite_eq_left h1, ite_eq_left h2]
    · rw [ite_eq_right fun h' => h2 (h.mp h').2, ite_eq_left h1, ite_eq_right h2]
  · rw [ite_eq_right fun h' => h1 (h.mp h').1, ite_eq_right h1]

/-- The operators that are products of an operator on the data qubits `T` and an operator on the
ancillas, and their linear combinations. -/
def onData (A : Type*) [Fintype A] [DecidableEq A] (T : Finset D) :
    Submodule ℂ (Matrix ((D → F2) × (A → F2)) ((D → F2) × (A → F2)) ℂ) :=
  Submodule.span ℂ {M | ∃ (K : Matrix (D → F2) (D → F2) ℂ) (W : Matrix (A → F2) (A → F2) ℂ),
    K.IsSupportedOn T ∧ M = K ⊗ₖ W}

/-- **A fault on some wires is a fault on the data qubits these wires hold**, up to operators on the
ancillas (Section 15.2.1: the value of the ancilla is irrelevant). -/
theorem relabel_mul_of_isSupportedOn (e : Q ≃ D ⊕ A) {S : Finset Q} {T : Finset D}
    (hT : ∀ d, e.symm (Sum.inl d) ∈ S → d ∈ T) {N : Matrix (Q → F2) (Q → F2) ℂ}
    (hN : N.IsSupportedOn S) :
    ∃ Z ∈ onData A T, relabel e * N = Z * relabel e := by
  let L : Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ]
      Matrix ((D → F2) × (A → F2)) ((D → F2) × (A → F2)) ℂ :=
    (Matrix.reindexLinearEquiv ℂ ℂ (contents e) (contents e)).toLinearMap
  refine ⟨L N, ?_, ?_⟩
  · have hspan : N ∈ Submodule.span ℂ (Set.range fun B : Q → Matrix F2 F2 ℂ =>
        piKron fun i => if i ∈ S then B i else 1) := by
      rw [← supportedOperators_eq_span_piKron]
      exact hN
    refine (Submodule.span_le (p := (onData A T).comap L)).mpr ?_ hspan
    rintro _ ⟨B, rfl⟩
    refine Submodule.subset_span ⟨piKron fun d => if d ∈ T then
        (if e.symm (Sum.inl d) ∈ S then B (e.symm (Sum.inl d)) else 1) else 1,
      piKron fun a => if e.symm (Sum.inr a) ∈ S then B (e.symm (Sum.inr a)) else 1,
      Matrix.isSupportedOn_piKron_ite _ _, ?_⟩
    ext p q
    obtain ⟨x, rfl⟩ := (contents e).surjective p
    obtain ⟨y, rfl⟩ := (contents e).surjective q
    change (piKron fun i => if i ∈ S then B i else 1) ((contents e).symm (contents e x))
      ((contents e).symm (contents e y)) = _
    rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply, kroneckerMap_apply, contents_apply,
      contents_apply, piKron_apply, piKron_apply, piKron_apply, ← e.symm.prod_comp,
      Fintype.prod_sum_type]
    congr 1
    refine Finset.prod_congr rfl fun d _ => ?_
    by_cases hd : e.symm (Sum.inl d) ∈ S
    · rw [ite_eq_left (hT d hd)]
    · simp only [ite_eq_right hd, ite_self]
  · rw [relabel_mul, mul_relabel]
    ext p x
    change _ = N ((contents e).symm p) ((contents e).symm (contents e x))
    rw [Equiv.symm_apply_apply]
    rfl

/-! ### Input and output with the ancillas -/

variable {X Y : Type*}

/-- **The input map with ancillas**: the data prepared by `J`, the ancillas in the arbitrary state
`φ`, on the wires that hold them. -/
def withAnc (e : Q ≃ D ⊕ A) (J : Matrix (D → F2) X ℂ) (φ : (A → F2) → ℂ) : Matrix (Q → F2) X ℂ :=
  Matrix.of fun x q => J (contents e x).1 q * φ (contents e x).2

/-- **The output map with ancillas**: the data read by `O`, the ancillas by the arbitrary functional
`χ` (a Kraus operator of discarding or measuring them). -/
def readAnc (e : Q ≃ D ⊕ A) (O : Matrix Y (D → F2) ℂ) (χ : (A → F2) → ℂ) : Matrix Y (Q → F2) ℂ :=
  Matrix.of fun y x => O y (contents e x).1 * χ (contents e x).2

omit [DecidableEq D] [DecidableEq A] in
theorem relabel_mul_withAnc (e : Q ≃ D ⊕ A) (J : Matrix (D → F2) X ℂ) (φ : (A → F2) → ℂ) :
    relabel e * withAnc e J φ =
      Matrix.of fun p q => J p.1 q * φ p.2 := by
  rw [relabel_mul]
  ext p q
  simp [withAnc]

omit [Fintype Q] [DecidableEq Q] in
theorem readAnc_eq (e : Q ≃ D ⊕ A) (O : Matrix Y (D → F2) ℂ) (χ : (A → F2) → ℂ) :
    readAnc e O χ =
      (Matrix.of fun y (p : (D → F2) × (A → F2)) => O y p.1 * χ p.2) * relabel e := by
  rw [mul_relabel]
  ext y x
  simp [readAnc]

/-! ### Circuits on the wires seen from the data -/

variable {n : ℕ}

/-- **The circuit `R` on the wires is the circuit `C` on the data**, the wire `w` holding `e k w`
before the location `k`: every location of `R` is the location of `C` with the same number in the
coordinates of the contents, the data qubits on the wires of a location of `R` are among the qubits
of that location of `C` (so a fault damages these only), and the ancillas start in the state `φ` and
end in the functional `χ`. -/
def Views (R : SeqGadget Q n X Y) (C : SeqGadget D n X Y) (e : Fin (n + 1) → (Q ≃ D ⊕ A))
    (φ χ : (A → F2) → ℂ) : Prop :=
  (∀ i, relabel (e i.succ) * R.gate i =
    (C.gate i ⊗ₖ (1 : Matrix (A → F2) (A → F2) ℂ)) * relabel (e i.castSucc)) ∧
  (∀ i d, (e i.succ).symm (Sum.inl d) ∈ R.supp i → d ∈ C.supp i) ∧
  R.inj = withAnc (e 0) C.inj φ ∧ R.out = readAnc (e (Fin.last n)) C.out χ

/-- The last step of a product of steps acts last. -/
theorem stepProd_castSucc {R : Type*} [Ring R] [Algebra ℂ R] {n : ℕ} (g N : Fin (n + 1) → R) :
    stepProd g N = N (Fin.last n) * g (Fin.last n) *
      stepProd (fun i => g i.castSucc) fun i => N i.castSucc := by
  rw [stepProd_apply, stepProd_apply, List.ofFn_succ, List.prod_cons, Fin.rev_zero]
  simp only [Fin.rev_succ]

/-- Changes of coordinates between the locations of a circuit cancel. -/
theorem relabel_mul_stepProd : ∀ {n : ℕ} (g N : Fin n → Matrix (Q → F2) (Q → F2) ℂ)
    (g' N' : Fin n → Matrix ((D → F2) × (A → F2)) ((D → F2) × (A → F2)) ℂ)
    (e : Fin (n + 1) → (Q ≃ D ⊕ A)),
    (∀ i, relabel (e i.succ) * g i = g' i * relabel (e i.castSucc)) →
    (∀ i, relabel (e i.succ) * N i = N' i * relabel (e i.succ)) →
    relabel (e (Fin.last n)) * stepProd g N = stepProd g' N' * relabel (e 0)
  | 0, _, _, _, _, _, _, _ => by simp [stepProd_apply]
  | n + 1, g, N, g', N', e, hg, hN => by
    have ih := relabel_mul_stepProd (fun i => g i.castSucc) (fun i => N i.castSucc)
      (fun i => g' i.castSucc) (fun i => N' i.castSucc) (fun i => e i.castSucc)
      (fun i => hg i.castSucc) fun i => hN i.castSucc
    rw [stepProd_castSucc, stepProd_castSucc, ← Fin.succ_last, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hN, Matrix.mul_assoc (N' _), hg, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc, Matrix.mul_assoc]
    exact congrArg (fun M => N' (Fin.last n) * (g' (Fin.last n) * M)) ih

/-- Reading the ancillas after a circuit is a combination of its environment blocks. -/
theorem sandwich_eq_sum_envBlock (O : Matrix Y (D → F2) ℂ) (J : Matrix (D → F2) X ℂ)
    (φ χ : (A → F2) → ℂ) (M : Matrix ((D → F2) × (A → F2)) ((D → F2) × (A → F2)) ℂ) :
    (Matrix.of fun y (p : (D → F2) × (A → F2)) => O y p.1 * χ p.2) *
        (M * Matrix.of fun p q => J p.1 q * φ p.2) =
      ∑ a, ∑ b, (χ a * φ b) • envBlock ((O ⊗ₖ (1 : Matrix (A → F2) (A → F2) ℂ)) * M *
        (J ⊗ₖ (1 : Matrix (A → F2) (A → F2) ℂ))) a b := by
  ext y q
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, envBlock, of_apply,
    Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, mul_ite,
    mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  calc _ = ∑ z, ∑ b, ∑ z', O y z * χ a * (M (z, a) (z', b) * (J z' q * φ b)) :=
        Finset.sum_congr rfl fun z _ => Finset.sum_comm
    _ = ∑ b, ∑ z, ∑ z', O y z * χ a * (M (z, a) (z', b) * (J z' q * φ b)) := Finset.sum_comm
    _ = ∑ b, ∑ z', ∑ z, O y z * χ a * (M (z, a) (z', b) * (J z' q * φ b)) :=
        Finset.sum_congr rfl fun b _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun z' _ =>
        Finset.sum_congr rfl fun z _ => by ring

namespace Views

variable {R : SeqGadget Q n X Y} {C : SeqGadget D n X Y} {e : Fin (n + 1) → (Q ≃ D ⊕ A)}
  {φ χ : (A → F2) → ℂ}

/-- **The safe SWAP conversion of a gadget with arbitrary faults** (Gottesman, Sections 15.2.1 and
15.2.2). Let the circuit `R` on the wires be the circuit `C` on the data moved around by SWAPs
through ancillas. If a fault-tolerance property `Sp` (a subspace of operators, as each property of
Definitions 10.13–10.18) holds for the Pauli branches of `C` on the fault path `Φ`, it holds for `R`
with arbitrary operators at the locations of `Φ`, for every state of the ancillas. -/
theorem eval_mem (h : Views R C e φ χ) {Sp : Submodule ℂ (Matrix Y X ℂ)} {Φ : Finset (Fin n)}
    (hC : ∀ P, C.toLocGadget.IsPauliFault Φ P → C.toLocGadget.pauliBranch P ∈ Sp)
    {N : Fin n → Matrix (Q → F2) (Q → F2) ℂ} (hN : R.toLocGadget.IsFaultFamily Φ N) :
    R.eval N ∈ Sp := by
  have hZ : ∀ i, ∃ Z ∈ C.interactions Φ i,
      relabel (e i.succ) * N i = Z * relabel (e i.succ) := by
    intro i
    by_cases hi : i ∈ Φ
    · obtain ⟨Z, hZ, hZN⟩ := relabel_mul_of_isSupportedOn (e i.succ) (h.2.1 i) (hN.1 i hi)
      refine ⟨Z, Submodule.span_le.mpr ?_ hZ, hZN⟩
      rintro _ ⟨K, W, hK, rfl⟩
      refine Submodule.subset_span ?_
      exact ⟨K, W, fun _ => hK, fun h' => absurd hi h', rfl⟩
    · obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (hN.2 i hi)
      refine ⟨c • 1, Submodule.smul_mem _ c (Submodule.subset_span
        ⟨1, 1, fun h' => absurd h' hi, fun _ => rfl, (one_kronecker_one).symm⟩), ?_⟩
      rw [← hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.one_mul]
  choose Z hZ₁ hZ₂ using hZ
  have key := relabel_mul_stepProd R.gate N (fun i => C.gate i ⊗ₖ 1) Z e h.1 hZ₂
  have hR : R.eval N = ∑ a, ∑ b, (χ a * φ b) • envBlock (C.envEval Z) a b := by
    have h1 : R.eval N = R.out * stepProd R.gate N * R.inj := rfl
    rw [h1, h.2.2.2, h.2.2.1, readAnc_eq, Matrix.mul_assoc _ (relabel _), key, Matrix.mul_assoc,
      Matrix.mul_assoc, relabel_mul_withAnc, sandwich_eq_sum_envBlock]
    rfl
  rw [hR]
  exact Submodule.sum_mem _ fun a _ => Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _
    (C.envBlock_mem_of_forall_pauli hC hZ₁ a b)

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- **The safe SWAP conversion with a persistent environment** (Theorem 10.3): as `eval_mem`, the
locations of `Φ` interacting with an environment `E` that persists through the circuit, shared by
all the wires and starting in an arbitrary state, possibly entangled with the input. -/
theorem envBlock_mem (h : Views R C e φ χ) {Sp : Submodule ℂ (Matrix Y X ℂ)} {Φ : Finset (Fin n)}
    (hC : ∀ P, C.toLocGadget.IsPauliFault Φ P → C.toLocGadget.pauliBranch P ∈ Sp)
    {U : Fin n → Matrix ((Q → F2) × E) ((Q → F2) × E) ℂ} (hU : ∀ i, U i ∈ R.interactions Φ i)
    (a b : E) : envBlock (R.envEval U) a b ∈ Sp :=
  R.envBlock_mem_of_forall_pauli (fun _ hP => h.eval_mem hC hP.isFaultFamily) hU a b

end Views

end SafeSwap
