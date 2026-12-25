/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLocal
import FTQCLean.FT.Tower.CoherentTruncated

/-!
# Coherent non-Markovian noise on Clifford circuits: the fault-path expansion in Hilbert space

`FTQCLean.FT.Tower.Coherent` proves Theorem 15.5 for coherent noise on *bit* circuits, whose ideal
gates permute computational basis states, so that the fault-path operators can be followed on
configurations. This file sets up coherent noise with a shared bath on the **quantum** Clifford
circuits of `FTQCLean.FT.Tower.PhaseCircuit` (preparations of `|0⟩`/`|+⟩`, `CNOT`, `H`, `S`, `S†`,
waits, `Z`/`X` measurements) and proves the operator form of Lemma 14.5 that the threshold
theorem of `FTQCLean.FT.Tower.CoherentCliffordTower` needs: each term of the fault-path expansion
only produces records that the circuit with Pauli faults on its fault path produces with positive
Born probability.

## The model

* **Computer, register and bath.** The state space is `ℓ²((L → Bool) × (Q → F2)) ⊗ H`
  (`CoherentTower.StateSp (QCoh.Cfg L Q) H`): a register cell for every location (the outcome of a
  measurement, the branch of a preparation), the qubits in the computational basis, and a bath
  `H`, any complex inner product space, possibly infinite-dimensional, shared by all locations
  and kept throughout the computation.
* **Locations.** A location `l` writes its cell: the operator `QCoh.slotOp l M E` reads the input
  with the cell `l` cleared and writes into it every bit `b` with the operator `M b ⊗ E b` on
  qubits and bath. The ideal location is `slotOp l K A` with `K b` the ideal Kraus operators of the
  location (`QCoh.idealK`, `STower.skraus` without fault) and any bath operators `A b` (the bath's
  own dynamics, with memory).
* **Coherent noise** (`QCoh.QNoise`). Every location operator `V l` is a contraction and splits as
  `V l = G l + (V l - G l)` with `G l` ideal and the faulty part a finite sum
  `∑_i slotOp l (M_i) (E_i)` of operators acting on the qubits of the location
  (`QCoh.IsLocalMat`), its cell and the bath, of norm at most `q`. As `M_i` and `E_i` are arbitrary
  local matrices and bath operators, this is every operator on the qubits of the location, its cell
  and the bath (the algebraic tensor product, which is everything since the first factor is
  finite-dimensional). The bath may correlate faults in space and time without restriction.
* **Readout.** The register is read in the computational basis; the record of the circuit is the
  content of the measurement cells (`QCoh.regRec`), and its outcome is the readout of the circuit.

## Main statements

* `QCoh.slotOp_vec`: a location acting on a register-qubit-bath product vector.
* `QCoh.QNoise.sum_pathOp_and_isLocallyBounded` (eqs. (15.34)-(15.38)): the evolution is the sum of
  the fault-path operators, which are locally bounded with the rate `q`.
* `QCoh.mem_span_gens_prod` (**the fault-path operator is a combination of Pauli-fault
  circuits**): the image of the initial state `|0⟩ ⊗ φ₀ ⊗ h₀` under the fault-path operator of
  `Φ` lies in the span of the vectors `|s⟩ ⊗ K_{F, m} φ₀ ⊗ h`, `K_{F, m}` the Kraus operator of
  the branch `m` of the circuit with Pauli faults `F` confined to `Φ`, `s` a register whose record
  is that of the branch. The ideal parts keep this form, and the faulty parts are expanded in
  Pauli faults (`QCoh.mem_span_skraus`).
* `QCoh.QNoise.bornLaw_pos_of_pathOp_ne_zero` (**Lemma 14.5 in Hilbert space, the support
  form**): if the fault-path operator of `Φ` maps the initial state to a vector with a nonzero
  component at a
  register `s`, then some Pauli fault pattern confined to `Φ` gives the outcome read from `s`
  positive Born probability (`STower.Circuit.bornLaw`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2 (eqs. (15.33)-(15.38)), Section 15.8.3 (Definition 15.2, Lemma 15.6, the fault-path
expansion (15.34)), Theorem 10.1, Lemma 14.5.
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower CoherentTower

/-! ### The state space and the operators of the locations -/

section Space

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The configurations of register and qubits. -/
abbrev Cfg (L Q : Type) : Type := (L → Bool) × (Q → F2)

/-- **The operator of a location writing its cell `l`**: it reads the input with the cell `l`
cleared, and writes every bit `b` into the cell with the operator `M b` on the qubits and `E b` on
the bath:
`(slotOp l M E Ψ)(s, x) = ∑_y M (s l) x y • E (s l) (Ψ (s[l := 0], y))`. -/
noncomputable def slotOp (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (E : Bool → H →L[ℂ] H) : CoherentTower.Op (Cfg L Q) H :=
  (PiLp.continuousLinearEquiv 2 ℂ (fun _ : Cfg L Q => H)).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun p : Cfg L Q =>
      ∑ y, M (p.1 l) p.2 y • (E (p.1 l) ∘L
        PiLp.proj (𝕜 := ℂ) 2 (fun _ : Cfg L Q => H) (Function.update p.1 l false, y))

theorem slotOp_apply (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H)
    (Ψ : StateSp (Cfg L Q) H) (p : Cfg L Q) :
    slotOp l M E Ψ p = ∑ y, M (p.1 l) p.2 y • E (p.1 l) (Ψ (Function.update p.1 l false, y)) := by
  simp [slotOp]

/-- The product vector `|s⟩ ⊗ φ ⊗ h` of a register, a vector of the qubits and a bath vector. -/
noncomputable def vec (s : L → Bool) (φ : (Q → F2) → ℂ) (h : H) : StateSp (Cfg L Q) H :=
  WithLp.toLp 2 fun p : Cfg L Q => if p.1 = s then φ p.2 • h else 0

omit [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem vec_apply (s : L → Bool) (φ : (Q → F2) → ℂ) (h : H) (p : Cfg L Q) :
    vec s φ h p = if p.1 = s then φ p.2 • h else 0 := rfl

/-- The product vector is linear in its qubit part. -/
noncomputable def vecL (s : L → Bool) (h : H) : ((Q → F2) → ℂ) →ₗ[ℂ] StateSp (Cfg L Q) H where
  toFun φ := vec s φ h
  map_add' φ ψ := by
    ext p
    simp only [vec_apply, PiLp.add_apply, Pi.add_apply, add_smul]
    split_ifs <;> simp
  map_smul' c φ := by
    ext p
    simp only [vec_apply, PiLp.smul_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul]
    split_ifs <;> simp

/-- The matrix-vector product as a linear function of the matrix. -/
def mulVecR (φ : (Q → F2) → ℂ) : Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] (Q → F2) → ℂ where
  toFun N := N *ᵥ φ
  map_add' N N' := Matrix.add_mulVec N N' φ
  map_smul' c N := Matrix.smul_mulVec c N φ

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] [InnerProductSpace ℂ H] in
theorem sum_apply' {ι : Type*} (s : Finset ι) (f : ι → StateSp (Cfg L Q) H) (p : Cfg L Q) :
    (∑ i ∈ s, f i) p = ∑ i ∈ s, f i p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [sum_insert hi, sum_insert hi, PiLp.add_apply, ih]

/-- **A location acting on a product vector** whose cell `l` is clear: it writes every bit `b`
into the cell, with `M b` on the qubits and `E b` on the bath. -/
theorem slotOp_vec (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (E : Bool → H →L[ℂ] H)
    {s : L → Bool} (hs : s l = false) (φ : (Q → F2) → ℂ) (h : H) :
    slotOp l M E (vec s φ h) = ∑ b, vec (Function.update s l b) (M b *ᵥ φ) (E b h) := by
  ext p
  rw [slotOp_apply, sum_apply', Fintype.sum_bool]
  simp only [vec_apply]
  have key : ∀ b, (p.1 = Function.update s l b ↔ p.1 l = b ∧ Function.update p.1 l false = s) := by
    intro b
    constructor
    · intro h'
      rw [h']
      refine ⟨Function.update_self _ _ _, ?_⟩
      rw [Function.update_idem, ← hs, Function.update_eq_self]
    · rintro ⟨hb, he⟩
      rw [← hb, ← he, Function.update_idem, Function.update_eq_self]
  by_cases hp : Function.update p.1 l false = s
  · simp only [hp, ite_true, map_smul, mulVec, dotProduct, ← smul_assoc, smul_eq_mul]
    rw [← Finset.sum_smul]
    cases hb : p.1 l
    · rw [ite_eq_right (fun h => by simpa [hb] using ((key true).mp h).1),
        ite_eq_left ((key false).mpr ⟨hb, hp⟩), zero_add]
    · rw [ite_eq_left ((key true).mpr ⟨hb, hp⟩),
        ite_eq_right (fun h => by simpa [hb] using ((key false).mp h).1), add_zero]
  · simp only [hp, ite_false, map_zero, smul_zero, sum_const_zero]
    rw [ite_eq_right (fun h => hp ((key true).mp h).2),
      ite_eq_right (fun h => hp ((key false).mp h).2),
      add_zero]

end Space

/-! ### The noisy Clifford circuit -/

section Circuit

variable {Out : Type} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The ideal Kraus operators of the location `x` of the circuit `D`. -/
noncomputable def idealK (D : STower.Circuit Out) (x : D.L × Op D.Q) (b : Bool) :
    Matrix (D.Q → F2) (D.Q → F2) ℂ :=
  skraus (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2 0 b

/-- **The record read from the register**: the cells of the measurements of the program. -/
def regRec {L Q : Type} [DecidableEq L] (P : List (L × Op Q)) (s : L → Bool) : L → Bool :=
  P.foldl (fun r x => qupd x.1 x.2 (s x.1) r) 0

/-- The labels of a circuit in reverse order of time. -/
def labelEquivS (D : STower.Circuit Out) : Fin (D.prog.map Prod.fst).length ≃ D.L :=
  Fin.revPerm.trans (List.Nodup.getEquivOfForallMemList _ D.nodup D.complete)

/-- **The evolution of a circuit** as a multilinear function of its location operators: the
time-ordered product, later locations to the left (eq. (15.34)). -/
noncomputable def evolS (D : STower.Circuit Out) (A : Type*) [Ring A] [Algebra ℂ A] :
    MultilinearMap (RingHom.id ℂ) (fun _ : D.L => A) A :=
  (MultilinearMap.mkPiAlgebraFin ℂ _ A).domDomCongr (labelEquivS D)

theorem evolS_apply (D : STower.Circuit Out) {A : Type*} [Ring A] [Algebra ℂ A] (y : D.L → A) :
    evolS D A y = (D.prog.map fun x => y x.1).reverse.prod := by
  rw [evolS, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  congr 1
  have h1 : (fun i => y (labelEquivS D i)) =
      fun i => (fun j : Fin (D.prog.map Prod.fst).length => y (D.prog.map Prod.fst)[(j : ℕ)])
        i.rev := by
    funext i
    rfl
  rw [h1]
  refine (ofFn_rev (fun j : Fin _ => y (D.prog.map Prod.fst)[(j : ℕ)])).trans ?_
  rw [List.ofFn_getElem_eq_map, List.map_map]
  rfl

/-- The evolution is contractive in each factor. -/
theorem norm_evolS_le (D : STower.Circuit Out) {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
    [NormOneClass A] (y : D.L → A) : ‖evolS D A y‖ ≤ ∏ l, ‖y l‖ := by
  rw [evolS, MultilinearMap.domDomCongr_apply, MultilinearMap.mkPiAlgebraFin_apply]
  refine (List.norm_prod_le _).trans (le_of_eq ?_)
  rw [List.map_ofFn, List.prod_ofFn]
  exact Equiv.prod_comp (labelEquivS D) fun l => ‖y l‖

/-- A faulty part of a location: a finite sum of operators acting on the qubits of the location,
its cell and the bath. -/
def IsLocalFault (D : STower.Circuit Out) (x : D.L × Op D.Q)
    (B : CoherentTower.Op (Cfg D.L D.Q) H) : Prop :=
  ∃ (n : ℕ) (M : Fin n → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (E : Fin n → Bool → H →L[ℂ] H),
    (∀ i b, IsLocalMat (opSupp x.2) (M i b)) ∧ B = ∑ i, slotOp x.1 (M i) (E i)

/-- **Coherent non-Markovian noise on a Clifford circuit** (Gottesman, Definition 15.2 at the level
of locations; eqs. (15.33)-(15.38) for the purified independent model). The computer (register
and qubits) and a bath `H` shared by all locations evolve by the time-ordered product of the
location operators `V l`. Every `V l` is a contraction and splits as `V l = G l + (V l - G l)`:
* the **ideal part** `G l` is the ideal location on register and qubits, with any operators on
  the bath (the bath's own dynamics, with memory);
* the **faulty part** `V l - G l` acts only on the qubits of the location, its cell and the bath,
  with norm at most `q`: the coherent error amplitude of the location. -/
structure QNoise (D : STower.Circuit Out) (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (q : ℝ) where
  /-- The actual location operators on register, qubits and bath. -/
  V : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- Their ideal parts. -/
  G : D.L → CoherentTower.Op (Cfg D.L D.Q) H
  /-- The locations are contractions. -/
  norm_V_le : ∀ l, ‖V l‖ ≤ 1
  /-- The ideal part performs the ideal location, with any action on the bath. -/
  ideal : ∀ x ∈ D.prog, ∃ A : Bool → H →L[ℂ] H, G x.1 = slotOp x.1 (idealK D x) A
  /-- The faulty part acts only on the qubits of the location, its cell and the bath. -/
  local_fault : ∀ x ∈ D.prog, IsLocalFault D x (V x.1 - G x.1)
  /-- The coherent error amplitude of every location is at most `q`. -/
  norm_sub_le : ∀ l, ‖V l - G l‖ ≤ q

namespace QNoise

variable {D : STower.Circuit Out} {q : ℝ}

/-- The evolution of computer and bath under the noise. -/
noncomputable def evolution (N : QNoise D H q) : CoherentTower.Op (Cfg D.L D.Q) H :=
  evolS D _ N.V

/-- The fault-path operators of eq. (15.34): the faulty part at the locations of `Φ`, the ideal
part elsewhere. -/
noncomputable def pathOp (N : QNoise D H q) (Φ : Finset D.L) : CoherentTower.Op (Cfg D.L D.Q) H :=
  evolS D _ (Φ.piecewise (fun l => N.V l - N.G l) N.G)

variable [Nontrivial H]

/-- **Eqs. (15.34)-(15.38)**: the evolution is the sum of the fault-path operators, and these are
locally bounded with the rate `q`. -/
theorem sum_pathOp_and_isLocallyBounded (N : QNoise D H q) :
    ∑ Φ, N.pathOp Φ = N.evolution ∧ IsLocallyBounded N.pathOp fun _ => q := by
  obtain ⟨h1, h2⟩ := NonMarkovianModel.isLocallyBounded_split
    (evolS D (CoherentTower.Op (Cfg D.L D.Q) H)) (norm_evolS_le D) N.G
    (fun l => N.V l - N.G l) fun l => by
      rw [add_sub_cancel]
      exact N.norm_V_le l
  refine ⟨h1.trans (by simp only [add_sub_cancel]; rfl), fun S => (h2 S).trans ?_⟩
  exact prod_le_prod₀ (fun _ _ => norm_nonneg _) fun l _ => N.norm_sub_le l

end QNoise

end Circuit

/-! ### Lemma 14.5 in Hilbert space: the fault-path operators are Pauli-fault circuits -/

section Paths

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
variable (β had ph dg : L → Bool)

omit [Fintype L] in
theorem skprod_updateF (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (m : L → Bool) (f : Fault) :
    skprod β had ph dg (Function.update F l f) P m = skprod β had ph dg F P m :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 1

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
theorem qrec_updateF (F : L → Fault) {P : List (L × Op Q)} {l : L}
    (hl : l ∉ P.map Prod.fst) (m : L → Bool) (f : Fault) :
    qrec β (Function.update F l f) P m = qrec β F P m :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 0

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
theorem regRec_snoc (P : List (L × Op Q)) (x : L × Op Q) (s : L → Bool) :
    regRec (P ++ [x]) s = qupd x.1 x.2 (s x.1) (regRec P s) := by
  simp [regRec, List.foldl_append]

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
theorem regRec_update {P : List (L × Op Q)} {l : L} (hl : l ∉ P.map Prod.fst) (s : L → Bool)
    (b : Bool) : regRec P (Function.update s l b) = regRec P s :=
  foldl_congr_mem (fun x hx _ => by rw [Function.update_of_ne (ne_of_not_mem_fst hl hx)]) 0

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
theorem qupd_congr (l : L) (op : Op Q) {c c' : Bool} (h : isMeas op = true → c = c')
    (r : L → Bool) : qupd l op c r = qupd l op c' r := by
  cases op with
  | meas q => rw [h rfl]
  | _ => rfl

theorem bool_add_false (b : Bool) : b + false = b := by
  cases b <;> rfl

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
theorem flipOf_zero (b : Bool) : flipOf b (0 : Fault) = false := by
  cases b <;> rfl

variable (φ₀ : (Q → F2) → ℂ)

/-- The image `K_{F, m} φ₀` of the input under the Kraus operator of a branch. -/
noncomputable def kvec (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) : (Q → F2) → ℂ :=
  skprod β had ph dg F P m *ᵥ φ₀

omit [Fintype L] in
theorem kvec_snoc (F : L → Fault) {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (m : L → Bool) (f : Fault) (b : Bool) :
    kvec β had ph dg φ₀ (Function.update F x.1 f) (P ++ [x]) (Function.update m x.1 b) =
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 f b *ᵥ kvec β had ph dg φ₀ F P m := by
  simp only [kvec, skprod_snoc, Function.update_self, skprod_update _ _ _ _ _ hx,
    skprod_updateF _ _ _ _ _ hx, mulVec_mulVec]

/-- The column of the Kraus operator of the branch `m` at `|0…0⟩`: `K_{F, m} |0…0⟩`. -/
noncomputable def kcol (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) : (Q → F2) → ℂ :=
  fun x => skprod β had ph dg F P m x 0

omit [Fintype L] [DecidableEq L] in
theorem kvec_zero (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) :
    kvec β had ph dg (fun u => if u = 0 then 1 else 0) F P m = kcol β had ph dg F P m := by
  funext u
  simp [kvec, kcol, mulVec, dotProduct]

omit [Fintype L] in
theorem kcol_snoc (F : L → Fault) {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (m : L → Bool) (f : Fault) (b : Bool) :
    kcol β had ph dg (Function.update F x.1 f) (P ++ [x]) (Function.update m x.1 b) =
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 f b *ᵥ kcol β had ph dg F P m := by
  rw [← kvec_zero, kvec_snoc _ _ _ _ _ _ x hx, kvec_zero]

/-- **The vectors of the Pauli-fault circuits after the prefix `P`**: `|s⟩ ⊗ K_{F, m} φ₀ ⊗ h`
with Pauli faults `F` confined to `Φ`, a register `s` whose cells outside `P` are clear and whose
record is the record of the branch `m`. -/
def gens (Φ : Finset L) (P : List (L × Op Q)) : Set (StateSp (Cfg L Q) H) :=
  {Ψ | ∃ (s : L → Bool) (F : L → Fault) (m : L → Bool) (h : H),
    (∀ l, l ∉ Φ → F l = 0) ∧ (∀ l, l ∉ P.map Prod.fst → s l = false) ∧
      qrec β F P m = regRec P s ∧ Ψ = vec s (kvec β had ph dg φ₀ F P m) h}

/-- A linear map sends the span of `S` into the span of `T` if it sends `S` into it. -/
theorem map_mem_span {E : Type*} [AddCommGroup E] [Module ℂ E] (f : E →ₗ[ℂ] E) {S T : Set E}
    (h : ∀ v ∈ S, f v ∈ Submodule.span ℂ T) {v : E} (hv : v ∈ Submodule.span ℂ S) :
    f v ∈ Submodule.span ℂ T := by
  have : Submodule.span ℂ S ≤ (Submodule.span ℂ T).comap f := Submodule.span_le.mpr h
  exact this hv

variable {β had ph dg φ₀}

/-- **An ideal location keeps the Pauli-fault form.** -/
theorem ideal_step {Φ : Finset L} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∉ Φ) (A : Bool → H →L[ℂ] H) {Ψ : StateSp (Cfg L Q) H}
    (hΨ : Ψ ∈ gens β had ph dg φ₀ Φ P) :
    slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A Ψ ∈
      Submodule.span ℂ (gens β had ph dg φ₀ Φ (P ++ [x])) := by
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => Submodule.subset_span ?_
  have hF0 : F x.1 = 0 := hF x.1 hxΦ
  refine ⟨Function.update s x.1 b, F, Function.update m x.1 b, A b h, hF, fun l hl => ?_, ?_, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, hF0, flipOf_zero,
      bool_add_false, qrec_update _ _ hx, regRec_update hx, hrec]
  · congr 1
    have h := kvec_snoc β had ph dg φ₀ F x hx m 0 b
    rw [← hF0, Function.update_eq_self] at h
    rw [h, hF0]

/-- **A faulty location is a combination of Pauli faults**: a local operator on the qubits of the
location, its cell and the bath sends the Pauli-fault vectors into their span. -/
theorem fault_step {Φ : Finset L} {P : List (L × Op Q)} (x : L × Op Q)
    (hx : x.1 ∉ P.map Prod.fst) (hxΦ : x.1 ∈ Φ) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (hM : ∀ b, IsLocalMat (opSupp x.2) (M b)) (E : Bool → H →L[ℂ] H)
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ gens β had ph dg φ₀ Φ P) :
    slotOp x.1 M E Ψ ∈ Submodule.span ℂ (gens β had ph dg φ₀ Φ (P ++ [x])) := by
  obtain ⟨s, F, m, h, hF, hs, hrec, rfl⟩ := hΨ
  rw [slotOp_vec _ _ _ (hs x.1 hx)]
  refine Submodule.sum_mem _ fun b _ => ?_
  have hspan := mem_span_skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 b (hM b)
  have h1 := Submodule.apply_mem_span_image_of_mem_span
    ((vecL (Function.update s x.1 b) (E b h)).comp (mulVecR (kvec β had ph dg φ₀ F P m))) hspan
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨N, ⟨f, b', hfb, rfl⟩, rfl⟩
  refine ⟨Function.update s x.1 b, Function.update F x.1 f, Function.update m x.1 b', E b h,
    fun l hl => ?_, fun l hl => ?_, ?_, ?_⟩
  · have hne : l ≠ x.1 := fun h => hl (h ▸ hxΦ)
    rw [Function.update_of_ne hne]
    exact hF l hl
  · have hne : l ≠ x.1 := fun h => hl (by simp [h])
    rw [Function.update_of_ne hne]
    exact hs l fun h => hl (by simp [h])
  · rw [qrec_snoc, regRec_snoc, Function.update_self, Function.update_self, Function.update_self,
      qrec_update _ _ hx, qrec_updateF _ _ hx, regRec_update hx, hrec]
    exact qupd_congr x.1 x.2 hfb _
  · change vec _ (_ *ᵥ _) _ = _
    rw [kvec_snoc β had ph dg φ₀ F x hx m f b']

/-- **The fault-path operators are combinations of Pauli-fault circuits** (Lemma 15.6, "`W_Ω`
performs the correct ideal operation at locations `L ∉ Ω`", with Theorem 10.1 at the locations of
`Ω`). If every location of `P` outside `Φ` has an ideal operator and every location of `Φ` a local
faulty operator, the time-ordered product sends the initial state `|0⟩ ⊗ φ₀ ⊗ h₀` into the span
of the Pauli-fault vectors of `P`. -/
theorem mem_span_gens_prod (Φ : Finset L) (h₀ : H) :
    ∀ (P : List (L × Op Q)), (P.map Prod.fst).Nodup →
      ∀ y : L → CoherentTower.Op (Cfg L Q) H,
      (∀ x ∈ P, (x.1 ∉ Φ → ∃ A : Bool → H →L[ℂ] H,
          y x.1 = slotOp x.1 (fun b => skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 0 b) A) ∧
        (x.1 ∈ Φ → ∃ (n : ℕ) (M : Fin n → Bool → Matrix (Q → F2) (Q → F2) ℂ)
          (E : Fin n → Bool → H →L[ℂ] H),
          (∀ i b, IsLocalMat (opSupp x.2) (M i b)) ∧ y x.1 = ∑ i, slotOp x.1 (M i) (E i))) →
      (P.map fun x => y x.1).reverse.prod (vec 0 φ₀ h₀) ∈
        Submodule.span ℂ (gens β had ph dg φ₀ Φ P) := by
  intro P
  induction P using List.reverseRecOn with
  | nil =>
    intro _ y _
    refine Submodule.subset_span ⟨0, 0, 0, h₀, fun _ _ => rfl, fun _ _ => rfl, rfl, ?_⟩
    rw [List.map_nil, List.reverse_nil, List.prod_nil, one_apply_eq_self]
    congr 1
    change φ₀ = (1 : Matrix (Q → F2) (Q → F2) ℂ) *ᵥ φ₀
    rw [one_mulVec]
  | append_singleton P x ih =>
    intro hnd y hy
    have hnd' : (P.map Prod.fst).Nodup := by
      rw [List.map_append] at hnd
      exact (List.nodup_append.mp hnd).1
    have hx : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append] at hnd
      intro h
      exact (List.nodup_append.mp hnd).2.2 _ h _ (List.mem_singleton_self _) rfl
    have ih' := ih hnd' y fun z hz => hy z (List.mem_append_left _ hz)
    rw [List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton,
      List.singleton_append, List.prod_cons]
    change y x.1 ((P.map fun x => y x.1).reverse.prod _) ∈ _
    obtain ⟨hid, hfa⟩ := hy x (List.mem_append_right _ (List.mem_singleton_self _))
    by_cases hxΦ : x.1 ∈ Φ
    · obtain ⟨n, M, E, hM, hyx⟩ := hfa hxΦ
      rw [hyx]
      refine map_mem_span (∑ i, slotOp x.1 (M i) (E i) : CoherentTower.Op (Cfg L Q) H).toLinearMap
        (fun v hv => ?_) ih'
      change (∑ i, slotOp x.1 (M i) (E i)) v ∈ _
      rw [FunLike.coe_sum, Finset.sum_apply]
      exact Submodule.sum_mem _ fun i _ => fault_step x hx hxΦ (M i) (hM i) (E i) hv
    · obtain ⟨A, hyx⟩ := hid hxΦ
      rw [hyx]
      exact map_mem_span _ (fun v hv => ideal_step x hx hxΦ A hv) ih'

/-- **The support of a combination of Pauli-fault vectors**: a nonzero component at `p` comes
from a branch of the circuit with Pauli faults confined to `Φ` whose record is read from the
register `p.1` and whose Kraus operator does not annihilate `φ₀`. -/
theorem exists_branch_of_mem_span {Φ : Finset L} {P : List (L × Op Q)}
    {Ψ : StateSp (Cfg L Q) H} (hΨ : Ψ ∈ Submodule.span ℂ (gens β had ph dg φ₀ Φ P))
    (p : Cfg L Q) (hp : Ψ p ≠ 0) :
    ∃ (F : L → Fault) (m : L → Bool), (∀ l, l ∉ Φ → F l = 0) ∧ qrec β F P m = regRec P p.1 ∧
      kvec β had ph dg φ₀ F P m p.2 ≠ 0 := by
  induction hΨ using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨s, F, m, h, hF, -, hrec, rfl⟩ := hv
    rw [vec_apply] at hp
    split_ifs at hp with hps
    · refine ⟨F, m, hF, by rw [hps, hrec], fun h0 => hp ?_⟩
      rw [h0, zero_smul]
    · exact absurd rfl hp
  | zero => exact absurd rfl hp
  | add v w _ _ hv hw =>
    rw [PiLp.add_apply] at hp
    by_cases h : v p = 0
    · rw [h, zero_add] at hp
      exact hw hp
    · exact hv h
  | smul c v _ hv =>
    rw [PiLp.smul_apply] at hp
    exact hv (right_ne_zero_of_smul hp)

end Paths

/-! ### Lemma 14.5 in Hilbert space for the coherent noise -/

section Support

variable {Out : Type} [DecidableEq Out] {H : Type*} [NormedAddCommGroup H]
  [InnerProductSpace ℂ H]

/-- The initial state `|0⟩ ⊗ |0…0⟩ ⊗ h₀`: clear register, all qubits in `|0⟩`, bath in `h₀`. -/
noncomputable def initVec (L Q : Type) [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (h₀ : H) :
    StateSp (Cfg L Q) H :=
  vec 0 (fun u => if u = 0 then 1 else 0) h₀

omit [DecidableEq Out] in
/-- A branch whose Kraus column does not vanish has a record of positive probability. -/
theorem recDist_pos_of_kcol_ne_zero (D : STower.Circuit Out) (F : D.L → Fault) (m : D.L → Bool)
    {u : D.Q → F2} (hu : kcol D.basis D.had D.ph D.dg F D.prog m u ≠ 0) :
    0 < D.recDist F (D.qrecord F m) := by
  have hbr : 0 < D.branchProb F m := by
    refine lt_of_lt_of_le (Complex.normSq_pos.mpr hu) ?_
    exact single_le_sum (f := fun u => Complex.normSq (D.krausOf F m u 0))
      (fun _ _ => Complex.normSq_nonneg _) (mem_univ u)
  refine lt_of_lt_of_le hbr ?_
  unfold STower.Circuit.recDist
  refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun m' =>
    if D.qrecord F m' = D.qrecord F m then D.branchProb F m' else 0) (fun m' _ => ?_)
    (mem_univ m))
  split_ifs
  · exact D.branchProb_nonneg F m'
  · exact le_rfl

/-- A record of positive probability gives its outcome positive Born probability. -/
theorem bornLaw_pos_of_recDist_pos (D : STower.Circuit Out) {F : D.L → Fault} {r : D.L → Bool}
    (hr : 0 < D.recDist F r) : 0 < D.bornLaw F (D.readout r) := by
  refine hr.trans_le ?_
  unfold STower.Circuit.bornLaw
  refine le_trans (le_of_eq (ite_eq_left rfl).symm) (single_le_sum (f := fun r' =>
    if D.readout r' = D.readout r then D.recDist F r' else 0) (fun r' _ => ?_) (mem_univ r))
  split_ifs
  · exact D.recDist_nonneg F r'
  · exact le_rfl

/-- A branch whose Kraus operator does not annihilate `|0…0⟩` gives its outcome positive Born
probability. -/
theorem bornLaw_pos_of_kcol_ne_zero (D : STower.Circuit Out) (F : D.L → Fault) (m : D.L → Bool)
    {u : D.Q → F2} (hu : kcol D.basis D.had D.ph D.dg F D.prog m u ≠ 0) :
    0 < D.bornLaw F (D.readout (D.qrecord F m)) :=
  bornLaw_pos_of_recDist_pos D (recDist_pos_of_kcol_ne_zero D F m hu)

/-- **Lemma 14.5 in Hilbert space, the support form.** If the fault-path operator of `Φ` maps the
initial state to a vector with a nonzero component at the register `s`, then the circuit with some
Pauli fault pattern confined to `Φ` gives the outcome read from `s` positive Born probability. -/
theorem QNoise.bornLaw_pos_of_pathOp_ne_zero {D : STower.Circuit Out} {q : ℝ} (N : QNoise D H q)
    (Φ : Finset D.L) (h₀ : H) (p : Cfg D.L D.Q) (hp : N.pathOp Φ (initVec D.L D.Q h₀) p ≠ 0) :
    ∃ F : D.L → Fault, (∀ l, l ∉ Φ → F l = 0) ∧
      0 < D.bornLaw F (D.readout (regRec D.prog p.1)) := by
  have hmem := mem_span_gens_prod (β := D.basis) (had := D.had) (ph := D.ph) (dg := D.dg)
    (φ₀ := fun u => if u = 0 then 1 else 0) Φ h₀
    D.prog D.nodup (Φ.piecewise (fun l => N.V l - N.G l) N.G) fun x hx =>
      ⟨fun h => by
        rw [Finset.piecewise_eq_of_notMem _ _ _ h]
        exact N.ideal x hx, fun h => by
        rw [Finset.piecewise_eq_of_mem _ _ _ h]
        exact N.local_fault x hx⟩
  rw [QNoise.pathOp, evolS_apply, initVec] at hp
  obtain ⟨F, m, hF, hrec, hu⟩ := exists_branch_of_mem_span hmem p hp
  rw [kvec_zero] at hu
  refine ⟨F, hF, ?_⟩
  have h := bornLaw_pos_of_kcol_ne_zero D F m hu
  rwa [show D.qrecord F m = regRec D.prog p.1 from hrec] at h

end Support

end QCoh
