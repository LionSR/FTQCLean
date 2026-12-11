/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryRectsMeas

/-!
# Transversal reset and measurement columns of a Steane block read the decoded bit

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Theorem 14.1 (measurement and preparation exRecs), with Definition 10.15 and Section 12.3: the
reader step of a transversal measurement or reset of a Steane block. Seven columns measuring (or
resetting) the data qubits of one block, of which at most `1 - s` are faulty, act on the inputs
passing the `s`-filter of the block as an operator that, in decoded coordinates, is supported on
the logical value read by the good columns: the Hamming decoding of the recorded outcomes for a
measurement, a bit fixed by the Kraus indices for a reset.

## Main results

* `HilbertMB.MemTower.QSpec.readCols_measZ`: seven `Z` measurements read the decoded outcome.
* `HilbertMB.MemTower.QSpec.readCols_measX`: seven `X` measurements read the decoded outcome in
  the `X` basis.
* `HilbertMB.MemTower.QSpec.readCols_prep`: seven resets leave a logical value fixed by the path.
* `HilbertMB.MemTower.eq_single_kronecker_of_proj`,
  `HilbertMB.MemTower.eq_single_mul_hadM_kronecker_of_proj`: a block-local decoded operator with
  projected logical output and input is a logical matrix unit times a syndrome operator.

The three column results carry the scope of `QSpec`: the Steane code with `t = 1`, block-local
CP faults seeing the selected gate, and per-qubit environments.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder Pointwise

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh AdaptiveCM

/-! ### Single-qubit operators as matrix units -/

section OneQubit

/-- The reset Kraus operator `|0⟩⟨x|` is a matrix unit. -/
theorem ket0bra_eq_single (x : F2) : ket0bra x = Matrix.single 0 x (1 : ℂ) := by
  ext a b
  rw [ket0bra, of_apply, single_apply]
  simp only [eq_comm]

/-- The `Z`-measurement projector onto outcome `o` is a matrix unit. -/
theorem hZ_eq_single (o : F2) : hZ o = Matrix.single o o (1 : ℂ) := by
  ext a b
  rw [hZ, of_apply, single_apply]
  by_cases h : a = b <;> by_cases h' : b = o <;> simp_all [eq_comm]

/-- The `X`-measurement Kraus operator is a matrix unit followed by the Hadamard matrix. -/
theorem hX_eq_single (o : F2) : hX o = Matrix.single o o (1 : ℂ) * hadM := by
  rw [hX_eq, hZ_eq_single]

/-- The `Z`-measurement projector, read on one qubit of the logical register, is `projL o`. -/
theorem hZ_submatrix_eF (o : F2) : (hZ o).submatrix eF.symm eF.symm = projL o := by
  ext x x'
  rw [submatrix_apply, hZ, of_apply, projL_apply]
  have hx : ∀ y : Fin 1 → F2, eF.symm y = y 0 := fun _ => rfl
  have he : x = x' ↔ x 0 = x' 0 := ⟨fun h => h ▸ rfl, fun h => funext fun i => by
    rw [Fin.fin_one_eq_zero i, h]⟩
  rw [hx, hx]
  by_cases h : x 0 = x' 0
  · simp [he.2 h]
  · simp [h, mt he.1 h]

/-- The logical Hadamard of the Steane code, on the logical qubit as `F2`, read back. -/
theorem hadM_submatrix_eF : hadM.submatrix eF.symm eF.symm = Clifford.hadamard (0 : Fin 1) := by
  rw [← hadamard_submatrix_eF, submatrix_submatrix, Equiv.self_comp_symm, submatrix_id_id]

/-- The single-qubit Hadamard gate is an involution. -/
theorem hadamard_mul_self :
    Clifford.hadamard (0 : Fin 1) * Clifford.hadamard (0 : Fin 1) = 1 := by
  rw [← hadM_submatrix_eF, submatrix_mul_equiv, hadM_mul_self, submatrix_one_equiv]

/-- The logical projector `projL o` is idempotent. -/
theorem projL_mul_self (o : F2) : projL o * projL o = projL o := by
  rw [projL, diagonal_mul_diagonal]
  congr 1
  funext x
  split_ifs <;> simp

end OneQubit

/-! ### One block in raw coordinates -/

section Block

/-- **Conjugation by a unitary**: a right projection in conjugated coordinates is a right
projection in the original coordinates. -/
theorem mul_conj_iff {Y L : Type} [Fintype Y] [Fintype L] [DecidableEq Y] [DecidableEq L]
    {D : Matrix L Y ℂ} (h1 : Dᴴ * D = 1) (h2 : D * Dᴴ = 1) (X : Matrix Y Y ℂ)
    (F P : Matrix L L ℂ) :
    D * X * Dᴴ * F = D * X * Dᴴ * F * P ↔ X * (Dᴴ * F * D) = X * (Dᴴ * F * D) * (Dᴴ * P * D) := by
  have h1' : ∀ Z : Matrix Y Y ℂ, Dᴴ * (D * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h1, Matrix.one_mul]
  have h2' : ∀ Z : Matrix L Y ℂ, D * (Dᴴ * Z) = Z := fun Z => by
    rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
  constructor
  · intro h
    have e := congrArg (fun Z => Dᴴ * Z * D) h
    simp only [Matrix.mul_assoc, h1', h2'] at e ⊢
    exact e
  · intro h
    have e := congrArg (fun Z => D * Z * Dᴴ) h
    simp only [Matrix.mul_assoc, h2', h2] at e ⊢
    simpa only [Matrix.mul_one] using e

open Steane713 Hamming743 in
/-- **A `Z` reading of a Steane block in raw coordinates**: an operator on the seven qubits whose
good columns read the raw bits `w`, with at most one other column, satisfies, on the inputs passing
the `s`-filter (`s + #Fs ≤ 1`), `N Φ_s = N Φ_s Π_{dec w}` (`Φ_s` the filter and `Π` the logical
projector, pulled back to the seven qubits). -/
theorem piKron_mul_phiF_eq {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2}
    {Fs : Finset (Fin 7)} {s : ℕ} (hs : s + Fs.card ≤ 1)
    (hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i) :
    piKron W * phiF s = piKron W * phiF s * phiL (projL (decodeBit w)) :=
  (mul_conj_iff DepthOne.sCode.D_isometry DepthOne.sCode.D_unitary _ _ _).1 (rp_sCode hs hW)

open HilbertStrip.CodeSim in
/-- **The transversal Hadamard of a Steane block without fault** satisfies the GPP and GCP for the
logical Hadamard (`CodeSim.steaneH_isGa`). -/
theorem hadT_isGab :
    DepthOne.sCode.IsGab 1 (Clifford.hadamard (0 : Fin 1)) (piKron fun _ : Fin 7 => hadM) 0 := by
  have h := Stab.isGab_of_isGa (steaneH_isGa DepthOne.sFrame DepthOne.sFrame_zbar
    DepthOne.sFrame_xbar DepthOne.sZero DepthOne.sFrame_isMinWeight
    (isFaultFamily_empty_one hCircuit))
  have heval : hCircuit.eval (fun _ => 1) = piKron fun _ : Fin 7 => hadM := by
    change PauliFrame.prodML (Fin 7) (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (fun _ => 1) * hadMat = _
    rw [prodML_one, Matrix.one_mul, CliffordCat.hadMat_eq_piKron]
    rfl
  rw [heval, Finset.card_empty] at h
  exact h

/-- **An `X` reading of a Steane block in raw coordinates**: an operator on the seven qubits whose
good columns read the raw bits `w` after a Hadamard, with at most one other column, satisfies, on
the inputs passing the `s`-filter (`s + #Fs ≤ 1`), `N Φ_s = N Φ_s Π^X_{dec w}`, with
`Π^X = H Π H` the logical projector in the `X` basis. -/
theorem piKron_mul_phiF_eq_had {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2}
    {Fs : Finset (Fin 7)} {s : ℕ} (hs : s + Fs.card ≤ 1)
    (hW : ∀ i ∉ Fs, ∀ z z', (W i * hadM) z z' ≠ 0 → z' = w i) :
    piKron W * phiF s = piKron W * phiF s * phiL (Clifford.hadamard (0 : Fin 1) *
      projL (decodeBit w) * Clifford.hadamard (0 : Fin 1)) := by
  set D := DepthOne.sCode.D
  set H := Clifford.hadamard (0 : Fin 1)
  set Fd := (1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt s
  set P := projL (decodeBit w) ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)
  set T := D * (piKron fun _ : Fin 7 => hadM) * Dᴴ
  set Y := D * piKron (fun i => W i * hadM) * Dᴴ
  have hDD : Dᴴ * D = 1 := DepthOne.sCode.D_isometry
  have hsplit : D * piKron W * Dᴴ = Y * T := by
    have : piKron W = piKron (fun i => W i * hadM) * piKron fun _ : Fin 7 => hadM := by
      rw [piKron_mul]
      congr 1
      funext i
      rw [Matrix.mul_assoc, hadM_mul_self, Matrix.mul_one]
    rw [this]
    simp only [Y, T, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Dᴴ D, hDD, Matrix.one_mul]
  have hrp : Y * Fd = Y * Fd * P := rp_sCode hs hW
  have hT1 : Fd * T * Fd = T * Fd := by
    have := hadT_isGab.prop s (by omega)
    simpa only [add_zero] using this
  obtain ⟨A0, hA0⟩ := hadT_isGab.correct s (by omega)
  change T * Fd = H ⊗ₖ A0 at hA0
  have hlhs : Y * T * Fd = Y * Fd * ((projL (decodeBit w) * H) ⊗ₖ A0) := by
    calc Y * T * Fd = Y * (Fd * T * Fd) := by rw [Matrix.mul_assoc Y, hT1]
      _ = Y * Fd * (T * Fd) := by simp only [Matrix.mul_assoc]
      _ = Y * Fd * P * (T * Fd) := by rw [← hrp]
      _ = _ := by rw [hA0, Matrix.mul_assoc _ P, ← mul_kronecker_mul, Matrix.one_mul]
  refine (mul_conj_iff hDD DepthOne.sCode.D_unitary _ _ _).1 ?_
  have hp : projL (decodeBit w) * H * (H * projL (decodeBit w) * H) = projL (decodeBit w) * H := by
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc H H, hadamard_mul_self, Matrix.one_mul, ← Matrix.mul_assoc,
      projL_mul_self]
  rw [hsplit, hlhs, Matrix.mul_assoc (Y * Fd), ← mul_kronecker_mul, Matrix.mul_one, hp]

end Block

/-! ### Data slices of the reading columns of one block -/

section Slices

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The single-qubit operator `K` reads the bit `b`: its columns other than `b` vanish. -/
def ColSupp (K : Matrix F2 F2 ℂ) (b : F2) : Prop :=
  ∀ z z', K z z' ≠ 0 → z' = b

/-- **The partial reading gadgets on the block `q` after `N` columns**: products of single-qubit
operators on the data qubits of `q`, reading the bit `w i` after `V` on the good columns before
`N`, arbitrary on the faulty columns `Fs` before `N`, the identity from `N` on. -/
def rdSet (q : Q) (V : Matrix F2 F2 ℂ) (w : Fin 7 → F2) (Fs : Finset (Fin 7)) (N : ℕ) :
    Set (Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ) :=
  {M | ∃ W : Fin 7 → Matrix F2 F2 ℂ, (∀ i : Fin 7, N ≤ i.val → W i = 1) ∧
    (∀ i : Fin 7, i.val < N → i ∉ Fs → ColSupp (W i * V) (w i)) ∧ M = place1 q (piKron W)}

/-- The operators of the column `i` of a reading gadget: reading `w i` if `i` is good, anything
if it is faulty. -/
def rdCol (q : Q) (V : Matrix F2 F2 ℂ) (w : Fin 7 → F2) (Fs : Finset (Fin 7)) (i : Fin 7) :
    Set (Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ) :=
  {M | ∃ K : Matrix F2 F2 ℂ, (i ∈ Fs ∨ ColSupp (K * V) (w i)) ∧
    M = place1 q (piKron (Function.update (fun _ => 1) i K))}

/-- The identity lies in the reader set before any column has been applied. -/
theorem one_mem_rdSet (q : Q) (V : Matrix F2 F2 ℂ) (w : Fin 7 → F2) (Fs : Finset (Fin 7)) :
    1 ∈ rdSet q V w Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by
    rw [piKron_one, place1_one]⟩

/-- The reader set grows when the outcome word is changed only on columns not yet applied or
in the faulty set. -/
theorem rdSet_mono (q : Q) (V : Matrix F2 F2 ℂ) {w w' : Fin 7 → F2} (Fs : Finset (Fin 7))
    {N : ℕ} (h : ∀ i : Fin 7, i.val < N → i ∉ Fs → w i = w' i) :
    rdSet q V w Fs N ⊆ rdSet q V w' Fs N := by
  rintro _ ⟨W, hW1, hW2, rfl⟩
  exact ⟨W, hW1, fun i hi hF => h i hi hF ▸ hW2 i hi hF, rfl⟩

/-- Applying the next column to a product of earlier columns stays in the reader set. -/
theorem rdCol_mul_rdSet (q : Q) (V : Matrix F2 F2 ℂ) (w : Fin 7 → F2) (Fs : Finset (Fin 7))
    (i : Fin 7) : rdCol q V w Fs i * rdSet q V w Fs i.val ⊆ rdSet q V w Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨W, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update W i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change place1 q _ * place1 q _ = _
    rw [place1_mul, piKron_mul]
    congr 2
    funext l
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.update_self, hW1 l le_rfl, Matrix.mul_one]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, Matrix.one_mul]

omit [Fintype Q] [DecidableEq Q] in
/-- A function on the one-element subtype of `{q}` is constant. -/
theorem fun_single_eq {α : Type} {q : Q} (f : {c // c ∈ ({q} : Finset Q)} → α) :
    f = fun _ => f ⟨q, Finset.mem_singleton_self q⟩ :=
  funext fun c => congrArg f (Subtype.ext (Finset.mem_singleton.1 c.property))

/-- **A transversal operator with one nontrivial column on a single block** is an operator on
the data qubits of the block. -/
theorem placeOn_single_transversalOp (q : Q) (i : Fin 7)
    (K : Matrix ({c // c ∈ ({q} : Finset Q)} → F2) ({c // c ∈ ({q} : Finset Q)} → F2) ℂ) :
    Matrix.placeOn (X := fun _ => Fin 7 → F2) ({q} : Finset Q)
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) i K)) =
      place1 q (piKron (Function.update (fun _ => 1) i
        (Matrix.of fun a b => K (fun _ => a) (fun _ => b)))) := by
  ext σ τ
  rw [placeOn_apply, DepthOne.transversalOp_update_apply, place1_apply',
    show piKron (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) i
      (Matrix.of fun a b => K (fun _ => a) (fun _ => b))) = place1 i
        (Matrix.of fun a b => K (fun _ => a) (fun _ => b)) from rfl, place1_apply', of_apply]
  have h1 : ∀ v : Q → Fin 7 → F2, ∀ i' : Fin 7,
      (fun a : {c // c ∈ ({q} : Finset Q)} => v a i') = fun _ => v q i' :=
    fun v i' => fun_single_eq (fun a : {c // c ∈ ({q} : Finset Q)} => v a i')
  simp only [h1]
  have h2 : (∀ i' ≠ i, (fun _ : {c // c ∈ ({q} : Finset Q)} => σ q i') = fun _ => τ q i') ↔
      ∀ i', i' ≠ i → σ q i' = τ q i' :=
    forall_congr' fun i' => imp_congr_right fun _ =>
      ⟨fun h => congrFun h ⟨q, Finset.mem_singleton_self q⟩, fun h => funext fun _ => h⟩
  have h3 : (∀ v ∉ ({q} : Finset Q), σ v = τ v) ↔ ∀ c, c ≠ q → σ c = τ c :=
    forall_congr' fun c => imp_congr_left (by simp)
  by_cases hq : ∀ c, c ≠ q → σ c = τ c
  · rw [ite_eq_left ((h3).2 hq), ite_eq_left hq, mul_one]
    by_cases hi : ∀ i', i' ≠ i → σ q i' = τ q i'
    · rw [ite_eq_left (h2.2 hi), ite_eq_left hi, mul_one]
    · rw [ite_eq_right (mt h2.1 hi), ite_eq_right hi, mul_zero]
  · rw [ite_eq_right (mt h3.1 hq), ite_eq_right hq, mul_zero]

omit [Fintype Q] in
/-- Placing a single-qubit operator on the only block of `{q}` gives back that operator. -/
theorem of_place1_single (q : Q) (K : Matrix F2 F2 ℂ) :
    (Matrix.of fun a b => place1 (⟨q, Finset.mem_singleton_self q⟩ :
      {c // c ∈ ({q} : Finset Q)}) K (fun _ => a) (fun _ => b)) = K := by
  ext a b
  rw [of_apply, place1_apply', ite_eq_left fun c hc =>
    absurd (Subtype.ext (Finset.mem_singleton.1 c.property)) hc, mul_one]

/-- **Data slices of a reading column**: anything if faulty, a multiple of the column operator
if good. -/
theorem dsl_mem_rdCol {Eb : Type} (q : Q) (V : Matrix F2 F2 ℂ) (w : Fin 7 → F2)
    (Fs : Finset (Fin 7)) (i : Fin 7)
    {M : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (hM : IsBlockLocal M (({q} : Finset Q) ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ (K : Matrix F2 F2 ℂ) (A : Matrix (Q × MQ → Eb) (Q × MQ → Eb) ℂ),
      M = place1 (q, dq i) K ⊗ₖ A ∧ ColSupp (K * V) (w i)) (u u' : Q → EM Eb) :
    dsl u u' M ∈ Submodule.span ℂ (rdCol q V w Fs i) := by
  rw [dsl_eq_column hM, placeOn_single_transversalOp]
  by_cases hi : i ∈ Fs
  · exact Submodule.subset_span ⟨_, Or.inl hi, rfl⟩
  · obtain ⟨K, A, rfl, hK⟩ := hid hi
    have e : place1 (q, dq i) K = liftI (colιM {q} i)
        (place1 (⟨q, Finset.mem_singleton_self q⟩ : {c // c ∈ ({q} : Finset Q)}) K) :=
      (liftI_place1 (colιM_injective ({q} : Finset Q) i) ⟨q, Finset.mem_singleton_self q⟩ K).symm
    rw [e]
    classical
    rw [colKM_ideal]
    set c0 : {c // c ∈ ({q} : Finset Q)} := ⟨q, Finset.mem_singleton_self q⟩
    rw [show ∀ (c : ℂ) (X : Matrix ({c // c ∈ ({q} : Finset Q)} → F2)
        ({c // c ∈ ({q} : Finset Q)} → F2) ℂ), (Matrix.of fun a b => (c • X) (fun _ => a)
          (fun _ => b)) = c • Matrix.of fun a b => X (fun _ => a) (fun _ => b) from
        fun _ _ => rfl, of_place1_single, piKron_update_smul, place1_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨K, Or.inr hK, rfl⟩)

/-- **The block property passes to the span of the reading gadgets**: if every complete reading
gadget `⨂ W i` satisfies `N Φ = N Φ Ψ`, so does every operator in their span, placed on `q`. -/
theorem mul_place1_of_mem_span (q : Q) (V : Matrix F2 F2 ℂ) (w : Fin 7 → F2)
    (Fs : Finset (Fin 7)) (Φ Ψ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (hB : ∀ W : Fin 7 → Matrix F2 F2 ℂ, (∀ i ∉ Fs, ColSupp (W i * V) (w i)) →
      piKron W * Φ = piKron W * Φ * Ψ)
    {M : Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ}
    (hM : M ∈ Submodule.span ℂ (rdSet q V w Fs 7)) :
    M * place1 q Φ = M * place1 q Φ * place1 q Ψ := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, -, hW2, rfl⟩ := hx
    rw [place1_mul, place1_mul]
    exact congrArg (place1 q) (hB W fun i hi => hW2 i i.isLt hi)
  | zero => simp
  | add x y _ _ hx hy =>
    simp only [Matrix.add_mul]
    rw [← hx, ← hy]
  | smul c x _ hx => rw [Matrix.smul_mul, Matrix.smul_mul, ← hx]

variable {Eb : Type}

/-- **The data slices of an operator on the data qubits of one block.** -/
theorem dsl_rawOp (u u' : Q → EM Eb) (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (q : Q) :
    dsl u u' (rawOp Φ q) = (if u = u' then (1 : ℂ) else 0) • place1 q Φ := by
  rw [dsl_eq, ← place1_submatrix_blkM]
  ext y y'
  simp only [esl, submatrix_apply, Equiv.symm_apply_apply]
  change place1 q (Φ ⊗ₖ (1 : Matrix (EM Eb) (EM Eb) ℂ)) (fun c => (y c, u c))
    (fun c => (y' c, u' c)) = _
  rw [place1_apply', kroneckerMap_apply, Matrix.smul_apply, place1_apply', Matrix.one_apply,
    smul_eq_mul]
  by_cases hu : u = u'
  · subst hu
    simp [Prod.ext_iff]
  · obtain ⟨c, hc⟩ := Function.ne_iff.1 hu
    simp only [hu, ↓reduceIte, zero_mul]
    by_cases hcq : c = q
    · subst hcq
      simp [hc]
    · simp only [show ¬∀ c', c' ≠ q → (y c', u c') = (y' c', u' c') from
        fun h => hc (congrArg Prod.snd (h c hcq)), ↓reduceIte, mul_zero]

omit [Fintype Q] [DecidableEq Q] in
/-- Two operators are equal once all their data slices agree. -/
theorem eq_of_forall_dsl {M N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} (h : ∀ u u', dsl u u' M = dsl u u' N) : M = N := by
  ext p p'
  obtain ⟨⟨y, u⟩, rfl⟩ := (datM Q Eb).surjective p
  obtain ⟨⟨y', u'⟩, rfl⟩ := (datM Q Eb).surjective p'
  exact congrFun (congrFun (h u u') y) y'

/-- A data slice of a product with a raw block operator is the slice times the placed operator. -/
theorem dsl_mul_rawOp [Fintype Eb] (u u' : Q → EM Eb) (N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) (Φ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (q : Q) :
    dsl u u' (N * rawOp Φ q) = dsl u u' N * place1 q Φ := by
  simp [dsl_mul, dsl_rawOp]

/-- **From the data slices to the operator**: a right projection of every data slice is a right
projection of the operator, in raw coordinates. -/
theorem raw_of_slices [Fintype Eb] (q : Q) {P : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} (Φ Ψ : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ)
    (h : ∀ u u', dsl u u' P * place1 q Φ = dsl u u' P * place1 q Φ * place1 q Ψ) :
    P * rawOp Φ q = P * rawOp Φ q * rawOp Ψ q :=
  eq_of_forall_dsl fun u u' => by
    rw [dsl_mul_rawOp, dsl_mul_rawOp, dsl_mul_rawOp]
    exact h u u'

/-- **From raw to decoded coordinates**: a right logical projection of an operator on the
inputs passing the raw filter of the block `q` is one in the decoded coordinates. -/
theorem decoded_of_raw [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (q : Q) (s : ℕ)
    (L : Matrix F2 F2 ℂ)
    {P : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ}
    (h : P * rawFilt s q = P * rawFilt s q * rawOp (phiL (L.submatrix eF.symm eF.symm)) q) :
    Wd Q e₀ * P * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
      Wd Q e₀ * P * (Wd Q e₀)ᴴ *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q L ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) :=
  (mul_conj_iff (Wd_isometry Q e₀) (Wd_unitary Q e₀) P _ _).2 (by
    rw [Wd_filt_eq, Wd_log_eq]
    exact h)

end Slices

/-! ### The measurement and reset locations -/

section Locations

variable {X : Type} [Fintype X] [DecidableEq X]

/-- The bit reported by a reset or a measurement location (`0` for the other locations). -/
def outBit : (b : QK X) → b.op.O → F2
  | .prep _, o => o
  | .measZ _, o => o
  | .measX _, o => o
  | .had _, _ => 0
  | .cx _ _, _ => 0
  | .pauli _ _, _ => 0
  | .phase _ _, _ => 0
  | .inj _, o => o

/-- The gate of a `Z` measurement is the projector onto the recorded outcome. -/
theorem gate_measZ_eq {x : X} : ∀ b : QK X, b = .measZ x → ∀ (m : X → F2) (o : b.op.O),
    b.op.gate m o = place1 x (hZ (b.op.upd m o x))
  | _, rfl, m, o => by
    have h : ∀ c : F2, place1 x (hZ c) = place1 x (hZ (Function.update m x c x)) := fun c => by
      rw [Function.update_self]
    exact h o

/-- The gate of an `X` measurement is the projector onto the recorded outcome after a Hadamard. -/
theorem gate_measX_eq {x : X} : ∀ b : QK X, b = .measX x → ∀ (m : X → F2) (o : b.op.O),
    b.op.gate m o = place1 x (hZ (b.op.upd m o x) * hadM)
  | _, rfl, m, o => by
    have h : ∀ c : F2, place1 x (hX c) = place1 x (hZ (Function.update m x c x) * hadM) :=
      fun c => by rw [Function.update_self, hX_eq]
    exact h o

omit [Fintype X] in
/-- A `Z` measurement records nothing at other locations of the memory. -/
theorem upd_measZ_of_ne {x : X} : ∀ b : QK X, b = .measZ x → ∀ (m : X → F2) (o : b.op.O) (z : X),
    z ≠ x → b.op.upd m o z = m z
  | _, rfl, _, _, _, hz => Function.update_of_ne hz _ _

omit [Fintype X] in
/-- An `X` measurement records nothing at other locations of the memory. -/
theorem upd_measX_of_ne {x : X} : ∀ b : QK X, b = .measX x → ∀ (m : X → F2) (o : b.op.O) (z : X),
    z ≠ x → b.op.upd m o z = m z
  | _, rfl, _, _, _, hz => Function.update_of_ne hz _ _

/-- The gate of a reset is `|0⟩⟨c|` for the branch `c` of the reset. -/
theorem gate_prep_eq {x : X} : ∀ b : QK X, b = .prep x → ∀ (m : X → F2) (o : b.op.O),
    b.op.gate m o = place1 x (ket0bra (outBit b o))
  | _, rfl, _, _ => rfl

/-- The gate of a reset does not depend on the memory. -/
theorem gate_prep_const {x : X} : ∀ b : QK X, b = .prep x → ∀ m m' : X → F2,
    b.op.gate m = b.op.gate m'
  | _, rfl, _, _ => rfl

/-- The `Z` projector onto `c` is supported on column `c`. -/
theorem colSupp_hZ (c : F2) : ColSupp (hZ c * 1) c := fun z z' hz => by
  rw [Matrix.mul_one, hZ, of_apply] at hz
  split_ifs at hz with h
  · exact h.2
  · exact absurd rfl hz

/-- The `X` projector onto `c`, undone by a Hadamard, is supported on column `c`. -/
theorem colSupp_hZ_hadM (c : F2) : ColSupp (hZ c * hadM * hadM) c := by
  rw [Matrix.mul_assoc, hadM_mul_self]
  exact colSupp_hZ c

/-- The reset branch `|0⟩⟨c|` is supported on column `c`. -/
theorem colSupp_ket0bra (c : F2) : ColSupp (ket0bra c * 1) c := fun z z' hz => by
  rw [Matrix.mul_one, ket0bra, of_apply] at hz
  split_ifs at hz with h
  · exact h.2
  · exact absurd rfl hz

end Locations

/-! ### The reading columns of the compiled circuit -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

set_option synthInstance.maxSize 256 in
/-- **The data slices of a path through `N ≤ 7` measuring columns** of the block `q`: the
`i`-th location acts on the data qubit `(q, dq i)`, writes only its slot, and, if it is not on
the fault path `Fs`, reads (after `V`) the bit it writes. The data slices lie in the span of the
partial reading gadgets reading the final memory. -/
theorem dsl_readMeas (a : ℕ) (q : Q) (V : Matrix F2 F2 ℂ) (Fs : Finset (Fin 7))
    (hcol : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = a + i.val → ∀ (m : Q × MQ → F2)
      (k : r.I y), IsBlockLocal (r.op y ((A.compile.kind y).op.gate m) k)
          (({q} : Finset Q) ×ˢ {dq i}) ∧
        (∀ x, x ≠ (q, dq i) → A.compile.vnxt r.toViewRealization y m k x = m x) ∧
        (i ∉ Fs → ∃ (K : Matrix F2 F2 ℂ) (Aop : Matrix (Q × MQ → Eb) (Q × MQ → Eb) ℂ),
          r.op y ((A.compile.kind y).op.gate m) k = place1 (q, dq i) K ⊗ₖ Aop ∧
          ColSupp (K * V) (A.compile.vnxt r.toViewRealization y m k (q, dq i)))) :
    ∀ N ≤ 7, a + N ≤ A.nc + 2 → ∀ (l : List (Fin (A.nc + 2))), l = finRng (A.nc + 2) a N →
      ∀ (m : Q × MQ → F2) (p : A.compile.PathIdx r.toViewRealization l) (u u' : Q → EM Eb),
        dsl u u' (A.compile.pathOp r.toViewRealization l m p) ∈ Submodule.span ℂ
          (rdSet q V (fun i => A.compile.pathNxt r.toViewRealization l m p (q, dq i)) Fs N)
  | 0, _, _, l, hl, m, p, u, u' => by
    subst hl
    change dsl u u' 1 ∈ _
    rw [dsl_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_rdSet q V _ Fs))
  | N + 1, hN, haN, l, hl, m, p, u, u' => by
    have h : a + N < A.nc + 2 := by omega
    rw [finRng_succ_of_lt h] at hl
    subst hl
    obtain ⟨p1, p2, h12⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
    rw [(h12 m).1, (h12 m).2]
    set m1 := A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1
    have e : A.compile.pathOp r.toViewRealization [⟨a + N, h⟩] m1 p2 =
        r.op ⟨a + N, h⟩ ((A.compile.kind ⟨a + N, h⟩).op.gate m1) p2.1 := by
      change (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) *
        _ = _
      rw [Matrix.one_mul]
    have e2 : A.compile.pathNxt r.toViewRealization [⟨a + N, h⟩] m1 p2 =
        A.compile.vnxt r.toViewRealization ⟨a + N, h⟩ m1 p2.1 := rfl
    rw [e, e2, dsl_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have hc := hcol ⟨N, by omega⟩ ⟨a + N, h⟩ rfl m1 p2.1
    have h1 := dsl_mem_rdCol q V
      (fun i => A.compile.vnxt r.toViewRealization ⟨a + N, h⟩ m1 p2.1 (q, dq i)) Fs ⟨N, by omega⟩
      hc.1 hc.2.2 u u''
    have h2 := Submodule.span_mono (rdSet_mono q V
      (w' := fun i => A.compile.vnxt r.toViewRealization ⟨a + N, h⟩ m1 p2.1 (q, dq i)) Fs
      (fun i hi _ => (hc.2.1 (q, dq i) fun he => by
        have := dq_injective (congrArg Prod.snd he)
        rw [Fin.ext_iff] at this
        simp only at this
        omega).symm))
      (dsl_readMeas a q V Fs hcol N (by omega) (by omega) _ rfl m p1 u'' u')
    have h3 := Submodule.mul_mem_mul h1 h2
    rw [Submodule.span_mul_span] at h3
    exact Submodule.span_mono (rdCol_mul_rdSet q V _ Fs ⟨N, by omega⟩) h3

set_option synthInstance.maxSize 256 in
/-- **The data slices of a path through `N ≤ 7` resetting columns** of the block `q`: the `i`-th
location acts on the data qubit `(q, dq i)` and, if it is not on the fault path `Fs`, reads
(after `V`) a bit `ω y k` determined by its Kraus index alone. The data slices lie in the span of
the partial reading gadgets of a record determined by the path alone. -/
theorem dsl_readPrep (a : ℕ) (q : Q) (V : Matrix F2 F2 ℂ) (Fs : Finset (Fin 7))
    (ω : (y : Fin (A.nc + 2)) → r.I y → F2)
    (hcol : ∀ (i : Fin 7) (y : Fin (A.nc + 2)), y.val = a + i.val → ∀ (m : Q × MQ → F2)
      (k : r.I y), IsBlockLocal (r.op y ((A.compile.kind y).op.gate m) k)
          (({q} : Finset Q) ×ˢ {dq i}) ∧
        (i ∉ Fs → ∃ (K : Matrix F2 F2 ℂ) (Aop : Matrix (Q × MQ → Eb) (Q × MQ → Eb) ℂ),
          r.op y ((A.compile.kind y).op.gate m) k = place1 (q, dq i) K ⊗ₖ Aop ∧
          ColSupp (K * V) (ω y k))) :
    ∀ N ≤ 7, a + N ≤ A.nc + 2 → ∀ (l : List (Fin (A.nc + 2))), l = finRng (A.nc + 2) a N →
      ∀ (p : A.compile.PathIdx r.toViewRealization l), ∃ w : Fin 7 → F2,
        ∀ (m : Q × MQ → F2) (u u' : Q → EM Eb),
          dsl u u' (A.compile.pathOp r.toViewRealization l m p) ∈
            Submodule.span ℂ (rdSet q V w Fs N)
  | 0, _, _, l, hl, p => by
    subst hl
    refine ⟨0, fun m u u' => ?_⟩
    change dsl u u' 1 ∈ _
    rw [dsl_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_rdSet q V _ Fs))
  | N + 1, hN, haN, l, hl, p => by
    have h : a + N < A.nc + 2 := by omega
    rw [finRng_succ_of_lt h] at hl
    subst hl
    obtain ⟨p1, p2, h12⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
    obtain ⟨w1, hw1⟩ := dsl_readPrep a q V Fs ω hcol N (by omega) (by omega) _ rfl p1
    set iN : Fin 7 := ⟨N, by omega⟩
    refine ⟨Function.update w1 iN (ω ⟨a + N, h⟩ p2.1), fun m u u' => ?_⟩
    rw [(h12 m).1]
    set m1 := A.compile.pathNxt r.toViewRealization (finRng (A.nc + 2) a N) m p1
    have e : A.compile.pathOp r.toViewRealization [⟨a + N, h⟩] m1 p2 =
        r.op ⟨a + N, h⟩ ((A.compile.kind ⟨a + N, h⟩).op.gate m1) p2.1 := by
      change (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) *
        _ = _
      rw [Matrix.one_mul]
    rw [e, dsl_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have hc := hcol iN ⟨a + N, h⟩ rfl m1 p2.1
    have h1 := dsl_mem_rdCol q V (Function.update w1 iN (ω ⟨a + N, h⟩ p2.1)) Fs iN hc.1
      (fun hi => by rw [Function.update_self]; exact hc.2 hi) u u''
    have h2 := Submodule.span_mono (rdSet_mono q V
      (w' := Function.update w1 iN (ω ⟨a + N, h⟩ p2.1)) Fs
      (fun i hi _ => (Function.update_of_ne (fun he => by
        rw [he] at hi
        exact lt_irrefl _ hi) _ _).symm)) (hw1 m u'' u')
    have h3 := Submodule.mul_mem_mul h1 h2
    rw [Submodule.span_mul_span] at h3
    exact Submodule.span_mono (rdCol_mul_rdSet q V _ Fs iN) h3

/-- A location at offset `i` of a segment of length at least seven is the segment location `i`. -/
theorem segLoc_eq_of_val {j : Fin (n + 2)} (hlen : 7 ≤ (A.kind j).len) (i : Fin 7)
    (y : Fin (A.nc + 2)) (hy : y.val = A.off j + i.val) : y = A.segLoc j i.val :=
  Fin.ext (by rw [segLoc_val A (by omega), hy])

/-- A column outside the faulty columns of a segment holds a fault-free location. -/
theorem colF_notMem {j : Fin (n + 2)} {i : Fin 7} (hi : i ∉ A.colF F' j) :
    A.segLoc j i.val ∉ F' := fun h => hi (by
  rw [colF, mem_filter]
  exact ⟨mem_univ _, h⟩)

set_option synthInstance.maxSize 256 in
/-- **The `Z`-measurement columns of a Steane block read the decoded outcome** (the reader step
of Theorem 14.1 for the measurement exRec, with Section 12.3): if the first seven locations of the
segment of `j` measure the data qubits of the block `q` in the `Z` basis, on the inputs passing the
`s`-filter of `q`, with `s` plus the number of faulty columns at most `1`, every Kraus operator of
the path through the seven columns, in decoded coordinates, is supported on the right on the
logical value of `q` equal to the Hamming decoding of the seven recorded outcomes.

**Scope restriction (Steane code, `t = 1`):** the Steane code with block-local CP faults seeing
the selected gate and per-qubit environments, the model of `QSpec.RectsOK`; Theorem 14.1 is stated
for general codes and gadgets. -/
theorem readCols_measZ (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (hlen : 7 ≤ (A.kind j).len)
    (hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .measZ (q, dq i)) {s : ℕ}
    (hs : s + (A.stretchFaults F' j 0 7).card ≤ 1) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)) :
    Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
        (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
        (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q (hZ (memDecQ (A.compile.pathNxt r.toViewRealization
          (finRng (A.nc + 2) (A.off j) 7) m p) q)) ⊗ₖ
          (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
  have hs' : s + (A.colF F' j).card ≤ 1 := by rw [A.card_colF]; exact hs
  have hle := A.off_add_len_le' j
  apply decoded_of_raw e₀ q s
  rw [hZ_submatrix_eF]
  refine raw_of_slices q _ _ fun u u' => mul_place1_of_mem_span q 1 _ (A.colF F' j) _ _
    (fun W hW => piKron_mul_phiF_eq hs' fun i hi z z' hz =>
      hW i hi z z' (by rwa [Matrix.mul_one])) ?_
  refine A.dsl_readMeas r (A.off j) q 1 (A.colF F' j) (fun i y hy m' k => ?_) 7 le_rfl
    (by omega) _ rfl m p u u'
  have hseg := A.segLoc_eq_of_val hlen i y hy
  have hk : A.compile.kind y = .measZ (q, dq i) := by rw [hseg]; exact hkind i
  refine ⟨Matrix.IsSupportedOn.mono (r.loc_local y m' k)
    (supp_col_single q i (b := A.compile.kind y) (by rw [hk]; rfl)),
    fun x hx => upd_measZ_of_ne _ hk m' _ x hx, fun hi => ?_⟩
  obtain ⟨Aop, hAop, -⟩ := r.ideal y (hseg ▸ A.colF_notMem hi) m'
  exact ⟨_, Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (gate_measZ_eq _ hk m' _)),
    colSupp_hZ _⟩

/-- The `X`-measurement projector conjugated by Hadamards, read on one qubit of the logical
register. -/
theorem hadZhad_submatrix_eF (o : F2) :
    (hadM * hZ o * hadM).submatrix eF.symm eF.symm =
      Clifford.hadamard (0 : Fin 1) * projL o * Clifford.hadamard (0 : Fin 1) := by
  rw [← submatrix_mul_equiv _ _ _ eF.symm, ← submatrix_mul_equiv _ _ _ eF.symm,
    hadM_submatrix_eF, hZ_submatrix_eF]

set_option synthInstance.maxSize 256 in
/-- **The `X`-measurement columns of a Steane block read the decoded outcome**: as
`readCols_measZ`, for seven `X` measurements of the data qubits of `q`, the logical value being
read in the `X` basis (the right factor `H |o⟩⟨o| H`).

**Scope restriction (Steane code, `t = 1`):** as `readCols_measZ`. -/
theorem readCols_measX (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (hlen : 7 ≤ (A.kind j).len)
    (hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .measX (q, dq i)) {s : ℕ}
    (hs : s + (A.stretchFaults F' j 0 7).card ≤ 1) (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)) :
    Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
        (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
        (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q (hadM * hZ (memDecQ (A.compile.pathNxt r.toViewRealization
          (finRng (A.nc + 2) (A.off j) 7) m p) q) * hadM) ⊗ₖ
          (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
  have hs' : s + (A.colF F' j).card ≤ 1 := by rw [A.card_colF]; exact hs
  have hle := A.off_add_len_le' j
  apply decoded_of_raw e₀ q s
  rw [hadZhad_submatrix_eF]
  refine raw_of_slices q _ _ fun u u' => mul_place1_of_mem_span q hadM _ (A.colF F' j) _ _
    (fun W hW => piKron_mul_phiF_eq_had hs' hW) ?_
  refine A.dsl_readMeas r (A.off j) q hadM (A.colF F' j) (fun i y hy m' k => ?_) 7 le_rfl
    (by omega) _ rfl m p u u'
  have hseg := A.segLoc_eq_of_val hlen i y hy
  have hk : A.compile.kind y = .measX (q, dq i) := by rw [hseg]; exact hkind i
  refine ⟨Matrix.IsSupportedOn.mono (r.loc_local y m' k)
    (supp_col_single q i (b := A.compile.kind y) (by rw [hk]; rfl)),
    fun x hx => upd_measX_of_ne _ hk m' _ x hx, fun hi => ?_⟩
  obtain ⟨Aop, hAop, -⟩ := r.ideal y (hseg ▸ A.colF_notMem hi) m'
  exact ⟨_, Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (gate_measX_eq _ hk m' _)),
    colSupp_hZ_hadM _⟩

set_option synthInstance.maxSize 256 in
/-- **The reset columns of a Steane block read a bit fixed by the Kraus indices**: if the first
seven locations of the segment of `j` reset the data qubits of the block `q`, on the inputs passing
the `s`-filter of `q`, with `s` plus the number of faulty columns at most `1`, every Kraus
operator of the path through the seven columns, in decoded coordinates, is supported on the right
on a logical value `x` of `q` determined by the path alone (the Hamming decoding of the bits found
by the good resets), whatever the memory.

**Scope restriction (Steane code, `t = 1`):** as `readCols_measZ`. -/
theorem readCols_prep (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (hlen : 7 ≤ (A.kind j).len)
    (hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .prep (q, dq i)) {s : ℕ}
    (hs : s + (A.stretchFaults F' j 0 7).card ≤ 1)
    (p : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) 7)) :
    ∃ x : F2, ∀ m : Q × MQ → F2,
      Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization (finRng (A.nc + 2) (A.off j) 7) m p *
          (Wd Q e₀)ᴴ * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
          (place1 q (hZ x) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) := by
  have hs' : s + (A.colF F' j).card ≤ 1 := by rw [A.card_colF]; exact hs
  have hle := A.off_add_len_le' j
  refine Exists.elim (A.dsl_readPrep r (A.off j) q 1 (A.colF F' j)
    (fun y k => outBit (A.compile.kind y) (r.outc y ((A.compile.kind y).op.gate 0) k))
    (fun i y hy m' k => ?_) 7 le_rfl (by omega) _ rfl p) fun w hw => ⟨decodeBit w, fun m => ?_⟩
  swap
  · apply decoded_of_raw e₀ q s
    rw [hZ_submatrix_eF]
    exact raw_of_slices q _ _ fun u u' => mul_place1_of_mem_span q 1 w (A.colF F' j) _ _
      (fun W hW => piKron_mul_phiF_eq hs' fun i hi z z' hz =>
        hW i hi z z' (by rwa [Matrix.mul_one])) (hw m u u')
  have hseg := A.segLoc_eq_of_val hlen i y hy
  have hk : A.compile.kind y = .prep (q, dq i) := by rw [hseg]; exact hkind i
  refine ⟨Matrix.IsSupportedOn.mono (r.loc_local y m' k)
    (supp_col_single q i (b := A.compile.kind y) (by rw [hk]; rfl)), fun hi => ?_⟩
  rw [gate_prep_const _ hk m' 0]
  obtain ⟨Aop, hAop, -⟩ := r.ideal y (hseg ▸ A.colF_notMem hi) 0
  exact ⟨_, Aop k, (hAop k).trans (congrArg (· ⊗ₖ Aop k) (gate_prep_eq _ hk 0 _)),
    colSupp_ket0bra _⟩

end QSpec

/-! ### Rank one on the logical qubit of a block -/

section RankOne

variable {Q E : Type} [Fintype Q] [DecidableEq Q] [Fintype E] [DecidableEq E]

omit [Fintype E] in
/-- The `Z` projector on one block, tensored with the identity, is a diagonal indicator. -/
theorem place1_hZ_kronecker (q : Q) (a : F2) :
    place1 q (hZ a) ⊗ₖ (1 : Matrix (Q → E) (Q → E) ℂ) =
      diagonal fun p : (Q → F2) × (Q → E) => if p.1 q = a then 1 else 0 := by
  ext ⟨x, s⟩ ⟨y, t⟩
  simp only [kroneckerMap_apply, place1_apply', hZ, of_apply, diagonal_apply,
    Prod.mk.injEq]
  by_cases hxy : x = y
  · subst hxy
    by_cases hst : s = t
    · subst hst
      by_cases ha : x q = a <;> simp [ha]
    · simp [hst]
  · have : ¬(x q = y q ∧ ∀ c, c ≠ q → x c = y c) := fun h => hxy (funext fun c => by
      by_cases hc : c = q
      · rw [hc]; exact h.1
      · exact h.2 c hc)
    simp only [hxy, false_and, ↓reduceIte]
    by_cases h1 : x q = y q
    · simp [h1, show ¬∀ c, c ≠ q → x c = y c from fun h => this ⟨h1, h⟩]
    · simp [h1]

omit [Fintype E] [DecidableEq E] in
/-- **A block-local operator with fixed logical output and input values on the block `q`** is a
matrix unit on the logical qubit of `q` times an operator on the syndrome registers. -/
theorem eq_single_kronecker_of_apply {q : Q} {a b : F2}
    {M : Matrix ((Q → F2) × (Q → E)) ((Q → F2) × (Q → E)) ℂ} (hM : IsBlockLocal M {q})
    (hl : ∀ x s x' s', x q ≠ a → M (x, s) (x', s') = 0)
    (hr : ∀ x s x' s', x' q ≠ b → M (x, s) (x', s') = 0) :
    M = place1 q (Matrix.single a b (1 : ℂ)) ⊗ₖ
      Matrix.of fun s s' => M (Function.update 0 q a, s) (Function.update 0 q b, s') := by
  have hreg : ∀ x s x' s', M (x, s) (x', s') =
      regroupOp M (fun c => (x c, s c)) (fun c => (x' c, s' c)) := fun _ _ _ _ => rfl
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [kroneckerMap_apply, place1_apply', of_apply]
  dsimp only
  by_cases hx : ∀ c, c ≠ q → x c = x' c
  swap
  · obtain ⟨c, hc, hne⟩ : ∃ c, c ≠ q ∧ x c ≠ x' c := by
      push Not at hx
      exact hx
    rw [hreg, hM.1 _ _ ⟨c, Finset.notMem_singleton.2 hc, fun h => hne (congrArg Prod.fst h)⟩,
      ite_eq_right hx, mul_zero, zero_mul]
  rw [ite_eq_left hx, mul_one]
  by_cases ha : x q = a
  swap
  · rw [hl x s x' s' ha, single_apply_of_row_ne (Ne.symm ha), zero_mul]
  by_cases hb : x' q = b
  swap
  · rw [hr x s x' s' hb, single_apply_of_col_ne _ _ (Ne.symm hb), zero_mul]
  rw [ha, hb, single_apply_same, one_mul]
  by_cases hs : ∀ c, c ≠ q → s c = s' c
  · rw [hreg, hreg (Function.update 0 q a)]
    refine hM.2 _ _ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · rw [Finset.mem_singleton.1 hv]
      simp [ha]
    · rw [Finset.mem_singleton.1 hv]
      simp [hb]
    · exact Prod.ext (hx v (Finset.notMem_singleton.1 hv)) (hs v (Finset.notMem_singleton.1 hv))
    · have hvq := Finset.notMem_singleton.1 hv
      exact Prod.ext (by simp [Function.update_of_ne hvq]) (hs v hvq)
  · obtain ⟨c, hc, hne⟩ : ∃ c, c ≠ q ∧ s c ≠ s' c := by
      push Not at hs
      exact hs
    rw [hreg, hreg (Function.update 0 q a),
      hM.1 _ _ ⟨c, Finset.notMem_singleton.2 hc, fun h => hne (congrArg Prod.snd h)⟩,
      hM.1 _ _ ⟨c, Finset.notMem_singleton.2 hc, fun h => hne (congrArg Prod.snd h)⟩]

end RankOne

set_option synthInstance.maxSize 256 in
/-- **Rank one** (the logical output and input of a measurement or reset): a block-local decoded
operator on the block `q` with logical output in `|a⟩` and logical input in `|b⟩` is
`|a⟩⟨b|` on the logical qubit of `q` times an operator on the syndrome registers. -/
theorem eq_single_kronecker_of_proj {Q Eb : Type} [Fintype Q] [DecidableEq Q] [Fintype Eb]
    {q : Q} {a b : F2}
    {M : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ}
    (hM : IsBlockLocal M {q})
    (hl : (place1 q (hZ a) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * M = M)
    (hr : M * (place1 q (hZ b) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) = M) :
    ∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, M = place1 q (Matrix.single a b (1 : ℂ)) ⊗ₖ A0 := by
  refine ⟨_, eq_single_kronecker_of_apply hM (fun x s x' s' hx => ?_) fun x s x' s' hx => ?_⟩
  · rw [← hl, place1_hZ_kronecker, diagonal_mul]
    simp [hx]
  · rw [← hr, place1_hZ_kronecker, mul_diagonal]
    simp [hx]

set_option synthInstance.maxSize 256 in
/-- **Rank one, the logical input read in the `X` basis**: as `eq_single_kronecker_of_proj` with
the right projector `H |b⟩⟨b| H`, giving `|a⟩⟨b| H`. -/
theorem eq_single_mul_hadM_kronecker_of_proj {Q Eb : Type} [Fintype Q] [DecidableEq Q]
    [Fintype Eb] {q : Q} {a b : F2}
    {M : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ}
    (hM : IsBlockLocal M {q})
    (hl : (place1 q (hZ a) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * M = M)
    (hr : M * (place1 q (hadM * hZ b * hadM) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) = M) :
    ∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      M = place1 q (Matrix.single a b (1 : ℂ) * hadM) ⊗ₖ A0 := by
  set H := place1 q hadM ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)
  have hHH : H * H = 1 := by
    rw [← mul_kronecker_mul, place1_mul, hadM_mul_self, place1_one, Matrix.mul_one,
      one_kronecker_one]
  have hM' : IsBlockLocal (M * H) {q} :=
    hM.mul (isBlockLocal_kronecker (isSupportedOn_place1 q hadM) (Matrix.isSupportedOn_one _))
  have hl' : (place1 q (hZ a) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * (M * H) = M * H := by
    rw [← Matrix.mul_assoc, hl]
  have hr' : M * H * (place1 q (hZ b) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) = M * H := by
    have e : H * (place1 q (hZ b) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
        (place1 q (hadM * hZ b * hadM) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * H := by
      rw [← mul_kronecker_mul, ← mul_kronecker_mul, place1_mul, place1_mul,
        Matrix.mul_assoc _ hadM, hadM_mul_self]
      simp only [Matrix.mul_one]
    rw [Matrix.mul_assoc, e, ← Matrix.mul_assoc, hr]
  obtain ⟨A0, hA0⟩ := eq_single_kronecker_of_proj hM' hl' hr'
  refine ⟨A0, ?_⟩
  calc M = M * H * H := by rw [Matrix.mul_assoc, hHH, Matrix.mul_one]
    _ = _ := by rw [hA0, ← mul_kronecker_mul, place1_mul, Matrix.mul_one]

end MemTower

end HilbertMB
