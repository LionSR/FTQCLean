/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.MagicCompiled
import FTQCLean.FT.GateTeleportation

/-!
# Clifford + `T` register circuits as circuits with feed-forward on magic states

Gottesman, Section 13.2 (the `T` gate by injection of the magic state `|A⟩ = T |+⟩`) and
Section 15.1.2 (Clifford + `T` compiling). The threshold theorem for Clifford + `T` circuits with
encoded magic states (`MTower.magic_statDist_le`) is stated for a Clifford circuit with causal
feed-forward (`MTower.FCircuit`) on an input density matrix, and `FTQCLean.FT.Tower.MagicCompiled`
assumed such a circuit realizing a compiled register word. This file constructs it, for every
word of the gate set of `CompilingMultiQubit.cliffordTRegisterGates` (`H`, `H†`, `T = R_{π/8}`,
`T† = R_{-π/8}` in `SU(2)` on any qubit, and `CNOT`), and proves that it realizes the word.

## The construction

* `MagicRealize.RGate`: the gate symbols `H`, `T`, `T†`, `CNOT`, with their matrices
  `RGate.mat` (`H`, `R_{±π/8}`, `CNOT`). Every gate of the register gate set is a symbol up to a
  global phase (`exists_rgate`, `exists_rgate_word`).
* `MagicRealize.circ g`: for a word `g : Fin k → RGate ι` (in time order), the circuit on the
  register `ι` and one ancilla per gate (`ι ⊕ Fin k`), with three locations per gate
  (`RGate.ops`) and a final `Z` measurement of every register qubit (`3 k + |ι|` locations,
  `card_circ_L`). A Hadamard gate or a `CNOT` is applied directly (two idle waits on the
  ancilla complete the gadget). `T` and `T†` are injections: a `CNOT` from the qubit to the
  ancilla, in the magic state `|A⟩ = (|0⟩ + e^{iπ/4} |1⟩)/√2`, a `Z` measurement of the ancilla,
  and the phase gate `S` (for `T`, when the outcome is `1`) or `S†` (for `T†`, when the outcome
  is `0`) on the qubit: a phase flag chosen on the recorded outcome (`phL`), causal for the rank
  `rkL`. The outcome is the register record.
* `MagicRealize.inp g ψ`: the input `|ψ⟩⟨ψ| ⊗ ⨂_{T, T†} |A⟩⟨A| ⊗ |0…0⟩⟨0…0|` (the ancillas of
  the other gates in `|0⟩`); a density matrix for a unit `ψ` (`isDensity_inp`). For
  `ψ = |0…0⟩` it is `|0…0⟩⟨0…0| ⊗ |A⟩⟨A|^{⊗ #T}`.

## Results

* `MagicRealize.RGate.gadget` (**the injection on product states**): with the outcome bits `a`
  of its three locations, the gadget of a gate maps `φ ⊗ ν` (the ancilla in `|A⟩` for an
  injection) to `∏ⱼ cf(a j) • (g φ) ⊗ ν'`, the ancilla left in `|a 1⟩`; each branch of an
  injection has amplitude `e^{iπ/8}/√2` (`inj_T`, `inj_Tdg`: `d x · A(y + x) = κ R_{±π/8}(x)`).
* `MagicRealize.adaptLaw_circ` (**the circuit realizes the word**): the adaptive Born law
  `MTower.FCircuit.adaptLaw` of `circ g` on `inp g ψ` is `x ↦ |(g_k ⋯ g_1 ψ)(x)|²`, the
  measurement distribution of the word in the computational basis. The proof computes the Kraus
  operator of every branch on the input (`KL_mulVec_psi0`): the branch amplitudes factor over
  the locations, and summing their squares over the outcomes of the injections gives `1`.
* `MagicRealize.hth_adaptLaw` (non-vacuity): for `H T H` on `|0⟩` (one injection) the outcome `0`
  has probability `cos² (π/8) = (2 + √2)/4`, a statistic no Clifford circuit on stabilizer inputs
  produces.

## Restrictions

The register input `ψ` and the magic states are a noiseless input (the model of `MTower`); the
ancillas of the Clifford gates are padding (`|0⟩`, idle). Three locations per gate are used for
every gate, so the location count is `3 k + |ι|` rather than the minimal `#Clifford + 3 #T + |ι|`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Sections 6.1, 13.2 and 15.1.2.
-/

open Matrix Finset

open scoped ComplexOrder

namespace MagicRealize

open CSSTower HTower STower ATower MTower CompilingBudget

/-! ### Product states on a register and its ancillas -/

section Product

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **The product state** `φ ⊗ ⨂ᵢ νᵢ` on the register `ι` and the ancillas `α`. -/
noncomputable def pst (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) : (ι ⊕ α → F2) → ℂ :=
  fun s => φ (fun q => s (.inl q)) * ∏ i, ν i (s (.inr i))

/-- **A register operator acting on the register and the ancillas**: `M ⊗ 1`. -/
def liftR (M : Matrix (ι → F2) (ι → F2) ℂ) : Matrix (ι ⊕ α → F2) (ι ⊕ α → F2) ℂ :=
  Matrix.of fun t s => if (fun i => t (.inr i)) = (fun i => s (.inr i)) then
    M (fun q => t (.inl q)) (fun q => s (.inl q)) else 0

theorem sum_sumArrow {γ β : Type} [Fintype γ] [AddCommMonoid β]
    (f : (ι ⊕ α → γ) → β) : ∑ s, f s = ∑ u : ι → γ, ∑ v : α → γ, f (Sum.elim u v) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ι α γ) _ _ fun s => by
    simp [Equiv.sumArrowEquivProdArrow]

theorem liftR_mulVec_pst (M : Matrix (ι → F2) (ι → F2) ℂ) (φ : (ι → F2) → ℂ)
    (ν : α → F2 → ℂ) : (liftR M : Matrix (ι ⊕ α → F2) _ ℂ) *ᵥ pst φ ν = pst (M *ᵥ φ) ν := by
  funext s
  simp only [mulVec, dotProduct]
  rw [sum_sumArrow]
  simp only [liftR, pst, Matrix.of_apply, Sum.elim_inl, Sum.elim_inr]
  have e : ∀ u : ι → F2, ∑ v : α → F2, (if (fun i => s (.inr i)) = v then
      M (fun q => s (.inl q)) u else 0) * (φ u * ∏ i, ν i (v i)) =
      M (fun q => s (.inl q)) u * φ u * ∏ i, ν i (s (.inr i)) := by
    intro u
    rw [Finset.sum_eq_single (fun i => s (.inr i))]
    · simp only [↓reduceIte]
      ring
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  refine (Finset.sum_congr rfl fun u _ => e u).trans ?_
  rw [← Finset.sum_mul]
  rfl

theorem onSite_inl (j : ι) (K : Matrix F2 F2 ℂ) :
    Qubit.onSite (Sum.inl j : ι ⊕ α) K = liftR (Qubit.onSite j K) := by
  ext t s
  rw [Qubit.onSite_apply]
  simp only [liftR, Matrix.of_apply, Qubit.onSite_apply]
  have key : (∀ x ≠ (Sum.inl j : ι ⊕ α), t x = s x) ↔
      ((fun i => t (.inr i)) = (fun i => s (.inr i)) ∧ ∀ i ≠ j, t (.inl i) = s (.inl i)) := by
    constructor
    · intro h
      exact ⟨funext fun i => h _ Sum.inr_ne_inl,
        fun i hi => h _ fun e => hi (Sum.inl_injective e)⟩
    · rintro ⟨h1, h2⟩ x hx
      rcases x with x | x
      · exact h2 x fun e => hx (by rw [e])
      · exact congrFun h1 x
  simp only [key, ite_and]

theorem cnot_inl (c t : ι) :
    Clifford.cnot (Sum.inl c : ι ⊕ α) (Sum.inl t) = liftR (Clifford.cnot c t) := by
  ext u s
  simp only [Clifford.cnot, liftR, Matrix.of_apply]
  by_cases h1 : (fun i => u (.inr i)) = (fun i => s (.inr i))
  · have e : (u = Function.update s (Sum.inl t) (s (.inl t) + s (.inl c))) ↔
        ((fun q => u (.inl q)) = Function.update (fun q => s (.inl q)) t
          (s (.inl t) + s (.inl c))) := by
      constructor
      · rintro rfl
        funext q
        by_cases hq : q = t
        · subst hq; simp
        · simp [Function.update_of_ne hq, Function.update_of_ne
            (fun e : (Sum.inl q : ι ⊕ α) = .inl t => hq (Sum.inl_injective e))]
      · intro h
        funext x
        rcases x with x | x
        · have := congrFun h x
          by_cases hx : x = t
          · subst hx; simpa using this
          · simp only [Function.update_of_ne hx] at this
            rw [Function.update_of_ne (fun e : (Sum.inl x : ι ⊕ α) = .inl t =>
              hx (Sum.inl_injective e))]
            exact this
        · rw [Function.update_of_ne Sum.inr_ne_inl]
          exact congrFun h1 x
    simp only [h1, ↓reduceIte, e]
  · have e : ¬ (u = Function.update s (Sum.inl t) (s (.inl t) + s (.inl c))) := by
      rintro rfl
      exact h1 (funext fun i => by simp)
    simp only [h1, e, ↓reduceIte]

/-- The action of the `CNOT` on a vector. -/
theorem cnot_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] {a c : Q} (hac : a ≠ c)
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (Clifford.cnot a c *ᵥ v) s = v (Function.update s c (s c + s a)) := by
  have hF : ∀ x y : F2, x + y + y = x := by decide
  simp only [mulVec, dotProduct, Clifford.cnot, Matrix.of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (Function.update s c (s c + s a))]
  · have : s = Function.update (Function.update s c (s c + s a)) c
        ((Function.update s c (s c + s a)) c + (Function.update s c (s c + s a)) a) := by
      funext x
      by_cases hx : x = c
      · subst hx
        simp only [Function.update_self, Function.update_of_ne hac, hF]
      · simp [Function.update_of_ne hx]
    simp only [← this, ↓reduceIte]
  · intro t _ ht
    refine ite_eq_right_iff.mpr fun hs => absurd ?_ ht
    funext x
    by_cases hx : x = c
    · subst hx
      rw [hs]
      simp only [Function.update_self, Function.update_of_ne hac, hF]
    · rw [hs]
      simp [Function.update_of_ne hx]
  · simp

/-- The action of a diagonal single-qubit operator on a vector. -/
theorem onSite_diagonal_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (j : Q) (d : F2 → ℂ)
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (Qubit.onSite j (Matrix.diagonal d) *ᵥ v) s = d (s j) * v s := by
  simp only [mulVec, dotProduct, Qubit.onSite_apply, Matrix.diagonal_apply]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht
    split_ifs with h1 h2
    · exact absurd (funext fun x => by
        by_cases hx : x = j
        · subst hx; exact h2.symm
        · exact (h1 x hx).symm) ht
    · simp
    · simp
  · simp

/-- The action of a `Z` measurement projector on a vector. -/
theorem measZ_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) (b : F2)
    (v : (Q → F2) → ℂ) (s : Q → F2) :
    (Pauli.measProj (Pauli.Z q) b *ᵥ v) s = if s q = b then v s else 0 := by
  rw [GateTeleportation.measProj_Z_eq_diagonal, mulVec_diagonal]
  split_ifs <;> simp

omit [Fintype ι] in
theorem prod_update_inr (ν : α → F2 → ℂ) (s : ι ⊕ α → F2) (i : α) (z : F2) :
    ∏ i', ν i' (Function.update s (.inr i) z (.inr i')) =
      ν i z * ∏ i' ∈ {i}ᶜ, ν i' (s (.inr i')) := by
  rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i' hi' => ?_
  rw [Function.update_of_ne fun e => (Finset.mem_compl.mp hi')
    (Finset.mem_singleton.mpr (Sum.inr_injective e))]

theorem prod_update_fun (ν : α → F2 → ℂ) (w : F2 → ℂ) (f : α → F2) (i : α) :
    ∏ i', Function.update ν i w i' (f i') = w (f i) * ∏ i' ∈ {i}ᶜ, ν i' (f i') := by
  rw [Fintype.prod_eq_mul_prod_compl i, Function.update_self]
  congr 1
  refine Finset.prod_congr rfl fun i' hi' => ?_
  rw [Function.update_of_ne fun e => (Finset.mem_compl.mp hi') (Finset.mem_singleton.mpr e)]

end Product

/-! ### The magic state and the phases -/

section Magic

/-- The diagonal entries of `R_θ = diag(e^{-iθ}, e^{iθ})` (`Qubit.rot`). -/
noncomputable def rf (θ : ℝ) (a : F2) : ℂ := Complex.exp ((-1 : ℂ) ^ (a.val + 1) * θ * Complex.I)

theorem rot_eq_diagonal (θ : ℝ) : Qubit.rot θ = Matrix.diagonal (rf θ) := rfl

theorem rf_zero (θ : ℝ) : rf θ 0 = Complex.exp ((-θ : ℝ) * Complex.I) := by
  simp [rf]

theorem rf_one (θ : ℝ) : rf θ 1 = Complex.exp ((θ : ℝ) * Complex.I) := by
  simp [rf, show (1 : F2).val = 1 from rfl]

theorem star_rf (θ : ℝ) (a : F2) : star (rf θ a) = rf (-θ) a := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [rf_zero, rf_zero, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]
  · rw [rf_one, rf_one, Complex.star_def, ← Complex.exp_conj]
    congr 1
    simp [Complex.conj_ofReal]

/-- **The magic state** `|A⟩ = T |+⟩ = (|0⟩ + e^{iπ/4} |1⟩) / √2`. -/
noncomputable def magA (a : F2) : ℂ :=
  ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a = 0 then 1 else Complex.exp ((Real.pi / 4 : ℝ) * Complex.I))

/-- The amplitude of each branch of an injection: `e^{iπ/8} / √2`. -/
noncomputable def kap : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * Complex.exp ((Real.pi / 8 : ℝ) * Complex.I)

theorem exp_mul_exp (a b : ℝ) : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) *
    Complex.I) = Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem exp_zero_mul : Complex.exp (((0 : ℝ) : ℂ) * Complex.I) = 1 := by simp

theorem norm_kap_sq : ‖kap‖ ^ 2 = 1 / 2 := by
  rw [kap, norm_mul, norm_inv, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]

theorem sum_norm_magA_sq : ∑ a : F2, ‖magA a‖ ^ 2 = 1 := by
  rw [show (Finset.univ : Finset F2) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  have h2 : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2),
      inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  simp only [magA, norm_mul, mul_pow, h2]
  simp only [↓reduceIte, one_ne_zero, norm_one, Complex.norm_exp_ofReal_mul_I]
  norm_num

/-- **The `T` injection, branch by branch** (scalar form): on the register bit `x`, the phase
`d x` of the feed-forward times the magic amplitude at `y + x` (`y` the outcome) is `κ R_θ(x)`. -/
theorem inj_T (b : Bool) (x : F2) :
    (if b then rf (Real.pi / 4) x else 1) * magA (F2.ofBool b + x) = kap * rf (Real.pi / 8) x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> cases b <;>
    simp only [magA, kap, F2.ofBool, rf_zero, rf_one, Bool.false_eq_true, ↓reduceIte, add_zero,
      zero_add, one_mul, show (1 : F2) + 1 = 0 from rfl, one_ne_zero] <;>
    rw [mul_assoc _ (Complex.exp _), exp_mul_exp]
  · rw [show Real.pi / 8 + -(Real.pi / 8) = 0 by ring, exp_zero_mul]
  · rw [mul_left_comm, exp_mul_exp, show Real.pi / 8 + -(Real.pi / 8) = 0 by ring,
      show -(Real.pi / 4) + Real.pi / 4 = 0 by ring]
  · rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring]
  · rw [mul_one, mul_comm, show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring]

/-- **The `T†` injection, branch by branch** (scalar form). -/
theorem inj_Tdg (b : Bool) (x : F2) :
    (if !b then rf (-(Real.pi / 4)) x else 1) * magA (F2.ofBool b + x) =
      kap * rf (-(Real.pi / 8)) x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> cases b <;>
    simp only [magA, kap, F2.ofBool, rf_zero, rf_one, Bool.false_eq_true, ↓reduceIte, add_zero,
      zero_add, one_mul, show (1 : F2) + 1 = 0 from rfl, one_ne_zero, Bool.not_false,
      Bool.not_true, neg_neg] <;>
    rw [mul_assoc _ (Complex.exp _), exp_mul_exp]
  · rw [mul_one, mul_comm, show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring]
  · rw [show Real.pi / 8 + Real.pi / 8 = Real.pi / 4 by ring]
  · rw [mul_left_comm, exp_mul_exp, show Real.pi / 8 + -(Real.pi / 8) = 0 by ring,
      show -(Real.pi / 4) + Real.pi / 4 = 0 by ring]
  · rw [show Real.pi / 8 + -(Real.pi / 8) = 0 by ring, exp_zero_mul]

/-- **Magic-state injection on a product state**: a `CNOT` from the register qubit `j` to the
ancilla `i` in the magic state, the projection on the outcome `y` of the ancilla and the diagonal
correction `D = diag(d)` on `j` apply `κ R_θ` to `j`, leaving the ancilla in `|y⟩`, provided the
scalar identity `d x · A(y + x) = κ R_θ(x)` holds. -/
theorem inj_mulVec {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]
    (j : ι) (i : α) (d : F2 → ℂ) (θ : ℝ) (y : F2)
    (hd : ∀ x, d x * magA (y + x) = kap * rf θ x) (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ)
    (hν : ν i = magA) :
    Qubit.onSite (Sum.inl j) (Matrix.diagonal d) *ᵥ (Pauli.measProj (Pauli.Z (Sum.inr i)) y *ᵥ
      (Clifford.cnot (Sum.inl j) (Sum.inr i) *ᵥ pst φ ν)) =
      kap • pst (Clifford.rot θ j *ᵥ φ) (Function.update ν i fun z => if z = y then 1 else 0) := by
  funext s
  rw [onSite_diagonal_mulVec, measZ_mulVec, cnot_mulVec Sum.inl_ne_inr]
  simp only [Pi.smul_apply, smul_eq_mul, pst]
  rw [Clifford.rot, rot_eq_diagonal, onSite_diagonal_mulVec, prod_update_fun, prod_update_inr, hν]
  have hu : ∀ z, (fun q => Function.update s (Sum.inr i) z (Sum.inl q)) = fun q => s (.inl q) :=
    fun z => funext fun q => Function.update_of_ne Sum.inl_ne_inr _ _
  rw [hu]
  split_ifs with hy
  · rw [hy]
    have h := hd (s (.inl j))
    linear_combination (φ (fun q => s (.inl q)) * ∏ i' ∈ {i}ᶜ, ν i' (s (.inr i'))) * h
  · simp

end Magic

/-! ### The gates and their gadgets -/

/-- **A Clifford + `T` register gate**, as a symbol: the Hadamard gate, `T = R_{π/8}`,
`T† = R_{-π/8}` on a qubit, or a `CNOT`. -/
inductive RGate (ι : Type) where
  /-- The Hadamard gate on `j`. -/
  | had (j : ι)
  /-- The gate `T = R_{π/8}` on `j`. -/
  | t (j : ι)
  /-- The gate `T† = R_{-π/8}` on `j`. -/
  | tdg (j : ι)
  /-- The `CNOT` with control `c` and target `t`. -/
  | cx (c t : ι) (h : c ≠ t)

namespace RGate

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- Whether the gate is `T` or `T†` (realized by injection). -/
def isT : RGate ι → Bool
  | t _ => true
  | tdg _ => true
  | _ => false

/-- Whether the gate is a Hadamard gate. -/
def isHad : RGate ι → Bool
  | had _ => true
  | _ => false

/-- Whether the gate is `T†`. -/
def isTdg : RGate ι → Bool
  | tdg _ => true
  | _ => false

/-- **The matrix of a gate** on the register. -/
noncomputable def mat : RGate ι → Matrix (ι → F2) (ι → F2) ℂ
  | had j => Clifford.hadamard j
  | t j => Clifford.rot (Real.pi / 8) j
  | tdg j => Clifford.rot (-(Real.pi / 8)) j
  | cx c u _ => Clifford.cnot c u

/-- **The three locations of the gadget of a gate** with the ancilla `i`: a Hadamard gate or a
`CNOT` followed by two waits on the ancilla; for `T` and `T†`, the `CNOT` from the qubit to the
ancilla (in the magic state), the `Z` measurement of the ancilla and the wait on the qubit that
becomes the feed-forward phase gate. -/
def ops (i : α) : RGate ι → Fin 3 → Op (ι ⊕ α)
  | had j => ![.wait (.inl j), .wait (.inr i), .wait (.inr i)]
  | t j => ![.cnot (.inl j) (.inr i) Sum.inl_ne_inr, .meas (.inr i), .wait (.inl j)]
  | tdg j => ![.cnot (.inl j) (.inr i) Sum.inl_ne_inr, .meas (.inr i), .wait (.inl j)]
  | cx c u h => ![.cnot (.inl c) (.inl u) fun e => h (Sum.inl_injective e), .wait (.inr i),
      .wait (.inr i)]

/-- **The feed-forward**: whether the phase gate (`S` for `T`, `S†` for `T†`) is applied, given
the outcome `b` of the ancilla. -/
def ff : RGate ι → Bool → Bool
  | t _, b => b
  | tdg _, b => !b
  | _, _ => false

/-- The ancilla states after the gadget with the outcome `b`: the ancilla `i` is left in `|b⟩` by
an injection. -/
noncomputable def upd (g : RGate ι) (i : α) (b : Bool) (ν : α → F2 → ℂ) : α → F2 → ℂ :=
  if g.isT then Function.update ν i (fun z => if z = F2.ofBool b then 1 else 0) else ν

/-- The amplitude factor of the location `j` of the gadget with the outcome bit `a`: `κ` at the
measurement of an injection, otherwise `1` for the outcome `0` and `0` for the outcome `1`. -/
noncomputable def cf (g : RGate ι) (j : Fin 3) (a : Bool) : ℂ :=
  if g.isT && j == 1 then kap else if a then 0 else 1

/-- The Kraus operator of the location `j` of the gadget, with the outcome bit `a` and the
recorded outcome `b` of the measurement of the gadget. -/
noncomputable def gk (g : RGate ι) (i : α) (b : Bool) (j : Fin 3) (a : Bool) :
    Matrix (ι ⊕ α → F2) (ι ⊕ α → F2) ℂ :=
  skraus false (g.isHad && j == 0) (j == 2 && g.ff b) (j == 2 && g.isTdg) (g.ops i j) 0 a

end RGate

section Kraus

variable {Q : Type} [Fintype Q] [DecidableEq Q]

theorem pmat_zero_zero' : pmat (0 : Q → F2) 0 = 1 := by
  rw [pmat]
  exact map_one _

theorem skraus_wait (h p d : Bool) (q : Q) (a : Bool) :
    skraus false h p d (.wait q) 0 a =
      if a then 0 else if p then sgate d q else if h then Clifford.hadamard q else 1 := by
  cases a <;> cases p <;> cases h <;>
    simp [skraus, hkraus, baseH, baseKraus, faultX_zero, faultZ_zero, pmat_zero_zero']

theorem skraus_cnot (h p d : Bool) {a c : Q} (hac : a ≠ c) (m : Bool) :
    skraus false h p d (.cnot a c hac) 0 m = if m then 0 else Clifford.cnot a c := by
  cases m <;> simp [skraus, hkraus, baseH, baseKraus, faultX_zero, faultZ_zero, pmat_zero_zero']

theorem skraus_meas (h p d : Bool) (q : Q) (m : Bool) :
    skraus false h p d (.meas q) 0 m = Pauli.measProj (Pauli.Z q) (F2.ofBool m) := by
  simp [skraus, hkraus, baseH, baseKraus, faultX_zero, faultZ_zero, pmat_zero_zero']

theorem sgate_eq (d : Bool) (q : Q) :
    sgate d q =
      Qubit.onSite q (Matrix.diagonal (rf (if d then -(Real.pi / 4) else Real.pi / 4))) := by
  cases d
  · simp [sgate, Clifford.phaseGate, Clifford.rot, rot_eq_diagonal]
  · simp only [sgate, Clifford.phaseGate, Clifford.rot, rot_eq_diagonal, ↓reduceIte,
      Qubit.onSite_conjTranspose, Matrix.diagonal_conjTranspose]
    congr 2
    funext x
    exact star_rf _ x

theorem ite_sgate_eq (c d : Bool) (q : Q) :
    (if c then sgate d q else 1) = Qubit.onSite q (Matrix.diagonal fun x =>
      if c then rf (if d then -(Real.pi / 4) else Real.pi / 4) x else 1) := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte, Matrix.diagonal_one, Qubit.onSite_one]
  · simp only [↓reduceIte, sgate_eq]

end Kraus

namespace RGate

variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α]

/-- **The gadget of a gate on a product state**: the three Kraus operators of the gadget of `g`
with the outcome bits `a` (and the recorded outcome `b = a 1` of an injection) map `φ ⊗ ν`, the
ancilla `i` in the magic state if `g` is `T` or `T†`, to `∏ⱼ cf(a j) • (g φ) ⊗ ν'`. -/
theorem gadget (g : RGate ι) (i : α) (b : Bool) (a : Fin 3 → Bool) (hb : g.isT → b = a 1)
    (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) (hν : g.isT → ν i = magA) :
    g.gk i b 2 (a 2) *ᵥ (g.gk i b 1 (a 1) *ᵥ (g.gk i b 0 (a 0) *ᵥ pst φ ν)) =
      (∏ j, g.cf j (a j)) • pst (g.mat *ᵥ φ) (g.upd i (a 1) ν) := by
  rw [Fin.prod_univ_three]
  cases g with
  | had j =>
    simp only [gk, ops, cf, isHad, isT, ff, isTdg, upd, mat]
    generalize a 0 = a0
    generalize a 1 = a1
    generalize a 2 = a2
    cases a0 <;> cases a1 <;> cases a2 <;>
      simp [skraus_wait, Clifford.hadamard, onSite_inl, liftR_mulVec_pst, -Matrix.mulVec_mulVec]
  | cx c u h =>
    simp only [gk, ops, cf, isHad, isT, ff, isTdg, upd, mat]
    generalize a 0 = a0
    generalize a 1 = a1
    generalize a 2 = a2
    cases a0 <;> cases a1 <;> cases a2 <;>
      simp [skraus_wait, skraus_cnot, cnot_inl, liftR_mulVec_pst, -Matrix.mulVec_mulVec]
  | t j =>
    obtain rfl := hb rfl
    have hν' := hν rfl
    simp only [gk, ops, cf, isHad, isT, ff, isTdg, upd, mat]
    generalize a 0 = a0
    generalize a 2 = a2
    cases a0 <;> cases a2
    rotate_left
    iterate 3 simp [skraus_wait, skraus_cnot, skraus_meas, -Matrix.mulVec_mulVec]
    simp only [Fin.isValue, Fin.reduceBEq, Bool.and_self, BEq.rfl, Bool.true_and, Bool.and_false,
      Matrix.cons_val, Bool.false_and, Matrix.cons_val_one, Matrix.cons_val_zero, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, skraus_wait, skraus_cnot, skraus_meas]
    rw [ite_sgate_eq]
    exact inj_mulVec j i _ _ _ (fun x => by
      simp only [Bool.false_eq_true, ↓reduceIte]; exact inj_T _ x) φ ν hν'
  | tdg j =>
    obtain rfl := hb rfl
    have hν' := hν rfl
    simp only [gk, ops, cf, isHad, isT, ff, isTdg, upd, mat]
    generalize a 0 = a0
    generalize a 2 = a2
    cases a0 <;> cases a2
    rotate_left
    iterate 3 simp [skraus_wait, skraus_cnot, skraus_meas, -Matrix.mulVec_mulVec]
    simp only [Fin.isValue, Fin.reduceBEq, Bool.and_self, BEq.rfl, Bool.true_and, Bool.and_false,
      Matrix.cons_val, Bool.false_and, Matrix.cons_val_one, Matrix.cons_val_zero, Bool.and_true,
      Bool.false_eq_true, ↓reduceIte, one_mul, mul_one, skraus_wait, skraus_cnot, skraus_meas]
    rw [ite_sgate_eq]
    exact inj_mulVec j i _ _ _ (fun x => by
      simp only [↓reduceIte]; exact inj_Tdg _ x) φ ν hν'

end RGate

/-! ### Kraus products, records and the trace on a pure input -/

section Tools

theorem foldl_mul_mulVec {Q L : Type} [Fintype Q] [DecidableEq Q]
    (K : L → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (P : List L) (M : Matrix (Q → F2) (Q → F2) ℂ) (v : (Q → F2) → ℂ),
      P.foldl (fun M x => K x * M) M *ᵥ v = P.foldl (fun v x => K x *ᵥ v) (M *ᵥ v)
  | [], _, _ => rfl
  | x :: P, M, v => by
    rw [List.foldl_cons, List.foldl_cons, foldl_mul_mulVec K P, ← Matrix.mulVec_mulVec]

/-- **A Kraus product on a vector** is the successive action of its Kraus operators. -/
theorem skprod_mulVec {Q L : Type} [Fintype Q] [DecidableEq Q] (β had ph dg : L → Bool)
    (F : L → Fault) (P : List (L × Op Q)) (m : L → Bool) (v : (Q → F2) → ℂ) :
    skprod β had ph dg F P m *ᵥ v = P.foldl (fun v x =>
      skraus (β x.1) (had x.1) (ph x.1) (dg x.1) x.2 (F x.1) (m x.1) *ᵥ v) v := by
  rw [skprod, foldl_mul_mulVec, Matrix.one_mulVec]

variable {Q L : Type} [DecidableEq L] (β : L → Bool) (m : L → Bool)

theorem foldl_qupd_of_notMem (l : L) : ∀ (P : List (L × Op Q)) (r : L → Bool),
    l ∉ P.map Prod.fst →
      P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (0 : Fault)) r) r l = r l
  | [], _, _ => rfl
  | x :: P, r, h => by
    rw [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_qupd_of_notMem l P _ h.2]
    obtain ⟨l', op⟩ := x
    cases op <;> simp only [qupd]
    exact Function.update_of_ne h.1 _ _

/-- **Without faults, the record of a measurement is its outcome.** -/
theorem qrec_meas (l : L) (q : Q) : ∀ (P : List (L × Op Q)) (r : L → Bool),
    (P.map Prod.fst).Nodup → (l, .meas q) ∈ P →
      P.foldl (fun r x => qupd x.1 x.2 (m x.1 + flipOf (β x.1) (0 : Fault)) r) r l = m l
  | [], _, _, h => absurd h List.not_mem_nil
  | x :: P, r, hn, h => by
    rw [List.map_cons, List.nodup_cons] at hn
    rw [List.foldl_cons]
    rcases List.mem_cons.mp h with rfl | h
    · rw [foldl_qupd_of_notMem β m l P _ hn.1]
      simp only [qupd, Function.update_self]
      have h0 : flipOf (β l) (0 : Fault) = 0 := by cases β l <;> rfl
      rw [h0, add_zero]
    · exact qrec_meas l q P _ hn.2 h

theorem re_dotProduct_star {n : Type} [Fintype n] (v : n → ℂ) :
    (v ⬝ᵥ star v).re = ∑ s, ‖v s‖ ^ 2 := by
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-- **The Born probability of a branch on a pure input** `|Ψ⟩⟨Ψ|`: `‖K Ψ‖²`. -/
theorem re_trace_pure {n : Type} [Fintype n] (K : Matrix n n ℂ) (v : n → ℂ) :
    (trace (K * vecMulVec v (star v) * Kᴴ)).re = ∑ s, ‖(K *ᵥ v) s‖ ^ 2 := by
  rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec, Matrix.trace_vecMulVec,
    re_dotProduct_star]

end Tools

/-! ### The circuit of a Clifford + `T` register word -/

section Circuit

variable {ι : Type} {k : ℕ} (g : Fin k → RGate ι)

/-- The locations of the gadgets: the gadget of the gate `g i` has the locations `(i, 0)`,
`(i, 1)`, `(i, 2)` and the ancilla `i`. -/
def progG : List ((Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) :=
  (List.finRange k ×ˢ List.finRange 3).map fun p => (.inl p, (g p.1).ops p.1 p.2)

/-- The Hadamard flags: the first location of the gadget of a Hadamard gate. -/
def hadL : Fin k × Fin 3 ⊕ ι → Bool
  | .inl (i, j) => (g i).isHad && j == 0
  | .inr _ => false

/-- **The feed-forward**: the phase flag of the last location of an injection, on the outcome
`r (i, 1)` of the measurement of its ancilla. -/
def phL (r : Fin k × Fin 3 ⊕ ι → Bool) : Fin k × Fin 3 ⊕ ι → Bool
  | .inl (i, j) => j == 2 && (g i).ff (r (.inl (i, 1)))
  | .inr _ => false

/-- The dagger flags: the correction of a `T†` injection is `S†`. -/
def dgL : Fin k × Fin 3 ⊕ ι → Bool
  | .inl (i, j) => j == 2 && (g i).isTdg
  | .inr _ => false

/-- The time order of the decisions. -/
def rkL : Fin k × Fin 3 ⊕ ι → ℕ
  | .inl (i, j) => 3 * i.val + j.val
  | .inr _ => 3 * k

theorem map_fst_progG :
    (progG g).map Prod.fst = (List.finRange k ×ˢ List.finRange 3).map .inl := by
  simp [progG, Function.comp_def]

theorem rkL_lt (i : Fin k) (j : Fin 3) : rkL (k := k) (ι := ι) (.inl (i, j)) < 3 * k := by
  simp only [rkL]
  omega

theorem causal_flags (r r' : Fin k × Fin 3 ⊕ ι → Bool) (s : Fin k × Fin 3 ⊕ ι)
    (h : ∀ j, rkL j < rkL s → r j = r' j) : hadL g s = hadL g s ∧ phL g r s = phL g r' s := by
  refine ⟨rfl, ?_⟩
  rcases s with ⟨i, j⟩ | q
  · simp only [phL]
    by_cases hj : j = 2
    · subst hj
      rw [h (.inl (i, 1)) (by simp [rkL])]
    · have : (j == 2) = false := by simpa using hj
      simp only [this, Bool.false_and]
  · rfl

variable [Fintype ι]

/-- The final `Z` measurements of the register. -/
noncomputable def progM : List ((Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) :=
  (Finset.univ : Finset ι).toList.map fun q => (.inr q, .meas (.inl q))

theorem nodup_prog : ((progG g ++ progM).map Prod.fst).Nodup := by
  rw [List.map_append, List.nodup_append, map_fst_progG]
  refine ⟨((List.nodup_finRange k).product (List.nodup_finRange 3)).map Sum.inl_injective, ?_, ?_⟩
  · simp only [progM, List.map_map]
    exact (Finset.nodup_toList _).map fun a b h => Sum.inr_injective h
  · intro a ha b hb
    simp only [List.mem_map] at ha
    simp only [progM, List.map_map, List.mem_map, Function.comp_apply] at hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact Sum.inl_ne_inr

theorem complete_prog (l : Fin k × Fin 3 ⊕ ι) : l ∈ (progG g ++ progM).map Prod.fst := by
  rw [List.map_append, List.mem_append, map_fst_progG]
  rcases l with ⟨i, j⟩ | q
  · exact Or.inl (List.mem_map.mpr ⟨(i, j), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_finRange j⟩, rfl⟩)
  · refine Or.inr (List.mem_map.mpr ⟨(.inr q, .meas (.inl q)), ?_, rfl⟩)
    simp [progM]

theorem sorted_prog : (progG g ++ progM).Pairwise
    fun (x y : (Fin k × Fin 3 ⊕ ι) × Op (ι ⊕ Fin k)) => rkL x.1 ≤ rkL y.1 := by
  rw [List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [progG, List.pairwise_map, rkL]
    rw [show (List.finRange k ×ˢ List.finRange 3) = (List.finRange k).flatMap
      (fun a => (List.finRange 3).map (Prod.mk a)) from rfl, List.pairwise_flatMap]
    refine ⟨fun i _ => ?_, ?_⟩
    · rw [List.pairwise_map]
      exact (List.pairwise_lt_finRange 3).imp fun h => by
        simp only [Fin.lt_def] at h
        dsimp only
        omega
    · refine (List.pairwise_lt_finRange k).imp fun {i i'} h => ?_
      intro x hx y hy
      simp only [List.mem_map] at hx hy
      obtain ⟨j, _, rfl⟩ := hx
      obtain ⟨j', _, rfl⟩ := hy
      simp only [Fin.lt_def] at h
      dsimp only
      omega
  · simp only [progM, List.pairwise_map, rkL]
    exact List.pairwise_of_forall fun _ _ => le_rfl
  · intro x hx y hy
    simp only [progG, List.mem_map] at hx
    simp only [progM, List.mem_map] at hy
    obtain ⟨⟨i, j⟩, _, rfl⟩ := hx
    obtain ⟨q, _, rfl⟩ := hy
    exact (rkL_lt i j).le

variable [DecidableEq ι]

/-- **The circuit of a Clifford + `T` register word with feed-forward on magic states.** The
register `ι` and one ancilla per gate (`ι ⊕ Fin k`); the gate `g i` is realized by its gadget
(`RGate.ops`): a Hadamard gate or a `CNOT` directly, `T` and `T†` by injection — a `CNOT` from
the qubit to the ancilla `i` (in the magic state), the `Z` measurement of the ancilla and the
phase gate `S` (`S†`) on the qubit when the outcome is `1` (`0`). The register is measured in
the `Z` basis at the end; the outcome is the register record. -/
noncomputable def circ : FCircuit (ι → F2) where
  C :=
    { Q := ι ⊕ Fin k
      L := Fin k × Fin 3 ⊕ ι
      prog := progG g ++ progM
      nodup := nodup_prog g
      complete := complete_prog g
      basis := fun _ => false
      readout := fun r q => F2.ofBool (r (.inr q))
      had := hadL g
      ph := phL g 0
      dg := dgL g }
  had _ := hadL g
  ph := phL g
  rk := rkL
  causal :=
    { sorted := sorted_prog g
      flags := causal_flags g }

/-- **The number of locations**: three per gate and one per qubit of the register. -/
theorem card_circ_L : Fintype.card (circ g).C.L = 3 * k + Fintype.card ι := by
  change Fintype.card (Fin k × Fin 3 ⊕ ι) = _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

end Circuit

/-! ### The Born rule of the circuit -/

section Born

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ} (g : Fin k → RGate ι)

/-- The input states of the ancillas: the magic state `|A⟩` for an injection, `|0⟩` otherwise. -/
noncomputable def nu0 : Fin k → F2 → ℂ :=
  fun i => if (g i).isT then magA else fun z => if z = 0 then 1 else 0

/-- **The input vector**: `ψ` on the register, the magic states on the ancillas of the
injections, `|0⟩` on the other ancillas. -/
noncomputable def psi0 (ψ : (ι → F2) → ℂ) : (ι ⊕ Fin k → F2) → ℂ := pst ψ (nu0 g)

/-- **The input density matrix** `|ψ⟩⟨ψ| ⊗ ⨂_{T gates} |A⟩⟨A| ⊗ |0…0⟩⟨0…0|`. -/
noncomputable def inp (ψ : (ι → F2) → ℂ) : Matrix (ι ⊕ Fin k → F2) (ι ⊕ Fin k → F2) ℂ :=
  vecMulVec (psi0 g ψ) (star (psi0 g ψ))

/-- The Kraus operator of the branch `m` with the flags chosen on the record `r`. -/
noncomputable def KL (r m : Fin k × Fin 3 ⊕ ι → Bool) :
    Matrix (ι ⊕ Fin k → F2) (ι ⊕ Fin k → F2) ℂ :=
  skprod (fun _ => false) (hadL g) (phL g r) (dgL g) 0 (progG g ++ progM) m

/-- The record of the branch `m`. -/
noncomputable def qL (m : Fin k × Fin 3 ⊕ ι → Bool) : Fin k × Fin 3 ⊕ ι → Bool :=
  qrec (fun _ => false) 0 (progG g ++ progM) m

theorem qL_inr (m : Fin k × Fin 3 ⊕ ι → Bool) (q : ι) : qL g m (.inr q) = m (.inr q) :=
  qrec_meas (fun _ => false) m (.inr q) (.inl q) _ 0 (nodup_prog g)
    (List.mem_append_right _ (List.mem_map.mpr ⟨q, by simp, rfl⟩))

theorem qL_inl (m : Fin k × Fin 3 ⊕ ι → Bool) (i : Fin k) (hi : (g i).isT) :
    qL g m (.inl (i, 1)) = m (.inl (i, 1)) := by
  refine qrec_meas (fun _ => false) m (.inl (i, 1)) (.inr i) _ 0 (nodup_prog g)
    (List.mem_append_left _ (List.mem_map.mpr ⟨(i, 1), List.mem_product.mpr
      ⟨List.mem_finRange i, List.mem_finRange 1⟩, ?_⟩))
  revert hi
  cases g i <;> simp [RGate.isT, RGate.ops]

theorem foldl_progG (r m : Fin k × Fin 3 ⊕ ι → Bool) (v : (ι ⊕ Fin k → F2) → ℂ) :
    (progG g).foldl (fun v x => skraus ((fun _ => false) x.1) (hadL g x.1) (phL g r x.1)
      (dgL g x.1) x.2 ((0 : Fin k × Fin 3 ⊕ ι → Fault) x.1) (m x.1) *ᵥ v) v =
      (List.finRange k).foldl (fun v i => (g i).gk i (r (.inl (i, 1))) 2 (m (.inl (i, 2))) *ᵥ
        ((g i).gk i (r (.inl (i, 1))) 1 (m (.inl (i, 1))) *ᵥ
          ((g i).gk i (r (.inl (i, 1))) 0 (m (.inl (i, 0))) *ᵥ v))) v := by
  rw [progG, show (List.finRange k ×ˢ List.finRange 3) = (List.finRange k).flatMap
    (fun a => (List.finRange 3).map (Prod.mk a)) from rfl, List.map_flatMap, List.foldl_flatMap]
  congr 1

theorem foldl_progM (r m : Fin k × Fin 3 ⊕ ι → Bool) :
    ∀ (l : List ι) (v : (ι ⊕ Fin k → F2) → ℂ),
    (l.map fun q => ((.inr q : Fin k × Fin 3 ⊕ ι), (Op.meas (.inl q) : Op (ι ⊕ Fin k)))).foldl
      (fun v x => skraus ((fun _ => false) x.1) (hadL g x.1) (phL g r x.1)
        (dgL g x.1) x.2 ((0 : Fin k × Fin 3 ⊕ ι → Fault) x.1) (m x.1) *ᵥ v) v =
      fun s => if ∀ q ∈ l, s (.inl q) = F2.ofBool (m (.inr q)) then v s else 0
  | [], v => by simp
  | q :: l, v => by
    rw [List.map_cons, List.foldl_cons, foldl_progM r m l]
    funext s
    simp only [Pi.zero_apply, skraus_meas, measZ_mulVec, List.forall_mem_cons]
    by_cases h1 : s (.inl q) = F2.ofBool (m (.inr q)) <;>
      by_cases h2 : ∀ q' ∈ l, s (.inl q') = F2.ofBool (m (.inr q')) <;> simp [h1, h2]

/-- **The gadgets on a product state, in order**: along a list `l` of distinct gates whose
injection ancillas are in the magic state, the gadgets with the outcome bits `m` and the recorded
outcomes `r = m` of the injections map `c • φ ⊗ ν` to the product of the amplitude factors times
`(g_l ⋯ g_1 φ) ⊗ ν'`. -/
theorem foldl_gadgets (r m : Fin k × Fin 3 ⊕ ι → Bool)
    (hr : ∀ i, (g i).isT → r (.inl (i, 1)) = m (.inl (i, 1))) :
    ∀ (l : List (Fin k)) (c : ℂ) (φ : (ι → F2) → ℂ) (ν : Fin k → F2 → ℂ), l.Nodup →
      (∀ i ∈ l, (g i).isT → ν i = magA) →
      l.foldl (fun v i => (g i).gk i (r (.inl (i, 1))) 2 (m (.inl (i, 2))) *ᵥ
        ((g i).gk i (r (.inl (i, 1))) 1 (m (.inl (i, 1))) *ᵥ
          ((g i).gk i (r (.inl (i, 1))) 0 (m (.inl (i, 0))) *ᵥ v))) (c • pst φ ν) =
      (c * (l.map fun i => ∏ j, (g i).cf j (m (.inl (i, j)))).prod) •
        pst (l.foldl (fun φ i => (g i).mat *ᵥ φ) φ)
          (l.foldl (fun ν i => (g i).upd i (m (.inl (i, 1))) ν) ν)
  | [], c, φ, ν, _, _ => by simp
  | i :: l, c, φ, ν, hn, hν => by
    rw [List.nodup_cons] at hn
    rw [List.foldl_cons, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.mulVec_smul,
      RGate.gadget (g i) i (r (.inl (i, 1))) (fun j => m (.inl (i, j))) (hr i) φ ν
        (hν i List.mem_cons_self), smul_smul, foldl_gadgets r m hr l _ _ _ hn.2]
    · rw [List.map_cons, List.prod_cons, mul_assoc]
      rfl
    · intro i' hi' hT
      have hne : i' ≠ i := fun e => hn.1 (e ▸ hi')
      simp only [RGate.upd]
      split_ifs
      · rw [Function.update_of_ne hne]
        exact hν i' (List.mem_cons_of_mem _ hi') hT
      · exact hν i' (List.mem_cons_of_mem _ hi') hT

theorem sum_norm_delta (y : F2) : ∑ a : F2, ‖(fun z : F2 => if z = y then (1 : ℂ) else 0) a‖ ^ 2
    = 1 := by
  rw [Finset.sum_eq_single y]
  · simp
  · intro a _ ha
    simp [ha]
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem foldl_upd_norm (m : Fin k × Fin 3 ⊕ ι → Bool) :
    ∀ (l : List (Fin k)) (ν : Fin k → F2 → ℂ), (∀ i, ∑ a, ‖ν i a‖ ^ 2 = 1) →
      ∀ i, ∑ a, ‖(l.foldl (fun ν i => (g i).upd i (m (.inl (i, 1))) ν) ν) i a‖ ^ 2 = 1
  | [], _, h => h
  | i :: l, ν, h => by
    refine foldl_upd_norm m l _ fun i' => ?_
    simp only [RGate.upd]
    split_ifs
    · by_cases hi : i' = i
      · subst hi
        rw [Function.update_self]
        exact sum_norm_delta _
      · rw [Function.update_of_ne hi]
        exact h i'
    · exact h i'

omit [Fintype ι] [DecidableEq ι] in
theorem norm_nu0 (i : Fin k) : ∑ a, ‖nu0 g i a‖ ^ 2 = 1 := by
  simp only [nu0]
  split_ifs
  · exact sum_norm_magA_sq
  · exact sum_norm_delta 0

/-- **The norm of a projected product state.** -/
theorem sum_norm_proj_pst {α : Type} [Fintype α] [DecidableEq α] (y : ι → F2) (c : ℂ)
    (φ : (ι → F2) → ℂ) (ν : α → F2 → ℂ) :
    ∑ s, ‖(if ∀ q, s (.inl q) = y q then (c • pst φ ν) s else 0)‖ ^ 2 =
      ‖c‖ ^ 2 * ‖φ y‖ ^ 2 * ∏ i, ∑ a, ‖ν i a‖ ^ 2 := by
  rw [sum_sumArrow]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.smul_apply, smul_eq_mul, pst]
  rw [Finset.sum_eq_single y]
  · simp only [implies_true, ↓reduceIte, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
    rw [← Finset.mul_sum, ← Finset.mul_sum, Fintype.prod_sum, mul_assoc]
  · intro u _ hu
    have : ¬ ∀ q, u q = y q := fun h => hu (funext h)
    simp [this]
  · simp

/-- **The final state of a branch**: the branch `m` of the circuit (the flags chosen on a record
`r` agreeing with `m` on the injections) maps the input to the projection on the register record
`m` of the product of the amplitude factors times `(g_k ⋯ g_1 ψ) ⊗ ν'`. -/
theorem KL_mulVec_psi0 (r m : Fin k × Fin 3 ⊕ ι → Bool)
    (hr : ∀ i, (g i).isT → r (.inl (i, 1)) = m (.inl (i, 1))) (ψ : (ι → F2) → ℂ) :
    KL g r m *ᵥ psi0 g ψ = fun s => if ∀ q, s (.inl q) = F2.ofBool (m (.inr q)) then
      ((∏ p : Fin k × Fin 3, (g p.1).cf p.2 (m (.inl p))) •
        pst ((List.finRange k).foldl (fun φ i => (g i).mat *ᵥ φ) ψ)
          ((List.finRange k).foldl (fun ν i => (g i).upd i (m (.inl (i, 1))) ν) (nu0 g))) s
      else 0 := by
  rw [KL, skprod_mulVec, List.foldl_append, foldl_progG, psi0, ← one_smul ℂ (pst ψ (nu0 g)),
    foldl_gadgets g r m hr (List.finRange k) 1 ψ (nu0 g) (List.nodup_finRange k)
      (fun i _ hT => by simp [nu0, hT]), progM, foldl_progM]
  funext s
  simp only [Finset.mem_toList, Finset.mem_univ, forall_const, one_mul]
  rw [Fintype.prod_prod_type, Fin.prod_univ_def]

theorem sum_record_swap {R M X : Type} [Fintype R] [Fintype M] [DecidableEq R] [DecidableEq X]
    (ro : R → X) (qr : M → R) (f : R → M → ℝ) (x : X) :
    ∑ r, (if ro r = x then ∑ m, (if qr m = r then f r m else 0) else 0) =
      ∑ m, if ro (qr m) = x then f (qr m) m else 0 := by
  have e : ∀ r, (if ro r = x then ∑ m, (if qr m = r then f r m else 0) else 0) =
      ∑ m, if qr m = r then (if ro r = x then f r m else 0) else 0 := by
    intro r
    by_cases h : ro r = x <;> simp [h]
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Finset.sum_ite_eq]
  simp

theorem sum_bf_eq (x : ι → F2) : ∑ w : ι → Bool, (if (fun q => F2.ofBool (w q)) =
  x then (1 : ℝ) else 0)
    = 1 := by
  have hb : ∀ (b : Bool) (y : F2), F2.ofBool b = y ↔ b = decide (y = 1) := by decide
  rw [Finset.sum_eq_single fun q => decide (x q = 1)]
  · have h0 : (fun q => F2.ofBool (decide (x q = 1))) = x := funext fun q => (hb _ _).mpr rfl
    simp only [h0, ↓reduceIte]
  · intro w _ hw
    rw [ite_eq_right_iff]
    intro h
    exact absurd (funext fun q => (hb _ _).mp (congrFun h q)) hw
  · simp

omit [Fintype ι] [DecidableEq ι] in
theorem sum_norm_cf (G : RGate ι) (j : Fin 3) : ∑ b : Bool, ‖G.cf j b‖ ^ 2 = 1 := by
  rw [Fintype.sum_bool]
  simp only [RGate.cf]
  by_cases h : (G.isT && j == 1) = true
  · simp only [h, ↓reduceIte, norm_kap_sq]
    norm_num
  · simp [h]

/-- **The register circuit realized**: the adaptive Born law of the circuit `circ g` on the input
`|ψ⟩⟨ψ| ⊗ magic states` is the measurement distribution of `g_k ⋯ g_1 ψ` in the computational
basis. -/
theorem adaptLaw_circ (ψ : (ι → F2) → ℂ) :
    (circ g).adaptLaw (inp g ψ) =
      fun x => ‖((List.finRange k).foldl (fun φ i => (g i).mat *ᵥ φ) ψ) x‖ ^ 2 := by
  funext x
  set φf := (List.finRange k).foldl (fun φ i => (g i).mat *ᵥ φ) ψ
  have e : (circ g).adaptLaw (inp g ψ) x = ∑ r, if (fun q => F2.ofBool (r (.inr q))) = x then
      ∑ m, (if qL g m = r then (trace (KL g r m * inp g ψ * (KL g r m)ᴴ)).re else 0) else 0 :=
    rfl
  rw [e, sum_record_swap]
  have e2 : ∀ m : Fin k × Fin 3 ⊕ ι → Bool,
      (if (fun q => F2.ofBool (qL g m (.inr q))) = x then
        (trace (KL g (qL g m) m * inp g ψ * (KL g (qL g m) m)ᴴ)).re else 0) =
      (if (fun q => F2.ofBool (m (.inr q))) = x then
        ‖∏ p : Fin k × Fin 3, (g p.1).cf p.2 (m (.inl p))‖ ^ 2 else 0) * ‖φf x‖ ^ 2 := by
    intro m
    simp only [qL_inr]
    split_ifs with hx
    · rw [inp, re_trace_pure, KL_mulVec_psi0 g _ m (fun i hi => qL_inl g m i hi),
        sum_norm_proj_pst, hx, Finset.prod_eq_one fun i _ => foldl_upd_norm g m _ _
          (norm_nu0 g) i, mul_one]
    · rw [zero_mul]
  rw [Finset.sum_congr rfl fun m _ => e2 m, ← Finset.sum_mul, sum_sumArrow]
  have e3 : ∀ u : Fin k × Fin 3 → Bool, ∑ v : ι → Bool,
      (if (fun q => F2.ofBool (Sum.elim u v (.inr q))) = x then
        ‖∏ p : Fin k × Fin 3, (g p.1).cf p.2 (Sum.elim u v (.inl p))‖ ^ 2 else 0) =
      ∏ p : Fin k × Fin 3, ‖(g p.1).cf p.2 (u p)‖ ^ 2 := by
    intro u
    have h : ∀ v : ι → Bool,
        (if (fun q => F2.ofBool (Sum.elim u v (.inr q))) = x then
          ‖∏ p : Fin k × Fin 3, (g p.1).cf p.2 (Sum.elim u v (.inl p))‖ ^ 2 else 0) =
        (∏ p : Fin k × Fin 3, ‖(g p.1).cf p.2 (u p)‖ ^ 2) *
          (if (fun q => F2.ofBool (v q)) = x then 1 else 0) := by
      intro v
      simp only [Sum.elim_inl, Sum.elim_inr]
      by_cases hv : (fun q => F2.ofBool (v q)) = x
      · simp [hv, norm_prod, Finset.prod_pow]
      · simp [hv]
    rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum, sum_bf_eq, mul_one]
  rw [Finset.sum_congr rfl fun u _ => e3 u,
    ← Fintype.prod_sum (κ := fun _ => Bool) (fun (p : Fin k × Fin 3) (b : Bool) =>
      ‖(g p.1).cf p.2 b‖ ^ 2),
    Finset.prod_eq_one fun p _ => sum_norm_cf _ _, one_mul]

theorem dotProduct_star_self {n : Type} [Fintype n] (v : n → ℂ) :
    v ⬝ᵥ star v = ((∑ s, ‖v s‖ ^ 2 : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.mul_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  rfl

theorem sum_norm_pst {α : Type} [Fintype α] [DecidableEq α] (φ : (ι → F2) → ℂ)
    (ν : α → F2 → ℂ) :
    ∑ s, ‖pst φ ν s‖ ^ 2 = (∑ u, ‖φ u‖ ^ 2) * ∏ i, ∑ a, ‖ν i a‖ ^ 2 := by
  rw [sum_sumArrow]
  simp only [Sum.elim_inl, Sum.elim_inr, pst, norm_mul, mul_pow, norm_prod, ← Finset.prod_pow]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Finset.mul_sum, Fintype.prod_sum]

/-- **The input is a density matrix** when `ψ` is a unit vector. -/
theorem isDensity_inp (ψ : (ι → F2) → ℂ) (hψ : ∑ u, ‖ψ u‖ ^ 2 = 1) : IsDensity (inp g ψ) where
  psd := Matrix.posSemidef_vecMulVec_self_star _
  trace_eq := by
    rw [inp, Matrix.trace_vecMulVec, dotProduct_star_self, psi0, sum_norm_pst, hψ,
      Finset.prod_eq_one fun i _ => norm_nu0 g i]
    simp

end Born

/-! ### Words of matrices -/

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem hadamard_conjTranspose : Qubit.hadamardᴴ = Qubit.hadamard := by
  have hstar : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
    rw [star_inv₀, Complex.star_def, Complex.conj_ofReal]
  ext a b
  rw [Qubit.hadamard, Matrix.conjTranspose_smul, hstar, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, mul_comm a.val]
  simp

theorem star_rot (θ : ℝ) : star (Qubit.rot θ) = Qubit.rot (-θ) := by
  rw [rot_eq_diagonal, rot_eq_diagonal, Matrix.star_eq_conjTranspose,
    Matrix.diagonal_conjTranspose]
  congr 1
  funext a
  exact star_rf θ a

/-- **Every Clifford + `T` register gate is a gate symbol up to a global phase.** -/
theorem exists_rgate {M : Matrix (ι → F2) (ι → F2) ℂ}
    (hM : M ∈ CompilingMultiQubit.cliffordTRegisterGates ι) :
    ∃ (G : RGate ι) (μ : ℂ), ‖μ‖ = 1 ∧ M = μ • G.mat := by
  rcases hM with ⟨j, u, hu, rfl⟩ | ⟨c, t, hct, rfl⟩
  · simp only [SolovayKitaev.cliffordTGateSet, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl | rfl
    · refine ⟨.had j, -Complex.I, by simp, ?_⟩
      change Qubit.onSite j Universality.su2H = _
      rw [Universality.su2H, Universality.onSite_smul]
      rfl
    · refine ⟨.had j, Complex.I, by simp, ?_⟩
      rw [SolovayKitaev.coe_inv_specialUnitary]
      change Qubit.onSite j (star Universality.su2H) = _
      rw [Universality.su2H, star_smul, Matrix.star_eq_conjTranspose, hadamard_conjTranspose,
        Universality.onSite_smul]
      simp [RGate.mat, Clifford.hadamard]
    · exact ⟨.t j, 1, by simp, by rw [one_smul]; rfl⟩
    · refine ⟨.tdg j, 1, by simp, ?_⟩
      rw [SolovayKitaev.coe_inv_specialUnitary, one_smul]
      change Qubit.onSite j (star (Qubit.rot (Real.pi / 8))) = _
      rw [star_rot]
      rfl
  · exact ⟨.cx c t hct, 1, by simp, by rw [one_smul]; rfl⟩

/-- **A word of Clifford + `T` register gates is a word of gate symbols up to a global
phase**, listed in time order (the last matrix of the product acts first). -/
theorem exists_rgate_word : ∀ (ms : List (Matrix (ι → F2) (ι → F2) ℂ)),
    (∀ M ∈ ms, M ∈ CompilingMultiQubit.cliffordTRegisterGates ι) →
    ∃ (gl : List (RGate ι)) (μ : ℂ), ‖μ‖ = 1 ∧ gl.length = ms.length ∧
      ms.prod = μ • (gl.reverse.map RGate.mat).prod
  | [], _ => ⟨[], 1, by simp, rfl, by simp⟩
  | M :: ms, h => by
    obtain ⟨G, μ₁, hμ₁, hM⟩ := exists_rgate (h M List.mem_cons_self)
    obtain ⟨gl, μ, hμ, hlen, hprod⟩ :=
      exists_rgate_word ms fun M' hM' => h M' (List.mem_cons_of_mem _ hM')
    refine ⟨gl ++ [G], μ₁ * μ, by rw [norm_mul, hμ₁, hμ, one_mul], by simp [hlen], ?_⟩
    rw [List.prod_cons, hM, hprod, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, smul_mul_smul_comm]

theorem prod_reverse_mulVec : ∀ (gl : List (RGate ι)) (φ : (ι → F2) → ℂ),
    (gl.reverse.map RGate.mat).prod *ᵥ φ = gl.foldl (fun φ G => G.mat *ᵥ φ) φ
  | [], φ => by simp
  | G :: gl, φ => by
    rw [List.reverse_cons, List.map_append, List.prod_append, List.map_singleton,
      List.prod_singleton, ← Matrix.mulVec_mulVec, prod_reverse_mulVec gl, List.foldl_cons]

theorem foldl_finRange_get (gl : List (RGate ι)) (φ : (ι → F2) → ℂ) :
    (List.finRange gl.length).foldl (fun φ i => (gl.get i).mat *ᵥ φ) φ =
      gl.foldl (fun φ G => G.mat *ᵥ φ) φ := by
  conv_rhs => rw [← List.ofFn_get gl, List.ofFn_eq_map, List.foldl_map]

end Words

/-! ### A concrete instance: `H T H` on `|0⟩` -/

section Example

theorem onSite_fin1_mulVec (K : Matrix F2 F2 ℂ) (v : (Fin 1 → F2) → ℂ) (s : Fin 1 → F2) :
    (Qubit.onSite (0 : Fin 1) K *ᵥ v) s = K (s 0) 0 * v (fun _ => 0) + K (s 0) 1 * v (fun _ => 1)
    := by
  have e : ∀ t : Fin 1 → F2, Qubit.onSite (0 : Fin 1) K s t * v t = K (s 0) (t 0) * v t := by
    intro t
    rw [Qubit.onSite_apply, ite_eq_left_of_eq_true _ _
      (eq_true fun i hi => absurd (Subsingleton.elim i 0) hi)]
  simp only [mulVec, dotProduct, e]
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) F2).symm,
    show (Finset.univ : Finset F2) = {0, 1} from by decide, Finset.sum_pair (by decide)]
  rfl

/-- The word `H T H` (in time order) on one qubit. -/
def hth : List (RGate (Fin 1)) := [.had 0, .t 0, .had 0]

/-- The basis state `|0⟩`. -/
noncomputable def e0 : (Fin 1 → F2) → ℂ := fun u => if u = 0 then 1 else 0

theorem sum_norm_e0 : ∑ u, ‖e0 u‖ ^ 2 = 1 := by
  rw [Finset.sum_eq_single 0]
  · simp [e0]
  · intro u _ hu
    simp [e0, hu]
  · simp

/-- **Non-vacuity: the circuit of `H T H` gives the non-Clifford statistic**: on
`|0⟩ ⊗ |A⟩` the realized circuit (one injection) has outcome `0` with probability
`cos² (π / 8) = (2 + √2) / 4`, which no Clifford circuit on stabilizer inputs produces. -/
theorem hth_adaptLaw :
    (circ hth.get).adaptLaw (inp hth.get e0) (fun _ => 0) = (2 + Real.sqrt 2) / 4 := by
  rw [adaptLaw_circ, foldl_finRange_get]
  simp only [hth, List.foldl_cons, List.foldl_nil, RGate.mat, Clifford.hadamard, Clifford.rot,
    rot_eq_diagonal]
  rw [onSite_fin1_mulVec, onSite_diagonal_mulVec, onSite_diagonal_mulVec, onSite_fin1_mulVec,
    onSite_fin1_mulVec]
  have h00 : e0 (fun _ => 0) = 1 := by simp [e0]; rfl
  have h01 : e0 (fun _ => 1) = 0 := by
    simp only [e0, ite_eq_right_iff, one_ne_zero, imp_false]
    intro h
    exact absurd (congrFun h 0) (by decide)
  simp only [h00, h01, Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
    mul_zero, add_zero, mul_one]
  rw [rf_zero, rf_one]
  simp only [ZMod.val_zero, show ZMod.val (1 : F2) = 1 from rfl, mul_zero, pow_zero, mul_one]
  have hs : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  have key : ∀ E₁ E₂ : ℂ, ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (E₁ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) +
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (E₂ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2) * (E₁ + E₂) := by
    intro E₁ E₂
    linear_combination (E₁ + E₂) * hs
  have hcos : Complex.exp (((-(Real.pi / 8) : ℝ) : ℂ) * Complex.I) +
      Complex.exp (((Real.pi / 8 : ℝ) : ℂ) * Complex.I) =
        2 * ((Real.cos (Real.pi / 8) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    ring_nf
  rw [key, hcos, ← mul_assoc, show (1 / 2 : ℂ) * 2 = 1 by norm_num, one_mul, Complex.norm_real,
    Real.norm_eq_abs, sq_abs, Universality.cos_pi_div_eight_sq]

/-- The input of the example is a density matrix. -/
theorem isDensity_inp_hth : IsDensity (inp hth.get e0) := isDensity_inp _ _ sum_norm_e0

end Example

end MagicRealize
