/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.UnitaryModel
import FTQCLean.Clifford.HierarchyLevels

/-!
# Deferring the measurements of a level of the universal tower

Gottesman, Section 15.3.1 (p. 286-289). A level of the universal tower (`MTower.ILevel`) is a
Clifford circuit with preparations, measurements and waits whose gate (`I`, `H`, `S`, `S†`) is
chosen by a classical controller from the record. Its measurement-free form `MFU.mfOf` has one
more qubit per location, its cell. A measurement becomes a `CNOT` onto its cell (between two
Hadamard gates in the `X` basis); a preparation moves the old content of the qubit to its cell by
two `CNOT`s; a controlled wait becomes one multiplexed gate whose controls are the cells and whose
choice is the decoder of the level applied to the record held by the cells. No qubit is measured
or reset before the end.

The measurement-free circuit is compared with the level through the operators
`MFU.cqOf Ψ r`: the state of the qubits of the level on the event that the cells hold the record
`r`, the cells traced out.

## Main definitions

* `MFU.recOf`: the record held by the cells (the cells of the measurements).
* `MFU.selOf`: the single-qubit gate chosen by the flags of the level.
* `MFU.block`: the gates replacing one location; `MFU.mfOf`: the measurement-free circuit.
* `MFU.liftVec`: a state of the qubits of the level with all cells in `|0⟩`.
* `MFU.cqOf`: the state of the qubits of the level for a record held by the cells.

## Main statements

* `MFU.selOf_dec_congr`: the gate chosen at a location depends only on the record of the
  locations of smaller rank.
* `MFU.cqOf_block`: the gates replacing one location act on `cqOf` as the Kraus operators of the
  location, with a Pauli fault of the location that vanishes if the faults of its gates do.
-/

open Matrix Finset

namespace MFU

open CSSTower HTower STower ATower MTower

section Gen

variable {Q L : Type} [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L]

/-- A sum over the bit strings of `Q ⊕ L` is a double sum over their two parts. -/
theorem sum_sumElim (g : (Q ⊕ L → F2) → ℂ) : ∑ u, g u = ∑ a, ∑ c, g (Sum.elim a c) := by
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow Q L F2) _ _ fun u => by
    simp [Equiv.sumArrowEquivProdArrow]

/-- The operator on `Q ⊕ L` that leaves the part on `L` unchanged and acts on the part on `Q`
by `M c` when the part on `L` is `c`. -/
def liftF (M : (L → F2) → Matrix (Q → F2) (Q → F2) ℂ) : Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ :=
  Matrix.of fun u v => if (fun l => u (Sum.inr l)) = (fun l => v (Sum.inr l)) then
    M (fun l => u (Sum.inr l)) (fun q => u (Sum.inl q)) (fun q => v (Sum.inl q)) else 0

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
/-- The entries of `liftF M`. -/
theorem liftF_apply (M : (L → F2) → Matrix (Q → F2) (Q → F2) ℂ) (a a' : Q → F2)
    (c c' : L → F2) :
    liftF M (Sum.elim a c) (Sum.elim a' c') = if c = c' then M c a a' else 0 := rfl

/-- The vector `liftF M Ψ` at `(a, c)` is `M c` applied to the slice of `Ψ` at `c`. -/
theorem liftF_mulVec (M : (L → F2) → Matrix (Q → F2) (Q → F2) ℂ) (Ψ : (Q ⊕ L → F2) → ℂ)
    (a : Q → F2) (c : L → F2) :
    (liftF M *ᵥ Ψ) (Sum.elim a c) = (M c *ᵥ fun a' => Ψ (Sum.elim a' c)) a := by
  simp only [mulVec, dotProduct, sum_sumElim, liftF_apply, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- A Pauli operator `X^a Z^b` applied to a vector: a shift by `a` and the sign of `b`. -/
theorem mulVec_pmat (a b : Q → F2) (φ : (Q → F2) → ℂ) (u : Q → F2) :
    (pmat a b *ᵥ φ) u = sg (b ⬝ᵥ (u + a)) * φ (u + a) := by
  simp only [mulVec, dotProduct, pmat_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (u + a)]
  · rw [ite_eq_left (by rw [add_assoc, F2.vec_add_self, add_zero])]
  · intro v _ hv
    rw [ite_eq_right]
    intro h
    exact hv (by rw [h, add_assoc, F2.vec_add_self, add_zero])
  · simp

/-- A `CNOT` applied to a vector permutes its arguments by the bit map of the `CNOT`. -/
theorem mulVec_cnot {c t : Q} (h : c ≠ t) (φ : (Q → F2) → ℂ) (u : Q → F2) :
    (Clifford.cnot c t *ᵥ φ) u = φ (cmap c t u) := by
  simp only [mulVec, dotProduct, Clifford.cnot, of_apply, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_eq_single (cmap c t u)]
  · rw [ite_eq_left (by rw [← cmap, cmap_cmap h])]
  · intro v _ hv
    rw [ite_eq_right]
    intro he
    exact hv (by rw [show u = cmap c t v from he, cmap_cmap h])
  · simp

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
/-- Addition of bit strings on `Q ⊕ L` is addition of the two parts. -/
theorem elim_add (a a' : Q → F2) (c c' : L → F2) :
    Sum.elim a c + Sum.elim a' c' = Sum.elim (a + a') (c + c') := by
  funext i; cases i <;> rfl

omit [DecidableEq Q] [DecidableEq L] in
/-- The dot product with a bit string on `Q ⊕ L` splits over its two parts. -/
theorem dot_elim (z : Q ⊕ L → F2) (a : Q → F2) (c : L → F2) :
    z ⬝ᵥ Sum.elim a c = (fun q => z (Sum.inl q)) ⬝ᵥ a + (fun l => z (Sum.inr l)) ⬝ᵥ c := by
  simp [dotProduct, Fintype.sum_sum_type]

/-- Conjugation of the rank-one operator `φ φ†` by `M` is the rank-one operator of `M φ`. -/
theorem conj_vecMulVec' (M : Matrix (Q → F2) (Q → F2) ℂ) (φ : (Q → F2) → ℂ) :
    M * vecMulVec φ (star φ) * Mᴴ = vecMulVec (M *ᵥ φ) (star (M *ᵥ φ)) := by
  rw [mul_vecMulVec, vecMulVec_mul, star_mulVec]

omit [Fintype Q] [DecidableEq Q] in
/-- A sign of a vector cancels in its rank-one operator. -/
theorem vecMulVec_sg_smul (s : F2) (φ : (Q → F2) → ℂ) :
    vecMulVec (sg s • φ) (star (sg s • φ)) = vecMulVec φ (star φ) := by
  ext a b
  simp only [vecMulVec_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, star_mul', star_sg]
  rw [show sg s * φ a * (sg s * star (φ b)) = (sg s * sg s) * (φ a * star (φ b)) by ring,
    sg_mul_self, one_mul]

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
/-- Two bit strings on `Q ⊕ L` are equal exactly when both parts are. -/
theorem elim_eq_elim {a a' : Q → F2} {c c' : L → F2} :
    Sum.elim a c = Sum.elim a' c' ↔ a = a' ∧ c = c' :=
  ⟨fun h => ⟨funext fun q => congrFun h (Sum.inl q), funext fun l => congrFun h (Sum.inr l)⟩,
    fun h => by rw [h.1, h.2]⟩

omit [Fintype Q] [DecidableEq Q] [Fintype L] [DecidableEq L] in
/-- Matrices on `Q ⊕ L` are equal when their entries at all pairs of split strings are. -/
theorem matrix_ext_elim {M N : Matrix (Q ⊕ L → F2) (Q ⊕ L → F2) ℂ}
    (h : ∀ a c a' c', M (Sum.elim a c) (Sum.elim a' c') = N (Sum.elim a c) (Sum.elim a' c')) :
    M = N := by
  ext u v
  rw [← Sum.elim_comp_inl_inr u, ← Sum.elim_comp_inl_inr v]
  exact h _ _ _ _

/-- The entries of an operator on one qubit: those of the qubit operator when the strings
agree elsewhere, zero otherwise. -/
theorem onSite_apply' {ι : Type} [Fintype ι] [DecidableEq ι] (j : ι) (K : Matrix F2 F2 ℂ)
    (t s : ι → F2) :
    Qubit.onSite j K t s = if ∀ i ≠ j, t i = s i then K (t j) (s j) else 0 := by
  unfold Qubit.onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]

/-- An operator on a qubit of `Q` acts on `Q ⊕ L` without touching the part on `L`. -/
theorem onSite_inl (q : Q) (K : Matrix F2 F2 ℂ) :
    (Qubit.onSite (Sum.inl q) K : Matrix (Q ⊕ L → F2) _ ℂ) =
      liftF fun _ => Qubit.onSite q K := by
  refine matrix_ext_elim fun a c a' c' => ?_
  rw [onSite_apply', liftF_apply, onSite_apply']
  simp only [Sum.elim_inl]
  by_cases hc : c = c'
  · subst hc
    rw [ite_eq_left rfl]
    congr 1
    exact propext ⟨fun h i hi => h (Sum.inl i) (by simpa using hi), fun h i hi => by
      cases i with
      | inl i => exact h i (by simpa using hi)
      | inr l => rfl⟩
  · rw [ite_eq_right hc, ite_eq_right]
    intro h
    exact hc (funext fun l => h (Sum.inr l) (by simp))

omit [DecidableEq Q] [DecidableEq L] in
/-- The identity is the lift of the identity. -/
theorem liftF_one : (liftF fun _ => (1 : Matrix (Q → F2) (Q → F2) ℂ)) =
    (1 : Matrix (Q ⊕ L → F2) _ ℂ) := by
  refine matrix_ext_elim fun a c a' c' => ?_
  rw [liftF_apply, Matrix.one_apply, Matrix.one_apply]
  simp only [elim_eq_elim]
  by_cases hc : c = c' <;> by_cases ha : a = a' <;> simp [ha, hc]

omit [Fintype Q] [DecidableEq Q] [DecidableEq L] in
/-- The adjoint of the lift of a constant operator is the lift of its adjoint. -/
theorem liftF_conjTranspose (M : Matrix (Q → F2) (Q → F2) ℂ) :
    (liftF fun _ : L → F2 => M)ᴴ = liftF fun _ => Mᴴ := by
  refine matrix_ext_elim fun a c a' c' => ?_
  rw [conjTranspose_apply, liftF_apply, liftF_apply, conjTranspose_apply]
  by_cases hc : c = c'
  · rw [ite_eq_left hc, ite_eq_left hc.symm]
  · rw [ite_eq_right hc, ite_eq_right (Ne.symm hc), star_zero]

/-- A Pauli operator supported on `Q` is the lift of its part on `Q`. -/
theorem pmat_inl (x z : Q → F2) :
    (pmat (Sum.elim x 0) (Sum.elim z 0) : Matrix (Q ⊕ L → F2) _ ℂ) =
      liftF fun _ => pmat x z := by
  refine matrix_ext_elim fun a c a' c' => ?_
  rw [pmat_apply, liftF_apply, pmat_apply, ← Sum.elim_add_add, add_zero]
  simp only [elim_eq_elim]
  by_cases hc : c = c'
  · subst hc
    simp [dotProduct, Fintype.sum_sum_type]
  · simp [hc]

/-- A `CNOT` between two qubits of `Q` is the lift of the `CNOT` on `Q`. -/
theorem cnot_inl (a c : Q) :
    (Clifford.cnot (Sum.inl a) (Sum.inl c) : Matrix (Q ⊕ L → F2) _ ℂ) =
      liftF fun _ => Clifford.cnot a c := by
  refine matrix_ext_elim fun x y x' y' => ?_
  simp only [liftF_apply, Clifford.cnot, of_apply, Sum.elim_inl, ← Sum.elim_update_left,
    elim_eq_elim]
  by_cases hc : y = y' <;> simp [hc]

/-- A single-qubit gate on a qubit of `Q` is the lift of the gate on `Q`. -/
theorem G1_mat_inl (g : G1) (q : Q) :
    (g.mat (Sum.inl q) : Matrix (Q ⊕ L → F2) _ ℂ) = liftF fun _ => g.mat q := by
  cases g with
  | id => exact liftF_one.symm
  | x =>
    simp only [G1.mat]
    rw [← Sum.elim_single_zero, ← Sum.elim_zero_zero, pmat_inl]
  | z =>
    simp only [G1.mat]
    rw [← Sum.elim_single_zero, ← Sum.elim_zero_zero, pmat_inl]
  | h => exact onSite_inl q _
  | s => exact onSite_inl q _
  | sdg =>
    simp only [G1.mat, Clifford.phaseGate, Clifford.rot]
    rw [onSite_inl, liftF_conjTranspose]

/-- The projection onto the outcome `o` of `Z` on the qubit `q` keeps the strings with bit
`o` at `q`. -/
theorem measProj_Z_mulVec (q : Q) (o : F2) (ψ : (Q → F2) → ℂ) (s : Q → F2) :
    (Pauli.measProj (Pauli.Z q) o *ᵥ ψ) s = if s q = o then ψ s else 0 := by
  rw [measProj_Z]
  simp only [mulVec, dotProduct, Matrix.smul_apply, Matrix.add_apply, pmat_apply, smul_eq_mul]
  rw [Finset.sum_eq_single s (fun x _ hx => by simp [one_apply_ne' hx, Ne.symm hx])
    (fun h => absurd (mem_univ s) h)]
  simp only [one_apply_eq, add_zero, ite_true]
  have : ∑ i, (Pi.single q (1 : F2) : Q → F2) i * s i = s q := by simp [Pi.single_apply]
  rw [this]
  generalize s q = a
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one o with rfl | rfl <;>
    simp <;> norm_num

/-- Moving a Pauli operator through a `CNOT`: `X` spreads from the control to the target
and `Z` from the target to the control, with no sign. -/
theorem cnot_mulVec_pmat {V : Type} [Fintype V] [DecidableEq V] {c t : V} (h : c ≠ t)
    (x z : V → F2) (φ : (V → F2) → ℂ) :
    Clifford.cnot c t *ᵥ (pmat x z *ᵥ φ) =
      pmat (cmap c t x) (Function.update z c (z c + z t)) *ᵥ (Clifford.cnot c t *ᵥ φ) := by
  funext u
  rw [mulVec_cnot h, mulVec_pmat, mulVec_pmat, mulVec_cnot h, ← dot_cmap, cmap_add, cmap_cmap h]


end Gen

section Single

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The product of two Pauli operators `X^a Z^b X^a' Z^b'` is `X^(a + a') Z^(b + b')` up to the
sign `(-1)^(b · a')`. -/
theorem pmat_mul_pmat (a b a' b' : Q → F2) :
    pmat a b * pmat a' b' = sg (b ⬝ᵥ a') • pmat (a + a') (b + b') := by
  ext u v
  rw [pmat_mul_apply, pmat_apply, Matrix.smul_apply, pmat_apply, smul_eq_mul]
  by_cases h : u + a = v + a'
  · have h' : u = v + (a + a') := by
      calc u = u + a + a := by rw [add_assoc, F2.vec_add_self, add_zero]
        _ = v + (a + a') := by rw [h]; abel
    rw [ite_eq_left h, ite_eq_left h', h, ← sg_add, ← sg_add]
    congr 1
    simp only [dotProduct_add, add_dotProduct]
    abel
  · have h' : ¬ u = v + (a + a') := fun h' => h (by
      rw [h', add_comm a a', ← add_assoc, add_assoc (v + a'), F2.vec_add_self, add_zero])
    rw [ite_eq_right h, ite_eq_right h']
    simp

/-- The Pauli operator with no flips is the identity. -/
theorem pmat_zero_zero' : pmat (0 : Q → F2) 0 = 1 := by
  rw [pmat]
  exact map_one _

/-- A `Z` on the qubit `q` is absorbed by a projection onto an eigenspace of `Z` on `q`, with
its eigenvalue. -/
theorem Z_mul_measProjZ (q : Q) (β : F2) :
    pmat 0 (Pi.single q 1) * Pauli.measProj (Pauli.Z q) β =
      sg β • Pauli.measProj (Pauli.Z q) β := by
  have hZ := pmatZ_mul_self q
  rw [measProj_Z, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, hZ]
  rcases F2.eq_zero_or_eq_one β with rfl | rfl <;> simp only [sg_zero, sg_one] <;> module

/-- A projection onto an eigenspace of `Z` on the qubit `q` absorbs a `Z` on `q`, with its
eigenvalue. -/
theorem measProjZ_mul_Z (q : Q) (β : F2) :
    Pauli.measProj (Pauli.Z q) β * pmat 0 (Pi.single q 1) =
      sg β • Pauli.measProj (Pauli.Z q) β := by
  have hZ := pmatZ_mul_self q
  rw [measProj_Z, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, hZ]
  rcases F2.eq_zero_or_eq_one β with rfl | rfl <;> simp only [sg_zero, sg_one] <;> module

/-- Moving a Pauli operator on the qubit `q` through a projection onto an eigenspace of `Z`
on `q`: its `X` part flips the outcome. -/
theorem measProjZ_mul_pmat_single (q : Q) (β x z : F2) :
    Pauli.measProj (Pauli.Z q) β * pmat (Pi.single q x) (Pi.single q z) =
      pmat (Pi.single q x) (Pi.single q z) * Pauli.measProj (Pauli.Z q) (β + x) := by
  have hc : pmat 0 (Pi.single q 1) * pmat (Pi.single q x) (Pi.single q z) =
      sg x • (pmat (Pi.single q x) (Pi.single q z) * pmat 0 (Pi.single q 1)) := by
    rw [pmat_mul_pmat, pmat_mul_pmat, smul_smul, zero_add, add_zero, add_comm (Pi.single q 1)]
    simp
  rw [measProj_Z, measProj_Z, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul,
    hc, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, sg_add]
  rw [smul_smul, mul_comm (sg β)]

/-- Moving a Pauli operator through the Hadamard gate on `q` exchanges its `X` and `Z` parts
at `q`, with the sign of `Y`. -/
theorem hadamard_mul_pmat (q : Q) (a b : Q → F2) :
    Clifford.hadamard q * pmat a b = sg (a q * b q) •
      (pmat (Function.update a q (b q)) (Function.update b q (a q)) * Clifford.hadamard q) := by
  rw [pmat, Clifford.hadamard_mul_toMatrix, PauliAut.hadamard_apply, ← Matrix.smul_mul]
  congr 1
  exact toMatrix_signed (a q * b q) _ _

/-- Moving a Pauli operator on the qubit `q` through the Hadamard gate on `q`. -/
theorem hadamard_mul_pmat_single (q : Q) (x z : F2) :
    Clifford.hadamard q * pmat (Pi.single q x) (Pi.single q z) =
      sg (x * z) • (pmat (Pi.single q z) (Pi.single q x) * Clifford.hadamard q) := by
  rw [hadamard_mul_pmat]
  simp [Pi.single, Function.update_idem]

/-- The Hadamard gate conjugates the projections of `Z` on `q` into those of `X`. -/
theorem hadamard_conj_measProjZ (q : Q) (β : F2) :
    Clifford.hadamard q * Pauli.measProj (Pauli.Z q) β * Clifford.hadamard q =
      Pauli.measProj (Pauli.X q) β := by
  have hZ : Clifford.hadamard q * pmat 0 (Pi.single q 1) * Clifford.hadamard q =
      pmat (Pi.single q 1) 0 := by
    have h := hadamard_mul_pmat_single q 0 1
    rw [Pi.single_zero] at h
    rw [h, zero_mul, sg_zero, one_smul, Matrix.mul_assoc,
      Clifford.hadamard_mul_self, Matrix.mul_one]
  rw [measProj_Z, measProj_X, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
    Matrix.mul_one, Clifford.hadamard_mul_self, Matrix.mul_smul, Matrix.smul_mul, hZ]

omit [Fintype Q] in
/-- For strings agreeing away from `q`, one is the other plus `t` at `q` exactly when this
holds at `q`. -/
theorem eq_add_single_iff_of_agree {q : Q} {u v : Q → F2} (h : ∀ i ≠ q, u i = v i) (t : F2) :
    u = v + Pi.single q t ↔ u q = v q + t := by
  constructor
  · rintro rfl; simp
  · intro hq
    funext i
    by_cases hi : i = q
    · subst hi; simp [hq]
    · simp [h i hi, hi]

/-- The Hadamard gate on `q` is `(X + Z) / √2` on `q`. -/
theorem hadamard_eq_smul (q : Q) : Clifford.hadamard q =
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ • (pmat (Pi.single q 1) 0 + pmat 0 (Pi.single q 1)) := by
  ext u v
  rw [Clifford.hadamard, onSite_apply', Matrix.smul_apply, Matrix.add_apply, pmat_apply,
    pmat_apply, smul_eq_mul]
  by_cases hag : ∀ i ≠ q, u i = v i
  · have h0 := eq_add_single_iff_of_agree hag 0
    have h1 := eq_add_single_iff_of_agree hag 1
    rw [Pi.single_zero, add_zero, add_zero] at h0
    rw [ite_eq_left hag, single_dotProduct, one_mul, zero_dotProduct]
    rw [if_congr h1 rfl rfl, add_zero, if_congr h0 rfl rfl]
    simp only [Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
    rcases F2.eq_zero_or_eq_one (u q) with hu | hu <;>
      rcases F2.eq_zero_or_eq_one (v q) with hv | hv <;>
      simp [hu, hv, show (1 : F2).val = 1 from rfl, show (1 : F2) + 1 = 0 from rfl]
  · rw [ite_eq_right hag, ite_eq_right, ite_eq_right, add_zero, mul_zero]
    · rintro rfl; exact hag fun i _ => by simp
    · rintro rfl; exact hag fun i hi => by simp [hi]

/-- A sign of an operator cancels in the conjugation by it. -/
theorem conj_sg_smul (s : F2) (K σ : Matrix (Q → F2) (Q → F2) ℂ) :
    (sg s • K) * σ * (sg s • K)ᴴ = K * σ * Kᴴ := by
  rw [conjTranspose_smul, star_sg, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    sg_mul_self, one_smul]

/-- The ideal Kraus operators of a preparation of `|0⟩`: measure `Z` and flip back. -/
theorem baseKraus_prep_false (q : Q) (m : Bool) :
    baseKraus false (.prep q) m =
      pmat (Pi.single q (bf m)) 0 * Pauli.measProj (Pauli.Z q) (bf m) := by
  simp [baseKraus, toF_single]

/-- The ideal Kraus operators of a preparation of `|+⟩`: measure `X` and flip back. -/
theorem baseKraus_prep_true (q : Q) (m : Bool) :
    baseKraus true (.prep q) m =
      pmat 0 (Pi.single q (bf m)) * Pauli.measProj (Pauli.X q) (bf m) := by
  simp [baseKraus, toF_single]

/-- An `X` before the reset to `|0⟩` exchanges its two Kraus operators. -/
theorem reset_mul_X (q : Q) (t : F2) :
    pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t * pmat (Pi.single q 1) 0 =
      pmat (Pi.single q (t + 1)) 0 * Pauli.measProj (Pauli.Z q) (t + 1) := by
  have h := measProjZ_mul_pmat_single q t 1 0
  rw [Pi.single_zero] at h
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, pmat_mul_pmat, zero_dotProduct, sg_zero, one_smul,
    add_zero, ← Pi.single_add]

/-- A `Z` before the reset to `|0⟩` changes its Kraus operators by a sign. -/
theorem reset_mul_Z (q : Q) (t : F2) :
    pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t * pmat 0 (Pi.single q 1) =
      sg t • (pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t) := by
  rw [Matrix.mul_assoc, measProjZ_mul_Z, Matrix.mul_smul]

/-- A `Z` after the reset to `|0⟩` does nothing. -/
theorem Z_mul_reset (q : Q) (z t : F2) :
    pmat 0 (Pi.single q z) * (pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t) =
      pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t := by
  rcases F2.eq_zero_or_eq_one z with rfl | rfl
  · rw [Pi.single_zero, pmat_zero_zero', Matrix.one_mul]
  · have hc : pmat 0 (Pi.single q 1) * pmat (Pi.single q t) 0 =
        sg t • (pmat (Pi.single q t) 0 * pmat 0 (Pi.single q 1)) := by
      rw [pmat_mul_pmat, pmat_mul_pmat, zero_add, add_zero, zero_add, add_zero,
        zero_dotProduct, sg_zero, one_smul, single_dotProduct, Pi.single_eq_same, one_mul]
    rw [← Matrix.mul_assoc, hc, Matrix.smul_mul, Matrix.mul_assoc, Z_mul_measProjZ,
      Matrix.mul_smul, smul_smul, sg_mul_self, one_smul]

/-- The Hadamard gate conjugates the Kraus operators of the reset to `|0⟩` into those of the
reset to `|+⟩`. -/
theorem hadamard_conj_reset (q : Q) (t : F2) :
    Clifford.hadamard q * (pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t) *
        Clifford.hadamard q = pmat 0 (Pi.single q t) * Pauli.measProj (Pauli.X q) t := by
  have h := hadamard_mul_pmat_single q t 0
  rw [Pi.single_zero, mul_zero, sg_zero, one_smul] at h
  rw [← Matrix.mul_assoc, h, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc _ _
    (Clifford.hadamard q), hadamard_conj_measProjZ]

/-- The product of `1 / √2` with its conjugate is `1 / 2`. -/
theorem inv_sqrt_two_mul_self' :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv, ← Complex.ofReal_mul,
    Real.mul_self_sqrt (by norm_num)]
  norm_num

/-- The reset to `|0⟩` forgets a Hadamard gate applied before it. -/
theorem sum_reset_hadamard (q : Q) (τ : Matrix (Q → F2) (Q → F2) ℂ) :
    ∑ m : Bool, baseKraus false (.prep q) m * (Clifford.hadamard q * τ * Clifford.hadamard q) *
        (baseKraus false (.prep q) m)ᴴ =
      ∑ m : Bool, baseKraus false (.prep q) m * τ * (baseKraus false (.prep q) m)ᴴ := by
  set c : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
  set B : F2 → Matrix (Q → F2) (Q → F2) ℂ := fun t =>
    pmat (Pi.single q t) 0 * Pauli.measProj (Pauli.Z q) t with hB
  have hD : ∀ t, B t * Clifford.hadamard q = c • (B (t + 1) + sg t • B t) := by
    intro t
    rw [hadamard_eq_smul, Matrix.mul_smul, Matrix.mul_add, hB, reset_mul_X, reset_mul_Z]
  have hconj : ∀ t, B t * (Clifford.hadamard q * τ * Clifford.hadamard q) * (B t)ᴴ =
      (c * star c) • ((B (t + 1) + sg t • B t) * τ * (B (t + 1) + sg t • B t)ᴴ) := by
    intro t
    have hH : (B t * Clifford.hadamard q)ᴴ = Clifford.hadamard q * (B t)ᴴ := by
      rw [conjTranspose_mul, Clifford.hadamard_conjTranspose]
    rw [show B t * (Clifford.hadamard q * τ * Clifford.hadamard q) * (B t)ᴴ =
        (B t * Clifford.hadamard q) * τ * (B t * Clifford.hadamard q)ᴴ by
      rw [hH]; simp only [Matrix.mul_assoc], hD, conjTranspose_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_comm (star c)]
  simp only [baseKraus_prep_false]
  change ∑ m : Bool, B (bf m) * _ * (B (bf m))ᴴ = ∑ m : Bool, B (bf m) * τ * (B (bf m))ᴴ
  have hc : c * star c = 2⁻¹ := inv_sqrt_two_mul_self'
  simp only [hconj, hc, Fintype.sum_bool, bf_true, bf_false, sg_zero, sg_one,
    zero_add, show (1 : F2) + 1 = 0 from rfl, conjTranspose_add, conjTranspose_smul, one_smul,
    Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul, star_neg, star_one]
  module


/-- A measurement of `X` made as `H`, a measurement of `Z`, `H`, with Pauli faults between
the three steps, is up to a sign a measurement of `X` followed by one Pauli fault, the outcome
flipped by the first `X` fault. -/
theorem measX_kraus (q : Q) (x0 z0 x1 z1 x2 z2 β : F2) : ∃ s : F2,
    pmat (Pi.single q x2) (Pi.single q z2) * (Clifford.hadamard q *
      (pmat (Pi.single q x1) (Pi.single q z1) * (Pauli.measProj (Pauli.Z q) β *
        (pmat (Pi.single q x0) (Pi.single q z0) * Clifford.hadamard q)))) =
      sg s • (pmat (Pi.single q (x2 + z1 + z0)) (Pi.single q (z2 + x1 + x0)) *
        Pauli.measProj (Pauli.X q) (β + x0)) := by
  set H := Clifford.hadamard q
  have hHH : H * H = 1 := Clifford.hadamard_mul_self q
  have e1 := measProjZ_mul_pmat_single q β x0 z0
  have e2 : pmat (Pi.single q x1) (Pi.single q z1) * pmat (Pi.single q x0) (Pi.single q z0) =
      sg (z1 * x0) • pmat (Pi.single q (x1 + x0)) (Pi.single q (z1 + z0)) := by
    rw [pmat_mul_pmat, ← Pi.single_add, ← Pi.single_add]
    simp
  have e3 : H * pmat (Pi.single q (x1 + x0)) (Pi.single q (z1 + z0)) * H =
      sg ((x1 + x0) * (z1 + z0)) • pmat (Pi.single q (z1 + z0)) (Pi.single q (x1 + x0)) := by
    rw [hadamard_mul_pmat_single, Matrix.smul_mul, Matrix.mul_assoc, hHH, Matrix.mul_one]
  have e4 := hadamard_conj_measProjZ q (β + x0)
  have e5 : pmat (Pi.single q x2) (Pi.single q z2) *
      pmat (Pi.single q (z1 + z0)) (Pi.single q (x1 + x0)) =
      sg (z2 * (z1 + z0)) • pmat (Pi.single q (x2 + z1 + z0)) (Pi.single q (z2 + x1 + x0)) := by
    rw [pmat_mul_pmat, ← Pi.single_add, ← Pi.single_add, add_assoc, add_assoc]
    simp
  refine ⟨z1 * x0 + (x1 + x0) * (z1 + z0) + z2 * (z1 + z0), ?_⟩
  have hHY : ∀ Y : Matrix (Q → F2) (Q → F2) ℂ, H * (H * Y) = Y := fun Y => by
    rw [← Matrix.mul_assoc, hHH, Matrix.one_mul]
  calc pmat (Pi.single q x2) (Pi.single q z2) * (H *
        (pmat (Pi.single q x1) (Pi.single q z1) * (Pauli.measProj (Pauli.Z q) β *
          (pmat (Pi.single q x0) (Pi.single q z0) * H))))
      = pmat (Pi.single q x2) (Pi.single q z2) * (H * (pmat (Pi.single q x1) (Pi.single q z1) *
          pmat (Pi.single q x0) (Pi.single q z0)) * H) *
          (H * Pauli.measProj (Pauli.Z q) (β + x0) * H) := by
        rw [← Matrix.mul_assoc (Pauli.measProj _ _), e1]
        simp only [Matrix.mul_assoc, hHY]
    _ = _ := by
        rw [e2, e4, Matrix.mul_smul, Matrix.smul_mul, e3, Matrix.mul_smul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.smul_mul, e5, Matrix.smul_mul, smul_smul, smul_smul, sg_add,
          sg_add]

/-- Conjugating a sum of conjugations by `M` is the sum of the conjugations by the products. -/
theorem conj_sum (M : Matrix (Q → F2) (Q → F2) ℂ) (N : Bool → Matrix (Q → F2) (Q → F2) ℂ)
    (σ : Matrix (Q → F2) (Q → F2) ℂ) :
    M * (∑ m, N m * σ * (N m)ᴴ) * Mᴴ = ∑ m, M * N m * σ * (M * N m)ᴴ := by
  rw [Finset.mul_sum, Finset.sum_mul]
  exact Finset.sum_congr rfl fun m _ => by rw [CSSTower.conj_mul, Matrix.mul_assoc]

/-- A reset to `|0⟩` followed by a Pauli fault, a Hadamard gate and a second Pauli fault acts
as a reset to `|+⟩` followed by one Pauli fault. -/
theorem prep_hadamard_kraus (q : Q) (x2 z2 a b : F2) (σ : Matrix (Q → F2) (Q → F2) ℂ) :
    pmat (Pi.single q x2) (Pi.single q z2) * (Clifford.hadamard q *
      (pmat (Pi.single q a) (Pi.single q b) *
        (∑ m, baseKraus false (.prep q) m * σ * (baseKraus false (.prep q) m)ᴴ) *
        (pmat (Pi.single q a) (Pi.single q b))ᴴ) * (Clifford.hadamard q)ᴴ) *
      (pmat (Pi.single q x2) (Pi.single q z2))ᴴ =
    ∑ m, pmat (Pi.single q x2) (Pi.single q (z2 + a)) * baseKraus true (.prep q) m * σ *
      (pmat (Pi.single q x2) (Pi.single q (z2 + a)) * baseKraus true (.prep q) m)ᴴ := by
  set H := Clifford.hadamard q with hHd
  set B : Bool → Matrix (Q → F2) (Q → F2) ℂ := fun m => baseKraus false (.prep q) m with hB
  have hHh : Hᴴ = H := Clifford.hadamard_conjTranspose q
  set C := pmat (Pi.single q x2) (Pi.single q z2) * pmat 0 (Pi.single q a) * H with hC
  have hZB : ∀ m, pmat (Pi.single q a) (Pi.single q b) * B m = pmat (Pi.single q a) 0 * B m := by
    intro m
    have h := pmat_mul_pmat (Pi.single q a) 0 0 (Pi.single q b)
    rw [zero_dotProduct, sg_zero, one_smul, add_zero, zero_add] at h
    rw [← h, Matrix.mul_assoc, hB]
    simp only [baseKraus_prep_false]
    rw [Z_mul_reset]
  have hHX : H * pmat (Pi.single q a) 0 = pmat 0 (Pi.single q a) * H := by
    have h := hadamard_mul_pmat_single q a 0
    rw [Pi.single_zero, mul_zero, sg_zero, one_smul] at h
    exact h
  have hP2 : pmat (Pi.single q x2) (Pi.single q (z2 + a)) =
      pmat (Pi.single q x2) (Pi.single q z2) * pmat 0 (Pi.single q a) := by
    rw [pmat_mul_pmat, dotProduct_zero, sg_zero, one_smul, add_zero, Pi.single_add]
  have hK : ∀ m, baseKraus true (.prep q) m = H * B m * H := by
    intro m
    rw [hB]
    simp only [baseKraus_prep_true, baseKraus_prep_false]
    rw [hadamard_conj_reset]
  have hL : ∀ m, pmat (Pi.single q x2) (Pi.single q z2) * (H * (pmat (Pi.single q a)
      (Pi.single q b) * B m)) = C * B m := by
    intro m
    rw [hZB, ← Matrix.mul_assoc H, hHX, hC]
    simp only [Matrix.mul_assoc]
  change pmat (Pi.single q x2) (Pi.single q z2) * (H * (pmat (Pi.single q a) (Pi.single q b) *
    (∑ m, B m * σ * (B m)ᴴ) * (pmat (Pi.single q a) (Pi.single q b))ᴴ) * Hᴴ) *
      (pmat (Pi.single q x2) (Pi.single q z2))ᴴ = _
  rw [conj_sum, conj_sum, conj_sum]
  simp only [hL]
  have hR : ∀ m, pmat (Pi.single q x2) (Pi.single q (z2 + a)) * baseKraus true (.prep q) m * σ *
      (pmat (Pi.single q x2) (Pi.single q (z2 + a)) * baseKraus true (.prep q) m)ᴴ =
      C * B m * (H * σ * H) * (C * B m)ᴴ := by
    intro m
    rw [hP2, hK, hC]
    simp only [conjTranspose_mul, hHh, Matrix.mul_assoc]
  have hs : ∑ m, B m * (H * σ * H) * (B m)ᴴ = ∑ m, B m * σ * (B m)ᴴ := sum_reset_hadamard q σ
  rw [Finset.sum_congr rfl fun m _ => hR m, ← conj_sum, ← conj_sum, hs]


end Single

variable {Out : Type} {A : FCircuit Out} (lv : ILevel A)

/-- Whether the location `l` of the level is a measurement. -/
def isMeasAt (l : lv.B.L) : Bool :=
  lv.B.prog.any fun x => decide (x.1 = l) && isMeas x.2

/-- **The record held by the cells**: the bit of the cell of every measurement; `0` at the other
locations, whose cells are not read. -/
def recOf (u : lv.B.Q ⊕ lv.B.L → F2) : lv.B.L → Bool :=
  fun l => isMeasAt lv l && decide (u (Sum.inr l) = 1)

/-- **The gate of a wait location** on the logical record `κ`: `S` or `S†` if the phase flag is
set, else `H` if the Hadamard flag is set, else the identity. -/
def selOf (κ : A.C.L → Bool) (l : lv.B.L) : G1 :=
  if lv.phK κ l then (if lv.B.dg l then .sdg else .s) else if lv.hadK κ l then .h else .id

/-- The cells, as a set of qubits of the measurement-free circuit. -/
def cells : Finset (lv.B.Q ⊕ lv.B.L) := Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩

/-- The record held by the cells depends only on the cells. -/
theorem recOf_congr {u v : lv.B.Q ⊕ lv.B.L → F2} (h : ∀ q ∈ cells lv, u q = v q) :
    recOf lv u = recOf lv v := by
  funext l
  have := h (Sum.inr l) (by simp [cells])
  simp [recOf, this]

/-- **The controlled wait**: the gate chosen by the decoder of the level on the record held by
the cells, on the qubit `q`. -/
noncomputable def waitGate (l : lv.B.L) (q : lv.B.Q) : Gate (lv.B.Q ⊕ lv.B.L) :=
  .mux (cells lv) (fun u => selOf lv (lv.dec (recOf lv u)) l) (Sum.inl q)
    (fun _ _ h => by rw [recOf_congr lv h]) (by simp [cells])

/-- **The gates replacing the location `l`**, labelled `(l, 0)`, `(l, 1)`, `(l, 2)`:
a preparation moves the content of `q` to the cell of `l` (then `H` for `|+⟩`); a `CNOT` is a
`CNOT` (reversed in the `X` basis); a measurement copies `q` to the cell of `l` (between two
Hadamard gates in the `X` basis); a wait is the controlled wait. -/
noncomputable def block (l : lv.B.L) :
    Op lv.B.Q → List ((lv.B.L × Fin 3) × Gate (lv.B.Q ⊕ lv.B.L))
  | .prep q =>
    [((l, 0), .cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr),
      ((l, 1), .cx (Sum.inr l) (Sum.inl q) Sum.inr_ne_inl)] ++
      if lv.B.basis l then [((l, 2), .u1 .h (Sum.inl q))] else []
  | .cnot a c hac =>
    [((l, 0), if lv.B.basis l then .cx (Sum.inl c) (Sum.inl a) (by simpa using hac.symm)
      else .cx (Sum.inl a) (Sum.inl c) (by simpa using hac))]
  | .meas q =>
    if lv.B.basis l then
      [((l, 0), .u1 .h (Sum.inl q)), ((l, 1), .cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr),
        ((l, 2), .u1 .h (Sum.inl q))]
    else [((l, 0), .cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr)]
  | .wait q => [((l, 0), waitGate lv l q)]

/-- **The measurement-free form of a level**: the qubits of the level and one cell per location,
the blocks of the locations in order, the magic qubits `mg`, and as readout the logical readout
of the decoded record held by the cells. -/
noncomputable def mfOf (mg : Finset lv.B.Q) : Circuit Out where
  Q := lv.B.Q ⊕ lv.B.L
  L := lv.B.L × Fin 3
  prog := lv.B.prog.flatMap fun x => block lv x.1 x.2
  magic := mg.map ⟨Sum.inl, Sum.inl_injective⟩
  readout u := A.C.readout (lv.dec (recOf lv u))

/-- The state `ψ` of the qubits of the level, with all cells in `|0⟩`. -/
def liftVec (ψ : (lv.B.Q → F2) → ℂ) (u : lv.B.Q ⊕ lv.B.L → F2) : ℂ :=
  if ∀ l, u (Sum.inr l) = 0 then ψ fun q => u (Sum.inl q) else 0

/-- **The state of the qubits of the level on the record `r`**: the operator
`∑_c Ψ(·, c) Ψ(·, c)†` over the contents `c` of the cells that hold the record `r`. -/
noncomputable def cqOf (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ :=
  Matrix.of fun a b => ∑ c : lv.B.L → F2,
    if recOf lv (Sum.elim a c) = r then Ψ (Sum.elim a c) * star (Ψ (Sum.elim b c)) else 0

variable {lv}

/-- **The gate chosen at a location is causal**: it depends only on the record of the locations
whose owner has a smaller rank. -/
theorem selOf_dec_congr (hg : IGood A lv) (s : lv.B.L) {ρ ρ' : lv.B.L → Bool}
    (h : ∀ t, A.rk (lv.own t) < A.rk (lv.own s) → ρ t = ρ' t) :
    selOf lv (lv.dec ρ) s = selOf lv (lv.dec ρ') s := by
  have hf := hg.flags (lv.dec ρ) (lv.dec ρ') s fun i hi =>
    ILevel.dec_congr hg i fun t ht => h t (lt_of_le_of_lt ht hi)
  simp [selOf, hf.1, hf.2]

variable (lv)

/-- The record held by the contents `c` of the cells. -/
def crec (c : lv.B.L → F2) : lv.B.L → Bool := fun l => isMeasAt lv l && decide (c l = 1)

/-- The record flips of the `X` part `x` of a fault on the cells. -/
def mflip (x : lv.B.L → F2) : lv.B.L → Bool := fun l => isMeasAt lv l && decide (x l = 1)

/-- The record held by a split string is the record of its part on the cells. -/
theorem recOf_elim (a : lv.B.Q → F2) (c : lv.B.L → F2) : recOf lv (Sum.elim a c) = crec lv c :=
  rfl

/-- Adding `x` to the contents of the cells flips the record by `mflip x`. -/
theorem crec_add (c x : lv.B.L → F2) : crec lv (c + x) = crec lv c + mflip lv x := by
  funext l
  simp only [crec, mflip, Pi.add_apply]
  cases isMeasAt lv l <;> simp only [Bool.false_and, Bool.true_and]
  · rfl
  · rcases F2.eq_zero_or_eq_one (c l) with h | h <;>
      rcases F2.eq_zero_or_eq_one (x l) with h' | h' <;> simp only [h, h'] <;> decide

/-- The member `c` of a vector on the qubits and the cells. -/
def memb (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (c : lv.B.L → F2) : (lv.B.Q → F2) → ℂ :=
  fun a => Ψ (Sum.elim a c)

/-- The operator `cqOf Ψ r` as a sum of rank-one operators over the contents of the cells. -/
theorem cqOf_eq_sum (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    cqOf lv Ψ r = ∑ c, if crec lv c = r then
      vecMulVec (memb lv Ψ c) (star (memb lv Ψ c)) else 0 := by
  ext a b
  simp only [cqOf, of_apply, Matrix.sum_apply, recOf_elim]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : crec lv c = r <;> simp [h, vecMulVec_apply, memb]

/-- An operator on the qubits of the level chosen by the record of the cells acts on
`cqOf Ψ r` by conjugation. -/
theorem cqOf_liftF (M : (lv.B.L → F2) → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    (N : (lv.B.L → Bool) → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    (hM : ∀ c, M c = N (crec lv c)) (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    cqOf lv (liftF M *ᵥ Ψ) r = N r * cqOf lv Ψ r * (N r)ᴴ := by
  rw [cqOf_eq_sum, cqOf_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : crec lv c = r
  · have hm : memb lv (liftF M *ᵥ Ψ) c = M c *ᵥ memb lv Ψ c :=
      funext fun a => liftF_mulVec M Ψ a c
    rw [ite_eq_left h, ite_eq_left h, hm, conj_vecMulVec', hM, h]
  · rw [ite_eq_right h, ite_eq_right h, Matrix.mul_zero, Matrix.zero_mul]

/-- A Pauli fault on the qubits and the cells acts on `cqOf` by conjugation with its part on
the qubits, its `X` part on the cells flipping the record. -/
theorem cqOf_pmat (x z : lv.B.Q ⊕ lv.B.L → F2) (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ)
    (r : lv.B.L → Bool) :
    cqOf lv (pmat x z *ᵥ Ψ) r =
      pmat (fun q => x (Sum.inl q)) (fun q => z (Sum.inl q)) *
        cqOf lv Ψ (r + mflip lv fun l => x (Sum.inr l)) *
        (pmat (fun q => x (Sum.inl q)) (fun q => z (Sum.inl q)))ᴴ := by
  set xQ : lv.B.Q → F2 := fun q => x (Sum.inl q)
  set xL : lv.B.L → F2 := fun l => x (Sum.inr l)
  set zQ : lv.B.Q → F2 := fun q => z (Sum.inl q)
  set zL : lv.B.L → F2 := fun l => z (Sum.inr l)
  have hx : x = Sum.elim xQ xL := (Sum.elim_comp_inl_inr x).symm
  have hm : ∀ c, memb lv (pmat x z *ᵥ Ψ) c =
      sg (zL ⬝ᵥ (c + xL)) • (pmat xQ zQ *ᵥ memb lv Ψ (c + xL)) := by
    intro c
    funext a
    simp only [memb, Pi.smul_apply, smul_eq_mul, mulVec_pmat]
    rw [hx, elim_add, dot_elim, sg_add]
    ring
  rw [cqOf_eq_sum, cqOf_eq_sum, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (Equiv.addRight xL) _ _ fun c => ?_
  simp only [Equiv.coe_addRight, crec_add, hm, vecMulVec_sg_smul]
  by_cases h : crec lv c = r
  · rw [ite_eq_left h, ite_eq_left (by rw [h]), conj_vecMulVec']
  · rw [ite_eq_right h, ite_eq_right (fun h' => h (add_right_cancel h')), Matrix.mul_zero,
      Matrix.zero_mul]

/-- The multiplexed gate of a wait is the lift of the gate chosen by the record of the cells. -/
theorem waitGate_mat (l : lv.B.L) (q : lv.B.Q) :
    (waitGate lv l q).mat = liftF fun c => (selOf lv (lv.dec (crec lv c)) l).mat q := by
  refine matrix_ext_elim fun a c a' c' => ?_
  simp only [waitGate, Gate.mat, of_apply, recOf_elim]
  rw [G1_mat_inl, liftF_apply, liftF_apply]

/-- Changing the content of one cell changes the record only there. -/
theorem crec_update (c : lv.B.L → F2) (l : lv.B.L) (v : F2) :
    crec lv (Function.update c l v) =
      Function.update (crec lv c) l (isMeasAt lv l && decide (v = 1)) := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [crec]
  · simp [crec, h]

/-- At a measurement `l`, the record of the cells is `r` exactly when the cell of `l` holds the
bit `r l` and the other cells give `r` with `0` at `l`. -/
theorem crec_eq_iff_of_meas {l : lv.B.L} (hm : isMeasAt lv l = true) (c : lv.B.L → F2)
    (r : lv.B.L → Bool) :
    crec lv c = r ↔
      c l = bf (r l) ∧ crec lv (Function.update c l 0) = Function.update r l false := by
  rw [crec_update]
  constructor
  · rintro rfl
    refine ⟨?_, by simp [hm]⟩
    simp only [crec, hm, Bool.true_and]
    rcases F2.eq_zero_or_eq_one (c l) with h | h <;> simp [h]
  · rintro ⟨h1, h2⟩
    funext l'
    by_cases h : l' = l
    · subst h
      simp only [crec, hm, Bool.true_and, h1]
      cases r l' <;> simp
    · have := congrFun h2 l'
      simpa [h] using this

/-- The cell of a location other than a measurement does not enter the record. -/
theorem crec_update_of_not_meas {l : lv.B.L} (hm : isMeasAt lv l = false) (c : lv.B.L → F2)
    (v : F2) : crec lv (Function.update c l v) = crec lv c := by
  rw [crec_update, hm, Bool.false_and]
  exact Function.update_eq_self_iff.2 (by simp [crec, hm])

/-- Summing over the contents with the bit `t` at `l` is summing over those with `0` at `l`. -/
theorem sum_update_cell {M : Type*} [AddCommMonoid M] (l : lv.B.L) (t : F2)
    (G : (lv.B.L → F2) → M) :
    ∑ c, (if c l = t then G (Function.update c l 0) else 0) = ∑ c, if c l = 0 then G c else 0 := by
  refine Fintype.sum_equiv (Equiv.addRight (Pi.single l t)) _ _ fun c => ?_
  simp only [Equiv.coe_addRight, Pi.add_apply, Pi.single_eq_same]
  by_cases h : c l = t
  · have hu : Function.update c l 0 = c + Pi.single l t := by
      funext l'
      by_cases hl : l' = l
      · subst hl; simp [h, F2.add_self]
      · simp [hl]
    rw [ite_eq_left h, ite_eq_left (by rw [h, F2.add_self]), hu]
  · rw [ite_eq_right h, ite_eq_right]
    intro h'
    exact h (by rw [← add_zero (c l), ← h', ← add_assoc, F2.add_self, zero_add])

/-- A sum over the contents of the cells split by the content of the cell of `l`. -/
theorem sum_cell_split {M : Type*} [AddCommMonoid M] (l : lv.B.L)
    (G : F2 → (lv.B.L → F2) → M) :
    ∑ c, G (c l) (Function.update c l 0) = ∑ t, ∑ c, if c l = 0 then G t c else 0 := by
  rw [← sum_comm.trans (Finset.sum_congr rfl fun t _ => sum_update_cell lv l t (G t))]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq]
  simp

variable {lv}

/-- The member of a vector whose cell of `l` is `|0⟩` at contents with `1` at `l` vanishes. -/
theorem memb_eq_zero {l : lv.B.L} {Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ}
    (hΨ : ∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) {c : lv.B.L → F2} (hc : c l ≠ 0) :
    memb lv Ψ c = 0 :=
  funext fun _ => hΨ _ hc

variable (lv)

/-- At a measurement `l` of `Z` on `q`, the `CNOT` from `q` onto the empty cell of `l` acts on
`cqOf` as the projection of the measurement. -/
theorem cqOf_cnot_meas {l : lv.B.L} {q : lv.B.Q} (hm : isMeasAt lv l = true)
    {Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ} (hΨ : ∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0)
    (r : lv.B.L → Bool) :
    cqOf lv (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ) r =
      Pauli.measProj (Pauli.Z q) (bf (r l)) * cqOf lv Ψ (Function.update r l false) *
        (Pauli.measProj (Pauli.Z q) (bf (r l)))ᴴ := by
  have hmb : ∀ c, memb lv (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ) c =
      Pauli.measProj (Pauli.Z q) (c l) *ᵥ memb lv Ψ (Function.update c l 0) := by
    intro c
    funext a
    simp only [memb, mulVec_cnot Sum.inl_ne_inr, measProj_Z_mulVec, cmap, Sum.elim_inr,
      Sum.elim_inl, ← Sum.elim_update_right]
    by_cases h : a q = c l
    · rw [ite_eq_left h, h, F2.add_self]
    · rw [ite_eq_right h]
      refine hΨ _ ?_
      simp only [Sum.elim_inr, Function.update_self]
      intro h'
      exact h (by rw [← add_zero (a q), ← h', ← add_assoc, add_comm (a q), add_assoc,
        F2.add_self, add_zero])
  rw [cqOf_eq_sum, cqOf_eq_sum, Finset.mul_sum, Finset.sum_mul]
  set P := Pauli.measProj (Pauli.Z q) (bf (r l))
  set G : (lv.B.L → F2) → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ := fun c' =>
    if crec lv c' = Function.update r l false then
      vecMulVec (P *ᵥ memb lv Ψ c') (star (P *ᵥ memb lv Ψ c')) else 0 with hG
  have hl : ∀ c, (if crec lv c = r then vecMulVec (memb lv
      (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ) c) (star (memb lv
      (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ) c)) else 0) =
      if c l = bf (r l) then G (Function.update c l 0) else 0 := by
    intro c
    by_cases h0 : crec lv c = r
    · obtain ⟨h1, h2⟩ := (crec_eq_iff_of_meas lv hm c r).1 h0
      rw [ite_eq_left h0, ite_eq_left h1, hG]
      simp only [ite_eq_left h2, hmb, h1, P]
    · rw [ite_eq_right h0]
      by_cases h1 : c l = bf (r l)
      · rw [ite_eq_left h1, hG]
        simp only
        rw [ite_eq_right fun h2 => h0 ((crec_eq_iff_of_meas lv hm c r).2 ⟨h1, h2⟩)]
      · rw [ite_eq_right h1]
  rw [Finset.sum_congr rfl fun c _ => hl c, sum_update_cell lv l _ G]
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases h : crec lv c = Function.update r l false
  · have hc : c l = 0 := by
      have := congrFun h l
      simp only [crec, hm, Bool.true_and, Function.update_self, decide_eq_false_iff_not] at this
      rcases F2.eq_zero_or_eq_one (c l) with h' | h'
      · exact h'
      · exact absurd h' this
    simp only [hc, h, ite_true, conj_vecMulVec', hG]
  · simp [h, hG]

/-- At a preparation `l` of `|0⟩` on `q`, the two `CNOT`s moving `q` into the empty cell of
`l` act on `cqOf` as the reset of `q` to `|0⟩`. -/
theorem cqOf_cnot_prep {l : lv.B.L} {q : lv.B.Q} (hm : isMeasAt lv l = false)
    {Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ} (hΨ : ∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0)
    (r : lv.B.L → Bool) :
    cqOf lv (Clifford.cnot (Sum.inr l) (Sum.inl q) *ᵥ
        (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ)) r =
      ∑ m : Bool, baseKraus false (.prep q) m * cqOf lv Ψ r *
        (baseKraus false (.prep q) m)ᴴ := by
  set B : Bool → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ := fun m => baseKraus false (.prep q) m
    with hB
  have hBv : ∀ (x : F2) (φ : (lv.B.Q → F2) → ℂ) (a : lv.B.Q → F2),
      (B (decide (x = 1)) *ᵥ φ) a = if a q = 0 then φ (a + Pi.single q x) else 0 := by
    intro x φ a
    have hx : bf (decide (x = 1)) = x := by
      rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rfl
    simp only [hB, baseKraus, Bool.false_eq_true, ite_false, ← mulVec_mulVec, mulVec_pmat,
      measProj_Z_mulVec, toF_single, hx, zero_dotProduct, sg_zero, one_mul, Pi.add_apply,
      Pi.single_eq_same]
    by_cases ha : a q = 0
    · rw [ha, zero_add, ite_eq_left rfl, ite_eq_left rfl]
    · rw [ite_eq_right ha, ite_eq_right]
      intro h
      exact ha (by rw [← add_zero (a q), ← F2.add_self x, ← add_assoc, h, F2.add_self])
  have hmb : ∀ c, memb lv (Clifford.cnot (Sum.inr l) (Sum.inl q) *ᵥ
      (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ)) c =
      B (decide (c l = 1)) *ᵥ memb lv Ψ (Function.update c l 0) := by
    intro c
    funext a
    rw [hBv]
    simp only [memb, mulVec_cnot Sum.inl_ne_inr, mulVec_cnot Sum.inr_ne_inl, cmap,
      Sum.elim_inr, Sum.elim_inl, ← Sum.elim_update_left, ← Sum.elim_update_right,
      Function.update_self]
    by_cases ha : a q = 0
    · rw [ite_eq_left ha, ha, zero_add, F2.add_self]
      congr 2
      funext q'
      by_cases hq : q' = q
      · subst hq; simp [ha]
      · simp [hq]
    · rw [ite_eq_right ha]
      refine hΨ _ ?_
      simp only [Sum.elim_inr, Function.update_self]
      rwa [← add_assoc, add_comm (c l), add_assoc, F2.add_self, add_zero]
  rw [cqOf_eq_sum]
  set G : F2 → (lv.B.L → F2) → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ := fun t c' =>
    if crec lv c' = r then vecMulVec (B (decide (t = 1)) *ᵥ memb lv Ψ c')
      (star (B (decide (t = 1)) *ᵥ memb lv Ψ c')) else 0 with hG
  have hl : ∀ c, (if crec lv c = r then vecMulVec (memb lv (Clifford.cnot (Sum.inr l) (Sum.inl q)
      *ᵥ (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ)) c) (star (memb lv
      (Clifford.cnot (Sum.inr l) (Sum.inl q) *ᵥ (Clifford.cnot (Sum.inl q) (Sum.inr l) *ᵥ Ψ))
        c)) else 0) = G (c l) (Function.update c l 0) := by
    intro c
    simp only [hG, hmb, ← crec_update_of_not_meas lv hm c 0]
  rw [Finset.sum_congr rfl fun c _ => hl c, sum_cell_split lv l G, Fintype.sum_bool]
  simp only [cqOf_eq_sum, Finset.mul_sum, Finset.sum_mul]
  rw [show (Finset.univ : Finset F2) = {0, 1} from rfl, Finset.sum_pair (by decide)]
  simp only [add_comm]
  congr 1 <;> refine Finset.sum_congr rfl fun c _ => ?_ <;>
  · by_cases hc : c l = 0
    · by_cases h : crec lv c = r <;> simp [hG, hB, hc, h, conj_vecMulVec']
    · simp [hc, memb_eq_zero hΨ hc]

/-- Reading a bit as a boolean and back. -/
theorem bf_decide (x : F2) : bf (decide (x = 1)) = x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rfl

/-- A fault restricted to one qubit of `Q`. -/
theorem maskTo_inl (q : lv.B.Q) (y : lv.B.Q ⊕ lv.B.L → F2) :
    maskTo {Sum.inl q} y = Sum.elim (Pi.single q (y (Sum.inl q))) (0 : lv.B.L → F2) := by
  funext i
  cases i with
  | inl q' => by_cases h : q' = q <;> simp [maskTo, h]
  | inr l' => simp [maskTo]

/-- A fault restricted to two distinct qubits of `Q`. -/
theorem maskTo_inl_inl {a c : lv.B.Q} (hac : a ≠ c) (y : lv.B.Q ⊕ lv.B.L → F2) :
    maskTo {Sum.inl a, Sum.inl c} y =
      Sum.elim (Pi.single a (y (Sum.inl a)) + Pi.single c (y (Sum.inl c))) (0 : lv.B.L → F2) := by
  funext i
  cases i with
  | inl q' =>
    by_cases ha : q' = a
    · have hc : q' ≠ c := fun hc => hac (ha.symm.trans hc)
      subst ha
      simp [maskTo, hc]
    · by_cases hc : q' = c
      · subst hc; simp [maskTo, ha]
      · simp [maskTo, ha, hc]
  | inr l' => simp [maskTo]

/-- A fault restricted to a qubit of `Q` and the cell of `l`. -/
theorem maskTo_inl_inr (q : lv.B.Q) (l : lv.B.L) (y : lv.B.Q ⊕ lv.B.L → F2) :
    maskTo {Sum.inl q, Sum.inr l} y =
      Sum.elim (Pi.single q (y (Sum.inl q))) (Pi.single l (y (Sum.inr l))) := by
  funext i
  cases i with
  | inl q' => by_cases h : q' = q <;> simp [maskTo, h]
  | inr l' => by_cases h : l' = l <;> simp [maskTo, h]

/-- The record flip of an `X` fault on one cell. -/
theorem mflip_single (l : lv.B.L) (e : F2) :
    mflip lv (Pi.single l e) = Pi.single l (isMeasAt lv l && decide (e = 1)) := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [mflip]
  · simp [mflip, h]
    rfl

variable {lv}

/-- A lifted operator keeps the cell of `l` in `|0⟩`. -/
theorem liftF_mulVec_cell {l : lv.B.L} (M : (lv.B.L → F2) → Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ)
    {Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ} (hΨ : ∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) :
    ∀ u, u (Sum.inr l) ≠ 0 → (liftF M *ᵥ Ψ) u = 0 := by
  intro u hu
  rw [← Sum.elim_comp_inl_inr u, liftF_mulVec]
  have h0 : (fun a' => Ψ (Sum.elim a' (u ∘ Sum.inr))) = 0 := funext fun a' => hΨ _ hu
  rw [h0, mulVec_zero]
  rfl

/-- If the cell of `l` is `|0⟩`, the operators `cqOf` on records with `1` at `l` vanish. -/
theorem cqOf_eq_zero {l : lv.B.L} {Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ}
    (hΨ : ∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) {r : lv.B.L → Bool} (hr : r l = true) :
    cqOf lv Ψ r = 0 := by
  rw [cqOf_eq_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h : crec lv c = r
  · have hc : c l ≠ 0 := by
      have := congrFun h l
      simp only [crec, hr, Bool.and_eq_true, decide_eq_true_eq] at this
      rw [this.2]
      exact one_ne_zero
    rw [ite_eq_left h, memb_eq_zero hΨ hc]
    simp
  · rw [ite_eq_right h]

/-- A sign of the vector cancels in `cqOf`. -/
theorem cqOf_sg_smul (s : F2) (Φ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    cqOf lv (sg s • Φ) r = cqOf lv Φ r := by
  rw [cqOf_eq_sum, cqOf_eq_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  have : memb lv (sg s • Φ) c = sg s • memb lv Φ c := rfl
  rw [this, vecMulVec_sg_smul]

variable (lv)

/-- The state on the record `r` after a location, as in `cqOf_block`: the sum over the
outcomes `m` and the records `r₀` before it, with `r₀ l = 0`, that give `r`. -/
noncomputable def blockRhs (l : lv.B.L) (op : Op lv.B.Q) (f : Fault)
    (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    Matrix (lv.B.Q → F2) (lv.B.Q → F2) ℂ :=
  ∑ m : Bool, ∑ r₀ : lv.B.L → Bool,
    if qupd l op (m + flipOf (lv.B.basis l) f) r₀ = r ∧ r₀ l = false then
      skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l) (lv.B.dg l) op f m *
        cqOf lv Ψ r₀ *
        (skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l) (lv.B.dg l) op f m)ᴴ
    else 0

/-- For a location that is not a measurement, the right side of the location update keeps the
record, which must be `0` at `l`. -/
theorem blockRhs_of_not_meas (l : lv.B.L) {op : Op lv.B.Q} (hop : isMeas op = false) (f : Fault)
    (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    blockRhs lv l op f Ψ r = if r l = false then ∑ m : Bool,
      skraus (lv.B.basis l) (lv.hadK (lv.dec r) l) (lv.phK (lv.dec r) l) (lv.B.dg l) op f m *
        cqOf lv Ψ r *
        (skraus (lv.B.basis l) (lv.hadK (lv.dec r) l) (lv.phK (lv.dec r) l) (lv.B.dg l) op f m)ᴴ
      else 0 := by
  have hq : ∀ c r₀, qupd l op c r₀ = r₀ := by
    intro c r₀
    cases op with
    | meas q => exact absurd hop (by simp [isMeas])
    | _ => rfl
  simp only [blockRhs, hq]
  split_ifs with hr
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_eq_single r]
    · rw [ite_eq_left ⟨rfl, hr⟩]
    · intro r₀ _ h
      rw [ite_eq_right fun h' => h h'.1]
    · simp
  · refine Finset.sum_eq_zero fun m _ => Finset.sum_eq_zero fun r₀ _ => ?_
    rw [ite_eq_right]
    rintro ⟨rfl, h⟩
    exact hr h

/-- For a measurement, the right side of the location update has one term: the outcome is the
recorded bit flipped by the fault, the record before it the same with `0` at `l`. -/
theorem blockRhs_meas (l : lv.B.L) (q : lv.B.Q) (f : Fault)
    (Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ) (r : lv.B.L → Bool) :
    blockRhs lv l (.meas q) f Ψ r =
      hkraus (lv.B.basis l) (lv.hadK (lv.dec (Function.update r l false)) l) (.meas q) f
          (r l + flipOf (lv.B.basis l) f) *
        cqOf lv Ψ (Function.update r l false) *
        (hkraus (lv.B.basis l) (lv.hadK (lv.dec (Function.update r l false)) l) (.meas q) f
          (r l + flipOf (lv.B.basis l) f))ᴴ := by
  generalize hφ : flipOf (lv.B.basis l) f = φ
  have key : ∀ (m : Bool) (r₀ : lv.B.L → Bool), (Function.update r₀ l (m + φ) = r ∧
      r₀ l = false) ↔ (r₀ = Function.update r l false ∧ m = r l + φ) := by
    intro m r₀
    constructor
    · rintro ⟨rfl, h⟩
      refine ⟨?_, ?_⟩
      · funext l'
        by_cases hl : l' = l
        · rw [hl]; simp [h]
        · simp [hl]
      · simp only [Function.update_self]
        cases m <;> cases φ <;> rfl
    · rintro ⟨rfl, rfl⟩
      refine ⟨?_, by simp⟩
      funext l'
      by_cases hl : l' = l
      · rw [hl]
        simp only [Function.update_self]
        cases r l <;> cases φ <;> rfl
      · simp [hl]
  simp only [blockRhs, qupd, skraus, hφ]
  rw [Finset.sum_eq_single (r l + φ)]
  · rw [Finset.sum_eq_single (Function.update r l false)]
    · rw [ite_eq_left ((key _ _).2 ⟨rfl, rfl⟩)]
    · intro r₀ _ h
      rw [ite_eq_right fun h' => h ((key _ _).1 h').1]
    · simp
  · intro m _ hm
    refine Finset.sum_eq_zero fun r₀ _ => ?_
    rw [ite_eq_right fun h' => hm ((key _ _).1 h').2]
  · simp

/-- The Kraus operators of a wait: the chosen gate followed by the fault, and `0` for the
outcome `1`. -/
theorem skraus_wait (β h p d : Bool) (q : lv.B.Q) (f : Fault) (m : Bool) :
    skraus β h p d (.wait q) f m = if m then 0 else
      pmat (toF (faultX (.wait q) f)) (toF (faultZ (.wait q) f)) *
        (if p then (if d then G1.sdg else G1.s) else if h then G1.h else G1.id).mat q := by
  cases m <;> cases p <;> cases h <;> cases d <;>
    simp [skraus, hkraus, baseH, baseKraus, sgate, G1.mat]

/-- **One wait location, measurement-free**: the case of `cqOf_block` for a wait, the fault
being that of the multiplexed gate. -/
theorem cqOf_block_wait (l : lv.B.L) (q : lv.B.Q)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ f : Fault, (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l (.wait q)) *ᵥ Ψ) r =
            blockRhs lv l (.wait q) f Ψ r := by
  set x := (F' (l, 0)).1 (Sum.inl q)
  set z := (F' (l, 0)).2 (Sum.inl q)
  refine ⟨(((decide (x = 1), false), false), ((decide (z = 1), false), false)), ?_, ?_⟩
  · intro hf
    refine ⟨0, fun h0 => hf ?_⟩
    simp only [x, z, h0]
    rfl
  intro Ψ hΨ r
  rw [blockRhs_of_not_meas lv l rfl]
  have hfs : (waitGate lv l q).fsupp false = {Sum.inl q} := rfl
  simp only [block, evol, List.foldl, Gate.kraus, hfs, maskTo_inl, pmat_inl, Matrix.mul_one,
    ← mulVec_mulVec, waitGate_mat]
  rw [cqOf_liftF lv _ (fun _ => pmat (Pi.single q x) (Pi.single q z)) (fun _ => rfl),
    cqOf_liftF lv _ (fun r => (selOf lv (lv.dec r) l).mat q) (fun _ => rfl)]
  split_ifs with hr
  · rw [Fintype.sum_bool]
    simp only [skraus_wait, ite_true, Matrix.zero_mul, conjTranspose_zero, Matrix.mul_zero,
      zero_add, Bool.false_eq_true, ite_false, faultX, faultZ, toF_single, bf_decide,
      CSSTower.conj_mul]
    rfl
  · rw [cqOf_eq_zero hΨ (by simpa using hr)]
    simp

/-- **One `CNOT` location, measurement-free**: the case of `cqOf_block` for a `CNOT`, the
fault being that of its gate. -/
theorem cqOf_block_cnot (l : lv.B.L) (a c : lv.B.Q) (hac : a ≠ c)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ f : Fault, (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l (.cnot a c hac)) *ᵥ Ψ) r =
            blockRhs lv l (.cnot a c hac) f Ψ r := by
  set x := (F' (l, 0)).1
  set z := (F' (l, 0)).2
  refine ⟨(((decide (x (Sum.inl a) = 1), decide (x (Sum.inl c) = 1)), false),
    ((decide (z (Sum.inl a) = 1), decide (z (Sum.inl c) = 1)), false)), ?_, ?_⟩
  · intro hf
    refine ⟨0, fun h0 => hf ?_⟩
    simp only [x, z, h0]
    rfl
  intro Ψ hΨ r
  rw [blockRhs_of_not_meas lv l rfl]
  have hP : pmat (toF (faultX (.cnot a c hac) (((decide (x (Sum.inl a) = 1),
      decide (x (Sum.inl c) = 1)), false), ((decide (z (Sum.inl a) = 1),
      decide (z (Sum.inl c) = 1)), false))))
      (toF (faultZ (.cnot a c hac) (((decide (x (Sum.inl a) = 1),
      decide (x (Sum.inl c) = 1)), false), ((decide (z (Sum.inl a) = 1),
      decide (z (Sum.inl c) = 1)), false)))) =
      pmat (Pi.single a (x (Sum.inl a)) + Pi.single c (x (Sum.inl c)))
        (Pi.single a (z (Sum.inl a)) + Pi.single c (z (Sum.inl c))) := by
    simp only [faultX, faultZ, toF_add, toF_single, bf_decide]
  cases hβ : lv.B.basis l
  · have hfs : (Gate.cx (Sum.inl a) (Sum.inl c) (by simpa using hac) :
        Gate (lv.B.Q ⊕ lv.B.L)).fsupp false = {Sum.inl a, Sum.inl c} := rfl
    simp only [block, hβ, Bool.false_eq_true, ite_false, evol, List.foldl, Gate.kraus, hfs,
      maskTo_inl_inl lv hac, pmat_inl, Matrix.mul_one, ← mulVec_mulVec, Gate.mat, cnot_inl]
    rw [cqOf_liftF lv _ (fun _ => pmat _ _) (fun _ => rfl),
      cqOf_liftF lv _ (fun _ => Clifford.cnot a c) (fun _ => rfl)]
    split_ifs with hr
    · simp only [Fintype.sum_bool, skraus, hkraus, baseH, baseKraus, hP, ite_true, ite_false,
        Bool.false_eq_true, Matrix.mul_zero, Matrix.zero_mul, conjTranspose_zero, zero_add,
        CSSTower.conj_mul]
      rfl
    · rw [cqOf_eq_zero hΨ (by simpa using hr)]
      simp
  · have hfs : (Gate.cx (Sum.inl c) (Sum.inl a) (by simpa using hac.symm) :
        Gate (lv.B.Q ⊕ lv.B.L)).fsupp false = {Sum.inl c, Sum.inl a} := rfl
    simp only [block, hβ, ite_true, evol, List.foldl, Gate.kraus, hfs,
      maskTo_inl_inl lv hac.symm, pmat_inl, Matrix.mul_one, ← mulVec_mulVec, Gate.mat,
      cnot_inl]
    rw [cqOf_liftF lv _ (fun _ => pmat _ _) (fun _ => rfl),
      cqOf_liftF lv _ (fun _ => Clifford.cnot c a) (fun _ => rfl)]
    split_ifs with hr
    · simp only [Fintype.sum_bool, skraus, hkraus, baseH, baseKraus, hP, ite_true, ite_false,
        Bool.false_eq_true, Matrix.mul_zero, Matrix.zero_mul, conjTranspose_zero, zero_add,
        CSSTower.conj_mul, add_comm (Pi.single c _)]
      rfl
    · rw [cqOf_eq_zero hΨ (by simpa using hr)]
      simp

/-- Flipping a record at `l` changes its bit at `l`. -/
theorem add_single_self (r : lv.B.L → Bool) (l : lv.B.L) (v : Bool) :
    ((r + Pi.single l v : lv.B.L → Bool)) l = r l + v := by simp

/-- A flip at `l` is forgotten when the bit at `l` is reset. -/
theorem update_add_single (r : lv.B.L → Bool) (l : lv.B.L) (v : Bool) :
    Function.update (r + Pi.single l v) l false = Function.update r l false := by
  funext l'
  by_cases h : l' = l
  · rw [h]; simp
  · simp [h]

/-- The matrix of a single-qubit gate on the qubits and the cells. -/
theorem u1_mat (g : G1) (t : lv.B.Q ⊕ lv.B.L) : (Gate.u1 g t).mat = g.mat t := rfl

/-- **One measurement location, measurement-free**: the case of `cqOf_block` for a
measurement, its outcome copied onto the cell by a `CNOT`. -/
theorem cqOf_block_meas (l : lv.B.L) (q : lv.B.Q) (hop : isMeasAt lv l = isMeas (Op.meas q))
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ f : Fault, (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l (.meas q)) *ᵥ Ψ) r =
            blockRhs lv l (.meas q) f Ψ r := by
  have hm : isMeasAt lv l = true := hop
  cases hβ : lv.B.basis l
  · set x := (F' (l, 0)).1
    set z := (F' (l, 0)).2
    refine ⟨(((decide (x (Sum.inl q) = 1), false), decide (x (Sum.inr l) = 1)),
      ((decide (z (Sum.inl q) = 1), false), false)), ?_, ?_⟩
    · intro hf
      refine ⟨0, fun h0 => hf ?_⟩
      simp only [x, z, h0]
      rfl
    intro Ψ hΨ r
    rw [blockRhs_meas]
    have hfs : (Gate.cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr :
        Gate (lv.B.Q ⊕ lv.B.L)).fsupp false = {Sum.inl q, Sum.inr l} := rfl
    simp only [block, hβ, Bool.false_eq_true, ite_false, evol, List.foldl, Gate.kraus, hfs,
      maskTo_inl_inr, Matrix.mul_one, ← mulVec_mulVec, Gate.mat]
    rw [cqOf_pmat]
    simp only [Sum.elim_inl, Sum.elim_inr, mflip_single, hm, Bool.true_and]
    rw [cqOf_cnot_meas lv hm hΨ, add_single_self, update_add_single]
    simp only [hkraus, baseH, baseKraus, Bool.false_eq_true, ite_false, flipOf, faultX, faultZ,
      toF_single, bf_decide, CSSTower.conj_mul]
    rfl
  · set x0 := (F' (l, 0)).1
    set z0 := (F' (l, 0)).2
    set x1 := (F' (l, 1)).1
    set z1 := (F' (l, 1)).2
    set x2 := (F' (l, 2)).1
    set z2 := (F' (l, 2)).2
    refine ⟨(((decide (x2 (Sum.inl q) + z1 (Sum.inl q) + z0 (Sum.inl q) = 1), false), false),
      ((decide (z2 (Sum.inl q) + x1 (Sum.inl q) + x0 (Sum.inl q) = 1), false),
        decide (x1 (Sum.inr l) = 1) + decide (x0 (Sum.inl q) = 1))), ?_, ?_⟩
    · intro hf
      by_contra hne
      push Not at hne
      refine hf ?_
      simp only [x0, z0, x1, z1, x2, z2, hne]
      rfl
    intro Ψ hΨ r
    rw [blockRhs_meas]
    have hfs : (Gate.cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr :
        Gate (lv.B.Q ⊕ lv.B.L)).fsupp false = {Sum.inl q, Sum.inr l} := rfl
    have hfh : (Gate.u1 G1.h (Sum.inl q) : Gate (lv.B.Q ⊕ lv.B.L)).fsupp false =
        {Sum.inl q} := rfl
    have hcx : (Gate.cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr :
        Gate (lv.B.Q ⊕ lv.B.L)).mat = Clifford.cnot (Sum.inl q) (Sum.inr l) := rfl
    simp only [block, hβ, ite_true, evol, List.foldl, Gate.kraus, hfs, hfh, maskTo_inl,
      maskTo_inl_inr, Matrix.mul_one, ← mulVec_mulVec, hcx, u1_mat, G1_mat_inl, pmat_inl]
    rw [cqOf_liftF lv _ (fun _ => _) (fun _ => rfl), cqOf_liftF lv _ (fun _ => _) (fun _ => rfl),
      cqOf_pmat]
    simp only [Sum.elim_inl, Sum.elim_inr, mflip_single, hm, Bool.true_and]
    rw [cqOf_cnot_meas lv hm (liftF_mulVec_cell _ (liftF_mulVec_cell _ hΨ)), add_single_self,
      update_add_single, cqOf_liftF lv _ (fun _ => _) (fun _ => rfl),
      cqOf_liftF lv _ (fun _ => _) (fun _ => rfl)]
    simp only [← CSSTower.conj_mul, G1.mat]
    obtain ⟨s, hs⟩ := measX_kraus q (x0 (Sum.inl q)) (z0 (Sum.inl q)) (x1 (Sum.inl q))
      (z1 (Sum.inl q)) (x2 (Sum.inl q)) (z2 (Sum.inl q)) (bf (r l + decide (x1 (Sum.inr l) = 1)))
    refine (congrArg (fun M => M * cqOf lv Ψ (Function.update r l false) * Mᴴ) hs).trans ?_
    simp only [conj_sg_smul, hkraus, baseH, baseKraus, ite_true, flipOf, faultX, faultZ,
      toF_single, bf_decide, bf_add, add_assoc]

/-- The `CNOT` from the cell of `l` onto `q` on a fault supported on both. -/
theorem cmap_elim_single (q : lv.B.Q) (l : lv.B.L) (a b : F2) :
    cmap (Sum.inr l) (Sum.inl q) (Sum.elim (Pi.single q a) (Pi.single l b)) =
      Sum.elim (Pi.single q (a + b)) (Pi.single l b) := by
  rw [cmap_eq]
  funext i
  cases i with
  | inl q' => by_cases h : q' = q <;> simp [h]
  | inr l' => simp

/-- The `Z` part of a fault on `q` and the cell of `l` moved through the `CNOT` from the cell
onto `q`. -/
theorem update_elim_single (q : lv.B.Q) (l : lv.B.L) (a b : F2) :
    Function.update (Sum.elim (Pi.single q a) (Pi.single l b)) (Sum.inr l)
        ((Sum.elim (Pi.single q a) (Pi.single l b) : lv.B.Q ⊕ lv.B.L → F2) (Sum.inr l) +
          (Sum.elim (Pi.single q a) (Pi.single l b) : lv.B.Q ⊕ lv.B.L → F2) (Sum.inl q)) =
      Sum.elim (Pi.single q a) (Pi.single l (b + a)) := by
  funext i
  cases i with
  | inl q' => simp
  | inr l' =>
    by_cases h : l' = l
    · subst h; simp
    · simp [h]


/-- An `X` fault on the cell of a location other than a measurement does not flip the record. -/
theorem mflip_eq_zero_of {l : lv.B.L} (hm : isMeasAt lv l = false) {x : lv.B.L → F2}
    (hx : ∀ l', l' ≠ l → x l' = 0) : mflip lv x = 0 := by
  funext l'
  by_cases h : l' = l
  · subst h; simp [mflip, hm]; rfl
  · simp [mflip, hx l' h]; rfl

/-- **One preparation location, measurement-free**: the case of `cqOf_block` for a
preparation, the old content of the qubit moved into the cell by two `CNOT`s. -/
theorem cqOf_block_prep (l : lv.B.L) (q : lv.B.Q) (hop : isMeasAt lv l = isMeas (Op.prep q))
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ f : Fault, (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l (.prep q)) *ᵥ Ψ) r =
            blockRhs lv l (.prep q) f Ψ r := by
  have hm : isMeasAt lv l = false := hop
  set x0 := (F' (l, 0)).1
  set z0 := (F' (l, 0)).2
  set x1 := (F' (l, 1)).1
  set z1 := (F' (l, 1)).2
  have hfs : (Gate.cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr :
      Gate (lv.B.Q ⊕ lv.B.L)).fsupp false = {Sum.inl q, Sum.inr l} := rfl
  have hfs' : (Gate.cx (Sum.inr l) (Sum.inl q) Sum.inr_ne_inl :
      Gate (lv.B.Q ⊕ lv.B.L)).fsupp false = {Sum.inl q, Sum.inr l} := by
    rw [Finset.pair_comm]; rfl
  have hcx : (Gate.cx (Sum.inl q) (Sum.inr l) Sum.inl_ne_inr :
      Gate (lv.B.Q ⊕ lv.B.L)).mat = Clifford.cnot (Sum.inl q) (Sum.inr l) := rfl
  have hcx' : (Gate.cx (Sum.inr l) (Sum.inl q) Sum.inr_ne_inl :
      Gate (lv.B.Q ⊕ lv.B.L)).mat = Clifford.cnot (Sum.inr l) (Sum.inl q) := rfl
  cases hβ : lv.B.basis l
  · refine ⟨(((decide (x1 (Sum.inl q) + x0 (Sum.inl q) + x0 (Sum.inr l) = 1), false), false),
      ((decide (z1 (Sum.inl q) + z0 (Sum.inl q) = 1), false), false)), ?_, ?_⟩
    · intro hf
      by_contra hne
      push Not at hne
      refine hf ?_
      simp only [x0, z0, x1, z1, hne]
      rfl
    intro Ψ hΨ r
    rw [blockRhs_of_not_meas lv l rfl]
    simp only [block, hβ, Bool.false_eq_true, ite_false, List.append_nil, evol, List.foldl,
      Gate.kraus, hfs, hfs', maskTo_inl_inr, Matrix.mul_one, ← mulVec_mulVec, hcx, hcx',
      cnot_mulVec_pmat Sum.inr_ne_inl]
    rw [mulVec_mulVec, pmat_mul_pmat, Matrix.smul_mulVec, cqOf_sg_smul, cqOf_pmat,
      cmap_elim_single, update_elim_single, ← Sum.elim_add_add, ← Sum.elim_add_add]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Pi.single_add]
    rw [mflip_eq_zero_of lv hm (x := Pi.single l _) (fun l' hl' => by simp [hl']), add_zero,
      cqOf_cnot_prep lv hm hΨ]
    split_ifs with hr
    · simp only [Finset.mul_sum, Finset.sum_mul, skraus, hkraus, baseH, faultX, faultZ,
        toF_single, bf_decide, CSSTower.conj_mul, add_assoc]
      rfl
    · rw [cqOf_eq_zero hΨ (by simpa using hr)]
      simp
  · set x2 := (F' (l, 2)).1
    set z2 := (F' (l, 2)).2
    refine ⟨(((decide (x2 (Sum.inl q) = 1), false), false),
      ((decide (z2 (Sum.inl q) + (x1 (Sum.inl q) + (x0 (Sum.inl q) + x0 (Sum.inr l))) = 1),
        false), false)), ?_, ?_⟩
    · intro hf
      by_contra hne
      push Not at hne
      refine hf ?_
      simp only [x0, x1, x2, z2, hne]
      rfl
    intro Ψ hΨ r
    rw [blockRhs_of_not_meas lv l rfl]
    have hfh : (Gate.u1 G1.h (Sum.inl q) : Gate (lv.B.Q ⊕ lv.B.L)).fsupp false =
        {Sum.inl q} := rfl
    simp only [block, hβ, ite_true, List.cons_append, List.nil_append, evol, List.foldl,
      Gate.kraus, hfs, hfs', hfh, maskTo_inl, maskTo_inl_inr, Matrix.mul_one, ← mulVec_mulVec,
      hcx, hcx', u1_mat, G1_mat_inl, pmat_inl, cnot_mulVec_pmat Sum.inr_ne_inl]
    rw [cqOf_liftF lv _ (fun _ => _) (fun _ => rfl), cqOf_liftF lv _ (fun _ => _) (fun _ => rfl),
      mulVec_mulVec, pmat_mul_pmat, Matrix.smul_mulVec, cqOf_sg_smul, cqOf_pmat,
      cmap_elim_single, update_elim_single, ← Sum.elim_add_add, ← Sum.elim_add_add]
    simp only [Sum.elim_inl, Sum.elim_inr, ← Pi.single_add]
    rw [mflip_eq_zero_of lv hm (x := Pi.single l _) (fun l' hl' => by simp [hl']), add_zero,
      cqOf_cnot_prep lv hm hΨ]
    split_ifs with hr
    · simp only [G1.mat]
      rw [prep_hadamard_kraus]
      simp only [skraus, hkraus, baseH, faultX, faultZ, toF_single, bf_decide]
      rfl
    · rw [cqOf_eq_zero hΨ (by simpa using hr)]
      simp

/-- **One location, measurement-free**: let `op` be the location `l`, a measurement exactly when
its cell is read. There is a Pauli fault `f` of the location, zero unless one of the faults of the
gates of its block is nonzero, such that on every vector `Ψ` whose cell of `l` is `|0⟩` the block
acts on the states of the qubits of the level as the location with the fault `f`: the state on
the record `r` after the block is the sum over the outcomes `m` and the records `r₀` before it
(with `r₀ l = 0`) that give `r` of `K_m (cqOf Ψ r₀) K_m†`, `K_m` the Kraus operator of the
location with the flags chosen on the decoded record `r₀`. -/
theorem cqOf_block (l : lv.B.L) (op : Op lv.B.Q) (hop : isMeasAt lv l = isMeas op)
    (F' : lv.B.L × Fin 3 → Flt (lv.B.Q ⊕ lv.B.L)) :
    ∃ f : Fault, (f ≠ 0 → ∃ i, F' (l, i) ≠ 0) ∧
      ∀ Ψ : (lv.B.Q ⊕ lv.B.L → F2) → ℂ, (∀ u, u (Sum.inr l) ≠ 0 → Ψ u = 0) →
        ∀ r : lv.B.L → Bool,
          cqOf lv (evol false F' (block lv l op) *ᵥ Ψ) r =
            ∑ m : Bool, ∑ r₀ : lv.B.L → Bool,
              if qupd l op (m + flipOf (lv.B.basis l) f) r₀ = r ∧ r₀ l = false then
                skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                    (lv.B.dg l) op f m * cqOf lv Ψ r₀ *
                  (skraus (lv.B.basis l) (lv.hadK (lv.dec r₀) l) (lv.phK (lv.dec r₀) l)
                    (lv.B.dg l) op f m)ᴴ
              else 0 := by
  cases op with
  | prep q => exact cqOf_block_prep lv l q hop F'
  | cnot a c hac => exact cqOf_block_cnot lv l a c hac F'
  | meas q => exact cqOf_block_meas lv l q hop F'
  | wait q => exact cqOf_block_wait lv l q F'

end MFU
