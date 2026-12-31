/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AdaptiveBorn

/-!
# Local operators of a Clifford location are combinations of Pauli faults

The coherent threshold of `FTQCLean.FT.Tower.CoherentClifford` expands the faulty part of every
location of a Clifford circuit (`STower.Circuit`) into Pauli faults, so that each term of the
fault-path expansion is a circuit with Pauli faults, to which the Born-rule level reduction
`STower.bornLaw_sft` applies. This file proves the expansion.

## Local matrices

A matrix on the register `Q → F2` **acts only on the qubits of `S`** (`QCoh.IsLocalMat S M`) when
its entry at `(x, y)` vanishes unless `x` and `y` agree outside `S`, and is unchanged when the same
bits outside `S` are flipped in `x` and in `y`: `M = m ⊗ 1` for a matrix `m` on the qubits of `S`.
Local matrices are closed under sums, scalars, products and adjoints, and contain the one-qubit
gates on a qubit of `S` (`Qubit.onSite`), the `CNOT` on two qubits of `S`, and the Pauli matrices
`X^a Z^b` with `a`, `b` supported in `S`.

## Main statements

* `QCoh.mem_span_pmat` (**the Pauli expansion of a local matrix**): a matrix acting only on `S` is
  a linear combination of the Pauli matrices `X^a Z^b` with `a`, `b` supported in `S`. The
  coefficients are the character sums `2^{-|S|} ∑_v M (v + a) v (-1)^{b · v}`.
* `QCoh.isLocalMat_skraus`: the ideal Kraus operators of every location of a Clifford circuit
  (preparations, `CNOT`, waits, `H`, `S`, `S†`, `Z` and `X` measurements) act only on the qubits of
  the location (`QCoh.opSupp`).
* `QCoh.mem_span_skraus` (**every local error is a combination of Pauli faults**): every matrix
  acting only on the qubits of a location is a linear combination of the Kraus operators
  `P_f K(m)` of the location with Pauli faults `f`, and, at a measurement, the record flip of each
  fault can be chosen so that the recorded bit is any prescribed bit `c`. The proof writes
  `M = ∑_m (M K(m)ᴴ) K(m)` (the location is trace preserving, `ATower.sum_skraus_conj`) and expands
  the local matrices `M K(m)ᴴ` in Pauli matrices.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 3.1 (the Pauli basis), Theorem 10.1 (Pauli faults suffice) in its operator form, as used
in Section 15.8.3 (the fault-path expansion of coherent noise).
-/

open Matrix Finset

namespace QCoh

open CSSTower HTower STower

section Local

variable {Q : Type}

/-- The vectors supported in `S`. -/
def supF [Fintype Q] [DecidableEq Q] (S : Finset Q) : Finset (Q → F2) :=
  univ.filter fun a => ∀ q ∉ S, a q = 0

theorem mem_supF [Fintype Q] [DecidableEq Q] {S : Finset Q} {a : Q → F2} :
    a ∈ supF S ↔ ∀ q ∉ S, a q = 0 := by
  simp [supF]

theorem zero_mem_supF [Fintype Q] [DecidableEq Q] (S : Finset Q) : (0 : Q → F2) ∈ supF S :=
  mem_supF.mpr fun _ _ => rfl

/-- **A matrix acting only on the qubits of `S`**: its entries vanish between configurations
that differ outside `S`, and do not change when the same bits outside `S` are flipped in both
configurations (`M = m ⊗ 1`). -/
def IsLocalMat (S : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  (∀ x y, (∃ q ∉ S, x q ≠ y q) → M x y = 0) ∧
    ∀ x y z, (∀ q ∈ S, z q = 0) → M (x + z) (y + z) = M x y

theorem isLocalMat_zero (S : Finset Q) : IsLocalMat S 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl⟩

theorem isLocalMat_one [Fintype Q] (S : Finset Q) : IsLocalMat S 1 := by
  refine ⟨fun x y ⟨q, _, hq⟩ => ?_, fun x y z _ => ?_⟩
  · rw [one_apply_ne]
    rintro rfl
    exact hq rfl
  · by_cases h : x = y
    · subst h
      simp
    · have h' : x + z ≠ y + z := fun h' => h (add_right_cancel h')
      rw [one_apply_ne h, one_apply_ne h']

theorem IsLocalMat.add {S : Finset Q} {M N : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M)
    (hN : IsLocalMat S N) : IsLocalMat S (M + N) :=
  ⟨fun x y h => by rw [Matrix.add_apply, hM.1 x y h, hN.1 x y h, add_zero],
    fun x y z hz => by rw [Matrix.add_apply, Matrix.add_apply, hM.2 x y z hz, hN.2 x y z hz]⟩

theorem IsLocalMat.smul {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M)
    (c : ℂ) : IsLocalMat S (c • M) :=
  ⟨fun x y h => by rw [Matrix.smul_apply, hM.1 x y h, smul_zero],
    fun x y z hz => by rw [Matrix.smul_apply, Matrix.smul_apply, hM.2 x y z hz]⟩

theorem IsLocalMat.sub {S : Finset Q} {M N : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M)
    (hN : IsLocalMat S N) : IsLocalMat S (M - N) := by
  rw [sub_eq_add_neg, ← neg_one_smul ℂ N]
  exact hM.add (hN.smul _)

theorem IsLocalMat.mul [Fintype Q] [DecidableEq Q] {S : Finset Q}
    {M N : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M)
    (hN : IsLocalMat S N) : IsLocalMat S (M * N) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y z hz => ?_⟩
  · rw [Matrix.mul_apply]
    refine sum_eq_zero fun w _ => ?_
    by_cases hw : x q = w q
    · rw [hN.1 w y ⟨q, hq, fun h => hxy (hw.trans h)⟩, mul_zero]
    · rw [hM.1 x w ⟨q, hq, hw⟩, zero_mul]
  · rw [Matrix.mul_apply, Matrix.mul_apply]
    refine (Fintype.sum_equiv (Equiv.addRight z) _ _ fun w => ?_).symm
    simp only [Equiv.coe_addRight]
    rw [hM.2 x w z hz, hN.2 w y z hz]

theorem IsLocalMat.conjTranspose {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ}
    (hM : IsLocalMat S M) : IsLocalMat S Mᴴ :=
  ⟨fun x y ⟨q, hq, hxy⟩ => by
      rw [conjTranspose_apply, hM.1 y x ⟨q, hq, fun h => hxy h.symm⟩, star_zero],
    fun x y z hz => by rw [conjTranspose_apply, conjTranspose_apply, hM.2 y x z hz]⟩

/-- A sum of local matrices is local. -/
theorem isLocalMat_sum {ι : Type*} (s : Finset ι) {S : Finset Q}
    {M : ι → Matrix (Q → F2) (Q → F2) ℂ} (h : ∀ i ∈ s, IsLocalMat S (M i)) :
    IsLocalMat S (∑ i ∈ s, M i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isLocalMat_zero S
  | insert i s hi ih =>
    rw [sum_insert hi]
    exact (h i (mem_insert_self i s)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem dotProduct_eq_zero_of_supF [Fintype Q] [DecidableEq Q] {S : Finset Q} {b z : Q → F2}
    (hb : b ∈ supF S)
    (hz : ∀ q ∈ S, z q = 0) : b ⬝ᵥ z = 0 := by
  refine sum_eq_zero fun q _ => ?_
  by_cases hq : q ∈ S
  · rw [hz q hq, mul_zero]
  · rw [mem_supF.mp hb q hq, zero_mul]

/-- The Pauli matrix `X^a Z^b` with `a`, `b` supported in `S` acts only on `S`. -/
theorem isLocalMat_pmat [Fintype Q] [DecidableEq Q] {S : Finset Q} {a b : Q → F2} (ha : a ∈ supF S)
    (hb : b ∈ supF S) :
    IsLocalMat S (pmat a b) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y z hz => ?_⟩
  · rw [pmat_apply, ite_eq_right_iff]
    intro h
    refine absurd ?_ hxy
    rw [h, Pi.add_apply, mem_supF.mp ha q hq, add_zero]
  · rw [pmat_apply, pmat_apply, dotProduct_add, dotProduct_eq_zero_of_supF hb hz, add_zero]
    congr 1
    refine propext ⟨fun h => ?_, fun h => ?_⟩
    · exact add_right_cancel (h.trans (add_right_comm y z a))
    · rw [h, add_assoc, add_comm a z, ← add_assoc]

/-- A one-qubit matrix on the qubit `j` acts only on `{j}`. -/
theorem isLocalMat_onSite [Fintype Q] [DecidableEq Q] (j : Q) (K : Matrix F2 F2 ℂ) :
    IsLocalMat {j} (Qubit.onSite j K) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y z hz => ?_⟩
  · rw [Qubit.onSite, piKron_apply]
    refine prod_eq_zero (mem_univ q) ?_
    have hqj : q ≠ j := fun h => hq (by simp [h])
    rw [Function.update_of_ne hqj, one_apply_ne hxy]
  · rw [Qubit.onSite, piKron_apply, piKron_apply]
    refine prod_congr rfl fun i _ => ?_
    by_cases hij : i = j
    · subst hij
      rw [Pi.add_apply, Pi.add_apply, hz i (mem_singleton_self i), add_zero, add_zero]
    · rw [Function.update_of_ne hij, Pi.add_apply, Pi.add_apply]
      by_cases hxy : x i = y i
      · rw [hxy, one_apply_eq, one_apply_eq]
      · rw [one_apply_ne hxy, one_apply_ne fun h => hxy (add_right_cancel h)]

/-- The `CNOT` with control `c` and target `t` acts only on `{c, t}`. -/
theorem isLocalMat_cnot [Fintype Q] [DecidableEq Q] (c t : Q) :
    IsLocalMat {c, t} (Clifford.cnot c t) := by
  refine ⟨fun x y ⟨q, hq, hxy⟩ => ?_, fun x y z hz => ?_⟩
  · change (if x = Function.update y t (y t + y c) then (1 : ℂ) else 0) = 0
    rw [ite_eq_right_iff]
    intro h
    refine absurd ?_ hxy
    have hqt : q ≠ t := fun h' => hq (by simp [h'])
    rw [h, Function.update_of_ne hqt]
  · change (if x + z = Function.update (y + z) t ((y + z) t + (y + z) c) then (1 : ℂ) else 0) =
      if x = Function.update y t (y t + y c) then 1 else 0
    have hzc : z c = 0 := hz c (by simp)
    have hzt : z t = 0 := hz t (by simp)
    have e : Function.update (y + z) t ((y + z) t + (y + z) c) =
        Function.update y t (y t + y c) + z := by
      funext i
      by_cases hi : i = t
      · subst hi
        simp [hzc, hzt]
      · simp [Function.update_of_ne hi]
    rw [e]
    congr 1
    exact propext ⟨fun h => add_right_cancel h, fun h => by rw [h]⟩

end Local

/-! ### The Pauli expansion of a local matrix -/

section Expansion

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The character sum over the vectors supported in `S`**: `∑_{b ⊆ S} (-1)^{b · w}` is the
number of such vectors if `w` vanishes on `S`, and `0` otherwise. -/
theorem sum_supF_sg (S : Finset Q) (w : Q → F2) :
    ∑ b ∈ supF S, F2.sign ℂ (b ⬝ᵥ w) = if ∀ q ∈ S, w q = 0 then (#(supF S) : ℂ) else 0 := by
  split_ifs with hw
  · rw [← nsmul_one, ← sum_const]
    refine sum_congr rfl fun b hb => ?_
    rw [dotProduct_eq_zero_of_supF hb hw, F2.sign_zero]
  · push Not at hw
    obtain ⟨q₀, hq₀, hw₀⟩ := hw
    set e : Q → F2 := Pi.single q₀ 1 with he
    have hmem : ∀ b ∈ supF S, b + e ∈ supF S := fun b hb => mem_supF.mpr fun q hq => by
      have hne : q ≠ q₀ := fun h => hq (h ▸ hq₀)
      rw [Pi.add_apply, mem_supF.mp hb q hq, he, Pi.single_eq_of_ne hne, add_zero]
    have hew : e ⬝ᵥ w = 1 := by
      rw [he, single_dotProduct, one_mul]
      rcases F2.eq_zero_or_eq_one (w q₀) with h | h
      · exact absurd h hw₀
      · exact h
    have hflip : ∑ b ∈ supF S, F2.sign ℂ (b ⬝ᵥ w) = ∑ b ∈ supF S, F2.sign ℂ ((b + e) ⬝ᵥ w) := by
      refine sum_nbij' (· + e) (· + e) hmem hmem (fun b _ => ?_) (fun b _ => ?_) fun b _ => ?_
      · simp [add_assoc, F2.vec_add_self]
      · simp [add_assoc, F2.vec_add_self]
      · simp only [add_assoc, F2.vec_add_self, add_zero]
    have hneg : ∑ b ∈ supF S, F2.sign ℂ ((b + e) ⬝ᵥ w) = -∑ b ∈ supF S, F2.sign ℂ (b ⬝ᵥ w) := by
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun b _ => ?_
      rw [add_dotProduct, hew, F2.sign_add, F2.sign_one, mul_neg_one]
    rw [hneg] at hflip
    linear_combination hflip / 2

/-- The coefficient of `X^a Z^b` in the Pauli expansion of a matrix acting on `S`. -/
noncomputable def pcoef (S : Finset Q) (M : Matrix (Q → F2) (Q → F2) ℂ) (a b : Q → F2) : ℂ :=
  (#(supF S) : ℂ)⁻¹ * ∑ v ∈ supF S, M (v + a) v * F2.sign ℂ (b ⬝ᵥ v)

theorem restr_mem_supF (S : Finset Q) (y : Q → F2) : F2.restrict S y ∈ supF S :=
  mem_supF.mpr fun q hq => by simp [F2.restrict_apply, hq]

/-- **The Pauli expansion of a local matrix**: a matrix acting only on `S` is
`∑_{a, b ⊆ S} c(a, b) X^a Z^b`. -/
theorem eq_sum_pcoef {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M) :
    M = ∑ a ∈ supF S, ∑ b ∈ supF S, pcoef S M a b • pmat a b := by
  have hcard : (#(supF S) : ℂ) ≠ 0 := by
    have : 0 < #(supF S) := card_pos.mpr ⟨0, zero_mem_supF S⟩
    exact_mod_cast this.ne'
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pmat_apply, mul_ite, mul_zero]
  by_cases hxy : x + y ∈ supF S
  · rw [sum_eq_single (x + y)]
    · have hx : x = y + (x + y) := by rw [add_comm x y, ← add_assoc, F2.vec_add_self, zero_add]
      simp only [hx.symm, ite_true]
      have hsum : ∑ b ∈ supF S, pcoef S M (x + y) b * F2.sign ℂ (b ⬝ᵥ y) =
          (#(supF S) : ℂ)⁻¹ * ∑ v ∈ supF S, M (v + (x + y)) v *
            ∑ b ∈ supF S, F2.sign ℂ (b ⬝ᵥ (v + y)) := by
        simp only [pcoef, mul_sum, sum_mul]
        rw [sum_comm]
        refine sum_congr rfl fun v _ => sum_congr rfl fun b _ => ?_
        rw [dotProduct_add, F2.sign_add]
        ring
      rw [hsum]
      simp only [sum_supF_sg, mul_ite, mul_zero]
      rw [sum_ite, sum_const_zero, add_zero]
      have hfilt : (supF S).filter (fun v => ∀ q ∈ S, (v + y) q = 0) = {F2.restrict S y} := by
        ext v
        simp only [mem_filter, mem_singleton]
        constructor
        · rintro ⟨hv, h⟩
          funext q
          by_cases hq : q ∈ S
          · have := h q hq
            rw [Pi.add_apply] at this
            simp only [F2.restrict_apply, hq, ite_true]
            exact CharTwo.add_eq_zero.1 this
          · simp [F2.restrict_apply, hq, mem_supF.mp hv q hq]
        · rintro rfl
          refine ⟨restr_mem_supF S y, fun q hq => ?_⟩
          simp [F2.restrict_apply, hq, F2.add_self]
      rw [hfilt, sum_singleton, mul_comm (M _ _), ← mul_assoc, inv_mul_cancel₀ hcard, one_mul]
      have hz : ∀ q ∈ S, (y + F2.restrict S y) q = 0 := fun q hq => by
        simp [F2.restrict_apply, hq, F2.add_self]
      have h1 := hM.2 (F2.restrict S y + (x + y)) (F2.restrict S y) (y + F2.restrict S y) hz
      have e1 : F2.restrict S y + (x + y) + (y + F2.restrict S y) = x := by
        funext q
        simp only [Pi.add_apply]
        generalize F2.restrict S y q = a
        generalize x q = b
        generalize y q = c
        revert a b c
        decide
      have e2 : F2.restrict S y + (y + F2.restrict S y) = y := by
        funext q
        simp only [Pi.add_apply]
        generalize F2.restrict S y q = a
        generalize y q = c
        revert a c
        decide
      rw [e1, e2] at h1
      exact h1
    · intro a _ ha
      refine sum_eq_zero fun b _ => ite_eq_right_iff.mpr fun h => ?_
      refine absurd ?_ ha
      rw [h, add_comm y a, add_assoc, F2.vec_add_self, add_zero]
    · intro h
      exact absurd hxy h
  · rw [hM.1 x y ?_]
    · refine (sum_eq_zero fun a ha => sum_eq_zero fun b _ =>
        ite_eq_right_iff.mpr fun h => ?_).symm
      refine absurd ?_ hxy
      rw [h, add_comm y a, add_assoc, F2.vec_add_self, add_zero]
      exact ha
    · by_contra hc
      push Not at hc
      refine hxy (mem_supF.mpr fun q hq => ?_)
      rw [Pi.add_apply, hc q hq, F2.add_self]

/-- **A local matrix is a combination of local Pauli matrices.** -/
theorem mem_span_pmat {S : Finset Q} {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat S M) :
    M ∈ Submodule.span ℂ {N | ∃ a ∈ supF S, ∃ b ∈ supF S, N = pmat a b} := by
  rw [eq_sum_pcoef hM]
  refine Submodule.sum_mem _ fun a ha => Submodule.sum_mem _ fun b hb => ?_
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, ha, b, hb, rfl⟩)

end Expansion

/-! ### The locations of a Clifford circuit -/

section Locations

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The qubits of a location. -/
def opSupp : Op Q → Finset Q
  | .prep q => {q}
  | .cnot a c _ => {a, c}
  | .meas q => {q}
  | .wait q => {q}

/-- The qubits of a location, as a finite set and as a list. -/
theorem mem_opSupp_iff {X : Type} [DecidableEq X] (op : Op X) (q : X) :
    q ∈ opSupp op ↔ q ∈ op.supp := by
  cases op <;> simp [opSupp, Op.supp]

theorem single_mem_supF (q : Q) (c : F2) {S : Finset Q} (hq : q ∈ S) :
    (Pi.single q c : Q → F2) ∈ supF S :=
  mem_supF.mpr fun q' hq' => by
    rw [Pi.single_apply]
    split_ifs with h
    · exact absurd (h ▸ hq) hq'
    · rfl

theorem isLocalMat_measProjX (q : Q) (b : F2) : IsLocalMat {q} (Pauli.measProj (Pauli.X q) b) := by
  rw [measProj_X]
  exact ((isLocalMat_one _).add ((isLocalMat_pmat (single_mem_supF q 1 (mem_singleton_self q))
    (zero_mem_supF _)).smul _)).smul _

theorem isLocalMat_measProjZ (q : Q) (b : F2) : IsLocalMat {q} (Pauli.measProj (Pauli.Z q) b) := by
  rw [measProj_Z]
  exact ((isLocalMat_one _).add ((isLocalMat_pmat (zero_mem_supF _)
    (single_mem_supF q 1 (mem_singleton_self q))).smul _)).smul _

theorem isLocalMat_sgate (d : Bool) (q : Q) : IsLocalMat {q} (sgate d q) := by
  have h : IsLocalMat {q} (Clifford.phaseGate q) := isLocalMat_onSite q _
  unfold sgate
  split_ifs
  · exact h.conjTranspose
  · exact h

/-- **The ideal Kraus operators of a location act only on its qubits.** -/
theorem isLocalMat_skraus (β h p d : Bool) (op : Op Q) (m : Bool) :
    IsLocalMat (opSupp op) (skraus β h p d op 0 m) := by
  cases op with
  | prep q =>
    simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero, one_mul, baseH,
      baseKraus, opSupp]
    split_ifs
    · exact (isLocalMat_pmat (zero_mem_supF _) (by
        rw [toF_single]; exact single_mem_supF q _ (mem_singleton_self q))).mul
        (isLocalMat_measProjX q _)
    · exact (isLocalMat_pmat (by
        rw [toF_single]; exact single_mem_supF q _ (mem_singleton_self q))
        (zero_mem_supF _)).mul (isLocalMat_measProjZ q _)
  | cnot a c hac =>
    simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero, one_mul, baseH,
      baseKraus, opSupp]
    split_ifs
    · exact isLocalMat_zero _
    · rw [show ({a, c} : Finset Q) = {c, a} from pair_comm a c]
      exact isLocalMat_cnot c a
    · exact isLocalMat_cnot a c
  | meas q =>
    simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero, one_mul, baseH,
      baseKraus, opSupp]
    split_ifs
    · exact isLocalMat_measProjX q _
    · exact isLocalMat_measProjZ q _
  | wait q =>
    simp only [skraus, hkraus, faultX_zero, faultZ_zero, toF_zero, pmat_zero_zero, one_mul, baseH,
      baseKraus, opSupp]
    split_ifs
    · exact isLocalMat_zero _
    · exact isLocalMat_sgate d q
    · exact isLocalMat_zero _
    · exact isLocalMat_onSite q _
    · exact isLocalMat_zero _
    · exact isLocalMat_one _

/-- The Kraus operator with a Pauli fault is the Pauli operator of the fault after the ideal one. -/
theorem skraus_eq_pmat_mul (β h p d : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    skraus β h p d op f m =
      pmat (toF (faultX op f)) (toF (faultZ op f)) * skraus β h p d op 0 m := by
  cases op <;> simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero]

/-- **The Kraus operator of a location acts only on its qubits**, also with a fault. -/
theorem isLocalMat_skraus_fault (β h p d : Bool) (op : Op Q) (f : Fault) (m : Bool) :
    IsLocalMat (opSupp op) (skraus β h p d op f m) := by
  rw [skraus_eq_pmat_mul]
  refine (isLocalMat_pmat (mem_supF.2 fun q hq => ?_) (mem_supF.2 fun q hq => ?_)).mul
    (isLocalMat_skraus β h p d op m)
  · cases op <;> simp_all [opSupp, faultX]
  · cases op <;> simp_all [opSupp, faultZ]

/-- A bit of `F2` as a Boolean. -/
def boolOf (x : F2) : Bool := decide (x = 1)

theorem bf_boolOf (x : F2) : F2.ofBool (boolOf x) = x := by
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rfl

theorem eq_single_of_supF {q : Q} {a : Q → F2} (ha : a ∈ supF {q}) : a = Pi.single q (a q) := by
  funext q'
  by_cases h : q' = q
  · subst h
    simp
  · rw [Pi.single_eq_of_ne h, mem_supF.mp ha q' (by simpa using h)]

theorem eq_pair_of_supF {a₀ c : Q} (hac : a₀ ≠ c) {a : Q → F2} (ha : a ∈ supF {a₀, c}) :
    a = Pi.single a₀ (a a₀) + Pi.single c (a c) := by
  funext q'
  by_cases h1 : q' = a₀
  · subst h1
    simp [Pi.single_eq_of_ne hac]
  · by_cases h2 : q' = c
    · subst h2
      simp [Pi.single_eq_of_ne h1]
    · rw [Pi.add_apply, Pi.single_eq_of_ne h1, Pi.single_eq_of_ne h2, add_zero,
        mem_supF.mp ha q' (by simp [h1, h2])]

/-- **Every local Pauli is the Pauli of a fault**, with any record flip: for `a`, `b` supported on
the qubits of a location and every bit `c`, some fault has the Pauli operator `X^a Z^b` and the
record flip `c` (in the basis `β`). -/
theorem exists_fault (β : Bool) (op : Op Q) {a b : Q → F2} (ha : a ∈ supF (opSupp op))
    (hb : b ∈ supF (opSupp op)) (c : Bool) :
    ∃ f : Fault, toF (faultX op f) = a ∧ toF (faultZ op f) = b ∧ flipOf β f = c := by
  cases op with
  | cnot a₀ c₀ hac =>
    refine ⟨(((boolOf (a a₀), boolOf (a c₀)), c), ((boolOf (b a₀), boolOf (b c₀)), c)), ?_, ?_, ?_⟩
    · simp only [faultX, toF_add, toF_single, bf_boolOf]
      exact (eq_pair_of_supF hac ha).symm
    · simp only [faultZ, toF_add, toF_single, bf_boolOf]
      exact (eq_pair_of_supF hac hb).symm
    · cases β <;> rfl
  | prep q | meas q | wait q =>
    refine ⟨(((boolOf (a q), false), c), ((boolOf (b q), false), c)), ?_, ?_, ?_⟩
    · simp only [faultX, toF_single, bf_boolOf]
      exact (eq_single_of_supF ha).symm
    · simp only [faultZ, toF_single, bf_boolOf]
      exact (eq_single_of_supF hb).symm
    · cases β <;> rfl

/-- The Kraus operators of a location with Pauli faults whose record (at a measurement) is `c`. -/
def faultKraus (β h p d : Bool) (op : Op Q) (c : Bool) : Set (Matrix (Q → F2) (Q → F2) ℂ) :=
  {N | ∃ (f : Fault) (m : Bool), (isMeas op = true → m + flipOf β f = c) ∧
    N = skraus β h p d op f m}

/-- **Every local error of a location is a combination of Pauli faults** (Theorem 10.1 in its
operator form). A matrix acting only on the qubits of a location is a linear combination of the
Kraus operators `P_f K(m)` of the location with Pauli faults; at a measurement the record flips can
be chosen so that every term records the prescribed bit `c`. -/
theorem mem_span_skraus (β h p d : Bool) (op : Op Q) (c : Bool)
    {M : Matrix (Q → F2) (Q → F2) ℂ} (hM : IsLocalMat (opSupp op) M) :
    M ∈ Submodule.span ℂ (faultKraus β h p d op c) := by
  have hdecomp : M = ∑ m : Bool, (M * (skraus β h p d op 0 m)ᴴ) * skraus β h p d op 0 m := by
    simp only [Matrix.mul_assoc, ← Matrix.mul_sum, ATower.sum_skraus_conj, Matrix.mul_one]
  rw [hdecomp]
  refine Submodule.sum_mem _ fun m _ => ?_
  have hloc : IsLocalMat (opSupp op) (M * (skraus β h p d op 0 m)ᴴ) :=
    hM.mul (isLocalMat_skraus β h p d op m).conjTranspose
  have hspan := mem_span_pmat hloc
  let φ : Matrix (Q → F2) (Q → F2) ℂ →ₗ[ℂ] Matrix (Q → F2) (Q → F2) ℂ :=
    LinearMap.mulRight ℂ (skraus β h p d op 0 m)
  have h1 := Submodule.apply_mem_span_image_of_mem_span φ hspan
  refine Submodule.span_mono ?_ h1
  rintro N ⟨N', ⟨a, ha, b, hb, rfl⟩, rfl⟩
  obtain ⟨f, hfa, hfb, hfc⟩ := exists_fault β op ha hb (c + m)
  refine ⟨f, m, fun _ => ?_, ?_⟩
  · rw [hfc]
    cases m <;> cases c <;> rfl
  · rw [skraus_eq_pmat_mul, hfa, hfb]
    rfl

end Locations

end QCoh
