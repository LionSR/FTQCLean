/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Coherent.PrefixRuns
import FTQCLean.FT.Hamiltonian.Coherent.Coherent157
import FTQCLean.FT.Hamiltonian.Model.Instance

/-!
# Completeness of the spacetime stabilizers: the induction on the prefixes

The vectors fixed by the spacetime stabilizers of a Clifford circuit `D` avoiding a set `A` of
locations are the combinations of the fault runs of `D` on `A`. The proof runs along the
prefixes `P` of the program: it carries a finite family of spacetime stabilizers of `P` whose sum
maps every vector with the cells outside `P` clear into the span of the fault runs of `P` on `A`
(`QHam.StabAvg`). A vector fixed by the family is then a fault run, up to the number of members.

* **An ideal location** writing its cell with the operators `K b` has a stabilizer `g` created
  from the identity (`QHam.HasCrt`: the measured operator after a preparation or a measurement,
  the sign of the cell at a unitary gate) with `K c K bᴴ = [b = c] (1 + g) / 2`; so
  `ξ + g ξ = 2 K K† ξ` (`QHam.slotC_adjC`), and pushing the family through the location and
  composing with `1` and `g` gives the family of the longer prefix.
* **A location of `A`**: the members trivial on the qubits of the location pass it, and their sum
  is the average of the conjugates of the whole sum by the Pauli operators on these qubits
  (`QHam.qopL_act_qopL`, `QHam.sum_supF_sg_conj`), which the arbitrary operators at the location
  absorb.

## Main statements

* `QHam.stabAvg_prog`: the averaging family of the whole program.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), eq. (15.63); Sections 6.1 and 6.2 (the stabilizer formalism).
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower PFrame

/-! ### Linear maps on amplitude vectors -/

section Linear

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- The action of a frame, as a linear map. -/
noncomputable def actL (U : PFrame L Q) : (Cfg L Q → ℂ) →ₗ[ℂ] Cfg L Q → ℂ where
  toFun := U.act
  map_add' ξ ξ' := by
    simp only [act_eq_mono]
    funext p
    simp [mul_add]
  map_smul' c ξ := by
    simp only [act_eq_mono]
    funext p
    simp [mul_left_comm]

/-- A location writing the cell `l` with the operators `M`, as a linear map. -/
noncomputable def slotCL (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    (Cfg L Q → ℂ) →ₗ[ℂ] Cfg L Q → ℂ where
  toFun := slotC l M
  map_add' ξ ξ' := by
    funext p
    simp [slotC, mul_add, sum_add_distrib]
  map_smul' c ξ := by
    funext p
    simp [slotC, mul_sum, mul_left_comm]

/-- An operator `N` on the qubits, applied at every register, as a linear map. -/
noncomputable def qopL (N : Matrix (Q → F2) (Q → F2) ℂ) : (Cfg L Q → ℂ) →ₗ[ℂ] Cfg L Q → ℂ where
  toFun ξ p := (N *ᵥ fun y => ξ (p.1, y)) p.2
  map_add' ξ ξ' := by
    funext p
    simp [mulVec, dotProduct, mul_add, sum_add_distrib]
  map_smul' c ξ := by
    funext p
    simp [mulVec, dotProduct, mul_sum, mul_left_comm]

omit [DecidableEq L] in
/-- A frame acts additively on finite sums. -/
theorem act_sum {ι : Type*} (U : PFrame L Q) (s : Finset ι) (f : ι → Cfg L Q → ℂ) :
    U.act (∑ i ∈ s, f i) = ∑ i ∈ s, U.act (f i) :=
  map_sum (actL U) f s

omit [DecidableEq L] in
/-- A frame acts linearly. -/
theorem act_smul (U : PFrame L Q) (c : ℂ) (ξ : Cfg L Q → ℂ) : U.act (c • ξ) = c • U.act ξ :=
  map_smul (actL U) c ξ

omit [Fintype L] in
/-- A location acts additively on finite sums. -/
theorem slotC_sum {ι : Type*} (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (s : Finset ι)
    (f : ι → Cfg L Q → ℂ) : slotC l M (∑ i ∈ s, f i) = ∑ i ∈ s, slotC l M (f i) :=
  map_sum (slotCL l M) f s

omit [Fintype L] in
/-- A location acts linearly. -/
theorem slotC_smul (l : L) (M : Bool → Matrix (Q → F2) (Q → F2) ℂ) (c : ℂ) (ξ : Cfg L Q → ℂ) :
    slotC l M (c • ξ) = c • slotC l M ξ :=
  map_smul (slotCL l M) c ξ

omit [Fintype L] [DecidableEq L] in
/-- The operator `N` on the qubits acts at each register separately. -/
theorem qopL_apply (N : Matrix (Q → F2) (Q → F2) ℂ) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    qopL N ξ p = (N *ᵥ fun y => ξ (p.1, y)) p.2 :=
  rfl

end Linear

/-! ### The projection onto the output of an ideal location -/

section Proj

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **The adjoint of a location** writing the cell `l` with the operators `K`: it applies `K bᴴ`
to the slice with the value `b` of the cell, sums over `b` and clears the cell. -/
noncomputable def adjC (l : L) (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) (ξ : Cfg L Q → ℂ) :
    Cfg L Q → ℂ :=
  fun p => if p.1 l = false then
    ∑ b, ((K b)ᴴ *ᵥ fun y => ξ (Function.update p.1 l b, y)) p.2 else 0

omit [Fintype L] in
/-- **A location after its adjoint**: if `K c K bᴴ = [b = c] (1 + μ c G) / 2`, then
`K K† ξ = (ξ + μ(cell) G ξ) / 2`. -/
theorem slotC_adjC {l : L} {K : Bool → Matrix (Q → F2) (Q → F2) ℂ} {μ : Bool → ℂ}
    {G : Matrix (Q → F2) (Q → F2) ℂ}
    (hK : ∀ b c, K c * (K b)ᴴ = if b = c then (1 / 2 : ℂ) • (1 + μ c • G) else 0)
    (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    slotC l K (adjC l K ξ) p =
      (1 / 2 : ℂ) * (ξ p + μ (p.1 l) * (G *ᵥ fun y => ξ (p.1, y)) p.2) := by
  have e1 : (fun y => adjC l K ξ (Function.update p.1 l false, y)) =
      ∑ b, ((K b)ᴴ *ᵥ fun y => ξ (Function.update p.1 l b, y)) := by
    funext y
    simp [adjC, Function.update_idem, Finset.sum_apply]
  rw [slotC_eq_mulVec, e1, mulVec_sum]
  simp only [mulVec_mulVec, hK]
  rw [Finset.sum_apply, Fintype.sum_eq_single (p.1 l) fun b hb => by simp [hb]]
  simp only [ite_true, Function.update_eq_self, smul_mulVec, add_mulVec, one_mulVec, Pi.smul_apply,
    Pi.add_apply, smul_eq_mul]

/-- **The frame created by a location** from the identity: the phase `μ` on the cell `l` and the
Pauli operator `γ`. -/
def crF (l : L) (μ : Bool → ℂ) (γ : Pauli Q) : PFrame L Q :=
  (idF : PFrame L Q).next l false μ γ

/-- A created frame multiplies by the phase of the cell and applies its Pauli operator. -/
theorem crF_act (l : L) (μ : Bool → ℂ) (γ : Pauli Q) (ξ : Cfg L Q → ℂ) :
    (crF l μ γ).act ξ = fun p => μ (p.1 l) * (Pauli.toMatrix γ *ᵥ fun y => ξ (p.1, y)) p.2 := by
  funext p
  have hf : p.1 + (crF l μ γ : PFrame L Q).flip = p.1 := by
    funext l'
    by_cases h : l' = l
    · subst h
      simp [crF, next]
    · simp [crF, next, idF, Function.update_of_ne h]
  rw [act, hf, crF, ph_next rfl]
  simp [ph, idF, next]

end Proj

/-! ### The stabilizer created by an ideal location -/

section Created

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A location with a created stabilizer**: a Pauli operator `γ` with phases `μ` of modulus one
on the cell, such that `K b = μ b γ K b` (a frame step from the identity) and
`K c K bᴴ = [b = c] (1 + μ c γ) / 2`. -/
def HasCrt (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) : Prop :=
  ∃ (μ : Bool → ℂ) (γ : Pauli Q), (∀ b, star (μ b) * μ b = 1) ∧
    (∀ b, K b * Pauli.toMatrix 1 = μ b • (Pauli.toMatrix γ * K (b + false))) ∧
    ∀ b c, K c * (K b)ᴴ = if b = c then (1 / 2 : ℂ) • (1 + μ c • Pauli.toMatrix γ) else 0

/-- A unitary location creates the sign of its cell. -/
theorem hasCrt_unit {U : Matrix (Q → F2) (Q → F2) ℂ} (hU : U * Uᴴ = 1) :
    HasCrt fun b => if b then 0 else U := by
  refine ⟨fun b => if b then -1 else 1, 1, fun b => by cases b <;> simp, fun b => ?_,
    fun b c => ?_⟩
  · cases b <;> simp
  · cases b <;> cases c <;> simp [hU, ← add_smul]
    norm_num

/-- The two projections of a measurement of an involution are orthogonal projections. -/
theorem prj_mul_prj_eq_ite {G : Matrix (Q → F2) (Q → F2) ℂ} (hG : G * G = 1) (b c : Bool) :
    prj G (F2.ofBool c) * prj G (F2.ofBool b) = if b = c then prj G (F2.ofBool c) else 0 := by
  split_ifs with h
  · rw [h, prj_mul_prj_self hG]
  · have e : F2.ofBool c = F2.ofBool b + 1 := by
      cases b <;> cases c <;> first | exact absurd rfl h | decide
    rw [e, prj_mul_prj_add_one hG]

/-- A measurement of a Hermitian involution `γ` creates `γ` with the sign of its cell. -/
theorem hasCrt_prj {γ : Pauli Q} (hG : Pauli.toMatrix γ * Pauli.toMatrix γ = 1)
    (hGh : (Pauli.toMatrix γ)ᴴ = Pauli.toMatrix γ) :
    HasCrt fun b => prj (Pauli.toMatrix γ) (F2.ofBool b) := by
  refine ⟨fun b => F2.sign ℂ (F2.ofBool b), γ, fun b => by simp [F2.sign_mul_self], fun b => ?_,
    fun b c => ?_⟩
  · rw [map_one, Matrix.mul_one, Bool.add_false, mul_prj_self hG, smul_smul, F2.sign_mul_self,
      one_smul]
  · rw [prj_conjTranspose hGh, prj_mul_prj_eq_ite hG]
    rfl

/-- A preparation `F^b (1 + (-1)^b G) / 2` creates the measured operator `G`. -/
theorem hasCrt_pkr {F : Matrix (Q → F2) (Q → F2) ℂ} {γ : Pauli Q} (hF : F * F = 1)
    (hFh : Fᴴ = F) (hG : Pauli.toMatrix γ * Pauli.toMatrix γ = 1)
    (hGh : (Pauli.toMatrix γ)ᴴ = Pauli.toMatrix γ)
    (hFG : F * Pauli.toMatrix γ = -(Pauli.toMatrix γ * F)) :
    HasCrt (pkr F (Pauli.toMatrix γ)) := by
  refine ⟨fun _ => 1, γ, fun b => by simp, fun b => ?_, fun b c => ?_⟩
  · rw [map_one, Matrix.mul_one, Bool.add_false, one_smul, meas_mul_pkr hG hFG]
  · have hm : ∀ a : Bool, (mpow F a)ᴴ = mpow F a := fun a => by
      cases a <;> simp [mpow, hFh]
    rw [pkr, pkr, conjTranspose_mul, hm, prj_conjTranspose hGh, Matrix.mul_assoc,
      ← Matrix.mul_assoc (prj _ _), prj_mul_prj_eq_ite hG]
    split_ifs with h
    · subst h
      rw [one_smul]
      cases b
      · simp [mpow, prj]
      · simp only [mpow, ite_true, F2.ofBool_true]
        rw [prj_mul_anti hFG, ← Matrix.mul_assoc, hF, Matrix.one_mul]
        simp [prj, show (1 : F2) + 1 = 0 from rfl]
    · simp

/-- **Every ideal location has a created stabilizer**: the measured operator after a preparation
or a measurement, the sign of the cell at a `CNOT`, a wait, a Hadamard or a phase gate. -/
theorem hasCrt_skraus (β h p d : Bool) (op : Op Q) : HasCrt fun b => skraus β h p d op 0 b := by
  have hU : ∀ {U : Matrix (Q → F2) (Q → F2) ℂ}, U ∈ Matrix.unitaryGroup (Q → F2) ℂ →
      U * Uᴴ = 1 := fun hU => Matrix.mem_unitaryGroup_iff.mp hU
  cases op with
  | prep q =>
    cases β
    · have e : (fun b => skraus false h p d (.prep q) 0 b) = pkr (xq q) (zq q) := by
        funext b
        rw [pkr_xz_eq]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact hasCrt_pkr (γ := Pauli.Z q) (pmatX_mul_self q) (pmat_single_conjTranspose q)
        (pmatZ_mul_self q) (pmat_single_conjTranspose' q) (xq_mul_zq q)
    · have e : (fun b => skraus true h p d (.prep q) 0 b) = pkr (zq q) (xq q) := by
        funext b
        rw [pkr_zx_eq]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact hasCrt_pkr (γ := Pauli.X q) (pmatZ_mul_self q) (pmat_single_conjTranspose' q)
        (pmatX_mul_self q) (pmat_single_conjTranspose q) (zq_mul_xq q)
  | cnot a c hac =>
    cases β
    · have e : (fun b => skraus false h p d (.cnot a c hac) 0 b) =
          fun b => if b then 0 else Clifford.cnot a c := by
        funext b
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact hasCrt_unit (hU (Clifford.cnot_mem_unitaryGroup hac))
    · have e : (fun b => skraus true h p d (.cnot a c hac) 0 b) =
          fun b => if b then 0 else Clifford.cnot c a := by
        funext b
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact hasCrt_unit (hU (Clifford.cnot_mem_unitaryGroup (Ne.symm hac)))
  | meas q =>
    cases β
    · have e : (fun b => skraus false h p d (.meas q) 0 b) = fun b => prj (zq q) (F2.ofBool b) := by
        funext b
        rw [← measProj_Z_eq_prj]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact hasCrt_prj (γ := Pauli.Z q) (pmatZ_mul_self q) (pmat_single_conjTranspose' q)
    · have e : (fun b => skraus true h p d (.meas q) 0 b) = fun b => prj (xq q) (F2.ofBool b) := by
        funext b
        rw [← measProj_X_eq_prj]
        simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
      rw [e]
      exact hasCrt_prj (γ := Pauli.X q) (pmatX_mul_self q) (pmat_single_conjTranspose q)
  | wait q =>
    cases p
    · cases h
      · have e : (fun b => skraus β false false d (.wait q) 0 b) =
            fun b => if b then 0 else 1 := by
          funext b
          simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH, baseKraus]
        rw [e]
        exact hasCrt_unit (by simp)
      · have e : (fun b => skraus β true false d (.wait q) 0 b) =
            fun b => if b then 0 else Clifford.hadamard q := by
          funext b
          simp [skraus, hkraus, faultX_zero, faultZ_zero, pmat_zero_zero, baseH]
        rw [e]
        exact hasCrt_unit (hU (Clifford.hadamard_mem_unitaryGroup q))
    · have e : (fun b => skraus β h true d (.wait q) 0 b) =
          fun b => if b then 0 else sgate d q := by
        funext b
        simp [skraus, faultX_zero, faultZ_zero, pmat_zero_zero]
      rw [e]
      have hu := Clifford.rot_mem_unitaryGroup (Real.pi / 4) q
      refine hasCrt_unit ?_
      cases d
      · exact Matrix.mem_unitaryGroup_iff.mp hu
      · simp only [sgate, ite_true, conjTranspose_conjTranspose]
        exact Matrix.mem_unitaryGroup_iff'.mp hu

/-- A Pauli operator can be pushed through a location; one without `X` or `Z` part is pushed to
one without `X` or `Z` part. -/
theorem exists_push {K : Bool → Matrix (Q → F2) (Q → F2) ℂ} (hK : CanPush K) (π : Pauli Q) :
    ∃ (a : Bool) (ν : Bool → ℂ) (π' : Pauli Q), (∀ b, star (ν b) * ν b = 1) ∧
      (∀ b, K b * Pauli.toMatrix π = ν b • (Pauli.toMatrix π' * K (b + a))) ∧
      (π.x = 0 → π.z = 0 → π'.x = 0 ∧ π'.z = 0) := by
  by_cases h : π.x = 0 ∧ π.z = 0
  · refine ⟨false, fun _ => 1, π, fun _ => by simp, fun b => ?_, fun _ _ => h⟩
    rw [toMatrix_eq_pmat, h.1, h.2, pmat_zero_zero, Bool.add_false, one_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  · obtain ⟨a, ν, π', hν, hK'⟩ := hK π
    exact ⟨a, ν, π', hν, hK', fun h1 h2 => absurd ⟨h1, h2⟩ h⟩

/-- **Twirling a Pauli operator by `X^u Z^w`**: `(X^u Z^w)ᴴ π X^u Z^w = (-1)^{w · x + z · u} π`. -/
theorem conj_pmat_toMatrix (u w : Q → F2) (π : Pauli Q) :
    (pmat u w)ᴴ * Pauli.toMatrix π * pmat u w = F2.sign ℂ (w ⬝ᵥ π.x + π.z ⬝ᵥ u) • Pauli.toMatrix π
      := by
  have h := pmat_conj u w π.x π.z 0
  rw [F2.sign_zero, one_smul, zero_add] at h
  rw [toMatrix_eq_pmat, Matrix.mul_smul, Matrix.smul_mul, h, smul_comm]

/-- Triviality of a Pauli operator on a finite set of qubits is decidable. -/
instance decPTriv (π : Pauli Q) (S : Finset Q) : Decidable (PTriv π S) :=
  inferInstanceAs (Decidable (∀ q ∈ S, π.x q = 0 ∧ π.z q = 0))

/-- **The Pauli twirl on `S`**: the signs of the conjugations by the Pauli operators supported in
`S` sum to `|supF S|²` if the operator is trivial on `S`, and to `0` otherwise. -/
theorem sum_supF_sg_conj (S : Finset Q) (π : Pauli Q) :
    ∑ u ∈ supF S, ∑ w ∈ supF S, F2.sign ℂ (w ⬝ᵥ π.x + π.z ⬝ᵥ u) =
      if PTriv π S then (#(supF S) : ℂ) ^ 2 else 0 := by
  simp only [F2.sign_add, dotProduct_comm π.z]
  have e : ∑ u ∈ supF S, ∑ w ∈ supF S, F2.sign ℂ (w ⬝ᵥ π.x) * F2.sign ℂ (u ⬝ᵥ π.z) =
      (∑ u ∈ supF S, F2.sign ℂ (u ⬝ᵥ π.z)) * ∑ w ∈ supF S, F2.sign ℂ (w ⬝ᵥ π.x) := by
    rw [sum_mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _
  have hP : PTriv π S ↔ (∀ q ∈ S, π.x q = 0) ∧ ∀ q ∈ S, π.z q = 0 :=
    ⟨fun h => ⟨fun q hq => (h q hq).1, fun q hq => (h q hq).2⟩,
      fun h q hq => ⟨h.1 q hq, h.2 q hq⟩⟩
  rw [e, sum_supF_sg, sum_supF_sg]
  by_cases hz : ∀ q ∈ S, π.z q = 0 <;> by_cases hx : ∀ q ∈ S, π.x q = 0
  · rw [ite_eq_left hz, ite_eq_left hx, ite_eq_left (hP.mpr ⟨hx, hz⟩), _root_.sq]
  · rw [ite_eq_left hz, ite_eq_right hx, ite_eq_right fun h => hx (hP.mp h).1, mul_zero]
  · rw [ite_eq_right hz, ite_eq_right fun h => hz (hP.mp h).2, zero_mul]
  · rw [ite_eq_right hz, ite_eq_right fun h => hz (hP.mp h).2, zero_mul]

end Created

/-! ### Frames -/

section Frame

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

omit [Fintype L] [DecidableEq L] [DecidableEq Q] in
/-- The identity frame is a right unit of the composition. -/
theorem comp_idF (U : PFrame L Q) : U.comp idF = U := by
  cases U
  simp [PFrame.comp, idF]

omit [Fintype L] [DecidableEq L] [DecidableEq Q] in
/-- A composition of frames clean at a cell is clean at it. -/
theorem Clean.comp {U U' : PFrame L Q} {l : L} (hU : U.Clean l) (hU' : U'.Clean l) :
    (U.comp U').Clean l :=
  ⟨by simp [PFrame.comp, hU.1, hU'.1], by
    funext b
    simp [PFrame.comp, hU.2, hU'.2]⟩

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- The frame after a location is clean at the cells it was clean at, other than its own. -/
theorem Clean.next {U : PFrame L Q} {l l' : L} (hne : l' ≠ l) (hU : U.Clean l') (a : Bool)
    (ν : Bool → ℂ) (π : Pauli Q) : (U.next l a ν π).Clean l' :=
  ⟨by simp [PFrame.next, Function.update_of_ne hne, hU.1],
    by simp [PFrame.next, Function.update_of_ne hne, hU.2]⟩

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A created frame is clean at the other cells. -/
theorem clean_crF {l l' : L} (hne : l' ≠ l) (μ : Bool → ℂ) (γ : Pauli Q) :
    (crF l μ γ : PFrame L Q).Clean l' :=
  Clean.next hne ⟨rfl, rfl⟩ false μ γ

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A frame clean at a cell passes a location of `A` there unchanged. -/
theorem next_self_of_clean {U : PFrame L Q} {l : L} (hU : U.Clean l) :
    U.next l false (fun _ => 1) U.pauli = U := by
  obtain ⟨f, c, π⟩ := U
  obtain ⟨h1, h2⟩ := hU
  simp only [PFrame.next, PFrame.mk.injEq, and_true]
  exact ⟨Function.update_eq_self_iff.mpr h1.symm, Function.update_eq_self_iff.mpr h2.symm⟩

/-- The operators writing the bit `b` into a cell, with `N` on the qubits. -/
def selK (b : Bool) (N : Matrix (Q → F2) (Q → F2) ℂ) : Bool → Matrix (Q → F2) (Q → F2) ℂ :=
  fun b' => if b' = b then N else 0

/-- The slice of `ξ` with the value `b` of the cell `l`, moved to the clear cell. -/
def cutC (l : L) (b : Bool) (ξ : Cfg L Q → ℂ) : Cfg L Q → ℂ :=
  fun p => if p.1 l = false then ξ (Function.update p.1 l b, p.2) else 0

omit [Fintype L] in
/-- **A vector is the sum of its slices along a cell**, each written back into the cell. -/
theorem sum_slotC_cutC (l : L) (ξ : Cfg L Q → ℂ) :
    ∑ b, slotC l (selK b 1) (cutC l b ξ) = ξ := by
  funext p
  rw [Finset.sum_apply, Fintype.sum_eq_single (p.1 l) fun b hb => ?_]
  · simp [slotC, selK, cutC, Matrix.one_apply, Function.update_idem]
  · simp [slotC, selK, Ne.symm hb]

omit [Fintype L] in
/-- Writing a bit after an operator on the qubits is the location writing the bit with it. -/
theorem slotC_selK_qopL (l : L) (b : Bool) (N : Matrix (Q → F2) (Q → F2) ℂ)
    (ψ : Cfg L Q → ℂ) : slotC l (selK b 1) (qopL N ψ) = slotC l (selK b N) ψ := by
  funext p
  by_cases h : p.1 l = b
  · simp [slotC, selK, h, qopL_apply, Matrix.one_apply, mulVec, dotProduct]
  · simp [slotC, selK, h]

/-- A frame clean at a cell commutes with writing a bit into it. -/
theorem act_slotC_selK {U : PFrame L Q} {l : L} (hU : U.Clean l) (b : Bool)
    (η : Cfg L Q → ℂ) : U.act (slotC l (selK b 1) η) = slotC l (selK b 1) (U.act η) := by
  rw [slotC_act hU (selK b 1) false (fun _ => 1) U.pauli (fun b' => ?_) η,
    next_self_of_clean hU]
  by_cases h : b' = b <;> simp [selK, h]

omit [DecidableEq L] in
/-- **The conjugation of a frame by an operator on the qubits** multiplies it by the sign of the
conjugation of its Pauli operator. -/
theorem qopL_act_qopL {U : PFrame L Q} {σ : Matrix (Q → F2) (Q → F2) ℂ} {χ : ℂ}
    (h : σᴴ * Pauli.toMatrix U.pauli * σ = χ • Pauli.toMatrix U.pauli) (η : Cfg L Q → ℂ) :
    qopL σᴴ (U.act (qopL σ η)) = χ • U.act η := by
  funext p
  have e : (fun y => U.act (qopL σ η) (p.1, y)) = U.ph p.1 • (Pauli.toMatrix U.pauli *ᵥ
      (σ *ᵥ fun y => η (p.1 + U.flip, y))) := rfl
  rw [qopL_apply, e, mulVec_smul, mulVec_mulVec, mulVec_mulVec, h, smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul, act]
  ring

omit [DecidableEq L] in
/-- **The Pauli twirl of a family of frames on `S`**: averaging the conjugates of the sum of a
family by the Pauli operators supported in `S` keeps the members trivial on `S`. -/
theorem twirl_sum {ι : Type} [Fintype ι] (V : ι → PFrame L Q) (S : Finset Q)
    (η : Cfg L Q → ℂ) :
    ∑ u ∈ supF S, ∑ w ∈ supF S, qopL (pmat u w)ᴴ (∑ i, (V i).act (qopL (pmat u w) η)) =
      (#(supF S) : ℂ) ^ 2 • ∑ i ∈ univ.filter fun i => PTriv (V i).pauli S, (V i).act η := by
  simp only [map_sum, qopL_act_qopL (conj_pmat_toMatrix _ _ _)]
  refine (sum_congr rfl fun u _ => sum_comm).trans ?_
  rw [sum_comm, smul_sum, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  simp only [← sum_smul]
  rw [sum_supF_sg_conj]
  split_ifs <;> simp

end Frame

/-! ### Vectors with the cells outside a prefix clear -/

section Clear

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **The cells outside the prefix `P` are clear**: `ξ` vanishes at every configuration with a
written cell of a location not in `P`. -/
def ClearOff (P : List (L × Op Q)) (ξ : Cfg L Q → ℂ) : Prop :=
  ∀ p : Cfg L Q, ∀ l, l ∉ P.map Prod.fst → p.1 l = true → ξ p = 0

omit [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q] in
/-- A cell outside the prefix `P ++ [x]` is a cell outside `P` other than the cell of `x`. -/
theorem not_mem_map_snoc {P : List (L × Op Q)} {x : L × Op Q} {l : L} :
    l ∉ (P ++ [x]).map Prod.fst ↔ l ∉ P.map Prod.fst ∧ l ≠ x.1 := by
  simp only [List.map_append, List.map_cons, List.map_nil, List.mem_append, List.mem_singleton,
    not_or]

omit [Fintype L] in
/-- The adjoint of the last location of the prefix clears its cell. -/
theorem clearOff_adjC {P : List (L × Op Q)} {x : L × Op Q}
    (K : Bool → Matrix (Q → F2) (Q → F2) ℂ) {ξ : Cfg L Q → ℂ} (hξ : ClearOff (P ++ [x]) ξ) :
    ClearOff P (adjC x.1 K ξ) := by
  intro p l hl hp
  unfold adjC
  split_ifs with h
  · have hne : l ≠ x.1 := fun e => by subst e; simp [h] at hp
    have hz : ∀ b, (fun y => ξ (Function.update p.1 x.1 b, y)) = 0 := fun b => funext fun y =>
      hξ _ l (not_mem_map_snoc.mpr ⟨hl, hne⟩) (by
        change Function.update p.1 x.1 b l = true
        rw [Function.update_of_ne hne]
        exact hp)
    simp [hz]
  · rfl

omit [Fintype L] [Fintype Q] [DecidableEq Q] in
/-- A slice along the cell of the last location of the prefix has the cells outside the shorter
prefix clear. -/
theorem clearOff_cutC {P : List (L × Op Q)} {x : L × Op Q} (b : Bool) {ξ : Cfg L Q → ℂ}
    (hξ : ClearOff (P ++ [x]) ξ) : ClearOff P (cutC x.1 b ξ) := by
  intro p l hl hp
  unfold cutC
  split_ifs with h
  · have hne : l ≠ x.1 := fun e => by subst e; simp [h] at hp
    exact hξ _ l (not_mem_map_snoc.mpr ⟨hl, hne⟩) (by
      change Function.update p.1 x.1 b l = true
      rw [Function.update_of_ne hne]
      exact hp)
  · rfl

omit [Fintype L] [DecidableEq L] in
/-- An operator on the qubits keeps the cells clear. -/
theorem clearOff_qopL {P : List (L × Op Q)} (N : Matrix (Q → F2) (Q → F2) ℂ)
    {ξ : Cfg L Q → ℂ} (hξ : ClearOff P ξ) : ClearOff P (qopL N ξ) := by
  intro p l hl hp
  have hz : (fun y => ξ (p.1, y)) = 0 := funext fun y => hξ (p.1, y) l hl hp
  rw [qopL_apply, hz, mulVec_zero]
  rfl

/-- The frame `Z^v` on the qubits. -/
def zF (v : Q → F2) : PFrame L Q :=
  ⟨0, fun _ _ => 1, ⟨0, v, 0⟩⟩

omit [DecidableEq L] in
/-- The frame `Z^v` multiplies the configuration with qubits `y` by `(-1)^{v · y}`. -/
theorem zF_act (v : Q → F2) (ξ : Cfg L Q → ℂ) (p : Cfg L Q) :
    (zF v : PFrame L Q).act ξ p = F2.sign ℂ (v ⬝ᵥ p.2) * ξ p := by
  have e : Pauli.toMatrix (⟨0, v, 0⟩ : Pauli Q) = pmat 0 v := rfl
  simp [act, zF, ph, e, mulVec, dotProduct, pmat_apply]

/-- **The character sum over all vectors of bits.** -/
theorem sum_sg_dotProduct (y : Q → F2) :
    ∑ v : Q → F2, F2.sign ℂ (v ⬝ᵥ y) = if y = 0 then (Fintype.card (Q → F2) : ℂ) else 0 := by
  have hs : supF (univ : Finset Q) = univ :=
    eq_univ_of_forall fun a => mem_supF.mpr fun q hq => absurd (mem_univ q) hq
  have h := sum_supF_sg (univ : Finset Q) y
  rw [hs, card_univ] at h
  rw [h]
  by_cases hy : y = 0
  · subst hy
    simp
  · have hn : ¬ ∀ q ∈ (univ : Finset Q), y q = 0 := fun h' => hy (funext fun q => h' q (mem_univ q))
    simp only [hn, hy, ↓reduceIte]

end Clear

/-! ### Averaging families of spacetime stabilizers of the prefixes -/

section Circuit

variable {Out : Type}

/-- **The span of the fault runs of the prefix `P`** on the locations of `A`. -/
def preSpan (D : STower.Circuit Out) (A : Finset D.L) (P : List (D.L × Op D.Q)) :
    Submodule ℂ (Cfg D.L D.Q → ℂ) :=
  Submodule.span ℂ ((fun M => runC P M) '' Frames D A)

/-- **A spacetime stabilizer of the prefix `P`** avoiding `A`: a chain along `P` avoiding `A`,
from a frame fixing the initial state, with phases of modulus one. -/
def PStab (D : STower.Circuit Out) (A : Finset D.L) (P : List (D.L × Op D.Q))
    (V : PFrame D.L D.Q) : Prop :=
  ∃ U : PFrame D.L D.Q, U.act cfg0 = cfg0 ∧ (∀ l b, star (U.cph l b) * U.cph l b = 1) ∧
    AChain D A P U V

/-- **An averaging family of the prefix `P`**: finitely many spacetime stabilizers of `P`
avoiding `A`, clean at the cells outside `P`, one of them without `X` or `Z` part, whose sum
maps every vector with the cells outside `P` clear into the span of the fault runs of `P`. -/
def StabAvg (D : STower.Circuit Out) (A : Finset D.L) (P : List (D.L × Op D.Q)) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (V : ι → PFrame D.L D.Q) (i₀ : ι), (∀ i, PStab D A P (V i)) ∧
    (∀ i l, l ∉ P.map Prod.fst → (V i).Clean l) ∧ (V i₀).pauli.x = 0 ∧ (V i₀).pauli.z = 0 ∧
    ∀ ξ, ClearOff P ξ → ∑ i, (V i).act ξ ∈ preSpan D A P

/-- A chain avoiding `A` along `P`, followed by a step through `x`, is a chain along
`P ++ [x]`. -/
theorem achain_snoc (D : STower.Circuit Out) (A : Finset D.L) (x : D.L × Op D.Q) :
    ∀ {P : List (D.L × Op D.Q)} {U V W : PFrame D.L D.Q}, AChain D A P U V →
      AStep D A x V W → AChain D A (P ++ [x]) U W
  | [], U, V, W, h, hx => by
    change U = V at h
    subst h
    exact ⟨W, hx, rfl⟩
  | _ :: _, _, _, _, ⟨W', hy, hP⟩, hx => ⟨W', hy, achain_snoc D A x hP hx⟩

/-- **A location of the program maps the span of the fault runs of a prefix without it into the
span of the fault runs of the longer prefix**, if its operators are ideal outside `A` and act on
the qubits of the location only on `A`. -/
theorem slotC_mem_preSpan (D : STower.Circuit Out) (A : Finset D.L)
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (hxP : x.1 ∉ P.map Prod.fst) {K : Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
    (hK : x.1 ∉ A → K = idealK D x) (hKA : x.1 ∈ A → ∀ b, IsLocalMat (opSupp x.2) (K b))
    {ψ : Cfg D.L D.Q → ℂ} (hψ : ψ ∈ preSpan D A P) :
    slotC x.1 K ψ ∈ preSpan D A (P ++ [x]) := by
  have hle : preSpan D A P ≤ (preSpan D A (P ++ [x])).comap (slotCL x.1 K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨M, hM, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_comap]
    refine Submodule.subset_span ⟨Function.update M x.1 K, fun y hy => ?_, ?_⟩
    · by_cases hyx : y.1 = x.1
      · have e : y = x := List.inj_on_of_nodup_map D.nodup hy hx hyx
        subst e
        rw [Function.update_self]
        exact ⟨hK, hKA⟩
      · rw [Function.update_of_ne hyx]
        exact hM y hy
    · have hc : runC P (Function.update M x.1 K) = runC P M :=
        runC_congr fun y hy => Function.update_of_ne
          (fun e => hxP (by rw [← e]; exact List.mem_map_of_mem (f := Prod.fst) hy)) K M
      change runC (P ++ [x]) _ = slotC x.1 K (runC P M)
      rw [runC_snoc, Function.update_self, hc]
  exact hle hψ

/-- **The averaging family of the empty prefix**: the frames `Z^v`, whose sum is the projection
onto the qubits in `|0⟩`. -/
theorem stabAvg_nil (D : STower.Circuit Out) (A : Finset D.L) : StabAvg D A [] := by
  refine ⟨D.Q → F2, inferInstance, fun v => zF v, 0, fun v => ⟨zF v, ?_, fun _ _ => by simp [zF],
    rfl⟩, fun v l _ => ⟨rfl, rfl⟩, rfl, rfl, fun ξ hξ => ?_⟩
  · funext p
    rw [zF_act]
    by_cases hp : p = ((0 : D.L → Bool), (0 : D.Q → F2))
    · subst hp
      simp
    · simp [cfg0, hp]
  · have e : ∑ v, (zF v : PFrame D.L D.Q).act ξ =
        ((Fintype.card (D.Q → F2) : ℂ) * ξ (0, 0)) • cfg0 := by
      funext p
      obtain ⟨s, y⟩ := p
      simp only [Finset.sum_apply, zF_act, ← Finset.sum_mul, sum_sg_dotProduct, Pi.smul_apply,
        smul_eq_mul]
      by_cases hy : y = 0
      · subst hy
        by_cases hs : s = 0
        · subst hs
          simp [cfg0]
        · obtain ⟨l, hl⟩ : ∃ l, s l = true := by
            by_contra h
            push Not at h
            exact hs (funext fun l => (Bool.eq_false_iff.mpr (h l)).trans rfl)
          rw [hξ (s, 0) l (by simp) hl]
          simp [cfg0, hs]
      · simp [cfg0, hy]
    rw [e]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨idealM D, idealM_mem_frames D A, rfl⟩)

/-- **The step through an ideal location**: push the family through the location, and compose
every member with the identity and with the frame created by the location. -/
theorem stabAvg_snoc_ideal (D : STower.Circuit Out) (A : Finset D.L)
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (hxP : x.1 ∉ P.map Prod.fst) (hxA : x.1 ∉ A) (h : StabAvg D A P) :
    StabAvg D A (P ++ [x]) := by
  obtain ⟨ι, _, V, i₀, hst, hcl, h0x, h0z, hsum⟩ := h
  have hpush : ∀ i, ∃ (a : Bool) (ν : Bool → ℂ) (π' : Pauli D.Q),
      (∀ b, star (ν b) * ν b = 1) ∧
      (∀ b, idealK D x b * Pauli.toMatrix (V i).pauli =
        ν b • (Pauli.toMatrix π' * idealK D x (b + a))) ∧
      ((V i).pauli.x = 0 → (V i).pauli.z = 0 → π'.x = 0 ∧ π'.z = 0) :=
    fun i => exists_push (canPush_skraus _ _ _ _ _) (V i).pauli
  choose a ν π' hν hK hπ using hpush
  obtain ⟨μ, γ, hμ, hKγ, hKK⟩ := hasCrt_skraus (D.basis x.1) (D.had x.1) (D.ph x.1) (D.dg x.1) x.2
  let g : Bool → PFrame D.L D.Q := fun k => if k then crF x.1 μ γ else crF x.1 (fun _ => 1) 1
  let W : ι × Bool → PFrame D.L D.Q := fun j =>
    ((V j.1).next x.1 (a j.1) (ν j.1) (π' j.1)).comp (g j.2)
  have hgstep : ∀ k, FStep x.1 (idealK D x) idF (g k) := by
    intro k
    cases k
    · refine ⟨false, fun _ => 1, 1, ⟨rfl, rfl⟩, fun _ => by simp, fun b => ?_, rfl⟩
      change idealK D x b * Pauli.toMatrix (1 : Pauli D.Q) =
        (1 : ℂ) • (Pauli.toMatrix (1 : Pauli D.Q) * idealK D x (b + false))
      rw [map_one, Matrix.mul_one, Matrix.one_mul, one_smul, Bool.add_false]
    · exact ⟨false, μ, γ, ⟨rfl, rfl⟩, hμ, hKγ, rfl⟩
  have hWstep : ∀ j, FStep x.1 (idealK D x) (V j.1) (W j) := fun j => by
    have h := fstep_comp ⟨a j.1, ν j.1, π' j.1, hcl j.1 x.1 hxP, hν j.1, hK j.1, rfl⟩
      (hgstep j.2)
    rwa [comp_idF] at h
  refine ⟨ι × Bool, inferInstance, W, (i₀, false), fun j => ?_, fun ⟨i, k⟩ l hl => ?_, ?_, ?_,
    fun ξ hξ => ?_⟩
  · obtain ⟨U, hU0, hUu, hch⟩ := hst j.1
    exact ⟨U, hU0, hUu, achain_snoc D A x hch ⟨fun h => absurd h hxA, fun _ => hWstep j⟩⟩
  · obtain ⟨hlP, hne⟩ := not_mem_map_snoc.mp hl
    refine QHam.Clean.comp (Clean.next hne (hcl i l hlP) _ _ _) ?_
    cases k
    · exact clean_crF hne _ _
    · exact clean_crF hne _ _
  · simp [W, g, PFrame.comp, crF, PFrame.next, idF, (hπ i₀ h0x h0z).1]
  · simp [W, g, PFrame.comp, crF, PFrame.next, idF, (hπ i₀ h0x h0z).2]
  · have hKK' : ∀ b c, idealK D x c * (idealK D x b)ᴴ =
        if b = c then (1 / 2 : ℂ) • (1 + μ c • Pauli.toMatrix γ) else 0 := hKK
    have hg : ∑ k, (g k).act ξ = (2 : ℂ) • slotC x.1 (idealK D x) (adjC x.1 (idealK D x) ξ) := by
      funext p
      rw [Fintype.sum_bool, Pi.smul_apply, slotC_adjC hKK', smul_eq_mul]
      simp [g, crF_act]
      ring
    have e : ∑ j, (W j).act ξ =
        (2 : ℂ) • slotC x.1 (idealK D x) (∑ i, (V i).act (adjC x.1 (idealK D x) ξ)) := by
      rw [Fintype.sum_prod_type, slotC_sum, smul_sum]
      refine sum_congr rfl fun i _ => ?_
      simp only [W, act_comp]
      rw [← act_sum, hg, act_smul,
        ← slotC_act (hcl i x.1 hxP) _ (a i) (ν i) (π' i) (hK i)]
    rw [e]
    exact Submodule.smul_mem _ _ (slotC_mem_preSpan D A hx hxP (fun _ => rfl)
      (fun h => absurd h hxA) (hsum _ (clearOff_adjC _ hξ)))

/-- **The step through a location of `A`**: keep the members trivial on the qubits of the
location; their sum is the Pauli twirl of the whole sum, absorbed by the operators at the
location. -/
theorem stabAvg_snoc_hole (D : STower.Circuit Out) (A : Finset D.L)
    {P : List (D.L × Op D.Q)} {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (hxP : x.1 ∉ P.map Prod.fst) (hxA : x.1 ∈ A) (h : StabAvg D A P) :
    StabAvg D A (P ++ [x]) := by
  obtain ⟨ι, _, V, i₀, hst, hcl, h0x, h0z, hsum⟩ := h
  have h0 : PTriv (V i₀).pauli (opSupp x.2) := fun q _ => ⟨by rw [h0x]; rfl, by rw [h0z]; rfl⟩
  have hcl0 : ∀ i, (V i).Clean x.1 := fun i => hcl i x.1 hxP
  refine ⟨{i // PTriv (V i).pauli (opSupp x.2)}, inferInstance, fun i => V i.val, ⟨i₀, h0⟩,
    fun i => ?_, fun i l hl => hcl i.val l (not_mem_map_snoc.mp hl).1, h0x, h0z,
    fun ξ hξ => ?_⟩
  · obtain ⟨U, hU0, hUu, hch⟩ := hst i.val
    exact ⟨U, hU0, hUu, achain_snoc D A x hch ⟨fun _ => ⟨hcl0 i.val, i.property,
      (next_self_of_clean (hcl0 i.val)).symm⟩, fun h => absurd hxA h⟩⟩
  · have hc : ((#(supF (opSupp x.2)) : ℂ) ^ 2) ≠ 0 :=
      pow_ne_zero 2 (Nat.cast_ne_zero.mpr (card_pos.mpr ⟨0, zero_mem_supF _⟩).ne')
    have hsub : ∀ η : Cfg D.L D.Q → ℂ,
        ∑ i : {i // PTriv (V i).pauli (opSupp x.2)}, (V i.val).act η =
          ∑ i ∈ univ.filter fun i => PTriv (V i).pauli (opSupp x.2), (V i).act η :=
      fun η => (Finset.sum_subtype (p := fun i => PTriv (V i).pauli (opSupp x.2))
        (univ.filter fun i => PTriv (V i).pauli (opSupp x.2)) (fun i => by simp)
        fun i => (V i).act η).symm
    have hdec : ∑ i : {i // PTriv (V i).pauli (opSupp x.2)}, (V i.val).act ξ =
        ∑ b, slotC x.1 (selK b 1)
          (∑ i : {i // PTriv (V i).pauli (opSupp x.2)}, (V i.val).act (cutC x.1 b ξ)) := by
      conv_lhs => rw [← sum_slotC_cutC x.1 ξ]
      simp only [act_sum, fun i => act_slotC_selK (hcl0 i), slotC_sum]
      exact sum_comm
    rw [hdec]
    refine Submodule.sum_mem _ fun b _ => (Submodule.smul_mem_iff _ hc).mp ?_
    rw [← slotC_smul, hsub, ← twirl_sum, slotC_sum]
    refine Submodule.sum_mem _ fun u hu => ?_
    rw [slotC_sum]
    refine Submodule.sum_mem _ fun w hw => ?_
    rw [slotC_selK_qopL]
    refine slotC_mem_preSpan D A hx hxP (fun h => absurd hxA h) (fun _ b' => ?_)
      (hsum _ (clearOff_qopL _ (clearOff_cutC b hξ)))
    unfold selK
    split_ifs
    · exact (isLocalMat_pmat hu hw).conjTranspose
    · exact isLocalMat_zero _

/-- **The averaging family of every prefix of the program.** -/
theorem stabAvg_prefix (D : STower.Circuit Out) (A : Finset D.L) :
    ∀ P : List (D.L × Op D.Q), P <+: D.prog → StabAvg D A P := by
  intro P
  induction P using List.reverseRecOn with
  | nil => exact fun _ => stabAvg_nil D A
  | append_singleton P x ih =>
    intro hP
    have hx : x ∈ D.prog := hP.subset (List.mem_append_right _ (List.mem_singleton_self x))
    have hnd : ((P ++ [x]).map Prod.fst).Nodup := D.nodup.sublist (hP.sublist.map _)
    have hxP : x.1 ∉ P.map Prod.fst := by
      rw [List.map_append, List.map_singleton, List.nodup_append] at hnd
      exact fun h => hnd.2.2 _ h _ (List.mem_singleton_self _) rfl
    have h := ih ((List.prefix_append P [x]).trans hP)
    by_cases hxA : x.1 ∈ A
    · exact stabAvg_snoc_hole D A hx hxP hxA h
    · exact stabAvg_snoc_ideal D A hx hxP hxA h

/-- **The averaging family of the whole program.** -/
theorem stabAvg_prog (D : STower.Circuit Out) (A : Finset D.L) : StabAvg D A D.prog :=
  stabAvg_prefix D A D.prog (List.prefix_refl _)

end Circuit

end QHam
